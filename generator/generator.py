from jinja2 import Template, Environment, FileSystemLoader
import os
from Crypto.Util import number
from analyzer import NTTAnalyzer
import math

class NTTGenerator:
    def __init__(self,params):
        # basic parameter
        self.q = 0
        self.n = 0
        self.omega = 0
        self.L = 0

        # plantard relevant parameter
        self.plan_alpha = 0
        self.plan_qinv = 0

        # ntt type detection
        self.complete_flg = True
        self.max_ntt_size = 0
        self.final_poly_degree = 1
        self.num_layers = 0

        self.ntt_scale = 0
        
        self.set_q(params['q'])
        self.set_n(params['n'])
        self.set_omega(params['omega'])

        self._detect_ntt_type()
        self._compute_L()
        self._compute_plan_alpha()
        self._compute_plan_qinv()

        self.root_table = [0] * self.max_ntt_size
        self._compute_root_table()
        self._compute_ntt_scale()

        template_dir = os.path.join(os.path.dirname(__file__), 'templates')
        self.env = Environment(
            loader=FileSystemLoader(template_dir),
            extensions=['jinja2.ext.loopcontrols'],
            trim_blocks=True,
            lstrip_blocks=True
        )
        self.env.filters['shr'] = lambda x, b: x >> b
        self.env.filters['band'] = lambda x, b: x & b


    def set_q(self,q):
        if not number.isPrime(q):
            raise ValueError("q must be integer or prime number.\n")
        self.q = q
        
    def set_n(self,n):
        if n & (n - 1) != 0 or n == 0:
            raise ValueError("n must be radix-2.\n")
        self.n = n
        
    def set_omega(self,omega):
        if (self.q - 1) % self.n != 0:
            raise ValueError("n must divide q-1 to ensure the existence of omega.\n")
        
        omega_n = pow(omega, self.n, self.q)

        if omega_n != 1 and omega_n != self.q - 1:
            raise ValueError(f"omega^n mod q must be 1 or -1. Got {omega_n}\n")
        
        # if pow(omega, self.n // 2, self.q) == 1:
        #     raise ValueError(f"omega is not primitive. omega^(n/2) mod q = 1\n")
        self.omega = omega

    def get_q(self):
        return self.q
        
    def get_n(self):
        return self.n
    
    def get_omega(self):
        return self.omega
    
    def _compute_L(self):
        if self.q < 2**16:
            self.L = 16
        elif self.q < 2**32:
            self.L = 32
        else:
            self.L = 64

    @staticmethod
    def signed_mod(x, q):
        r = x % q
        if r > q // 2:
            return r - q
        return r

    def _compute_plan_alpha(self):
        self.plan_alpha = self.L - math.floor(math.log2(self.q)) - 2

    def _compute_plan_qinv(self):
        R = 2 ** (2 * self.L)
        self.plan_qinv = pow(self.q,-1,R)
        self.plan_qinv -= R if self.plan_qinv > R // 2 else 0

    
    def _detect_ntt_type(self):
        omega_n = pow(self.omega, self.n, self.q)
        if omega_n == (self.q - 1):
            # if \omega^n = -1 (mod q), then complete ntt
            self.complete_flg = True 
            self.max_ntt_size = self.n
            self.final_poly_degree = 1
        elif omega_n == 1:
            self.complete_flg = False
            self.max_ntt_size = self._find_max_ntt_size()
            self.final_poly_degree = self.n // self.max_ntt_size
            if self.final_poly_degree == 0:
                raise ValueError(
                    f"Cannot perform NTT Generation, provided q-1 = {self.q - 1} maynot valid."
                )
        else:
            raise ValueError(f"Invalid state: omega^n = {omega_n}")
        
        self.num_layers = int(math.log2(self.max_ntt_size))
        
    
    def _find_max_ntt_size(self):
        k = self.n
        while k > 1:
            if pow(self.omega, k, self.q) == (self.q - 1):
                return k
            k = k // 2
        
        raise ValueError(
            f"Cannot find valid NTT size: omega^k never equals -1 (mod q) "
            f"for any k dividing n={self.n}")
        
    def _reverse_bit(self, n, n_bits):
        '''compute bit-reversed integer under n_bits system'''
        rst = 0
        for i in range(n_bits):
            rst = rst << 1 | (n & 1)
            n >>= 1
    
        return rst
    
    def _compute_root_table(self):
        """print bit-reversed order array under n_bits system"""
        
        N = self.max_ntt_size

        n_bits = int(math.log2(N))

        reverse_order = [self._reverse_bit(i, n_bits) for i in range(N)]

        for i, n in enumerate(reverse_order):
            exponent = n

            self.root_table[i] = self.signed_mod(((pow(self.omega, exponent, self.q) * (- pow(2, 2*self.L, self.q))) % self.q * self.plan_qinv), (2**(2*self.L)))
        
            
    
    def _compute_ntt_scale(self):
        R2 = 2 ** (2 * self.L)
        
        if self.complete_flg:
            scale_factor = self.n
        else:
            scale_factor = self.max_ntt_size
        
        n_inv = pow(scale_factor, -1, self.q)
        
        # Transform to Plantard domain: N^(-1) * (-2^(2L) mod q) * q^(-1)
        plan_cancel = (-R2) % self.q
        ninv_plantard = (n_inv * plan_cancel) % self.q
        
        ninv_bq_prime = self.signed_mod((ninv_plantard * self.plan_qinv), R2)
        
        self.ntt_scale = ninv_bq_prime
    
    def get_analyzer_param(self):
        return {
            'q' : self.q,
            'n' : self.n,
            'omega' : self.omega,
            'num_layer' : self.num_layers,
            'max_ntt_size' : self.max_ntt_size,
            'L' : self.L,
            'plan_alpha' : self.plan_alpha
        }

    def generate(self,output, backend = None):

        if self.L == 64:
            if backend == 'jasmin':
                raise ValueError(
                f"q={self.q} requires L=64. Jasmin has no 128-bit type, use --backend c.\n"
            )
            backend = 'c'
        if backend is None:
            backend = 'jasmin'

        template_name = 'ntt_template_c.jinja2' if backend == 'c' else 'ntt_template.jinja2'
        default_ext = '.c' if backend == 'c' else '.jinc'
        
        template = self.env.get_template(template_name)
        
        analyzer = NTTAnalyzer(**self.get_analyzer_param())
        ntt_rst = analyzer.analyze_ntt()
        intt_rst = analyzer.analyze_invntt()
        print("NTT coefficient result:",ntt_rst)
        print("INTT coefficient result:",intt_rst)

        code = template.render(
            q = self.get_q(),
            n = self.get_n(),
            n_hat = self.max_ntt_size,
            omega = self.get_omega(),
            L = self.L,
            plan_alpha = self.plan_alpha,
            plan_qinv = self.plan_qinv,
            zetas = self.root_table,
            num_layers = self.num_layers,
            complete = self.complete_flg,
            final_poly_degree = self.final_poly_degree,
            n_inv = self.ntt_scale,
            ntt_strategy = ntt_rst,
            intt_strategy = intt_rst
        )

        if not output or output == '-':
            print(code)
        else:
            if not output.endswith(default_ext):
                output += default_ext
            
            with open(output, 'w') as f:
                f.write(code)

