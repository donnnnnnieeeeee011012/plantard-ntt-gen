from Crypto.Util import number
import os
import math

class NTTAnalyzer:
    def __init__(self,q, n, omega, num_layer, max_ntt_size, L, plan_alpha):
        # basic parameters
        self.q = q
        self.n = n
        self.omega = omega
        self.num_layer = num_layer
        self.max_ntt_size = max_ntt_size
        self.L = L
        self.plan_alpha = plan_alpha

        # bound parameters
        self.plan_bnd = self._compute_plan_range()

    def analyze_ntt(self):
        curr_max = self.q
        magnitude = self.q // 2

        storage_bnd = (2**(self.L - 1)) - 1

        reduction_map = [[0,0] for i in range(self.num_layer)]
        layer_max = []
        
        for layer in range(self.num_layer):
            curr_max = curr_max + magnitude

            layer_max.append(curr_max)
            # CT butterfly has the growth of q//2 and range from [-x - k * q//2, x + k * q//2] where k is layer indice
            # if one side need reduction, apply to both
            if curr_max > storage_bnd: 
                reduction_map[layer] = [1,1]
                curr_max = self.q // 2 + magnitude
            else:
                reduction_map[layer] = [0,0]

        return {
        'reduction_map': reduction_map,
        'layer_max' : layer_max
    }

    def analyze_invntt(self):
        curr_max = self.q

        storage_bnd = (2**(self.L - 1)) - 1

        reduction_map = [[0,0] for i in range(self.num_layer)]
        layer_max = []

        for layer in range(self.num_layer):
            new_max = 2 * curr_max
            if new_max > storage_bnd:
                reduction_map[layer] = [1,0]
                curr_max = 2 * (self.q // 2)
            else:
                reduction_map[layer] = [0,0]
                curr_max = new_max
            
            layer_max.append(curr_max)

        return {
        'reduction_map': reduction_map,
        'layer_max' : layer_max
    }
            
        

    def _compute_plan_range(self):
        temp = self.q * (2 ** (self.L + self.plan_alpha))
        plan_ubnd = (2 ** (2 * self.L))  - temp
        plan_lbnd = self.q * (2 ** self.L) - temp
        

        coeff_ubnd_raw = plan_ubnd // self.q
        coeff_lbnd_raw = plan_lbnd // self.q
    
        bit_bnd = 2 ** (self.L - 1) - 1

        coeff_ubnd = min(coeff_ubnd_raw, bit_bnd)
        coeff_lbnd = max(coeff_lbnd_raw, -bit_bnd - 1)
        
        return {
            'plan_ubnd' : plan_ubnd, 
            'plan_lbnd' : plan_lbnd,
            'coeff_ubnd' : coeff_ubnd, 
            'coeff_lbnd' : coeff_lbnd
            }
