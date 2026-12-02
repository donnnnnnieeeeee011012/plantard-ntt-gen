q = 5218248641
from sympy import primitive_root
g = primitive_root(q)
print(f"primitive root g = {g}")

omega = pow(g, (q-1)//64, q)
print(f"omega = {omega}")
print(f"omega^32 mod q = {pow(omega, 32, q)}")  # should be q-1
print(f"omega^16 mod q = {pow(omega, 16, q)}")  # should not be 1