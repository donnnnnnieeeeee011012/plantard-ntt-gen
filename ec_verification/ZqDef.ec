require import AllCore IntDiv.
require import ZModP.

op q : int = 3329 axiomatized by qE.
axiom prime_q : prime q.

clone import ZModField as Zq with 
  op p <- q
  rename "zmod" as "Fq"
  rename "ZModp" as "Zq"
  proof prime_p by apply prime_q.
