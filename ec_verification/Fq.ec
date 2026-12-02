require import AllCore List IntDiv CoreMap.
require ZModP.
from Jasmin require import JWord JModel.
require import W16extra.
require import Plantard16.
require import Jntt.
require import ZqDef.  

theory Fq.

op L : int = 16.
op qinv : int = 1806234369.
op R : int = 2 ^ L.
op R2 : int = 2^(2 * L).
op plan_alpha : int = 3.
axiom coprime_q_R2 : coprime q R2.

clone import Plantard16 with
op L <- L,
op q <- q,
op plan_alpha <- plan_alpha,
op qinv <- qinv,
op plan_const <- 1400
proof *.
realize q_bnd by rewrite qE /q_ubnd /=.
realize q_odd by rewrite qE oddP.
realize q_odd1 by rewrite qE.
realize gt1_q by rewrite qE.
realize prime_q by apply prime_q.
realize coprime_q_R2 by apply coprime_q_R2.
realize qinv by rewrite /q /smod /R2 /=.
realize gt0_alpha by done.
realize gt0_exp by done.
realize exp_alpha_gt1 by done.
realize plan_const_def by rewrite qE.

lemma smod_W16 a:
  smod a W16.modulus = W16.smod (a %% W16.modulus)
  by rewrite smodE /W16.smod /=.

lemma smod_W32 a:
  smod a W32.modulus = W32.smod (a %% W32.modulus)
    by rewrite smodE /W32.smod /=.
    
lemma aux16_0 x :
  16 <= x < 32 =>
   (W32.of_int 4294901760).[x] = true.
proof.
rewrite of_intwE => />. 
rewrite /int_bit => />.
case (x = 16); first by move =>  -> />. 
move => *;case (x = 17); first by move =>  -> />. 
move => *;case (x = 18); first by move =>  -> />. 
move => *;case (x = 19); first by move =>  -> />. 
move => *;case (x = 20); first by move =>  -> />. 
move => *;case (x = 21); first by move =>  -> />. 
move => *;case (x = 22); first by move =>  -> />. 
move => *;case (x = 23); first by move =>  -> />. 
move => *;case (x = 24); first by move =>  -> />. 
move => *;case (x = 25); first by move =>  -> />. 
move => *;case (x = 26); first by move =>  -> />. 
move => *;case (x = 27); first by move =>  -> />. 
move => *;case (x = 28); first by move =>  -> />. 
move => *;case (x = 29); first by move =>  -> />. 
move => *;case (x = 30); first by move =>  -> />. 
move => *;case (x = 31); first by move =>  -> />. 
by smt().
qed.

lemma aux16_1 x :
  0 <= x < 16 =>
   (W32.of_int 4294901760).[x] = false.
   proof.
rewrite of_intwE => />. 
rewrite /int_bit => />. 
case (x = 0); first by move =>  -> />. 
move => *;case (x = 1); first by move =>  -> />. 
move => *;case (x = 2); first by move =>  -> />. 
move => *;case (x = 3); first by move =>  -> />. 
move => *;case (x = 4); first by move =>  -> />. 
move => *;case (x = 5); first by move =>  -> />. 
move => *;case (x = 6); first by move =>  -> />. 
move => *;case (x = 7); first by move =>  -> />. 
move => *;case (x = 8); first by move =>  -> />. 
move => *;case (x = 9); first by move =>  -> />. 
move => *;case (x = 10); first by move =>  -> />. 
move => *;case (x = 11); first by move =>  -> />. 
move => *;case (x = 12); first by move =>  -> />. 
move => *;case (x = 13); first by move =>  -> />. 
move => *;case (x = 14); first by move =>  -> />. 
move => *;case (x = 15); first by move =>  -> />. 
by smt().
qed.

lemma aux16_2 (a : W32.t) :
  (a `>>>` 16) + (of_int 4294901760)%W32
              = (a `>>>` 16) `|` (of_int 4294901760)%W32.
proof. 
rewrite orw_xpnd.
have -> : (a `>>>` 16) `&` (of_int 4294901760)%W32 = W32.of_int 0.
+ have ? : (0 <= to_uint (a `>>>` 16) < 65536) by 
    rewrite to_uint_shr => />; smt(divz_ge0 ltz_divLR pow2_32 W32.to_uint_cmp).
  apply W32.ext_eq =>  x xbnd.
  case (0 <= x < 16); 1: by move => smallx; rewrite andwE aux16_1 => /> /#.
  move => largex; rewrite /(`>>>`) /of_int /bits2w /= /int2bs /= /mkseq /= !initiE //=. 
  rewrite !(nth_map 0 false _ x (iota_ 0 32)); 1, 2: by smt(size_iota).
  by rewrite !nth_iota //=; smt(W32.get_out).
by ring.
qed.
    
lemma SAR_sem16 (a : W32.t) : a `|>>` W8.of_int 16 = W32.of_int (to_sint a %/ 2^16).
    proof.
      rewrite /(`|>>`) to_sintE /smod sarE.
rewrite W8.of_uintK; apply W32.ext_eq => x x_b; rewrite initiE => />.
case (2147483648 <= to_uint a); last first. (* positive numbers *)
+ move => ab; rewrite W32.of_intwE x_b /= /int_bit /=. 
  rewrite /min  /= get_to_uint /= (modz_small _ 4294967296); 1: smt(W32.to_uint_cmp).
  case (31 < x + 16). (*high bits*)
  + move => hb /=;rewrite pdiv_small; 1: by smt(W32.to_uint_cmp).
    rewrite mod0z /=.
    have -> : to_uint a %/ 65536 %/ 2 ^ x = 0; last by smt(mod0z). 
    apply  (divz_eq0 (to_uint a %/ 65536) (2^x)); 1: by smt(gt0_pow2). 
    split; 1: by smt(divz_ge0 W32.to_uint_cmp).
    have /= ? : 2^15 <= 2^x by  apply StdOrder.IntOrder.ler_weexpn2l=> // /#.
    by smt(leq_div2r).
 move => /= lb.
 have -> : to_uint a %/ 2 ^ (x + 16) = to_uint a %/ 65536 %/ 2 ^ x; last by smt().
 rewrite -pow2_16 {1}(divz_eq (to_uint a) (2^16)) exprD_nneg //; 1: smt().  
 by smt(divmod_mul gt0_pow2). 

move => neg.
      rewrite divzDr //= -pow2_16 -to_uint_shr //=.
rewrite of_intS to_uintK /W32.([-]) /ulift1  aux16_2 orwE /=.
case (31 < x + 16); last by  move => x_tub; rewrite aux16_1 /= /#.
    move => x_tlb; rewrite /min x_tlb aux16_0 /=; 1: by smt().
rewrite get_to_uint => />.
by smt(W32.to_uint_cmp pow2_32).
qed.

(* Plantard Multiplication Reduction implementation correctness verification *)
lemma plan_mul_corr_h _a _b:
hoare[Jntt.M.plantard_mul_reduce:
      to_sint a = _a /\ to_sint b = _b ==> to_sint res = PLAN_MULRED  (_a * _b)].
proof.
proc; wp; skip => &hr [#] /= H H0.
  rewrite /PLAN_MULRED /= SAR_sem16 SAR_sem16 /=.
rewrite /(`<<`) /sigextu32 /truncateu16 /=.
  rewrite W16.of_sintK -smod_W16 W32.of_uintK W32.of_sintK -smod_W32.
  rewrite H W32.to_sintE W32.to_uintM W32.of_uintK /q /R /R2 /L /= .
have Hbu: to_uint b{hr} %% 4294967296 = to_uint b{hr}.
  rewrite modz_small. by apply W32.to_uint_cmp. by [].
  have Hbmod: to_uint b{hr} = _b %% 4294967296.
  + have := W32.to_sintE b{hr}.
  rewrite H0 /W32.smod /=.
  case (2147483648 <= to_uint b{hr}).
  - move => ? Heq.
  rewrite Heq.
  rewrite (_: to_uint b{hr} - 4294967296 = to_uint b{hr} + (-1) * 4294967296); first by ring.
  rewrite modzMDr modz_small. by apply W32.to_uint_cmp. by [].
move => ? Heq.
  rewrite Heq modz_small; first by apply W32.to_uint_cmp. by[].
  rewrite Hbmod modzMml modzMmr -smod_W32.
  have ->: W32.modulus = 4294967296 by done.
rewrite /plan_alpha.
by smt(smod_bnd).
qed.

lemma plan_mul_ll : islossless  Jntt.M.plantard_mul_reduce by proc; islossless.

lemma plan_mul_corr _a _b :
  phoare [Jntt.M.plantard_mul_reduce :
    W16.to_sint a = _a /\ W32.to_sint b = _b ==> 
    W16.to_sint res = PLAN_MULRED (_a * _b)] = 1%r.
    proof. by conseq plan_mul_ll (plan_mul_corr_h _a _b).
  qed.
end Fq.
