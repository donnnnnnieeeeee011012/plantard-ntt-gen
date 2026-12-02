require import AllCore Int IntDiv Ring StdOrder List ZModP Real.
import Ring.IntID IntOrder RField.

from Jasmin require import JWord.


lemma div_pow x n m :  0 <= m <= n => 0 < x => x^n %/ x^m = x^(n - m).
    proof.
move=> le_0mn gt0_x; rewrite eq_sym eqz_div.
      + apply gtr_eqF.
      apply expr_gt0.
      by apply gt0_x.
      +  apply dvdzP.
      exists (x^(n - m)).
      rewrite -exprD_nneg /#.
      + by rewrite -exprD_nneg /#.
  qed.
  
lemma pow_div1 b k :
  0 < k => 0 < b => b^k %/ b = b^(k - 1).
    proof.
    move=> *.
      rewrite -div_pow ?expr1 //#.
  qed.

lemma div_mulr p q m : m %| q => (p * q) %/ m = p * (q %/ m).
proof.
case: (m = 0) => [->>//|nz_m /dvdzE z_mq].
by rewrite {1}(divz_eq q m) z_mq /= mulrCA mulrA mulzK // mulrC.
qed.
    
(* centred/signed  mod+- *)
op smod (a b : int) =
if (b %/ 2 <= a %% b) 
then a %% b - b 
  else a %% b axiomatized by smodE.

lemma smod_bnd a b :
   0< b =>  2 %| b =>
    - b %/ 2 <=  smod a b < b %/ 2 by smt().

lemma smod_congr a b : (smod a b) %% b = a %% b.
    proof.
    rewrite smodE /=.
      case (b %/ 2 <= a %% b); last by rewrite modz_mod.
      rewrite (_: a%%b - b = a %%b + (-1)*b); first by ring.
    print modzMDr.
    by rewrite modzMDr modz_mod.
  qed.
  
theory Plantard32.
from Jasmin require import JWord.
import W16 ALU.

(* Plantard parameter set *)
op L : int = 32. (* Minimum Word Size *)
op q: int.
op qinv : int.
op plan_alpha : int.

op R : int = 2^L.
op R2 : int = 2^(2 * L).

(* Modulus q property and constraint *)
op q_ubnd = 2^(L - plan_alpha - 1).
axiom q_bnd: 0 < q /\ q < q_ubnd.
axiom q_odd: odd q.
axiom q_odd1: 2 %| (q + 1).
lemma q_odd2: 2 %| (q - 1) by smt(q_odd1).

    axiom gt1_q : 1 < q.
    axiom prime_q : prime q.
    axiom coprime_q_R2 : coprime q R2.
    
(* Verify qinv correctness *)
axiom qinv: smod (q * qinv) R2 = 1.

(* plan_alpha lower bound *)
axiom gt0_alpha : 0 < plan_alpha.

axiom gt0_exp: 0 <  L - plan_alpha - 1.

axiom exp_alpha_gt1: 1 < 2^plan_alpha.

op plan_const : int.
axiom plan_const_def : (plan_const * R2) %% q = (-1) %% q.

lemma gt0_R : 0 < R by apply expr_gt0.
lemma gt0_L : 0 < L by rewrite /L.

lemma dvd2R : 2 %| R.
    proof. rewrite /R /=.
      have ->: 2^L =2 * 2^(L-1). rewrite (IntID.exprS 2 (L-1)) //=.
      by rewrite dvdz_mulr.
  qed.

lemma div2_odd_strict (a q : int) :
  0 < q => 2 %| (q + 1) => a <= q %/ 2 => a <> q %/ 2 => a < q %/ 2.
proof.
move=> gt0_q q_odd le_a neq_a.
  apply ltr_def.
split.
  + by smt().
+ by smt().
qed.
  
(* smod further lemma*)
lemma smod_div a : smod (a * R) (R2) %/ R = smod a R.
    proof.
     have -> : R2 = R^2. by rewrite /R2.
     rewrite !smodE expr2 !(div_mulr _ _ _ dvd2R).  
     rewrite -mulz_modl; first by apply gt0_R.
     case (R * (R %/ 2) <= a %% R * R).
    - move=> ge_con.  have cond: R %/ 2 <= a %% R.
      + rewrite -(ler_pmul2r R) //.
      by rewrite -Ring.IntID.mulNr -Ring.IntID.mulrDl mulrC cond /=  mulKz //.
    rewrite mulrC => H.
    by have -> : !(R %/ 2 <= a %% R); smt(ler_wpmul2r gt0_R).
  qed.

  
lemma inrange a :  0 <= a < R %/ 2 => a %% R = a by smt().
  lemma outrange a :  - R%/2 <= a < 0 => a %% R = R + a.
      proof.
      move=> [#] lbnd ubnd.
      have H: 0 <= R + a < R by smt(gt0_R).
        rewrite -(modz_small (R + a) R).
        - have ->: `|R| = R by smt().
        exact H.
        rewrite (_: R + a = 1 * R + a); first by ring.
       by rewrite -modzDml.
    qed.

(* plantard reduction from paper "Yet..." where a is product*)
op PLAN_REDC (a : int) : int = 
let p = ((smod (a * qinv) R2) %/ R + 2^plan_alpha) * q  in
  p %/ R.

(* Assuming ab is product with precomputed multipler of qinv *)
op PLAN_MULRED (ab : int) : int = 
  let p = ((smod ab R2) %/ R + 2^plan_alpha) * q in
  p %/ R.

(* equivelance proof *)
lemma PLAN_MULRED_eq (a : int) : PLAN_REDC a = PLAN_MULRED (a * qinv)
by rewrite /PLAN_REDC /PLAN_MULRED.

(* no smt might not work in compiler*)
lemma Plan_corr (a : int) :
    q * R - q * 2^(L + plan_alpha)<= a < R2 - q*2^(L + plan_alpha) =>
    q < 2^(L - plan_alpha-1) =>
    -(q + 1)%/2 <= PLAN_REDC a <= q%/2 /\ PLAN_REDC a %% q = a * plan_const%% q.
proof.
    move => [#] lbnd ubnd [#] qbnd.
    have k_bnd : -(q+1)%/2 <= PLAN_REDC a <= q%/2.
  + rewrite /PLAN_REDC /=.
(* bound for p1 = smod (a * qinv) R2 *)
  have smod_bnd: -R2%/2 <= smod (a * qinv) R2 < R2%/2.
  -by apply smod_bnd.
  have p1_bnd: -R%/2 <= smod (a * qinv) R2 %/ R < R%/2.
  - rewrite /R2 /R (_:2^(2*L) %/ 2 = 2^L * (2^L %/ 2)) in smod_bnd.
  + rewrite (_: 2 * L = L + L); first by ring.
  - rewrite exprD_nneg; by apply gt0_L.
(* working on two sides separately *)
  have [lower upper]: -2^L * (2^L %/ 2) <= smod (a * qinv) (2^(2*L)) < 2^L * (2^L %/ 2) by apply smod_bnd.
  split.
+ (* lower side *)
  have eq_lower : - 2 ^ L * (2 ^ L %/ 2) %/2 ^ L = -(2^L %/ 2). by ring.
  rewrite /R /R2.
  have : -2^L * (2^L %/ 2) %/ 2^L <= smod (a * qinv) (2^(2*L)) %/ 2^L.
  apply (leq_div2r (2^L) (-2^L * (2^L %/ 2)) (smod (a * qinv) (2^(2*L)))).
  by apply lower.
  by rewrite /L /#.
  by rewrite eq_lower.
+ (* upper side *)
  have eq_upper: 2^L * (2^L %/ 2) %/ 2^L = 2^L %/ 2 by ring.
  rewrite /R /R2.
 move=> _.
rewrite ltz_divLR.
  by rewrite /L /#.
  have ->: (2^L %/ 2) * 2^L = 2^L * (2^L %/ 2) by ring.
  by apply upper.
  pose p1 :=  smod (a * qinv) R2 %/ R.

  (* shift bound after plus 2 ^ \alpha *)
  have shift_bnd: 2^plan_alpha - R%/2 <= p1 + 2^plan_alpha < 2^plan_alpha + R%/2.
  + rewrite /p1.
  have [p1_lower p1_upper] := p1_bnd.
  split; by rewrite /#.

(* multiplication bound after multiply q *)
  have mult_bnd: (2^plan_alpha - R%/2) * q <= (p1 + 2^plan_alpha) * q < (2^plan_alpha + R%/2) * q.
  have [shift_lower shift_higher] := shift_bnd.
  split.
  apply ler_wpmul2r. apply ltrW.
  have [gt0_q q_upper] := q_bnd.
by apply gt0_q.
  exact shift_lower.
move => _.
  apply ltr_pmul2r.
  have [gt0_q q_upper] := q_bnd.
  by apply gt0_q.
  by rewrite /L /#.

  (* divide bnd by R *)
  have final_bnd: (2^plan_alpha - R%/2) * q %/ R <= (p1 + 2^plan_alpha) * q %/ R /\
(p1 + 2^plan_alpha) * q %/ R <= (2^plan_alpha + R%/2) * q %/ R.
  + have [mult_lower mult_upper] := mult_bnd.
  split.
  - by apply leq_div2r.
apply (leq_div2r R).
  by apply ltrW; apply mult_upper. by apply gt0_R.
  have [final_lower final_upper] := final_bnd.

split.
(* lower bound *)
  have key_lower :  - (q+1) %/ 2 <= (2^plan_alpha - R%/2) * q %/ R.
  have [gt0_q q_upper] := q_bnd.
  rewrite mulrBl /R pow_div1 /=. by rewrite gt0_L.
  by trivial.
  have -> : (2 ^ plan_alpha * q - 2 ^ (L - 1) * q) %/ 2 ^ L =(2 ^ plan_alpha * q - 2 ^ (L - 1) * q) %/ (2 ^ (L - 1)* 2 ^ 1).
  by ring.
  rewrite divz_mul. by apply ltrW; apply expr_gt0.
  simplify.
rewrite (_: 2 ^ plan_alpha * q - 2 ^ (L - 1) * q = 
  2 ^ plan_alpha * q + (- q) * 2 ^ (L - 1)); first by ring.
  rewrite divzMDr.
  + by apply gtr_eqF.

  have small_div: 2 ^ plan_alpha * q %/ 2 ^ (L - 1) = 0.
  apply divz_small.
  split.
  +  by apply mulr_ge0; [apply expr_ge0 | apply ltrW].
  + rewrite mulrC.
  move=> _.
  rewrite ger0_norm. by apply ltrW; apply expr_gt0.
  rewrite mulrC.
  have: 2 ^ plan_alpha * q < 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1).
  rewrite ltr_pmul2l.
  by apply expr_gt0.
  exact qbnd.
  have -> : 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1) =  2 ^ ((L - plan_alpha - 1) + plan_alpha).
  rewrite -exprD_nneg.
  + by apply ltrW; apply gt0_alpha.
  + by apply ltrW; apply gt0_exp.
have ->: plan_alpha + (L - plan_alpha - 1) = L - plan_alpha - 1 + plan_alpha.
  by ring.
  by trivial.
  simplify.
  have -> : L - plan_alpha - 1 + plan_alpha = L - 1.
  by ring.
  by trivial.
  rewrite small_div /=.
  rewrite -ler_opp2 /=.
  rewrite lez_NdivNRL. by trivial.
  have ->: (q + 1) %/ 2 * 2 = q + 1.
  rewrite -(dvdz_eq 2 (q+1)).
  by apply q_odd1.
  rewrite -subr_ge0 /=.
  have -> : q + 1 - q = 1. by ring.
  by trivial.
  apply (ler_trans ((2 ^ plan_alpha - R %/ 2) * q %/ R)).
+ by apply key_lower.
+ by apply final_lower.
move=> plan_lower.

  (* upper bound *)
  have key_upper :  (2 ^ plan_alpha + R %/ 2) * q %/ R <= q %/ 2.
  have [gt0_q q_upper] := q_bnd.
  rewrite mulrDl /R pow_div1 /=. by rewrite gt0_L.
  by trivial.
  have -> : (2 ^ plan_alpha * q + 2 ^ (L - 1) * q) %/ 2 ^ L = (2 ^ plan_alpha * q + 2 ^ (L - 1) * q) %/ (2 ^ (L - 1)* 2 ^ 1).
  by ring.
  rewrite divz_mul. by apply ltrW; apply expr_gt0.
  simplify.
rewrite (_: 2 ^ (L - 1) * q = q * 2 ^ (L - 1)); first by ring.
  rewrite divzMDr.
  + by apply gtr_eqF.
  have small_div: 2 ^ plan_alpha * q %/ 2 ^ (L - 1) = 0.
  apply divz_small.
  split.
  +  by apply mulr_ge0; [apply expr_ge0 | apply ltrW].
  + rewrite mulrC.
  move=> _.
  rewrite ger0_norm. by apply ltrW; apply expr_gt0.
  rewrite mulrC.
  have: 2 ^ plan_alpha * q < 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1).
  rewrite ltr_pmul2l.
  by apply expr_gt0.
  exact qbnd.
  have -> : 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1) =  2 ^ ((L - plan_alpha - 1) + plan_alpha).
  rewrite -exprD_nneg.
  + by apply ltrW; apply gt0_alpha.
  + by apply ltrW; apply gt0_exp.
have ->: plan_alpha + (L - plan_alpha - 1) = L - plan_alpha - 1 + plan_alpha.
  by ring.
  by trivial.
  have -> : L - plan_alpha - 1 + plan_alpha = L - 1.
  by ring.
  by trivial.
  rewrite small_div /=. by [].
  apply (ler_trans ((2 ^ plan_alpha + R %/ 2) * q %/ R)).
+ exact final_upper.
  + exact key_upper.
  split.
exact k_bnd.

  (* Congurence proof *)
  + rewrite /PLAN_REDC /=.

  pose p := smod (a * qinv) R2.
  pose p1 := p %/ R.
  pose p0 := p %% R.


  have pq_a_cong: (p * q - a) %% R2 = 0.
  have p_def: p %% R2 = (a * qinv) %% R2.
  by rewrite /p smod_congr.
  rewrite -modzBm.
  rewrite mulrC -modzMmr p_def modzMmr mulrC.
  have -> : a * qinv * q %% R2 = a * (qinv * q) %% R2.
  have -> :  a * qinv * q =  a * (qinv * q).
  by ring.
  by [].
  have qinv_eq: (qinv * q) %% R2 = 1 %% R2.
  rewrite mulrC.
  rewrite -smod_congr qinv.
  by trivial.
  rewrite -(modzMmr a (qinv * q) R2).
  rewrite qinv_eq.
  have ->: 1 %% R2 = 1.
  - by rewrite modz_small // /R2 expr_gt0.
  simplify; by trivial.
  have pq_a_div : R2 %| (p * q - a).
 by rewrite dvdzE.
  pose k := (p * q - a) %/ R2.
  have pq_form: p * q - a = k * R2.
  rewrite /k divzK; first by apply pq_a_div.
  by trivial.
  have: (k * R2) %% q = (p * q - a) %% q.
  + by rewrite pq_form.
move=> k_eqv.
  have h_pq_zero: (p * q - a) %% q = (-a) %% q.
  + rewrite (_: p * q - a = p * q + (-a)); first by ring.
  by rewrite modzMDl.
  have k_congr: (k * R2) %% q = (-a) %% q.
  + by rewrite k_eqv h_pq_zero.

  have core_div_small: 0 < q * 2^(L+plan_alpha) - p0 * q + a < R2.

  have p0_bnd : 0 <= p0 < R.
  rewrite /p0.
  have := mem_range_mod p R _.
  by apply gtr_eqF; apply gt0_R.
  rewrite ger0_norm; first by apply ltrW; apply gt0_R.
  rewrite /p0 mem_range.
  by trivial.

  case: (0 < a) => [a_nonneg | a_neg].
  - split.
  + have pos_a_expand:  q * 2^(L + plan_alpha) - p0 * q <= q * 2^(L + plan_alpha) - p0 * q + a.
  by smt().
  have step2: 0 < q * 2^(L + plan_alpha) - p0 * q.
  have: p0 * q < R * q.
  + have [p0_lower p0_upper]: 0 <= p0 < R by exact p0_bnd.
  rewrite ltr_pmul2r.
  have [gt0_q q_upper] := q_bnd.
  exact gt0_q. exact p0_upper.
move=> p0q_bound.
  have -> : q * 2 ^ (L + plan_alpha) - p0 * q =  q *  (2^(L+plan_alpha) - p0) by ring.
  have: 0 < 2^(L + plan_alpha) - p0 .
  have [p0_lower p0_upper]: 0 <= p0 < R by exact p0_bnd.
  have -> : 2^(L + plan_alpha) = 2^L * 2^plan_alpha.
  + rewrite -exprD_nneg; smt(gt0_L gt0_alpha).
  have: 1 < 2^plan_alpha. by apply exp_alpha_gt1.
move=> alpha_gt1.
  have:  2^L * 1 < 2^L * 2^plan_alpha.
  - rewrite ltr_pmul2l. by apply expr_gt0. exact alpha_gt1.
simplify.
move=> L_bnd.
rewrite /R in p0_upper.
  have p0_l: p0 < 2^L * 2^plan_alpha.
- apply (ltr_trans (2^L)). exact p0_upper. exact L_bnd.
  rewrite subr_gt0. exact p0_l.
move=>  eqp0_lbnd.
  have [gt0_q _]: 0 < q /\ q < 2^(L - plan_alpha - 1) by exact q_bnd.
  apply mulr_gt0.
  - exact gt0_q.
  - exact eqp0_lbnd.
  apply (ltr_le_trans (q * 2^(L + plan_alpha) - p0 * q)).
  exact step2. exact pos_a_expand.
move=> apos_lbnd.
  + have : q * 2 ^ (L + plan_alpha) - p0 * q + a <=  q * 2 ^ (L + plan_alpha) + a.
  have: 0 <= p0 * q.
  - have [p0_lower _]: 0 <= p0 < R by exact p0_bnd.
  have [gt0_q _]: 0 < q /\ q < 2^(L - plan_alpha - 1) by exact q_bnd.
  apply mulr_ge0. exact p0_lower.
  by apply ltrW.
move=> p0q_nonneg.
have: -p0 * q <= 0 by smt().
  smt().
move=> conv_bnd.
  have : q * 2 ^ (L + plan_alpha) + a < R2.
  move: ubnd.
  rewrite ltr_subr_addr addrC.
  by trivial.
move=> upper_a.
  apply (ler_lt_trans (q * 2^(L + plan_alpha) + a)). exact conv_bnd.
  exact upper_a.

have a_nonpos: a <= 0 by smt().
  - split.
  + have a_lower: q * R - q * 2^(L + plan_alpha) <= a by exact lbnd.
have:  q * 2^(L + plan_alpha) - p0 * q + (q * R - q * 2^(L + plan_alpha)) <= q * 2^(L + plan_alpha) - p0 * q + a.
  smt().
  have ->: q * 2^(L + plan_alpha) - p0 * q + (q * R - q * 2^(L + plan_alpha)) = q * R - p0 * q by ring.
  have ->: q * R - p0 * q = q * (R - p0) by ring.
move=> lower_bound.
  have: 0 < q * (R - p0).
  - have [p0_lower p0_upper]: 0 <= p0 < R by exact p0_bnd.
  have: 0 < R - p0.
  + rewrite subr_gt0.
  exact p0_upper.
move=> R_p0_pos.
  apply mulr_gt0.
  + smt(q_bnd).
  exact R_p0_pos.
move=> qR_p0_pos.
  apply (ltr_le_trans (q * (R - p0)) 0 ( q * 2 ^ (L + plan_alpha) - p0 * q + a)).
  - exact qR_p0_pos.
  - exact lower_bound.

move=> lower_a.
  + have upper_expand: q * 2^(L + plan_alpha) - p0 * q + a <= q * 2^(L + plan_alpha) + a.
  - have p0q_nonneg: 0 <= p0 * q.
  + apply mulr_ge0.
  have [p0_lower _]:= p0_bnd; exact p0_lower.
  have [gt0_q _]:= q_bnd; by apply ltrW.
  rewrite !ler_add2r.
have: q * 2^(L + plan_alpha) - p0 * q = q * 2^(L + plan_alpha) + (-p0) * q by ring.
move=> ->.
  have ->: q * 2^(L + plan_alpha) =  q * 2^(L + plan_alpha) + 0 by ring.
have ->: q * 2^(L + plan_alpha) + 0 + (-p0) * q = q * 2^(L + plan_alpha) + (-p0) * q by ring.
  rewrite (ler_add2l (q * 2 ^ (L + plan_alpha)) ((-p0) * q) 0).
print  oppr_le0.

  - have -> : (-p0) * q = -(p0 * q) by ring.
  by rewrite oppr_le0.
  have upper_a: q * 2^(L + plan_alpha) + a < R2.
  have a_upper: a < R2 - q * 2^(L + plan_alpha) by exact ubnd.
  by rewrite ltr_subr_addr addrC in a_upper.
  apply (ler_lt_trans (q * 2^(L + plan_alpha) + a)).
  exact upper_expand.
  exact upper_a.
  have lhs_eq_k: (p1 + 2^plan_alpha) * q %/ R = k.
  rewrite /k.

  have-> : (p * q - a) %/ R2 =  ((p * q - a) + (q * 2 ^ (L + plan_alpha) - p0 * q + a)) %/ R2.
  have small_div: (q * 2^(L + plan_alpha) - p0 * q + a) %/ R2 = 0.
  apply divz_small.
  have [lower upper]: 0 < q * 2^(L + plan_alpha) - p0 * q + a < R2 by exact core_div_small.
  split.
  - by apply ltrW.
  - rewrite ger0_norm.
  + by apply ltrW.
move=> _.
  exact upper.

rewrite pq_form.
rewrite divzMDl.
  apply gtr_eqF.
  rewrite /R2.
  apply expr_gt0.
  by [].
  rewrite small_div /=.
  by rewrite mulzK.
  have -> : (p * q - a + (q * 2 ^ (L + plan_alpha) - p0 * q + a)) %/ R2 = (p * q - a + q * 2 ^ (L + plan_alpha) - p0 * q + a) %/ R2 by smt().
  have -> : (p * q - a + q * 2 ^ (L + plan_alpha) - p0 * q + a) = (p * q + q * 2 ^ (L + plan_alpha) - p0 * q) by smt().
  have -> : (p * q + q * 2 ^ (L + plan_alpha) - p0 * q) %/ R2 = (p + 2 ^ (L + plan_alpha) - p0) * q %/ R2 by smt().
  have p_def : p = p1 * R + p0.
  rewrite /p1 /p0 -divz_eq.
  by trivial.
  rewrite p_def.
  have -> : (p1 * R + p0 + 2 ^ (L + plan_alpha) - p0) = (p1 * R + 2 ^ (L + plan_alpha)) by ring.
  rewrite /R2 /R.
  have -> : 2 ^ (L + plan_alpha) = 2 ^ L * 2^plan_alpha.
  rewrite exprD_nneg.
  by apply ltrW; apply gt0_L.
  by apply ltrW; apply gt0_alpha.
  by trivial.
  have -> : (p1 * 2 ^ L + 2 ^ L * 2 ^ plan_alpha) * q %/ 2 ^ (2 * L) = (p1 +  2 ^ plan_alpha) * q * 2^L %/ 2 ^ (2 * L) by smt().
have ->: 2^(2 * L) = 2^L * 2^L.
- rewrite -exprD_nneg.
  + by apply ltrW; apply gt0_L.
  + by apply ltrW; apply gt0_L.
  by ring.
  rewrite  divz_mulp.
  by apply expr_gt0.
  by apply expr_gt0.
  rewrite mulzK.
  - by apply gtr_eqF; apply expr_gt0.
  by trivial.
  rewrite lhs_eq_k.

  have a_planconst_cong: a * plan_const * R2 %% q = (-a) %% q.
- have ->: a * plan_const * R2 = a * (plan_const * R2) by ring.
  by rewrite -modzMmr  plan_const_def modzMmr mulrN1.

  have Hcong: k * R2 %% q = (a * plan_const * R2) %% q.
  by rewrite k_congr a_planconst_cong.

  have Hrem: k %% q = (a * plan_const) %% q.
  apply (eqmZI q k (a * plan_const) R2).
  + apply gt1_q.
  apply coprime_q_R2.

  have -> : R2 * k %% q = k * R2 %% q.
  have -> : R2 * k = k * R2 by ring.
  by trivial.

  have -> : R2 * (a * plan_const) %% q = a * plan_const * R2 %% q.
  have ->: R2 * (a * plan_const) = a * plan_const * R2 by ring.
  by trivial.
  exact Hcong.
exact Hrem.
qed.

lemma plan_mulred_bnd (a : int) :
    -(q + 1) %/ 2 <= PLAN_MULRED a <= q %/ 2.
proof.
  have qbnd : q < 2^(L - plan_alpha - 1) by have := q_bnd; smt().
  rewrite /PLAN_MULRED /=.
  have smod_bnd: -R2%/2 <= smod a R2 < R2%/2.
  - by apply smod_bnd.
  have p1_bnd: -R%/2 <= smod a R2 %/ R < R%/2.
  - rewrite /R2 /R (_:2^(2*L) %/ 2 = 2^L * (2^L %/ 2)) in smod_bnd.
  + rewrite (_: 2 * L = L + L); first by ring.
  - rewrite exprD_nneg; by apply gt0_L.
  have [lower upper]: -2^L * (2^L %/ 2) <= smod a (2^(2*L)) < 2^L * (2^L %/ 2) by apply smod_bnd.
  split.
  + have eq_lower : - 2 ^ L * (2 ^ L %/ 2) %/2 ^ L = -(2^L %/ 2). by ring.
    rewrite /R /R2.
    have : -2^L * (2^L %/ 2) %/ 2^L <= smod a (2^(2*L)) %/ 2^L.
    apply (leq_div2r (2^L) (-2^L * (2^L %/ 2)) (smod a (2^(2*L)))).
    by apply lower.
    by rewrite /L /#.
    by rewrite eq_lower.
  + have eq_upper: 2^L * (2^L %/ 2) %/ 2^L = 2^L %/ 2 by ring.
    rewrite /R /R2.
    move=> _.
    rewrite ltz_divLR.
    by rewrite /L /#.
    have ->: (2^L %/ 2) * 2^L = 2^L * (2^L %/ 2) by ring.
    by apply upper.
  pose p1 := smod a R2 %/ R.
  have shift_bnd: 2^plan_alpha - R%/2 <= p1 + 2^plan_alpha < 2^plan_alpha + R%/2.
  + rewrite /p1.
    have [p1_lower p1_upper] := p1_bnd.
    split; by rewrite /#.
  have mult_bnd: (2^plan_alpha - R%/2) * q <= (p1 + 2^plan_alpha) * q < (2^plan_alpha + R%/2) * q.
    have [shift_lower shift_higher] := shift_bnd.
    split.
    apply ler_wpmul2r. apply ltrW.
    have [gt0_q q_upper] := q_bnd.
    by apply gt0_q.
    exact shift_lower.
    move => _.
    apply ltr_pmul2r.
    have [gt0_q q_upper] := q_bnd.
    by apply gt0_q.
    by rewrite /L /#.
  have final_bnd: (2^plan_alpha - R%/2) * q %/ R <= (p1 + 2^plan_alpha) * q %/ R /\
    (p1 + 2^plan_alpha) * q %/ R <= (2^plan_alpha + R%/2) * q %/ R.
  + have [mult_lower mult_upper] := mult_bnd.
    split.
    - by apply leq_div2r.
    apply (leq_div2r R).
    by apply ltrW; apply mult_upper. by apply gt0_R.
  have [final_lower final_upper] := final_bnd.
  split.
  (* lower bound *)
  have key_lower : -(q+1) %/ 2 <= (2^plan_alpha - R%/2) * q %/ R.
    have [gt0_q q_upper] := q_bnd.
    rewrite mulrBl /R pow_div1 /=. by rewrite gt0_L.
    by trivial.
    have -> : (2 ^ plan_alpha * q - 2 ^ (L - 1) * q) %/ 2 ^ L = (2 ^ plan_alpha * q - 2 ^ (L - 1) * q) %/ (2 ^ (L - 1) * 2 ^ 1).
    by ring.
    rewrite divz_mul. by apply ltrW; apply expr_gt0.
    simplify.
    rewrite (_: 2 ^ plan_alpha * q - 2 ^ (L - 1) * q =
      2 ^ plan_alpha * q + (- q) * 2 ^ (L - 1)); first by ring.
    rewrite divzMDr.
    + by apply gtr_eqF.
    have small_div: 2 ^ plan_alpha * q %/ 2 ^ (L - 1) = 0.
      apply divz_small.
      split.
      + by apply mulr_ge0; [apply expr_ge0 | apply ltrW].
      + rewrite mulrC.
        move=> _.
        rewrite ger0_norm. by apply ltrW; apply expr_gt0.
        rewrite mulrC.
        have: 2 ^ plan_alpha * q < 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1).
          rewrite ltr_pmul2l.
          by apply expr_gt0.
          exact qbnd.
        have -> : 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1) = 2 ^ ((L - plan_alpha - 1) + plan_alpha).
          rewrite -exprD_nneg.
          + by apply ltrW; apply gt0_alpha.
          + by apply ltrW; apply gt0_exp.
          have ->: plan_alpha + (L - plan_alpha - 1) = L - plan_alpha - 1 + plan_alpha.
          by ring.
          by trivial.
        simplify.
        have -> : L - plan_alpha - 1 + plan_alpha = L - 1.
        by ring.
        by trivial.
    rewrite small_div /=.
    rewrite -ler_opp2 /=.
    rewrite lez_NdivNRL. by trivial.
    have ->: (q + 1) %/ 2 * 2 = q + 1.
      rewrite -(dvdz_eq 2 (q+1)).
      by apply q_odd1.
    rewrite -subr_ge0 /=.
    have -> : q + 1 - q = 1. by ring.
    by trivial.
  apply (ler_trans ((2 ^ plan_alpha - R %/ 2) * q %/ R)).
  + by apply key_lower.
  + by apply final_lower.
  move=> plan_lower.
  (* upper bound *)
  have key_upper : (2 ^ plan_alpha + R %/ 2) * q %/ R <= q %/ 2.
    have [gt0_q q_upper] := q_bnd.
    rewrite mulrDl /R pow_div1 /=. by rewrite gt0_L.
    by trivial.
    have -> : (2 ^ plan_alpha * q + 2 ^ (L - 1) * q) %/ 2 ^ L = (2 ^ plan_alpha * q + 2 ^ (L - 1) * q) %/ (2 ^ (L - 1) * 2 ^ 1).
    by ring.
    rewrite divz_mul. by apply ltrW; apply expr_gt0.
    simplify.
    rewrite (_: 2 ^ (L - 1) * q = q * 2 ^ (L - 1)); first by ring.
    rewrite divzMDr.
    + by apply gtr_eqF.
    have small_div: 2 ^ plan_alpha * q %/ 2 ^ (L - 1) = 0.
      apply divz_small.
      split.
      + by apply mulr_ge0; [apply expr_ge0 | apply ltrW].
      + rewrite mulrC.
        move=> _.
        rewrite ger0_norm. by apply ltrW; apply expr_gt0.
        rewrite mulrC.
        have: 2 ^ plan_alpha * q < 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1).
          rewrite ltr_pmul2l.
          by apply expr_gt0.
          exact qbnd.
        have -> : 2 ^ plan_alpha * 2 ^ (L - plan_alpha - 1) = 2 ^ ((L - plan_alpha - 1) + plan_alpha).
          rewrite -exprD_nneg.
          + by apply ltrW; apply gt0_alpha.
          + by apply ltrW; apply gt0_exp.
          have ->: plan_alpha + (L - plan_alpha - 1) = L - plan_alpha - 1 + plan_alpha.
          by ring.
          by trivial.
        have -> : L - plan_alpha - 1 + plan_alpha = L - 1.
        by ring.
        by trivial.
    rewrite small_div /=. by [].
  apply (ler_trans ((2 ^ plan_alpha + R %/ 2) * q %/ R)).
  + exact final_upper.
  + exact key_upper.
qed.
end Plantard32.
