require import AllCore List IntDiv Ring StdOrder BitEncoding Array128 Array256.
require import ZqDef.
import Zq.
require import Fq Jntt Plantard16 W16extra.
import Fq.
require import ZModP Ring Fastexp.
import IntOrder BitReverse JWord.

clone include Fastexp with
  type CR.t <- Fq,
  op CR.zeror <- Zq.zero,
  op CR.oner <- Zq.one,
  op CR.(+) <- Zq.(+),
  op CR.([ - ]) <- Zq.([-]),
  op CR.( * ) <- Zq.( * ),
  op CR.invr  <- Zq.inv,
  op CR.exp  <- Zq.exp,
  op CR.ofint <- ZqField.ofint,
  pred CR.unit  <- Zq.unit
proof *.
realize CR.addrA by apply Zq.ZqRing.addrA.
realize CR.addrC by apply Zq.ZqRing.addrC.
realize CR.add0r by apply Zq.ZqRing.add0r.
realize CR.addNr by apply Zq.ZqRing.addNr.
realize CR.oner_neq0 by apply Zq.ZqRing.oner_neq0.
realize CR.mulrA by apply Zq.ZqRing.mulrA.
realize CR.mulrC by apply Zq.ZqRing.mulrC.
realize CR.mul1r by apply Zq.ZqRing.mul1r.
realize CR.mulrDl by apply Zq.ZqRing.mulrDl.
realize CR.mulVr by apply Zq.ZqRing.mulVr.
realize CR.unitP by apply Zq.ZqRing.unitP.
realize CR.unitout by apply Zq.ZqRing.unitout.


theory NTT_Properties.

op zroot = inFq 17.

lemma unit_zroot :
  zroot <> Zq.zero.
    proof. by rewrite -eq_inFq /q.
qed.

lemma inv_zroot :
  inv zroot = inFq 1175.
proof.
  apply (ZqField.mulIr zroot); [by apply unit_zroot|].
  rewrite ZqField.mulVf; [by apply unit_zroot|].
  by rewrite -inFqM_mod /q.
qed.

lemma exp_zroot_128 :
  Zq.exp zroot 128 = inFq (-1).
proof. by rewrite exp_inFq /= inFq_mod eq_sym inFq_mod /q. qed.

lemma exp_zroot_256 :
  Zq.exp zroot 256 = inFq 1.
proof. by rewrite exp_inFq /= inFq_mod /q. qed.

lemma exp_zroot n :
  Zq.exp zroot n =
  inFq (exp 17 (n %% 256) %% q).
proof. by rewrite -!inFq_mod (exp_mod _ _ _ exp_zroot_256) exp_inFq modz_ge0. qed.

lemma exp_ring z n :
  ZqRing.exp z n = Zq.exp z n.
proof. by rewrite /ZqRing.exp /Zq.exp; case: (n < 0) => //=. qed.

lemma unit_zroot_ring :
  unit zroot.
proof. by exists (inFq 1175); rewrite -inFqM_mod /q. qed.

lemma exp_zroot_128_ring :
  ZqRing.exp zroot 128 = inFq (-1).
proof. by rewrite exp_ring exp_zroot_128. qed.

lemma exp_zroot_256_ring :
  ZqRing.exp zroot 256 = inFq 1.
proof. by rewrite exp_ring exp_zroot_256. qed.

lemma exp_zroot_ring n :
  ZqRing.exp zroot n =
  inFq (exp 17 (n %% 256) %% q).
proof. by rewrite exp_ring exp_zroot. qed.


end NTT_Properties.

import NTT_Properties.

hint simplify expr0.

op lift_array256 (p : W16.t Array256.t) =
  Array256.map (fun x => inFq (W16.to_sint x)) p.

(*** Whether all coefficients between l to u is bounded by c * q ***)
op signed_bound_cxq(coefs : W16.t Array256.t, l u c : int) : bool =
  forall k, l <= k < u => b16 coefs.[k] (c*q).

op hq : int = (q + 1) %/ 2.

op signed_bound_hq(coefs : W16.t Array256.t, l u c : int) : bool =
  forall k, l <= k < u => b16 coefs.[k] (c * hq).



theory NTT_Fq.

import  NTT_Properties.


module NTT = {
 proc ntt(r : Fq Array256.t,  zetas : Fq Array128.t) : Fq Array256.t = {
   var len, start, j, zetasctr;
   var  t, zeta_;

   zetasctr <- 0;
   len <- 128;
   while (2 <= len) {
    start <- 0;
    while(start < 256) {
       zetasctr <- zetasctr + 1;
       zeta_ <- zetas.[zetasctr]; 
       j <- start;
       while (j < start + len) {
         t <- zeta_ * r.[j + len];
         r.[j + len] <- r.[j] + (-t);
         r.[j]       <- r.[j] + t;
         j <- j + 1;
       }
       start <- j + len;
     }
     len <- len %/ 2;
   }     
   return r;
 }

 proc invntt(r : Fq Array256.t, zetas_inv : Fq Array128.t) : Fq Array256.t = {
   var len, start, j, zetasctr;
   var  t, zeta_;

   zetasctr <- 0;
   len <- 2;
   while (len <= 128) {
    start <- 0;
    while(start < 256) {
       zeta_ <- zetas_inv.[zetasctr]; 
       zetasctr <- zetasctr + 1;
       j <- start;
       while (j < start + len) {
        t <- r.[j];
        r.[j]       <- t + r.[j + len];
        r.[j + len] <- t + (-r.[j + len]);
        r.[j + len] <- zeta_ * r.[j + len];
         j <- j + 1;
       }
       start <- j + len;
     }
     len <- len * 2;
   }
   j <- 0;
   while (j < 256) {
     r.[j] <- r.[j] * zetas_inv.[127]; 
     j <- j + 1;
   }    
   return r;
 }
  
 
}.


lemma ntt_spec_ll : islossless NTT.ntt.
proof.
  proc.
sp.
while (   1 <= len /\ len <= 128
       /\ exists l, 0 <= l /\ len = 2^l
       /\ 0 <= zetasctr <= 127
       /\ 2*(zetasctr+1)*len = 256) (len);
  last by auto => />; split; [ by exists 7 | by smt()].
move=> z; wp; sp => *; exists *zetasctr; elim* => zetasctr1 l.
while (   1 <= len /\ len <= 128 /\ 0 <= l /\ len = 2 ^ l
       /\ 0 <= zetasctr1 <= 127
       /\ 0 <= zetasctr <= 127
       /\ 2 * (zetasctr1+ 1) * len = 256
       /\ 2 <= len
       /\ 2* (zetasctr - zetasctr1 ) * len <= 256
       /\ 0 <= start <= 256
       /\ start = 2*(zetasctr - zetasctr1)*len) (256 -start); last first.
+ wp; skip => [#] &m h; split; first by smt().
  move => [#] start zt0; split; first by smt().
  move => [#] ge2576_start h2; split; last by smt().
  do 2! (split; first by smt()).
have gt0_l: 0 < l.
  have /ler_eqVlt [<<- /=|/#]: 0 <= l by move: h2 => [#].
  have: 2 <= len{m} by move: h => [#] *.
  have ->: len{m} = 2^0 by move: h2 => [#] *.
  by rewrite expr0.
exists (l-1); do! split; 1,3,4,5:smt().
+ have ->: len{m} = 2^l by move: h2=> [#].
  by rewrite -{1}(@IntID.subrK l 1) JUtils.powS_minus /#.
move=> *; wp.
while (   0 <= start <= 256
       /\ 1 <= len /\ len <= 128
       /\ start <= j <= start + len
       /\ 0 <= zetasctr <= 127
       /\ 2 * (zetasctr1 + 1) * len = 256
       /\ start = 2*(zetasctr -1 - zetasctr1) * len
  /\ 2 * (zetasctr - zetasctr1 ) * len <= 256) (start + len - j); last first.
+ wp; skip=> /> *; split; first by smt().
  move=> *; split; first by smt().
  move => *; split; last by smt().
  by smt().
by auto=> /> /#.
qed.

lemma invntt_spec_ll : islossless NTT.invntt.
proof.
proc.
sp.
while(0<=j<=256) (256-j); first by move => *; auto => /> /#.
wp.
while (   2 <= len /\ len <= 256
       /\ exists l, 0 <= l /\ len = 2^l
       /\ 0 <= zetasctr <= 128
       /\ zetasctr * len = 128 * (len - 2)) (256-len);
 last by auto => />; split; [exists 1 | smt()].
move => *; wp; sp=> *; move=> *; exists *zetasctr.
elim*=> zetasctr1 l.
while (   1 <= len /\ len <= 128 /\ 0 <= l /\ len = 2 ^ l
       /\ 0 <= zetasctr1 <= 128
       /\ 0 <= zetasctr <= 128
       /\ zetasctr1 * len = 128 * (len - 2)
       /\ 2 * (zetasctr - zetasctr1 ) * len <= 256
       /\ 0 <= start <= 256
       /\ start = 2 * (zetasctr - zetasctr1)*len) (256 -start); last first.
+ wp; skip => [#] &m h.
  split; first by smt().
  move => start zetasctr; split; first by smt().
  move=> ge256_st h2; split; last by smt().
  do 2! (split; first by smt()).
have gt0_l: 0 < l.
  have /ler_eqVlt [<<- /=|/#]: 0 <= l by move: h2 => [#].
  have: 2 <= len{m} by move: h => [#] *.
  have ->: len{m} = 2^0 by move: h2 => [#] *.
  by rewrite expr0.
exists (l+1); do! split; 1,3,4,5:smt().
+ have ->: len{m} = 2^l by move: h2=> [#].
  by rewrite exprS 1:/# mulrC.
move => *; wp.
while (   0 <= start <= 256
       /\ 1 <= len /\ len <= 128  /\ start <= j <= start + len
       /\ 0 <= zetasctr <= 128
       /\ zetasctr1 * len = 128 * (len - 2)
       /\ start = 2 * (zetasctr -1 - zetasctr1) * len
       /\ 2 * (zetasctr - zetasctr1 ) * len <= 256) (start + len - j); last first.
+ wp;skip => *.
  split; first by smt().
  move => *.
  split; first by smt().
  move => *.
  split; last by smt().
  split; first by smt().
  split; first by smt().
  split; first by smt().
  split; first by smt().
  split; first by smt().
  split; first by smt().
  split; last by smt().
  smt().
by auto=> /> /#.
qed.

op scale127 = inFq (-26).

op array128_plan (p : Fq Array128.t) : W32.t Array128.t =
  Array128.map (fun x => W32.of_int(smod (asint x * (-R2) %% q * qinv) R2)) p.

op zetas : Fq Array128.t = 
  Array128.init (fun k => Zq.exp zroot (bsrev 8 (k * 2))).

print Array128.of_list.
lemma zetasE:
 zetas = Array128.of_list witness
          [inFq 1;
 (*l0*)    inFq 1729;
 (*l1_L*)  inFq 2580;
 (*l1_R*)  inFq 3289;
 (*l2_L*)  inFq 2642; inFq 630;
 (*l2_R*)  inFq 1897; inFq 848;
 (*l3_L*)  inFq 1062; inFq 1919; inFq 193; inFq 797;
 (*l3_R*)  inFq 2786; inFq 3260; inFq 569; inFq 1746;
 (*l4_L*)  inFq 296; inFq 2447; inFq 1339; inFq 1476; inFq 3046; inFq 56; inFq 2240; inFq 1333;
 (*l4_R*)  inFq 1426; inFq 2094; inFq 535; inFq 2882; inFq 2393; inFq 2879; inFq 1974; inFq 821;
 (*l5_L*)  inFq 289; inFq 331; inFq 3253; inFq 1756; inFq 1197; inFq 2304; inFq 2277; inFq 2055; inFq 650; inFq 1977; inFq 2513; inFq 632; inFq 2865; inFq 33; inFq 1320; inFq 1915;
 (*l5_R*)  inFq 2319; inFq 1435; inFq 807; inFq 452; inFq 1438; inFq 2868; inFq 1534; inFq 2402; inFq 2647; inFq 2617; inFq 1481; inFq 648; inFq 2474; inFq 3110; inFq 1227; inFq 910;
 (*l6_L*)  inFq 17; inFq 2761; inFq 583; inFq 2649; inFq 1637; inFq 723; inFq 2288; inFq 1100; inFq 1409; inFq 2662; inFq 3281; inFq 233; inFq 756; inFq 2156; inFq 3015; inFq 3050; 
           inFq 1703; inFq 1651; inFq 2789; inFq 1789; inFq 1847; inFq 952; inFq 1461; inFq 2687; inFq 939; inFq 2308; inFq 2437; inFq 2388; inFq 733; inFq 2337; inFq 268; inFq 641;
 (*l6_R*)  inFq 1584; inFq 2298; inFq 2037; inFq 3220; inFq 375; inFq 2549; inFq 2090; inFq 1645; inFq 1063; inFq 319; inFq 2773; inFq 757; inFq 2099; inFq 561; inFq 2466; inFq 2594;
            inFq 2804; inFq 1092; inFq 403; inFq 1026; inFq 1143; inFq 2150; inFq 2775; inFq 886; inFq 1722; inFq 1212; inFq 1874; inFq 1029; inFq 2110; inFq 2935; inFq 885; inFq 2154].
proof.
  apply/Array128.ext_eq => i /mem_range mem_i_range.
  rewrite /zetas -?mem_range //.
  rewrite initiE -?mem_range //; move: mem_i_range.
  rewrite /= -(fastexp_nbitsP 8) ?bsrev_range //.
  rewrite /fastexp_nbits int2bs_bsrev revK /R /Fq.Plantard16.R.
  do 8!(rewrite BS2Int.int2bs_rcons //= foldr_rcons /= /q /=).
  rewrite BS2Int.int2bs0s /= ComRing.mul1r.
  do 128!(rewrite range_ltn //=; move => [->> /=|];
            [by rewrite -!inFqM_mod !inFqK /q|]).
  by rewrite range_geq.
qed.
    
lemma zetas_corr : array128_plan zetas = Jntt.zetas.
    proof.
rewrite zetasE /array128_plan Array128.mapE /R2 /R /L /q /qinv /Jntt.zetas /=.
rewrite -Array128.ext_eq_all /all_eq /= !inFqK /q /smod /=.
by [].
qed.

op zetas_inv : Fq Array128.t =
  let vv = Array128.init (fun k => Zq.exp zroot (- (bsrev 8 (k * 2) + 1))) in
  vv.[127 <- scale127].

lemma zetas_invE: zetas_inv = Array128.of_list witness
 [
(*l0L*) inFq 1175 ; inFq 2444 ; inFq 394 ; inFq 1219 ; inFq 2300 ; inFq 1455; inFq 2117 ; inFq 1607 ; inFq 2443 ; inFq 554 ; inFq 1179 ; inFq 2186; inFq 2303 ; inFq 2926 ; inFq 2237 ; inFq 525 ; inFq 735 ; inFq 863 ; inFq 2768 ; inFq 1230 ; inFq 2572 ; inFq 556 ; inFq 3010 ; inFq 2266 ; inFq 1684 ; inFq 1239 ; inFq 780 ; inFq 2954 ; inFq 109 ; inFq 1292 ; inFq 1031 ; inFq 1745
(*l0R*) ; inFq 2688 ; inFq 3061 ; inFq 992 ; inFq 2596 ; inFq 941 ; inFq 892 ; inFq 1021 ; inFq 2390 ; inFq 642 ; inFq 1868 ; inFq 2377 ; inFq 1482 ; inFq 1540 ; inFq 540 ; inFq 1678 ; inFq 1626 ; inFq 279 ; inFq 314 ; inFq 1173 ; inFq 2573 ; inFq 3096 ; inFq 48 ; inFq 667 ; inFq 1920 ; inFq 2229 ; inFq 1041 ; inFq 2606 ; inFq 1692 ; inFq 680 ; inFq 2746 ; inFq 568 ; inFq 3312
(*l1L*) ; inFq 2419 ; inFq 2102 ; inFq 219 ; inFq 855 ; inFq 2681 ; inFq 1848 ; inFq 712 ; inFq 682 ; inFq 927 ; inFq 1795 ; inFq 461 ; inFq 1891 ; inFq 2877 ; inFq 2522 ; inFq 1894 ; inFq 1010
(*l1R*) ; inFq 1414 ; inFq 2009 ; inFq 3296 ; inFq 464 ; inFq 2697 ; inFq 816 ; inFq 1352 ; inFq 2679 ; inFq 1274 ; inFq 1052 ; inFq 1025 ; inFq 2132 ; inFq 1573 ; inFq 76 ; inFq 2998 ; inFq 3040
(*l2L*) ; inFq 2508 ; inFq 1355 ; inFq 450 ; inFq 936 ; inFq 447 ; inFq 2794 ; inFq 1235 ; inFq 1903
(*l2R*) ; inFq 1996 ; inFq 1089 ; inFq 3273 ; inFq 283 ; inFq 1853 ; inFq 1990 ; inFq 882 ; inFq 3033
(*l3L*) ; inFq 1583 ; inFq 2760 ; inFq 69 ; inFq 543
(*l3R*) ; inFq 2532 ; inFq 3136 ; inFq 1410 ; inFq 2267
(*l4L*) ; inFq 2481 ; inFq 1432
(*l4R*) ; inFq 2699 ; inFq 687
(*l5L*) ; inFq 40
(*l5R*) ; inFq 749
(*l6*)  ; inFq 1600
   ; inFq 3303 ].
 proof.
   apply/Array128.ext_eq; move => i /mem_range mem_i_range.
rewrite /zetas_inv /= Array128.get_set_if /= /scale127 {1 2}/R /=.
   case: (i=127) => E.
by rewrite E initiE //=  -eq_inFq /q /=.
   rewrite initiE /=; first by rewrite -mem_range.
  rewrite -!ZqField.exprV inv_zroot.
  rewrite ZqField.exprS; [by rewrite bsrev_ge0|].
  rewrite -!(fastexp_nbitsP 8) ?bsrev_range //.
  rewrite /fastexp_nbits !int2bs_bsrev !revK /zroot.
  have inFqQ_mod : forall (a : int) , inFq (a * a %% q) = inFq a * inFq a.
  + by move => ?; rewrite -inFqM_mod.
  do 8!(rewrite BS2Int.int2bs_rcons //= foldr_rcons /= -!inFqQ_mod /q /=).
  rewrite BS2Int.int2bs0s /= ComRing.mul1r => {inFqQ_mod}; move: i mem_i_range E.
rewrite /range /=; apply/List.allP.
by rewrite -JUtils.iotaredE /=  -!inFqM_mod /= !inFqK /q /=.
qed.


lemma zetas_inv_neg : forall i, 0 <= i < 127 => 
    zetas_inv.[i] = -zetas.[127 - i].
proof.
move => i hi.
rewrite zetas_invE zetasE.
move: i hi.
move => i; rewrite -mem_range.
move: i.
rewrite /range /=; apply/List.allP.
  rewrite -JUtils.iotaredE /= -!eq_inFq /q /=.
by rewrite !inFqK /q /=.
qed.
          
(*** NTT Scale factor correct ***)
lemma scaleE :
    W32.of_int (smod (asint scale127 * (-R2) %% q * qinv) R2) = W32.of_int (-33544352).
proof.
   rewrite /scale127 inFqK /q /R2 /qinv /smod /= /L //=.
qed.

lemma scale127E :
  scale127 = inv (inFq 128).
proof.
  apply/(ZqRing.mulrI (inFq 128)).
  + by apply/unitE; rewrite -eq_inFq /q.
  rewrite /scale127 -inFqM_mod /q /= eq_sym -ZqRing.unitrE.
  by apply/unitE; rewrite -eq_inFq /q.
qed.

lemma ntt_scale_h (_a : int Array256.t) :
  hoare[Jntt.M.ntt_scale :
    (forall k, 0 <= k < 256 => W16.to_sint rp.[k] = _a.[k])
    ==>
    (forall k, 0 <= k < 256 => 
      W16.to_sint res.[k] = Fq.Plantard16.PLAN_MULRED (_a.[k] * W32.to_sint (W32.of_int (-33544352))))].
proof.
  proc.
  while (0 <= j <= 256 /\
         zeta_ninv = W32.of_int (-33544352) /\
         (forall k, 0 <= k < j => 
           W16.to_sint rp.[k] = Fq.Plantard16.PLAN_MULRED (_a.[k] * W32.to_sint (W32.of_int (-33544352)))) /\
         (forall k, j <= k < 256 => W16.to_sint rp.[k] = _a.[k])).
           sp; wp; ecall (Fq.plan_mul_corr_h (W16.to_sint t) (W32.to_sint zeta_ninv)).
       auto => />. move => /> *.
           do split; 1,2: by smt().
       - smt(Array256.set_eqiE Array256.set_neqiE).
       - smt(Array256.set_eqiE Array256.set_neqiE).
       auto => />.
           smt().
     qed.

lemma ntt_scale_ll : islossless Jntt.M.ntt_scale.
proof.
  proc.
  while (0 <= j <= 256) (256 - j).
  + move => z; wp; call Fq.plan_mul_ll; auto => /> /#.
  + auto => />.
by move => /#.
qed.

lemma ntt_scale_corr (_a : int Array256.t) :
  phoare[Jntt.M.ntt_scale :
    (forall k, 0 <= k < 256 => W16.to_sint rp.[k] = _a.[k])
    ==>
    (forall k, 0 <= k < 256 => 
      W16.to_sint res.[k] = Fq.Plantard16.PLAN_MULRED (_a.[k] * W32.to_sint (W32.of_int (-33544352))))] = 1%r.
proof.
  by conseq ntt_scale_ll (ntt_scale_h _a).
qed.


lemma zetas_enc_strict_bnd (i : int) : 0 <= i < 128 =>
  -2147483648 < smod (asint NTT_Fq.zetas.[i] * (-R2) %% q * qinv) R2 < 2147483648.
proof.
  move => hi.
  have : all (fun j => -2147483648 < smod (asint NTT_Fq.zetas.[j] * (-R2) %% q * qinv) R2 < 2147483648) (iota_ 0 128).
  + rewrite zetasE /R2 /L /q /qinv.
    rewrite -JUtils.iotaredE /= !inFqK /q /smod /=.
    by done.
  rewrite allP => h.
  by apply h; rewrite mem_iota /#.
qed.


equiv ntt_correct_aux :
  NTT.ntt ~ Jntt.M.ntt :
    r{1} = lift_array256 rp{2} /\
    zetas{1} = zetas /\
    signed_bound_cxq rp{2} 0 256 1
    ==>
    res{1} = lift_array256 res{2}.
proof.
  proc;  sp. auto => />.
(* Layer 1 isolated  *)
  unroll{1} 1. rcondt{1} 1.
  - by auto => />.
  inline Jntt.M.ntt_1.
  seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 1 /\
  len{1} = 64 /\
  signed_bound_hq rp{2} 0 256 3
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp0{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 1 /\
  len{1} = 128 /\
  start{1} = 256 /\
  to_uint start{2} = 256 /\
  to_uint k{2} = 1 /\
  zeta_temp{2} = Jntt.zetas /\
  to_uint len{2} = 128 /\
  signed_bound_hq rp0{2} 0 256 3
).

while (
  r{1} = lift_array256 rp0{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 128 /\
  to_uint len{2} = 128 /\
  zeta_temp{2} = Jntt.zetas /\
  start{1} = to_uint start{2} /\
  zetasctr{1} = to_uint k{2} /\
  0 <= start{1} <= 256 /\
  0 <= zetasctr{1} <= 1 /\
  start{1} = 256 * zetasctr{1} /\
    signed_bound_hq rp0{2} 0 256 3 /\
(forall k, start{1} <= k < start{1} + 128 /\ k < 256 => b16 rp0{2}.[k] (1*q)) /\
(forall k, start{1} + 128 <= k < start{1} + 256 /\ k < 256 => b16 rp0{2}.[k] (1*q))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp0{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 128 /\
  to_uint len{2} = 128 /\
  zeta_temp{2} = Jntt.zetas /\
  zetasctr{1} = to_uint k{2} /\
  j{1} = to_uint j{2} /\
  start{1} = to_uint start{2} /\
  j{1} = start{1} + 128 /\
  0 <= start{1} <= 256 /\
  0 <= zetasctr{1} <= 1 /\
  start{1} = 256 * (zetasctr{1} - 1) /\
   signed_bound_hq rp0{2} 0 256 3
); last first.
    wp; skip => />.
move => &1 &2 [#] *.
    do split.
    - by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
    - move => k0 k0_lb.
    have : to_uint j{1} = to_uint start{1} + 128 by smt().
    have : to_uint start{1} = 0 by smt().
by smt().
- by move => k0 k0_lb k0_ub; smt().
- by smt(ultE to_uintD_small).
- by smt(ultE to_uintD_small).
while (
  r{1} = lift_array256 rp0{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 128 /\
  to_uint len{2} = 128 /\
  j{1} = to_uint j{2} /\
  start{1} <= j{1} <= start{1} + 128 /\
  to_uint cmp{2} = start{1} + 128 /\
  start{1} = to_uint start{2} /\
  0 <= start{1} /\ start{1} + 2 * 128 <= 256 /\
    signed_bound_hq rp0{2} 0 256 3 /\
  (forall k, j{1} <= k < start{1} + 128 => b16 rp0{2}.[k] (1*q)) /\
(forall k, j{1} + 128 <= k < start{1} + 256 => b16 rp0{2}.[k] (1*q)) /\
  zeta_{1} = NTT_Fq.zetas.[to_uint k{2}] /\
  zeta_0{2} = Jntt.zetas.[to_uint k{2}] /\
  0 <= to_uint k{2} < 128
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint t{2}) (to_sint zeta_0{2})).
skip.
move => &1 &2 [#] offset_eq t_eq lift_eq zetas_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right zeta_abs zeta_jas k_lb k_ub loop_bnd j_ult_cmp.
split; first by done.
move => _ result result_eq.
    have jlen_eq : to_uint (j{2} + len{2}) = to_uint j{2} + 128.
    by rewrite to_uintD_small; smt().
    have j_bound : 0 <= to_uint j{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j{2} + 128 < 256 by smt().
    do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j{2}); last first.
    + move => neq_j.
case (x = to_uint j{2} + 128); last first.
    + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
rewrite lift_eq.
by rewrite /lift_array256 !mapiE //= !(set_neqiE); smt().
move => eq_jl.
    rewrite eq_jl (set_neqiE); 1,2: smt().
    rewrite (set_eqiE); 1,2: smt().
rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    by auto.
    simplify.
    rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result  <= q %/ 2.
    + rewrite result_eq. apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -2*q <= to_sint rp0{2}.[to_uint j{2}] < 2*q.
+ by move : (signed_bnd  (to_uint j{2}) _); rewrite /signed_bound_cxq /b16; smt().
have bnd_plan : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + by rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite to_sintB_small /=. by move : bnd_rp_j bnd_plan; rewrite qE /#.
    rewrite inFqB. congr. congr.
    by rewrite j_eq.
    rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
congr.
    rewrite -zetas_corr /array128_plan mapiE; first by smt().
    rewrite /=.
    have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2.
    + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
    have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp0{2}.[to_uint j{2} + 128] * smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp0{2}.[to_uint j{2} + 128] * smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv)) %% R2.
    by rewrite -modzMmr smod_congr modzMmr.
rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
    have -> : to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) = (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q)) * qinv by ring.
    rewrite -Fq.Plantard16.PLAN_MULRED_eq.
    have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
    have coeff_bnd : -2*q <= to_sint rp0{2}.[to_uint j{2} + 128] < 2*q.
    + by move: (signed_bnd (to_uint j{2} + 128) _); rewrite /signed_bound_cxq /b16; smt().
    have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).  
    have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
    move : z_bnd coeff_bnd.
    + pose c := to_sint rp0{2}.[to_uint j{2} + 128].
    pose z := asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q.
move => hz hc.
    have hprod_lb : -(2*q) * q <= c * z by case (0 <= c) => ?; smt().
    have hprod_ub : c * z < 2*q * q by case (0 <= c) => ?; smt().
    rewrite /q /R /R2 /L /plan_alpha /=.
    by smt().

have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
    have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q))) = inFq (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q) * 1400).

+ have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
    rewrite !inFqM.
    rewrite inFqM_mod.
   have -> : inFq (to_sint rp0{2}.[to_uint j{2} + 128]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp0{2}.[to_uint j{2} + 128]) *
    inFq (asint NTT_Fq.zetas.[to_uint k{2}]) * (inFq (-R2) * inFq 1400).
    by ring.
  have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
    rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
    rewrite ZqRing.mulr1.
    rewrite asintK.
    rewrite zeta_abs.
    by ring.
  move => eq_j.
    rewrite eq_j set_eqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
rewrite lift_eq.
rewrite /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite -eq_j.
rewrite set_eqiE; 1,2: smt().
    simplify.
    rewrite to_sintD_small.
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -2*q <= to_sint rp0{2}.[to_uint j{2}] < 2*q.
+ by move: (signed_bnd (to_uint j{2}) _); rewrite /signed_bound_cxq /b16; smt().
    by smt(qE).
    rewrite inFqD ZqRing.addrC. congr.
  rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp0{2}.[to_uint j{2} + 128] * smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp0{2}.[to_uint j{2} + 128] * smod (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv)) %% R2.
  by rewrite -modzMmr smod_congr modzMmr.
  rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
have -> : to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q * qinv) = (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd : -2*q <= to_sint rp0{2}.[to_uint j{2} + 128] < 2*q.
+ by move: (signed_bnd (to_uint j{2} + 128) _); rewrite /signed_bound_cxq /b16; smt().
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp0{2}.[to_uint j{2} + 128].
  pose z := asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q.
  move => hz hc.
  have hprod_lb : -(2*q) * q <= c * z by case (0 <= c) => ?; smt().
  have hprod_ub : c * z < 2*q * q by case (0 <= c) => ?; smt().
  rewrite /q /R /R2 /L /plan_alpha /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q))) = inFq (to_sint rp0{2}.[to_uint j{2} + 128] * (asint NTT_Fq.zetas.[to_uint k{2}] * (-R2) %% q) * 1400).
+ have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM.
rewrite inFqM_mod.
have -> : inFq (to_sint rp0{2}.[to_uint j{2} + 128]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp0{2}.[to_uint j{2} + 128]) *
    inFq (asint NTT_Fq.zetas.[to_uint k{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
  rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
rewrite zeta_abs.
    by ring.
    by smt(smodE).
    by auto.
    by auto.
    by auto.
    by rewrite to_uintD_small /=; smt().
    by smt().
    by smt().
    by smt().
    by smt().
    by smt().
    by smt().
    rewrite /signed_bound_cxq => k k_range.
  case (k = to_uint j{2}); first last.
    + move => neq_j.
  case (k = to_uint (j{2} + len{2})); first last.
    + move => neq_jl.
  rewrite !(set_neqiE); 1..4: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq => /#.
      + move => neq_jl.
    rewrite set_neqiE; 1,2: smt().
    rewrite offset_eq jlen_eq neq_jl set_eqiE; 1,2: smt().
have bnd_rp_j := unproc_left (to_uint j{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite /b16 to_sintB_small.
    rewrite /b16 in bnd_rp_j; smt(qE W16.to_sint_cmp).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq /q => *. smt().
  move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite /b16.
have bnd_rp_j := unproc_left (to_uint j{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite to_sintD_small.
+ have := bnd_rp_j. have := bnd_res. rewrite /b16 => *. smt(qE).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq => *. have -> : q = 3329 by rewrite /q.
smt().
  move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
    by apply (unproc_left k0); smt().
    + move => eq_jl.
  move => eq_jl_range.
    rewrite !(set_neqiE); 1..4: smt().
    by apply (unproc_right eq_jl); smt().
    by smt().
    by auto.
    by smt().
    by smt().
  move => h. rewrite ultE to_uintD_small /=; smt().
    by rewrite ultE to_uintD_small /=; smt().
    wp; skip => />.
  move => &1 *.
  do split.
    by smt().
    by rewrite to_uintD_small; smt().
    by smt().
  move => h h_lb h_ub.
have h_lt256 : h < 256 by smt().
    by smt().
  move => k0 k0_lb k0_ub.
have k0_lt256 : k0 < 256 by smt().
    by smt().
    by rewrite to_uintD_small; smt().
    by rewrite to_uintD_small; smt().
    by rewrite to_uintD_small; smt().
    rewrite ultE to_uintD_small; by smt().
    rewrite ultE to_uintD_small; by smt().
  move => j_R rp0_R *. do split.
  - by rewrite to_uintD_small; smt().
- by smt().
- by smt().
    - by smt().
  skip => /> &1 &2.
    split.
    do split.
    by rewrite /signed_bound_hq /b16 /hq => k k_range /#.
 move => k0 k0_lb k0_ub k0_lt.
  by smt(qE).
    by smt(qE).
  by move => *; smt().
auto => /> *.

 (* Layer 2 equivalence proof *)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.ntt_2.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 3 /\
  len{1} = 32 /\
  signed_bound_hq rp{2} 0 256 4
  ).
  sp.
seq 1 1 : (
  r{1} = lift_array256 rp1{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 3 /\
  len{1} = 64 /\
  start{1} = 256 /\
  to_uint start0{2} = 256 /\
  to_uint k0{2} = 3 /\
  zeta_temp0{2} = Jntt.zetas /\
  to_uint len0{2} = 64 /\
  signed_bound_hq rp1{2} 0 256 4
  ).

  while (
  r{1} = lift_array256 rp1{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 64 /\
  to_uint len0{2} = 64 /\
  zeta_temp0{2} = Jntt.zetas /\
  start{1} = to_uint start0{2} /\
  zetasctr{1} = to_uint k0{2} /\
  0 <= start{1} <= 256 /\
  1 <= zetasctr{1} <= 3 /\
  start{1} = 128 * (zetasctr{1} - 1) /\
  signed_bound_hq rp1{2} 0 256 4 /\
  (forall k, start{1} <= k < start{1} + 64 /\ k < 256 => b16 rp1{2}.[k] (3*hq)) /\
  (forall k, start{1} + 64 <= k < start{1} + 128 /\ k < 256 => b16 rp1{2}.[k] (3*hq)) /\
  (forall k, start{1} + 128 <= k < 256 => b16 rp1{2}.[k] (3*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp1{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 64 /\
  to_uint len0{2} = 64 /\
  zeta_temp0{2} = Jntt.zetas /\
  zetasctr{1} = to_uint k0{2} /\
  j{1} = to_uint j0{2} /\
  start{1} = to_uint start0{2} /\
  j{1} = start{1} + 64 /\
  0 <= start{1} /\ start{1} + 2 * 64 <= 256 /\
  1 <= zetasctr{1} <= 3 /\
  start{1} = 128 * (zetasctr{1} - 2) /\
  signed_bound_hq rp1{2} 0 256 4 /\
  (forall k, j{1} <= k < start{1} + 64 => b16 rp1{2}.[k] (3*hq)) /\
  (forall k, j{1} + 64 <= k < start{1} + 128 => b16 rp1{2}.[k] (3*hq)) /\
    (forall k, start{1} + 128 <= k < 256 => b16 rp1{2}.[k] (3*hq))
); last first.
wp; skip => />.
move => &2 len_val j_eq start_ge0 start_bnd k_lb k_ub start_eq bnd unproc_left unproc_right beyond.
    do split.
    - by rewrite to_uintD_small; smt().
    - by smt().
    - by move => _; smt().
    - by rewrite j_eq start_eq /#.
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have -> : to_uint start0{2} + 128 = to_uint start0{2} + 64 + 64 by ring.
    rewrite -j_eq /#.
  by smt().
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have := beyond k1 _. have -> : to_uint start0{2} + 128 = to_uint start0{2} + 64 + 64 by ring.
    by rewrite -j_eq /#.
  by smt().
    by smt().
move => *.
    by smt().
move => h. rewrite ultE. rewrite to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by rewrite len_val j_eq; smt().
    rewrite len_val /#.
while (
  r{1} = lift_array256 rp1{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 64 /\
  to_uint len0{2} = 64 /\
  j{1} = to_uint j0{2} /\
  start{1} <= j{1} <= start{1} + 64 /\
  to_uint cmp0{2} = start{1} + 64 /\
  start{1} = to_uint start0{2} /\
  0 <= start{1} /\ start{1} + 2 * 64 <= 256 /\
  signed_bound_hq rp1{2} 0 256 4 /\
  (forall k, j{1} <= k < start{1} + 64 => b16 rp1{2}.[k] (3*hq)) /\
  (forall k, j{1} + 64 <= k < start{1} + 128 => b16 rp1{2}.[k] (3*hq)) /\
  (forall k, start{1} + 128 <= k < 256 => b16 rp1{2}.[k] (3*hq)) /\
  zeta_{1} = NTT_Fq.zetas.[to_uint k0{2}] /\
  zeta_00{2} = Jntt.zetas.[to_uint k0{2}] /\
  0 <= to_uint k0{2} < 128
).
    wp; sp.
ecall{2} (Fq.plan_mul_corr (to_sint t0{2}) (to_sint zeta_00{2})).
    skip.
move => &1 &2 [#] offset_eq t_eq lift_eq zetas_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_lb k_ub loop_bnd j_ult_cmp.
    split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j0{2} + len0{2}) = to_uint j0{2} + 64.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j0{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j0{2} + 64 < 256 by smt().
    do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j0{2}); last first.
+ move => neq_j.
  case (x = to_uint j0{2} + 64); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    rewrite lift_eq.
    by rewrite /lift_array256 !mapiE //= !(set_neqiE); smt().
  move => eq_jl.
  rewrite eq_jl (set_neqiE); 1,2: smt().
  rewrite (set_eqiE); 1,2: smt().
  rewrite lift_eq.
  rewrite /lift_array256 !mapiE; 1,2: smt().
  by auto.
  simplify.
  rewrite set_neqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  (* minus arm - Plantard bridge *)
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq. apply Fq.Plantard16.plan_mulred_bnd.
  have bnd_rp_j : -4*hq <= to_sint rp1{2}.[to_uint j0{2}] < 4*hq.
  + by move : (signed_bnd (to_uint j0{2}) _); rewrite /signed_bound_hq /b16; smt().
  have bnd_plan : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + by rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite to_sintB_small /=. by move : bnd_rp_j bnd_plan; rewrite /hq qE /#.
  rewrite inFqB. congr. congr.
  by rewrite j_eq.
  rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
  congr.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp1{2}.[to_uint j0{2} + 64] * smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv)).
  + have H : (to_sint rp1{2}.[to_uint j0{2} + 64] * smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv)) %% R2.
    by rewrite -modzMmr smod_congr modzMmr.
    rewrite /Fq.Plantard16.PLAN_MULRED.
    by smt(smod_congr smodE).
  have -> : to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) = (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q)) * qinv by ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd : -4*hq <= to_sint rp1{2}.[to_uint j0{2} + 64] < 4*hq.
  + by move: (signed_bnd (to_uint j0{2} + 64) _); rewrite /signed_bound_hq /b16; smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + move : z_bnd coeff_bnd.
    pose c := to_sint rp1{2}.[to_uint j0{2} + 64].
    pose z := asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(4*hq) * q <= c * z by case (0 <= c) => ?; smt().
    have hprod_ub : c * z < 4*hq * q by case (0 <= c) => ?; smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q))) = inFq (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM.
  rewrite inFqM_mod.
  have -> : inFq (to_sint rp1{2}.[to_uint j0{2} + 64]) *
    (inFq (asint NTT_Fq.zetas.[to_uint k0{2}]) * inFq (-R2)) * inFq 1400 =
    inFq (to_sint rp1{2}.[to_uint j0{2} + 64]) *
      inFq (asint NTT_Fq.zetas.[to_uint k0{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
  have -> : inFq (-R2) * inFq 1400 = inFq 1.
  + rewrite -inFqM -eq_inFq.
    rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
  rewrite ZqRing.mulr1.
  rewrite asintK.
  rewrite zeta_abs.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite lift_eq.
rewrite /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite -eq_j.
rewrite set_eqiE; 1,2: smt().
simplify.
rewrite to_sintD_small.
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -4*hq <= to_sint rp1{2}.[to_uint j0{2}] < 4*hq.
+ by move: (signed_bnd (to_uint j0{2}) _); rewrite /signed_bound_hq /b16; smt().
by smt(qE).
rewrite inFqD ZqRing.addrC. congr.
rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp1{2}.[to_uint j0{2} + 64] * smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp1{2}.[to_uint j0{2} + 64] * smod (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv)) %% R2.
  by rewrite -modzMmr smod_congr modzMmr.
  rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
have -> : to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q * qinv) = (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd : -3*hq <= to_sint rp1{2}.[to_uint j0{2} + 64] < 3*hq.
+ have := unproc_right (to_uint j0{2} + 64) _. smt().
  rewrite /b16 /#.
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp1{2}.[to_uint j0{2} + 64].
  pose z := asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(3*hq) * q <= c * z.
+ have := hz. have := hc. rewrite /hq /q /=.
  move => h1 h2. 
  case (0 <= c) => hc_sign.
  - by smt().
  - by smt().
have hprod_ub : c * z < 3*hq * q.
+ have h1 := hz. have h2 := hc.
  case (0 <= c) => hc_sign.
  - have : c < 3*hq by smt().
    have : z < q by smt().
    rewrite /hq /q /#.
  - have : c < 0 by smt().
    have : 0 <= z by smt().
    have : c * z <= 0 by smt().
    rewrite /hq /q /#.
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q))) = inFq (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
exact input_range.
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q))) = inFq (to_sint rp1{2}.[to_uint j0{2} + 64] * (asint NTT_Fq.zetas.[to_uint k0{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM.
rewrite inFqM_mod.
have -> : inFq (to_sint rp1{2}.[to_uint j0{2} + 64]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k0{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp1{2}.[to_uint j0{2} + 64]) *
    inFq (asint NTT_Fq.zetas.[to_uint k0{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
  rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
rewrite zeta_abs.
by ring.
(* j increment *)
by smt(smodE).
by auto.
by auto.
by auto.
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq rp1_R 0 256 4 *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint j0{2}); first last.
+ move => neq_j.
  case (k = to_uint (j0{2} + len0{2})); first last.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq => /#.
  + move => eq_jl.
    rewrite set_neqiE; 1,2: smt().
    rewrite offset_eq jlen_eq eq_jl set_eqiE; 1,2: smt().
    have bnd_rp_j := unproc_left (to_uint j0{2}) _.
    + smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite /b16 to_sintB_small.
    rewrite /b16 in bnd_rp_j; smt( qE W16.to_sint_cmp).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq /q => *. smt().
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite /b16.
have bnd_rp_j := unproc_left (to_uint j0{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite to_sintD_small.
+ have := bnd_rp_j. have := bnd_res. rewrite /b16 => *. smt(qE).
have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq => *. have -> : q = 3329 by rewrite /q. smt().
(* unproc_left *)
move => k0 k0_range.
rewrite !(set_neqiE); 1..4: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (beyond k0); smt().
(* remaining trivial *)
by smt().
by auto.
by auto.
by smt().
move => h. rewrite ultE to_uintD_small; first by smt().
by smt(ultE to_uintD_small).
rewrite ultE to_uintD_small; first by smt().
    rewrite cmp_eq len1 j_eq /#.

  wp; skip => />.
  move => &1 [#] k0_R len_val start_ge0 start_le k_lb k_ub start_eq bnd unproc_left unproc_right beyond start_lt start_ult.
do split.
- by smt().
- by rewrite to_uintD_small; smt().
- by smt().
- move => k1 k1_lb k1_ub.
- have := unproc_left k1 _. by smt().
  by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_right k1 _. by smt().
  by smt().
- by rewrite to_uintD_small; smt().
- by smt(W64.to_uint_cmp).
    - move => _. by rewrite to_uintD_small; smt().
  -rewrite ultE to_uintD_small; by smt().
- by rewrite ultE to_uintD_small; smt().
move => j0_R rp1_R j_not_lt j0_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r unproc_b zeta_eq2 k_lb2 k_ub2.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- move => _. by smt().
skip => />.
move => &2 bnd.
    do split.
  - rewrite /signed_bound_hq /b16 /hq => k k_range.
  have := bnd k k_range. rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
move => k0_R rp1_R start0_R start_not_lt start0_not_ult *.
by smt(ultE).
  auto => /> *.

(*** Layer 3 isolated  ***)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.ntt_3.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 7 /\
  len{1} = 16 /\
  signed_bound_hq rp{2} 0 256 5
).
  sp.
seq 1 1 : (
  r{1} = lift_array256 rp2{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 7 /\
  len{1} = 32 /\
  start{1} = 256 /\
  to_uint start1{2} = 256 /\
  to_uint k1{2} = 7 /\
  zeta_temp1{2} = Jntt.zetas /\
  to_uint len1{2} = 32 /\
  signed_bound_hq rp2{2} 0 256 5
).
while (
  r{1} = lift_array256 rp2{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 32 /\
  to_uint len1{2} = 32 /\
  zeta_temp1{2} = Jntt.zetas /\
  start{1} = to_uint start1{2} /\
  zetasctr{1} = to_uint k1{2} /\
  0 <= start{1} <= 256 /\
  3 <= zetasctr{1} <= 7 /\
  start{1} = 64 * (zetasctr{1} - 3) /\
  signed_bound_hq rp2{2} 0 256 5 /\
  (forall k, start{1} <= k < start{1} + 32 /\ k < 256 => b16 rp2{2}.[k] (4*hq)) /\
  (forall k, start{1} + 32 <= k < start{1} + 64 /\ k < 256 => b16 rp2{2}.[k] (4*hq)) /\
  (forall k, start{1} + 64 <= k < 256 => b16 rp2{2}.[k] (4*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp2{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 32 /\
  to_uint len1{2} = 32 /\
  zeta_temp1{2} = Jntt.zetas /\
  zetasctr{1} = to_uint k1{2} /\
  j{1} = to_uint j1{2} /\
  start{1} = to_uint start1{2} /\
  j{1} = start{1} + 32 /\
  0 <= start{1} /\ start{1} + 2 * 32 <= 256 /\
  3 <= zetasctr{1} <= 7 /\
  start{1} = 64 * (zetasctr{1} - 4) /\
  signed_bound_hq rp2{2} 0 256 5 /\
  (forall k, j{1} <= k < start{1} + 32 => b16 rp2{2}.[k] (4*hq)) /\
  (forall k, j{1} + 32 <= k < start{1} + 64 => b16 rp2{2}.[k] (4*hq)) /\
  (forall k, start{1} + 64 <= k < 256 => b16 rp2{2}.[k] (4*hq))
); last first.
wp; skip => />.
move => &2 len_val j_eq start_ge0 start_bnd k_lb k_ub start_eq bnd unproc_left unproc_right beyond.
    do split.
    - by rewrite to_uintD_small; smt().
    - by smt().
    - by move => _; smt().
    - by rewrite j_eq start_eq /#.
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have -> : to_uint start1{2} + 64 = to_uint start1{2} + 32 + 32 by ring.
    rewrite -j_eq /#.
  by smt().
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have := beyond k1 _. have -> : to_uint start1{2} + 64 = to_uint start1{2} + 32 + 32 by ring.
    by rewrite -j_eq /#.
  by smt().
    by smt().
move => *.
    by smt().
move => h. rewrite ultE. rewrite to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by rewrite len_val j_eq; smt().
    rewrite len_val /#.

while (
  r{1} = lift_array256 rp2{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 32 /\
  to_uint len1{2} = 32 /\
  j{1} = to_uint j1{2} /\
  start{1} <= j{1} <= start{1} + 32 /\
  to_uint cmp1{2} = start{1} + 32 /\
  start{1} = to_uint start1{2} /\
  0 <= start{1} /\ start{1} + 2 * 32 <= 256 /\
  signed_bound_hq rp2{2} 0 256 5 /\
  (forall k, j{1} <= k < start{1} + 32 => b16 rp2{2}.[k] (4*hq)) /\
  (forall k, j{1} + 32 <= k < start{1} + 64 => b16 rp2{2}.[k] (4*hq)) /\
  (forall k, start{1} + 64 <= k < 256 => b16 rp2{2}.[k] (4*hq)) /\
  zeta_{1} = NTT_Fq.zetas.[to_uint k1{2}] /\
  zeta_01{2} = Jntt.zetas.[to_uint k1{2}] /\
  0 <= to_uint k1{2} < 128
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint t1{2}) (to_sint zeta_01{2})).
    skip.
move => &1 &2 [#] offset_eq t_eq lift_eq zetas_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_lb k_ub loop_bnd j_ult_cmp.
    split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j1{2} + len1{2}) = to_uint j1{2} + 32.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j1{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j1{2} + 32 < 256 by smt().
do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j1{2}); last first.
+ move => neq_j.
  case (x = to_uint j1{2} + 32); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    rewrite lift_eq.
    by rewrite /lift_array256 !mapiE //= !(set_neqiE); smt().
  move => eq_jl.
  rewrite eq_jl (set_neqiE); 1,2: smt().
  rewrite (set_eqiE); 1,2: smt().
  rewrite lift_eq.
  rewrite /lift_array256 !mapiE; 1,2: smt().
  by auto.
  simplify.
  rewrite set_neqiE; 1,2: smt().
    rewrite set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq. apply Fq.Plantard16.plan_mulred_bnd.
  have bnd_rp_j : -5*hq <= to_sint rp2{2}.[to_uint j1{2}] < 5*hq.
  + by move : (signed_bnd (to_uint j1{2}) _); rewrite /signed_bound_hq /b16; smt().
  rewrite to_sintB_small /=. by move : bnd_rp_j bnd_res; rewrite /hq qE /#.
  rewrite inFqB. congr. congr.
  by rewrite j_eq.
  rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
  congr.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp2{2}.[to_uint j1{2} + 32] * smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv)).
  + have H : (to_sint rp2{2}.[to_uint j1{2} + 32] * smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv)) %% R2.
    by rewrite -modzMmr smod_congr modzMmr.
    rewrite /Fq.Plantard16.PLAN_MULRED.
    by smt(smod_congr smodE).
  have -> : to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) = (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q)) * qinv by ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd : -5*hq <= to_sint rp2{2}.[to_uint j1{2} + 32] < 5*hq.
  + by move: (signed_bnd (to_uint j1{2} + 32) _); rewrite /signed_bound_hq /b16; smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + move : z_bnd coeff_bnd.
    pose c := to_sint rp2{2}.[to_uint j1{2} + 32].
    pose z := asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(5*hq) * q <= c * z by case (0 <= c) => ?; smt().
    have hprod_ub : c * z < 5*hq * q by case (0 <= c) => ?; smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q))) = inFq (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM.
  rewrite inFqM_mod.
  have -> : inFq (to_sint rp2{2}.[to_uint j1{2} + 32]) *
    (inFq (asint NTT_Fq.zetas.[to_uint k1{2}]) * inFq (-R2)) * inFq 1400 =
    inFq (to_sint rp2{2}.[to_uint j1{2} + 32]) *
      inFq (asint NTT_Fq.zetas.[to_uint k1{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
  have -> : inFq (-R2) * inFq 1400 = inFq 1.
  + rewrite -inFqM -eq_inFq.
    rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
  rewrite ZqRing.mulr1.
  rewrite asintK.
  rewrite zeta_abs.
      by ring.
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite lift_eq.
rewrite /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite -eq_j.
rewrite set_eqiE; 1,2: smt().
simplify.
rewrite to_sintD_small.
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -5*hq <= to_sint rp2{2}.[to_uint j1{2}] < 5*hq.
+ by move: (signed_bnd (to_uint j1{2}) _); rewrite /signed_bound_hq /b16; smt().
by smt(qE).
rewrite inFqD ZqRing.addrC. congr.
rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp2{2}.[to_uint j1{2} + 32] * smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp2{2}.[to_uint j1{2} + 32] * smod (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv)) %% R2.
  by rewrite -modzMmr smod_congr modzMmr.
  rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
have -> : to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q * qinv) = (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd : -4*hq <= to_sint rp2{2}.[to_uint j1{2} + 32] < 4*hq.
+ have := unproc_right (to_uint j1{2} + 32) _. smt().
  rewrite /b16 /#.
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp2{2}.[to_uint j1{2} + 32].
  pose z := asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(4*hq) * q <= c * z.
+ have := hz. have := hc. rewrite /hq /q /=.
  move => h1 h2. 
  case (0 <= c) => hc_sign.
  - by smt().
  - by smt().
have hprod_ub : c * z < 4*hq * q.
+ have h1 := hz. have h2 := hc.
  case (0 <= c) => hc_sign.
  - have : c < 4*hq by smt().
    have : z < q by smt().
    rewrite /hq /q /#.
  - have : c < 0 by smt().
    have : 0 <= z by smt().
    have : c * z <= 0 by smt().
    rewrite /hq /q /#.
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q))) = inFq (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
exact input_range.
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q))) = inFq (to_sint rp2{2}.[to_uint j1{2} + 32] * (asint NTT_Fq.zetas.[to_uint k1{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM.
rewrite inFqM_mod.
have -> : inFq (to_sint rp2{2}.[to_uint j1{2} + 32]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k1{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp2{2}.[to_uint j1{2} + 32]) *
    inFq (asint NTT_Fq.zetas.[to_uint k1{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
  rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
rewrite zeta_abs.
    by ring.
    by rewrite j_eq.
    by auto.
  by smt().
by auto.
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
    by smt().
  rewrite /signed_bound_hq => k k_range.
case (k = to_uint j1{2}); first last.
+ move => neq_j.
  case (k = to_uint (j1{2} + len1{2})); first last.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq => /#.
  + move => eq_jl.
    rewrite set_neqiE; 1,2: smt().
    rewrite offset_eq jlen_eq eq_jl set_eqiE; 1,2: smt().
    have bnd_rp_j := unproc_left (to_uint j1{2}) _.
    + smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite /b16 to_sintB_small.
    rewrite /b16 in bnd_rp_j; smt( qE W16.to_sint_cmp).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq /q => *. smt().
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite /b16.
have bnd_rp_j := unproc_left (to_uint j1{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite to_sintD_small.
+ have := bnd_rp_j. have := bnd_res. rewrite /b16 => *. smt(qE).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq => *. have -> : q = 3329 by rewrite /q. smt().

  move => k0 k0_range.
rewrite !(set_neqiE); 1..4: smt().
    by apply (unproc_left k0); smt().

  + move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
    by apply (unproc_right k0); smt().

  + move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (beyond k0); smt().

  by smt().
by auto.
by auto.
by smt().
  move => h. rewrite ultE to_uintD_small; first by smt(). by smt().
    rewrite ultE to_uintD_small; first by smt(). rewrite cmp_eq len1 j_eq /#.
wp; skip => />.
move => &1 [#] k1_R len_val start_ge0 start_le k_lb k_ub start_eq bnd unproc_left unproc_right beyond start_lt start_ult.
do split.
- by smt().
- by rewrite to_uintD_small; smt().
- by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_left k1 _. by smt().
  by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_right k1 _. by smt().
  by smt().
- by rewrite to_uintD_small; smt().
- by smt(W64.to_uint_cmp).
- move => _. by rewrite to_uintD_small; smt().
- rewrite ultE to_uintD_small; by smt().
- by rewrite ultE to_uintD_small; smt().
move => j1_R rp2_R j_not_lt j1_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r unproc_b zeta_eq2 k_lb2 k_ub2.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
    - move => _. by smt().
skip => />.
move => &2 bnd.
    do split.
  - rewrite /signed_bound_hq /b16 /hq => k k_range.
  have := bnd k k_range. rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
move => k1_R rp2_R start1_R start_not_lt start1_not_ult *.
    by smt(ultE).
  auto => /> *.

(*** Layer 4 isolated  ***)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.ntt_4.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 15 /\
  len{1} = 8 /\
  signed_bound_hq rp{2} 0 256 6
).
  sp.
seq 1 1 : (
  r{1} = lift_array256 rp3{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 15 /\
  len{1} = 16 /\
  start{1} = 256 /\
  to_uint start2{2} = 256 /\
  to_uint k2{2} = 15 /\
  zeta_temp2{2} = Jntt.zetas /\
  to_uint len2{2} = 16 /\
  signed_bound_hq rp3{2} 0 256 6
).

while (
  r{1} = lift_array256 rp3{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 16 /\
  to_uint len2{2} = 16 /\
  zeta_temp2{2} = Jntt.zetas /\
  start{1} = to_uint start2{2} /\
  zetasctr{1} = to_uint k2{2} /\
  0 <= start{1} <= 256 /\
  7 <= zetasctr{1} <= 15 /\
  start{1} = 32 * (zetasctr{1} - 7) /\
  signed_bound_hq rp3{2} 0 256 6 /\
  (forall k, start{1} <= k < start{1} + 16 /\ k < 256 => b16 rp3{2}.[k] (5*hq)) /\
  (forall k, start{1} + 16 <= k < start{1} + 32 /\ k < 256 => b16 rp3{2}.[k] (5*hq)) /\
  (forall k, start{1} + 32 <= k < 256 => b16 rp3{2}.[k] (5*hq))
).

sp.
seq 1 1 : (
  r{1} = lift_array256 rp3{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 16 /\
  to_uint len2{2} = 16 /\
  zeta_temp2{2} = Jntt.zetas /\
  zetasctr{1} = to_uint k2{2} /\
  j{1} = to_uint j2{2} /\
  start{1} = to_uint start2{2} /\
  j{1} = start{1} + 16 /\
  0 <= start{1} /\ start{1} + 2 * 16 <= 256 /\
  7 <= zetasctr{1} <= 15 /\
  start{1} = 32 * (zetasctr{1} - 8) /\
  signed_bound_hq rp3{2} 0 256 6 /\
  (forall k, j{1} <= k < start{1} + 16 => b16 rp3{2}.[k] (5*hq)) /\
  (forall k, j{1} + 16 <= k < start{1} + 32 => b16 rp3{2}.[k] (5*hq)) /\
  (forall k, start{1} + 32 <= k < 256 => b16 rp3{2}.[k] (5*hq))
); last first.
wp; skip => />.
move => &2 len_val j_eq start_ge0 start_bnd k_lb k_ub start_eq bnd unproc_left unproc_right beyond.
    do split.
    - by rewrite to_uintD_small; smt().
    - by smt().
    - by move => _; smt().
    - by rewrite j_eq start_eq /#.
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have -> : to_uint start2{2} + 32 = to_uint start2{2} + 16 + 16 by ring.
    rewrite -j_eq /#.
  by smt().
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have := beyond k1 _. have -> : to_uint start2{2} + 32 = to_uint start2{2} + 16 + 16 by ring.
    by rewrite -j_eq /#.
  by smt().
    by smt().
move => *.
    by smt().
move => h. rewrite ultE. rewrite to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by rewrite len_val j_eq; smt().
    rewrite len_val /#.
while (
  r{1} = lift_array256 rp3{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 16 /\
  to_uint len2{2} = 16 /\
  j{1} = to_uint j2{2} /\
  start{1} <= j{1} <= start{1} + 16 /\
  to_uint cmp2{2} = start{1} + 16 /\
  start{1} = to_uint start2{2} /\
  0 <= start{1} /\ start{1} + 2 * 16 <= 256 /\
  signed_bound_hq rp3{2} 0 256 6 /\
  (forall k, j{1} <= k < start{1} + 16 => b16 rp3{2}.[k] (5*hq)) /\
  (forall k, j{1} + 16 <= k < start{1} + 32 => b16 rp3{2}.[k] (5*hq)) /\
  (forall k, start{1} + 32 <= k < 256 => b16 rp3{2}.[k] (5*hq)) /\
  zeta_{1} = NTT_Fq.zetas.[to_uint k2{2}] /\
  zeta_02{2} = Jntt.zetas.[to_uint k2{2}] /\
  0 <= to_uint k2{2} < 128
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint t2{2}) (to_sint zeta_02{2})).
skip.
move => &1 &2 [#] offset_eq t_eq lift_eq zetas_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_lb k_ub loop_bnd j_ult_cmp.
    split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j2{2} + len2{2}) = to_uint j2{2} + 16.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j2{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j2{2} + 16 < 256 by smt().
    do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j2{2}); last first.
+ move => neq_j.
  case (x = to_uint j2{2} + 16); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    rewrite lift_eq.
    by rewrite /lift_array256 !mapiE //= !(set_neqiE); smt().
  move => eq_jl.
  rewrite eq_jl (set_neqiE); 1,2: smt().
  rewrite (set_eqiE); 1,2: smt().
  rewrite lift_eq.
  rewrite /lift_array256 !mapiE; 1,2: smt().
  by auto.
  simplify.
  rewrite set_neqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  (* minus arm *)
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq. apply Fq.Plantard16.plan_mulred_bnd.
  have bnd_rp_j : -6*hq <= to_sint rp3{2}.[to_uint j2{2}] < 6*hq.
  + by move : (signed_bnd (to_uint j2{2}) _); rewrite /signed_bound_hq /b16; smt().
  rewrite to_sintB_small /=. by move : bnd_rp_j bnd_res; rewrite /hq qE /#.
  rewrite inFqB. congr. congr.
  by rewrite j_eq.
  rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
  congr.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp3{2}.[to_uint j2{2} + 16] * smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv)).
  + have H : (to_sint rp3{2}.[to_uint j2{2} + 16] * smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv)) %% R2.
    by rewrite -modzMmr smod_congr modzMmr.
    rewrite /Fq.Plantard16.PLAN_MULRED.
    by smt(smod_congr smodE).
  have -> : to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) = (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q)) * qinv by ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd : -6*hq <= to_sint rp3{2}.[to_uint j2{2} + 16] < 6*hq.
  + by move: (signed_bnd (to_uint j2{2} + 16) _); rewrite /signed_bound_hq /b16; smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + move : z_bnd coeff_bnd.
    pose c := to_sint rp3{2}.[to_uint j2{2} + 16].
    pose z := asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(6*hq) * q <= c * z by case (0 <= c) => ?; smt().
    have hprod_ub : c * z < 6*hq * q by case (0 <= c) => ?; smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q))) = inFq (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM.
  rewrite inFqM_mod.
  have -> : inFq (to_sint rp3{2}.[to_uint j2{2} + 16]) *
    (inFq (asint NTT_Fq.zetas.[to_uint k2{2}]) * inFq (-R2)) * inFq 1400 =
    inFq (to_sint rp3{2}.[to_uint j2{2} + 16]) *
      inFq (asint NTT_Fq.zetas.[to_uint k2{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
  have -> : inFq (-R2) * inFq 1400 = inFq 1.
  + rewrite -inFqM -eq_inFq.
    rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
  rewrite ZqRing.mulr1.
  rewrite asintK.
  rewrite zeta_abs.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite lift_eq.
rewrite /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite -eq_j.
rewrite set_eqiE; 1,2: smt().
simplify.
rewrite to_sintD_small.
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -6*hq <= to_sint rp3{2}.[to_uint j2{2}] < 6*hq.
+ by move: (signed_bnd (to_uint j2{2}) _); rewrite /signed_bound_hq /b16; smt().
by smt(qE).
rewrite inFqD ZqRing.addrC. congr.
rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp3{2}.[to_uint j2{2} + 16] * smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp3{2}.[to_uint j2{2} + 16] * smod (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv)) %% R2.
  by rewrite -modzMmr smod_congr modzMmr.
  rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
have -> : to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q * qinv) = (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd : -5*hq <= to_sint rp3{2}.[to_uint j2{2} + 16] < 5*hq.
+ have := unproc_right (to_uint j2{2} + 16) _. smt().
  rewrite /b16 /#.
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp3{2}.[to_uint j2{2} + 16].
  pose z := asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(5*hq) * q <= c * z.
+ have := hz. have := hc. rewrite /hq /q /=.
  move => h1 h2. 
  case (0 <= c) => hc_sign.
  - by smt().
  - by smt().
have hprod_ub : c * z < 5*hq * q.
+ have h1 := hz. have h2 := hc.
  case (0 <= c) => hc_sign.
  - have : c < 5*hq by smt().
    have : z < q by smt().
    rewrite /hq /q /#.
  - have : c < 0 by smt().
    have : 0 <= z by smt().
    have : c * z <= 0 by smt().
    rewrite /hq /q /#.
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q))) = inFq (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
exact input_range.
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q))) = inFq (to_sint rp3{2}.[to_uint j2{2} + 16] * (asint NTT_Fq.zetas.[to_uint k2{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM.
rewrite inFqM_mod.
have -> : inFq (to_sint rp3{2}.[to_uint j2{2} + 16]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k2{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp3{2}.[to_uint j2{2} + 16]) *
    inFq (asint NTT_Fq.zetas.[to_uint k2{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
  rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
rewrite zeta_abs.
by ring.
(* j increment *)
by smt(smodE).
by auto.
by auto.
by auto.
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint j2{2}); first last.
+ move => neq_j.
  case (k = to_uint (j2{2} + len2{2})); first last.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq => /#.
  + move => eq_jl.
    rewrite set_neqiE; 1,2: smt().
    rewrite offset_eq jlen_eq eq_jl set_eqiE; 1,2: smt().
    have bnd_rp_j := unproc_left (to_uint j2{2}) _.
    + smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite /b16 to_sintB_small.
    rewrite /b16 in bnd_rp_j; smt( qE W16.to_sint_cmp).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq /q => *. smt().
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite /b16.
have bnd_rp_j := unproc_left (to_uint j2{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite to_sintD_small.
+ have := bnd_rp_j. have := bnd_res. rewrite /b16 => *. smt(qE).
have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq => *. have -> : q = 3329 by rewrite /q. smt().
(* unproc_left *)
move => k0 k0_range.
rewrite !(set_neqiE); 1..4: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (beyond k0); smt().
(* remaining trivial *)
by smt().
by auto.
by auto.
by smt().
move => h. rewrite ultE to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by smt().
    rewrite cmp_eq len1 j_eq /#.
(* inner while init + exit *)
  wp; skip => />.
  move => &1 [#] k2_R len_val start_ge0 start_le k_lb k_ub start_eq bnd unproc_left unproc_right beyond start_lt start_ult.
do split.
- by smt().
- by rewrite to_uintD_small; smt().
- by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_left k1 _. by smt().
  by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_right k1 _. by smt().
  by smt().
- by rewrite to_uintD_small; smt().
- by smt(W64.to_uint_cmp).
- move => _. by rewrite to_uintD_small; smt().
- rewrite ultE to_uintD_small; by smt().
- by rewrite ultE to_uintD_small; smt().
move => j2_R rp3_R j_not_lt j2_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r unproc_b zeta_eq2 k_lb2 k_ub2.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- move => _. by smt().
(* outer while init + exit *)
skip => />.
move => &2 bnd.
    do split.
  - rewrite /signed_bound_hq /b16 /hq => k k_range.
  have := bnd k k_range. rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
move => k2_R rp3_R start2_R start_not_lt start2_not_ult *.
by smt(ultE).
(* final rp <- rp3 / len <- len %/ 2 *)
  auto => /> *.

(*** Layer 5 isolated  ***)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.ntt_5.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 31 /\
  len{1} = 4 /\
  signed_bound_hq rp{2} 0 256 7
).
  sp.
seq 1 1 : (
  r{1} = lift_array256 rp4{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 31 /\
  len{1} = 8 /\
  start{1} = 256 /\
  to_uint start3{2} = 256 /\
  to_uint k3{2} = 31 /\
  zeta_temp3{2} = Jntt.zetas /\
  to_uint len3{2} = 8 /\
  signed_bound_hq rp4{2} 0 256 7
).

while (
  r{1} = lift_array256 rp4{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 8 /\
  to_uint len3{2} = 8 /\
  zeta_temp3{2} = Jntt.zetas /\
  start{1} = to_uint start3{2} /\
  zetasctr{1} = to_uint k3{2} /\
  0 <= start{1} <= 256 /\
  15 <= zetasctr{1} <= 31 /\
  start{1} = 16 * (zetasctr{1} - 15) /\
  signed_bound_hq rp4{2} 0 256 7 /\
  (forall k, start{1} <= k < start{1} + 8 /\ k < 256 => b16 rp4{2}.[k] (6*hq)) /\
  (forall k, start{1} + 8 <= k < start{1} + 16 /\ k < 256 => b16 rp4{2}.[k] (6*hq)) /\
  (forall k, start{1} + 16 <= k < 256 => b16 rp4{2}.[k] (6*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp4{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 8 /\
  to_uint len3{2} = 8 /\
  zeta_temp3{2} = Jntt.zetas /\
  zetasctr{1} = to_uint k3{2} /\
  j{1} = to_uint j3{2} /\
  start{1} = to_uint start3{2} /\
  j{1} = start{1} + 8 /\
  0 <= start{1} /\ start{1} + 2 * 8 <= 256 /\
  15 <= zetasctr{1} <= 31 /\
  start{1} = 16 * (zetasctr{1} - 16) /\
  signed_bound_hq rp4{2} 0 256 7 /\
  (forall k, j{1} <= k < start{1} + 8 => b16 rp4{2}.[k] (6*hq)) /\
  (forall k, j{1} + 8 <= k < start{1} + 16 => b16 rp4{2}.[k] (6*hq)) /\
  (forall k, start{1} + 16 <= k < 256 => b16 rp4{2}.[k] (6*hq))
); last first.
wp; skip => />.
move => &2 len_val j_eq start_ge0 start_bnd k_lb k_ub start_eq bnd unproc_left unproc_right beyond.
    do split.
    - by rewrite to_uintD_small; smt().
    - by smt().
    - by move => _; smt().
    - by rewrite j_eq start_eq /#.
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have -> : to_uint start3{2} + 16 = to_uint start3{2} + 8 + 8 by ring.
    rewrite -j_eq /#.
  by smt().
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have := beyond k1 _. have -> : to_uint start3{2} + 16 = to_uint start3{2} + 8 + 8 by ring.
    by rewrite -j_eq /#.
  by smt().
    by smt().
move => *.
    by smt().
move => h. rewrite ultE. rewrite to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by rewrite len_val j_eq; smt().
    rewrite len_val /#.
while (
  r{1} = lift_array256 rp4{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 8 /\
  to_uint len3{2} = 8 /\
  j{1} = to_uint j3{2} /\
  start{1} <= j{1} <= start{1} + 8 /\
  to_uint cmp3{2} = start{1} + 8 /\
  start{1} = to_uint start3{2} /\
  0 <= start{1} /\ start{1} + 2 * 8 <= 256 /\
  signed_bound_hq rp4{2} 0 256 7 /\
  (forall k, j{1} <= k < start{1} + 8 => b16 rp4{2}.[k] (6*hq)) /\
  (forall k, j{1} + 8 <= k < start{1} + 16 => b16 rp4{2}.[k] (6*hq)) /\
  (forall k, start{1} + 16 <= k < 256 => b16 rp4{2}.[k] (6*hq)) /\
  zeta_{1} = NTT_Fq.zetas.[to_uint k3{2}] /\
  zeta_03{2} = Jntt.zetas.[to_uint k3{2}] /\
  0 <= to_uint k3{2} < 128
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint t3{2}) (to_sint zeta_03{2})).
skip.
move => &1 &2 [#] offset_eq t_eq lift_eq zetas_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_lb k_ub loop_bnd j_ult_cmp.
    split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j3{2} + len3{2}) = to_uint j3{2} + 8.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j3{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j3{2} + 8 < 256 by smt().
    do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j3{2}); last first.
+ move => neq_j.
  case (x = to_uint j3{2} + 8); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    rewrite lift_eq.
    by rewrite /lift_array256 !mapiE //= !(set_neqiE); smt().
  move => eq_jl.
  rewrite eq_jl (set_neqiE); 1,2: smt().
  rewrite (set_eqiE); 1,2: smt().
  rewrite lift_eq.
  rewrite /lift_array256 !mapiE; 1,2: smt().
  by auto.
  simplify.
  rewrite set_neqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  (* minus arm *)
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq. apply Fq.Plantard16.plan_mulred_bnd.
  have bnd_rp_j : -7*hq <= to_sint rp4{2}.[to_uint j3{2}] < 7*hq.
  + by move : (signed_bnd (to_uint j3{2}) _); rewrite /signed_bound_hq /b16; smt().
  rewrite to_sintB_small /=. by move : bnd_rp_j bnd_res; rewrite /hq qE /#.
  rewrite inFqB. congr. congr.
  by rewrite j_eq.
  rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
  congr.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp4{2}.[to_uint j3{2} + 8] * smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv)).
  + have H : (to_sint rp4{2}.[to_uint j3{2} + 8] * smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv)) %% R2.
    by rewrite -modzMmr smod_congr modzMmr.
    rewrite /Fq.Plantard16.PLAN_MULRED.
    by smt(smod_congr smodE).
  have -> : to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) = (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q)) * qinv by ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd : -7*hq <= to_sint rp4{2}.[to_uint j3{2} + 8] < 7*hq.
  + by move: (signed_bnd (to_uint j3{2} + 8) _); rewrite /signed_bound_hq /b16; smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + move : z_bnd coeff_bnd.
    pose c := to_sint rp4{2}.[to_uint j3{2} + 8].
    pose z := asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(7*hq) * q <= c * z by case (0 <= c) => ?; smt().
    have hprod_ub : c * z < 7*hq * q by case (0 <= c) => ?; smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q))) = inFq (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM.
  rewrite inFqM_mod.
  have -> : inFq (to_sint rp4{2}.[to_uint j3{2} + 8]) *
    (inFq (asint NTT_Fq.zetas.[to_uint k3{2}]) * inFq (-R2)) * inFq 1400 =
    inFq (to_sint rp4{2}.[to_uint j3{2} + 8]) *
      inFq (asint NTT_Fq.zetas.[to_uint k3{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
  have -> : inFq (-R2) * inFq 1400 = inFq 1.
  + rewrite -inFqM -eq_inFq.
    rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
  rewrite ZqRing.mulr1.
  rewrite asintK.
  rewrite zeta_abs.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite lift_eq.
rewrite /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite -eq_j.
rewrite set_eqiE; 1,2: smt().
simplify.
rewrite to_sintD_small.
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -7*hq <= to_sint rp4{2}.[to_uint j3{2}] < 7*hq.
+ by move: (signed_bnd (to_uint j3{2}) _); rewrite /signed_bound_hq /b16; smt().
by smt(qE).
rewrite inFqD ZqRing.addrC. congr.
rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp4{2}.[to_uint j3{2} + 8] * smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp4{2}.[to_uint j3{2} + 8] * smod (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv)) %% R2.
  by rewrite -modzMmr smod_congr modzMmr.
  rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
have -> : to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q * qinv) = (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd : -6*hq <= to_sint rp4{2}.[to_uint j3{2} + 8] < 6*hq.
+ have := unproc_right (to_uint j3{2} + 8) _. smt().
  rewrite /b16 /#.
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp4{2}.[to_uint j3{2} + 8].
  pose z := asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(6*hq) * q <= c * z.
+ have := hz. have := hc. rewrite /hq /q /=.
  move => h1 h2. 
  case (0 <= c) => hc_sign.
  - by smt().
  - by smt().
have hprod_ub : c * z < 6*hq * q.
+ have h1 := hz. have h2 := hc.
  case (0 <= c) => hc_sign.
  - have : c < 6*hq by smt().
    have : z < q by smt().
    rewrite /hq /q /#.
  - have : c < 0 by smt().
    have : 0 <= z by smt().
    have : c * z <= 0 by smt().
    rewrite /hq /q /#.
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q))) = inFq (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
exact input_range.
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q))) = inFq (to_sint rp4{2}.[to_uint j3{2} + 8] * (asint NTT_Fq.zetas.[to_uint k3{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM.
rewrite inFqM_mod.
have -> : inFq (to_sint rp4{2}.[to_uint j3{2} + 8]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k3{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp4{2}.[to_uint j3{2} + 8]) *
    inFq (asint NTT_Fq.zetas.[to_uint k3{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
  rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
rewrite zeta_abs.
by ring.
(* j increment *)
by smt(smodE).
by auto.
by auto.
by auto.
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint j3{2}); first last.
+ move => neq_j.
  case (k = to_uint (j3{2} + len3{2})); first last.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq => /#.
  + move => eq_jl.
    rewrite set_neqiE; 1,2: smt().
    rewrite offset_eq jlen_eq eq_jl set_eqiE; 1,2: smt().
    have bnd_rp_j := unproc_left (to_uint j3{2}) _.
    + smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite /b16 to_sintB_small.
    rewrite /b16 in bnd_rp_j; smt( qE W16.to_sint_cmp).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq /q => *. smt().
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite /b16.
have bnd_rp_j := unproc_left (to_uint j3{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite to_sintD_small.
+ have := bnd_rp_j. have := bnd_res. rewrite /b16 => *. smt(qE).
have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq => *. have -> : q = 3329 by rewrite /q. smt().
(* unproc_left *)
move => k0 k0_range.
rewrite !(set_neqiE); 1..4: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (beyond k0); smt().
(* remaining trivial *)
by smt().
by auto.
by auto.
by smt().
move => h. rewrite ultE to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by smt().
    rewrite cmp_eq len1 j_eq /#.
(* inner while init + exit *)
  wp; skip => />.
  move => &1 [#] k3_R len_val start_ge0 start_le k_lb k_ub start_eq bnd unproc_left unproc_right beyond start_lt start_ult.
do split.
- by smt().
- by rewrite to_uintD_small; smt().
- by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_left k1 _. by smt().
  by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_right k1 _. by smt().
  by smt().
- by rewrite to_uintD_small; smt().
- by smt(W64.to_uint_cmp).
- move => _. by rewrite to_uintD_small; smt().
- rewrite ultE to_uintD_small; by smt().
- by rewrite ultE to_uintD_small; smt().
move => j3_R rp4_R j_not_lt j3_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r unproc_b zeta_eq2 k_lb2 k_ub2.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- move => _. by smt().
(* outer while init + exit *)
skip => />.
move => &2 bnd.
    do split.
  - rewrite /signed_bound_hq /b16 /hq => k k_range.
  have := bnd k k_range. rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
move => k3_R rp4_R start3_R start_not_lt start3_not_ult *.
by smt(ultE).
(* final rp <- rp4 / len <- len %/ 2 *)
  auto => /> *.

(*** Layer 6 isolated  ***)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.ntt_6.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 63 /\
  len{1} = 2 /\
  signed_bound_hq rp{2} 0 256 8
).
  sp.
seq 1 1 : (
  r{1} = lift_array256 rp5{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 63 /\
  len{1} = 4 /\
  start{1} = 256 /\
  to_uint start4{2} = 256 /\
  to_uint k4{2} = 63 /\
  zeta_temp4{2} = Jntt.zetas /\
  to_uint len4{2} = 4 /\
  signed_bound_hq rp5{2} 0 256 8
).

while (
  r{1} = lift_array256 rp5{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 4 /\
  to_uint len4{2} = 4 /\
  zeta_temp4{2} = Jntt.zetas /\
  start{1} = to_uint start4{2} /\
  zetasctr{1} = to_uint k4{2} /\
  0 <= start{1} <= 256 /\
  31 <= zetasctr{1} <= 63 /\
  start{1} = 8 * (zetasctr{1} - 31) /\
  signed_bound_hq rp5{2} 0 256 8 /\
  (forall k, start{1} <= k < start{1} + 4 /\ k < 256 => b16 rp5{2}.[k] (7*hq)) /\
  (forall k, start{1} + 4 <= k < start{1} + 8 /\ k < 256 => b16 rp5{2}.[k] (7*hq)) /\
  (forall k, start{1} + 8 <= k < 256 => b16 rp5{2}.[k] (7*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp5{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 4 /\
  to_uint len4{2} = 4 /\
  zeta_temp4{2} = Jntt.zetas /\
  zetasctr{1} = to_uint k4{2} /\
  j{1} = to_uint j4{2} /\
  start{1} = to_uint start4{2} /\
  j{1} = start{1} + 4 /\
  0 <= start{1} /\ start{1} + 2 * 4 <= 256 /\
  31 <= zetasctr{1} <= 63 /\
  start{1} = 8 * (zetasctr{1} - 32) /\
  signed_bound_hq rp5{2} 0 256 8 /\
  (forall k, j{1} <= k < start{1} + 4 => b16 rp5{2}.[k] (7*hq)) /\
  (forall k, j{1} + 4 <= k < start{1} + 8 => b16 rp5{2}.[k] (7*hq)) /\
  (forall k, start{1} + 8 <= k < 256 => b16 rp5{2}.[k] (7*hq))
); last first.
wp; skip => />.
move => &2 len_val j_eq start_ge0 start_bnd k_lb k_ub start_eq bnd unproc_left unproc_right beyond.
    do split.
    - by rewrite to_uintD_small; smt().
    - by smt().
    - by move => _; smt().
    - by rewrite j_eq start_eq /#.
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have -> : to_uint start4{2} + 8 = to_uint start4{2} + 4 + 4 by ring.
    rewrite -j_eq /#.
  by smt().
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have := beyond k1 _. have -> : to_uint start4{2} + 8 = to_uint start4{2} + 4 + 4 by ring.
    by rewrite -j_eq /#.
  by smt().
    by smt().
move => *.
    by smt().
move => h. rewrite ultE. rewrite to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by rewrite len_val j_eq; smt().
    rewrite len_val /#.
while (
  r{1} = lift_array256 rp5{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 4 /\
  to_uint len4{2} = 4 /\
  j{1} = to_uint j4{2} /\
  start{1} <= j{1} <= start{1} + 4 /\
  to_uint cmp4{2} = start{1} + 4 /\
  start{1} = to_uint start4{2} /\
  0 <= start{1} /\ start{1} + 2 * 4 <= 256 /\
  signed_bound_hq rp5{2} 0 256 8 /\
  (forall k, j{1} <= k < start{1} + 4 => b16 rp5{2}.[k] (7*hq)) /\
  (forall k, j{1} + 4 <= k < start{1} + 8 => b16 rp5{2}.[k] (7*hq)) /\
  (forall k, start{1} + 8 <= k < 256 => b16 rp5{2}.[k] (7*hq)) /\
  zeta_{1} = NTT_Fq.zetas.[to_uint k4{2}] /\
  zeta_04{2} = Jntt.zetas.[to_uint k4{2}] /\
  0 <= to_uint k4{2} < 128
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint t4{2}) (to_sint zeta_04{2})).
skip.
move => &1 &2 [#] offset_eq t_eq lift_eq zetas_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_lb k_ub loop_bnd j_ult_cmp.
    split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j4{2} + len4{2}) = to_uint j4{2} + 4.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j4{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j4{2} + 4 < 256 by smt().
    do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j4{2}); last first.
+ move => neq_j.
  case (x = to_uint j4{2} + 4); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    rewrite lift_eq.
    by rewrite /lift_array256 !mapiE //= !(set_neqiE); smt().
  move => eq_jl.
  rewrite eq_jl (set_neqiE); 1,2: smt().
  rewrite (set_eqiE); 1,2: smt().
  rewrite lift_eq.
  rewrite /lift_array256 !mapiE; 1,2: smt().
  by auto.
  simplify.
  rewrite set_neqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  (* minus arm *)
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq. apply Fq.Plantard16.plan_mulred_bnd.
  have bnd_rp_j : -8*hq <= to_sint rp5{2}.[to_uint j4{2}] < 8*hq.
  + by move : (signed_bnd (to_uint j4{2}) _); rewrite /signed_bound_hq /b16; smt().
  rewrite to_sintB_small /=. by move : bnd_rp_j bnd_res; rewrite /hq qE /#.
  rewrite inFqB. congr. congr.
  by rewrite j_eq.
  rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
  congr.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp5{2}.[to_uint j4{2} + 4] * smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv)).
  + have H : (to_sint rp5{2}.[to_uint j4{2} + 4] * smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv)) %% R2.
    by rewrite -modzMmr smod_congr modzMmr.
    rewrite /Fq.Plantard16.PLAN_MULRED.
    by smt(smod_congr smodE).
  have -> : to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) = (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q)) * qinv by ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd : -8*hq <= to_sint rp5{2}.[to_uint j4{2} + 4] < 8*hq.
  + by move: (signed_bnd (to_uint j4{2} + 4) _); rewrite /signed_bound_hq /b16; smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + move : z_bnd coeff_bnd.
    pose c := to_sint rp5{2}.[to_uint j4{2} + 4].
    pose z := asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(8*hq) * q <= c * z by case (0 <= c) => ?; smt().
    have hprod_ub : c * z < 8*hq * q by case (0 <= c) => ?; smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q))) = inFq (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM.
  rewrite inFqM_mod.
  have -> : inFq (to_sint rp5{2}.[to_uint j4{2} + 4]) *
    (inFq (asint NTT_Fq.zetas.[to_uint k4{2}]) * inFq (-R2)) * inFq 1400 =
    inFq (to_sint rp5{2}.[to_uint j4{2} + 4]) *
      inFq (asint NTT_Fq.zetas.[to_uint k4{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
  have -> : inFq (-R2) * inFq 1400 = inFq 1.
  + rewrite -inFqM -eq_inFq.
    rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
  rewrite ZqRing.mulr1.
  rewrite asintK.
  rewrite zeta_abs.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite lift_eq.
rewrite /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite -eq_j.
rewrite set_eqiE; 1,2: smt().
simplify.
rewrite to_sintD_small.
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -8*hq <= to_sint rp5{2}.[to_uint j4{2}] < 8*hq.
+ by move: (signed_bnd (to_uint j4{2}) _); rewrite /signed_bound_hq /b16; smt().
by smt(qE).
rewrite inFqD ZqRing.addrC. congr.
rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp5{2}.[to_uint j4{2} + 4] * smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp5{2}.[to_uint j4{2} + 4] * smod (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv)) %% R2.
  by rewrite -modzMmr smod_congr modzMmr.
  rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
have -> : to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q * qinv) = (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd : -7*hq <= to_sint rp5{2}.[to_uint j4{2} + 4] < 7*hq.
+ have := unproc_right (to_uint j4{2} + 4) _. smt().
  rewrite /b16 /#.
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp5{2}.[to_uint j4{2} + 4].
  pose z := asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(7*hq) * q <= c * z.
+ have := hz. have := hc. rewrite /hq /q /=.
  move => h1 h2. 
  case (0 <= c) => hc_sign.
  - by smt().
  - by smt().
have hprod_ub : c * z < 7*hq * q.
+ have h1 := hz. have h2 := hc.
  case (0 <= c) => hc_sign.
  - have : c < 7*hq by smt().
    have : z < q by smt().
    rewrite /hq /q /#.
  - have : c < 0 by smt().
    have : 0 <= z by smt().
    have : c * z <= 0 by smt().
    rewrite /hq /q /#.
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q))) = inFq (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
exact input_range.
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q))) = inFq (to_sint rp5{2}.[to_uint j4{2} + 4] * (asint NTT_Fq.zetas.[to_uint k4{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM.
rewrite inFqM_mod.
have -> : inFq (to_sint rp5{2}.[to_uint j4{2} + 4]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k4{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp5{2}.[to_uint j4{2} + 4]) *
    inFq (asint NTT_Fq.zetas.[to_uint k4{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
  rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
rewrite zeta_abs.
by ring.
(* j increment *)
by smt(smodE).
by auto.
by auto.
by auto.
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint j4{2}); first last.
+ move => neq_j.
  case (k = to_uint (j4{2} + len4{2})); first last.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq => /#.
  + move => eq_jl.
    rewrite set_neqiE; 1,2: smt().
    rewrite offset_eq jlen_eq eq_jl set_eqiE; 1,2: smt().
    have bnd_rp_j := unproc_left (to_uint j4{2}) _.
    + smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite /b16 to_sintB_small.
    rewrite /b16 in bnd_rp_j; smt( qE W16.to_sint_cmp).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq /q => *. smt().
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite /b16.
have bnd_rp_j := unproc_left (to_uint j4{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite to_sintD_small.
+ have := bnd_rp_j. have := bnd_res. rewrite /b16 => *. smt(qE).
have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq => *. have -> : q = 3329 by rewrite /q. smt().
(* unproc_left *)
move => k0 k0_range.
rewrite !(set_neqiE); 1..4: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (beyond k0); smt().
(* remaining trivial *)
by smt().
by auto.
by auto.
by smt().
move => h. rewrite ultE to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by smt().
    rewrite cmp_eq len1 j_eq /#.
(* inner while init + exit *)
  wp; skip => />.
  move => &1 [#] k4_R len_val start_ge0 start_le k_lb k_ub start_eq bnd unproc_left unproc_right beyond start_lt start_ult.
do split.
- by smt().
- by rewrite to_uintD_small; smt().
- by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_left k1 _. by smt().
  by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_right k1 _. by smt().
  by smt().
- by rewrite to_uintD_small; smt().
- by smt(W64.to_uint_cmp).
- move => _. by rewrite to_uintD_small; smt().
- rewrite ultE to_uintD_small; by smt().
- by rewrite ultE to_uintD_small; smt().
move => j4_R rp5_R j_not_lt j4_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r unproc_b zeta_eq2 k_lb2 k_ub2.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- move => _. by smt().
(* outer while init + exit *)
skip => />.
move => &2 bnd.
    do split.
  - rewrite /signed_bound_hq /b16 /hq => k k_range.
  have := bnd k k_range. rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
move => k4_R rp5_R start4_R start_not_lt start4_not_ult *.
by smt(ultE).
(* final rp <- rp5 / len <- len %/ 2 *)
  auto => /> *.

(*** Layer 7 isolated  ***)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.ntt_7.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 127 /\
  len{1} = 1 /\
  signed_bound_hq rp{2} 0 256 9
).
  sp.
seq 1 1 : (
  r{1} = lift_array256 rp6{2} /\
  zetas{1} = NTT_Fq.zetas /\
  zetasctr{1} = 127 /\
  len{1} = 2 /\
  start{1} = 256 /\
  to_uint start5{2} = 256 /\
  to_uint k5{2} = 127 /\
  zeta_temp5{2} = Jntt.zetas /\
  to_uint len5{2} = 2 /\
  signed_bound_hq rp6{2} 0 256 9
).

while (
  r{1} = lift_array256 rp6{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 2 /\
  to_uint len5{2} = 2 /\
  zeta_temp5{2} = Jntt.zetas /\
  start{1} = to_uint start5{2} /\
  zetasctr{1} = to_uint k5{2} /\
  0 <= start{1} <= 256 /\
  63 <= zetasctr{1} <= 127 /\
  start{1} = 4 * (zetasctr{1} - 63) /\
  signed_bound_hq rp6{2} 0 256 9 /\
  (forall k, start{1} <= k < start{1} + 2 /\ k < 256 => b16 rp6{2}.[k] (8*hq)) /\
  (forall k, start{1} + 2 <= k < start{1} + 4 /\ k < 256 => b16 rp6{2}.[k] (8*hq)) /\
  (forall k, start{1} + 4 <= k < 256 => b16 rp6{2}.[k] (8*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp6{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 2 /\
  to_uint len5{2} = 2 /\
  zeta_temp5{2} = Jntt.zetas /\
  zetasctr{1} = to_uint k5{2} /\
  j{1} = to_uint j5{2} /\
  start{1} = to_uint start5{2} /\
  j{1} = start{1} + 2 /\
  0 <= start{1} /\ start{1} + 2 * 2 <= 256 /\
  63 <= zetasctr{1} <= 127 /\
  start{1} = 4 * (zetasctr{1} - 64) /\
  signed_bound_hq rp6{2} 0 256 9 /\
  (forall k, j{1} <= k < start{1} + 2 => b16 rp6{2}.[k] (8*hq)) /\
  (forall k, j{1} + 2 <= k < start{1} + 4 => b16 rp6{2}.[k] (8*hq)) /\
  (forall k, start{1} + 4 <= k < 256 => b16 rp6{2}.[k] (8*hq))
); last first.
wp; skip => />.
move => &2 len_val j_eq start_ge0 start_bnd k_lb k_ub start_eq bnd unproc_left unproc_right beyond.
    do split.
    - by rewrite to_uintD_small; smt().
    - by smt().
    - by move => _; smt().
    - by rewrite j_eq start_eq /#.
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have -> : to_uint start5{2} + 4 = to_uint start5{2} + 2 + 2 by ring.
    rewrite -j_eq /#.
  by smt().
- move => k1 k1_lb k1_ub k1_lt.
    have := beyond k1 _. have := beyond k1 _. have -> : to_uint start5{2} + 4 = to_uint start5{2} + 2 + 2 by ring.
    by rewrite -j_eq /#.
  by smt().
    by smt().
move => *.
    by smt().
move => h. rewrite ultE. rewrite to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by rewrite len_val j_eq; smt().
    rewrite len_val /#.
while (
  r{1} = lift_array256 rp6{2} /\
  zetas{1} = NTT_Fq.zetas /\
  len{1} = 2 /\
  to_uint len5{2} = 2 /\
  j{1} = to_uint j5{2} /\
  start{1} <= j{1} <= start{1} + 2 /\
  to_uint cmp5{2} = start{1} + 2 /\
  start{1} = to_uint start5{2} /\
  0 <= start{1} /\ start{1} + 2 * 2 <= 256 /\
  signed_bound_hq rp6{2} 0 256 9 /\
  (forall k, j{1} <= k < start{1} + 2 => b16 rp6{2}.[k] (8*hq)) /\
  (forall k, j{1} + 2 <= k < start{1} + 4 => b16 rp6{2}.[k] (8*hq)) /\
  (forall k, start{1} + 4 <= k < 256 => b16 rp6{2}.[k] (8*hq)) /\
  zeta_{1} = NTT_Fq.zetas.[to_uint k5{2}] /\
  zeta_05{2} = Jntt.zetas.[to_uint k5{2}] /\
  0 <= to_uint k5{2} < 128
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint t5{2}) (to_sint zeta_05{2})).
skip.
move => &1 &2 [#] offset_eq t_eq lift_eq zetas_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_lb k_ub loop_bnd j_ult_cmp.
    split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j5{2} + len5{2}) = to_uint j5{2} + 2.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j5{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j5{2} + 2 < 256 by smt().
    do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j5{2}); last first.
+ move => neq_j.
  case (x = to_uint j5{2} + 2); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    rewrite lift_eq.
    by rewrite /lift_array256 !mapiE //= !(set_neqiE); smt().
  move => eq_jl.
  rewrite eq_jl (set_neqiE); 1,2: smt().
  rewrite (set_eqiE); 1,2: smt().
  rewrite lift_eq.
  rewrite /lift_array256 !mapiE; 1,2: smt().
  by auto.
  simplify.
  rewrite set_neqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  (* minus arm *)
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq. apply Fq.Plantard16.plan_mulred_bnd.
  have bnd_rp_j : -9*hq <= to_sint rp6{2}.[to_uint j5{2}] < 9*hq.
  + by move : (signed_bnd (to_uint j5{2}) _); rewrite /signed_bound_hq /b16; smt().
  rewrite to_sintB_small /=. by move : bnd_rp_j bnd_res; rewrite /hq qE /#.
  rewrite inFqB. congr. congr.
  by rewrite j_eq.
  rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
  congr.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp6{2}.[to_uint j5{2} + 2] * smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv)).
  + have H : (to_sint rp6{2}.[to_uint j5{2} + 2] * smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv)) %% R2.
    by rewrite -modzMmr smod_congr modzMmr.
    rewrite /Fq.Plantard16.PLAN_MULRED.
    by smt(smod_congr smodE).
  have -> : to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) = (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q)) * qinv by ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd : -9*hq <= to_sint rp6{2}.[to_uint j5{2} + 2] < 9*hq.
  + by move: (signed_bnd (to_uint j5{2} + 2) _); rewrite /signed_bound_hq /b16; smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + move : z_bnd coeff_bnd.
    pose c := to_sint rp6{2}.[to_uint j5{2} + 2].
    pose z := asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(9*hq) * q <= c * z by case (0 <= c) => ?; smt().
    have hprod_ub : c * z < 9*hq * q by case (0 <= c) => ?; smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q))) = inFq (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM.
  rewrite inFqM_mod.
  have -> : inFq (to_sint rp6{2}.[to_uint j5{2} + 2]) *
    (inFq (asint NTT_Fq.zetas.[to_uint k5{2}]) * inFq (-R2)) * inFq 1400 =
    inFq (to_sint rp6{2}.[to_uint j5{2} + 2]) *
      inFq (asint NTT_Fq.zetas.[to_uint k5{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
  have -> : inFq (-R2) * inFq 1400 = inFq 1.
  + rewrite -inFqM -eq_inFq.
    rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
  rewrite ZqRing.mulr1.
  rewrite asintK.
  rewrite zeta_abs.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite lift_eq.
rewrite /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite -eq_j.
rewrite set_eqiE; 1,2: smt().
simplify.
rewrite to_sintD_small.
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
have bnd_rp_j : -9*hq <= to_sint rp6{2}.[to_uint j5{2}] < 9*hq.
+ by move: (signed_bnd (to_uint j5{2}) _); rewrite /signed_bound_hq /b16; smt().
by smt(qE).
rewrite inFqD ZqRing.addrC. congr.
rewrite result_eq j_eq len1 t_eq offset_eq jlen_eq zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have -> : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp6{2}.[to_uint j5{2} + 2] * smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv)).
+ have H : (to_sint rp6{2}.[to_uint j5{2} + 2] * smod (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) R2) %% R2 = (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv)) %% R2.
  by rewrite -modzMmr smod_congr modzMmr.
  rewrite /Fq.Plantard16.PLAN_MULRED.
  by smt(smod_congr smodE).
have -> : to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q * qinv) = (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd : -8*hq <= to_sint rp6{2}.[to_uint j5{2} + 2] < 8*hq.
+ have := unproc_right (to_uint j5{2} + 2) _. smt().
  rewrite /b16 /#.
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp6{2}.[to_uint j5{2} + 2].
  pose z := asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q.
    move => hz hc.
    have hprod_lb : -(8*hq) * q <= c * z.
+ have := hz. have := hc. rewrite /hq /q /=.
  move => h1 h2. 
  case (0 <= c) => hc_sign.
  - by smt().
  - by smt().
have hprod_ub : c * z < 8*hq * q.
+ have h1 := hz. have h2 := hc.
  case (0 <= c) => hc_sign.
  - have : c < 8*hq by smt().
    have : z < q by smt().
    rewrite /hq /q /#.
  - have : c < 0 by smt().
    have : 0 <= z by smt().
    have : c * z <= 0 by smt().
    rewrite /hq /q /#.
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q))) = inFq (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
exact input_range.
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q))) = inFq (to_sint rp6{2}.[to_uint j5{2} + 2] * (asint NTT_Fq.zetas.[to_uint k5{2}] * (-R2) %% q) * 1400).
      + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM.
rewrite inFqM_mod.
have -> : inFq (to_sint rp6{2}.[to_uint j5{2} + 2]) *
  (inFq (asint NTT_Fq.zetas.[to_uint k5{2}]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp6{2}.[to_uint j5{2} + 2]) *
    inFq (asint NTT_Fq.zetas.[to_uint k5{2}]) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM -eq_inFq.
  rewrite /R2 /L eq_inFq /=. rewrite inFq_mod /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
rewrite zeta_abs.
by ring.
(* j increment *)
by smt(smodE).
by auto.
by auto.
by auto.
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint j5{2}); first last.
+ move => neq_j.
  case (k = to_uint (j5{2} + len5{2})); first last.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..4: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq => /#.
  + move => eq_jl.
    rewrite set_neqiE; 1,2: smt().
    rewrite offset_eq jlen_eq eq_jl set_eqiE; 1,2: smt().
    have bnd_rp_j := unproc_left (to_uint j5{2}) _.
    + smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
    + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite /b16 to_sintB_small.
    rewrite /b16 in bnd_rp_j; smt( qE W16.to_sint_cmp).
    have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq /q => *. smt().
move => eq_j.
rewrite eq_j set_eqiE; 1,2: smt().
rewrite /b16.
have bnd_rp_j := unproc_left (to_uint j5{2}) _.
+ smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite to_sintD_small.
+ have := bnd_rp_j. have := bnd_res. rewrite /b16 => *. smt(qE).
have := bnd_rp_j. have := bnd_res. rewrite /b16 /hq => *. have -> : q = 3329 by rewrite /q. smt().
(* unproc_left *)
move => k0 k0_range.
rewrite !(set_neqiE); 1..4: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
+ move => k0 k0_range.
  rewrite !(set_neqiE); 1..4: smt().
  by apply (beyond k0); smt().
(* remaining trivial *)
by smt().
by auto.
by auto.
by smt().
move => h. rewrite ultE to_uintD_small; first by smt(). by smt().
rewrite ultE to_uintD_small; first by smt().
    rewrite cmp_eq len1 j_eq /#.
(* inner while init + exit *)
  wp; skip => />.
  move => &1 [#] k5_R len_val start_ge0 start_le k_lb k_ub start_eq bnd unproc_left unproc_right beyond start_lt start_ult.
do split.
- by smt().
- by rewrite to_uintD_small; smt().
- by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_left k1 _. by smt().
  by smt().
- move => k1 k1_lb k1_ub.
  have := unproc_right k1 _. by smt().
  by smt().
- by rewrite to_uintD_small; smt().
- by smt(W64.to_uint_cmp).
- move => _. by rewrite to_uintD_small; smt().
- rewrite ultE to_uintD_small; by smt().
- by rewrite ultE to_uintD_small; smt().
move => j5_R rp6_R j_not_lt j5_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r unproc_b zeta_eq2 k_lb2 k_ub2.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- move => _. by smt().
(* outer while init + exit *)
skip => />.
move => &2 bnd.
    do split.
  - rewrite /signed_bound_hq /b16 /hq => k k_range.
  have := bnd k k_range. rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_ub k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
- move => k1 k1_lb k1_lt.
  have := bnd k1 _. rewrite /signed_bound_hq /b16 /hq; smt().
  rewrite /signed_bound_hq /b16 /hq /#.
move => k5_R rp6_R start5_R start_not_lt start5_not_ult *.
by smt(ultE).
(* final rp <- rp6 / len <- len %/ 2 *)
  auto => /> *.

(* exit abstract while: len=1, so 2 <= len is false *)
rcondf{1} 1.
- by auto => />.
  by skip => />.
qed.


lemma to_sintN (a : W32.t) : 
-W32.modulus %/2 < to_sint a < W32.modulus %/2 => to_sint (- a) = - to_sint a
    by rewrite !to_sintE /smod !to_uintN /=; smt(to_uint_cmp).

    
equiv invntt_correct_aux :
  NTT.invntt ~ Jntt.M.invntt :
    r{1} = lift_array256 rp{2} /\
    zetas_inv{1} = zetas_inv /\
    signed_bound_cxq rp{2} 0 256 1
    ==>
    res{1} = lift_array256 res{2}.
    proof.
      proc;  sp. auto => />.

 (* Inverse Layer 1 *)
    unroll{1} 1. rcondt{1} 1.
- by auto => />.
      inline Jntt.M.invntt_1.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas_inv{1} = zetas_inv /\
  zetasctr{1} = 64 /\
  len{1} = 4 /\
  signed_bound_hq rp{2} 0 256 4
    ).
sp.

seq 1 1 : (
  r{1} = lift_array256 rp0{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zetasctr{1} = 64 /\
  len{1} = 2 /\
  start{1} = 256 /\
  to_uint start{2} = 256 /\
  to_uint k{2} = 63 /\
  zeta_temp{2} = Jntt.zetas /\
  to_uint len{2} = 2 /\
  signed_bound_hq rp0{2} 0 256 4
    ).
while (
  r{1} = lift_array256 rp0{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 2 /\
  to_uint len{2} = 2 /\
  zeta_temp{2} = Jntt.zetas /\
  start{1} = to_uint start{2} /\
  zetasctr{1} + to_uint k{2} = 127 /\
  0 <= start{1} <= 256 /\
  0 <= zetasctr{1} <= 64 /\
  start{1} = 4 * zetasctr{1} /\
  signed_bound_hq rp0{2} 0 256 4 /\
  (forall k, start{1} <= k < start{1} + 2 /\ k < 256 => b16 rp0{2}.[k] (2*hq)) /\
  (forall k, start{1} + 2 <= k < start{1} + 4 /\ k < 256 => b16 rp0{2}.[k] (2*hq)) /\
  (forall k, start{1} + 4 <= k < 256 => b16 rp0{2}.[k] (2*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp0{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 2 /\
  to_uint len{2} = 2 /\
  zeta_temp{2} = Jntt.zetas /\
  j{1} = to_uint j{2} /\
  start{1} = to_uint start{2} /\
  j{1} = start{1} + 2 /\
  0 <= start{1} /\ start{1} + 2 * 2 <= 256 /\
  zetasctr{1} + to_uint k{2} = 127 /\
  0 <= zetasctr{1} <= 64 /\
  start{1} = 4 * (zetasctr{1} - 1) /\
  signed_bound_hq rp0{2} 0 256 4 /\
  (forall k, start{1} + 2 <= k < start{1} + 4 /\ k < 256 => b16 rp0{2}.[k] (2*hq)) /\
  (forall k, start{1} + 4 <= k < 256 => b16 rp0{2}.[k] (2*hq))
); last first.
wp; skip => />.
move => &1 &2 [#] *.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
- move => k0 k0_lb k0_ub k0_lt.
  by smt().
  by smt().
- move => k0 k0_lb k0_ub.
    by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
    by smt().
while (
  r{1} = lift_array256 rp0{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 2 /\
  to_uint len{2} = 2 /\
  j{1} = to_uint j{2} /\
  start{1} <= j{1} <= start{1} + 2 /\
  to_uint cmp{2} = start{1} + 2 /\
  start{1} = to_uint start{2} /\
  0 <= start{1} /\ start{1} + 2 * 2 <= 256 /\
  signed_bound_hq rp0{2} 0 256 4 /\
  (forall k, j{1} <= k < start{1} + 2 => b16 rp0{2}.[k] (2*hq)) /\
  (forall k, start{1} + 2 <= k < start{1} + 4 => b16 rp0{2}.[k] (2*hq)) /\
  (forall k, start{1} + 4 <= k < 256 => b16 rp0{2}.[k] (2*hq)) /\
  zeta_{1} = NTT_Fq.zetas_inv.[126 - to_uint k{2}] /\
  zeta_0{2} = - Jntt.zetas.[to_uint k{2} + 1] /\
  0 <= 126 - to_uint k{2} < 127
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint a_jlen{2}) (to_sint zeta_0{2})).
    skip.
move => &1 &2 [rp0_R [#] offset_eq aj_eq t_eq rp0_eq ajlen_eq [#] lift_eq zetas_inv_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_bnd j_lt j_ult].
move => j_ult_cmp.
split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j{2} + len{2}) = to_uint j{2} + 2.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j{2} < 256 by smt().
    have jl_bound : 0 <= to_uint j{2} + 2 < 256 by smt().
    do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j{2}); last first.
+ move => neq_j.
  case (x = to_uint j{2} + 2); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..6: smt().
    rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    simplify.
    rewrite (set_neqiE); 1,2: smt().
rewrite rp0_eq (set_neqiE); 1,2: smt().
by done.
move => eq_jl.
    rewrite eq_jl.
rewrite set_eqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
    rewrite set_neqiE; 1,2: smt().
rewrite /lift_array256 mapiE; first by smt().
simplify.
    rewrite set_eqiE; 1,2: smt().
rewrite result_eq.
rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
simplify.
    rewrite j_eq len1  ajlen_eq rp0_eq set_neqiE; 1,2: smt().
rewrite aj_eq offset_eq jlen_eq.
have bnd_j : b16 rp0_R.[to_uint j{2}] (2*hq).
+ by apply (unproc_left (to_uint j{2})); smt().
have bnd_jl : b16 rp0_R.[to_uint j{2} + 2] (2*hq).
    + by apply (unproc_right (to_uint j{2} + 2)); smt().
rewrite to_sintB_small.
    + rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
    rewrite zeta_jas.
rewrite -zetas_corr /array128_plan mapiE; first by smt().
    rewrite /=.
have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
    rewrite to_sintN.
    + rewrite sint_enc.
apply (zetas_enc_strict_bnd (to_uint k{2} + 1)); smt().
rewrite sint_enc.
have H_mod : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
+ move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2]) * - smod (asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2]) * (-(asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q * qinv))).
    + apply H_mod.
  pose diff := to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2].
    pose enc := asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q * qinv.
  have -> : diff * - smod enc R2 = (-diff) * smod enc R2 by ring.
  have -> : diff * -enc = (-diff) * enc by ring.
    by rewrite -modzMmr smod_congr modzMmr.
have -> : inFq
  (Fq.Plantard16.PLAN_MULRED
     ((to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2]) *
      - asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q * qinv)) = inFq
  (Fq.Plantard16.PLAN_MULRED
     (((to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2]) *
      (- (asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q))) * qinv)).
+ by congr; congr; ring.
        rewrite -Fq.Plantard16.PLAN_MULRED_eq.

have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd_j : b16 rp0_R.[to_uint j{2}] (2*hq) by apply (unproc_left (to_uint j{2})); smt().
have coeff_bnd_jl : b16 rp0_R.[to_uint j{2} + 2] (2*hq) by apply (unproc_right (to_uint j{2} + 2)); smt().
have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2]) * (- asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ pose c := to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2].
  pose z := asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q.
  have hc : -(4*hq) <= c < 4*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
  have hz : 0 <= z < q by done.
  have hprod_lb : -(4*hq) * q <= c * (-z) by smt().
  have hprod_ub : c * (-z) < 4*hq * q by smt().
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2]) * (- asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q))) = inFq ((to_sint rp0_R.[to_uint j{2}] - to_sint rp0_R.[to_uint j{2} + 2]) * (- asint NTT_Fq.zetas.[to_uint k{2} + 1] * (-R2) %% q) * 1400).
+ have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
        rewrite plan_inFq.
        rewrite !inFqM inFqN inFqM_mod.
rewrite zeta_abs zetas_inv_neg. by smt().
        rewrite inFqB -ZqRing.mulrA.
have -> :
((- inFq (asint NTT_Fq.zetas.[to_uint k{2} + 1]) * inFq (-R2)) * inFq 1400) = ((- inFq (asint NTT_Fq.zetas.[to_uint k{2} + 1]))).
+ have h : inFq (-R2) * inFq 1400 = inFq 1.

  + rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
have -> : (- inFq (asint NTT_Fq.zetas.[to_uint k{2} + 1]) * inFq (-R2)) * inFq 1400 = - inFq (asint NTT_Fq.zetas.[to_uint k{2} + 1]) * (inFq (-R2) * inFq 1400) by ring.
  by rewrite h ZqRing.mulr1.
rewrite asintK.
have -> : 127 - (126 - to_uint k{2}) = to_uint k{2} + 1 by ring.
  by ring.

move => eq_j.
  rewrite eq_j.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
  rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
by smt().
simplify.
rewrite rp0_eq offset_eq jlen_eq set_neqiE; 1,2: smt().
rewrite t_eq aj_eq offset_eq jlen_eq.
rewrite set_eqiE; 1,2: smt().
rewrite to_sintD_small.
+ have bnd_j : b16 rp0_R.[to_uint j{2}] (2*hq) by apply (unproc_left (to_uint j{2})); smt().
  have bnd_jl : b16 rp0_R.[to_uint j{2} + 2] (2*hq) by apply (unproc_right (to_uint j{2} + 2)); smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
rewrite inFqD.
  by rewrite j_eq len1.
  by done.
  by smt().
  by smt().
  by rewrite to_uintD_small /=; smt().
  by smt().
  by smt().
  by smt().
  by smt().
  by smt().
  by smt().
  rewrite /signed_bound_hq => k k_range.
case (k = to_uint offset{2}); first last.
+ move => neq.
  rewrite set_neqiE; 1,2: smt().
  move: (signed_bnd k k_range).
  rewrite /signed_bound_hq /b16 /hq.
rewrite rp0_eq.
case (k = to_uint j{2}) => [eq_k | neq_k].
+ rewrite eq_k set_eqiE; 1,2: smt().
  rewrite t_eq aj_eq.
  have bnd_j := unproc_left (to_uint j{2}) _. smt().
  have bnd_jl : b16 rp0_R.[to_uint j{2} + 2] (2*hq).
  + rewrite -jlen_eq -offset_eq. apply (unproc_right (to_uint offset{2}) _). smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl.
  rewrite to_sintD_small. smt(qE).
  rewrite /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
by move => /#.
move => eq_k.
rewrite eq_k set_eqiE; 1,2: smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp0_eq set_neqiE; 1,2: smt().
  by apply (unproc_left k0); smt().
move => k0 k0_range.
case (k0 = to_uint offset{2}) => [eq_off | neq_off].
+ rewrite eq_off set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite rp0_eq set_neqiE; 1,2: smt().
  by apply (unproc_right k0); smt().
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp0_eq set_neqiE; 1,2: smt().
  by apply (beyond k0); smt().
  by auto.
  by auto.
  by smt().
  by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
move => h. rewrite ultE to_uintD_small /= in h; smt().
wp; skip => />.
move => &1 [#] k_R zeta_jas k_eq j_init cmp_init zetasctr_L zeta_abs zetasctr_eq j_init2 lift_eq zetas_inv_eq len1 len2 zeta_temp_eq start_eq.
  do split.
  by smt().
  by rewrite to_uintD_small; smt().
  by smt().
by move => k0 k0_lb k0_ub; have := zetas_inv_eq k0 _; smt().
by move => k0 k0_lb k0_ub; have := len1 k0 _; smt().
  congr. rewrite to_uintB. by rewrite uleE; smt(W64.to_uint_cmp). by smt().
  congr. congr. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
  rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
move => _. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
  by rewrite ultE to_uintD_small; smt().
  by rewrite ultE to_uintD_small /=; smt().
move => j_R rp0_R j_not_lt j_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r beyond2 _ _ _ _.
  do split.
- by smt(ultE).
- by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
- by smt().
- by smt().
move => k0 k0_lb k0_ub k0_lt.
have := bnd2 k0 _. by smt().
rewrite /signed_bound_hq /b16 /hq.
move => _. have := unproc_r k0 _. by smt(). by smt().

skip => />.
move => &1 bnd.
do split.
- by rewrite /signed_bound_hq /b16 /hq => k k_range; move: (bnd k k_range); rewrite /signed_bound_hq /b16 /hq /#.
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
move => zetasctr_L k_R rp0_R start_R start_not_lt start_not_ult _ zctr_sum start_lb start_ub zctr_lb zctr_ub start_zctr bnd2 _ _ _.
by smt(ultE).
auto => /> *.

(* Inverse Layer 2 *)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.invntt_2.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas_inv{1} = zetas_inv /\
  zetasctr{1} = 96 /\
  len{1} = 8 /\
  signed_bound_hq rp{2} 0 256 8
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp1{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zetasctr{1} = 96 /\
  len{1} = 4 /\
  start{1} = 256 /\
  to_uint start0{2} = 256 /\
  to_uint k0{2} = 31 /\
  zeta_temp0{2} = Jntt.zetas /\
  to_uint len0{2} = 4 /\
  signed_bound_hq rp1{2} 0 256 8
).
while (
  r{1} = lift_array256 rp1{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 4 /\
  to_uint len0{2} = 4 /\
  zeta_temp0{2} = Jntt.zetas /\
  start{1} = to_uint start0{2} /\
  zetasctr{1} + to_uint k0{2} = 127 /\
  0 <= start{1} <= 256 /\
  64 <= zetasctr{1} <= 96 /\
  start{1} = 8 * (zetasctr{1} - 64) /\
  signed_bound_hq rp1{2} 0 256 8 /\
  (forall k, start{1} <= k < start{1} + 4 /\ k < 256 => b16 rp1{2}.[k] (4*hq)) /\
  (forall k, start{1} + 4 <= k < start{1} + 8 /\ k < 256 => b16 rp1{2}.[k] (4*hq)) /\
  (forall k, start{1} + 8 <= k < 256 => b16 rp1{2}.[k] (4*hq))
).
sp.
seq 1 1 : (
  r{1} = lift_array256 rp1{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 4 /\
  to_uint len0{2} = 4 /\
  zeta_temp0{2} = Jntt.zetas /\
  j{1} = to_uint j0{2} /\
  start{1} = to_uint start0{2} /\
  j{1} = start{1} + 4 /\
  0 <= start{1} /\ start{1} + 2 * 4 <= 256 /\
  zetasctr{1} + to_uint k0{2} = 127 /\
  64 <= zetasctr{1} <= 96 /\
  start{1} = 8 * (zetasctr{1} - 65) /\
  signed_bound_hq rp1{2} 0 256 8 /\
  (forall k, start{1} + 4 <= k < start{1} + 8 /\ k < 256 => b16 rp1{2}.[k] (4*hq)) /\
  (forall k, start{1} + 8 <= k < 256 => b16 rp1{2}.[k] (4*hq))
); last first.
wp; skip => />.
move => &1 &2 [#] *.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
- move => k0 k0_lb k0_ub k0_lt.
  by smt().
  by smt().
- move => k0 k0_lb k0_ub.
    by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
    by smt().
while (
  r{1} = lift_array256 rp1{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 4 /\
  to_uint len0{2} = 4 /\
  j{1} = to_uint j0{2} /\
  start{1} <= j{1} <= start{1} + 4 /\
  to_uint cmp0{2} = start{1} + 4 /\
  start{1} = to_uint start0{2} /\
  0 <= start{1} /\ start{1} + 2 * 4 <= 256 /\
  signed_bound_hq rp1{2} 0 256 8 /\
  (forall k, j{1} <= k < start{1} + 4 => b16 rp1{2}.[k] (4*hq)) /\
  (forall k, start{1} + 4 <= k < start{1} + 8 => b16 rp1{2}.[k] (4*hq)) /\
  (forall k, start{1} + 8 <= k < 256 => b16 rp1{2}.[k] (4*hq)) /\
  zeta_{1} = NTT_Fq.zetas_inv.[126 - to_uint k0{2}] /\
  zeta_00{2} = - Jntt.zetas.[to_uint k0{2} + 1] /\
  0 <= 126 - to_uint k0{2} < 127
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint a_jlen0{2}) (to_sint zeta_00{2})).
    skip.
move => &1 &2 [rp1_R [#] offset_eq aj_eq t_eq rp1_eq ajlen_eq [#] lift_eq zetas_inv_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_bnd j_lt j_ult].
move => j_ult_cmp.
split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j0{2} + len0{2}) = to_uint j0{2} + 4.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j0{2} < 256 by smt().
have jl_bound : 0 <= to_uint j0{2} + 4 < 256 by smt().
do split.
apply Array256.ext_eq => x xb.
case (x = to_uint j0{2}); last first.
+ move => neq_j.
  case (x = to_uint j0{2} + 4); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..6: smt().
    rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    simplify.
    rewrite (set_neqiE); 1,2: smt().
    rewrite rp1_eq (set_neqiE); 1,2: smt().
    by done.
  move => eq_jl.
  rewrite eq_jl.
  rewrite set_eqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
  rewrite /lift_array256 mapiE; first by smt().
  simplify.
  rewrite set_eqiE; 1,2: smt().
  rewrite result_eq.
  rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
  simplify.
  rewrite j_eq len1 ajlen_eq rp1_eq set_neqiE; 1,2: smt().
  rewrite aj_eq offset_eq jlen_eq.
  have bnd_j : b16 rp1_R.[to_uint j0{2}] (4*hq).
  + by apply (unproc_left (to_uint j0{2})); smt().
  have bnd_jl : b16 rp1_R.[to_uint j0{2} + 4] (4*hq).
  + by apply (unproc_right (to_uint j0{2} + 4)); smt().
  rewrite to_sintB_small.
  + rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
  rewrite zeta_jas.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  rewrite to_sintN.
  + rewrite sint_enc.
    apply (zetas_enc_strict_bnd (to_uint k0{2} + 1)); smt().
  rewrite sint_enc.
  have H_mod : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
  + move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
  have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4]) * - smod (asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4]) * (-(asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q * qinv))).
  + apply H_mod.
    pose diff := to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4].
    pose enc := asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q * qinv.
    have -> : diff * - smod enc R2 = (-diff) * smod enc R2 by ring.
    have -> : diff * -enc = (-diff) * enc by ring.
    by rewrite -modzMmr smod_congr modzMmr.
  have -> : inFq
    (Fq.Plantard16.PLAN_MULRED
       ((to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4]) *
        - asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q * qinv)) = inFq
    (Fq.Plantard16.PLAN_MULRED
       (((to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4]) *
        (- (asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q))) * qinv)).
  + by congr; congr; ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd_j : b16 rp1_R.[to_uint j0{2}] (4*hq) by apply (unproc_left (to_uint j0{2})); smt().
  have coeff_bnd_jl : b16 rp1_R.[to_uint j0{2} + 4] (4*hq) by apply (unproc_right (to_uint j0{2} + 4)); smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4]) * (- asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + pose c := to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4].
    pose z := asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q.
    have hc : -(8*hq) <= c < 8*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
    have hz : 0 <= z < q by done.
    have hprod_lb : -(8*hq) * q <= c * (-z) by smt().
    have hprod_ub : c * (-z) < 8*hq * q by smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4]) * (- asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q))) = inFq ((to_sint rp1_R.[to_uint j0{2}] - to_sint rp1_R.[to_uint j0{2} + 4]) * (- asint NTT_Fq.zetas.[to_uint k0{2} + 1] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM inFqN inFqM_mod.
  rewrite zeta_abs zetas_inv_neg. by smt().
  rewrite inFqB -ZqRing.mulrA.
  have -> :
    ((- inFq (asint NTT_Fq.zetas.[to_uint k0{2} + 1]) * inFq (-R2)) * inFq 1400) = ((- inFq (asint NTT_Fq.zetas.[to_uint k0{2} + 1]))).
  + have h : inFq (-R2) * inFq 1400 = inFq 1.
    + rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
    have -> : (- inFq (asint NTT_Fq.zetas.[to_uint k0{2} + 1]) * inFq (-R2)) * inFq 1400 = - inFq (asint NTT_Fq.zetas.[to_uint k0{2} + 1]) * (inFq (-R2) * inFq 1400) by ring.
    by rewrite h ZqRing.mulr1.
  rewrite asintK.
  have -> : 127 - (126 - to_uint k0{2}) = to_uint k0{2} + 1 by ring.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
by smt().
simplify.
rewrite rp1_eq offset_eq jlen_eq set_neqiE; 1,2: smt().
rewrite t_eq aj_eq offset_eq jlen_eq.
rewrite set_eqiE; 1,2: smt().
rewrite to_sintD_small.
+ have bnd_j : b16 rp1_R.[to_uint j0{2}] (4*hq) by apply (unproc_left (to_uint j0{2})); smt().
  have bnd_jl : b16 rp1_R.[to_uint j0{2} + 4] (4*hq) by apply (unproc_right (to_uint j0{2} + 4)); smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
rewrite inFqD.
by rewrite j_eq len1.
by done.
by smt().
by smt().
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint offset0{2}); first last.
+ move => neq.
  rewrite set_neqiE; 1,2: smt().
  move: (signed_bnd k k_range).
  rewrite /signed_bound_hq /b16 /hq.
  rewrite rp1_eq.
  case (k = to_uint j0{2}) => [eq_k | neq_k].
  + rewrite eq_k set_eqiE; 1,2: smt().
    rewrite t_eq aj_eq.
    have bnd_j := unproc_left (to_uint j0{2}) _. smt().
    have bnd_jl : b16 rp1_R.[to_uint j0{2} + 4] (4*hq).
    + rewrite -jlen_eq -offset_eq. apply (unproc_right (to_uint offset0{2}) _). smt().
    rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl.
    rewrite to_sintD_small. smt(qE).
    rewrite /hq /q => /#.
  + rewrite set_neqiE; 1,2: smt().
    by move => /#.
move => eq_k.
rewrite eq_k set_eqiE; 1,2: smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite /b16 /hq /q => /#.
(* unproc_left *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp1_eq set_neqiE; 1,2: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
move => k0 k0_range.
case (k0 = to_uint offset0{2}) => [eq_off | neq_off].
+ rewrite eq_off set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite rp1_eq set_neqiE; 1,2: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp1_eq set_neqiE; 1,2: smt().
by apply (beyond k0); smt().
by auto.
by auto.
by smt().
by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
move => h. rewrite ultE to_uintD_small /= in h; smt().
wp; skip => />.
move => &1 [#] k0_R zeta_jas k_eq j_init cmp_init zetasctr_L zeta_abs zetasctr_eq j_init2 lift_eq zetas_inv_eq len1 len2 zeta_temp_eq start_eq.
do split.
by smt().
by rewrite to_uintD_small; smt().
by smt().
by move => k0 k0_lb k0_ub; have := zetas_inv_eq k0 _; smt().
by move => k0 k0_lb k0_ub; have := len1 k0 _; smt().
congr. rewrite to_uintB. by rewrite uleE; smt(W64.to_uint_cmp). by smt().
congr. congr. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
move => _. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
by rewrite ultE to_uintD_small; smt().
by rewrite ultE to_uintD_small /=; smt().
move => j0_R rp1_R j_not_lt j_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r beyond2 _ _ _ _.
do split.
- by smt(ultE).
- by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
- by smt().
- by smt().
move => k0 k0_lb k0_ub k0_lt.
have := bnd2 k0 _. by smt().
rewrite /signed_bound_hq /b16 /hq.
move => _. have := unproc_r k0 _. by smt(). by smt().
skip => />.
move => &1 bnd.
do split.
- by rewrite /signed_bound_hq /b16 /hq => k k_range; move: (bnd k k_range); rewrite /signed_bound_hq /b16 /hq /#.
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
move => zetasctr_L k0_R rp1_R start0_R start_not_lt start_not_ult _ zctr_sum start_lb start_ub zctr_lb zctr_ub start_zctr bnd2 _ _ _.
by smt(ultE).
auto => /> *.

(* Inverse Layer 3 *)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.invntt_3.
seq 3 9: (
  r{1} = lift_array256 rp{2} /\
  zetas_inv{1} = zetas_inv /\
  zetasctr{1} = 112 /\
  len{1} = 16 /\
  signed_bound_hq rp{2} 0 256 1
).
    sp.

seq 1 1 : (
  r{1} = lift_array256 rp2{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zetasctr{1} = 112 /\
  len{1} = 8 /\
  start{1} = 256 /\
  to_uint start1{2} = 256 /\
  to_uint k1{2} = 15 /\
  zeta_temp1{2} = Jntt.zetas /\
  zeta_reduce{2} = Jntt.zetas.[0] /\
  to_uint len1{2} = 8 /\
  signed_bound_hq rp2{2} 0 256 1
).
while (
  r{1} = lift_array256 rp2{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 8 /\
  to_uint len1{2} = 8 /\
  zeta_temp1{2} = Jntt.zetas /\
  zeta_reduce{2} = Jntt.zetas.[0] /\
  start{1} = to_uint start1{2} /\
  zetasctr{1} + to_uint k1{2} = 127 /\
  0 <= start{1} <= 256 /\
  96 <= zetasctr{1} <= 112 /\
  start{1} = 16 * (zetasctr{1} - 96) /\
  signed_bound_hq rp2{2} 0 256 8 /\
  (forall k, 0 <= k < start{1} => b16 rp2{2}.[k] (1*hq)) /\
  (forall k, start{1} <= k < start{1} + 8 /\ k < 256 => b16 rp2{2}.[k] (8*hq)) /\
  (forall k, start{1} + 8 <= k < start{1} + 16 /\ k < 256 => b16 rp2{2}.[k] (8*hq)) /\
  (forall k, start{1} + 16 <= k < 256 => b16 rp2{2}.[k] (8*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp2{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 8 /\
  to_uint len1{2} = 8 /\
  zeta_temp1{2} = Jntt.zetas /\
  zeta_reduce{2} = Jntt.zetas.[0] /\
  j{1} = to_uint j1{2} /\
  start{1} = to_uint start1{2} /\
  j{1} = start{1} + 8 /\
  0 <= start{1} /\ start{1} + 2 * 8 <= 256 /\
  zetasctr{1} + to_uint k1{2} = 127 /\
  96 <= zetasctr{1} <= 112 /\
  start{1} = 16 * (zetasctr{1} - 97) /\
  signed_bound_hq rp2{2} 0 256 8 /\
  (forall k, 0 <= k < start{1} => b16 rp2{2}.[k] (1*hq)) /\
  (forall k, start{1} <= k < start{1} + 8 => b16 rp2{2}.[k] (1*hq)) /\
  (forall k, start{1} + 8 <= k < start{1} + 16 => b16 rp2{2}.[k] (1*hq)) /\
  (forall k, start{1} + 16 <= k < 256 => b16 rp2{2}.[k] (8*hq))
); last first.
wp; skip => />.
move => &1 &2 [#] *.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
- move => k0 k0_range.
by smt().
  by smt().
  by smt().
- move => k0 k0_lb k0_ub.
    by smt().
move => h.
by  rewrite ultE to_uintD_small; smt().
by move => h; rewrite ultE to_uintD_small /= in h; smt().
while (
  r{1} = lift_array256 rp2{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 8 /\
  to_uint len1{2} = 8 /\
  zeta_reduce{2} = Jntt.zetas.[0] /\
  j{1} = to_uint j1{2} /\
  start{1} <= j{1} <= start{1} + 8 /\
  to_uint cmp1{2} = start{1} + 8 /\
  start{1} = to_uint start1{2} /\
  0 <= start{1} /\ start{1} + 2 * 8 <= 256 /\
  signed_bound_hq rp2{2} 0 256 8 /\
  (forall k, 0 <= k < start{1} => b16 rp2{2}.[k] (1*hq)) /\
  (forall k, start{1} <= k < j{1} => b16 rp2{2}.[k] (1*hq)) /\
  (forall k, start{1} + 8 <= k < j{1} + 8 => b16 rp2{2}.[k] (1*hq)) /\
  (forall k, j{1} <= k < start{1} + 8 => b16 rp2{2}.[k] (8*hq)) /\
  (forall k, j{1} + 8 <= k < start{1} + 16 => b16 rp2{2}.[k] (8*hq)) /\
  (forall k, start{1} + 16 <= k < 256 => b16 rp2{2}.[k] (8*hq)) /\
  zeta_{1} = NTT_Fq.zetas_inv.[126 - to_uint k1{2}] /\
  zeta_01{2} = - Jntt.zetas.[to_uint k1{2} + 1] /\
  0 <= 126 - to_uint k1{2} < 127
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint a_jlen1{2}) (to_sint zeta_01{2})).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint t1{2}) (to_sint zeta_reduce{2})).
skip.
move => &1 &2 [#] offset_eq ajlen_eq aj_eq t_eq [#] lift_eq zetas_inv_eq len1 len2 zeta_red_eq j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd processed proc_j proc_off unproc_left unproc_right beyond zeta_abs zeta_jas k_lb k_ub.
move => j_lt j_ult.
split; first by done.
move => _ result_plus result_plus_eq.
split; first by done.
move => _ result_minus result_minus_eq.
have jlen_eq : to_uint (j1{2} + len1{2}) = to_uint j1{2} + 8.
by rewrite to_uintD_small /#.
have j_bound : 0 <= to_uint j1{2} < 256 by smt().
have jl_bound : 0 <= to_uint j1{2} + 8 < 256 by smt().
do split.
(* lift_array256 equality - three cases *)
    apply Array256.ext_eq => x xb.
case (x = to_uint j1{2}); last first.
+ move => neq_j.
  case (x = to_uint j1{2} + 8); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..6: smt().
    rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    simplify.
    rewrite (set_neqiE); 1,2: smt().
    rewrite (set_neqiE); 1,2: smt().
    by smt().
  (* minus arm: x = j + 8 *)
  move => eq_jl.
  rewrite eq_jl.
  rewrite /lift_array256 mapiE; first by smt().
  simplify.
  rewrite offset_eq jlen_eq set_eqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
    rewrite set_eqiE; 1,2: smt().
rewrite result_minus_eq.
  have -> : to_sint (a_j1{2} - rp2{2}.[to_uint j1{2} <- result_plus].[to_uint offset1{2}]) = to_sint (rp2{2}.[to_uint j1{2}] - rp2{2}.[to_uint j1{2} + 8]).
  + congr. congr.  
    rewrite offset_eq jlen_eq set_neqiE; 1,2: smt(). by done.
  (* Plantard bridge for minus arm *)
  rewrite to_sintB_small.
  + have bnd_j : b16 rp2{2}.[to_uint j1{2}] (8*hq) by apply (unproc_left (to_uint j1{2})); smt().
    have bnd_jl : b16 rp2{2}.[to_uint j1{2} + 8] (8*hq) by apply (unproc_right (to_uint j1{2} + 8)); smt().
    rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
  rewrite zeta_jas.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  rewrite to_sintN.
  + rewrite sint_enc.
    apply (zetas_enc_strict_bnd (to_uint k1{2} + 1)); smt().
  rewrite sint_enc.
  have H_mod : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
  + move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
  have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8]) * - smod (asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8]) * (-(asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q * qinv))).
  + apply H_mod.
    pose diff := to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8].
    pose enc := asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q * qinv.
    have -> : diff * - smod enc R2 = (-diff) * smod enc R2 by ring.
    have -> : diff * -enc = (-diff) * enc by ring.
    by rewrite -modzMmr smod_congr modzMmr.
  have -> : inFq
    (Fq.Plantard16.PLAN_MULRED
       ((to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8]) *
        - asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q * qinv)) = inFq
    (Fq.Plantard16.PLAN_MULRED
       (((to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8]) *
        (- (asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q))) * qinv)).
  + by congr; congr; ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd_j : b16 rp2{2}.[to_uint j1{2}] (8*hq) by apply (unproc_left (to_uint j1{2})); smt().
  have coeff_bnd_jl : b16 rp2{2}.[to_uint j1{2} + 8] (8*hq) by apply (unproc_right (to_uint j1{2} + 8)); smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8]) * (- asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + pose c := to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8].
    pose z := asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q.
    have hc : -(16*hq) <= c < 16*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
    have hz : 0 <= z < q by done.
    have hprod_lb : -(16*hq) * q <= c * (-z) by smt().
    have hprod_ub : c * (-z) < 16*hq * q by smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8]) * (- asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q))) = inFq ((to_sint rp2{2}.[to_uint j1{2}] - to_sint rp2{2}.[to_uint j1{2} + 8]) * (- asint NTT_Fq.zetas.[to_uint k1{2} + 1] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM inFqN inFqM_mod.
  rewrite zeta_abs zetas_inv_neg. by smt().
  rewrite inFqB -ZqRing.mulrA.
  have -> :
    ((- inFq (asint NTT_Fq.zetas.[to_uint k1{2} + 1]) * inFq (-R2)) * inFq 1400) = ((- inFq (asint NTT_Fq.zetas.[to_uint k1{2} + 1]))).
  + have h : inFq (-R2) * inFq 1400 = inFq 1.
    + rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
    have -> : (- inFq (asint NTT_Fq.zetas.[to_uint k1{2} + 1]) * inFq (-R2)) * inFq 1400 = - inFq (asint NTT_Fq.zetas.[to_uint k1{2} + 1]) * (inFq (-R2) * inFq 1400) by ring.
    by rewrite h ZqRing.mulr1.
  rewrite asintK.
  have -> : 127 - (126 - to_uint k1{2}) = to_uint k1{2} + 1 by ring.
  have -> : r{1}.[j{1}] = inFq (to_sint rp2{2}.[to_uint j1{2}]).
  + rewrite lift_eq /lift_array256 mapiE; first by smt(). by rewrite j_eq.
  have -> : r{1}.[j{1} + len{1}] = inFq (to_sint rp2{2}.[to_uint j1{2} + 8]).
  + rewrite lift_eq /lift_array256 mapiE; first by smt(). by rewrite j_eq len1.
  by ring.
(* plus arm: x = j *)
move => eq_j.
rewrite eq_j.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
rewrite /lift_array256 mapiE; first by smt().
simplify.
rewrite offset_eq jlen_eq set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
rewrite result_plus_eq zeta_red_eq t_eq aj_eq ajlen_eq offset_eq jlen_eq.
rewrite to_sintD_small.
+ have bnd_j : b16 rp2{2}.[to_uint j1{2}] (8*hq) by apply (unproc_left (to_uint j1{2})); smt().
  have bnd_jl : b16 rp2{2}.[to_uint j1{2} + 8] (8*hq) by apply (unproc_right (to_uint j1{2} + 8)); smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
rewrite -zetas_corr /array128_plan mapiE; first by smt().
rewrite /=.
have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[0] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[0] * (-R2) %% q * qinv) R2.
+ rewrite W32.to_sintE W32.of_uintK.
  rewrite -(Fq.smod_W32).
  rewrite /W32.smod /R2 /L /=.
  rewrite smodE (smod_congr _ 4294967296) -smodE.
  by trivial.
rewrite sint_enc.
have H_mod2 : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
+ move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) * smod (asint NTT_Fq.zetas.[0] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) * (asint NTT_Fq.zetas.[0] * (-R2) %% q * qinv)).
+ apply H_mod2.
  by rewrite -modzMmr smod_congr modzMmr.
have -> : (to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) * (asint NTT_Fq.zetas.[0] * (-R2) %% q * qinv) = ((to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) * (asint NTT_Fq.zetas.[0] * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have coeff_bnd_j : b16 rp2{2}.[to_uint j1{2}] (8*hq) by apply (unproc_left (to_uint j1{2})); smt().
have coeff_bnd_jl : b16 rp2{2}.[to_uint j1{2} + 8] (8*hq) by apply (unproc_right (to_uint j1{2} + 8)); smt().
have z_bnd : 0 <= asint NTT_Fq.zetas.[0] * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) * (asint NTT_Fq.zetas.[0] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ pose c := to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8].
  pose z := asint NTT_Fq.zetas.[0] * (-R2) %% q.
  have hc : -(16*hq) <= c < 16*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
  have hz : 0 <= z < q by done.
  have hprod_lb : -(16*hq) * q <= c * z.
  + have := hz. have := hc. rewrite /hq /q /=.
    move => h1 h2.
    case (0 <= c) => hc_sign.
    - have : 0 <= z by smt().
      move => hz2.
      have : 0 <= c * z by apply IntOrder.mulr_ge0 => //.
      smt().
    - have hcn : c < 0 by smt().
      have hz0 : 0 <= z by smt().
      have hmc : 0 <= -c by smt().
      have hh : 0 <= (-c) * z by apply IntOrder.mulr_ge0 => //.
      have hc1 : -26640 <= c by smt().
      have hz1 : z <= 3328 by smt().
      have hpmul : (-c) * z <= 26640 * 3328.
      + apply IntOrder.ler_pmul => //; smt().
      have heq : c * z = -((-c) * z) by ring.
      rewrite heq. smt().
  have hprod_ub : c * z < 16*hq * q.
  + have h1 := hz. have h2 := hc. rewrite /hq /q /= in h2. rewrite /q /= in h1.
    case (0 <= c) => hc_sign.
     + have hc1 : c <= 26639 by smt().
        have hz1 : z <= 3328 by smt().
        have : c * z <= 26639 * 3328.
        + apply IntOrder.ler_pmul => //; smt().
        rewrite /hq /q /= /#.
    - have hcn : c < 0 by smt().
      have hz0 : 0 <= z by smt().
      have hmc : 0 <= -c by smt().
      have h : 0 <= (-c) * z by apply IntOrder.mulr_ge0 => //.
      have : c * z = -((-c) * z) by ring.
      rewrite /hq /q /= /#.
  rewrite /q /R /R2 /L /plan_alpha /hq /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) * (asint NTT_Fq.zetas.[0] * (-R2) %% q))) = inFq ((to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) * (asint NTT_Fq.zetas.[0] * (-R2) %% q) * 1400).
+ have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM inFqM_mod.
have -> : inFq (to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) *
  (inFq (asint NTT_Fq.zetas.[0]) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp2{2}.[to_uint j1{2}] + to_sint rp2{2}.[to_uint j1{2} + 8]) *
    (inFq (asint NTT_Fq.zetas.[0]) * (inFq (-R2) * inFq 1400)).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
have -> : NTT_Fq.zetas.[0] = inFq 1.
+ by rewrite zetasE /=.
rewrite ZqRing.mulr1.
rewrite inFqD.
rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
simplify.
by rewrite j_eq len1.
(* trivial conjuncts *)
by done.
by smt().
by smt().
by exact zeta_red_eq.
by rewrite to_uintD_small /=; smt(W64.to_uint_cmp).
by smt().
by smt().
by smt().
by smt().
      by smt().
      by smt().
(* signed_bound_hq rp2_R 0 256 8 *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint offset1{2}); first last.
+ move => neq_off.
  case (k = to_uint j1{2}); first last.
  + move => neq_j.
    rewrite set_neqiE; 1,2: smt().
    rewrite set_neqiE; 1,2: smt().
    move: (signed_bnd k k_range).
    rewrite /signed_bound_hq /b16 /hq /#.
  + move => eq_j.
    rewrite eq_j set_neqiE; 1,2: smt().
    rewrite set_eqiE; 1,2: smt().
    have bnd_res : -(q+1) %/ 2 <= to_sint result_plus <= q %/ 2.
    + rewrite result_plus_eq; apply Fq.Plantard16.plan_mulred_bnd.
    rewrite /b16 /hq /q => /#.
move => eq_off.
rewrite eq_off set_eqiE; 1,2: smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result_minus <= q %/ 2.
+ rewrite result_minus_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite /b16 /hq /q => /#.
(* processed: 0 <= k < start => 1*hq *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
by apply (processed k0); smt().
(* proc_j: start <= k < j+1 => 1*hq *)
move => k0 k0_range.
case (k0 = to_uint j1{2}) => [eq_j | neq_j].
+ rewrite eq_j set_neqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result_plus <= q %/ 2.
  + rewrite result_plus_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
  by apply (proc_j k0); smt().
(* proc_off: start+8 <= k < j+1+8 => 1*hq *)
move => k0 k0_range.
case (k0 = to_uint offset1{2}) => [eq_off | neq_off].
+ rewrite eq_off set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result_minus <= q %/ 2.
  + rewrite result_minus_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
  by apply (proc_off k0); smt().
(* unproc_left: j+1 <= k < start+8 => 8*hq *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
by apply (unproc_left k0); smt().
(* unproc_right: j+1+8 <= k < start+16 => 8*hq *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
by apply (unproc_right k0); smt().
(* beyond: start+16 <= k < 256 => 8*hq *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
by apply (beyond k0); smt().
by auto.
by auto.
by smt().
by smt().
by move => h; rewrite ultE to_uintD_small /=; smt().
by move => h; rewrite ultE to_uintD_small /= in h; smt().
    
    wp; skip => />.
    move => &1 [#] k1_R zeta_jas k_eq j_init cmp_init zetasctr_L zeta_abs zetasctr_eq j_init2 lift_eq zetas_inv_eq len1 len2 zeta_temp_eq zeta_red_eq.
    move => *.
do split.
by smt().
by rewrite to_uintD_small; smt().
      by smt().
by smt().
by smt().
by move => k2 k2_lb k2_ub; have := len1 k2 _; smt().
by move => k2 k2_lb k2_ub; have := len2 k2 _; smt().
      rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
      congr. congr. by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
    by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
move => _. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
by rewrite ultE to_uintD_small; smt().
by rewrite ultE to_uintD_small /=; smt().
move => j1_R rp2_R j_not_lt j_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r beyond2 _ _ _ _ _ _ _.
do split.
- by smt(ultE).
- by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
- by smt().
- by smt().
move => k0 k0_lb k0_ub.
have hk0 : 0 <= k0 < 256 by smt().
have := bnd2 k0 hk0.
rewrite /signed_bound_hq /b16 /hq /#.
by move => k2 k2_lb k2_ub; have := beyond2 k2 _; smt().

    skip => />.
move => &1 bnd.
      do split.
    by move => k2 k2_lb k2_ub; smt().
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
move => zetasctr_L k1_R rp2_R start1_R start_not_lt start_not_ult _ zctr_sum start_lb start_ub zctr_lb zctr_ub start_zctr bnd2 proc_all proc_j_all proc_off_all.
move => beyond_all.
have start_eq : to_uint start1_R = 256 by smt().
do split; [by smt() | by smt() | by smt() | by smt() |].
rewrite /signed_bound_hq /b16 => k hk.
by have := proc_all k _; [smt() | rewrite /hq /#].
    auto => /> *.

(* Inverse Layer 4 *)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.invntt_4.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas_inv{1} = zetas_inv /\
  zetasctr{1} = 120 /\
  len{1} = 32 /\
  signed_bound_hq rp{2} 0 256 2
).
sp.

seq 1 1 : (
  r{1} = lift_array256 rp3{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zetasctr{1} = 120 /\
  len{1} = 16 /\
  start{1} = 256 /\
  to_uint start2{2} = 256 /\
  to_uint k2{2} = 7 /\
  zeta_temp2{2} = Jntt.zetas /\
  to_uint len2{2} = 16 /\
  signed_bound_hq rp3{2} 0 256 2
).
while (
  r{1} = lift_array256 rp3{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 16 /\
  to_uint len2{2} = 16 /\
  zeta_temp2{2} = Jntt.zetas /\
  start{1} = to_uint start2{2} /\
  zetasctr{1} + to_uint k2{2} = 127 /\
  0 <= start{1} <= 256 /\
  112 <= zetasctr{1} <= 120 /\
  start{1} = 32 * (zetasctr{1} - 112) /\
  signed_bound_hq rp3{2} 0 256 2 /\
  (forall k, start{1} <= k < start{1} + 16 /\ k < 256 => b16 rp3{2}.[k] (1*hq)) /\
  (forall k, start{1} + 16 <= k < start{1} + 32 /\ k < 256 => b16 rp3{2}.[k] (1*hq)) /\
  (forall k, start{1} + 32 <= k < 256 => b16 rp3{2}.[k] (1*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp3{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 16 /\
  to_uint len2{2} = 16 /\
  zeta_temp2{2} = Jntt.zetas /\
  j{1} = to_uint j2{2} /\
  start{1} = to_uint start2{2} /\
  j{1} = start{1} + 16 /\
  0 <= start{1} /\ start{1} + 2 * 16 <= 256 /\
  zetasctr{1} + to_uint k2{2} = 127 /\
  112 <= zetasctr{1} <= 120 /\
  start{1} = 32 * (zetasctr{1} - 113) /\
  signed_bound_hq rp3{2} 0 256 2 /\
  (forall k, start{1} + 16 <= k < start{1} + 32 /\ k < 256 => b16 rp3{2}.[k] (1*hq)) /\
  (forall k, start{1} + 32 <= k < 256 => b16 rp3{2}.[k] (1*hq))
); last first.
wp; skip => />.
move => &1 &2 [#] *.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
- move => k0 k0_lb k0_ub k0_lt.
  by smt().
  by smt().
- move => k0 k0_lb k0_ub.
    by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
    by smt().

while (
  r{1} = lift_array256 rp3{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 16 /\
  to_uint len2{2} = 16 /\
  j{1} = to_uint j2{2} /\
  start{1} <= j{1} <= start{1} + 16 /\
  to_uint cmp2{2} = start{1} + 16 /\
  start{1} = to_uint start2{2} /\
  0 <= start{1} /\ start{1} + 2 * 16 <= 256 /\
  signed_bound_hq rp3{2} 0 256 2 /\
  (forall k, j{1} <= k < start{1} + 16 => b16 rp3{2}.[k] (1*hq)) /\
  (forall k, start{1} + 16 <= k < start{1} + 32 => b16 rp3{2}.[k] (1*hq)) /\
  (forall k, start{1} + 32 <= k < 256 => b16 rp3{2}.[k] (1*hq)) /\
  zeta_{1} = NTT_Fq.zetas_inv.[126 - to_uint k2{2}] /\
  zeta_02{2} = - Jntt.zetas.[to_uint k2{2} + 1] /\
  0 <= 126 - to_uint k2{2} < 127
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint a_jlen2{2}) (to_sint zeta_02{2})).
    skip.
move => &1 &2 [rp3_R [#] offset_eq aj_eq t_eq rp3_eq ajlen_eq [#] lift_eq zetas_inv_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_bnd j_lt j_ult j_ult_cmp].
split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j2{2} + len2{2}) = to_uint j2{2} + 16.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j2{2} < 256 by smt().
have jl_bound : 0 <= to_uint j2{2} + 16 < 256 by smt().
do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j2{2}); last first.
+ move => neq_j.
  case (x = to_uint j2{2} + 16); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..6: smt().
    rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    simplify.
    rewrite (set_neqiE); 1,2: smt().
    rewrite rp3_eq (set_neqiE); 1,2: smt().
    by done.
  move => eq_jl.
  rewrite eq_jl.
  rewrite set_eqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
  rewrite /lift_array256 mapiE; first by smt().
  simplify.
  rewrite set_eqiE; 1,2: smt().
  rewrite result_eq.
  rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
  simplify.
  rewrite j_eq len1 ajlen_eq rp3_eq set_neqiE; 1,2: smt().
  rewrite aj_eq offset_eq jlen_eq.
  have bnd_j : b16 rp3_R.[to_uint j2{2}] (1*hq).
  + by apply (unproc_left (to_uint j2{2})); smt().
  have bnd_jl : b16 rp3_R.[to_uint j2{2} + 16] (1*hq).
  + by apply (unproc_right (to_uint j2{2} + 16)); smt().
  rewrite to_sintB_small.
  + rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
  rewrite zeta_jas.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  rewrite to_sintN.
  + rewrite sint_enc.
    apply (zetas_enc_strict_bnd (to_uint k2{2} + 1)); smt().
  rewrite sint_enc.
  have H_mod : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
  + move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
  have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16]) * - smod (asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16]) * (-(asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q * qinv))).
  + apply H_mod.
    pose diff := to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16].
    pose enc := asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q * qinv.
    have -> : diff * - smod enc R2 = (-diff) * smod enc R2 by ring.
    have -> : diff * -enc = (-diff) * enc by ring.
    by rewrite -modzMmr smod_congr modzMmr.
  have -> : inFq
    (Fq.Plantard16.PLAN_MULRED
       ((to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16]) *
        - asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q * qinv)) = inFq
    (Fq.Plantard16.PLAN_MULRED
       (((to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16]) *
        (- (asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q))) * qinv)).
  + by congr; congr; ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd_j : b16 rp3_R.[to_uint j2{2}] (1*hq) by apply (unproc_left (to_uint j2{2})); smt().
  have coeff_bnd_jl : b16 rp3_R.[to_uint j2{2} + 16] (1*hq) by apply (unproc_right (to_uint j2{2} + 16)); smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16]) * (- asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + pose c := to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16].
    pose z := asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q.
    have hc : -(2*hq) <= c < 2*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
    have hz : 0 <= z < q by done.
    have hprod_lb : -(2*hq) * q <= c * (-z) by smt().
    have hprod_ub : c * (-z) < 2*hq * q by smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16]) * (- asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q))) = inFq ((to_sint rp3_R.[to_uint j2{2}] - to_sint rp3_R.[to_uint j2{2} + 16]) * (- asint NTT_Fq.zetas.[to_uint k2{2} + 1] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM inFqN inFqM_mod.
  rewrite zeta_abs zetas_inv_neg. by smt().
  rewrite inFqB -ZqRing.mulrA.
  have -> :
    ((- inFq (asint NTT_Fq.zetas.[to_uint k2{2} + 1]) * inFq (-R2)) * inFq 1400) = ((- inFq (asint NTT_Fq.zetas.[to_uint k2{2} + 1]))).
  + have h : inFq (-R2) * inFq 1400 = inFq 1.
    + rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
    have -> : (- inFq (asint NTT_Fq.zetas.[to_uint k2{2} + 1]) * inFq (-R2)) * inFq 1400 = - inFq (asint NTT_Fq.zetas.[to_uint k2{2} + 1]) * (inFq (-R2) * inFq 1400) by ring.
    by rewrite h ZqRing.mulr1.
  rewrite asintK.
  have -> : 127 - (126 - to_uint k2{2}) = to_uint k2{2} + 1 by ring.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
by smt().
simplify.
rewrite rp3_eq offset_eq jlen_eq set_neqiE; 1,2: smt().
rewrite t_eq aj_eq offset_eq jlen_eq.
rewrite set_eqiE; 1,2: smt().
rewrite to_sintD_small.
+ have bnd_j : b16 rp3_R.[to_uint j2{2}] (1*hq) by apply (unproc_left (to_uint j2{2})); smt().
  have bnd_jl : b16 rp3_R.[to_uint j2{2} + 16] (1*hq) by apply (unproc_right (to_uint j2{2} + 16)); smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
rewrite inFqD.
by rewrite j_eq len1.
by done.
by smt().
by smt().
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint offset2{2}); first last.
+ move => neq.
  rewrite set_neqiE; 1,2: smt().
  move: (signed_bnd k k_range).
  rewrite /signed_bound_hq /b16 /hq.
  rewrite rp3_eq.
  case (k = to_uint j2{2}) => [eq_k | neq_k].
  + rewrite eq_k set_eqiE; 1,2: smt().
    rewrite t_eq aj_eq.
    have bnd_j := unproc_left (to_uint j2{2}) _. smt().
    have bnd_jl : b16 rp3_R.[to_uint j2{2} + 16] (1*hq).
    + rewrite -jlen_eq -offset_eq. apply (unproc_right (to_uint offset2{2}) _). smt().
    rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl.
    rewrite to_sintD_small. smt(qE).
    rewrite /hq /q => /#.
  + rewrite set_neqiE; 1,2: smt().
    by move => /#.
move => eq_k.
rewrite eq_k set_eqiE; 1,2: smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite /b16 /hq /q => /#.
(* unproc_left *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp3_eq set_neqiE; 1,2: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
move => k0 k0_range.
case (k0 = to_uint offset2{2}) => [eq_off | neq_off].
+ rewrite eq_off set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite rp3_eq set_neqiE; 1,2: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp3_eq set_neqiE; 1,2: smt().
by apply (beyond k0); smt().
by auto.
by auto.
by smt().
by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
move => h. rewrite ultE to_uintD_small /= in h; smt().

(* inner while init + exit *)
wp; skip => />.
move => &1 [#] k2_R zeta_jas k_eq j_init cmp_init zetasctr_L zeta_abs zetasctr_eq j_init2 lift_eq zetas_inv_eq len1 len2 zeta_temp_eq start_eq.
do split.
by smt().
by rewrite to_uintD_small; smt().
by smt().
by move => k0 k0_lb k0_ub; have := zetas_inv_eq k0 _; smt().
by move => k0 k0_lb k0_ub; have := len1 k0 _; smt().
congr. rewrite to_uintB. by rewrite uleE; smt(W64.to_uint_cmp). by smt().
congr. congr. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
move => _. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
by rewrite ultE to_uintD_small; smt().
by rewrite ultE to_uintD_small /=; smt().
move => j2_R rp3_R j_not_lt j2_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r beyond2 _ _ _ _.
do split.
- by smt(ultE).
- by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
- by smt().
- by smt().
move => k0 k0_lb k0_ub k0_lt.
have := bnd2 k0 _. by smt().
rewrite /signed_bound_hq /b16 /hq.
move => _. have := unproc_r k0 _. by smt(). by smt().

(* outer while init + exit *)
skip => />.
move => &1 bnd.
do split.
- by rewrite /signed_bound_hq /b16 /hq => k k_range; move: (bnd k k_range); rewrite /signed_bound_hq /b16 /hq /#.
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
move => zetasctr_L k2_R rp3_R start2_R start_not_lt start_not_ult _ zctr_sum start_lb start_ub zctr_lb zctr_ub start_zctr bnd2 _ _ _.
by smt(ultE).
    auto => /> *.

(* Inverse Layer 5 *)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.invntt_5.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas_inv{1} = zetas_inv /\
  zetasctr{1} = 124 /\
  len{1} = 64 /\
  signed_bound_hq rp{2} 0 256 4
).
sp.

seq 1 1 : (
  r{1} = lift_array256 rp4{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zetasctr{1} = 124 /\
  len{1} = 32 /\
  start{1} = 256 /\
  to_uint start3{2} = 256 /\
  to_uint k3{2} = 3 /\
  zeta_temp3{2} = Jntt.zetas /\
  to_uint len3{2} = 32 /\
  signed_bound_hq rp4{2} 0 256 4
).
while (
  r{1} = lift_array256 rp4{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 32 /\
  to_uint len3{2} = 32 /\
  zeta_temp3{2} = Jntt.zetas /\
  start{1} = to_uint start3{2} /\
  zetasctr{1} + to_uint k3{2} = 127 /\
  0 <= start{1} <= 256 /\
  120 <= zetasctr{1} <= 124 /\
  start{1} = 64 * (zetasctr{1} - 120) /\
  signed_bound_hq rp4{2} 0 256 4 /\
  (forall k, start{1} <= k < start{1} + 32 /\ k < 256 => b16 rp4{2}.[k] (2*hq)) /\
  (forall k, start{1} + 32 <= k < start{1} + 64 /\ k < 256 => b16 rp4{2}.[k] (2*hq)) /\
  (forall k, start{1} + 64 <= k < 256 => b16 rp4{2}.[k] (2*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp4{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 32 /\
  to_uint len3{2} = 32 /\
  zeta_temp3{2} = Jntt.zetas /\
  j{1} = to_uint j3{2} /\
  start{1} = to_uint start3{2} /\
  j{1} = start{1} + 32 /\
  0 <= start{1} /\ start{1} + 2 * 32 <= 256 /\
  zetasctr{1} + to_uint k3{2} = 127 /\
  120 <= zetasctr{1} <= 124 /\
  start{1} = 64 * (zetasctr{1} - 121) /\
  signed_bound_hq rp4{2} 0 256 4 /\
  (forall k, start{1} + 32 <= k < start{1} + 64 /\ k < 256 => b16 rp4{2}.[k] (2*hq)) /\
  (forall k, start{1} + 64 <= k < 256 => b16 rp4{2}.[k] (2*hq))
); last first.
wp; skip => />.
move => &1 &2 [#] *.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
- move => k0 k0_lb k0_ub k0_lt.
  by smt().
  by smt().
- move => k0 k0_lb k0_ub.
    by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
    by smt().

while (
  r{1} = lift_array256 rp4{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 32 /\
  to_uint len3{2} = 32 /\
  j{1} = to_uint j3{2} /\
  start{1} <= j{1} <= start{1} + 32 /\
  to_uint cmp3{2} = start{1} + 32 /\
  start{1} = to_uint start3{2} /\
  0 <= start{1} /\ start{1} + 2 * 32 <= 256 /\
  signed_bound_hq rp4{2} 0 256 4 /\
  (forall k, j{1} <= k < start{1} + 32 => b16 rp4{2}.[k] (2*hq)) /\
  (forall k, start{1} + 32 <= k < start{1} + 64 => b16 rp4{2}.[k] (2*hq)) /\
  (forall k, start{1} + 64 <= k < 256 => b16 rp4{2}.[k] (2*hq)) /\
  zeta_{1} = NTT_Fq.zetas_inv.[126 - to_uint k3{2}] /\
  zeta_03{2} = - Jntt.zetas.[to_uint k3{2} + 1] /\
  0 <= 126 - to_uint k3{2} < 127
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint a_jlen3{2}) (to_sint zeta_03{2})).
    skip.
move => &1 &2 [rp4_R [#] offset_eq aj_eq t_eq rp4_eq ajlen_eq [#] lift_eq zetas_inv_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_bnd j_lt j_ult j_ult_cmp].
split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j3{2} + len3{2}) = to_uint j3{2} + 32.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j3{2} < 256 by smt().
have jl_bound : 0 <= to_uint j3{2} + 32 < 256 by smt().
do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j3{2}); last first.
+ move => neq_j.
  case (x = to_uint j3{2} + 32); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..6: smt().
    rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    simplify.
    rewrite (set_neqiE); 1,2: smt().
    rewrite rp4_eq (set_neqiE); 1,2: smt().
    by done.
  (* minus arm *)
  move => eq_jl.
  rewrite eq_jl.
  rewrite set_eqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
  rewrite /lift_array256 mapiE; first by smt().
  simplify.
  rewrite set_eqiE; 1,2: smt().
  rewrite result_eq.
  rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
  simplify.
  rewrite j_eq len1 ajlen_eq rp4_eq set_neqiE; 1,2: smt().
  rewrite aj_eq offset_eq jlen_eq.
  have bnd_j : b16 rp4_R.[to_uint j3{2}] (2*hq).
  + by apply (unproc_left (to_uint j3{2})); smt().
  have bnd_jl : b16 rp4_R.[to_uint j3{2} + 32] (2*hq).
  + by apply (unproc_right (to_uint j3{2} + 32)); smt().
  rewrite to_sintB_small.
  + rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
  rewrite zeta_jas.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  rewrite to_sintN.
  + rewrite sint_enc.
    apply (zetas_enc_strict_bnd (to_uint k3{2} + 1)); smt().
  rewrite sint_enc.
  have H_mod : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
  + move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
  have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32]) * - smod (asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32]) * (-(asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q * qinv))).
  + apply H_mod.
    pose diff := to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32].
    pose enc := asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q * qinv.
    have -> : diff * - smod enc R2 = (-diff) * smod enc R2 by ring.
    have -> : diff * -enc = (-diff) * enc by ring.
    by rewrite -modzMmr smod_congr modzMmr.
  have -> : inFq
    (Fq.Plantard16.PLAN_MULRED
       ((to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32]) *
        - asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q * qinv)) = inFq
    (Fq.Plantard16.PLAN_MULRED
       (((to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32]) *
        (- (asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q))) * qinv)).
  + by congr; congr; ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd_j : b16 rp4_R.[to_uint j3{2}] (2*hq) by apply (unproc_left (to_uint j3{2})); smt().
  have coeff_bnd_jl : b16 rp4_R.[to_uint j3{2} + 32] (2*hq) by apply (unproc_right (to_uint j3{2} + 32)); smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32]) * (- asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + pose c := to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32].
    pose z := asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q.
    have hc : -(4*hq) <= c < 4*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
    have hz : 0 <= z < q by done.
    have hprod_lb : -(4*hq) * q <= c * (-z) by smt().
    have hprod_ub : c * (-z) < 4*hq * q by smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32]) * (- asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q))) = inFq ((to_sint rp4_R.[to_uint j3{2}] - to_sint rp4_R.[to_uint j3{2} + 32]) * (- asint NTT_Fq.zetas.[to_uint k3{2} + 1] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM inFqN inFqM_mod.
  rewrite zeta_abs zetas_inv_neg. by smt().
  rewrite inFqB -ZqRing.mulrA.
  have -> :
    ((- inFq (asint NTT_Fq.zetas.[to_uint k3{2} + 1]) * inFq (-R2)) * inFq 1400) = ((- inFq (asint NTT_Fq.zetas.[to_uint k3{2} + 1]))).
  + have h : inFq (-R2) * inFq 1400 = inFq 1.
    + rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
    have -> : (- inFq (asint NTT_Fq.zetas.[to_uint k3{2} + 1]) * inFq (-R2)) * inFq 1400 = - inFq (asint NTT_Fq.zetas.[to_uint k3{2} + 1]) * (inFq (-R2) * inFq 1400) by ring.
    by rewrite h ZqRing.mulr1.
  rewrite asintK.
  have -> : 127 - (126 - to_uint k3{2}) = to_uint k3{2} + 1 by ring.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
by smt().
simplify.
rewrite rp4_eq offset_eq jlen_eq set_neqiE; 1,2: smt().
rewrite t_eq aj_eq offset_eq jlen_eq.
rewrite set_eqiE; 1,2: smt().
rewrite to_sintD_small.
+ have bnd_j : b16 rp4_R.[to_uint j3{2}] (2*hq) by apply (unproc_left (to_uint j3{2})); smt().
  have bnd_jl : b16 rp4_R.[to_uint j3{2} + 32] (2*hq) by apply (unproc_right (to_uint j3{2} + 32)); smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
rewrite inFqD.
by rewrite j_eq len1.
by done.
by smt().
by smt().
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint offset3{2}); first last.
+ move => neq_off.
  rewrite set_neqiE; 1,2: smt().
  move: (signed_bnd k k_range).
  rewrite /signed_bound_hq /b16 /hq.
  rewrite rp4_eq.
  case (k = to_uint j3{2}) => [eq_k | neq_k].
  + rewrite eq_k set_eqiE; 1,2: smt().
    rewrite t_eq aj_eq.
    have bnd_j := unproc_left (to_uint j3{2}) _. smt().
    have bnd_jl : b16 rp4_R.[to_uint j3{2} + 32] (2*hq).
    + rewrite -jlen_eq -offset_eq.  smt().
    rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl.
    rewrite to_sintD_small. smt(qE).
    rewrite /hq /q => /#.
  + rewrite set_neqiE; 1,2: smt().
    by move => /#.
move => eq_k.
rewrite eq_k set_eqiE; 1,2: smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite /b16 /hq /q => /#.
(* unproc_left *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp4_eq set_neqiE; 1,2: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
move => k0 k0_range.
case (k0 = to_uint offset3{2}) => [eq_off | neq_off].
+ rewrite eq_off set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite rp4_eq set_neqiE; 1,2: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp4_eq set_neqiE; 1,2: smt().
by apply (beyond k0); smt().
by auto.
by auto.
by smt().
by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
move => h. rewrite ultE to_uintD_small /= in h; smt().

(* inner while init + exit *)
wp; skip => />.
move => &1 [#] k3_R zeta_jas k_eq j_init cmp_init zetasctr_L zeta_abs zetasctr_eq j_init2 lift_eq zetas_inv_eq len1 len2 zeta_temp_eq start_eq.
do split.
by smt().
by rewrite to_uintD_small; smt().
by smt().
by move => k0 k0_lb k0_ub; have := zetas_inv_eq k0 _; smt().
by move => k0 k0_lb k0_ub; have := len1 k0 _; smt().
congr. rewrite to_uintB. by rewrite uleE; smt(W64.to_uint_cmp). by smt().
congr. congr. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
move => _. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
by rewrite ultE to_uintD_small; smt().
by rewrite ultE to_uintD_small /=; smt().
move => j3_R rp4_R j_not_lt j3_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r beyond2 _ _ _ _.
do split.
- by smt(ultE).
- by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
- by smt().
- by smt().
move => k0 k0_lb k0_ub k0_lt.
have := bnd2 k0 _. by smt().
rewrite /signed_bound_hq /b16 /hq.
move => _. have := unproc_r k0 _. by smt(). by smt().

(* outer while init + exit *)
skip => />.
move => &1 bnd.
do split.
- by rewrite /signed_bound_hq /b16 /hq => k k_range; move: (bnd k k_range); rewrite /signed_bound_hq /b16 /hq /#.
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
move => zetasctr_L k3_R rp4_R start3_R start_not_lt start_not_ult _ zctr_sum start_lb start_ub zctr_lb zctr_ub start_zctr bnd2 _ _ _.
by smt(ultE).
    auto => /> *.

(* Inverse Layer 6 *)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.invntt_6.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas_inv{1} = zetas_inv /\
  zetasctr{1} = 126 /\
  len{1} = 128 /\
  signed_bound_hq rp{2} 0 256 8
).
sp.

seq 1 1 : (
  r{1} = lift_array256 rp5{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zetasctr{1} = 126 /\
  len{1} = 64 /\
  start{1} = 256 /\
  to_uint start4{2} = 256 /\
  to_uint k4{2} = 1 /\
  zeta_temp4{2} = Jntt.zetas /\
  to_uint len4{2} = 64 /\
  signed_bound_hq rp5{2} 0 256 8
).
while (
  r{1} = lift_array256 rp5{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 64 /\
  to_uint len4{2} = 64 /\
  zeta_temp4{2} = Jntt.zetas /\
  start{1} = to_uint start4{2} /\
  zetasctr{1} + to_uint k4{2} = 127 /\
  0 <= start{1} <= 256 /\
  124 <= zetasctr{1} <= 126 /\
  start{1} = 128 * (zetasctr{1} - 124) /\
  signed_bound_hq rp5{2} 0 256 8 /\
  (forall k, start{1} <= k < start{1} + 64 /\ k < 256 => b16 rp5{2}.[k] (4*hq)) /\
  (forall k, start{1} + 64 <= k < start{1} + 128 /\ k < 256 => b16 rp5{2}.[k] (4*hq)) /\
  (forall k, start{1} + 128 <= k < 256 => b16 rp5{2}.[k] (4*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp5{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 64 /\
  to_uint len4{2} = 64 /\
  zeta_temp4{2} = Jntt.zetas /\
  j{1} = to_uint j4{2} /\
  start{1} = to_uint start4{2} /\
  j{1} = start{1} + 64 /\
  0 <= start{1} /\ start{1} + 2 * 64 <= 256 /\
  zetasctr{1} + to_uint k4{2} = 127 /\
  124 <= zetasctr{1} <= 126 /\
  start{1} = 128 * (zetasctr{1} - 125) /\
  signed_bound_hq rp5{2} 0 256 8 /\
  (forall k, start{1} + 64 <= k < start{1} + 128 /\ k < 256 => b16 rp5{2}.[k] (4*hq)) /\
  (forall k, start{1} + 128 <= k < 256 => b16 rp5{2}.[k] (4*hq))
); last first.
wp; skip => />.
move => &1 &2 [#] *.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
- move => k0 k0_lb k0_ub k0_lt.
  by smt().
  by smt().
- move => k0 k0_lb k0_ub.
    by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
    by smt().

while (
  r{1} = lift_array256 rp5{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 64 /\
  to_uint len4{2} = 64 /\
  j{1} = to_uint j4{2} /\
  start{1} <= j{1} <= start{1} + 64 /\
  to_uint cmp4{2} = start{1} + 64 /\
  start{1} = to_uint start4{2} /\
  0 <= start{1} /\ start{1} + 2 * 64 <= 256 /\
  signed_bound_hq rp5{2} 0 256 8 /\
  (forall k, j{1} <= k < start{1} + 64 => b16 rp5{2}.[k] (4*hq)) /\
  (forall k, start{1} + 64 <= k < start{1} + 128 => b16 rp5{2}.[k] (4*hq)) /\
  (forall k, start{1} + 128 <= k < 256 => b16 rp5{2}.[k] (4*hq)) /\
  zeta_{1} = NTT_Fq.zetas_inv.[126 - to_uint k4{2}] /\
  zeta_04{2} = - Jntt.zetas.[to_uint k4{2} + 1] /\
  0 <= 126 - to_uint k4{2} < 127
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint a_jlen4{2}) (to_sint zeta_04{2})).
    skip.
move => &1 &2 [rp5_R [#] offset_eq aj_eq t_eq rp5_eq ajlen_eq [#] lift_eq zetas_inv_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right beyond zeta_abs zeta_jas k_bnd j_lt j_ult j_ult_cmp].
split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j4{2} + len4{2}) = to_uint j4{2} + 64.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j4{2} < 256 by smt().
have jl_bound : 0 <= to_uint j4{2} + 64 < 256 by smt().
do split.
    apply Array256.ext_eq => x xb.
case (x = to_uint j4{2}); last first.
+ move => neq_j.
  case (x = to_uint j4{2} + 64); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..6: smt().
    rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    simplify.
    rewrite (set_neqiE); 1,2: smt().
    rewrite rp5_eq (set_neqiE); 1,2: smt().
    by done.
  (* minus arm *)
  move => eq_jl.
  rewrite eq_jl.
  rewrite set_eqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
  rewrite /lift_array256 mapiE; first by smt().
  simplify.
  rewrite set_eqiE; 1,2: smt().
  rewrite result_eq.
  rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
  simplify.
  rewrite j_eq len1 ajlen_eq rp5_eq set_neqiE; 1,2: smt().
  rewrite aj_eq offset_eq jlen_eq.
  have bnd_j : b16 rp5_R.[to_uint j4{2}] (4*hq).
  + by apply (unproc_left (to_uint j4{2})); smt().
  have bnd_jl : b16 rp5_R.[to_uint j4{2} + 64] (4*hq).
  + by apply (unproc_right (to_uint j4{2} + 64)); smt().
  rewrite to_sintB_small.
  + rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
  rewrite zeta_jas.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  rewrite to_sintN.
  + rewrite sint_enc.
    apply (zetas_enc_strict_bnd (to_uint k4{2} + 1)); smt().
  rewrite sint_enc.
  have H_mod : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
  + move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
  have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64]) * - smod (asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64]) * (-(asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q * qinv))).
  + apply H_mod.
    pose diff := to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64].
    pose enc := asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q * qinv.
    have -> : diff * - smod enc R2 = (-diff) * smod enc R2 by ring.
    have -> : diff * -enc = (-diff) * enc by ring.
    by rewrite -modzMmr smod_congr modzMmr.
  have -> : inFq
    (Fq.Plantard16.PLAN_MULRED
       ((to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64]) *
        - asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q * qinv)) = inFq
    (Fq.Plantard16.PLAN_MULRED
       (((to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64]) *
        (- (asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q))) * qinv)).
  + by congr; congr; ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd_j : b16 rp5_R.[to_uint j4{2}] (4*hq) by apply (unproc_left (to_uint j4{2})); smt().
  have coeff_bnd_jl : b16 rp5_R.[to_uint j4{2} + 64] (4*hq) by apply (unproc_right (to_uint j4{2} + 64)); smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64]) * (- asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + pose c := to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64].
    pose z := asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q.
    have hc : -(8*hq) <= c < 8*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
    have hz : 0 <= z < q by done.
    have hprod_lb : -(8*hq) * q <= c * (-z) by smt().
    have hprod_ub : c * (-z) < 8*hq * q by smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64]) * (- asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q))) = inFq ((to_sint rp5_R.[to_uint j4{2}] - to_sint rp5_R.[to_uint j4{2} + 64]) * (- asint NTT_Fq.zetas.[to_uint k4{2} + 1] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM inFqN inFqM_mod.
  rewrite zeta_abs zetas_inv_neg. by smt().
  rewrite inFqB -ZqRing.mulrA.
  have -> :
    ((- inFq (asint NTT_Fq.zetas.[to_uint k4{2} + 1]) * inFq (-R2)) * inFq 1400) = ((- inFq (asint NTT_Fq.zetas.[to_uint k4{2} + 1]))).
  + have h : inFq (-R2) * inFq 1400 = inFq 1.
    + rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
    have -> : (- inFq (asint NTT_Fq.zetas.[to_uint k4{2} + 1]) * inFq (-R2)) * inFq 1400 = - inFq (asint NTT_Fq.zetas.[to_uint k4{2} + 1]) * (inFq (-R2) * inFq 1400) by ring.
    by rewrite h ZqRing.mulr1.
  rewrite asintK.
  have -> : 127 - (126 - to_uint k4{2}) = to_uint k4{2} + 1 by ring.
  by ring.
(* plus arm *)
move => eq_j.
rewrite eq_j.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
by smt().
simplify.
rewrite rp5_eq offset_eq jlen_eq set_neqiE; 1,2: smt().
rewrite t_eq aj_eq offset_eq jlen_eq.
rewrite set_eqiE; 1,2: smt().
rewrite to_sintD_small.
+ have bnd_j : b16 rp5_R.[to_uint j4{2}] (4*hq) by apply (unproc_left (to_uint j4{2})); smt().
  have bnd_jl : b16 rp5_R.[to_uint j4{2} + 64] (4*hq) by apply (unproc_right (to_uint j4{2} + 64)); smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
rewrite inFqD.
by rewrite j_eq len1.
by done.
by smt().
by smt().
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint offset4{2}); first last.
+ move => neq_off.
  rewrite set_neqiE; 1,2: smt().
  move: (signed_bnd k k_range).
  rewrite /signed_bound_hq /b16 /hq.
  rewrite rp5_eq.
  case (k = to_uint j4{2}) => [eq_k | neq_k].
  + rewrite eq_k set_eqiE; 1,2: smt().
    rewrite t_eq aj_eq.
    have bnd_j := unproc_left (to_uint j4{2}) _. smt().
    have bnd_jl : b16 rp5_R.[to_uint j4{2} + 64] (4*hq).
    + rewrite -jlen_eq -offset_eq. smt().
    rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl.
    rewrite to_sintD_small. smt(qE).
    rewrite /hq /q => /#.
  + rewrite set_neqiE; 1,2: smt().
    by move => /#.
move => eq_k.
rewrite eq_k set_eqiE; 1,2: smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite /b16 /hq /q => /#.
(* unproc_left *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp5_eq set_neqiE; 1,2: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
move => k0 k0_range.
case (k0 = to_uint offset4{2}) => [eq_off | neq_off].
+ rewrite eq_off set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite rp5_eq set_neqiE; 1,2: smt().
  by apply (unproc_right k0); smt().
(* beyond *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp5_eq set_neqiE; 1,2: smt().
by apply (beyond k0); smt().
by auto.
by auto.
by smt().
by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
move => h. rewrite ultE to_uintD_small /= in h; smt().

(* inner while init + exit *)
wp; skip => />.
move => &1 [#] k4_R zeta_jas k_eq j_init cmp_init zetasctr_L zeta_abs zetasctr_eq j_init2 lift_eq zetas_inv_eq len1 len2 zeta_temp_eq start_eq.
do split.
by smt().
by rewrite to_uintD_small; smt().
by smt().
by move => k0 k0_lb k0_ub; have := zetas_inv_eq k0 _; smt().
by move => k0 k0_lb k0_ub; have := len1 k0 _; smt().
congr. rewrite to_uintB. by rewrite uleE; smt(W64.to_uint_cmp). by smt().
congr. congr. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
move => _. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
by rewrite ultE to_uintD_small; smt().
by rewrite ultE to_uintD_small /=; smt().
move => j4_R rp5_R j_not_lt j4_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r beyond2 _ _ _ _.
do split.
- by smt(ultE).
- by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
- by smt().
- by smt().
move => k0 k0_lb k0_ub k0_lt.
have := bnd2 k0 _. by smt().
rewrite /signed_bound_hq /b16 /hq.
move => _. have := unproc_r k0 _. by smt(). by smt().

(* outer while init + exit *)
skip => />.
move => &1 bnd.
do split.
- by rewrite /signed_bound_hq /b16 /hq => k k_range; move: (bnd k k_range); rewrite /signed_bound_hq /b16 /hq /#.
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_ub k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
- by move => k0 k0_lb k0_lt; move: (bnd k0 _); [smt() | rewrite /signed_bound_hq /b16 /hq; smt()].
move => zetasctr_L k4_R rp5_R start4_R start_not_lt start_not_ult _ zctr_sum start_lb start_ub zctr_lb zctr_ub start_zctr bnd2 _ _ _.
by smt(ultE).
    auto => /> *.

(* Inverse Layer 7 *)
unroll{1} 1. rcondt{1} 1.
- by auto => />.
inline Jntt.M.invntt_7.
seq 3 8: (
  r{1} = lift_array256 rp{2} /\
  zetas_inv{1} = zetas_inv /\
  zetasctr{1} = 127 /\
  len{1} = 256 /\
  signed_bound_hq rp{2} 0 256 16
).
  sp.

seq 1 1 : (
  r{1} = lift_array256 rp6{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zetasctr{1} = 127 /\
  len{1} = 128 /\
  start{1} = 256 /\
  to_uint start5{2} = 256 /\
  to_uint k5{2} = 0 /\
  zeta_temp5{2} = Jntt.zetas /\
  to_uint len5{2} = 128 /\
  signed_bound_hq rp6{2} 0 256 16
).
while (
  r{1} = lift_array256 rp6{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 128 /\
  to_uint len5{2} = 128 /\
  zeta_temp5{2} = Jntt.zetas /\
  start{1} = to_uint start5{2} /\
  zetasctr{1} + to_uint k5{2} = 127 /\
  0 <= start{1} <= 256 /\
  126 <= zetasctr{1} <= 127 /\
  start{1} = 256 * (zetasctr{1} - 126) /\
  signed_bound_hq rp6{2} 0 256 16 /\
  (forall k, start{1} <= k < 256 => b16 rp6{2}.[k] (8*hq))
).
    sp.
seq 1 1 : (
  r{1} = lift_array256 rp6{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 128 /\
  to_uint len5{2} = 128 /\
  zeta_temp5{2} = Jntt.zetas /\
  j{1} = to_uint j5{2} /\
  start{1} = to_uint start5{2} /\
  j{1} = start{1} + 128 /\
  0 <= start{1} /\ start{1} + 2 * 128 <= 256 /\
  zetasctr{1} + to_uint k5{2} = 127 /\
  126 <= zetasctr{1} <= 127 /\
  start{1} = 256 * (zetasctr{1} - 127) /\
  signed_bound_hq rp6{2} 0 256 16
); last first.
wp; skip => />.
move => &1 &2 [#] *.
do split.
- by rewrite to_uintD_small; smt().
- by smt().
- by smt().
- by smt().
- move => k0 k0_lb k0_ub.
  by smt().
  by smt().
- by smt().
while (
  r{1} = lift_array256 rp6{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  len{1} = 128 /\
  to_uint len5{2} = 128 /\
  j{1} = to_uint j5{2} /\
  start{1} <= j{1} <= start{1} + 128 /\
  to_uint cmp5{2} = start{1} + 128 /\
  start{1} = to_uint start5{2} /\
  0 <= start{1} /\ start{1} + 2 * 128 <= 256 /\
  signed_bound_hq rp6{2} 0 256 16 /\
  (forall k, j{1} <= k < start{1} + 128 => b16 rp6{2}.[k] (8*hq)) /\
  (forall k, j{1} + 128 <= k < start{1} + 256 => b16 rp6{2}.[k] (8*hq)) /\
  zeta_{1} = NTT_Fq.zetas_inv.[126 - to_uint k5{2}] /\
  zeta_05{2} = - Jntt.zetas.[to_uint k5{2} + 1] /\
  0 <= 126 - to_uint k5{2} < 127
).
    wp; sp.
    ecall{2} (Fq.plan_mul_corr (to_sint a_jlen5{2}) (to_sint zeta_05{2})).
    skip.
move => &1 &2 [rp6_R [#] offset_eq aj_eq t_eq rp6_eq ajlen_eq [#] lift_eq zetas_inv_eq len1 len2 j_eq start_lb start_ub cmp_eq start_eq start_ge0 start_bnd signed_bnd unproc_left unproc_right zeta_abs zeta_jas k_bnd j_lt j_ult].
move => j_ult_cmp.
split; first by done.
move => _ result result_eq.
have jlen_eq : to_uint (j5{2} + len5{2}) = to_uint j5{2} + 128.
  by rewrite to_uintD_small; smt().
have j_bound : 0 <= to_uint j5{2} < 256 by smt().
have jl_bound : 0 <= to_uint j5{2} + 128 < 256 by smt().
    do split.
(* lift_array256 equality *)
apply Array256.ext_eq => x xb.
case (x = to_uint j5{2}); last first.
+ move => neq_j.
  case (x = to_uint j5{2} + 128); last first.
  + move => neq_jl.
    rewrite !(set_neqiE); 1..6: smt().
    rewrite lift_eq.
    rewrite /lift_array256 !mapiE; 1,2: smt().
    simplify.
    rewrite (set_neqiE); 1,2: smt().
    rewrite rp6_eq (set_neqiE); 1,2: smt().
    by done.
  (* minus arm: x = j + 128 *)
  move => eq_jl.
  rewrite eq_jl.
  rewrite set_eqiE; 1,2: smt().
  rewrite set_eqiE; 1,2: smt().
  rewrite set_neqiE; 1,2: smt().
  rewrite /lift_array256 mapiE; first by smt().
  simplify.
  rewrite set_eqiE; 1,2: smt().
  rewrite result_eq.
  rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
  simplify.
  rewrite j_eq len1 ajlen_eq rp6_eq set_neqiE; 1,2: smt().
  rewrite aj_eq offset_eq jlen_eq.
  have bnd_j : b16 rp6_R.[to_uint j5{2}] (8*hq).
  + by apply (unproc_left (to_uint j5{2})); smt().
  have bnd_jl : b16 rp6_R.[to_uint j5{2} + 128] (8*hq).
  + by apply (unproc_right (to_uint j5{2} + 128)); smt().
  rewrite to_sintB_small.
  + rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
  rewrite zeta_jas.
  rewrite -zetas_corr /array128_plan mapiE; first by smt().
  rewrite /=.
  have sint_enc : to_sint (W32.of_int (smod (asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q * qinv) R2)) = smod (asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q * qinv) R2.
  + rewrite W32.to_sintE W32.of_uintK.
    rewrite -(Fq.smod_W32).
    rewrite /W32.smod /R2 /L /=.
    rewrite smodE (smod_congr _ 4294967296) -smodE.
    by trivial.
  rewrite to_sintN.
  + rewrite sint_enc.
    apply (zetas_enc_strict_bnd (to_uint k5{2} + 1)); smt().
  rewrite sint_enc.
  have H_mod : forall a b, a %% R2 = b %% R2 => Fq.Plantard16.PLAN_MULRED a = Fq.Plantard16.PLAN_MULRED b.
  + move => a b hab. rewrite /Fq.Plantard16.PLAN_MULRED. by smt(smod_congr smodE).
  have -> : Fq.Plantard16.PLAN_MULRED ((to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128]) * - smod (asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q * qinv) R2) = Fq.Plantard16.PLAN_MULRED ((to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128]) * (-(asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q * qinv))).
  + apply H_mod.
    pose diff := to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128].
    pose enc := asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q * qinv.
    have -> : diff * - smod enc R2 = (-diff) * smod enc R2 by ring.
    have -> : diff * -enc = (-diff) * enc by ring.
    by rewrite -modzMmr smod_congr modzMmr.
  have -> : inFq
    (Fq.Plantard16.PLAN_MULRED
       ((to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128]) *
        - asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q * qinv)) = inFq
    (Fq.Plantard16.PLAN_MULRED
       (((to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128]) *
        (- (asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q))) * qinv)).
  + by congr; congr; ring.
  rewrite -Fq.Plantard16.PLAN_MULRED_eq.
  have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
  have coeff_bnd_j : b16 rp6_R.[to_uint j5{2}] (8*hq) by apply (unproc_left (to_uint j5{2})); smt().
  have coeff_bnd_jl : b16 rp6_R.[to_uint j5{2} + 128] (8*hq) by apply (unproc_right (to_uint j5{2} + 128)); smt().
  have z_bnd : 0 <= asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q < q.
  + by smt(ltz_pmod Fq.Plantard16.q_bnd).
  have input_range : q * R - q * 2^(L + plan_alpha) <= (to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128]) * (- asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
  + pose c := to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128].
    pose z := asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q.
    have hc : -(16*hq) <= c < 16*hq by rewrite /b16 in coeff_bnd_j; rewrite /b16 in coeff_bnd_jl; smt().
    have hz : 0 <= z < q by done.
    have hprod_lb : -(16*hq) * q <= c * (-z) by smt().
    have hprod_ub : c * (-z) < 16*hq * q by smt().
    rewrite /q /R /R2 /L /plan_alpha /hq /=.
    by smt().
  have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
  have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC ((to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128]) * (- asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q))) = inFq ((to_sint rp6_R.[to_uint j5{2}] - to_sint rp6_R.[to_uint j5{2} + 128]) * (- asint NTT_Fq.zetas.[to_uint k5{2} + 1] * (-R2) %% q) * 1400).
  + have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
  rewrite plan_inFq.
  rewrite !inFqM inFqN inFqM_mod.
  rewrite zeta_abs zetas_inv_neg. by smt().
  rewrite inFqB -ZqRing.mulrA.
  have -> :
    ((- inFq (asint NTT_Fq.zetas.[to_uint k5{2} + 1]) * inFq (-R2)) * inFq 1400) = ((- inFq (asint NTT_Fq.zetas.[to_uint k5{2} + 1]))).
  + have h : inFq (-R2) * inFq 1400 = inFq 1.
    + rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
    have -> : (- inFq (asint NTT_Fq.zetas.[to_uint k5{2} + 1]) * inFq (-R2)) * inFq 1400 = - inFq (asint NTT_Fq.zetas.[to_uint k5{2} + 1]) * (inFq (-R2) * inFq 1400) by ring.
    by rewrite h ZqRing.mulr1.
  rewrite asintK.
  have -> : 127 - (126 - to_uint k5{2}) = to_uint k5{2} + 1 by ring.
  by ring.
(* plus arm: x = j *)
move => eq_j.
rewrite eq_j.
rewrite set_neqiE; 1,2: smt().
rewrite set_neqiE; 1,2: smt().
rewrite set_eqiE; 1,2: smt().
rewrite lift_eq /lift_array256 !mapiE; 1,2: smt().
by smt().
simplify.
rewrite rp6_eq offset_eq jlen_eq set_neqiE; 1,2: smt().
rewrite t_eq aj_eq offset_eq jlen_eq.
rewrite set_eqiE; 1,2: smt().
rewrite to_sintD_small.
+ have bnd_j : b16 rp6_R.[to_uint j5{2}] (8*hq) by apply (unproc_left (to_uint j5{2})); smt().
  have bnd_jl : b16 rp6_R.[to_uint j5{2} + 128] (8*hq) by apply (unproc_right (to_uint j5{2} + 128)); smt().
  rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl; smt(qE).
rewrite inFqD.
by rewrite j_eq len1.
by done.
by smt().
by smt().
by rewrite to_uintD_small /=; smt().
by smt().
by smt().
by smt().
by smt().
by smt().
by smt().
(* signed_bound_hq rp6_R 0 256 16 *)
rewrite /signed_bound_hq => k k_range.
case (k = to_uint offset5{2}); first last.
+ move => neq.
  rewrite set_neqiE; 1,2: smt().
  move: (signed_bnd k k_range).
  rewrite /signed_bound_hq /b16 /hq.
  rewrite rp6_eq.
  case (k = to_uint j5{2}) => [eq_k | neq_k].
  + rewrite eq_k set_eqiE; 1,2: smt().
    rewrite t_eq aj_eq.
    have bnd_j := unproc_left (to_uint j5{2}) _. smt().
    have bnd_jl : b16 rp6_R.[to_uint j5{2} + 128] (8*hq).
    + rewrite -jlen_eq -offset_eq. apply (unproc_right (to_uint offset5{2}) _). smt().
    rewrite /b16 in bnd_j; rewrite /b16 in bnd_jl.
    rewrite to_sintD_small. smt(qE).
    rewrite /hq /q => /#.
  + rewrite set_neqiE; 1,2: smt().
    by move => /#.
move => eq_k.
rewrite eq_k set_eqiE; 1,2: smt().
have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
+ rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
rewrite /b16 /hq /q => /#.
(* unproc_left *)
move => k0 k0_range.
rewrite set_neqiE; 1,2: smt().
rewrite rp6_eq set_neqiE; 1,2: smt().
by apply (unproc_left k0); smt().
(* unproc_right *)
move => k0 k0_range.
case (k0 = to_uint offset5{2}) => [eq_off | neq_off].
+ rewrite eq_off set_eqiE; 1,2: smt().
  have bnd_res : -(q+1) %/ 2 <= to_sint result <= q %/ 2.
  + rewrite result_eq; apply Fq.Plantard16.plan_mulred_bnd.
  rewrite /b16 /hq /q => /#.
+ rewrite set_neqiE; 1,2: smt().
  rewrite rp6_eq set_neqiE; 1,2: smt().
  by apply (unproc_right k0); smt().
(* remaining trivial *)
by auto.
by auto.
by smt().
by smt().
move => h. rewrite ultE to_uintD_small /=; smt().
    move => h. rewrite ultE to_uintD_small /= in h; smt().

wp; skip => />.
move => &1 [#] k5_R zeta_jas k_eq j_init cmp_init zetasctr_L zeta_abs zetasctr_eq j_init2 lift_eq zetas_inv_eq len1 len2.
do split.
by smt().
by rewrite to_uintD_small; smt().
by smt().
by move => k0 k0_lb k0_ub; have := zetas_inv_eq k0 _; smt().
by smt().
congr. rewrite to_uintB. by rewrite uleE; smt(W64.to_uint_cmp). by smt().
congr. congr. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
move => _. rewrite to_uintB. rewrite uleE /=; smt(W64.to_uint_cmp). by smt().
by rewrite ultE to_uintD_small; smt().
by rewrite ultE to_uintD_small /=; smt().
move => j5_R rp6_R j_not_lt j5_not_ult j_lb j_ub cmp_val start_bnd2 bnd2 unproc_l unproc_r _ _ _ _.
do split.
- by smt(ultE).
- by rewrite to_uintB; [rewrite uleE /=; smt(W64.to_uint_cmp) | smt()].
- by smt().
- by smt().
skip => />.
move => &1 bnd.
do split.
- rewrite /signed_bound_hq /b16 /hq => k hk.
  have := bnd k hk. rewrite /signed_bound_hq /b16 /hq /#.
- move => k6 k6_lb k6_lt.
  have := bnd k6 _. by smt(). rewrite /signed_bound_hq /b16 /hq /#.
move => zetasctr_L k5_R rp6_R start5_R *.
by smt(ultE).
    auto => /> *.

    
    rcondf{1} 1.
      - by auto => />.
    inline Jntt.M.ntt_scale.
      sp.
seq 1 1 : (r{1} = lift_array256 rp7{2}); last first.
    by auto => />.
while (
  0 <= j{1} <= 256 /\
  j{1} = j6{2} /\
  zetas_inv{1} = NTT_Fq.zetas_inv /\
  zeta_ninv{2} = W32.of_int (-33544352) /\
  r{1} = lift_array256 rp7{2}
); last first.
skip => /> /#.
wp; sp. ecall{2} (Fq.plan_mul_corr (to_sint t6{2}) (to_sint zeta_ninv{2})).
skip => /> &1 &2 [#] j_lb j_ub j_eq zetas_eq.
do split.
- by smt().
- by smt().
  apply Array256.ext_eq => x xb.
  case (x = j6{1}) => [eq_j | neq_j].
  + rewrite eq_j set_eqiE; 1,2: smt().
    rewrite /lift_array256 mapiE; first by smt().
    simplify.
    rewrite mapiE; first by smt().
simplify.
    rewrite  /zetas_inv /= /scale127.
rewrite set_eqiE; 1,2: smt().
rewrite zetas_eq.
have sint_ninv : to_sint (W32.of_int 4261422944) = -33544352.
+ by rewrite to_sintE of_uintK /smod /=.
rewrite sint_ninv.
have -> : Fq.Plantard16.PLAN_MULRED (to_sint rp7{1}.[j6{1}] * -33544352) = Fq.Plantard16.PLAN_MULRED (to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q * qinv)).
+ have H : (to_sint rp7{1}.[j6{1}] * -33544352) %% R2 = (to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q * qinv)) %% R2.
  + have -> : -33544352 = smod (asint (inFq (-26)) * (-R2) %% q * qinv) R2.
    + by rewrite inFqK /q /R2 /L /qinv /smod /=.
    by rewrite -modzMmr smod_congr modzMmr.
    rewrite /Fq.Plantard16.PLAN_MULRED.
have H_smod : (to_sint rp7{1}.[j6{1}] * -33544352) %% R2 = (to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q * qinv)) %% R2.
+ have -> : -33544352 = smod (asint (inFq (-26)) * (-R2) %% q * qinv) R2.
  + by rewrite inFqK /q /R2 /L /qinv /smod /=.
  by rewrite -modzMmr smod_congr modzMmr.
have -> : smod (to_sint rp7{1}.[j6{1}] * -33544352) R2 = smod (to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q * qinv)) R2.
+ by rewrite !smodE H_smod.
by done.
have -> : to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q * qinv) = (to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q)) * qinv by ring.
rewrite -Fq.Plantard16.PLAN_MULRED_eq.
have qbnd : q < 2^(L - plan_alpha - 1) by rewrite /q /L /plan_alpha /=.
have z_bnd : 0 <= asint (inFq (-26)) * (-R2) %% q < q.
+ by smt(ltz_pmod Fq.Plantard16.q_bnd).
have coeff_bnd : -32768 <= to_sint rp7{1}.[j6{1}] < 32768.
+ have := W16.to_sint_cmp rp7{1}.[j6{1}]. by smt().
have input_range : q * R - q * 2^(L + plan_alpha) <= to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q) < R2 - q * 2^(L + plan_alpha).
+ move : z_bnd coeff_bnd.
  pose c := to_sint rp7{1}.[j6{1}].
  pose z := asint (inFq (-26)) * (-R2) %% q.
  move => hz hc.
  have hprod_lb : -32768 * q <= c * z by case (0 <= c) => ?; smt().
  have hprod_ub : c * z < 32768 * q by case (0 <= c) => ?; smt().
  rewrite /q /R /R2 /L /plan_alpha /=.
  by smt().
have [_ plan_cong] := Fq.Plantard16.plan_corr _ input_range qbnd.
have plan_inFq : inFq (Fq.Plantard16.PLAN_REDC (to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q))) = inFq (to_sint rp7{1}.[j6{1}] * (asint (inFq (-26)) * (-R2) %% q) * 1400).
+ have := plan_cong. rewrite /Fqcgr => H. by rewrite -eq_inFq.
rewrite plan_inFq.
rewrite !inFqM inFqM_mod.
have -> : inFq (to_sint rp7{1}.[j6{1}]) *
  (inFq (asint (inFq (-26))) * inFq (-R2)) * inFq 1400 =
  inFq (to_sint rp7{1}.[j6{1}]) *
    inFq (asint (inFq (-26))) * (inFq (-R2) * inFq 1400).
  by ring.
have -> : inFq (-R2) * inFq 1400 = inFq 1.
+ rewrite -inFqM_mod -eq_inFq /R2 /L /= /q /=. by done.
rewrite ZqRing.mulr1.
rewrite asintK.
    by ring.
  rewrite set_neqiE; 1,2: smt().
rewrite /lift_array256 mapiE; first by smt().
simplify.
rewrite mapiE; first by smt().
simplify.
rewrite set_neqiE; 1,2: smt().
    by done.
qed.
end NTT_Fq.
