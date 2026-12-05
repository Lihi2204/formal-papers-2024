module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Defs
public import Papers.arxiv_2401_14138.Discriminant
public import Papers.arxiv_2401_14138.Valuations
public import Papers.arxiv_2401_14138.Primes
public import Papers.arxiv_2401_14138.Computations

import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Exact `37`-adic Valuation of `P 333` and `(truncLogPoly 333).discr`

Proves `padicValInt 37 (P 333) = 37` and `padicValRat 37 (truncLogPoly 333).discr = -294`
(`main.tex:511`).
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Part 1: Fast Modular Arithmetic and `9`-th Root `w` in `ZMod (37 ^ 38)` -/

private def mulPow16Mod : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, a, r, m => (0 ^ 16 * a ^ r) % m | x + 1, a, r, m => ((x + 1) ^ 16 * a ^ r) % m

private def modPow16Fast : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m | _ + 1, _, 0, m => 1 % m
  | k + 1, a, e, m => mulPow16Mod (modPow16Fast k a (e / 16) m) a (e % 16) m

private theorem modPow16Fast_eq (a m : ℕ) :
    ∀ k e : ℕ, e < 16 ^ k → modPow16Fast k a e m = a ^ e % m
  | 0, e, he => by obtain rfl : e = 0 := Nat.lt_one_iff.mp (by simpa using he); rfl
  | _ + 1, 0, _ => rfl
  | k + 1, e + 1, he => by
    have hdiv : (e + 1) / 16 < 16 ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he)
    have hm : ∀ x, mulPow16Mod x a ((e + 1) % 16) m = (x ^ 16 * a ^ ((e + 1) % 16)) % m :=
      fun x ↦ by cases x <;> rfl
    simp only [modPow16Fast, hm]
    rw [modPow16Fast_eq a m k ((e + 1) / 16) hdiv, Nat.mul_mod, ← Nat.pow_mod,
      ← Nat.mul_mod, ← pow_mul, ← pow_add]; congr 2; omega

private lemma modPow16Fast_cast {k a e m : ℕ} (he : e < 16 ^ k) :
    (modPow16Fast k a e m : ZMod m) = (a : ZMod m) ^ e := by
  rw [modPow16Fast_eq a m k e he, ZMod.natCast_mod, Nat.cast_pow]

private abbrev M333 : ℕ := 390539993363777986320898213181845819006713655084697379373129
private instance : NeZero M333 := ⟨by decide⟩
private instance : Fact (1 < M333) := ⟨by decide⟩
private theorem M333_eq : M333 = 37 ^ 38 := by decide
private def w0Val : ℕ := 277712125743567679150367936136622531161672338016336931781334
private theorem w0_cert : modPow16Fast 50 2 (4 * 37 ^ 37) M333 = w0Val := by decide
private theorem w0_pow_9 : modPow16Fast 2 w0Val 9 M333 = 1 := by decide
private theorem w0_cyc :
    (modPow16Fast 2 w0Val 6 M333 + modPow16Fast 2 w0Val 3 M333 + 1) % M333 = 0 := by decide

private noncomputable def w : ZMod M333 := ((modPow 2 (4 * 37 ^ 37) M333 : ℕ) : ZMod M333)

private theorem w_eq_w0 : w = (w0Val : ZMod M333) := by
  rw [w, modPow_eq_pow_mod, ← modPow16Fast_eq 2 M333 50 (4 * 37 ^ 37) (by decide), w0_cert]

private theorem w_pow_nine : w ^ 9 = 1 := by
  have h1 : w0Val ^ 9 % M333 = 1 := by
    rw [← modPow16Fast_eq w0Val M333 2 9 (by decide), w0_pow_9]
  rw [w_eq_w0, ← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]

private theorem w_cyc : w ^ 6 + w ^ 3 + 1 = 0 := by
  have hc := congrArg (fun n : ℕ ↦ (n : ZMod M333)) w0_cyc
  rw [ZMod.natCast_mod, Nat.cast_zero, Nat.cast_add, Nat.cast_add, Nat.cast_one,
    modPow16Fast_cast (by decide), modPow16Fast_cast (by decide), ← w_eq_w0] at hc
  exact hc

/-! ### Part 2: Polynomial Factorization and Reduction Modulo `X ^ 37 - C ζ` -/

private lemma prod_three_roots {R : Type*} [CommRing R] {a b c : R}
    (h1 : a + b + c = 0) (h2 : a * b + a * c + b * c = 0) (T : R[X]) :
    (T - C a) * (T - C b) * (T - C c) = T ^ 3 - C (a * b * c) := by
  have hs1 : C a + C b + C c = 0 := by rw [← C_add, ← C_add, h1, C_0]
  have hs2 : C a * C b + C a * C c + C b * C c = 0 := by
    rw [← C_mul, ← C_mul, ← C_mul, ← C_add, ← C_add, h2, C_0]
  rw [C_mul, C_mul]; linear_combination -T ^ 2 * hs1 + T * hs2

private theorem prod_range_nine_sub_w (T : (ZMod M333)[X]) :
    ∏ j ∈ Finset.range 9, (T - C (w ^ j)) = T ^ 9 - 1 := by
  have h9 := w_pow_nine; have hc := w_cyc
  have htrip (S : (ZMod M333)[X]) (u : ZMod M333) :
      (S - C u) * (S - C (u * w ^ 3)) * (S - C (u * w ^ 6)) = S ^ 3 - C (u ^ 3) := by
    have hs := prod_three_roots (a := u) (b := u * w ^ 3) (c := u * w ^ 6)
      (by linear_combination u * hc) (by linear_combination u ^ 2 * (hc + h9)) S
    rwa [show u * (u * w ^ 3) * (u * w ^ 6) = u ^ 3 by linear_combination u ^ 3 * h9] at hs
  have h036 := htrip T 1; rw [one_mul, one_mul, one_pow, C_1] at h036
  have h147 := htrip T w; rw [(pow_succ' w 3).symm, (pow_succ' w 6).symm] at h147
  have h258 := htrip T (w ^ 2)
  rw [← pow_add, ← pow_add, ← pow_mul, show (2 : ℕ) + 3 = 5 by decide,
    show (2 : ℕ) + 6 = 8 by decide, show (2 : ℕ) * 3 = 6 by decide] at h258
  have h3 := htrip (T ^ 3) 1
  rw [one_mul, one_mul, one_pow, C_1, ← pow_mul, show (3 : ℕ) * 3 = 9 by decide] at h3
  simp only [Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul, pow_zero,
    pow_one]
  calc (T - C 1) * (T - C w) * (T - C (w ^ 2)) * (T - C (w ^ 3)) * (T - C (w ^ 4)) *
        (T - C (w ^ 5)) * (T - C (w ^ 6)) * (T - C (w ^ 7)) * (T - C (w ^ 8))
      = ((T - 1) * (T - C (w ^ 3)) * (T - C (w ^ 6))) *
          ((T - C w) * (T - C (w ^ 4)) * (T - C (w ^ 7))) *
          ((T - C (w ^ 2)) * (T - C (w ^ 5)) * (T - C (w ^ 8))) := by rw [C_1]; ring
    _ = T ^ 9 - 1 := by rw [h036, h147, h258, h3]

private lemma map_X_sub_one_mul_truncLogDerivPoly (m : ℕ) :
    (Polynomial.X - C (1 : ZMod M333)) *
        (truncLogDerivPoly m).map (Int.castRingHom (ZMod M333)) = Polynomial.X ^ m - 1 := by
  simpa [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, C_1] using
    congrArg (Polynomial.map (Int.castRingHom (ZMod M333))) (X_sub_one_mul_truncLogDerivPoly m)

private theorem truncLogDerivPoly_333_map_eq :
    (truncLogDerivPoly 333).map (Int.castRingHom (ZMod M333)) =
      (truncLogDerivPoly 37).map (Int.castRingHom (ZMod M333)) *
        ∏ j ∈ Finset.Icc 1 8, (Polynomial.X ^ 37 - C (w ^ j)) := by
  have hprod := prod_range_nine_sub_w (Polynomial.X ^ 37)
  rw [show Finset.range 9 = insert 0 (Finset.Icc 1 8) by decide,
    Finset.prod_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 8), pow_zero, C_1,
    ← pow_mul, show 37 * 9 = 333 by decide] at hprod
  refine (monic_X_sub_C (1 : ZMod M333)).isRegular.left ?_
  change (Polynomial.X - C 1) * _ = (Polynomial.X - C 1) * _
  rw [map_X_sub_one_mul_truncLogDerivPoly 333, ← mul_assoc,
    map_X_sub_one_mul_truncLogDerivPoly 37, hprod]

private lemma resultant_prod_left {R : Type*} [CommRing R] (s : Finset ℕ)
    (g : ℕ → R[X]) (f : R[X]) (d n : ℕ) (hg : ∀ j ∈ s, (g j).natDegree ≤ d)
    (hf : f.natDegree ≤ n) :
    (∏ j ∈ s, g j).resultant f (s.card * d) n = ∏ j ∈ s, (g j).resultant f d n := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hdeg : (∏ j ∈ s, g j).natDegree ≤ s.card * d := (natDegree_prod_le _ _).trans <| by
      rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ d fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      add_mul, one_mul, add_comm,
      resultant_mul_left_of_natDegree_le (hg a (Finset.mem_insert_self a s)) hdeg hf,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private noncomputable def a333 (k : ℕ) : ZMod M333 :=
  if k = 0 then (Nat.lcmUpto 333 : ZMod M333) else ((Nat.lcmUpto 333 / k : ℕ) : ZMod M333)
private lemma a333_zero : a333 0 = (Nat.lcmUpto 333 : ZMod M333) := by
  rw [a333, ite_eq_left_iff]; exact fun h ↦ absurd rfl h
private lemma a333_ne {k : ℕ} (hk : k ≠ 0) :
    a333 k = ((Nat.lcmUpto 333 / k : ℕ) : ZMod M333) := by
  rw [a333, ite_eq_right_iff]; exact fun h ↦ absurd h hk

private lemma intTruncLogPoly_333_map_eq :
    (intTruncLogPoly 333).map (Int.castRingHom (ZMod M333)) =
      ∑ k ∈ Finset.range 334, C (a333 k) * Polynomial.X ^ k := by
  rw [intTruncLogPoly_def, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_C,
    show Finset.range 334 = insert 0 (Finset.Icc 1 333) by ext k; simp; omega,
    Finset.sum_insert (by simp)]
  simp only [Int.coe_castRingHom, Int.cast_natCast, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, map_X, pow_zero, mul_one]
  exact congrArg₂ (· + ·) (by rw [a333_zero]) <| Finset.sum_congr rfl fun k hk ↦ by
    rw [a333_ne (by rw [Finset.mem_Icc] at hk; omega)]

private noncomputable def redPoly (ζ : ZMod M333) : (ZMod M333)[X] :=
  ∑ k ∈ Finset.range 334, C (a333 k * ζ ^ (k / 37)) * Polynomial.X ^ (k % 37)

private lemma natDegree_redPoly_le (ζ : ZMod M333) : (redPoly ζ).natDegree ≤ 36 :=
  natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Nat.mod_lt k (by decide)))

private lemma redPoly_mul_decomp (ζ : ZMod M333) :
    ∃ Q : (ZMod M333)[X], Q.natDegree ≤ 296 ∧
      (intTruncLogPoly 333).map (Int.castRingHom (ZMod M333)) =
        redPoly ζ + (Polynomial.X ^ 37 - C ζ) * Q := by
  obtain ⟨Q, hQ⟩ : (Polynomial.X ^ 37 - C ζ) ∣
      (intTruncLogPoly 333).map (Int.castRingHom (ZMod M333)) - redPoly ζ := by
    rw [intTruncLogPoly_333_map_eq, redPoly, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_
    have hpow : (Polynomial.X : (ZMod M333)[X]) ^ k =
        Polynomial.X ^ (k % 37) * (Polynomial.X ^ 37) ^ (k / 37) := by
      conv_lhs => rw [← Nat.div_add_mod k 37, pow_add, pow_mul, mul_comm]
    rw [show C (a333 k) * Polynomial.X ^ k - C (a333 k * ζ ^ (k / 37)) * Polynomial.X ^ (k % 37) =
        C (a333 k) * Polynomial.X ^ (k % 37) *
          ((Polynomial.X ^ 37) ^ (k / 37) - (C ζ) ^ (k / 37)) by
        rw [hpow, map_mul, map_pow]; ring]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
  refine ⟨Q, ?_, eq_add_of_sub_eq' hQ⟩
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  · have h1 : ((Polynomial.X ^ 37 - C ζ) * Q).natDegree ≤ 333 := by
      rw [← hQ]; exact (natDegree_sub_le _ _).trans (max_le
        (natDegree_map_le.trans (natDegree_intTruncLogPoly 333).le)
        ((natDegree_redPoly_le ζ).trans (by decide)))
    have h2 := (monic_X_pow_sub_C ζ (n := 37) (by decide)).natDegree_mul' hQ0
    rw [natDegree_X_pow_sub_C] at h2; omega

private lemma resultant_X_pow_sub_intTruncLogPoly_333 (ζ : ZMod M333) :
    (Polynomial.X ^ 37 - C ζ).resultant
        ((intTruncLogPoly 333).map (Int.castRingHom (ZMod M333))) 37 333 =
      (Polynomial.X ^ 37 - C ζ).resultant (redPoly ζ) 37 333 := by
  obtain ⟨Q, hdegQ, hF⟩ := redPoly_mul_decomp ζ
  rw [hF]; exact resultant_add_mul_right _ _ _ _ _ (by omega) (natDegree_X_pow_sub_C ζ).le

private lemma resultant_D0_intTruncLogPoly_333 :
    ((truncLogDerivPoly 37).map (Int.castRingHom (ZMod M333))).resultant
        ((intTruncLogPoly 333).map (Int.castRingHom (ZMod M333))) 36 333 =
      ((truncLogDerivPoly 37).map (Int.castRingHom (ZMod M333))).resultant
        (redPoly 1) 36 333 := by
  let D0 := (truncLogDerivPoly 37).map (Int.castRingHom (ZMod M333))
  obtain ⟨Q, hdegQ, hF⟩ := redPoly_mul_decomp 1
  have hF' : (intTruncLogPoly 333).map (Int.castRingHom (ZMod M333)) =
      redPoly 1 + D0 * ((Polynomial.X - C 1) * Q) := by
    rw [hF, ← mul_assoc, mul_comm D0, map_X_sub_one_mul_truncLogDerivPoly 37, C_1]
  have hdegQ' : ((Polynomial.X - C 1) * Q).natDegree ≤ 297 :=
    natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
  rw [hF']; exact resultant_add_mul_right D0 (redPoly 1) ((Polynomial.X - C 1) * Q) 36 333
    (by omega) (natDegree_map_le.trans (natDegree_truncLogDerivPoly 37).le)

private lemma filter_range_334_mod {r m : ℕ} (hr : r ≤ 36)
    (hm : ∀ q, q < m ↔ 37 * q + r < 334) :
    (Finset.range 334).filter (fun k ↦ r = k % 37) =
      (Finset.range m).image (fun q ↦ 37 * q + r) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, hm]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨k / 37, by omega, by omega⟩, fun ⟨q, hq, h⟩ ↦ h ▸ ⟨hq, by omega⟩⟩

private lemma coeff_redPoly_zero (ζ : ZMod M333) :
    (redPoly ζ).coeff 0 = (Nat.lcmUpto 333 : ZMod M333) +
      ∑ q ∈ (Finset.Icc 1 9 : Finset ℕ),
        ((Nat.lcmUpto 333 / (37 * q) : ℕ) : ZMod M333) * ζ ^ q := by
  rw [redPoly, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; rw [← Finset.sum_filter]
  rw [filter_range_334_mod (r := 0) (m := 10) (by decide) (fun q ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega),
    show Finset.range 10 = insert 0 (Finset.Icc 1 9) by ext q; simp; omega,
    Finset.sum_insert (by simp)]
  refine congrArg₂ (· + ·) (by rw [mul_zero, add_zero, a333_zero, Nat.zero_div, pow_zero, mul_one])
    (Finset.sum_congr rfl fun q hq ↦ ?_)
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  rw [add_zero, a333_ne (by omega), Nat.mul_div_right q (by decide)]

private lemma coeff_redPoly_pos (ζ : ZMod M333) {r : ℕ} (hr1 : 1 ≤ r) (hr36 : r ≤ 36) :
    (redPoly ζ).coeff r =
      ∑ q ∈ Finset.range 9, ((Nat.lcmUpto 333 / (37 * q + r) : ℕ) : ZMod M333) * ζ ^ q := by
  rw [redPoly, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; rw [← Finset.sum_filter]
  rw [filter_range_334_mod (r := r) (m := 9) hr36 (fun q ↦ by omega),
    Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [a333_ne (by omega), show (37 * q + r) / 37 =
    q by omega]

/-! ### Part 3: Projections to `ZMod 37` and `ZMod 1369` (`37 ^ 2`) -/

private noncomputable def phi : ZMod M333 →+* ZMod 37 :=
  ZMod.castHom (by rw [M333_eq]; exact dvd_pow_self 37 (by decide)) (ZMod 37)
private noncomputable def phi2 : ZMod M333 →+* ZMod 1369 :=
  ZMod.castHom (by
    rw [M333_eq, show (1369 : ℕ) = 37 ^ 2 by decide]; exact pow_dvd_pow 37 (by decide)) (ZMod 1369)

private def gcdFast : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a | k + 1, a, b => if b = 0 then a else gcdFast k b (a % b)

private lemma gcdFast_eq : ∀ k a b : ℕ, b ≤ k → gcdFast (k + 1) a b = Nat.gcd a b
  | _, a, 0, _ => by simp [gcdFast]
  | 0, _, _ + 1, hb => by omega
  | k + 1, a, b + 1, hb => by
    have hk : a % (b + 1) ≤ k := Nat.le_of_lt_succ ((Nat.mod_lt a (Nat.succ_pos b)).trans_le hb)
    rw [gcdFast, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero b)),
      gcdFast_eq k (b + 1) (a % (b + 1)) hk, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

private def lcmStep (acc x : ℕ) : ℕ := acc * x / gcdFast 334 acc x

private lemma lcm_toFinset_le (l : List ℕ) (hl : ∀ x ∈ l, x ≤ 333) (acc : ℕ) :
    Nat.lcm acc (l.toFinset.lcm id) = l.foldl lcmStep acc := by
  induction l generalizing acc with
  | nil => simp [Nat.lcm]
  | cons x xs ih =>
    have hstep : lcmStep acc x = Nat.lcm acc x := by
      rw [lcmStep, gcdFast_eq 333 acc x (hl x (by simp))]; rfl
    simp only [List.toFinset_cons, Finset.lcm_insert, id_eq, List.foldl_cons, _root_.lcm_eq_nat_lcm]
    rw [hstep, ← ih (fun y hy ↦ hl y (by simp [hy])) (Nat.lcm acc x), Nat.lcm_assoc]

private def range333 : List ℕ :=
  List.range' 1 40 ++ List.range' 41 40 ++ List.range' 81 40 ++ List.range' 121 40 ++
    List.range' 161 40 ++ List.range' 201 40 ++ List.range' 241 40 ++
    List.range' 281 40 ++ List.range' 321 13

private abbrev c1Val : ℕ := 5342931457063200
private abbrev c2Val : ℕ := 32433859254793982911622772305630400
private abbrev c3Val : ℕ := 955888052326228459513511038256280353796626534577600
private abbrev c4Val : ℕ := 117671955487901874837890815641362681946988303003141220897970719568000
private abbrev c5Val : ℕ :=
  337293588832926264639465766794841407432394382 * 10 ^ 45 +
    785157234228847021917234018060677390066992000
private abbrev c6Val : ℕ :=
  4594207074026395847222178713025184283686918855397125 * 10 ^ 52 +
    7018827742120147044948642588526644918430507590896000
private abbrev c7Val : ℕ :=
  2275845586769350210712070775690422000331521436067800531287991 * 10 ^ 61 +
    5227694429505545426681153113044812707729207780780605464288000
private abbrev c8Val : ℕ :=
  8539932810767769129470800784668112901945803783207537389902730602117902 * 10 ^ 70 +
    7537042822352038761526755772257061185320906491084795169236814806048000
private abbrev c9Val : ℕ :=
  282671776036413158185483505972514537054406105224169487605780382930102581 * 10 ^ 71 +
    14761174198524830065356160617087252341220048549067201017385700801888000

private theorem lcmUpto_333_div_37_mod : ((Nat.lcmUpto 333 / 37 : ℕ) : ZMod 1369) = 855 := by
  have hset : Finset.Icc 1 333 = range333.toFinset := by
    ext k; simp only [Finset.mem_Icc, range333, List.mem_toFinset, List.mem_append,
      List.mem_range'_1]
    omega
  have hle : ∀ x ∈ range333, x ≤ 333 := fun x hx ↦ by
    simp only [range333, List.mem_append, List.mem_range'_1] at hx; omega
  have hval : Nat.lcmUpto 333 = range333.foldl lcmStep 1 := by
    rw [Nat.lcmUpto, hset,
      ← show Nat.lcm 1 (range333.toFinset.lcm id) = range333.toFinset.lcm id by simp [Nat.lcm],
      lcm_toFinset_le range333 hle 1]
  have h1 : (List.range' 1 40).foldl lcmStep 1 = c1Val := by decide
  have h2 : (List.range' 41 40).foldl lcmStep c1Val = c2Val := by decide
  have h3 : (List.range' 81 40).foldl lcmStep c2Val = c3Val := by decide
  have h4 : (List.range' 121 40).foldl lcmStep c3Val = c4Val := by decide
  have h5 : (List.range' 161 40).foldl lcmStep c4Val = c5Val := by decide
  have h6 : (List.range' 201 40).foldl lcmStep c5Val = c6Val := by decide
  have h7 : (List.range' 241 40).foldl lcmStep c6Val = c7Val := by decide
  have h8 : (List.range' 281 40).foldl lcmStep c7Val = c8Val := by decide
  have h9 : (List.range' 321 13).foldl lcmStep c8Val = c9Val := by decide
  have hmod : (c9Val / 37) % 1369 = 855 := by decide
  rw [← ZMod.natCast_mod, hval, range333]; simp only [List.foldl_append]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hmod, Nat.cast_ofNat]

private theorem lcmUpto_333_div_37_mod_37 : ((Nat.lcmUpto 333 / 37 : ℕ) : ZMod 37) = 4 := by
  have h := congrArg (ZMod.castHom (by decide : 37 ∣ 1369) (ZMod 37)) lcmUpto_333_div_37_mod
  rw [map_natCast, show (855 : ZMod 1369) = ((855 : ℕ) : ZMod 1369) from Nat.cast_ofNat.symm,
    map_natCast] at h; exact h.trans (by decide)

private theorem dvd_lcmUpto_333_div_of_not_dvd {q r : ℕ} (hq : q < 9) (hr1 : 1 ≤ r)
    (hr36 : r ≤ 36) : 37 ∣ Nat.lcmUpto 333 / (37 * q + r) := by
  have hmul : (37 * q + r) * (Nat.lcmUpto 333 / (37 * q + r)) = Nat.lcmUpto 333 :=
    Nat.mul_div_cancel' (Nat.dvd_lcmUpto (by omega) (by omega))
  exact (prime_37.dvd_mul.mp
    (hmul ▸ Nat.dvd_lcmUpto (by decide) (by decide))).resolve_left (by omega)

private lemma coprime_37_of_lt {q : ℕ} (hq1 : 1 ≤ q) (hq37 : q < 37) : q.Coprime 37 :=
  (prime_37.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1 hq37)).symm

private lemma lcmUpto_333_div_37_mul_mod_gen {m c q : ℕ}
    (hm : ((Nat.lcmUpto 333 / 37 : ℕ) : ZMod m) = c) (hq1 : 1 ≤ q) (hq9 : q ≤ 9)
    (hcop : Nat.Coprime q m) :
    ((Nat.lcmUpto 333 / (37 * q) : ℕ) : ZMod m) = (q : ZMod m)⁻¹ * c := by
  have hq_mul : q * (Nat.lcmUpto 333 / (37 * q)) = Nat.lcmUpto 333 / 37 :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 37) (by
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_lcmUpto (by omega) (by omega)),
        Nat.mul_div_cancel' (Nat.dvd_lcmUpto (by decide) (by decide))])
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod m)) hq_mul; rw [Nat.cast_mul, hm] at hcast
  calc ((Nat.lcmUpto 333 / (37 * q) : ℕ) : ZMod m)
      = (q : ZMod m)⁻¹ * ((q : ZMod m) * ((Nat.lcmUpto 333 / (37 * q) : ℕ) : ZMod m)) := by
        rw [← mul_assoc, mul_comm (q : ZMod m)⁻¹, ZMod.coe_mul_inv_eq_one q hcop, one_mul]
    _ = (q : ZMod m)⁻¹ * c := by rw [hcast]

private def inv37 (q : ℕ) : ℕ := modPow16Fast 2 q 35 37
private def inv1369 (q : ℕ) : ℕ := modPow16Fast 3 q 1331 1369

private lemma zmod_inv_eq {m q v : ℕ} (hcop : Nat.Coprime q m)
    (hm : (q * v) % m = 1) : (q : ZMod m)⁻¹ = (v : ZMod m) := by
  have hmul : (q : ZMod m) * (v : ZMod m) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hm, Nat.cast_one]
  rw [← mul_one (q : ZMod m)⁻¹, ← hmul, ← mul_assoc, mul_comm (q : ZMod m)⁻¹,
    ZMod.coe_mul_inv_eq_one q hcop, one_mul]

private lemma inv37_coe {q : ℕ} (hq1 : 1 ≤ q) (hq9 : q ≤ 9) :
    (q : ZMod 37)⁻¹ = (inv37 q : ZMod 37) :=
  zmod_inv_eq (coprime_37_of_lt hq1 (by omega)) (by interval_cases q <;> decide)

private lemma inv1369_coe {q : ℕ} (hq1 : 1 ≤ q) (hq9 : q ≤ 9) :
    (q : ZMod 1369)⁻¹ = (inv1369 q : ZMod 1369) :=
  zmod_inv_eq ((coprime_37_of_lt hq1 (by omega)).pow_right 2) (by interval_cases q <;> decide)

private lemma sum_Icc_1_9_eq {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ q ∈ (Finset.Icc 1 9 : Finset ℕ), f q = ((List.range' 1 9).map f).sum := by
  rw [show (Finset.Icc 1 9 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9} by decide,
    show List.range' 1 9 = [1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]; simp

private lemma cast_list_sum {R : Type*} [Semiring R] (l : List ℕ) :
    ((l.sum : ℕ) : R) = (l.map fun n : ℕ ↦ (n : R)).sum := by
  induction l with | nil => simp | cons x xs ih => simp [ih]

private noncomputable def cVal (j : ℕ) : ZMod 37 :=
  ∑ q ∈ (Finset.Icc 1 9 : Finset ℕ), (q : ZMod 37)⁻¹ * 4 * (16 : ZMod 37) ^ (j * q)
private def cValNat (j : ℕ) : ℕ :=
  ((List.range' 1 9).map fun q ↦ inv37 q * 4 * modPow16Fast 2 16 (j * q) 37).sum % 37

private lemma cVal_eq_nat {j : ℕ} (hj : j ≤ 8) : cVal j = (cValNat j : ZMod 37) := by
  rw [cVal, sum_Icc_1_9_eq, cValNat, ZMod.natCast_mod, cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
  obtain ⟨hq1, hq9⟩ : 1 ≤ q ∧ q ≤ 9 := by simp only [List.mem_range'_1] at hq; omega
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, ← inv37_coe hq1 hq9]
  rw [modPow16Fast_cast (k := 2) (a := 16) (m := 37) (by nlinarith), Nat.cast_ofNat]

private theorem cVal_three : cVal 3 = 0 := by
  rw [cVal_eq_nat (by decide), show cValNat 3 = 0 by decide, Nat.cast_zero]
private theorem cVal_nonzero {j : ℕ} (hj : j ≤ 8) (hj3 : j ≠ 3) : cVal j ≠ 0 := by
  rw [cVal_eq_nat hj, Ne, ZMod.natCast_eq_zero_iff]
  interval_cases j <;> first | exact absurd rfl hj3 | decide
private theorem phi_w : phi w = 16 := by
  have hw0 : w0Val % 37 = 16 := by decide
  rw [w_eq_w0, map_natCast, ← ZMod.natCast_mod, hw0, Nat.cast_ofNat]
private theorem phi2_w : phi2 w = 1015 := by
  have hw0 : w0Val % 1369 = 1015 := by decide
  rw [w_eq_w0, map_natCast, ← ZMod.natCast_mod, hw0, Nat.cast_ofNat]

private theorem redPoly_map_phi (j : ℕ) : (redPoly (w ^ j)).map phi = C (cVal j) := by
  ext r; rw [coeff_map, coeff_C]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [↓reduceIte, coeff_redPoly_zero, map_add, map_sum]
    have hL0 : phi (Nat.lcmUpto 333 : ZMod M333) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]; exact Nat.dvd_lcmUpto (by decide) (by decide)
    rw [hL0, zero_add]; dsimp only [cVal]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq1, hq9⟩ := Finset.mem_Icc.mp hq
    simp only [map_mul, map_pow, phi_w, ← pow_mul, map_natCast,
      lcmUpto_333_div_37_mul_mod_gen lcmUpto_333_div_37_mod_37 hq1 hq9
        (coprime_37_of_lt hq1 (by omega)), Nat.cast_ofNat]
  · simp only [hr0, ↓reduceIte]
    by_cases hr37 : r < 37
    · rw [coeff_redPoly_pos (w ^ j) (by omega) (by omega), map_sum]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [map_mul, map_natCast, (ZMod.natCast_eq_zero_iff _ 37).mpr
        (dvd_lcmUpto_333_div_of_not_dvd (Finset.mem_range.mp hq) (by omega) (by omega)), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_redPoly_le _).trans_lt (by omega)), map_zero]

/-! ### Part 4: Exact Factor `37 ^ 37` at `j = 3` -/

private noncomputable def redPoly37Div : (ZMod M333)[X] :=
  ∑ r ∈ Finset.range 37,
    C ((((redPoly (w ^ 3)).coeff r).val / 37 : ℕ) : ZMod M333) * Polynomial.X ^ r

private lemma natDegree_redPoly37Div_le : redPoly37Div.natDegree ≤ 36 :=
  natDegree_sum_le_of_forall_le _ _ fun _ hr ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

private lemma dvd_val_coeff_redPoly_three (r : ℕ) : 37 ∣ ((redPoly (w ^ 3)).coeff r).val := by
  have hmap := congrArg (fun p : (ZMod 37)[X] ↦ p.coeff r) (redPoly_map_phi 3)
  rw [coeff_map, cVal_three, C_0, coeff_zero] at hmap
  exact (ZMod.natCast_eq_zero_iff _ 37).mp <| by
    rw [← map_natCast phi, ZMod.natCast_zmod_val, hmap]

private lemma redPoly_three_eq_37_mul :
    redPoly (w ^ 3) = C (37 : ZMod M333) * redPoly37Div := by
  ext r; rw [coeff_C_mul]
  by_cases hr37 : r < 37
  · rw [redPoly37Div, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r (fun _ _ hir ↦ by simp [hir.symm])
      (fun hr ↦ absurd (Finset.mem_range.mpr hr37) hr)]
    simp only [↓reduceIte]
    conv_lhs => rw [← ZMod.natCast_zmod_val ((redPoly (w ^ 3)).coeff r),
      ← Nat.mul_div_cancel' (dvd_val_coeff_redPoly_three r), Nat.cast_mul, Nat.cast_ofNat]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_redPoly_le _).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (natDegree_redPoly37Div_le.trans_lt (by omega)), mul_zero]

private lemma phi2_coeff_redPoly_three_zero : phi2 ((redPoly (w ^ 3)).coeff 0) = 37 := by
  rw [coeff_redPoly_zero, map_add, map_sum]
  have hL : phi2 (Nat.lcmUpto 333 : ZMod M333) = 37 * 855 := by
    rw [map_natCast, ← Nat.mul_div_cancel' (Nat.dvd_lcmUpto (m := 37) (by decide) (by decide)),
      Nat.cast_mul, lcmUpto_333_div_37_mod]; norm_cast
  have hsum : ∑ q ∈ (Finset.Icc 1 9 : Finset ℕ),
      phi2 (((Nat.lcmUpto 333 / (37 * q) : ℕ) : ZMod M333) * (w ^ 3) ^ q) =
      ∑ q ∈ (Finset.Icc 1 9 : Finset ℕ),
        (inv1369 q : ZMod 1369) * 855 * (1015 : ZMod 1369) ^ (3 * q) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hq1, hq9⟩ := Finset.mem_Icc.mp hq
    simp only [map_mul, map_pow, phi2_w, ← pow_mul, map_natCast,
      lcmUpto_333_div_37_mul_mod_gen lcmUpto_333_div_37_mod hq1 hq9
        ((coprime_37_of_lt hq1 (by omega)).pow_right 2), inv1369_coe hq1 hq9, Nat.cast_ofNat]
  rw [hL, hsum, sum_Icc_1_9_eq]
  have hnat : (37 * 855 + ((List.range' 1 9).map fun q ↦
      inv1369 q * 855 * modPow16Fast 2 1015 (3 * q) 1369).sum) % 1369 = 37 := by decide
  have hcast := congrArg (fun n : ℕ ↦ (n : ZMod 1369)) hnat
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, cast_list_sum, List.map_map,
    Nat.cast_ofNat] at hcast
  have hmap : ((List.range' 1 9).map
      ((fun n : ℕ ↦ (n : ZMod 1369)) ∘ fun q ↦
        inv1369 q * 855 * modPow16Fast 2 1015 (3 * q) 1369)).sum =
      ((List.range' 1 9).map fun q ↦
        (inv1369 q : ZMod 1369) * 855 * (1015 : ZMod 1369) ^ (3 * q)).sum := by
    refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
    have hq9 : q ≤ 9 := by simp only [List.mem_range'_1] at hq; omega
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    rw [modPow16Fast_cast (k := 2) (a := 1015) (m := 1369) (by nlinarith), Nat.cast_ofNat]
  rw [← hmap]; exact hcast

private lemma phi2_coeff_redPoly_three_pos {r : ℕ} (hr1 : 1 ≤ r) (hr36 : r ≤ 36) :
    phi2 ((redPoly (w ^ 3)).coeff r) = 0 := by
  rw [coeff_redPoly_pos (w ^ 3) hr1 hr36, map_sum]
  let cr : ZMod 1369 := (37 : ZMod 1369) * (((r : ZMod 37)⁻¹ * 4).val : ZMod 1369)
  have hterm : ∀ q ∈ Finset.range 9,
      phi2 (((Nat.lcmUpto 333 / (37 * q + r) : ℕ) : ZMod M333) * (w ^ 3) ^ q) =
        cr * (phi2 (w ^ 3)) ^ q := fun q hq ↦ by
    have hq9 : q < 9 := Finset.mem_range.mp hq
    let t := (Nat.lcmUpto 333 / (37 * q + r)) / 37
    have ht_mul : 37 * t = Nat.lcmUpto 333 / (37 * q + r) :=
      Nat.mul_div_cancel' (dvd_lcmUpto_333_div_of_not_dvd hq9 hr1 hr36)
    have hqr : (37 * q + r) * t = Nat.lcmUpto 333 / 37 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 37) (by
        rw [← mul_assoc, mul_comm 37, mul_assoc, ht_mul,
          Nat.mul_div_cancel' (Nat.dvd_lcmUpto (by omega) (by omega)),
          Nat.mul_div_cancel' (Nat.dvd_lcmUpto (m := 37) (by decide) (by decide))])
    have ht37 : (t : ZMod 37) = (r : ZMod 37)⁻¹ * 4 := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ZMod 37)) hqr
      rw [Nat.cast_mul, lcmUpto_333_div_37_mod_37, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, zero_add] at hcast
      calc (t : ZMod 37) = (r : ZMod 37)⁻¹ * ((r : ZMod 37) * (t : ZMod 37)) := by
            rw [← mul_assoc, mul_comm (r : ZMod 37)⁻¹,
              ZMod.coe_mul_inv_eq_one r (coprime_37_of_lt hr1 (by omega)), one_mul]
        _ = (r : ZMod 37)⁻¹ * 4 := by rw [hcast]
    have hphi2_m : phi2 ((Nat.lcmUpto 333 / (37 * q + r) : ℕ) : ZMod M333) = cr := by
      have ht_mod : t % 37 = ((r : ZMod 37)⁻¹ * 4).val := by rw [← ht37, ZMod.val_natCast]
      rw [map_natCast, ← ht_mul, show t = 37 * (t / 37) + t % 37 from (Nat.div_add_mod t 37).symm,
        ht_mod]
      push_cast; rw [mul_add, ← mul_assoc, show (37 : ZMod 1369) * 37 =
        0 by decide, zero_mul, zero_add]
    rw [map_mul, map_pow, hphi2_m, ← map_pow]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcyc : 1 + phi2 (w ^ 3) + (phi2 (w ^ 3)) ^ 2 = 0 := by
    have h := congrArg phi2 w_cyc
    simp only [map_add, map_one, map_pow, map_zero] at h; rw [map_pow]; linear_combination h
  have hsum9 : ∑ q ∈ Finset.range 9, (phi2 (w ^ 3)) ^ q =
      (1 + phi2 (w ^ 3) + (phi2 (w ^ 3)) ^ 2) *
        (1 + (phi2 (w ^ 3)) ^ 3 + (phi2 (w ^ 3)) ^ 6) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]; ring
  rw [hsum9, hcyc, zero_mul, mul_zero]

private lemma nat_div_37_mod_37_of_dvd {n : ℕ} (hdvd : 37 ∣ n) :
    ((n / 37 : ℕ) : ZMod 37) = (((n % 1369) / 37 : ℕ) : ZMod 37) := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [Nat.mul_div_right _ (by decide), ← ZMod.natCast_mod k 37]
  have hmod : (37 * k) % 1369 = 37 * (k % 37) := by
    conv_lhs => rw [show k = 37 * (k / 37) + k % 37 from (Nat.div_add_mod k 37).symm]
    rw [mul_add, ← mul_assoc, show 37 * 37 = 1369 by decide, Nat.add_mod,
      Nat.mul_mod_right, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by have := Nat.mod_lt k (by decide : 0 < 37); omega)]
  rw [hmod, Nat.mul_div_right _ (by decide)]

private theorem redPoly37Div_map_phi : redPoly37Div.map phi = C (1 : ZMod 37) := by
  ext r; rw [coeff_map, coeff_C]
  rcases lt_or_ge r 37 with hr37 | hr37
  · rw [redPoly37Div, finsetSum_coeff]; simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single r (fun _ _ hir ↦ by simp [hir.symm])
      (fun hr ↦ absurd (Finset.mem_range.mpr hr37) hr)]
    simp only [↓reduceIte, map_natCast, nat_div_37_mod_37_of_dvd (dvd_val_coeff_redPoly_three r)]
    rw [show ((redPoly (w ^ 3)).coeff r).val % 1369 = (phi2 ((redPoly (w ^ 3)).coeff r)).val by
      rw [← ZMod.val_natCast, ← map_natCast phi2, ZMod.natCast_zmod_val]]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [phi2_coeff_redPoly_three_zero]; decide
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
        phi2_coeff_redPoly_three_pos (by omega) (by omega)]; simp
  · rw [coeff_eq_zero_of_natDegree_lt (natDegree_redPoly37Div_le.trans_lt (by omega)), map_zero]
    simp [show r ≠ 0 by omega]

/-! ### Part 5: Main Valuation Theorems for `n = 333` -/

private lemma resultant_map_C_of_coeff_one {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {f g : R[X]} {m n : ℕ} {c : S}
    (hcoeff : (f.map φ).coeff m = 1) (hmap : g.map φ = C c) :
    φ (f.resultant g m n) = c ^ m := by
  rw [← resultant_map_map, hmap, resultant_C_right, hcoeff, one_pow, one_mul]

/-- `37`-adic valuation of `P 333` is `37`. -/
theorem padicValInt_37_P_333 : padicValInt 37 (P 333) = 37 := by
  have : Fact (Nat.Prime 37) := ⟨prime_37⟩
  let ι := Int.castRingHom (ZMod M333)
  let D := (truncLogDerivPoly 333).map ι; let D0 := (truncLogDerivPoly 37).map ι
  let F := (intTruncLogPoly 333).map ι
  let Gj : ℕ → (ZMod M333)[X] := fun j ↦ Polynomial.X ^ 37 - C (w ^ j)
  have hPmap : ((P 333 : ℤ) : ZMod M333) = D.resultant F 332 333 := by
    have hcomm : P 333 = (truncLogDerivPoly 333).resultant (intTruncLogPoly 333) 332 333 := by
      rw [P_def, resultant_comm, show ((-1 : ℤ) ^ (333 * 332)) = 1 by
        rw [show 333 * 332 = 2 * 55278 by decide, pow_mul, neg_one_sq, one_pow], one_mul]
    change ι (P 333) = _; rw [hcomm, ← resultant_map_map]
  have hGj_deg : ∀ j ∈ Finset.Icc 1 8, (Gj j).natDegree ≤ 37 := fun j _ ↦
    (natDegree_X_pow_sub_C (w ^ j)).le
  have hF_deg : F.natDegree ≤ 333 := natDegree_map_le.trans (natDegree_intTruncLogPoly 333).le
  have hfac : D.resultant F 332 333 =
      D0.resultant F 36 333 * ∏ j ∈ Finset.Icc 1 8, (Gj j).resultant F 37 333 := by
    have hD0_deg : D0.natDegree ≤ 36 := natDegree_map_le.trans (natDegree_truncLogDerivPoly 37).le
    have hprod_deg : (∏ j ∈ Finset.Icc 1 8, Gj j).natDegree ≤ 296 :=
      (natDegree_prod_le _ _).trans (by simpa using Finset.sum_le_sum hGj_deg)
    rw [show D = D0 * ∏ j ∈ Finset.Icc 1 8, Gj j from truncLogDerivPoly_333_map_eq,
      show (332 : ℕ) = 36 + 296 by decide,
      resultant_mul_left_of_natDegree_le hD0_deg hprod_deg hF_deg,
      show (296 : ℕ) = (Finset.Icc 1 8).card * 37 by decide,
      resultant_prod_left (Finset.Icc 1 8) Gj F 37 333 hGj_deg hF_deg]
  let u : ZMod M333 := D0.resultant F 36 333 * (Gj 3).resultant redPoly37Div 37 333 *
    ∏ j ∈ (Finset.Icc 1 8).erase 3, (Gj j).resultant F 37 333
  have hPu : ((P 333 : ℤ) : ZMod M333) = (37 : ZMod M333) ^ 37 * u := by
    have h3 : (Gj 3).resultant F 37 333 =
        (37 : ZMod M333) ^ 37 * (Gj 3).resultant redPoly37Div 37 333 := by
      dsimp only [Gj, F]; rw [resultant_X_pow_sub_intTruncLogPoly_333 (w ^ 3),
        redPoly_three_eq_37_mul, resultant_C_mul_right]
    rw [hPmap, hfac, show Finset.Icc 1 8 = insert 3 ((Finset.Icc 1 8).erase 3) from
      (Finset.insert_erase (by decide : (3 : ℕ) ∈ Finset.Icc 1 8)).symm,
      Finset.prod_insert (Finset.notMem_erase 3 _), h3]; dsimp only [u]; ring
  have hD0_coeff : (D0.map phi).coeff 36 = 1 := by
    rw [coeff_map, coeff_map, coeff_truncLogDerivPoly]; simp
  have hGj_coeff : ∀ j, ((Gj j).map phi).coeff 37 = 1 := fun j ↦ by
    dsimp only [Gj]; rw [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_C, coeff_sub,
      coeff_X_pow, coeff_C]; simp
  have hu0 : phi (D0.resultant F 36 333) ≠ 0 := by
    dsimp only [F]; rw [resultant_D0_intTruncLogPoly_333,
      resultant_map_C_of_coeff_one phi hD0_coeff (by simpa using redPoly_map_phi 0)]
    exact pow_ne_zero 36 (cVal_nonzero (by decide) (by decide))
  have hu3 : phi ((Gj 3).resultant redPoly37Div 37 333) ≠ 0 := by
    rw [resultant_map_C_of_coeff_one phi (hGj_coeff 3) redPoly37Div_map_phi,
      one_pow]; exact one_ne_zero
  have hu_rest : ∀ j ∈ (Finset.Icc 1 8).erase 3, phi ((Gj j).resultant F 37 333) ≠ 0 := by
    intro j hj; obtain ⟨hne, hj_mem⟩ := Finset.mem_erase.mp hj; dsimp only [Gj, F]
    rw [resultant_X_pow_sub_intTruncLogPoly_333 (w ^ j),
      resultant_map_C_of_coeff_one phi (hGj_coeff j) (redPoly_map_phi j)]
    exact pow_ne_zero 37 (cVal_nonzero (Finset.mem_Icc.mp hj_mem).2 hne)
  have hndvd_u : ¬ 37 ∣ u.val := fun hd ↦ by
    have hphi_u : phi u ≠ 0 := by
      dsimp only [u]; rw [map_mul, map_mul, map_prod]
      exact mul_ne_zero (mul_ne_zero hu0 hu3) (Finset.prod_ne_zero_iff.mpr hu_rest)
    exact hphi_u (by rw [← ZMod.natCast_zmod_val u, map_natCast,
      ZMod.natCast_eq_zero_iff]; exact hd)
  let n : ℕ := (P 333).natAbs
  have hmod : (n : ZMod M333) = ((37 ^ 37 * u.val : ℕ) : ZMod M333) := by
    rw [← Int.natAbs_of_nonneg (P_pos (by decide)).le, Int.cast_natCast] at hPu
    rw [hPu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hmodeq : n % M333 = (37 ^ 37 * u.val) % M333 :=
    (ZMod.natCast_eq_natCast_iff' n (37 ^ 37 * u.val) M333).mp hmod
  have hdvd37 : 37 ^ 37 ∣ n := Nat.dvd_of_mod_eq_zero <| by
    have hd : 37 ^ 37 ∣ M333 := by rw [M333_eq]; exact pow_dvd_pow 37 (by decide)
    rw [← Nat.mod_mod_of_dvd n hd, hmodeq, Nat.mod_mod_of_dvd _ hd, Nat.mul_mod_right]
  have hndvd38 : ¬ 37 ^ 38 ∣ n := fun _ ↦ hndvd_u <| by
    have h0 : (37 ^ 37 * u.val) % M333 = 0 := by
      rw [← hmodeq, Nat.mod_eq_zero_of_dvd (by rwa [M333_eq])]
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 37 ^ 37) <| by
      rw [← pow_succ, ← M333_eq]; exact Nat.dvd_of_mod_eq_zero h0
  rw [padicValInt]
  exact (Nat.finiteMultiplicity_iff.mpr ⟨by decide,
    Int.natAbs_pos.mpr (P_ne_zero (by decide))⟩).multiplicity_eq_iff.mpr
    ⟨hdvd37, hndvd38⟩

/-- `37`-adic valuation of `(truncLogPoly 333).discr` is `-294`. -/
theorem padicValRat_37_discr_333 :
    padicValRat 37 (truncLogPoly 333).discr = -294 := by
  have : Fact (Nat.Prime 37) := ⟨prime_37⟩
  have h37_333 : padicValNat 37 333 = 1 := by
    rw [show (333 : ℕ) = 37 * 9 by decide, Nat.padicValNat_def,
      Nat.multiplicity_mul (by decide) (by decide), Nat.multiplicity_self prime_37.one_lt,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  rw [padicValRat_discr_truncLogPoly prime_37 (by decide : 1 ≤ 333),
    padicValNat_lcmUpto prime_37, padicValInt_37_P_333, h37_333,
    show Nat.log 37 333 = 1 from (Nat.log_eq_iff (by decide)).mpr ⟨by decide, by decide⟩]
  norm_num

end Papers.arxiv_2401_14138
