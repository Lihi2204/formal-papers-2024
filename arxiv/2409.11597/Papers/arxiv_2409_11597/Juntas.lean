module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11597.Defs

import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Hardcore Theorem for Juntas (Section 4)

Formalization of Section 4 (`Juntas.tex`) and `fact:bin-max-p` (`Preliminaries.tex`) of
`arXiv:2409.11597`:
* Binomial maximum probability (`fact_bin_max_p`) and reverse central binomial lower bound
  (`centralBinom_div_four_pow_ge`).
* Constant hardness of `Maj_k` for `(k / 2)`-juntas (`claim_maj_mildly_hard`), proved uniformly
  for all `k : ℕ` (exact `3 / 4` bound for odd `k`, and `3 / 4 + 1 / (2 √(k / 2 + 1))` for even
  `k`).
* Correlation of `Maj_k` with a random dictator on density-`c` distributions (`claim_maj_easy`),
  together with a compiling counterexample (`claim_maj_easy_counterexample`) showing that the
  literal even-`k` statement fails without the non-degeneracy hypothesis
  `Odd k ∨ 2 ≤ c * √(k + 1)`.
* Combined junta size-loss theorem (`claim_junta_size_loss`).

## Main results

* `fact_bin_max_p`, `choose_div_two_pow_le_inv_sqrt`, `centralBinom_div_four_pow_ge`
* `claim_maj_mildly_hard`
* `claim_maj_easy_counterexample`, `claim_maj_easy`
* `claim_junta_size_loss`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Binomial maximum probability (`fact:bin-max-p`) and central binomial lower bound -/

/-- Upper bound on the central binomial probability: `C(2m, m) / 4^m ≤ 1 / √(2m + 1)`. -/
theorem centralBinom_div_four_pow_le (m : ℕ) :
    ((2 * m).choose m : ℝ) / (4 : ℝ) ^ m ≤ 1 / Real.sqrt (2 * m + 1) := by
  have hnat : (m.centralBinom : ℝ) ^ 2 * (2 * m + 1) ≤ (16 : ℝ) ^ m := by
    exact_mod_cast Nat.centralBinom_sq_mul_le m
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (2 * m + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ (by positivity) hsqrt_pos, one_mul]
  have hsq : (((2 * m).choose m : ℝ) * Real.sqrt (2 * m + 1)) ^ 2 ≤ ((4 : ℝ) ^ m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm m 2, pow_mul]
    norm_num
    simpa [Nat.centralBinom] using hnat
  nlinarith [sq_nonneg (((2 * m).choose m : ℝ) * Real.sqrt (2 * m + 1) - (4 : ℝ) ^ m),
    mul_nonneg (Nat.cast_nonneg ((2 * m).choose m)) hsqrt_pos.le,
    show (0 : ℝ) ≤ (4 : ℝ) ^ m by positivity]

/-- Upper bound on every binomial probability: `C(k, r) / 2^k ≤ 1 / √(k + 1)`. -/
theorem choose_div_two_pow_le_inv_sqrt (k r : ℕ) :
    (k.choose r : ℝ) / (2 : ℝ) ^ k ≤ 1 / Real.sqrt (k + 1) := by
  have hmid : (k.choose r : ℝ) ≤ (k.choose (k / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle r k
  refine (div_le_div_of_nonneg_right hmid (by positivity)).trans ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : (m + m) / 2 = m := by omega
    rw [hhalf, show m + m = 2 * m by ring]
    have hpow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
      rw [pow_mul]; norm_num
    rw [hpow]
    simpa [Nat.cast_mul] using centralBinom_div_four_pow_le m
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have h := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      simpa [show 2 * m + 1 - m = m + 1 by omega] using h
    have hpas : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, hsymm, ← two_mul]
    have heq : ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
        ((2 * (m + 1)).choose (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1) := by
      rw [hpas, pow_succ (2 : ℝ) (2 * m), show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by
        rw [pow_mul]; norm_num, pow_succ (4 : ℝ) m]
      push_cast
      ring
    rw [heq]
    refine (centralBinom_div_four_pow_le (m + 1)).trans ?_
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) ?_
    apply Real.sqrt_le_sqrt
    push_cast
    linarith

/-- **Fact 2.3 (`fact:bin-max-p`)**: the sum of `k` independent uniform `±1` random variables
takes any single value `v` with probability at most `1 / √(k + 1)`. -/
theorem fact_bin_max_p (k : ℕ) (v : ℝ) :
    (𝔼 x : BitString k, if (∑ i : Fin k, signVal (x i)) = v then (1 : ℝ) else 0) ≤
      1 / Real.sqrt (k + 1) := by
  by_cases hex : ∃ x : BitString k, (∑ i : Fin k, signVal (x i)) = v
  · obtain ⟨x₀, hx₀⟩ := hex
    set m := weight x₀
    have hiff : ∀ x : BitString k, (∑ i : Fin k, signVal (x i)) = v ↔ weight x = m := by
      intro x
      rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin]
      rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin] at hx₀
      constructor
      · intro hx
        have hEq : (2 : ℝ) * (weight x : ℝ) = 2 * (m : ℝ) := by linarith
        have hEq' : (weight x : ℝ) = (m : ℝ) := by linarith
        exact_mod_cast hEq'
      · intro hx
        rw [hx]
        exact hx₀
    have hcongr :
        (𝔼 x : BitString k, if (∑ i : Fin k, signVal (x i)) = v then (1 : ℝ) else 0) =
          𝔼 x : BitString k, if #{i ∈ (Finset.univ : Finset (Fin k)) | x i = true} = m then
            (1 : ℝ) else 0 := by
      refine Finset.expect_congr rfl fun x _ => ?_
      simp [hiff x, weight]
    rw [hcongr, expect_ite_card_filter_eq, Finset.card_univ, Fintype.card_fin]
    exact choose_div_two_pow_le_inv_sqrt k m
  · push Not at hex
    have hzero :
        (𝔼 x : BitString k, if (∑ i : Fin k, signVal (x i)) = v then (1 : ℝ) else 0) = 0 := by
      refine Finset.expect_eq_zero fun x _ => ?_
      simp [hex x]
    rw [hzero]
    positivity

/-- Reverse central binomial bound (Nat form): `16 ^ r ≤ C(2r, r) ^ 2 * (4r + 1)`. -/
theorem sixteen_pow_le_centralBinom_sq_mul (r : ℕ) :
    16 ^ r ≤ r.centralBinom ^ 2 * (4 * r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.succ_mul_centralBinom_succ r
    refine Nat.le_of_mul_le_mul_left (c := (r + 1) ^ 2) ?_ (by positivity)
    calc (r + 1) ^ 2 * 16 ^ (r + 1)
        = (16 * (r + 1) ^ 2) * 16 ^ r := by ring
      _ ≤ (16 * (r + 1) ^ 2) * (r.centralBinom ^ 2 * (4 * r + 1)) :=
          Nat.mul_le_mul_left _ ih
      _ = 4 * r.centralBinom ^ 2 * (4 * (r + 1) ^ 2 * (4 * r + 1)) := by ring
      _ ≤ 4 * r.centralBinom ^ 2 * ((2 * r + 1) ^ 2 * (4 * r + 5)) :=
          Nat.mul_le_mul_left _ (by nlinarith)
      _ = (4 * (2 * r + 1) * r.centralBinom ^ 2 * (2 * r + 1)) * (4 * r + 5) := by ring
      _ = (2 * (2 * r + 1) * r.centralBinom) ^ 2 * (4 * r + 5) := by ring
      _ = ((r + 1) * (r + 1).centralBinom) ^ 2 * (4 * (r + 1) + 1) := by rw [← h]; ring
      _ = (r + 1) ^ 2 * ((r + 1).centralBinom ^ 2 * (4 * (r + 1) + 1)) := by ring

/-- Reverse central binomial bound: `1 / √(4r + 1) ≤ C(2r, r) / 4^r`. -/
theorem centralBinom_div_four_pow_ge (r : ℕ) :
    1 / Real.sqrt (4 * r + 1) ≤ ((2 * r).choose r : ℝ) / (4 : ℝ) ^ r := by
  have hnat : (16 : ℝ) ^ r ≤ (r.centralBinom : ℝ) ^ 2 * (4 * r + 1) := by
    exact_mod_cast sixteen_pow_le_centralBinom_sq_mul r
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (4 * r + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ hsqrt_pos (by positivity), one_mul]
  have hsq : ((4 : ℝ) ^ r) ^ 2 ≤ (((2 * r).choose r : ℝ) * Real.sqrt (4 * r + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm r 2, pow_mul]
    norm_num
    simpa [Nat.centralBinom] using hnat
  nlinarith [sq_nonneg (((2 * r).choose r : ℝ) * Real.sqrt (4 * r + 1) - (4 : ℝ) ^ r),
    mul_nonneg (Nat.cast_nonneg ((2 * r).choose r)) hsqrt_pos.le]

/-! ### Constant hardness of `Maj_k` for `(k / 2)`-juntas (`claim:maj-mildy-hard`) -/

private theorem card_sdiff_of_subset {k : ℕ} {S : Finset (Fin k)} :
    #(Finset.univ \ S) = k - #S := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

private theorem exists_finset_supset_card {k : ℕ} (J : Finset (Fin k)) {m : ℕ}
    (hJm : #J ≤ m) (hmk : m ≤ k) :
    ∃ S : Finset (Fin k), J ⊆ S ∧ #S = m := by
  have hcompl : m - #J ≤ #(Finset.univ \ J) := by
    rw [card_sdiff_of_subset]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨J ∪ T, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint J T :=
    Finset.disjoint_left.mpr fun x hxJ hxT => (Finset.mem_sdiff.mp (hTsub hxT)).2 hxJ
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

/-- Auxiliary: for a fixed subset `S` of `Fin k` and any `S`-junta `h`, the uniform disagreement
probability between `majFun k` and `h` is at least `(1 / 2) * Pr[|Z| > |Y|]` where
`Y = ∑_{i ∈ S} signVal (x i)` and `Z = ∑_{i ∉ S} signVal (x i)`. -/
private theorem half_prob_gt_le_unifDist_of_dependsOn {k : ℕ} (S : Finset (Fin k))
    (h : BitString k → Bool) (hh : DependsOn h (S : Set (Fin k))) :
    (1 / 2 : ℝ) *
        (𝔼 x : BitString k,
          if |∑ i ∈ S, signVal (x i)| < |∑ i ∈ Finset.univ \ S, signVal (x i)| then
            (1 : ℝ) else 0) ≤
      unifDist (majFun k) h := by
  -- Flipping all coordinates outside `S` is a bijection on `BitString k` that preserves `h` and
  -- negates `Z = ∑_{i ∉ S} signVal (x i)`.
  let flip (x : BitString k) : BitString k := fun i => if i ∈ S then x i else !x i
  have hflip_invol : Function.Involutive flip := by
    intro x; funext i; dsimp [flip]; split_ifs <;> simp
  let eFlip : BitString k ≃ BitString k := hflip_invol.toPerm
  have hh_flip (x : BitString k) : h (eFlip x) = h x :=
    hh (fun i hi => by simp [eFlip, flip, Finset.mem_coe.mp hi])
  have hY_flip (x : BitString k) :
      (∑ i ∈ S, signVal (eFlip x i)) = ∑ i ∈ S, signVal (x i) :=
    Finset.sum_congr rfl fun i hi => by simp [eFlip, flip, hi]
  have hZ_flip (x : BitString k) :
      (∑ i ∈ Finset.univ \ S, signVal (eFlip x i)) =
        -(∑ i ∈ Finset.univ \ S, signVal (x i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp [eFlip, flip, hiS, signVal_not]
  have hpair (x : BitString k) :
      (if |∑ i ∈ S, signVal (x i)| < |∑ i ∈ Finset.univ \ S, signVal (x i)| then (1 : ℝ) else 0) ≤
        (if majFun k x ≠ h x then 1 else 0) + (if majFun k (eFlip x) ≠
          h (eFlip x) then 1 else 0) := by
    set Y := ∑ i ∈ S, signVal (x i)
    set Z := ∑ i ∈ Finset.univ \ S, signVal (x i)
    have hsum_x : (∑ i : Fin k, signVal (x i)) = Y + Z := by
      rw [← Finset.sum_union Finset.sdiff_disjoint.symm]
      congr 1
      ext i
      simp
    have hsum_fx : (∑ i : Fin k, signVal (eFlip x i)) = Y - Z := by
      have hu : (Finset.univ : Finset (Fin k)) = S ∪ (Finset.univ \ S) := by
        ext i; simp
      rw [hu, Finset.sum_union Finset.sdiff_disjoint.symm, hY_flip, hZ_flip, sub_eq_add_neg]
    by_cases hlt : |Y| < |Z|
    · simp only [hlt, ↓reduceIte]
      -- When `|Y| < |Z|`, `signVal (majFun k x) = signReal Z` and
      -- `signVal (majFun k (eFlip x)) = -signReal Z`.
      have hsign1 : signVal (majFun k x) = signReal Z := by
        rw [← signReal_sum_signVal_eq_majFun, hsum_x]
        rcases lt_or_gt_of_ne (show Z ≠
          0 by intro h0; rw [h0, abs_zero] at hlt; linarith [abs_nonneg Y]) with hZ | hZ
        · have hYZ : Y + Z < 0 := by linarith [le_abs_self Y, abs_of_neg hZ]
          simp [signReal_eq_ite, not_le.mpr hZ, not_le.mpr hYZ]
        · have hYZ : 0 ≤ Y + Z := by linarith [neg_abs_le Y, abs_of_pos hZ]
          simp [signReal_eq_ite, hZ.le, hYZ]
      have hsign2 : signVal (majFun k (eFlip x)) = signReal (-Z) := by
        rw [← signReal_sum_signVal_eq_majFun, hsum_fx]
        rcases lt_or_gt_of_ne (show Z ≠
          0 by intro h0; rw [h0, abs_zero] at hlt; linarith [abs_nonneg Y]) with hZ | hZ
        · have hYZ : 0 ≤ Y - Z := by linarith [neg_abs_le Y, abs_of_neg hZ]
          simp [signReal_eq_ite, hYZ, show 0 ≤ -Z by linarith]
        · have hYZ : Y - Z < 0 := by linarith [le_abs_self Y, abs_of_pos hZ]
          simp [signReal_eq_ite, not_le.mpr hYZ, show ¬0 ≤ -Z by linarith]
      have hopp : signReal (-Z) = -signReal Z := by
        have hZne : Z ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt; linarith [abs_nonneg Y]
        simp only [signReal_eq_ite]
        rcases lt_or_gt_of_ne hZne with hZ | hZ
        · simp [not_le.mpr hZ, show 0 ≤ -Z by linarith]
        · simp [hZ.le, show ¬0 ≤ -Z by linarith]
      have hne_or : majFun k x ≠ h x ∨ majFun k (eFlip x) ≠ h (eFlip x) := by
        by_contra hall
        push Not at hall
        rw [hh_flip] at hall
        have heq1 : signVal (majFun k x) = signVal (h x) := congrArg signVal hall.1
        have heq2 : signVal (majFun k (eFlip x)) = signVal (h x) := congrArg signVal hall.2
        rw [hsign1] at heq1
        rw [hsign2, hopp] at heq2
        have hz0 : signReal Z = 0 := by linarith
        have habs := abs_signReal Z
        rw [hz0, abs_zero] at habs
        norm_num at habs
      rcases hne_or with h1 | h2
      · simp only [h1, ↓reduceIte, ne_eq, not_false_eq_true]
        have : (0 : ℝ) ≤ if majFun k (eFlip x) ≠ h (eFlip x) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith
      · simp only [h2, ↓reduceIte, ne_eq, not_false_eq_true]
        have : (0 : ℝ) ≤ if majFun k x ≠ h x then 1 else 0 := by split_ifs <;> norm_num
        linarith
    · simp only [hlt, ↓reduceIte]
      have h1 : (0 : ℝ) ≤ if majFun k x ≠ h x then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if majFun k (eFlip x) ≠ h (eFlip x) then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
  have hexp_flip :
      (𝔼 x : BitString k, if majFun k (eFlip x) ≠ h (eFlip x) then (1 : ℝ) else 0) =
        𝔼 x : BitString k, if majFun k x ≠ h x then (1 : ℝ) else 0 :=
    Fintype.expect_equiv eFlip _ _ fun _ => rfl
  have hdist :
      (𝔼 x : BitString k, if majFun k x ≠ h x then (1 : ℝ) else 0) = unifDist (majFun k) h := by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, unifDist_eq_hammingDist, hammingDist, Fintype.card_fin]
  have havg := Finset.expect_le_expect (s := Finset.univ) fun x _ => hpair x
  rw [Finset.expect_add_distrib, hexp_flip, hdist] at havg
  linarith

/-- Core version of Claim 4.1 (`claim:maj-mildy-hard`): gives exact `3 / 4` when `k` is odd and
`3 / 4 + 1 / (2 * √(k / 2 + 1))` when `k` is even. -/
private theorem claim_maj_mildly_hard_core (k : ℕ) (h : BitString k →
    Bool) (hh : IsJunta (k / 2) h) :
    unifAgree (majFun k) h ≤
      if Odd k then 3 / 4 else 3 / 4 + 1 / (2 * Real.sqrt ((k / 2 : ℕ) + 1)) := by
  obtain ⟨J, hJ, hdepJ⟩ := hh
  set m := k / 2
  obtain ⟨S, hJS, hScard⟩ := exists_finset_supset_card J hJ (Nat.div_le_self k 2)
  have hdepS : DependsOn h (S : Set (Fin k)) :=
    fun x y hxy => hdepJ (fun i hi => hxy i (Finset.mem_coe.mpr (hJS (Finset.mem_coe.mp hi))))
  have hhalf := half_prob_gt_le_unifDist_of_dependsOn S h hdepS
  have hScard_compl : #(Finset.univ \ S) = k - m := by
    rw [card_sdiff_of_subset, hScard]
  let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let eSc : Fin (k - m) ≃ (Finset.univ \ S : Finset (Fin k)) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard_compl])).symm
  let eSplit : BitString k ≃ BitString m × BitString (k - m) :=
    { toFun := fun x => (fun i => x (eS i).1, fun j => x (eSc j).1)
      invFun := fun p i =>
        if hi : i ∈ S then p.1 (eS.symm ⟨i, hi⟩)
        else p.2 (eSc.symm ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      left_inv := by
        intro x; funext i; by_cases hi : i ∈ S <;> simp [hi]
      right_inv := by
        rintro ⟨a, b⟩
        ext i
        · simp [(eS i).2]
        · have hi : (eSc i).1 ∉ S := (Finset.mem_sdiff.mp (eSc i).2).2
          simp [hi] }
  have hY_eq (x : BitString k) :
      (∑ i ∈ S, signVal (x i)) = ∑ i : Fin m, signVal ((eSplit x).1 i) := by
    rw [← Finset.sum_coe_sort S (fun i => signVal (x i))]
    exact (Fintype.sum_equiv eS _ _ fun _ => rfl).symm
  have hZ_eq (x : BitString k) :
      (∑ i ∈ Finset.univ \ S, signVal (x i)) = ∑ j : Fin (k - m), signVal ((eSplit x).2 j) := by
    rw [← Finset.sum_coe_sort (Finset.univ \ S) (fun i => signVal (x i))]
    exact (Fintype.sum_equiv eSc _ _ fun _ => rfl).symm
  have hprob_eq :
      (𝔼 x : BitString k,
        if |∑ i ∈ S, signVal (x i)| < |∑ i ∈ Finset.univ \ S, signVal (x i)| then
          (1 : ℝ) else 0) =
      𝔼 p : BitString m × BitString (k - m),
        if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin (k - m), signVal (p.2 j)| then
          (1 : ℝ) else 0 := by
    refine Fintype.expect_equiv eSplit _ _ fun x => ?_
    rw [hY_eq, hZ_eq]
  have hprob_lb :
      (if Odd k then (1 / 2 : ℝ) else (1 / 2 : ℝ) * (1 - 2 / Real.sqrt (m + 1))) ≤
        𝔼 p : BitString m × BitString (k - m),
          if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin (k - m), signVal (p.2 j)| then
            (1 : ℝ) else 0 := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hnotodd : ¬ Odd (r + r) := by
        rw [Nat.not_odd_iff_even]; exact ⟨r, rfl⟩
      simp only [hnotodd, ↓reduceIte]
      have hm : m = r := by dsimp [m]; omega
      have hkm : r + r - m = r := by omega
      let eP : BitString m × BitString (r + r - m) ≃ BitString m × BitString m :=
        Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _))
      have heq :
          (𝔼 p : BitString m × BitString (r + r - m),
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin (r + r - m), signVal (p.2 j)| then
              (1 : ℝ) else 0) =
          𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin m, signVal (p.2 j)| then
              (1 : ℝ) else 0 := by
        refine Fintype.expect_equiv eP _ _ fun p => ?_
        have hsum : (∑ j : Fin (r + r - m), signVal (p.2 j)) =
            ∑ j : Fin m, signVal ((eP p).2 j) :=
          Fintype.sum_equiv (finCongr (by omega : r + r - m = m)) _ _ fun j => by
            simp [eP]
        simp [eP, hsum]
      rw [heq]
      -- Swap symmetry gives `Pr[|Y| < |Z|] = Pr[|Z| < |Y|]`, so `2 * Pr[|Y| < |Z|] + Pr[|Y| = |Z|]
      -- = 1`.
      have hsym :
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin m,
              signVal (p.2 j)| then (1 : ℝ) else 0) =
          𝔼 p : BitString m × BitString m,
            if |∑ j : Fin m, signVal (p.2 j)| < |∑ i : Fin m,
              signVal (p.1 i)| then (1 : ℝ) else 0 :=
        Fintype.expect_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
      have hpart :
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin m,
              signVal (p.2 j)| then (1 : ℝ) else 0) +
          (𝔼 p : BitString m × BitString m,
            if |∑ j : Fin m, signVal (p.2 j)| < |∑ i : Fin m,
              signVal (p.1 i)| then (1 : ℝ) else 0) +
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| =
              |∑ j : Fin m, signVal (p.2 j)| then (1 : ℝ) else 0) = 1 := by
        rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib,
          ← Finset.expect_const (⟨(fun _ => false, fun _ => false), Finset.mem_univ _⟩ :
            (Finset.univ : Finset (BitString m × BitString m)).Nonempty) (1 : ℝ)]
        refine Finset.expect_congr rfl fun p _ => ?_
        rcases lt_trichotomy |∑ i : Fin m, signVal (p.1 i)| |∑ j : Fin m,
          signVal (p.2 j)| with h1 | h2 | h3
        · simp [h1, h1.ne, not_lt.mpr h1.le]
        · simp [h2]
        · simp [h3, h3.ne', not_lt.mpr h3.le]
      -- Bound `Pr[|Y| = |Z|] ≤ 2 / √(m + 1)` via `fact_bin_max_p`.
      have htie :
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| =
              |∑ j : Fin m, signVal (p.2 j)| then (1 : ℝ) else 0) ≤
          2 / Real.sqrt (m + 1) := by
        rw [Fintype.expect_prod_type]
        refine (Finset.expect_le Finset.univ_nonempty fun a _ => ?_)
        set v := ∑ i : Fin m, signVal (a i)
        have hle :
            (𝔼 b : BitString m, if |v| = |∑ j : Fin m, signVal (b j)| then (1 : ℝ) else 0) ≤
              (𝔼 b : BitString m, if (∑ j : Fin m, signVal (b j)) = |v| then (1 : ℝ) else 0) +
              (𝔼 b : BitString m, if (∑ j : Fin m, signVal (b j)) = -|v| then (1 : ℝ) else 0) := by
          rw [← Finset.expect_add_distrib]
          refine Finset.expect_le_expect fun b _ => ?_
          by_cases hEq : |v| = |∑ j : Fin m, signVal (b j)|
          · simp only [hEq, ↓reduceIte]
            rcases eq_or_eq_neg_of_abs_eq hEq.symm with hpos | hneg
            · simp [hpos]
              split_ifs <;> norm_num
            · simp [hneg]
              split_ifs <;> norm_num
          · simp only [hEq, ↓reduceIte]
            have h1 : (0 : ℝ) ≤ if (∑ j : Fin m, signVal (b j)) = |v| then 1 else 0 := by
              split_ifs <;> norm_num
            have h2 : (0 : ℝ) ≤ if (∑ j : Fin m, signVal (b j)) = -|v| then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
        have h1 := fact_bin_max_p m |v|
        have h2 := fact_bin_max_p m (-|v|)
        have htwo : 1 / Real.sqrt (m + 1) + 1 / Real.sqrt (m + 1) = 2 / Real.sqrt (m + 1) := by ring
        change (𝔼 b : BitString m, if |v| = |∑ j : Fin m, signVal (b j)| then (1 : ℝ) else 0) ≤ _
        linarith
      linarith
    · -- Odd case `k = 2 * r + 1`, `m = r`, `k - m = m + 1`: `Pr[|Y| < |Z|] ≥ 1 / 2`!
      have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
      simp only [hodd, ↓reduceIte]
      have hm : m = r := by dsimp [m]; omega
      have hkm : 2 * r + 1 - m = m + 1 := by omega
      let eP : BitString m × BitString (2 * r + 1 - m) ≃ (BitString m × BitString m) × Bool :=
        (Equiv.prodCongr (Equiv.refl _)
          (((Equiv.arrowCongr (finCongr hkm) (Equiv.refl _)).trans
            (Fin.consEquiv _).symm).trans (Equiv.prodComm _ _))).trans
          (Equiv.prodAssoc _ _ _).symm
      have heq :
          (𝔼 p : BitString m × BitString (2 * r + 1 - m),
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin (2 * r + 1 - m), signVal (p.2 j)| then
              (1 : ℝ) else 0) =
          𝔼 q : (BitString m × BitString m) × Bool,
            if |∑ i : Fin m, signVal (q.1.1 i)| <
                |signVal q.2 + ∑ j : Fin m, signVal (q.1.2 j)| then (1 : ℝ) else 0 := by
        refine Fintype.expect_equiv eP _ _ fun p => ?_
        have hsum : (∑ j : Fin (2 * r + 1 - m), signVal (p.2 j)) =
            signVal (eP p).2 + ∑ j : Fin m, signVal ((eP p).1.2 j) := by
          have h1 : (∑ j : Fin (2 * r + 1 - m), signVal (p.2 j)) =
              ∑ j : Fin (m + 1), signVal (p.2 ((finCongr hkm).symm j)) :=
            (Fintype.sum_equiv (finCongr hkm).symm _ _ fun _ => rfl).symm
          rw [h1, Fin.sum_univ_succ]
          rfl
        simp [eP, hsum]
      rw [heq, Fintype.expect_prod_type]
      -- For every `(a, b)`, averaging over `c : Bool` gives at least `1` if `|Y| < |Z'|`,
      -- at least `1/2` if `|Y| = |Z'|`, and `0` if `|Y| > |Z'|`.
      have havg_bool :
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin m,
              signVal (p.2 j)| then (1 : ℝ) else 0) +
          (1 / 2 : ℝ) * (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| =
              |∑ j : Fin m, signVal (p.2 j)| then (1 : ℝ) else 0) ≤
          𝔼 p : BitString m × BitString m, 𝔼 c : Bool,
            if |∑ i : Fin m, signVal (p.1 i)| <
                |signVal c + ∑ j : Fin m, signVal (p.2 j)| then (1 : ℝ) else 0 := by
        rw [Finset.mul_expect, ← Finset.expect_add_distrib]
        refine Finset.expect_le_expect fun p _ => ?_
        set Y := ∑ i : Fin m, signVal (p.1 i)
        set Z := ∑ j : Fin m, signVal (p.2 j)
        -- Both `Y` and `Z` have the same parity `m` (as integers).
        have hpar : ∃ d : ℤ, Y - Z = 2 * (d : ℝ) := by
          refine ⟨(weight p.2 : ℤ) - (weight p.1 : ℤ), ?_⟩
          dsimp only [Y, Z]
          rw [sum_signVal_eq_card_sub_two_mul_weight, sum_signVal_eq_card_sub_two_mul_weight]
          push_cast; ring
        have hgap : |Y| < |Z| → |Y| + 2 ≤ |Z| := by
          intro hlt
          obtain ⟨d, hd⟩ := hpar
          have habs_par : ∃ e : ℤ, |Z| - |Y| = 2 * (e : ℝ) := by
            rcases le_or_gt 0 Y with hY | hY <;> rcases le_or_gt 0 Z with hZ | hZ
            · exact ⟨-d, by rw [abs_of_nonneg hY, abs_of_nonneg hZ]; push_cast; linarith⟩
            · refine ⟨(weight p.1 : ℤ) + (weight p.2 : ℤ) - m, ?_⟩
              rw [abs_of_nonneg hY, abs_of_neg hZ]
              have hY' := sum_signVal_eq_card_sub_two_mul_weight p.1
              have hZ' := sum_signVal_eq_card_sub_two_mul_weight p.2
              simp only [Fintype.card_fin] at hY' hZ'
              push_cast; linarith
            · refine ⟨(m : ℤ) - (weight p.1 : ℤ) - (weight p.2 : ℤ), ?_⟩
              rw [abs_of_neg hY, abs_of_nonneg hZ]
              have hY' := sum_signVal_eq_card_sub_two_mul_weight p.1
              have hZ' := sum_signVal_eq_card_sub_two_mul_weight p.2
              simp only [Fintype.card_fin] at hY' hZ'
              push_cast; linarith
            · exact ⟨d, by rw [abs_of_neg hY, abs_of_neg hZ]; linarith⟩
          obtain ⟨e, he⟩ := habs_par
          have hepos : (0 : ℝ) < (e : ℝ) := by linarith
          have he1 : (1 : ℤ) ≤ e := by
            have : (0 : ℤ) < e := by exact_mod_cast hepos
            omega
          have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
          linarith
        rw [Fintype.expect_bool]
        simp only [signVal_false, signVal_true]
        rcases lt_trichotomy |Y| |Z| with hlt | heq' | hgt
        · have h2 := hgap hlt
          have hpos1 : |Y| < |1 + Z| := by
            have := abs_sub_abs_le_abs_sub Z (-1)
            have h' : |Z| - 1 ≤ |1 + Z| := by
              simpa [show Z - (-1) = 1 + Z by ring, abs_neg] using this
            linarith
          have hpos2 : |Y| < |-1 + Z| := by
            have := abs_sub_abs_le_abs_sub Z 1
            have h' : |Z| - 1 ≤ |-1 + Z| := by
              simpa [show Z - 1 = -1 + Z by ring] using this
            linarith
          simp [hlt, hlt.ne, hpos1, hpos2]
        · simp only [lt_irrefl, heq', ↓reduceIte, zero_add, mul_one]
          rcases le_or_gt 0 Z with hZ | hZ
          · have hpos1 : |Z| < |1 + Z| := by
              rw [abs_of_nonneg hZ, abs_of_nonneg (by linarith)]; linarith
            have hnn : (0 : ℝ) ≤ if |Z| < |-1 + Z| then 1 else 0 := by
              by_cases h : |Z| < |-1 + Z| <;> simp [h]
            rw [show (if |Z| < |1 + Z| then (1 : ℝ) else 0) = 1 by simp [hpos1]]
            linarith
          · have hpos2 : |Z| < |-1 + Z| := by
              rw [abs_of_neg hZ, abs_of_neg (by linarith)]; linarith
            have hnn : (0 : ℝ) ≤ if |Z| < |1 + Z| then 1 else 0 := by
              by_cases h : |Z| < |1 + Z| <;> simp [h]
            rw [show (if |Z| < |-1 + Z| then (1 : ℝ) else 0) = 1 by simp [hpos2]]
            linarith
        · simp only [not_lt.mpr hgt.le, hgt.ne', ↓reduceIte, zero_add, mul_zero]
          refine div_nonneg (add_nonneg ?_ ?_) (by norm_num)
          · by_cases h : |Y| < |1 + Z| <;> simp [h]
          · by_cases h : |Y| < |-1 + Z| <;> simp [h]
      have hsym :
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin m,
              signVal (p.2 j)| then (1 : ℝ) else 0) =
          𝔼 p : BitString m × BitString m,
            if |∑ j : Fin m, signVal (p.2 j)| < |∑ i : Fin m,
              signVal (p.1 i)| then (1 : ℝ) else 0 :=
        Fintype.expect_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
      have hpart :
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| < |∑ j : Fin m,
              signVal (p.2 j)| then (1 : ℝ) else 0) +
          (𝔼 p : BitString m × BitString m,
            if |∑ j : Fin m, signVal (p.2 j)| < |∑ i : Fin m,
              signVal (p.1 i)| then (1 : ℝ) else 0) +
          (𝔼 p : BitString m × BitString m,
            if |∑ i : Fin m, signVal (p.1 i)| =
              |∑ j : Fin m, signVal (p.2 j)| then (1 : ℝ) else 0) = 1 := by
        rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib,
          ← Finset.expect_const (⟨(fun _ => false, fun _ => false), Finset.mem_univ _⟩ :
            (Finset.univ : Finset (BitString m × BitString m)).Nonempty) (1 : ℝ)]
        refine Finset.expect_congr rfl fun p _ => ?_
        rcases lt_trichotomy |∑ i : Fin m, signVal (p.1 i)| |∑ j : Fin m,
          signVal (p.2 j)| with h1 | h2 | h3
        · simp [h1, h1.ne, not_lt.mpr h1.le]
        · simp [h2]
        · simp [h3, h3.ne', not_lt.mpr h3.le]
      linarith
  rw [hprob_eq] at hhalf
  simp only [unifAgree_eq_one_sub]
  split_ifs at hprob_lb ⊢
  · linarith
  · have hmul : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 - 2 / Real.sqrt ((m : ℝ) + 1))) =
        1 / 4 - 1 / (2 * Real.sqrt ((m : ℝ) + 1)) := by ring
    linarith

/-- **Claim 4.1 (`claim:maj-mildy-hard`, odd `k` exact bound)**: for every odd `k` and every
`(k / 2)`-junta `h`, `unifAgree (majFun k) h ≤ 3 / 4`. -/
theorem claim_maj_mildly_hard_odd {k : ℕ} (hk : Odd k) (h : BitString k → Bool)
    (hh : IsJunta (k / 2) h) :
    unifAgree (majFun k) h ≤ 3 / 4 := by
  have := claim_maj_mildly_hard_core k h hh
  simpa [hk] using this

/-- **Claim 4.1 (`claim:maj-mildy-hard`)**: for every `k : ℕ` and every `(k / 2)`-junta
`h : BitString k → Bool`, the uniform agreement probability with `Maj_k` is at most
`3 / 4 + 1 / (2 * √(k / 2 + 1))` (and in fact at most `3 / 4` whenever `k` is odd). -/
theorem claim_maj_mildly_hard (k : ℕ) (h : BitString k → Bool) (hh : IsJunta (k / 2) h) :
    unifAgree (majFun k) h ≤ 3 / 4 + 1 / (2 * Real.sqrt ((k / 2 : ℕ) + 1)) := by
  have := claim_maj_mildly_hard_core k h hh
  split_ifs at this
  · have hpos : (0 : ℝ) ≤ 1 / (2 * Real.sqrt ((k / 2 : ℕ) + 1)) := by positivity
    linarith
  · exact this

/-! ### Correlation of `Maj_k` with a random dictator (`claim:maj-easy`) and counterexample -/

/-- **Counterexample to the literal even-`k` statement of Claim 4.2 (`claim:maj-easy`)**:
for `k = 2` and `c = 1 / 2`, the uniform distribution `H` over `{(false, true), (true, false)}`
has density `1 / 2`, yet `Maj_2` has `0` expected correlation with a random dictator under `H`. -/
theorem claim_maj_easy_counterexample :
    ∃ (H : PMF (BitString 2)), HasDensity (1 / 2 : ℝ) H ∧
      (1 / 2 : ℝ) * (∑ i : Fin 2, advantage H (majFun 2) (fun x => x i)) = 0 := by
  let x₁ : BitString 2 := ![false, true]
  let x₂ : BitString 2 := ![true, false]
  let S : Finset (BitString 2) := {x₁, x₂}
  have hx12 : x₁ ≠ x₂ := by
    intro h
    have := congrFun h 0
    simp [x₁, x₂] at this
  have hS_ne : S.Nonempty := ⟨x₁, by simp [S]⟩
  have hS_card : S.card = 2 := Finset.card_pair hx12
  let H : PMF (BitString 2) := PMF.uniformOfFinset S hS_ne
  refine ⟨H, ?_, ?_⟩
  · refine ⟨by norm_num, fun x => ?_⟩
    rw [PMF.uniformOfFinset_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    split_ifs
    · rw [hS_card, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      norm_num
    · rw [ENNReal.toReal_zero]
      positivity
  · have hsum_x (x : BitString 2) (hx : x ∈ S) : ∑ i : Fin 2, signVal (x i) = 0 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [x₁, x₂, Fin.sum_univ_two, signVal]
    have havg :
        (∑ i : Fin 2, advantage H (majFun 2) (fun x => x i)) =
          pmfExpect H (fun x => |∑ i : Fin 2, signVal (x i)|) := by
      simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm _ (signVal (majFun 2 x)),
        signVal_majFun_mul_sum_signVal]
    rw [havg]
    simp only [pmfExpect_eq_sum]
    have hzero : (∑ x : BitString 2, (H x).toReal * |∑ i : Fin 2, signVal (x i)|) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ S
      · rw [hsum_x x hx, abs_zero, mul_zero]
      · simp [H, PMF.uniformOfFinset_apply, hx]
    rw [hzero, mul_zero]

/-- High-probability lower bound on `|∑_i x_i|` under a density-`c` distribution `H`:
for `k ≥ 1` and `Odd k ∨ 2 ≤ c * √(k + 1)`, `Pr_H[|∑ x_i| ≥ c * √(k + 1) / 4] ≥ 1 / 2`. -/
theorem prob_abs_sum_gt_ge_half {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (H : PMF (BitString k)) (hH : HasDensity c H)
    (hnd : Odd k ∨ 2 ≤ c * Real.sqrt (k + 1)) :
    1 / 2 ≤ pmfProb H (fun x => c * Real.sqrt (k + 1) / 4 ≤ |∑ i : Fin k, signVal (x i)|) := by
  have hc : 0 < c := hH.1
  have hsqrt : (0 : ℝ) < Real.sqrt (k + 1) := Real.sqrt_pos.mpr (by positivity)
  by_cases hsmall : c * Real.sqrt (k + 1) < 2
  · have hodd : Odd k := hnd.resolve_right (not_le.mpr hsmall)
    have hge1 : ∀ x : BitString k, (1 : ℝ) ≤ |∑ i : Fin k, signVal (x i)| := by
      intro x
      obtain ⟨r, rfl⟩ := hodd
      have hne : (∑ i : Fin (2 * r + 1), signVal (x i)) ≠ 0 := by
        rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin]
        intro h0
        have : (2 * r + 1 : ℕ) = 2 * weight x := by
          exact_mod_cast (show ((2 * r + 1 : ℕ) : ℝ) = (2 * weight x : ℕ) by
            push_cast at h0 ⊢; linarith)
        omega
      have hint : ∃ z : ℤ, ∑ i : Fin (2 * r + 1), signVal (x i) = (z : ℝ) := by
        refine ⟨(2 * r + 1 : ℤ) - 2 * (weight x : ℤ), ?_⟩
        rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin]
        push_cast; ring
      obtain ⟨z, hz⟩ := hint
      rw [hz] at hne ⊢
      have hz0 : z ≠ 0 := by exact_mod_cast hne
      have hz1R : (1 : ℝ) ≤ (|z| : ℝ) := by exact_mod_cast Int.one_le_abs hz0
      simpa [Int.cast_abs] using hz1R
    have hall : ∀ x : BitString k, c * Real.sqrt (k + 1) / 4 ≤ |∑ i : Fin k, signVal (x i)| :=
      fun x => by linarith [hge1 x]
    have h1 : pmfProb H (fun x => c * Real.sqrt (k + 1) / 4 ≤ |∑ i : Fin k, signVal (x i)|) =
      1 := by
      simp only [pmfProb_eq_sum]
      simp [hall, Cslib.Probability.PMF.sum_toReal]
    linarith
  · have hlarge : 2 ≤ c * Real.sqrt (k + 1) := not_lt.mp hsmall
    set L : ℕ := ⌊c * Real.sqrt (k + 1) / 4⌋₊
    have hprob_le :
        pmfProb H (fun x => |∑ i : Fin k, signVal (x i)| ≤ (L : ℝ)) ≤ 1 / 2 := by
      have hcard_w :
          ∀ x : BitString k, |∑ i : Fin k, signVal (x i)| ≤ (L : ℝ) →
            k ≤ 2 * weight x + L ∧ 2 * weight x ≤ k + L := by
        intro x hx
        rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin, abs_le] at hx
        constructor
        · exact_mod_cast (show (k : ℝ) ≤ ((2 * weight x + L : ℕ) : ℝ) by push_cast; linarith)
        · exact_mod_cast (show ((2 * weight x : ℕ) : ℝ) ≤ ((k + L : ℕ) : ℝ) by push_cast; linarith)
      let W : Finset ℕ := (Finset.range (k + 1)).filter (fun w => k ≤ 2 * w + L ∧ 2 * w ≤ k + L)
      have hW_card : W.card ≤ L + 1 := by
        have hsub : W ⊆ Finset.Icc ((k - L) / 2) ((k - L) / 2 + L) := by
          intro w hw
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
          rw [Finset.mem_Icc]
          omega
        calc W.card ≤ (Finset.Icc ((k - L) / 2) ((k - L) / 2 + L)).card := Finset.card_le_card hsub
          _ = L + 1 := by simp; omega
      have hle_sumW :
          pmfProb H (fun x => |∑ i : Fin k, signVal (x i)| ≤ (L : ℝ)) ≤
            ∑ w ∈ W, (1 / (c * 2 ^ k)) * (k.choose w : ℝ) := by
        simp only [pmfProb_eq_sum]
        have hfilt :
            (∑ x : BitString k, (H x).toReal *
              (if |∑ i : Fin k, signVal (x i)| ≤ (L : ℝ) then 1 else 0)) ≤
            ∑ x : BitString k, (1 / (c * 2 ^ k)) * (if weight x ∈ W then 1 else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs with hx hW
          · have hDx := hH.2 x
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
              Nat.cast_ofNat] at hDx
            simpa using hDx
          · exfalso
            have hwle : weight x ∈ Finset.range (k + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le (weight_le_length x))
            exact hW (Finset.mem_filter.mpr ⟨hwle, hcard_w x hx⟩)
          · rw [mul_zero, mul_one]; positivity
          · simp
        refine hfilt.trans_eq ?_
        have hgroup :
            (∑ x : BitString k, (1 / (c * (2 : ℝ) ^ k)) * (if weight x ∈ W then 1 else 0)) =
              (1 / (c * (2 : ℝ) ^ k)) * ∑ w ∈ W,
                ((Finset.univ.filter fun x : BitString k => weight x = w).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_boole]
          congr 1
          have hcard :
              (Finset.univ.filter fun x : BitString k => weight x ∈ W).card =
                ∑ w ∈ W, (Finset.univ.filter fun x : BitString k => weight x = w).card := by
            rw [Finset.card_eq_sum_card_fiberwise
              (f := fun x : BitString k => weight x)
              (s := Finset.univ.filter fun x : BitString k => weight x ∈ W)
              (t := W) (fun x hx => (Finset.mem_filter.mp hx).2)]
            refine Finset.sum_congr rfl fun w hw => ?_
            congr 1
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro hxw
            rw [hxw]
            exact hw
          rw [hcard, Nat.cast_sum]
        rw [hgroup, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        congr 1
        have hcw := card_filter_weight_eq (ι := Fin k) w
        rw [Fintype.card_fin] at hcw
        exact_mod_cast hcw
      refine hle_sumW.trans ?_
      have hterm (w : ℕ) :
          (1 / (c * (2 : ℝ) ^ k)) * (k.choose w : ℝ) ≤ 1 / (c * Real.sqrt (k + 1)) := by
        have := choose_div_two_pow_le_inv_sqrt k w
        have h1 : (1 / (c * (2 : ℝ) ^ k)) * (k.choose w : ℝ) =
            (1 / c) * ((k.choose w : ℝ) / (2 : ℝ) ^ k) := by ring
        have h2 : 1 / (c * Real.sqrt (k + 1)) = (1 / c) * (1 / Real.sqrt (k + 1)) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      calc ∑ w ∈ W, (1 / (c * (2 : ℝ) ^ k)) * (k.choose w : ℝ)
          ≤ ∑ _w ∈ W, (1 / (c * Real.sqrt (k + 1))) := Finset.sum_le_sum fun w _ => hterm w
        _ = (W.card : ℝ) / (c * Real.sqrt (k + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ ((L + 1 : ℕ) : ℝ) / (c * Real.sqrt (k + 1)) := by gcongr
        _ ≤ 1 / 2 := by
            have hLle : (L : ℝ) ≤ c * Real.sqrt (k + 1) / 4 := Nat.floor_le (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            push_cast
            by_cases h4 : 4 ≤ c * Real.sqrt (k + 1)
            · linarith
            · have hL0 : L = 0 := Nat.floor_eq_zero.mpr (by linarith)
              simp only [hL0, Nat.cast_zero, zero_add]
              linarith
    have hgt : 1 / 2 ≤ pmfProb H (fun x => (L : ℝ) < |∑ i : Fin k, signVal (x i)|) := by
      have htot :
          pmfProb H (fun x => |∑ i : Fin k, signVal (x i)| ≤ (L : ℝ)) +
            pmfProb H (fun x => (L : ℝ) < |∑ i : Fin k, signVal (x i)|) = 1 := by
        simp only [pmfProb_eq_sum]
        rw [← Finset.sum_add_distrib]
        have hpt (x : BitString k) :
            (H x).toReal * (if |∑ i : Fin k, signVal (x i)| ≤ (L : ℝ) then (1 : ℝ) else 0) +
              (H x).toReal * (if (L : ℝ) < |∑ i : Fin k, signVal (x i)| then 1 else 0) =
                (H x).toReal := by
          by_cases hx : |∑ i : Fin k, signVal (x i)| ≤ (L : ℝ)
          · simp [hx, not_lt.mpr hx]
          · simp [hx, not_le.mp hx]
        simp_rw [hpt, Cslib.Probability.PMF.sum_toReal]
      linarith
    refine hgt.trans ?_
    simp only [pmfProb_eq_sum]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hint : ∃ n : ℕ, |∑ i : Fin k, signVal (x i)| = (n : ℝ) := by
        refine ⟨Int.natAbs ((k : ℤ) - 2 * (weight x : ℤ)), ?_⟩
        rw [sum_signVal_eq_card_sub_two_mul_weight, Fintype.card_fin]
        have : ((k : ℝ) - 2 * (weight x : ℝ)) = (((k : ℤ) - 2 * (weight x : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [this, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      obtain ⟨n, hn⟩ := hint
      rw [hn] at h1 ⊢
      have hLn : L < n := by exact_mod_cast h1
      have hL1n : ((L + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show L + 1 ≤ n by omega)
      have hLgt : c * Real.sqrt (k + 1) / 4 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast at hL1n
      linarith
    · norm_num
    · exact le_rfl

/-- **Claim 4.2 (`claim:maj-easy`, repaired sharp version)**: for every `k ≥ 1`, `c > 0`, and
density-`c` distribution `H` over `BitString k` satisfying `Odd k ∨ 2 ≤ c * √(k + 1)`,
`𝔼_H[|∑_{i=1}^k x_i|] ≥ (c / 8) * √(k + 1)`. -/
theorem expect_abs_sum_ge_of_hasDensity {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (H : PMF (BitString k)) (hH : HasDensity c H)
    (hnd : Odd k ∨ 2 ≤ c * Real.sqrt (k + 1)) :
    c * Real.sqrt (k + 1) / 8 ≤ pmfExpect H (fun x => |∑ i : Fin k, signVal (x i)|) := by
  have hc : 0 < c := hH.1
  have hprob := prob_abs_sum_gt_ge_half hk H hH hnd
  have hmarkov :
      (c * Real.sqrt (k + 1) / 4) *
          pmfProb H (fun x => c * Real.sqrt (k + 1) / 4 ≤ |∑ i : Fin k, signVal (x i)|) ≤
        pmfExpect H (fun x => |∑ i : Fin k, signVal (x i)|) := by
    simp only [pmfProb_eq_sum, pmfExpect_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split_ifs with hx
    · rw [mul_one]; exact hx
    · rw [mul_zero]; exact abs_nonneg _
  have hpos : 0 ≤ c * Real.sqrt (k + 1) / 4 := by positivity
  have := mul_le_mul_of_nonneg_left hprob hpos
  linarith

/-- **Claim 4.2 (`claim:maj-easy`, repaired sharp version)**: on any density-`c` distribution `H`
over `BitString k` (`k ≥ 1`) satisfying `Odd k ∨ 2 ≤ c * √(k + 1)`, the expected advantage of a
random dictator with `Maj_k` is at least `c / (8 * √k)`. -/
theorem claim_maj_easy {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (H : PMF (BitString k))
    (hH : HasDensity c H) (hnd : Odd k ∨ 2 ≤ c * Real.sqrt (k + 1)) :
    c / (8 * Real.sqrt k) ≤ (1 / (k : ℝ)) * ∑ i : Fin k, advantage H (majFun k) (fun x => x i) := by
  have havg :
      (∑ i : Fin k, advantage H (majFun k) (fun x => x i)) =
        pmfExpect H (fun x => |∑ i : Fin k, signVal (x i)|) := by
    simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm _ (signVal (majFun k x)),
      signVal_majFun_mul_sum_signVal]
  rw [havg]
  have hkpos : (0 : ℝ) < k := by positivity
  have hlb := expect_abs_sum_ge_of_hasDensity hk H hH hnd
  have hsqrt_le : Real.sqrt k ≤ Real.sqrt (k + 1) := Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hkpos
  have hstep : c * Real.sqrt k / (8 * k) ≤ c * Real.sqrt (k + 1) / (8 * k) := by
    have hc : 0 < c := hH.1
    gcongr
  have heq : c * Real.sqrt k / (8 * k) = c / (8 * Real.sqrt k) := by
    have hsq : Real.sqrt k ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
    field_simp
    rw [hsq]
  have hdiv : c * Real.sqrt (k + 1) / (8 * k) ≤
      (1 / (k : ℝ)) * pmfExpect H (fun x => |∑ i : Fin k, signVal (x i)|) := by
    have : c * Real.sqrt (k + 1) / (8 * k) = (1 / (k : ℝ)) * (c * Real.sqrt (k + 1) / 8) := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlb (by positivity)
  linarith

/-- Corollary of `claim_maj_easy`: some dictator coordinate `i : Fin k` achieves advantage at
least `c / (8 * √k)` (hence agreement at least `1 / 2 + c / (16 * √k)`) on `H`. -/
theorem exists_dictator_advantage_ge_of_hasDensity {k : ℕ} (hk : 1 ≤ k) {c : ℝ}
    (H : PMF (BitString k)) (hH : HasDensity c H)
    (hnd : Odd k ∨ 2 ≤ c * Real.sqrt (k + 1)) :
    ∃ i : Fin k, c / (8 * Real.sqrt k) ≤ advantage H (majFun k) (fun x => x i) ∧
      1 / 2 + c / (16 * Real.sqrt k) ≤ agreement H (majFun k) (fun x => x i) := by
  have havg := claim_maj_easy hk H hH hnd
  have hex : ∃ i : Fin k, c / (8 * Real.sqrt k) ≤ advantage H (majFun k) (fun x => x i) := by
    by_contra hall
    push Not at hall
    have hkpos : (0 : ℝ) < k := by positivity
    have hsum :
        (∑ i : Fin k, advantage H (majFun k) (fun x => x i)) <
          ∑ _i : Fin k, (c / (8 * Real.sqrt k)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        fun i _ => hall i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hlt : (1 / (k : ℝ)) * (∑ i : Fin k, advantage H (majFun k) (fun x => x i)) <
        c / (8 * Real.sqrt k) := by
      calc (1 / (k : ℝ)) * (∑ i : Fin k, advantage H (majFun k) (fun x => x i))
          < (1 / (k : ℝ)) * ((k : ℝ) * (c / (8 * Real.sqrt k))) :=
            mul_lt_mul_of_pos_left hsum (by positivity)
        _ = c / (8 * Real.sqrt k) := by field_simp
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, ?_⟩
  rw [agreement_eq_half_mul_one_add_advantage]
  have hdiv : c / (8 * Real.sqrt k) / 2 = c / (16 * Real.sqrt k) := by ring
  linarith

/-- **Claim 3.2 (`claim:junta-size-loss-proof-overview`)**: for every `c > 0` and sufficiently
large `k` (explicitly `k ≥ 200` and `2 ≤ c * √(k + 1)`):
1. Every `(k / 2)`-junta agrees with `Maj_k` on at most `0.8` of `BitString k` (so
   `J(Maj_k, 0.2) ≥ k / 2`).
2. For every density-`c` distribution `H` over `BitString k`, there is a `1`-junta (a dictator)
   agreeing with `Maj_k` on at least `1 / 2 + c / (16 * √k)` of `H`. -/
theorem claim_junta_size_loss {k : ℕ} (hk : 200 ≤ k) {c : ℝ}
    (hc : 2 ≤ c * Real.sqrt (k + 1)) :
    (∀ h : BitString k → Bool, IsJunta (k / 2) h → unifAgree (majFun k) h ≤ 4 / 5) ∧
    (k / 2 ≤ juntaComplexity (majFun k) (1 / 5)) ∧
    (∀ H : PMF (BitString k), HasDensity c H →
      ∃ h : BitString k → Bool, IsJunta 1 h ∧
        1 / 2 + c / (16 * Real.sqrt k) ≤ agreement H (majFun k) h) := by
  have h1 : ∀ h : BitString k → Bool, IsJunta (k / 2) h → unifAgree (majFun k) h ≤ 4 / 5 := by
    intro h hh
    have hmh := claim_maj_mildly_hard k h hh
    have h100 : (100 : ℝ) ≤ (k / 2 : ℕ) + 1 := by
      have : 100 ≤ k / 2 + 1 := by omega
      exact_mod_cast this
    have hsqrt10 : (10 : ℝ) ≤ Real.sqrt ((k / 2 : ℕ) + 1) := by
      rw [show (10 : ℝ) = Real.sqrt 100 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h100
    have hfrac : 1 / (2 * Real.sqrt ((k / 2 : ℕ) + 1)) ≤ 1 / 20 := by
      refine one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h2 : k / 2 ≤ juntaComplexity (majFun k) (1 / 5) := by
    obtain ⟨J, h, hJ, hh, hdist⟩ :=
      PaperLib.BooleanFunction.exists_junta_of_juntaComplexity (majFun k) (by norm_num : (0 : ℝ) ≤
        1 / 5)
    by_contra hlt
    push Not at hlt
    have hJ' : #J ≤ k / 2 := (hJ.trans (Nat.le_of_lt hlt))
    have hle := h1 h ⟨J, hJ', hh⟩
    -- Even better: for `k ≥ 200`, `1 / (2 * √(k / 2 + 1)) < 1 / 20` strictly, wait:
    -- `k / 2 ≥ 100`, so `k / 2 + 1 ≥ 101 > 100`, hence `√(k / 2 + 1) > 10` strictly!
    have h101 : (100 : ℝ) < (k / 2 : ℕ) + 1 := by
      have : 100 < k / 2 + 1 := by omega
      exact_mod_cast this
    have hsqrt10 : (10 : ℝ) < Real.sqrt ((k / 2 : ℕ) + 1) := by
      rw [show (10 : ℝ) = Real.sqrt 100 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) h101
    have hfrac : 1 / (2 * Real.sqrt ((k / 2 : ℕ) + 1)) < 1 / 20 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    have hmh := claim_maj_mildly_hard k h ⟨J, hJ', hh⟩
    simp only [unifAgree_eq_one_sub, unifDist_eq_hammingDist] at hmh
    linarith
  refine ⟨h1, h2, fun H hH => ?_⟩
  obtain ⟨i, -, hagr⟩ := exists_dictator_advantage_ge_of_hasDensity (by omega) H hH (Or.inr hc)
  refine ⟨fun x => x i, ⟨{i}, by simp, fun x y hxy => hxy i (by simp)⟩, hagr⟩

end Papers.arxiv_2409_11597
