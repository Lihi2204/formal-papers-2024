module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Discrepancy
import Papers.arxiv_2412_06552.LinearZMod2
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majority Separation Between Discrepancy and Product-Distributional Complexity

Self-contained proof of Item 1 of `lemma:disc-vs-dprod` in Section 7 of `arXiv:2412.06552`:
the `n`-bit Majority function `majFun n` satisfies `disc(MAJ_n) ≤ log₂(4n + 2) = O(log n)` while
`D^×(MAJ_n) ≥ n / 4000 = Ω(n)` (with the uniform distribution as the hard distribution for
`n ≥ 144`, and a 1-free-bit product distribution for `1 ≤ n < 144`).

## Main definitions

* `majFun`: `n`-bit Majority function (`wt(x) ≥ (n + 1) / 2`).
* `hammingBias`: centered `±1` coordinate sum `S(x) = ∑ i, (-1)^{x_i}`.

## Main results

* `disc_majFun_le`: `disc (majFun n) ≤ log₂ (4n + 2)` for all `n ≥ 1`.
* `distComplexity_majFun_uniform_ge`: `D_{1/3}(MAJ_n, 𝒰_n) ≥ n / 4000` for all `n ≥ 144`.
* `prodDistComplexity_majFun_ge`: `D^×(MAJ_n) ≥ n / 4000` for all `n ≥ 1`.
* `disc_vs_dprod_item1`: Item 1 of `lemma:disc-vs-dprod`.
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

/-! ### Majority Function and Discrepancy Upper Bound -/

/-- The `n`-bit Majority Boolean function (`MAJ_n(x) = true` iff `wt(x) ≥ (n + 1) / 2`,
equivalently `2 * wt(x) ≥ n`). -/
@[expose] def majFun (n : ℕ) (x : Fin n → ZMod 2) : Bool :=
  decide ((n + 1) / 2 ≤ (Finset.univ.filter fun i : Fin n => x i = 1).card)

/-- Centered `±1` coordinate sum `S(x) = ∑ i, (-1)^{x_i}`. -/
@[expose] def hammingBias (n : ℕ) (x : Fin n → ZMod 2) : ℝ :=
  ∑ i : Fin n, zmod2Sign (x i)

theorem hammingBias_eq_sub_two_mul_weight (n : ℕ) (x : Fin n → ZMod 2) :
    hammingBias n x = (n : ℝ) - 2 * ((Finset.univ.filter fun i : Fin n => x i = 1).card : ℝ) := by
  have hpart :
      ∑ i : Fin n, zmod2Sign (x i) =
        ∑ i : Fin n, (1 - 2 * if x i = 1 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases zmod2_eq_zero_or_one (x i) with h | h
    · rw [h, zmod2Sign_zero]; norm_num
    · rw [h, zmod2Sign_one]; norm_num
  rw [hammingBias, hpart, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_boole]

theorem signBool_majFun_mul_linear (n : ℕ) (x : Fin n → ZMod 2) :
    1 ≤ signBool (majFun n x) * (2 * hammingBias n x - 1) := by
  set w : ℕ := (Finset.univ.filter fun i : Fin n => x i = 1).card
  have hS : hammingBias n x = (n : ℝ) - 2 * (w : ℝ) := hammingBias_eq_sub_two_mul_weight n x
  by_cases h : (n + 1) / 2 ≤ w
  · have hm : majFun n x = true := by simp [majFun, w, h]
    rw [hm, signBool_true, hS]
    have h2w : n ≤ 2 * w := by omega
    have h2w' : (n : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast h2w
    linarith
  · have hm : majFun n x = false := by simp [majFun, w, h]
    rw [hm, signBool_false, hS]
    have h2w : 2 * w + 1 ≤ n := by omega
    have h2w' : 2 * (w : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2w
    linarith

/-- Discrepancy upper bound for Majority: `disc(MAJ_n) ≤ log₂(4n + 2)` for all `n ≥ 1`. -/
theorem disc_majFun_le (n : ℕ) (hn : 1 ≤ n) :
    disc (majFun n) ≤ Real.logb 2 (4 * (n : ℝ) + 2) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [disc_le_iff]
  intro μ
  set F := associatedFunc (majFun n) μ
  have hF0 : fourierTransform F 0 = ∑ x : Fin n → ZMod 2, signBool (majFun n x) * (μ x).toReal := by
    rw [fourierTransform_associatedFunc]
    refine Finset.sum_congr (by ext; simp) fun x _ => ?_
    simp [dotProduct_zero, zmod2Sign_zero]
  have hFi : ∀ i : Fin n, fourierTransform F (Pi.single i 1) =
      ∑ x : Fin n → ZMod 2, signBool (majFun n x) * (μ x).toReal * zmod2Sign (x i) := fun i => by
    rw [fourierTransform_associatedFunc]
    refine Finset.sum_congr (by ext; simp) fun x _ => ?_
    simp [dotProduct_single]
  have h1 : (1 : ℝ) ≤ (2 * (n : ℝ) + 1) * fourierInfNorm F := by
    calc
      (1 : ℝ) = ∑ x : Fin n → ZMod 2, (μ x).toReal := (PMF.sum_toReal μ).symm
      _ ≤ ∑ x : Fin n → ZMod 2,
            (μ x).toReal * (signBool (majFun n x) * (2 * hammingBias n x - 1)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hnn : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
          nlinarith [signBool_majFun_mul_linear n x]
      _ = 2 * (∑ i : Fin n, fourierTransform F (Pi.single i 1)) - fourierTransform F 0 := by
          rw [hF0]
          simp_rw [hFi, hammingBias]
          rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hsum :
              2 * (∑ i : Fin n, signBool (majFun n x) * (μ x).toReal * zmod2Sign (x i)) =
                2 * (μ x).toReal * signBool (majFun n x) * ∑ i : Fin n, zmod2Sign (x i) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hsum]
          ring
      _ ≤ 2 * (∑ i : Fin n, |fourierTransform F (Pi.single i 1)|) + |fourierTransform F 0| := by
          have htri : ∑ i : Fin n, fourierTransform F (Pi.single i 1) ≤
              ∑ i : Fin n, |fourierTransform F (Pi.single i 1)| :=
            Finset.sum_le_sum fun i _ => le_abs_self _
          have hneg : -fourierTransform F 0 ≤ |fourierTransform F 0| := neg_le_abs _
          linarith
      _ ≤ 2 * (∑ _i : Fin n, fourierInfNorm F) + fourierInfNorm F := by
          gcongr with i
          · exact abs_fourierTransform_le_fourierInfNorm F (Pi.single i 1)
          · exact abs_fourierTransform_le_fourierInfNorm F 0
      _ = (2 * (n : ℝ) + 1) * fourierInfNorm F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hchar := disc_characterisation (majFun n) μ
  have hmb : (4 * (n : ℝ) + 2)⁻¹ ≤ maxBias (majFun n) μ := by
    have hF_le : fourierInfNorm F ≤ 2 * maxBias (majFun n) μ := by
      have h1' : fourierInfNorm F ≤ 2 * maxCodimOneBias (majFun n) μ := hchar.2.2
      have h2' : maxCodimOneBias (majFun n) μ ≤ maxBias (majFun n) μ := hchar.1
      linarith
    have hpos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  rw [discDist_eq]
  have hpos : (0 : ℝ) < 4 * (n : ℝ) + 2 := by positivity
  have hlog : Real.logb 2 (4 * (n : ℝ) + 2)⁻¹ ≤ Real.logb 2 (maxBias (majFun n) μ) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hmb
  rw [Real.logb_inv] at hlog
  linarith

/-! ### Central Binomial Bound and Uniform Anti-Concentration -/

private theorem central_choose_div_pow_sq_le (m : ℕ) :
    (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec_nat : (m + 1) * (2 * (m + 1)).choose (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      simpa [Nat.centralBinom_eq_two_mul_choose, mul_comm, mul_left_comm, mul_assoc] using
        Nat.succ_mul_centralBinom_succ m
    have hrec : (((2 * (m + 1)).choose (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1))) =
        ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      have hrec' : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by
        exact_mod_cast hrec_nat
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2m2 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
      have hpow : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
      rw [hpow]
      field_simp [hm1, h2m2]
      linarith
    rw [hrec, mul_pow]
    have hpos1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have hpos3 : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    calc
      ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 *
          (((2 * m).choose m : ℝ) / (2 : ℝ) ^ (2 * m)) ^ 2
        ≤ ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) ^ 2 * (1 / (2 * (m : ℝ) + 1)) := by
            gcongr
      _ = (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ^ 2 := by
            field_simp [hpos1.ne', hpos2.ne']
      _ ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) hpos3]
            push_cast
            nlinarith

private theorem choose_div_two_pow_le_inv_sqrt (n k : ℕ) (hn : 1 ≤ n) :
    (n.choose k : ℝ) / (2 : ℝ) ^ n ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  have hmid : (n.choose k : ℝ) ≤ (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_le_middle k n
  have hsq : ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n) ^ 2 ≤ 1 / (n : ℝ) := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hnm : n = 2 * m := by omega
      subst hnm
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv]
      refine (central_choose_div_pow_sq_le m).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
    · subst hm
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hsymm : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
        have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
      have hsum : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.choose_succ_succ, ← hsymm]; ring
      have heq : ((2 * m + 1).choose m : ℝ) / (2 : ℝ) ^ (2 * m + 1) =
          ((2 * (m + 1)).choose (m + 1) : ℝ) / (2 : ℝ) ^ (2 * (m + 1)) := by
        have hsum' : ((2 * (m + 1)).choose (m + 1) : ℝ) = 2 * ((2 * m + 1).choose m : ℝ) := by
          exact_mod_cast hsum
        rw [hsum', show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]
        field_simp
        ring
      rw [heq]
      refine (central_choose_div_pow_sq_le (m + 1)).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
  have hle_mid : (n.choose k : ℝ) / (2 : ℝ) ^ n ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by
    gcongr
  have hmid_le : (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    have hnn : 0 ≤ (n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n := by positivity
    have hsqrt_nn : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by positivity
    have hsq_rhs : ((Real.sqrt (n : ℝ))⁻¹) ^ 2 = 1 / (n : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by positivity), one_div]
    nlinarith [sq_nonneg ((n.choose (n / 2) : ℝ) / (2 : ℝ) ^ n - (Real.sqrt (n : ℝ))⁻¹)]
  exact hle_mid.trans hmid_le

private theorem card_vec_with_weight (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n → ZMod 2 =>
      (Finset.univ.filter fun i : Fin n => x i = 1).card = k).card = n.choose k := by
  classical
  let φ : (Fin n → ZMod 2) → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i = 1
  have hbij :
      (Finset.univ.filter fun x : Fin n → ZMod 2 => (φ x).card = k).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      ext i
      have hi : i ∈ φ x ↔ i ∈ φ y := by rw [hxy]
      simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
        rcases zmod2_eq_zero_or_one (y i) with hy | hy
      · rw [hx, hy]
      · exfalso; exact (by decide : (0 : ZMod 2) ≠ 1) (hx ▸ hi.mpr hy)
      · exfalso; exact (by decide : (0 : ZMod 2) ≠ 1) (hy ▸ hi.mp hx)
      · rw [hx, hy]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => if i ∈ s then 1 else 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hfeq : φ (fun i => if i ∈ s then 1 else 0) = s := by
          ext i; simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ s <;> simp [hi]
        rw [hfeq, hs.2]
      · ext i; simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ s <;> simp [hi]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem uniform_prob_abs_hammingBias_le (n : ℕ) (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) :
    (∑ x : Fin n → ZMod 2,
        if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then
          (uniformDist (Fin n) x).toReal
        else 0) ≤ t + (Real.sqrt (n : ℝ))⁻¹ := by
  classical
  set K : Finset ℕ := (Finset.range (n + 1)).filter fun k : ℕ =>
    |(n : ℝ) - 2 * (k : ℝ)| ≤ t * Real.sqrt (n : ℝ)
  have hsum_eq :
      (∑ x : Fin n → ZMod 2,
          if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then
            (uniformDist (Fin n) x).toReal
          else 0) =
        ∑ k ∈ K, (n.choose k : ℝ) / (2 : ℝ) ^ n := by
    have hsplit :
        (∑ x : Fin n → ZMod 2,
            if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then
              (uniformDist (Fin n) x).toReal
            else 0) =
          ∑ k ∈ K, ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 =>
              (Finset.univ.filter fun i : Fin n => x i = 1).card = k),
            (uniformDist (Fin n) x).toReal := by
      rw [← Finset.sum_biUnion]
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun x _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, K,
          Finset.mem_range, hammingBias_eq_sub_two_mul_weight]
        constructor
        · intro hx
          set w := (Finset.univ.filter fun i : Fin n => x i = 1).card
          have hle : w ≤ n := by
            calc w ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := by simp
          exact ⟨w, ⟨by omega, hx⟩, rfl⟩
        · rintro ⟨k, ⟨_, hk⟩, hwk⟩
          rw [hwk]; exact hk
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun x h₁ h₂ =>
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hunif : ∀ x : Fin n → ZMod 2, (uniformDist (Fin n) x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
      intro x
      rw [uniformDist_apply, ENNReal.toReal_inv, ENNReal.toReal_pow]
      norm_num [Fintype.card_fin]
    simp_rw [hunif, Finset.sum_const, nsmul_eq_mul, card_vec_with_weight, div_eq_mul_inv]
  have hK_card : (K.card : ℝ) ≤ t * Real.sqrt (n : ℝ) + 1 := by
    by_cases hKne : K.Nonempty
    · obtain ⟨kmin, hkmin, hmin_le⟩ := K.exists_min_image id hKne
      obtain ⟨kmax, hkmax, hmax_ge⟩ := K.exists_max_image id hKne
      have hmin_le' : ∀ k ∈ K, kmin ≤ k := fun k hk => hmin_le k hk
      have hmax_ge' : ∀ k ∈ K, k ≤ kmax := fun k hk => hmax_ge k hk
      have hsub : K ⊆ Finset.Icc kmin kmax := fun k hk =>
        Finset.mem_Icc.mpr ⟨hmin_le' k hk, hmax_ge' k hk⟩
      have hle_mm : kmin ≤ kmax := hmin_le' kmax hkmax
      have hcard_le : K.card ≤ kmax - kmin + 1 := by
        calc K.card ≤ (Finset.Icc kmin kmax).card := Finset.card_le_card hsub
        _ = kmax + 1 - kmin := Nat.card_Icc kmin kmax
        _ = kmax - kmin + 1 := by omega
      have hmin_bd := (Finset.mem_filter.mp hkmin).2
      have hmax_bd := (Finset.mem_filter.mp hkmax).2
      have hlo : (n : ℝ) - t * Real.sqrt (n : ℝ) ≤ 2 * (kmin : ℝ) := by
        linarith [(abs_le.mp hmin_bd).2]
      have hhi : 2 * (kmax : ℝ) ≤ (n : ℝ) + t * Real.sqrt (n : ℝ) := by
        linarith [(abs_le.mp hmax_bd).1]
      have hdiff : ((kmax - kmin : ℕ) : ℝ) = (kmax : ℝ) - (kmin : ℝ) := Nat.cast_sub hle_mm
      have hcard_r : (K.card : ℝ) ≤ ((kmax - kmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hKne, Finset.card_empty, Nat.cast_zero]
      positivity
  rw [hsum_eq]
  calc
    ∑ k ∈ K, (n.choose k : ℝ) / (2 : ℝ) ^ n
      ≤ ∑ _k ∈ K, (Real.sqrt (n : ℝ))⁻¹ :=
          Finset.sum_le_sum fun k _ => choose_div_two_pow_le_inv_sqrt n k hn
    _ = (K.card : ℝ) * (Real.sqrt (n : ℝ))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (t * Real.sqrt (n : ℝ) + 1) * (Real.sqrt (n : ℝ))⁻¹ := by gcongr
    _ = t + (Real.sqrt (n : ℝ))⁻¹ := by
          have hsq : Real.sqrt (n : ℝ) ≠ 0 := by positivity
          field_simp [hsq]

/-! ### Elementary Subspace Involution and Leaf Variance Bound -/

/-- Any subspace `U ≤ (κ → ZMod 2)` contains a vector `z ∈ U` with at most `|κ| - dim(U)` zeros. -/
private theorem exists_mem_card_zero_le {κ : Type*} [Fintype κ]
    (U : Submodule (ZMod 2) (κ → ZMod 2)) :
    ∃ z ∈ U, (Finset.univ.filter fun k : κ => z k = 0).card ≤
      Fintype.card κ - Module.finrank (ZMod 2) U := by
  classical
  let SurjOn (S : Finset κ) : Prop :=
    ∀ b : S → ZMod 2, ∃ z ∈ U, ∀ k (hk : k ∈ S), z k = b ⟨k, hk⟩
  let good : Finset (Finset κ) := Finset.univ.powerset.filter SurjOn
  have hempty : ∅ ∈ good := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      fun _ => ⟨0, U.zero_mem, fun _ hk => (Finset.notMem_empty _ hk).elim⟩⟩
  obtain ⟨S, hSgood, hSmax⟩ := Finset.exists_max_image good Finset.card ⟨∅, hempty⟩
  have hSsurj : SurjOn S := (Finset.mem_filter.mp hSgood).2
  let π : U →ₗ[ZMod 2] (S → ZMod 2) :=
    { toFun := fun u k => u.1 k.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    by_contra hne
    have hval_ne : (u : κ → ZMod 2) ≠ 0 := fun h => hne (Subtype.ext h)
    have hex : ∃ k₀ : κ, u.1 k₀ ≠ 0 := by
      by_contra! hall; exact hval_ne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    have hk₀1 : u.1 k₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hk₀
    have hk₀_not : k₀ ∉ S := by
      intro hmem
      have h0 : u.1 k₀ = 0 := congr_fun (LinearMap.mem_ker.mp hu) ⟨k₀, hmem⟩
      exact hk₀ h0
    have hins_surj : SurjOn (insert k₀ S) := by
      intro b
      obtain ⟨z, hzU, hzS⟩ := hSsurj (fun k => b ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
      by_cases hmatch : z k₀ = b ⟨k₀, Finset.mem_insert_self k₀ S⟩
      · refine ⟨z, hzU, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · exact hmatch
        · exact hzS k hkS
      · refine ⟨z + u.1, U.add_mem hzU u.2, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hkS
        · simp only [Pi.add_apply, hk₀1]
          rcases zmod2_eq_zero_or_one (z k) with hzk | hzk <;>
            rcases zmod2_eq_zero_or_one (b ⟨k, Finset.mem_insert_self k S⟩) with hbk | hbk
          · exact (hmatch (hzk.trans hbk.symm)).elim
          · rw [hzk, hbk]; decide
          · rw [hzk, hbk]; decide
          · exact (hmatch (hzk.trans hbk.symm)).elim
        · have hu0 : u.1 k = 0 := congr_fun (LinearMap.mem_ker.mp hu) ⟨k, hkS⟩
          simp only [Pi.add_apply, hu0, add_zero]
          exact hzS k hkS
    have hins_good : insert k₀ S ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_surj⟩
    have hle := hSmax (insert k₀ S) hins_good
    rw [Finset.card_insert_of_notMem hk₀_not] at hle
    omega
  have hdim_le : Module.finrank (ZMod 2) U ≤ S.card := by
    calc
      Module.finrank (ZMod 2) U
        ≤ Module.finrank (ZMod 2) (S → ZMod 2) := LinearMap.finrank_le_finrank_of_injective hinj
      _ = S.card := by simp
  obtain ⟨z, hzU, hz1⟩ := hSsurj (fun _ => 1)
  refine ⟨z, hzU, ?_⟩
  have hsub : (Finset.univ.filter fun k : κ => z k = 0) ⊆ Sᶜ := by
    intro k hk
    rw [Finset.mem_compl]
    intro hkS
    have h0 : z k = 0 := (Finset.mem_filter.mp hk).2
    have h1 : z k = 1 := hz1 k hkS
    exact (by decide : (0 : ZMod 2) ≠ 1) (h0.symm.trans h1)
  calc
    (Finset.univ.filter fun k : κ => z k = 0).card
      ≤ Sᶜ.card := Finset.card_le_card hsub
    _ = Fintype.card κ - S.card := by rw [Finset.card_compl]
    _ ≤ Fintype.card κ - Module.finrank (ZMod 2) U := Nat.sub_le_sub_left hdim_le _

/-- Character average on a nonempty affine subspace `L = v + V`: equals `zmod2Sign (w · v)` when
`w ∈ orthSub L.direction`, and `0` otherwise. -/
private theorem sum_zmod2Sign_affineSubspace {n : ℕ}
    (L : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ L)]
    (v : Fin n → ZMod 2) (hv : v ∈ L) (w : Fin n → ZMod 2) [Decidable (w ∈ orthSub L.direction)] :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ L), zmod2Sign (dotProduct w x)) =
      if w ∈ orthSub L.direction then
        ((Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ L).card : ℝ) *
          zmod2Sign (dotProduct w v)
      else 0 := by
  classical
  set V := L.direction
  have hbij :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ L), zmod2Sign (dotProduct w x)) =
        zmod2Sign (dotProduct w v) *
          ∑ y : Fin n → ZMod 2, if y ∈ V then zmod2Sign (dotProduct w y) else 0 := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => x - v) ?_ ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        AffineSubspace.vsub_mem_direction (Finset.mem_filter.mp hx).2 hv⟩
    · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
    · intro y hy
      refine ⟨y + v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        AffineSubspace.vadd_mem_of_mem_direction (Finset.mem_filter.mp hy).2 hv⟩, ?_⟩
      abel
    · intro x _
      have hxv : x = v + (x - v) := by abel
      conv_lhs => rw [hxv]
      rw [dotProduct_add, zmod2Sign_add]
  have hsub : (∑ y : Fin n → ZMod 2, if y ∈ V then zmod2Sign (dotProduct w y) else 0) =
      if ∀ y ∈ V, dotProduct w y = 0 then (Nat.card V : ℝ) else 0 := by
    convert sum_zmod2Sign_submodule V w
  rw [hbij, hsub]
  have hiff : (∀ y ∈ V, dotProduct w y = 0) ↔ w ∈ orthSub V := by
    simp only [mem_orthSub]
  have hcard : (Nat.card V : ℝ) =
      ((Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ L).card : ℝ) := by
    have hnat : Nat.card V = (Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ L).card := by
      rw [Nat.card_eq_fintype_card]
      refine (Fintype.card_of_subtype (Finset.univ.filter fun y : Fin n → ZMod 2 => y ∈ V)
        (by intro y; simp)).trans ?_
      refine Finset.card_bij (fun y _ => y + v) ?_ ?_ ?_
      · intro y hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          AffineSubspace.vadd_mem_of_mem_direction (Finset.mem_filter.mp hy).2 hv⟩
      · intro y₁ _ y₂ _ h; exact add_right_cancel h
      · intro x hx
        exact ⟨x - v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          AffineSubspace.vsub_mem_direction (Finset.mem_filter.mp hx).2 hv⟩, by abel⟩
    exact_mod_cast hnat
  by_cases hw : w ∈ orthSub L.direction
  · have h' : ∀ y ∈ V, dotProduct w y = 0 := hiff.mpr hw
    have ht : (∀ y ∈ V, dotProduct w y = 0) ↔ True := iff_true_intro h'
    simp only [hw, ht, ↓reduceIte, hcard]; ring
  · have h' : ¬∀ y ∈ V, dotProduct w y = 0 := fun h => hw (hiff.mp h)
    have hf : (∀ y ∈ V, dotProduct w y = 0) ↔ False := iff_false_intro h'
    simp only [hw, hf, ↓reduceIte, mul_zero]

/-- **Core leaf-involution variance lemma**: on every nonempty affine subspace `L ⊆ 𝔽_2^n`, there
exists a direction vector `u ∈ L.direction` whose zero-support `P = {i | u i = 0}` satisfies
`E_{x ∈ L}[S_P(x)^2] ≤ E_{x ∈ L}[S(x)^2] - n + 2 · dim(L.direction^⊥)`. -/
private theorem leaf_involution_bound {n : ℕ}
    (L : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ L)] (hL : ∃ v, v ∈ L) :
    ∃ u ∈ L.direction,
      let P := Finset.univ.filter fun i : Fin n => u i = 0
      let Lf := Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ L
      (∑ x ∈ Lf, (∑ i ∈ P, zmod2Sign (x i)) ^ 2) ≤
        (∑ x ∈ Lf, hammingBias n x ^ 2) +
          (Lf.card : ℝ) * (2 * (Module.finrank (ZMod 2) (orthSub L.direction) : ℝ) - (n : ℝ)) := by
  classical
  obtain ⟨v, hv⟩ := hL
  set V := L.direction
  set W := orthSub V
  set Lf : Finset (Fin n → ZMod 2) := Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ L
  -- Fixed coordinates `F` and unfixed coordinates `Uset`
  set F : Finset (Fin n) := Finset.univ.filter fun i : Fin n => Pi.single i (1 : ZMod 2) ∈ W
  set Uset : Finset (Fin n) := Fᶜ
  -- Equivalence relation on `Uset`: `i ~ j ↔ e_i + e_j ∈ W`
  let rel : {i : Fin n // i ∈ Uset} → {i : Fin n // i ∈ Uset} → Prop :=
    fun a b => Pi.single a.1 (1 : ZMod 2) + Pi.single b.1 (1 : ZMod 2) ∈ W
  let setoidU : Setoid {i : Fin n // i ∈ Uset} :=
    { r := rel
      iseqv :=
        { refl := fun a => by
            change Pi.single a.1 (1 : ZMod 2) + Pi.single a.1 (1 : ZMod 2) ∈ W
            rw [zmod2_add_self]; exact W.zero_mem
          symm := fun {a b} h => by
            change Pi.single b.1 (1 : ZMod 2) + Pi.single a.1 (1 : ZMod 2) ∈ W
            rw [add_comm]; exact h
          trans := fun {a b c} hab hbc => by
            change Pi.single a.1 (1 : ZMod 2) + Pi.single c.1 (1 : ZMod 2) ∈ W
            have hadd := W.add_mem hab hbc
            have heq : ((Pi.single a.1 1 : Fin n → ZMod 2) + (Pi.single b.1 1 : Fin n → ZMod 2)) +
                ((Pi.single b.1 1 : Fin n → ZMod 2) + (Pi.single c.1 1 : Fin n → ZMod 2)) =
                (Pi.single a.1 1 : Fin n → ZMod 2) + (Pi.single c.1 1 : Fin n → ZMod 2) := by
              rw [add_assoc, ← add_assoc (Pi.single b.1 1 : Fin n → ZMod 2),
                zmod2_add_self, zero_add]
            exact heq ▸ hadd } }
  let Q := Quotient setoidU
  let cls : Q → Finset (Fin n) := fun r =>
    Finset.univ.filter fun i : Fin n => ∃ hi : i ∈ Uset, Quotient.mk setoidU ⟨i, hi⟩ = r
  have hcls_nonempty : ∀ r : Q, (cls r).Nonempty := by
    intro r
    refine Quotient.inductionOn' r fun a => ?_
    exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, rfl⟩⟩
  have hcls_disj_F : ∀ r : Q, Disjoint (cls r) F := by
    intro r
    rw [Finset.disjoint_left]
    intro i hi hF
    obtain ⟨hiU, _⟩ := (Finset.mem_filter.mp hi).2
    exact (Finset.mem_compl.mp hiU) hF
  have hcls_pair_disj : ∀ r₁ r₂ : Q, r₁ ≠ r₂ → Disjoint (cls r₁) (cls r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    obtain ⟨hi₁, hr₁⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hi₂, hr₂⟩ := (Finset.mem_filter.mp h₂).2
    exact hne (hr₁.symm.trans hr₂)
  have hcls_biUnion : Finset.univ.biUnion cls = Uset := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cls, Finset.mem_filter]
    constructor
    · rintro ⟨_, hi, _⟩; exact hi
    · intro hi; exact ⟨Quotient.mk setoidU ⟨i, hi⟩, hi, rfl⟩
  have hsum_cls_card : (∑ r : Q, (cls r).card) = Uset.card := by
    rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne => hcls_pair_disj r₁ r₂ hne), hcls_biUnion]
  have hcard_F_U : F.card + Uset.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  -- Step 1: `n - |Q| ≤ finrank W` via `φ : (Fin n → ZMod 2) →ₗ (Q → ZMod 2)`
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Q → ZMod 2) :=
    { toFun := fun w r => ∑ i ∈ cls r, w i
      map_add' := fun u w => by ext r; simp [Finset.sum_add_distrib]
      map_smul' := fun c w => by ext r; simp [Finset.mul_sum] }
  have hker_le_W : LinearMap.ker φ ≤ W := by
    intro w hw
    have hw_eq : w = (∑ i ∈ F, w i • Pi.single i (1 : ZMod 2)) +
        ∑ r : Q, ∑ i ∈ cls r, w i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hjF : j ∈ F
      · have h1 : (∑ i ∈ F, if j = i then w i else 0) = w j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Ne.symm hij]
          · intro h; exact (h hjF).elim
        have h2 : (∑ r : Q, ∑ i ∈ cls r, if j = i then w i else 0) = 0 := by
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i hi => ?_
          have hij : j ≠ i := fun h => (Finset.disjoint_left.mp (hcls_disj_F r) hi (h ▸ hjF))
          simp [hij]
        rw [h1, h2, add_zero]
      · have hjU : j ∈ Uset := Finset.mem_compl.mpr hjF
        have h1 : (∑ i ∈ F, if j = i then w i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hij : j ≠ i := fun h => hjF (h ▸ hi)
          simp [hij]
        set r₀ := Quotient.mk setoidU ⟨j, hjU⟩
        have h2 : (∑ r : Q, ∑ i ∈ cls r, if j = i then w i else 0) = w j := by
          rw [Finset.sum_eq_single r₀]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [Ne.symm hij]
            · intro h; exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjU, rfl⟩)).elim
          · intro r _ hne
            refine Finset.sum_eq_zero fun i hi => ?_
            have hij : j ≠ i := by
              rintro rfl
              obtain ⟨_, hr⟩ := (Finset.mem_filter.mp hi).2
              exact hne hr.symm
            simp [hij]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, h2, zero_add]
    rw [hw_eq]
    refine W.add_mem (W.sum_mem fun i hi => W.smul_mem _ (Finset.mem_filter.mp hi).2) ?_
    refine W.sum_mem fun r _ => ?_
    obtain ⟨i₀, hi₀⟩ := hcls_nonempty r
    have hsum0 : ∑ i ∈ cls r, w i = 0 := congr_fun (LinearMap.mem_ker.mp hw) r
    have hrew : (∑ i ∈ cls r, w i • Pi.single i (1 : ZMod 2)) =
        ∑ i ∈ cls r, w i • (Pi.single i (1 : ZMod 2) + Pi.single i₀ (1 : ZMod 2)) := by
      have hterm : (∑ i ∈ cls r, w i • (Pi.single i (1 : ZMod 2) + Pi.single i₀ (1 : ZMod 2))) =
          (∑ i ∈ cls r, w i • Pi.single i (1 : ZMod 2)) +
            (∑ i ∈ cls r, w i) • Pi.single i₀ (1 : ZMod 2) := by
        simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [hterm, hsum0, zero_smul, add_zero]
    rw [hrew]
    refine W.sum_mem fun i hi => W.smul_mem _ ?_
    obtain ⟨hiU, hri⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨hi₀U, hri₀⟩ := (Finset.mem_filter.mp hi₀).2
    exact Quotient.exact (hri.trans hri₀.symm)
  have hQ_bound : n - Fintype.card Q ≤ Module.finrank (ZMod 2) W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
    have hrng : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ Fintype.card Q := by
      calc
        Module.finrank (ZMod 2) (LinearMap.range φ)
          ≤ Module.finrank (ZMod 2) (Q → ZMod 2) := Submodule.finrank_le _
        _ = Fintype.card Q := by simp
    have hker : Module.finrank (ZMod 2) (LinearMap.ker φ) ≤ Module.finrank (ZMod 2) W :=
      Submodule.finrank_mono hker_le_W
    omega
  -- Step 2: Lift `ιLift : (Q → ZMod 2) →ₗ (Fin n → ZMod 2)` and reduced subspace `Vred`
  let ιLift : (Q → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun z i => if hi : i ∈ Uset then z (Quotient.mk setoidU ⟨i, hi⟩) else 0
      map_add' := fun a b => by ext i; by_cases hi : i ∈ Uset <;> simp [hi]
      map_smul' := fun c a => by ext i; by_cases hi : i ∈ Uset <;> simp [hi] }
  have hι_inj : Function.Injective ιLift := by
    intro a b hab
    ext r
    obtain ⟨i, hi⟩ := hcls_nonempty r
    obtain ⟨hiU, hri⟩ := (Finset.mem_filter.mp hi).2
    have := congr_fun hab i
    simpa [ιLift, hiU, hri] using this
  let Vred : Submodule (ZMod 2) (Q → ZMod 2) := V.comap ιLift
  have hV_le_range : V ≤ LinearMap.range ιLift := by
    intro u hu
    let rep : Q → Fin n := fun r => Classical.choose (show ∃ j, j ∈ cls r from hcls_nonempty r)
    have hrep : ∀ r : Q, rep r ∈ cls r :=
      fun r => Classical.choose_spec (show ∃ j, j ∈ cls r from hcls_nonempty r)
    let z : Q → ZMod 2 := fun r => u (rep r)
    refine ⟨z, ?_⟩
    ext i
    by_cases hiU : i ∈ Uset
    · simp only [ιLift, LinearMap.coe_mk, AddHom.coe_mk, hiU, ↓reduceDIte, z]
      set r := Quotient.mk setoidU ⟨i, hiU⟩
      set j : Fin n := rep r
      have hch : j ∈ cls r := hrep r
      obtain ⟨hjU, hrj⟩ := (Finset.mem_filter.mp hch).2
      have hrel : Pi.single j (1 : ZMod 2) + Pi.single i (1 : ZMod 2) ∈ W :=
        Quotient.exact hrj
      have hdot : dotProduct u (Pi.single j (1 : ZMod 2) + Pi.single i (1 : ZMod 2)) = 0 := by
        rw [dotProduct_comm]
        exact hrel u hu
      rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one] at hdot
      have hadd := congrArg (· + u i) hdot
      have hui2 : u i + u i = 0 := by
        rcases zmod2_eq_zero_or_one (u i) with h | h
        · rw [h]; decide
        · rw [h]; decide
      rw [add_assoc, hui2, add_zero, zero_add] at hadd
      exact hadd
    · simp only [ιLift, LinearMap.coe_mk, AddHom.coe_mk, hiU, ↓reduceDIte]
      have hiF : i ∈ F := by
        rw [show Uset = Fᶜ from rfl, Finset.mem_compl, not_not] at hiU; exact hiU
      have hdot : dotProduct (Pi.single i (1 : ZMod 2)) u = 0 :=
        (Finset.mem_filter.mp hiF).2 u hu
      simpa [single_dotProduct] using hdot.symm
  have hdim_Vred : Module.finrank (ZMod 2) Vred = n - Module.finrank (ZMod 2) W := by
    have hmap : Submodule.map ιLift Vred = V := by
      rw [Submodule.map_comap_eq, inf_eq_right.mpr hV_le_range]
    have heq1 : Module.finrank (ZMod 2) Vred = Module.finrank (ZMod 2) V := by
      rw [← hmap]
      exact (Submodule.equivMapOfInjective ιLift hι_inj Vred).finrank_eq
    have horth := finrank_add_finrank_orthSub V
    rw [Fintype.card_fin] at horth
    change Module.finrank (ZMod 2) Vred = n - Module.finrank (ZMod 2) (orthSub V)
    omega
  -- Step 3: Pick `z ∈ Vred` with `#{r | z r = 0} ≤ |Q| - (n - finrank W)`
  obtain ⟨z, hzVred, hz_card⟩ := exists_mem_card_zero_le Vred
  set u : Fin n → ZMod 2 := ιLift z
  have huV : u ∈ V := hzVred
  set P : Finset (Fin n) := Finset.univ.filter fun i : Fin n => u i = 0
  set Pcls : Finset Q := Finset.univ.filter fun r : Q => z r = 0
  have hP_eq : P = F ∪ Pcls.biUnion cls := by
    ext i
    simp only [P, Pcls, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, cls]
    by_cases hiF : i ∈ F
    · have hiU : i ∉ Uset := fun h => (Finset.mem_compl.mp h) hiF
      simp [u, ιLift, hiF, hiU]
    · have hiU : i ∈ Uset := Finset.mem_compl.mpr hiF
      have hui : u i = z (Quotient.mk setoidU ⟨i, hiU⟩) := by simp [u, ιLift, hiU]
      rw [hui]
      simp only [hiF, false_or]
      constructor
      · intro h0; exact ⟨Quotient.mk setoidU ⟨i, hiU⟩, h0, hiU, rfl⟩
      · rintro ⟨r, hr0, _, rfl⟩; exact hr0
  -- Step 4: Exact quadratic averages on `L` for `S(x)` and `S_P(x)`
  set M : ℝ := ∑ i ∈ F, zmod2Sign (v i)
  set Δ : Q → ℝ := fun r => ∑ i ∈ cls r, zmod2Sign (v i)
  have hpair_avg : ∀ (A : Finset (Fin n)),
      (∑ x ∈ Lf, (∑ i ∈ A, zmod2Sign (x i)) ^ 2) =
        (Lf.card : ℝ) * ((∑ i ∈ A ∩ F, zmod2Sign (v i)) ^ 2 +
          ∑ r : Q, (∑ i ∈ A ∩ cls r, zmod2Sign (v i)) ^ 2) := by
    intro A
    have hexpand :
        (∑ x ∈ Lf, (∑ i ∈ A, zmod2Sign (x i)) ^ 2) =
          ∑ i ∈ A, ∑ j ∈ A,
            ∑ x ∈ Lf, zmod2Sign (dotProduct (Pi.single i (1 : ZMod 2) + Pi.single j 1) x) := by
      have hsq_eq : ∀ x : Fin n → ZMod 2,
          (∑ i ∈ A, zmod2Sign (x i)) ^ 2 =
            ∑ i ∈ A, ∑ j ∈ A,
              zmod2Sign (dotProduct (Pi.single i (1 : ZMod 2) + Pi.single j 1) x) := by
        intro x
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, zmod2Sign_add]
      simp_rw [hsq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hexpand]
    have hsumL : ∀ i j : Fin n,
        (∑ x ∈ Lf, zmod2Sign (dotProduct (Pi.single i (1 : ZMod 2) + Pi.single j 1) x)) =
          if Pi.single i (1 : ZMod 2) + Pi.single j 1 ∈ W then
            (Lf.card : ℝ) * zmod2Sign (dotProduct (Pi.single i 1 + Pi.single j 1) v)
          else 0 :=
      fun i j => sum_zmod2Sign_affineSubspace L v hv (Pi.single i 1 + Pi.single j 1)
    simp_rw [hsumL]
    have hfactor :
        (∑ i ∈ A, ∑ j ∈ A,
            if Pi.single i (1 : ZMod 2) + Pi.single j 1 ∈ W then
              (Lf.card : ℝ) * zmod2Sign (dotProduct (Pi.single i 1 + Pi.single j 1) v)
            else 0) =
          (Lf.card : ℝ) * ∑ i ∈ A, ∑ j ∈ A,
            if Pi.single i (1 : ZMod 2) + Pi.single j 1 ∈ W then
              zmod2Sign (v i) * zmod2Sign (v j)
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, zmod2Sign_add]
      · ring
    rw [hfactor]
    congr 1
    -- Split `A = (A ∩ F) ⊔ ⨆ r, (A ∩ cls r)`
    have hA_eq : A = (A ∩ F) ∪ Finset.univ.biUnion (fun r : Q => A ∩ cls r) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hiA
        by_cases hiF : i ∈ F
        · exact Or.inl ⟨hiA, hiF⟩
        · have hiU : i ∈ Uset := Finset.mem_compl.mpr hiF
          exact Or.inr ⟨Quotient.mk setoidU ⟨i, hiU⟩, hiA,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiU, rfl⟩⟩
      · rintro (⟨hiA, _⟩ | ⟨_, hiA, _⟩) <;> exact hiA
    have hdisj_AF : Disjoint (A ∩ F) (Finset.univ.biUnion fun r : Q => A ∩ cls r) := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      obtain ⟨r, _, hi2⟩ := Finset.mem_biUnion.mp hi₂
      exact Finset.disjoint_left.mp (hcls_disj_F r) (Finset.mem_inter.mp hi2).2
        (Finset.mem_inter.mp hi₁).2
    have hdisj_Ar : ∀ r₁ r₂ : Q, r₁ ≠ r₂ → Disjoint (A ∩ cls r₁) (A ∩ cls r₂) :=
      fun r₁ r₂ hne => (hcls_pair_disj r₁ r₂ hne).mono Finset.inter_subset_right
        Finset.inter_subset_right
    have hmem_W_iff : ∀ i j : Fin n,
        (Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) ∈ W) ↔
          (i ∈ F ∧ j ∈ F) ∨ (∃ r : Q, i ∈ cls r ∧ j ∈ cls r) := by
      intro i j
      constructor
      · intro hij
        by_cases hiF : i ∈ F
        · left
          refine ⟨hiF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have heq : (Pi.single j 1 : Fin n → ZMod 2) =
              (Pi.single i 1 : Fin n → ZMod 2) +
                ((Pi.single i 1 : Fin n → ZMod 2) + (Pi.single j 1 : Fin n → ZMod 2)) := by
            rw [← add_assoc, zmod2_add_self, zero_add]
          rw [heq]
          exact W.add_mem (Finset.mem_filter.mp hiF).2 hij
        · have hjF : j ∉ F := by
            intro hjF
            apply hiF
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have heq : (Pi.single i 1 : Fin n → ZMod 2) =
                ((Pi.single i 1 : Fin n → ZMod 2) + (Pi.single j 1 : Fin n → ZMod 2)) +
                  (Pi.single j 1 : Fin n → ZMod 2) := by
              rw [add_assoc, zmod2_add_self, add_zero]
            rw [heq]
            exact W.add_mem hij (Finset.mem_filter.mp hjF).2
          have hiU : i ∈ Uset := Finset.mem_compl.mpr hiF
          have hjU : j ∈ Uset := Finset.mem_compl.mpr hjF
          right
          refine ⟨Quotient.mk setoidU ⟨i, hiU⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiU, rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjU, (Quotient.sound hij).symm⟩⟩
      · rintro (⟨hiF, hjF⟩ | ⟨r, hir, hjr⟩)
        · exact W.add_mem (Finset.mem_filter.mp hiF).2 (Finset.mem_filter.mp hjF).2
        · obtain ⟨_, hri⟩ := (Finset.mem_filter.mp hir).2
          obtain ⟨_, hrj⟩ := (Finset.mem_filter.mp hjr).2
          exact Quotient.exact (hri.trans hrj.symm)
    -- Rewrite outer sum over `A` using `hA_eq`
    conv_lhs => rw [hA_eq, Finset.sum_union hdisj_AF,
      Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj_Ar r₁ r₂ hne)]
    congr 1
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, ← hA_eq]
      have hiF : i ∈ F := (Finset.mem_inter.mp hi).2
      have hinner :
          (∑ j ∈ A, if Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) ∈ W then
              zmod2Sign (v i) * zmod2Sign (v j) else 0) =
            ∑ j ∈ A ∩ F, zmod2Sign (v i) * zmod2Sign (v j) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_inter, hmem_W_iff]
        constructor
        · rintro ⟨hjA, (⟨_, hjF⟩ | ⟨r, hir, _⟩)⟩
          · exact ⟨hjA, hjF⟩
          · exact (Finset.disjoint_left.mp (hcls_disj_F r) hir hiF).elim
        · rintro ⟨hjA, hjF⟩; exact ⟨hjA, Or.inl ⟨hiF, hjF⟩⟩
      exact hinner
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, ← hA_eq]
      have hir : i ∈ cls r := (Finset.mem_inter.mp hi).2
      have hiF : i ∉ F := fun h => Finset.disjoint_left.mp (hcls_disj_F r) hir h
      have hinner :
          (∑ j ∈ A, if Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) ∈ W then
              zmod2Sign (v i) * zmod2Sign (v j) else 0) =
            ∑ j ∈ A ∩ cls r, zmod2Sign (v i) * zmod2Sign (v j) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_inter, hmem_W_iff]
        constructor
        · rintro ⟨hjA, (⟨h, _⟩ | ⟨r', hir', hjr'⟩)⟩
          · exact (hiF h).elim
          · have hrr' : r = r' := by
              by_contra hne
              exact Finset.disjoint_left.mp (hcls_pair_disj r r' hne) hir hir'
            exact ⟨hjA, hrr' ▸ hjr'⟩
        · rintro ⟨hjA, hjr⟩; exact ⟨hjA, Or.inr ⟨r, hir, hjr⟩⟩
      exact hinner
  -- Apply `hpair_avg` to `Finset.univ` and `P`
  have hfull := hpair_avg Finset.univ
  have hPavg := hpair_avg P
  have hfull_eq : (∑ x ∈ Lf, hammingBias n x ^ 2) =
      (Lf.card : ℝ) * (M ^ 2 + ∑ r : Q, Δ r ^ 2) := by
    simpa only [Finset.univ_inter, hammingBias, M, Δ] using hfull
  have hPF : P ∩ F = F := Finset.inter_eq_right.mpr (by rw [hP_eq]; exact Finset.subset_union_left)
  have hPr : ∀ r : Q, P ∩ cls r = if r ∈ Pcls then cls r else ∅ := fun r => by
    ext i
    simp only [hP_eq, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    by_cases hr : r ∈ Pcls
    · simp only [hr, ↓reduceIte]
      exact ⟨fun h => h.2, fun hir => ⟨Or.inr ⟨r, hr, hir⟩, hir⟩⟩
    · simp only [hr, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
      rintro (hiF | ⟨r', hr', hir'⟩) hir
      · exact Finset.disjoint_left.mp (hcls_disj_F r) hir hiF
      · have hne : r ≠ r' := fun h => hr (h ▸ hr')
        exact Finset.disjoint_left.mp (hcls_pair_disj r r' hne) hir hir'
  have hP_eq_sum : (∑ x ∈ Lf, (∑ i ∈ P, zmod2Sign (x i)) ^ 2) =
      (Lf.card : ℝ) * (M ^ 2 + ∑ r ∈ Pcls, Δ r ^ 2) := by
    rw [hPavg, hPF]
    congr 1; congr 1
    have hfilt : (Finset.univ.filter fun r : Q => r ∈ Pcls) = Pcls := by ext r; simp
    calc
      ∑ r : Q, (∑ i ∈ P ∩ cls r, zmod2Sign (v i)) ^ 2
        = ∑ r : Q, if r ∈ Pcls then Δ r ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hPr r]; split_ifs <;> simp [Δ]
      _ = ∑ r ∈ Pcls, Δ r ^ 2 := by rw [← Finset.sum_filter, hfilt]
  -- Step 5: Bound `∑_{r ∈ Pcls} Δ r ^ 2` via `Z = {r | Δ r = 0}`
  set Z : Finset Q := Finset.univ.filter fun r : Q => Δ r = 0
  have hΔ_ge_one : ∀ r : Q, r ∉ Z → 1 ≤ Δ r ^ 2 := by
    intro r hrZ
    have hne0 : Δ r ≠ 0 := fun h0 => hrZ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    -- `Δ r` is an integer!
    have hint : ∃ m : ℤ, Δ r = (m : ℝ) := by
      refine ⟨∑ i ∈ cls r, if v i = 0 then (1 : ℤ) else -1, ?_⟩
      simp only [Δ, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases zmod2_eq_zero_or_one (v i) with h | h <;> simp [h]
    obtain ⟨m, hm⟩ := hint
    have hm0 : m ≠ 0 := fun h => hne0 (by rw [hm, h, Int.cast_zero])
    have hm1 : (1 : ℤ) ≤ m ^ 2 := by rcases lt_or_gt_of_ne hm0 with h | h <;> nlinarith
    rw [hm]; exact_mod_cast hm1
  have hZ_card : Z.card ≤ n - Fintype.card Q := by
    have hZ_two : ∀ r ∈ Z, 2 ≤ (cls r).card := by
      intro r hrZ
      have h0 : Δ r = 0 := (Finset.mem_filter.mp hrZ).2
      have hpos : 0 < (cls r).card := (hcls_nonempty r).card_pos
      by_contra hlt
      have h1 : (cls r).card = 1 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hΔ : Δ r = zmod2Sign (v i) := by simp [Δ, hi]
      rw [hΔ] at h0
      have habs : |zmod2Sign (v i)| = 1 := abs_zmod2Sign (v i)
      rw [h0, abs_zero] at habs
      norm_num at habs
    have hsum_Z : Z.card ≤ ∑ r : Q, ((cls r).card - 1) := by
      calc
        Z.card = ∑ _r ∈ Z, 1 := by simp
        _ ≤ ∑ r ∈ Z, ((cls r).card - 1) := Finset.sum_le_sum fun r hr => by
            have := hZ_two r hr; omega
        _ ≤ ∑ r : Q, ((cls r).card - 1) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ Z)
    have hsum_eq : (∑ r : Q, ((cls r).card - 1)) + Fintype.card Q = Uset.card := by
      rw [← hsum_cls_card, show Fintype.card Q = ∑ _r : Q, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := (hcls_nonempty r).card_pos; omega
    omega
  have hPcls_card : Pcls.card ≤ Fintype.card Q - (n - Module.finrank (ZMod 2) W) := by
    rw [← hdim_Vred]; exact hz_card
  have hdiff_le : (∑ r ∈ Pcls, Δ r ^ 2) - (∑ r : Q, Δ r ^ 2) ≤
      (2 * (Module.finrank (ZMod 2) W : ℝ) - (n : ℝ)) := by
    have h1 : (∑ r ∈ Pcls, (Δ r ^ 2 - 1)) ≤ (∑ r : Q, (Δ r ^ 2 - 1)) + (Z.card : ℝ) := by
      have hsplit1 : (∑ r ∈ Pcls, (Δ r ^ 2 - 1)) ≤ ∑ r ∈ Zᶜ, (Δ r ^ 2 - 1) := by
        calc
          ∑ r ∈ Pcls, (Δ r ^ 2 - 1)
            ≤ ∑ r ∈ Pcls \ Z, (Δ r ^ 2 - 1) := by
                rw [← Finset.sum_sdiff (s₁ := Pcls ∩ Z) (s₂ := Pcls) Finset.inter_subset_left]
                have hsdiff : Pcls \ (Pcls ∩ Z) = Pcls \ Z := by ext r; simp
                rw [hsdiff]
                have hnonpos : ∑ r ∈ Pcls ∩ Z, (Δ r ^ 2 - 1) ≤ 0 :=
                  Finset.sum_nonpos fun r hr => by
                    have h0 : Δ r = 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2
                    rw [h0]; norm_num
                linarith
          _ ≤ ∑ r ∈ Zᶜ, (Δ r ^ 2 - 1) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg
                  (fun r hr => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hr).2) ?_
                intro r hr _
                linarith [hΔ_ge_one r (Finset.mem_compl.mp hr)]
      have hsplit2 : (∑ r : Q, (Δ r ^ 2 - 1)) = (∑ r ∈ Zᶜ, (Δ r ^ 2 - 1)) - (Z.card : ℝ) := by
        have hunion : Z ∪ Zᶜ = Finset.univ := Finset.union_compl Z
        rw [← hunion, Finset.sum_union disjoint_compl_right]
        have hZsum : ∑ r ∈ Z, (Δ r ^ 2 - 1) = -(Z.card : ℝ) := by
          calc
            ∑ r ∈ Z, (Δ r ^ 2 - 1) = ∑ _r ∈ Z, (-1 : ℝ) :=
              Finset.sum_congr rfl fun r hr => by
                rw [(Finset.mem_filter.mp hr).2]; norm_num
            _ = -(Z.card : ℝ) := by simp
        linarith
      linarith
    have hPsum : ∑ r ∈ Pcls, (Δ r ^ 2 - 1) = (∑ r ∈ Pcls, Δ r ^ 2) - (Pcls.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hQsum : ∑ r : Q, (Δ r ^ 2 - 1) = (∑ r : Q, Δ r ^ 2) - (Fintype.card Q : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hnat_ineq : Pcls.card + Z.card + n ≤ Fintype.card Q + 2 * Module.finrank (ZMod 2) W := by
      have hdimW_le : Module.finrank (ZMod 2) W ≤ n := by
        have := Submodule.finrank_le W; simpa using this
      omega
    have hreal_ineq : (Pcls.card : ℝ) + (Z.card : ℝ) + (n : ℝ) ≤
        (Fintype.card Q : ℝ) + 2 * (Module.finrank (ZMod 2) W : ℝ) := by
      exact_mod_cast hnat_ineq
    linarith
  refine ⟨u, huV, ?_⟩
  dsimp only
  rw [hP_eq_sum, hfull_eq]
  have hLf_nn : (0 : ℝ) ≤ (Lf.card : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Uniform Majority Lower Bound (`D_{1/3}(MAJ_n, 𝒰_n) ≥ n / 4000`) -/

/-- Inductive subtree lower bound feeding `errProb_majFun_uniform_ge`. -/
private theorem errProb_majFun_subtree_ge {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (T' : ParityTree (Fin n) Bool) (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    [hdec : DecidablePred (· ∈ S)] :
    (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ S),
        ((if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
          (4 / (t ^ 2 * (n : ℝ))) *
            (hammingBias n x ^ 2 - (n : ℝ) +
              2 * ((Module.finrank (ZMod 2) (orthSub S.direction) + T'.depth : ℕ) : ℝ)))) +
      2 * (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ S),
        if T'.eval x = majFun n x then (0 : ℝ) else 1) ≥
    ((Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ S).card : ℝ) := by
  classical
  induction T' generalizing S hdec with
  | leaf b =>
    set Lf := Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ S
    by_cases hSne : ∃ v, v ∈ S
    · obtain ⟨u, huV, hbound⟩ := leaf_involution_bound S hSne
      dsimp only at hbound
      set P := Finset.univ.filter fun i : Fin n => u i = 0
      have hsum_err_pair :
          2 * (∑ x ∈ Lf, if b = majFun n x then (0 : ℝ) else 1) =
            ∑ x ∈ Lf, ((if b = majFun n x then (0 : ℝ) else 1) +
              (if b = majFun n (x + u) then (0 : ℝ) else 1)) := by
        rw [Finset.sum_add_distrib, two_mul]
        congr 1
        refine (Finset.sum_bij (fun x _ => x + u) ?_ ?_ ?_ ?_).symm
        · intro x hx
          have hxS : x + u ∈ S := by
            rw [add_comm]
            exact AffineSubspace.vadd_mem_of_mem_direction huV (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩
        · intro x₁ _ x₂ _ h; exact add_right_cancel h
        · intro y hy
          have hyS : y + u ∈ S := by
            rw [add_comm]
            exact AffineSubspace.vadd_mem_of_mem_direction huV (Finset.mem_filter.mp hy).2
          refine ⟨y + u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS⟩, ?_⟩
          rw [add_assoc, zmod2_add_self, add_zero]
        · intro x _; rfl
      have hpt : ∀ x ∈ Lf,
          (1 : ℝ) ≤
            (if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
            (4 / (t ^ 2 * (n : ℝ))) * (∑ i ∈ P, zmod2Sign (x i)) ^ 2 +
            ((if b = majFun n x then (0 : ℝ) else 1) +
              (if b = majFun n (x + u) then (0 : ℝ) else 1)) := by
        intro x _
        set SP := ∑ i ∈ P, zmod2Sign (x i)
        have hcoef_nn : 0 ≤ (4 / (t ^ 2 * (n : ℝ))) * SP ^ 2 := by positivity
        have herr_nn : 0 ≤ (if b = majFun n x then (0 : ℝ) else 1) +
            (if b = majFun n (x + u) then (0 : ℝ) else 1) := by split_ifs <;> norm_num
        by_cases hsmall : |hammingBias n x| ≤ t * Real.sqrt (n : ℝ)
        · simp only [hsmall, ↓reduceIte]; linarith
        · simp only [hsmall, ↓reduceIte, zero_add]
          push Not at hsmall
          by_cases hPbig : t * Real.sqrt (n : ℝ) ≤ 2 * |SP|
          · have hsq_le : t ^ 2 * (n : ℝ) ≤ 4 * SP ^ 2 := by
              have h1 : (t * Real.sqrt (n : ℝ)) ^ 2 ≤ (2 * |SP|) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hPbig 2
              rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, sq_abs] at h1
              linarith
            have hge1 : 1 ≤ (4 / (t ^ 2 * (n : ℝ))) * SP ^ 2 := by
              rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
            linarith
          · push Not at hPbig
            have hS_sum : hammingBias n x + hammingBias n (x + u) = 2 * SP := by
              simp only [hammingBias, SP, ← Finset.sum_add_distrib]
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Pi.add_apply]
              rcases zmod2_eq_zero_or_one (u i) with hui | hui
              · simp only [hui, ↓reduceIte, add_zero]; ring
              · simp only [hui, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, zmod2Sign_add,
                  zmod2Sign_one]; ring
            have hne_maj : majFun n x ≠ majFun n (x + u) := by
              intro heq
              have h1 := signBool_majFun_mul_linear n x
              have h2 := signBool_majFun_mul_linear n (x + u)
              rw [← heq] at h2
              cases hm : majFun n x
              · rw [hm, signBool_false, one_mul] at h1 h2
                have habs : |hammingBias n x| = hammingBias n x := abs_of_pos (by linarith)
                linarith [le_abs_self SP]
              · rw [hm, signBool_true] at h1 h2
                have habs : |hammingBias n x| = -hammingBias n x := abs_of_nonpos (by linarith)
                linarith [neg_abs_le SP]
            have herr1 : (1 : ℝ) ≤ (if b = majFun n x then (0 : ℝ) else 1) +
                (if b = majFun n (x + u) then (0 : ℝ) else 1) := by
              by_cases hb : b = majFun n x
              · simp [hb, hne_maj]
              · split_ifs <;> norm_num
            linarith
      have hsum_pt : (Lf.card : ℝ) ≤
          (∑ x ∈ Lf, if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
          (4 / (t ^ 2 * (n : ℝ))) * (∑ x ∈ Lf, (∑ i ∈ P, zmod2Sign (x i)) ^ 2) +
          2 * (∑ x ∈ Lf, if b = majFun n x then (0 : ℝ) else 1) := by
        rw [hsum_err_pair, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc (Lf.card : ℝ) = ∑ _x ∈ Lf, (1 : ℝ) := by simp
          _ ≤ ∑ x ∈ Lf, _ := Finset.sum_le_sum hpt
      have hstep : (4 / (t ^ 2 * (n : ℝ))) * (∑ x ∈ Lf, (∑ i ∈ P, zmod2Sign (x i)) ^ 2) ≤
          ∑ x ∈ Lf, (4 / (t ^ 2 * (n : ℝ))) *
            (hammingBias n x ^ 2 - (n : ℝ) +
              2 * ((Module.finrank (ZMod 2) (orthSub S.direction) + 0 : ℕ) : ℝ)) := by
        have hrhs :
            (∑ x ∈ Lf, (4 / (t ^ 2 * (n : ℝ))) *
              (hammingBias n x ^ 2 - (n : ℝ) +
                2 * ((Module.finrank (ZMod 2) (orthSub S.direction) + 0 : ℕ) : ℝ))) =
              (4 / (t ^ 2 * (n : ℝ))) * ((∑ x ∈ Lf, hammingBias n x ^ 2) +
                (Lf.card : ℝ) * (2 * (Module.finrank (ZMod 2) (orthSub S.direction) : ℝ) -
                  (n : ℝ))) := by
          rw [← Finset.mul_sum]; congr 1; simp only [add_zero]
          have : ∀ x : Fin n → ZMod 2,
              hammingBias n x ^ 2 - (n : ℝ) +
                2 * (Module.finrank (ZMod 2) (orthSub S.direction) : ℝ) =
              hammingBias n x ^ 2 +
                (2 * (Module.finrank (ZMod 2) (orthSub S.direction) : ℝ) - (n : ℝ)) :=
            fun _ => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hrhs]
        exact mul_le_mul_of_nonneg_left hbound (by positivity)
      simp only [ParityTree.depth_leaf, ParityTree.eval_leaf, Finset.sum_add_distrib]
      rw [ge_iff_le]
      exact hsum_pt.trans (add_le_add (add_le_add le_rfl hstep) le_rfl)
    · have hLf_empty : Lf = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact hSne ⟨x, (Finset.mem_filter.mp hx).2⟩
      simp [Lf, hLf_empty]
  | node a t₀ t₁ ih₀ ih₁ =>
    set S₀ := S ⊓ ParityTree.parityHyperplane a 0
    set S₁ := S ⊓ ParityTree.parityHyperplane a 1
    set Lf := Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ S
    set Lf₀ := Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ S₀
    set Lf₁ := Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ S₁
    have hdisj : Disjoint Lf₀ Lf₁ := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      have e0 := (ParityTree.mem_parityHyperplane a 0 x).mp (Finset.mem_filter.mp h0).2.2
      have e1 := (ParityTree.mem_parityHyperplane a 1 x).mp (Finset.mem_filter.mp h1).2.2
      rw [e0] at e1; exact (by decide : (0 : ZMod 2) ≠ 1) e1
    have hunion : Lf₀ ∪ Lf₁ = Lf := by
      ext x
      simp only [Lf₀, Lf₁, Lf, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
      constructor
      · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      · intro hS
        rcases zmod2_eq_zero_or_one (dotProduct a x) with h | h
        · exact Or.inl ⟨hS, h⟩
        · exact Or.inr ⟨hS, h⟩
    have hbranch : ∀ (b : ZMod 2) (tb : ParityTree (Fin n) Bool),
        tb.depth + 1 ≤ (ParityTree.node a t₀ t₁).depth →
        (∀ x ∈ S ⊓ ParityTree.parityHyperplane a b, (ParityTree.node a t₀ t₁).eval x = tb.eval x) →
        (∀ (S' : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
          (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ S'),
            ((if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
              (4 / (t ^ 2 * (n : ℝ))) * (hammingBias n x ^ 2 - (n : ℝ) +
                2 * ((Module.finrank (ZMod 2) (orthSub S'.direction) + tb.depth : ℕ) : ℝ)))) +
            2 * (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => x ∈ S'),
              if tb.eval x = majFun n x then (0 : ℝ) else 1) ≥
          ((Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ S').card : ℝ)) →
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 =>
              x ∈ S ⊓ ParityTree.parityHyperplane a b),
            ((if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
              (4 / (t ^ 2 * (n : ℝ))) * (hammingBias n x ^ 2 - (n : ℝ) +
                2 * ((Module.finrank (ZMod 2) (orthSub S.direction) +
                  (ParityTree.node a t₀ t₁).depth : ℕ) : ℝ)))) +
          2 * (∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 =>
                x ∈ S ⊓ ParityTree.parityHyperplane a b),
              if (ParityTree.node a t₀ t₁).eval x = majFun n x then (0 : ℝ) else 1) ≥
        ((Finset.univ.filter fun x : Fin n → ZMod 2 =>
            x ∈ S ⊓ ParityTree.parityHyperplane a b).card : ℝ) := by
      intro b tb hdep hev ihb
      set Sb := S ⊓ ParityTree.parityHyperplane a b
      set Lfb := Finset.univ.filter fun x : Fin n → ZMod 2 => x ∈ Sb
      by_cases hneb : ∃ x, x ∈ Sb
      · obtain ⟨xb, hxbS, hxba⟩ := hneb
        have hdimb : Module.finrank (ZMod 2) (orthSub Sb.direction) ≤
            Module.finrank (ZMod 2) (orthSub S.direction) + 1 := by
          dsimp only [Sb]
          rw [AffineSubspace.direction_inf_of_mem hxbS hxba, direction_parityHyperplane hxba,
            orthSub_inf, orthSub_orthSub]
          have hle := Submodule.finrank_sup_add_finrank_inf_eq (orthSub S.direction)
            (Submodule.span (ZMod 2) {a})
          have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a}) ≤ 1 := by
            simpa using finrank_span_le_card (R := ZMod 2) ({a} : Set (Fin n → ZMod 2))
          omega
        have hih := ihb Sb
        have hsum_le :
            (∑ x ∈ Lfb, ((if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
              (4 / (t ^ 2 * (n : ℝ))) * (hammingBias n x ^ 2 - (n : ℝ) +
                2 * ((Module.finrank (ZMod 2) (orthSub Sb.direction) + tb.depth : ℕ) : ℝ)))) ≤
            (∑ x ∈ Lfb, ((if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
              (4 / (t ^ 2 * (n : ℝ))) * (hammingBias n x ^ 2 - (n : ℝ) +
                2 * ((Module.finrank (ZMod 2) (orthSub S.direction) +
                  (ParityTree.node a t₀ t₁).depth : ℕ) : ℝ)))) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hcast : ((Module.finrank (ZMod 2) (orthSub Sb.direction) + tb.depth : ℕ) : ℝ) ≤
              ((Module.finrank (ZMod 2) (orthSub S.direction) +
                (ParityTree.node a t₀ t₁).depth : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
          have hcoef : 0 ≤ 4 / (t ^ 2 * (n : ℝ)) := by positivity
          nlinarith
        have hev_sum :
            (∑ x ∈ Lfb, if (ParityTree.node a t₀ t₁).eval x = majFun n x then (0 : ℝ) else 1) =
              ∑ x ∈ Lfb, if tb.eval x = majFun n x then (0 : ℝ) else 1 :=
          Finset.sum_congr rfl fun x hx => by rw [hev x (Finset.mem_filter.mp hx).2]
        rw [hev_sum]; linarith
      · have hempty : Lfb = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx; exact hneb ⟨x, (Finset.mem_filter.mp hx).2⟩
        simp [Lfb, hempty]
    have hsub₀ := hbranch 0 t₀ (by simp [ParityTree.depth_node]) (fun x hx => by
      have hax := (ParityTree.mem_parityHyperplane a 0 x).mp hx.2
      simp [ParityTree.eval_node, hax]) (fun S' => ih₀ S')
    have hsub₁ := hbranch 1 t₁ (by simp [ParityTree.depth_node]) (fun x hx => by
      have hax1 := (ParityTree.mem_parityHyperplane a 1 x).mp hx.2
      have hax0 : dotProduct a x ≠ 0 := by rw [hax1]; decide
      simp [ParityTree.eval_node, hax0]) (fun S' => ih₁ S')
    have hcard_union : (Lf.card : ℝ) = (Lf₀.card : ℝ) + (Lf₁.card : ℝ) := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_union hdisj, hunion, hcard_union]
    dsimp only [Lf₀, Lf₁, S₀, S₁]
    linarith

/-- For any deterministic parity tree `T` of depth `d` on `Fin n → ZMod 2`, there exists a
leaf-level involution `u(L)` whose average squared bias on `P(L)` is at most `2 * d`, giving
`2 * errProb(T, 𝒰_n, MAJ_n) ≥ 1 - t - 1/√n - 8d/(t²n)`. -/
private theorem errProb_majFun_uniform_ge {n : ℕ} (hn : 1 ≤ n)
    (T : ParityTree (Fin n) Bool) (t : ℝ) (ht : 0 < t) :
    1 - (t + (Real.sqrt (n : ℝ))⁻¹ + 8 * (T.depth : ℝ) / (t ^ 2 * (n : ℝ))) ≤
      2 * T.errProb (uniformDist (Fin n)) (majFun n) := by
  classical
  have htop := errProb_majFun_subtree_ge hn ht T (⊤ : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
  have hfilt_top : (Finset.univ.filter fun x : Fin n → ZMod 2 =>
      x ∈ (⊤ : AffineSubspace (ZMod 2) (Fin n → ZMod 2))) = Finset.univ := by ext x; simp
  have hdim_top : Module.finrank (ZMod 2)
      (orthSub (⊤ : AffineSubspace (ZMod 2) (Fin n → ZMod 2)).direction) = 0 := by
    rw [AffineSubspace.direction_top, orthSub_top, finrank_bot]
  rw [hfilt_top, hdim_top, zero_add] at htop
  -- Divide by `2^n` and use `E[S(x)^2] = n`
  have hsum_S2 : ∑ x : Fin n → ZMod 2, hammingBias n x ^ 2 = (2 : ℝ) ^ n * (n : ℝ) := by
    have hexp : ∀ x : Fin n → ZMod 2,
        hammingBias n x ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n,
            zmod2Sign (dotProduct (Pi.single i (1 : ZMod 2) + Pi.single j 1) x) := by
      intro x
      rw [hammingBias, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, zmod2Sign_add]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : ∀ i : Fin n,
        (∑ x : Fin n → ZMod 2, ∑ j : Fin n,
            zmod2Sign (dotProduct (Pi.single i (1 : ZMod 2) + Pi.single j 1) x)) =
          ∑ j : Fin n, ∑ x : Fin n → ZMod 2,
            zmod2Sign (dotProduct (Pi.single i (1 : ZMod 2) + Pi.single j 1) x) :=
      fun i => Finset.sum_comm
    have hinner : ∀ i j : Fin n,
        (∑ x : Fin n → ZMod 2,
            zmod2Sign (dotProduct ((Pi.single i 1 : Fin n → ZMod 2) +
              (Pi.single j 1 : Fin n → ZMod 2)) x)) =
          if (Pi.single i 1 : Fin n → ZMod 2) + (Pi.single j 1 : Fin n → ZMod 2) = 0 then
            (2 : ℝ) ^ n else 0 := by
      intro i j
      have h := sum_zmod2Sign_eq
        ((Pi.single i 1 : Fin n → ZMod 2) + (Pi.single j 1 : Fin n → ZMod 2))
      rw [Fintype.card_fin] at h
      rw [← h]
    simp_rw [hswap, hinner]
    calc
      (∑ i : Fin n, ∑ j : Fin n,
          if (Pi.single i 1 : Fin n → ZMod 2) + (Pi.single j 1 : Fin n → ZMod 2) = 0 then
            (2 : ℝ) ^ n else 0)
        = ∑ i : Fin n, (2 : ℝ) ^ n := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [zmod2_add_self]
            · intro j _ hji
              have hne : (Pi.single i 1 : Fin n → ZMod 2) +
                  (Pi.single j 1 : Fin n → ZMod 2) ≠ 0 := by
                intro h0
                have hi := congr_fun h0 i
                simp [Pi.single_eq_of_ne (Ne.symm hji)] at hi
              simp [hne]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
      _ = (2 : ℝ) ^ n * (n : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hunif : ∀ x : Fin n → ZMod 2, (uniformDist (Fin n) x).toReal = ((2 : ℝ) ^ n)⁻¹ := by
    intro x
    rw [uniformDist_apply, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num [Fintype.card_fin]
  have hcard_univ : ((Finset.univ : Finset (Fin n → ZMod 2)).card : ℝ) = (2 : ℝ) ^ n := by
    simp [ZMod.card]
  have hprob_S :
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → ZMod 2,
          if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) ≤
        t + (Real.sqrt (n : ℝ))⁻¹ := by
    have hrew :
        ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → ZMod 2,
            if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) =
          ∑ x : Fin n → ZMod 2,
            if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then
              (uniformDist (Fin n) x).toReal
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hunif]; split_ifs <;> ring
    rw [hrew]
    exact uniform_prob_abs_hammingBias_le n hn t ht.le
  have herr_eq :
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → ZMod 2, if T.eval x = majFun n x then (0 : ℝ) else 1) =
        T.errProb (uniformDist (Fin n)) (majFun n) := by
    rw [ParityTree.errProb_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by rw [hunif]
  have hmid_eq :
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → ZMod 2,
          (4 / (t ^ 2 * (n : ℝ))) * (hammingBias n x ^ 2 - (n : ℝ) + 2 * (T.depth : ℝ))) =
        8 * (T.depth : ℝ) / (t ^ 2 * (n : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_S2,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_univ]
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hpow]
    ring
  rw [Finset.sum_add_distrib, hcard_univ] at htop
  have hscaled : 1 ≤
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → ZMod 2,
          if |hammingBias n x| ≤ t * Real.sqrt (n : ℝ) then (1 : ℝ) else 0) +
      ((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → ZMod 2,
          (4 / (t ^ 2 * (n : ℝ))) * (hammingBias n x ^ 2 - (n : ℝ) + 2 * (T.depth : ℝ))) +
      2 * (((2 : ℝ) ^ n)⁻¹ * (∑ x : Fin n → ZMod 2,
          if T.eval x = majFun n x then (0 : ℝ) else 1)) := by
    have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left htop hinv_pos.le
    have h1 : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  rw [hmid_eq, herr_eq] at hscaled
  linarith

/-- Uniform distributional complexity lower bound for Majority:
`D_{1/3}(MAJ_n, 𝒰_n) ≥ n / 4000` for all `n ≥ 144`. -/
theorem distComplexity_majFun_uniform_ge (n : ℕ) (hn : 144 ≤ n) :
    (n : ℝ) / 4000 ≤ (distComplexity (1 / 3) (majFun n) (uniformDist (Fin n)) : ℝ) := by
  obtain ⟨T, hTerr, hTdep⟩ := exists_errProb_le_depth_eq_distComplexity
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (majFun n) (uniformDist (Fin n))
  have hbound := errProb_majFun_uniform_ge (by omega) T (1 / 6) (by norm_num)
  have hsqrt : (12 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h144 : (12 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (144 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (12 : ℝ) = Real.sqrt ((12 : ℝ) ^ 2) := by rw [Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h144
  have hinv_sqrt : (Real.sqrt (n : ℝ))⁻¹ ≤ 1 / 12 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hsqrt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hT_ge : (n : ℝ) / 4000 ≤ (T.depth : ℝ) := by
    by_contra hlt
    push Not at hlt
    have h8 : 8 * (T.depth : ℝ) / ((1 / 6 : ℝ) ^ 2 * (n : ℝ)) < 288 / 4000 := by
      have hrew : 8 * (T.depth : ℝ) / ((1 / 6 : ℝ) ^ 2 * (n : ℝ)) =
          288 * (T.depth : ℝ) / (n : ℝ) := by ring
      rw [hrew, div_lt_div_iff₀ hn_pos (by norm_num)]; linarith
    linarith
  rw [hTdep] at hT_ge
  exact hT_ge

/-- Product-distributional complexity lower bound for Majority:
`D^×(MAJ_n) ≥ n / 4000` for ALL `n ≥ 1`. -/
theorem prodDistComplexity_majFun_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / 4000 ≤ (prodDistComplexity (1 / 3) (majFun n) : ℝ) := by
  by_cases h144 : 144 ≤ n
  · refine (distComplexity_majFun_uniform_ge n h144).trans ?_
    exact_mod_cast distComplexity_le_prodDistComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3) (majFun n)
      (isProductDist_uniformDist (Fin n))
  · have hn_le : (n : ℝ) / 4000 ≤ 1 := by
      have : (n : ℝ) ≤ 144 := by exact_mod_cast (show n ≤ 144 by omega)
      linarith
    set k : ℕ := (n + 1) / 2 - 1
    have hk_lt : k < n := by omega
    let p : Fin n → ℝ≥0 := fun i =>
      if (i : ℕ) < k then 1 else if (i : ℕ) = k then 1 / 2 else 0
    have hp : ∀ i : Fin n, p i ≤ 1 := fun i => by simp only [p]; split_ifs <;> norm_num
    let μ : PMF (Fin n → ZMod 2) := PMF.pi (fun i => bernoulliZMod2 (p i) (hp i))
    have hμ_prod : IsProductDist μ := ⟨fun i => bernoulliZMod2 (p i) (hp i), rfl⟩
    have hge1 : 1 ≤ distComplexity (1 / 3) (majFun n) μ := by
      obtain ⟨T, hTerr, hTdep⟩ := exists_errProb_le_depth_eq_distComplexity
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (majFun n) μ
      rw [← hTdep]
      by_contra hlt
      have hdep0 : T.depth = 0 := by omega
      cases T with
      | node _ _ _ => simp [ParityTree.depth_node] at hdep0
      | leaf b =>
        let xv : ZMod 2 → (Fin n → ZMod 2) := fun bit i =>
          if (i : ℕ) < k then 1 else if (i : ℕ) = k then bit else 0
        have hμ_xv : ∀ bit : ZMod 2, (μ (xv bit)).toReal = 1 / 2 := fun bit => by
          simp only [μ, PMF.pi_apply, ENNReal.toReal_prod]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨k, hk_lt⟩ : Fin n))]
          have h1 : (bernoulliZMod2 (p ⟨k, hk_lt⟩) (hp ⟨k, hk_lt⟩)
              (xv bit ⟨k, hk_lt⟩)).toReal = 1 / 2 := by
            have hpk : p ⟨k, hk_lt⟩ = 1 / 2 := by simp [p]
            have hxk : xv bit ⟨k, hk_lt⟩ = bit := by simp [xv]
            rw [hxk]
            rcases zmod2_eq_zero_or_one bit with rfl | rfl
            · rw [bernoulliZMod2_zero_toReal, hpk]; norm_num
            · rw [bernoulliZMod2_one_toReal, hpk]; norm_num
          have h2 : ∏ i ∈ Finset.univ.erase ⟨k, hk_lt⟩,
              (bernoulliZMod2 (p i) (hp i) (xv bit i)).toReal = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            have hne : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            by_cases hlt' : (i : ℕ) < k
            · have hxi : xv bit i = 1 := by simp [xv, hlt']
              have hpi : p i = 1 := by simp [p, hlt']
              rw [hxi, bernoulliZMod2_one_toReal, hpi]; norm_num
            · have hxi : xv bit i = 0 := by simp [xv, hlt', hne]
              have hpi : p i = 0 := by simp [p, hlt', hne]
              rw [hxi, bernoulliZMod2_zero_toReal, hpi]; norm_num
          rw [h1, h2, mul_one]
        have hcard_lt : ∀ m : ℕ, m ≤ n →
            (Finset.univ.filter fun i : Fin n => (i : ℕ) < m).card = m := fun m hm => by
          have hbij : (Finset.univ.filter fun i : Fin n => (i : ℕ) < m).card =
              (Finset.range m).card := by
            refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h; exact Fin.ext h
            · intro j hj
              have hjm := Finset.mem_range.mp hj
              exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
          rw [hbij, Finset.card_range]
        have hm0 : majFun n (xv 0) = false := by
          have hwt : (Finset.univ.filter fun i : Fin n => xv 0 i = 1) =
              Finset.univ.filter fun i : Fin n => (i : ℕ) < k := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, xv]
            by_cases h : (i : ℕ) < k
            · simp [h]
            · by_cases he : (i : ℕ) = k <;> simp [h, he]
          simp only [majFun, hwt, hcard_lt k (by omega), decide_eq_false_iff_not]; omega
        have hm1 : majFun n (xv 1) = true := by
          have hwt : (Finset.univ.filter fun i : Fin n => xv 1 i = 1) =
              Finset.univ.filter fun i : Fin n => (i : ℕ) < k + 1 := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, xv]
            by_cases h : (i : ℕ) < k
            · have h' : (i : ℕ) < k + 1 := by omega
              simp [h, h']
            · by_cases he : (i : ℕ) = k
              · have h' : (i : ℕ) < k + 1 := by omega
                simp [he]
              · have h' : ¬(i : ℕ) < k + 1 := by omega
                simp [h, he, h']
          simp only [majFun, hwt, hcard_lt (k + 1) (by omega), decide_eq_true_eq]; omega
        rw [ParityTree.errProb_eq_sum] at hTerr
        have hsingle : ∀ x : Fin n → ZMod 2,
            (μ x).toReal * (if b = majFun n x then (0 : ℝ) else 1) ≤ 1 / 3 := fun x =>
          (Finset.single_le_sum (f := fun y => (μ y).toReal *
              if (ParityTree.leaf b : ParityTree (Fin n) Bool).eval y = majFun n y
              then (0 : ℝ) else 1)
            (fun y _ => by split_ifs <;> positivity) (Finset.mem_univ x)).trans hTerr
        cases b
        · have h := hsingle (xv 1); rw [hμ_xv 1, hm1] at h; norm_num at h
        · have h := hsingle (xv 0); rw [hμ_xv 0, hm0] at h; norm_num at h
    have hprod_ge : 1 ≤ prodDistComplexity (1 / 3) (majFun n) :=
      hge1.trans (distComplexity_le_prodDistComplexity (by norm_num : (0 : ℝ) ≤ 1 / 3) (majFun n)
        hμ_prod)
    have hprod_r : (1 : ℝ) ≤ (prodDistComplexity (1 / 3) (majFun n) : ℝ) := by
      exact_mod_cast hprod_ge
    linarith

/-- **Lemma (`lemma:disc-vs-dprod`, Item 1)**: For every `n ≥ 1`, there exists an `n`-bit Boolean
function `f` (namely `majFun n`) with `disc(f) ≤ log₂(4n + 2) = O(log n)` while
`D^×(f) ≥ n / 4000 = Θ(n)` (and `D^×(f) ≤ n`). -/
theorem disc_vs_dprod_item1 (n : ℕ) (hn : 1 ≤ n) :
    ∃ f : (Fin n → ZMod 2) → Bool,
      disc f ≤ Real.logb 2 (4 * (n : ℝ) + 2) ∧
      (n : ℝ) / 4000 ≤ (prodDistComplexity (1 / 3) f : ℝ) ∧
      prodDistComplexity (1 / 3) f ≤ n :=
  ⟨majFun n, disc_majFun_le n hn, prodDistComplexity_majFun_ge n hn,
    by simpa [Fintype.card_fin] using
      prodDistComplexity_le_card (by norm_num : (0 : ℝ) ≤ 1 / 3) (majFun n)⟩

end Papers.arxiv_2412_06552
