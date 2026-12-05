module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira, "A Generalization of
   Varnavides's Theorem", arXiv:2405.09402, https://arxiv.org/abs/2405.09402. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09402.Benchmarks
public import Papers.arxiv_2405_09402.Defs

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Tactic.FinCases
import Papers.arxiv_2405_09402.AffineSampling

/-!
# Varnavides's Theorem for Three-Variable Invariant Equations

This file formalizes the positive resolution of the generalized Varnavides problem for all
homogeneous translation-invariant linear equations in three variables, together with the general
implication from the generalized Varnavides property to abundance of sparse equations and
specializations to three-term arithmetic progressions, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_09402.IsSparse.isAbundant_of_satisfiesGeneralizedVarnavides`: any sparse
  equation satisfying the generalized Varnavides property is abundant.
* `Papers.arxiv_2405_09402.turanThreshold_ne_top_three`: finiteness of `turanThreshold a ε` for
  every 3-variable invariant equation `a` and every `ε > 0`, deduced from the corners theorem over
  `ZMod p`.
* `Papers.arxiv_2405_09402.varnavides_supersatConst_ge_three`: quantitative supersaturation lower
  bound `1 / (2 * R_E(ε / (4 * A)) ^ 2) ≤ R*_E(ε)` for every 3-variable invariant equation via
  1-dimensional random affine sampling over prime fields.
* `Papers.arxiv_2405_09402.satisfiesGeneralizedVarnavides_three`: every 3-variable invariant
  equation satisfies `SatisfiesGeneralizedVarnavides`.
* `Papers.arxiv_2405_09402.turanThreshold_threeAPEq_ne_top`,
  `Papers.arxiv_2405_09402.satisfiesGeneralizedVarnavides_threeAPEq`: benchmark specializations
  to the 3-term arithmetic progression equation `x₀ + x₁ - 2 * x₂ = 0`.

## Source correspondence

* Section 1, Problem 1.2 and surrounding discussion (lines 256–271), and Section 2.1, proof of
  Varnavides's theorem for 3-variable invariant equations (lines 283–305) of Asaf Shapira,
  *A Generalization of Varnavides's Theorem*, `arXiv:2405.09402`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_09402

open scoped ENNReal Finset

/-! ### 1. Bridge from generalized Varnavides property to sparsity-implies-abundance -/

/-- Any sparse linear equation satisfying `SatisfiesGeneralizedVarnavides` is abundant: combining
`turanThreshold a δ ≤ δ ^ (-C)` with `1 / turanThreshold a (ε ^ c) ≤ supersatConst a ε` yields
`ε ^ (c * C) ≤ supersatConst a ε` for all sufficiently small `ε > 0`. -/
theorem IsSparse.isAbundant_of_satisfiesGeneralizedVarnavides {k : ℕ} {a : Fin k → ℤ}
    (hsparse : IsSparse a) (hvarn : SatisfiesGeneralizedVarnavides a) : IsAbundant a := by
  obtain ⟨C, ε₁, hε₁, hC⟩ := isSparse_iff.mp hsparse
  obtain ⟨c, hc, ε₂, hε₂, hv⟩ := satisfiesGeneralizedVarnavides_iff.mp hvarn
  let ε₀ : ℝ := min 1 (min ε₂ (ε₁ ^ (1 / c)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min zero_lt_one (lt_min hε₂ (Real.rpow_pos_of_pos hε₁ (1 / c)))
  refine isAbundant_iff.mpr ⟨c * C, ε₀, hε₀_pos, fun ε hε0 hε ↦ ?_⟩
  have hε_lt_2 : ε < ε₂ :=
    hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_3 : ε < ε₁ ^ (1 / c) :=
    hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_pos : 0 < ε ^ c := Real.rpow_pos_of_pos hε0 c
  have hδ_lt_ε₁ : ε ^ c < ε₁ := by
    have hrpow := Real.rpow_lt_rpow hε0.le hε_lt_3 hc
    rwa [← Real.rpow_mul hε₁.le, one_div_mul_cancel hc.ne', Real.rpow_one] at hrpow
  have hthr_le : turanThreshold a (ε ^ c) ≤ ENNReal.ofReal (ε ^ (-(c * C))) := by
    have h1 := hC (ε ^ c) hδ_pos hδ_lt_ε₁
    have hexp : (ε ^ c) ^ (-C) = ε ^ (-(c * C)) := by
      rw [← Real.rpow_mul hε0.le, mul_neg]
    rwa [hexp] at h1
  have hvarn_le := (hv ε hε0 hε_lt_2).2
  have hpos_neg : 0 < ε ^ (-(c * C)) := Real.rpow_pos_of_pos hε0 _
  have hinv_eq : (ε ^ (-(c * C)))⁻¹ = ε ^ (c * C) := by
    rw [Real.rpow_neg hε0.le, inv_inv]
  have henn : ENNReal.ofReal (ε ^ (c * C)) ≤ ENNReal.ofReal (supersatConst a ε) := by
    calc
      ENNReal.ofReal (ε ^ (c * C))
          = ENNReal.ofReal ((ε ^ (-(c * C)))⁻¹) := by rw [hinv_eq]
      _ = (ENNReal.ofReal (ε ^ (-(c * C))))⁻¹ := ENNReal.ofReal_inv_of_pos hpos_neg
      _ ≤ (turanThreshold a (ε ^ c))⁻¹ := ENNReal.inv_le_inv.mpr hthr_le
      _ = 1 / turanThreshold a (ε ^ c) := (one_div _).symm
      _ ≤ ENNReal.ofReal (supersatConst a ε) := hvarn_le
  have hpos_pos : 0 < ε ^ (c * C) := Real.rpow_pos_of_pos hε0 _
  have hsup_pos : 0 < supersatConst a ε := by
    by_contra! hnonpos
    rw [ENNReal.ofReal_of_nonpos hnonpos, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at henn
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff hsup_pos.le).mp henn

/-! ### 2. Roth finiteness of `turanThreshold` for 3-variable invariant equations -/

/-- If `a i ≠ 0` and `(∑ j, |a j|) < p`, then `(a i : ZMod p) ≠ 0`. -/
private lemma intCast_coeff_ne_zero_zmod {k p : ℕ} {a : Fin k → ℤ} (ha : ∀ i, a i ≠ 0)
    (hp : ∑ j : Fin k, (a j).natAbs < p) (i : Fin k) :
    (a i : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hdvd
  have hle_p : (p : ℤ) ≤ (a i).natAbs :=
    Int.le_of_dvd (Int.natCast_pos.mpr (Int.natAbs_pos.mpr (ha i))) (Int.dvd_natAbs.mpr hdvd)
  have hai_le : (a i).natAbs ≤ ∑ j : Fin k, (a j).natAbs :=
    Finset.single_le_sum (f := fun j : Fin k ↦ (a j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Every homogeneous invariant linear equation in three variables has finite Turán threshold
`turanThreshold a ε ≠ ⊤` for all `ε > 0`. -/
theorem turanThreshold_ne_top_three {a : Fin 3 → ℤ} (ha : IsInvariantEq a) {ε : ℝ}
    (hε : 0 < ε) :
    turanThreshold a ε ≠ ⊤ := by
  classical
  obtain ⟨ha_ne, ha_sum⟩ := isInvariantEq_iff.mp ha
  let A : ℕ := ∑ i : Fin 3, (a i).natAbs
  have hA2 : 2 ≤ A := two_le_sum_natAbs_of_ne_zero ⟨0, ha_ne 0⟩ ha_sum
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  let δ : ℝ := ε / (2 * (A : ℝ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let R : ℕ := max 1 (cornersTheoremBound δ)
  refine turanThreshold_ne_top_iff.mpr ⟨R, isTuranThreshold_iff.mpr ⟨le_max_left _ _, ?_⟩⟩
  intro n hn S hS hcard
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hcb_n : cornersTheoremBound δ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨p, hp_prime, hAn_lt_p, hp_le_2An⟩ :=
    exists_bertrand_prime_mul A n (by omega) hn1
  let _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have _ : NeZero p := ⟨hp_prime.ne_zero⟩
  have hnp : n < p := (Nat.le_mul_of_pos_left n (by omega)).trans_lt hAn_lt_p
  have hAp : A < p := (Nat.le_mul_of_pos_right A hn1).trans_lt hAn_lt_p
  have ha_p : ∀ i : Fin 3, (a i : ZMod p) ≠ 0 := intCast_coeff_ne_zero_zmod ha_ne hAp
  let Sbar : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hSbar_card : #Sbar = #S := card_image_natCast_of_subset_Icc hS hnp
  have hSbar_dense : δ * (p : ℝ) ≤ (#Sbar : ℝ) := by
    have hp_real : (p : ℝ) ≤ 2 * (A : ℝ) * (n : ℝ) := by exact_mod_cast hp_le_2An
    calc
      δ * (p : ℝ) ≤ (ε / (2 * (A : ℝ))) * (2 * (A : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hp_real hδ.le
      _ = ε * (n : ℝ) := by field_simp [hA_pos.ne']
      _ ≤ (#S : ℝ) := hcard
      _ = (#Sbar : ℝ) := by exact_mod_cast hSbar_card.symm
  let B : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun xy ↦ (a 1 : ZMod p) * xy.1 - (a 2 : ZMod p) * xy.2 ∈ Sbar
  have hB_card : #B = #Sbar * p := by
    have ha1 : (a 1 : ZMod p) ≠ 0 := ha_p 1
    have hbij : #(Sbar ×ˢ (Finset.univ : Finset (ZMod p))) = #B := by
      refine Finset.card_bij
        (fun sy _ ↦ ((a 1 : ZMod p)⁻¹ * (sy.1 + (a 2 : ZMod p) * sy.2), sy.2))
        (fun sy hsy ↦ ?_) (fun sy₁ _ sy₂ _ heq ↦ ?_) (fun xy hxy ↦ ?_)
      · rw [Finset.mem_product] at hsy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hmul : (a 1 : ZMod p) * ((a 1 : ZMod p)⁻¹ * (sy.1 + (a 2 : ZMod p) * sy.2)) -
            (a 2 : ZMod p) * sy.2 = sy.1 := by
          rw [← mul_assoc, mul_inv_cancel₀ ha1, one_mul, add_sub_cancel_right]
        rw [hmul]
        exact hsy.1
      · obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        have hmul := congr_arg ((a 1 : ZMod p) * ·) h1
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha1, one_mul, one_mul, h2] at hmul
        exact Prod.ext (add_right_cancel hmul) h2
      · rw [Finset.mem_filter] at hxy
        refine ⟨((a 1 : ZMod p) * xy.1 - (a 2 : ZMod p) * xy.2, xy.2),
          Finset.mem_product.mpr ⟨hxy.2, Finset.mem_univ _⟩, ?_⟩
        ext
        · dsimp only
          rw [sub_add_cancel, ← mul_assoc, inv_mul_cancel₀ ha1, one_mul]
        · rfl
    rw [← hbij, Finset.card_product, Finset.card_univ, ZMod.card p]
  have hG : cornersTheoremBound δ ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card p]
    exact hcb_n.trans hnp.le
  have hB_dense : δ * (Fintype.card (ZMod p) : ℝ) ^ 2 ≤ (#B : ℝ) := by
    rw [ZMod.card p, hB_card, Nat.cast_mul]
    calc
      δ * (p : ℝ) ^ 2 = (δ * (p : ℝ)) * (p : ℝ) := by ring
      _ ≤ (#Sbar : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hSbar_dense (Nat.cast_nonneg p)
  have hnot_cf := corners_theorem δ hδ hG B hB_dense
  change ¬ ∀ ⦃x₁ y₁ x₂ y₂ : ZMod p⦄,
    IsCorner (B : Set (ZMod p × ZMod p)) x₁ y₁ x₂ y₂ → x₁ = x₂ at hnot_cf
  push Not at hnot_cf
  obtain ⟨x₁, y₁, x₂, y₂, hcorner, hx₁x₂⟩ := hnot_cf
  rw [isCorner_iff] at hcorner
  obtain ⟨h11, h12, h21, hadd⟩ := hcorner
  rw [Finset.mem_coe, Finset.mem_filter] at h11 h12 h21
  let z : Fin 3 → ZMod p :=
    ![(a 1 : ZMod p) * x₁ - (a 2 : ZMod p) * y₁,
      (a 1 : ZMod p) * x₁ - (a 2 : ZMod p) * y₂,
      (a 1 : ZMod p) * x₂ - (a 2 : ZMod p) * y₁]
  have hz_mem : ∀ i : Fin 3, z i ∈ Sbar := fun i ↦ by
    fin_cases i <;> simp [z, h11.2, h12.2, h21.2]
  have ha_sum_p : (a 0 : ZMod p) + (a 1 : ZMod p) + (a 2 : ZMod p) = 0 := by
    have hcast := congr_arg (Int.cast : ℤ → ZMod p) ha_sum
    simpa [Fin.sum_univ_three, add_assoc] using hcast
  let d : ZMod p := x₂ - x₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hx₁x₂.symm
  have hy_diff : y₂ - y₁ = d := by dsimp [d]; linear_combination hadd
  have hz01 : z 0 ≠ z 1 := by
    intro heq
    have hsub : z 1 - z 0 = -(a 2 : ZMod p) * d := by
      calc
        z 1 - z 0 = -(a 2 : ZMod p) * (y₂ - y₁) := by dsimp [z]; ring
        _ = -(a 2 : ZMod p) * d := by rw [hy_diff]
    rw [heq, sub_self] at hsub
    exact mul_ne_zero (neg_ne_zero.mpr (ha_p 2)) hd_ne hsub.symm
  have hz02 : z 0 ≠ z 2 := by
    intro heq
    have hsub : z 2 - z 0 = (a 1 : ZMod p) * d := by dsimp [z, d]; ring
    rw [heq, sub_self] at hsub
    exact mul_ne_zero (ha_p 1) hd_ne hsub.symm
  have hz12 : z 1 ≠ z 2 := by
    intro heq
    have hsub : z 2 - z 1 = -(a 0 : ZMod p) * d := by
      calc
        z 2 - z 1 = (a 1 : ZMod p) * d + (a 2 : ZMod p) * (y₂ - y₁) := by dsimp [z, d]; ring
        _ = ((a 1 : ZMod p) + (a 2 : ZMod p)) * d := by rw [hy_diff]; ring
        _ = -(a 0 : ZMod p) * d := by linear_combination d * ha_sum_p
    rw [heq, sub_self] at hsub
    exact mul_ne_zero (neg_ne_zero.mpr (ha_p 0)) hd_ne hsub.symm
  have hz_inj : Function.Injective z := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hz01
    · exact absurd hij hz02
    · exact absurd hij.symm hz01
    · rfl
    · exact absurd hij hz12
    · exact absurd hij.symm hz02
    · exact absurd hij.symm hz12
    · rfl
  have hz_sol : ∑ i : Fin 3, (a i : ZMod p) * z i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [z]
    linear_combination ((a 1 : ZMod p) * x₁ - (a 2 : ZMod p) * y₁) * ha_sum_p -
      (a 1 : ZMod p) * (a 2 : ZMod p) * hadd
  choose u hu_mem hu_eq using fun i ↦ Finset.mem_image.mp (hz_mem i)
  refine hasDistinctSolution_iff.mpr ⟨u, hu_mem, isDistinctSolution_iff.mpr ⟨?_, ?_⟩⟩
  · intro i j hij
    exact hz_inj (by rw [← hu_eq i, ← hu_eq j, hij])
  · rw [isSolution_iff,
      ← zmod_linear_eq_iff_int_of_mem_Icc a (fun i ↦ hS (hu_mem i)) hAn_lt_p]
    simpa [hu_eq] using hz_sol

/-! ### 3. Quantitative Varnavides theorem via 1-dimensional affine sampling -/

/-- Quantitative Varnavides lower bound for homogeneous invariant linear equations in three
variables: for `0 < ε ≤ 1` and `A = ∑ i, |a i|`,
`1 / (2 * R_E(ε / (4 * A)) ^ 2) ≤ R*_E(ε)`. -/
theorem varnavides_supersatConst_ge_three {a : Fin 3 → ℤ} (ha : IsInvariantEq a) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 / (2 * (turanThreshold a (ε / (4 * (∑ i : Fin 3, (a i).natAbs : ℕ)))) ^ 2) ≤
      ENNReal.ofReal (supersatConst a ε) := by
  classical
  obtain ⟨ha_ne, ha_sum⟩ := isInvariantEq_iff.mp ha
  let A : ℕ := ∑ i : Fin 3, (a i).natAbs
  have hA2 : 2 ≤ A := two_le_sum_natAbs_of_ne_zero ⟨0, ha_ne 0⟩ ha_sum
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  let ε_tilde : ℝ := ε / (2 * (A : ℝ))
  have hε_tilde_pos : 0 < ε_tilde := div_pos hε0 (by positivity)
  have hhalf_eq : ε_tilde / 2 = ε / (4 * (A : ℝ)) := by dsimp [ε_tilde]; ring
  have hhalf_pos : 0 < ε_tilde / 2 := half_pos hε_tilde_pos
  have hhalf_le_one : ε_tilde / 2 ≤ 1 := by
    rw [hhalf_eq]
    refine div_le_one_of_le₀ ?_ (by positivity)
    have hA_ge : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    linarith
  obtain ⟨R₀, hR₀_eq, hR₀_least⟩ :=
    exists_isLeast_of_turanThreshold_ne_top
      (turanThreshold_ne_top_three ha (hhalf_eq ▸ hhalf_pos))
  have hR₀_T : IsTuranThreshold a (ε_tilde / 2) R₀ := by
    simpa [hhalf_eq] using hR₀_least.1
  have hR₀_pos : 1 ≤ R₀ := (isTuranThreshold_iff.mp hR₀_T).1
  have hR₀_gt : 4 / ε_tilde < (R₀ : ℝ) := by
    have hlt := div_lt_turanThreshold a (by decide : 2 ≤ 3) hhalf_pos hhalf_le_one
    rw [hhalf_eq, hR₀_eq, ← ENNReal.ofReal_natCast R₀] at hlt
    have hreal := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    have hdiv_eq : ((3 - 1 : ℕ) : ℝ) / (ε_tilde / 2) = 4 / ε_tilde := by norm_num; ring
    rwa [← hhalf_eq, hdiv_eq] at hreal
  let R : ℕ := 2 * R₀
  have hR1 : 1 ≤ R := by omega
  have hR_T : IsTuranThreshold a (ε_tilde / 2) R := hR₀_T.mono_nat (by omega)
  have hR_ge_8 : 8 / ε_tilde ≤ (R : ℝ) := by
    have hR_cast : (R : ℝ) = 2 * (R₀ : ℝ) := by push_cast [R]; ring
    have h8 : 8 / ε_tilde = 2 * (4 / ε_tilde) := by ring
    linarith
  have hsup : 1 / (2 * (R₀ : ℝ) ^ 2) ≤ supersatConst a ε := by
    refine le_supersatConst_of_eventually_ge ⟨0, ha_ne 0⟩ hε1 tendsto_const_nhds (N₀ := R)
      fun n hn S hS hcard ↦ ?_
    have hn1 : 1 ≤ n := hR1.trans hn
    obtain ⟨p, hp_prime, hAn_lt_p, hp_le_2An⟩ :=
      exists_bertrand_prime_mul A n (by omega) hn1
    let _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
    have _ : NeZero p := ⟨hp_prime.ne_zero⟩
    have hnp : n < p := (Nat.lt_mul_iff_one_lt_left (by omega)).mpr (by omega) |>.trans hAn_lt_p
    have hRp : R < p := hn.trans_lt hnp
    let Sbar : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
    have hSbar_card : #Sbar = #S := card_image_natCast_of_subset_Icc hS hnp
    have hSbar_dense : ε_tilde * (p : ℝ) ≤ (#Sbar : ℝ) := by
      have hp_real : (p : ℝ) ≤ 2 * (A : ℝ) * (n : ℝ) := by exact_mod_cast hp_le_2An
      calc
        ε_tilde * (p : ℝ) ≤ (ε / (2 * (A : ℝ))) * (2 * (A : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hp_real hε_tilde_pos.le
        _ = ε * (n : ℝ) := by field_simp [hA_pos.ne']
        _ ≤ (#S : ℝ) := hcard
        _ = (#Sbar : ℝ) := by exact_mod_cast hSbar_card.symm
    let X : Finset (Fin 1 → ℕ) := boxFinset 1 R
    have hX_mem : ∀ x ∈ X, ∀ i, x i ∈ Finset.Icc 1 R := fun x hx ↦ mem_boxFinset.mp hx
    have hX_card : 8 / ε_tilde ≤ (#X : ℝ) := by simpa [X] using hR_ge_8
    have hgood_ge : p ^ 2 ≤ 2 * #(goodAffineFinset Sbar X ε_tilde) :=
      (card_goodAffineFinset_ge_half (by decide : 1 ≤ 1) hRp.le hX_mem hε_tilde_pos
        hSbar_dense hX_card).2
    let D : Finset (Fin 3 → ℕ) := distinctSolutionFinset a (Finset.Icc 1 R)
    let ZSol : Finset (Fin 3 → ZMod p) :=
      (Fintype.piFinset fun _ : Fin 3 ↦ Sbar).filter
        fun y : Fin 3 → ZMod p ↦ ∑ j : Fin 3, (a j : ZMod p) * y j = 0
    let fib (u : Fin 3 → ℕ) (s : Fin 3 → ZMod p) : Finset (Fin 2 → ZMod p) :=
      Finset.univ.filter fun b : Fin 2 → ZMod p ↦
        evalAffine b (fun _ ↦ u 0) = s 0 ∧
        evalAffine b (fun _ ↦ u 1) = s 1 ∧
        evalAffine b (fun _ ↦ u 2) = s 2
    have hcover : goodAffineFinset Sbar X ε_tilde ⊆
        D.biUnion fun u ↦ ZSol.biUnion fun s ↦ fib u s := by
      intro b hb
      have hb_dense : (ε_tilde / 2) * (R : ℝ) ≤ (#(affinePreimage Sbar X b) : ℝ) := by
        simpa [X] using mem_goodAffineFinset.mp hb
      let proj0 : (Fin 1 → ℕ) → ℕ := fun x ↦ x 0
      have hinj0 : Function.Injective proj0 := fun x y hxy ↦
        funext fun i ↦ by fin_cases i; exact hxy
      let Pb : Finset ℕ := (affinePreimage Sbar X b).image proj0
      have hPb_sub : Pb ⊆ Finset.Icc 1 R := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
        exact mem_boxFinset.mp (mem_affinePreimage.mp hx).1 0
      have hPb_card : (ε_tilde / 2) * (R : ℝ) ≤ (#Pb : ℝ) := by
        rwa [Finset.card_image_of_injective _ hinj0]
      obtain ⟨u, hu_Pb, hu_dist⟩ :=
        hasDistinctSolution_iff.mp ((isTuranThreshold_iff.mp hR_T).2 R le_rfl Pb hPb_sub hPb_card)
      have hu_D : u ∈ D :=
        mem_distinctSolutionFinset.mpr ⟨fun j ↦ hPb_sub (hu_Pb j), hu_dist⟩
      have hu_eval_mem : ∀ j : Fin 3, evalAffine b (fun _ ↦ u j) ∈ Sbar := by
        intro j
        rcases Finset.mem_image.mp (hu_Pb j) with ⟨x, hx, hx0⟩
        have hxeq : x = fun _ : Fin 1 ↦ u j := funext fun i ↦ by fin_cases i; exact hx0
        rw [← hxeq]
        exact (mem_affinePreimage.mp hx).2
      let s : Fin 3 → ZMod p := fun j ↦ evalAffine b (fun _ ↦ u j)
      have hs_ZSol : s ∈ ZSol := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hu_eval_mem, ?_⟩
        have hu_sol := isSolution_iff.mp (isDistinctSolution_iff.mp hu_dist).2
        exact sum_mul_evalAffine_eq_zero ha_sum (fun _ ↦ hu_sol) b
      exact Finset.mem_biUnion.mpr ⟨u, hu_D,
        Finset.mem_biUnion.mpr ⟨s, hs_ZSol, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          rfl, rfl, rfl⟩⟩⟩
    have hfib_le : ∀ u ∈ D, ∀ s ∈ ZSol, #(fib u s) ≤ 1 := by
      intro u hu s _hs
      obtain ⟨hu_Icc, hu_dist⟩ := mem_distinctSolutionFinset.mp hu
      obtain ⟨hu_inj, -⟩ := isDistinctSolution_iff.mp hu_dist
      have hne01 : (fun _ : Fin 1 ↦ u 0) ≠ (fun _ : Fin 1 ↦ u 1) := by
        intro hfun
        have hu01 : u 0 = u 1 := congr_fun hfun 0
        exact absurd (hu_inj hu01) (by decide)
      exact card_affine_fiber_one_le_one (hu_Icc 0) (hu_Icc 1) hne01 hRp (s 0) (s 1) (s 2)
    have hZSol_card : #ZSol = solutionCount a S := by
      have hz := (card_zmod_solutions_eq_int_solutions a hS hnp hAn_lt_p).1
      have hfin_eq : ((Fintype.piFinset fun _ : Fin 3 ↦ S).filter
          fun x : Fin 3 → ℕ ↦ ∑ i : Fin 3, a i * (x i : ℤ) = 0) = solutionFinset a S := by
        ext x
        rw [Finset.mem_filter, Fintype.mem_piFinset, mem_solutionFinset, isSolution_iff]
      rw [hfin_eq, ← solutionCount_def] at hz
      exact hz
    have hD_card : #D ≤ R ^ 2 := by
      calc
        #D = distinctSolutionCount a (Finset.Icc 1 R) := (distinctSolutionCount_def _ _).symm
        _ ≤ solutionCount a (Finset.Icc 1 R) := distinctSolutionCount_le_solutionCount _ _
        _ ≤ (#(Finset.Icc 1 R)) ^ (3 - 1) := solutionCount_le_card_pow_pred ⟨0, ha_ne 0⟩ _
        _ = R ^ 2 := by simp
    have hgood_le : #(goodAffineFinset Sbar X ε_tilde) ≤ R ^ 2 * solutionCount a S := by
      calc
        #(goodAffineFinset Sbar X ε_tilde)
            ≤ #(D.biUnion fun u ↦ ZSol.biUnion fun s ↦ fib u s) := Finset.card_le_card hcover
        _ ≤ ∑ u ∈ D, #(ZSol.biUnion fun s ↦ fib u s) := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ D, ∑ s ∈ ZSol, #(fib u s) :=
            Finset.sum_le_sum fun u _ ↦ Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ D, ∑ _s ∈ ZSol, 1 :=
            Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun s hs ↦ hfib_le u hu s hs
        _ = #D * #ZSol := by simp
        _ ≤ R ^ 2 * solutionCount a S := by rw [hZSol_card]; exact Nat.mul_le_mul_right _ hD_card
    have h4n_le_p2 : 4 * n ^ 2 ≤ p ^ 2 := by
      have h2n_le_p : 2 * n ≤ p := by
        calc
          2 * n ≤ A * n := Nat.mul_le_mul_right n hA2
          _ ≤ p := hAn_lt_p.le
      calc
        4 * n ^ 2 = (2 * n) ^ 2 := by ring
        _ ≤ p ^ 2 := Nat.pow_le_pow_left h2n_le_p 2
    have hnat_bound : n ^ 2 ≤ 2 * R₀ ^ 2 * solutionCount a S := by
      have h1 : 4 * n ^ 2 ≤ 2 * (R ^ 2 * solutionCount a S) :=
        h4n_le_p2.trans (hgood_ge.trans (Nat.mul_le_mul_left 2 hgood_le))
      have h2 : 2 * (R ^ 2 * solutionCount a S) = 4 * (2 * R₀ ^ 2 * solutionCount a S) := by
        dsimp [R]; ring
      omega
    have hreal_bound : (n : ℝ) ^ 2 ≤ 2 * (R₀ : ℝ) ^ 2 * (solutionCount a S : ℝ) := by
      exact_mod_cast hnat_bound
    have hdenom_pos : (0 : ℝ) < 2 * (R₀ : ℝ) ^ 2 := by positivity
    rw [sub_zero, one_div_mul_eq_div, div_le_iff₀' hdenom_pos]
    exact hreal_bound
  have hcast_A : (4 * (∑ i : Fin 3, (a i).natAbs : ℕ) : ℝ) = 4 * (A : ℝ) := by push_cast [A]; rfl
  rw [hcast_A, hR₀_eq]
  have hdenom_enn : (2 : ℝ≥0∞) * (R₀ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (2 * (R₀ : ℝ) ^ 2) := by
    have hnat : ((2 * R₀ ^ 2 : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) * (R₀ : ℝ≥0∞) ^ 2 := by push_cast; ring
    rw [← hnat, ← ENNReal.ofReal_natCast (2 * R₀ ^ 2)]
    congr 1
    push_cast
    ring
  rw [hdenom_enn, one_div, ← ENNReal.ofReal_inv_of_pos (by positivity), ← one_div]
  exact ENNReal.ofReal_le_ofReal hsup

/-! ### 4. Three-fold base-encoding lower bound and generalized Varnavides for `k = 3` -/

/-- If `a : Fin 3 → ℤ` is an invariant equation and `B : Finset ℕ` avoids distinct solutions to
`a`, then every solution to `a` in `B^3` has all three coordinates equal. -/
private lemma eq_of_isSolution_of_not_hasDistinctSolution_three {a : Fin 3 → ℤ}
    (ha : IsInvariantEq a) {B : Finset ℕ} (havoid : ¬ HasDistinctSolution a B)
    {u : Fin 3 → ℕ} (huB : ∀ j, u j ∈ B) (hsol : IsSolution a u) :
    u 0 = u 1 ∧ u 1 = u 2 := by
  obtain ⟨ha_ne, ha_sum⟩ := isInvariantEq_iff.mp ha
  have hsum3 : a 0 + a 1 + a 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using ha_sum
  have hsol3 : a 0 * (u 0 : ℤ) + a 1 * (u 1 : ℤ) + a 2 * (u 2 : ℤ) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using isSolution_iff.mp hsol
  have hnot_inj : ¬ Function.Injective u := fun hinj ↦
    havoid (hasDistinctSolution_iff.mpr ⟨u, huB, isDistinctSolution_iff.mpr ⟨hinj, hsol⟩⟩)
  have hpair : u 0 = u 1 ∨ u 0 = u 2 ∨ u 1 = u 2 := by
    by_contra! hne
    obtain ⟨h01, h02, h12⟩ := hne
    refine hnot_inj fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij.symm h01
    · rfl
    · exact absurd hij h12
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
    · rfl
  rcases hpair with h01 | h02 | h12
  · refine ⟨h01, ?_⟩
    have hmul : a 2 * ((u 2 : ℤ) - (u 1 : ℤ)) = 0 := by
      rw [h01] at hsol3
      linear_combination hsol3 - (u 1 : ℤ) * hsum3
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ha_ne 2))
    exact Int.ofNat.inj heq.symm
  · have hmul : a 1 * ((u 1 : ℤ) - (u 0 : ℤ)) = 0 := by
      rw [← h02] at hsol3
      linear_combination hsol3 - (u 0 : ℤ) * hsum3
    have heq01 : u 0 = u 1 :=
      Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ha_ne 1))).symm
    exact ⟨heq01, heq01.symm.trans h02⟩
  · refine ⟨?_, h12⟩
    have hmul : a 0 * ((u 0 : ℤ) - (u 1 : ℤ)) = 0 := by
      rw [← h12] at hsol3
      linear_combination hsol3 - (u 1 : ℤ) * hsum3
    exact Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ha_ne 0)))

/-- Three-fold base-`A * m` avoiding-set product lower bound: for any 3-variable invariant equation
`a` with `A = ∑ i, |a i|` and any `0 < δ ≤ 1`,
`2 * turanThreshold a δ ^ 2 ≤ turanThreshold a ((δ / A) ^ 3)`. -/
private lemma two_mul_sq_turanThreshold_le_three {a : Fin 3 → ℤ} (ha : IsInvariantEq a)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * (turanThreshold a δ) ^ 2 ≤
      turanThreshold a ((δ / (∑ i : Fin 3, (a i).natAbs : ℕ)) ^ 3) := by
  classical
  obtain ⟨ha_ne, ha_sum⟩ := isInvariantEq_iff.mp ha
  let A : ℕ := ∑ i : Fin 3, (a i).natAbs
  have hA2 : 2 ≤ A := two_le_sum_natAbs_of_ne_zero ⟨0, ha_ne 0⟩ ha_sum
  obtain ⟨R₀, hR₀_eq, hR₀_least⟩ :=
    exists_isLeast_of_turanThreshold_ne_top (turanThreshold_ne_top_three ha hδ0)
  have hR₀_pos : 1 ≤ R₀ := (isTuranThreshold_iff.mp hR₀_least.1).1
  have hR₀3 : 3 ≤ R₀ := by
    have hlt := div_lt_turanThreshold a (by decide : 2 ≤ 3) hδ0 hδ1
    rw [hR₀_eq, ← ENNReal.ofReal_natCast R₀] at hlt
    have hreal := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    have h2_le : (2 : ℝ) ≤ ((3 - 1 : ℕ) : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      norm_num
      linarith
    have h2_lt : (2 : ℝ) < (R₀ : ℝ) := h2_le.trans_lt hreal
    have hnat : 2 < R₀ := by exact_mod_cast h2_lt
    omega
  let m : ℕ := R₀ - 1
  have hm2 : 2 ≤ m := by omega
  have hnot_m : ¬ IsTuranThreshold a δ m := fun hmT ↦
    (by omega : ¬ R₀ ≤ m) (hR₀_least.2 hmT)
  rw [isTuranThreshold_iff] at hnot_m
  push Not at hnot_m
  obtain ⟨n, hmn, B, hB_sub, hB_dense, hB_avoid⟩ := hnot_m (by omega)
  have hnm : n = m := by
    have hn_lt : n < R₀ := by
      by_contra! hge
      exact hB_avoid ((isTuranThreshold_iff.mp hR₀_least.1).2 n hge B hB_sub hB_dense)
    omega
  subst hnm
  let P : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 ↦ B
  have hP_box : ∀ x ∈ P, x ∈ boxFinset 3 m := fun x hx ↦
    mem_boxFinset.mpr fun i ↦ hB_sub (Fintype.mem_piFinset.mp hx i)
  let M : ℕ := (A * m) ^ 3
  let S₃ : Finset ℕ := P.image (baseEncode (A * m))
  have hm_le_Am : m ≤ A * m := Nat.le_mul_of_pos_left m (by omega)
  have hS₃_sub : S₃ ⊆ Finset.Icc 1 M := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact baseEncode_mem_Icc (by omega) hm_le_Am (hP_box x hx)
  have hS₃_card : #S₃ = #B ^ 3 := by
    rw [Finset.card_image_of_injOn
      ((baseEncode_injOn_boxFinset (by omega) hm_le_Am).mono hP_box)]
    simp [P]
  have hS₃_dense : ((δ / (A : ℝ)) ^ 3) * (M : ℝ) ≤ (#S₃ : ℝ) := by
    have hA_ne : (A : ℝ) ≠ 0 := by positivity
    have hM_cast : (M : ℝ) = ((A : ℝ) * (m : ℝ)) ^ 3 := by push_cast [M]; ring
    rw [hM_cast, hS₃_card, Nat.cast_pow]
    calc
      ((δ / (A : ℝ)) ^ 3) * (((A : ℝ) * (m : ℝ)) ^ 3)
          = (δ * (m : ℝ)) ^ 3 := by field_simp [hA_ne]
      _ ≤ (#B : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hB_dense 3
  have hS₃_avoid : ¬ HasDistinctSolution a S₃ := by
    intro hdist
    obtain ⟨z, hz_mem, hz_dist⟩ := hasDistinctSolution_iff.mp hdist
    obtain ⟨hz_inj, hz_sol⟩ := isDistinctSolution_iff.mp hz_dist
    choose x hxP hxz using fun j ↦ Finset.mem_image.mp (hz_mem j)
    have henc_zero : ∑ j : Fin 3, a j * (baseEncode (A * m) (x j) : ℤ) = 0 := by
      rw [← isSolution_iff.mp hz_sol]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hxz j]
    have hcoord := (sum_mul_baseEncode_eq_zero_iff ha_sum (by omega : 1 ≤ A) (by omega : 1 ≤ m)
      (fun j ↦ hP_box (x j) (hxP j))).mp henc_zero
    have hx01 : x 0 = x 1 := by
      ext i
      exact (eq_of_isSolution_of_not_hasDistinctSolution_three ha hB_avoid
        (fun j ↦ Fintype.mem_piFinset.mp (hxP j) i) (isSolution_iff.mpr (hcoord i))).1
    have hz01 : z 0 = z 1 := by rw [← hxz 0, ← hxz 1, hx01]
    exact absurd (hz_inj hz01) (by decide)
  have hM_succ_le : ((M + 1 : ℕ) : ℝ≥0∞) ≤ turanThreshold a ((δ / (A : ℝ)) ^ 3) := by
    rw [turanThreshold_def]
    refine le_iInf₂ fun R hR ↦ ?_
    suffices hRM : M + 1 ≤ R by exact_mod_cast hRM
    by_contra! hlt
    exact hS₃_avoid ((isTuranThreshold_iff.mp hR).2 M (Nat.lt_succ_iff.mp hlt) S₃ hS₃_sub hS₃_dense)
  have h2R₀_le : 2 * R₀ ^ 2 ≤ M + 1 := by
    have hR₀_eq_m : R₀ = m + 1 := (Nat.sub_add_cancel hR₀_pos).symm
    have hm3 : 2 * m ^ 2 ≤ m ^ 3 := by
      calc
        2 * m ^ 2 ≤ m * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hm2
        _ = m ^ 3 := by ring
    have hcube_m : 2 * (m + 1) ^ 2 ≤ (2 * m) ^ 3 := by nlinarith [hm3]
    have hcube_Am : (2 * m) ^ 3 ≤ (A * m) ^ 3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right m hA2) 3
    rw [hR₀_eq_m]
    exact (hcube_m.trans hcube_Am).trans (Nat.le_succ M)
  have hcast_A : ((∑ i : Fin 3, (a i).natAbs : ℕ) : ℝ) = (A : ℝ) := rfl
  rw [hcast_A, hR₀_eq]
  calc
    2 * (R₀ : ℝ≥0∞) ^ 2 = ((2 * R₀ ^ 2 : ℕ) : ℝ≥0∞) := by push_cast; ring
    _ ≤ ((M + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast h2R₀_le
    _ ≤ turanThreshold a ((δ / (A : ℝ)) ^ 3) := hM_succ_le

/-- Every homogeneous invariant linear equation in three variables satisfies
`SatisfiesGeneralizedVarnavides`. -/
theorem satisfiesGeneralizedVarnavides_three {a : Fin 3 → ℤ} (ha : IsInvariantEq a) :
    SatisfiesGeneralizedVarnavides a := by
  obtain ⟨ha_ne, ha_sum⟩ := isInvariantEq_iff.mp ha
  let A : ℕ := ∑ i : Fin 3, (a i).natAbs
  have hA2 : 2 ≤ A := two_le_sum_natAbs_of_ne_zero ⟨0, ha_ne 0⟩ ha_sum
  have hA_pos : (0 : ℝ) < (A : ℝ) := by positivity
  let K : ℝ := (4 * (A : ℝ) ^ 2) ^ 3
  have hK_pos : 0 < K := by positivity
  let ε₀ : ℝ := min 1 (1 / K)
  refine satisfiesGeneralizedVarnavides_iff.mpr
    ⟨4, by norm_num, ε₀, lt_min zero_lt_one (one_div_pos.mpr hK_pos), fun ε hε0 hε ↦ ?_⟩
  have hε1 : ε ≤ 1 := (hε.trans_le (min_le_left _ _)).le
  have hε_le_invK : ε ≤ 1 / K := (hε.trans_le (min_le_right _ _)).le
  have hε4_pos : 0 < ε ^ (4 : ℝ) := Real.rpow_pos_of_pos hε0 4
  refine ⟨turanThreshold_ne_top_three ha hε4_pos, ?_⟩
  let δ : ℝ := ε / (4 * (A : ℝ))
  have hδ0 : 0 < δ := div_pos hε0 (by positivity)
  have hδ1 : δ ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    have hA_ge : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
    linarith
  have hpow_le : ε ^ (4 : ℝ) ≤ (δ / (A : ℝ)) ^ 3 := by
    have hε4_eq : ε ^ (4 : ℝ) = ε ^ 3 * ε := by
      have : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
      ring
    have hrhs_eq : (δ / (A : ℝ)) ^ 3 = ε ^ 3 * (1 / K) := by
      dsimp [δ, K]
      field_simp [hA_pos.ne']
    rw [hε4_eq, hrhs_eq]
    exact mul_le_mul_of_nonneg_left hε_le_invK (pow_nonneg hε0.le 3)
  have hanti : turanThreshold a ((δ / (A : ℝ)) ^ 3) ≤ turanThreshold a (ε ^ (4 : ℝ)) :=
    antitone_turanThreshold a hpow_le
  have hprod : 2 * (turanThreshold a δ) ^ 2 ≤ turanThreshold a ((δ / (A : ℝ)) ^ 3) :=
    two_mul_sq_turanThreshold_le_three ha hδ0 hδ1
  have hinv_le : 1 / turanThreshold a (ε ^ (4 : ℝ)) ≤ 1 / (2 * (turanThreshold a δ) ^ 2) := by
    rw [one_div, one_div]
    exact ENNReal.inv_le_inv.mpr (hprod.trans hanti)
  exact hinv_le.trans (varnavides_supersatConst_ge_three ha hε0 hε1)

/-! ### 5. Benchmark specializations to `threeAPEq` -/

/-- Roth's theorem in Turán-threshold form: `turanThreshold threeAPEq ε ≠ ⊤` for every `ε > 0`. -/
theorem turanThreshold_threeAPEq_ne_top {ε : ℝ} (hε : 0 < ε) :
    turanThreshold threeAPEq ε ≠ ⊤ :=
  turanThreshold_ne_top_three isInvariantEq_threeAPEq hε

/-- Varnavides's theorem for three-term arithmetic progressions: `threeAPEq` satisfies
`SatisfiesGeneralizedVarnavides`. -/
theorem satisfiesGeneralizedVarnavides_threeAPEq :
    SatisfiesGeneralizedVarnavides threeAPEq :=
  satisfiesGeneralizedVarnavides_three isInvariantEq_threeAPEq

end Papers.arxiv_2405_09402
