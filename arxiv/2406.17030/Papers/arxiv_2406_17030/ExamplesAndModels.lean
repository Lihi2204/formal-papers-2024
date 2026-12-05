/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Shiu, Flavio Tonioni, Hung V. Tran,
   "Analytic bounds on late-time axion-scalar cosmologies", arXiv:2406.17030 (v1),
   https://arxiv.org/abs/2406.17030. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2406_17030.Alignment
public import Papers.arxiv_2406_17030.Antialignment
public import Papers.arxiv_2406_17030.Defs
public import Papers.arxiv_2406_17030.MisalignmentAndCritical
public import Papers.arxiv_2406_17030.PhysicalBridge
public import Papers.arxiv_2406_17030.PrelimAndReparam

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Truncation Invariance, Geometric Witnesses, Cosmological Examples, and String Couplings

Formalizes the geometric hyperplane-truncation invariance, TikZ parameter-space witnesses,
axion-potential suppression bound, cosmological examples, and string-theoretic coupling
derivations from Shiu–Tonioni–Tran (`arXiv:2406.17030v1`), all verified under standard Lean
axioms.

## Main declarations

* `minimalFaceIndices`, `minimalFaceCouplings`, `chMinimal_minimalFaceCouplings`,
  `truncation_flrwEps_invariance`, `truncation_antialignment_invariance`: minimal-face truncation
  invariance of late-time antialignment attractors.
* `fig1Gamma`, `fig1Lam`, `fig1_chMinimal_and_antialignment`, `fig1_scaled_flrwEps_tendsto`,
  `fig2Gamma`, `fig2_chMinimal`, `fig3Gamma`, `fig3Lam`, `fig3_dual_and_alignUpperVec`,
  `fig3_flrwEps_bound`, `fig4Lam`, `fig4_dual_vecs`, `nonorthWitnessGamma`,
  `nonorthWitnessLam`, `nonorthWitness_flrwEps_bound`: explicit coupling witnesses.
* `potentialWithAxions`, `axionWithPotentialKG`, `potentialWithAxions_exp_suppression`:
  exponential suppression when axions enter the scalar potential.
* `lowDim_antialignment_le`, `lowDim_antialignment_lt_autW`, `lowDim_antialignment_large`,
  `lowDim_alignment_threshold_iff`, `lowDim_alignment_tendsto`, `lowDim_alignment_limsup`,
  `lowDim_nongeodesic_scaling_iff`: 4D single-scalar / single-axion phase-space analysis.
* `diagCoupling`, `diagInv`, `flrwEps_assisted_upper`, `flrwEps_assisted_sandwich`,
  `stuChiralField`, `stu_kahler_potential_identity`, `stu_kahler_kinetic_identity`,
  `stu_kahler_flrwEps_bound`: diagonal assisted inflation and 4D `N = 1` Kähler STU-models.
* `toyRotMatrix`, `toyGammaOrig`, `toyLamOrig`, `toyModel_rotated_couplings`,
  `tendsto_flrwEps_toyModel`: 6D type-IIA `H_3`-flux toy model under `SO(2)` rotation.
* `susy_kahler_kinetic_identity`, `iibRotMatrix`, `iibRotMatrix_coupling_maps`,
  `ftheory_cy4_kahler_kinetic_identity`, `rr_axion_exponent_identity`, `rr_axion_d4_q1_q5`,
  `nsns_axion_exponent_identity`, `ym_axion_exponent_identity`: string-theoretic axion couplings.

## Source correspondence

* `main.tex` (`arXiv:2406.17030v1`):
  Sections 2.1–2.2, 2.4, 3.1–3.3, Remark 3, and Appendices A–B.

## Formalization Notes

* Appendix B.1c (`main.tex:1198`) writes `2 * √(2 * l_a)` for F-theory complex-structure axion
  couplings; `ftheory_cy4_kahler_kinetic_identity` proves the exact canonical coupling
  `2 * √2 / √l_a`.
-/

public section

open Filter Set MeasureTheory
open scoped RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2406_17030

section Helpers

private lemma inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ = ∑ a : Fin n, u a * v a := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma chMinimal_eq_of_mem_of_norm_sq_le_inner {n m : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ convexHull ℝ (Set.range c)) (hle : ∀ i : Fin m, ‖v‖ ^ 2 ≤ ⟪c i, v⟫) :
    chMinimal c = v := by
  have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin n) | ‖v‖ ^ 2 ≤ ⟪w, v⟫} :=
    fun u hu w hw α β hα hβ hsum ↦ by
      change ‖v‖ ^ 2 ≤ ⟪α • u + β • w, v⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left hu hα, mul_le_mul_of_nonneg_left hw hβ,
        show α * ‖v‖ ^ 2 + β * ‖v‖ ^ 2 = ‖v‖ ^ 2 by rw [← add_mul, hsum, one_mul]]
  have hsq : ‖chMinimal c - v‖ ^ 2 ≤ 0 := by
    have h1 : ‖v‖ ^ 2 ≤ ⟪chMinimal c, v⟫ :=
      convexHull_min (by rintro _ ⟨i, rfl⟩; exact hle i) hconv (chMinimal_mem hm c)
    have h2 := (real_inner_comm v (chMinimal c)) ▸ norm_sq_chMinimal_le_inner hm c hv
    rw [norm_sub_sq_real]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

private lemma chMinimal_singleton {n : ℕ} (c : Fin 1 → EuclideanSpace ℝ (Fin n)) :
    chMinimal c = c 0 := by
  have hmem := chMinimal_mem zero_lt_one c
  rwa [Set.range_unique, convexHull_singleton, Set.mem_singleton_iff] at hmem

private lemma isBoundedUnder_le_of_Ici {t₀ b : ℝ} {g : ℝ → ℝ}
    (hb : ∀ t ∈ Ici t₀, g t ≤ b) : atTop.IsBoundedUnder (· ≤ ·) g :=
  ⟨b, eventually_ge_atTop t₀ |>.mono fun t ht ↦ hb t ht⟩

private lemma isBoundedUnder_ge_of_Ici {t₀ a : ℝ} {g : ℝ → ℝ}
    (ha : ∀ t ∈ Ici t₀, a ≤ g t) : atTop.IsBoundedUnder (· ≥ ·) g :=
  ⟨a, eventually_ge_atTop t₀ |>.mono fun t ht ↦ ha t ht⟩

private lemma x_mem_Icc {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ} (hsol : IsRescaledSol c l t₀ x w y)
    {t : ℝ} (ht : t ∈ Ici t₀) (a : Fin n) : -1 ≤ x t a ∧ x t a ≤ 1 :=
  abs_le_of_sq_le_sq' ((Finset.single_le_sum (fun (b : Fin n) _ ↦ sq_nonneg (x t b))
    (Finset.mem_univ a)).trans (by
      rw [← EuclideanSpace.real_norm_sq_eq]
      nlinarith [norm_nonneg (x t), hsol.norm_x_le_one ht])) zero_le_one

private lemma tendsto_mul_exp_neg_sub (C : ℝ) {α : ℝ} (hα : 0 < α) (t₁ : ℝ) :
    Tendsto (fun t ↦ C * Real.exp (-α * (t - t₁))) atTop (𝓝 0) := by
  rw [← mul_zero C]
  exact ((Real.tendsto_exp_atBot.comp ((tendsto_atTop_add_const_right atTop
    (-t₁) tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul C).congr
    fun t ↦ by dsimp; rw [sub_eq_add_neg]

private lemma hasDerivWithinAt_inner_x {n m p : ℕ} {c : Fin m → EuclideanSpace ℝ (Fin n)}
    {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ} (hsol : IsRescaledSol c l t₀ x w y)
    (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s ↦ ⟪v, x s⟫)
      (-(∑ i : Fin m, (y t i) ^ 2) * ⟪v, x t⟫ + ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ -
        ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫) (Ici t₀) t :=
  ((innerSL ℝ v).hasFDerivAt.comp_hasDerivWithinAt t (hsol.hasDerivWithinAt_x ht)).congr_deriv
    (by simp only [innerSL_apply_apply, inner_sub_right, inner_add_right, real_inner_smul_right,
      inner_sum])

private lemma tendsto_integral_tail {t₀ tstar : ℝ} {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Ici t₀)) (ht : t₀ ≤ tstar)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, u s) atTop atTop) :
    Tendsto (fun t ↦ ∫ s in tstar..t, u s) atTop atTop := by
  refine (tendsto_atTop_add_const_right atTop (-(∫ s in t₀..tstar, u s)) hdiv).congr'
    (eventually_ge_atTop tstar |>.mono fun t hts ↦ ?_)
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hu_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    (((hu_cont.mono (Ici_subset_Ici.mpr ht)).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
      hts)]

private lemma mul_le_liminf_const_mul {t₀ a b α A : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hg : ∀ t ∈ Ici t₀, a ≤ g t ∧ g t ≤ b)
    (hle : A ≤ liminf g atTop) : α * A ≤ liminf (fun t ↦ α * g t) atTop :=
  le_of_forall_lt_imp_le_of_dense fun u hu ↦ le_liminf_of_le (isBoundedUnder_le_of_Ici fun t ht ↦
      mul_le_mul_of_nonneg_left (hg t ht).2 hα.le).isCoboundedUnder_ge
    ((eventually_lt_of_lt_liminf (((div_lt_iff₀ hα).mpr (by linarith)).trans_le hle)
      (isBoundedUnder_ge_of_Ici fun t ht ↦ (hg t ht).1)).mono fun t ht ↦ by
      linarith [(div_lt_iff₀ hα).mp ht])

private lemma alignMaxProj_le_of {n m p : ℕ} (hm : 0 < m) (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (r : Fin p) (M : ℝ)
    (h : ∀ i : Fin m, ∑ a : Fin n, c i a * lInv a r ≤ M) : alignMaxProj c lInv r ≤ M := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [show alignMaxProj c lInv r = Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin m ↦ ∑ a : Fin n, c i a * lInv a r) from dite_eq_left hm, Finset.sup'_le_iff]
  exact fun i _ ↦ h i

private lemma le_alignMinProj_of {n m p : ℕ} (hm : 0 < m) (c : Fin m → EuclideanSpace ℝ (Fin n))
    (lInv : Matrix (Fin n) (Fin p) ℝ) (r : Fin p) (M : ℝ)
    (h : ∀ i : Fin m, M ≤ ∑ a : Fin n, c i a * lInv a r) : M ≤ alignMinProj c lInv r := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [show alignMinProj c lInv r = Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin m ↦ ∑ a : Fin n, c i a * lInv a r) from dite_eq_left hm, Finset.le_inf'_iff]
  exact fun i _ ↦ h i

private lemma alignMaxProj_fin2_eq (γ lam : Fin 2 → EuclideanSpace ℝ (Fin 2)) (r : Fin 2)
    (M : ℝ) (i₀ : Fin 2) (hi₀ : ∑ a : Fin 2, γ i₀ a * twoFieldDualInv lam a r = M)
    (hle : ∀ i : Fin 2, ∑ a : Fin 2, γ i a * twoFieldDualInv lam a r ≤ M) :
    alignMaxProj γ (twoFieldDualInv lam) r = M :=
  le_antisymm (alignMaxProj_le_of (by decide) γ (twoFieldDualInv lam) r M hle)
    (hi₀ ▸ le_alignMaxProj γ (twoFieldDualInv lam) i₀ r)

end Helpers

section TruncationAndFigures

/-- Indices of potential couplings lying on the minimal-distance hyperplane orthogonal to
`chMinimal γ`. -/
noncomputable def minimalFaceIndices {n m : ℕ}
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ ⟪γ i, chMinimal γ⟫ = ‖chMinimal γ‖ ^ 2

/-- Membership characterization for `minimalFaceIndices`. -/
@[simp]
theorem mem_minimalFaceIndices {n m : ℕ} (γ : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    i ∈ minimalFaceIndices γ ↔ ⟪γ i, chMinimal γ⟫ = ‖chMinimal γ‖ ^ 2 := by
  classical simp [minimalFaceIndices]

/-- `minimalFaceIndices γ` is nonempty whenever `0 < m`. -/
theorem minimalFaceIndices_nonempty {n m : ℕ} (hm : 0 < m)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) : (minimalFaceIndices γ).Nonempty := by
  obtain ⟨σ, hσ0, hσ1, -, hσ_face⟩ := exists_weights_chMinimal hm γ; by_contra hne
  have hzero : ∀ i : Fin m, σ i = 0 := fun i ↦ by_contra fun hi ↦ hne
    ⟨i, (mem_minimalFaceIndices γ i).mpr (hσ_face i (lt_of_le_of_ne (hσ0 i) (Ne.symm hi)))⟩
  simp [hzero] at hσ1

/-- Positive cardinality of `minimalFaceIndices γ` when `0 < m`. -/
theorem minimalFaceIndices_card_pos {n m : ℕ} (hm : 0 < m)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) : 0 < (minimalFaceIndices γ).card :=
  (minimalFaceIndices_nonempty hm γ).card_pos

/-- Potential coupling family restricted to the minimal-distance hyperplane
`minimalFaceIndices γ`. -/
noncomputable def minimalFaceCouplings {n m : ℕ}
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    Fin (minimalFaceIndices γ).card → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ γ ((minimalFaceIndices γ).orderEmbOfFin rfl j)

/-- Definitional equation for `minimalFaceCouplings`. -/
theorem minimalFaceCouplings_def {n m : ℕ} (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    minimalFaceCouplings γ = fun j ↦ γ ((minimalFaceIndices γ).orderEmbOfFin rfl j) := by rfl

/-- Coordinate evaluation of `minimalFaceCouplings`. -/
@[simp]
theorem minimalFaceCouplings_apply {n m : ℕ} (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (j : Fin (minimalFaceIndices γ).card) :
    minimalFaceCouplings γ j = γ ((minimalFaceIndices γ).orderEmbOfFin rfl j) := by rfl

/-- **Hyperplane truncation invariance of `chMinimal`**: restricting `γ` to the minimal-distance
face leaves the minimal convex-hull vector unchanged. -/
theorem chMinimal_minimalFaceCouplings {n m : ℕ} (hm : 0 < m)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    chMinimal (minimalFaceCouplings γ) = chMinimal γ := by
  let e := (minimalFaceIndices γ).orderEmbOfFin rfl
  obtain ⟨σ, hσ0, hσ1, hσc, hσ_face⟩ := exists_weights_chMinimal hm γ
  have hσ_out : ∀ i ∉ minimalFaceIndices γ, σ i = 0 := fun i hi ↦ by_contra fun hne ↦
    hi ((mem_minimalFaceIndices γ i).mpr (hσ_face i (lt_of_le_of_ne (hσ0 i) (Ne.symm hne))))
  refine chMinimal_eq_of_mem_of_norm_sq_le_inner (minimalFaceIndices_card_pos hm γ)
    (mem_convexHull_of_exists_fintype (R := ℝ) (fun j ↦ σ (e j)) (minimalFaceCouplings γ)
      (fun j ↦ hσ0 (e j)) ((Finset.sum_map Finset.univ e.toEmbedding σ).symm.trans <| by
        rw [Finset.map_orderEmbOfFin_univ,
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hσ_out i hi, hσ1])
      (fun j ↦ Set.mem_range_self j) ((Finset.sum_map Finset.univ e.toEmbedding
        (fun i ↦ σ i • γ i)).symm.trans <| by
        rw [Finset.map_orderEmbOfFin_univ, Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
          by rw [hσ_out i hi, zero_smul], hσc]))
    fun j ↦ (real_inner_comm (chMinimal γ) (minimalFaceCouplings γ j)) ▸
      norm_sq_chMinimal_le_inner hm γ (subset_convexHull ℝ (Set.range γ) ⟨e j, rfl⟩)

/-- **Hyperplane truncation invariance of `chMinimal (autC d γ)`** for `d > 2`. -/
theorem chMinimal_autC_minimalFaceCouplings {n m : ℕ} (hm : 0 < m) {d : ℝ} (hd : 2 < d)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) :
    chMinimal (autC d (minimalFaceCouplings γ)) = chMinimal (autC d γ) := by
  rw [chMinimal_autC (minimalFaceIndices_card_pos hm γ) hd, chMinimal_autC hm hd,
    chMinimal_minimalFaceCouplings hm γ]

/-- **Slow-roll truncation correspondence under antialignment**: any physical FLRW cosmology with
couplings `(γ, lam)` satisfying strict antialignment and `‖chMinimal γ‖^2 ≤ (gammaBound d)^2`
has the exact same late-time slow-roll limit `((d - 2) / 4) * ‖chMinimal γ‖^2` as any scalar-only
(`p = 0`) physical FLRW cosmology on `minimalFaceCouplings γ`. -/
theorem truncation_flrwEps_invariance {n m p : ℕ} (hm : 0 < m) {d κ κ₁ t₀ t₁ : ℝ}
    {Λ : Fin m → ℝ} {γ : Fin m → EuclideanSpace ℝ (Fin n)}
    {Λ₁ : Fin (minimalFaceIndices γ).card → ℝ} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {H H₁ : ℝ → ℝ} {φ φ₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    {ζ : ℝ → Fin p → ℝ} {ζ₁ : ℝ → Fin 0 → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hsol₁ : IsPhysicalFLRW d κ₁ Λ₁ (minimalFaceCouplings γ) Fin.elim0 t₁ H₁ φ₁ ζ₁)
    (hgam : ‖chMinimal γ‖ ^ 2 ≤ (gammaBound d) ^ 2)
    (hl : ∀ r : Fin p, ⟪chMinimal γ, lam r⟫ < 0) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 (((d - 2) / 4) * ‖chMinimal γ‖ ^ 2)) ∧
      Tendsto (flrwEps t₁ H₁) atTop (𝓝 (((d - 2) / 4) * ‖chMinimal γ‖ ^ 2)) := by
  have hch := chMinimal_minimalFaceCouplings hm γ
  exact ⟨tendsto_flrwEps_antialignment hm hsol hgam hl, hch ▸ tendsto_flrwEps_antialignment
    (minimalFaceIndices_card_pos hm γ) hsol₁ (hch ▸ hgam) (fun r ↦ Fin.elim0 r)⟩

/-- **Full attractor truncation correspondence under strict sub-critical antialignment**: when
`‖chMinimal γ‖^2 < (gammaBound d)^2`, both the full theory `(γ, lam)` and any scalar-only
(`p = 0`) truncated theory on `minimalFaceCouplings γ` share the same asymptotic `autX` limit
`chMinimal (autC d γ)` and slow-roll limit `((d - 2) / 4) * ‖chMinimal γ‖^2`. -/
theorem truncation_antialignment_invariance {n m p : ℕ} (hm : 0 < m) {d κ κ₁ t₀ t₁ : ℝ}
    {Λ : Fin m → ℝ} {γ : Fin m → EuclideanSpace ℝ (Fin n)}
    {Λ₁ : Fin (minimalFaceIndices γ).card → ℝ} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {H H₁ : ℝ → ℝ} {φ φ₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    {ζ : ℝ → Fin p → ℝ} {ζ₁ : ℝ → Fin 0 → ℝ}
    (hsol : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ)
    (hsol₁ : IsPhysicalFLRW d κ₁ Λ₁ (minimalFaceCouplings γ) Fin.elim0 t₁ H₁ φ₁ ζ₁)
    (hgam : ‖chMinimal γ‖ ^ 2 < (gammaBound d) ^ 2)
    (hl : ∀ r : Fin p, ⟪chMinimal γ, lam r⟫ < 0) :
    Tendsto (autX d κ t₀ H φ) atTop (𝓝 (chMinimal (autC d γ))) ∧
      Tendsto (autX d κ₁ t₁ H₁ φ₁) atTop (𝓝 (chMinimal (autC d γ))) ∧
      Tendsto (flrwEps t₀ H) atTop (𝓝 (((d - 2) / 4) * ‖chMinimal γ‖ ^ 2)) ∧
      Tendsto (flrwEps t₁ H₁) atTop (𝓝 (((d - 2) / 4) * ‖chMinimal γ‖ ^ 2)) := by
  have hch := chMinimal_minimalFaceCouplings hm γ
  have hx₁ := tendsto_autX_chMinimal_of_isPhysicalFLRW (minimalFaceIndices_card_pos hm γ) hsol₁
    (hch ▸ hgam) (fun r ↦ Fin.elim0 r)
  rw [chMinimal_autC_minimalFaceCouplings hm hsol.1 γ] at hx₁
  exact ⟨tendsto_autX_chMinimal_of_isPhysicalFLRW hm hsol hgam (fun r ↦ (hl r).le), hx₁,
    truncation_flrwEps_invariance hm hsol hsol₁ hgam.le hl⟩

/-- Potential coupling vectors of the antialignment witness (`n = 2`, `m = 3`). -/
noncomputable def fig1Gamma : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![5, 2], WithLp.toLp 2 ![7 / 2, 9 / 2], WithLp.toLp 2 ![-(6 / 5), 4]]

/-- Axion coupling vectors of the antialignment witness (`n = 2`, `p = 4`). -/
noncomputable def fig1Lam : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-3, 1 / 2], WithLp.toLp 2 ![-(7 / 2), -(3 / 2)],
    WithLp.toLp 2 ![1 / 2, -2], WithLp.toLp 2 ![1, -1]]

/-- Definitional equation for `fig1Gamma`. -/
theorem fig1Gamma_def : fig1Gamma = ![WithLp.toLp 2 ![5, 2],
    WithLp.toLp 2 ![7 / 2, 9 / 2], WithLp.toLp 2 ![-(6 / 5), 4]] := by rfl

/-- Definitional equation for `fig1Lam`. -/
theorem fig1Lam_def : fig1Lam = ![WithLp.toLp 2 ![-3, 1 / 2],
    WithLp.toLp 2 ![-(7 / 2), -(3 / 2)], WithLp.toLp 2 ![1 / 2, -2], WithLp.toLp 2 ![1, -1]] := by
  rfl

/-- Exact minimal convex-hull vector, hyperplane faces, and strict antialignment for `fig1Gamma`
and `fig1Lam`. -/
theorem fig1_chMinimal_and_antialignment :
    chMinimal fig1Gamma = WithLp.toLp 2 ![1120 / 1061, 3472 / 1061] ∧
      ‖chMinimal fig1Gamma‖ ^ 2 = 12544 / 1061 ∧
      ⟪fig1Gamma 0, chMinimal fig1Gamma⟫ = ‖chMinimal fig1Gamma‖ ^ 2 ∧
      ⟪fig1Gamma 2, chMinimal fig1Gamma⟫ = ‖chMinimal fig1Gamma‖ ^ 2 ∧
      ‖chMinimal fig1Gamma‖ ^ 2 < ⟪fig1Gamma 1, chMinimal fig1Gamma⟫ ∧
      ∀ r : Fin 4, ⟪chMinimal fig1Gamma, fig1Lam r⟫ < 0 := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1120 / 1061, 3472 / 1061]
  have hv_sq : ‖v‖ ^ 2 = 12544 / 1061 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v]; norm_num
  have hch : chMinimal fig1Gamma = v := chMinimal_eq_of_mem_of_norm_sq_le_inner (by decide)
    (mem_convexHull_of_exists_fintype (R := ℝ) ![386 / 1061, 0, 675 / 1061] fig1Gamma
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
      (fun i ↦ Set.mem_range_self i)
      (by ext a; fin_cases a <;> simp [v, fig1Gamma, Fin.sum_univ_three] <;> norm_num))
    fun i ↦ by rw [hv_sq, inner_eq_sum, Fin.sum_univ_two]; fin_cases i <;>
      simp [fig1Gamma, v] <;> norm_num
  refine ⟨hch, by rw [hch, hv_sq], ?_, ?_, ?_, fun r ↦ ?_⟩ <;> rw [hch]
  on_goal 4 =>
    (rw [inner_eq_sum, Fin.sum_univ_two]; fin_cases r <;> simp [fig1Lam, v] <;> norm_num)
  all_goals (rw [hv_sq, inner_eq_sum, Fin.sum_univ_two]; simp [fig1Gamma, v]; norm_num)

/-- Scaled antialignment witness (`(1 / 4) • fig1Gamma` in `d = 4`), converging to
`392 / 1061`. -/
theorem fig1_scaled_flrwEps_tendsto {κ t₀ : ℝ} {Λ : Fin 3 → ℝ}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ : ℝ → Fin 4 → ℝ}
    (hsol : IsPhysicalFLRW 4 κ Λ (fun i ↦ (1 / 4 : ℝ) • fig1Gamma i) fig1Lam t₀ H φ ζ) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 (392 / 1061)) := by
  have hch : chMinimal (fun i ↦ (1 / 4 : ℝ) • fig1Gamma i) = (1 / 4 : ℝ) • chMinimal fig1Gamma :=
    chMinimal_smul (by decide : 0 < 3) (by norm_num) fig1Gamma
  have hnorm : ‖chMinimal (fun i ↦ (1 / 4 : ℝ) • fig1Gamma i)‖ ^ 2 = 784 / 1061 := by
    rw [hch, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow,
      fig1_chMinimal_and_antialignment.2.1]; norm_num
  have ht := tendsto_flrwEps_antialignment (by decide : 0 < 3) hsol
    (by rw [hnorm, gammaBound_sq (by norm_num : (2 : ℝ) < 4)]; norm_num) fun r ↦ by
      rw [hch, real_inner_smul_left]
      exact mul_neg_of_pos_of_neg (by norm_num) (fig1_chMinimal_and_antialignment.2.2.2.2.2 r)
  rwa [hnorm, show ((4 - 2 : ℝ) / 4) * (784 / 1061) = 392 / 1061 by norm_num] at ht

/-- Potential coupling vectors of the vertex-attractor witness (`n = 2`, `m = 3`). -/
noncomputable def fig2Gamma : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![4, -(9 / 2)], WithLp.toLp 2 ![4, -(3 / 2)], WithLp.toLp 2 ![6, -4]]

/-- Definitional equation for `fig2Gamma`. -/
theorem fig2Gamma_def : fig2Gamma = ![WithLp.toLp 2 ![4, -(9 / 2)],
    WithLp.toLp 2 ![4, -(3 / 2)], WithLp.toLp 2 ![6, -4]] := by rfl

/-- Exact minimal convex-hull vector `fig2Gamma 1 = (4, -3/2)` with strict interior inequality on
the remaining two vertices. -/
theorem fig2_chMinimal :
    chMinimal fig2Gamma = fig2Gamma 1 ∧
      fig2Gamma 1 = WithLp.toLp 2 ![4, -(3 / 2)] ∧
      ‖chMinimal fig2Gamma‖ ^ 2 = 73 / 4 ∧
      ‖chMinimal fig2Gamma‖ ^ 2 < ⟪fig2Gamma 0, chMinimal fig2Gamma⟫ ∧
      ‖chMinimal fig2Gamma‖ ^ 2 < ⟪fig2Gamma 2, chMinimal fig2Gamma⟫ := by
  have hv_sq : ‖fig2Gamma 1‖ ^ 2 = 73 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [fig2Gamma]; norm_num
  have hch : chMinimal fig2Gamma = fig2Gamma 1 := chMinimal_eq_of_mem_of_norm_sq_le_inner
    (by decide) (subset_convexHull ℝ (Set.range fig2Gamma) (Set.mem_range_self 1)) fun i ↦ by
      rw [hv_sq, inner_eq_sum, Fin.sum_univ_two]; fin_cases i <;> simp [fig2Gamma] <;> norm_num
  refine ⟨hch, rfl, by rw [hch, hv_sq], ?_, ?_⟩ <;>
    (rw [hch, hv_sq, inner_eq_sum, Fin.sum_univ_two]; simp [fig2Gamma]; norm_num)

/-- Orthogonal potential couplings of the assisted alignment witness (`n = m = 2`). -/
noncomputable def fig3Gamma : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![5 / 2, 0], WithLp.toLp 2 ![0, 29 / 20]]

/-- Orthogonal axion couplings of the assisted alignment witness (`n = p = 2`). -/
noncomputable def fig3Lam : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![6 / 5, 0], WithLp.toLp 2 ![0, 2]]

/-- Definitional equation for `fig3Gamma`. -/
theorem fig3Gamma_def : fig3Gamma = ![WithLp.toLp 2 ![5 / 2, 0], WithLp.toLp 2 ![0, 29 / 20]] :=
  by rfl

/-- Definitional equation for `fig3Lam`. -/
theorem fig3Lam_def : fig3Lam = ![WithLp.toLp 2 ![6 / 5, 0], WithLp.toLp 2 ![0, 2]] := by rfl

/-- Exact dual vectors and aligned upper vector for `fig3Gamma` and `fig3Lam`. -/
theorem fig3_dual_and_alignUpperVec :
    twoFieldDualVec fig3Lam 0 = WithLp.toLp 2 ![5 / 6, 0] ∧
      twoFieldDualVec fig3Lam 1 = WithLp.toLp 2 ![0, 1 / 2] ∧
      alignUpperVec fig3Gamma fig3Lam (twoFieldDualInv fig3Lam) =
        WithLp.toLp 2 ![5 / 2, 29 / 20] := by
  have hQ : ∀ r : Fin 2, alignMaxProj fig3Gamma (twoFieldDualInv fig3Lam) r =
      if r = 0 then 25 / 12 else 29 / 40 := fun r ↦
    alignMaxProj_fin2_eq fig3Gamma fig3Lam r _ r
      (by fin_cases r <;> rw [Fin.sum_univ_two] <;>
        simp [fig3Gamma, twoFieldDualInv_def, fig3Lam] <;> norm_num)
      fun i ↦ by fin_cases r <;> fin_cases i <;> rw [Fin.sum_univ_two] <;>
        simp [fig3Gamma, twoFieldDualInv_def, fig3Lam] <;> norm_num
  refine ⟨by ext a; fin_cases a <;> simp [twoFieldDualInv_def, fig3Lam]; norm_num,
    by ext a; fin_cases a <;> simp [twoFieldDualInv_def, fig3Lam]; norm_num, ?_⟩
  ext a; rw [alignUpperVec_apply, Fin.sum_univ_two, hQ 0, hQ 1]
  fin_cases a <;> simp [fig3Lam] <;> norm_num

/-- Orthogonal two-field `d = 5 / 2` slow-roll bound on `fig3Gamma` and `fig3Lam`, showing
`(gammaBound (5 / 2))^2 = 12 ≥ 25 / 4 + 841 / 400` and `limsup flrwEps ≤ 3341 / 3200`. -/
theorem fig3_flrwEps_bound {κ t₀ : ℝ} {Λ : Fin 2 → ℝ}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ : ℝ → Fin 2 → ℝ}
    (hflrw : IsPhysicalFLRW (5 / 2) κ Λ fig3Gamma fig3Lam t₀ H φ ζ)
    (hζ0 : ∀ r : Fin 2, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0) :
    (gammaBound (5 / 2)) ^ 2 = 12 ∧
      (25 / 4 + 841 / 400 : ℝ) ≤ (gammaBound (5 / 2)) ^ 2 ∧
      limsup (flrwEps t₀ H) atTop ≤ 3341 / 3200 := by
  have hgb : (gammaBound (5 / 2)) ^ 2 = 12 := by
    rw [gammaBound_sq (by norm_num : (2 : ℝ) < 5 / 2)]; norm_num
  exact ⟨hgb, by rw [hgb]; norm_num, (flrwEps_orth_twoField_bound (g₀ := 5 / 2) (g₁ := 29 / 20)
    (l₀ := 6 / 5) (l₁ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hflrw hζ0
    (by rw [hgb]; norm_num)).trans_eq (by norm_num)⟩

/-- Rotated axion couplings of the non-orthogonal alignment configuration (`n = p = 2`). -/
noncomputable def fig4Lam : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, -4], WithLp.toLp 2 ![3, 3 / 2]]

/-- Definitional equation for `fig4Lam`. -/
theorem fig4Lam_def : fig4Lam = ![WithLp.toLp 2 ![3, -4], WithLp.toLp 2 ![3, 3 / 2]] := by rfl

/-- Exact biorthogonal dual vectors for `fig4Lam`, matching the ray directions `5 * λ^⊥_r`. -/
theorem fig4_dual_vecs :
    twoFieldDualVec fig4Lam 0 = WithLp.toLp 2 ![1 / 11, -(2 / 11)] ∧
      twoFieldDualVec fig4Lam 1 = WithLp.toLp 2 ![8 / 33, 2 / 11] := by
  constructor <;> · ext a; fin_cases a <;> simp [twoFieldDualInv_def, fig4Lam] <;> norm_num

/-- First-quadrant non-orthogonal potential couplings (`n = m = 2`). -/
noncomputable def nonorthWitnessGamma : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3 / 2, 1], WithLp.toLp 2 ![1, 3 / 2]]

/-- First-quadrant non-orthogonal axion couplings (`n = p = 2`). -/
noncomputable def nonorthWitnessLam : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2]]

/-- Definitional equation for `nonorthWitnessGamma`. -/
theorem nonorthWitnessGamma_def :
    nonorthWitnessGamma = ![WithLp.toLp 2 ![3 / 2, 1], WithLp.toLp 2 ![1, 3 / 2]] := by rfl

/-- Definitional equation for `nonorthWitnessLam`. -/
theorem nonorthWitnessLam_def :
    nonorthWitnessLam = ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2]] := by rfl

/-- Explicit `d = 4` non-orthogonal first-quadrant witness verifying cone membership, non-zero
determinant, `⟪coordMaxVec γ, alignUpperVec γ lam (twoFieldDualInv lam)⟫ = 6 ≤ (gammaBound 4)^2`,
and `limsup flrwEps ≤ 3`. -/
theorem nonorthWitness_flrwEps_bound {κ t₀ : ℝ} {Λ : Fin 2 → ℝ}
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ : ℝ → Fin 2 → ℝ}
    (hflrw : IsPhysicalFLRW 4 κ Λ nonorthWitnessGamma nonorthWitnessLam t₀ H φ ζ)
    (hζ0 : ∀ r : Fin 2, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0) :
    (∀ r a : Fin 2, 0 ≤ nonorthWitnessLam r a) ∧
      nonorthWitnessLam 0 0 * nonorthWitnessLam 1 1 -
        nonorthWitnessLam 0 1 * nonorthWitnessLam 1 0 ≠ 0 ∧
      (∀ i : Fin 2, ∃ α₀ : ℝ, 0 ≤ α₀ ∧ ∃ α₁ : ℝ, 0 ≤ α₁ ∧
        nonorthWitnessGamma i = α₀ • nonorthWitnessLam 0 + α₁ • nonorthWitnessLam 1) ∧
      ⟪coordMaxVec nonorthWitnessGamma,
        alignUpperVec nonorthWitnessGamma nonorthWitnessLam
          (twoFieldDualInv nonorthWitnessLam)⟫ = 6 ∧
      (gammaBound 4) ^ 2 = 6 ∧
      limsup (flrwEps t₀ H) atTop ≤ 3 := by
  have hlam_nn : ∀ r a : Fin 2, 0 ≤ nonorthWitnessLam r a := fun r a ↦ by
    fin_cases r <;> fin_cases a <;> simp [nonorthWitnessLam]
  have hdet : nonorthWitnessLam 0 0 * nonorthWitnessLam 1 1 -
      nonorthWitnessLam 0 1 * nonorthWitnessLam 1 0 ≠ 0 := by simp [nonorthWitnessLam]; norm_num
  have hcone : ∀ i : Fin 2, ∃ α₀ : ℝ, 0 ≤ α₀ ∧ ∃ α₁ : ℝ, 0 ≤ α₁ ∧
      nonorthWitnessGamma i = α₀ • nonorthWitnessLam 0 + α₁ • nonorthWitnessLam 1 := fun i ↦ by
    fin_cases i <;> [refine ⟨2 / 3, by norm_num, 1 / 6, by norm_num, ?_⟩;
        refine ⟨1 / 6, by norm_num, 2 / 3, by norm_num, ?_⟩] <;>
      (ext a; fin_cases a <;> simp [nonorthWitnessGamma, nonorthWitnessLam] <;> norm_num)
  have hcmax : coordMaxVec nonorthWitnessGamma = WithLp.toLp 2 ![3 / 2, 3 / 2] := by
    ext a; rw [coordMaxVec_apply]; refine le_antisymm ((coordMax_le_iff (by decide : 0 < 2) _ a
      _).mpr fun i ↦ by
        fin_cases i <;> fin_cases a <;> simp [nonorthWitnessGamma] <;> norm_num) ?_
    fin_cases a <;> [simpa [nonorthWitnessGamma] using le_coordMax nonorthWitnessGamma 0 0;
      simpa [nonorthWitnessGamma] using le_coordMax nonorthWitnessGamma 1 1]
  have hQ : ∀ r : Fin 2,
      alignMaxProj nonorthWitnessGamma (twoFieldDualInv nonorthWitnessLam) r = 2 / 3 := fun r ↦
    alignMaxProj_fin2_eq nonorthWitnessGamma nonorthWitnessLam r (2 / 3) r
      (by fin_cases r <;> rw [Fin.sum_univ_two] <;>
        simp [nonorthWitnessGamma, twoFieldDualInv_def, nonorthWitnessLam] <;> norm_num)
      fun i ↦ by fin_cases r <;> fin_cases i <;> rw [Fin.sum_univ_two] <;>
        simp [nonorthWitnessGamma, twoFieldDualInv_def, nonorthWitnessLam] <;> norm_num
  have hup : alignUpperVec nonorthWitnessGamma nonorthWitnessLam
      (twoFieldDualInv nonorthWitnessLam) = WithLp.toLp 2 ![2, 2] := by
    ext a; rw [alignUpperVec_apply, Fin.sum_univ_two, hQ 0, hQ 1]
    fin_cases a <;> simp [nonorthWitnessLam] <;> norm_num
  have hdot : ⟪coordMaxVec nonorthWitnessGamma, alignUpperVec nonorthWitnessGamma
      nonorthWitnessLam (twoFieldDualInv nonorthWitnessLam)⟫ = 6 := by
    rw [hcmax, hup, inner_eq_sum, Fin.sum_univ_two]; simp; norm_num
  have hgb : (gammaBound 4) ^ 2 = 6 := by rw [gammaBound_sq (by norm_num : (2 : ℝ) < 4)]; norm_num
  exact ⟨hlam_nn, hdet, hcone, hdot, hgb, (hdot ▸ flrwEps_nonorth_twoField_bound hflrw
    hlam_nn hdet hcone hζ0 (by rw [hdot, hgb])).trans_eq (by norm_num)⟩

end TruncationAndFigures

section AxionsWithPotential

/-- Scalar potential `V[φ, ζ] = ∑ i, Λ_i(ζ) exp(-κ * ⟪γ_i, φ⟫)` with axion-dependent
prefactors. -/
noncomputable def potentialWithAxions {n m p : ℕ} (κ : ℝ) (Λ : Fin m → (Fin p → ℝ) → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (φ_t : EuclideanSpace ℝ (Fin n))
    (ζ_t : Fin p → ℝ) : ℝ :=
  ∑ i : Fin m, Λ i ζ_t * Real.exp (-κ * ⟪γ i, φ_t⟫)

/-- Definitional equation for `potentialWithAxions`. -/
theorem potentialWithAxions_def {n m p : ℕ} (κ : ℝ) (Λ : Fin m → (Fin p → ℝ) → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (φ_t : EuclideanSpace ℝ (Fin n)) (ζ_t : Fin p → ℝ) :
    potentialWithAxions κ Λ γ φ_t ζ_t =
      ∑ i : Fin m, Λ i ζ_t * Real.exp (-κ * ⟪γ i, φ_t⟫) := by rfl

/-- Perturbed axion Klein–Gordon equation at time `t` and axion index `r` when the scalar
potential depends on `ζ`. -/
noncomputable def axionWithPotentialKG {n m p : ℕ} (d κ : ℝ) (Λ : Fin m → (Fin p → ℝ) → ℝ)
    (γ : Fin m → EuclideanSpace ℝ (Fin n)) (lam : Fin p → EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (H : ℝ → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (ζ : ℝ → Fin p → ℝ)
    (t : ℝ) (r : Fin p) : Prop :=
  let φ' := WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)
  let ζ' := derivWithin (fun s ↦ ζ s r) (Ici t₀) t
  let ζ'' := derivWithin (fun u ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) u) (Ici t₀) t
  let dVdζ :=
    deriv (fun u ↦ potentialWithAxions κ Λ γ (φ t) (Function.update (ζ t) r u)) (ζ t r)
  ζ'' - κ * ζ' * ⟪lam r, φ'⟫ + (d - 1) * H t * ζ' + Real.exp (κ * ⟪lam r, φ t⟫) * dVdζ = 0

/-- Characterization of `axionWithPotentialKG`. -/
theorem axionWithPotentialKG_iff {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → (Fin p → ℝ) → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    {t : ℝ} {r : Fin p} :
    axionWithPotentialKG d κ Λ γ lam t₀ H φ ζ t r ↔
      let φ' := WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)
      let ζ' := derivWithin (fun s ↦ ζ s r) (Ici t₀) t
      let ζ'' := derivWithin (fun u ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) u) (Ici t₀) t
      let dVdζ :=
        deriv (fun u ↦ potentialWithAxions κ Λ γ (φ t) (Function.update (ζ t) r u)) (ζ t r)
      ζ'' - κ * ζ' * ⟪lam r, φ'⟫ + (d - 1) * H t * ζ' +
        Real.exp (κ * ⟪lam r, φ t⟫) * dVdζ = 0 := Iff.rfl

/-- Reduction of `axionWithPotentialKG` to the unperturbed axion Klein–Gordon equation when the
prefactors `Λ i` are independent of `ζ`. -/
theorem axionWithPotentialKG_const_iff {n m p : ℕ} {d κ : ℝ} {Λ₀ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    {t : ℝ} {r : Fin p} :
    axionWithPotentialKG d κ (fun i _ ↦ Λ₀ i) γ lam t₀ H φ ζ t r ↔
      let φ' := WithLp.toLp 2 (fun a ↦ derivWithin (fun s ↦ φ s a) (Ici t₀) t)
      let ζ' := derivWithin (fun s ↦ ζ s r) (Ici t₀) t
      let ζ'' := derivWithin (fun u ↦ derivWithin (fun s ↦ ζ s r) (Ici t₀) u) (Ici t₀) t
      ζ'' - κ * ζ' * ⟪lam r, φ'⟫ + (d - 1) * H t * ζ' = 0 := by
  rw [axionWithPotentialKG_iff]; dsimp only
  rw [show (fun u ↦ potentialWithAxions κ (fun i _ ↦ Λ₀ i) γ (φ t) (Function.update (ζ t) r u)) =
    fun _ ↦ potentialEnergy κ Λ₀ γ (φ t) from rfl, deriv_const, mul_zero, add_zero]

/-- **Exponential suppression bound**: when `0 ≤ κ`, `0 ≤ Λ i ζ_t`, and `⟪lam r, φ_t⟫ ≤ 0`,
multiplying by `exp (κ * ⟪lam r, φ_t⟫)` suppresses every potential term. -/
theorem potentialWithAxions_exp_suppression {n m p : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    {Λ : Fin m → (Fin p → ℝ) → ℝ} (γ : Fin m → EuclideanSpace ℝ (Fin n))
    (lam : Fin p → EuclideanSpace ℝ (Fin n)) (φ_t : EuclideanSpace ℝ (Fin n)) (ζ_t : Fin p → ℝ)
    (hΛ : ∀ i : Fin m, 0 ≤ Λ i ζ_t) {r : Fin p} (hlam : ⟪lam r, φ_t⟫ ≤ 0) :
    ∑ i : Fin m, Λ i ζ_t * Real.exp (κ * ⟪lam r - γ i, φ_t⟫) ≤
      potentialWithAxions κ Λ γ φ_t ζ_t := by
  rw [potentialWithAxions_def]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by rw [inner_sub_left]; nlinarith)) (hΛ i)

end AxionsWithPotential

section LowDimPhaseSpace

/-- Exact critical coupling squared `(gammaBound 4)^2 = 6` in `d = 4`. -/
theorem gammaBound_four_sq : (gammaBound 4) ^ 2 = 6 := by
  rw [gammaBound_sq (by norm_num : (2 : ℝ) < 4)]; norm_num

/-- Slow-roll prefactor `(4 - 2) / 4 = 1 / 2` in `d = 4`. -/
theorem epsCoeff_four : ((4 - 2 : ℝ) / 4) = 1 / 2 := by norm_num

private lemma lowDim_ch_info (γ₀ lam₀ : ℝ) :
    let γ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![γ₀]
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![lam₀]
    ‖chMinimal γ‖ ^ 2 = γ₀ ^ 2 ∧ ⟪chMinimal γ, lam 0⟫ = γ₀ * lam₀ := by
  intro γ lam; have hch : chMinimal γ = γ 0 := chMinimal_singleton γ
  exact ⟨by rw [hch, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [γ],
    by rw [hch, inner_eq_sum, Fin.sum_univ_one]; simp [γ, lam]⟩

/-- Case (i) slow-roll convergence in `d = 4, n = m = p = 1` under `0 < γ₀`, `lam₀ < 0`, and
`γ₀^2 ≤ 6`: `flrwEps t₀ H → γ₀^2 / 2`. -/
theorem lowDim_antialignment_le {κ t₀ γ₀ lam₀ : ℝ} (hγ : 0 < γ₀) (hlam : lam₀ < 0)
    (hbd : γ₀ ^ 2 ≤ 6) {Λ : Fin 1 → ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 1)} {ζ : ℝ → Fin 1 → ℝ}
    (hflrw : IsPhysicalFLRW 4 κ Λ (fun _ ↦ WithLp.toLp 2 ![γ₀])
      (fun _ ↦ WithLp.toLp 2 ![lam₀]) t₀ H φ ζ) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 (γ₀ ^ 2 / 2)) := by
  obtain ⟨hnorm, hdot⟩ := lowDim_ch_info γ₀ lam₀
  have ht := tendsto_flrwEps_antialignment zero_lt_one hflrw (hnorm ▸ gammaBound_four_sq ▸ hbd)
    fun r ↦ by fin_cases r; rw [hdot]; exact mul_neg_of_pos_of_neg hγ hlam
  rwa [hnorm, epsCoeff_four, one_div, inv_mul_eq_div] at ht

/-- Case (i) axion decoupling in `d = 4, n = m = p = 1` under `0 < γ₀`, `lam₀ < 0`, and
`γ₀^2 < 6`: `autW → 0`. -/
theorem lowDim_antialignment_lt_autW {κ t₀ γ₀ lam₀ : ℝ} (hγ : 0 < γ₀) (hlam : lam₀ < 0)
    (hbd : γ₀ ^ 2 < 6) {Λ : Fin 1 → ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 1)} {ζ : ℝ → Fin 1 → ℝ}
    (hflrw : IsPhysicalFLRW 4 κ Λ (fun _ ↦ WithLp.toLp 2 ![γ₀])
      (fun _ ↦ WithLp.toLp 2 ![lam₀]) t₀ H φ ζ) :
    Tendsto (fun t ↦ autW 4 κ t₀ (fun _ ↦ WithLp.toLp 2 ![lam₀]) H φ ζ t 0) atTop (𝓝 0) := by
  obtain ⟨hnorm, hdot⟩ := lowDim_ch_info γ₀ lam₀
  have hneg : ⟪chMinimal (fun _ : Fin 1 ↦ WithLp.toLp 2 ![γ₀]),
      (fun _ : Fin 1 ↦ WithLp.toLp 2 ![lam₀]) 0⟫ < 0 := hdot ▸ mul_neg_of_pos_of_neg hγ hlam
  exact tendsto_autW_zero_of_isPhysicalFLRW zero_lt_one hflrw
    (hnorm ▸ gammaBound_four_sq ▸ hbd) (fun r ↦ by fin_cases r; exact hneg.le) hneg

/-- Case (i) steep-potential kination in `d = 4, n = m = p = 1` under `0 < γ₀`, `lam₀ < 0`, and
`6 ≤ γ₀^2`: `flrwEps t₀ H → 3`. -/
theorem lowDim_antialignment_large {κ t₀ γ₀ lam₀ : ℝ} (hγ : 0 < γ₀) (hlam : lam₀ < 0)
    (hbd : 6 ≤ γ₀ ^ 2) {Λ : Fin 1 → ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 1)} {ζ : ℝ → Fin 1 → ℝ}
    (hflrw : IsPhysicalFLRW 4 κ Λ (fun _ ↦ WithLp.toLp 2 ![γ₀])
      (fun _ ↦ WithLp.toLp 2 ![lam₀]) t₀ H φ ζ) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 3) := by
  obtain ⟨hnorm, hdot⟩ := lowDim_ch_info γ₀ lam₀
  have ht := tendsto_flrwEps_sub_one_of_antialignment_large zero_lt_one hflrw
    (hnorm ▸ gammaBound_four_sq ▸ hbd)
    fun r ↦ by fin_cases r; rw [hdot]; exact (mul_neg_of_pos_of_neg hγ hlam).le
  rwa [show (4 - 1 : ℝ) = 3 by norm_num] at ht

/-- Exact quadratic threshold equivalence for Case (ii) alignment in `d = 4`. -/
theorem lowDim_alignment_threshold_iff {γ₀ lam₀ : ℝ} (hγ : 0 < γ₀) (hlam : 0 < lam₀) :
    (γ₀ + lam₀) * γ₀ < (gammaBound 4) ^ 2 ↔
      γ₀ < Real.sqrt (lam₀ ^ 2 / 4 + 6) - lam₀ / 2 := by
  rw [gammaBound_four_sq, lt_sub_iff_add_lt]
  refine ⟨fun h ↦ (Real.sqrt_sq (by linarith : 0 ≤ γ₀ + lam₀ / 2)).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)), fun h ↦ ?_⟩
  have hsq := (Real.sqrt_lt_sqrt_iff (sq_nonneg (γ₀ + lam₀ / 2))).mp
    ((Real.sqrt_sq (by linarith : 0 ≤ γ₀ + lam₀ / 2)).trans_lt h)
  nlinarith

private lemma lowDim_align_setup {γ₀ lam₀ : ℝ} (hlam : 0 < lam₀) :
    let γ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![γ₀]
    let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![lam₀]
    let lamInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ lam₀⁻¹
    lamInv * couplingMatrix lam = 1 ∧
      (0 ≤ γ₀ → ∀ r : Fin 1, 0 ≤ alignMinProj γ lamInv r) ∧
      alignUpperVec γ lam lamInv = WithLp.toLp 2 ![γ₀] ∧
      coordMinVec γ = WithLp.toLp 2 ![γ₀] ∧ coordMaxVec γ = WithLp.toLp 2 ![γ₀] := by
  intro γ lam lamInv
  have hQ : alignMaxProj γ lamInv 0 = γ₀ * lam₀⁻¹ := le_antisymm
    (alignMaxProj_le_of zero_lt_one γ lamInv 0 _ fun i ↦ by fin_cases i; simp [γ, lamInv])
    (le_trans (by simp [γ, lamInv]) (le_alignMaxProj γ lamInv 0 0))
  refine ⟨by ext a b; fin_cases a; fin_cases b; simp [lam, lamInv, Matrix.mul_apply, hlam.ne'],
    fun hγ0 r ↦ le_alignMinProj_of zero_lt_one γ lamInv r 0 fun i ↦ by
      fin_cases r; fin_cases i; simpa [γ, lamInv] using mul_nonneg hγ0 (inv_pos.mpr hlam).le,
    by ext a; fin_cases a; rw [alignUpperVec_apply, Fin.sum_univ_one, hQ]; simp [lam, hlam.ne'],
    by
      ext a; fin_cases a; rw [coordMinVec_apply]; exact le_antisymm
        ((coordMin_le γ 0 0).trans_eq (by simp [γ]))
        ((le_coordMin_iff zero_lt_one γ 0 γ₀).mpr fun i ↦ by fin_cases i; simp [γ]),
    by
      ext a; fin_cases a; rw [coordMaxVec_apply]; exact le_antisymm
        ((coordMax_le_iff zero_lt_one γ 0 γ₀).mpr fun i ↦ by fin_cases i; simp [γ])
        (le_trans (by simp [γ]) (le_coordMax γ 0 0))⟩

/-- Case (ii) alignment convergence in `d = 4, n = m = p = 1` under `0 < γ₀`, `0 < lam₀`,
`γ₀ < √(lam₀^2 / 4 + 6) - lam₀ / 2`, and nontrivial initial axion velocity: `autW → 0` and
`flrwEps t₀ H → γ₀^2 / 2`. -/
theorem lowDim_alignment_tendsto {κ t₀ γ₀ lam₀ : ℝ} (hγ : 0 < γ₀) (hlam : 0 < lam₀)
    (hlt : γ₀ < Real.sqrt (lam₀ ^ 2 / 4 + 6) - lam₀ / 2)
    {Λ : Fin 1 → ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 1)} {ζ : ℝ → Fin 1 → ℝ}
    (hflrw : IsPhysicalFLRW 4 κ Λ (fun _ ↦ WithLp.toLp 2 ![γ₀])
      (fun _ ↦ WithLp.toLp 2 ![lam₀]) t₀ H φ ζ)
    (hζ0 : derivWithin (fun s ↦ ζ s 0) (Ici t₀) t₀ ≠ 0) :
    Tendsto (fun t ↦ autW 4 κ t₀ (fun _ ↦ WithLp.toLp 2 ![lam₀]) H φ ζ t 0) atTop (𝓝 0) ∧
      Tendsto (flrwEps t₀ H) atTop (𝓝 (γ₀ ^ 2 / 2)) := by
  let γ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![γ₀]
  let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![lam₀]
  let lamInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ lam₀⁻¹
  obtain ⟨hlInv, hq, hup, hcmin, -⟩ := lowDim_align_setup (γ₀ := γ₀) hlam
  have hcond : ∀ i r : Fin 1, ⟪γ i + lam r, alignUpperVec γ lam lamInv⟫ < (gammaBound 4) ^ 2 :=
    fun i r ↦ by
      fin_cases i; fin_cases r; rw [hup, inner_eq_sum, Fin.sum_univ_one]
      simp only [γ, lam, PiLp.add_apply, Fin.isValue, Matrix.cons_val_zero]
      exact (lowDim_alignment_threshold_iff hγ hlam).mpr hlt
  obtain ⟨hw_lim, -, -⟩ := flrwEps_bounds_of_alignment zero_lt_one hflrw hlInv
    (fun _ a ↦ by fin_cases a; exact hlam.le) (fun _ a ↦ by fin_cases a; exact hγ.le)
    (hq hγ.le) (fun r ↦ by fin_cases r; exact hζ0) hcond
  have heps := tendsto_flrwEps_eq_of_alignment zero_lt_one hflrw hlInv
    (fun _ a ↦ by fin_cases a; exact hlam.le) (fun _ a ↦ by fin_cases a; exact hγ.le)
    (hq hγ.le) (fun r ↦ by fin_cases r; exact hζ0) hcond (hup.trans hcmin.symm)
  rw [show ‖coordMinVec γ‖ ^ 2 = γ₀ ^ 2 by
      rw [hcmin, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp,
    epsCoeff_four, one_div, inv_mul_eq_div] at heps
  exact ⟨hw_lim 0, heps⟩

/-- Case (ii) upper slow-roll bound in `d = 4, n = m = p = 1` under `0 < γ₀`, `0 < lam₀`,
`γ₀ ≤ √6`, and nontrivial initial axion velocity: `limsup (flrwEps t₀ H) atTop ≤ γ₀^2 / 2`. -/
theorem lowDim_alignment_limsup {κ t₀ γ₀ lam₀ : ℝ} (hγ : 0 < γ₀) (hlam : 0 < lam₀)
    (hle : γ₀ ≤ Real.sqrt 6) {Λ : Fin 1 → ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 1)} {ζ : ℝ → Fin 1 → ℝ}
    (hflrw : IsPhysicalFLRW 4 κ Λ (fun _ ↦ WithLp.toLp 2 ![γ₀])
      (fun _ ↦ WithLp.toLp 2 ![lam₀]) t₀ H φ ζ)
    (hζ0 : derivWithin (fun s ↦ ζ s 0) (Ici t₀) t₀ ≠ 0) :
    limsup (flrwEps t₀ H) atTop ≤ γ₀ ^ 2 / 2 := by
  let γ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![γ₀]
  let lam : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![lam₀]
  let lamInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ lam₀⁻¹
  obtain ⟨hlInv, hq, hup, -, hcmax⟩ := lowDim_align_setup (γ₀ := γ₀) hlam
  have hdot : ⟪coordMaxVec γ, alignUpperVec γ lam lamInv⟫ = γ₀ ^ 2 := by
    rw [hcmax, hup, inner_eq_sum, Fin.sum_univ_one]; simp; ring
  have hres := limsup_flrwEps_le_of_alignment zero_lt_one hflrw hlInv
    (fun _ a ↦ by fin_cases a; exact hlam.le) (fun _ a ↦ by fin_cases a; exact hγ.le)
    (hq hγ.le) (fun r ↦ by fin_cases r; exact hζ0)
    (hdot.symm ▸ gammaBound_four_sq ▸
      (pow_le_pow_left₀ hγ.le hle 2).trans_eq (Real.sq_sqrt (by norm_num)))
  rwa [hdot, epsCoeff_four, one_div, inv_mul_eq_div] at hres

/-- Exact non-geodesic scaling slow-roll rate in `d = 4, n = m = p = 1` (`0 < γ₀, 0 < lam₀`):
`epsStar 4 (rhoStar γ lamInv 0) = 3 * γ₀ / (γ₀ + lam₀)` and
`3 * γ₀ / (γ₀ + lam₀) ≤ γ₀^2 / 2 ↔ 6 ≤ γ₀ * (γ₀ + lam₀)` (which also coincides with
`0 ≤ upsilonStarSq 4 γ lamInv 0 0`). -/
theorem lowDim_nongeodesic_scaling_iff {γ₀ lam₀ : ℝ} (hγ : 0 < γ₀) (hlam : 0 < lam₀) :
    let γ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![γ₀]
    let lamInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ lam₀⁻¹
    epsStar 4 (rhoStar γ lamInv 0) = 3 * γ₀ / (γ₀ + lam₀) ∧
      (3 * γ₀ / (γ₀ + lam₀) ≤ γ₀ ^ 2 / 2 ↔ 6 ≤ γ₀ * (γ₀ + lam₀)) ∧
      (0 ≤ upsilonStarSq 4 γ lamInv 0 0 ↔ 6 ≤ γ₀ * (γ₀ + lam₀)) := by
  intro γ lamInv; have hadd : γ₀ + lam₀ ≠ 0 := by linarith
  have hρ : rhoStar γ lamInv 0 = lam₀ / γ₀ := by
    rw [rhoStar_def]; simp [γ, lamInv, div_eq_mul_inv]
  have hups : upsilonStarSq 4 γ lamInv 0 0 = (γ₀ * (γ₀ + lam₀) - 6) / (lam₀ * (γ₀ + lam₀)) := by
    rw [upsilonStarSq_def, hρ]; simp [γ, lamInv]; field_simp [hγ.ne', hlam.ne', hadd]; ring
  refine ⟨by rw [epsStar_def, hρ]; field_simp [hγ.ne', hadd]; ring,
    by
      rw [div_le_div_iff₀ (by linarith) zero_lt_two]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩, ?_⟩
  rw [hups, div_nonneg_iff]
  exact ⟨fun h ↦ by
      rcases h with ⟨h1, _⟩ | ⟨-, h2⟩ <;> nlinarith [mul_pos hlam (by linarith : 0 < γ₀ + lam₀)],
    fun h ↦ Or.inl ⟨by linarith, (mul_pos hlam (by linarith : 0 < γ₀ + lam₀)).le⟩⟩

end LowDimPhaseSpace

section AssistedAndSTUModels

/-- Diagonal coupling family associated to `v : Fin n → ℝ`: the `i`-th vector equals
`v i • e_i`. -/
noncomputable def diagCoupling {n : ℕ} (v : Fin n → ℝ) : Fin n → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ WithLp.toLp 2 (fun a ↦ if a = i then v i else 0)

/-- Definitional equation for `diagCoupling`. -/
theorem diagCoupling_def {n : ℕ} (v : Fin n → ℝ) :
    diagCoupling v = fun i ↦ WithLp.toLp 2 (fun a ↦ if a = i then v i else 0) := by rfl

/-- Coordinate-wise evaluation of `diagCoupling`. -/
@[simp]
theorem diagCoupling_apply {n : ℕ} (v : Fin n → ℝ) (i a : Fin n) :
    diagCoupling v i a = if a = i then v i else 0 := by rfl

/-- Diagonal inverse matrix `diag((v r)⁻¹)` associated to `v : Fin n → ℝ`. -/
noncomputable def diagInv {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a r ↦ if a = r then (v r)⁻¹ else 0

/-- Definitional equation for `diagInv`. -/
theorem diagInv_def {n : ℕ} (v : Fin n → ℝ) :
    diagInv v = Matrix.of fun a r ↦ if a = r then (v r)⁻¹ else 0 := by rfl

/-- Entry-wise evaluation of `diagInv`. -/
@[simp]
theorem diagInv_apply {n : ℕ} (v : Fin n → ℝ) (a r : Fin n) :
    diagInv v a r = if a = r then (v r)⁻¹ else 0 := by rfl

private lemma inner_diagCoupling {n : ℕ} (v φ : Fin n → ℝ) (i : Fin n) :
    ⟪diagCoupling v i, WithLp.toLp 2 φ⟫ = v i * φ i := by
  rw [inner_eq_sum, Finset.sum_eq_single i (fun a _ ha ↦ by simp [diagCoupling_apply, ha])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [diagCoupling_apply]

private lemma diagCoupling_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i : Fin n, 0 ≤ v i)
    (i a : Fin n) : 0 ≤ diagCoupling v i a := by
  rw [diagCoupling_apply]; split_ifs <;> [exact hv i; exact le_rfl]

/-- Matrix left-inverse identity `diagInv lamv * couplingMatrix (diagCoupling lamv) = 1` when
every `lamv r ≠ 0`. -/
theorem diagInv_mul_couplingMatrix {n : ℕ} {lamv : Fin n → ℝ} (hlam : ∀ r : Fin n, lamv r ≠ 0) :
    diagInv lamv * couplingMatrix (diagCoupling lamv) = 1 := by
  ext a b; simp only [Matrix.mul_apply, couplingMatrix_apply, Matrix.one_apply, diagInv_apply,
    diagCoupling_apply]
  rw [Finset.sum_eq_single a (fun r _ hr ↦ by simp [hr.symm]) (by simp)]
  by_cases hab : a = b
  · subst hab; simp [hlam a]
  · simp [hab, Ne.symm hab]

/-- For diagonal couplings with `0 < lamv r`, `alignUpperVec` equals `coordMaxVec`. -/
theorem alignUpperVec_diagCoupling {n : ℕ} (hn : 0 < n) (γv : Fin n → ℝ) {lamv : Fin n → ℝ}
    (hlam : ∀ r : Fin n, 0 < lamv r) :
    alignUpperVec (diagCoupling γv) (diagCoupling lamv) (diagInv lamv) =
      coordMaxVec (diagCoupling γv) :=
  (alignUpperVec_diag_eq_coordMaxVec hn (diagCoupling γv) hlam).2

/-- For nonnegative diagonal couplings `0 ≤ γv i`, `coordMaxVec (diagCoupling γv) =
WithLp.toLp 2 γv`. -/
theorem coordMaxVec_diagCoupling {n : ℕ} (hn : 0 < n) {γv : Fin n → ℝ}
    (hγ : ∀ i : Fin n, 0 ≤ γv i) :
    coordMaxVec (diagCoupling γv) = WithLp.toLp 2 γv := by
  ext a; rw [coordMaxVec_apply, PiLp.toLp_apply]
  refine le_antisymm ?_ (by simpa [diagCoupling_apply] using le_coordMax (diagCoupling γv) a a)
  rw [coordMax_le_iff hn]; intro i; rw [diagCoupling_apply]
  split_ifs with h <;> [subst h; skip] <;> [exact le_rfl; exact hγ a]

/-- Nonnegativity of `alignMinProj` for nonnegative diagonal potential couplings and positive
diagonal axion couplings. -/
theorem alignMinProj_diagCoupling_nonneg {n : ℕ} (hn : 0 < n) {γv lamv : Fin n → ℝ}
    (hγ : ∀ i : Fin n, 0 ≤ γv i) (hlam : ∀ r : Fin n, 0 < lamv r) (r : Fin n) :
    0 ≤ alignMinProj (diagCoupling γv) (diagInv lamv) r := by
  refine le_alignMinProj_of hn (diagCoupling γv) (diagInv lamv) r 0 fun i ↦
    Finset.sum_nonneg fun a _ ↦ ?_
  rw [diagCoupling_apply, diagInv_apply]
  split_ifs <;> simp [mul_nonneg (hγ i) (inv_pos.mpr (hlam r)).le]

/-- Vanishing of `alignMinProj` for diagonal couplings when `2 ≤ n`. -/
theorem alignMinProj_diagCoupling_eq_zero {n : ℕ} (hn : 2 ≤ n) {γv lamv : Fin n → ℝ}
    (hγ : ∀ i : Fin n, 0 ≤ γv i) (hlam : ∀ r : Fin n, 0 < lamv r) (r : Fin n) :
    alignMinProj (diagCoupling γv) (diagInv lamv) r = 0 := by
  have hn0 : 0 < n := by omega
  let i : Fin n := if r.val = 0 then ⟨1, hn⟩ else ⟨0, hn0⟩
  have hi : i ≠ r := by dsimp only [i]; split_ifs with h <;> simp [Fin.ext_iff, h, Ne.symm]
  have hsum : ∑ a : Fin n, diagCoupling γv i a * diagInv lamv a r = 0 := Finset.sum_eq_zero
    fun a _ ↦ by rw [diagCoupling_apply, diagInv_apply]; split_ifs with h1 h2 <;>
      [exact absurd (h1.symm.trans h2) hi; simp; simp; simp]
  exact le_antisymm (hsum ▸ alignMinProj_le (diagCoupling γv) (diagInv lamv) i r)
    (alignMinProj_diagCoupling_nonneg hn0 hγ hlam r)

/-- Unconditional upper bound `limsup (flrwEps t₀ H) atTop ≤ d - 1` for any physical FLRW
solution. -/
theorem flrwEps_limsup_le_sub_one {n m p : ℕ} {d κ : ℝ} {Λ : Fin m → ℝ}
    {γ : Fin m → EuclideanSpace ℝ (Fin n)} {lam : Fin p → EuclideanSpace ℝ (Fin n)}
    {t₀ : ℝ} {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin p → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ γ lam t₀ H φ ζ) :
    limsup (flrwEps t₀ H) atTop ≤ d - 1 :=
  limsup_le_of_le (isBoundedUnder_ge_of_Ici fun _ ht ↦
    (flrwEps_nonneg_le_sub_one hflrw ht).1).isCoboundedUnder_le
    (eventually_ge_atTop t₀ |>.mono fun _ ht ↦ (flrwEps_nonneg_le_sub_one hflrw ht).2)

/-- **Diagonal assisted inflation upper bound (Theorem 6)**: for `0 < n`, `0 ≤ γv i`,
`0 < lamv r`, nontrivial initial axion velocities, and `∑ i, γv i ^ 2 ≤ (gammaBound d)^2`,
`limsup (flrwEps t₀ H) atTop ≤ ((d - 2) / 4) * ∑ i, γv i ^ 2`. -/
theorem flrwEps_assisted_upper {n : ℕ} (hn : 0 < n) {d κ t₀ : ℝ} {Λ : Fin n → ℝ}
    {γv lamv : Fin n → ℝ} (hγ : ∀ i : Fin n, 0 ≤ γv i) (hlam : ∀ r : Fin n, 0 < lamv r)
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin n → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ (diagCoupling γv) (diagCoupling lamv) t₀ H φ ζ)
    (hζ0 : ∀ r : Fin n, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0)
    (hcond : ∑ i : Fin n, γv i ^ 2 ≤ (gammaBound d) ^ 2) :
    limsup (flrwEps t₀ H) atTop ≤ ((d - 2) / 4) * ∑ i : Fin n, γv i ^ 2 := by
  have hinner : ⟪coordMaxVec (diagCoupling γv), alignUpperVec (diagCoupling γv)
      (diagCoupling lamv) (diagInv lamv)⟫ = ∑ i : Fin n, γv i ^ 2 := by
    rw [alignUpperVec_diagCoupling hn γv hlam, coordMaxVec_diagCoupling hn hγ,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  exact (limsup_flrwEps_le_of_alignment hn hflrw (diagInv_mul_couplingMatrix fun r ↦ (hlam r).ne')
    (diagCoupling_nonneg fun r ↦ (hlam r).le) (diagCoupling_nonneg hγ)
    (alignMinProj_diagCoupling_nonneg hn hγ hlam) hζ0 (hinner.symm ▸ hcond)).trans_eq
    (by rw [hinner])

private lemma w_sq_decay_at_index {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nn : ∀ r a, 0 ≤ l r a) (hc_nn : ∀ i a, 0 ≤ c i a)
    (hq : ∀ r, 0 ≤ alignMinProj c lInv r) (hw0 : ∀ r, 0 < w t₀ r) (hy0 : ∀ i, 0 < y t₀ i)
    {r : Fin p} (i₀ : Fin m) (hcond : ⟪c i₀ + l r, alignUpperVec c l lInv⟫ < 1) :
    ∃ K > 0, ∃ δ > 0, ∃ t₁ ∈ Ici t₀, ∀ t ∈ Ici t₁,
      w t r ≤ K * Real.exp (-δ * (t - t₁)) ∧
        (w t r) ^ 2 ≤ K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * ∑ j : Fin m, (y t j) ^ 2 := by
  let u := c i₀ + l r; let θ := ⟪u, alignUpperVec c l lInv⟫; let δ := (1 - θ) / 2
  have hδ : 0 < δ := by dsimp only [δ, θ]; linarith
  let S := ∑ a : Fin n, (c i₀ a + l r a); let ε := δ / (S + 1)
  have hS : 0 ≤ S := Finset.sum_nonneg fun a _ ↦ add_nonneg (hc_nn i₀ a) (hl_nn r a)
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hev_x : ∀ᶠ t in atTop, ∀ a : Fin n, x t a ≤ alignUpperVec c l lInv a + ε :=
    eventually_all.mpr fun a ↦ (eventually_lt_of_limsup_lt
      ((limsup_x_le_alignUpperVec hm hsol hlInv hl_nn hq hw0 hy0 a).trans_lt (by linarith))
      (isBoundedUnder_le_of_Ici fun t ht ↦ (x_mem_Icc hsol ht a).2)).mono fun _ h ↦ h.le
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and hev_x)
  have ht₁₀ : t₀ ≤ t₁ := (ht₁ t₁ le_rfl).1
  let C₁ := (t₁ - t₀) - ⟪u, ∫ s in t₀..t₁, x s⟫; let K := (w t₀ r / y t₀ i₀) * Real.exp (-C₁)
  have hK : 0 < K := mul_pos (div_pos (hw0 r) (hy0 i₀)) (Real.exp_pos _)
  refine ⟨K, hK, δ, hδ, t₁, ht₁₀, fun t ht ↦ ?_⟩
  have htt₀ := ht₁₀.trans ht; have hw_t := w_pos_of_init_pos hsol (hw0 r) htt₀
  have hy_t := y_pos_of_init_pos hsol (hy0 i₀) htt₀
  have hdiff : Real.log (y t i₀ / y t₀ i₀) - Real.log (w t r / w t₀ r) =
      (t - t₀) - ⟪u, ∫ s in t₀..t, x s⟫ := by
    rw [log_y_div_init hsol (hy0 i₀) htt₀, log_w_div_init hsol (hw0 r) htt₀,
      show u = c i₀ + l r from rfl, inner_add_left]; ring
  have hint2 : IntervalIntegrable x volume t₁ t :=
    ((hsol.continuousOn_x.mono (Ici_subset_Ici.mpr ht₁₀)).mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hsplit : ⟪u, ∫ s in t₀..t, x s⟫ = ⟪u, ∫ s in t₀..t₁, x s⟫ + ∫ s in t₁..t, ⟪u, x s⟫ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hsol.continuousOn_x.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₁₀) hint2,
      inner_add_right]
    simpa only [innerSL_apply_apply] using congrArg (⟪u, ∫ s in t₀..t₁, x s⟫ + ·)
      ((innerSL ℝ u).intervalIntegral_comp_comm hint2).symm
  have hmono : ∫ s in t₁..t, ⟪u, x s⟫ ≤ (θ + ε * S) * (t - t₁) := by
    refine (intervalIntegral.integral_mono_on ht
      ((((continuousOn_const.inner hsol.continuousOn_x).mono (Ici_subset_Ici.mpr ht₁₀)).mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
      intervalIntegrable_const fun s hs ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    rw [inner_eq_sum]
    refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ((ht₁ s hs.1).2 a)
      (add_nonneg (hc_nn i₀ a) (hl_nn r a))).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    dsimp only [θ, S, u]; rw [inner_eq_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ ↦ by simp)
      (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
  have hεS : ε * S ≤ δ := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  have hlog_ge : C₁ + δ * (t - t₁) ≤ Real.log (y t i₀ / y t₀ i₀) - Real.log (w t r / w t₀ r) := by
    linarith [hdiff, hsplit, hmono, mul_le_mul_of_nonneg_right
      (show δ ≤ 1 - (θ + ε * S) by dsimp only [δ] at hεS ⊢; linarith) (sub_nonneg.mpr ht)]
  have hexp := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_sub, Real.exp_log (div_pos hy_t (hy0 i₀)), Real.exp_log (div_pos hw_t (hw0 r)),
    Real.exp_add] at hexp
  have hw_mul : w t r ≤ K * Real.exp (-δ * (t - t₁)) * y t i₀ := by
    have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ (div_pos hw_t (hw0 r))).mp hexp)
      (mul_nonneg (hw0 r).le (mul_pos (Real.exp_pos (-C₁)) (Real.exp_pos (-δ * (t - t₁)))).le)
    refine (le_of_eq ?_).trans (hmul.trans_eq (by dsimp only [K]; ring))
    rw [Real.exp_neg, show -δ * (t - t₁) = -(δ * (t - t₁)) by ring, Real.exp_neg]
    field_simp [(Real.exp_pos C₁).ne', (Real.exp_pos (δ * (t - t₁))).ne', (hw0 r).ne']
  refine ⟨(hw_mul.trans (mul_le_mul_of_nonneg_left (abs_le.mp
    ((norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere htt₀)).2.2.1 i₀)).2
    (mul_pos hK (Real.exp_pos _)).le)).trans_eq (mul_one _),
    (pow_le_pow_left₀ hw_t.le hw_mul 2).trans ?_⟩
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-δ * (t - t₁)) = -2 * δ * (t - t₁) by norm_num; ring]
  gcongr; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (y t j)) (Finset.mem_univ i₀)

private lemma le_liminf_inner_of_w_decay_exists {n m p : ℕ}
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y)
    (hdiv : Tendsto (fun t ↦ ∫ s in t₀..t, ∑ i : Fin m, (y s i) ^ 2) atTop atTop)
    (hw_dec : ∀ r : Fin p, ∃ K > 0, ∃ δ > 0, ∃ t₁ ∈ Ici t₀, ∀ t ∈ Ici t₁,
      (w t r) ^ 2 ≤ K ^ 2 * Real.exp (-2 * δ * (t - t₁)) * ∑ j : Fin m, (y t j) ^ 2)
    (v : EuclideanSpace ℝ (Fin n)) (A : ℝ) (hA : ∀ i : Fin m, A ≤ ⟪v, c i⟫) :
    A ≤ liminf (fun t ↦ ⟪v, x t⟫) atTop := by
  choose K _ δ hδ t₁ _ hbd using hw_dec
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev_w : ∀ᶠ t in atTop, ∀ r : Fin p,
      |⟪v, l r⟫| * (w t r) ^ 2 ≤ (ε / ((p : ℝ) + 1)) * ∑ j : Fin m, (y t j) ^ 2 :=
    eventually_all.mpr fun r ↦ by
      have hclim := tendsto_mul_exp_neg_sub (|⟪v, l r⟫| * (K r) ^ 2)
        (by linarith [hδ r] : 0 < 2 * δ r) (t₁ r)
      filter_upwards [eventually_ge_atTop (t₁ r), hclim.eventually (Iio_mem_nhds
        (div_pos hε (by positivity : (0 : ℝ) < (p : ℝ) + 1)))] with t ht hct
      rw [show -(2 * δ r) * (t - t₁ r) = -2 * δ r * (t - t₁ r) by ring] at hct
      exact (mul_le_mul_of_nonneg_left (hbd r t ht) (abs_nonneg _)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hct.le
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  obtain ⟨tstar, htstar⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and hev_w)
  have htstar_t₀ : t₀ ≤ tstar := (htstar tstar le_rfl).1
  have hge_w : ∀ t ∈ Ici tstar,
      ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫ ≤ ε * ∑ j : Fin m, (y t j) ^ 2 := fun t ht ↦ by
    refine (Finset.sum_le_sum fun r _ ↦ (show (w t r) ^ 2 * ⟪v, l r⟫ ≤ |⟪v, l r⟫| * (w t r) ^ 2
      by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
        ((htstar t ht).2 r)).trans ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) + 1)]
      nlinarith [hε.le]) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hg_ge : ∀ t ∈ Ici tstar, (-⟪v, x t⟫ + (A - ε)) * ∑ i : Fin m, (y t i) ^ 2 ≤
      -(∑ i : Fin m, (y t i) ^ 2) * ⟪v, x t⟫ + ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫ -
        ∑ r : Fin p, (w t r) ^ 2 * ⟪v, l r⟫ := fun t ht ↦ by
    linarith [hge_w t ht, show A * ∑ i : Fin m, (y t i) ^ 2 ≤ ∑ i : Fin m, (y t i) ^ 2 * ⟪v, c i⟫
      by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
        (mul_comm A _).symm ▸ mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)]
  linarith [le_liminf_of_hasDerivWithinAt_ge_sub_mul
    ((continuousOn_const.inner hsol.continuousOn_x).mono (Ici_subset_Ici.mpr htstar_t₀))
    (hsol.continuousOn_ySq.mono (Ici_subset_Ici.mpr htstar_t₀))
    (fun t ht ↦ (hasDerivWithinAt_inner_x hsol v (htstar_t₀.trans ht)).mono
      (Ici_subset_Ici.mpr htstar_t₀)) hg_ge
    (tendsto_integral_tail hsol.continuousOn_ySq htstar_t₀ hdiv)
    fun t ht ↦ (real_inner_le_norm v (x t)).trans ((mul_le_mul_of_nonneg_left
      (hsol.norm_x_le_one (htstar_t₀.trans ht)) (norm_nonneg _)).trans_eq (mul_one _))]

private lemma rescaled_lower_of_exists {n m p : ℕ} (hm : 0 < m)
    {c : Fin m → EuclideanSpace ℝ (Fin n)} {l : Fin p → EuclideanSpace ℝ (Fin n)}
    {lInv : Matrix (Fin n) (Fin p) ℝ} {t₀ : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {w : ℝ → Fin p → ℝ} {y : ℝ → Fin m → ℝ}
    (hsol : IsRescaledSol c l t₀ x w y) (hlInv : lInv * couplingMatrix l = 1)
    (hl_nn : ∀ r a, 0 ≤ l r a) (hc_nn : ∀ i a, 0 ≤ c i a)
    (hq : ∀ r, 0 ≤ alignMinProj c lInv r) (hw0 : ∀ r, 0 < w t₀ r) (hy0 : ∀ i, 0 < y t₀ i)
    (hcond : ∀ r : Fin p, ∃ i : Fin m, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1) :
    (∀ r : Fin p, Tendsto (fun t ↦ w t r) atTop (𝓝 0)) ∧
      ‖chMinimal c‖ ^ 2 ≤ liminf (fun t ↦ xiAut (x t) (w t)) atTop := by
  choose K hK δ hδ t₁ ht₁ hbd using fun r ↦ let ⟨i₀, hi₀⟩ := hcond r
    w_sq_decay_at_index hm hsol hlInv hl_nn hc_nn hq hw0 hy0 i₀ hi₀
  refine ⟨fun r ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_exp_neg_sub (K r) (hδ r) (t₁ r))
    (eventually_ge_atTop t₀ |>.mono fun t ht ↦ (w_pos_of_init_pos hsol (hw0 r) ht).le)
    (eventually_ge_atTop (t₁ r) |>.mono fun t ht ↦ (hbd r t ht).1), ?_⟩
  have hdiv := tendsto_integral_ySq_atTop_of_alignMinProj_nonneg hm hsol hlInv hq hw0 hy0
  let cInf := chMinimal c
  have hcob_ge := (isBoundedUnder_le_of_Ici fun t ht ↦
    (norm_le_one_of_xiAut_add_sq_eq_one (hsol.sphere ht)).2.2.2).isCoboundedUnder_ge
  rcases eq_or_lt_of_le (norm_nonneg cInf) with hc0 | hc_pos
  · rw [← hc0]; norm_num
    exact le_liminf_of_le hcob_ge (Eventually.of_forall fun t ↦ xiAut_nonneg (x t) (w t))
  · have hinner_lim := le_liminf_inner_of_w_decay_exists hsol hdiv
      (fun r ↦ ⟨K r, hK r, δ r, hδ r, t₁ r, ht₁ r, fun t ht ↦ (hbd r t ht).2⟩) cInf
      (‖cInf‖ ^ 2) (fun i ↦ (real_inner_comm cInf (c i)) ▸
        norm_sq_chMinimal_le_inner hm c (subset_convexHull ℝ (Set.range c) ⟨i, rfl⟩))
    have hbdd_ge := isBoundedUnder_ge_of_Ici (a := -‖cInf‖) fun t ht ↦
      (abs_le.mp ((abs_real_inner_le_norm cInf (x t)).trans ((mul_le_mul_of_nonneg_left
        (hsol.norm_x_le_one ht) (norm_nonneg _)).trans_eq (mul_one _)))).1
    refine le_of_forall_lt_imp_le_of_dense fun u hu ↦ ?_
    rcases le_or_gt u 0 with hu0 | hu_pos
    · exact hu0.trans (le_liminf_of_le hcob_ge (Eventually.of_forall fun t ↦ xiAut_nonneg _ _))
    · let b := Real.sqrt u * ‖cInf‖
      have hb_nn : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hb_lt : b < ‖cInf‖ ^ 2 := by
        simpa [b, sq] using mul_lt_mul_of_pos_right
          ((Real.sqrt_lt_sqrt hu_pos.le hu).trans_eq (Real.sqrt_sq hc_pos.le)) hc_pos
      refine le_liminf_of_le hcob_ge
        ((eventually_lt_of_lt_liminf (hb_lt.trans_le hinner_lim) hbdd_ge).mono fun t ht ↦ ?_)
      have hcs : ⟪cInf, x t⟫ ^ 2 ≤ ‖cInf‖ ^ 2 * xiAut (x t) (w t) :=
        ((pow_le_pow_left₀ (hb_nn.trans ht.le) (real_inner_le_norm cInf (x t)) 2).trans_eq
          (mul_pow _ _ _)).trans (mul_le_mul_of_nonneg_left (by
            rw [xiAut_def]
            linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦ sq_nonneg (w t r)])
            (sq_nonneg _))
      nlinarith [show b ^ 2 = u * ‖cInf‖ ^ 2 by
          dsimp only [b]; rw [mul_pow, Real.sq_sqrt hu_pos.le],
        pow_le_pow_left₀ hb_nn ht.le 2, hcs, sq_pos_of_pos hc_pos]

/-- **Diagonal assisted inflation sandwich (Theorem 5)**: under `0 < n`, `0 ≤ γv i`, `0 < lamv r`,
nontrivial initial axion velocities, and `γv i ^ 2 + lamv i * γv i < (gammaBound d)^2` for all
`i`, all axion kinetic coordinates decay `autW → 0` and `flrwEps` is sandwiched between
`((d - 2) / 4) * ‖chMinimal (diagCoupling γv)‖^2` and `((d - 2) / 4) * ∑ i, γv i ^ 2`. -/
theorem flrwEps_assisted_sandwich {n : ℕ} (hn : 0 < n) {d κ t₀ : ℝ} {Λ : Fin n → ℝ}
    {γv lamv : Fin n → ℝ} (hγ : ∀ i : Fin n, 0 ≤ γv i) (hlam : ∀ r : Fin n, 0 < lamv r)
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin n → ℝ}
    (hflrw : IsPhysicalFLRW d κ Λ (diagCoupling γv) (diagCoupling lamv) t₀ H φ ζ)
    (hζ0 : ∀ r : Fin n, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0)
    (hcond : ∀ i : Fin n, γv i ^ 2 + lamv i * γv i < (gammaBound d) ^ 2) :
    (∀ r : Fin n, Tendsto (fun t ↦ autW d κ t₀ (diagCoupling lamv) H φ ζ t r) atTop (𝓝 0)) ∧
      ((d - 2) / 4) * ‖chMinimal (diagCoupling γv)‖ ^ 2 ≤ liminf (flrwEps t₀ H) atTop ∧
      limsup (flrwEps t₀ H) atTop ≤ ((d - 2) / 4) * ∑ i : Fin n, γv i ^ 2 := by
  have hd := hflrw.1; have hκ := hflrw.2.1; have hHt₀ := hflrw.2.2.2.1 t₀ self_mem_Ici
  have hgpos := gammaBound_pos hd; have hg_sq := sq_pos_of_pos hgpos
  have hα_nn : 0 ≤ (gammaBound d)⁻¹ := (inv_pos.mpr hgpos).le
  let γ := diagCoupling γv; let lam := diagCoupling lamv
  let γv' := fun i ↦ (gammaBound d)⁻¹ * γv i; let lamv' := fun r ↦ (gammaBound d)⁻¹ * lamv r
  let c := diagCoupling γv'; let l := diagCoupling lamv'; let lInv := diagInv lamv'
  have hc_eq : autC d γ = c := by
    ext i a; rw [autC_eq_inv_gammaBound_smul hd]; simp [c, γ, γv', mul_ite]
  have hl_eq : autL d lam = l := by
    ext r a; rw [autL_eq_inv_gammaBound_smul hd]; simp [l, lam, lamv', mul_ite]
  have hγ' : ∀ i, 0 ≤ γv' i := fun i ↦ mul_nonneg hα_nn (hγ i)
  have hlam' : ∀ r, 0 < lamv' r := fun r ↦ mul_pos (inv_pos.mpr hgpos) (hlam r)
  have hcond_aut : ∀ r : Fin n, ∃ i : Fin n, ⟪c i + l r, alignUpperVec c l lInv⟫ < 1 :=
    fun r ↦ ⟨r, by
      rw [alignUpperVec_diagCoupling hn γv' hlam', coordMaxVec_diagCoupling hn hγ',
        inner_add_left, inner_diagCoupling, inner_diagCoupling]
      dsimp only [γv', lamv']
      rw [show (gammaBound d)⁻¹ * γv r * ((gammaBound d)⁻¹ * γv r) +
          (gammaBound d)⁻¹ * lamv r * ((gammaBound d)⁻¹ * γv r) =
          (γv r ^ 2 + lamv r * γv r) / (gammaBound d) ^ 2 by ring]
      exact (div_lt_one hg_sq).mpr (hcond r)⟩
  have hAut := isAutonomousSol_of_isPhysicalFLRW hflrw
  have hf0 : 0 < autF d H t₀ := by rw [autF_def]; exact mul_pos (by linarith) hHt₀
  let s := rescaledTime t₀ (autF d H)
  let σ : Fin n → ℝ := fun r ↦ if 0 < autW d κ t₀ lam H φ ζ t₀ r then 1 else -1
  have hw0 : ∀ r : Fin n, autW d κ t₀ lam H φ ζ t₀ r ≠ 0 := fun r ↦ by
    have hd1 : 0 < d - 1 := by linarith
    have hd2 : 0 < d - 2 := by linarith
    rw [autW_def]; exact mul_ne_zero (mul_ne_zero (div_ne_zero hκ.ne' (by positivity)) (hζ0 r))
      (Real.exp_ne_zero _)
  have hσ_sq : ∀ r : Fin n, (σ r) ^ 2 = 1 := fun r ↦ by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_pos : ∀ r : Fin n, 0 < σ r * autW d κ t₀ lam H φ ζ t₀ r := fun r ↦ by
    dsimp only [σ]
    split_ifs with h <;> [linarith; nlinarith [lt_of_le_of_ne (not_lt.mp h) (hw0 r)]]
  have hxi_eq : ∀ t : ℝ, xiAut ((autX d κ t₀ H φ ∘ s) t)
      (fun r ↦ σ r * (autW d κ t₀ lam H φ ζ ∘ s) t r) =
      xiAut ((autX d κ t₀ H φ ∘ s) t) ((autW d κ t₀ lam H φ ζ ∘ s) t) := fun t ↦ by
    rw [xiAut_def, xiAut_def]; simp only [mul_pow, hσ_sq, one_mul]
  have hres : IsRescaledSol c l t₀ (autX d κ t₀ H φ ∘ s)
      (fun t r ↦ σ r * (autW d κ t₀ lam H φ ζ ∘ s) t r) (autY d κ Λ γ H φ ∘ s) := fun t ht ↦ by
    obtain ⟨hxd, hwd, hyd, hsph⟩ := isRescaledSol_of_isAutonomousSol hAut hf0 t ht
    rw [hc_eq, hl_eq] at hxd; rw [hl_eq] at hwd; rw [hc_eq] at hyd
    exact ⟨hxd.congr_deriv (by dsimp only [γ, lam, s]; simp only [mul_pow, hσ_sq, one_mul]),
      fun r ↦ ((hwd r).const_mul (σ r)).congr_deriv (by ring), hyd, (hxi_eq t).symm ▸ hsph⟩
  have hs0 : s t₀ = t₀ := rescaledTime_init hAut hf0
  obtain ⟨hw_lim, hxi_lo⟩ := rescaled_lower_of_exists hn hres
    (diagInv_mul_couplingMatrix fun r ↦ (hlam' r).ne') (diagCoupling_nonneg fun r ↦ (hlam' r).le)
    (diagCoupling_nonneg hγ') (alignMinProj_diagCoupling_nonneg hn hγ' hlam')
    (fun r ↦ by dsimp only [Function.comp_apply]; rw [hs0]; exact hσ_pos r) (fun i ↦ by
      dsimp only [Function.comp_apply]; rw [hs0]; exact autY_pos hd hκ hflrw.2.2.1 γ φ hHt₀ i)
    hcond_aut
  have hxi_bd : ∀ t ∈ Ici t₀, (0 : ℝ) ≤ xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) ∧
      xiAut (autX d κ t₀ H φ t) (autW d κ t₀ lam H φ ζ t) ≤ 1 := fun t ht ↦
    ⟨xiAut_nonneg _ _, (norm_le_one_of_xiAut_add_sq_eq_one
      (xiAut_add_autY_sq_eq_one hflrw ht)).2.2.2⟩
  refine ⟨fun r ↦ (tendsto_comp_rescaledTime_iff hAut hf0).mpr
    ((mul_zero (σ r) ▸ (hw_lim r).const_mul (σ r)).congr' (Eventually.of_forall fun t ↦ by
      dsimp only [Function.comp_apply]; rw [← mul_assoc, ← sq, hσ_sq r, one_mul])), ?_, ?_⟩
  · rw [liminf_congr (eventually_ge_atTop t₀ |>.mono fun t ht ↦ flrwEps_eq_mul_xiAut hflrw ht)]
    refine (mul_le_liminf_const_mul (A := ‖chMinimal c‖ ^ 2) (by linarith) hxi_bd (by
      rw [← liminf_comp_rescaledTime hAut hf0 hxi_bd]
      exact hxi_lo.trans_eq (liminf_congr (Eventually.of_forall hxi_eq)))).trans' (le_of_eq ?_)
    rw [← hc_eq, chMinimal_autC hn hd γ, norm_smul, Real.norm_of_nonneg hα_nn, mul_pow,
      ← mul_assoc, show (d - 1) * ((gammaBound d)⁻¹) ^ 2 = (d - 2) / 4 by
        rw [inv_pow, gammaBound_sq hd]
        field_simp [show d - 1 ≠ 0 by linarith, show d - 2 ≠ 0 by linarith, hgpos.ne']]
  · by_cases hsum : ∑ i : Fin n, γv i ^ 2 ≤ (gammaBound d) ^ 2
    · exact flrwEps_assisted_upper hn hγ hlam hflrw hζ0 hsum
    · exact (flrwEps_limsup_le_sub_one hflrw).trans (by
        rw [show d - 1 = ((d - 2) / 4) * (gammaBound d) ^ 2 by
          rw [gammaBound_sq hd]; field_simp [show d - 2 ≠ 0 by linarith]]
        exact mul_le_mul_of_nonneg_left (not_le.mp hsum).le (by linarith))

/-- Chiral multiplet field parametrization `ξ^a` of the 4D `N = 1` Kähler STU-model. -/
noncomputable def stuChiralField {n : ℕ} (κ₄ : ℝ) (n_a ζ φ : Fin n → ℝ) (a : Fin n) : ℂ :=
  ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * ζ a : ℂ) +
    Complex.I * (Real.exp ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a) : ℂ)

/-- Definitional equation for `stuChiralField`. -/
theorem stuChiralField_def {n : ℕ} (κ₄ : ℝ) (n_a ζ φ : Fin n → ℝ) (a : Fin n) :
    stuChiralField κ₄ n_a ζ φ a = ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * ζ a : ℂ) +
      Complex.I * (Real.exp ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a) : ℂ) := by rfl

/-- Kähler imaginary-part identity `-I * (ξ^a - star ξ^a) = 2 * exp((√2 / √n_a) κ₄ φ^a)`. -/
theorem stuChiralField_im_diff {n : ℕ} (κ₄ : ℝ) (n_a ζ φ : Fin n → ℝ) (a : Fin n) :
    -Complex.I * (stuChiralField κ₄ n_a ζ φ a - star (stuChiralField κ₄ n_a ζ φ a)) =
      (2 * Real.exp ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a) : ℂ) := by
  rw [stuChiralField_def]; apply Complex.ext <;> simp [-Complex.ofReal_exp]; ring

/-- Kähler scalar potential identity equating the STU inverse-power potential to
`potentialEnergy` with diagonal couplings `γ_{ia} = (√2 m_a / √n_a) δ_{ia}`. -/
theorem stu_kahler_potential_identity {n : ℕ} (κ₄ : ℝ) (V_a n_a m_a φ : Fin n → ℝ) :
    ∑ a : Fin n,
        V_a a / (2 * Real.exp ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a)) ^ (m_a a) =
      potentialEnergy κ₄ (fun a ↦ V_a a / (2 : ℝ) ^ (m_a a))
        (diagCoupling fun a ↦ Real.sqrt 2 * m_a a / Real.sqrt (n_a a)) (WithLp.toLp 2 φ) := by
  rw [potentialEnergy_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_diagCoupling, Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul,
    show -κ₄ * ((Real.sqrt 2 * m_a a / Real.sqrt (n_a a)) * φ a) =
      -(((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a) * m_a a) by ring,
    Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Canonical kinetic-term identity for each STU Kähler multiplet (`n_a a > 0`, `κ₄ > 0`). -/
theorem stu_kahler_kinetic_identity {n : ℕ} {κ₄ : ℝ} (hκ : 0 < κ₄)
    {n_a : Fin n → ℝ} (hn_a : ∀ a : Fin n, 0 < n_a a) (φ dφ dζ : Fin n → ℝ) (a : Fin n) :
    (n_a a / (4 * κ₄ ^ 2 *
        Real.exp (2 * (Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a))) *
      ((Real.sqrt 2 / Real.sqrt (n_a a) * κ₄ * dζ a) ^ 2 +
        (Real.sqrt 2 / Real.sqrt (n_a a) * κ₄ *
          Real.exp ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a) * dφ a) ^ 2) =
      (1 / 2 : ℝ) * (dφ a) ^ 2 +
        (1 / 2 : ℝ) * Real.exp (-κ₄ * (2 * Real.sqrt 2 / Real.sqrt (n_a a)) * φ a) *
          (dζ a) ^ 2 := by
  have hexp_sq : (Real.exp ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a)) ^ 2 =
      Real.exp (2 * (Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [show Real.exp (-κ₄ * (2 * Real.sqrt 2 / Real.sqrt (n_a a)) * φ a) =
      (Real.exp (2 * (Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring]
  simp only [mul_pow, div_pow, Real.sq_sqrt zero_lt_two.le, Real.sq_sqrt (hn_a a).le, hexp_sq]
  field_simp [hκ.ne', (hn_a a).ne', (Real.exp_pos _).ne']; ring

/-- Summed STU Kähler kinetic energy equals `kineticEnergy` with diagonal couplings
`lam_{ra} = (2 * √2 / √n_a) δ_{ra}`. -/
theorem stu_kahler_kinetic_sum_identity {n : ℕ} {κ₄ : ℝ} (hκ : 0 < κ₄)
    {n_a : Fin n → ℝ} (hn_a : ∀ a : Fin n, 0 < n_a a) (φ dφ dζ : Fin n → ℝ) :
    ∑ a : Fin n, (n_a a / (4 * κ₄ ^ 2 *
        Real.exp (2 * (Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a))) *
      ((Real.sqrt 2 / Real.sqrt (n_a a) * κ₄ * dζ a) ^ 2 +
        (Real.sqrt 2 / Real.sqrt (n_a a) * κ₄ *
          Real.exp ((Real.sqrt 2 / Real.sqrt (n_a a)) * κ₄ * φ a) * dφ a) ^ 2) =
      kineticEnergy κ₄ (diagCoupling fun a ↦ 2 * Real.sqrt 2 / Real.sqrt (n_a a))
        (WithLp.toLp 2 φ) (WithLp.toLp 2 dφ) dζ := by
  simp_rw [stu_kahler_kinetic_identity hκ hn_a φ dφ dζ, mul_assoc (1 / 2 : ℝ)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, kineticEnergy_def,
    EuclideanSpace.real_norm_sq_eq]
  congr 1; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [inner_diagCoupling]; congr 2; ring

/-- **Unconditional 4D `N = 1` STU-model slow-roll bound**: for any `0 < n`, `n_a > 0`,
`m_a ≥ 0`, and nontrivial initial axion velocities, `limsup (flrwEps t₀ H) atTop ≤ ∑ a,
(m_a a)^2 / n_a a`. -/
theorem stu_kahler_flrwEps_bound {n : ℕ} (hn : 0 < n) {κ₄ t₀ : ℝ}
    {V_a n_a m_a : Fin n → ℝ} (hn_a : ∀ a : Fin n, 0 < n_a a) (hm_a : ∀ a : Fin n, 0 ≤ m_a a)
    {H : ℝ → ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {ζ : ℝ → Fin n → ℝ}
    (hflrw : IsPhysicalFLRW 4 κ₄ (fun a ↦ V_a a / (2 : ℝ) ^ (m_a a))
      (diagCoupling fun a ↦ Real.sqrt 2 * m_a a / Real.sqrt (n_a a))
      (diagCoupling fun a ↦ 2 * Real.sqrt 2 / Real.sqrt (n_a a)) t₀ H φ ζ)
    (hζ0 : ∀ r : Fin n, derivWithin (fun s ↦ ζ s r) (Ici t₀) t₀ ≠ 0) :
    limsup (flrwEps t₀ H) atTop ≤ ∑ a : Fin n, (m_a a) ^ 2 / n_a a := by
  have hsum_sq : ∑ a : Fin n, (Real.sqrt 2 * m_a a / Real.sqrt (n_a a)) ^ 2 =
      2 * ∑ a : Fin n, (m_a a) ^ 2 / n_a a := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [div_pow, mul_pow, Real.sq_sqrt zero_lt_two.le, Real.sq_sqrt (hn_a a).le]; ring
  by_cases hcase : ∑ a : Fin n, (m_a a) ^ 2 / n_a a ≤ 3
  · exact (flrwEps_assisted_upper hn
        (fun i ↦ div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hm_a i)) (Real.sqrt_nonneg _))
        (fun r ↦ div_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr zero_lt_two))
          (Real.sqrt_pos.mpr (hn_a r)))
      hflrw hζ0 (hsum_sq ▸ gammaBound_four_sq ▸ by linarith)).trans_eq
      (by rw [hsum_sq, epsCoeff_four]; ring)
  · exact (flrwEps_limsup_le_sub_one hflrw).trans (by linarith [not_le.mp hcase])

end AssistedAndSTUModels

section StringToyModel

private noncomputable def toyRotMat : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 5) • !![(2 : ℝ), -1; 1, 2]

/-- Explicit `SO(2)` rotation matrix `(1 / √5) • !![2, -1; 1, 2]` for the 6D type-IIA toy model.
-/
noncomputable def toyRotMatrix : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨toyRotMat, (Matrix.mem_orthogonalGroup_iff' (n := Fin 2) (R := ℝ)).mpr (by
    have hne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [toyRotMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hne] <;> rw [Real.sq_sqrt (by norm_num)] <;> norm_num)⟩

/-- Underlying matrix value of `toyRotMatrix`. -/
theorem toyRotMatrix_val : toyRotMatrix.1 = (1 / Real.sqrt 5) • !![(2 : ℝ), -1; 1, 2] := by rfl

/-- Determinant `det toyRotMatrix = 1` (confirming `SO(2)` membership). -/
theorem toyRotMatrix_det : Matrix.det toyRotMatrix.1 = 1 := by
  rw [toyRotMatrix_val, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne']
  rw [Real.sq_sqrt (by norm_num)]; norm_num

/-- Original potential coupling vector `(-1, 3)` of the 6D type-IIA `H_3`-flux toy model. -/
noncomputable def toyGammaOrig : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 3]]

/-- Original axion coupling vectors `(-2, -1)` and `(-2, 1)` of the 6D type-IIA toy model. -/
noncomputable def toyLamOrig : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-2, -1], WithLp.toLp 2 ![-2, 1]]

/-- Definitional equation for `toyGammaOrig`. -/
theorem toyGammaOrig_def : toyGammaOrig = ![WithLp.toLp 2 ![-1, 3]] := by rfl

/-- Definitional equation for `toyLamOrig`. -/
theorem toyLamOrig_def : toyLamOrig = ![WithLp.toLp 2 ![-2, -1], WithLp.toLp 2 ![-2, 1]] := by rfl

/-- Exact rotated couplings and critical coupling norm `gammaBound 6 = √5` for the toy model. -/
theorem toyModel_rotated_couplings :
    orthAction toyRotMatrix (toyGammaOrig 0) = WithLp.toLp 2 ![-Real.sqrt 5, Real.sqrt 5] ∧
      orthAction toyRotMatrix (toyLamOrig 0) =
        WithLp.toLp 2 ![-(3 : ℝ) / Real.sqrt 5, -(4 : ℝ) / Real.sqrt 5] ∧
      orthAction toyRotMatrix (toyLamOrig 1) = WithLp.toLp 2 ![-Real.sqrt 5, 0] ∧
      gammaBound 6 = Real.sqrt 5 := by
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext a; fin_cases a <;> simp [orthAction_apply, toyRotMatrix_val, toyGammaOrig,
      Fin.sum_univ_two] <;> field_simp [hne] <;> rw [hsq] <;> ring
  · ext a; fin_cases a <;> simp [orthAction_apply, toyRotMatrix_val, toyLamOrig,
      Fin.sum_univ_two] <;> field_simp [hne] <;> ring
  · ext a; fin_cases a
    · simp [orthAction_apply, toyRotMatrix_val, toyLamOrig, Fin.sum_univ_two]
      field_simp [hne]; rw [hsq]; ring
    · simp [orthAction_apply, toyRotMatrix_val, toyLamOrig, Fin.sum_univ_two]
  · rw [gammaBound_def, show (6 - 1 : ℝ) / (6 - 2) = 5 / 4 by norm_num, Real.sqrt_div
      (by norm_num), show Real.sqrt 4 = 2 by rw [← Real.sqrt_sq zero_le_two]; norm_num]; ring

/-- **6D type-IIA toy model kination convergence**: any `IsPhysicalFLRW` cosmology on
`(toyGammaOrig, toyLamOrig)` in `d = 6` converges to pure kination `flrwEps t₀ H → 5`. -/
theorem tendsto_flrwEps_toyModel {κ t₀ : ℝ} {Λ : Fin 1 → ℝ} {H : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {ζ : ℝ → Fin 2 → ℝ}
    (hsol : IsPhysicalFLRW 6 κ Λ toyGammaOrig toyLamOrig t₀ H φ ζ) :
    Tendsto (flrwEps t₀ H) atTop (𝓝 5) := by
  have hrot := isPhysicalFLRW_orthAction toyRotMatrix hsol
  obtain ⟨hg, hl0, hl1, hgb⟩ := toyModel_rotated_couplings
  have hlam_max : coordMax (fun r ↦ orthAction toyRotMatrix (toyLamOrig r)) 1 = 0 := by
    refine le_antisymm ((coordMax_le_iff (by decide : 0 < 2) _ 1 0).mpr fun r ↦ ?_)
      (le_trans (by rw [hl1]; simp) (le_coordMax _ 1 1))
    fin_cases r
    · change (orthAction toyRotMatrix (toyLamOrig 0)).ofLp 1 ≤ 0
      simpa [hl0] using div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg 5)
    · change (orthAction toyRotMatrix (toyLamOrig 1)).ofLp 1 ≤ 0; rw [hl1]; simp
  have hgam_min :
      coordMin (fun i ↦ orthAction toyRotMatrix (toyGammaOrig i)) 1 = Real.sqrt 5 :=
    le_antisymm ((coordMin_le _ 0 1).trans_eq (by rw [hg]; simp))
      ((le_coordMin_iff zero_lt_one _ 1 (Real.sqrt 5)).mpr fun i ↦ by
        rw [Subsingleton.elim i 0, hg]; simp)
  exact (tendsto_flrwEps_sub_one_of_partialMisalignment zero_lt_one hrot
    ⟨1, hlam_max.le, by rw [hlam_max, hgam_min, hgb, add_zero]⟩).trans_eq (by norm_num)

end StringToyModel

section AppendixBStringModels

/-- **Appendix B.1a general `N = 1` SUSY Kähler kinetic identity**: under canonical rescaling
`φ_can a = (l_a a / κ₄) * (√(n_a a) / √2) * φ a` and
`dζ a = (1 / κ₄) * (√(n_a a) / √2) * dθ a`, the Kähler kinetic energy equals `kineticEnergy`
with diagonal axion couplings `lam_{ra} = (2 √2 / √n_a) δ_{ra}`. -/
theorem susy_kahler_kinetic_identity {n : ℕ} {κ₄ : ℝ} (hκ : 0 < κ₄)
    {n_a : Fin n → ℝ} (hn_a : ∀ a : Fin n, 0 < n_a a) (l_a φ dφ dθ : Fin n → ℝ) :
    let φ_can := fun a ↦ (l_a a / κ₄) * (Real.sqrt (n_a a) / Real.sqrt 2) * φ a
    let dφ_can := fun a ↦ (l_a a / κ₄) * (Real.sqrt (n_a a) / Real.sqrt 2) * dφ a
    let dζ := fun a ↦ (1 / κ₄) * (Real.sqrt (n_a a) / Real.sqrt 2) * dθ a
    (∑ a : Fin n, (n_a a / (4 * κ₄ ^ 2)) *
        (Real.exp (-2 * l_a a * φ a) * (dθ a) ^ 2 + (l_a a) ^ 2 * (dφ a) ^ 2)) =
      kineticEnergy κ₄ (diagCoupling fun a ↦ 2 * Real.sqrt 2 / Real.sqrt (n_a a))
        (WithLp.toLp 2 φ_can) (WithLp.toLp 2 dφ_can) dζ := by
  intro φ_can dφ_can dζ
  rw [kineticEnergy_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hexp : -κ₄ * ((2 * Real.sqrt 2 / Real.sqrt (n_a a)) * φ_can a) = -2 * l_a a * φ a := by
    dsimp only [φ_can]
    field_simp [hκ.ne', (Real.sqrt_pos.mpr (hn_a a)).ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [inner_diagCoupling, hexp]; dsimp only [dφ_can, dζ]
  simp only [mul_pow, div_pow, Real.sq_sqrt (hn_a a).le, Real.sq_sqrt zero_lt_two.le]
  field_simp [hκ.ne']; ring

private noncomputable def iibRotMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, 1 / 2]

/-- Explicit `SO(2)` rotation matrix for the Appendix B.1b type-IIB axio-dilaton / Kähler-modulus
example. -/
noncomputable def iibRotMatrix : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨iibRotMat, (Matrix.mem_orthogonalGroup_iff' (n := Fin 2) (R := ℝ)).mpr (by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [iibRotMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)])⟩

/-- Underlying matrix value of `iibRotMatrix`. -/
theorem iibRotMatrix_val :
    iibRotMatrix.1 = !![(1 / 2 : ℝ), -(Real.sqrt 3 / 2); Real.sqrt 3 / 2, 1 / 2] := by rfl

/-- Orthogonality identity `Qᵀ * Q = 1` for `iibRotMatrix`. -/
theorem iibRotMatrix_transpose_mul : iibRotMatrix.1ᵀ * iibRotMatrix.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (n := Fin 2) (R := ℝ)).mp iibRotMatrix.2

/-- Determinant `det iibRotMatrix = 1` (confirming `SO(2)` membership). -/
theorem iibRotMatrix_det : Matrix.det iibRotMatrix.1 = 1 := by
  rw [iibRotMatrix_val, Matrix.det_fin_two_of]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Exact action of `iibRotMatrix` on the type-IIB axion coupling vectors in both positive and
negative exponent conventions. -/
theorem iibRotMatrix_coupling_maps :
    orthAction iibRotMatrix (WithLp.toLp 2 ![2 * Real.sqrt 2, 0]) =
        WithLp.toLp 2 ![Real.sqrt 2, Real.sqrt 6] ∧
      orthAction iibRotMatrix (WithLp.toLp 2 ![0, -(2 * Real.sqrt 6 / 3)]) =
        WithLp.toLp 2 ![Real.sqrt 2, -(Real.sqrt 6 / 3)] ∧
      orthAction iibRotMatrix (WithLp.toLp 2 ![-(2 * Real.sqrt 2), 0]) =
        WithLp.toLp 2 ![-Real.sqrt 2, -Real.sqrt 6] ∧
      orthAction iibRotMatrix (WithLp.toLp 2 ![0, 2 * Real.sqrt 6 / 3]) =
        WithLp.toLp 2 ![-Real.sqrt 2, Real.sqrt 6 / 3] := by
  have h1 : Real.sqrt 3 / 2 * (2 * Real.sqrt 2) = Real.sqrt 6 := by
    rw [show Real.sqrt 3 / 2 * (2 * Real.sqrt 2) = Real.sqrt 3 * Real.sqrt 2 by ring,
      ← Real.sqrt_mul (by norm_num)]; norm_num
  have h2 : Real.sqrt 3 / 2 * (2 * Real.sqrt 6 / 3) = Real.sqrt 2 := by
    rw [show Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 by
        rw [← Real.sqrt_mul (by norm_num)]; norm_num,
      show Real.sqrt 3 / 2 * (2 * (Real.sqrt 3 * Real.sqrt 2) / 3) =
        (Real.sqrt 3) ^ 2 * Real.sqrt 2 / 3 by ring, Real.sq_sqrt (by norm_num)]; ring
  have h3 : (2 : ℝ)⁻¹ * (2 * Real.sqrt 6 / 3) = Real.sqrt 6 / 3 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext a; fin_cases a <;>
    simp [orthAction_apply, iibRotMatrix_val, Fin.sum_univ_two, h1, h2, h3])

/-- Kinetic-energy invariance under `iibRotMatrix`, transforming the canonical type-IIB
axio-dilaton / Kähler-modulus kinetic action to the rotated `(δ̃, σ̃)` basis. -/
theorem iib_kahler_kinetic_rotation (κ₄ φt ωt dφt dωt dC₀ dα : ℝ) :
    kineticEnergy κ₄ ![WithLp.toLp 2 ![-(2 * Real.sqrt 2), 0],
        WithLp.toLp 2 ![0, 2 * Real.sqrt 6 / 3]]
      (WithLp.toLp 2 ![φt, ωt]) (WithLp.toLp 2 ![dφt, dωt]) ![dC₀, dα] =
    kineticEnergy κ₄ ![WithLp.toLp 2 ![-Real.sqrt 2, -Real.sqrt 6],
        WithLp.toLp 2 ![-Real.sqrt 2, Real.sqrt 6 / 3]]
      (orthAction iibRotMatrix (WithLp.toLp 2 ![φt, ωt]))
      (orthAction iibRotMatrix (WithLp.toLp 2 ![dφt, dωt])) ![dC₀, dα] := by
  have heq : (fun r : Fin 2 ↦ orthAction iibRotMatrix (![WithLp.toLp 2 ![-(2 * Real.sqrt 2), 0],
      WithLp.toLp 2 ![0, 2 * Real.sqrt 6 / 3]] r)) =
      ![WithLp.toLp 2 ![-Real.sqrt 2, -Real.sqrt 6],
        WithLp.toLp 2 ![-Real.sqrt 2, Real.sqrt 6 / 3]] := by
    ext r a; fin_cases r <;> [exact congrArg (· a) iibRotMatrix_coupling_maps.2.2.1;
      exact congrArg (· a) iibRotMatrix_coupling_maps.2.2.2]
  rw [← heq]; exact (kineticEnergy_orthAction iibRotMatrix κ₄ _ _ _ _).symm

/-- **Appendix B.1c (repaired) F-theory CY4 complex-structure kinetic identity**: under
`s^a = exp(√(2 / l_a) κ₄ φ^a)` and `θ^a = √(2 / l_a) κ₄ ζ^a`, the Kähler kinetic term equals
`kineticEnergy` with diagonal couplings `(2 * √2 / √l_a) δ_{ab}` (repairing `2 * √(2 * l_a)`). -/
theorem ftheory_cy4_kahler_kinetic_identity {n : ℕ} {κ₄ : ℝ} (hκ : 0 < κ₄)
    {l_a : Fin n → ℝ} (hl_a : ∀ a : Fin n, 0 < l_a a) (φ dφ dζ : Fin n → ℝ) :
    let s := fun a ↦ Real.exp (Real.sqrt (2 / l_a a) * κ₄ * φ a)
    let ds := fun a ↦ Real.sqrt (2 / l_a a) * κ₄ * s a * dφ a
    let dθ := fun a ↦ Real.sqrt (2 / l_a a) * κ₄ * dζ a
    (∑ a : Fin n, (l_a a / (4 * κ₄ ^ 2 * (s a) ^ 2)) * ((dθ a) ^ 2 + (ds a) ^ 2)) =
      kineticEnergy κ₄ (diagCoupling fun a ↦ 2 * Real.sqrt 2 / Real.sqrt (l_a a))
        (WithLp.toLp 2 φ) (WithLp.toLp 2 dφ) dζ := by
  intro s ds dθ
  rw [kineticEnergy_def, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs_ne : s a ≠ 0 := (Real.exp_pos _).ne'
  have hexp_inv : ((s a) ^ 2)⁻¹ =
      Real.exp (-κ₄ * ((2 * Real.sqrt 2 / Real.sqrt (l_a a)) * φ a)) := by
    dsimp only [s]; rw [← Real.exp_nat_mul, ← Real.exp_neg, Real.sqrt_div zero_le_two]; congr 1
    ring
  rw [inner_diagCoupling, ← hexp_inv]; dsimp only [ds, dθ]
  simp only [mul_pow, Real.sq_sqrt (div_nonneg zero_le_two (hl_a a).le)]
  field_simp [hκ.ne', (hl_a a).ne', hs_ne]; ring

/-- **Appendix B.2 RR `(q - 1)`-form axion kinetic exponent identity**. -/
theorem rr_axion_exponent_identity {d κ_d δ σ δt σt q : ℝ} (hd10 : d < 10)
    (hδ : δ = (Real.sqrt (d - 2) / 2) * κ_d * δt)
    (hσ : σ = (1 / Real.sqrt (10 - d)) * κ_d * σt) :
    2 * δ + ((10 - d) - 2 * (q - 1)) * σ =
      Real.sqrt (d - 2) * κ_d * δt -
        ((2 * (q - 1) - (10 - d)) / Real.sqrt (10 - d)) * κ_d * σt := by
  rw [hδ, hσ]; field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 10 - d)).ne']; ring

/-- Specializations of `rr_axion_exponent_identity` to `d = 4, q = 1, 5`, recovering the
`SO(2)`-rotated type-IIB axio-dilaton (`(√2, √6)`) and Kähler-modulus (`(√2, -√6 / 3)`)
exponents. -/
theorem rr_axion_d4_q1_q5 {κ_d δ σ δt σt : ℝ}
    (hδ : δ = (Real.sqrt (4 - 2) / 2) * κ_d * δt)
    (hσ : σ = (1 / Real.sqrt (10 - 4)) * κ_d * σt) :
    (2 * δ + ((10 - 4) - 2 * ((1 : ℝ) - 1)) * σ =
        Real.sqrt 2 * κ_d * δt + Real.sqrt 6 * κ_d * σt) ∧
      (2 * δ + ((10 - 4) - 2 * ((5 : ℝ) - 1)) * σ =
        Real.sqrt 2 * κ_d * δt - (Real.sqrt 6 / 3) * κ_d * σt) := by
  (constructor <;> [rw [rr_axion_exponent_identity (q := 1) (by norm_num) hδ hσ];
    rw [rr_axion_exponent_identity (q := 5) (by norm_num) hδ hσ]]) <;>
  · rw [show (4 - 2 : ℝ) = 2 by norm_num, show (10 - 4 : ℝ) = 6 by norm_num]
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne']; ring_nf
    simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; ring

/-- **Appendix B.2 NSNS `B_2`-axion kinetic exponent identity**. -/
theorem nsns_axion_exponent_identity {d κ_d Φ δ σ σt : ℝ} (hd10 : d < 10)
    (hσ : σ = (1 / Real.sqrt (10 - d)) * κ_d * σt)
    (hΦ : 2 * Φ = 2 * δ + (10 - d) * σ) :
    -2 * Φ + 2 * δ + ((10 - d) - 4) * σ = -(4 * κ_d * σt / Real.sqrt (10 - d)) := by
  rw [show -2 * Φ = -(2 * δ + (10 - d) * σ) by linarith, hσ]
  field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 10 - d)).ne']; ring

/-- **Appendix B.2 Heterotic YM-axion kinetic exponent identity**. -/
theorem ym_axion_exponent_identity {d κ_d Φ δ σ σt : ℝ} (hd10 : d < 10)
    (hσ : σ = (1 / Real.sqrt (10 - d)) * κ_d * σt)
    (hΦ : 2 * Φ = 2 * δ + (10 - d) * σ) :
    -2 * Φ + 2 * δ + ((10 - d) - 2) * σ = -(2 * κ_d * σt / Real.sqrt (10 - d)) := by
  rw [show -2 * Φ = -(2 * δ + (10 - d) * σ) by linarith, hσ]
  field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 10 - d)).ne']; ring

end AppendixBStringModels

end Papers.arxiv_2406_17030
