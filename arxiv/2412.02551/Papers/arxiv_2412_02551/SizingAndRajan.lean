module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Williams, Mathijs Wintraecken,
   "Quasi-optimal interpolation of gradients and vector-fields on protected Delaunay meshes in
   $\mathbb{R}^d$", arXiv:2412.02551, https://arxiv.org/abs/2412.02551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02551.RajanOptimality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sizing Functions, Waldron's Interpolation Bound, and Sizing Constant $C_3$

This module formalizes under standard Lean axioms the $C^2$ sizing-function framework, Waldron's
simplicial piecewise-linear interpolation error bound, and the sizing constant $C_3$ in
$\mathbb{R}^d$:

1. **Sizing functions and local sizing discrepancies**: `invSizingSq` ($1 / \mathcal{D}^2$),
   `IsSizingFunction`, `SatisfiesSizingConstraint`, and intermediate-value point existence
   `exists_point_simplexAffineInterp_eq`.
2. **Essential-supremum and second-derivative operator norms**: `secondDerivPointwiseNorm`,
   `secondDerivLInfNorm`, and `norm_bilinear_eq_sSup_unitBall`.
3. **Waldron's $C^2$ linear interpolation error bound and constant $C_3$**:
   `waldron_linear_interp_error`, `scalarLInfNorm_simplexAffineInterp_sub_le`,
   `sizingConst` ($C_3$), and `inv_simplexDiam_sq_le_sizingConst_sq`.

## Main declarations

* `Papers.«arxiv-2412.02551».invSizingSq`, `Papers.«arxiv-2412.02551».IsSizingFunction`,
  `Papers.«arxiv-2412.02551».SatisfiesSizingConstraint`,
  `Papers.«arxiv-2412.02551».exists_point_simplexAffineInterp_eq`.
* `Papers.«arxiv-2412.02551».secondDerivPointwiseNorm`,
  `Papers.«arxiv-2412.02551».secondDerivLInfNorm`,
  `Papers.«arxiv-2412.02551».norm_bilinear_eq_sSup_unitBall`.
* `Papers.«arxiv-2412.02551».waldron_linear_interp_error`,
  `Papers.«arxiv-2412.02551».scalarLInfNorm_simplexAffineInterp_sub_le`,
  `Papers.«arxiv-2412.02551».sizingConst`,
  `Papers.«arxiv-2412.02551».inv_simplexDiam_sq_le_sizingConst_sq`.

## Source correspondence

* `lipics-v2021-sample-article.tex` (`arXiv:2412.02551v1`):
  * Subsection 3.2: `\label{size_constraint_one}` (`SatisfiesSizingConstraint`),
    `\label{size_constraint_two}` (`exists_point_simplexAffineInterp_eq`).
  * Appendix A.2: `\label{length_scale_one}`, `\label{length_scale_two}`
    (`waldron_linear_interp_error`, `scalarLInfNorm_simplexAffineInterp_sub_le`),
    `norm_bilinear_eq_sSup_unitBall`, `\label{max_upper_bound_diam}`,
    `\label{max_upper_bound_aux}` (`inv_simplexDiam_sq_le_inv_eta_sq`), and
    `inv_simplexDiam_sq_le_sizingConst_sq`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02551

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 5. Sizing Function, Waldron Theorem, and $C_3$ -/

/-- Squared reciprocal $(1 / \mathcal{D}^2)(x) = 1 / (\mathcal{D}(x))^2$. -/
noncomputable def invSizingSq {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := 1 / (D x) ^ 2

/-- Definitional unfolding of `invSizingSq`. -/
@[simp, grind =] theorem invSizingSq_apply {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : invSizingSq D x = 1 / (D x) ^ 2 := rfl

/-- Admissible sizing function on $\Omega \subseteq \mathbb{R}^d$: $\mathcal{D}(x) > 0$ on $\Omega$
and $1 / \mathcal{D}^2 \in C^2(\Omega)$. -/
def IsSizingFunction {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ Ω, 0 < D x) ∧ ContDiffOn ℝ 2 (invSizingSq D) Ω

/-- Definitional equivalence for `IsSizingFunction`. -/
@[simp, grind =] theorem isSizingFunction_iff {d : ℕ} {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsSizingFunction D Ω ↔ (∀ x ∈ Ω, 0 < D x) ∧ ContDiffOn ℝ 2 (invSizingSq D) Ω := Iff.rfl

private noncomputable def simplexAffineInterpMap {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
  ∑ i : Fin (d + 1), g (K.points i) • FiniteElement.barycentricCoord K i

private lemma simplexAffineInterpMap_apply {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexAffineInterpMap K g x = simplexAffineInterp K g x := by
  change (∑ i : Fin (d + 1), g (K.points i) • FiniteElement.barycentricCoord K i) x = _
  have hsum : ∀ s : Finset (Fin (d + 1)),
      (∑ i ∈ s, g (K.points i) • FiniteElement.barycentricCoord K i) x =
        ∑ i ∈ s, FiniteElement.barycentricCoord K i x * g (K.points i) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih, mul_comm]
  exact hsum Finset.univ

private lemma sum_barycentricCoord_smul_points {d : ℕ}
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), FiniteElement.barycentricCoord K i x • K.points i = x := by
  have hx := (FiniteElement.simplexAffineBasis K).affineCombination_coord_eq_self x
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    ((FiniteElement.simplexAffineBasis K).sum_coord_apply_eq_one x)] at hx
  simpa only [FiniteElement.barycentricCoord_def, FiniteElement.simplexAffineBasis_apply] using hx

/-- Local sizing discrepancy constraint on a simplex $K$:
$\min_i \mathcal{D}(p_{K,i})^{-2} \le \Delta(K)^{-2} + \zeta_K \le
\max_i \mathcal{D}(p_{K,i})^{-2}$. -/
def SatisfiesSizingConstraint {d : ℕ} (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (ζ_K : ℝ) : Prop :=
  (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty
      (fun i ↦ invSizingSq D (K.points i)) ≤ 1 / (simplexDiam K) ^ 2 + ζ_K ∧
    1 / (simplexDiam K) ^ 2 + ζ_K ≤
      (Finset.univ : Finset (Fin (d + 1))).sup' Finset.univ_nonempty
        (fun i ↦ invSizingSq D (K.points i))

/-- Definitional equivalence for `SatisfiesSizingConstraint`. -/
@[simp, grind =] theorem satisfiesSizingConstraint_iff {d : ℕ} {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {ζ_K : ℝ} :
    SatisfiesSizingConstraint D K ζ_K ↔
      (Finset.univ : Finset (Fin (d + 1))).inf' Finset.univ_nonempty
          (fun i ↦ invSizingSq D (K.points i)) ≤ 1 / (simplexDiam K) ^ 2 + ζ_K ∧
        1 / (simplexDiam K) ^ 2 + ζ_K ≤
          (Finset.univ : Finset (Fin (d + 1))).sup' Finset.univ_nonempty
            (fun i ↦ invSizingSq D (K.points i)) := Iff.rfl

/-- Under `SatisfiesSizingConstraint D K ζ_K`, there exists a point $x_K \in K$ where
$\mathcal{L}_{[1/\mathcal{D}^2]}(x_K) = \Delta(K)^{-2} + \zeta_K$. -/
theorem exists_point_simplexAffineInterp_eq {d : ℕ} {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} {ζ_K : ℝ}
    (hSz : SatisfiesSizingConstraint D K ζ_K) :
    ∃ x_K ∈ K.closedInterior,
      simplexAffineInterp K (invSizingSq D) x_K = 1 / (simplexDiam K) ^ 2 + ζ_K := by
  obtain ⟨i_min, -, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (d + 1) ↦ invSizingSq D (K.points i))
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Fin (d + 1) ↦ invSizingSq D (K.points i))
  set a := invSizingSq D (K.points i_min); set b := invSizingSq D (K.points i_max)
  set y := 1 / (simplexDiam K) ^ 2 + ζ_K
  have hay : a ≤ y := hi_min ▸ hSz.1; have hyb : y ≤ b := hi_max ▸ hSz.2
  rcases eq_or_lt_of_le (hay.trans hyb) with hab | hlt
  · exact ⟨K.points i_min, K.point_mem_closedInterior i_min,
      by rw [simplexAffineInterp_vertex]; linarith⟩
  · let t : ℝ := (y - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hay) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
    let x_K : EuclideanSpace ℝ (Fin d) := (1 - t) • K.points i_min + t • K.points i_max
    have hx_mem : x_K ∈ K.closedInterior := by
      rw [← K.closedSimplex_eq_closedInterior]
      exact K.convex_closedSimplex (K.point_mem_closedSimplex i_min)
        (K.point_mem_closedSimplex i_max) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    refine ⟨x_K, hx_mem, ?_⟩
    have hw : ∑ idx : Fin 2, (![1 - t, t] : Fin 2 → ℝ) idx = 1 := by simp [Fin.sum_univ_two]
    have hc : Finset.univ.affineCombination ℝ ![K.points i_min, K.points i_max] ![1 - t, t] =
        x_K := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two]; simp [x_K]
    have hm := Finset.univ.map_affineCombination ![K.points i_min, K.points i_max] ![1 - t, t]
      hw (simplexAffineInterpMap K (invSizingSq D))
    rw [← simplexAffineInterpMap_apply, ← hc, hm,
      Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_two]
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      simplexAffineInterpMap_apply, simplexAffineInterp_vertex, smul_eq_mul]
    change (1 - t) * a + t * b = y; dsimp [t]; field_simp [(sub_pos.mpr hlt).ne']; ring

/-- Pointwise operator norm $\|D^2_\Omega g(x)\|$ of the iterated Fréchet derivative within
$\Omega$. -/
noncomputable def secondDerivPointwiseNorm {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖fderivWithin ℝ (fderivWithin ℝ g Ω) Ω x‖

/-- Definitional unfolding of `secondDerivPointwiseNorm`. -/
theorem secondDerivPointwiseNorm_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    secondDerivPointwiseNorm g Ω x = ‖fderivWithin ℝ (fderivWithin ℝ g Ω) Ω x‖ := rfl

/-- Second-derivative $L_\infty(A)$ seminorm $\|g\|_{2, L_\infty(A)}$. -/
noncomputable def secondDerivLInfNorm {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω A : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  scalarLInfNorm (secondDerivPointwiseNorm g Ω) A

/-- Definitional unfolding of `secondDerivLInfNorm`. -/
theorem secondDerivLInfNorm_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω A : Set (EuclideanSpace ℝ (Fin d))) :
    secondDerivLInfNorm g Ω A = scalarLInfNorm (secondDerivPointwiseNorm g Ω) A := rfl

/-- `secondDerivLInfNorm g Ω A` is always nonnegative. -/
theorem secondDerivLInfNorm_nonneg {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω A : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ secondDerivLInfNorm g Ω A :=
  scalarLInfNorm_nonneg _ _

/-- Equivalence between the iterated-CLM operator norm $\|B\|$ and
$\sup_{\|u_1\| \le 1, \|u_2\| \le 1} |B\,u_2\,u_1|$. -/
theorem norm_bilinear_eq_sSup_unitBall {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ‖B‖ = sSup {r : ℝ | ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d),
      ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |B u₂ u₁|} := by
  let S : Set ℝ := {r : ℝ | ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d),
    ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |B u₂ u₁|}
  have h0_mem : (0 : ℝ) ∈ S := ⟨0, 0, by simp, by simp, by simp⟩
  have hle_op : ∀ r ∈ S, r ≤ ‖B‖ := by
    rintro _ ⟨u₁, u₂, hu₁, hu₂, rfl⟩
    calc |B u₂ u₁| = ‖B u₂ u₁‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B u₂‖ * ‖u₁‖ := (B u₂).le_opNorm u₁
      _ ≤ (‖B‖ * ‖u₂‖) * ‖u₁‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u₂) (norm_nonneg _)
      _ ≤ (‖B‖ * 1) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hu₂ (norm_nonneg B)) hu₁
          (norm_nonneg _) (mul_nonneg (norm_nonneg B) zero_le_one)
      _ = ‖B‖ := by ring
  have hbdd : BddAbove S := ⟨‖B‖, hle_op⟩
  have hsup_nn : 0 ≤ sSup S := le_csSup hbdd h0_mem
  refine le_antisymm ?_ (csSup_le ⟨0, h0_mem⟩ hle_op)
  refine B.opNorm_le_bound hsup_nn fun u₂ ↦
    (B u₂).opNorm_le_bound (mul_nonneg hsup_nn (norm_nonneg u₂)) fun u₁ ↦ ?_
  by_cases hu₁0 : u₁ = 0
  · subst hu₁0; simp
  · by_cases hu₂0 : u₂ = 0
    · subst hu₂0; simp
    · have hn₁ : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁0
      have hn₂ : 0 < ‖u₂‖ := norm_pos_iff.mpr hu₂0
      let v₁ := ‖u₁‖⁻¹ • u₁; let v₂ := ‖u₂‖⁻¹ • u₂
      have hv₁ : ‖v₁‖ ≤ 1 := by
        simp [v₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₁.le), inv_mul_cancel₀ hn₁.ne']
      have hv₂ : ‖v₂‖ ≤ 1 := by
        simp [v₂, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₂.le), inv_mul_cancel₀ hn₂.ne']
      have hval : ‖B u₂ u₁‖ = |B v₂ v₁| * ‖u₂‖ * ‖u₁‖ := by
        have hb : B v₂ v₁ = (‖u₂‖⁻¹ * ‖u₁‖⁻¹) * B u₂ u₁ := by
          simp only [v₁, v₂, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hb, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hn₂) (inv_pos.mpr hn₁)),
          Real.norm_eq_abs]
        field_simp [hn₁.ne', hn₂.ne']
      rw [hval]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨v₁, v₂, hv₁, hv₂, rfl⟩) hn₂.le) hn₁.le

/-- Pointwise form of `norm_bilinear_eq_sSup_unitBall` for `secondDerivPointwiseNorm g Ω x`. -/
theorem secondDerivPointwiseNorm_eq_sSup {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    secondDerivPointwiseNorm g Ω x =
      sSup {r : ℝ | ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d),
        ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |fderivWithin ℝ (fderivWithin ℝ g Ω) Ω x u₂ u₁|} :=
  norm_bilinear_eq_sSup_unitBall _

private lemma scalarLInfNorm_le_of_forall {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin d))} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ∈ A, |f x| ≤ M) (hA : MeasurableSet A) : scalarLInfNorm f A ≤ M := by
  rw [scalarLInfNorm_def]
  by_cases hae : AEStronglyMeasurable f (volume.restrict A)
  · have he : MeasureTheory.eLpNorm f ⊤ (volume.restrict A) ≤ ENNReal.ofReal M := by
      rw [MeasureTheory.eLpNorm_exponent_top hae]
      refine MeasureTheory.eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [ae_restrict_mem hA] with x hx
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hf x hx)
    exact ENNReal.toReal_le_of_le_ofReal hM he
  · simp [MeasureTheory.eLpNorm, hae, hM]

private lemma abs_le_scalarLInfNorm_of_continuousOn {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA_comp : IsCompact A) (hA_reg : closure (interior A) = A) (hf_cont : ContinuousOn f A) :
    ∀ x ∈ A, |f x| ≤ scalarLInfNorm f A := by
  have hA_meas : MeasurableSet A := hA_comp.isClosed.measurableSet
  have hf_ae : AEStronglyMeasurable f (volume.restrict A) :=
    hf_cont.aestronglyMeasurable hA_meas
  obtain ⟨C, hC⟩ := (hA_comp.image_of_continuousOn hf_cont.norm).isBounded.exists_pos_norm_le
  have hfin : MeasureTheory.eLpNorm f ⊤ (volume.restrict A) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [MeasureTheory.eLpNorm_exponent_top hf_ae]
    refine MeasureTheory.eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_restrict_mem hA_meas] with y hy
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa using hC.2 (‖f y‖) ⟨y, hy, rfl⟩)
  intro x hx; by_contra hgt; push Not at hgt
  set M := scalarLInfNorm f A
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_cont x hx).norm
    (|f x| - M) (sub_pos.mpr hgt)
  obtain ⟨z, hz_int, hz_ball⟩ := Metric.mem_closure_iff.mp (hA_reg.symm ▸ hx) δ hδ_pos
  rw [dist_comm] at hz_ball
  let W := Metric.ball x δ ∩ interior A
  have hW_pos : volume W ≠ 0 :=
    ((isOpen_ball.inter isOpen_interior).measure_pos volume
      ⟨z, Metric.mem_ball.mpr hz_ball, hz_int⟩).ne'
  have hae_le : ∀ᵐ y ∂(volume.restrict A), |f y| ≤ M := by
    filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := f) (μ := volume.restrict A)] with y hy
    rw [← MeasureTheory.eLpNorm_exponent_top hf_ae] at hy
    have h1 := ENNReal.toReal_mono hfin hy
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] at h1
  have hW_null : volume (W ∩ A) = 0 := by
    rw [← Measure.restrict_apply (isOpen_ball.inter isOpen_interior).measurableSet]
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae_le)
    have hyA : y ∈ A := interior_subset hy.2
    have hdist := hδ hyA (Metric.mem_ball.mp hy.1)
    rw [Real.dist_eq, Real.norm_eq_abs, abs_lt] at hdist
    have hfx_pos : ‖f x‖ = |f x| := Real.norm_eq_abs _
    have hfy_pos : ‖f y‖ = |f y| := Real.norm_eq_abs _
    change ¬|f y| ≤ M
    linarith [hdist.1, hdist.2, hfx_pos, hfy_pos]
  have hWA : W ∩ A = W := inter_eq_self_of_subset_left fun y hy ↦ interior_subset hy.2
  rw [hWA] at hW_null
  exact hW_pos hW_null

private lemma scalarLInfNorm_mono_subset {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) (hB_meas : MeasurableSet B)
    (hf_cont : ContinuousOn f B) {C : ℝ} (hf_bdd : ∀ y ∈ B, |f y| ≤ C) :
    scalarLInfNorm f A ≤ scalarLInfNorm f B := by
  have hf_aeB : AEStronglyMeasurable f (volume.restrict B) := hf_cont.aestronglyMeasurable hB_meas
  have hfin : MeasureTheory.eLpNorm f ⊤ (volume.restrict B) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max C 0)) ?_
    rw [MeasureTheory.eLpNorm_exponent_top hf_aeB]
    refine MeasureTheory.eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_restrict_mem hB_meas] with y hy
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((hf_bdd y hy).trans (le_max_left _ _))
  rw [scalarLInfNorm_def, scalarLInfNorm_def]
  exact ENNReal.toReal_mono hfin
    (MeasureTheory.eLpNorm_mono_measure f (Measure.restrict_mono hAB le_rfl))

private lemma uniqueDiffOn_of_convex_contains_simplex {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_conv : Convex ℝ Ω)
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K.closedInterior ⊆ Ω) :
    UniqueDiffOn ℝ Ω :=
  uniqueDiffOn_convex hΩ_conv
    ((FiniteElement.nonempty_interior_closedInterior K).mono (interior_mono hK))

private lemma second_order_line_taylor_bound {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_ud : UniqueDiffOn ℝ Ω) {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    {x p : EuclideanSpace ℝ (Fin d)}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (p - x) ∈ Ω)
    {M : ℝ}
    (hM_seg : ∀ t ∈ Icc (0 : ℝ) 1, secondDerivPointwiseNorm g Ω (x + t • (p - x)) ≤ M) :
    |g p - g x - fderivWithin ℝ g Ω x (p - x)| ≤ (1 / 2 : ℝ) * M * dist p x ^ 2 := by
  let v := p - x
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • v
  have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) Ω := fun t ht ↦ hseg t ht
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x
  have hdg : DifferentiableOn ℝ g Ω := hg.differentiableOn (by decide)
  have hdg' : DifferentiableOn ℝ (fderivWithin ℝ g Ω) Ω :=
    (hg.fderivWithin hΩ_ud (by norm_num)).differentiableOn one_ne_zero
  let ψ : ℝ → ℝ := fun t ↦ g (γ t) - g x - t * (fderivWithin ℝ g Ω x v)
  let ψ' : ℝ → ℝ := fun t ↦ fderivWithin ℝ g Ω (γ t) v - fderivWithin ℝ g Ω x v
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc (0 : ℝ) 1) t :=
    fun t ht ↦ by
      have h1 : HasDerivWithinAt (fun s ↦ g (γ s)) (fderivWithin ℝ g Ω (γ t) v)
          (Icc (0 : ℝ) 1) t :=
        (hdg (γ t) (hγ_maps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
          (hγ_deriv t).hasDerivWithinAt hγ_maps
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ s * fderivWithin ℝ g Ω x v)
          (fderivWithin ℝ g Ω x v) (Icc (0 : ℝ) 1) t := by
        simpa using (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).mul_const (fderivWithin ℝ g Ω x v)
      exact (h1.sub_const (g x)).sub h2
  let C : ℝ := M * ‖v‖ ^ 2
  have hψ'_bound : ∀ t ∈ Icc (0 : ℝ) 1, ‖ψ' t‖ ≤ C * t := fun t ht ↦ by
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
    let η_fn : ℝ → ℝ := fun s ↦ fderivWithin ℝ g Ω (γ s) v
    let η_fn' : ℝ → ℝ := fun s ↦ fderivWithin ℝ (fderivWithin ℝ g Ω) Ω (γ s) v v
    have hη_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt η_fn (η_fn' s) (Icc (0 : ℝ) t) s :=
      fun s hs ↦ by
        have hmaps_t : MapsTo γ (Icc (0 : ℝ) t) Ω := hγ_maps.mono_left hsub
        have hd2 : HasDerivWithinAt (fun r ↦ fderivWithin ℝ g Ω (γ r))
            (fderivWithin ℝ (fderivWithin ℝ g Ω) Ω (γ s) v) (Icc (0 : ℝ) t) s :=
          (hdg' (γ s) (hmaps_t hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
            (hγ_deriv s).hasDerivWithinAt hmaps_t
        simpa [η_fn, η_fn'] using hd2.clm_apply (hasDerivWithinAt_const s _ v)
    have hη'_le : ∀ s ∈ Ico (0 : ℝ) t, ‖η_fn' s‖ ≤ C := fun s hs ↦ by
      let B := fderivWithin ℝ (fderivWithin ℝ g Ω) Ω (γ s)
      calc ‖η_fn' s‖ = ‖B v v‖ := rfl
        _ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
        _ ≤ (‖B‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg v)
        _ = secondDerivPointwiseNorm g Ω (γ s) * ‖v‖ ^ 2 := by
            rw [secondDerivPointwiseNorm_def]; ring
        _ ≤ M * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right
            (hM_seg s (hsub (Ico_subset_Icc_self hs))) (sq_nonneg _)
    have hseg_t := norm_image_sub_le_of_norm_deriv_le_segment' hη_deriv hη'_le t
      (right_mem_Icc.mpr ht.1)
    have h0 : η_fn 0 = fderivWithin ℝ g Ω x v := by simp [η_fn, γ]
    simpa [ψ', η_fn, h0, sub_zero] using hseg_t
  let B_fn : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * C * t ^ 2
  have hB_deriv : ∀ t : ℝ, HasDerivAt B_fn (C * t) t := fun t ↦ by
    simpa [B_fn, mul_assoc] using
      ((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * C)).congr_deriv (by ring)
  have h1_le := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hψ_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hψ_deriv t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (by simp [ψ, γ, B_fn] : ‖ψ 0‖ ≤ B_fn 0) hB_deriv
    (fun t ht ↦ hψ'_bound t (Ico_subset_Icc_self ht)) (right_mem_Icc.mpr zero_le_one)
  have hψ1 : ψ 1 = g p - g x - fderivWithin ℝ g Ω x (p - x) := by simp [ψ, γ, v]
  rw [hψ1, Real.norm_eq_abs] at h1_le
  refine h1_le.trans_eq ?_; simp only [B_fn, C, v, dist_eq_norm]; ring

/-- **Waldron's linear interpolation error bound (pointwise form)**: for $d \ge 1$, a convex
domain $\Omega \subseteq \mathbb{R}^d$, a $d$-simplex $K \subseteq \Omega$, and $g \in C^2(\Omega)$,
every $x \in K$ satisfies
$|\mathcal{L}_g(x) - g(x)| \le \frac{1}{2} R_{K,\min}^2 \|g\|_{2, L_\infty(K)}$. -/
theorem waldron_linear_interp_error {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_conv : Convex ℝ Ω) (hK : K.closedInterior ⊆ Ω)
    (hg : ContDiffOn ℝ 2 g Ω) :
    ∀ x ∈ K.closedInterior,
      |simplexAffineInterp K g x - g x| ≤
        (1 / 2 : ℝ) * (minContainmentRadius K) ^ 2 * secondDerivLInfNorm g Ω K.closedInterior := by
  have hΩ_ud : UniqueDiffOn ℝ Ω := uniqueDiffOn_of_convex_contains_simplex hΩ_conv hK
  have hg1 : ContDiffOn ℝ 1 (fderivWithin ℝ g Ω) Ω :=
    hg.fderivWithin hΩ_ud (by norm_num)
  have hg2 : ContDiffOn ℝ 0 (fderivWithin ℝ (fderivWithin ℝ g Ω) Ω) Ω :=
    hg1.fderivWithin hΩ_ud (by norm_num)
  have hg2_cont : ContinuousOn (secondDerivPointwiseNorm g Ω) Ω :=
    ContinuousOn.norm (f := fderivWithin ℝ (fderivWithin ℝ g Ω) Ω) hg2.continuousOn
  set M := secondDerivLInfNorm g Ω K.closedInterior
  have hM_pt : ∀ y ∈ K.closedInterior, secondDerivPointwiseNorm g Ω y ≤ M := fun y hy ↦ by
    have habs := abs_le_scalarLInfNorm_of_continuousOn
      (FiniteElement.isCompact_closedInterior K) (FiniteElement.closure_interior_closedInterior K)
      (hg2_cont.mono hK) y hy
    exact (le_abs_self _).trans habs
  have hK_conv : Convex ℝ K.closedInterior := by
    rw [← K.closedSimplex_eq_closedInterior]; exact K.convex_closedSimplex
  intro x hx
  let wK : Fin (d + 1) → ℝ := fun i ↦ FiniteElement.barycentricCoord K i x
  have hw0 := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg K x).mp hx
  have hw1 := FiniteElement.sum_barycentricCoord K x
  have hlin_zero : ∑ i : Fin (d + 1), wK i * fderivWithin ℝ g Ω x (K.points i - x) = 0 := by
    have hsum_zero : ∑ i : Fin (d + 1), wK i • (K.points i - x) = 0 := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, sum_barycentricCoord_smul_points K x, ← Finset.sum_smul, hw1,
        one_smul, sub_self]
    calc ∑ i : Fin (d + 1), wK i * fderivWithin ℝ g Ω x (K.points i - x)
        = ∑ i : Fin (d + 1), fderivWithin ℝ g Ω x (wK i • (K.points i - x)) :=
            Finset.sum_congr rfl fun i _ ↦ (map_smul (fderivWithin ℝ g Ω x) _ _).symm
      _ = fderivWithin ℝ g Ω x (∑ i : Fin (d + 1), wK i • (K.points i - x)) :=
          (map_sum (fderivWithin ℝ g Ω x) _ _).symm
      _ = 0 := by rw [hsum_zero, map_zero]
  have hdiff_eq : simplexAffineInterp K g x - g x =
      ∑ i : Fin (d + 1), wK i * (g (K.points i) - g x - fderivWithin ℝ g Ω x (K.points i - x)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlin_zero, sub_zero, ← Finset.sum_mul,
      hw1, one_mul, simplexAffineInterp_def]
  have hseg_mem : ∀ i : Fin (d + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • (K.points i - x) ∈ K.closedInterior := fun i t ht ↦ by
    rw [show x + t • (K.points i - x) = (1 - t) • x + t • K.points i by
      rw [sub_smul, smul_sub, one_smul]; abel]
    exact hK_conv hx (K.point_mem_closedInterior i) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  rw [hdiff_eq]
  calc |∑ i : Fin (d + 1),
          wK i * (g (K.points i) - g x - fderivWithin ℝ g Ω x (K.points i - x))|
      ≤ ∑ i : Fin (d + 1),
          |wK i * (g (K.points i) - g x - fderivWithin ℝ g Ω x (K.points i - x))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (d + 1), wK i * |g (K.points i) - g x - fderivWithin ℝ g Ω x (K.points i - x)| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw0 i)]
    _ ≤ ∑ i : Fin (d + 1), wK i * ((1 / 2 : ℝ) * M * dist (K.points i) x ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (second_order_line_taylor_bound hΩ_ud hg (fun t ht ↦ hK (hseg_mem i t ht))
            (fun t ht ↦ hM_pt _ (hseg_mem i t ht))) (hw0 i)
    _ = (1 / 2 : ℝ) * M * ∑ i : Fin (d + 1), wK i * dist (K.points i) x ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ (1 / 2 : ℝ) * M * (minContainmentRadius K) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_barycentric_dist_sq_le_minContainmentRadius_sq K x hx)
          (mul_nonneg (by positivity) (secondDerivLInfNorm_nonneg g Ω K.closedInterior))
    _ = (1 / 2 : ℝ) * (minContainmentRadius K) ^ 2 * M := by ring

/-- **Waldron's linear interpolation error bound ($L_\infty(K)$ norm form)**:
$\|\mathcal{L}_g - g\|_{L_\infty(K)} \le \frac{1}{2} R_{K,\min}^2 \|g\|_{2, L_\infty(K)}$. -/
theorem scalarLInfNorm_simplexAffineInterp_sub_le {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_conv : Convex ℝ Ω) (hK : K.closedInterior ⊆ Ω)
    (hg : ContDiffOn ℝ 2 g Ω) :
    scalarLInfNorm (fun x ↦ simplexAffineInterp K g x - g x) K.closedInterior ≤
      (1 / 2 : ℝ) * (minContainmentRadius K) ^ 2 * secondDerivLInfNorm g Ω K.closedInterior :=
  scalarLInfNorm_le_of_forall
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (secondDerivLInfNorm_nonneg g Ω K.closedInterior))
    (waldron_linear_interp_error hΩ_conv hK hg)
    (FiniteElement.isClosed_closedInterior K).measurableSet

/-- Sizing-function and separation constant $C_3$. -/
noncomputable def sizingConst {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (η : ℝ) : ℝ :=
  if h : T.Nonempty then
    Real.sqrt (min
      ((1 / 2 : ℝ) * (T.sup' h minContainmentRadius) ^ 2 *
          secondDerivLInfNorm (invSizingSq D) Ω Ω +
        scalarLInfNorm (invSizingSq D) Ω +
        T.sup' h (fun K ↦ |ζ K|))
      (1 / η ^ 2))
  else 0

/-- Definitional unfolding of `sizingConst`. -/
theorem sizingConst_def {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (η : ℝ) :
    sizingConst Ω T D ζ η =
      if h : T.Nonempty then
        Real.sqrt (min
          ((1 / 2 : ℝ) * (T.sup' h minContainmentRadius) ^ 2 *
              secondDerivLInfNorm (invSizingSq D) Ω Ω +
            scalarLInfNorm (invSizingSq D) Ω +
            T.sup' h (fun K ↦ |ζ K|))
          (1 / η ^ 2))
      else 0 := rfl

/-- `sizingConst` is always nonnegative. -/
theorem sizingConst_nonneg {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d))
    (D : EuclideanSpace ℝ (Fin d) → ℝ)
    (ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ)
    (η : ℝ) : 0 ≤ sizingConst Ω T D ζ η := by
  rw [sizingConst_def]; split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- **Reciprocal squared simplex diameter bound via $C_3$**: on a pseudo-manifold mesh $T$ over an
$(\varepsilon, \overline{\eta})$-net $S \subseteq \Omega$ ($d \ge 1$) with sizing function
$\mathcal{D}$ and sizing discrepancies $\zeta_K$, every $K \in T$ satisfies
$1 / \Delta(K)^2 \le C_3^2$. -/
theorem inv_simplexDiam_sq_le_sizingConst_sq {d : ℕ} [NeZero d]
    {S : Finset (EuclideanSpace ℝ (Fin d))} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {T : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)}
    {D : EuclideanSpace ℝ (Fin d) → ℝ}
    {ζ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d → ℝ} {ε η : ℝ}
    (hNet : IsEpsEtaNet S Ω ε η) (hMesh : IsPseudoManifoldMesh S Ω T)
    (hD : IsSizingFunction D Ω) (hSz : ∀ K ∈ T, SatisfiesSizingConstraint D K (ζ K))
    {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hK : K ∈ T) :
    1 / (simplexDiam K) ^ 2 ≤ (sizingConst Ω T D ζ η) ^ 2 := by
  have hK_sub_Ω : K.closedInterior ⊆ Ω := hMesh.closedInterior_subset_domain hK
  have hΩ_ud := uniqueDiffOn_of_convex_contains_simplex hMesh.convex_domain hK_sub_Ω
  have hg_cont : ContinuousOn (invSizingSq D) Ω := hD.2.continuousOn
  have hg1 : ContDiffOn ℝ 1 (fderivWithin ℝ (invSizingSq D) Ω) Ω :=
    hD.2.fderivWithin hΩ_ud (by norm_num)
  have hg2 : ContDiffOn ℝ 0 (fderivWithin ℝ (fderivWithin ℝ (invSizingSq D) Ω) Ω) Ω :=
    hg1.fderivWithin hΩ_ud (by norm_num)
  have hg2_cont : ContinuousOn (secondDerivPointwiseNorm (invSizingSq D) Ω) Ω :=
    ContinuousOn.norm (f := fderivWithin ℝ (fderivWithin ℝ (invSizingSq D) Ω) Ω) hg2.continuousOn
  obtain ⟨Cg, hCg⟩ :=
    (hMesh.isCompact_domain.image_of_continuousOn hg_cont.norm).isBounded.exists_pos_norm_le
  obtain ⟨Cg2, hCg2⟩ :=
    (hMesh.isCompact_domain.image_of_continuousOn hg2_cont.norm).isBounded.exists_pos_norm_le
  obtain ⟨x_K, hx_K, hx_eq⟩ := exists_point_simplexAffineInterp_eq (hSz K hK)
  have hpt_err := waldron_linear_interp_error hMesh.convex_domain hK_sub_Ω hD.2 x_K hx_K
  have hD_pos_xK : 0 < invSizingSq D x_K :=
    one_div_pos.mpr (pow_pos (hD.1 x_K (hK_sub_Ω hx_K)) 2)
  have hpt_val : |invSizingSq D x_K| ≤ scalarLInfNorm (invSizingSq D) Ω :=
    (abs_le_scalarLInfNorm_of_continuousOn (FiniteElement.isCompact_closedInterior K)
      (FiniteElement.closure_interior_closedInterior K) (hg_cont.mono hK_sub_Ω) x_K hx_K).trans
      (scalarLInfNorm_mono_subset hK_sub_Ω hMesh.measurableSet_domain hg_cont
        fun y hy ↦ by simpa using hCg.2 (‖invSizingSq D y‖) ⟨y, hy, rfl⟩)
  have h2_mono : secondDerivLInfNorm (invSizingSq D) Ω K.closedInterior ≤
      secondDerivLInfNorm (invSizingSq D) Ω Ω :=
    scalarLInfNorm_mono_subset hK_sub_Ω hMesh.measurableSet_domain hg2_cont
      fun y hy ↦ by
        simpa using hCg2.2 (‖secondDerivPointwiseNorm (invSizingSq D) Ω y‖) ⟨y, hy, rfl⟩
  have hR_le : (minContainmentRadius K) ^ 2 ≤ (T.sup' hMesh.nonempty minContainmentRadius) ^ 2 :=
    pow_le_pow_left₀ (minContainmentRadius_nonneg K) (Finset.le_sup' minContainmentRadius hK) 2
  have hζ_le : |ζ K| ≤ T.sup' hMesh.nonempty (fun K' ↦ |ζ K'|) :=
    Finset.le_sup' (fun K' ↦ |ζ K'|) hK
  set B₁ : ℝ := (1 / 2 : ℝ) * (T.sup' hMesh.nonempty minContainmentRadius) ^ 2 *
      secondDerivLInfNorm (invSizingSq D) Ω Ω +
    scalarLInfNorm (invSizingSq D) Ω + T.sup' hMesh.nonempty (fun K' ↦ |ζ K'|)
  have hle_B₁ : 1 / (simplexDiam K) ^ 2 ≤ B₁ := by
    calc 1 / (simplexDiam K) ^ 2
        = (simplexAffineInterp K (invSizingSq D) x_K - invSizingSq D x_K) +
            invSizingSq D x_K - ζ K := by linarith [hx_eq]
      _ ≤ |simplexAffineInterp K (invSizingSq D) x_K - invSizingSq D x_K| +
            |invSizingSq D x_K| + |ζ K| := by
          linarith [le_abs_self (simplexAffineInterp K (invSizingSq D) x_K - invSizingSq D x_K),
            abs_of_pos hD_pos_xK, neg_abs_le (ζ K)]
      _ ≤ (1 / 2 : ℝ) * (minContainmentRadius K) ^ 2 *
            secondDerivLInfNorm (invSizingSq D) Ω K.closedInterior +
            scalarLInfNorm (invSizingSq D) Ω + T.sup' hMesh.nonempty (fun K' ↦ |ζ K'|) :=
          add_le_add (add_le_add hpt_err hpt_val) hζ_le
      _ ≤ B₁ := add_le_add (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hR_le (by positivity))
          h2_mono (secondDerivLInfNorm_nonneg _ _ _) (by positivity)) le_rfl) le_rfl
  have hmin_le : 1 / (simplexDiam K) ^ 2 ≤ min B₁ (1 / η ^ 2) :=
    le_min hle_B₁ (inv_simplexDiam_sq_le_inv_eta_sq hNet (hMesh.simplexVertexSet_subset K hK))
  have hmin_nn : 0 ≤ min B₁ (1 / η ^ 2) := (by positivity : 0 ≤ 1 / (simplexDiam K) ^ 2).trans
    hmin_le
  rw [sizingConst_def, dite_eq_left hMesh.nonempty, Real.sq_sqrt hmin_nn]
  exact hmin_le

end Papers.arxiv_2412_02551
