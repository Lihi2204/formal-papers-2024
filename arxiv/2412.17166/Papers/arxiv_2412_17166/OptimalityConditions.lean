module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Second-order sufficient
   optimality conditions in the calculus of variations", arXiv:2412.17166,
   https://arxiv.org/abs/2412.17166, DOI: https://doi.org/10.1007/s10957-025-02639-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17166.JacobiEquation
public import Papers.arxiv_2412_17166.VariationalForms

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Equivalent Second-Order Conditions and Sufficient Optimality Criteria

Main equivalence theorem (`(C1) ↔ (C2) ↔ (C3) ↔ (C4) ↔ (C5)`) and second-order sufficient
optimality conditions for strict local minimizers in the calculus of variations from William W.
Hager, *Second-order sufficient optimality conditions in the calculus of variations*
(`arXiv:2412.17166`):

1. **Five equivalent second-order conditions (`\label{maintheorem}`)**:
   - `(C1)` `HasPositiveJacobiSol`: existence of a strictly positive solution `u` to the
     Jacobi–Euler equation `(P u')' = Q u` on `[0, 1]`.
   - `(C2)` `HasBoundedRiccatiSol`: existence of a uniformly bounded solution `w` to the Riccati
     equation `w' = w² / P - Q` on `[0, 1]`.
   - `(C3)` `IsCoerciveOnH1Zero`: coercivity `Γ(h) ≥ γ ∫_0^1 (h'² + h²) dx` on `H₀¹(0, 1)` for
     some `γ > 0`.
   - `(C4)` `HasNoConjugatePointsOnUnit`: absence of points `a ∈ (0, 1]` conjugate to `0`.
   - `(C5)` `IsPositiveNormalizedIVPSol`: strict positivity on `(0, 1]` of the normalized
     initial-value solution `jacobiIVPSol P Q 0 1`.
   Proved via the cyclic chain `(C1) → (C2) → (C3) → (C4) → (C5) → (C1)` in
   `secondOrderConditions_tfae` and pairwise equivalences.
2. **Second-order sufficient optimality condition (`\label{second-order}`)**:
   `isStrictLocalMin_of_positiveNormalizedIVPSol` and
   `isStrictLocalMin_mkC1Zero_of_positiveNormalizedIVPSol`, plus the pointwise positive-definite
   Hessian criterion `isStrictLocalMin_of_hessian_posDef` and the harmonic-oscillator
   strict-local-minimum benchmark `isStrictLocalMin_dirichlet_oscillator_of_lt_pi`.

## Main declarations

* `Papers.«arxiv-2412.17166».HasPositiveJacobiSol`,
  `Papers.«arxiv-2412.17166».HasBoundedRiccatiSol`,
  `Papers.«arxiv-2412.17166».IsCoerciveOnH1Zero`,
  `Papers.«arxiv-2412.17166».HasNoConjugatePointsOnUnit`,
  `Papers.«arxiv-2412.17166».IsPositiveNormalizedIVPSol`: the five second-order conditions `(C1)`
  through `(C5)`.
* `Papers.«arxiv-2412.17166».hasBoundedRiccatiSol_of_hasPositiveJacobiSol`,
  `Papers.«arxiv-2412.17166».isCoerciveOnH1Zero_of_hasBoundedRiccatiSol`,
  `Papers.«arxiv-2412.17166».hasNoConjugatePointsOnUnit_of_isCoerciveOnH1Zero`,
  `Papers.«arxiv-2412.17166».isPositiveNormalizedIVPSol_of_hasNoConjugatePointsOnUnit`,
  `Papers.«arxiv-2412.17166».hasPositiveJacobiSol_of_isPositiveNormalizedIVPSol`,
  `Papers.«arxiv-2412.17166».secondOrderConditions_tfae`,
  `Papers.«arxiv-2412.17166».isCoerciveOnH1Zero_iff_isPositiveNormalizedIVPSol`: cyclic
  implications and full equivalence theorem.
* `Papers.«arxiv-2412.17166».isStrictLocalMin_of_positiveNormalizedIVPSol`,
  `Papers.«arxiv-2412.17166».isStrictLocalMin_mkC1Zero_of_positiveNormalizedIVPSol`,
  `Papers.«arxiv-2412.17166».isStrictLocalMin_of_hessian_posDef`,
  `Papers.«arxiv-2412.17166».isStrictLocalMin_dirichlet_oscillator_of_lt_pi`: second-order
  sufficient optimality conditions and benchmark instantiation.

## Source correspondence

Read against `main.tex` (`arXiv:2412.17166`):

* `\label{maintheorem}` (lines 300–467): `Papers.«arxiv-2412.17166».HasPositiveJacobiSol`,
  `Papers.«arxiv-2412.17166».HasBoundedRiccatiSol`,
  `Papers.«arxiv-2412.17166».IsCoerciveOnH1Zero`,
  `Papers.«arxiv-2412.17166».HasNoConjugatePointsOnUnit`,
  `Papers.«arxiv-2412.17166».IsPositiveNormalizedIVPSol`,
  `Papers.«arxiv-2412.17166».secondOrderConditions_tfae`.
* `\label{second-order}` (lines 474–543):
  `Papers.«arxiv-2412.17166».isStrictLocalMin_of_positiveNormalizedIVPSol`,
  `Papers.«arxiv-2412.17166».isStrictLocalMin_mkC1Zero_of_positiveNormalizedIVPSol`.
* Section 1 pointwise positive-definite Hessian sufficiency (lines 137–164):
  `Papers.«arxiv-2412.17166».isStrictLocalMin_of_hessian_posDef`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_17166

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Topology

private theorem h01_le : (0 : ℝ) ≤ 1 := zero_le_one
private theorem h01_lt : (0 : ℝ) < 1 := zero_lt_one

/-! ### 1. The Five Equivalent Second-Order Conditions `(C1)`–`(C5)` -/

/-- Condition `(C1)`: existence of a strictly positive solution `u` to `(P u')' = Q u` on
`[0, 1]`. -/
def HasPositiveJacobiSol (P Q : ℝ → ℝ) : Prop :=
  ∃ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x

/-- Explicit defining formula for `Papers.«arxiv-2412.17166».HasPositiveJacobiSol`. -/
theorem hasPositiveJacobiSol_def (P Q : ℝ → ℝ) :
    HasPositiveJacobiSol P Q =
      (∃ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x) := by rfl

/-- Characterization of `Papers.«arxiv-2412.17166».HasPositiveJacobiSol`. -/
@[simp, grind =]
theorem hasPositiveJacobiSol_iff {P Q : ℝ → ℝ} :
    HasPositiveJacobiSol P Q ↔
      ∃ u : ℝ → ℝ, IsJacobiSolOn P Q u (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 < u x := by rfl

/-- Condition `(C2)`: existence of a uniformly bounded solution `w` to the Riccati equation
`w'(x) = w(x)² / P(x) - Q(x)` on `[0, 1]`. -/
def HasBoundedRiccatiSol (P Q : ℝ → ℝ) : Prop :=
  ∃ w : ℝ → ℝ, IsPaperRiccatiSol P Q w ∧ ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ M

/-- Explicit defining formula for `Papers.«arxiv-2412.17166».HasBoundedRiccatiSol`. -/
theorem hasBoundedRiccatiSol_def (P Q : ℝ → ℝ) :
    HasBoundedRiccatiSol P Q =
      (∃ w : ℝ → ℝ, IsPaperRiccatiSol P Q w ∧ ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ M) := by rfl

/-- Characterization of `Papers.«arxiv-2412.17166».HasBoundedRiccatiSol`. -/
@[simp, grind =]
theorem hasBoundedRiccatiSol_iff {P Q : ℝ → ℝ} :
    HasBoundedRiccatiSol P Q ↔
      ∃ w : ℝ → ℝ, IsPaperRiccatiSol P Q w ∧ ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |w x| ≤ M := by rfl

/-- On compact `[0, 1]`, any solution of `IsPaperRiccatiSol P Q` is continuous and hence
uniformly bounded. -/
theorem hasBoundedRiccatiSol_iff_exists_isPaperRiccatiSol {P Q : ℝ → ℝ} :
    HasBoundedRiccatiSol P Q ↔ ∃ w : ℝ → ℝ, IsPaperRiccatiSol P Q w := by
  refine ⟨fun ⟨w, hw, _⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  exact ⟨w, hw, M, fun x hx ↦ Real.norm_eq_abs _ ▸ hM x hx⟩

/-- Condition `(C3)`: coercivity of the quadratic form `Γ` on `H₀¹(0, 1)`, i.e., there exists
`γ > 0` such that `Γ(h) ≥ γ ∫_0^1 (h'(x)² + h(x)²) dx` for all `h ∈ H₀¹(0, 1)`. -/
def IsCoerciveOnH1Zero (P Q : ℝ → ℝ) : Prop :=
  ∃ γ > 0, ∀ u ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
    γ * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient u x ^ 2 + TauCeti.W1p.value u x ^ 2) ≤
      sobolevQuadForm P Q u

/-- Explicit defining formula for `Papers.«arxiv-2412.17166».IsCoerciveOnH1Zero`. -/
theorem isCoerciveOnH1Zero_def (P Q : ℝ → ℝ) :
    IsCoerciveOnH1Zero P Q =
      (∃ γ > 0, ∀ u ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        γ * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient u x ^ 2 + TauCeti.W1p.value u x ^ 2) ≤
          sobolevQuadForm P Q u) := by rfl

/-- Characterization of `Papers.«arxiv-2412.17166».IsCoerciveOnH1Zero`. -/
@[simp, grind =]
theorem isCoerciveOnH1Zero_iff {P Q : ℝ → ℝ} :
    IsCoerciveOnH1Zero P Q ↔
      ∃ γ > 0, ∀ u ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        γ * ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient u x ^ 2 + TauCeti.W1p.value u x ^ 2) ≤
          sobolevQuadForm P Q u := by rfl

/-- Norm-squared formulation of `Papers.«arxiv-2412.17166».IsCoerciveOnH1Zero` on
`H₀¹(0, 1)`. -/
theorem isCoerciveOnH1Zero_iff_norm_sq {P Q : ℝ → ℝ} :
    IsCoerciveOnH1Zero P Q ↔
      ∃ γ > 0, ∀ u ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        γ * ‖u‖ ^ 2 ≤ sobolevQuadForm P Q u := by
  simp only [isCoerciveOnH1Zero_iff, sobolevNormSq_eq_integral]

/-- Coercivity on `H₀¹(0, 1)` restricts to `C₀¹([0, 1])` with the classical quadratic form
`reducedQuadForm P Q`. -/
theorem IsCoerciveOnH1Zero.le_reducedQuadForm {P Q : ℝ → ℝ} (hcoer : IsCoerciveOnH1Zero P Q) :
    ∃ γ > 0, ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc 0 1) → h 0 = 0 → h 1 = 0 →
      γ * ∫ x in (0 : ℝ)..1, (derivWithin h (Icc 0 1) x ^ 2 + h x ^ 2) ≤
        reducedQuadForm P Q h := by
  obtain ⟨γ, hγ, hbound⟩ := isCoerciveOnH1Zero_iff_norm_sq.1 hcoer
  refine ⟨γ, hγ, fun h hh hh0 hh1 ↦ ?_⟩
  have hmem := w1pOfC1_mem_w1p0Submodule hh hh0 hh1
  have h1 := hbound (w1pOfC1 hh) hmem
  rwa [norm_sq_w1pOfC1 hh, sobolevQuadForm_w1pOfC1 P Q hh] at h1

/-- Condition `(C4)`: every solution `u` of `(P u')' = Q u` on `[0, a]` (`a ∈ (0, 1]`) with
`u(0) = u(a) = 0` vanishes identically on `[0, a]`. -/
def HasNoConjugatePointsOnUnit (P Q : ℝ → ℝ) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ → ℝ,
    IsJacobiSolOn P Q u (Icc 0 a) → u 0 = 0 → u a = 0 → EqOn u 0 (Icc 0 a)

/-- Explicit defining formula for `Papers.«arxiv-2412.17166».HasNoConjugatePointsOnUnit`. -/
theorem hasNoConjugatePointsOnUnit_def (P Q : ℝ → ℝ) :
    HasNoConjugatePointsOnUnit P Q =
      (∀ a ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ → ℝ,
        IsJacobiSolOn P Q u (Icc 0 a) → u 0 = 0 → u a = 0 → EqOn u 0 (Icc 0 a)) := by rfl

/-- Characterization of `Papers.«arxiv-2412.17166».HasNoConjugatePointsOnUnit`. -/
@[simp, grind =]
theorem hasNoConjugatePointsOnUnit_iff {P Q : ℝ → ℝ} :
    HasNoConjugatePointsOnUnit P Q ↔
      ∀ a ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ → ℝ,
        IsJacobiSolOn P Q u (Icc 0 a) → u 0 = 0 → u a = 0 → EqOn u 0 (Icc 0 a) := by rfl

/-- Equivalence between `(C4)` and the absence of points `a ∈ (0, 1]` conjugate to `0`. -/
theorem hasNoConjugatePointsOnUnit_iff_not_isConjugateToZero {P Q : ℝ → ℝ} :
    HasNoConjugatePointsOnUnit P Q ↔ ∀ a ∈ Ioc (0 : ℝ) 1, ¬ IsConjugateToZero P Q a :=
  forall₂_congr fun _ ha ↦ (not_isConjugateToZero_iff ha).symm

/-- Condition `(C5)`: the solution of the initial-value problem `(P u')' = Q u`, `u(0) = 0`,
`u'(0) = 1` is strictly positive on `(0, 1]`. -/
def IsPositiveNormalizedIVPSol (P Q : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioc (0 : ℝ) 1, 0 < jacobiIVPSol P Q 0 1 x

/-- Explicit defining formula for `Papers.«arxiv-2412.17166».IsPositiveNormalizedIVPSol`. -/
theorem isPositiveNormalizedIVPSol_def (P Q : ℝ → ℝ) :
    IsPositiveNormalizedIVPSol P Q = (∀ x ∈ Ioc (0 : ℝ) 1, 0 < jacobiIVPSol P Q 0 1 x) := by rfl

/-- Characterization of `Papers.«arxiv-2412.17166».IsPositiveNormalizedIVPSol`. -/
@[simp, grind =]
theorem isPositiveNormalizedIVPSol_iff {P Q : ℝ → ℝ} :
    IsPositiveNormalizedIVPSol P Q ↔ ∀ x ∈ Ioc (0 : ℝ) 1, 0 < jacobiIVPSol P Q 0 1 x := by rfl

/-! ### 2. Cyclic Implications `(C1) → (C2) → (C3) → (C4) → (C5) → (C1)` -/

/-- `(C1) → (C2)`: a strictly positive Jacobi–Euler solution `u` on `[0, 1]` produces the
uniformly bounded Riccati solution `w = -P u' / u`. -/
theorem hasBoundedRiccatiSol_of_hasPositiveJacobiSol {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x)
    (hC1 : HasPositiveJacobiSol P Q) : HasBoundedRiccatiSol P Q := by
  obtain ⟨u, hu_sol, hu_pos⟩ := hC1
  have hw_ric : IsPaperRiccatiSol P Q (fun x ↦ -(P x * derivWithin u (Icc 0 1) x) / u x) :=
    isPaperRiccatiSol_iff_isRiccatiSolOn.2
      (isRiccatiSolOn_neg_momentum_div h01_lt hP_cont hP_pos hu_sol fun x hx ↦ (hu_pos x hx).ne')
  exact hasBoundedRiccatiSol_iff_exists_isPaperRiccatiSol.2 ⟨_, hw_ric⟩

private lemma integral_sq_le_of_integrating_factor {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Icc 0 1)) :
    ∃ C > 0, ∀ h : ℝ → ℝ, AbsolutelyContinuousOnInterval h 0 1 → h 0 = 0 →
      MemLp (fun t ↦ deriv h t + q t * h t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →
      ∫ t in (0 : ℝ)..1, (deriv h t ^ 2 + h t ^ 2) ≤
        C * ∫ t in (0 : ℝ)..1, (deriv h t + q t * h t) ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let A : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, q s
  let Φ : ℝ → ℝ := fun x ↦ Real.exp (A x)
  have hq_int : IntervalIntegrable q volume 0 1 := hq_cont.intervalIntegrable_of_Icc h01_le
  have hA_ac : AbsolutelyContinuousOnInterval A 0 1 :=
    hq_int.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hA_cont : ContinuousOn A (Icc 0 1) := uIcc_of_le h01_le ▸ hA_ac.continuousOn
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ (Φ t * q t) t := fun t ht ↦ by
    have hA_d : HasDerivAt A (q t) t :=
      integral_hasDerivAt_right
        ((hq_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ((hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hq_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    exact hA_d.exp
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := Real.continuous_exp.comp_continuousOn hA_cont
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 1 :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (uIcc_of_le h01_le ▸ hΦ_cont) countable_empty
      (fun t ht ↦ hΦ_deriv t (by simpa [min_eq_left h01_le, max_eq_right h01_le] using ht))
      ((hΦ_cont.mul hq_cont).intervalIntegrable_of_Icc h01_le)
  obtain ⟨MA0, hMA0⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  obtain ⟨Mq0, hMq0⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
  set MA : ℝ := max MA0 0
  set Mq : ℝ := max Mq0 0
  have hMA_nonneg : 0 ≤ MA := le_max_right _ _
  have hMq_nonneg : 0 ≤ Mq := le_max_right _ _
  have hA_abs : ∀ x ∈ Icc (0 : ℝ) 1, |A x| ≤ MA := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hMA0 x hx).trans (le_max_left _ _)
  have hq_abs : ∀ x ∈ Icc (0 : ℝ) 1, |q x| ≤ Mq := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hMq0 x hx).trans (le_max_left _ _)
  let One_lp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have hOne_ae : One_lp =ᵐ[μ] fun _ ↦ (1 : ℝ) := MemLp.coeFn_toLp (memLp_const (1 : ℝ))
  have hOne_norm : ‖One_lp‖ = 1 := by
    have hsq : ‖One_lp‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq One_lp, L2.inner_def]
      have hint1 : ∫ t, inner ℝ (One_lp t) (One_lp t) ∂μ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hOne_ae] with t ht
        rw [ht, RCLike.inner_apply, conj_trivial]; ring
      rw [hint1, MeasureTheory.integral_const, smul_eq_mul, mul_one]
      simp [μ, Measure.real, Real.volume_Ioo]
    nlinarith [norm_nonneg One_lp]
  set C : ℝ := (2 + 2 * Mq ^ 2 * Real.exp (4 * MA)) + Real.exp (4 * MA)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun h hh_ac hh0 hr_memLp ↦ ?_⟩
  let r : ℝ → ℝ := fun t ↦ deriv h t + q t * h t
  let E : ℝ → ℝ := Φ * h
  have hE_ac : AbsolutelyContinuousOnInterval E 0 1 := hΦ_ac.mul hh_ac
  have hE_deriv_ae : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → deriv E t = Φ t * r t := by
    filter_upwards [hh_ac.ae_differentiableAt] with t hdiff ht
    have ht_uicc : t ∈ uIcc (0 : ℝ) 1 := uIcc_of_le h01_le ▸ Ioo_subset_Icc_self ht
    exact (((hΦ_deriv t ht).mul (hdiff ht_uicc).hasDerivAt).congr_deriv
      (by dsimp only [r]; ring)).deriv
  let R_lp : Lp ℝ 2 μ := hr_memLp.toLp r
  have hR_ae : R_lp =ᵐ[μ] r := MemLp.coeFn_toLp hr_memLp
  have hR_sq_int : ∫ t in (0 : ℝ)..1, r t ^ 2 = ‖R_lp‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le h01_le, integral_Ioc_eq_integral_Ioo,
      ← real_inner_self_eq_norm_sq R_lp, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hR_ae] with t ht
    rw [ht, RCLike.inner_apply, conj_trivial]; ring
  have hL1_le : ∫ t in (0 : ℝ)..1, |r t| ≤ ‖R_lp‖ := by
    let R_abs : Lp ℝ 2 μ := hr_memLp.norm.toLp (fun t ↦ ‖r t‖)
    have hR_abs_ae : R_abs =ᵐ[μ] fun t ↦ |r t| :=
      (MemLp.coeFn_toLp hr_memLp.norm).mono fun t ht ↦ ht.trans (Real.norm_eq_abs _)
    have hR_abs_norm : ‖R_abs‖ = ‖R_lp‖ := by
      have hsq : ‖R_abs‖ ^ 2 = ‖R_lp‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq R_abs, L2.inner_def, ← hR_sq_int,
          intervalIntegral.integral_of_le h01_le, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [hR_abs_ae] with t ht
        rw [ht, RCLike.inner_apply, conj_trivial, ← sq]
        exact sq_abs (r t)
      nlinarith [norm_nonneg R_abs, norm_nonneg R_lp]
    rw [intervalIntegral.integral_of_le h01_le, integral_Ioc_eq_integral_Ioo]
    have hinner : ∫ t, |r t| ∂μ = inner ℝ One_lp R_abs := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hOne_ae, hR_abs_ae] with t h1 hr
      rw [h1, hr, RCLike.inner_apply, conj_trivial]; ring
    rw [hinner]
    exact (real_inner_le_norm One_lp R_abs).trans_eq (by rw [hOne_norm, one_mul, hR_abs_norm])
  have hr_abs_int : IntervalIntegrable (fun t ↦ |r t|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 (hr_memLp.norm.integrable one_le_two)
  have hh_pointwise : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ Real.exp (2 * MA) * ‖R_lp‖ := by
    intro x hx
    have hE_sub : ∫ t in (0 : ℝ)..x, deriv E t = E x - E 0 :=
      (hE_ac.mono (by
        rw [uIcc_of_le h01_le, uIcc_of_le hx.1]
        exact Icc_subset_Icc_right hx.2)).integral_deriv_eq_sub
    have hE0 : E 0 = 0 := by simp [E, hh0]
    have hE_int_eq : E x = ∫ t in (0 : ℝ)..x, Φ t * r t := by
      calc E x = E x - E 0 := by rw [hE0, sub_zero]
        _ = ∫ t in (0 : ℝ)..x, deriv E t := hE_sub.symm
        _ = ∫ t in (0 : ℝ)..x, Φ t * r t := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hE_deriv_ae,
            (Ioo_ae_eq_Ioc : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 1).mem_iff] with
            t ht h1 ht_ioc
          rw [uIoc_of_le hx.1] at ht_ioc
          exact ht ⟨ht_ioc.1, (h1.2 ⟨ht_ioc.1, le_trans ht_ioc.2 hx.2⟩).2⟩
    have hΦr_int : IntervalIntegrable (fun t ↦ Φ t * r t) volume 0 x := by
      have hΦ_bdd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) x), ‖Φ t‖ ≤ Real.exp MA := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hA_abs t ⟨ht.1.le, le_trans ht.2.le hx.2⟩))
      have hr_ioo : IntegrableOn r (Ioo (0 : ℝ) x) volume :=
        IntegrableOn.mono_set (hr_memLp.integrable one_le_two) (Ioo_subset_Ioo_right hx.2)
      have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict (Ioo (0 : ℝ) x)) :=
        ((hΦ_cont.mono (Icc_subset_Icc_right hx.2)).mono Ioo_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioo
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).2 (hr_ioo.bdd_mul hΦ_meas hΦ_bdd)
    have hE_abs : |E x| ≤ Real.exp MA * ∫ t in (0 : ℝ)..1, |r t| := by
      rw [hE_int_eq, ← Real.norm_eq_abs]
      have h1 : ‖∫ t in (0 : ℝ)..x, Φ t * r t‖ ≤ ∫ t in (0 : ℝ)..x, ‖Φ t * r t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
      have hsub_uicc : uIcc (0 : ℝ) x ⊆ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le hx.1, uIcc_of_le h01_le]; exact Icc_subset_Icc_right hx.2
      have h2 : ∫ t in (0 : ℝ)..x, ‖Φ t * r t‖ ≤ ∫ t in (0 : ℝ)..x, Real.exp MA * |r t| := by
        refine intervalIntegral.integral_mono_on hx.1 hΦr_int.norm
          ((hr_abs_int.mono_set hsub_uicc).const_mul _) fun t ht ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 ((le_abs_self _).trans (hA_abs t ⟨ht.1, ht.2.trans hx.2⟩)))
          (abs_nonneg _)
      have h3 : ∫ t in (0 : ℝ)..x, |r t| ≤ ∫ t in (0 : ℝ)..1, |r t| :=
        intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hr_abs_int
      rw [intervalIntegral.integral_const_mul] at h2
      have hexp_pos : 0 ≤ Real.exp MA := (Real.exp_pos _).le
      nlinarith
    have hx_eq : |h x| = Real.exp (-A x) * |E x| := by
      dsimp only [E, Pi.mul_apply, Φ]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg,
        inv_mul_cancel_left₀ (Real.exp_ne_zero _)]
    have hnegA : Real.exp (-A x) ≤ Real.exp MA :=
      Real.exp_le_exp.2 ((neg_le_abs _).trans (hA_abs x hx))
    rw [hx_eq]
    have hprod := mul_le_mul hnegA
      (hE_abs.trans (mul_le_mul_of_nonneg_left hL1_le (Real.exp_pos _).le))
      (abs_nonneg _) (Real.exp_pos _).le
    calc Real.exp (-A x) * |E x|
        ≤ Real.exp MA * (Real.exp MA * ‖R_lp‖) := hprod
      _ = Real.exp (2 * MA) * ‖R_lp‖ := by rw [← mul_assoc, ← Real.exp_add, two_mul]
  have hh_sq_le : ∫ x in (0 : ℝ)..1, h x ^ 2 ≤ Real.exp (4 * MA) * ∫ t in (0 : ℝ)..1, r t ^ 2 := by
    have hh_cont : ContinuousOn h (Icc 0 1) := uIcc_of_le h01_le ▸ hh_ac.continuousOn
    have hint1 : IntervalIntegrable (fun x ↦ h x ^ 2) volume 0 1 :=
      (hh_cont.pow 2).intervalIntegrable_of_Icc h01_le
    have hmono := intervalIntegral.integral_mono_on h01_le hint1 intervalIntegrable_const
      fun x hx ↦ by
        have habs := hh_pointwise x hx
        have hsq : h x ^ 2 ≤ (Real.exp (2 * MA) * ‖R_lp‖) ^ 2 := by
          nlinarith [sq_abs (h x), abs_nonneg (h x), Real.exp_pos (2 * MA), norm_nonneg R_lp]
        calc h x ^ 2 ≤ (Real.exp (2 * MA) * ‖R_lp‖) ^ 2 := hsq
          _ = Real.exp (4 * MA) * ‖R_lp‖ ^ 2 := by
              rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, ← hR_sq_int] at hmono
    exact hmono
  have hdh_memLp : MemLp (deriv h) 2 μ := by
    have hq_h_cont : ContinuousOn (fun t ↦ q t * h t) (Icc 0 1) :=
      hq_cont.mul (uIcc_of_le h01_le ▸ hh_ac.continuousOn)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_h_cont
    have hqh_memLp : MemLp (fun t ↦ q t * h t) 2 μ := by
      refine MemLp.of_bound ((hq_h_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo) B ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
        hB t (Ioo_subset_Icc_self ht)
    have hsub_eq : (fun t ↦ r t - q t * h t) = deriv h := funext fun t ↦ by dsimp only [r]; ring
    exact hsub_eq ▸ hr_memLp.sub hqh_memLp
  have hdh_sq_le : ∫ t in (0 : ℝ)..1, deriv h t ^ 2 ≤
      (2 + 2 * Mq ^ 2 * Real.exp (4 * MA)) * ∫ t in (0 : ℝ)..1, r t ^ 2 := by
    have hdh_ioo : IntegrableOn (fun t ↦ deriv h t ^ 2) (Ioo 0 1) volume := by
      simpa only [IntegrableOn, μ, Real.norm_eq_abs, sq_abs] using hdh_memLp.norm.integrable_sq
    have hr_ioo : IntegrableOn (fun t ↦ r t ^ 2) (Ioo 0 1) volume := by
      simpa only [IntegrableOn, μ, r, Real.norm_eq_abs, sq_abs] using hr_memLp.norm.integrable_sq
    have hint_dh : IntervalIntegrable (fun t ↦ deriv h t ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 hdh_ioo
    have hint_r : IntervalIntegrable (fun t ↦ r t ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 hr_ioo
    have hh_cont : ContinuousOn h (Icc 0 1) := uIcc_of_le h01_le ▸ hh_ac.continuousOn
    have hint_h : IntervalIntegrable (fun t ↦ h t ^ 2) volume 0 1 :=
      (hh_cont.pow 2).intervalIntegrable_of_Icc h01_le
    have hmono := intervalIntegral.integral_mono_on h01_le hint_dh
      ((hint_r.const_mul 2).add (hint_h.const_mul (2 * Mq ^ 2))) fun t ht ↦ by
        have hqt : q t ^ 2 ≤ Mq ^ 2 := by
          have habs := hq_abs t ht
          nlinarith [sq_abs (q t), abs_nonneg (q t)]
        have hsplit : deriv h t ^ 2 ≤ 2 * r t ^ 2 + 2 * (q t * h t) ^ 2 := by
          have heq : deriv h t = r t - q t * h t := by dsimp only [r]; ring
          rw [heq]; nlinarith [sq_nonneg (r t + q t * h t)]
        have hmul : 2 * (q t * h t) ^ 2 ≤ 2 * Mq ^ 2 * h t ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (h t)]
        linarith
    rw [intervalIntegral.integral_add (hint_r.const_mul 2) (hint_h.const_mul (2 * Mq ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hr_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, r t ^ 2 :=
      intervalIntegral.integral_nonneg h01_le fun _ _ ↦ sq_nonneg _
    nlinarith
  have hdh_ioo' : IntegrableOn (fun t ↦ deriv h t ^ 2) (Ioo 0 1) volume := by
    simpa only [IntegrableOn, μ, Real.norm_eq_abs, sq_abs] using hdh_memLp.norm.integrable_sq
  have hint_dh : IntervalIntegrable (fun t ↦ deriv h t ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 hdh_ioo'
  have hint_h : IntervalIntegrable (fun t ↦ h t ^ 2) volume 0 1 :=
    ((uIcc_of_le h01_le ▸ hh_ac.continuousOn).pow 2).intervalIntegrable_of_Icc h01_le
  rw [intervalIntegral.integral_add hint_dh hint_h]
  dsimp only [C]; linarith

/-- `(C2) → (C3)`: a uniformly bounded Riccati solution yields coercivity of `Γ` on `H₀¹(0, 1)`
with some `γ > 0`. -/
theorem isCoerciveOnH1Zero_of_hasBoundedRiccatiSol {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_lb : ∃ α > 0, ∀ x ∈ Icc (0 : ℝ) 1, α ≤ P x)
    (hC2 : HasBoundedRiccatiSol P Q) : IsCoerciveOnH1Zero P Q := by
  obtain ⟨α, hα_pos, hP_ge⟩ := hP_lb
  have hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x := fun x hx ↦ hα_pos.trans_le (hP_ge x hx)
  have hP_ne : ∀ x ∈ Icc (0 : ℝ) 1, P x ≠ 0 := fun x hx ↦ (hP_pos x hx).ne'
  obtain ⟨w, hw, _⟩ := hC2
  let q : ℝ → ℝ := fun x ↦ w x / P x
  have hq_cont : ContinuousOn q (Icc 0 1) := hw.continuousOn.div hP_cont hP_ne
  obtain ⟨C, hC_pos, hbound⟩ := integral_sq_le_of_integrating_factor hq_cont
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  refine ⟨α / C, div_pos hα_pos hC_pos, fun u hu ↦ ?_⟩
  let h : ℝ → ℝ := w1pRep u
  have hh_ac : AbsolutelyContinuousOnInterval h 0 1 := absolutelyContinuousOnInterval_w1pRep u
  have hh0 : h 0 = 0 := (w1pRep_endpoints_of_mem_w1p0Submodule hu).1
  have hqh_memLp : MemLp (fun t ↦ q t * h t) 2 μ := by
    have hqh_cont : ContinuousOn (fun t ↦ q t * h t) (Icc 0 1) :=
      hq_cont.mul (uIcc_of_le h01_le ▸ hh_ac.continuousOn)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hqh_cont
    refine MemLp.of_bound
      ((hqh_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) B ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hB t (Ioo_subset_Icc_self ht)
  have hr_memLp : MemLp (fun t ↦ deriv h t + q t * h t) 2 μ :=
    (memLp_deriv_w1pRep u).add hqh_memLp
  have hsob_eq : sobolevQuadForm P Q u =
      ∫ t in (0 : ℝ)..1, P t * (deriv h t + q t * h t) ^ 2 := by
    rw [sobolevQuadForm_eq_integral_sq_of_riccati hP_cont hQ_cont hP_pos hw hu,
      intervalIntegral.integral_of_le h01_le, intervalIntegral.integral_of_le h01_le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_w1pRep u, gradient_ae_eq_deriv_w1pRep u] with t hv hg
    dsimp only [q, h]; rw [hv, hg]
  have hr_ioo : IntegrableOn (fun t ↦ (deriv h t + q t * h t) ^ 2) (Ioo 0 1) volume := by
    simpa only [IntegrableOn, μ, Real.norm_eq_abs, sq_abs] using hr_memLp.norm.integrable_sq
  have hr_sq_int : IntervalIntegrable (fun t ↦ (deriv h t + q t * h t) ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 hr_ioo
  have hPr_sq_int : IntervalIntegrable (fun t ↦ P t * (deriv h t + q t * h t) ^ 2) volume 0 1 := by
    obtain ⟨BP, hBP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
    refine (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).1 hr_sq_int).bdd_mul (c := BP)
        ((hP_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      hBP t (Ioo_subset_Icc_self ht)
  have hα_le : α * ∫ t in (0 : ℝ)..1, (deriv h t + q t * h t) ^ 2 ≤ sobolevQuadForm P Q u := by
    rw [hsob_eq, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h01_le (hr_sq_int.const_mul α) hPr_sq_int
      fun t ht ↦ mul_le_mul_of_nonneg_right (hP_ge t ht) (sq_nonneg _)
  have hnorm_eq : ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient u t ^ 2 + TauCeti.W1p.value u t ^ 2) =
      ∫ t in (0 : ℝ)..1, (deriv h t ^ 2 + h t ^ 2) := by
    rw [sobolevNormSq_eq_integral, sobolevNormSq_eq_integral_w1pRep]
  have h1 := hbound h hh_ac hh0 hr_memLp
  have h2 : (α / C) * ∫ t in (0 : ℝ)..1, (deriv h t ^ 2 + h t ^ 2) ≤
      α * ∫ t in (0 : ℝ)..1, (deriv h t + q t * h t) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hα_pos.le hC_pos.le)
    have hcancel : (α / C) * (C * ∫ t in (0 : ℝ)..1, (deriv h t + q t * h t) ^ 2) =
        α * ∫ t in (0 : ℝ)..1, (deriv h t + q t * h t) ^ 2 := by
      field_simp [hC_pos.ne']
    linarith
  rw [hnorm_eq]; linarith

/-- `(C3) → (C4)`: coercivity of `Γ` on `H₀¹(0, 1)` implies that no `a ∈ (0, 1]` is conjugate
to `0` (extending a Dirichlet Jacobi–Euler solution on `[0, a]` by zero to `[0, 1]` yields
`Γ(ũ) = 0`). -/
theorem hasNoConjugatePointsOnUnit_of_isCoerciveOnH1Zero {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hC3 : IsCoerciveOnH1Zero P Q) : HasNoConjugatePointsOnUnit P Q := by
  obtain ⟨γ, hγ_pos, hcoer⟩ := hC3
  intro a ha u hu_sol hu0 hua
  let uExt : ℝ → ℝ := fun x ↦ if x ≤ a then u x else 0
  have huExt_left : EqOn uExt u (Icc 0 a) := fun x hx ↦
    ite_eq_left_iff.2 fun h ↦ absurd hx.2 h
  have huExt_right : EqOn uExt 0 (Icc a 1) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · simp [uExt, hua]
    · simp [uExt, not_le.2 hlt]
  have hu_ac_left : AbsolutelyContinuousOnInterval uExt 0 a :=
    ((uIcc_of_le ha.1.le ▸ hu_sol.contDiffOn_one).absolutelyContinuousOnInterval).congr
      (uIcc_of_le ha.1.le ▸ huExt_left.symm)
  have hu_ac_right : AbsolutelyContinuousOnInterval uExt a 1 :=
    (contDiffOn_const.absolutelyContinuousOnInterval).congr
      (uIcc_of_le ha.2 ▸ huExt_right.symm)
  have hu_ac : AbsolutelyContinuousOnInterval uExt 0 1 :=
    (TauCeti.absolutelyContinuousOnInterval_iff_and
      (uIcc_of_le h01_le ▸ ⟨ha.1.le, ha.2⟩)).2 ⟨hu_ac_left, hu_ac_right⟩
  have hderiv_left : ∀ x ∈ Ioo (0 : ℝ) a, deriv uExt x = derivWithin u (Icc 0 a) x := by
    intro x hx
    have hev : uExt =ᶠ[𝓝 x] u := by
      filter_upwards [Iio_mem_nhds hx.2] with t ht using
        ite_eq_left_iff.2 fun h ↦ absurd ht.le h
    rw [hev.deriv_eq, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
  have hderiv_right : ∀ x ∈ Ioo a 1, deriv uExt x = 0 := by
    intro x hx
    have hev : uExt =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioi_mem_nhds hx.1] with t ht using
        ite_eq_right_iff.2 fun h ↦ absurd ht (not_lt.2 h)
    rw [hev.deriv_eq]; simp
  have hduExt_memLp : MemLp (deriv uExt) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hu'_cont := hu_sol.contDiffOn_one.continuousOn_derivWithin (uniqueDiffOn_Icc ha.1) le_rfl
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont
    set M : ℝ := max (max B 0) |deriv uExt a|
    have hM_nonneg : 0 ≤ M := (le_max_right B 0).trans (le_max_left _ _)
    refine MemLp.of_bound (measurable_deriv uExt).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · rw [hderiv_left x ⟨hx.1, hlt⟩]
      exact ((hB x ⟨hx.1.le, hlt.le⟩).trans (le_max_left _ _)).trans (le_max_left _ _)
    · rw [Real.norm_eq_abs]
      exact le_max_right _ _
    · rw [hderiv_right x ⟨hgt, hx.2⟩, Real.norm_eq_abs, abs_zero]
      exact hM_nonneg
  let U : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := w1pOfAC hu_ac hduExt_memLp
  have huExt0 : uExt 0 = 0 := by simp [uExt, ha.1.le, hu0]
  have huExt1 : uExt 1 = 0 := huExt_right ⟨ha.2, le_rfl⟩
  have hU_mem : U ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    w1pOfAC_mem_w1p0Submodule hu_ac hduExt_memLp huExt0 huExt1
  have hGamma_eq : sobolevQuadForm P Q U = 0 := by
    rw [sobolevQuadForm_w1pOfAC P Q hu_ac hduExt_memLp]
    let G : ℝ → ℝ := fun x ↦ P x * deriv uExt x ^ 2 + Q x * uExt x ^ 2
    have hG_int : IntervalIntegrable G volume 0 1 := by
      have hG0 : IntervalIntegrable (fun x ↦ P x * TauCeti.W1p.gradient U x ^ 2 +
          Q x * TauCeti.W1p.value U x ^ 2) volume 0 1 := by
        have h1 : IntegrableOn (fun x ↦ P x * TauCeti.W1p.gradient U x ^ 2) (Ioo 0 1) volume := by
          obtain ⟨BP, hBP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
          have hgrad_sq : Integrable (fun x ↦ TauCeti.W1p.gradient U x ^ 2)
              (volume.restrict (Ioo 0 1)) := by
            simpa only [TopologicalSpace.Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
              (Lp.memLp (TauCeti.W1p.gradient U)).norm.integrable_sq
          refine hgrad_sq.bdd_mul (c := BP)
            ((hP_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using
            hBP x (Ioo_subset_Icc_self hx)
        have h2 : IntegrableOn (fun x ↦ Q x * TauCeti.W1p.value U x ^ 2) (Ioo 0 1) volume := by
          obtain ⟨BQ, hBQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
          have hval_sq : Integrable (fun x ↦ TauCeti.W1p.value U x ^ 2)
              (volume.restrict (Ioo 0 1)) := by
            simpa only [TopologicalSpace.Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
              (Lp.memLp (TauCeti.W1p.value U)).norm.integrable_sq
          refine hval_sq.bdd_mul (c := BQ)
            ((hQ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using
            hBQ x (Ioo_subset_Icc_self hx)
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le h01_le).2 (h1.add h2)
      have hval_ioc : TauCeti.W1p.value U =ᵐ[volume.restrict (uIoc 0 1)] uExt := by
        rw [uIoc_of_le h01_le, ← restrict_Ioo_eq_restrict_Ioc]
        exact value_w1pOfAC_ae hu_ac hduExt_memLp
      have hgrad_ioc : TauCeti.W1p.gradient U =ᵐ[volume.restrict (uIoc 0 1)] deriv uExt := by
        rw [uIoc_of_le h01_le, ← restrict_Ioo_eq_restrict_Ioc]
        exact gradient_w1pOfAC_ae hu_ac hduExt_memLp
      refine hG0.congr_ae ?_
      filter_upwards [hval_ioc, hgrad_ioc] with x hv hg
      simp only [G]; rw [hv, hg]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
      (hG_int.mono_set (by
        rw [uIcc_of_le h01_le, uIcc_of_le ha.1.le]; exact Icc_subset_Icc_right ha.2))
      (hG_int.mono_set (by
        rw [uIcc_of_le h01_le, uIcc_of_le ha.2]; exact Icc_subset_Icc_left ha.1.le))]
    have hleft_zero : ∫ x in (0 : ℝ)..a, G x = 0 := by
      have heq_a : ∫ x in (0 : ℝ)..a, G x =
          ∫ x in (0 : ℝ)..a, (P x * derivWithin u (Icc 0 a) x ^ 2 + Q x * u x ^ 2) := by
        rw [intervalIntegral.integral_of_le ha.1.le, intervalIntegral.integral_of_le ha.1.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp only [G]; rw [hderiv_left x hx, huExt_left (Ioo_subset_Icc_self hx)]
      rw [heq_a]
      exact integral_jacobi_energy_eq_zero ha.1 hu_sol
        (hP_cont.mono (Icc_subset_Icc_right ha.2))
        (hQ_cont.mono (Icc_subset_Icc_right ha.2)) hu0 hua
    have hright_zero : ∫ x in a..1, G x = 0 := by
      rw [intervalIntegral.integral_of_le ha.2, integral_Ioc_eq_integral_Ioo]
      have hae0 : G =ᵐ[volume.restrict (Ioo a 1)] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        simp only [G, Pi.zero_apply]; rw [hderiv_right x hx, huExt_right (Ioo_subset_Icc_self hx)]
        simp
      rw [integral_congr_ae hae0]; simp only [Pi.zero_apply, MeasureTheory.integral_zero]
    rw [hleft_zero, hright_zero, add_zero]
  have hbound := hcoer U hU_mem
  rw [hGamma_eq, sobolevNormSq_eq_integral] at hbound
  have hnorm_zero : ‖U‖ = 0 := by
    have hle0 : ‖U‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖U‖]
    nlinarith [sq_nonneg ‖U‖, norm_nonneg U]
  have hU0 : U = 0 := norm_eq_zero.1 hnorm_zero
  have hval_ae : uExt =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    have hv := value_w1pOfAC_ae hu_ac hduExt_memLp
    have hval0 : TauCeti.W1p.value (0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [show w1pOfAC hu_ac hduExt_memLp = U from rfl, hU0, hval0] at hv
    exact hv.symm.trans (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
  have hu_ae_0a : EqOn u 0 (Ioo (0 : ℝ) a) := by
    have hae_sub : uExt =ᵐ[volume.restrict (Ioo (0 : ℝ) a)] 0 :=
      hval_ae.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ha.2) le_rfl))
    have huExt_cont : ContinuousOn uExt (Ioo (0 : ℝ) a) :=
      (hu_sol.continuousOn.mono Ioo_subset_Icc_self).congr
        (fun x hx ↦ huExt_left (Ioo_subset_Icc_self hx))
    have heq0 : EqOn uExt 0 (Ioo (0 : ℝ) a) :=
      Measure.eqOn_open_of_ae_eq hae_sub isOpen_Ioo huExt_cont continuousOn_const
    intro x hx
    have h0 : uExt x = 0 := heq0 hx
    exact show u x = 0 from by simpa only [uExt, hx.2.le, ↓reduceIte] using h0
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | h0
  · exact hu0
  · rcases eq_or_lt_of_le hx.2 with rfl | ha'
    · exact hua
    · exact hu_ae_0a ⟨h0, ha'⟩

/-- `(C4) → (C5)`: if no point in `(0, 1]` is conjugate to `0`, then the normalized initial-value
solution `jacobiIVPSol P Q 0 1` stays strictly positive on `(0, 1]`. -/
theorem isPositiveNormalizedIVPSol_of_hasNoConjugatePointsOnUnit {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x)
    (hC4 : HasNoConjugatePointsOnUnit P Q) : IsPositiveNormalizedIVPSol P Q := by
  let u : ℝ → ℝ := jacobiIVPSol P Q 0 1
  have hu_sol : IsJacobiSolOn P Q u (Icc 0 1) :=
    isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos 0 1
  have hu0 : u 0 = 0 := jacobiIVPSol_zero_right P Q 0 1
  have hu1 : derivWithin u (Icc 0 1) 0 = 1 :=
    derivWithin_jacobiIVPSol_zero hP_cont hQ_cont hP_pos 0 1
  have hd0 : HasDerivWithinAt u 1 (Icc 0 1) 0 := by
    have hd := (hu_sol.contDiffOn_one.differentiableOn one_ne_zero 0
      (left_mem_Icc.2 h01_le)).hasDerivWithinAt
    rwa [hu1] at hd
  have hslope : Tendsto (fun x ↦ (x - 0)⁻¹ • (u x - u 0)) (𝓝[Icc 0 1 \ {0}] 0) (𝓝 1) :=
    hasDerivWithinAt_iff_tendsto_slope.1 hd0
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.1 hslope (1 / 2) (by norm_num)
  intro a ha
  by_contra! ha_le
  set x₀ : ℝ := min (δ / 2) (a / 2)
  have hx₀_pos : 0 < x₀ := lt_min (by linarith) (by linarith [ha.1])
  have hx₀_lt_δ : x₀ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hx₀_lt_a : x₀ < a := (min_le_right _ _).trans_lt (by linarith [ha.1])
  have hx₀_icc : x₀ ∈ Icc (0 : ℝ) 1 := ⟨hx₀_pos.le, hx₀_lt_a.le.trans ha.2⟩
  have hdist₀ : dist x₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]; exact hx₀_lt_δ
  have hslope_x₀ := hδ_prop ⟨hx₀_icc, hx₀_pos.ne'⟩ hdist₀
  rw [Real.dist_eq, sub_zero, smul_eq_mul, hu0, sub_zero, abs_lt] at hslope_x₀
  have hux₀_pos : 0 < u x₀ := by
    have h1 : 1 / 2 < x₀⁻¹ * u x₀ := by linarith [hslope_x₀.1]
    have hmul := mul_lt_mul_of_pos_left h1 hx₀_pos
    rw [mul_inv_cancel_left₀ hx₀_pos.ne'] at hmul
    linarith
  obtain ⟨b, hb_icc, hub⟩ := intermediate_value_Icc' hx₀_lt_a.le
    (hu_sol.continuousOn.mono (Icc_subset_Icc hx₀_pos.le ha.2)) ⟨ha_le, hux₀_pos.le⟩
  have hb_ioc : b ∈ Ioc (0 : ℝ) 1 := ⟨hx₀_pos.trans_le hb_icc.1, hb_icc.2.trans ha.2⟩
  have hub_zero : EqOn u 0 (Icc 0 b) :=
    hC4 b hb_ioc u (hu_sol.mono_Icc hb_ioc.1 (Icc_subset_Icc_right hb_ioc.2)) hu0 hub
  have hux₀_zero : u x₀ = 0 := hub_zero ⟨hx₀_pos.le, hb_icc.1⟩
  linarith

/-- `(C5) → (C1)`: if `U₀ = jacobiIVPSol P Q 0 1` is strictly positive on `(0, 1]`, then adding a
small positive multiple of `U₁ = jacobiIVPSol P Q 1 0` yields a Jacobi–Euler solution strictly
positive on the entire closed interval `[0, 1]`. -/
theorem hasPositiveJacobiSol_of_isPositiveNormalizedIVPSol {P Q : ℝ → ℝ}
    (hP_cont : ContinuousOn P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x)
    (hC5 : IsPositiveNormalizedIVPSol P Q) : HasPositiveJacobiSol P Q := by
  let U₀ : ℝ → ℝ := jacobiIVPSol P Q 0 1
  let U₁ : ℝ → ℝ := jacobiIVPSol P Q 1 0
  have hU₀_sol : IsJacobiSolOn P Q U₀ (Icc 0 1) :=
    isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos 0 1
  have hU₁_sol : IsJacobiSolOn P Q U₁ (Icc 0 1) :=
    isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos 1 0
  have hU₁_0 : U₁ 0 = 1 := jacobiIVPSol_zero_right P Q 1 0
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.continuousWithinAt_iff.1 (hU₁_sol.continuousOn 0 (left_mem_Icc.2 h01_le)) (1 / 2)
      (by norm_num)
  set δ : ℝ := min (r / 2) 1
  have hδ_pos : 0 < δ := lt_min (by linarith) h01_lt
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hU₁_ge : ∀ x ∈ Icc (0 : ℝ) δ, 1 / 2 ≤ U₁ x := fun x hx ↦ by
    have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hδ_le_one⟩
    have hdist : dist x 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt hδ_lt_r
    have hcl := hr hx_icc hdist
    rw [Real.dist_eq, hU₁_0, abs_lt] at hcl
    linarith [hcl.1]
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₁_sol.continuousOn
  set M₁ : ℝ := max B₁ 1
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le (le_max_right _ _)
  have hU₁_abs : ∀ x ∈ Icc (0 : ℝ) 1, |U₁ x| ≤ M₁ := fun x hx ↦
    (Real.norm_eq_abs _ ▸ hB₁ x hx).trans (le_max_left _ _)
  obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨1, right_mem_Icc.2 hδ_le_one⟩ : (Icc δ 1).Nonempty)
    (hU₀_sol.continuousOn.mono (Icc_subset_Icc_left hδ_pos.le))
  set m : ℝ := U₀ xm
  have hm_pos : 0 < m := hC5 xm ⟨hδ_pos.trans_le hxm_mem.1, hxm_mem.2⟩
  set ε : ℝ := m / (2 * M₁)
  have hε_pos : 0 < ε := div_pos hm_pos (by positivity)
  refine ⟨jacobiIVPSol P Q ε 1, isJacobiSolOn_jacobiIVPSol hP_cont hQ_cont hP_pos ε 1,
    fun x hx ↦ ?_⟩
  have hcomb : jacobiIVPSol P Q ε 1 x = U₀ x + ε * U₁ x := by
    have hlc := jacobiIVPSol_linear_comb P Q 1 ε 0 1 1 0 x
    simpa [U₀, U₁] using hlc
  rw [hcomb]
  rcases le_or_gt x δ with hx_le | hx_gt
  · have hU₀_nonneg : 0 ≤ U₀ x := by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [U₀, jacobiIVPSol_zero_right]
      · exact (hC5 x ⟨hx_pos, hx.2⟩).le
    have hU₁_pos : 0 < ε * U₁ x :=
      mul_pos hε_pos (lt_of_lt_of_le (by norm_num) (hU₁_ge x ⟨hx.1, hx_le⟩))
    linarith
  · have hx_d1 : x ∈ Icc δ 1 := ⟨hx_gt.le, hx.2⟩
    have hm_le : m ≤ U₀ x := hxm_min hx_d1
    have hpert_abs : |ε * U₁ x| ≤ m / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]
      have hmul := mul_le_mul_of_nonneg_left (hU₁_abs x hx) hε_pos.le
      have hcancel : ε * M₁ = m / 2 := by dsimp only [ε]; field_simp [hM₁_pos.ne']
      linarith
    linarith [(abs_le.1 hpert_abs).1]

/-! ### 3. Main Equivalence Theorem (`(C1) ↔ (C2) ↔ (C3) ↔ (C4) ↔ (C5)`) -/

/-- **Main equivalence theorem (`\label{maintheorem}`)**: when `P ∈ C¹([0, 1])` satisfies
`P(x) ≥ α > 0` on `[0, 1]` and `Q ∈ C⁰([0, 1])`, the five second-order conditions `(C1)`,
`(C2)`, `(C3)`, `(C4)`, and `(C5)` are mutually equivalent. -/
theorem secondOrderConditions_tfae {P Q : ℝ → ℝ}
    (hP_c1 : ContDiffOn ℝ 1 P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_lb : ∃ α > 0, ∀ x ∈ Icc (0 : ℝ) 1, α ≤ P x) :
    List.TFAE
      [HasPositiveJacobiSol P Q,
       HasBoundedRiccatiSol P Q,
       IsCoerciveOnH1Zero P Q,
       HasNoConjugatePointsOnUnit P Q,
       IsPositiveNormalizedIVPSol P Q] := by
  obtain ⟨α, hα_pos, hP_ge⟩ := hP_lb
  have hP_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P x := fun x hx ↦ hα_pos.trans_le (hP_ge x hx)
  have hP_cont : ContinuousOn P (Icc 0 1) := hP_c1.continuousOn
  tfae_have 1 → 2 := hasBoundedRiccatiSol_of_hasPositiveJacobiSol hP_cont hP_pos
  tfae_have 2 → 3 := isCoerciveOnH1Zero_of_hasBoundedRiccatiSol hP_cont hQ_cont ⟨α, hα_pos, hP_ge⟩
  tfae_have 3 → 4 := hasNoConjugatePointsOnUnit_of_isCoerciveOnH1Zero hP_cont hQ_cont
  tfae_have 4 → 5 := isPositiveNormalizedIVPSol_of_hasNoConjugatePointsOnUnit hP_cont hQ_cont hP_pos
  tfae_have 5 → 1 := hasPositiveJacobiSol_of_isPositiveNormalizedIVPSol hP_cont hQ_cont hP_pos
  tfae_finish

/-- Equivalence between coercivity `(C3)` on `H₀¹(0, 1)` and positivity `(C5)` on `(0, 1]` of the
normalized Jacobi–Euler initial-value solution. -/
theorem isCoerciveOnH1Zero_iff_isPositiveNormalizedIVPSol {P Q : ℝ → ℝ}
    (hP_c1 : ContDiffOn ℝ 1 P (Icc 0 1)) (hQ_cont : ContinuousOn Q (Icc 0 1))
    (hP_lb : ∃ α > 0, ∀ x ∈ Icc (0 : ℝ) 1, α ≤ P x) :
    IsCoerciveOnH1Zero P Q ↔ IsPositiveNormalizedIVPSol P Q := by
  have htfae := secondOrderConditions_tfae hP_c1 hQ_cont hP_lb
  exact htfae (IsCoerciveOnH1Zero P Q) (by simp) (IsPositiveNormalizedIVPSol P Q) (by simp)

/-! ### 4. Second-Order Sufficient Optimality Conditions and Benchmarks -/

private lemma continuousOn_hessianCoeffs {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (yStar : ↥c1ZeroSubmodule) :
    let y : ℝ → ℝ := c1ZeroFun yStar
    let dy : ℝ → ℝ := derivWithin y (Icc 0 1)
    ContinuousOn (fun x ↦ ((dy x, y x), x)) (Icc 0 1) ∧
    ContinuousOn (fun x ↦ partialZ1Z1 f (dy x, y x) x) (Icc 0 1) ∧
    ContinuousOn (fun x ↦ partialZ1Z2 f (dy x, y x) x) (Icc 0 1) ∧
    ContinuousOn (fun x ↦ partialZ2Z2 f (dy x, y x) x) (Icc 0 1) := by
  let y : ℝ → ℝ := c1ZeroFun yStar
  let dy : ℝ → ℝ := derivWithin y (Icc 0 1)
  have hy_c1 : ContDiffOn ℝ 1 y (Icc 0 1) := contDiffOn_c1ZeroFun yStar
  have hjet_cont : ContinuousOn (fun x ↦ ((dy x, y x), x)) (Icc 0 1) :=
    ((hy_c1.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl).prodMk
      hy_c1.continuousOn).prodMk continuousOn_id
  exact ⟨hjet_cont,
    (continuous_partialZ1Z1 hf).comp_continuousOn hjet_cont,
    (continuous_partialZ1Z2 hf).comp_continuousOn hjet_cont,
    (continuous_partialZ2Z2 hf).comp_continuousOn hjet_cont⟩

private lemma exists_uniform_hessian_ball {f : (ℝ × ℝ) × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (yStar : ↥c1ZeroSubmodule) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : ↥c1ZeroSubmodule, ‖h‖ < δ → ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      let z : ℝ × ℝ := (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x)
      let w : ℝ × ℝ := (derivWithin (c1ZeroFun h) (Icc 0 1) x, c1ZeroFun h x)
      |partialZ1Z1 f (z + s • w) x - partialZ1Z1 f z x| < ε ∧
      |partialZ1Z2 f (z + s • w) x - partialZ1Z2 f z x| < ε ∧
      |partialZ2Z2 f (z + s • w) x - partialZ2Z2 f z x| < ε := by
  set M : ℝ := ‖yStar‖
  have hM_nonneg : 0 ≤ M := norm_nonneg yStar
  let K : Set ((ℝ × ℝ) × ℝ) :=
    (Icc (-M - 1) (M + 1) ×ˢ Icc (-M - 1) (M + 1)) ×ˢ Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  have hunif11 : UniformContinuous (fun p : K ↦ partialZ1Z1 f p.1.1 p.1.2) :=
    CompactSpace.uniformContinuous_of_continuous
      ((continuous_partialZ1Z1 hf).comp continuous_subtype_val)
  have hunif12 : UniformContinuous (fun p : K ↦ partialZ1Z2 f p.1.1 p.1.2) :=
    CompactSpace.uniformContinuous_of_continuous
      ((continuous_partialZ1Z2 hf).comp continuous_subtype_val)
  have hunif22 : UniformContinuous (fun p : K ↦ partialZ2Z2 f p.1.1 p.1.2) :=
    CompactSpace.uniformContinuous_of_continuous
      ((continuous_partialZ2Z2 hf).comp continuous_subtype_val)
  obtain ⟨δ₁₁, hδ₁₁, h11⟩ := Metric.uniformContinuous_iff.1 hunif11 ε hε
  obtain ⟨δ₁₂, hδ₁₂, h12⟩ := Metric.uniformContinuous_iff.1 hunif12 ε hε
  obtain ⟨δ₂₂, hδ₂₂, h22⟩ := Metric.uniformContinuous_iff.1 hunif22 ε hε
  set δ : ℝ := min 1 (min δ₁₁ (min δ₁₂ δ₂₂))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min hδ₁₁ (lt_min hδ₁₂ hδ₂₂))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le11 : δ ≤ δ₁₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le12 : δ ≤ δ₁₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le22 : δ ≤ δ₂₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ_pos, fun h hh x hx s hs ↦ ?_⟩
  dsimp only
  set z : ℝ × ℝ := (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x)
  set w : ℝ × ℝ := (derivWithin (c1ZeroFun h) (Icc 0 1) x, c1ZeroFun h x)
  have hyStar_bnd : |z.1| ≤ M ∧ |z.2| ≤ M := by
    have hnorm : M = max ‖yStar.1.1‖ ‖yStar.1.2‖ := norm_c1ZeroSubmodule_eq yStar
    have h1 : |c1ZeroFun yStar x| ≤ ‖yStar.1.1‖ := by
      rw [c1ZeroFun_def, c1Fun_def, c1ZeroToC1_def, projIcc_of_mem h01_le hx]
      exact Real.norm_eq_abs _ ▸ yStar.1.1.norm_coe_le_norm ⟨x, hx⟩
    have h2 : |derivWithin (c1ZeroFun yStar) (Icc 0 1) x| ≤ ‖yStar.1.2‖ := by
      rw [derivWithin_c1ZeroFun yStar hx, c1DerivFun_def, c1ZeroToC1_def, projIcc_of_mem h01_le hx]
      exact Real.norm_eq_abs _ ▸ yStar.1.2.norm_coe_le_norm ⟨x, hx⟩
    exact ⟨h2.trans ((le_max_right _ _).trans hnorm.ge),
      h1.trans ((le_max_left _ _).trans hnorm.ge)⟩
  have hw_bnd : |w.1| < δ ∧ |w.2| < δ := by
    have hpt := (norm_c1Zero_lt_iff (hδ_pos.trans_le le_rfl)).1 (hh.trans_le le_rfl) x hx
    exact ⟨hpt.2, hpt.1⟩
  have hz_mem : (z, x) ∈ K := by
    refine ⟨⟨⟨by linarith [abs_le.1 hyStar_bnd.1], by linarith [abs_le.1 hyStar_bnd.1]⟩,
      ⟨by linarith [abs_le.1 hyStar_bnd.2], by linarith [abs_le.1 hyStar_bnd.2]⟩⟩, hx⟩
  have hzw_mem : (z + s • w, x) ∈ K := by
    have hs1 : |s * w.1| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans
        (by simpa using hw_bnd.1.le.trans hδ_le1)
    have hs2 : |s * w.2| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans
        (by simpa using hw_bnd.2.le.trans hδ_le1)
    refine ⟨⟨⟨by simp [z, w]; linarith [abs_le.1 hyStar_bnd.1, abs_le.1 hs1],
        by simp [z, w]; linarith [abs_le.1 hyStar_bnd.1, abs_le.1 hs1]⟩,
      ⟨by simp [z, w]; linarith [abs_le.1 hyStar_bnd.2, abs_le.1 hs2],
        by simp [z, w]; linarith [abs_le.1 hyStar_bnd.2, abs_le.1 hs2]⟩⟩, hx⟩
  have hdist_lt : dist (⟨(z + s • w, x), hzw_mem⟩ : K) ⟨(z, x), hz_mem⟩ < δ := by
    change dist (z + s • w, x) (z, x) < δ
    rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg), Prod.dist_eq]
    refine max_lt ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Real.dist_eq, add_sub_cancel_left,
        abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans_lt (by simpa using hw_bnd.1)
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Real.dist_eq, add_sub_cancel_left,
        abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans_lt (by simpa using hw_bnd.2)
  exact ⟨Real.dist_eq _ _ ▸ h11 (hdist_lt.trans_le hδ_le11),
    Real.dist_eq _ _ ▸ h12 (hdist_lt.trans_le hδ_le12),
    Real.dist_eq _ _ ▸ h22 (hdist_lt.trans_le hδ_le22)⟩

/-- **General coercivity-based second-order sufficient optimality condition** (Section 1, eq.
(1.7)): if `f ∈ C²`, `y* ∈ C₀¹([0, 1])` solves Euler's equation, and the second-variation
Hessian quadratic form `Ω` is coercive on `C₀¹([0, 1])` with constant `γ > 0`, then `y*` is a
strict local minimizer of `F` in `C₀¹([0, 1])`. -/
theorem isStrictLocalMin_of_hessianQuadForm_coercive {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {yStar : ↥c1ZeroSubmodule}
    (hEuler : IsEulerSol f (c1ZeroFun yStar))
    {γ : ℝ} (hγ_pos : 0 < γ)
    (homega_lb : ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Icc 0 1) → h 0 = 0 → h 1 = 0 →
      γ * ∫ x in (0 : ℝ)..1, (derivWithin h (Icc 0 1) x ^ 2 + h x ^ 2) ≤
        hessianQuadForm
          (fun x ↦ partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x)
          (fun x ↦ partialZ1Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x)
          (fun x ↦ partialZ2Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x)
          h) :
    IsStrictLocalMin (variationalObjectiveC1Zero f) yStar := by
  let y : ℝ → ℝ := c1ZeroFun yStar
  let dy : ℝ → ℝ := derivWithin y (Icc 0 1)
  let P : ℝ → ℝ := fun x ↦ partialZ1Z1 f (dy x, y x) x
  let R : ℝ → ℝ := fun x ↦ partialZ1Z2 f (dy x, y x) x
  let Q₀ : ℝ → ℝ := fun x ↦ partialZ2Z2 f (dy x, y x) x
  have hy_c1 : ContDiffOn ℝ 1 y (Icc 0 1) := contDiffOn_c1ZeroFun yStar
  obtain ⟨hjet_cont, hP_cont, hR_cont, hQ₀_cont⟩ := continuousOn_hessianCoeffs hf yStar
  obtain ⟨δ, hδ_pos, hball⟩ := exists_uniform_hessian_ball hf yStar (by positivity : 0 < γ / 4)
  rw [isStrictLocalMin_iff_metric]
  refine ⟨δ, hδ_pos, fun y₁ hy₁_ne hdist ↦ ?_⟩
  let h : ↥c1ZeroSubmodule := y₁ - yStar
  have hh_ne : h ≠ 0 := sub_ne_zero.2 hy₁_ne
  have hh_norm : ‖h‖ < δ := by simpa [h, dist_eq_norm] using hdist
  have hy₁_eq : yStar + h = y₁ := add_sub_cancel yStar y₁
  let g : ℝ → ℝ := c1ZeroFun h
  let dg : ℝ → ℝ := derivWithin g (Icc 0 1)
  have hg_c1 : ContDiffOn ℝ 1 g (Icc 0 1) := contDiffOn_c1ZeroFun h
  have hg0 : g 0 = 0 := c1ZeroFun_zero h
  have hg1 : g 1 = 0 := c1ZeroFun_one h
  have hg'_cont : ContinuousOn dg (Icc 0 1) :=
    hg_c1.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  have hy₁_fun : EqOn (c1ZeroFun y₁) (fun x ↦ y x + g x) (Icc 0 1) := fun x _ ↦ by
    rw [← hy₁_eq]; exact c1ZeroFun_add yStar h x
  have hy₁_deriv : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin (c1ZeroFun y₁) (Icc 0 1) x = dy x + dg x := by
    intro x hx
    rw [derivWithin_congr hy₁_fun (hy₁_fun hx)]
    exact ((hy_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt.add
      (hg_c1.differentiableOn one_ne_zero x hx).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc h01_lt x hx)
  let I₀ : ℝ → ℝ := fun x ↦ f ((dy x, y x), x)
  let I₁ : ℝ → ℝ := fun x ↦ partialZ1 f (dy x, y x) x * dg x + partialZ2 f (dy x, y x) x * g x
  let Rem : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..1, (1 - s) *
    (partialZ1Z1 f (dy x + s * dg x, y x + s * g x) x * dg x ^ 2 +
      2 * partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x * dg x * g x +
      partialZ2Z2 f (dy x + s * dg x, y x + s * g x) x * g x ^ 2)
  have hI₀_int : IntervalIntegrable I₀ volume 0 1 :=
    ((hf.of_le one_le_two).continuous.comp_continuousOn hjet_cont).intervalIntegrable_of_Icc h01_le
  have hI₁_int : IntervalIntegrable I₁ volume 0 1 := by
    have h1 := ((continuous_partialZ1 (hf.of_le one_le_two)).comp_continuousOn hjet_cont).mul
      hg'_cont
    have h2 := ((continuous_partialZ2 (hf.of_le one_le_two)).comp_continuousOn hjet_cont).mul
      hg_c1.continuousOn
    exact (h1.add h2).intervalIntegrable_of_Icc h01_le
  have hRem_int : IntervalIntegrable Rem volume 0 1 := by
    have hcont_rem : ContinuousOn Rem (Icc 0 1) := by
      let Φ : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) *
        (partialZ1Z1 f (dy p.1 + p.2 * dg p.1, y p.1 + p.2 * g p.1) p.1 * dg p.1 ^ 2 +
          2 * partialZ1Z2 f (dy p.1 + p.2 * dg p.1, y p.1 + p.2 * g p.1) p.1 * dg p.1 * g p.1 +
          partialZ2Z2 f (dy p.1 + p.2 * dg p.1, y p.1 + p.2 * g p.1) p.1 * g p.1 ^ 2)
      let K₂ : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
      have hΦ_cont : ContinuousOn Φ K₂ := by
        have hdy_c := hy_c1.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
        have hfst : ContinuousOn (Prod.fst : ℝ × ℝ → ℝ) K₂ := continuousOn_fst
        have hsnd : ContinuousOn (Prod.snd : ℝ × ℝ → ℝ) K₂ := continuousOn_snd
        have hdg1 := hg'_cont.comp hfst (fun _ hp ↦ (mem_prod.1 hp).1)
        have hg1' := hg_c1.continuousOn.comp hfst (fun _ hp ↦ (mem_prod.1 hp).1)
        have hpath : ContinuousOn
            (fun p : ℝ × ℝ ↦ ((dy p.1 + p.2 * dg p.1, y p.1 + p.2 * g p.1), p.1)) K₂ :=
          (((hdy_c.comp hfst (fun _ hp ↦ (mem_prod.1 hp).1)).add (hsnd.mul hdg1)).prodMk
            ((hy_c1.continuousOn.comp hfst (fun _ hp ↦ (mem_prod.1 hp).1)).add
              (hsnd.mul hg1'))).prodMk hfst
        have hc11 := (continuous_partialZ1Z1 hf).comp_continuousOn hpath
        have hc12 := (continuous_partialZ1Z2 hf).comp_continuousOn hpath
        have hc22 := (continuous_partialZ2Z2 hf).comp_continuousOn hpath
        exact (continuousOn_const.sub hsnd).mul
          (((hc11.mul (hdg1.pow 2)).add
            ((((continuousOn_const (c := (2 : ℝ))).mul hc12).mul hdg1).mul hg1')).add
            (hc22.mul (hg1'.pow 2)))
      have hΦ_uc : UniformContinuousOn Φ K₂ :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont
      rw [Metric.continuousOn_iff]
      intro x₀ hx₀ ε hε
      obtain ⟨δ', hδ', huc⟩ := Metric.uniformContinuousOn_iff.1 hΦ_uc (ε / 2) (half_pos hε)
      refine ⟨δ', hδ', fun x hx hdist_x ↦ ?_⟩
      have hix : IntervalIntegrable (fun s ↦ Φ (x, s)) volume 0 1 :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hs ↦ mk_mem_prod hx hs)).intervalIntegrable_of_Icc h01_le
      have hix₀ : IntervalIntegrable (fun s ↦ Φ (x₀, s)) volume 0 1 :=
        (hΦ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hs ↦ mk_mem_prod hx₀ hs)).intervalIntegrable_of_Icc h01_le
      change dist (∫ s in (0 : ℝ)..1, Φ (x, s)) (∫ s in (0 : ℝ)..1, Φ (x₀, s)) < ε
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hix hix₀]
      have hle : |∫ s in (0 : ℝ)..1, (Φ (x, s) - Φ (x₀, s))| ≤ ∫ s in (0 : ℝ)..1, ε / 2 := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm h01_le).trans
            (intervalIntegral.integral_mono_on h01_le (hix.sub hix₀).norm intervalIntegrable_const
              fun s hs ↦ by
                have hdp : dist (x, s) (x₀, s) < δ' := by
                  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
                  exact hdist_x
                exact (huc (x, s) (mk_mem_prod hx hs) (x₀, s) (mk_mem_prod hx₀ hs) hdp).le)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
      linarith
    exact hcont_rem.intervalIntegrable_of_Icc h01_le
  have hF_expand : variationalObjectiveC1Zero f y₁ =
      variationalObjectiveC1Zero f yStar + ∫ x in (0 : ℝ)..1, Rem x := by
    rw [variationalObjectiveC1Zero_def, variationalObjective_def,
      variationalObjectiveC1Zero_def, variationalObjective_def]
    have hcongr : ∫ x in (0 : ℝ)..1,
        f ((derivWithin (c1ZeroFun y₁) (Icc 0 1) x, c1ZeroFun y₁ x), x) =
        ∫ x in (0 : ℝ)..1, (I₀ x + I₁ x + Rem x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le h01_le] at hx
      rw [hy₁_deriv x hx, hy₁_fun hx]
      exact line_taylor_two hf (dy x, y x) (dg x, g x) x
    rw [hcongr, intervalIntegral.integral_add (hI₀_int.add hI₁_int) hRem_int,
      intervalIntegral.integral_add hI₀_int hI₁_int,
      integral_firstVariation_eq_zero_of_isEulerSol (hf.of_le one_le_two) hy_c1 hEuler
        hg_c1 hg0 hg1,
      add_zero]
  let E_quad : ℝ → ℝ := fun x ↦ dg x ^ 2 + g x ^ 2
  have hE_int : IntervalIntegrable E_quad volume 0 1 :=
    ((hg'_cont.pow 2).add (hg_c1.continuousOn.pow 2)).intervalIntegrable_of_Icc h01_le
  have hRem_pt : ∀ x ∈ Icc (0 : ℝ) 1,
      (1 / 2) * (P x * dg x ^ 2 + 2 * R x * dg x * g x + Q₀ x * g x ^ 2) -
        (γ / 4) * E_quad x ≤ Rem x := by
    intro x hx
    have hbnd := hball h hh_norm x hx
    have h1s_int : ∫ s in (0 : ℝ)..1, (1 - s) = 1 / 2 := by
      have hd : ∀ s ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - s) s := fun s _ ↦ by
        have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s :=
          ((hasDerivAt_id' s).pow 2).congr_deriv (by ring)
        exact ((hasDerivAt_id' s).fun_sub (h2.div_const 2)).congr_deriv
          (by ring : 1 - 2 * s / 2 = 1 - s)
      rw [integral_eq_sub_of_hasDerivAt_of_le h01_le (by fun_prop) hd
        ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
      norm_num
    let A_x : ℝ := P x * dg x ^ 2 + 2 * R x * dg x * g x + Q₀ x * g x ^ 2
    let B_s : ℝ → ℝ := fun s ↦
      partialZ1Z1 f (dy x + s * dg x, y x + s * g x) x * dg x ^ 2 +
        2 * partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x * dg x * g x +
        partialZ2Z2 f (dy x + s * dg x, y x + s * g x) x * g x ^ 2
    have hpath_s : Continuous (fun s : ℝ ↦ ((dy x + s * dg x, y x + s * g x), x)) := by fun_prop
    have hBs_cont : Continuous B_s := by
      have hc11 := (continuous_partialZ1Z1 hf).comp hpath_s
      have hc12 := (continuous_partialZ1Z2 hf).comp hpath_s
      have hc22 := (continuous_partialZ2Z2 hf).comp hpath_s
      dsimp only [B_s]; fun_prop
    have hlow_pt : ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) * (A_x - (γ / 2) * E_quad x) ≤ (1 - s) * B_s s := fun s hs ↦ by
      obtain ⟨h11, h12, h22⟩ := hbnd s hs
      have h11' : -(γ / 4) ≤ partialZ1Z1 f (dy x + s * dg x, y x + s * g x) x - P x :=
        (abs_lt.1 h11).1.le
      have h12' : |partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x - R x| ≤ γ / 4 := h12.le
      have h22' : -(γ / 4) ≤ partialZ2Z2 f (dy x + s * dg x, y x + s * g x) x - Q₀ x :=
        (abs_lt.1 h22).1.le
      have hcross : -(γ / 4) * E_quad x ≤
          2 * (partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x - R x) * dg x * g x := by
        have habs_c : |2 * (partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x - R x) * dg x * g x| ≤
            (γ / 4) * E_quad x := by
          have h2dg : 2 * |dg x * g x| ≤ E_quad x := by
            dsimp only [E_quad]
            rcases le_total 0 (dg x * g x) with hp | hn
            · rw [abs_of_nonneg hp]; nlinarith [sq_nonneg (dg x - g x)]
            · rw [abs_of_nonpos hn]; nlinarith [sq_nonneg (dg x + g x)]
          calc |2 * (partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x - R x) * dg x * g x|
              = |2 * (partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x - R x) * (dg x * g x)| := by
                  ring_nf
            _ = |partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x - R x| * (2 * |dg x * g x|) := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                  ring
            _ ≤ (γ / 4) * E_quad x :=
                  mul_le_mul h12' h2dg (by positivity) (by positivity)
        have h := (abs_le.1 habs_c).1
        linarith
      have hdiff_ge : -(γ / 2) * E_quad x ≤ B_s s - A_x := by
        have hdecomp : B_s s - A_x =
            (partialZ1Z1 f (dy x + s * dg x, y x + s * g x) x - P x) * dg x ^ 2 +
              2 * (partialZ1Z2 f (dy x + s * dg x, y x + s * g x) x - R x) * dg x * g x +
              (partialZ2Z2 f (dy x + s * dg x, y x + s * g x) x - Q₀ x) * g x ^ 2 := by
          dsimp only [B_s, A_x, P, R, Q₀]; ring
        rw [hdecomp]
        have ht1 := mul_le_mul_of_nonneg_right h11' (sq_nonneg (dg x))
        have ht2 := mul_le_mul_of_nonneg_right h22' (sq_nonneg (g x))
        dsimp only [E_quad] at hcross ⊢
        linarith
      exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hs.2)
    have hmono := intervalIntegral.integral_mono_on h01_le
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable
        (μ := volume) 0 1)
      (((continuous_const.sub continuous_id).mul hBs_cont).intervalIntegrable
        (μ := volume) 0 1) hlow_pt
    dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hmono
    rw [intervalIntegral.integral_mul_const, h1s_int] at hmono
    dsimp only [Rem]; linarith
  have hRem_lower : (1 / 2) * hessianQuadForm P R Q₀ g - (γ / 4) * ∫ x in (0 : ℝ)..1, E_quad x ≤
      ∫ x in (0 : ℝ)..1, Rem x := by
    have hH_int : IntervalIntegrable
        (fun x ↦ P x * dg x ^ 2 + 2 * R x * dg x * g x + Q₀ x * g x ^ 2) volume 0 1 := by
      have h1 := (hP_cont.mul (hg'_cont.pow 2)).add
        ((((continuousOn_const (c := (2 : ℝ))).mul hR_cont).mul hg'_cont).mul hg_c1.continuousOn)
      exact (h1.add (hQ₀_cont.mul (hg_c1.continuousOn.pow 2))).intervalIntegrable_of_Icc h01_le
    have hmono := intervalIntegral.integral_mono_on h01_le
      ((hH_int.const_mul (1 / 2)).sub (hE_int.const_mul (γ / 4))) hRem_int hRem_pt
    rw [intervalIntegral.integral_sub (hH_int.const_mul (1 / 2)) (hE_int.const_mul (γ / 4)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    simpa [hessianQuadForm_def, g, dg] using hmono
  have hOmega_ge : γ * ∫ x in (0 : ℝ)..1, E_quad x ≤ hessianQuadForm P R Q₀ g :=
    homega_lb g hg_c1 hg0 hg1
  have hE_pos : 0 < ∫ x in (0 : ℝ)..1, E_quad x := by
    have hg_not_zero : ¬ EqOn g 0 (Icc 0 1) := by
      intro heq0
      apply hh_ne
      rw [c1Zero_ext_iff]
      intro x hx
      simpa [g] using heq0 hx
    obtain ⟨x₀, hx₀_icc, hgx₀_ne⟩ : ∃ x₀ ∈ Icc (0 : ℝ) 1, g x₀ ≠ 0 := by
      by_contra! hall
      exact hg_not_zero fun x hx ↦ hall x hx
    have hx₀_pos_val : 0 < E_quad x₀ := by
      dsimp only [E_quad]
      have hsq : 0 < g x₀ ^ 2 := sq_pos_of_ne_zero hgx₀_ne
      linarith [sq_nonneg (dg x₀)]
    exact intervalIntegral.integral_pos h01_lt
      ((hg'_cont.pow 2).add (hg_c1.continuousOn.pow 2))
      (fun x _ ↦ by positivity) ⟨x₀, hx₀_icc, hx₀_pos_val⟩
  have hdiff_pos : 0 < (γ / 4) * ∫ x in (0 : ℝ)..1, E_quad x := mul_pos (by positivity) hE_pos
  linarith

/-- **Pointwise positive-definite Hessian sufficient condition** (Section 1, eq. `(\ref{Q})`):
if `f ∈ C²`, `y* ∈ C₀¹([0, 1])` solves Euler's equation, and the `2 × 2` Hessian of `f` along
`(y*', y*)` is positive definite at every `x ∈ [0, 1]` (`P(x) > 0` and
`P(x) Q₀(x) - R(x)² > 0`), then `y*` is a strict local minimizer of `F` in `C₀¹([0, 1])`. -/
theorem isStrictLocalMin_of_hessian_posDef {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {yStar : ↥c1ZeroSubmodule}
    (hEuler : IsEulerSol f (c1ZeroFun yStar))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1,
      0 < partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x)
    (hdet_pos : ∀ x ∈ Icc (0 : ℝ) 1,
      partialZ1Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x ^ 2 <
        partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x *
          partialZ2Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x) :
    IsStrictLocalMin (variationalObjectiveC1Zero f) yStar := by
  let P : ℝ → ℝ := fun x ↦
    partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x
  let R : ℝ → ℝ := fun x ↦
    partialZ1Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x
  let Q₀ : ℝ → ℝ := fun x ↦
    partialZ2Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x
  obtain ⟨_, hP_cont, hR_cont, hQ₀_cont⟩ := continuousOn_hessianCoeffs hf yStar
  have hQ₀_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < Q₀ x := fun x hx ↦ by
    have h1 := hdet_pos x hx
    have h2 : 0 < P x * Q₀ x := (sq_nonneg (R x)).trans_lt h1
    exact pos_of_mul_pos_right h2 (hP_pos x hx).le
  let φ : ℝ → ℝ := fun x ↦ (P x * Q₀ x - R x ^ 2) / (P x + Q₀ x)
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    ((hP_cont.mul hQ₀_cont).sub (hR_cont.pow 2)).div (hP_cont.add hQ₀_cont)
      fun x hx ↦ (add_pos (hP_pos x hx) (hQ₀_pos x hx)).ne'
  obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, left_mem_Icc.2 h01_le⟩ : (Icc (0 : ℝ) 1).Nonempty) hφ_cont
  set γ : ℝ := φ xm
  have hγ_pos : 0 < γ := div_pos (sub_pos.2 (hdet_pos xm hxm_mem))
    (add_pos (hP_pos xm hxm_mem) (hQ₀_pos xm hxm_mem))
  refine isStrictLocalMin_of_hessianQuadForm_coercive hf hEuler hγ_pos
    fun h hh hh0 hh1 ↦ ?_
  have hh' := hh.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl
  have hint_l : IntervalIntegrable
      (fun x ↦ γ * (derivWithin h (Icc 0 1) x ^ 2 + h x ^ 2)) volume 0 1 :=
    (((hh'.pow 2).add (hh.continuousOn.pow 2)).const_mul γ).intervalIntegrable_of_Icc h01_le
  have hint_r : IntervalIntegrable
      (fun x ↦ P x * derivWithin h (Icc 0 1) x ^ 2 +
        2 * R x * derivWithin h (Icc 0 1) x * h x + Q₀ x * h x ^ 2) volume 0 1 := by
    have h1 := (hP_cont.mul (hh'.pow 2)).add
      ((((continuousOn_const (c := (2 : ℝ))).mul hR_cont).mul hh').mul hh.continuousOn)
    exact (h1.add (hQ₀_cont.mul (hh.continuousOn.pow 2))).intervalIntegrable_of_Icc h01_le
  rw [← intervalIntegral.integral_const_mul, hessianQuadForm_def]
  exact intervalIntegral.integral_mono_on h01_le hint_l hint_r fun x hx ↦ by
    have hsum_pos : 0 < P x + Q₀ x := add_pos (hP_pos x hx) (hQ₀_pos x hx)
    have hφ_le : γ ≤ φ x := hxm_min hx
    have hmul_le : γ * (P x + Q₀ x) ≤ P x * Q₀ x - R x ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hφ_le hsum_pos.le
      dsimp only [φ] at h1
      rwa [div_mul_cancel₀ _ hsum_pos.ne'] at h1
    set v₁ : ℝ := derivWithin h (Icc 0 1) x
    set v₂ : ℝ := h x
    have hid : (P x + Q₀ x) * (P x * v₁ ^ 2 + 2 * R x * v₁ * v₂ + Q₀ x * v₂ ^ 2) =
        (P x * v₁ + R x * v₂) ^ 2 + (R x * v₁ + Q₀ x * v₂) ^ 2 +
          (P x * Q₀ x - R x ^ 2) * (v₁ ^ 2 + v₂ ^ 2) := by ring
    have hprod_le : (P x + Q₀ x) * (γ * (v₁ ^ 2 + v₂ ^ 2)) ≤
        (P x + Q₀ x) * (P x * v₁ ^ 2 + 2 * R x * v₁ * v₂ + Q₀ x * v₂ ^ 2) := by
      rw [hid]
      have hsq1 : 0 ≤ (P x * v₁ + R x * v₂) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (R x * v₁ + Q₀ x * v₂) ^ 2 := sq_nonneg _
      have h3 := mul_le_mul_of_nonneg_right hmul_le (add_nonneg (sq_nonneg v₁) (sq_nonneg v₂))
      linarith
    exact le_of_mul_le_mul_left hprod_le hsum_pos

/-- **Second-order sufficient optimality condition (`\label{second-order}`)**: let
`y* ∈ C₀¹([0, 1])` satisfy:
- `(S1)` `f ∈ C²` and `y*` solves Euler's equation `(\ref{E})`;
- `(S2)` `P(x) = f_{z₁z₁}(y*'(x), y*(x), x)` is `C¹` and strictly positive on `[0, 1]`, and
  `R(x) = f_{z₁z₂}(y*'(x), y*(x), x)` is `C¹` on `[0, 1]`;
- `(S3)` with `Q(x) = f_{z₂z₂}(y*'(x), y*(x), x) - R'(x)`, the solution of the initial-value
  problem `(P u')' = Q u`, `u(0) = 0`, `u'(0) = 1` is strictly positive on `(0, 1]`.
Then `y*` is a strict local minimizer of `F` in `C₀¹([0, 1])`. -/
theorem isStrictLocalMin_of_positiveNormalizedIVPSol {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {yStar : ↥c1ZeroSubmodule}
    (hEuler : IsEulerSol f (c1ZeroFun yStar))
    (hP_c1 : ContDiffOn ℝ 1 (fun x ↦
      partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x) (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1,
      0 < partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x)
    (hR_c1 : ContDiffOn ℝ 1 (fun x ↦
      partialZ1Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x) (Icc 0 1))
    (hIVP_pos : IsPositiveNormalizedIVPSol
      (fun x ↦ partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x)
      (fun x ↦ partialZ2Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x -
        derivWithin (fun t ↦
          partialZ1Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) t, c1ZeroFun yStar t) t)
          (Icc 0 1) x)) :
    IsStrictLocalMin (variationalObjectiveC1Zero f) yStar := by
  let P : ℝ → ℝ := fun x ↦
    partialZ1Z1 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x
  let Q : ℝ → ℝ := fun x ↦
    partialZ2Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) x, c1ZeroFun yStar x) x -
      derivWithin (fun t ↦
        partialZ1Z2 f (derivWithin (c1ZeroFun yStar) (Icc 0 1) t, c1ZeroFun yStar t) t)
        (Icc 0 1) x
  obtain ⟨_, _, _, hQ₀_cont⟩ := continuousOn_hessianCoeffs hf yStar
  have hQ_cont : ContinuousOn Q (Icc 0 1) :=
    hQ₀_cont.sub (hR_c1.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl)
  obtain ⟨xm, hxm_mem, hxm_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, left_mem_Icc.2 h01_le⟩ : (Icc (0 : ℝ) 1).Nonempty) hP_c1.continuousOn
  have hP_lb : ∃ α > 0, ∀ x ∈ Icc (0 : ℝ) 1, α ≤ P x :=
    ⟨P xm, hP_pos xm hxm_mem, fun x hx ↦ hxm_min hx⟩
  have hcoer : IsCoerciveOnH1Zero P Q :=
    (isCoerciveOnH1Zero_iff_isPositiveNormalizedIVPSol hP_c1 hQ_cont hP_lb).2 hIVP_pos
  obtain ⟨γ, hγ_pos, hgamma_lb⟩ := hcoer.le_reducedQuadForm
  refine isStrictLocalMin_of_hessianQuadForm_coercive hf hEuler hγ_pos
    fun h hh hh0 hh1 ↦ ?_
  rw [hessianQuadForm_eq_reducedQuadForm hP_c1.continuousOn hR_c1 hQ₀_cont hh hh0 hh1]
  exact hgamma_lb h hh hh0 hh1

/-- Function-level convenience wrapper for
`Papers.«arxiv-2412.17166».isStrictLocalMin_of_positiveNormalizedIVPSol`. -/
theorem isStrictLocalMin_mkC1Zero_of_positiveNormalizedIVPSol {f : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) {yStar : ℝ → ℝ}
    (hyStar : ContDiffOn ℝ 1 yStar (Icc 0 1)) (hy0 : yStar 0 = 0) (hy1 : yStar 1 = 0)
    (hEuler : IsEulerSol f yStar)
    (hP_c1 : ContDiffOn ℝ 1 (fun x ↦
      partialZ1Z1 f (derivWithin yStar (Icc 0 1) x, yStar x) x) (Icc 0 1))
    (hP_pos : ∀ x ∈ Icc (0 : ℝ) 1,
      0 < partialZ1Z1 f (derivWithin yStar (Icc 0 1) x, yStar x) x)
    (hR_c1 : ContDiffOn ℝ 1 (fun x ↦
      partialZ1Z2 f (derivWithin yStar (Icc 0 1) x, yStar x) x) (Icc 0 1))
    (hIVP_pos : IsPositiveNormalizedIVPSol
      (fun x ↦ partialZ1Z1 f (derivWithin yStar (Icc 0 1) x, yStar x) x)
      (fun x ↦ partialZ2Z2 f (derivWithin yStar (Icc 0 1) x, yStar x) x -
        derivWithin (fun t ↦
          partialZ1Z2 f (derivWithin yStar (Icc 0 1) t, yStar t) t) (Icc 0 1) x)) :
    IsStrictLocalMin (variationalObjectiveC1Zero f) (mkC1Zero hyStar hy0 hy1) := by
  have heq : EqOn (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) yStar (Icc 0 1) :=
    fun _ hx ↦ c1ZeroFun_mkC1Zero_of_mem hyStar hy0 hy1 hx
  have hd_eq : EqOn (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1))
      (derivWithin yStar (Icc 0 1)) (Icc 0 1) :=
    fun x hx ↦ derivWithin_congr heq (heq hx)
  refine isStrictLocalMin_of_positiveNormalizedIVPSol hf (hEuler.congr heq.symm)
    (hP_c1.congr fun x hx ↦ by rw [hd_eq hx, heq hx])
    (fun x hx ↦ by simpa only [hd_eq hx, heq hx] using hP_pos x hx)
    (hR_c1.congr fun x hx ↦ by rw [hd_eq hx, heq hx])
    (fun x hx ↦ ?_)
  have hP_congr : EqOn
      (fun t ↦ partialZ1Z1 f (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1) t,
        c1ZeroFun (mkC1Zero hyStar hy0 hy1) t) t)
      (fun t ↦ partialZ1Z1 f (derivWithin yStar (Icc 0 1) t, yStar t) t) (Icc 0 1) :=
    fun t ht ↦ by dsimp only; rw [hd_eq ht, heq ht]
  have hQ_congr : EqOn
      (fun t ↦ partialZ2Z2 f (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1) t,
        c1ZeroFun (mkC1Zero hyStar hy0 hy1) t) t -
        derivWithin (fun s ↦ partialZ1Z2 f
          (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1) s,
            c1ZeroFun (mkC1Zero hyStar hy0 hy1) s) s) (Icc 0 1) t)
      (fun t ↦ partialZ2Z2 f (derivWithin yStar (Icc 0 1) t, yStar t) t -
        derivWithin (fun s ↦ partialZ1Z2 f
          (derivWithin yStar (Icc 0 1) s, yStar s) s) (Icc 0 1) t) (Icc 0 1) := by
    intro t ht
    have hR_inner : EqOn
        (fun s ↦ partialZ1Z2 f (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1) s,
          c1ZeroFun (mkC1Zero hyStar hy0 hy1) s) s)
        (fun s ↦ partialZ1Z2 f (derivWithin yStar (Icc 0 1) s, yStar s) s) (Icc 0 1) :=
      fun s hs ↦ by dsimp only; rw [hd_eq hs, heq hs]
    dsimp only; rw [hd_eq ht, heq ht, derivWithin_congr hR_inner (hR_inner ht)]
  have hQ_cont : ContinuousOn
      (fun t ↦ partialZ2Z2 f (derivWithin yStar (Icc 0 1) t, yStar t) t -
        derivWithin (fun s ↦ partialZ1Z2 f
          (derivWithin yStar (Icc 0 1) s, yStar s) s) (Icc 0 1) t) (Icc 0 1) := by
    have hjet : ContinuousOn (fun t ↦ ((derivWithin yStar (Icc 0 1) t, yStar t), t)) (Icc 0 1) :=
      ((hyStar.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl).prodMk
        hyStar.continuousOn).prodMk continuousOn_id
    exact ((continuous_partialZ2Z2 hf).comp_continuousOn hjet).sub
      (hR_c1.continuousOn_derivWithin (uniqueDiffOn_Icc h01_lt) le_rfl)
  have hsol_congr : IsJacobiSolOn
      (fun t ↦ partialZ1Z1 f (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1) t,
        c1ZeroFun (mkC1Zero hyStar hy0 hy1) t) t)
      (fun t ↦ partialZ2Z2 f (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1) t,
        c1ZeroFun (mkC1Zero hyStar hy0 hy1) t) t -
        derivWithin (fun s ↦ partialZ1Z2 f
          (derivWithin (c1ZeroFun (mkC1Zero hyStar hy0 hy1)) (Icc 0 1) s,
            c1ZeroFun (mkC1Zero hyStar hy0 hy1) s) s) (Icc 0 1) t)
      (jacobiIVPSol (fun t ↦ partialZ1Z1 f (derivWithin yStar (Icc 0 1) t, yStar t) t)
        (fun t ↦ partialZ2Z2 f (derivWithin yStar (Icc 0 1) t, yStar t) t -
          derivWithin (fun s ↦ partialZ1Z2 f
            (derivWithin yStar (Icc 0 1) s, yStar s) s) (Icc 0 1) t) 0 1) (Icc 0 1) :=
    (isJacobiSolOn_jacobiIVPSol hP_c1.continuousOn hQ_cont hP_pos 0 1).congr
      hP_congr.symm hQ_congr.symm (eqOn_refl _ _)
  have heq_ivp := eqOn_jacobiIVPSol_of_isJacobiSolOn
    (hP_c1.congr hP_congr).continuousOn (hQ_cont.congr hQ_congr)
    (fun t ht ↦ by
      have hp := hP_congr ht
      dsimp only at hp
      rw [hp]
      exact hP_pos t ht)
    (right_mem_Ioc.2 h01_lt) hsol_congr
    (jacobiIVPSol_zero_right _ _ 0 1)
    (derivWithin_jacobiIVPSol_zero hP_c1.continuousOn hQ_cont hP_pos 0 1)
  rw [← heq_ivp (Ioc_subset_Icc_self hx)]
  exact hIVP_pos x hx

/-- **Benchmark instantiation of Corollary 3.1**: for the Dirichlet action
`F(y) = ∫_0^1 (1/2)(y'(x)² - ω² y(x)²) dx` with `0 < ω < π`, the zero trajectory `y* = 0`
satisfies `(S1)`, `(S2)`, and `(S3)` (with `P ≡ 1`, `Q ≡ -ω²`, and `u(x) = sin(ω x) / ω > 0` on
`(0, 1]`) and is therefore a strict local minimizer in `C₀¹([0, 1])` despite the integrand
Hessian `diag(1, -ω²)` failing positive definiteness. -/
theorem isStrictLocalMin_dirichlet_oscillator_of_lt_pi {freq : ℝ} (hfreq_pos : 0 < freq)
    (hfreq_lt : freq < Real.pi) :
    IsStrictLocalMin
      (variationalObjectiveC1Zero
        (fun p : (ℝ × ℝ) × ℝ ↦ (1 / 2) * (p.1.1 ^ 2 - freq ^ 2 * p.1.2 ^ 2)))
      0 := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ (1 / 2) * (p.1.1 ^ 2 - freq ^ 2 * p.1.2 ^ 2)
  have hf : ContDiff ℝ 2 f := by dsimp only [f]; fun_prop
  have hp1 : ∀ z : ℝ × ℝ, ∀ x : ℝ, partialZ1 f z x = z.1 := fun z x ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2) * (s ^ 2 - freq ^ 2 * z.2 ^ 2)) z.1 z.1 := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (2 * z.1) z.1 :=
        ((hasDerivAt_id' z.1).fun_mul (hasDerivAt_id' z.1)).congr_deriv (by ring)
      exact ((((hsq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [sq])).sub_const
        (freq ^ 2 * z.2 ^ 2)).const_mul (1 / 2))).congr_deriv (by ring)
    rw [partialZ1_def]; exact hd.deriv
  have hp2 : ∀ z : ℝ × ℝ, ∀ x : ℝ, partialZ2 f z x = -(freq ^ 2) * z.2 := fun z x ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2) * (z.1 ^ 2 - freq ^ 2 * s ^ 2))
        (-(freq ^ 2) * z.2) z.2 := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (2 * z.2) z.2 :=
        ((hasDerivAt_id' z.2).fun_mul (hasDerivAt_id' z.2)).congr_deriv (by ring)
      exact ((((hasDerivAt_const z.2 (z.1 ^ 2)).fun_sub
        ((hsq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [sq])).const_mul
          (freq ^ 2))).const_mul (1 / 2))).congr_deriv (by ring)
    rw [partialZ2_def]; exact hd.deriv
  have hp11 : ∀ z : ℝ × ℝ, ∀ x : ℝ, partialZ1Z1 f z x = 1 := fun z x ↦ by
    simp only [partialZ1Z1_def, hp1, deriv_id'']
  have hp12 : ∀ z : ℝ × ℝ, ∀ x : ℝ, partialZ1Z2 f z x = 0 := fun z x ↦ by
    simp only [partialZ1Z2_def, hp1, deriv_const]
  have hp22 : ∀ z : ℝ × ℝ, ∀ x : ℝ, partialZ2Z2 f z x = -(freq ^ 2) := fun z x ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ -(freq ^ 2) * s) (-(freq ^ 2)) z.2 := by
      simpa using (hasDerivAt_id' z.2).const_mul (-(freq ^ 2))
    rw [partialZ2Z2_def]; simp only [hp2]; exact hd.deriv
  have hc0 : c1ZeroFun (0 : ↥c1ZeroSubmodule) = fun _ ↦ 0 := funext c1ZeroFun_zero_elem
  have hdc0 : ∀ t : ℝ, derivWithin (c1ZeroFun (0 : ↥c1ZeroSubmodule)) (Icc 0 1) t = 0 := by
    intro t
    rw [hc0]
    exact congrFun (derivWithin_const (Icc (0 : ℝ) 1) (0 : ℝ)) t
  have hEuler : IsEulerSol f (c1ZeroFun 0) := by
    rw [isEulerSol_def]
    intro x _
    have h0 : (fun t ↦ partialZ1 f (derivWithin (c1ZeroFun 0) (Icc 0 1) t, c1ZeroFun 0 t) t) =
        fun _ ↦ 0 := funext fun t ↦ by simp [hp1, hdc0]
    rw [h0]
    simpa [hp2, hc0] using hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)
  have hP_eq : (fun x ↦
      partialZ1Z1 f (derivWithin (c1ZeroFun 0) (Icc 0 1) x, c1ZeroFun 0 x) x) = fun _ ↦ 1 :=
    funext fun x ↦ hp11 _ x
  have hR_eq : (fun x ↦
      partialZ1Z2 f (derivWithin (c1ZeroFun 0) (Icc 0 1) x, c1ZeroFun 0 x) x) = fun _ ↦ 0 :=
    funext fun x ↦ hp12 _ x
  have hQ_eq : (fun x ↦
      partialZ2Z2 f (derivWithin (c1ZeroFun 0) (Icc 0 1) x, c1ZeroFun 0 x) x -
        derivWithin (fun t ↦
          partialZ1Z2 f (derivWithin (c1ZeroFun 0) (Icc 0 1) t, c1ZeroFun 0 t) t)
          (Icc 0 1) x) = fun _ ↦ -(freq ^ 2) := by
    ext x
    have h0_const : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) x = 0 :=
      congrFun (derivWithin_const (Icc (0 : ℝ) 1) (0 : ℝ)) x
    rw [hp22, hR_eq, h0_const, sub_zero]
  refine isStrictLocalMin_of_positiveNormalizedIVPSol hf hEuler
    (hP_eq ▸ contDiffOn_const) (fun x _ ↦ by rw [hp11 _ x]; exact zero_lt_one)
    (hR_eq ▸ contDiffOn_const) ?_
  rw [isPositiveNormalizedIVPSol_iff, hP_eq, hQ_eq]
  intro x hx
  have hval := jacobiIVPSol_const_oscillator hfreq_pos.ne' (Ioc_subset_Icc_self hx)
  dsimp only at hval
  rw [hval]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos hfreq_pos hx.1)
    ((mul_le_of_le_one_right hfreq_pos.le hx.2).trans_lt hfreq_lt)) hfreq_pos

end Papers.arxiv_2412_17166

end
