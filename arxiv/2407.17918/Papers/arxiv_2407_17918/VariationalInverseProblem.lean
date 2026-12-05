module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandra Koulouri, Mike Brookes, and Ville Rimpilainen, "Vector tomography for reconstructing
electric fields with non-zero divergence in bounded domains", arXiv:2407.17918 (v1),
https://arxiv.org/abs/2407.17918v1 (DOI: 10.1016/j.jcp.2016.10.037). Original paper copyright (c)
2016/2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_17918.DiscreteLaplacian

import Mathlib.Analysis.Normed.Module.Basic

/-!
# Discrete Observation Model and Variational Electric Field Inverse Problem

Formalization of the finite-basis electric field expansion, chord directional line-integral matrix
representation, additive-noise longitudinal observation model, composite `L₂² + α L₁ + β L₁`
variational minimization problem, global minimizer existence, and kernel-separation / uniqueness
analysis from Sections 3.5, 3.6, and 3.6.1 of Koulouri, Brookes, and Rimpilainen
(`arXiv:2407.17918v1`).

## Main declarations

* `Papers.arxiv_2407_17918.basisFieldExpansion`,
  `Papers.arxiv_2407_17918.basisRayMatrix`,
  `Papers.arxiv_2407_17918.integral_inner_basisFieldExpansion_eq_mulVec`:
  Finite-basis planar field expansion `∑ p, φ p x • e_nodal p` and exact reduction of finite-chord
  directional line integrals to a block ray matrix-vector product against stacked `[e_x, e_y]`.
* `Papers.arxiv_2407_17918.noisyObservation`,
  `Papers.arxiv_2407_17918.l2NormSq_noisyObservation_residual`,
  `Papers.arxiv_2407_17918.vtObjective_noisyObservation_trueField`:
  Noisy longitudinal measurement vector `I‖ = R‖ e + ε` and exact residual identity
  `‖R‖ e - I‖‖₂² = ‖ε‖₂²` at the underlying field `e`.
* `Papers.arxiv_2407_17918.vtObjective`,
  `Papers.arxiv_2407_17918.vtObjective_nonneg`,
  `Papers.arxiv_2407_17918.convexOn_vtObjective`,
  `Papers.arxiv_2407_17918.continuous_vtObjective`,
  `Papers.arxiv_2407_17918.exists_isMinOn_vtObjective`:
  Composite `L₂² + α L₁ + β L₁` variational objective, nonnegativity, convexity, continuity, and
  coercive existence of a global minimizer whenever `0 < α`, `0 ≤ β`, and
  `ker R‖ ⊓ ker R⊥ = ⊥`.
* `Papers.arxiv_2407_17918.mulVec_perp_ne_zero_of_mem_ker_par`,
  `Papers.arxiv_2407_17918.eq_of_mulVec_par_and_perp_eq`,
  `Papers.arxiv_2407_17918.vtObjective_lt_add_of_ker_par`,
  `Papers.arxiv_2407_17918.mulVec_par_eq_of_isMinOn_vtObjective`,
  `Papers.arxiv_2407_17918.isMinOn_vtObjective_unique_of_ker_par_eq_bot`,
  `Papers.arxiv_2407_17918.nonUniqueRPar`,
  `Papers.arxiv_2407_17918.vtObjective_nonUnique_counterexample`:
  Joint null-space uniqueness from `(R‖ e, R⊥ e)`, strict objective increase under nonzero
  `ker R‖` perturbations of sparse reference fields, unique longitudinal data fit `R‖ e₁ = R‖ e₂`
  across all global minimizers, strict uniqueness when `ker R‖ = ⊥`, and sharpness showing why
  trivial longitudinal kernel `ker R‖ = ⊥` is needed for strict global uniqueness when the
  transverse and Laplacian terms use `L₁` penalties.

## Source correspondence

* Section 3.5 (`\label{dfp}`, lines 646–670): discrete
  basis expansion `e_N(x) = ∑_{i=1}^N e_i φ_i(x)`, stacked vector representation
  `e = [e_x, e_y]ᵀ`, and noisy longitudinal observation equation `I‖ = R‖ e + ε`.
* Section 3.6 (`\label{eq:MinimizationProblem}`, lines 685–696): composite regularized variational
  estimator `min_e {‖R‖ e - I‖‖₂² + α ‖R⊥ e‖₁ + β ‖W e‖₁}`.
* Section 3.6.1 (lines 728–746): null-space condition `ker R‖ ∩ ker R⊥ = {0}`, penalization of
  boundary-vanishing components `e₀ ∈ ker R‖ \ {0}`, and uniqueness / sharpness properties of
  global minimizers in `UNMARKED_revision_koulouri.tex`
  (`arXiv:2407.17918v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_17918

open Matrix BigOperators MeasureTheory
open scoped InnerProductSpace Interval

/-! ### Section 3.5: Discrete Basis Field Expansion and Noisy Observation Model -/

section DiscreteObservationModel

/-- Finite-dimensional basis expansion `∑ p, φ p x • e_nodal p` of a 2D electric field from nodal
field vectors `e_nodal : Fin N → EuclideanSpace ℝ (Fin 2)` and scalar basis functions
`φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ`. -/
noncomputable def basisFieldExpansion {N : ℕ}
    (e_nodal : Fin N → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ∑ p : Fin N, φ p x • e_nodal p

/-- Definitional unfolding of `basisFieldExpansion`. -/
lemma basisFieldExpansion_def {N : ℕ}
    (e_nodal : Fin N → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    basisFieldExpansion e_nodal φ = fun x ↦ ∑ p : Fin N, φ p x • e_nodal p := by rfl

@[simp, grind =]
theorem basisFieldExpansion_apply {N : ℕ}
    (e_nodal : Fin N → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    basisFieldExpansion e_nodal φ x = ∑ p : Fin N, φ p x • e_nodal p := by rfl

/-- Block ray matrix `R_basis : Matrix (Fin m) (Fin N ⊕ Fin N) ℝ` of chord basis-function
integrals along `m` straight segments `[xA k, xB k]` weighted by ray vectors `dirs k`. -/
noncomputable def basisRayMatrix {m N : ℕ}
    (dirs xA xB : Fin m → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    Matrix (Fin m) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun k q ↦ match q with
    | Sum.inl p =>
      (dirs k).ofLp 0 * ∫ t in (0 : ℝ)..1, φ p (xA k + t • (xB k - xA k))
    | Sum.inr p =>
      (dirs k).ofLp 1 * ∫ t in (0 : ℝ)..1, φ p (xA k + t • (xB k - xA k))

/-- Definitional unfolding of `basisRayMatrix`. -/
lemma basisRayMatrix_def {m N : ℕ}
    (dirs xA xB : Fin m → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) :
    basisRayMatrix dirs xA xB φ = Matrix.of fun k q ↦ match q with
      | Sum.inl p =>
        (dirs k).ofLp 0 * ∫ t in (0 : ℝ)..1, φ p (xA k + t • (xB k - xA k))
      | Sum.inr p =>
        (dirs k).ofLp 1 * ∫ t in (0 : ℝ)..1, φ p (xA k + t • (xB k - xA k)) := by rfl

@[simp, grind =]
theorem basisRayMatrix_apply_inl {m N : ℕ}
    (dirs xA xB : Fin m → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin m) (p : Fin N) :
    basisRayMatrix dirs xA xB φ k (Sum.inl p) =
      (dirs k).ofLp 0 * ∫ t in (0 : ℝ)..1, φ p (xA k + t • (xB k - xA k)) := by rfl

@[simp, grind =]
theorem basisRayMatrix_apply_inr {m N : ℕ}
    (dirs xA xB : Fin m → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ) (k : Fin m) (p : Fin N) :
    basisRayMatrix dirs xA xB φ k (Sum.inr p) =
      (dirs k).ofLp 1 * ∫ t in (0 : ℝ)..1, φ p (xA k + t • (xB k - xA k)) := by rfl

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    obtain ⟨hsum, heq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    exact ⟨h1.add hsum, by rw [intervalIntegral.integral_add h1 hsum, heq]⟩

/-- Linearity of chord directional line integrals on `basisFieldExpansion`: for continuous scalar
basis functions `φ p`, the `k`-th chord integral of `⟪dirs k, basisFieldExpansion e_nodal φ ·⟫_ℝ`
along `xA k + t • (xB k - xA k)` equals the `k`-th entry of `basisRayMatrix dirs xA xB φ`
applied to the stacked component vector `Sum.elim e_x e_y`. -/
theorem integral_inner_basisFieldExpansion_eq_mulVec {m N : ℕ}
    (e_nodal : Fin N → EuclideanSpace ℝ (Fin 2))
    (φ : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hφ : ∀ p : Fin N, Continuous (φ p))
    (dirs xA xB : Fin m → EuclideanSpace ℝ (Fin 2)) (k : Fin m) :
    (∫ t in (0 : ℝ)..1,
        ⟪dirs k, basisFieldExpansion e_nodal φ (xA k + t • (xB k - xA k))⟫_ℝ) =
      (basisRayMatrix dirs xA xB φ).mulVec
        (Sum.elim (fun p ↦ (e_nodal p).ofLp 0) (fun p ↦ (e_nodal p).ofLp 1)) k := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ xA k + t • (xB k - xA k)
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hexp : ∀ t : ℝ,
      ⟪dirs k, basisFieldExpansion e_nodal φ (γ t)⟫_ℝ =
        ∑ p : Fin N, φ p (γ t) * ⟪dirs k, e_nodal p⟫_ℝ := fun t ↦ by
    rw [basisFieldExpansion_apply, inner_sum]
    exact Finset.sum_congr rfl fun p _ ↦ real_inner_smul_right _ _ _
  have hint : ∀ p ∈ (Finset.univ : Finset (Fin N)),
      IntervalIntegrable (fun t ↦ φ p (γ t) * ⟪dirs k, e_nodal p⟫_ℝ) volume (0 : ℝ) 1 :=
    fun p _ ↦ (((hφ p).comp hγ).mul continuous_const).intervalIntegrable 0 1
  change (∫ t in (0 : ℝ)..1, ⟪dirs k, basisFieldExpansion e_nodal φ (γ t)⟫_ℝ) = _
  simp_rw [hexp]
  rw [(intervalIntegral_finset_sum Finset.univ _ hint).2]
  simp only [intervalIntegral.integral_mul_const, mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, basisRayMatrix_apply_inl, basisRayMatrix_apply_inr,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, γ]
  ring

/-- Discrete additive-noise longitudinal observation vector `I‖ = R‖ e + ε`. -/
def noisyObservation {m d : ℕ} (R_par : Matrix (Fin m) (Fin d) ℝ)
    (e : Fin d → ℝ) (ε : Fin m → ℝ) : Fin m → ℝ :=
  R_par.mulVec e + ε

/-- Definitional unfolding of `noisyObservation`. -/
lemma noisyObservation_def {m d : ℕ} (R_par : Matrix (Fin m) (Fin d) ℝ)
    (e : Fin d → ℝ) (ε : Fin m → ℝ) :
    noisyObservation R_par e ε = R_par.mulVec e + ε := by rfl

@[simp, grind =]
lemma noisyObservation_apply {m d : ℕ} (R_par : Matrix (Fin m) (Fin d) ℝ)
    (e : Fin d → ℝ) (ε : Fin m → ℝ) (i : Fin m) :
    noisyObservation R_par e ε i = R_par.mulVec e i + ε i := by rfl

/-- At the true field `e`, the squared Euclidean data-fidelity residual against
`noisyObservation R_par e ε` equals the squared Euclidean norm `l2NormSq ε` of the noise. -/
theorem l2NormSq_noisyObservation_residual {m d : ℕ}
    (R_par : Matrix (Fin m) (Fin d) ℝ) (e : Fin d → ℝ) (ε : Fin m → ℝ) :
    l2NormSq (R_par.mulVec e - noisyObservation R_par e ε) = l2NormSq ε := by
  have h : R_par.mulVec e - noisyObservation R_par e ε = -ε := by
    ext i; simp [noisyObservation_apply]
  rw [h, l2NormSq_neg]

end DiscreteObservationModel

/-! ### Section 3.6 & 3.6.1: Variational Objective, Existence, Kernel Separation, and Uniqueness -/

section VariationalProblem

variable {m m_perp p d : ℕ}

/-- Composite regularized variational objective
`J(e) = ‖R‖ e - I‖‖₂² + α ‖R⊥ e‖₁ + β ‖W e‖₁`. -/
def vtObjective (R_par : Matrix (Fin m) (Fin d) ℝ) (R_perp : Matrix (Fin m_perp) (Fin d) ℝ)
    (W : Matrix (Fin p) (Fin d) ℝ) (I_par : Fin m → ℝ) (α β : ℝ) (e : Fin d → ℝ) : ℝ :=
  l2NormSq (R_par.mulVec e - I_par) + α * l1Norm (R_perp.mulVec e) + β * l1Norm (W.mulVec e)

/-- Definitional unfolding of `vtObjective`. -/
lemma vtObjective_def (R_par : Matrix (Fin m) (Fin d) ℝ) (R_perp : Matrix (Fin m_perp) (Fin d) ℝ)
    (W : Matrix (Fin p) (Fin d) ℝ) (I_par : Fin m → ℝ) (α β : ℝ) (e : Fin d → ℝ) :
    vtObjective R_par R_perp W I_par α β e =
      l2NormSq (R_par.mulVec e - I_par) + α * l1Norm (R_perp.mulVec e) +
        β * l1Norm (W.mulVec e) := by rfl

/-- Value of `vtObjective` at the underlying true field `e` under noisy observations
`I‖ = noisyObservation R_par e ε`. -/
theorem vtObjective_noisyObservation_trueField (R_par : Matrix (Fin m) (Fin d) ℝ)
    (R_perp : Matrix (Fin m_perp) (Fin d) ℝ) (W : Matrix (Fin p) (Fin d) ℝ)
    (e : Fin d → ℝ) (ε : Fin m → ℝ) (α β : ℝ) :
    vtObjective R_par R_perp W (noisyObservation R_par e ε) α β e =
      l2NormSq ε + α * l1Norm (R_perp.mulVec e) + β * l1Norm (W.mulVec e) := by
  rw [vtObjective_def, l2NormSq_noisyObservation_residual]

/-- Nonnegativity of `vtObjective` for nonnegative regularization parameters `α, β ≥ 0`. -/
theorem vtObjective_nonneg (R_par : Matrix (Fin m) (Fin d) ℝ)
    (R_perp : Matrix (Fin m_perp) (Fin d) ℝ)
    (W : Matrix (Fin p) (Fin d) ℝ) (I_par : Fin m → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (e : Fin d → ℝ) :
    0 ≤ vtObjective R_par R_perp W I_par α β e := by
  unfold vtObjective
  have h1 := l2NormSq_nonneg (R_par.mulVec e - I_par)
  have h2 := mul_nonneg hα (l1Norm_nonneg (R_perp.mulVec e))
  have h3 := mul_nonneg hβ (l1Norm_nonneg (W.mulVec e))
  linarith

/-- Convexity of the composite objective `vtObjective` on `Fin d → ℝ` for `α, β ≥ 0`. -/
theorem convexOn_vtObjective (R_par : Matrix (Fin m) (Fin d) ℝ)
    (R_perp : Matrix (Fin m_perp) (Fin d) ℝ)
    (W : Matrix (Fin p) (Fin d) ℝ) (I_par : Fin m → ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexOn ℝ Set.univ (vtObjective R_par R_perp W I_par α β) := by
  refine ⟨convex_univ, fun e₁ _ e₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, vtObjective]
  have hpar : R_par.mulVec (a • e₁ + b • e₂) - I_par =
      a • (R_par.mulVec e₁ - I_par) + b • (R_par.mulVec e₂ - I_par) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul, smul_sub, smul_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : a * I_par i + b * I_par i = I_par i := by rw [← add_mul, hab, one_mul]
    linarith
  have hl2 :
      l2NormSq (R_par.mulVec (a • e₁ + b • e₂) - I_par) ≤
        a * l2NormSq (R_par.mulVec e₁ - I_par) + b * l2NormSq (R_par.mulVec e₂ - I_par) := by
    rw [hpar]
    have hid := l2NormSq_convex_identity hab (R_par.mulVec e₁ - I_par) (R_par.mulVec e₂ - I_par)
    have hnn : 0 ≤ a * b * l2NormSq ((R_par.mulVec e₁ - I_par) - (R_par.mulVec e₂ - I_par)) :=
      mul_nonneg (mul_nonneg ha hb) (l2NormSq_nonneg _)
    linarith
  have hl1_perp :
      l1Norm (R_perp.mulVec (a • e₁ + b • e₂)) ≤
        a * l1Norm (R_perp.mulVec e₁) + b * l1Norm (R_perp.mulVec e₂) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    calc
      l1Norm (a • R_perp.mulVec e₁ + b • R_perp.mulVec e₂)
        ≤ l1Norm (a • R_perp.mulVec e₁) + l1Norm (b • R_perp.mulVec e₂) := l1Norm_add_le _ _
      _ = a * l1Norm (R_perp.mulVec e₁) + b * l1Norm (R_perp.mulVec e₂) := by
          rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hl1_W :
      l1Norm (W.mulVec (a • e₁ + b • e₂)) ≤
        a * l1Norm (W.mulVec e₁) + b * l1Norm (W.mulVec e₂) := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    calc
      l1Norm (a • W.mulVec e₁ + b • W.mulVec e₂)
        ≤ l1Norm (a • W.mulVec e₁) + l1Norm (b • W.mulVec e₂) := l1Norm_add_le _ _
      _ = a * l1Norm (W.mulVec e₁) + b * l1Norm (W.mulVec e₂) := by
          rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith [mul_le_mul_of_nonneg_left hl1_perp hα, mul_le_mul_of_nonneg_left hl1_W hβ]

private lemma continuous_mulVec {k : ℕ} (A : Matrix (Fin k) (Fin d) ℝ) :
    Continuous (fun e : Fin d → ℝ ↦ A.mulVec e) := by
  refine continuous_pi fun i ↦ ?_
  simp only [mulVec, dotProduct]
  fun_prop

/-- Continuity of the composite objective `vtObjective` on `Fin d → ℝ`. -/
theorem continuous_vtObjective (R_par : Matrix (Fin m) (Fin d) ℝ)
    (R_perp : Matrix (Fin m_perp) (Fin d) ℝ) (W : Matrix (Fin p) (Fin d) ℝ)
    (I_par : Fin m → ℝ) (α β : ℝ) :
    Continuous (vtObjective R_par R_perp W I_par α β) := by
  unfold vtObjective
  have hpar := continuous_mulVec R_par
  have hperp := continuous_mulVec R_perp
  have hW := continuous_mulVec W
  have hl2 : Continuous (l2NormSq (k := m)) := continuous_l2NormSq
  have hl1m : Continuous (l1Norm (k := m_perp)) := continuous_l1Norm
  have hl1p : Continuous (l1Norm (k := p)) := continuous_l1Norm
  fun_prop

/-- Existence of a global minimizer of `vtObjective` whenever `0 < α`, `0 ≤ β`, and
`ker R‖ ⊓ ker R⊥ = ⊥`, via coercivity and compactness of closed balls in `Fin d → ℝ`. -/
theorem exists_isMinOn_vtObjective (R_par : Matrix (Fin m) (Fin d) ℝ)
    (R_perp : Matrix (Fin m_perp) (Fin d) ℝ) (W : Matrix (Fin p) (Fin d) ℝ)
    (I_par : Fin m → ℝ) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hker : LinearMap.ker R_par.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin = ⊥) :
    ∃ e_hat : Fin d → ℝ, IsMinOn (vtObjective R_par R_perp W I_par α β) Set.univ e_hat := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨0, fun e _ ↦ ?_⟩
    have he : e = 0 := Subsingleton.elim e 0
    simp [he]
  · have hpos_d : 0 < d := Nat.pos_of_ne_zero hd
    let g : (Fin d → ℝ) → ℝ :=
      fun e ↦ Real.sqrt (l2NormSq (R_par.mulVec e)) + α * l1Norm (R_perp.mulVec e)
    have hg_cont : Continuous g := by
      have hpar := continuous_mulVec R_par
      have hperp := continuous_mulVec R_perp
      have hl2 : Continuous (l2NormSq (k := m)) := continuous_l2NormSq
      have hl1m : Continuous (l1Norm (k := m_perp)) := continuous_l1Norm
      fun_prop
    have hg_homog : ∀ (t : ℝ) (e : Fin d → ℝ), 0 ≤ t → g (t • e) = t * g e := by
      intro t e ht
      simp only [g, mulVec_smul, l2NormSq_smul, l1Norm_smul, abs_of_nonneg ht,
        Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
      ring
    have hg_pos : ∀ e : Fin d → ℝ, e ≠ 0 → 0 < g e := by
      intro e he
      have hnotboth : R_par.mulVec e ≠ 0 ∨ R_perp.mulVec e ≠ 0 := by
        by_contra h
        push Not at h
        have hmem : e ∈ LinearMap.ker R_par.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin :=
          ⟨h.1, h.2⟩
        rw [hker, Submodule.mem_bot] at hmem
        exact he hmem
      rcases hnotboth with hpar | hperp
      · linarith [Real.sqrt_pos.mpr (l2NormSq_pos_of_ne_zero hpar),
          mul_nonneg hα.le (l1Norm_nonneg (R_perp.mulVec e))]
      · linarith [Real.sqrt_nonneg (l2NormSq (R_par.mulVec e)),
          mul_pos hα (l1Norm_pos_of_ne_zero hperp)]
    have hS_ne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty := by
      have : Nonempty (Fin d) := ⟨⟨0, hpos_d⟩⟩
      exact ⟨fun _ ↦ 1, by simp [pi_norm_const]⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hS_ne hg_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_mem
    set c : ℝ := g u₀
    have hc : 0 < c := hg_pos u₀ hu₀_ne
    have hg_lb : ∀ e : Fin d → ℝ, c * ‖e‖ ≤ g e := by
      intro e
      by_cases he : e = 0
      · subst he; simp [g]
      · have hne : 0 < ‖e‖ := norm_pos_iff.mpr he
        let u : Fin d → ℝ := (‖e‖⁻¹) • e
        have hu : u ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
          simp only [Metric.mem_sphere, dist_zero_right, u]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hne), inv_mul_cancel₀ hne.ne']
        have heq : e = ‖e‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hne.ne']
        calc
          c * ‖e‖ = ‖e‖ * c := mul_comm c ‖e‖
          _ ≤ ‖e‖ * g u := mul_le_mul_of_nonneg_left (hu₀_min hu) hne.le
          _ = g (‖e‖ • u) := (hg_homog ‖e‖ u hne.le).symm
          _ = g e := by rw [← heq]
    set J0 : ℝ := vtObjective R_par R_perp W I_par α β 0
    set R : ℝ := max 1 ((J0 + l2NormSq I_par + 1) / c)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hB_ne : (Metric.closedBall (0 : Fin d → ℝ) R).Nonempty :=
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
    obtain ⟨e_hat, _, he_hat_min⟩ :=
      (isCompact_closedBall (0 : Fin d → ℝ) R).exists_isMinOn hB_ne
        (continuous_vtObjective R_par R_perp W I_par α β).continuousOn
    refine ⟨e_hat, fun e _ ↦ ?_⟩
    by_cases hball : e ∈ Metric.closedBall (0 : Fin d → ℝ) R
    · exact he_hat_min hball
    · have hnorm_gt : R < ‖e‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
      have hJ_hat_le_J0 : vtObjective R_par R_perp W I_par α β e_hat ≤ J0 :=
        he_hat_min (Metric.mem_closedBall_self hR_pos.le)
      have hlower : J0 < vtObjective R_par R_perp W I_par α β e := by
        have hterm1 := l2NormSq_sub_ge (R_par.mulVec e) I_par
        have hsqrt_le : Real.sqrt (l2NormSq (R_par.mulVec e)) ≤
            (1 / 2 : ℝ) * l2NormSq (R_par.mulVec e) + 1 / 2 := by
          set s := Real.sqrt (l2NormSq (R_par.mulVec e))
          have hs : s ^ 2 = l2NormSq (R_par.mulVec e) := Real.sq_sqrt (l2NormSq_nonneg _)
          nlinarith [sq_nonneg (s - 1)]
        have hW_nn : 0 ≤ β * l1Norm (W.mulVec e) := mul_nonneg hβ (l1Norm_nonneg _)
        have hge_g : g e - l2NormSq I_par - 1 / 2 ≤ vtObjective R_par R_perp W I_par α β e := by
          unfold vtObjective; dsimp only [g]; linarith
        have hcR : J0 + l2NormSq I_par + 1 ≤ c * R := by
          have h2 : J0 + l2NormSq I_par + 1 ≤ R * c := (div_le_iff₀ hc).mp (le_max_right _ _)
          linarith
        linarith [hg_lb e, mul_lt_mul_of_pos_left hnorm_gt hc]
      exact le_of_lt (lt_of_le_of_lt hJ_hat_le_J0 hlower)

/-! #### Kernel Separation, Uniqueness, and Sharpness Analysis (Section 3.6.1) -/

/-- If `ker R‖ ⊓ ker R⊥ = ⊥`, then any nonzero `e₀ ∈ ker R‖` satisfies `R⊥ e₀ ≠ 0` and has
strictly positive `L₁` transverse penalty `0 < ‖R⊥ e₀‖₁`. -/
theorem mulVec_perp_ne_zero_of_mem_ker_par {R_par : Matrix (Fin m) (Fin d) ℝ}
    {R_perp : Matrix (Fin m_perp) (Fin d) ℝ}
    (hker : LinearMap.ker R_par.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin = ⊥)
    {e₀ : Fin d → ℝ} (hpar : R_par.mulVec e₀ = 0) (hne : e₀ ≠ 0) :
    R_perp.mulVec e₀ ≠ 0 ∧ 0 < l1Norm (R_perp.mulVec e₀) := by
  have hperp : R_perp.mulVec e₀ ≠ 0 := by
    intro h0
    have hmem : e₀ ∈ LinearMap.ker R_par.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin :=
      ⟨hpar, h0⟩
    rw [hker, Submodule.mem_bot] at hmem
    exact hne hmem
  exact ⟨hperp, l1Norm_pos_of_ne_zero hperp⟩

/-- Joint measurement uniqueness: if `ker R‖ ⊓ ker R⊥ = ⊥`, then any field vector `e` is uniquely
determined by `(R‖ e, R⊥ e)`. -/
theorem eq_of_mulVec_par_and_perp_eq {R_par : Matrix (Fin m) (Fin d) ℝ}
    {R_perp : Matrix (Fin m_perp) (Fin d) ℝ}
    (hker : LinearMap.ker R_par.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin = ⊥)
    {e₁ e₂ : Fin d → ℝ} (hpar : R_par.mulVec e₁ = R_par.mulVec e₂)
    (hperp : R_perp.mulVec e₁ = R_perp.mulVec e₂) :
    e₁ = e₂ := by
  have hdiff_par : R_par.mulVec (e₁ - e₂) = 0 := by rw [mulVec_sub, hpar, sub_self]
  have hdiff_perp : R_perp.mulVec (e₁ - e₂) = 0 := by rw [mulVec_sub, hperp, sub_self]
  have hmem : e₁ - e₂ ∈ LinearMap.ker R_par.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin :=
    ⟨hdiff_par, hdiff_perp⟩
  rw [hker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Strict penalization of boundary-vanishing components: if `ker R‖ ⊓ ker R⊥ = ⊥`, `0 < α`,
`0 ≤ β`, `e₀ ∈ ker R‖ \ {0}`, and `e_b` satisfies `R⊥ e_b = 0` and `W e_b = 0`, then adding `e₀`
strictly increases `vtObjective`. -/
theorem vtObjective_lt_add_of_ker_par {R_par : Matrix (Fin m) (Fin d) ℝ}
    {R_perp : Matrix (Fin m_perp) (Fin d) ℝ}
    {W : Matrix (Fin p) (Fin d) ℝ} {I_par : Fin m → ℝ} {α β : ℝ}
    (hker : LinearMap.ker R_par.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin = ⊥)
    (hα : 0 < α) (hβ : 0 ≤ β) {e_b e₀ : Fin d → ℝ}
    (hpar : R_par.mulVec e₀ = 0) (hne : e₀ ≠ 0)
    (hperp_b : R_perp.mulVec e_b = 0) (hW_b : W.mulVec e_b = 0) :
    vtObjective R_par R_perp W I_par α β e_b <
      vtObjective R_par R_perp W I_par α β (e_b + e₀) := by
  have hpos := (mulVec_perp_ne_zero_of_mem_ker_par hker hpar hne).2
  unfold vtObjective
  simp only [mulVec_add, hpar, add_zero, hperp_b, zero_add, hW_b, l1Norm_zero, mul_zero]
  linarith [mul_pos hα hpos, mul_nonneg hβ (l1Norm_nonneg (W.mulVec e₀))]

/-- Uniqueness of the longitudinal data fit across all global minimizers: by strict convexity of
`l2NormSq`, any two global minimizers `e₁, e₂` of `vtObjective` (with `α, β ≥ 0`) satisfy
`R‖ e₁ = R‖ e₂`. -/
theorem mulVec_par_eq_of_isMinOn_vtObjective {R_par : Matrix (Fin m) (Fin d) ℝ}
    {R_perp : Matrix (Fin m_perp) (Fin d) ℝ}
    {W : Matrix (Fin p) (Fin d) ℝ} {I_par : Fin m → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {e₁ e₂ : Fin d → ℝ}
    (h1 : IsMinOn (vtObjective R_par R_perp W I_par α β) Set.univ e₁)
    (h2 : IsMinOn (vtObjective R_par R_perp W I_par α β) Set.univ e₂) :
    R_par.mulVec e₁ = R_par.mulVec e₂ := by
  set J := vtObjective R_par R_perp W I_par α β
  have hJeq : J e₁ = J e₂ := le_antisymm (h1 (Set.mem_univ e₂)) (h2 (Set.mem_univ e₁))
  let em : Fin d → ℝ := (1 / 2 : ℝ) • e₁ + (1 / 2 : ℝ) • e₂
  have hmin : J e₁ ≤ J em := h1 (Set.mem_univ em)
  have hpar_m : R_par.mulVec em - I_par =
      (1 / 2 : ℝ) • (R_par.mulVec e₁ - I_par) + (1 / 2 : ℝ) • (R_par.mulVec e₂ - I_par) := by
    simp only [em, mulVec_add, mulVec_smul, smul_sub]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hid := l2NormSq_convex_identity (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    (R_par.mulVec e₁ - I_par) (R_par.mulVec e₂ - I_par)
  have hdiff_eq : (R_par.mulVec e₁ - I_par) - (R_par.mulVec e₂ - I_par) =
      R_par.mulVec e₁ - R_par.mulVec e₂ := by ext i; simp
  rw [← hpar_m, hdiff_eq] at hid
  have hl1_perp :
      l1Norm (R_perp.mulVec em) ≤
        (1 / 2 : ℝ) * l1Norm (R_perp.mulVec e₁) + (1 / 2 : ℝ) * l1Norm (R_perp.mulVec e₂) := by
    simp only [em, mulVec_add, mulVec_smul]
    calc
      l1Norm ((1 / 2 : ℝ) • R_perp.mulVec e₁ + (1 / 2 : ℝ) • R_perp.mulVec e₂)
        ≤ l1Norm ((1 / 2 : ℝ) • R_perp.mulVec e₁) + l1Norm ((1 / 2 : ℝ) • R_perp.mulVec e₂) :=
          l1Norm_add_le _ _
      _ = (1 / 2 : ℝ) * l1Norm (R_perp.mulVec e₁) + (1 / 2 : ℝ) * l1Norm (R_perp.mulVec e₂) := by
          rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hl1_W :
      l1Norm (W.mulVec em) ≤
        (1 / 2 : ℝ) * l1Norm (W.mulVec e₁) + (1 / 2 : ℝ) * l1Norm (W.mulVec e₂) := by
    simp only [em, mulVec_add, mulVec_smul]
    calc
      l1Norm ((1 / 2 : ℝ) • W.mulVec e₁ + (1 / 2 : ℝ) • W.mulVec e₂)
        ≤ l1Norm ((1 / 2 : ℝ) • W.mulVec e₁) + l1Norm ((1 / 2 : ℝ) • W.mulVec e₂) :=
          l1Norm_add_le _ _
      _ = (1 / 2 : ℝ) * l1Norm (W.mulVec e₁) + (1 / 2 : ℝ) * l1Norm (W.mulVec e₂) := by
          rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1p := mul_le_mul_of_nonneg_left hl1_perp hα
  have h1w := mul_le_mul_of_nonneg_left hl1_W hβ
  have hle0 : (1 / 2 : ℝ) * (1 / 2 : ℝ) * l2NormSq (R_par.mulVec e₁ - R_par.mulVec e₂) ≤ 0 := by
    dsimp only [J, vtObjective] at hmin hJeq; linarith
  have hsq0 : l2NormSq (R_par.mulVec e₁ - R_par.mulVec e₂) = 0 :=
    le_antisymm (by linarith) (l2NormSq_nonneg _)
  exact sub_eq_zero.mp (l2NormSq_eq_zero_iff.mp hsq0)

/-- Strict uniqueness of the global minimizer when `R‖` has trivial kernel (`ker R‖ = ⊥`). -/
theorem isMinOn_vtObjective_unique_of_ker_par_eq_bot {R_par : Matrix (Fin m) (Fin d) ℝ}
    {R_perp : Matrix (Fin m_perp) (Fin d) ℝ}
    {W : Matrix (Fin p) (Fin d) ℝ} {I_par : Fin m → ℝ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hker : LinearMap.ker R_par.mulVecLin = ⊥)
    {e₁ e₂ : Fin d → ℝ}
    (h1 : IsMinOn (vtObjective R_par R_perp W I_par α β) Set.univ e₁)
    (h2 : IsMinOn (vtObjective R_par R_perp W I_par α β) Set.univ e₂) :
    e₁ = e₂ := by
  have hpar := mulVec_par_eq_of_isMinOn_vtObjective hα hβ h1 h2
  have hdiff : R_par.mulVec (e₁ - e₂) = 0 := by rw [mulVec_sub, hpar, sub_self]
  have hmem : e₁ - e₂ ∈ LinearMap.ker R_par.mulVecLin := hdiff
  rw [hker, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Underdetermined `1 × 2` longitudinal ray matrix `R‖ = [1, 1]` used to demonstrate sharpness
of the `ker R‖ = ⊥` uniqueness hypothesis. -/
def nonUniqueRPar : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional unfolding of `nonUniqueRPar`. -/
lemma nonUniqueRPar_def :
    nonUniqueRPar = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp]
lemma nonUniqueRPar_apply (i : Fin 1) (j : Fin 2) :
    nonUniqueRPar i j = 1 := by rfl

/-- Sharpness of `ker R‖ = ⊥` for strict global uniqueness: for `R‖ = [1, 1]`, `R⊥ = I₂`,
`W = I₂`, `I‖ = ![2]`, and `α = β = 1 / 2`, the joint kernel condition `ker R‖ ⊓ ker R⊥ = ⊥`
holds, yet both `![3 / 2, 0]` and `![0, 3 / 2]` are distinct global minimizers of `vtObjective`
sharing the unique longitudinal data fit `R‖ e = ![3 / 2]`. -/
theorem vtObjective_nonUnique_counterexample :
    let R_perp : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    LinearMap.ker nonUniqueRPar.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin = ⊥ ∧
      IsMinOn (vtObjective nonUniqueRPar R_perp W ![2] (1 / 2) (1 / 2))
        Set.univ ![(3 / 2 : ℝ), 0] ∧
      IsMinOn (vtObjective nonUniqueRPar R_perp W ![2] (1 / 2) (1 / 2))
        Set.univ ![0, (3 / 2 : ℝ)] ∧
      (![(3 / 2 : ℝ), 0] : Fin 2 → ℝ) ≠ ![0, (3 / 2 : ℝ)] := by
  intro R_perp W
  have hker : LinearMap.ker nonUniqueRPar.mulVecLin ⊓ LinearMap.ker R_perp.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro e ⟨_, h2⟩
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec e = 0 := h2
    simpa [one_mulVec] using h1
  have heval : ∀ e : Fin 2 → ℝ,
      vtObjective nonUniqueRPar R_perp W ![2] (1 / 2) (1 / 2) e =
        (e 0 + e 1 - 2) ^ 2 + (|e 0| + |e 1|) := by
    intro e
    rw [vtObjective_def, one_mulVec, l2NormSq_def, l1Norm_def]
    simp only [mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Pi.sub_apply,
      nonUniqueRPar_apply, one_mul, Matrix.cons_val_zero, Fin.isValue]
    ring
  have hlb : ∀ e : Fin 2 → ℝ,
      (7 / 4 : ℝ) ≤ vtObjective nonUniqueRPar R_perp W ![2] (1 / 2) (1 / 2) e := by
    intro e
    rw [heval e]
    have htri : e 0 + e 1 ≤ |e 0| + |e 1| := add_le_add (le_abs_self _) (le_abs_self _)
    nlinarith [sq_nonneg ((e 0 + e 1) - 3 / 2)]
  have hv1 : vtObjective nonUniqueRPar R_perp W ![2] (1 / 2) (1 / 2) ![(3 / 2 : ℝ), 0] = 7 / 4 := by
    rw [heval]; norm_num
  have hv2 : vtObjective nonUniqueRPar R_perp W ![2] (1 / 2) (1 / 2) ![0, (3 / 2 : ℝ)] = 7 / 4 := by
    rw [heval]; norm_num
  refine ⟨hker, fun e _ ↦ by rw [hv1]; exact hlb e, fun e _ ↦ by rw [hv2]; exact hlb e, ?_⟩
  intro h
  have h0 := congrFun h 0
  norm_num at h0

end VariationalProblem

end Papers.arxiv_2407_17918
