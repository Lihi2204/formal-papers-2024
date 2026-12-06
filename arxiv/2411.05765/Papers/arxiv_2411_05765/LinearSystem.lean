module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heli Elorreaga, Juan Peña, Gonzalo Robledo,
   "Uniform $h$-dichotomies: noncritical uniformity and expansivity", arXiv:2411.05765,
   https://arxiv.org/abs/2411.05765v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05765.GrowthGroup
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Analysis.ODE.Gronwall

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Nonautonomous Linear ODE Systems, Fundamental Matrices, and Transition Operators

This module establishes the fundamental matrix `Φ(t)`, transition operator `Φ(t, s)`, solution
uniqueness, and Grönwall bounds for nonautonomous linear differential systems
`x'(t) = A(t) x(t)` on `J = ℝ` or `J = (a₀, +∞)` (`arXiv:2411.05765`, equation `(1.1)`).

## Main declarations

- `Papers.arxiv_2411_05765.IsTimeDomain`: predicate characterizing `J = ℝ` or `J = (a₀, +∞)`.
- `Papers.arxiv_2411_05765.IsLinearSolution`: predicate `∀ t ∈ J, HasDerivAt x (A t (x t)) t`.
- `Papers.arxiv_2411_05765.IsFundamentalMatrix`: predicate characterizing invertible operator
  solutions `Φ(t)` of `Φ'(t) = A(t) Φ(t)` on `J`.
- `Papers.arxiv_2411_05765.fundamentalMatrix`, `Papers.arxiv_2411_05765.transitionMatrix`:
  canonical fundamental matrix and transition operator `Φ(t, s) = Φ(t) Φ(s)⁻¹` on `J`.
- `Papers.arxiv_2411_05765.eq_transitionMatrix_apply_of_isLinearSolution`: representation of
  every solution as `x(t) = Φ(t, s) x(s)`.
- `Papers.arxiv_2411_05765.norm_transitionMatrix_le_exp_integral`,
  `Papers.arxiv_2411_05765.norm_transitionMatrix_le_exp_integral_of_le`: Grönwall exponential
  bounds on `‖Φ(t, s)‖`.

## Source correspondence

- Section 1 (`arXiv:2411.05765`, equation `(1.1)` and Notation): `IsTimeDomain`,
  `IsLinearSolution`, `IsFundamentalMatrix`, `fundamentalMatrix`, `transitionMatrix`.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Real Set Topology

namespace Papers.arxiv_2411_05765

/-- A time domain `J ⊆ ℝ` of the form `J = ℝ` or `J = (a₀, +∞)` (`arXiv:2411.05765`, `(1.1)`). -/
@[nolint defsWithUnderscore]
def IsTimeDomain (J : Set ℝ) : Prop :=
  J = Set.univ ∨ ∃ a₀ : ℝ, J = Set.Ioi a₀

namespace IsTimeDomain

lemma univ : IsTimeDomain Set.univ := Or.inl rfl

lemma ioi (a₀ : ℝ) : IsTimeDomain (Set.Ioi a₀) := Or.inr ⟨a₀, rfl⟩

lemma isOpen {J : Set ℝ} (hJ : IsTimeDomain J) : IsOpen J := by
  rcases hJ with rfl | ⟨a₀, rfl⟩
  · exact isOpen_univ
  · exact isOpen_Ioi

lemma ordConnected {J : Set ℝ} (hJ : IsTimeDomain J) : J.OrdConnected := by
  rcases hJ with rfl | ⟨a₀, rfl⟩
  · exact ordConnected_univ
  · exact ordConnected_Ioi

lemma convex {J : Set ℝ} (hJ : IsTimeDomain J) : Convex ℝ J :=
  hJ.ordConnected.convex

lemma unboundedAbove {J : Set ℝ} (hJ : IsTimeDomain J) : ∀ M : ℝ, ∃ t : J, M ≤ (t : ℝ) := by
  intro M
  rcases hJ with rfl | ⟨a₀, rfl⟩
  · exact ⟨⟨M, trivial⟩, le_rfl⟩
  · refine ⟨⟨max M (a₀ + 1), ?_⟩, le_max_left M (a₀ + 1)⟩
    simp only [mem_Ioi, lt_max_iff]
    exact Or.inr (by linarith)

lemma ici_subset {J : Set ℝ} (hJ : IsTimeDomain J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    Set.Ici t₀ ⊆ J := by
  intro t ht
  rcases hJ with rfl | ⟨a₀, rfl⟩
  · trivial
  · exact lt_of_lt_of_le ht₀ ht

end IsTimeDomain

/-! ### Reparametrization of `J` to `ℝ` and canonical fundamental matrix -/

section Reparam

private noncomputable def leftEndpoint (J : Set ℝ) : ℝ := by
  classical
  exact if h : ∃ a₀ : ℝ, J = Set.Ioi a₀ then Classical.choose h else 0

private lemma eq_ioi_leftEndpoint {J : Set ℝ} (hJ : IsTimeDomain J) (hne : J ≠ Set.univ) :
    J = Set.Ioi (leftEndpoint J) := by
  classical
  have hex : ∃ a₀ : ℝ, J = Set.Ioi a₀ := hJ.resolve_left hne
  have hdef : leftEndpoint J = Classical.choose hex := by
    unfold leftEndpoint
    split_ifs
    rfl
  rw [hdef]
  exact Classical.choose_spec hex

private noncomputable def reparam (J : Set ℝ) (s : ℝ) : ℝ := by
  classical
  exact if J = Set.univ then s else leftEndpoint J + Real.exp s

private noncomputable def reparamDeriv (J : Set ℝ) (s : ℝ) : ℝ := by
  classical
  exact if J = Set.univ then 1 else Real.exp s

private noncomputable def reparamInv (J : Set ℝ) (t : ℝ) : ℝ := by
  classical
  exact if J = Set.univ then t else Real.log (t - leftEndpoint J)

private lemma continuous_reparam (J : Set ℝ) : Continuous (reparam J) := by
  classical
  unfold reparam
  split_ifs
  · exact continuous_id
  · fun_prop

private lemma reparam_mem {J : Set ℝ} (hJ : IsTimeDomain J) (s : ℝ) : reparam J s ∈ J := by
  classical
  unfold reparam
  split_ifs with huniv
  · rw [huniv]; trivial
  · have hEq := eq_ioi_leftEndpoint hJ huniv
    have hgt : leftEndpoint J < leftEndpoint J + Real.exp s := by linarith [Real.exp_pos s]
    exact (Set.ext_iff.mp hEq _).mpr hgt

private lemma hasDerivAt_reparam (J : Set ℝ) (s : ℝ) :
    HasDerivAt (reparam J) (reparamDeriv J s) s := by
  classical
  unfold reparam reparamDeriv
  split_ifs
  · exact hasDerivAt_id s
  · simpa using (Real.hasDerivAt_exp s).const_add (leftEndpoint J)

private lemma reparam_reparamInv {J : Set ℝ} (hJ : IsTimeDomain J) {t : ℝ} (ht : t ∈ J) :
    reparam J (reparamInv J t) = t := by
  classical
  unfold reparam reparamInv
  split_ifs with huniv
  · rfl
  · have hEq := eq_ioi_leftEndpoint hJ huniv
    have ht' : leftEndpoint J < t := by
      have : t ∈ Set.Ioi (leftEndpoint J) := by rwa [← hEq]
      exact this
    rw [Real.exp_log (sub_pos.mpr ht')]
    ring

private lemma hasDerivAt_reparamInv {J : Set ℝ} (hJ : IsTimeDomain J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (reparamInv J) (reparamDeriv J (reparamInv J t))⁻¹ t := by
  classical
  unfold reparamInv reparamDeriv
  split_ifs with huniv
  · exact (hasDerivAt_id' t).congr_deriv (by norm_num)
  · have hEq := eq_ioi_leftEndpoint hJ huniv
    have ht' : leftEndpoint J < t := by
      have : t ∈ Set.Ioi (leftEndpoint J) := by rwa [← hEq]
      exact this
    have hsub : 0 < t - leftEndpoint J := sub_pos.mpr ht'
    rw [Real.exp_log hsub]
    exact (((hasDerivAt_id' t).sub_const (leftEndpoint J)).log hsub.ne').congr_deriv (by ring)

private lemma reparamDeriv_ne_zero (J : Set ℝ) (s : ℝ) : reparamDeriv J s ≠ 0 := by
  classical
  unfold reparamDeriv
  split_ifs
  · exact one_ne_zero
  · exact (Real.exp_pos s).ne'

end Reparam

section LinearODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def reparamCoeff (J : Set ℝ) (A : ℝ → (E →L[ℝ] E)) (s : ℝ) :
    E →L[ℝ] E :=
  reparamDeriv J s • A (reparam J s)

private lemma continuous_reparamCoeff {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) :
    Continuous (reparamCoeff J A) := by
  classical
  unfold reparamCoeff reparamDeriv
  split_ifs
  · simp only [one_smul]
    exact hA.comp_continuous (continuous_reparam J) (reparam_mem hJ)
  · exact Real.continuous_exp.smul (hA.comp_continuous (continuous_reparam J) (reparam_mem hJ))

section Complete

variable [CompleteSpace E]

/-- Canonical fundamental matrix `Φ(t)` of `x'(t) = A(t) x(t)` on `J`, constructed via the
left Dyson series after reparametrizing `J` onto `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalMatrix (J : Set ℝ) (A : ℝ → (E →L[ℝ] E)) (t : ℝ) :
    E →L[ℝ] E :=
  TauCeti.dysonSeriesLeft (reparamCoeff J A) (reparamInv J t)

/-- Inverse `Φ(t)⁻¹` of the canonical fundamental matrix `Φ(t)` on `J`. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalMatrixInv (J : Set ℝ) (A : ℝ → (E →L[ℝ] E)) (t : ℝ) :
    E →L[ℝ] E :=
  TauCeti.dysonSeries (-reparamCoeff J A) (reparamInv J t)

/-- Transition operator `Φ(t, s) := Φ(t) Φ(s)⁻¹` of `x'(t) = A(t) x(t)` on `J`. -/
@[nolint defsWithUnderscore]
noncomputable def transitionMatrix (J : Set ℝ) (A : ℝ → (E →L[ℝ] E)) (t s : ℝ) :
    E →L[ℝ] E :=
  fundamentalMatrix J A t * fundamentalMatrixInv J A s

theorem hasDerivAt_fundamentalMatrix {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fundamentalMatrix J A) (A t * fundamentalMatrix J A t) t := by
  have hc := continuous_reparamCoeff hJ hA
  have hd1 := TauCeti.hasDerivAt_dysonSeriesLeft hc (reparamInv J t)
  have hd2 := hasDerivAt_reparamInv hJ ht
  have hcomp := hd1.scomp t hd2
  refine hcomp.congr_deriv ?_
  have hr := reparam_reparamInv hJ ht
  have hne := reparamDeriv_ne_zero J (reparamInv J t)
  change (reparamDeriv J (reparamInv J t))⁻¹ •
      (reparamDeriv J (reparamInv J t) • A (reparam J (reparamInv J t)) *
        fundamentalMatrix J A t) = A t * fundamentalMatrix J A t
  rw [hr, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem continuousOn_fundamentalMatrix {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) :
    ContinuousOn (fundamentalMatrix J A) J :=
  fun _ ht ↦ (hasDerivAt_fundamentalMatrix hJ hA ht).continuousAt.continuousWithinAt

theorem fundamentalMatrix_mul_inv {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) (t : ℝ) :
    fundamentalMatrix J A t * fundamentalMatrixInv J A t = 1 :=
  TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_reparamCoeff hJ hA) (reparamInv J t)

theorem fundamentalMatrixInv_mul {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) (t : ℝ) :
    fundamentalMatrixInv J A t * fundamentalMatrix J A t = 1 :=
  TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (continuous_reparamCoeff hJ hA) (reparamInv J t)

@[simp]
theorem transitionMatrix_self {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) (t : ℝ) :
    transitionMatrix J A t t = 1 :=
  fundamentalMatrix_mul_inv hJ hA t

theorem transitionMatrix_comp {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) (t u s : ℝ) :
    transitionMatrix J A t u * transitionMatrix J A u s = transitionMatrix J A t s := by
  calc
    (fundamentalMatrix J A t * fundamentalMatrixInv J A u) *
        (fundamentalMatrix J A u * fundamentalMatrixInv J A s)
      = fundamentalMatrix J A t *
          ((fundamentalMatrixInv J A u * fundamentalMatrix J A u) *
            fundamentalMatrixInv J A s) := by
          simp only [mul_assoc]
    _ = fundamentalMatrix J A t * fundamentalMatrixInv J A s := by
          rw [fundamentalMatrixInv_mul hJ hA u, one_mul]

theorem transitionMatrix_mul_inv {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) (t s : ℝ) :
    transitionMatrix J A t s * transitionMatrix J A s t = 1 := by
  rw [transitionMatrix_comp hJ hA, transitionMatrix_self hJ hA]

theorem hasDerivAt_transitionMatrix_left {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {t : ℝ} (ht : t ∈ J) (s : ℝ) :
    HasDerivAt (fun r ↦ transitionMatrix J A r s) (A t * transitionMatrix J A t s) t := by
  simpa [transitionMatrix, mul_assoc] using
    (hasDerivAt_fundamentalMatrix hJ hA ht).mul_const (fundamentalMatrixInv J A s)

theorem hasDerivAt_transitionMatrix_apply {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {t : ℝ} (ht : t ∈ J) (s : ℝ) (ξ : E) :
    HasDerivAt (fun r ↦ transitionMatrix J A r s ξ) (A t (transitionMatrix J A t s ξ)) t := by
  simpa using (hasDerivAt_transitionMatrix_left hJ hA ht s).clm_apply (hasDerivAt_const t ξ)

end Complete

/-- Predicate stating that `x : ℝ → E` solves `x'(t) = A(t) x(t)` on `J`. -/
@[expose, nolint defsWithUnderscore] def IsLinearSolution (A : ℝ → (E →L[ℝ] E)) (J : Set ℝ)
    (x : ℝ → E) : Prop :=
  ∀ t ∈ J, HasDerivAt x (A t (x t)) t

theorem isLinearSolution_transitionMatrix_apply [CompleteSpace E] {J : Set ℝ}
    (hJ : IsTimeDomain J) {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) (s : ℝ) (ξ : E) :
    IsLinearSolution A J fun t ↦ transitionMatrix J A t s ξ :=
  fun _ ht ↦ hasDerivAt_transitionMatrix_apply hJ hA ht s ξ

theorem IsLinearSolution.add {A : ℝ → (E →L[ℝ] E)} {J : Set ℝ} {x y : ℝ → E}
    (hx : IsLinearSolution A J x) (hy : IsLinearSolution A J y) :
    IsLinearSolution A J (x + y) := by
  intro t ht
  simpa [map_add] using (hx t ht).add (hy t ht)

theorem IsLinearSolution.smul {A : ℝ → (E →L[ℝ] E)} {J : Set ℝ} (c : ℝ) {x : ℝ → E}
    (hx : IsLinearSolution A J x) :
    IsLinearSolution A J fun t ↦ c • x t := by
  intro t ht
  exact ((hx t ht).const_smul c).congr_deriv (map_smul (A t) c (x t)).symm

section CompleteSol

variable [CompleteSpace E]

/-- Uniqueness and transition-matrix representation: every solution `x` of `x'(t) = A(t) x(t)`
on `J` satisfies `x(t) = Φ(t, s) x(s)` for all `s, t ∈ J`. -/
theorem eq_transitionMatrix_apply_of_isLinearSolution {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {x : ℝ → E}
    (hx : IsLinearSolution A J x) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    x t = transitionMatrix J A t s (x s) := by
  let a : ℝ := min s t
  let b : ℝ := max s t
  have hsub : Set.Icc a b ⊆ J := hJ.ordConnected.uIcc_subset hs ht
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_norm.comp_continuousOn hA).mono hsub)
  let K : ℝ := max K₀ 0
  let y : ℝ → E := fun u ↦ x u - transitionMatrix J A u s (x s)
  have hy_deriv : ∀ u ∈ Set.Icc a b, HasDerivAt y (A u (y u)) u := by
    intro u hu
    have huJ : u ∈ J := hsub hu
    exact ((hx u huJ).sub (hasDerivAt_transitionMatrix_apply hJ hA huJ s (x s))).congr_deriv
      (map_sub (A u) (x u) _).symm
  have hy_bound : ∀ u ∈ Set.Icc a b, ‖A u (y u)‖ ≤ K * ‖y u‖ := by
    intro u hu
    have hAu : ‖A u‖ ≤ K₀ := by simpa using hK₀ u hu
    calc ‖A u (y u)‖ ≤ ‖A u‖ * ‖y u‖ := (A u).le_opNorm (y u)
      _ ≤ K₀ * ‖y u‖ := mul_le_mul_of_nonneg_right hAu (norm_nonneg _)
      _ ≤ K * ‖y u‖ := mul_le_mul_of_nonneg_right (le_max_left K₀ 0) (norm_nonneg _)
  have hs_mem : s ∈ Set.Icc a b := ⟨min_le_left s t, le_max_left s t⟩
  have ht_mem : t ∈ Set.Icc a b := ⟨min_le_right s t, le_max_right s t⟩
  have hy_s : y s = 0 := by simp [y, transitionMatrix_self hJ hA s]
  have hy_t : y t = 0 :=
    TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc
      (fun u hu ↦ (hy_deriv u hu).hasDerivWithinAt) hy_bound hs_mem hy_s t ht_mem
  exact sub_eq_zero.mp hy_t

/-- Predicate stating that `(Φ, Φinv)` is a fundamental matrix pair of `x'(t) = A(t) x(t)` on
`J`. -/
structure IsFundamentalMatrix (A : ℝ → (E →L[ℝ] E)) (J : Set ℝ)
    (Φ Φinv : ℝ → (E →L[ℝ] E)) : Prop where
  /-- `Φ` solves the matrix differential equation `Φ'(t) = A(t) Φ(t)` on `J`. -/
  hasDerivAt : ∀ t ∈ J, HasDerivAt Φ (A t * Φ t) t
  /-- `Φ(t) Φ(t)⁻¹ = 1` for all `t ∈ J`. -/
  mul_inv : ∀ t ∈ J, Φ t * Φinv t = 1
  /-- `Φ(t)⁻¹ Φ(t) = 1` for all `t ∈ J`. -/
  inv_mul : ∀ t ∈ J, Φinv t * Φ t = 1

theorem isFundamentalMatrix_canonical {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) :
    IsFundamentalMatrix A J (fundamentalMatrix J A) (fundamentalMatrixInv J A) where
  hasDerivAt _ ht := hasDerivAt_fundamentalMatrix hJ hA ht
  mul_inv _ _ := fundamentalMatrix_mul_inv hJ hA _
  inv_mul _ _ := fundamentalMatrixInv_mul hJ hA _

/-- Any fundamental matrix pair `(Φ, Φinv)` determines the same transition operator
`Φ(t, s) = Φ(t) Φ(s)⁻¹`. -/
theorem transitionMatrix_eq_of_isFundamentalMatrix {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {Φ Φinv : ℝ → (E →L[ℝ] E)}
    (hΦ : IsFundamentalMatrix A J Φ Φinv) {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    transitionMatrix J A t s = Φ t * Φinv s := by
  ext ξ
  have hsol : IsLinearSolution A J fun r ↦ (Φ r * Φinv s) ξ := by
    intro r hr
    have hd : HasDerivAt (fun u ↦ Φ u * Φinv s) (A r * (Φ r * Φinv s)) r := by
      simpa [mul_assoc] using (hΦ.hasDerivAt r hr).mul_const (Φinv s)
    simpa using hd.clm_apply (hasDerivAt_const r ξ)
  have heq := eq_transitionMatrix_apply_of_isLinearSolution hJ hA hsol hs ht
  simp only [hΦ.mul_inv s hs, one_apply_eq_self] at heq
  exact heq.symm

/-! ### Grönwall exponential norm bounds on `transitionMatrix` -/

private lemma gronwall_integral_variable {φ k : ℝ → ℝ} {s t c : ℝ} (hst : s ≤ t) (hc : 0 ≤ c)
    (hφ_cont : ContinuousOn φ (Set.Icc s t)) (hk_cont : ContinuousOn k (Set.Icc s t))
    (hk_nonneg : ∀ u ∈ Set.Icc s t, 0 ≤ k u)
    (hbound : ∀ r ∈ Set.Icc s t, φ r ≤ c + ∫ u in s..r, k u * φ u) :
    φ t ≤ c * Real.exp (∫ u in s..t, k u) := by
  suffices hε : ∀ ε > 0, φ t ≤ (c + ε) * Real.exp (∫ u in s..t, k u) by
    have hlim : Tendsto (fun n : ℕ ↦ (c + 1 / ((n : ℝ) + 1)) * Real.exp (∫ u in s..t, k u))
        atTop (𝓝 (c * Real.exp (∫ u in s..t, k u))) := by
      have h1 : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 (c + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.mul tendsto_const_nhds
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    exact hε (1 / ((n : ℝ) + 1)) (one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  intro ε hε
  let c' : ℝ := c + ε
  have hc' : 0 < c' := by linarith
  let ψ : ℝ → ℝ := fun r ↦ c' + ∫ u in s..r, k u * φ u
  let intK : ℝ → ℝ := fun r ↦ ∫ u in s..r, k u
  let g : ℝ → ℝ := fun r ↦ ψ r * Real.exp (-intK r)
  have hint_kφ : ContinuousOn (fun u ↦ k u * φ u) (Set.Icc s t) := hk_cont.mul hφ_cont
  have hψ_cont : ContinuousOn ψ (Set.Icc s t) := by
    refine continuousOn_const.add ?_
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le hst]; exact hint_kφ.integrableOn_Icc)
    rwa [Set.uIcc_of_le hst] at h1
  have hintK_cont : ContinuousOn intK (Set.Icc s t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rw [Set.uIcc_of_le hst]; exact hk_cont.integrableOn_Icc)
    rwa [Set.uIcc_of_le hst] at h1
  have hg_cont : ContinuousOn g (Set.Icc s t) :=
    hψ_cont.mul (Real.continuous_exp.comp_continuousOn hintK_cont.neg)
  have hg_deriv : ∀ r ∈ Set.Ioo s t,
      HasDerivAt g ((k r * φ r - k r * ψ r) * Real.exp (-intK r)) r := by
    intro r hr
    have hmem : Set.Icc s t ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
    have hsub : Set.uIcc s r ⊆ Set.Icc s t := by
      rw [Set.uIcc_of_le hr.1.le]
      exact Set.Icc_subset_Icc_right hr.2.le
    have hψ' : HasDerivAt ψ (k r * φ r) r := by
      have hsm : StronglyMeasurableAtFilter (fun u ↦ k u * φ u) (𝓝 r) := by
        rw [← nhdsWithin_eq_nhds.mpr hmem]
        exact hint_kφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hint_kφ.mono hsub).intervalIntegrable hsm (hint_kφ.continuousAt hmem)
      simpa [ψ] using h1.const_add c'
    have hintK' : HasDerivAt intK (k r) r := by
      have hsm : StronglyMeasurableAtFilter k (𝓝 r) := by
        rw [← nhdsWithin_eq_nhds.mpr hmem]
        exact hk_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r
      exact intervalIntegral.integral_hasDerivAt_right
        (hk_cont.mono hsub).intervalIntegrable hsm (hk_cont.continuousAt hmem)
    have hexp' : HasDerivAt (fun x ↦ Real.exp (-intK x)) (-k r * Real.exp (-intK r)) r := by
      simpa [mul_comm] using hintK'.neg.exp
    convert hψ'.mul hexp' using 1
    ring
  have hg_anti : AntitoneOn g (Set.Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t) hg_cont ?_ ?_
    · rw [interior_Icc]
      exact fun r hr ↦ (hg_deriv r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(hg_deriv r hr).deriv]
      have hr' := Set.Ioo_subset_Icc_self hr
      have hφψ : φ r ≤ ψ r := by
        have := hbound r hr'
        dsimp only [ψ]
        linarith
      have hnonpos : k r * φ r - k r * ψ r ≤ 0 :=
        sub_nonpos.mpr (mul_le_mul_of_nonneg_left hφψ (hk_nonneg r hr'))
      exact mul_nonpos_of_nonpos_of_nonneg hnonpos (Real.exp_nonneg _)
  have hgt_le : g t ≤ g s := hg_anti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hgs : g s = c' := by simp [g, ψ, intK]
  rw [hgs] at hgt_le
  have hφt : φ t ≤ ψ t := by
    have := hbound t ⟨hst, le_rfl⟩
    dsimp only [ψ]
    linarith
  have hψt : ψ t ≤ c' * Real.exp (intK t) := by
    have hmul := mul_le_mul_of_nonneg_right hgt_le (Real.exp_nonneg (intK t))
    dsimp only [g] at hmul
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hφt.trans hψt

/-- Forward Grönwall bound `‖Φ(t, s)‖ ≤ exp (∫_s^t ‖A(u)‖ du)` for `s ≤ t` in `J`. -/
theorem norm_transitionMatrix_le_exp_integral {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hst : s ≤ t) :
    ‖transitionMatrix J A t s‖ ≤ Real.exp (∫ u in s..t, ‖A u‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ξ ↦ ?_
  have hsub : Set.Icc s t ⊆ J := by
    have h1 := hJ.ordConnected.uIcc_subset hs ht
    rwa [Set.uIcc_of_le hst] at h1
  have hint : ContinuousOn (fun u ↦ ‖A u‖) (Set.Icc s t) :=
    (continuous_norm.comp_continuousOn hA).mono hsub
  let φ : ℝ → ℝ := fun r ↦ ‖transitionMatrix J A r s ξ‖
  have hφ_cont : ContinuousOn φ (Set.Icc s t) := fun r hr ↦
    (hasDerivAt_transitionMatrix_apply hJ hA (hsub hr) s ξ).continuousAt.continuousWithinAt.norm
  have hφ_bound : ∀ r ∈ Set.Icc s t, φ r ≤ ‖ξ‖ + ∫ u in s..r, ‖A u‖ * φ u := by
    intro r hr
    have hsub_r : Set.Icc s r ⊆ Set.Icc s t := Set.Icc_subset_Icc_right hr.2
    have hd : ∀ u ∈ Set.Icc s r,
        HasDerivAt (fun v ↦ transitionMatrix J A v s ξ) (A u (transitionMatrix J A u s ξ)) u :=
      fun u hu ↦ hasDerivAt_transitionMatrix_apply hJ hA (hsub (hsub_r hu)) s ξ
    have hint_g : IntervalIntegrable (fun u ↦ A u (transitionMatrix J A u s ξ)) volume s r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hr.1]
      exact (hA.mono (hsub_r.trans hsub)).clm_apply
        fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hd u (by rwa [Set.uIcc_of_le hr.1] at hu)) hint_g
    have hnorm_int : ‖∫ u in s..r, A u (transitionMatrix J A u s ξ)‖ ≤
        ∫ u in s..r, ‖A u‖ * φ u := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall fun u _ ↦ (A u).le_opNorm _) ?_
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hr.1]
      exact (hint.mono hsub_r).mul (hφ_cont.mono hsub_r)
    have h0 : transitionMatrix J A s s ξ = ξ := by simp [transitionMatrix_self hJ hA s]
    have hdiff : transitionMatrix J A r s ξ =
        ξ + ∫ u in s..r, A u (transitionMatrix J A u s ξ) := by
      rw [hftc, h0]
      abel
    calc φ r = ‖ξ + ∫ u in s..r, A u (transitionMatrix J A u s ξ)‖ := by rw [← hdiff]
      _ ≤ ‖ξ‖ + ‖∫ u in s..r, A u (transitionMatrix J A u s ξ)‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ + ∫ u in s..r, ‖A u‖ * φ u := by gcongr
  have hgron := gronwall_integral_variable hst (norm_nonneg ξ) hφ_cont hint
    (fun _ _ ↦ norm_nonneg _) hφ_bound
  simpa [φ, mul_comm] using hgron

/-- Backward Grönwall bound `‖Φ(t, s)‖ ≤ exp (∫_t^s ‖A(u)‖ du)` for `t ≤ s` in `J`. -/
theorem norm_transitionMatrix_le_exp_integral_of_le {J : Set ℝ} (hJ : IsTimeDomain J)
    {A : ℝ → (E →L[ℝ] E)} (hA : ContinuousOn A J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (hts : t ≤ s) :
    ‖transitionMatrix J A t s‖ ≤ Real.exp (∫ u in t..s, ‖A u‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun ξ ↦ ?_
  have hsub : Set.Icc t s ⊆ J := by
    have h1 := hJ.ordConnected.uIcc_subset ht hs
    rwa [Set.uIcc_of_le hts] at h1
  have hrev_mem : ∀ r ∈ Set.Icc t s, s + t - r ∈ Set.Icc t s :=
    fun _ hr ↦ ⟨by linarith [hr.2], by linarith [hr.1]⟩
  let k : ℝ → ℝ := fun u ↦ ‖A (s + t - u)‖
  have hk_cont : ContinuousOn k (Set.Icc t s) :=
    ((continuous_norm.comp_continuousOn hA).mono hsub).comp
      (continuous_const.sub continuous_id).continuousOn hrev_mem
  let γ : ℝ → E := fun r ↦ transitionMatrix J A (s + t - r) s ξ
  have hγ_deriv : ∀ r ∈ Set.Icc t s, HasDerivAt γ (-A (s + t - r) (γ r)) r := by
    intro r hr
    have hd1 := hasDerivAt_transitionMatrix_apply hJ hA (hsub (hrev_mem r hr)) s ξ
    have hd2 : HasDerivAt (fun x : ℝ ↦ s + t - x) (-1) r :=
      ((hasDerivAt_const r (s + t)).sub (hasDerivAt_id' r)).congr_deriv (by ring)
    exact (hd1.scomp r hd2).congr_deriv (by simp [γ])
  let φ : ℝ → ℝ := fun r ↦ ‖γ r‖
  have hφ_cont : ContinuousOn φ (Set.Icc t s) :=
    fun r hr ↦ (hγ_deriv r hr).continuousAt.continuousWithinAt.norm
  have hφ_bound : ∀ r ∈ Set.Icc t s, φ r ≤ ‖ξ‖ + ∫ u in t..r, k u * φ u := by
    intro r hr
    have hsub_r : Set.Icc t r ⊆ Set.Icc t s := Set.Icc_subset_Icc_right hr.2
    have hint_g : IntervalIntegrable (fun u ↦ -A (s + t - u) (γ u)) volume t r := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hr.1]
      have hA_rev : ContinuousOn (fun u ↦ -A (s + t - u)) (Set.Icc t r) :=
        ((hA.mono hsub).comp (continuous_const.sub continuous_id).continuousOn
          fun u hu ↦ hrev_mem u (hsub_r hu)).neg
      exact hA_rev.clm_apply fun u hu ↦ (hγ_deriv u (hsub_r hu)).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hγ_deriv u (hsub_r (by rwa [Set.uIcc_of_le hr.1] at hu))) hint_g
    have hnorm_int : ‖∫ u in t..r, -A (s + t - u) (γ u)‖ ≤ ∫ u in t..r, k u * φ u := by
      refine intervalIntegral.norm_integral_le_of_norm_le hr.1
        (Eventually.of_forall fun u _ ↦ ?_) ?_
      · simpa [k, φ] using (A (s + t - u)).le_opNorm (γ u)
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hr.1]
        exact (hk_cont.mono hsub_r).mul (hφ_cont.mono hsub_r)
    have h0 : γ t = ξ := by
      have : s + t - t = s := by ring
      simp [γ, this, transitionMatrix_self hJ hA s]
    have hdiff : γ r = ξ + ∫ u in t..r, -A (s + t - u) (γ u) := by
      rw [hftc, h0]
      abel
    calc φ r = ‖ξ + ∫ u in t..r, -A (s + t - u) (γ u)‖ := by rw [← hdiff]
      _ ≤ ‖ξ‖ + ‖∫ u in t..r, -A (s + t - u) (γ u)‖ := norm_add_le _ _
      _ ≤ ‖ξ‖ + ∫ u in t..r, k u * φ u := by gcongr
  have hgron := gronwall_integral_variable hts (norm_nonneg ξ) hφ_cont hk_cont
    (fun _ _ ↦ norm_nonneg _) hφ_bound
  have hint_eq : (∫ u in t..s, k u) = ∫ u in t..s, ‖A u‖ := by
    have := intervalIntegral.integral_comp_sub_left (fun u ↦ ‖A u‖) (s + t) (a := t) (b := s)
    simpa [k, add_sub_cancel_left, add_sub_cancel_right] using this
  have hγs : γ s = transitionMatrix J A t s ξ := by
    have : s + t - s = t := by ring
    simp [γ, this]
  rw [← hγs]
  calc φ s ≤ ‖ξ‖ * Real.exp (∫ u in t..s, k u) := hgron
    _ = Real.exp (∫ u in t..s, ‖A u‖) * ‖ξ‖ := by rw [hint_eq, mul_comm]

end CompleteSol

end LinearODE

end Papers.arxiv_2411_05765
