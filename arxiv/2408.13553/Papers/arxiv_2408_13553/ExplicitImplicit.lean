module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Decoupling
   technology for systems of evolutionary equations", arXiv:2408.13553v1,
   https://arxiv.org/abs/2408.13553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AdditiveSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorDifference

/-!
# Explicit-Implicit and Factorized Decoupling Schemes for Evolutionary Systems

Formalization of Section 3 (`Explicit-implicit schemes`) of Petr N. Vabishchevich,
"Decoupling technology for systems of evolutionary equations" (`arXiv:2408.13553v1`).

## Main declarations & source correspondence

All declarations live in `Papers.arxiv_2408_13553` and correspond to Section 3 of
`DC-sys.tex`:

- **Diagonal explicit-implicit two-level scheme (`(\ref{3.2})`, Theorem 1 `\label{t-1}`)**:
  `IsDiagExplicitImplicitStep`, `IsDiagExplicitImplicitScheme`,
  `isDiagExplicitImplicitStep_iff`, `diagExplicitImplicitStep_componentwise`, `theorem_1`.
- **Triangular explicit-implicit two-level scheme (`(\ref{3.8})`, Theorem 2 `\label{t-2}`)**:
  `IsTriangExplicitImplicitStep`, `IsTriangExplicitImplicitScheme`,
  `isTriangExplicitImplicitStep_iff`, `triangExplicitImplicitStep_componentwise`, `theorem_2`.
- **Alternating-triangular two-level schemes (`(\ref{3.9})`--`(\ref{3.11})`, Theorem 3
  `\label{t-3}`)**: `IsAltTriangOneFactorStep`, `altTriangOneFactor_stability`,
  `IsFactorizedAltTriangStep`, `IsFactorizedAltTriangScheme`, `factorizedPreconditioner_eq`,
  `theorem_3`.
- **Three-level diagonal explicit-implicit scheme (`(\ref{3.16})`, Theorem 4 `\label{t-4}`)**:
  `IsThreeLevelDiagExplicitImplicitStep`, `IsThreeLevelDiagExplicitImplicitScheme`,
  `isThreeLevelDiagExplicitImplicitStep_iff`, `theorem_4`.
- **Three-level regularized alternating-triangular scheme (`(\ref{3.19})`, Theorem 5
  `\label{t-5}`)**: `IsThreeLevelAltTriangStep`, `IsThreeLevelAltTriangScheme`,
  `isThreeLevelAltTriangStep_iff`, `theorem_5_repaired`, `theorem5_erratum_counterexample`.

## Formalization Notes

- **Theorem 5 (`\label{t-5}` in `DC-sys.tex`)**: Theorem 5 claims that for `σ ≥ 1 / 2`, the
  three-level regularized alternating-triangular scheme `(\ref{3.19})` with initial data
  `(\ref{3.13})` satisfies the two-level `A`-energy norm estimate `‖y^{n+1}‖_A ≤ ‖y^0‖_A` of
  `(\ref{3.5})`. Rewriting `(\ref{3.19})` in canonical three-level form gives
  `B = I + σ τ A` and `R = (2τ)⁻¹ (I + σ τ A) + σ² τ A₁ A₂ > (1 / 4) A`, so the three-level
  stability theorem implies monotonicity of the three-level energy `ℰ^{n+1} ≤ ℰ^1` (`(\ref{3.15})`)
  rather than monotonicity of `‖y^n‖_A`. Even with the paper's two-level initialization
  `(I + σ τ A) (y^1 - y^0) / τ + A y^0 = 0`, `‖y^2‖_A` can exceed `‖y^0‖_A` (for `p = 2`,
  `A = I`, `τ = 20`, `σ = 1 / 2`, `‖y^0‖_A = 1` yields `‖y^2‖_A = 161 / 99 > 1`), as shown in
  `theorem5_erratum_counterexample` and repaired in `theorem_5_repaired`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap NumericalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2408_13553

section BlockInnerHelpers

variable {ι : Type*} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [Fintype ι]

private lemma inner_diagBlockOp_left {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : A.IsSymmetric) (x y : PiLp 2 H) :
    ⟪diagBlockOp A x, y⟫_ℝ = ⟪x, diagBlockOp A y⟫_ℝ := by
  rw [diagBlockOp_def]
  simp only [sum_apply, sum_inner, inner_sum, comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(coordProjOp_isSymmetric H i).apply_clm, hA.apply_clm,
    (coordProjOp_isSymmetric H i).apply_clm]

private lemma inner_diagBlockOp_nonneg {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : IsPosDefOp A) (x : PiLp 2 H) : 0 ≤ ⟪diagBlockOp A x, x⟫_ℝ := by
  rw [diagBlockOp_def]
  simp only [sum_apply, sum_inner, comp_apply]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [(coordProjOp_isSymmetric H i).apply_clm]; exact hA.inner_nonneg _

variable [LinearOrder ι]

private lemma inner_strictLowerBlockOp_left {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : A.IsSymmetric) (x y : PiLp 2 H) :
    ⟪strictLowerBlockOp A x, y⟫_ℝ = ⟪x, strictUpperBlockOp A y⟫_ℝ := by
  rw [strictLowerBlockOp_def, strictUpperBlockOp_def]
  simp only [sum_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hij
  · simp only [comp_apply]
    rw [(coordProjOp_isSymmetric H i).apply_clm, hA.apply_clm,
      (coordProjOp_isSymmetric H j).apply_clm]
  · simp

private lemma inner_lowerHalfTriangOp_left {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : A.IsSymmetric) (x y : PiLp 2 H) :
    ⟪lowerHalfTriangOp A x, y⟫_ℝ = ⟪x, upperHalfTriangOp A y⟫_ℝ := by
  rw [lowerHalfTriangOp_def, upperHalfTriangOp_def]
  simp only [add_apply, smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [inner_strictLowerBlockOp_left hA, inner_diagBlockOp_left hA]; ring

private lemma inner_lowerHalfTriangOp_comp_upperHalfTriangOp
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : A.IsSymmetric) (x y : PiLp 2 H) :
    ⟪(lowerHalfTriangOp A ∘L upperHalfTriangOp A) x, y⟫_ℝ =
      ⟪upperHalfTriangOp A x, upperHalfTriangOp A y⟫_ℝ := by
  rw [comp_apply, inner_lowerHalfTriangOp_left hA]

private lemma lowerHalfTriangOp_comp_upperHalfTriangOp_isSymmetric
    {A : PiLp 2 H →L[ℝ] PiLp 2 H} (hA : A.IsSymmetric) :
    (lowerHalfTriangOp A ∘L upperHalfTriangOp A).IsSymmetric := fun x y ↦ by
  change ⟪(lowerHalfTriangOp A ∘L upperHalfTriangOp A) x, y⟫_ℝ =
    ⟪x, (lowerHalfTriangOp A ∘L upperHalfTriangOp A) y⟫_ℝ
  rw [inner_lowerHalfTriangOp_comp_upperHalfTriangOp hA x y]
  symm
  rw [real_inner_comm, inner_lowerHalfTriangOp_comp_upperHalfTriangOp hA y x]
  exact real_inner_comm _ _

private lemma two_mul_inner_lowerHalfTriangOp_self {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : A.IsSymmetric) (x : PiLp 2 H) :
    2 * ⟪lowerHalfTriangOp A x, x⟫_ℝ = ⟪A x, x⟫_ℝ := by
  have hU : ⟪upperHalfTriangOp A x, x⟫_ℝ = ⟪lowerHalfTriangOp A x, x⟫_ℝ := by
    rw [inner_lowerHalfTriangOp_left hA, real_inner_comm]
  conv_rhs => rw [← lowerHalfTriangOp_add_upperHalfTriangOp A]
  simp only [add_apply, inner_add_left, hU]; ring

end BlockInnerHelpers

/-! ### Two-Level Explicit-Implicit and Alternating-Triangular Schemes -/

section TwoLevelSchemes

variable {ι : Type*} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [Fintype ι]

/-- Single step of the diagonal explicit-implicit two-level scheme on `PiLp 2 H`. -/
def IsDiagExplicitImplicitStep (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : Prop :=
  τ⁻¹ • (yNext - yPrev) + diagBlockOp A (σ • yNext + (1 - σ) • yPrev) +
    (A - diagBlockOp A) yPrev = 0

/-- Unfolding lemma for `IsDiagExplicitImplicitStep`. -/
theorem isDiagExplicitImplicitStep_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : IsDiagExplicitImplicitStep A τ σ yPrev yNext ↔
      τ⁻¹ • (yNext - yPrev) + diagBlockOp A (σ • yNext + (1 - σ) • yPrev) +
        (A - diagBlockOp A) yPrev = 0 := Iff.rfl

/-- Trajectory predicate for the diagonal explicit-implicit two-level scheme. -/
def IsDiagExplicitImplicitScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop :=
  ∀ n : ℕ, IsDiagExplicitImplicitStep A τ σ (y n) (y (n + 1))

/-- Unfolding lemma for `IsDiagExplicitImplicitScheme`. -/
theorem isDiagExplicitImplicitScheme_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsDiagExplicitImplicitScheme A τ σ y ↔
      ∀ n : ℕ, IsDiagExplicitImplicitStep A τ σ (y n) (y (n + 1)) := Iff.rfl

/-- Canonical two-level reformulation of `IsDiagExplicitImplicitStep` with preconditioner
`B = 1 + (σ * τ) • diagBlockOp A`. -/
theorem isDiagExplicitImplicitStep_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsDiagExplicitImplicitStep A τ σ yPrev yNext ↔
      IsTwoLevelStep (1 + (σ * τ) • diagBlockOp A) A τ yPrev yNext := by
  rw [isDiagExplicitImplicitStep_def, isTwoLevelStep_iff]
  have h1 : τ⁻¹ * (σ * τ) = σ := by field_simp
  have hlhs :
      τ⁻¹ • (yNext - yPrev) + diagBlockOp A (σ • yNext + (1 - σ) • yPrev) +
          (A - diagBlockOp A) yPrev =
        τ⁻¹ • (1 + (σ * τ) • diagBlockOp A) (yNext - yPrev) + A yPrev := by
    simp only [add_apply, one_apply_eq_self, smul_apply, sub_apply, map_add, map_sub,
      map_smul, smul_add, smul_sub, smul_smul, h1]
    module
  rw [hlhs]

/-- Decoupled componentwise equations for a single step of the diagonal explicit-implicit scheme. -/
theorem diagExplicitImplicitStep_componentwise {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (yPrev yNext : PiLp 2 H) :
    IsDiagExplicitImplicitStep A τ σ yPrev yNext ↔
      ∀ α : ι,
        (1 + (σ * τ) • blockEntry A α α) (yNext α) =
          (1 + (σ * τ) • blockEntry A α α) (yPrev α) -
            τ • ∑ β : ι, blockEntry A α β (yPrev β) := by
  rw [isDiagExplicitImplicitStep_iff hτ, isTwoLevelStep_iff]
  set B : PiLp 2 H →L[ℝ] PiLp 2 H := 1 + (σ * τ) • diagBlockOp A
  have hscaled : τ⁻¹ • B (yNext - yPrev) + A yPrev = 0 ↔ B yNext = B yPrev - τ • A yPrev := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congrArg (τ • ·) h
      rw [smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero, map_sub] at h0
      exact sub_eq_zero.mp (by rw [← h0]; abel)
    · have hsub : B (yNext - yPrev) = - (τ • A yPrev) := by rw [map_sub, h]; abel
      rw [hsub, smul_neg, smul_smul, inv_mul_cancel₀ hτ, one_smul, neg_add_cancel]
  rw [hscaled]
  refine ⟨fun h α ↦ ?_, fun h ↦ ?_⟩
  · have hα := congrArg (fun z : PiLp 2 H ↦ z α) h
    rw [PiLp.sub_apply, PiLp.smul_apply, apply_eq_sum_blockEntry A yPrev α] at hα
    simpa only [B, add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.smul_apply,
      diagBlockOp_apply] using hα
  · ext α
    have hα := h α
    rw [← apply_eq_sum_blockEntry A yPrev α] at hα
    simpa only [B, add_apply, one_apply_eq_self, smul_apply, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, diagBlockOp_apply] using hα

/-- Stability of the diagonal explicit-implicit scheme in the `A`-energy norm under `0 < τ`,
`IsPosDefOp A`, `0 < γ`, `FormLe A (γ • diagBlockOp A)`, and `γ ≤ 2 * σ`. -/
theorem theorem_1 {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ σ γ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hγ : 0 < γ)
    (hAgamma : FormLe A (γ • diagBlockOp A)) (hσ : γ ≤ 2 * σ)
    {y : ℕ → PiLp 2 H} (hy : IsDiagExplicitImplicitScheme A τ σ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) := by
  have hBA : FormLe ((τ / 2) • A) (1 + (σ * τ) • diagBlockOp A) := by
    intro x
    simp only [smul_apply, add_apply, one_apply_eq_self, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    have hAgx : ⟪A x, x⟫_ℝ ≤ γ * ⟪diagBlockOp A x, x⟫_ℝ := by
      simpa [smul_apply, inner_smul_left] using hAgamma x
    have hinv : γ⁻¹ * ⟪A x, x⟫_ℝ ≤ ⟪diagBlockOp A x, x⟫_ℝ := (inv_mul_le_iff₀ hγ).mpr hAgx
    have hhalf : (1 / 2 : ℝ) ≤ σ * γ⁻¹ := (le_mul_inv_iff₀ hγ).mpr (by linarith)
    have h2 : (τ / 2) * ⟪A x, x⟫_ℝ ≤ (σ * τ) * (γ⁻¹ * ⟪A x, x⟫_ℝ) := by
      nlinarith [hhalf, mul_nonneg hτ.le (hA.inner_nonneg x)]
    have h3 : (σ * τ) * (γ⁻¹ * ⟪A x, x⟫_ℝ) ≤ (σ * τ) * ⟪diagBlockOp A x, x⟫_ℝ :=
      mul_le_mul_of_nonneg_left hinv (mul_nonneg (by linarith) hτ.le)
    linarith [real_inner_self_nonneg (x := x)]
  exact twoLevelScheme_stability hτ hA hBA
    (fun k ↦ (isDiagExplicitImplicitStep_iff hτ.ne' σ (y k) (y (k + 1))).mp (hy k)) n

section TriangularAndAlternating

variable [LinearOrder ι]

/-- Single step of the triangular explicit-implicit two-level scheme on `PiLp 2 H`. -/
def IsTriangExplicitImplicitStep (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (yPrev yNext : PiLp 2 H) : Prop :=
  τ⁻¹ • (yNext - yPrev) + (strictLowerBlockOp A + diagBlockOp A) yNext +
    strictUpperBlockOp A yPrev = 0

/-- Unfolding lemma for `IsTriangExplicitImplicitStep`. -/
theorem isTriangExplicitImplicitStep_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (yPrev yNext : PiLp 2 H) : IsTriangExplicitImplicitStep A τ yPrev yNext ↔
      τ⁻¹ • (yNext - yPrev) + (strictLowerBlockOp A + diagBlockOp A) yNext +
        strictUpperBlockOp A yPrev = 0 := Iff.rfl

/-- Trajectory predicate for the triangular explicit-implicit two-level scheme. -/
def IsTriangExplicitImplicitScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop :=
  ∀ n : ℕ, IsTriangExplicitImplicitStep A τ (y n) (y (n + 1))

/-- Unfolding lemma for `IsTriangExplicitImplicitScheme`. -/
theorem isTriangExplicitImplicitScheme_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ : ℝ)
    (y : ℕ → PiLp 2 H) : IsTriangExplicitImplicitScheme A τ y ↔
      ∀ n : ℕ, IsTriangExplicitImplicitStep A τ (y n) (y (n + 1)) := Iff.rfl

/-- Canonical two-level reformulation of `IsTriangExplicitImplicitStep` with preconditioner
`B = 1 + τ • (strictLowerBlockOp A + diagBlockOp A)`. -/
theorem isTriangExplicitImplicitStep_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    {τ : ℝ} (hτ : τ ≠ 0) (yPrev yNext : PiLp 2 H) :
    IsTriangExplicitImplicitStep A τ yPrev yNext ↔
      IsTwoLevelStep (1 + τ • (strictLowerBlockOp A + diagBlockOp A)) A τ yPrev yNext := by
  rw [isTriangExplicitImplicitStep_def, isTwoLevelStep_iff]
  have hB : (1 + τ • (strictLowerBlockOp A + diagBlockOp A)) (yNext - yPrev) =
      (yNext - yPrev) + τ • (strictLowerBlockOp A (yNext - yPrev) +
        diagBlockOp A (yNext - yPrev)) := by
    simp only [add_apply, one_apply_eq_self, smul_apply]
  have hAeq : A yPrev =
      strictLowerBlockOp A yPrev + diagBlockOp A yPrev + strictUpperBlockOp A yPrev := by
    conv_lhs => rw [eq_strictLower_add_diag_add_strictUpper A]
    simp only [add_apply]
  rw [hB, smul_add, smul_smul, inv_mul_cancel₀ hτ, one_smul,
    map_sub (strictLowerBlockOp A), map_sub (diagBlockOp A), hAeq,
    add_apply (strictLowerBlockOp A) (diagBlockOp A) yNext]
  abel_nf

private lemma sum_filter_le_eq_add_filter_lt {M : Type*} [AddCommMonoid M]
    (g : ι → M) (α : ι) :
    ∑ β ∈ Finset.univ.filter (· ≤ α), g β =
      g α + ∑ β ∈ Finset.univ.filter (· < α), g β := by
  have hsub : Finset.univ.filter (· ≤ α) = insert α (Finset.univ.filter (· < α)) := by
    ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  exact hsub ▸ Finset.sum_insert (by simp)

/-- Sequential lower-triangular componentwise realization of `IsTriangExplicitImplicitStep`. -/
theorem triangExplicitImplicitStep_componentwise {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    {τ : ℝ} (hτ : τ ≠ 0) (yPrev yNext : PiLp 2 H) :
    IsTriangExplicitImplicitStep A τ yPrev yNext ↔
      ∀ α : ι,
        yNext α + τ • ∑ β ∈ Finset.univ.filter (· ≤ α), blockEntry A α β (yNext β) =
          yPrev α - τ • ∑ β ∈ Finset.univ.filter (α < ·), blockEntry A α β (yPrev β) := by
  rw [isTriangExplicitImplicitStep_def]
  have hscaled :
      τ⁻¹ • (yNext - yPrev) + (strictLowerBlockOp A + diagBlockOp A) yNext +
          strictUpperBlockOp A yPrev = 0 ↔
        yNext + τ • (strictLowerBlockOp A yNext + diagBlockOp A yNext) =
          yPrev - τ • strictUpperBlockOp A yPrev := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h0 := congrArg (τ • ·) h
      rw [smul_add, smul_add, smul_smul, mul_inv_cancel₀ hτ, one_smul, smul_zero, add_apply] at h0
      exact sub_eq_zero.mp (by rw [← h0]; abel)
    · have h0 : (yNext - yPrev) + τ • (strictLowerBlockOp A yNext + diagBlockOp A yNext) +
          τ • strictUpperBlockOp A yPrev = 0 := by rw [← sub_eq_zero.mpr h]; abel
      have h1 := congrArg (τ⁻¹ • ·) h0
      rw [smul_add, smul_add, smul_smul, inv_mul_cancel₀ hτ, one_smul,
        smul_smul, inv_mul_cancel₀ hτ, one_smul, smul_zero] at h1
      simpa only [add_apply] using h1
  have hcoord : ∀ u : PiLp 2 H, ∀ α : ι,
      (u + τ • (strictLowerBlockOp A u + diagBlockOp A u)) α =
        u α + τ • ∑ β ∈ Finset.univ.filter (· ≤ α), blockEntry A α β (u β) := by
    intro u α
    simp only [PiLp.add_apply, PiLp.smul_apply, strictLowerBlockOp_apply, diagBlockOp_apply]
    rw [sum_filter_le_eq_add_filter_lt (fun β ↦ blockEntry A α β (u β)) α,
      add_comm (blockEntry A α α (u α))]
  rw [hscaled]
  refine ⟨fun h α ↦ ?_, fun h ↦ ?_⟩
  · have hα := congrArg (fun z : PiLp 2 H ↦ z α) h
    rw [hcoord yNext α] at hα
    simpa only [PiLp.sub_apply, PiLp.smul_apply, strictUpperBlockOp_apply] using hα
  · ext α
    rw [hcoord yNext α]
    simpa only [PiLp.sub_apply, PiLp.smul_apply, strictUpperBlockOp_apply] using h α

/-- Unconditional `A`-energy norm stability of the triangular explicit-implicit scheme under
`0 < τ` and `IsPosDefOp A`. -/
theorem theorem_2 {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A)
    {y : ℕ → PiLp 2 H} (hy : IsTriangExplicitImplicitScheme A τ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) := by
  have hBA : FormLe ((τ / 2) • A) (1 + τ • (strictLowerBlockOp A + diagBlockOp A)) := by
    intro x
    simp only [smul_apply, add_apply, one_apply_eq_self, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    have hU : ⟪strictUpperBlockOp A x, x⟫_ℝ = ⟪strictLowerBlockOp A x, x⟫_ℝ := by
      rw [inner_strictLowerBlockOp_left hA.isSymmetric, real_inner_comm]
    have hAeq : ⟪A x, x⟫_ℝ = 2 * ⟪strictLowerBlockOp A x, x⟫_ℝ + ⟪diagBlockOp A x, x⟫_ℝ := by
      conv_lhs => rw [eq_strictLower_add_diag_add_strictUpper A]
      simp only [add_apply, inner_add_left, hU]; ring
    have hLD : (1 / 2 : ℝ) * ⟪A x, x⟫_ℝ ≤
        ⟪strictLowerBlockOp A x, x⟫_ℝ + ⟪diagBlockOp A x, x⟫_ℝ := by
      linarith [inner_diagBlockOp_nonneg hA x]
    nlinarith [hτ.le, hLD, real_inner_self_nonneg (x := x)]
  exact twoLevelScheme_stability hτ hA hBA
    (fun k ↦ (isTriangExplicitImplicitStep_iff hτ.ne' (y k) (y (k + 1))).mp (hy k)) n

/-- Single step of the single-factor alternating-triangular scheme with preconditioner
`B = 1 + (σ * τ) • lowerHalfTriangOp A`. -/
def IsAltTriangOneFactorStep (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : Prop :=
  IsTwoLevelStep (1 + (σ * τ) • lowerHalfTriangOp A) A τ yPrev yNext

/-- Unfolding lemma for `IsAltTriangOneFactorStep`. -/
theorem isAltTriangOneFactorStep_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : IsAltTriangOneFactorStep A τ σ yPrev yNext ↔
      IsTwoLevelStep (1 + (σ * τ) • lowerHalfTriangOp A) A τ yPrev yNext := Iff.rfl

/-- Trajectory predicate for the single-factor alternating-triangular scheme. -/
def IsAltTriangOneFactorScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop :=
  ∀ n : ℕ, IsAltTriangOneFactorStep A τ σ (y n) (y (n + 1))

/-- Stability of the single-factor alternating-triangular scheme in the `A`-energy norm
for `0 < τ`, `IsPosDefOp A`, and `1 ≤ σ`. -/
theorem altTriangOneFactor_stability {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ σ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 ≤ σ)
    {y : ℕ → PiLp 2 H} (hy : IsAltTriangOneFactorScheme A τ σ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) := by
  have hBA : FormLe ((τ / 2) • A) (1 + (σ * τ) • lowerHalfTriangOp A) := by
    intro x
    simp only [smul_apply, add_apply, one_apply_eq_self, inner_add_left,
      inner_smul_left, RCLike.conj_to_real]
    have hL : 2 * ⟪lowerHalfTriangOp A x, x⟫_ℝ = ⟪A x, x⟫_ℝ :=
      two_mul_inner_lowerHalfTriangOp_self hA.isSymmetric x
    have hLx : 0 ≤ ⟪lowerHalfTriangOp A x, x⟫_ℝ := by linarith [hA.inner_nonneg x]
    nlinarith [mul_nonneg hτ.le hLx, hσ, hL, real_inner_self_nonneg (x := x)]
  exact twoLevelScheme_stability hτ hA hBA hy n

/-- Single step of the factorized alternating-triangular scheme with preconditioner
`B = (1 + (σ * τ) • lowerHalfTriangOp A) ∘L (1 + (σ * τ) • upperHalfTriangOp A)`. -/
def IsFactorizedAltTriangStep (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : Prop :=
  IsTwoLevelStep
    ((1 + (σ * τ) • lowerHalfTriangOp A) ∘L (1 + (σ * τ) • upperHalfTriangOp A))
    A τ yPrev yNext

/-- Unfolding lemma for `IsFactorizedAltTriangStep`. -/
theorem isFactorizedAltTriangStep_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev yNext : PiLp 2 H) : IsFactorizedAltTriangStep A τ σ yPrev yNext ↔
      IsTwoLevelStep
        ((1 + (σ * τ) • lowerHalfTriangOp A) ∘L (1 + (σ * τ) • upperHalfTriangOp A))
        A τ yPrev yNext := Iff.rfl

/-- Trajectory predicate for the factorized alternating-triangular scheme. -/
def IsFactorizedAltTriangScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop :=
  ∀ n : ℕ, IsFactorizedAltTriangStep A τ σ (y n) (y (n + 1))

/-- Unfolding lemma for `IsFactorizedAltTriangScheme`. -/
theorem isFactorizedAltTriangScheme_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsFactorizedAltTriangScheme A τ σ y ↔
      ∀ n : ℕ, IsFactorizedAltTriangStep A τ σ (y n) (y (n + 1)) := Iff.rfl

/-- Expansion of the factorized alternating-triangular preconditioner
`(1 + (σ * τ) • A₁) ∘L (1 + (σ * τ) • A₂) = 1 + (σ * τ) • A + (σ^2 * τ^2) • (A₁ ∘L A₂)`. -/
theorem factorizedPreconditioner_eq (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ) :
    (1 + (σ * τ) • lowerHalfTriangOp A) ∘L (1 + (σ * τ) • upperHalfTriangOp A) =
      1 + (σ * τ) • A + (σ ^ 2 * τ ^ 2) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hsum : lowerHalfTriangOp A x + upperHalfTriangOp A x = A x := by
    rw [← add_apply, lowerHalfTriangOp_add_upperHalfTriangOp]
  simp only [comp_apply, add_apply, one_apply_eq_self, smul_apply, map_add, map_smul,
    smul_add, smul_smul]
  rw [← hsum, show σ * τ * (σ * τ) = σ ^ 2 * τ ^ 2 by ring]
  module

/-- Symmetry of the factorized alternating-triangular preconditioner when `A.IsSymmetric`. -/
theorem factorizedPreconditioner_isSymmetric {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : A.IsSymmetric) (τ σ : ℝ) :
    ((1 + (σ * τ) • lowerHalfTriangOp A) ∘L
      (1 + (σ * τ) • upperHalfTriangOp A)).IsSymmetric := by
  rw [factorizedPreconditioner_eq]
  have hProdSym := lowerHalfTriangOp_comp_upperHalfTriangOp_isSymmetric hA
  intro x y
  change ⟪(1 + (σ * τ) • A +
      (σ ^ 2 * τ ^ 2) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)) x, y⟫_ℝ =
    ⟪x, (1 + (σ * τ) • A +
      (σ ^ 2 * τ ^ 2) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)) y⟫_ℝ
  simp only [add_apply, one_apply_eq_self, smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hA.apply_clm x y, hProdSym.apply_clm x y]

/-- Quadratic-form lower bound `FormLe ((τ / 2) • A) B` for the factorized alternating-triangular
preconditioner when `0 < τ`, `IsPosDefOp A`, and `1 / 2 ≤ σ`. -/
theorem factorizedPreconditioner_formLe {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ σ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 / 2 ≤ σ) :
    FormLe ((τ / 2) • A)
      ((1 + (σ * τ) • lowerHalfTriangOp A) ∘L (1 + (σ * τ) • upperHalfTriangOp A)) := by
  rw [factorizedPreconditioner_eq]
  intro x
  simp only [smul_apply, add_apply, one_apply_eq_self, inner_add_left,
    inner_smul_left, RCLike.conj_to_real]
  have hProd : 0 ≤ ⟪(lowerHalfTriangOp A ∘L upperHalfTriangOp A) x, x⟫_ℝ := by
    rw [inner_lowerHalfTriangOp_comp_upperHalfTriangOp hA.isSymmetric]
    exact real_inner_self_nonneg
  have h2 : 0 ≤ (σ ^ 2 * τ ^ 2) * ⟪(lowerHalfTriangOp A ∘L upperHalfTriangOp A) x, x⟫_ℝ :=
    mul_nonneg (by positivity) hProd
  have h1 : (τ / 2) * ⟪A x, x⟫_ℝ ≤ (σ * τ) * ⟪A x, x⟫_ℝ := by
    nlinarith [mul_nonneg hτ.le (hA.inner_nonneg x), hσ]
  linarith [real_inner_self_nonneg (x := x)]

/-- Unconditional `A`-energy norm stability of the factorized alternating-triangular scheme
for `0 < τ`, `IsPosDefOp A`, and `1 / 2 ≤ σ`. -/
theorem theorem_3 {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ σ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 / 2 ≤ σ)
    {y : ℕ → PiLp 2 H} (hy : IsFactorizedAltTriangScheme A τ σ y) (n : ℕ) :
    A.deformedNorm (y n) ≤ A.deformedNorm (y 0) :=
  twoLevelScheme_stability hτ hA (factorizedPreconditioner_formLe hτ hA hσ) hy n

end TriangularAndAlternating

end TwoLevelSchemes

/-! ### Three-Level Explicit-Implicit and Regularized Schemes -/

section ThreeLevelSchemes

variable {ι : Type*} {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)] [Fintype ι]

/-- Single step of the three-level diagonal explicit-implicit scheme on `PiLp 2 H`. -/
def IsThreeLevelDiagExplicitImplicitStep (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev2 yPrev1 yNext : PiLp 2 H) : Prop :=
  (2 * τ)⁻¹ • (yNext - yPrev2) +
    diagBlockOp A (σ • yNext + (1 - 2 * σ) • yPrev1 + σ • yPrev2) +
    (A - diagBlockOp A) yPrev1 = 0

/-- Unfolding lemma for `IsThreeLevelDiagExplicitImplicitStep`. -/
theorem isThreeLevelDiagExplicitImplicitStep_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev2 yPrev1 yNext : PiLp 2 H) :
    IsThreeLevelDiagExplicitImplicitStep A τ σ yPrev2 yPrev1 yNext ↔
      (2 * τ)⁻¹ • (yNext - yPrev2) +
        diagBlockOp A (σ • yNext + (1 - 2 * σ) • yPrev1 + σ • yPrev2) +
        (A - diagBlockOp A) yPrev1 = 0 := Iff.rfl

/-- Trajectory predicate for the three-level diagonal explicit-implicit scheme. -/
def IsThreeLevelDiagExplicitImplicitScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop :=
  ∀ n : ℕ, IsThreeLevelDiagExplicitImplicitStep A τ σ (y n) (y (n + 1)) (y (n + 2))

/-- Unfolding lemma for `IsThreeLevelDiagExplicitImplicitScheme`. -/
theorem isThreeLevelDiagExplicitImplicitScheme_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsThreeLevelDiagExplicitImplicitScheme A τ σ y ↔
      ∀ n : ℕ, IsThreeLevelDiagExplicitImplicitStep A τ σ (y n) (y (n + 1)) (y (n + 2)) :=
  Iff.rfl

/-- Canonical three-level reformulation of `IsThreeLevelDiagExplicitImplicitStep` with
`B = 1` and `R = σ • diagBlockOp A`. -/
theorem isThreeLevelDiagExplicitImplicitStep_iff (A : PiLp 2 H →L[ℝ] PiLp 2 H)
    (τ σ : ℝ) (yPrev2 yPrev1 yNext : PiLp 2 H) :
    IsThreeLevelDiagExplicitImplicitStep A τ σ yPrev2 yPrev1 yNext ↔
      IsThreeLevelStep 1 (σ • diagBlockOp A) A τ yPrev2 yPrev1 yNext := by
  rw [isThreeLevelDiagExplicitImplicitStep_def, isThreeLevelStep_iff]
  have hlhs :
      (2 * τ)⁻¹ • (yNext - yPrev2) +
          diagBlockOp A (σ • yNext + (1 - 2 * σ) • yPrev1 + σ • yPrev2) +
          (A - diagBlockOp A) yPrev1 =
        (2 * τ)⁻¹ • (1 : PiLp 2 H →L[ℝ] PiLp 2 H) (yNext - yPrev2) +
          (σ • diagBlockOp A) (yNext - (2 : ℝ) • yPrev1 + yPrev2) + A yPrev1 := by
    simp only [one_apply_eq_self, smul_apply, sub_apply, map_add, map_sub, map_smul,
      smul_sub, smul_smul]
    module
  rw [hlhs]

/-- Stability of the three-level diagonal explicit-implicit scheme in the three-level energy
associated with `R = σ • diagBlockOp A` and `A`, under `0 < τ`, `IsPosDefOp A`, `0 < γ`,
`FormLe A (γ • diagBlockOp A)`, and `γ < 4 * σ`. -/
theorem theorem_4 {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ σ γ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hγ : 0 < γ)
    (hAgamma : FormLe A (γ • diagBlockOp A)) (hσ : γ < 4 * σ)
    {y : ℕ → PiLp 2 H} (hy : IsThreeLevelDiagExplicitImplicitScheme A τ σ y) (n : ℕ) :
    threeLevelEnergy (σ • diagBlockOp A) A (y n) (y (n + 1)) ≤
      threeLevelEnergy (σ • diagBlockOp A) A (y 0) (y 1) := by
  have hB : FormLe 0 (1 : PiLp 2 H →L[ℝ] PiLp 2 H) := fun x ↦ by simp
  have hDsym : (diagBlockOp A).IsSymmetric := inner_diagBlockOp_left hA.isSymmetric
  have hRsym : (σ • diagBlockOp A).IsSymmetric := hDsym.smul (by simp : starRingEnd ℝ σ = σ)
  have hRA : FormLt ((1 / 4 : ℝ) • A) (σ • diagBlockOp A) := by
    intro x hx
    simp only [smul_apply, inner_smul_left, RCLike.conj_to_real]
    have hAx : 0 < ⟪A x, x⟫_ℝ := hA.inner_pos hx
    have hAgx : ⟪A x, x⟫_ℝ ≤ γ * ⟪diagBlockOp A x, x⟫_ℝ := by
      simpa [smul_apply, inner_smul_left] using hAgamma x
    have hDx_pos : 0 < ⟪diagBlockOp A x, x⟫_ℝ := by nlinarith
    nlinarith [hγ, hσ, hAgx, hDx_pos]
  exact (threeLevelScheme_stability hτ hB hA hRsym hRA
    (isThreeLevelScheme_def.mpr fun k ↦ (isThreeLevelDiagExplicitImplicitStep_iff A τ σ
      (y k) (y (k + 1)) (y (k + 2))).mp (hy k))
    n).2

section AlternatingTriangularThreeLevel

variable [LinearOrder ι]

/-- Single step of the three-level regularized alternating-triangular scheme on `PiLp 2 H`. -/
def IsThreeLevelAltTriangStep (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev2 yPrev1 yNext : PiLp 2 H) : Prop :=
  τ⁻¹ • (1 + (σ * τ) • A) (yNext - yPrev1) +
    (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)
      (yNext - (2 : ℝ) • yPrev1 + yPrev2) +
    A yPrev1 = 0

/-- Unfolding lemma for `IsThreeLevelAltTriangStep`. -/
theorem isThreeLevelAltTriangStep_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (yPrev2 yPrev1 yNext : PiLp 2 H) : IsThreeLevelAltTriangStep A τ σ yPrev2 yPrev1 yNext ↔
      τ⁻¹ • (1 + (σ * τ) • A) (yNext - yPrev1) +
        (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)
          (yNext - (2 : ℝ) • yPrev1 + yPrev2) +
        A yPrev1 = 0 := Iff.rfl

/-- Trajectory predicate for the three-level regularized alternating-triangular scheme. -/
def IsThreeLevelAltTriangScheme (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : Prop :=
  ∀ n : ℕ, IsThreeLevelAltTriangStep A τ σ (y n) (y (n + 1)) (y (n + 2))

/-- Unfolding lemma for `IsThreeLevelAltTriangScheme`. -/
theorem isThreeLevelAltTriangScheme_def (A : PiLp 2 H →L[ℝ] PiLp 2 H) (τ σ : ℝ)
    (y : ℕ → PiLp 2 H) : IsThreeLevelAltTriangScheme A τ σ y ↔
      ∀ n : ℕ, IsThreeLevelAltTriangStep A τ σ (y n) (y (n + 1)) (y (n + 2)) := Iff.rfl

/-- Canonical three-level reformulation of `IsThreeLevelAltTriangStep` with
`B = 1 + (σ * τ) • A` and
`R = (2 * τ)⁻¹ • (1 + (σ * τ) • A) + (σ^2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)`. -/
theorem isThreeLevelAltTriangStep_iff {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    {τ : ℝ} (hτ : τ ≠ 0) (σ : ℝ) (yPrev2 yPrev1 yNext : PiLp 2 H) :
    IsThreeLevelAltTriangStep A τ σ yPrev2 yPrev1 yNext ↔
      IsThreeLevelStep (1 + (σ * τ) • A)
        ((2 * τ)⁻¹ • (1 + (σ * τ) • A) +
          (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A))
        A τ yPrev2 yPrev1 yNext := by
  rw [isThreeLevelAltTriangStep_def, isThreeLevelStep_iff]
  set B : PiLp 2 H →L[ℝ] PiLp 2 H := 1 + (σ * τ) • A
  have h2τ : (2 * τ)⁻¹ * 2 = τ⁻¹ := by field_simp
  have hsum :
      (2 * τ)⁻¹ • B (yNext - yPrev2) +
          (2 * τ)⁻¹ • B (yNext - (2 : ℝ) • yPrev1 + yPrev2) =
        τ⁻¹ • B (yNext - yPrev1) := by
    have hvec : (yNext - yPrev2) + (yNext - (2 : ℝ) • yPrev1 + yPrev2) =
        (2 : ℝ) • (yNext - yPrev1) := by module
    rw [← smul_add, ← map_add, hvec, map_smul, smul_smul, h2τ]
  simp only [add_apply, smul_apply]
  rw [← add_assoc, hsum]

private lemma threeLevelAltTriang_formLt {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ σ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 / 2 ≤ σ) :
    FormLt ((1 / 4 : ℝ) • A)
      ((2 * τ)⁻¹ • (1 + (σ * τ) • A) +
        (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)) := by
  intro x hx
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left,
    inner_smul_left, RCLike.conj_to_real]
  have hx_pos : 0 < ⟪x, x⟫_ℝ := by
    simpa [real_inner_self_eq_norm_sq] using sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have h1 : 0 < (2 * τ)⁻¹ * ⟪x, x⟫_ℝ := mul_pos (inv_pos.mpr (by positivity)) hx_pos
  have h2τ : (2 * τ)⁻¹ * (σ * τ) = σ / 2 := by field_simp
  have h3 : 0 ≤ (σ ^ 2 * τ) * ⟪(lowerHalfTriangOp A ∘L upperHalfTriangOp A) x, x⟫_ℝ := by
    rw [inner_lowerHalfTriangOp_comp_upperHalfTriangOp hA.isSymmetric]
    exact mul_nonneg (by positivity) real_inner_self_nonneg
  nlinarith [h1, h2τ, hσ, hA.inner_nonneg x, h3]

private lemma threeLevelAltTriang_isSymmetric {A : PiLp 2 H →L[ℝ] PiLp 2 H}
    (hA : A.IsSymmetric) (τ σ : ℝ) :
    ((2 * τ)⁻¹ • (1 + (σ * τ) • A) +
      (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)).IsSymmetric := by
  have hProdSym := lowerHalfTriangOp_comp_upperHalfTriangOp_isSymmetric hA
  intro x y
  change ⟪((2 * τ)⁻¹ • (1 + (σ * τ) • A) +
      (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)) x, y⟫_ℝ =
    ⟪x, ((2 * τ)⁻¹ • (1 + (σ * τ) • A) +
      (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)) y⟫_ℝ
  simp only [add_apply, smul_apply, one_apply_eq_self, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hA.apply_clm x y, hProdSym.apply_clm x y]

/-- Repaired stability theorem for the three-level regularized alternating-triangular scheme:
for `0 < τ`, `IsPosDefOp A`, and `1 / 2 ≤ σ`, the operator
`R = (2 * τ)⁻¹ • (1 + (σ * τ) • A) + (σ^2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)`
is symmetric, satisfies `FormLt ((1 / 4 : ℝ) • A) R`, induces a nonnegative three-level
energy functional `0 ≤ threeLevelEnergy R A u v`, and satisfies the three-level energy
monotonicity bound along every trajectory of `IsThreeLevelAltTriangScheme A τ σ y`. -/
theorem theorem_5_repaired {A : PiLp 2 H →L[ℝ] PiLp 2 H} {τ σ : ℝ}
    (hτ : 0 < τ) (hA : IsPosDefOp A) (hσ : 1 / 2 ≤ σ) :
    let R : PiLp 2 H →L[ℝ] PiLp 2 H :=
      (2 * τ)⁻¹ • (1 + (σ * τ) • A) +
        (σ ^ 2 * τ) • (lowerHalfTriangOp A ∘L upperHalfTriangOp A)
    FormLt ((1 / 4 : ℝ) • A) R ∧
      R.IsSymmetric ∧
      (∀ u v : PiLp 2 H, 0 ≤ threeLevelEnergy R A u v) ∧
      (∀ {y : ℕ → PiLp 2 H}, IsThreeLevelAltTriangScheme A τ σ y →
        ∀ n : ℕ, threeLevelEnergy R A (y n) (y (n + 1)) ≤
          threeLevelEnergy R A (y 0) (y 1)) := by
  intro R
  have hRA : FormLt ((1 / 4 : ℝ) • A) R := threeLevelAltTriang_formLt hτ hA hσ
  have hRsym : R.IsSymmetric := threeLevelAltTriang_isSymmetric hA.isSymmetric τ σ
  refine ⟨hRA, hRsym, fun u v ↦ threeLevelEnergy_nonneg hA.nonneg hRA.formLe u v, ?_⟩
  intro y hy n
  have hB : FormLe 0 (1 + (σ * τ) • A) := fun x ↦ by
    simp only [zero_apply, inner_zero_left, add_apply, one_apply_eq_self, smul_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hστ : 0 ≤ σ * τ := mul_nonneg (by linarith) hτ.le
    linarith [real_inner_self_nonneg (x := x), mul_nonneg hστ (hA.inner_nonneg x)]
  exact (threeLevelScheme_stability hτ hB hA hRsym hRA
    (isThreeLevelScheme_def.mpr fun k ↦
      (isThreeLevelAltTriangStep_iff hτ.ne' σ (y k) (y (k + 1)) (y (k + 2))).mp (hy k))
    n).2

private def erratumCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => -9 / 11
  | n + 2 => (41 * erratumCoeff (n + 1) - 25 * erratumCoeff n) / 36

private lemma erratumCoeff_recurrence (n : ℕ) :
    36 * erratumCoeff (n + 2) - 41 * erratumCoeff (n + 1) + 25 * erratumCoeff n = 0 := by
  rw [erratumCoeff]; ring

private lemma erratumCoeff_two : erratumCoeff 2 = -161 / 99 := by
  rw [erratumCoeff, erratumCoeff, erratumCoeff]; norm_num

private lemma lowerHalfTriangOp_one {J : Type*} {G : J → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [Fintype J] [LinearOrder J] :
    lowerHalfTriangOp (1 : PiLp 2 G →L[ℝ] PiLp 2 G) = (1 / 2 : ℝ) • 1 := by
  classical
  ext x i
  rw [lowerHalfTriangOp_def]
  simp only [add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
    strictLowerBlockOp_apply, diagBlockOp_apply, blockEntry_apply, PiLp.single_eq_same]
  rw [Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2.ne'], zero_add]

private lemma upperHalfTriangOp_one {J : Type*} {G : J → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)] [Fintype J] [LinearOrder J] :
    upperHalfTriangOp (1 : PiLp 2 G →L[ℝ] PiLp 2 G) = (1 / 2 : ℝ) • 1 := by
  classical
  ext x i
  rw [upperHalfTriangOp_def]
  simp only [add_apply, smul_apply, one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply,
    diagBlockOp_apply, blockEntry_apply, PiLp.single_eq_same, strictUpperBlockOp_apply]
  rw [Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2.ne], add_zero]

/-- Explicit two-component counterexample showing that the three-level regularized
alternating-triangular scheme with two-level initialization can strictly increase `‖y^n‖_A`:
for `p = 2`, `A = 1`, `τ = 20`, and `σ = 1 / 2`, we have `‖y^0‖_A = 1` and
`‖y^2‖_A = 161 / 99 > 1`. -/
theorem theorem5_erratum_counterexample :
    ∃ y : ℕ → PiLp 2 (fun _ : Fin 2 ↦ ℝ),
      let A : PiLp 2 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℝ) := 1
      IsPosDefOp A ∧ IsThreeLevelAltTriangScheme A 20 (1 / 2) y ∧
        IsTwoLevelStep (1 + ((1 / 2 : ℝ) * 20) • A) A 20 (y 0) (y 1) ∧
        A.deformedNorm (y 0) = 1 ∧ A.deformedNorm (y 2) = 161 / 99 ∧
        A.deformedNorm (y 0) < A.deformedNorm (y 2) := by
  let H2 : Fin 2 → Type := fun _ ↦ ℝ
  let e0 : PiLp 2 H2 := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
  let y : ℕ → PiLp 2 H2 := fun n ↦ erratumCoeff n • e0
  have he0_zero : e0 0 = 1 := by simp [e0]
  have he0_one : e0 1 = 0 := by simp [e0]
  have hy_norm : ∀ n : ℕ,
      (1 : PiLp 2 H2 →L[ℝ] PiLp 2 H2).deformedNorm (y n) = |erratumCoeff n| := fun n ↦ by
    rw [deformedNorm_one, norm_smul, Real.norm_eq_abs, show ‖e0‖ = 1 by simp [e0], mul_one]
  refine ⟨y, isPosDefOp_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [isThreeLevelAltTriangStep_def, lowerHalfTriangOp_one, upperHalfTriangOp_one]
    have hrec := erratumCoeff_recurrence n
    ext i
    fin_cases i <;> simp only [y, comp_apply, add_apply, one_apply_eq_self, smul_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    · rw [show (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) = 0 from rfl, he0_zero]
      trans (36 * erratumCoeff (n + 2) - 41 * erratumCoeff (n + 1) + 25 * erratumCoeff n) / 20
      · ring
      · rw [hrec, zero_div]
    · rw [show (⟨1, Nat.one_lt_succ_succ 0⟩ : Fin 2) = 1 from rfl, he0_one]; ring
  · rw [isTwoLevelStep_iff]
    ext i
    fin_cases i <;> simp only [y, erratumCoeff, add_apply, one_apply_eq_self, smul_apply,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    · rw [show (⟨0, Nat.zero_lt_succ 1⟩ : Fin 2) = 0 from rfl, he0_zero]; norm_num
    · rw [show (⟨1, Nat.one_lt_succ_succ 0⟩ : Fin 2) = 1 from rfl, he0_one]; norm_num
  · rw [hy_norm 0, erratumCoeff]; norm_num
  · rw [hy_norm 2, erratumCoeff_two]; norm_num
  · rw [hy_norm 0, hy_norm 2, erratumCoeff, erratumCoeff_two]; norm_num

end AlternatingTriangularThreeLevel

end ThreeLevelSchemes

end Papers.arxiv_2408_13553
