module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous bi-g-frames for operators in Hilbert spaces", arXiv:2404.09743,
   https://arxiv.org/abs/2404.09743. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2404_09743.Preliminaries

/-!
# Continuous K-bi-g-Frames in Hilbert Spaces

Formalization of Section 6 of *Continuous bi-g-frames for operators in Hilbert spaces*
(`arXiv:2404.09743`), covering:

- Identity specialization (`K = 1`) and Remark 6.2 (reductions to continuous `K`-`g`-frames and
  controlled / bi-controlled continuous `K`-`g`-frames);
- Example 6.3 on `EuclideanSpace ℂ (Fin 3)` with sharp upper bound `6` and refutation of the
  paper's stated upper bound `3`;
- Theorem 6.5 (symmetry of `(Φ, Ψ)_K`), Theorem 6.6 (linear combinations and operator products,
  including the sharp factor `1 / 2` correction in Theorem 6.6(1)), Corollary 6.7 (`Fin n` sums
  with the sharp `1 / n` factor and list products), and Theorem 6.8 (`1 ≤ ‖KOp‖`);
- Theorem 6.9 (`S_{Φ,Ψ} ≥ A KOp KOp^*`), Corollary 6.10 (tightness iff `S_{Φ,Ψ} = A KOp KOp^*`),
  and Theorem 6.11 (Douglas factorization `KOp = S_{Φ,Ψ}^{1/2} U`).

## Main declarations

- `Papers.arxiv_2404_09743.isContinuousKBiGFrame_one_iff`
- `Papers.arxiv_2404_09743.isContinuousKGFrame_of_isContinuousKBiGFrame_self`
- `Papers.arxiv_2404_09743.isControlledContinuousKGFrame_of_isContinuousKBiGFrame`
- `Papers.arxiv_2404_09743.isBiControlledContinuousKGFrame_of_isContinuousKBiGFrame`
- `Papers.arxiv_2404_09743.example6_3_quad_formula`,
  `Papers.arxiv_2404_09743.example6_3_isContinuousKBiGFrame`,
  `Papers.arxiv_2404_09743.example6_3_upperBoundThree_counterexample`
- `Papers.arxiv_2404_09743.IsContinuousKBiGFrame.symm`,
  `Papers.arxiv_2404_09743.isContinuousKBiGFrame_symm_iff`
- `Papers.arxiv_2404_09743.IsContinuousKBiGFrame.linearComb`,
  `Papers.arxiv_2404_09743.IsContinuousKBiGFrame.comp`
- `Papers.arxiv_2404_09743.IsContinuousKBiGFrame.finsetSum`,
  `Papers.arxiv_2404_09743.IsContinuousKBiGFrame.listProd`
- `Papers.arxiv_2404_09743.isContinuousKBiGFrame_of_isContinuousBiGFrame_of_one_le_opNorm`
- `Papers.arxiv_2404_09743.isContinuousKBiGFrame_iff_loewner_le_biGFrameOp`
- `Papers.arxiv_2404_09743.isTightContinuousKBiGFrame_iff_biGFrameOp_eq`
- `Papers.arxiv_2404_09743.isContinuousKBiGFrame_iff_exists_cfcSqrt_comp`

## Source correspondence

- `main.tex`, Section 6 (`main.tex:365-639`).

## Formalization Notes

- In Example 6.3 (`main.tex:405,423`), the quadratic form equals
  `4 * ‖⟪f, e₀⟫_ℂ‖ ^ 2 + 3 * ‖⟪f, e₁⟫_ℂ‖ ^ 2 + 6 * ‖⟪f, e₂⟫_ℂ‖ ^ 2`, so the sharp upper bound
  is `6` rather than `3` (see `example6_3_upperBoundThree_counterexample`).
- In Theorem 6.6(1) (`main.tex:481,489,498`) and Corollary 6.7(1) (`main.tex:540,553`), the
  norm-squared triangle estimates omit the Cauchy–Schwarz factors `2` and `n`; see
  `example6_6_1_counterexample`, `example6_7_1_counterexample`, and the repaired bounds in
  `IsContinuousKBiGFrame.linearComb` and `IsContinuousKBiGFrame.finsetSum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09743

open MeasureTheory Filter Topology
open scoped InnerProductSpace InnerProduct

/-! ### Identity Specialization and Remark 6.2 -/

section IdentityAndRemarks

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

/-- When `KOp = 1` (the identity operator on `H`), continuous `KOp`-bi-`g`-frames coincide with
ordinary continuous bi-`g`-frames (`main.tex:375`). -/
theorem isContinuousKBiGFrame_one_iff {μ : Measure Ω}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ} :
    IsContinuousKBiGFrame μ (1 : H →L[𝕜] H) Φ Ψ A B ↔ IsContinuousBiGFrame μ Φ Ψ A B := by
  rw [isContinuousKBiGFrame_iff, isContinuousBiGFrame_iff]
  simp only [ContinuousLinearMap.adjoint_one, one_apply_eq_self]

/-- When `KOp = 1`, tight continuous `KOp`-bi-`g`-frames satisfy
`∫ ω, ⟪Φ_ω f, Ψ_ω f⟫_𝕜 ∂μ = A * ‖f‖ ^ 2` (`main.tex:375,427-434`). -/
theorem isTightContinuousKBiGFrame_one_iff {μ : Measure Ω}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A : ℝ} :
    IsTightContinuousKBiGFrame μ (1 : H →L[𝕜] H) Φ Ψ A ↔
      0 < A ∧ ∀ f : H,
        Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ ∧
          ∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ = ((A * ‖f‖ ^ 2 : ℝ) : 𝕜) := by
  rw [isTightContinuousKBiGFrame_iff]
  simp only [ContinuousLinearMap.adjoint_one, one_apply_eq_self]

/-- Remark 6.2(1) (`main.tex:380`): if `(Φ, Φ)` is a continuous `KOp`-bi-`g`-frame for `H`, then
`Φ` is a continuous `KOp`-`g`-frame for `H`. -/
theorem isContinuousKGFrame_of_isContinuousKBiGFrame_self
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp Φ Φ A B) :
    0 < A ∧ A ≤ B ∧ ∀ f : H,
      Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ ∧
        A * ‖KOp.adjoint f‖ ^ 2 ≤ ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ∧
        ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ ≤ B * ‖f‖ ^ 2 := by
  rw [isContinuousKBiGFrame_iff] at h
  rcases h with ⟨hA, hAB, hf⟩
  refine ⟨hA, hAB, fun f ↦ ?_⟩
  obtain ⟨hint, _, hlo, hhi⟩ := hf f
  have hint_inner : Integrable (fun ω ↦ ⟪Φ ω f, Φ ω f⟫_𝕜) μ := integrable_inner_pair hint f
  have hpoint : (fun ω ↦ ‖Φ ω f‖ ^ 2) = fun ω ↦ RCLike.re ⟪Φ ω f, Φ ω f⟫_𝕜 := by
    ext ω
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hint_norm : Integrable (fun ω ↦ ‖Φ ω f‖ ^ 2) μ := by
    rw [hpoint]
    exact RCLike.reCLM.integrable_comp hint_inner
  have hint_eq : ∫ ω, ‖Φ ω f‖ ^ 2 ∂μ = RCLike.re (∫ ω, ⟪Φ ω f, Φ ω f⟫_𝕜 ∂μ) := by
    have hcomm := RCLike.reCLM.integral_comp_comm hint_inner
    simp only [RCLike.reCLM_apply] at hcomm
    rw [hpoint, hcomm]
  rw [hint_eq]
  exact ⟨hint_norm, hlo, hhi⟩

/-- Remark 6.2(2) (`main.tex:381`): if `(Φ, Φ ∘ C)` is a continuous `KOp`-bi-`g`-frame for
`C : H ≃L[𝕜] H`, then `Φ` is a `C`-controlled continuous `KOp`-`g`-frame for `H`. -/
theorem isControlledContinuousKGFrame_of_isContinuousKBiGFrame
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {C : H ≃L[𝕜] H}
    {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp Φ (fun ω ↦ (Φ ω).comp (C : H →L[𝕜] H)) A B) :
    IsControlledContinuousKGFrame μ KOp C Φ A B :=
  isControlledContinuousKGFrame_iff.mpr h

/-- Remark 6.2(3) (`main.tex:382`): if `(Φ ∘ C₁, Φ ∘ C₂)` is a continuous `KOp`-bi-`g`-frame for
`C₁, C₂ : H ≃L[𝕜] H`, then `Φ` is a `(C₁, C₂)`-controlled continuous `KOp`-`g`-frame for `H`. -/
theorem isBiControlledContinuousKGFrame_of_isContinuousKBiGFrame
    {μ : Measure Ω} {KOp : H →L[𝕜] H} {C₁ C₂ : H ≃L[𝕜] H}
    {Φ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp (fun ω ↦ (Φ ω).comp (C₁ : H →L[𝕜] H))
      (fun ω ↦ (Φ ω).comp (C₂ : H →L[𝕜] H)) A B) :
    IsBiControlledContinuousKGFrame μ KOp C₁ C₂ Φ A B :=
  isBiControlledContinuousKGFrame_iff.mpr h

end IdentityAndRemarks

/-! ### Example 6.3 and Counterexample to Upper Bound 3 -/

section Example6_3

/-- Standard basis vector `e_i` of `EuclideanSpace ℂ (Fin 3)` for Example 6.3. -/
def ex63Basis (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i 1

/-- Vector family `X : Fin 3 → EuclideanSpace ℂ (Fin 3)` of Example 6.3 (`main.tex:387`). -/
def ex63X : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => (Real.sqrt 2 : ℂ) • ex63Basis 0
  | 1 => (Real.sqrt 3 : ℂ) • ex63Basis 1
  | 2 => (Real.sqrt 3 : ℂ) • ex63Basis 2

/-- Vector family `Y : Fin 3 → EuclideanSpace ℂ (Fin 3)` of Example 6.3 (`main.tex:387`). -/
def ex63Y : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => (Real.sqrt 8 : ℂ) • ex63Basis 0
  | 1 => (Real.sqrt 3 : ℂ) • ex63Basis 1
  | 2 => ((2 * Real.sqrt 3 : ℝ) : ℂ) • ex63Basis 2

/-- Operator `K` of Example 6.3 (`main.tex:389-390`) fixing `e₀` and swapping `e₁` and `e₂`. -/
def ex63KOp : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.swap (1 : Fin 3) 2)).toContinuousLinearEquiv.toContinuousLinearMap

/-- Continuous `g`-frame family `Φ` of Example 6.3 (`main.tex:412`) on `Fin 3` with counting
measure. -/
def ex63Phi (ω : Fin 3) : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  innerSL ℂ (ex63X ω)

/-- Continuous `g`-frame family `Ψ` of Example 6.3 (`main.tex:413`) on `Fin 3` with counting
measure. -/
def ex63Psi (ω : Fin 3) : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ :=
  innerSL ℂ (ex63Y ω)

private lemma ex63KOp_adjoint_norm_sq (f : EuclideanSpace ℂ (Fin 3)) :
    ‖ex63KOp.adjoint f‖ ^ 2 = ‖f‖ ^ 2 := by
  let U : EuclideanSpace ℂ (Fin 3) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 3) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (1 : Fin 3) 2)
  have hadj : ex63KOp.adjoint = U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ((ContinuousLinearMap.eq_adjoint_iff
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap ex63KOp).mpr fun x y ↦ ?_).symm
    exact U.inner_map_eq_flip x y
  rw [hadj]
  change ‖U.symm f‖ ^ 2 = ‖f‖ ^ 2
  rw [U.symm.norm_map]

private lemma inner_ex63Phi_ex63Psi_zero (f : EuclideanSpace ℂ (Fin 3)) :
    ⟪ex63Phi 0 f, ex63Psi 0 f⟫_ℂ = ((4 * ‖⟪f, ex63Basis 0⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ex63Phi, ex63Psi, ex63X, ex63Y, innerSL_apply_apply, RCLike.inner_apply,
    inner_smul_left, map_mul, Complex.conj_ofReal]
  have hprod : (Real.sqrt 2 : ℂ) * (Real.sqrt 8 : ℂ) = (4 : ℂ) := by
    norm_cast
    calc Real.sqrt 2 * Real.sqrt 8 = Real.sqrt (2 * 8) := (Real.sqrt_mul (by norm_num) 8).symm
      _ = Real.sqrt (4 ^ 2) := by norm_num
      _ = 4 := Real.sqrt_sq (by norm_num)
  have hnorm : ⟪ex63Basis 0, f⟫_ℂ * starRingEnd ℂ ⟪ex63Basis 0, f⟫_ℂ =
      ((‖⟪f, ex63Basis 0⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← RCLike.inner_apply, inner_self_eq_norm_sq_to_K, norm_inner_symm]
    push_cast
    rfl
  calc ((Real.sqrt 8 : ℂ) * ⟪ex63Basis 0, f⟫_ℂ) *
        ((Real.sqrt 2 : ℂ) * starRingEnd ℂ ⟪ex63Basis 0, f⟫_ℂ)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 8 : ℂ)) *
          (⟪ex63Basis 0, f⟫_ℂ * starRingEnd ℂ ⟪ex63Basis 0, f⟫_ℂ) := by ring
    _ = (4 : ℂ) * ((‖⟪f, ex63Basis 0⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hprod, hnorm]
    _ = ((4 * ‖⟪f, ex63Basis 0⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring

private lemma inner_ex63Phi_ex63Psi_one (f : EuclideanSpace ℂ (Fin 3)) :
    ⟪ex63Phi 1 f, ex63Psi 1 f⟫_ℂ = ((3 * ‖⟪f, ex63Basis 1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ex63Phi, ex63Psi, ex63X, ex63Y, innerSL_apply_apply, RCLike.inner_apply,
    inner_smul_left, map_mul, Complex.conj_ofReal]
  have hprod : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = (3 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have hnorm : ⟪ex63Basis 1, f⟫_ℂ * starRingEnd ℂ ⟪ex63Basis 1, f⟫_ℂ =
      ((‖⟪f, ex63Basis 1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← RCLike.inner_apply, inner_self_eq_norm_sq_to_K, norm_inner_symm]
    push_cast
    rfl
  calc ((Real.sqrt 3 : ℂ) * ⟪ex63Basis 1, f⟫_ℂ) *
        ((Real.sqrt 3 : ℂ) * starRingEnd ℂ ⟪ex63Basis 1, f⟫_ℂ)
      = ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) *
          (⟪ex63Basis 1, f⟫_ℂ * starRingEnd ℂ ⟪ex63Basis 1, f⟫_ℂ) := by ring
    _ = (3 : ℂ) * ((‖⟪f, ex63Basis 1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hprod, hnorm]
    _ = ((3 * ‖⟪f, ex63Basis 1⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring

private lemma inner_ex63Phi_ex63Psi_two (f : EuclideanSpace ℂ (Fin 3)) :
    ⟪ex63Phi 2 f, ex63Psi 2 f⟫_ℂ = ((6 * ‖⟪f, ex63Basis 2⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ex63Phi, ex63Psi, ex63X, ex63Y, innerSL_apply_apply, RCLike.inner_apply,
    inner_smul_left, map_mul, Complex.conj_ofReal]
  have hprod : (Real.sqrt 3 : ℂ) * ((2 * Real.sqrt 3 : ℝ) : ℂ) = (6 : ℂ) := by
    norm_cast
    calc Real.sqrt 3 * (2 * Real.sqrt 3) = 2 * (Real.sqrt 3 * Real.sqrt 3) := by ring
      _ = 2 * 3 := by rw [Real.mul_self_sqrt (by norm_num)]
      _ = 6 := by norm_num
  have hnorm : ⟪ex63Basis 2, f⟫_ℂ * starRingEnd ℂ ⟪ex63Basis 2, f⟫_ℂ =
      ((‖⟪f, ex63Basis 2⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← RCLike.inner_apply, inner_self_eq_norm_sq_to_K, norm_inner_symm]
    push_cast
    rfl
  calc (((2 * Real.sqrt 3 : ℝ) : ℂ) * ⟪ex63Basis 2, f⟫_ℂ) *
        ((Real.sqrt 3 : ℂ) * starRingEnd ℂ ⟪ex63Basis 2, f⟫_ℂ)
      = ((Real.sqrt 3 : ℂ) * ((2 * Real.sqrt 3 : ℝ) : ℂ)) *
          (⟪ex63Basis 2, f⟫_ℂ * starRingEnd ℂ ⟪ex63Basis 2, f⟫_ℂ) := by ring
    _ = (6 : ℂ) * ((‖⟪f, ex63Basis 2⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [hprod, hnorm]
    _ = ((6 * ‖⟪f, ex63Basis 2⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring

/-- Exact quadratic form identity for Example 6.3 (`main.tex:398,419`):
`∫ ω, ⟪ex63Phi ω f, ex63Psi ω f⟫_ℂ ∂Measure.count = 4 |⟪f, e₀⟫|² + 3 |⟪f, e₁⟫|² + 6 |⟪f, e₂⟫|²`. -/
theorem example6_3_quad_formula (f : EuclideanSpace ℂ (Fin 3)) :
    ∫ ω, ⟪ex63Phi ω f, ex63Psi ω f⟫_ℂ ∂Measure.count =
      ((4 * ‖⟪f, ex63Basis 0⟫_ℂ‖ ^ 2 + 3 * ‖⟪f, ex63Basis 1⟫_ℂ‖ ^ 2 +
        6 * ‖⟪f, ex63Basis 2⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [integral_count, Fin.sum_univ_three, inner_ex63Phi_ex63Psi_zero,
    inner_ex63Phi_ex63Psi_one, inner_ex63Phi_ex63Psi_two]
  push_cast
  ring

private lemma ex63_norm_sq_eq (f : EuclideanSpace ℂ (Fin 3)) :
    ‖f‖ ^ 2 = ‖⟪f, ex63Basis 0⟫_ℂ‖ ^ 2 + ‖⟪f, ex63Basis 1⟫_ℂ‖ ^ 2 +
      ‖⟪f, ex63Basis 2⟫_ℂ‖ ^ 2 := by
  have hcoord : ∀ i : Fin 3, ‖⟪f, ex63Basis i⟫_ℂ‖ ^ 2 = ‖f.ofLp i‖ ^ 2 := by
    intro i
    simp only [ex63Basis, EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj]
  rw [hcoord 0, hcoord 1, hcoord 2, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- Example 6.3 (`main.tex:385-425`): `(ex63Phi, ex63Psi)` is a continuous `ex63KOp`-bi-`g`-frame
for `EuclideanSpace ℂ (Fin 3)` with sharp frame bounds `A = 2` and `B = 6`. -/
theorem example6_3_isContinuousKBiGFrame :
    IsContinuousKBiGFrame Measure.count ex63KOp ex63Phi ex63Psi 2 6 := by
  rw [isContinuousKBiGFrame_iff]
  refine ⟨by norm_num, by norm_num, fun f ↦ ?_⟩
  refine ⟨Integrable.of_finite, ?_, ?_, ?_⟩
  · rw [example6_3_quad_formula]
    simp only [RCLike.im_to_complex, Complex.ofReal_im]
  · rw [example6_3_quad_formula, ex63KOp_adjoint_norm_sq, ex63_norm_sq_eq]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    nlinarith [sq_nonneg ‖⟪f, ex63Basis 0⟫_ℂ‖, sq_nonneg ‖⟪f, ex63Basis 1⟫_ℂ‖,
      sq_nonneg ‖⟪f, ex63Basis 2⟫_ℂ‖]
  · rw [example6_3_quad_formula, ex63_norm_sq_eq]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    nlinarith [sq_nonneg ‖⟪f, ex63Basis 0⟫_ℂ‖, sq_nonneg ‖⟪f, ex63Basis 1⟫_ℂ‖,
      sq_nonneg ‖⟪f, ex63Basis 2⟫_ℂ‖]

/-- Counterexample refuting the upper bound `B = 3` claimed in Example 6.3 (`main.tex:405,423`),
witnessed by `f = ex63Basis 2` (`e₃` in 1-based indexing), where the frame integral is `6 > 3`. -/
theorem example6_3_upperBoundThree_counterexample :
    ¬ IsContinuousKBiGFrame Measure.count ex63KOp ex63Phi ex63Psi 2 3 := by
  rw [isContinuousKBiGFrame_iff]
  rintro ⟨_, _, hf⟩
  obtain ⟨_, _, _, hhi⟩ := hf (ex63Basis 2)
  rw [example6_3_quad_formula, ex63_norm_sq_eq] at hhi
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at hhi
  have h0 : ⟪ex63Basis 2, ex63Basis 0⟫_ℂ = 0 := by
    simp [ex63Basis, EuclideanSpace.inner_single_right]
  have h1 : ⟪ex63Basis 2, ex63Basis 1⟫_ℂ = 0 := by
    simp [ex63Basis, EuclideanSpace.inner_single_right]
  have h2 : ⟪ex63Basis 2, ex63Basis 2⟫_ℂ = 1 := by
    simp [ex63Basis]
  rw [h0, h1, h2] at hhi
  norm_num at hhi

end Example6_3

/-! ### Symmetry, Linear Combinations, Products, and Norm Bounds (Theorems 6.5–6.8) -/

section SymmetryLinearCombAndProducts

variable {𝕜 Ω H : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace 𝕜 (K ω)] [∀ ω, CompleteSpace (K ω)]

/-- **Theorem 6.5 (`main.tex:437-459`).** If `(Φ, Ψ)` is a continuous `KOp`-bi-`g`-frame with
bounds `A, B` and `ω ↦ Φ_ω^* Ψ_ω f` is Bochner-integrable for every `f ∈ H`, then `(Ψ, Φ)` is
also a continuous `KOp`-bi-`g`-frame with the same bounds `A, B`. -/
theorem IsContinuousKBiGFrame.symm {μ : Measure Ω} {KOp : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousKBiGFrame μ KOp Φ Ψ A B)
    (hint_symm : ∀ f : H, Integrable (fun ω ↦ (Φ ω).adjoint (Ψ ω f)) μ) :
    IsContinuousKBiGFrame μ KOp Ψ Φ A B := by
  rw [isContinuousKBiGFrame_iff] at h ⊢
  rcases h with ⟨hA, hAB, hf⟩
  refine ⟨hA, hAB, fun f ↦ ?_⟩
  obtain ⟨hint, him, hlo, hhi⟩ := hf f
  have hint_inner : Integrable (fun ω ↦ ⟪Φ ω f, Ψ ω f⟫_𝕜) μ := integrable_inner_pair hint f
  have hconj : ∫ ω, ⟪Ψ ω f, Φ ω f⟫_𝕜 ∂μ = starRingEnd 𝕜 (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) := by
    have hpt : (fun ω ↦ ⟪Ψ ω f, Φ ω f⟫_𝕜) =
        fun ω ↦ ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜) ⟪Φ ω f, Ψ ω f⟫_𝕜 := by
      ext ω
      calc ⟪Ψ ω f, Φ ω f⟫_𝕜 = starRingEnd 𝕜 ⟪Φ ω f, Ψ ω f⟫_𝕜 :=
            (inner_conj_symm (𝕜 := 𝕜) (Ψ ω f) (Φ ω f)).symm
        _ = ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜) ⟪Φ ω f, Ψ ω f⟫_𝕜 := rfl
    rw [hpt]
    exact ((RCLike.conjCLE : 𝕜 ≃L[ℝ] 𝕜) : 𝕜 →L[ℝ] 𝕜).integral_comp_comm hint_inner
  refine ⟨hint_symm f, ?_, ?_, ?_⟩
  · rw [hconj, RCLike.conj_im, him, neg_zero]
  · rw [hconj, RCLike.conj_re]
    exact hlo
  · rw [hconj, RCLike.conj_re]
    exact hhi

/-- Equivalence form of **Theorem 6.5 (`main.tex:437-459`)** under Bochner integrability of both
operator integrands. -/
theorem isContinuousKBiGFrame_symm_iff {μ : Measure Ω} {KOp : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (hint₁ : ∀ f : H, Integrable (fun ω ↦ (Ψ ω).adjoint (Φ ω f)) μ)
    (hint₂ : ∀ f : H, Integrable (fun ω ↦ (Φ ω).adjoint (Ψ ω f)) μ) :
    IsContinuousKBiGFrame μ KOp Φ Ψ A B ↔ IsContinuousKBiGFrame μ KOp Ψ Φ A B :=
  ⟨fun h ↦ h.symm hint₂, fun h ↦ h.symm hint₁⟩

/-- **Theorem 6.6(1) (`main.tex:464,479-500`), repaired with sharp factor `1 / 2`.**
If `(Φ, Ψ)` is a continuous `K₁`-bi-`g`-frame with bounds `A, B` and a continuous
`K₂`-bi-`g`-frame with bounds `C, D`, and `(α₁, α₂) ≠ (0, 0)`, then `(Φ, Ψ)` is a continuous
`(α₁ • K₁ + α₂ • K₂)`-bi-`g`-frame with lower bound
`min ((A * C) / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2))) (min B D)` and upper bound `min B D`. -/
theorem IsContinuousKBiGFrame.linearComb {μ : Measure Ω} {K₁ K₂ : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B C D : ℝ}
    (h₁ : IsContinuousKBiGFrame μ K₁ Φ Ψ A B)
    (h₂ : IsContinuousKBiGFrame μ K₂ Φ Ψ C D)
    {α₁ α₂ : 𝕜} (hα : (α₁, α₂) ≠ (0, 0)) :
    IsContinuousKBiGFrame μ (α₁ • K₁ + α₂ • K₂) Φ Ψ
      (min ((A * C) / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2))) (min B D)) (min B D) := by
  rw [isContinuousKBiGFrame_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hA, hAB, hf₁⟩
  rcases h₂ with ⟨hC, hCD, hf₂⟩
  have hα_sq : 0 < C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2 := by
    by_cases h1 : α₁ = 0
    · have h2 : α₂ ≠ 0 := fun h2 ↦ hα (Prod.ext h1 h2)
      have hpos2 : 0 < ‖α₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h2)
      have : 0 ≤ C * ‖α₁‖ ^ 2 := by positivity
      have : 0 < A * ‖α₂‖ ^ 2 := mul_pos hA hpos2
      linarith
    · have hpos1 : 0 < ‖α₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1)
      have : 0 < C * ‖α₁‖ ^ 2 := mul_pos hC hpos1
      have : 0 ≤ A * ‖α₂‖ ^ 2 := by positivity
      linarith
  set A₀ : ℝ := (A * C) / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2))
  have hA₀ : 0 < A₀ := div_pos (mul_pos hA hC) (by positivity)
  have hBD : 0 < min B D := lt_min (hA.trans_le hAB) (hC.trans_le hCD)
  refine ⟨lt_min hA₀ hBD, min_le_right _ _, fun f ↦ ?_⟩
  obtain ⟨hint, him, hlo₁, hhi₁⟩ := hf₁ f
  obtain ⟨_, _, hlo₂, hhi₂⟩ := hf₂ f
  set I : ℝ := RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ)
  have hI_nonneg : 0 ≤ I := (mul_nonneg hA.le (sq_nonneg _)).trans hlo₁
  have hnorm_sq : ‖(α₁ • K₁ + α₂ • K₂).adjoint f‖ ^ 2 ≤
      2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint f‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint f‖ ^ 2) := by
    rw [map_add, map_smulₛₗ, map_smulₛₗ, add_apply, smul_apply, smul_apply]
    have htri : ‖starRingEnd 𝕜 α₁ • K₁.adjoint f + starRingEnd 𝕜 α₂ • K₂.adjoint f‖ ≤
        ‖α₁‖ * ‖K₁.adjoint f‖ + ‖α₂‖ * ‖K₂.adjoint f‖ := by
      calc ‖starRingEnd 𝕜 α₁ • K₁.adjoint f + starRingEnd 𝕜 α₂ • K₂.adjoint f‖
          ≤ ‖starRingEnd 𝕜 α₁ • K₁.adjoint f‖ + ‖starRingEnd 𝕜 α₂ • K₂.adjoint f‖ :=
            norm_add_le _ _
        _ = ‖α₁‖ * ‖K₁.adjoint f‖ + ‖α₂‖ * ‖K₂.adjoint f‖ := by
            rw [norm_smul, norm_smul, RCLike.norm_conj, RCLike.norm_conj]
    have hsq1 : ‖starRingEnd 𝕜 α₁ • K₁.adjoint f + starRingEnd 𝕜 α₂ • K₂.adjoint f‖ ^ 2 ≤
        (‖α₁‖ * ‖K₁.adjoint f‖ + ‖α₂‖ * ‖K₂.adjoint f‖) ^ 2 := by gcongr
    have hsq2 : (‖α₁‖ * ‖K₁.adjoint f‖ + ‖α₂‖ * ‖K₂.adjoint f‖) ^ 2 ≤
        2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint f‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint f‖ ^ 2) := by
      nlinarith [sq_nonneg (‖α₁‖ * ‖K₁.adjoint f‖ - ‖α₂‖ * ‖K₂.adjoint f‖)]
    exact hsq1.trans hsq2
  have hbound : ‖(α₁ • K₁ + α₂ • K₂).adjoint f‖ ^ 2 ≤
      2 * (‖α₁‖ ^ 2 / A + ‖α₂‖ ^ 2 / C) * I := by
    have hk1 : ‖K₁.adjoint f‖ ^ 2 ≤ I / A := (le_div_iff₀' hA).mpr hlo₁
    have hk2 : ‖K₂.adjoint f‖ ^ 2 ≤ I / C := (le_div_iff₀' hC).mpr hlo₂
    calc ‖(α₁ • K₁ + α₂ • K₂).adjoint f‖ ^ 2
        ≤ 2 * (‖α₁‖ ^ 2 * ‖K₁.adjoint f‖ ^ 2 + ‖α₂‖ ^ 2 * ‖K₂.adjoint f‖ ^ 2) := hnorm_sq
      _ ≤ 2 * (‖α₁‖ ^ 2 * (I / A) + ‖α₂‖ ^ 2 * (I / C)) := by gcongr
      _ = 2 * (‖α₁‖ ^ 2 / A + ‖α₂‖ ^ 2 / C) * I := by ring
  have hA₀_bound : A₀ * ‖(α₁ • K₁ + α₂ • K₂).adjoint f‖ ^ 2 ≤ I := by
    have hden : 0 < 2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hbound (mul_pos hA hC).le
    have hring : A * C * (2 * (‖α₁‖ ^ 2 / A + ‖α₂‖ ^ 2 / C) * I) =
        I * (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) := by
      field_simp [hA.ne', hC.ne']
    linarith
  have hB_bound : I ≤ min B D * ‖f‖ ^ 2 := by
    rcases le_total B D with hle | hle
    · rw [min_eq_left hle]
      exact hhi₁
    · rw [min_eq_right hle]
      exact hhi₂
  refine ⟨hint, him, ?_, hB_bound⟩
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hA₀_bound

/-- Exact repaired bound `(A * C) / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2))` in Theorem 6.6(1)
whenever this lower bound does not exceed `min B D`. -/
theorem IsContinuousKBiGFrame.linearComb_exact {μ : Measure Ω} {K₁ K₂ : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B C D : ℝ}
    (h₁ : IsContinuousKBiGFrame μ K₁ Φ Ψ A B)
    (h₂ : IsContinuousKBiGFrame μ K₂ Φ Ψ C D)
    {α₁ α₂ : 𝕜} (hα : (α₁, α₂) ≠ (0, 0))
    (hle : (A * C) / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)) ≤ min B D) :
    IsContinuousKBiGFrame μ (α₁ • K₁ + α₂ • K₂) Φ Ψ
      ((A * C) / (2 * (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2))) (min B D) := by
  have h := h₁.linearComb h₂ hα
  rwa [min_eq_left hle] at h

/-- Counterexample showing that the unscaled lower bound `(A * C) / (C * ‖α₁‖ ^ 2 + A * ‖α₂‖ ^ 2)`
stated in Theorem 6.6(1) (`main.tex:489,498`) fails without the factor `1 / 2`, witnessed on
`H = ℂ` with `K₁ = K₂ = 1`, `α₁ = α₂ = 1`, `A = B = C = D = 1`. -/
theorem example6_6_1_counterexample :
    ¬ IsContinuousKBiGFrame (Measure.dirac ())
      ((1 : ℂ) • (1 : ℂ →L[ℂ] ℂ) + (1 : ℂ) • (1 : ℂ →L[ℂ] ℂ))
      (fun _ : Unit ↦ (1 : ℂ →L[ℂ] ℂ)) (fun _ : Unit ↦ (1 : ℂ →L[ℂ] ℂ))
      ((1 * 1) / (1 * ‖(1 : ℂ)‖ ^ 2 + 1 * ‖(1 : ℂ)‖ ^ 2)) (min 1 1) := by
  rw [isContinuousKBiGFrame_iff]
  rintro ⟨_, _, hf⟩
  obtain ⟨_, _, hlo, _⟩ := hf (1 : ℂ)
  simp only [integral_dirac, one_apply_eq_self, map_add, ContinuousLinearMap.adjoint_one,
    one_smul, add_apply, norm_one, one_pow, mul_one, RCLike.inner_apply] at hlo
  norm_num at hlo

/-- **Theorem 6.6(2) (`main.tex:465,502-521`).** If `(Φ, Ψ)` is a continuous `K₁`-bi-`g`-frame
with bounds `A, B` and `K₂ : H →L[𝕜] H` is nonzero, then `(Φ, Ψ)` is a continuous
`(K₁ ∘L K₂)`-bi-`g`-frame with lower bound `min (A / ‖K₂.adjoint‖ ^ 2) B` and upper bound `B`. -/
theorem IsContinuousKBiGFrame.comp {μ : Measure Ω} {K₁ : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h₁ : IsContinuousKBiGFrame μ K₁ Φ Ψ A B)
    {K₂ : H →L[𝕜] H} (hK₂ : K₂ ≠ 0) :
    IsContinuousKBiGFrame μ (K₁ ∘L K₂) Φ Ψ (min (A / ‖K₂.adjoint‖ ^ 2) B) B := by
  rw [isContinuousKBiGFrame_iff] at h₁ ⊢
  rcases h₁ with ⟨hA, hAB, hf⟩
  have hadj_ne : K₂.adjoint ≠ 0 := by
    intro h0
    apply hK₂
    rw [← ContinuousLinearMap.adjoint_adjoint K₂, h0, map_zero]
  have hnorm_pos : 0 < ‖K₂.adjoint‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hadj_ne)
  refine ⟨lt_min (div_pos hA hnorm_pos) (hA.trans_le hAB), min_le_right _ _, fun f ↦ ?_⟩
  obtain ⟨hint, him, hlo, hhi⟩ := hf f
  refine ⟨hint, him, ?_, hhi⟩
  have hcomp_norm : ‖(K₁ ∘L K₂).adjoint f‖ ^ 2 ≤ ‖K₂.adjoint‖ ^ 2 * ‖K₁.adjoint f‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
    have hlin : ‖K₂.adjoint (K₁.adjoint f)‖ ≤ ‖K₂.adjoint‖ * ‖K₁.adjoint f‖ :=
      K₂.adjoint.le_opNorm _
    calc ‖K₂.adjoint (K₁.adjoint f)‖ ^ 2 ≤ (‖K₂.adjoint‖ * ‖K₁.adjoint f‖) ^ 2 := by gcongr
      _ = ‖K₂.adjoint‖ ^ 2 * ‖K₁.adjoint f‖ ^ 2 := by ring
  have hexact : (A / ‖K₂.adjoint‖ ^ 2) * ‖(K₁ ∘L K₂).adjoint f‖ ^ 2 ≤
      RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) := by
    calc (A / ‖K₂.adjoint‖ ^ 2) * ‖(K₁ ∘L K₂).adjoint f‖ ^ 2
        ≤ (A / ‖K₂.adjoint‖ ^ 2) * (‖K₂.adjoint‖ ^ 2 * ‖K₁.adjoint f‖ ^ 2) := by gcongr
      _ = A * ‖K₁.adjoint f‖ ^ 2 := by field_simp [hnorm_pos.ne']
      _ ≤ RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ) := hlo
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hexact

/-- Exact bound `A / ‖K₂.adjoint‖ ^ 2` in Theorem 6.6(2) when `1 ≤ ‖K₂‖`. -/
theorem IsContinuousKBiGFrame.comp_of_one_le_opNorm {μ : Measure Ω} {K₁ : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h₁ : IsContinuousKBiGFrame μ K₁ Φ Ψ A B)
    {K₂ : H →L[𝕜] H} (hK₂ : 1 ≤ ‖K₂‖) :
    IsContinuousKBiGFrame μ (K₁ ∘L K₂) Φ Ψ (A / ‖K₂.adjoint‖ ^ 2) B := by
  have hne : K₂ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hK₂
    linarith
  have h := h₁.comp hne
  have hadj_norm : ‖K₂.adjoint‖ = ‖K₂‖ := LinearIsometryEquiv.norm_map _ K₂
  have hle : A / ‖K₂.adjoint‖ ^ 2 ≤ B := by
    rw [hadj_norm]
    have hsq : 1 ≤ ‖K₂‖ ^ 2 := by nlinarith
    have hA : 0 < A := (isContinuousKBiGFrame_iff.mp h₁).1
    have hAB : A ≤ B := (isContinuousKBiGFrame_iff.mp h₁).2.1
    exact (div_le_self hA.le hsq).trans hAB
  rwa [min_eq_left hle] at h

/-- **Corollary 6.7(1) (`main.tex:527,532-555`), repaired with sharp factor `1 / n`.**
For `n ≥ 1`, continuous `KOp j`-bi-`g`-frames with bounds `A j, B j`, and scalars `α j ≠ 0`,
`(Φ, Ψ)` is a continuous `(∑ j, α j • KOp j)`-bi-`g`-frame with lower bound
`min (((n : ℝ) * ∑ j, ‖α j‖ ^ 2 / A j)⁻¹) B_min` and upper bound `B_min`. -/
theorem IsContinuousKBiGFrame.finsetSum {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Ω} {KOp : Fin n → (H →L[𝕜] H)}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : Fin n → ℝ}
    (h : ∀ j : Fin n, IsContinuousKBiGFrame μ (KOp j) Φ Ψ (A j) (B j))
    {α : Fin n → 𝕜} (hα : ∀ j : Fin n, α j ≠ 0) :
    let B_min : ℝ := Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) B
    IsContinuousKBiGFrame μ (∑ j : Fin n, α j • KOp j) Φ Ψ
      (min (((n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 / A j)⁻¹) B_min) B_min := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  intro B_min
  rw [isContinuousKBiGFrame_iff]
  have hA_pos : ∀ j : Fin n, 0 < A j := fun j ↦ (isContinuousKBiGFrame_iff.mp (h j)).1
  have hAB : ∀ j : Fin n, A j ≤ B j := fun j ↦ (isContinuousKBiGFrame_iff.mp (h j)).2.1
  have hB_pos : 0 < B_min := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact (hA_pos j).trans_le (hAB j)
  have hsum_pos : 0 < ∑ j : Fin n, ‖α j‖ ^ 2 / A j := by
    refine Finset.sum_pos (fun j _ ↦ ?_) hne
    exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hα j))) (hA_pos j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set A₀ : ℝ := ((n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 / A j)⁻¹
  have hA₀ : 0 < A₀ := inv_pos.mpr (mul_pos hn_pos hsum_pos)
  refine ⟨lt_min hA₀ hB_pos, min_le_right _ _, fun f ↦ ?_⟩
  obtain ⟨j₀, _⟩ := hne
  obtain ⟨hint, him, _, _⟩ := (isContinuousKBiGFrame_iff.mp (h j₀)).2.2 f
  set I : ℝ := RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_𝕜 ∂μ)
  have hnorm_sq : ‖(∑ j : Fin n, α j • KOp j).adjoint f‖ ^ 2 ≤
      (n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 * ‖(KOp j).adjoint f‖ ^ 2 := by
    rw [map_sum, sum_apply]
    have htri : ‖∑ j : Fin n, (α j • KOp j).adjoint f‖ ≤
        ∑ j : Fin n, ‖α j‖ * ‖(KOp j).adjoint f‖ := by
      calc ‖∑ j : Fin n, (α j • KOp j).adjoint f‖
          ≤ ∑ j : Fin n, ‖(α j • KOp j).adjoint f‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, ‖α j‖ * ‖(KOp j).adjoint f‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smulₛₗ, smul_apply, norm_smul, RCLike.norm_conj]
    have hsq1 : ‖∑ j : Fin n, (α j • KOp j).adjoint f‖ ^ 2 ≤
        (∑ j : Fin n, ‖α j‖ * ‖(KOp j).adjoint f‖) ^ 2 := by gcongr
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ : Fin n ↦ (1 : ℝ)) (fun j : Fin n ↦ ‖α j‖ * ‖(KOp j).adjoint f‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq3 : ∑ j : Fin n, (‖α j‖ * ‖(KOp j).adjoint f‖) ^ 2 =
        ∑ j : Fin n, ‖α j‖ ^ 2 * ‖(KOp j).adjoint f‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact hsq1.trans (hcs.trans_eq (by rw [hsq3]))
  have hbound : ‖(∑ j : Fin n, α j • KOp j).adjoint f‖ ^ 2 ≤
      ((n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 / A j) * I := by
    have hk : ∀ j : Fin n, ‖(KOp j).adjoint f‖ ^ 2 ≤ I / A j := by
      intro j
      exact (le_div_iff₀' (hA_pos j)).mpr ((isContinuousKBiGFrame_iff.mp (h j)).2.2 f).2.2.1
    calc ‖(∑ j : Fin n, α j • KOp j).adjoint f‖ ^ 2
        ≤ (n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 * ‖(KOp j).adjoint f‖ ^ 2 := hnorm_sq
      _ ≤ (n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 * (I / A j) := by gcongr; exact hk _
      _ = ((n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 / A j) * I := by
          have hterm : (n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 * (I / A j) =
              ((n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 / A j) * I := by
            rw [mul_assoc, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          exact hterm
  have hA₀_bound : A₀ * ‖(∑ j : Fin n, α j • KOp j).adjoint f‖ ^ 2 ≤ I := by
    rw [inv_mul_le_iff₀ (mul_pos hn_pos hsum_pos)]
    exact hbound
  have hB_bound : I ≤ B_min * ‖f‖ ^ 2 := by
    have hne' : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hne' B
    dsimp only [B_min]
    rw [hj]
    exact ((isContinuousKBiGFrame_iff.mp (h j)).2.2 f).2.2.2
  refine ⟨hint, him, ?_, hB_bound⟩
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hA₀_bound

/-- Exact repaired bound `((n : ℝ) * ∑ j, ‖α j‖ ^ 2 / A j)⁻¹` in Corollary 6.7(1) when this
lower bound does not exceed `B_min`. -/
theorem IsContinuousKBiGFrame.finsetSum_exact {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Ω} {KOp : Fin n → (H →L[𝕜] H)}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : Fin n → ℝ}
    (h : ∀ j : Fin n, IsContinuousKBiGFrame μ (KOp j) Φ Ψ (A j) (B j))
    {α : Fin n → 𝕜} (hα : ∀ j : Fin n, α j ≠ 0)
    (hle : ((n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 / A j)⁻¹ ≤
      Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) B) :
    let B_min : ℝ := Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) B
    IsContinuousKBiGFrame μ (∑ j : Fin n, α j • KOp j) Φ Ψ
      (((n : ℝ) * ∑ j : Fin n, ‖α j‖ ^ 2 / A j)⁻¹) B_min := by
  have hsum := IsContinuousKBiGFrame.finsetSum hn h hα
  dsimp only at hsum
  rwa [min_eq_left hle] at hsum

/-- Counterexample showing that `(∑ j, ‖α j‖ ^ 2 / A j)⁻¹` stated in Corollary 6.7(1)
(`main.tex:553`) fails for `n = 2` without the `1 / n` factor. -/
theorem example6_7_1_counterexample :
    ¬ IsContinuousKBiGFrame (Measure.dirac ())
      (∑ _j : Fin 2, (1 : ℂ) • (1 : ℂ →L[ℂ] ℂ))
      (fun _ : Unit ↦ (1 : ℂ →L[ℂ] ℂ)) (fun _ : Unit ↦ (1 : ℂ →L[ℂ] ℂ))
      ((∑ _j : Fin 2, ‖(1 : ℂ)‖ ^ 2 / (1 : ℝ))⁻¹) 1 := by
  rw [isContinuousKBiGFrame_iff]
  rintro ⟨_, _, hf⟩
  obtain ⟨_, _, hlo, _⟩ := hf (1 : ℂ)
  simp only [Fin.sum_univ_two, integral_dirac, one_apply_eq_self, map_add,
    ContinuousLinearMap.adjoint_one, one_smul, add_apply, norm_one, one_pow, div_one,
    RCLike.inner_apply] at hlo
  norm_num at hlo

/-- **Corollary 6.7(2) (`main.tex:528,557-575`).** If `(Φ, Ψ)` is a continuous `K₁`-bi-`g`-frame
with bounds `A₁, B₁` and `Ks : List (H →L[𝕜] H)` has `Ks.prod ≠ 0`, then `(Φ, Ψ)` is a continuous
`(K₁ :: Ks).prod`-bi-`g`-frame with lower bound `min (A₁ / ‖(Ks.prod).adjoint‖ ^ 2) B₁` and
upper bound `B₁`. -/
theorem IsContinuousKBiGFrame.listProd {μ : Measure Ω} {K₁ : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A₁ B₁ : ℝ}
    (h₁ : IsContinuousKBiGFrame μ K₁ Φ Ψ A₁ B₁)
    {Ks : List (H →L[𝕜] H)} (hKs : Ks.prod ≠ 0) :
    IsContinuousKBiGFrame μ (K₁ :: Ks).prod Φ Ψ
      (min (A₁ / ‖(Ks.prod).adjoint‖ ^ 2) B₁) B₁ := by
  rw [List.prod_cons]
  exact h₁.comp hKs

/-- Exact bound `A₁ / ‖(Ks.prod).adjoint‖ ^ 2` in Corollary 6.7(2) when `1 ≤ ‖Ks.prod‖`. -/
theorem IsContinuousKBiGFrame.listProd_of_one_le_opNorm {μ : Measure Ω} {K₁ : H →L[𝕜] H}
    {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A₁ B₁ : ℝ}
    (h₁ : IsContinuousKBiGFrame μ K₁ Φ Ψ A₁ B₁)
    {Ks : List (H →L[𝕜] H)} (hKs : 1 ≤ ‖Ks.prod‖) :
    IsContinuousKBiGFrame μ (K₁ :: Ks).prod Φ Ψ (A₁ / ‖(Ks.prod).adjoint‖ ^ 2) B₁ := by
  rw [List.prod_cons]
  exact h₁.comp_of_one_le_opNorm hKs

/-- **Theorem 6.8 (`main.tex:577-594`).** If `(Φ, Ψ)` is an ordinary continuous bi-`g`-frame with
bounds `A, B` and `KOp : H →L[𝕜] H` satisfies `1 ≤ ‖KOp‖`, then `(Φ, Ψ)` is a continuous
`KOp`-bi-`g`-frame with bounds `A / ‖KOp‖ ^ 2` and `B`. -/
theorem isContinuousKBiGFrame_of_isContinuousBiGFrame_of_one_le_opNorm
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[𝕜] K ω} {A B : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A B) {KOp : H →L[𝕜] H} (hK : 1 ≤ ‖KOp‖) :
    IsContinuousKBiGFrame μ KOp Φ Ψ (A / ‖KOp‖ ^ 2) B := by
  rw [← isContinuousKBiGFrame_one_iff] at h
  have hcomp := h.comp_of_one_le_opNorm hK
  have hadj : ‖KOp.adjoint‖ = ‖KOp‖ := LinearIsometryEquiv.norm_map _ KOp
  have h1 : (1 : H →L[𝕜] H) ∘L KOp = KOp := by
    ext x
    simp
  rwa [h1, hadj] at hcomp

end SymmetryLinearCombAndProducts

/-! ### Operator-Order and Douglas Factorization Characterizations (Theorems 6.9–6.11) -/

section OperatorOrderAndDouglas

open scoped ComplexOrder

variable {Ω H : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Ω → Type*} [∀ ω, NormedAddCommGroup (K ω)]
  [∀ ω, InnerProductSpace ℂ (K ω)] [∀ ω, CompleteSpace (K ω)]

private lemma inner_comp_adjoint_self (KOp : H →L[ℂ] H) (f : H) :
    ⟪(KOp ∘L KOp.adjoint) f, f⟫_ℂ = ((‖KOp.adjoint f‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.comp_apply,
    (ContinuousLinearMap.adjoint_inner_right KOp (KOp.adjoint f) f).symm,
    inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

private lemma smul_comp_adjoint_le_biGFrameOp_iff
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A₀ B₀ : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A₀ B₀) (KOp : H →L[ℂ] H) (A : ℝ) :
    (A : ℂ) • (KOp ∘L KOp.adjoint) ≤ biGFrameOp h ↔
      ∀ f : H, A * ‖KOp.adjoint f‖ ^ 2 ≤ RCLike.re (∫ ω, ⟪Φ ω f, Ψ ω f⟫_ℂ ∂μ) := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  refine forall_congr' fun f ↦ ?_
  have hS_eq : ⟪biGFrameOp h f, f⟫_ℂ = ∫ ω, ⟪Φ ω f, Ψ ω f⟫_ℂ ∂μ := inner_biGFrameOp_self h f
  have hS_im : RCLike.im ⟪biGFrameOp h f, f⟫_ℂ = 0 := by
    rw [hS_eq]
    exact (isContinuousBiGFrame_iff.mp h).2.2 f |>.2.1
  have hS_real : (RCLike.re ⟪biGFrameOp h f, f⟫_ℂ : ℂ) = ⟪biGFrameOp h f, f⟫_ℂ := by
    apply Complex.ext
    · rfl
    · simpa only [RCLike.im_to_complex, Complex.ofReal_im] using hS_im.symm
  have hdiff : ⟪(biGFrameOp h - (A : ℂ) • (KOp ∘L KOp.adjoint)) f, f⟫_ℂ =
      ((RCLike.re ⟪biGFrameOp h f, f⟫_ℂ - A * ‖KOp.adjoint f‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, inner_sub_left, smul_apply, inner_smul_left, inner_comp_adjoint_self,
      Complex.conj_ofReal, ← hS_real]
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    push_cast
    ring
  rw [hdiff]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, hS_eq]
  exact ⟨fun h1 ↦ sub_nonneg.mp h1.2, fun h2 ↦ ⟨by simp, sub_nonneg.mpr h2⟩⟩

private lemma biGFrameOp_nonneg {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A₀ B₀ : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A₀ B₀) :
    (0 : H →L[ℂ] H) ≤ biGFrameOp h := by
  have h0 := (smul_comp_adjoint_le_biGFrameOp_iff h (0 : H →L[ℂ] H) 1).mpr fun f ↦ by
    simp only [map_zero, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    rcases isContinuousBiGFrame_iff.mp h with ⟨hA, _, hf⟩
    exact (mul_nonneg hA.le (sq_nonneg _)).trans (hf f).2.2.1
  simpa using h0

/-- **Theorem 6.9 (`\label{Th3.7}`, `main.tex:595-612`).** Let `(Φ, Ψ)` be a continuous
bi-`g`-frame on a complex Hilbert space `H` with frame operator `S_{Φ,Ψ} = biGFrameOp h`.
Then `(Φ, Ψ)` is a continuous `KOp`-bi-`g`-frame (for some bounds `0 < A ≤ B`) if and only if
there exists `A > 0` such that `A • (KOp ∘L KOp.adjoint) ≤ S_{Φ,Ψ}`. -/
theorem isContinuousKBiGFrame_iff_loewner_le_biGFrameOp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A₀ B₀ : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A₀ B₀) (KOp : H →L[ℂ] H) :
    (∃ A B : ℝ, IsContinuousKBiGFrame μ KOp Φ Ψ A B) ↔
      ∃ A : ℝ, 0 < A ∧ (A : ℂ) • (KOp ∘L KOp.adjoint) ≤ biGFrameOp h := by
  constructor
  · rintro ⟨A, B, hK⟩
    rw [isContinuousKBiGFrame_iff] at hK
    rcases hK with ⟨hA, _, hf⟩
    refine ⟨A, hA, (smul_comp_adjoint_le_biGFrameOp_iff h KOp A).mpr fun f ↦ (hf f).2.2.1⟩
  · rintro ⟨A, hA, hle⟩
    have hlo := (smul_comp_adjoint_le_biGFrameOp_iff h KOp A).mp hle
    rcases isContinuousBiGFrame_iff.mp h with ⟨_, _, hf⟩
    refine ⟨A, max A B₀, isContinuousKBiGFrame_iff.mpr ⟨hA, le_max_left A B₀, fun f ↦ ?_⟩⟩
    obtain ⟨hint, him, _, hhi⟩ := hf f
    refine ⟨hint, him, hlo f, ?_⟩
    exact hhi.trans (mul_le_mul_of_nonneg_right (le_max_right A B₀) (sq_nonneg _))

/-- **Corollary 6.10 (`main.tex:613-619`).** Let `(Φ, Ψ)` be a continuous bi-`g`-frame on a
complex Hilbert space `H` with frame operator `S_{Φ,Ψ} = biGFrameOp h`. Then `(Φ, Ψ)` is a
tight continuous `KOp`-bi-`g`-frame (for some bound `A > 0`) if and only if there exists
`A > 0` such that `S_{Φ,Ψ} = A • (KOp ∘L KOp.adjoint)`. -/
theorem isTightContinuousKBiGFrame_iff_biGFrameOp_eq
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A₀ B₀ : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A₀ B₀) (KOp : H →L[ℂ] H) :
    (∃ A : ℝ, IsTightContinuousKBiGFrame μ KOp Φ Ψ A) ↔
      ∃ A : ℝ, 0 < A ∧ biGFrameOp h = (A : ℂ) • (KOp ∘L KOp.adjoint) := by
  constructor
  · rintro ⟨A, hT⟩
    rw [isTightContinuousKBiGFrame_iff] at hT
    rcases hT with ⟨hA, hf⟩
    refine ⟨A, hA, ?_⟩
    set T : H →L[ℂ] H := biGFrameOp h - (A : ℂ) • (KOp ∘L KOp.adjoint)
    have hquad : ∀ z : H, ⟪T z, z⟫_ℂ = 0 := by
      intro z
      rw [sub_apply, inner_sub_left, inner_biGFrameOp_self,
        smul_apply, inner_smul_left, inner_comp_adjoint_self,
        Complex.conj_ofReal, (hf z).2]
      norm_cast
      simp
    ext u
    have hself : ⟪T u, T u⟫_ℂ = 0 := by
      have hpol := inner_map_polarization (T : H →ₗ[ℂ] H) (T u) u
      simp only [ContinuousLinearMap.coe_coe] at hpol
      have h1 : ⟪T (T u + u), T u + u⟫_ℂ = 0 := hquad _
      have h2 : ⟪T (T u - u), T u - u⟫_ℂ = 0 := hquad _
      have h3 : ⟪T (T u + Complex.I • u), T u + Complex.I • u⟫_ℂ = 0 := hquad _
      have h4 : ⟪T (T u - Complex.I • u), T u - Complex.I • u⟫_ℂ = 0 := hquad _
      rw [h1, h2, h3, h4] at hpol
      simp only [sub_zero, add_zero, mul_zero, zero_div] at hpol
      exact hpol
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  · rintro ⟨A, hA, heq⟩
    refine ⟨A, ?_⟩
    rw [isTightContinuousKBiGFrame_iff]
    refine ⟨hA, fun f ↦ ⟨(isContinuousBiGFrame_iff.mp h).2.2 f |>.1, ?_⟩⟩
    rw [← inner_biGFrameOp_self h f, heq, smul_apply, inner_smul_left,
      inner_comp_adjoint_self, Complex.conj_ofReal]
    norm_cast

/-- **Theorem 6.11 (`main.tex:620-639`).** Let `(Φ, Ψ)` be a continuous bi-`g`-frame on a
complex Hilbert space `H` with frame operator `S_{Φ,Ψ} = biGFrameOp h`. Then `(Φ, Ψ)` is a
continuous `KOp`-bi-`g`-frame if and only if `KOp = CFC.sqrt S_{Φ,Ψ} ∘L U` for some
bounded linear operator `U : H →L[ℂ] H`. -/
theorem isContinuousKBiGFrame_iff_exists_cfcSqrt_comp
    {μ : Measure Ω} {Φ Ψ : ∀ ω : Ω, H →L[ℂ] K ω} {A₀ B₀ : ℝ}
    (h : IsContinuousBiGFrame μ Φ Ψ A₀ B₀) (KOp : H →L[ℂ] H) :
    (∃ A B : ℝ, IsContinuousKBiGFrame μ KOp Φ Ψ A B) ↔
      ∃ U : H →L[ℂ] H, CFC.sqrt (biGFrameOp h) ∘L U = KOp := by
  rw [isContinuousKBiGFrame_iff_loewner_le_biGFrameOp h KOp]
  set S : H →L[ℂ] H := biGFrameOp h
  have hS_nonneg : 0 ≤ S := biGFrameOp_nonneg h
  have hsqrt_sq : CFC.sqrt S ∘L (CFC.sqrt S).adjoint = S := by
    rw [ContinuousLinearMap.adjoint_cfcSqrt, ContinuousLinearMap.cfcSqrt_comp_cfcSqrt hS_nonneg]
  have hdoug := (douglas_factorization_tfae KOp (CFC.sqrt S)).out 2 3
  rw [hsqrt_sq] at hdoug
  rw [← hdoug]
  constructor
  · rintro ⟨A, hA, hle⟩
    refine ⟨Real.sqrt (A⁻¹), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (inv_nonneg.mpr hA.le)]
    have hinv_nonneg : (0 : ℂ) ≤ ((A⁻¹ : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (inv_nonneg.mpr hA.le)
    have hmul : ((A⁻¹ : ℝ) : ℂ) • ((A : ℂ) • (KOp ∘L KOp.adjoint)) ≤ ((A⁻¹ : ℝ) : ℂ) • S := by
      rw [ContinuousLinearMap.le_def] at hle ⊢
      rw [← smul_sub]
      exact hle.smul_of_nonneg hinv_nonneg
    rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hA.ne', Complex.ofReal_one,
      one_smul] at hmul
  · rintro ⟨c, _, hle⟩
    set A : ℝ := (c ^ 2 + 1)⁻¹
    have hA : 0 < A := inv_pos.mpr (by positivity)
    refine ⟨A, hA, ?_⟩
    have hA_nonneg : (0 : ℂ) ≤ (A : ℂ) := Complex.zero_le_real.mpr hA.le
    have hmul : (A : ℂ) • (KOp ∘L KOp.adjoint) ≤ (A : ℂ) • (((c ^ 2 : ℝ) : ℂ) • S) := by
      rw [ContinuousLinearMap.le_def] at hle ⊢
      rw [← smul_sub]
      exact hle.smul_of_nonneg hA_nonneg
    rw [smul_smul, ← Complex.ofReal_mul] at hmul
    have hcoeff : A * c ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have hS_mono : ((A * c ^ 2 : ℝ) : ℂ) • S ≤ (1 : ℂ) • S := by
      rw [ContinuousLinearMap.le_def, ← sub_smul, ContinuousLinearMap.nonneg_iff_isPositive.symm]
      rw [ContinuousLinearMap.nonneg_iff_isPositive] at hS_nonneg ⊢
      have hdiff_nonneg : (0 : ℂ) ≤ (1 : ℂ) - ((A * c ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real]
        linarith
      exact hS_nonneg.smul_of_nonneg hdiff_nonneg
    rw [one_smul] at hS_mono
    exact hmul.trans hS_mono

end OperatorOrderAndDouglas

end Papers.arxiv_2404_09743
