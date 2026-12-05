module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import Papers.arxiv_2401_04640.Prob
public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
import PaperLib.Optimization.FirstOrder.DescentRecurrence
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Relative Smoothness Along Coordinates and Randomized Relative Coordinate Descent

This module formalizes Section 5 (Subsections 5.0–5.1, `sec:RelSmooth`) of Chorobura and Necoara,
*Coordinate descent methods beyond smoothness and separability* (`arXiv:2401.04640`). Subsection
5.2 (`LemmaKL`, `the:KL`) lives in `Papers/arxiv_2401_04640/RelativeSmoothKL.lean`, and Subsection
5.3 examples and closed-form subproblems live in
`Papers/arxiv_2401_04640/RelativeSmoothExamples.lean`.

## Main declarations

- `BlockPartition.coordBregman`, `BlockPartition.coordBregman_eq_bregmanDivergence`,
  `BlockPartition.coordBregman_pos_of_strictConvexAlongCoord`: Definition 3 bridged to canonical
  `bregmanDivergence`.
- `BlockPartition.IsBlockRelSmooth`, `BlockPartition.isBlockRelSmooth_of_isRelativelySmoothOn`,
  `BlockPartition.isBlockRelSmooth_iff_convexAlongCoord_sub`: Definition 4 bridged to
  `Optimization.IsRelativelySmoothOn`.
- `IsRRCDSubproblemSol`, `rrcdSubproblem_optimality`, `isRRCDSubproblemSol_iff_optimality`,
  `existsUnique_rrcdSubproblemSol_of_strongConvexAlongCoord`, `rrcdStep`, `rrcdIter`: Algorithm 4
  (RRCD) and first-order optimality (`eq:subproblem`, `eq:52`).
- `IsRelSmoothAssump`, `IsRelSmoothAssump.of_univ`, `IsRelSmoothAssump.of_scalar`,
  `IsRelSmoothAssump.of_closedBall`, `mem_closedBall_three_mul_of_hasBlockLipschitzGradOn`, `Hmax`,
  `rrcdConst`: Assumption 5 (`ass:relSmooth`) and Lemma 1 step-containment bridges.
- `rrcdStep_descent_bregman`, `rrcdStep_descent_grad`, `rrcdIter_mem_levelSet`,
  `lemma_rrcd_condExp_descent`, `lemma_rrcd_condExp_descent_filtration`,
  `lemma_rrcd_expected_descent`: Lemma 3 (`lem:relSmo`, `eq:51`, `eq:3`, `eq:14`).
- `theorem_rrcd_convex`: Theorem 10 (`the:conv`, `eq:17`), `O(1/k)` convergence in expectation.

## Source correspondence

- `Revision1-COAP.tex`, Subsections 5.0–5.1 (lines 1527–1713).
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open MeasureTheory ProbabilityTheory Filter PaperLib.Optimization.FirstOrder
open scoped RealInnerProductSpace BigOperators

/-! ### Private auxiliary lemmas -/

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at h1
  exact zero_ne_one h1

private lemma integral_const_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) : ∫ _ : Ω, c ∂μ = c := by
  rw [integral_const, probReal_univ, one_smul]

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂μ := by
  set c : ℝ := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (f ω - c)
  have h1 : ∫ ω, (f ω - c) ^ 2 ∂μ = ∫ ω, ((f ω) ^ 2 - (2 * c) * f ω + c ^ 2) ∂μ := by
    congr 1; ext ω; ring
  have hsub : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * c) * f ω) μ := hf2.sub (hf.const_mul (2 * c))
  have h2 : ∫ ω, ((f ω) ^ 2 - (2 * c) * f ω + c ^ 2) ∂μ =
      (∫ ω, (f ω) ^ 2 ∂μ) - (2 * c) * (∫ ω, f ω ∂μ) + c ^ 2 := by
    rw [integral_add hsub (integrable_const _),
      integral_sub hf2 (hf.const_mul (2 * c)), integral_const_mul, integral_const_prob]
  linarith

private lemma partialFun_eq {n N : ℕ} (P : BlockPartition n N) (f : Euc n → ℝ)
    (x : Euc n) (i : Fin N) (d : Euc (P.blockDim i)) :
    P.partialFun f x i d = f (x + P.embed i d) := rfl

/-! ### Definitions 3–4: Bregman distance and relative smoothness along coordinates -/

namespace BlockPartition

variable {n N : ℕ} (P : BlockPartition n N)

/-- Definition 3 (Bregman distance along coordinates):
`D_φ(x + U_i d, x) = φ(x + U_i d) - φ(x) - ⟪U_i^T ∇φ(x), d⟫`. -/
noncomputable def coordBregman (φ : Euc n → ℝ) (i : Fin N) (x : Euc n)
    (d : Euc (P.blockDim i)) : ℝ :=
  φ (x + P.embed i d) - φ x - ⟪P.proj i (gradient φ x), d⟫

lemma coordBregman_def (φ : Euc n → ℝ) (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)) :
    P.coordBregman φ i x d = φ (x + P.embed i d) - φ x - ⟪P.proj i (gradient φ x), d⟫ := rfl

@[simp]
lemma coordBregman_zero (φ : Euc n → ℝ) (i : Fin N) (x : Euc n) :
    P.coordBregman φ i x 0 = 0 := by simp [coordBregman]

/-- Bridge between `coordBregman` and the canonical global `bregmanDivergence`. -/
theorem coordBregman_eq_bregmanDivergence {φ : Euc n → ℝ} {i : Fin N} {x : Euc n}
    (hφ : DifferentiableAt ℝ φ x) (d : Euc (P.blockDim i)) :
    P.coordBregman φ i x d = bregmanDivergence φ (x + P.embed i d) x := by
  rw [hφ.hasGradientAt.hasFDerivAt.bregmanDivergence_eq, coordBregman_def, add_sub_cancel_left]
  change φ (x + P.embed i d) - φ x - ⟪P.proj i (gradient φ x), d⟫ =
    φ (x + P.embed i d) - φ x - ⟪gradient φ x, P.embed i d⟫
  rw [P.inner_embed_right]

/-- Swapped coordinate Bregman distance `D_φ(x, x + U_i d)` appearing in `eq:51`. -/
lemma coordBregman_swap (φ : Euc n → ℝ) (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)) :
    P.coordBregman φ i (x + P.embed i d) (-d) =
      φ x - φ (x + P.embed i d) + ⟪P.proj i (gradient φ (x + P.embed i d)), d⟫ := by
  rw [coordBregman_def, map_neg, add_neg_cancel_right, inner_neg_right]; ring

/-- Nonnegativity of `coordBregman` for functions convex along coordinates. -/
theorem coordBregman_nonneg_of_convexAlongCoord {φ : Euc n → ℝ}
    (hconv : P.IsConvexAlongCoord φ) (hφ : Differentiable ℝ φ)
    (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)) :
    0 ≤ P.coordBregman φ i x d := by
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun v _ ↦ P.hasGradientAt_partialFun (hφ (x + P.embed i v)))).mp (hconv x i)
    0 (Set.mem_univ 0) d (Set.mem_univ d)
  simp only [partialFun_eq, map_zero, add_zero, sub_zero] at htan
  rw [coordBregman_def]; linarith

/-- Strict positivity of `coordBregman` for `d ≠ 0` when `φ` is strictly convex along
coordinates (Section 5, after Definition 3). -/
theorem coordBregman_pos_of_strictConvexAlongCoord {φ : Euc n → ℝ}
    (hstrict : P.IsStrictConvexAlongCoord φ) (hφ : Differentiable ℝ φ)
    {i : Fin N} {x : Euc n} {d : Euc (P.blockDim i)} (hd : d ≠ 0) :
    0 < P.coordBregman φ i x d := by
  have htan := (strictConvexOn_iff_tangent_lt_of_hasGradientAt convex_univ
    (fun v _ ↦ P.hasGradientAt_partialFun (hφ (x + P.embed i v)))).mp (hstrict x i)
    0 (Set.mem_univ 0) d (Set.mem_univ d) hd.symm
  simp only [partialFun_eq, map_zero, add_zero, sub_zero] at htan
  rw [coordBregman_def]; linarith

/-- Definition 4: `F` is relatively smooth along coordinates with respect to `φ` with constants
`L_i > 0`. -/
def IsBlockRelSmooth (F φ : Euc n → ℝ) (L : Fin N → ℝ) : Prop :=
  (∀ i, 0 < L i) ∧ Differentiable ℝ F ∧ Differentiable ℝ φ ∧
    ∀ (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)),
      F (x + P.embed i d) ≤
        F x + ⟪P.proj i (gradient F x), d⟫ + L i * P.coordBregman φ i x d

/-- Global `Optimization.IsRelativelySmoothOn Set.univ L₀ φ F` implies block relative smoothness
along every coordinate partition with constant vector `fun _ ↦ L₀`. -/
theorem isBlockRelSmooth_of_isRelativelySmoothOn {F φ : Euc n → ℝ} {L₀ : ℝ}
    (hL₀ : 0 < L₀) (hF : Differentiable ℝ F) (hφ : Differentiable ℝ φ)
    (hrel : Optimization.IsRelativelySmoothOn Set.univ L₀ φ F) :
    P.IsBlockRelSmooth F φ (fun _ ↦ L₀) := by
  refine ⟨fun _ ↦ hL₀, hF, hφ, fun i x d ↦ ?_⟩
  have h := hrel (x + P.embed i d) (Set.mem_univ _) x (Set.mem_univ _)
  rw [← P.coordBregman_eq_bregmanDivergence (hφ x) d, (hF x).hasGradientAt.hasFDerivAt.fderiv,
    add_sub_cancel_left] at h
  have hinner : InnerProductSpace.toDual ℝ (Euc n) (gradient F x) (P.embed i d) =
      ⟪P.proj i (gradient F x), d⟫ := P.inner_embed_right i (gradient F x) d
  rw [hinner] at h; linarith

/-- Characterization of block relative smoothness via convexity of `L_i φ - F` along each
coordinate block. -/
theorem isBlockRelSmooth_iff_convexAlongCoord_sub {F φ : Euc n → ℝ} {L : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hF : Differentiable ℝ F) (hφ : Differentiable ℝ φ) :
    P.IsBlockRelSmooth F φ L ↔
      ∀ (i : Fin N) (x : Euc n),
        ConvexOn ℝ Set.univ (fun d ↦ L i * P.partialFun φ x i d - P.partialFun F x i d) := by
  have hgrad : ∀ (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)),
      HasGradientAt (fun v ↦ L i * P.partialFun φ x i v - P.partialFun F x i v)
        (L i • P.proj i (gradient φ (x + P.embed i d)) -
          P.proj i (gradient F (x + P.embed i d))) d := fun i x d ↦ by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_smul]
    exact ((P.hasGradientAt_partialFun (hφ _)).hasFDerivAt.const_mul (L i)).sub
      (P.hasGradientAt_partialFun (hF _)).hasFDerivAt
  refine ⟨fun hrel i x ↦ ?_, fun hconv ↦ ⟨hL, hF, hφ, fun i x d ↦ ?_⟩⟩
  · rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun d _ ↦ hgrad i x d)]
    intro d₁ _ d₂ _
    have hstep := hrel.2.2.2 i (x + P.embed i d₁) (d₂ - d₁)
    rw [P.coordBregman_def, show x + P.embed i d₁ + P.embed i (d₂ - d₁) = x + P.embed i d₂ by
      rw [map_sub]; abel] at hstep
    simp only [partialFun_eq, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; linarith
  · have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
      (fun v _ ↦ hgrad i x v)).mp (hconv i x) 0 (Set.mem_univ 0) d (Set.mem_univ d)
    simp only [partialFun_eq, map_zero, add_zero, sub_zero, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real] at htan
    rw [P.coordBregman_def]; linarith

end BlockPartition

/-! ### Algorithm 4 (RRCD), Optimality (`eq:52`), and Assumption 5 (`ass:relSmooth`) -/

/-- Solution predicate for the RRCD block subproblem (`eq:subproblem`, line 1589):
`d ∈ arg min_v (F(x) + ⟪U_i^T ∇F(x), v⟫ + L_i D_φ(x + U_i v, x))`. -/
def IsRRCDSubproblemSol {n N : ℕ} (P : BlockPartition n N) (F φ : Euc n → ℝ)
    (L : Fin N → ℝ) (x : Euc n) (i : Fin N) (d : Euc (P.blockDim i)) : Prop :=
  IsMinOn (fun v ↦ F x + ⟪P.proj i (gradient F x), v⟫ + L i * P.coordBregman φ i x v)
    Set.univ d

section RRCDSubproblem

variable {n N : ℕ} {P : BlockPartition n N} {F φ : Euc n → ℝ} {L : Fin N → ℝ}
  {x : Euc n} {i : Fin N} {d : Euc (P.blockDim i)}

/-- Equivalence between `eq:subproblem` and the simplified subproblem `eq:subp` (line 1862). -/
theorem isRRCDSubproblemSol_iff_isMinOn_subp :
    IsRRCDSubproblemSol P F φ L x i d ↔
      IsMinOn (fun v ↦ ⟪P.proj i (gradient F x) - L i • P.proj i (gradient φ x), v⟫ +
          L i * φ (x + P.embed i v)) Set.univ d := by
  have hdiff : ∀ v : Euc (P.blockDim i),
      F x + ⟪P.proj i (gradient F x), v⟫ + L i * P.coordBregman φ i x v =
        (⟪P.proj i (gradient F x) - L i • P.proj i (gradient φ x), v⟫ +
          L i * φ (x + P.embed i v)) + (F x - L i * φ x) := fun v ↦ by
    rw [P.coordBregman_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
  simp only [IsRRCDSubproblemSol, isMinOn_univ_iff]
  exact ⟨fun h v ↦ by linarith [h v, hdiff d, hdiff v],
    fun h v ↦ by linarith [h v, hdiff d, hdiff v]⟩

/-- Gradient of the RRCD subproblem objective (`eq:subproblem`). -/
theorem hasGradientAt_rrcdSubproblem (hφ : DifferentiableAt ℝ φ (x + P.embed i d)) :
    HasGradientAt (fun w ↦ F x + ⟪P.proj i (gradient F x), w⟫ + L i * P.coordBregman φ i x w)
      (P.proj i (gradient F x) +
        L i • (P.proj i (gradient φ (x + P.embed i d)) - P.proj i (gradient φ x))) d := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let g0 := P.proj i (gradient F x) - L i • P.proj i (gradient φ x)
  have hrew : (fun w ↦ F x + ⟪P.proj i (gradient F x), w⟫ + L i * P.coordBregman φ i x w) =
      fun w ↦ (F x - L i * φ x) +
        (InnerProductSpace.toDual ℝ (Euc (P.blockDim i)) g0 w + L i * P.partialFun φ x i w) := by
    ext w
    rw [P.coordBregman_def, InnerProductSpace.toDual_apply_apply]
    simp only [g0, inner_sub_left, inner_smul_left, RCLike.conj_to_real, partialFun_eq]
    ring
  rw [hrew]
  have hlin := (InnerProductSpace.toDual ℝ (Euc (P.blockDim i)) g0).hasFDerivAt (x := d)
  have hpart := (P.hasGradientAt_partialFun hφ).hasFDerivAt.const_mul (L i)
  refine ((hasFDerivAt_const (F x - L i * φ x) d).add (hlin.add hpart)).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, zero_add, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, g0, inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  ring

/-- First-order optimality condition for Algorithm 4 (`eq:52`, line 1631):
`U_i^T ∇F(x) + L_i (U_i^T ∇φ(x + U_i d) - U_i^T ∇φ(x)) = 0`. -/
theorem rrcdSubproblem_optimality (hφ : DifferentiableAt ℝ φ (x + P.embed i d))
    (hsol : IsRRCDSubproblemSol P F φ L x i d) :
    P.proj i (gradient F x) +
      L i • (P.proj i (gradient φ (x + P.embed i d)) - P.proj i (gradient φ x)) = 0 := by
  have hloc : IsLocalMin
      (fun w ↦ F x + ⟪P.proj i (gradient F x), w⟫ + L i * P.coordBregman φ i x w) d :=
    Filter.Eventually.of_forall fun w ↦ hsol (Set.mem_univ w)
  have hf0 := hloc.hasFDerivAt_eq_zero
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_rrcdSubproblem hφ))
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

/-- Necessary and sufficient first-order optimality for Algorithm 4 when `φ` is convex along
coordinates and `0 ≤ L_i`. -/
theorem isRRCDSubproblemSol_iff_optimality (hconv : P.IsConvexAlongCoord φ)
    (hφ : Differentiable ℝ φ) (hLi : 0 ≤ L i) :
    IsRRCDSubproblemSol P F φ L x i d ↔
      P.proj i (gradient F x) +
        L i • (P.proj i (gradient φ (x + P.embed i d)) - P.proj i (gradient φ x)) = 0 := by
  have hobj_conv : ConvexOn ℝ Set.univ
      (fun w ↦ F x + ⟪P.proj i (gradient F x), w⟫ + L i * P.coordBregman φ i x w) := by
    have hlin : ConvexOn ℝ Set.univ
        (fun w ↦ ⟪P.proj i (gradient F x) - L i • P.proj i (gradient φ x), w⟫) :=
      (InnerProductSpace.toDual ℝ (Euc (P.blockDim i)) _).toLinearMap.convexOn convex_univ
    convert ((convexOn_const (F x - L i * φ x) convex_univ).add hlin).add
      ((hconv x i).smul hLi) using 1
    ext w
    simp only [Pi.add_apply, smul_eq_mul, P.coordBregman_def, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real]
    change _ = (F x - L i * φ x) + _ + L i * φ (x + P.embed i w); ring
  exact isMinOn_iff_gradient_eq_zero_of_convexOn hobj_conv
    (fun w ↦ hasGradientAt_rrcdSubproblem (hφ _)) d

/-- Existence and uniqueness of the RRCD subproblem minimizer when `φ` is strongly convex along
coordinates. -/
theorem existsUnique_rrcdSubproblemSol_of_strongConvexAlongCoord {m : ℝ}
    (hLi : 0 < L i) (hm : 0 < m) (hsc : StrongConvexOn Set.univ m (P.partialFun φ x i)) :
    ∃! d : Euc (P.blockDim i), IsRRCDSubproblemSol P F φ L x i d := by
  have hsc_obj : StrongConvexOn Set.univ (L i * m)
      (fun w ↦ F x + ⟪P.proj i (gradient F x), w⟫ + L i * P.coordBregman φ i x w) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have hbase := hsc.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul, partialFun_eq] at hbase ⊢
    have hscaled := mul_le_mul_of_nonneg_left hbase hLi.le
    have haff : ∀ g : Euc (P.blockDim i), ⟪g, a • u + b • v⟫ = a * ⟪g, u⟫ + b * ⟪g, v⟫ :=
      fun g ↦ by rw [inner_add_right, inner_smul_right, inner_smul_right]
    simp only [P.coordBregman_def, haff]
    linarith [show (a + b) * (F x - L i * φ x) = F x - L i * φ x by rw [hab, one_mul]]
  exact existsUnique_isMinOn_of_strongConvexOn (mul_pos hLi hm) hsc_obj

end RRCDSubproblem

/-- Single deterministic step of Algorithm 4 (RRCD): `x⁺ = x + U_i d_i(x)`. -/
noncomputable def rrcdStep {n N : ℕ} (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)) (x : Euc n) (i : Fin N) : Euc n :=
  x + P.embed i (stepDir x i)

/-- Randomized trajectory `(x_k(ω))_{k ≥ 0}` of Algorithm 4 (RRCD). -/
noncomputable def rrcdIter {Ω : Type*} {n N : ℕ} (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i))
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) : ℕ → Ω → Euc n :=
  randIterate (rrcdStep P stepDir) x₀ idx

@[simp]
lemma rrcdIter_zero {Ω : Type*} {n N : ℕ} (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i))
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (ω : Ω) :
    rrcdIter P stepDir x₀ idx 0 ω = x₀ := rfl

@[simp]
lemma rrcdIter_succ {Ω : Type*} {n N : ℕ} (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i))
    (x₀ : Euc n) (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    rrcdIter P stepDir x₀ idx (k + 1) ω =
      rrcdStep P stepDir (rrcdIter P stepDir x₀ idx k ω) (idx k ω) := rfl

private lemma integrable_comp_rrcdIter {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} {prob : Fin N → ℝ}
    (hs : IsCoordSampler μ idx prob) (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)) (x₀ : Euc n) (g : Euc n → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ g (rrcdIter P stepDir x₀ idx k ω)) μ :=
  integrable_comp_randIterate hs (rrcdStep P stepDir) x₀ g k

private lemma stronglyMeasurable_comp_rrcdIter {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ}
    {idx : ℕ → Ω → Fin N} (hmeas : ∀ k, Measurable (idx k)) (P : BlockPartition n N)
    (stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)) (x₀ : Euc n) (g : Euc n → ℝ) (k : ℕ) :
    StronglyMeasurable (fun ω ↦ g (rrcdIter P stepDir x₀ idx k ω)) :=
  stronglyMeasurable_comp_randIterate hmeas (rrcdStep P stepDir) x₀ g k

/-- Step containment on `closedBall 0 (3 * R)`: if `levelSet F x₀ ⊆ closedBall 0 R` (`0 ≤ R`)
and `∇φ` is block coordinate-wise `H`-Lipschitz on `closedBall 0 (3 * R)`, then for any
`x, x + U_i d ∈ levelSet F x₀`, the auxiliary Lemma 1 gradient step stays inside
`closedBall 0 (3 * R)`. -/
theorem mem_closedBall_three_mul_of_hasBlockLipschitzGradOn {n N : ℕ}
    {P : BlockPartition n N} {F φ : Euc n → ℝ} {H : Fin N → ℝ} {x₀ : Euc n} {R : ℝ}
    (hR : 0 ≤ R) (hsub : levelSet F x₀ ⊆ Metric.closedBall (0 : Euc n) R)
    (hLip : P.HasBlockLipschitzGradOn (Metric.closedBall (0 : Euc n) (3 * R)) φ H)
    {i : Fin N} {x : Euc n} {d : Euc (P.blockDim i)}
    (hx : x ∈ levelSet F x₀) (hxd : x + P.embed i d ∈ levelSet F x₀) :
    x - (H i)⁻¹ • P.embed i (P.proj i (gradient φ x - gradient φ (x + P.embed i d))) ∈
      Metric.closedBall (0 : Euc n) (3 * R) := by
  have hHi : 0 < H i := hLip.1 i
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx
  have hxdR : ‖x + P.embed i d‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hxd
  have hxS : x ∈ Metric.closedBall (0 : Euc n) (3 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hxdS : x + P.embed i d ∈ Metric.closedBall (0 : Euc n) (3 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hd_le : ‖d‖ ≤ 2 * R := by
    rw [← P.norm_embed i d, show P.embed i d = (x + P.embed i d) - x by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hstep_norm :
      ‖(H i)⁻¹ • P.embed i (P.proj i (gradient φ x - gradient φ (x + P.embed i d)))‖ ≤ 2 * R := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hHi.le), P.norm_embed,
      show ‖P.proj i (gradient φ x - gradient φ (x + P.embed i d))‖ =
        ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖ by
        rw [← neg_sub (gradient φ (x + P.embed i d)), map_neg, norm_neg]]
    calc (H i)⁻¹ * ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖
        ≤ (H i)⁻¹ * (H i * ‖d‖) :=
          mul_le_mul_of_nonneg_left (hLip.2.2 i x d hxS hxdS) (inv_nonneg.mpr hHi.le)
      _ = ‖d‖ := inv_mul_cancel_left₀ hHi.ne' ‖d‖
      _ ≤ 2 * R := hd_le
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Assumption 5 (`ass:relSmooth`, lines 1598–1605) for Algorithm 4 (RRCD), parameterized by a
convex superset `S ⊇ ℒ_F(x_0)` on which `∇φ` is block coordinate-wise `H`-Lipschitz with
Lemma 1 step containment. -/
structure IsRelSmoothAssump {n N : ℕ} (P : BlockPartition n N)
    (F φ : Euc n → ℝ) (L H : Fin N → ℝ) (x₀ : Euc n) (S : Set (Euc n)) : Prop where
  /-- A.1a: `F` is convex on `ℝ^n`. -/
  convex_F : ConvexOn ℝ Set.univ F
  /-- A.1b: `F` is relatively smooth along coordinates w.r.t. `φ` with constants `L_i > 0`. -/
  relSmooth : P.IsBlockRelSmooth F φ L
  /-- A.2: `φ` is strictly convex along coordinates. -/
  strictConvex_φ : P.IsStrictConvexAlongCoord φ
  /-- `S` is a convex superset of `ℒ_F(x_0)`. -/
  convex_S : Convex ℝ S
  /-- The sublevel set `ℒ_F(x_0)` is contained in `S`. -/
  levelSet_sub : levelSet F x₀ ⊆ S
  /-- A.3: `∇φ` is block coordinate-wise Lipschitz continuous on `S` with constants `H_i > 0`. -/
  block_lip_φ : P.HasBlockLipschitzGradOn S φ H
  /-- Step containment for Lemma 1 on `S` (automatic for `S = univ`, scalar blocks `n_i = 1`, or
  `S = closedBall 0 (3 * R)` covering a bounded level set). -/
  step_mem : ∀ (i : Fin N) (x : Euc n) (d : Euc (P.blockDim i)),
    x ∈ levelSet F x₀ → x + P.embed i d ∈ levelSet F x₀ →
      x - (H i)⁻¹ • P.embed i (P.proj i (gradient φ x - gradient φ (x + P.embed i d))) ∈ S
  /-- A.4: `F` admits a global minimizer on `ℝ^n`. -/
  minimizers_nonempty : (minimizers F).Nonempty

/-- Constructor for Assumption 5 when `∇φ` is globally block Lipschitz (`S = Set.univ`). -/
theorem IsRelSmoothAssump.of_univ {n N : ℕ} {P : BlockPartition n N}
    {F φ : Euc n → ℝ} {L H : Fin N → ℝ} {x₀ : Euc n}
    (hconv : ConvexOn ℝ Set.univ F) (hrel : P.IsBlockRelSmooth F φ L)
    (hstrict : P.IsStrictConvexAlongCoord φ) (hlip : P.HasBlockLipschitzGradOn Set.univ φ H)
    (hne : (minimizers F).Nonempty) :
    IsRelSmoothAssump P F φ L H x₀ Set.univ :=
  ⟨hconv, hrel, hstrict, convex_univ, Set.subset_univ _, hlip, fun _ _ _ _ _ ↦ Set.mem_univ _, hne⟩

/-- Constructor for Assumption 5 on a bounded level set `ℒ_F(x_0) ⊆ closedBall 0 R` (`0 ≤ R`)
with `∇φ` block Lipschitz on `closedBall 0 (3 * R)`. -/
theorem IsRelSmoothAssump.of_closedBall {n N : ℕ} {P : BlockPartition n N}
    {F φ : Euc n → ℝ} {L H : Fin N → ℝ} {x₀ : Euc n} {R : ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hrel : P.IsBlockRelSmooth F φ L)
    (hstrict : P.IsStrictConvexAlongCoord φ) (hR : 0 ≤ R)
    (hsub : levelSet F x₀ ⊆ Metric.closedBall (0 : Euc n) R)
    (hlip : P.HasBlockLipschitzGradOn (Metric.closedBall (0 : Euc n) (3 * R)) φ H)
    (hne : (minimizers F).Nonempty) :
    IsRelSmoothAssump P F φ L H x₀ (Metric.closedBall (0 : Euc n) (3 * R)) :=
  ⟨hconv, hrel, hstrict, convex_closedBall 0 (3 * R),
    hsub.trans (Metric.closedBall_subset_closedBall (by linarith)), hlip,
    fun _ _ _ hx hxd ↦ mem_closedBall_three_mul_of_hasBlockLipschitzGradOn hR hsub hlip hx hxd, hne⟩

/-- Constructor for Assumption 5 with scalar blocks (`n_i = 1`) directly on `S = levelSet F x₀`,
requiring no enlargement of the sublevel set. -/
theorem IsRelSmoothAssump.of_scalar {n N : ℕ} {P : BlockPartition n N}
    {F φ : Euc n → ℝ} {L H : Fin N → ℝ} {x₀ : Euc n}
    (hconv : ConvexOn ℝ Set.univ F) (hrel : P.IsBlockRelSmooth F φ L)
    (hstrict : P.IsStrictConvexAlongCoord φ) (hdim : ∀ i, P.blockDim i = 1)
    (hlip : P.HasBlockLipschitzGradOn (levelSet F x₀) φ H) (hne : (minimizers F).Nonempty) :
    IsRelSmoothAssump P F φ L H x₀ (levelSet F x₀) := by
  have hSconv : Convex ℝ (levelSet F x₀) := by
    convert hconv.convex_le (F x₀) using 1
    ext z; exact ⟨fun h ↦ ⟨Set.mem_univ z, h⟩, fun h ↦ h.2⟩
  refine ⟨hconv, hrel, hstrict, hSconv, Set.Subset.rfl, hlip, fun i x d hx hxd ↦ ?_, hne⟩
  have hHi : 0 < H i := hlip.1 i
  have hdi : P.blockDim i = 1 := hdim i
  have hquad := P.hasBlockQuadUpperOn_of_hasBlockLipschitzGradOn hSconv hlip
  have hq1 := hquad.2.2 i x d hx hxd
  have hq2 := hquad.2.2 i (x + P.embed i d) (-d) hxd (by simpa [map_neg] using hx)
  simp only [map_neg, add_neg_cancel_right, inner_neg_right, norm_neg] at hq2
  have hmon_up : ⟪P.proj i (gradient φ (x + P.embed i d) - gradient φ x), d⟫ ≤ H i * ‖d‖ ^ 2 := by
    rw [map_sub, inner_sub_left]; linarith
  have hmon_lo : 0 ≤ ⟪P.proj i (gradient φ (x + P.embed i d) - gradient φ x), d⟫ := by
    have hcg := (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun v _ ↦ P.hasGradientAt_partialFun (hrel.2.2.1 _))).mp (hstrict x i).convexOn
    simpa [map_sub, sub_zero] using hcg 0 (Set.mem_univ 0) d (Set.mem_univ d)
  let j0 : Fin (P.blockDim i) := ⟨0, by omega⟩
  have huniq : ∀ j : Fin (P.blockDim i), j = j0 := fun j ↦ Fin.ext (by omega)
  have hinner1 : ∀ u v : Euc (P.blockDim i), ⟪u, v⟫ = u j0 * v j0 := fun u v ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single j0]
    · simp [mul_comm]
    · intro j _ hj; exact absurd (huniq j) hj
    · intro hj; exact absurd (Finset.mem_univ j0) hj
  have hnorm1 : ∀ u : Euc (P.blockDim i), ‖u‖ ^ 2 = (u j0) ^ 2 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner1, sq]
  set gdiff := P.proj i (gradient φ (x + P.embed i d) - gradient φ x)
  by_cases hd : d j0 = 0
  · have hzero : d = 0 := by ext j; rw [huniq j]; exact hd
    subst hzero; simpa using hx
  · let t : ℝ := gdiff j0 / (H i * d j0)
    have hden : 0 < H i * (d j0) ^ 2 := mul_pos hHi (sq_pos_of_ne_zero hd)
    have ht_eq : t = (gdiff j0 * d j0) / (H i * (d j0) ^ 2) := by
      dsimp only [t]; field_simp [hHi.ne', hd]
    rw [hinner1] at hmon_lo; rw [hinner1, hnorm1] at hmon_up
    have ht0 : 0 ≤ t := ht_eq ▸ div_nonneg hmon_lo hden.le
    have ht1 : t ≤ 1 := ht_eq ▸ (div_le_one hden).mpr hmon_up
    have hvec : -((H i)⁻¹ • P.proj i (gradient φ x - gradient φ (x + P.embed i d))) = t • d := by
      ext j; rw [huniq j]
      rw [show P.proj i (gradient φ x - gradient φ (x + P.embed i d)) = -gdiff by
        simp [gdiff, map_sub], smul_neg, neg_neg]
      simp only [PiLp.smul_apply, smul_eq_mul, t]; field_simp [hHi.ne', hd]
    have hcomb : x - (H i)⁻¹ • P.embed i (P.proj i (gradient φ x - gradient φ (x + P.embed i d))) =
        (1 - t) • x + t • (x + P.embed i d) := by
      rw [show x - (H i)⁻¹ • P.embed i (P.proj i (gradient φ x - gradient φ (x + P.embed i d))) =
        x + P.embed i (-((H i)⁻¹ • P.proj i (gradient φ x - gradient φ (x + P.embed i d)))) by
        simp [map_neg, map_smul, sub_eq_add_neg], hvec, map_smul, smul_add, sub_smul, one_smul]
      abel
    rw [hcomb]; exact hSconv hx hxd (by linarith) ht0 (by linarith)

/-- Maximum block Lipschitz constant `H_max = max_{i=1,...,N} H_i` (`eq:Hhmax`, line 1611). -/
noncomputable def Hmax {N : ℕ} [NeZero N] (H : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty H

lemma le_Hmax {N : ℕ} [NeZero N] (H : Fin N → ℝ) (i : Fin N) : H i ≤ Hmax H :=
  Finset.le_sup' H (Finset.mem_univ i)

lemma Hmax_pos {N : ℕ} [NeZero N] {H : Fin N → ℝ} (hH : ∀ i, 0 < H i) : 0 < Hmax H :=
  (hH 0).trans_le (le_Hmax H 0)

/-- Descent constant `C = 1 / (2 S_α H_max)` (`eq:C`, line 1689). -/
noncomputable def rrcdConst {N : ℕ} [NeZero N] (L H : Fin N → ℝ) (α : ℝ) : ℝ :=
  1 / (2 * weightSum L α * Hmax H)

lemma rrcdConst_pos {N : ℕ} [NeZero N] {L H : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) (hH : ∀ i, 0 < H i) (α : ℝ) : 0 < rrcdConst L H α := by
  unfold rrcdConst
  exact one_div_pos.mpr (mul_pos (mul_pos zero_lt_two (weightSum_pos hL α)) (Hmax_pos hH))

/-! ### Lemma 3 (`lem:relSmo`): Deterministic and expected descent for RRCD -/

section Lemma3

variable {Ω : Type*} {n N : ℕ} {P : BlockPartition n N} {F φ : Euc n → ℝ}
  {L H : Fin N → ℝ} {x₀ : Euc n} {S : Set (Euc n)}
  {stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)}

/-- Deterministic Bregman descent for a single RRCD step (`eq:51`, line 1651):
`F(x + U_i d) ≤ F(x) - L_i D_φ(x, x + U_i d)`. -/
theorem rrcdStep_descent_bregman (hrel : P.IsBlockRelSmooth F φ L)
    {x : Euc n} {i : Fin N} {d : Euc (P.blockDim i)}
    (hsol : IsRRCDSubproblemSol P F φ L x i d) :
    F (x + P.embed i d) ≤ F x - L i * P.coordBregman φ i (x + P.embed i d) (-d) := by
  have hgradF : P.proj i (gradient F x) =
      -(L i • (P.proj i (gradient φ (x + P.embed i d)) - P.proj i (gradient φ x))) :=
    eq_neg_of_add_eq_zero_left (rrcdSubproblem_optimality (hrel.2.2.1 _) hsol)
  have hsm := hrel.2.2.2 i x d
  rw [hgradF, inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_sub_left,
    P.coordBregman_def] at hsm
  rw [P.coordBregman_swap]; linarith

/-- Objective monotonicity of a single RRCD step: `F(x + U_i d) ≤ F(x)`. -/
theorem rrcdStep_le (hrel : P.IsBlockRelSmooth F φ L) (hstrict : P.IsStrictConvexAlongCoord φ)
    {x : Euc n} {i : Fin N} {d : Euc (P.blockDim i)}
    (hsol : IsRRCDSubproblemSol P F φ L x i d) :
    F (x + P.embed i d) ≤ F x := by
  have hbreg := P.coordBregman_nonneg_of_convexAlongCoord
    (fun y j ↦ (hstrict y j).convexOn) hrel.2.2.1 i (x + P.embed i d) (-d)
  nlinarith [rrcdStep_descent_bregman hrel hsol, hrel.1 i]

/-- Deterministic gradient-difference descent for a single RRCD step (`eq:3`, line 1664):
`F(x + U_i d) ≤ F(x) - (L_i / (2 H_max)) ‖U_i^T (∇φ(x + U_i d) - ∇φ(x))‖^2`. -/
theorem rrcdStep_descent_grad [NeZero N] (hA : IsRelSmoothAssump P F φ L H x₀ S)
    {x : Euc n} (hx : x ∈ levelSet F x₀) {i : Fin N} {d : Euc (P.blockDim i)}
    (hsol : IsRRCDSubproblemSol P F φ L x i d) :
    F (x + P.embed i d) ≤
      F x - (L i / (2 * Hmax H)) *
        ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖ ^ 2 := by
  have hxd : x + P.embed i d ∈ levelSet F x₀ :=
    (rrcdStep_le hA.relSmooth hA.strictConvex_φ hsol).trans hx
  have hquad := P.hasBlockQuadUpperOn_of_hasBlockLipschitzGradOn hA.convex_S hA.block_lip_φ
  have hlem1 := P.lemma1_of_step_mem (fun y j ↦ (hA.strictConvex_φ y j).convexOn) hquad
    (hA.levelSet_sub hx) (hA.step_mem i x d hx hxd)
  have hbreg_ge : (1 / (2 * H i)) *
      ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖ ^ 2 ≤
      P.coordBregman φ i (x + P.embed i d) (-d) := by rw [P.coordBregman_swap]; linarith
  have hHi : 0 < H i := hA.block_lip_φ.1 i
  have hinv_le : 1 / (2 * Hmax H) ≤ 1 / (2 * H i) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [le_Hmax H i])
  have hdesc := rrcdStep_descent_bregman hA.relSmooth hsol
  have h2 := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)).trans hbreg_ge) (hA.relSmooth.1 i).le
  linarith [show (L i / (2 * Hmax H)) *
      ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖ ^ 2 =
      L i * ((1 / (2 * Hmax H)) *
        ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖ ^ 2) by ring]

/-- Pointwise gradient descent for a single RRCD step using `eq:52` and `eq:3`:
`F(x + U_i d) ≤ F(x) - (1 / (2 H_max L_i)) ‖U_i^T ∇F(x)‖^2`. -/
theorem rrcdStep_descent_gradF [NeZero N] (hA : IsRelSmoothAssump P F φ L H x₀ S)
    {x : Euc n} (hx : x ∈ levelSet F x₀) {i : Fin N} {d : Euc (P.blockDim i)}
    (hsol : IsRRCDSubproblemSol P F φ L x i d) :
    F (x + P.embed i d) ≤
      F x - (1 / (2 * Hmax H * L i)) * ‖P.proj i (gradient F x)‖ ^ 2 := by
  have hLi : 0 < L i := hA.relSmooth.1 i
  have hHmax : 0 < Hmax H := Hmax_pos hA.block_lip_φ.1
  have hnorm_eq : ‖P.proj i (gradient F x)‖ =
      L i * ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖ := by
    have hgradF : P.proj i (gradient F x) =
        -(L i • P.proj i (gradient φ (x + P.embed i d) - gradient φ x)) := by
      rw [map_sub]
      exact eq_neg_of_add_eq_zero_left (rrcdSubproblem_optimality (hA.relSmooth.2.2.1 _) hsol)
    rw [hgradF, norm_neg, norm_smul, Real.norm_of_nonneg hLi.le]
  have hcoef : (1 / (2 * Hmax H * L i)) * ‖P.proj i (gradient F x)‖ ^ 2 =
      (L i / (2 * Hmax H)) * ‖P.proj i (gradient φ (x + P.embed i d) - gradient φ x)‖ ^ 2 := by
    rw [hnorm_eq, mul_pow]; field_simp [hLi.ne', hHmax.ne']
  rw [hcoef]; exact rrcdStep_descent_grad hA hx hsol

/-- Every RRCD iterate remains in `ℒ_F(x_0)` (`lem:relSmo`) with antitone objective values. -/
theorem rrcdIter_mem_levelSet_and_succ_le (hrel : P.IsBlockRelSmooth F φ L)
    (hstrict : P.IsStrictConvexAlongCoord φ)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (idx : ℕ → Ω → Fin N) :
    (∀ k ω, rrcdIter P stepDir x₀ idx k ω ∈ levelSet F x₀) ∧
      (∀ k ω, F (rrcdIter P stepDir x₀ idx (k + 1) ω) ≤ F (rrcdIter P stepDir x₀ idx k ω)) := by
  have hmem : ∀ k ω, rrcdIter P stepDir x₀ idx k ω ∈ levelSet F x₀ := fun k ↦ by
    induction k with
    | zero => intro ω; exact show F x₀ ≤ F x₀ from le_rfl
    | succ k ih => intro ω; exact (rrcdStep_le hrel hstrict (hsol _ (ih ω) (idx k ω))).trans (ih ω)
  exact ⟨hmem, fun k ω ↦ rrcdStep_le hrel hstrict (hsol _ (hmem k ω) (idx k ω))⟩

lemma rrcdIter_mem_levelSet (hrel : P.IsBlockRelSmooth F φ L)
    (hstrict : P.IsStrictConvexAlongCoord φ)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (idx : ℕ → Ω → Fin N) (k : ℕ) (ω : Ω) :
    rrcdIter P stepDir x₀ idx k ω ∈ levelSet F x₀ :=
  (rrcdIter_mem_levelSet_and_succ_le hrel hstrict hsol idx).1 k ω

lemma rrcdIter_antitone (hrel : P.IsBlockRelSmooth F φ L) (hstrict : P.IsStrictConvexAlongCoord φ)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (idx : ℕ → Ω → Fin N) (ω : Ω) :
    Antitone (fun k ↦ F (rrcdIter P stepDir x₀ idx k ω)) :=
  antitone_nat_of_succ_le fun k ↦
    (rrcdIter_mem_levelSet_and_succ_le hrel hstrict hsol idx).2 k ω

/-- Pointwise weighted average descent over coordinates (`eq:4` + `eq:3`). -/
theorem rrcdStep_weighted_sum_descent [NeZero N] (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (α : ℝ) {z : Euc n} (hz : z ∈ levelSet F x₀) :
    ∑ i : Fin N, coordProb L α i * F (rrcdStep P stepDir z i) ≤
      F z - rrcdConst L H α * P.dualWeightedNormSq L (1 - α) (gradient F z) := by
  have hS_pos : 0 < weightSum L α := weightSum_pos hA.relSmooth.1 α
  have hH_pos : 0 < Hmax H := Hmax_pos hA.block_lip_φ.1
  have hsum_le : ∑ i : Fin N, coordProb L α i * F (rrcdStep P stepDir z i) ≤
      ∑ i : Fin N, coordProb L α i *
        (F z - (1 / (2 * Hmax H * L i)) * ‖P.proj i (gradient F z)‖ ^ 2) :=
    Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (rrcdStep_descent_gradF hA hz (hsol z hz i))
        (coordProb_nonneg hA.relSmooth.1 α i)
  have hsplit : ∑ i : Fin N, coordProb L α i *
      (F z - (1 / (2 * Hmax H * L i)) * ‖P.proj i (gradient F z)‖ ^ 2) =
      (∑ i : Fin N, coordProb L α i) * F z -
        rrcdConst L H α * P.dualWeightedNormSq L (1 - α) (gradient F z) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; congr 1
    rw [P.dualWeightedNormSq_eq_weightedNormSq_neg, P.weightedNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hLi : 0 < L i := hA.relSmooth.1 i
    rw [show (L i) ^ (-(1 - α)) = (L i) ^ α / L i by
      rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hLi, Real.rpow_one]]
    change ((L i) ^ α / weightSum L α) * _ = (1 / (2 * weightSum L α * Hmax H)) * _
    field_simp [hLi.ne', hS_pos.ne', hH_pos.ne']
  rw [hsplit, sum_coordProb hA.relSmooth.1 α, one_mul] at hsum_le; exact hsum_le

/-- Lemma 3 (`lem:relSmo`, `eq:14`, state conditional expectation):
`𝔼[F(x_{k+1}) | x_k] ≤ F(x_k) - (1 / (2 S_α H_max)) (‖∇F(x_k)‖_{1-α}^*)^2` a.s. -/
theorem lemma_rrcd_condExp_descent [MeasurableSpace Ω] [NeZero N] {α : ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α)) (k : ℕ) :
    μ[fun ω ↦ F (rrcdIter P stepDir x₀ idx (k + 1) ω) |
        MeasurableSpace.comap (rrcdIter P stepDir x₀ idx k) ⊤] ≤ᵐ[μ]
      fun ω ↦ F (rrcdIter P stepDir x₀ idx k ω) -
        rrcdConst L H α * P.dualWeightedNormSq L (1 - α)
          (gradient F (rrcdIter P stepDir x₀ idx k ω)) := by
  have heq : μ[fun ω ↦ F (rrcdIter P stepDir x₀ idx (k + 1) ω) |
        MeasurableSpace.comap (rrcdIter P stepDir x₀ idx k) ⊤] =ᵐ[μ]
      fun ω ↦ ∑ j : Fin N, coordProb L α j *
        F (rrcdStep P stepDir (rrcdIter P stepDir x₀ idx k ω) j) :=
    condExp_comp_randIterate_succ_state hs (rrcdStep P stepDir) x₀ F k
  filter_upwards [heq] with ω hω
  rw [hω]
  exact rrcdStep_weighted_sum_descent hA hsol α
    (rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx k ω)

/-- Lemma 3 (`lem:relSmo`, `eq:14`, natural filtration conditional expectation). -/
theorem lemma_rrcd_condExp_descent_filtration [MeasurableSpace Ω] [NeZero N] {α : ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α)) (k : ℕ) :
    μ[fun ω ↦ F (rrcdIter P stepDir x₀ idx (k + 1) ω) | coordFiltration idx k] ≤ᵐ[μ]
      fun ω ↦ F (rrcdIter P stepDir x₀ idx k ω) -
        rrcdConst L H α * P.dualWeightedNormSq L (1 - α)
          (gradient F (rrcdIter P stepDir x₀ idx k ω)) := by
  have heq : μ[fun ω ↦ F (rrcdIter P stepDir x₀ idx (k + 1) ω) | coordFiltration idx k] =ᵐ[μ]
      fun ω ↦ ∑ j : Fin N, coordProb L α j *
        F (rrcdStep P stepDir (rrcdIter P stepDir x₀ idx k ω) j) :=
    condExp_comp_randIterate_succ_filtration hs (rrcdStep P stepDir) x₀ F k
  filter_upwards [heq] with ω hω
  rw [hω]
  exact rrcdStep_weighted_sum_descent hA hsol α
    (rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx k ω)

/-- Lemma 3 (`lem:relSmo`, total expectation form):
`𝔼[F(x_{k+1})] ≤ 𝔼[F(x_k)] - (1 / (2 S_α H_max)) 𝔼[(‖∇F(x_k)‖_{1-α}^*)^2]`. -/
theorem lemma_rrcd_expected_descent [MeasurableSpace Ω] [NeZero N] {α : ℝ}
    {μ : Measure Ω} {idx : ℕ → Ω → Fin N} (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α)) (k : ℕ) :
    ∫ ω, F (rrcdIter P stepDir x₀ idx (k + 1) ω) ∂μ ≤
      (∫ ω, F (rrcdIter P stepDir x₀ idx k ω) ∂μ) -
        rrcdConst L H α *
          ∫ ω, P.dualWeightedNormSq L (1 - α) (gradient F (rrcdIter P stepDir x₀ idx k ω)) ∂μ := by
  have hsucc : ∫ ω, F (rrcdIter P stepDir x₀ idx (k + 1) ω) ∂μ =
      ∫ ω, (∑ i : Fin N, coordProb L α i *
        F (rrcdStep P stepDir (rrcdIter P stepDir x₀ idx k ω) i)) ∂μ :=
    integral_comp_randIterate_succ hs (rrcdStep P stepDir) x₀ F k
  have hmono := integral_mono
    (integrable_comp_rrcdIter hs P stepDir x₀
      (fun z ↦ ∑ i : Fin N, coordProb L α i * F (rrcdStep P stepDir z i)) k)
    (integrable_comp_rrcdIter hs P stepDir x₀
      (fun z ↦ F z - rrcdConst L H α * P.dualWeightedNormSq L (1 - α) (gradient F z)) k)
    fun ω ↦ rrcdStep_weighted_sum_descent hA hsol α
      (rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx k ω)
  rw [integral_sub (integrable_comp_rrcdIter hs P stepDir x₀ F k)
    ((integrable_comp_rrcdIter hs P stepDir x₀
      (fun z ↦ P.dualWeightedNormSq L (1 - α) (gradient F z)) k).const_mul _),
    integral_const_mul] at hmono
  linarith

end Lemma3

/-! ### Section 5.1: Convex convergence rate (Theorem 10, `the:conv`) -/

section ConvergenceRates

variable {Ω : Type*} [MeasurableSpace Ω] {n N : ℕ} [NeZero N]
  {P : BlockPartition n N} {F φ : Euc n → ℝ} {L H : Fin N → ℝ} {x₀ : Euc n} {S : Set (Euc n)}
  {α FStar : ℝ} {μ : Measure Ω} {idx : ℕ → Ω → Fin N}
  {stepDir : Euc n → (i : Fin N) → Euc (P.blockDim i)}

/-- Theorem 10 (`the:conv`, `eq:17`, lines 1700–1706): sublinear convergence rate of RRCD for
convex objectives satisfying Assumption 5:
`𝔼[F(x_k) - F*] ≤ (2 S_α H_max R_{1-α}^2) / (k + 2 S_α H_max R_{1-α}^2 / Δ_0)`. -/
theorem theorem_rrcd_convex {R : ℝ} (hA : IsRelSmoothAssump P F φ L H x₀ S)
    (hsol : ∀ x ∈ levelSet F x₀, ∀ i, IsRRCDSubproblemSol P F φ L x i (stepDir x i))
    (hs : IsCoordSampler μ idx (coordProb L α))
    (hFStar : ∃ xStar ∈ minimizers F, F xStar = FStar)
    (hR : ∀ k ω, ∃ xStar ∈ minimizers F,
      P.weightedNorm L (1 - α) (rrcdIter P stepDir x₀ idx k ω - xStar) ≤ R)
    (k : ℕ) :
    ∫ ω, (F (rrcdIter P stepDir x₀ idx k ω) - FStar) ∂μ ≤
      (2 * weightSum L α * Hmax H * R ^ 2) /
        ((k : ℝ) + (2 * weightSum L α * Hmax H * R ^ 2) / (F x₀ - FStar)) := by
  have := hs.isProb
  rcases hFStar with ⟨xOpt, hxOpt_min, hxOpt_val⟩
  have hFStar_le : ∀ z : Euc n, FStar ≤ F z := fun z ↦ hxOpt_val ▸ hxOpt_min (Set.mem_univ z)
  have hmin_eq : ∀ z ∈ minimizers F, F z = FStar := fun z hz ↦
    le_antisymm (hxOpt_val ▸ hz (Set.mem_univ xOpt)) (hFStar_le z)
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure (μ := μ)
  rcases hR 0 ω₀ with ⟨_, _, hR0⟩
  have hR_nn : 0 ≤ R := (P.weightedNorm_nonneg L (1 - α) _).trans hR0
  have hS_pos : 0 < weightSum L α := weightSum_pos hA.relSmooth.1 α
  have hH_pos : 0 < Hmax H := Hmax_pos hA.block_lip_φ.1
  let Δ : ℕ → ℝ := fun j ↦ ∫ ω, (F (rrcdIter P stepDir x₀ idx j ω) - FStar) ∂μ
  have hΔ0 : Δ 0 = F x₀ - FStar := by simp only [Δ, rrcdIter_zero, integral_const_prob]
  have hΔ_nn : ∀ j, 0 ≤ Δ j := fun j ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hFStar_le _)
  have hΔ_le_init : ∀ j, Δ j ≤ Δ 0 := fun j ↦
    integral_mono (integrable_comp_rrcdIter hs P stepDir x₀ (fun z ↦ F z - FStar) j)
      (integrable_comp_rrcdIter hs P stepDir x₀ (fun z ↦ F z - FStar) 0) fun ω ↦
      sub_le_sub_right (rrcdIter_mem_levelSet hA.relSmooth hA.strictConvex_φ hsol idx j ω) FStar
  have htan := (convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun z _ ↦ (hA.relSmooth.2.1 z).hasGradientAt)).mp hA.convex_F
  have hpt_gap : ∀ j ω, F (rrcdIter P stepDir x₀ idx j ω) - FStar ≤
      R * P.dualWeightedNorm L (1 - α) (gradient F (rrcdIter P stepDir x₀ idx j ω)) := by
    intro j ω; rcases hR j ω with ⟨xStar, hxStar_min, hxStar_dist⟩
    let z := rrcdIter P stepDir x₀ idx j ω
    have ht := htan z (Set.mem_univ _) xStar (Set.mem_univ _)
    rw [show ⟪gradient F z, xStar - z⟫ = -⟪gradient F z, z - xStar⟫ by
      rw [← neg_sub z xStar, inner_neg_right], hmin_eq xStar hxStar_min] at ht
    have hcs := P.inner_le_dualWeightedNorm_mul_weightedNorm hA.relSmooth.1 (1 - α)
      (gradient F z) (z - xStar)
    linarith [mul_le_mul_of_nonneg_left hxStar_dist
      (P.dualWeightedNorm_nonneg L (1 - α) (gradient F z))]
  rcases eq_or_lt_of_le (sub_nonneg.mpr (hFStar_le x₀)) with hΔ0_zero | hΔ0_pos
  · have hΔk0 : Δ k = 0 := le_antisymm (by linarith [hΔ_le_init k, hΔ0]) (hΔ_nn k)
    change Δ k ≤ _; rw [hΔk0, ← hΔ0_zero]; positivity
  · rcases eq_or_lt_of_le hR_nn with rfl | hR_pos
    · have hΔk0 : Δ k = 0 := le_antisymm
        ((integral_mono (integrable_comp_rrcdIter hs P stepDir x₀ (fun z ↦ F z - FStar) k)
          (integrable_const 0) fun ω ↦ by simpa using hpt_gap k ω).trans_eq (integral_const_prob 0))
        (hΔ_nn k)
      change Δ k ≤ _; rw [hΔk0]; simp
    · let γrec : ℝ := rrcdConst L H α / R ^ 2
      have hγrec_pos : 0 < γrec := div_pos (rrcdConst_pos hA.relSmooth.1 hA.block_lip_φ.1 α)
        (sq_pos_of_pos hR_pos)
      have hstep : ∀ j ≥ 0, γrec * (Δ j) ^ 2 ≤ Δ j - Δ (j + 1) := by
        intro j _
        have hgn := integrable_comp_rrcdIter hs P stepDir x₀
          (fun z ↦ P.dualWeightedNorm L (1 - α) (gradient F z)) j
        have hgn2 := integrable_comp_rrcdIter hs P stepDir x₀
          (fun z ↦ (P.dualWeightedNorm L (1 - α) (gradient F z)) ^ 2) j
        have hΔ_le_R : Δ j ≤ R * ∫ ω, P.dualWeightedNorm L (1 - α)
            (gradient F (rrcdIter P stepDir x₀ idx j ω)) ∂μ := by
          dsimp only [Δ]; rw [← integral_const_mul]
          exact integral_mono (integrable_comp_rrcdIter hs P stepDir x₀ (fun z ↦ F z - FStar) j)
            (hgn.const_mul R) (hpt_gap j)
        have hΔ_sq : (Δ j) ^ 2 ≤ R ^ 2 * ∫ ω, P.dualWeightedNormSq L (1 - α)
            (gradient F (rrcdIter P stepDir x₀ idx j ω)) ∂μ := by
          calc (Δ j) ^ 2 ≤ (R * ∫ ω, P.dualWeightedNorm L (1 - α)
                  (gradient F (rrcdIter P stepDir x₀ idx j ω)) ∂μ) ^ 2 :=
                pow_le_pow_left₀ (hΔ_nn j) hΔ_le_R 2
            _ = R ^ 2 * (∫ ω, P.dualWeightedNorm L (1 - α)
                  (gradient F (rrcdIter P stepDir x₀ idx j ω)) ∂μ) ^ 2 := mul_pow _ _ 2
            _ ≤ R ^ 2 * ∫ ω, (P.dualWeightedNorm L (1 - α)
                  (gradient F (rrcdIter P stepDir x₀ idx j ω))) ^ 2 ∂μ :=
                mul_le_mul_of_nonneg_left (sq_integral_le_integral_sq hgn hgn2) (sq_nonneg R)
            _ = R ^ 2 * ∫ ω, P.dualWeightedNormSq L (1 - α)
                  (gradient F (rrcdIter P stepDir x₀ idx j ω)) ∂μ := by
                congr 1; exact integral_congr_ae
                  (Eventually.of_forall fun ω ↦ P.dualWeightedNorm_sq hA.relSmooth.1 _ _)
        have hdesc := lemma_rrcd_expected_descent hA hsol hs j
        have hΔ_diff : Δ j - Δ (j + 1) = (∫ ω, F (rrcdIter P stepDir x₀ idx j ω) ∂μ) -
            ∫ ω, F (rrcdIter P stepDir x₀ idx (j + 1) ω) ∂μ := by
          dsimp only [Δ]
          rw [integral_sub (integrable_comp_rrcdIter hs P stepDir x₀ F j) (integrable_const FStar),
            integral_sub (integrable_comp_rrcdIter hs P stepDir x₀ F (j + 1))
              (integrable_const FStar), integral_const_prob]; ring
        have hscaled := mul_le_mul_of_nonneg_left hΔ_sq hγrec_pos.le
        have hcancel : γrec * (R ^ 2 * ∫ ω, P.dualWeightedNormSq L (1 - α)
              (gradient F (rrcdIter P stepDir x₀ idx j ω)) ∂μ) =
            rrcdConst L H α * ∫ ω, P.dualWeightedNormSq L (1 - α)
              (gradient F (rrcdIter P stepDir x₀ idx j ω)) ∂μ := by
          dsimp only [γrec]; field_simp [hR_pos.ne']
        linarith
      have hanc := Optimization.quad_descent_le_anchored hγrec_pos.le (k₀ := 0) (k := k)
        (fun j _ ↦ hΔ_nn j) hstep (Nat.zero_le k)
      simp only [Nat.sub_zero, hΔ0] at hanc
      refine hanc.trans_eq ?_
      have hM : 0 < 2 * weightSum L α * Hmax H * R ^ 2 := by positivity
      rw [show γrec = 1 / (2 * weightSum L α * Hmax H * R ^ 2) by
        dsimp only [γrec, rrcdConst]; field_simp [hS_pos.ne', hH_pos.ne', hR_pos.ne']]
      have hden1 : 1 + 1 / (2 * weightSum L α * Hmax H * R ^ 2) * (F x₀ - FStar) * (k : ℝ) ≠ 0 :=
        ne_of_gt (by positivity)
      have hden2 : (k : ℝ) + 2 * weightSum L α * Hmax H * R ^ 2 / (F x₀ - FStar) ≠ 0 :=
        ne_of_gt (by positivity)
      field_simp [hM.ne', hΔ0_pos.ne', hden1, hden2]; ring

end ConvergenceRates

end Papers.arxiv_2401_04640
