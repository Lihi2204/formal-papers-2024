module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.BilevelFormulations
public import Papers.arxiv_2401_17852.SmoothingKernels

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Regularization Definitions, Assumptions, and Hyperparameter Criteria

Quadratically regularized objective, value function, and argmin set (`quadRegObj`,
`quadRegValueFun`, `quadRegArgminSet`), standing boundedness/convexity assumptions
(`SatisfiesQuadRegAssumption`, with an unbounded-`Ω` counterexample),
hyperparameter-learning model, and Moreau-envelope convexity.
-/

public section

noncomputable section

open Filter Metric Set PaperLib.Optimization PaperLib.Optimization.FirstOrder
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Continuity of the first-coordinate projection `z ↦ z.fst` on `WithLp 2 (E × F)`. -/
@[fun_prop] theorem continuous_prodLp_fst {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun z : WithLp 2 (E × F) ↦ z.fst) :=
  prodLp_continuous_fst

/-- Continuity of the second-coordinate projection `z ↦ z.snd` on `WithLp 2 (E × F)`. -/
@[fun_prop] theorem continuous_prodLp_snd {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun z : WithLp 2 (E × F) ↦ z.snd) :=
  (ContinuousLinearMap.snd ℝ E F).continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous

/-- If `O_X` and `O_Y` are open in real normed spaces, then `prodLpSet O_X O_Y` is open. -/
theorem isOpen_prodLpSet {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] {O_X : Set E} {O_Y : Set F}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) : IsOpen (prodLpSet O_X O_Y) := by
  have heq : prodLpSet O_X O_Y = (WithLp.prodContinuousLinearEquiv 2 ℝ E F) ⁻¹' (O_X ×ˢ O_Y) := by
    ext z; simp [mem_prodLpSet_iff]
  rw [heq]; exact (hO_X.prod hO_Y).preimage (WithLp.prodContinuousLinearEquiv 2 ℝ E F).continuous

/-- Strict monotonicity of the translation `n ↦ n + k` on `ℕ`. -/
theorem strictMono_add_nat (k : ℕ) : StrictMono (fun n : ℕ ↦ n + k) :=
  fun _ _ h ↦ Nat.add_lt_add_right h k

/-- Subsequence-of-subsequence convergence criterion in a pseudometric space. -/
theorem tendsto_of_subseq_subseq {X : Type*} [PseudoMetricSpace X] {u : ℕ → X} {a : X}
    (h : ∀ ns : ℕ → ℕ, StrictMono ns → ∃ ms : ℕ → ℕ, StrictMono ms ∧
      Tendsto (fun k ↦ u (ns (ms k))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hnot; rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot; classical
  let ns : ℕ → ℕ := fun k ↦ Nat.rec (hex 0).choose (fun _ prev ↦ (hex (prev + 1)).choose) k
  have hstep : ∀ k, ns k < ns (k + 1) ∧ ε ≤ dist (u (ns (k + 1))) a := fun k ↦
    let hs := (hex (ns k + 1)).choose_spec; ⟨Nat.lt_of_succ_le hs.1, hs.2⟩
  have hns_mono : StrictMono ns := strictMono_nat_of_lt_succ fun k ↦ (hstep k).1
  obtain ⟨ms, _, hlim⟩ := h (fun k ↦ ns (k + 1)) (hns_mono.comp (strictMono_add_nat 1))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hlim) ε hε
  linarith [hN N le_rfl, (hstep (ms N)).2]

/-- Partial Fréchet gradient in the first coordinate of a `C¹` function on an open product
`prodLpSet O_X O_Y`. -/
theorem hasGradientAt_slice_fst_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {O_Y : Set F} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    {φ : WithLp 2 (E × F) → ℝ} (hφ : ContDiffOn ℝ 1 φ (prodLpSet O_X O_Y))
    {x : E} (hx : x ∈ O_X) {y : F} (hy : y ∈ O_Y) :
    HasGradientAt (fun x' ↦ φ (WithLp.toLp 2 (x', y)))
      (gradient φ (WithLp.toLp 2 (x, y))).fst x := by
  let z := WithLp.toLp 2 (x, y)
  have hz : z ∈ prodLpSet O_X O_Y := mem_prodLpSet_iff.2 ⟨hx, hy⟩
  have hgrad := hasGradientAt_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hφ hz
  let liftX : E →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ E F)
  have hpath : HasFDerivAt (fun x' : E ↦ WithLp.toLp 2 (x', y)) liftX x := by
    have h1 : HasFDerivAt (fun x' : E ↦ liftX x' + WithLp.toLp 2 (0, y)) liftX x :=
      (liftX.hasFDerivAt (x := x)).add_const _
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x' ↦ prodLp_ext ?_ ?_) <;>
      simp [liftX]
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  refine ((hasGradientAt_iff_hasFDerivAt_innerSL.1 hgrad).comp x hpath).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, liftX,
    ContinuousLinearMap.inl_apply]; rw [WithLp.prod_inner_apply]
  change ⟪(gradient φ z).fst, (WithLp.toLp 2 (v, (0 : F))).fst⟫_ℝ +
      ⟪(gradient φ z).snd, (WithLp.toLp 2 (v, (0 : F))).snd⟫_ℝ = _
  simp [z]

/-- Partial Fréchet gradient in the second coordinate of a `C¹` function on an open product
`prodLpSet O_X O_Y`. -/
theorem hasGradientAt_slice_snd_of_contDiffOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {O_Y : Set F} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    {φ : WithLp 2 (E × F) → ℝ} (hφ : ContDiffOn ℝ 1 φ (prodLpSet O_X O_Y))
    {x : E} (hx : x ∈ O_X) {y : F} (hy : y ∈ O_Y) :
    HasGradientAt (fun y' ↦ φ (WithLp.toLp 2 (x, y')))
      (gradient φ (WithLp.toLp 2 (x, y))).snd y := by
  let z := WithLp.toLp 2 (x, y)
  have hz : z ∈ prodLpSet O_X O_Y := mem_prodLpSet_iff.2 ⟨hx, hy⟩
  have hgrad := hasGradientAt_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hφ hz
  let liftY : F →L[ℝ] WithLp 2 (E × F) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ E F)
  have hpath : HasFDerivAt (fun y' : F ↦ WithLp.toLp 2 (x, y')) liftY y := by
    have h1 : HasFDerivAt (fun y' : F ↦ liftY y' + WithLp.toLp 2 (x, 0)) liftY y :=
      (liftY.hasFDerivAt (x := y)).add_const _
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y' ↦ prodLp_ext ?_ ?_) <;>
      simp [liftY]
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  refine ((hasGradientAt_iff_hasFDerivAt_innerSL.1 hgrad).comp y hpath).congr_fderiv ?_
  ext w; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, liftY,
    ContinuousLinearMap.inr_apply]; rw [WithLp.prod_inner_apply]
  change ⟪(gradient φ z).fst, (WithLp.toLp 2 ((0 : E), w)).fst⟫_ℝ +
      ⟪(gradient φ z).snd, (WithLp.toLp 2 ((0 : E), w)).snd⟫_ℝ = _
  simp [z]

private lemma ball_prodLp_subset_of_ball {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x₀ x : E} {y₀ y : F} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hx : x ∈ ball x₀ (δ₀ / 2)) (hy : y ∈ ball y₀ (δ₀ / 2)) :
    WithLp.toLp 2 (x, y) ∈ ball (WithLp.toLp 2 (x₀, y₀)) δ₀ := by
  rw [mem_ball, dist_eq_norm] at hx hy ⊢
  have hsub : WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y₀) = WithLp.toLp 2 (x - x₀, y - y₀) :=
    prodLp_ext rfl rfl
  have hsq : ‖WithLp.toLp 2 (x, y) - WithLp.toLp 2 (x₀, y₀)‖ ^ 2 < δ₀ ^ 2 := by
    rw [hsub, prodLp_norm_sq, WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [pow_le_pow_left₀ (norm_nonneg (x - x₀)) hx.le 2,
      pow_le_pow_left₀ (norm_nonneg (y - y₀)) hy.le 2]
  exact lt_of_pow_lt_pow_left₀ 2 hδ₀.le hsq

/-- Uniform local bound on `‖gradient (gμ μ) (x, y)‖` near `(x₀, y₀)` deduced from
`IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ` and local Lipschitzness of `g`. -/
theorem local_gradient_bound_of_isGradientConsistentOn {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hYO : Y ⊆ O_Y) (hg_gc : IsGradientConsistentOn (prodLpSet O_X O_Y) g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) {y₀ : F} (hy₀ : y₀ ∈ bilevelArgminSet Y g x₀)
    (hlip : VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀))) :
    ∃ δ > 0, ∃ M : ℝ, ∀ x ∈ ball x₀ δ, ∀ y ∈ ball y₀ δ, ∀ μ ∈ Ioo 0 δ,
      ‖gradient (gμ μ) (WithLp.toLp 2 (x, y))‖ ≤ M := by
  have : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional
  have hz₀ : WithLp.toLp 2 (x₀, y₀) ∈ prodLpSet O_X O_Y :=
    mem_prodLpSet_iff.2 ⟨hx₀, hYO (bilevelArgminSet_subset Y g x₀ hy₀)⟩
  obtain ⟨δ₀, hδ₀_pos, M, _, _, hbd⟩ :=
    exists_norm_gradient_le_of_isGradientConsistentOn hg_gc hz₀ hlip
  exact ⟨δ₀ / 2, half_pos hδ₀_pos, M, fun x hx y hy μ hμ ↦
    hbd _ (ball_prodLp_subset_of_ball hδ₀_pos hx hy) μ
      ⟨hμ.1, hμ.2.trans (half_lt_self hδ₀_pos)⟩⟩

/-! ### 1. Quadratically Regularized Objective, Value Function, and Argmin Set -/

section QuadRegDefs

/-- Quadratically regularized lower-level smoothing objective
`g̃_μ(x, y) = g_μ(x, y) + (μ / 2) * ‖y‖ ^ 2`. -/
@[expose] noncomputable def quadRegObj {E F : Type*} [SeminormedAddCommGroup F]
    (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (z : WithLp 2 (E × F)) : ℝ :=
  gμ μ z + (μ / 2) * ‖z.snd‖ ^ 2

/-- Pointwise evaluation formula for `quadRegObj gμ μ z`. -/
theorem quadRegObj_apply {E F : Type*} [SeminormedAddCommGroup F]
    (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (z : WithLp 2 (E × F)) :
    quadRegObj gμ μ z = gμ μ z + (μ / 2) * ‖z.snd‖ ^ 2 := rfl

/-- Adding `(μ / 2) * ‖z.snd‖ ^ 2` preserves `IsSmoothApproxFamilyOn` on any domain `S`. -/
theorem isSmoothApproxFamilyOn_quadRegObj {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {S : Set (WithLp 2 (E × F))} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hsm : IsSmoothApproxFamilyOn S g gμ) :
    IsSmoothApproxFamilyOn S g (quadRegObj gμ) := by
  have hpen : IsSmoothApproxFamilyOn S (0 : WithLp 2 (E × F) → ℝ)
      (fun μ z ↦ (μ / 2) * ‖z.snd‖ ^ 2) := by
    refine ⟨fun μ _ ↦ ?_, fun z₀ _ ↦ ?_⟩
    · let sndCLM : WithLp 2 (E × F) →L[ℝ] F :=
        (ContinuousLinearMap.snd ℝ E F).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap
      exact (((contDiff_norm_sq ℝ).comp sndCLM.contDiff).const_smul (μ / 2)).contDiffOn
    · have hμ0 : Tendsto (fun p : WithLp 2 (E × F) × ℝ ↦ p.2 / 2) (𝓝 z₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
        simpa using ((tendsto_snd (f := 𝓝 z₀) (g := 𝓝[>] (0 : ℝ))).mono_right
          nhdsWithin_le_nhds).div_const 2
      have hynorm : Tendsto (fun p : WithLp 2 (E × F) × ℝ ↦ ‖p.1.snd‖ ^ 2) (𝓝 z₀ ×ˢ 𝓝[>] 0)
          (𝓝 (‖z₀.snd‖ ^ 2)) :=
        ((continuous_prodLp_snd.norm.pow 2).tendsto z₀).comp tendsto_fst
      simpa using hμ0.mul hynorm
  have hadd := hsm.add hpen
  exact ⟨fun μ hμ ↦ hadd.contDiffOn hμ,
    fun z₀ hz₀ ↦ by simpa [quadRegObj_apply] using hadd.tendsto_prod hz₀⟩

/-- Quadratically regularized lower-level value function
`v_μ^{quad}(x) = inf_{y ∈ Y} (g_μ(x, y) + (μ / 2) * ‖y‖ ^ 2)`. -/
@[expose] noncomputable def quadRegValueFun {E F : Type*} [SeminormedAddCommGroup F]
    (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) : ℝ :=
  bilevelValueFun Y (quadRegObj gμ μ) x

/-- Pointwise evaluation formula for `quadRegValueFun Y gμ μ x`. -/
theorem quadRegValueFun_apply {E F : Type*} [SeminormedAddCommGroup F]
    (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) :
    quadRegValueFun Y gμ μ x = bilevelValueFun Y (quadRegObj gμ μ) x := rfl

/-- Quadratically regularized lower-level argmin set
`S_μ(x) = argmin_{y ∈ Y} (g_μ(x, y) + (μ / 2) * ‖y‖ ^ 2)`. -/
@[expose] def quadRegArgminSet {E F : Type*} [SeminormedAddCommGroup F]
    (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) : Set F :=
  bilevelArgminSet Y (quadRegObj gμ μ) x

/-- Pointwise evaluation formula for `quadRegArgminSet Y gμ μ x`. -/
theorem quadRegArgminSet_apply {E F : Type*} [SeminormedAddCommGroup F]
    (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) :
    quadRegArgminSet Y gμ μ x = bilevelArgminSet Y (quadRegObj gμ μ) x := rfl

/-- Membership characterization of `Papers.arxiv_2401_17852.quadRegArgminSet`. -/
theorem mem_quadRegArgminSet_iff {E F : Type*} [SeminormedAddCommGroup F]
    {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ} {x : E} {y : F} :
    y ∈ quadRegArgminSet Y gμ μ x ↔
      y ∈ Y ∧ IsMinOn (fun y' ↦ quadRegObj gμ μ (WithLp.toLp 2 (x, y'))) Y y :=
  mem_bilevelArgminSet_iff

end QuadRegDefs

/-! ### 2. Standing Quadratic-Regularization Assumption and Structural Criteria -/

section QuadRegAssumption

/-- Standing assumption for quadratic regularization of the lower-level value function:
for every compact `K ⊆ O_X` and `μ > 0`, `gμ μ` is uniformly bounded below on `K × Y`, and for
every `x ∈ O_X` and `μ > 0`, `y ↦ gμ μ (x, y)` is convex on `Y`. -/
@[expose] def SatisfiesQuadRegAssumption {E F : Type*} [TopologicalSpace E] [AddCommMonoid F]
    [Module ℝ F] (O_X : Set E) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) : Prop :=
  (∀ K : Set E, IsCompact K → K ⊆ O_X → ∀ μ > 0,
    ∃ m : ℝ, ∀ x ∈ K, ∀ y ∈ Y, m ≤ gμ μ (WithLp.toLp 2 (x, y))) ∧
  (∀ x ∈ O_X, ∀ μ > 0, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y))))

/-- Logical characterization of `SatisfiesQuadRegAssumption`. -/
theorem satisfiesQuadRegAssumption_iff {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} :
    SatisfiesQuadRegAssumption O_X Y gμ ↔
      (∀ K : Set E, IsCompact K → K ⊆ O_X → ∀ μ > 0,
        ∃ m : ℝ, ∀ x ∈ K, ∀ y ∈ Y, m ≤ gμ μ (WithLp.toLp 2 (x, y))) ∧
      (∀ x ∈ O_X, ∀ μ > 0, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y)))) := Iff.rfl

/-- Uniform lower bound of `gμ μ` on `K × Y` for compact `K ⊆ O_X` and `μ > 0`. -/
theorem SatisfiesQuadRegAssumption.bddBelow_on_isCompact {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] {O_X K : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hK : IsCompact K) (hKO : K ⊆ O_X) {μ : ℝ}
    (hμ : 0 < μ) : ∃ m : ℝ, ∀ x ∈ K, ∀ y ∈ Y, m ≤ gμ μ (WithLp.toLp 2 (x, y)) :=
  hA.1 K hK hKO μ hμ

/-- Slice convexity of `y ↦ gμ μ (x, y)` on `Y` for `x ∈ O_X` and `μ > 0`. -/
theorem SatisfiesQuadRegAssumption.convexOn {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) {x : E} (hx : x ∈ O_X) {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y))) := hA.2 x hx μ hμ

/-- Restriction of `SatisfiesQuadRegAssumption` to a smaller upper-level domain `O_X' ⊆ O_X`. -/
theorem SatisfiesQuadRegAssumption.mono_left {E F : Type*} [TopologicalSpace E]
    [AddCommMonoid F] [Module ℝ F] {O_X O_X' : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hsub : O_X' ⊆ O_X) :
    SatisfiesQuadRegAssumption O_X' Y gμ :=
  ⟨fun K hK hKO ↦ hA.1 K hK (hKO.trans hsub), fun x hx ↦ hA.2 x (hsub hx)⟩

/-- Bridge from uniform lower boundedness on `closure Ω × Y` for open `Ω` with compact closure
`closure Ω ⊆ O_X` in finite-dimensional `E`. -/
theorem satisfiesQuadRegAssumption_of_closure_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommMonoid F] [Module ℝ F] {O_X : Set E} (hO_X : IsOpen O_X) {Y : Set F}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hbdd : ∀ Ω : Set E, IsOpen Ω → IsCompact (closure Ω) → closure Ω ⊆ O_X → ∀ μ > 0,
      ∃ m : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ Y, m ≤ gμ μ (WithLp.toLp 2 (x, y)))
    (hconv : ∀ x ∈ O_X, ∀ μ > 0, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y)))) :
    SatisfiesQuadRegAssumption O_X Y gμ := by
  refine ⟨fun K hK hKO μ hμ ↦ ?_, hconv⟩
  have hrad : ∀ x ∈ K, ∃ r > 0, closedBall x r ⊆ O_X := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO_X x (hKO hx)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  classical
  let rad : E → ℝ := fun x ↦ if hx : x ∈ K then (hrad x hx).choose else 1
  have hrad_pos : ∀ x ∈ K, 0 < rad x := fun x hx ↦ by
    simp only [rad, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec.1
  have hrad_sub : ∀ x ∈ K, closedBall x (rad x) ⊆ O_X := fun x hx ↦ by
    simp only [rad, hx, ↓reduceDIte]; exact (hrad x hx).choose_spec.2
  obtain ⟨t, htK, ht_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun x _ ↦ isOpen_ball (x := x) (ε := rad x))
    fun x hx ↦ mem_biUnion hx (mem_ball_self (hrad_pos x hx))
  set Ω : Set E := ⋃ x ∈ t, ball x (rad x)
  have hcl_sub_cb : closure Ω ⊆ ⋃ x ∈ t, closedBall x (rad x) :=
    closure_minimal (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
      (ht_fin.isClosed_biUnion fun _ _ ↦ isClosed_closedBall)
  obtain ⟨m, hm⟩ := hbdd Ω (isOpen_biUnion fun _ _ ↦ isOpen_ball)
    ((ht_fin.isCompact_biUnion fun x _ ↦ isCompact_closedBall x (rad x)).of_isClosed_subset
      isClosed_closure hcl_sub_cb)
    (hcl_sub_cb.trans (iUnion₂_subset fun x hx ↦ hrad_sub x (htK hx))) μ hμ
  exact ⟨m, fun x hx y hy ↦ hm x (subset_closure (hcov hx)) y hy⟩

/-- When `Y` is compact and `gμ μ` is continuous on `prodLpSet O_X Y` for every `μ > 0`, the
uniform lower-boundedness condition in `SatisfiesQuadRegAssumption` holds automatically. -/
theorem satisfiesQuadRegAssumption_of_isCompact {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hY_comp : IsCompact Y)
    (hgμ_cont : ∀ μ > 0, ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hconv : ∀ x ∈ O_X, ∀ μ > 0, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y)))) :
    SatisfiesQuadRegAssumption O_X Y gμ := by
  refine ⟨fun K hK hKO μ hμ ↦ ?_, hconv⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ hx _ _ ↦ False.elim hx⟩
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · exact ⟨0, fun _ _ _ hy ↦ False.elim hy⟩
  have hKY_comp : IsCompact (prodLpSet K Y) := (hK.prod hY_comp).image continuous_toLp_prod
  have hKY_sub : prodLpSet K Y ⊆ prodLpSet O_X Y := fun z hz ↦
    mem_prodLpSet_iff.2 ⟨hKO (mem_prodLpSet_iff.1 hz).1, (mem_prodLpSet_iff.1 hz).2⟩
  obtain ⟨z₀, _, hz₀_min⟩ := hKY_comp.exists_isMinOn (nonempty_prodLpSet hKne hYne)
    ((hgμ_cont μ hμ).mono hKY_sub)
  exact ⟨gμ μ z₀, fun x hx y hy ↦ hz₀_min (mem_prodLpSet_iff.2 ⟨hx, hy⟩)⟩

/-- Counterexample showing why `\label{assume:quadreg}`(a) (`smoothing_bilevel.tex:865`) requires
`IsCompact (closure Ω)` (equivalently compact `K ⊆ O_X`, as in `SatisfiesQuadRegAssumption`):
with `O_X = Set.univ`, `Y = Set.Icc (0 : ℝ) 1`, and `gμ _ z = z.fst`, the smoothing family is
`C¹`, `Y` is convex, each slice `y ↦ gμ μ (x, y)` is convex on `Y`, and
`SatisfiesQuadRegAssumption Set.univ Y gμ` holds, yet uniform lower boundedness on
`closure Ω × Y` fails for the unbounded open set `Ω = Set.univ` with `closure Ω ⊆ O_X`. -/
theorem not_bddBelow_closure_unbounded_of_satisfiesQuadRegAssumption :
    let O_X : Set ℝ := Set.univ
    let Y : Set ℝ := Set.Icc 0 1
    let gμ : ℝ → WithLp 2 (ℝ × ℝ) → ℝ := fun _ z ↦ z.fst
    (∀ μ > 0, ContDiff ℝ 1 (gμ μ)) ∧ Convex ℝ Y ∧
      (∀ x ∈ O_X, ∀ μ > 0, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y)))) ∧
      SatisfiesQuadRegAssumption O_X Y gμ ∧
      ¬ (∀ Ω : Set ℝ, IsOpen Ω → closure Ω ⊆ O_X → ∀ μ > 0,
        ∃ m : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ Y, m ≤ gμ μ (WithLp.toLp 2 (x, y))) := by
  intro O_X Y gμ
  have hconv_slice : ∀ x ∈ O_X, ∀ μ > 0,
      ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y))) := by
    intro x _ μ _
    simpa [gμ] using convexOn_const x (convex_Icc (0 : ℝ) 1)
  refine ⟨fun _ _ ↦ ?_, convex_Icc 0 1, hconv_slice, ⟨fun K hK _ _ _ ↦ ?_, hconv_slice⟩, ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ hx _ _ ↦ False.elim hx⟩
    · obtain ⟨x_min, _, hx_min⟩ := hK.exists_isMinOn hKne continuous_id.continuousOn
      exact ⟨x_min, fun x hx _ _ ↦ hx_min hx⟩
  · intro hbad
    obtain ⟨m, hm⟩ := hbad Set.univ isOpen_univ (subset_univ _) 1 zero_lt_one
    have hle := hm (m - 1) (by simp) 0 ⟨le_rfl, zero_le_one⟩
    simp only [gμ, WithLp.toLp_fst] at hle
    linarith

/-- Hyperparameter-learning lower-level objective
`g(x, y) = ℓ(y) + ∑ i, x_i * p_i(y)` for `x ∈ EuclideanSpace ℝ ι` and `y ∈ F`. -/
@[expose] def hyperparamLowerObj {ι F : Type*} [Fintype ι] (ℓ : F → ℝ) (p : ι → F → ℝ)
    (z : WithLp 2 (EuclideanSpace ℝ ι × F)) : ℝ :=
  ℓ z.snd + ∑ i, z.fst i * p i z.snd

/-- Pointwise evaluation formula for `hyperparamLowerObj ℓ p z`. -/
theorem hyperparamLowerObj_apply {ι F : Type*} [Fintype ι]
    (ℓ : F → ℝ) (p : ι → F → ℝ) (z : WithLp 2 (EuclideanSpace ℝ ι × F)) :
    hyperparamLowerObj ℓ p z = ℓ z.snd + ∑ i, z.fst i * p i z.snd := rfl

/-- Pointwise nonnegativity of `hyperparamLowerObj ℓ p` on `{x | ∀ i, 0 ≤ x i} × Y` when the loss
`ℓ` and regularizers `p i` are nonnegative on `Y`. -/
theorem hyperparamLowerObj_nonneg {ι F : Type*} [Fintype ι] {Y : Set F}
    {ℓ : F → ℝ} {p : ι → F → ℝ} (hℓ : ∀ y ∈ Y, 0 ≤ ℓ y) (hp : ∀ i, ∀ y ∈ Y, 0 ≤ p i y)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) {y : F} (hy : y ∈ Y) :
    0 ≤ hyperparamLowerObj ℓ p (WithLp.toLp 2 (x, y)) :=
  add_nonneg (hℓ y hy) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hp i y hy))

/-- On the nonnegative orthant `{x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i}`, a smoothed hyperparameter
objective family `ℓμ + ∑ i, x_i * pμ_i` with nonnegative convex loss and regularizers on `Y`
satisfies `SatisfiesQuadRegAssumption` even for unbounded `Y`. -/
theorem satisfiesQuadRegAssumption_hyperparamLowerObj_nonneg {ι F : Type*} [Fintype ι]
    [AddCommMonoid F] [Module ℝ F] {Y : Set F} (hY_conv : Convex ℝ Y)
    {ℓμ : ℝ → F → ℝ} {pμ : ι → ℝ → F → ℝ}
    (hℓ_nn : ∀ μ > 0, ∀ y ∈ Y, 0 ≤ ℓμ μ y) (hp_nn : ∀ i, ∀ μ > 0, ∀ y ∈ Y, 0 ≤ pμ i μ y)
    (hℓ_conv : ∀ μ > 0, ConvexOn ℝ Y (ℓμ μ)) (hp_conv : ∀ i, ∀ μ > 0, ConvexOn ℝ Y (pμ i μ)) :
    SatisfiesQuadRegAssumption {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} Y
      (fun μ ↦ hyperparamLowerObj (ℓμ μ) (fun i ↦ pμ i μ)) := by
  refine ⟨fun _ _ hKO μ hμ ↦ ⟨0, fun x hx y hy ↦
    hyperparamLowerObj_nonneg (hℓ_nn μ hμ) (fun i ↦ hp_nn i μ hμ) (hKO hx) hy⟩,
    fun x hx μ hμ ↦ ?_⟩
  have hsum_conv : ConvexOn ℝ Y (fun y ↦ ∑ i, x i * pμ i μ y) := by
    refine ⟨hY_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := ((hp_conv i μ hμ).smul (hx i)).2 hy₁ hy₂ ha hb hab
    simpa only [Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm] using hi
  exact ((hℓ_conv μ hμ).add hsum_conv).congr fun y _ ↦ rfl

/-- On the open positive orthant `{x : EuclideanSpace ℝ ι | ∀ i, 0 < x i}`, a smoothed
hyperparameter objective family with nonnegative convex loss and regularizers on `Y` satisfies
`SatisfiesQuadRegAssumption` even for unbounded `Y`. -/
theorem satisfiesQuadRegAssumption_hyperparamLowerObj {ι F : Type*} [Fintype ι]
    [AddCommMonoid F] [Module ℝ F] {Y : Set F} (hY_conv : Convex ℝ Y)
    {ℓμ : ℝ → F → ℝ} {pμ : ι → ℝ → F → ℝ}
    (hℓ_nn : ∀ μ > 0, ∀ y ∈ Y, 0 ≤ ℓμ μ y) (hp_nn : ∀ i, ∀ μ > 0, ∀ y ∈ Y, 0 ≤ pμ i μ y)
    (hℓ_conv : ∀ μ > 0, ConvexOn ℝ Y (ℓμ μ)) (hp_conv : ∀ i, ∀ μ > 0, ConvexOn ℝ Y (pμ i μ)) :
    SatisfiesQuadRegAssumption {x : EuclideanSpace ℝ ι | ∀ i, 0 < x i} Y
      (fun μ ↦ hyperparamLowerObj (ℓμ μ) (fun i ↦ pμ i μ)) :=
  (satisfiesQuadRegAssumption_hyperparamLowerObj_nonneg hY_conv hℓ_nn hp_nn hℓ_conv
    hp_conv).mono_left fun _ hx i ↦ (hx i).le

/-- Partial Moreau envelope smoothing `y ↦ realMoreauSmooth (fun y' ↦ g (x, y')) μ y` preserves
convexity on `Y` whenever `y ↦ g (x, y)` is globally convex on finite-dimensional `F`. -/
theorem convexOn_partialRealMoreauSmooth {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {Y : Set F} (hY_conv : Convex ℝ Y) {g : WithLp 2 (E × F) → ℝ}
    (hconv : ∀ x ∈ O_X, ConvexOn ℝ Set.univ (fun y ↦ g (WithLp.toLp 2 (x, y))))
    {x : E} (hx : x ∈ O_X) {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ Y (fun y ↦ realMoreauSmooth (fun y' ↦ g (WithLp.toLp 2 (x, y'))) μ y) := by
  let φ : F → ℝ := fun y' ↦ g (WithLp.toLp 2 (x, y'))
  have hφ : ConvexOn ℝ Set.univ φ := hconv x hx
  have hlsc : LowerSemicontinuous φ := hφ.locallyLipschitz.continuous.lowerSemicontinuous
  have heq : realMoreauSmooth φ μ =
      fun y ↦ proximalSurrogate (fun u (_ : Unit) ↦ φ u) μ⁻¹ y () := by
    ext y
    rw [realMoreauSmooth_apply, proximalSurrogate_eq_moreauEnvelope (inv_pos.2 hμ) hφ hlsc y,
      inv_inv]
  rw [show (fun y ↦ realMoreauSmooth (fun y' ↦ g (WithLp.toLp 2 (x, y'))) μ y) =
      realMoreauSmooth φ μ from rfl, heq]
  exact (convexOn_proximalSurrogate_left (inv_pos.2 hμ) hφ hlsc).subset (subset_univ Y) hY_conv

/-- Positive witness for `SatisfiesQuadRegAssumption` on nontrivial real inner product spaces with
unbounded `Y = Set.univ`. -/
theorem exists_nontrivial_satisfiesQuadRegAssumption {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F] :
    ∃ (O_X : Set E) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (z₁ z₂ : WithLp 2 (E × F)),
      O_X.Nonempty ∧ Y.Nonempty ∧ z₁ ≠ z₂ ∧ gμ 1 z₁ ≠ gμ 1 z₂ ∧
        SatisfiesQuadRegAssumption O_X Y gμ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let gμ : ℝ → WithLp 2 (E × F) → ℝ := fun μ z ↦ ⟪v₀, z.fst⟫_ℝ + ‖z.snd‖ ^ 2 + μ
  refine ⟨Set.univ, Set.univ, gμ, 0, WithLp.toLp 2 (v₀, w₀), univ_nonempty, univ_nonempty,
    fun h ↦ hv₀ (congr_arg WithLp.fst h).symm, ?_, ?_, ?_⟩
  · dsimp only [gμ]
    have h0 : ⟪v₀, (0 : WithLp 2 (E × F)).fst⟫_ℝ + ‖(0 : WithLp 2 (E × F)).snd‖ ^ 2 + 1 = 1 := by
      simp
    rw [h0]; change (1 : ℝ) ≠ ⟪v₀, v₀⟫_ℝ + ‖w₀‖ ^ 2 + 1; rw [real_inner_self_eq_norm_sq]
    linarith [sq_pos_of_pos (norm_pos_iff.2 hv₀), sq_pos_of_pos (norm_pos_iff.2 hw₀)]
  · intro K hK _ μ _
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ hx _ _ ↦ False.elim hx⟩
    obtain ⟨x_min, _, hmin⟩ := hK.exists_isMinOn hKne (innerSL ℝ v₀).continuous.continuousOn
    exact ⟨⟪v₀, x_min⟫_ℝ, fun x hx y _ ↦ by
      have h1 : ⟪v₀, x_min⟫_ℝ ≤ ⟪v₀, x⟫_ℝ := hmin hx
      dsimp only [gμ, WithLp.toLp_fst, WithLp.toLp_snd]; linarith [sq_nonneg ‖y‖]⟩
  · intro x _ μ _
    have hq : ConvexOn ℝ Set.univ (fun y : F ↦ ‖y‖ ^ 2) :=
      ConvexOn.pow (convexOn_univ_norm : ConvexOn ℝ Set.univ norm) (fun _ _ ↦ norm_nonneg _) 2
    have hfn : (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) =
        fun y : F ↦ ‖y‖ ^ 2 + (⟪v₀, x⟫_ℝ + μ) := by ext y; dsimp [gμ]; ring
    exact hfn ▸ hq.add_const _

/-- Negative witness for `SatisfiesQuadRegAssumption` on nontrivial real inner product spaces: a
continuous linear objective is convex in `y` yet unbounded below over `Y = Set.univ`. -/
theorem exists_nontrivial_not_satisfiesQuadRegAssumption {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Nontrivial F] :
    ∃ (O_X : Set E) (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ),
      O_X.Nonempty ∧ Y.Nonempty ∧
        (∀ x ∈ O_X, ∀ μ > 0, ConvexOn ℝ Y (fun y ↦ gμ μ (WithLp.toLp 2 (x, y)))) ∧
        ¬ SatisfiesQuadRegAssumption O_X Y gμ := by
  obtain ⟨v₀, _⟩ := exists_ne (0 : E); obtain ⟨w₀, hw₀⟩ := exists_ne (0 : F)
  let gμ : ℝ → WithLp 2 (E × F) → ℝ := fun _ z ↦ ⟪v₀, z.fst⟫_ℝ + ⟪w₀, z.snd⟫_ℝ
  refine ⟨Set.univ, Set.univ, gμ, univ_nonempty, univ_nonempty, fun x _ _ _ ↦ ?_, fun hA ↦ ?_⟩
  · have hfn : (fun y : F ↦ gμ 0 (WithLp.toLp 2 (x, y))) =
        fun y : F ↦ (innerSL ℝ w₀) y + ⟪v₀, x⟫_ℝ := by ext y; dsimp [gμ]; ring
    exact hfn ▸ ((innerSL ℝ w₀).toLinearMap.convexOn convex_univ).add_const _
  · obtain ⟨m, hm⟩ := hA.1 {0} isCompact_singleton (subset_univ _) 1 zero_lt_one
    have hw_pos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw₀)
    have hle := hm 0 (mem_singleton 0) (-((( |m| + 1) / ‖w₀‖ ^ 2) • w₀)) (mem_univ _)
    dsimp only [gμ, WithLp.toLp_fst, WithLp.toLp_snd] at hle
    rw [inner_zero_right, zero_add, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hw_pos.ne'] at hle
    linarith [neg_abs_le m]

end QuadRegAssumption

end Papers.arxiv_2401_17852
