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

public import Papers.arxiv_2401_17852.QuadraticRegularizationBase
public import Papers.arxiv_2401_17852.LevelBoundedness
public import Papers.arxiv_2401_17852.SmoothedConvergence

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Minimax.ParametricEnvelope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Regularization Differentiability, Smoothed `ENNAMCQ`, and Value Convergence

Unique minimizer `quadRegMinimizer`, continuity, `C¹` envelope differentiability, automatic
smoothed `ENNAMCQ`, minimizer stability, and smooth value approximation
(`\label{thm:smoothingfunction_valuefunction_noncompact}`, noting redundancy of
`\label{assume:quadred_2}`).
-/

public section

noncomputable section

open Filter Metric Set PaperLib.Optimization PaperLib.Optimization.FirstOrder
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

/-! ### 3. Unique Minimizer, Continuity, and `C¹` Envelope Differentiability -/

section QuadRegDifferentiability

/-- Under `SatisfiesQuadRegAssumption O_X Y gμ`, for every `x ∈ O_X` and `μ > 0`, the slice
`y ↦ quadRegObj gμ μ (x, y)` is `μ`-strongly convex on `Y`. -/
theorem strongConvexOn_quadRegObj_slice {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {O_X : Set E} {Y : Set F}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    {x : E} (hx : x ∈ O_X) {μ : ℝ} (hμ : 0 < μ) :
    StrongConvexOn Y μ (fun y ↦ quadRegObj gμ μ (WithLp.toLp 2 (x, y))) := by
  rw [strongConvexOn_iff_convex]; convert hA.convexOn hx hμ using 1; ext y; simp [quadRegObj_apply]

/-- Existence and uniqueness of the quadratically regularized lower-level minimizer in a complete
real Hilbert space `F`. -/
theorem existsUnique_mem_quadRegArgminSet {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) {x : E} (hx : x ∈ O_X) (hμ : 0 < μ) :
    ∃! y : F, y ∈ quadRegArgminSet Y gμ μ x := by
  have hslice_cont : ContinuousOn (fun y ↦ quadRegObj gμ μ (WithLp.toLp 2 (x, y))) Y :=
    (hgμ_cont.comp (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx, hy⟩).add
        (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have h := existsUnique_isMinOn_of_strongConvexOn_closed hY_closed hY_ne hμ
    (strongConvexOn_quadRegObj_slice hA hx hμ) hslice_cont.lowerSemicontinuousOn
  simpa only [← mem_quadRegArgminSet_iff] using h

/-- Unique lower-level minimizer `S_μ(x)` of `y ↦ quadRegObj gμ μ (x, y)` over `Y` (defaulting to
`0` when `quadRegArgminSet Y gμ μ x` is empty). -/
noncomputable def quadRegMinimizer {E F : Type*} [SeminormedAddCommGroup F]
    (Y : Set F) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (μ : ℝ) (x : E) : F := by
  classical exact if h : (quadRegArgminSet Y gμ μ x).Nonempty then h.choose else 0

/-- Under `SatisfiesQuadRegAssumption O_X Y gμ`, `quadRegMinimizer Y gμ μ x` belongs to
`quadRegArgminSet Y gμ μ x` for every `x ∈ O_X` and `μ > 0`. -/
theorem quadRegMinimizer_mem {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) {x : E} (hx : x ∈ O_X) (hμ : 0 < μ) :
    quadRegMinimizer Y gμ μ x ∈ quadRegArgminSet Y gμ μ x := by
  have hex := (existsUnique_mem_quadRegArgminSet hY_ne hY_closed hgμ_cont hA hx hμ).exists
  dsimp only [quadRegMinimizer]; split_ifs with h
  · exact h.choose_spec
  · exact False.elim (h hex)

/-- Uniqueness characterization `quadRegMinimizer Y gμ μ x = y ↔ y ∈ quadRegArgminSet Y gμ μ x`. -/
theorem quadRegMinimizer_eq_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) {x : E} (hx : x ∈ O_X) (hμ : 0 < μ) {y : F} :
    quadRegMinimizer Y gμ μ x = y ↔ y ∈ quadRegArgminSet Y gμ μ x := by
  have hmem := quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hx hμ
  exact ⟨fun h ↦ h ▸ hmem,
    (existsUnique_mem_quadRegArgminSet hY_ne hY_closed hgμ_cont hA hx hμ).unique hmem⟩

/-- Singleton identity `quadRegArgminSet Y gμ μ x = {quadRegMinimizer Y gμ μ x}`. -/
theorem quadRegArgminSet_eq_singleton {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) {x : E} (hx : x ∈ O_X) (hμ : 0 < μ) :
    quadRegArgminSet Y gμ μ x = {quadRegMinimizer Y gμ μ x} := by
  ext y; rw [mem_singleton_iff, eq_comm]
  exact (quadRegMinimizer_eq_iff hY_ne hY_closed hgμ_cont hA hx hμ).symm

/-- Value-attainment identity
`quadRegValueFun Y gμ μ x = quadRegObj gμ μ (WithLp.toLp 2 (x, quadRegMinimizer Y gμ μ x))`. -/
theorem quadRegValueFun_eq_quadRegObj_minimizer {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) {x : E} (hx : x ∈ O_X) (hμ : 0 < μ) :
    quadRegValueFun Y gμ μ x =
      quadRegObj gμ μ (WithLp.toLp 2 (x, quadRegMinimizer Y gμ μ x)) := by
  rw [quadRegValueFun_apply]
  exact bilevelValueFun_eq_of_mem_bilevelArgminSet
    (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hx hμ)

/-- Continuity of `quadRegMinimizer Y gμ μ` on open `O_X` for `μ > 0` when `F` is
finite-dimensional. -/
theorem continuousOn_quadRegMinimizer {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X)
    (hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hμ : 0 < μ) :
    ContinuousOn (quadRegMinimizer Y gμ μ) O_X := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt (tendsto_iff_seq_tendsto.2 fun x hx_lim ↦ ?_)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_lim.eventually (hO_X.mem_nhds hx₀))
  let x' : ℕ → E := fun k ↦ x (k + N)
  have hx'_lim : Tendsto x' atTop (𝓝 x₀) := hx_lim.comp (tendsto_add_atTop_nat N)
  have hx'_O : ∀ k, x' k ∈ O_X := fun k ↦ hN (k + N) (Nat.le_add_left N k)
  set K : Set E := insert x₀ (Set.range x')
  have hK_comp : IsCompact K := hx'_lim.isCompact_insert_range
  have hKO : K ⊆ O_X := insert_subset hx₀ (range_subset_iff.2 hx'_O)
  obtain ⟨m, hm⟩ := hA.bddBelow_on_isCompact hK_comp hKO hμ
  set y₀ := quadRegMinimizer Y gμ μ x₀
  have hy₀_mem := mem_quadRegArgminSet_iff.1
    (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hx₀ hμ)
  have hq_cont : ContinuousOn (quadRegObj gμ μ) (prodLpSet O_X Y) :=
    hgμ_cont.add (continuous_const.mul (continuous_prodLp_snd.norm.pow 2)).continuousOn
  have hup_cont : ContinuousOn (fun u ↦ quadRegObj gμ μ (WithLp.toLp 2 (u, y₀))) K :=
    hq_cont.comp (continuous_toLp_prod.comp (continuous_id.prodMk continuous_const)).continuousOn
      fun u hu ↦ mem_prodLpSet_iff.2 ⟨hKO hu, hy₀_mem.1⟩
  obtain ⟨u_max, _, hu_max⟩ := hK_comp.exists_isMaxOn (insert_nonempty _ _) hup_cont
  set M := quadRegObj gμ μ (WithLp.toLp 2 (u_max, y₀))
  let y' : ℕ → F := fun k ↦ quadRegMinimizer Y gμ μ (x' k)
  have hy'_mem : ∀ k, y' k ∈ Y ∧
      IsMinOn (fun y'' ↦ quadRegObj gμ μ (WithLp.toLp 2 (x' k, y''))) Y (y' k) := fun k ↦
    mem_quadRegArgminSet_iff.1 (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA (hx'_O k) hμ)
  set R : ℝ := Real.sqrt (max (2 * (M - m) / μ) 0)
  have hy'_cb : ∀ k, y' k ∈ closedBall (0 : F) R := fun k ↦ by
    rw [mem_closedBall, dist_zero_right]
    have hmin_le : quadRegObj gμ μ (WithLp.toLp 2 (x' k, y' k)) ≤ M :=
      ((hy'_mem k).2 hy₀_mem.1).trans (hu_max (subset_insert x₀ _ (mem_range_self k)))
    have hlo_k : m ≤ gμ μ (WithLp.toLp 2 (x' k, y' k)) :=
      hm (x' k) (subset_insert x₀ _ (mem_range_self k)) (y' k) (hy'_mem k).1
    have hsq_le : ‖y' k‖ ^ 2 ≤ max (2 * (M - m) / μ) 0 := by
      refine le_trans ?_ (le_max_left _ _); rw [le_div_iff₀ hμ]
      simp only [quadRegObj_apply, WithLp.toLp_snd] at hmin_le; linarith
    simpa only [Real.sqrt_sq (norm_nonneg _), R] using Real.sqrt_le_sqrt hsq_le
  refine (tendsto_add_atTop_iff_nat N).1 (tendsto_of_subseq_subseq fun ns hns ↦ ?_)
  obtain ⟨y_lim, _, ms, hms, hy_sub⟩ :=
    (isCompact_closedBall (0 : F) R).tendsto_subseq fun k ↦ hy'_cb (ns k)
  have hx_sub : Tendsto (fun k ↦ x' (ns (ms k))) atTop (𝓝 x₀) :=
    hx'_lim.comp (hns.comp hms).tendsto_atTop
  have hy_limY : y_lim ∈ Y :=
    hY_closed.mem_of_tendsto hy_sub (Eventually.of_forall fun k ↦ (hy'_mem (ns (ms k))).1)
  have hy_opt : y_lim ∈ quadRegArgminSet Y gμ μ x₀ := by
    refine mem_quadRegArgminSet_iff.2 ⟨hy_limY, fun z hz ↦ ?_⟩
    have hpair_cont : ContinuousOn (fun p : E × F ↦ quadRegObj gμ μ (WithLp.toLp 2 p))
        (O_X ×ˢ Y) :=
      hq_cont.comp continuous_toLp_prod.continuousOn
        fun p hp ↦ mem_prodLpSet_iff.2 ⟨hp.1, hp.2⟩
    have h1 := (hpair_cont (x₀, y_lim) ⟨hx₀, hy_limY⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx_sub.prodMk_nhds hy_sub,
        Eventually.of_forall fun k ↦ ⟨hx'_O (ns (ms k)), (hy'_mem (ns (ms k))).1⟩⟩)
    have h2 := (hpair_cont (x₀, z) ⟨hx₀, hz⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx_sub.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun k ↦ ⟨hx'_O (ns (ms k)), hz⟩⟩)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦ (hy'_mem (ns (ms k))).2 hz)
  have heq : y_lim = y₀ :=
    ((quadRegMinimizer_eq_iff hY_ne hY_closed hgμ_cont hA hx₀ hμ).2 hy_opt).symm
  exact ⟨ms, hms, heq ▸ hy_sub⟩

/-- Fréchet gradient of `quadRegValueFun Y gμ μ` at `x ∈ O_X` (`μ > 0`):
`HasGradientAt (quadRegValueFun Y gμ μ) (∇_x g_μ(x, S_μ(x))) x` in complete Hilbert `E` and
finite-dimensional `F`. -/
theorem hasGradientAt_quadRegValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {O_Y Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hgμ : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hμ : 0 < μ) {x : E} (hx : x ∈ O_X) :
    HasGradientAt (quadRegValueFun Y gμ μ)
      (gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', quadRegMinimizer Y gμ μ x))) x) x := by
  have hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y) :=
    hgμ.continuousOn.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  set xStar := quadRegMinimizer Y gμ μ
  let Φ : E → F → ℝ := fun u y ↦ quadRegObj gμ μ (WithLp.toLp 2 (u, y))
  let gx : E → F → E := fun u y ↦ (gradient (gμ μ) (WithLp.toLp 2 (u, y))).fst
  have hmin : ∀ᶠ u in 𝓝 x, xStar u ∈ Y ∧ IsMinOn (Φ u) Y (xStar u) :=
    Eventually.mono (hO_X.mem_nhds hx) fun u hu ↦
      mem_quadRegArgminSet_iff.1 (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hu hμ)
  have hx_cont : ContinuousAt xStar x :=
    (continuousOn_quadRegMinimizer hY_ne hY_closed hO_X hgμ_cont hA hμ x hx).continuousAt
      (hO_X.mem_nhds hx)
  have hg_slice : ∀ᶠ u in 𝓝 x, ∀ y ∈ Y, HasGradientAt (fun u' ↦ Φ u' y) (gx u y) u :=
    Eventually.mono (hO_X.mem_nhds hx) fun u hu y hy ↦ by
      have hg1 := hasGradientAt_slice_fst_of_contDiffOn hO_X hO_Y hgμ hu (hYO hy)
      rw [hasGradientAt_iff_hasFDerivAt_innerSL] at hg1 ⊢
      exact hg1.add_const ((μ / 2) * ‖y‖ ^ 2)
  have hgx_contOn : ContinuousOn (Function.uncurry gx) (O_X ×ˢ O_Y) :=
    (continuous_prodLp_fst.comp_continuousOn
      (continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ)).comp
      continuous_toLp_prod.continuousOn
      fun p (hp : p.1 ∈ O_X ∧ p.2 ∈ O_Y) ↦ mem_prodLpSet_iff.2 ⟨hp.1, hp.2⟩
  have hy₀_OY : xStar x ∈ O_Y :=
    hYO (mem_quadRegArgminSet_iff.1 (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hx hμ)).1
  have hgx_contAt : ContinuousAt (Function.uncurry gx) (x, xStar x) :=
    (hgx_contOn (x, xStar x) ⟨hx, hy₀_OY⟩).continuousAt ((hO_X.prod hO_Y).mem_nhds ⟨hx, hy₀_OY⟩)
  have hinf := hasGradientAt_inf_of_isMinOn hmin hx_cont hg_slice hgx_contAt
  have hev_eq : (fun u ↦ Φ u (xStar u)) =ᶠ[𝓝 x] quadRegValueFun Y gμ μ :=
    Eventually.mono (hO_X.mem_nhds hx) fun u hu ↦
      (quadRegValueFun_eq_quadRegObj_minimizer hY_ne hY_closed hgμ_cont hA hu hμ).symm
  have hgx_eq : gx x (xStar x) =
      gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', xStar x))) x :=
    (hasGradientAt_slice_fst_of_contDiffOn hO_X hO_Y hgμ hx hy₀_OY).gradient.symm
  rw [← hgx_eq]; exact hinf.congr_of_eventuallyEq hev_eq.symm

/-- Envelope gradient formula
`gradient (quadRegValueFun Y gμ μ) x = gradient (fun x' ↦ gμ μ (x', S_μ(x))) x`. -/
theorem gradient_quadRegValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {O_Y Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hgμ : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hμ : 0 < μ) {x : E} (hx : x ∈ O_X) :
    gradient (quadRegValueFun Y gμ μ) x =
      gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', quadRegMinimizer Y gμ μ x))) x :=
  (hasGradientAt_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO hgμ hA hμ hx).gradient

/-- Joint-gradient first-coordinate formula
`gradient (quadRegValueFun Y gμ μ) x = (gradient (gμ μ) (WithLp.toLp 2 (x, S_μ(x)))).fst`. -/
theorem gradient_quadRegValueFun_eq_fst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {O_Y Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hgμ : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hμ : 0 < μ) {x : E} (hx : x ∈ O_X) :
    gradient (quadRegValueFun Y gμ μ) x =
      (gradient (gμ μ) (WithLp.toLp 2 (x, quadRegMinimizer Y gμ μ x))).fst := by
  have hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y) :=
    hgμ.continuousOn.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  have hy_OY : quadRegMinimizer Y gμ μ x ∈ O_Y :=
    hYO (mem_quadRegArgminSet_iff.1 (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hx hμ)).1
  rw [gradient_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO hgμ hA hμ hx]
  exact (hasGradientAt_slice_fst_of_contDiffOn hO_X hO_Y hgμ hx hy_OY).gradient

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of `quadRegValueFun Y gμ μ` on `O_X` for
`μ > 0`. -/
theorem contDiffOn_quadRegValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {O_Y Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {μ : ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hgμ : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hμ : 0 < μ) :
    ContDiffOn ℝ 1 (quadRegValueFun Y gμ μ) O_X := by
  have hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y) :=
    hgμ.continuousOn.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  let g' : E → E := fun x ↦ (gradient (gμ μ) (WithLp.toLp 2 (x, quadRegMinimizer Y gμ μ x))).fst
  have hgrad : ∀ x ∈ O_X, HasGradientAt (quadRegValueFun Y gμ μ) (g' x) x := fun x hx ↦ by
    have h1 := hasGradientAt_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO hgμ hA hμ hx
    have h2 := gradient_quadRegValueFun_eq_fst hY_ne hY_closed hO_X hO_Y hYO hgμ hA hμ hx
    rwa [← gradient_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO hgμ hA hμ hx, h2] at h1
  have hmap : ContinuousOn (fun x : E ↦ WithLp.toLp 2 (x, quadRegMinimizer Y gμ μ x)) O_X :=
    continuous_toLp_prod.comp_continuousOn
      (continuousOn_id.prodMk (continuousOn_quadRegMinimizer hY_ne hY_closed hO_X hgμ_cont hA hμ))
  have hg'_cont : ContinuousOn g' O_X :=
    continuous_prodLp_fst.comp_continuousOn <|
      (continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ).comp hmap
        fun x hx ↦ mem_prodLpSet_iff.2
          ⟨hx, hYO (mem_quadRegArgminSet_iff.1
            (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hx hμ)).1⟩
  exact (contDiffOn_one_of_hasGradientAt hO_X hgrad hg'_cont).1

end QuadRegDifferentiability

/-! ### 4. Automatic Smoothed `ENNAMCQ` for Positive Relaxation Tolerance -/

section QuadRegENNAMCQ

private lemma inner_le_sub_of_convexOn_hasGradientAt {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {Y : Set F} {φ : F → ℝ} {y₀ y η : F}
    (hconv : ConvexOn ℝ Y φ) (hy₀ : y₀ ∈ Y) (hy : y ∈ Y) (hgrad : HasGradientAt φ η y₀) :
    ⟪η, y - y₀⟫_ℝ ≤ φ y - φ y₀ := by
  have hdir : VariationalAnalysis.HasRightDirDerivAt φ y₀ (y - y₀) ⟪η, y - y₀⟫_ℝ := by
    simpa [InnerProductSpace.toDual_apply_apply] using
      hasRightDirDerivAt_of_hasFDerivAt hgrad.hasFDerivAt (y - y₀)
  refine le_of_tendsto (VariationalAnalysis.hasRightDirDerivAt_iff.1 hdir) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hcomb : (1 - t) • y₀ + t • y = y₀ + t • (y - y₀) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hcvx := hconv.2 hy₀ hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 t)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hcvx; rw [div_le_iff₀ ht0]; linarith

/-- For every `ε > 0`, `μ > 0`, and `z₀ ∈ prodLpSet X Y`, the smoothed problem `(VFP_ε^μ)` with
`v_μ = quadRegValueFun Y gμ` automatically satisfies `SatisfiesSmoothedENNAMCQAt`. -/
theorem satisfiesSmoothedENNAMCQAt_quadRegValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {X O_X : Set E} {Y O_Y : Set F} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {ε μ : ℝ}
    (hY_closed : IsClosed Y) (hXO : X ⊆ O_X) (hYO : Y ⊆ O_Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hgμ : ContDiffOn ℝ 1 (gμ μ) (prodLpSet O_X O_Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ) (hε : 0 < ε) (hμ : 0 < μ)
    {z₀ : WithLp 2 (E × F)} (hz₀ : z₀ ∈ prodLpSet X Y) :
    SatisfiesSmoothedENNAMCQAt X Y gμ (quadRegValueFun Y gμ) ε μ z₀ := by
  rw [satisfiesSmoothedENNAMCQAt_iff]
  refine ⟨hz₀, ?_⟩
  rcases lt_or_ge (gμ μ z₀ - quadRegValueFun Y gμ μ z₀.fst) ε with hlt | hge
  · exact Or.inl hlt
  · refine Or.inr ⟨hge, fun hmem ↦ ?_⟩
    obtain ⟨hxX, hyY⟩ := mem_prodLpSet_iff.1 hz₀
    have hxO : z₀.fst ∈ O_X := hXO hxX
    have hY_ne : Y.Nonempty := ⟨z₀.snd, hyY⟩
    have hgμ_cont : ContinuousOn (gμ μ) (prodLpSet O_X Y) :=
      hgμ.continuousOn.mono fun z hz ↦
        mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
    set s := quadRegMinimizer Y gμ μ z₀.fst
    have hs_mem := mem_quadRegArgminSet_iff.1
      (quadRegMinimizer_mem hY_ne hY_closed hgμ_cont hA hxO hμ)
    have hv_eq := quadRegValueFun_eq_quadRegObj_minimizer hY_ne hY_closed hgμ_cont hA hxO hμ
    have hsnd_nc := (mem_convexNormalCone_prodLpSet_iff.1 hmem).2
    have hsnd_eq : (-(gradient (gμ μ) z₀ -
        WithLp.toLp 2 (gradient (quadRegValueFun Y gμ μ) z₀.fst, 0))).snd =
        -(gradient (gμ μ) z₀).snd := by simp
    rw [hsnd_eq] at hsnd_nc
    have hnc_ineq := (VariationalAnalysis.mem_convexNormalCone_iff.1 hsnd_nc).2 s hs_mem.1
    rw [inner_neg_left] at hnc_ineq
    have hgrad_y : HasGradientAt (fun y' ↦ gμ μ (WithLp.toLp 2 (z₀.fst, y')))
        (gradient (gμ μ) z₀).snd z₀.snd := by
      have h1 := hasGradientAt_slice_snd_of_contDiffOn hO_X hO_Y hgμ hxO (hYO hyY)
      simpa only [toLp_fst_snd] using h1
    have hsub := inner_le_sub_of_convexOn_hasGradientAt (hA.convexOn hxO hμ) hyY hs_mem.1 hgrad_y
    rw [toLp_fst_snd] at hsub
    simp only [quadRegObj_apply, WithLp.toLp_snd] at hv_eq
    have hpen_nn : 0 ≤ (μ / 2) * ‖s‖ ^ 2 := by positivity
    linarith

end QuadRegENNAMCQ

/-! ### 5. Value-Function Smooth Approximation and Sequential Minimizer Stability -/

section QuadRegSmoothApprox

private lemma tendsto_quadRegObj_of_uniform {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O_X K : Set E} {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hK_comp : IsCompact K) (hKO : K ⊆ O_X) (hg_cont : ContinuousOn g (prodLpSet O_X Y))
    (hunif : IsUniformSmoothApproxOn O_X Y g gμ) {x₀ : E} {y₀ : F} (hx₀ : x₀ ∈ O_X)
    (hy₀ : y₀ ∈ Y) {x : ℕ → E} {y : ℕ → F} {μ : ℕ → ℝ} (hxK : ∀ j, x j ∈ K) (hyY : ∀ j, y j ∈ Y)
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hμ_pos : ∀ j, 0 < μ j) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun j ↦ quadRegObj gμ (μ j) (WithLp.toLp 2 (x j, y j))) atTop
      (𝓝 (g (WithLp.toLp 2 (x₀, y₀)))) := by
  have herr : Tendsto (fun j ↦ gμ (μ j) (WithLp.toLp 2 (x j, y j)) -
      g (WithLp.toLp 2 (x j, y j))) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := isUniformSmoothApproxOn_iff.1 hunif K hK_comp hKO ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hμ.eventually (Iio_mem_nhds hδ_pos))
    exact ⟨N, fun j hj ↦ by
      simpa [Real.dist_eq] using hδ (μ j) ⟨hμ_pos j, hN j hj⟩ (x j) (hxK j) (y j) (hyY j)⟩
  have hg_lim : Tendsto (fun j ↦ g (WithLp.toLp 2 (x j, y j))) atTop
      (𝓝 (g (WithLp.toLp 2 (x₀, y₀)))) := by
    have hpair : ContinuousOn (fun p : E × F ↦ g (WithLp.toLp 2 p)) (O_X ×ˢ Y) :=
      hg_cont.comp continuous_toLp_prod.continuousOn
        fun p hp ↦ mem_prodLpSet_iff.2 ⟨hp.1, hp.2⟩
    exact (hpair (x₀, y₀) ⟨hx₀, hy₀⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hx.prodMk_nhds hy,
        Eventually.of_forall fun j ↦ ⟨hKO (hxK j), hyY j⟩⟩)
  have hpen : Tendsto (fun j ↦ (μ j / 2) * ‖y j‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hμ.div_const 2).mul (((continuous_norm.pow 2).tendsto y₀).comp hy)
  have hsum := (herr.add hg_lim).add hpen
  rw [zero_add, add_zero] at hsum; exact hsum.congr fun j ↦ by simp [quadRegObj_apply]

/-- Along any sequence `x k → x₀ ∈ O_X` and `0 < μ k → 0`, the regularized minimizer sequence
`k ↦ quadRegMinimizer Y gμ (μ k) (x k)` is bounded and every cluster point belongs to
`bilevelArgminSet Y g x₀`. -/
theorem isBounded_and_clusterPt_mem_bilevelArgminSet_quadRegMinimizer {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hO_X : IsOpen O_X)
    (hgμ_cont : ∀ μ > 0, ContinuousOn (gμ μ) (prodLpSet O_X Y))
    (hg_cont : ContinuousOn g (prodLpSet O_X Y))
    (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) {x : ℕ → E} {μ : ℕ → ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hμ_pos : ∀ k, 0 < μ k) (hμ : Tendsto μ atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range fun k ↦ quadRegMinimizer Y gμ (μ k) (x k)) ∧
      ∀ y₀, MapClusterPt y₀ atTop (fun k ↦ quadRegMinimizer Y gμ (μ k) (x k)) →
        y₀ ∈ bilevelArgminSet Y g x₀ := by
  set y : ℕ → F := fun k ↦ quadRegMinimizer Y gμ (μ k) (x k)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hx.eventually (hO_X.mem_nhds hx₀))
  let x' : ℕ → E := fun j ↦ x (j + N₀); let μ' : ℕ → ℝ := fun j ↦ μ (j + N₀)
  have hx'_lim : Tendsto x' atTop (𝓝 x₀) := hx.comp (tendsto_add_atTop_nat N₀)
  have hμ'_lim : Tendsto μ' atTop (𝓝 0) := hμ.comp (tendsto_add_atTop_nat N₀)
  have hμ'_pos : ∀ j, 0 < μ' j := fun j ↦ hμ_pos (j + N₀)
  have hx'_O : ∀ j, x' j ∈ O_X := fun j ↦ hN₀ (j + N₀) (Nat.le_add_left N₀ j)
  set K : Set E := insert x₀ (Set.range x')
  have hK_comp : IsCompact K := hx'_lim.isCompact_insert_range
  have hKO : K ⊆ O_X := insert_subset hx₀ (range_subset_iff.2 hx'_O)
  obtain ⟨⟨y_ref, hy_ref⟩, _⟩ := nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn
    hY_ne hY_closed (by rwa [← prodLpSet_apply]) hlb hx₀
  have hv₀_eq : bilevelValueFun Y g x₀ = g (WithLp.toLp 2 (x₀, y_ref)) :=
    bilevelValueFun_eq_of_mem_bilevelArgminSet hy_ref
  have hy_ref_mem := mem_bilevelArgminSet_iff.1 hy_ref
  have hy'_mem : ∀ j, y (j + N₀) ∈ Y ∧
      IsMinOn (fun y'' ↦ quadRegObj gμ (μ' j) (WithLp.toLp 2 (x' j, y''))) Y (y (j + N₀)) :=
    fun j ↦ mem_quadRegArgminSet_iff.1
      (quadRegMinimizer_mem hY_ne hY_closed (hgμ_cont (μ' j) (hμ'_pos j)) hA (hx'_O j) (hμ'_pos j))
  refine ⟨?_, fun y₀ hcl ↦ ?_⟩
  · have href_lim := tendsto_quadRegObj_of_uniform hK_comp hKO hg_cont hunif hx₀ hy_ref_mem.1
      (fun j ↦ subset_insert x₀ _ (mem_range_self j)) (fun _ ↦ hy_ref_mem.1)
      hx'_lim tendsto_const_nhds hμ'_pos hμ'_lim
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := isUniformSmoothApproxOn_iff.1 hunif K hK_comp hKO 1 zero_lt_one
    obtain ⟨V, hV, R, hR⟩ :=
      isLevelBoundedOn_iff_exists_norm_le.1 hlb x₀ (bilevelValueFun Y g x₀ + 2)
    have href_lt : g (WithLp.toLp 2 (x₀, y_ref)) < bilevelValueFun Y g x₀ + 1 := by
      linarith [hv₀_eq]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 <|
      ((hx'_lim.eventually hV).and
        (hμ'_lim.eventually (Iio_mem_nhds hδ₁_pos))).and
        (href_lim.eventually (Iio_mem_nhds href_lt))
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max R (∑ k ∈ Finset.range (N₀ + N₁), ‖y k‖), ?_⟩; rintro _ ⟨k, rfl⟩
    by_cases hk : N₀ + N₁ ≤ k
    · let j := k - N₀; have hj : N₁ ≤ j := Nat.le_sub_of_add_le' hk
      have hkj : j + N₀ = k := Nat.sub_add_cancel (by omega)
      obtain ⟨⟨hxj_V, hμj_lt⟩, href_j⟩ := hN₁ j hj
      have herr_j := (abs_lt.1 (hδ₁ (μ' j) ⟨hμ'_pos j, hμj_lt⟩ (x' j)
        (subset_insert x₀ _ (mem_range_self j)) (y (j + N₀)) (hy'_mem j).1)).1
      have hmin_j := (hy'_mem j).2 hy_ref_mem.1
      have hpen_nn : 0 ≤ (μ' j / 2) * ‖y (j + N₀)‖ ^ 2 := by
        have := hμ'_pos j; positivity
      change quadRegObj gμ (μ' j) (WithLp.toLp 2 (x' j, y (j + N₀))) ≤
        quadRegObj gμ (μ' j) (WithLp.toLp 2 (x' j, y_ref)) at hmin_j
      simp only [quadRegObj_apply, WithLp.toLp_snd] at hmin_j href_j
      have hg_le : g (WithLp.toLp 2 (x' j, y (j + N₀))) ≤ bilevelValueFun Y g x₀ + 2 := by
        linarith
      have hnorm_R : ‖y (j + N₀)‖ ≤ R := hR (x' j) hxj_V (y (j + N₀)) (hy'_mem j).1 hg_le
      rw [← hkj]; exact hnorm_R.trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f := fun i ↦ ‖y i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.2 (not_le.1 hk))).trans (le_max_right _ _)
  · obtain ⟨ns, hns, hy_ns⟩ := hcl.tendsto_subseq
    let mseq : ℕ → ℕ := fun m ↦ ns (m + N₀) - N₀
    have hm_add : ∀ m, mseq m + N₀ = ns (m + N₀) := fun m ↦
      Nat.sub_add_cancel ((Nat.le_add_left N₀ m).trans (hns.id_le _))
    have hy_m : Tendsto (fun m ↦ y (mseq m + N₀)) atTop (𝓝 y₀) :=
      (hy_ns.comp (tendsto_add_atTop_nat N₀)).congr fun m ↦ congrArg y (hm_add m).symm
    have hy₀Y : y₀ ∈ Y :=
      hY_closed.mem_of_tendsto hy_m (Eventually.of_forall fun m ↦ (hy'_mem (mseq m)).1)
    have hx_m : Tendsto (fun m ↦ x' (mseq m)) atTop (𝓝 x₀) :=
      (hx.comp (hns.tendsto_atTop.comp (tendsto_add_atTop_nat N₀))).congr fun m ↦
        congrArg x (hm_add m).symm
    have hμ_m : Tendsto (fun m ↦ μ' (mseq m)) atTop (𝓝 0) :=
      (hμ.comp (hns.tendsto_atTop.comp (tendsto_add_atTop_nat N₀))).congr fun m ↦
        congrArg μ (hm_add m).symm
    refine mem_bilevelArgminSet_iff.2 ⟨hy₀Y, fun z hz ↦ ?_⟩
    have hlim_lhs := tendsto_quadRegObj_of_uniform hK_comp hKO hg_cont hunif hx₀ hy₀Y
      (fun m ↦ subset_insert x₀ _ (mem_range_self (mseq m)))
      (fun m ↦ (hy'_mem (mseq m)).1) hx_m hy_m (fun m ↦ hμ'_pos (mseq m)) hμ_m
    have hlim_rhs := tendsto_quadRegObj_of_uniform hK_comp hKO hg_cont hunif hx₀ hz
      (fun m ↦ subset_insert x₀ _ (mem_range_self (mseq m)))
      (fun _ ↦ hz) hx_m tendsto_const_nhds (fun m ↦ hμ'_pos (mseq m)) hμ_m
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun m ↦ (hy'_mem (mseq m)).2 hz)

/-- Smooth approximation theorem for quadratic regularization: `quadRegValueFun Y gμ` is a smooth
approximation family of `bilevelValueFun Y g` on `O_X` (without assuming joint continuity of `gμ`
in `(x, y, μ)`). -/
theorem isSmoothApproxFamilyOn_quadRegValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {O_X : Set E} {O_Y Y : Set F} {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ}
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y)
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hA : SatisfiesQuadRegAssumption O_X Y gμ)
    (hlb : IsLevelBoundedOn Y g) (hunif : IsUniformSmoothApproxOn O_X Y g gμ) :
    IsSmoothApproxFamilyOn O_X (bilevelValueFun Y g) (quadRegValueFun Y gμ) := by
  have hgμ_cont : ∀ μ > 0, ContinuousOn (gμ μ) (prodLpSet O_X Y) := fun μ hμ ↦
    (hsm.contDiffOn hμ).continuousOn.mono fun z hz ↦
      mem_prodLpSet_iff.2 ⟨(mem_prodLpSet_iff.1 hz).1, hYO (mem_prodLpSet_iff.1 hz).2⟩
  refine isSmoothApproxFamilyOn_of_seq
    (fun μ hμ ↦ contDiffOn_quadRegValueFun hY_ne hY_closed hO_X hO_Y hYO (hsm.contDiffOn hμ) hA hμ)
    fun x₀ hx₀ x μ hx hμ_pos hμ ↦ ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hx.eventually (hO_X.mem_nhds hx₀))
  let x' : ℕ → E := fun j ↦ x (j + N₀); let μ' : ℕ → ℝ := fun j ↦ μ (j + N₀)
  have hx'_lim : Tendsto x' atTop (𝓝 x₀) := hx.comp (tendsto_add_atTop_nat N₀)
  have hμ'_lim : Tendsto μ' atTop (𝓝 0) := hμ.comp (tendsto_add_atTop_nat N₀)
  have hμ'_pos : ∀ j, 0 < μ' j := fun j ↦ hμ_pos (j + N₀)
  have hx'_O : ∀ j, x' j ∈ O_X := fun j ↦ hN₀ (j + N₀) (Nat.le_add_left N₀ j)
  set K : Set E := insert x₀ (Set.range x')
  have hK_comp : IsCompact K := hx'_lim.isCompact_insert_range
  have hKO : K ⊆ O_X := insert_subset hx₀ (range_subset_iff.2 hx'_O)
  obtain ⟨hbdd, hcl⟩ := isBounded_and_clusterPt_mem_bilevelArgminSet_quadRegMinimizer
    hY_ne hY_closed hO_X hgμ_cont hg_cont hA hlb hunif hx₀ hx'_lim hμ'_pos hμ'_lim
  refine (tendsto_add_atTop_iff_nat N₀).1 (tendsto_of_subseq_subseq fun ns hns ↦ ?_)
  obtain ⟨y₀, _, ms, hms, hy₀_lim⟩ := hbdd.isCompact_closure.tendsto_subseq
    fun k ↦ subset_closure (mem_range_self (ns k))
  have hy₀_opt : y₀ ∈ bilevelArgminSet Y g x₀ :=
    hcl y₀ (hy₀_lim.mapClusterPt.of_comp (hns.comp hms).tendsto_atTop)
  have hval_lim := tendsto_quadRegObj_of_uniform hK_comp hKO hg_cont hunif hx₀
    (mem_bilevelArgminSet_iff.1 hy₀_opt).1
    (fun k ↦ subset_insert x₀ _ (mem_range_self (ns (ms k))))
    (fun k ↦ (mem_quadRegArgminSet_iff.1 (quadRegMinimizer_mem hY_ne hY_closed
      (hgμ_cont _ (hμ'_pos _)) hA (hx'_O _) (hμ'_pos _))).1)
    (hx'_lim.comp (hns.comp hms).tendsto_atTop) hy₀_lim
    (fun k ↦ hμ'_pos (ns (ms k))) (hμ'_lim.comp (hns.comp hms).tendsto_atTop)
  rw [← bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀_opt] at hval_lim
  exact ⟨ms, hms, hval_lim.congr fun k ↦ (quadRegValueFun_eq_quadRegObj_minimizer hY_ne hY_closed
    (hgμ_cont _ (hμ'_pos _)) hA (hx'_O _) (hμ'_pos _)).symm⟩

end QuadRegSmoothApprox

end Papers.arxiv_2401_17852
