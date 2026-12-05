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

public import Papers.arxiv_2401_17852.EntropicCompactConcentration
public import Papers.arxiv_2401_17852.EntropicUnboundedSmooth

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gibbs Concentration and Uniform Gradient Bound for Unbounded Entropic Regularization

Section 4.2 Gibbs concentration outside the lower-level
solution set, dominating-function hypotheses, and uniform boundedness of smoothed gradients for
`entropicUnboundedValueFun`:

1. **Gibbs weight vanishing**:
   `tendsto_entropicUnboundedGibbs_zero_of_notMem_argminSet`, `HasGibbsDominatingOnClosed`, and
   `tendsto_setIntegral_entropicUnboundedGibbs_zero`.
2. **Gradient dominating condition and uniform gradient bound**:
   `HasGibbsGradDominatingOnClosed` and `isBounded_gradient_entropicUnboundedValueFun`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal Pointwise InnerProductSpace Gradient

namespace Papers.arxiv_2401_17852

private lemma gradient_slice_fst_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {O_X : Set E} {O_Y : Set F} {φ : WithLp 2 (E × F) → ℝ}
    (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y) (hcd : ContDiffOn ℝ 1 φ (prodLpSet O_X O_Y))
    {x : E} (hx : x ∈ O_X) {y : F} (hy : y ∈ O_Y) :
    gradient (fun x' ↦ φ (WithLp.toLp 2 (x', y))) x =
      (gradient φ (WithLp.toLp 2 (x, y))).fst :=
  (hasGradientAt_slice_fst_of_contDiffOn hO_X hO_Y hcd hx hy).gradient

private lemma exists_open_superset_isCompact_closure {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {S O : Set F} (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ Θ : Set F, IsOpen Θ ∧ S ⊆ Θ ∧ IsCompact (closure Θ) ∧ closure Θ ⊆ O := by
  have hex : ∀ y : S, ∃ r > 0, Metric.ball y.1 r ⊆ O :=
    fun y ↦ Metric.isOpen_iff.1 hO y.1 (hSO y.2)
  choose r hr_pos hr_sub using hex
  obtain ⟨t, ht_cov⟩ := (isCompact_iff_isCompact_univ.1 hS).elim_finite_subcover
    (fun y : S ↦ (Subtype.val : S → F) ⁻¹' Metric.ball y.1 (r y / 2))
    (fun y ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
    fun y _ ↦ mem_iUnion.2 ⟨y, Metric.mem_ball_self (half_pos (hr_pos y))⟩
  let Θ : Set F := ⋃ y ∈ t, Metric.ball y.1 (r y / 2)
  have hΘ_open : IsOpen Θ := isOpen_biUnion fun y _ ↦ Metric.isOpen_ball
  have hSΘ : S ⊆ Θ := fun y hy ↦ by
    obtain ⟨y₀, hy₀t, hy_ball⟩ := mem_iUnion₂.1 (ht_cov (mem_univ (⟨y, hy⟩ : S)))
    exact mem_iUnion₂.2 ⟨y₀, hy₀t, hy_ball⟩
  have hcl_sub : closure Θ ⊆ ⋃ y ∈ t, Metric.closedBall y.1 (r y / 2) :=
    (isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall).closure_subset_iff.2
      (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
  have hK_comp : IsCompact (⋃ y ∈ t, Metric.closedBall y.1 (r y / 2)) :=
    t.isCompact_biUnion fun y _ ↦ isCompact_closedBall y.1 (r y / 2)
  refine ⟨Θ, hΘ_open, hSΘ, hK_comp.of_isClosed_subset isClosed_closure hcl_sub, ?_⟩
  refine hcl_sub.trans (iUnion₂_subset fun y _ ↦ ?_)
  exact (Metric.closedBall_subset_ball (half_lt_self (hr_pos y))).trans (hr_sub y)

/-! ### 1. Gibbs Concentration and Dominating-Function Hypotheses -/

section UnboundedGibbsConcentration

/-- **Pointwise Gibbs vanishing outside `S(x₀)` for unbounded `Y`**:
under uniform level-boundedness `IsLevelBoundedOn Y g`, a compact exhaustion `IsCompactExhaustion Y
Yμ` with `HasFullMeasureSupport ν (Yμ μ)` (`ν (Yμ μ) ≠ ⊤`) and `SatisfiesControlledVolume ν Yμ`,
and uniform smooth approximation `gμ → g`, for every `x₀ ∈ O_X` and `y' ∈ Y \ bilevelArgminSet Y g
x₀`, `entropicUnboundedGibbs ν Yμ gμ μ x y' → 0` as `(x, μ) → (x₀, 0⁺)`. -/
theorem tendsto_entropicUnboundedGibbs_zero_of_notMem_argminSet {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X) {y' : F} (hy'Y : y' ∈ Y)
    (hy'_not : y' ∉ bilevelArgminSet Y g x₀) :
    Tendsto (fun p : E × ℝ ↦ entropicUnboundedGibbs ν Yμ gμ p.2 p.1 y')
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
  have hbdd₀ := bddBelow_image_of_nonempty_bilevelArgminSet
    (nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb hx₀).1
  have hv_lt : bilevelValueFun Y g x₀ < g (WithLp.toLp 2 (x₀, y')) := by
    refine lt_of_le_of_ne (bilevelValueFun_le_of_mem hbdd₀ hy'Y) fun heq ↦ hy'_not ?_
    exact (mem_bilevelArgminSet_iff_eq_bilevelValueFun hbdd₀).2 ⟨hy'Y, heq.symm⟩
  set c : ℝ := (-g (WithLp.toLp 2 (x₀, y')) + bilevelValueFun Y g x₀) / 2
  have hc_neg : c < 0 := by dsimp [c]; linarith
  have hv_sm := isSmoothApproxFamilyOn_entropicUnboundedValueFun
    hO_X hO_Y hY_ne hY_closed hYO hexh hYμ_supp hν hvol hsm hg_cont hunif hlb
  have hgμ_lim : Tendsto (fun p : E × ℝ ↦ gμ p.2 (WithLp.toLp 2 (p.1, y')))
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (g (WithLp.toLp 2 (x₀, y')))) := by
    have hmap : Tendsto (fun p : E × ℝ ↦ (WithLp.toLp 2 (p.1, y'), p.2))
        (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (WithLp.toLp 2 (x₀, y')) ×ˢ 𝓝[>] 0) :=
      (((continuous_toLp_prod.comp (continuous_id.prodMk continuous_const)).tendsto x₀).comp
        tendsto_fst).prodMk tendsto_snd
    exact (hsm.tendsto_prod
      (mem_prodLpSet_iff (z := WithLp.toLp 2 (x₀, y')).2 ⟨hx₀, hYO hy'Y⟩)).comp hmap
  have hdiff_lim : Tendsto (fun p : E × ℝ ↦
      -gμ p.2 (WithLp.toLp 2 (p.1, y')) + entropicUnboundedValueFun ν Yμ gμ p.2 p.1)
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 (-g (WithLp.toLp 2 (x₀, y')) + bilevelValueFun Y g x₀)) :=
    hgμ_lim.neg.add (hv_sm.tendsto_prod hx₀)
  have hexp_lim : Tendsto (fun p : E × ℝ ↦ Real.exp (c / p.2)) (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun μ : ℝ ↦ μ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hmul : Tendsto (fun μ : ℝ ↦ c / μ) (𝓝[>] 0) atBot := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop_of_neg hc_neg hinv
    exact (Real.tendsto_exp_atBot.comp hmul).comp tendsto_snd
  refine squeeze_zero' ?_ ?_ hexp_lim
  · filter_upwards [tendsto_fst.eventually (hO_X.mem_nhds hx₀),
      tendsto_snd.eventually self_mem_nhdsWithin] with p hx hμ
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ p.2 (WithLp.toLp 2 (p.1, y))) (Yμ p.2) :=
      (hsm.contDiffOn hμ).continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx, hYO (hexh.2.1 p.2 hμ hy)⟩
    exact entropicCompactGibbs_nonneg (hexh.1 p.2 hμ) (hYμ_supp p.2 hμ).measure_pos
      (hν p.2 hμ) hμ hgμ_slice y'
  · filter_upwards [tendsto_fst.eventually (hO_X.mem_nhds hx₀),
      tendsto_snd.eventually self_mem_nhdsWithin,
      hdiff_lim.eventually (Iio_mem_nhds (show -g (WithLp.toLp 2 (x₀, y')) +
        bilevelValueFun Y g x₀ < c by dsimp [c]; linarith))] with p hx hμ hlt
    have hgμ_slice : ContinuousOn (fun y : F ↦ gμ p.2 (WithLp.toLp 2 (p.1, y))) (Yμ p.2) :=
      (hsm.contDiffOn hμ).continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hx, hYO (hexh.2.1 p.2 hμ hy)⟩
    rw [entropicUnboundedGibbs_apply,
      entropicCompactGibbs_eq_exp_sub (hexh.1 p.2 hμ) (hYμ_supp p.2 hμ).measure_pos
        (hν p.2 hμ) hμ hgμ_slice y', Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.2 hμ.le)
    simpa [div_eq_inv_mul] using hmul

/-- **Gibbs dominating-function assumption**: at `x₀ ∈ O_X`,
every closed subset `Z ⊆ Y \ bilevelArgminSet Y g x₀` admits a `ν`-integrable function `h : F → ℝ`
(`IntegrableOn h Z ν`) dominating `entropicUnboundedGibbs ν Yμ gμ μ x y` for all `y ∈ Z` and all
`(x, μ)` in a neighborhood of `(x₀, 0⁺)`. -/
def HasGibbsDominatingOnClosed {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [MeasurableSpace F] (ν : Measure F) (Y : Set F) (Yμ : ℝ → Set F)
    (g : WithLp 2 (E × F) → ℝ) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (x₀ : E) : Prop :=
  ∀ Z : Set F, IsClosed Z → Z ⊆ Y \ bilevelArgminSet Y g x₀ →
    ∃ h : F → ℝ, IntegrableOn h Z ν ∧
      ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] 0, ∀ y ∈ Z,
        entropicUnboundedGibbs ν Yμ gμ p.2 p.1 y ≤ h y

@[grind =] theorem hasGibbsDominatingOnClosed_iff {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [MeasurableSpace F] {ν : Measure F}
    {Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} {x₀ : E} :
    HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀ ↔
      ∀ Z : Set F, IsClosed Z → Z ⊆ Y \ bilevelArgminSet Y g x₀ →
        ∃ h : F → ℝ, IntegrableOn h Z ν ∧
          ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] 0, ∀ y ∈ Z,
            entropicUnboundedGibbs ν Yμ gμ p.2 p.1 y ≤ h y := Iff.rfl

/-- **Integrated Gibbs vanishing outside `S(x₀)` for unbounded `Y`**:
under `HasGibbsDominatingOnClosed`, for any closed subset `Z ⊆ Y \ bilevelArgminSet Y g x₀`,
`∫ y in Z, entropicUnboundedGibbs ν Yμ gμ μ x y ∂ν → 0` as `(x, μ) → (x₀, 0⁺)`. -/
theorem tendsto_setIntegral_entropicUnboundedGibbs_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X : Set E}
    {O_Y Y Z : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hdom : HasGibbsDominatingOnClosed ν Y Yμ g gμ x₀)
    (hZ_closed : IsClosed Z) (hZ_sub : Z ⊆ Y \ bilevelArgminSet Y g x₀) :
    Tendsto (fun p : E × ℝ ↦ ∫ y in Z, entropicUnboundedGibbs ν Yμ gμ p.2 p.1 y ∂ν)
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
  rcases Z.eq_empty_or_nonempty with rfl | _
  · simp
  obtain ⟨h, hh_int, hh_ev⟩ := hdom Z hZ_closed hZ_sub
  have hZY : Z ⊆ Y := hZ_sub.trans sdiff_subset
  have hZ_meas : MeasurableSet Z := hZ_closed.measurableSet
  refine Filter.tendsto_iff_seq_tendsto.2 fun p hp ↦ ?_
  obtain ⟨hx_lim, hμ_within⟩ := Filter.tendsto_prod_iff'.1 hp
  obtain ⟨hμ_lim, hμ_pos_ev⟩ := tendsto_nhdsWithin_iff.1 hμ_within
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    ((hx_lim.eventually (hO_X.mem_nhds hx₀)).and hμ_pos_ev).and (hp.eventually hh_ev)
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  let xs : ℕ → E := fun k ↦ (p (k + N)).1
  let μs : ℕ → ℝ := fun k ↦ (p (k + N)).2
  have hxs_lim : Tendsto xs atTop (𝓝 x₀) := hx_lim.comp (tendsto_add_atTop_nat N)
  have hμs_lim : Tendsto μs atTop (𝓝 0) := hμ_lim.comp (tendsto_add_atTop_nat N)
  have hxs_O : ∀ k, xs k ∈ O_X := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1.1
  have hμs_pos : ∀ k, 0 < μs k := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1.2
  have hdom_k : ∀ k, ∀ y ∈ Z, entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y ≤ h y :=
    fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
  have hmeas : ∀ k,
      AEStronglyMeasurable (fun y ↦ entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y)
        (ν.restrict Z) := fun k ↦ by
    have hgμ_sliceZ : ContinuousOn (fun y : F ↦ gμ (μs k) (WithLp.toLp 2 (xs k, y))) Z :=
      (hsm.contDiffOn (hμs_pos k)).continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxs_O k, hYO (hZY hy)⟩
    have hcont : ContinuousOn (fun y ↦ entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y) Z :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hgμ_sliceZ)).div_const _
    exact hcont.aestronglyMeasurable hZ_meas
  have hbd : ∀ k, ∀ᵐ y ∂(ν.restrict Z),
      ‖entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y‖ ≤ h y := fun k ↦
    (ae_restrict_iff' hZ_meas).2 (Eventually.of_forall fun y hyZ ↦ by
      have hgμ_sliceY : ContinuousOn (fun y' : F ↦ gμ (μs k) (WithLp.toLp 2 (xs k, y')))
          (Yμ (μs k)) :=
        (hsm.contDiffOn (hμs_pos k)).continuousOn.comp
          (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun y' hy' ↦ mem_prodLpSet_iff.2 ⟨hxs_O k, hYO (hexh.2.1 (μs k) (hμs_pos k) hy')⟩
      have hnn := entropicCompactGibbs_nonneg (hexh.1 (μs k) (hμs_pos k))
        (hYμ_supp (μs k) (hμs_pos k)).measure_pos (hν (μs k) (hμs_pos k)) (hμs_pos k)
        hgμ_sliceY y
      rw [entropicUnboundedGibbs_apply, Real.norm_of_nonneg hnn]
      exact hdom_k k y hyZ)
  have hpt : ∀ᵐ y ∂(ν.restrict Z),
      Tendsto (fun k ↦ entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y) atTop (𝓝 0) :=
    (ae_restrict_iff' hZ_meas).2 (Eventually.of_forall fun y hyZ ↦
      (tendsto_entropicUnboundedGibbs_zero_of_notMem_argminSet hO_X hO_Y hY_ne hY_closed hYO
        hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀ (hZY hyZ) (hZ_sub hyZ).2).comp
        (hxs_lim.prodMk (tendsto_nhdsWithin_iff.2 ⟨hμs_lim, Eventually.of_forall hμs_pos⟩)))
  simpa using MeasureTheory.tendsto_integral_of_dominated_convergence h hmeas hh_int hbd hpt

/-- **Gradient-weighted Gibbs dominating-function assumption**: at `x₀ ∈ O_X`, every closed subset
`Z ⊆ Y \ bilevelArgminSet Y g x₀` admits a `ν`-integrable function `H : F → ℝ`
(`IntegrableOn H Z ν`) dominating
`entropicUnboundedGibbs ν Yμ gμ μ x y * ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖`
for all `y ∈ Z` and all `(x, μ)` in a neighborhood of `(x₀, 0⁺)`. -/
def HasGibbsGradDominatingOnClosed {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] (ν : Measure F) (Y : Set F) (Yμ : ℝ → Set F)
    (g : WithLp 2 (E × F) → ℝ) (gμ : ℝ → WithLp 2 (E × F) → ℝ) (x₀ : E) : Prop :=
  ∀ Z : Set F, IsClosed Z → Z ⊆ Y \ bilevelArgminSet Y g x₀ →
    ∃ H : F → ℝ, IntegrableOn H Z ν ∧
      ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] 0, ∀ y ∈ Z,
        entropicUnboundedGibbs ν Yμ gμ p.2 p.1 y *
          ‖(gradient (gμ p.2) (WithLp.toLp 2 (p.1, y))).fst‖ ≤ H y

@[grind =] theorem hasGibbsGradDominatingOnClosed_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] {ν : Measure F} {Y : Set F} {Yμ : ℝ → Set F}
    {g : WithLp 2 (E × F) → ℝ} {gμ : ℝ → WithLp 2 (E × F) → ℝ} {x₀ : E} :
    HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀ ↔
      ∀ Z : Set F, IsClosed Z → Z ⊆ Y \ bilevelArgminSet Y g x₀ →
        ∃ H : F → ℝ, IntegrableOn H Z ν ∧
          ∀ᶠ p : E × ℝ in 𝓝 x₀ ×ˢ 𝓝[>] 0, ∀ y ∈ Z,
            entropicUnboundedGibbs ν Yμ gμ p.2 p.1 y *
              ‖(gradient (gμ p.2) (WithLp.toLp 2 (p.1, y))).fst‖ ≤ H y := Iff.rfl

/-- Integrated gradient-weighted Gibbs vanishing outside `S(x₀)` for unbounded `Y`. -/
theorem tendsto_setIntegral_entropicUnboundedGibbs_grad_zero {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E}
    {O_Y Y Z : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hvol : SatisfiesControlledVolume ν Yμ)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hunif : IsUniformSmoothApproxOn O_X Y g gμ)
    (hlb : IsLevelBoundedOn Y g) {x₀ : E} (hx₀ : x₀ ∈ O_X)
    (hΩ : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω) (hΩ_sub : Ω ⊆ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (husc : IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y))
    (hlip_x : ∀ x ∈ Ω, ∀ y ∈ Y,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x)
    (hgrad_dom : HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀)
    (hZ_closed : IsClosed Z) (hZ_sub : Z ⊆ Y \ bilevelArgminSet Y g x₀) :
    Tendsto (fun p : E × ℝ ↦
        ∫ y in Z, entropicUnboundedGibbs ν Yμ gμ p.2 p.1 y *
          ‖(gradient (gμ p.2) (WithLp.toLp 2 (p.1, y))).fst‖ ∂ν)
      (𝓝 x₀ ×ˢ 𝓝[>] 0) (𝓝 0) := by
  rcases Z.eq_empty_or_nonempty with rfl | _
  · simp
  obtain ⟨H, hH_int, hH_ev⟩ := hgrad_dom Z hZ_closed hZ_sub
  have hZY : Z ⊆ Y := hZ_sub.trans sdiff_subset
  have hZ_meas : MeasurableSet Z := hZ_closed.measurableSet
  obtain ⟨r₁, hr₁_pos, δ₁, hδ₁_pos, hunif1⟩ := hgrad_unif 1 zero_lt_one
  refine Filter.tendsto_iff_seq_tendsto.2 fun p hp ↦ ?_
  obtain ⟨hx_lim, hμ_within⟩ := Filter.tendsto_prod_iff'.1 hp
  obtain ⟨hμ_lim, hμ_pos_ev⟩ := tendsto_nhdsWithin_iff.1 hμ_within
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (((hx_lim.eventually (hΩ.mem_nhds hx₀Ω)).and hμ_pos_ev).and (hp.eventually hH_ev))
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  let xs : ℕ → E := fun k ↦ (p (k + N)).1
  let μs : ℕ → ℝ := fun k ↦ (p (k + N)).2
  have hxs_lim : Tendsto xs atTop (𝓝 x₀) := hx_lim.comp (tendsto_add_atTop_nat N)
  have hμs_lim : Tendsto μs atTop (𝓝 0) := hμ_lim.comp (tendsto_add_atTop_nat N)
  have hxs_Ω : ∀ k, xs k ∈ Ω := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1.1
  have hμs_pos : ∀ k, 0 < μs k := fun k ↦ (hN (k + N) (Nat.le_add_left N k)).1.2
  have hH_k : ∀ k, ∀ y ∈ Z,
      entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y *
        ‖(gradient (gμ (μs k)) (WithLp.toLp 2 (xs k, y))).fst‖ ≤ H y :=
    fun k ↦ (hN (k + N) (Nat.le_add_left N k)).2
  have hmeas : ∀ k,
      AEStronglyMeasurable (fun y ↦
        entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y *
          ‖(gradient (gμ (μs k)) (WithLp.toLp 2 (xs k, y))).fst‖) (ν.restrict Z) := fun k ↦ by
    have hgμ_cd := hsm.contDiffOn (hμs_pos k)
    have hgrad_cont : ContinuousOn (gradient (gμ (μs k))) (prodLpSet O_X O_Y) :=
      continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ_cd
    have hgμ_sliceZ : ContinuousOn (fun y : F ↦ gμ (μs k) (WithLp.toLp 2 (xs k, y))) Z :=
      hgμ_cd.continuousOn.comp
        (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hΩ_sub (hxs_Ω k), hYO (hZY hy)⟩
    have hα_cont : ContinuousOn (fun y ↦ entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y) Z :=
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hgμ_sliceZ)).div_const _
    have hg_norm_cont : ContinuousOn (fun y ↦
        ‖(gradient (gμ (μs k)) (WithLp.toLp 2 (xs k, y))).fst‖) Z :=
      (continuous_prodLp_fst.comp_continuousOn <|
        hgrad_cont.comp (continuous_toLp_prod.comp
          (continuous_const.prodMk continuous_id)).continuousOn
          fun y hy ↦ mem_prodLpSet_iff.2 ⟨hΩ_sub (hxs_Ω k), hYO (hZY hy)⟩).norm
    exact (hα_cont.mul hg_norm_cont).aestronglyMeasurable hZ_meas
  have hbd : ∀ k, ∀ᵐ y ∂(ν.restrict Z),
      ‖entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y *
        ‖(gradient (gμ (μs k)) (WithLp.toLp 2 (xs k, y))).fst‖‖ ≤ H y := fun k ↦
    (ae_restrict_iff' hZ_meas).2 (Eventually.of_forall fun y hyZ ↦ by
      have hgμ_sliceY : ContinuousOn (fun y' : F ↦ gμ (μs k) (WithLp.toLp 2 (xs k, y')))
          (Yμ (μs k)) :=
        (hsm.contDiffOn (hμs_pos k)).continuousOn.comp
          (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun y' hy' ↦ mem_prodLpSet_iff.2
            ⟨hΩ_sub (hxs_Ω k), hYO (hexh.2.1 (μs k) (hμs_pos k) hy')⟩
      have hnn := entropicCompactGibbs_nonneg (hexh.1 (μs k) (hμs_pos k))
        (hYμ_supp (μs k) (hμs_pos k)).measure_pos (hν (μs k) (hμs_pos k)) (hμs_pos k)
        hgμ_sliceY y
      rw [entropicUnboundedGibbs_apply, Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _))]
      exact hH_k k y hyZ)
  have hpt : ∀ᵐ y ∂(ν.restrict Z),
      Tendsto (fun k ↦
        entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y *
          ‖(gradient (gμ (μs k)) (WithLp.toLp 2 (xs k, y))).fst‖) atTop (𝓝 0) :=
    (ae_restrict_iff' hZ_meas).2 (Eventually.of_forall fun y hyZ ↦ by
      obtain ⟨rΩ, hrΩ_pos, hrΩ_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀Ω
      let r_y : ℝ := min (rΩ / 2) (r₁ / 2)
      have hr_y_pos : 0 < r_y := lt_min (half_pos hrΩ_pos) (half_pos hr₁_pos)
      let K_y : Set E := Metric.closedBall x₀ r_y
      have hKy_Ω : K_y ⊆ Ω := (Metric.closedBall_subset_ball
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrΩ_pos))).trans hrΩ_sub
      have hKy_ball₁ : K_y ⊆ Metric.ball x₀ r₁ := Metric.closedBall_subset_ball
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₁_pos))
      have hUy_bdd : Bornology.IsBounded
          (⋃ p ∈ K_y ×ˢ ({y} : Set F), partialClarkeGradX g p.1 p.2) := by
        refine isBounded_biUnion_of_isSetUpperSemicontinuousOn husc
          (prod_mono hKy_Ω (singleton_subset_iff.2 (hZY hyZ)))
          ((isCompact_closedBall x₀ r_y).prod isCompact_singleton) fun p hp ↦ ?_
        obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1
          (hlip_x p.1 (hKy_Ω hp.1) p.2 (hZY (hp.2 ▸ hyZ)))
        rw [Set.ext fun _ ↦ mem_partialClarkeGradX_iff]
        exact hL.isCompact_clarkeGradSubdiff.isBounded
      obtain ⟨M₀, hM₀⟩ := hUy_bdd.subset_closedBall 0
      set M : ℝ := max M₀ 0
      have hα_lim : Tendsto (fun k ↦ entropicUnboundedGibbs ν Yμ gμ (μs k) (xs k) y)
          atTop (𝓝 0) :=
        (tendsto_entropicUnboundedGibbs_zero_of_notMem_argminSet hO_X hO_Y hY_ne hY_closed hYO
          hexh hYμ_supp hν hvol hsm hg_cont hunif hlb hx₀ (hZY hyZ) (hZ_sub hyZ).2).comp
          (hxs_lim.prodMk (tendsto_nhdsWithin_iff.2 ⟨hμs_lim, Eventually.of_forall hμs_pos⟩))
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 <|
        (hxs_lim.eventually (Metric.ball_mem_nhds x₀ hr_y_pos)).and
          (hμs_lim.eventually (Iio_mem_nhds hδ₁_pos))
      have hgrad_bd : ∀ k ≥ K₀,
          ‖(gradient (gμ (μs k)) (WithLp.toLp 2 (xs k, y))).fst‖ ≤ M + 1 := fun k hk ↦ by
        rw [← gradient_slice_fst_eq hO_X hO_Y (hsm.contDiffOn (hμs_pos k))
          (hΩ_sub (hxs_Ω k)) (hYO (hZY hyZ))]
        have hxk_Ky : xs k ∈ K_y := Metric.mem_closedBall.2 (hK₀ k hk).1.le
        obtain ⟨ξ, hξ, hd⟩ :=
          hunif1 (xs k) (hKy_ball₁ hxk_Ky) (μs k) ⟨hμs_pos k, (hK₀ k hk).2⟩ y (hZY hyZ)
        rw [dist_eq_norm] at hd
        have hξ_le : ‖ξ‖ ≤ M := by
          have h1 := hM₀ (mem_iUnion₂.2 ⟨(xs k, y), ⟨hxk_Ky, mem_singleton y⟩, hξ⟩)
          rw [Metric.mem_closedBall, dist_zero_right] at h1
          exact h1.trans (le_max_left _ _)
        calc ‖gradient (fun x' ↦ gμ (μs k) (WithLp.toLp 2 (x', y))) (xs k)‖
            = ‖(gradient (fun x' ↦ gμ (μs k) (WithLp.toLp 2 (x', y))) (xs k) - ξ) + ξ‖ := by
                abel_nf
          _ ≤ ‖gradient (fun x' ↦ gμ (μs k) (WithLp.toLp 2 (x', y))) (xs k) - ξ‖ + ‖ξ‖ :=
                norm_add_le _ _
          _ ≤ 1 + M := add_le_add hd.le hξ_le
          _ = M + 1 := add_comm _ _
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.2 ⟨K₀, fun k hk ↦ ?_⟩)
        (by simpa using hα_lim.mul_const (M + 1))
      have hgμ_sliceY : ContinuousOn (fun y' : F ↦ gμ (μs k) (WithLp.toLp 2 (xs k, y')))
          (Yμ (μs k)) :=
        (hsm.contDiffOn (hμs_pos k)).continuousOn.comp
          (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun y' hy' ↦ mem_prodLpSet_iff.2
            ⟨hΩ_sub (hxs_Ω k), hYO (hexh.2.1 (μs k) (hμs_pos k) hy')⟩
      have hnn := entropicCompactGibbs_nonneg (hexh.1 (μs k) (hμs_pos k))
        (hYμ_supp (μs k) (hμs_pos k)).measure_pos (hν (μs k) (hμs_pos k)) (hμs_pos k)
        hgμ_sliceY y
      rw [entropicUnboundedGibbs_apply, Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _))]
      simpa using mul_le_mul_of_nonneg_left (hgrad_bd k hk) hnn)
  simpa using MeasureTheory.tendsto_integral_of_dominated_convergence H hmeas hH_int hbd hpt

end UnboundedGibbsConcentration

/-! ### 2. Uniform Gradient Boundedness -/

section UnboundedGradientBounded

/-- **Uniform gradient boundedness for unbounded `Y`**:
under `HasGibbsGradDominatingOnClosed`, `IsUniformPartialGradConsistentAt`, and upper
semicontinuity of `partialClarkeGradX g` on `Ω ×ˢ Y`, there exists `δ' > 0` with
`closedBall x₀ δ' ⊆ O_X` such that
`{gradient (entropicUnboundedValueFun ν Yμ gμ μ) x | x ∈ closedBall x₀ δ', μ ∈ Ioo 0 δ'}`
is bounded. -/
theorem isBounded_gradient_entropicUnboundedValueFun {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {O_X Ω : Set E}
    {O_Y Y : Set F} {Yμ : ℝ → Set F} {g : WithLp 2 (E × F) → ℝ}
    {gμ : ℝ → WithLp 2 (E × F) → ℝ} (hO_X : IsOpen O_X) (hO_Y : IsOpen O_Y)
    (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) (hYO : Y ⊆ O_Y)
    (hexh : IsCompactExhaustion Y Yμ)
    (hYμ_supp : ∀ μ > 0, HasFullMeasureSupport ν (Yμ μ)) (hν : ∀ μ > 0, ν (Yμ μ) ≠ ⊤)
    (hsm : IsSmoothApproxFamilyOn (prodLpSet O_X O_Y) g gμ)
    (hg_cont : ContinuousOn g (prodLpSet O_X Y)) (hlb : IsLevelBoundedOn Y g)
    {x₀ : E} (hx₀ : x₀ ∈ O_X) (hΩ : IsOpen Ω) (hx₀Ω : x₀ ∈ Ω) (hΩ_sub : Ω ⊆ O_X)
    (hgrad_unif : IsUniformPartialGradConsistentAt Y g gμ x₀)
    (husc : IsSetUpperSemicontinuousOn (fun p : E × F ↦ partialClarkeGradX g p.1 p.2) (Ω ×ˢ Y))
    (hlip_x : ∀ x ∈ Ω, ∀ y ∈ Y,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x' ↦ g (WithLp.toLp 2 (x', y))) x)
    (hgrad_dom : HasGibbsGradDominatingOnClosed ν Y Yμ g gμ x₀) :
    ∃ δ' > 0, Metric.closedBall x₀ δ' ⊆ O_X ∧
      Bornology.IsBounded
        {v : E | ∃ x ∈ Metric.closedBall x₀ δ', ∃ μ ∈ Ioo 0 δ',
          v = gradient (entropicUnboundedValueFun ν Yμ gμ μ) x} := by
  obtain ⟨_, hS₀_comp⟩ :=
    nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb hx₀
  have hS₀_OY : bilevelArgminSet Y g x₀ ⊆ O_Y :=
    fun _ hy ↦ hYO (bilevelArgminSet_subset _ _ _ hy)
  obtain ⟨Θ, hΘ_open, hS₀Θ, hclΘ_comp, hclΘ_OY⟩ :=
    exists_open_superset_isCompact_closure hS₀_comp hO_Y hS₀_OY
  let Z : Set F := Y \ Θ
  have hZ_closed : IsClosed Z := hY_closed.sdiff hΘ_open
  have hZ_sub : Z ⊆ Y \ bilevelArgminSet Y g x₀ := Set.sdiff_subset_sdiff_right hS₀Θ
  obtain ⟨H, hH_int, hH_ev⟩ := hgrad_dom Z hZ_closed hZ_sub
  obtain ⟨U_H, hU_H, V_H, hV_H, hH_ub⟩ := eventually_prod_iff.1 hH_ev
  obtain ⟨r_H, hr_H_pos, hr_H_sub⟩ := Metric.mem_nhds_iff.1 hU_H
  obtain ⟨δ_H, hδ_H_pos, hδ_H_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hV_H
  obtain ⟨rΩ, hrΩ_pos, hrΩ_sub⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀Ω
  obtain ⟨r₁, hr₁_pos, δ₁, hδ₁_pos, hunif1⟩ := hgrad_unif 1 zero_lt_one
  let δ' : ℝ := min (rΩ / 2) (min (r₁ / 2) (min (r_H / 2) (min δ₁ δ_H)))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hrΩ_pos)
    (lt_min (half_pos hr₁_pos) (lt_min (half_pos hr_H_pos) (lt_min hδ₁_pos hδ_H_pos)))
  let K₀ : Set E := Metric.closedBall x₀ δ'
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall x₀ δ'
  have hK₀_Ω : K₀ ⊆ Ω := (Metric.closedBall_subset_ball
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrΩ_pos))).trans hrΩ_sub
  have hK₀_O : K₀ ⊆ O_X := hK₀_Ω.trans hΩ_sub
  have hK₀_ball₁ : K₀ ⊆ Metric.ball x₀ r₁ := Metric.closedBall_subset_ball
    (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr₁_pos))
  have hK₀_ballH : K₀ ⊆ Metric.ball x₀ r_H := Metric.closedBall_subset_ball
    (lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (half_lt_self hr_H_pos))
  let K_Y : Set F := closure Θ ∩ Y
  have hKY_comp : IsCompact K_Y := hclΘ_comp.inter_right hY_closed
  have hKY_OY : K_Y ⊆ O_Y := inter_subset_left.trans hclΘ_OY
  have hKY_Y : K_Y ⊆ Y := inter_subset_right
  have hU_bdd : Bornology.IsBounded (⋃ p ∈ K₀ ×ˢ K_Y, partialClarkeGradX g p.1 p.2) := by
    refine isBounded_biUnion_of_isSetUpperSemicontinuousOn husc
      (prod_mono hK₀_Ω hKY_Y) (hK₀_comp.prod hKY_comp) fun p hp ↦ ?_
    obtain ⟨L, hL⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.1
      (hlip_x p.1 (hK₀_Ω hp.1) p.2 (hKY_Y hp.2))
    rw [Set.ext fun _ ↦ mem_partialClarkeGradX_iff]
    exact hL.isCompact_clarkeGradSubdiff.isBounded
  obtain ⟨M₀, hM₀⟩ := hU_bdd.subset_closedBall 0
  set M : ℝ := max M₀ 0
  have hgrad_bd : ∀ x ∈ K₀, ∀ μ ∈ Ioo 0 δ', ∀ y ∈ K_Y,
      ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ≤ M + 1 := by
    intro x hx μ hμ y hy
    have hμ1 : μ ∈ Ioo 0 δ₁ := ⟨hμ.1, hμ.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))⟩
    rw [← gradient_slice_fst_eq hO_X hO_Y (hsm.contDiffOn hμ.1) (hK₀_O hx) (hKY_OY hy)]
    obtain ⟨ξ, hξ, hd⟩ := hunif1 x (hK₀_ball₁ hx) μ hμ1 y hy.2
    rw [dist_eq_norm] at hd
    have hξ_le : ‖ξ‖ ≤ M := by
      have h1 := hM₀ (mem_iUnion₂.2 ⟨(x, y), ⟨hx, hy⟩, hξ⟩)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    calc ‖gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x‖
        = ‖(gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x - ξ) + ξ‖ := by abel_nf
      _ ≤ ‖gradient (fun x' ↦ gμ μ (WithLp.toLp 2 (x', y))) x - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ 1 + M := add_le_add hd.le hξ_le
      _ = M + 1 := add_comm _ _
  refine ⟨δ', hδ'_pos, hK₀_O, Metric.isBounded_iff_subset_closedBall 0 |>.2
    ⟨(M + 1) + ∫ y in Z, H y ∂ν, ?_⟩⟩
  rintro _ ⟨x, hx, μ, hμ, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hxO : x ∈ O_X := hK₀_O hx
  have hgμ_cd := hsm.contDiffOn hμ.1
  have hYμ_comp : IsCompact (Yμ μ) := hexh.1 μ hμ.1
  have hYμ_sub : Yμ μ ⊆ Y := hexh.2.1 μ hμ.1
  have hYμ_meas : MeasurableSet (Yμ μ) := hYμ_comp.isClosed.measurableSet
  rw [gradient_entropicUnboundedValueFun hO_X hO_Y hYμ_comp (hYμ_sub.trans hYO)
    (hYμ_supp μ hμ.1).measure_pos (hν μ hμ.1) hμ.1 hgμ_cd hxO]
  have hgμ_slice : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) (Yμ μ) :=
    hgμ_cd.continuousOn.comp
      (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO (hYμ_sub hy)⟩
  have hgrad_cont : ContinuousOn (gradient (gμ μ)) (prodLpSet O_X O_Y) :=
    continuousOn_gradient_of_contDiffOn (isOpen_prodLpSet hO_X hO_Y) hgμ_cd
  have hslice_cont : ContinuousOn (fun y : F ↦
      (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst) (Yμ μ) :=
    continuous_prodLp_fst.comp_continuousOn <|
      hgrad_cont.comp (continuous_toLp_prod.comp
        (continuous_const.prodMk continuous_id)).continuousOn
        fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO (hYμ_sub hy)⟩
  have hα_cont : ContinuousOn (fun y ↦ entropicUnboundedGibbs ν Yμ gμ μ x y) (Yμ μ) :=
    ((continuousOn_entropicCompactGibbs hO_X hYμ_comp (hYμ_sub.trans hYO)
      (hYμ_supp μ hμ.1).measure_pos (hν μ hμ.1) hμ.1 hgμ_cd).comp
      (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hxO, hy⟩)
  have hα_int : IntegrableOn (fun y ↦ entropicUnboundedGibbs ν Yμ gμ μ x y) (Yμ μ) ν :=
    hα_cont.integrableOn_of_subset_isCompact hYμ_comp hYμ_meas Subset.rfl (hν μ hμ.1)
  have hα_nn : ∀ y : F, 0 ≤ entropicUnboundedGibbs ν Yμ gμ μ x y :=
    entropicCompactGibbs_nonneg hYμ_comp (hYμ_supp μ hμ.1).measure_pos (hν μ hμ.1) hμ.1 hgμ_slice
  have hα_one : ∫ y in Yμ μ, entropicUnboundedGibbs ν Yμ gμ μ x y ∂ν = 1 :=
    integral_entropicCompactGibbs_eq_one hYμ_comp (hYμ_supp μ hμ.1).measure_pos
      (hν μ hμ.1) hμ.1 hgμ_slice
  have hprod_int : IntegrableOn (fun y ↦
      entropicUnboundedGibbs ν Yμ gμ μ x y *
        ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖) (Yμ μ) ν :=
    (hα_cont.mul hslice_cont.norm).integrableOn_of_subset_isCompact
      hYμ_comp hYμ_meas Subset.rfl (hν μ hμ.1)
  have hsplit : Yμ μ = (Yμ μ ∩ Θ) ∪ (Yμ μ \ Θ) := (Set.inter_union_sdiff (Yμ μ) Θ).symm
  have hdisj : Disjoint (Yμ μ ∩ Θ) (Yμ μ \ Θ) := disjoint_inf_sdiff
  have hpart1 :
      ∫ y in Yμ μ ∩ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
        ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν ≤ M + 1 := by
    calc ∫ y in Yμ μ ∩ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
          ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν
        ≤ ∫ y in Yμ μ ∩ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y * (M + 1) ∂ν := by
            refine setIntegral_mono_on (hprod_int.mono_set inter_subset_left)
              ((hα_int.mono_set inter_subset_left).mul_const _)
              (hYμ_meas.inter hΘ_open.measurableSet) fun y hy ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (hgrad_bd x hx μ hμ y ⟨subset_closure hy.2, hYμ_sub hy.1⟩) (hα_nn y)
      _ = (∫ y in Yμ μ ∩ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y ∂ν) * (M + 1) :=
            integral_mul_const _ _
      _ ≤ 1 * (M + 1) := mul_le_mul_of_nonneg_right
            ((setIntegral_mono_set hα_int (Eventually.of_forall hα_nn)
              inter_subset_left.eventuallySubset).trans_eq hα_one) (by positivity)
      _ = M + 1 := one_mul _
  have hpart2 :
      ∫ y in Yμ μ \ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
        ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν ≤ ∫ y in Z, H y ∂ν := by
    have hμH : μ ∈ Ioo 0 δ_H := ⟨hμ.1, hμ.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩
    have hprod_Z_int : IntegrableOn (fun y ↦
        entropicUnboundedGibbs ν Yμ gμ μ x y *
          ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖) Z ν := by
      have hgμ_sliceZ : ContinuousOn (fun y : F ↦ gμ μ (WithLp.toLp 2 (x, y))) Z :=
        hgμ_cd.continuousOn.comp
          (continuous_toLp_prod.comp (continuous_const.prodMk continuous_id)).continuousOn
          fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO (hZ_sub hy).1⟩
      have hαZ : ContinuousOn (fun y ↦ entropicUnboundedGibbs ν Yμ gμ μ x y) Z :=
        (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul hgμ_sliceZ)).div_const _
      have hgZ : ContinuousOn (fun y ↦
          ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖) Z :=
        (continuous_prodLp_fst.comp_continuousOn <|
          hgrad_cont.comp (continuous_toLp_prod.comp
            (continuous_const.prodMk continuous_id)).continuousOn
            fun y hy ↦ mem_prodLpSet_iff.2 ⟨hxO, hYO (hZ_sub hy).1⟩).norm
      have hprod_cont : ContinuousOn (fun y ↦
          entropicUnboundedGibbs ν Yμ gμ μ x y *
            ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖) Z := hαZ.mul hgZ
      refine hH_int.mono' (hprod_cont.aestronglyMeasurable hZ_closed.measurableSet)
        ((ae_restrict_iff' hZ_closed.measurableSet).2 (Eventually.of_forall fun y hyZ ↦ ?_))
      rw [Real.norm_of_nonneg (mul_nonneg (hα_nn y) (norm_nonneg _))]
      exact hH_ub (hr_H_sub (hK₀_ballH hx)) (hδ_H_sub hμH) y hyZ
    calc ∫ y in Yμ μ \ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
          ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν
        ≤ ∫ y in Z, entropicUnboundedGibbs ν Yμ gμ μ x y *
            ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν :=
            setIntegral_mono_set hprod_Z_int
              (Eventually.of_forall fun y ↦ mul_nonneg (hα_nn y) (norm_nonneg _))
              (Set.sdiff_subset_sdiff_left hYμ_sub).eventuallySubset
      _ ≤ ∫ y in Z, H y ∂ν :=
            setIntegral_mono_on hprod_Z_int hH_int hZ_closed.measurableSet fun y hyZ ↦
              hH_ub (hr_H_sub (hK₀_ballH hx)) (hδ_H_sub hμH) y hyZ
  have hunion_eq :
      ∫ y in Yμ μ, entropicUnboundedGibbs ν Yμ gμ μ x y *
        ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν =
      (∫ y in Yμ μ ∩ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
        ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν) +
      (∫ y in Yμ μ \ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
        ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν) := by
    have hunion := setIntegral_union hdisj (hYμ_meas.diff hΘ_open.measurableSet)
      (hprod_int.mono_set inter_subset_left) (hprod_int.mono_set Set.sdiff_subset)
    rwa [← hsplit] at hunion
  calc ‖∫ y in Yμ μ, entropicUnboundedGibbs ν Yμ gμ μ x y •
        (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst ∂ν‖
      ≤ ∫ y in Yμ μ, ‖entropicUnboundedGibbs ν Yμ gμ μ x y •
          (gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ y in Yμ μ, entropicUnboundedGibbs ν Yμ gμ μ x y *
          ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν :=
          setIntegral_congr_fun hYμ_meas fun y _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hα_nn y)]
    _ = (∫ y in Yμ μ ∩ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
          ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν) +
        (∫ y in Yμ μ \ Θ, entropicUnboundedGibbs ν Yμ gμ μ x y *
          ‖(gradient (gμ μ) (WithLp.toLp 2 (x, y))).fst‖ ∂ν) := hunion_eq
    _ ≤ (M + 1) + ∫ y in Z, H y ∂ν := add_le_add hpart1 hpart2

end UnboundedGradientBounded

end Papers.arxiv_2401_17852
