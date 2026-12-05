module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Vu Vinh Huy Khoa, Juan
   Enrique Martínez-Legaz, Boris S. Mordukhovich, "Relationships between Global and Local
   Monotonicity of Operators", arXiv:2403.20227, https://arxiv.org/abs/2403.20227. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_20227/README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import Mathlib.Topology.LocallyClosed
public import Papers.arxiv_2403_20227.MonotoneDefs

import PaperLib.Optimization.VariationalAnalysis.AsplundSumRule
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Relationships between Local and Global Maximal Monotonicity in Hilbert Spaces

Coderivative characterizations of global and local maximal monotonicity on real Hilbert spaces,
their equivalence under closedness of the graph and global hypomonotonicity, sharpness
counterexamples on $\mathbb{R}$, and an infinite-dimensional multi-valued intended-domain witness
on $\ell^2(\mathbb{N})$, formalized unconditionally under standard Lean axioms for
`arXiv:2403.20227`:

1. **Regular coderivative positive-semidefiniteness**: `IsCoderivativePosSemidefOn` relative to
   $W \subseteq X \times X$ and global `IsCoderivativePosSemidef` via
   `VariationalAnalysis.innerRegularCoderivative`.
2. **Global and local coderivative criteria**: unconditional proofs under standard Lean axioms of
   the Chieu–Lee–Mordukhovich–Nghia global maximal monotonicity criterion
   (`isMaximalMonotone_iff_hypomonotone_and_coderivative_posSemidef`) and the
   Khanh–Khoa–Mordukhovich–Phat local maximal monotonicity criterion
   (`isHilbertLocallyMaximalAt_iff_locallyHypo_and_coderivPosSemidef`) via
   the Borwein–Preiss smooth variational principle and Mordukhovich's Asplund constrained sum rule.
3. **Equivalence of global and local maximal monotonicity**: for proper closed-graph globally
   hypomonotone operators on a real Hilbert space, global maximal monotonicity is equivalent to
   local maximal monotonicity around every graph point
   (`isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt`).
4. **Sharpness counterexamples and infinite-dimensional witness**: `openIntervalZeroOp` (showing
   graph closedness is essential), `twoVerticalLinesOp` (showing global hypomonotonicity is
   essential), and the normal-cone operator `lpUnitBallNormalOp` of the closed unit ball in
   $\ell^2(\mathbb{N})$.

## Main declarations

- **Coderivative positive-semidefiniteness**: `IsCoderivativePosSemidefOn`,
  `IsCoderivativePosSemidef`, `isCoderivativePosSemidef_iff_on_univ`,
  `IsCoderivativePosSemidefOn.mono`.
- **Coderivative characterizations & main equivalence**:
  `isMaximalMonotone_iff_hypomonotone_and_coderivative_posSemidef`,
  `isHilbertLocallyMaximalAt_iff_locallyHypo_and_coderivPosSemidef`,
  `isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt`,
  `isMaximalMonotone_iff_forall_locallyMaximalAt_of_isSetHypomonotone`.
- **Sharpness operators & intended-domain witness**: `openIntervalZeroOp`, `twoVerticalLinesOp`,
  `not_isClosed_graph_openIntervalZeroOp`, `not_isMaximalMonotone_openIntervalZeroOp`,
  `not_isSetHypomonotone_twoVerticalLinesOp`, `not_isMaximalMonotone_twoVerticalLinesOp`,
  `lpUnitBallNormalOp`, `exists_infiniteDimensional_hilbertMaximal_witness`.

## Source correspondence

Anchored to `draft-monotone.tex` (Section 6, lines 498–580):
- Regular coderivative and hypomonotonicity definitions (lines 510–544):
  `IsCoderivativePosSemidefOn`,
  `isCoderivativePosSemidefOn_def`, `isCoderivativePosSemidefOn_iff`,
  `IsCoderivativePosSemidefOn.mono`, `IsCoderivativePosSemidef`, `isCoderivativePosSemidef_def`,
  `isCoderivativePosSemidef_iff`, `isCoderivativePosSemidef_iff_on_univ`.
- Lemma 6.1 (lines 524–532):
  `isMaximalMonotone_iff_hypomonotone_and_coderivative_posSemidef`.
- Lemma 6.2 (lines 534–544):
  `isHilbertLocallyMaximalAt_iff_locallyHypo_and_coderivPosSemidef`.
- Theorem 6.3 (lines 548–561):
  `isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt`,
  `isMaximalMonotone_iff_forall_locallyMaximalAt_of_isSetHypomonotone`.
- Remark parts (1) and (2) (lines 565–579): `openIntervalZeroOp`, `isProper_openIntervalZeroOp`,
  `isSetMonotone_openIntervalZeroOp`, `isSetHypomonotone_one_openIntervalZeroOp`,
  `isHilbertLocallyMaximalMonotoneAt_openIntervalZeroOp`, `not_isClosed_graph_openIntervalZeroOp`,
  `not_isMaximalMonotone_openIntervalZeroOp`, `twoVerticalLinesOp`, `isProper_twoVerticalLinesOp`,
  `isClosed_graph_twoVerticalLinesOp`, `isHilbertLocallyMaximalMonotoneAt_twoVerticalLinesOp`,
  `not_isSetHypomonotone_twoVerticalLinesOp`, `not_isMaximalMonotone_twoVerticalLinesOp`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2403_20227

/-! ### Regular Coderivative Positive-Semidefiniteness -/

section CoderivativePosSemidef

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Positive-semidefiniteness of the regular coderivative $\widehat{D}^* T(u, v)$ across
$(u, v) \in W \cap \mathrm{gph}(T)$: $\langle z, w \rangle \ge 0$ for all $w \in X$ and
$z \in \widehat{D}^* T(u, v)(w)$. -/
def IsCoderivativePosSemidefOn (T : X → Set X) (W : Set (X × X)) : Prop :=
  ∀ ⦃u v : X⦄, (u, v) ∈ W ∩ MonotoneOperator.graph T →
    ∀ ⦃w z : X⦄, z ∈ VariationalAnalysis.innerRegularCoderivative T u v w → 0 ≤ ⟪z, w⟫_ℝ

/-- Definitional unfolding of `IsCoderivativePosSemidefOn`. -/
theorem isCoderivativePosSemidefOn_def (T : X → Set X) (W : Set (X × X)) :
    IsCoderivativePosSemidefOn T W ↔
      ∀ ⦃u v : X⦄, (u, v) ∈ W ∩ MonotoneOperator.graph T →
        ∀ ⦃w z : X⦄, z ∈ VariationalAnalysis.innerRegularCoderivative T u v w → 0 ≤ ⟪z, w⟫_ℝ :=
  Iff.rfl

/-- Logical characterization of `IsCoderivativePosSemidefOn`. -/
@[simp, grind =]
theorem isCoderivativePosSemidefOn_iff {T : X → Set X} {W : Set (X × X)} :
    IsCoderivativePosSemidefOn T W ↔
      ∀ ⦃u v : X⦄, (u, v) ∈ W ∩ MonotoneOperator.graph T →
        ∀ ⦃w z : X⦄, z ∈ VariationalAnalysis.innerRegularCoderivative T u v w → 0 ≤ ⟪z, w⟫_ℝ :=
  Iff.rfl

/-- `IsCoderivativePosSemidefOn` is anti-monotone with respect to the restricting set $W$. -/
theorem IsCoderivativePosSemidefOn.mono {T : X → Set X} {W₁ W₂ : Set (X × X)}
    (h : IsCoderivativePosSemidefOn T W₂) (hW : W₁ ⊆ W₂) :
    IsCoderivativePosSemidefOn T W₁ :=
  fun _ _ huv ↦ h ⟨hW huv.1, huv.2⟩

/-- Global positive-semidefiniteness of the regular coderivative $\widehat{D}^* T(u, v)$ across all
graph points $(u, v) \in \mathrm{gph}(T)$: $\langle z, w \rangle \ge 0$ whenever $v \in T(u)$ and
$z \in \widehat{D}^* T(u, v)(w)$. -/
def IsCoderivativePosSemidef (T : X → Set X) : Prop :=
  ∀ ⦃u v : X⦄, v ∈ T u →
    ∀ ⦃w z : X⦄, z ∈ VariationalAnalysis.innerRegularCoderivative T u v w → 0 ≤ ⟪z, w⟫_ℝ

/-- Definitional unfolding of `IsCoderivativePosSemidef`. -/
theorem isCoderivativePosSemidef_def (T : X → Set X) :
    IsCoderivativePosSemidef T ↔
      ∀ ⦃u v : X⦄, v ∈ T u →
        ∀ ⦃w z : X⦄, z ∈ VariationalAnalysis.innerRegularCoderivative T u v w → 0 ≤ ⟪z, w⟫_ℝ :=
  Iff.rfl

/-- Logical characterization of `IsCoderivativePosSemidef`. -/
@[simp, grind =]
theorem isCoderivativePosSemidef_iff {T : X → Set X} :
    IsCoderivativePosSemidef T ↔
      ∀ ⦃u v : X⦄, v ∈ T u →
        ∀ ⦃w z : X⦄, z ∈ VariationalAnalysis.innerRegularCoderivative T u v w → 0 ≤ ⟪z, w⟫_ℝ :=
  Iff.rfl

/-- Global coderivative positive-semidefiniteness coincides with `IsCoderivativePosSemidefOn` on
`Set.univ`. -/
theorem isCoderivativePosSemidef_iff_on_univ {T : X → Set X} :
    IsCoderivativePosSemidef T ↔ IsCoderivativePosSemidefOn T Set.univ := by
  simp only [isCoderivativePosSemidef_iff, isCoderivativePosSemidefOn_iff, Set.univ_inter,
    MonotoneOperator.mem_graph_iff]

/-- Every operator with globally positive-semidefinite regular coderivative satisfies
`IsCoderivativePosSemidefOn T W` on every subset $W \subseteq X \times X$. -/
theorem IsCoderivativePosSemidef.isCoderivativePosSemidefOn {T : X → Set X}
    (h : IsCoderivativePosSemidef T) (W : Set (X × X)) :
    IsCoderivativePosSemidefOn T W :=
  (isCoderivativePosSemidef_iff_on_univ.mp h).mono (Set.subset_univ W)

end CoderivativePosSemidef

/-! ### Variational Helpers for Hilbert Coderivative Criteria -/

section VariationalHelpers

open VariationalAnalysis

private lemma setValuedMap_graph_eq_monotoneGraph {α β : Type*} (T : α → Set β) :
    SetValuedMap.graph T = MonotoneOperator.graph T := by
  ext p; rw [SetValuedMap.mem_graph_iff, MonotoneOperator.mem_graph_iff]

private lemma frechetNormalCone_congr_of_inter_nhds {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {S₁ S₂ U : Set E} {x : E} (hU : U ∈ 𝓝 x) (hEq : S₁ ∩ U = S₂ ∩ U) :
    VariationalAnalysis.frechetNormalCone S₁ x = VariationalAnalysis.frechetNormalCone S₂ x := by
  have hx : x ∈ S₁ ↔ x ∈ S₂ := by
    simpa [Set.mem_inter_iff, mem_of_mem_nhds hU] using congrArg (x ∈ ·) hEq
  have hnhds : 𝓝[S₁] x = 𝓝[S₂] x := by
    rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU), hEq,
      nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hU)]
  ext ξ
  simp only [VariationalAnalysis.mem_frechetNormalCone_iff, hx, hnhds]

private lemma innerRegularCoderivative_congr_of_inter_nhds {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {T₁ T₂ : X → Set X} {W : Set (X × X)} {u v : X}
    (hW : W ∈ 𝓝 (u, v)) (hEq : MonotoneOperator.graph T₁ ∩ W = MonotoneOperator.graph T₂ ∩ W)
    (w : X) :
    VariationalAnalysis.innerRegularCoderivative T₁ u v w =
      VariationalAnalysis.innerRegularCoderivative T₂ u v w := by
  have hEq' : SetValuedMap.graph T₁ ∩ W = SetValuedMap.graph T₂ ∩ W := by
    rwa [setValuedMap_graph_eq_monotoneGraph, setValuedMap_graph_eq_monotoneGraph]
  ext z
  simp only [VariationalAnalysis.mem_innerRegularCoderivative_iff,
    VariationalAnalysis.mem_regularCoderivative_iff, frechetNormalCone_congr_of_inter_nhds hW hEq']

private lemma norm_innerSL_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (v : X) :
    ‖(innerSL ℝ v : StrongDual ℝ X)‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v w

private lemma innerSL_toDual_symm_eq {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (ξ : StrongDual ℝ X) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ X).symm ξ) = ξ := by
  ext w
  change ⟪(InnerProductSpace.toDual ℝ X).symm ξ, w⟫_ℝ = ξ w
  rw [← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma hasFDerivAt_norm_sub_sq_hilbert {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (u x : X) :
    HasFDerivAt (fun z : X ↦ ‖z - u‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - u)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds x hc] with z hz
  have hdist : ‖z - x‖ < c := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hid : ‖z - u‖ ^ 2 - ‖x - u‖ ^ 2 - ((2 : ℝ) • innerSL ℝ (x - u)) (z - x) = ‖z - x‖ ^ 2 := by
    have hz_eq : z - u = (x - u) + (z - x) := by abel
    change ‖z - u‖ ^ 2 - ‖x - u‖ ^ 2 - 2 * ⟪x - u, z - x⟫_ℝ = ‖z - x‖ ^ 2
    rw [hz_eq, ← real_inner_self_eq_norm_sq ((x - u) + (z - x)),
      ← real_inner_self_eq_norm_sq (x - u), ← real_inner_self_eq_norm_sq (z - x),
      inner_add_left, inner_add_right, inner_add_right, real_inner_comm (z - x) (x - u)]
    ring
  rw [hid, Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _)

private lemma hasFDerivAt_norm_sq_hilbert {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (x : X) :
    HasFDerivAt (fun z : X ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  simpa only [sub_zero] using hasFDerivAt_norm_sub_sq_hilbert (0 : X) x

private lemma hasFDerivAt_smoothed_norm {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (u z : X) {β : ℝ} (hβ : 0 < β) :
    let D : ℝ := Real.sqrt (‖z - u‖ ^ 2 + β ^ 2)
    HasFDerivAt (fun w : X ↦ Real.sqrt (‖w - u‖ ^ 2 + β ^ 2))
      ((1 / D) • innerSL ℝ (z - u)) z ∧ ‖((1 / D) • innerSL ℝ (z - u) : StrongDual ℝ X)‖ ≤ 1 := by
  intro D
  have hpos_sq : 0 < ‖z - u‖ ^ 2 + β ^ 2 := by positivity
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hpos_sq
  have hsq := ((hasFDerivAt_norm_sub_sq_hilbert u z).add_const (β ^ 2)).sqrt hpos_sq.ne'
  have hder : (1 / (2 * Real.sqrt (‖z - u‖ ^ 2 + β ^ 2))) • ((2 : ℝ) • innerSL ℝ (z - u)) =
      (1 / D) • innerSL ℝ (z - u) := by
    ext w
    change (1 / (2 * D)) * (2 * ⟪z - u, w⟫_ℝ) = (1 / D) * ⟪z - u, w⟫_ℝ
    field_simp [hD_pos.ne']
  refine ⟨hder ▸ hsq, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle : ‖z - u‖ ≤ D := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg β])
  exact (mul_le_mul_of_nonneg_left ((norm_innerSL_le (z - u)).trans hle)
    (by positivity)).trans_eq (one_div_mul_cancel hD_pos.ne')

private lemma lowerSemicontinuous_ite_closed {α : Type*} [TopologicalSpace α] {S : Set α}
    [DecidablePred (· ∈ S)] (hS : IsClosed S) {h : α → ℝ} (hh : ContinuousOn h S) :
    LowerSemicontinuous (fun x ↦ if x ∈ S then ((h x : ℝ) : EReal) else ⊤) := by
  intro x a ha
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte] at ha
    obtain ⟨b, hab, hbh⟩ : ∃ b : ℝ, a < (b : EReal) ∧ b < h x := by
      cases a using EReal.rec with
      | bot => exact ⟨h x - 1, EReal.bot_lt_coe _, by linarith⟩
      | top => exact False.elim (not_top_lt ha)
      | coe a₀ =>
        have ha' : a₀ < h x := EReal.coe_lt_coe_iff.mp ha
        exact ⟨(a₀ + h x) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩
    have hev : ∀ᶠ y in 𝓝[S] x, b < h y := (hh x hx).eventually (Ioi_mem_nhds hbh)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with y hy
    by_cases hyS : y ∈ S
    · simp only [hyS, ↓reduceIte]; exact hab.trans (EReal.coe_lt_coe_iff.mpr (hy hyS))
    · simp only [hyS, ↓reduceIte]; exact hab.trans (EReal.coe_lt_top b)
  · simp only [hx, ↓reduceIte] at ha
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
    simp only [Set.mem_compl_iff] at hy
    simp only [hy, ↓reduceIte]; exact ha

/-- Smooth Borwein–Preiss perturbation bound transferring a uniform Fréchet-subdifferential norm
bound `K` on an open set `U` to every analytic `ε₀`-subgradient at `u₀ ∈ U`. -/
private lemma norm_le_of_mem_analyticEpsSubdiff_of_frechetSubdiff_le {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] {U : Set X} (hU : IsOpen U)
    {f : X → ℝ} {L : ℝ≥0} (hLip : LipschitzOnWith L f U) {K : ℝ}
    (hsub : ∀ x ∈ U, ∀ ζ ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (f z : EReal)) x, ‖ζ‖ ≤ K)
    {u₀ : X} (hu₀ : u₀ ∈ U) {ε₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {η₀ : StrongDual ℝ X} (hη₀ : η₀ ∈ VariationalAnalysis.analyticEpsSubdiff ε₀
      (fun z ↦ (f z : EReal)) u₀) :
    ‖η₀‖ ≤ K + 2 * ε₀ + 3 * δ₀ := by
  classical
  rcases VariationalAnalysis.mem_analyticEpsSubdiff_coe_iff.mp hη₀ with ⟨hε₀, hloc⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hu₀)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (hloc δ₀ hδ₀)
  let r : ℝ := min r₁ r₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hcb_ball : Metric.closedBall u₀ r ⊆ Metric.ball u₀ (min r₁ r₂) :=
    Metric.closedBall_subset_ball (half_lt_self (lt_min hr₁ hr₂))
  have hcb_U : Metric.closedBall u₀ r ⊆ U :=
    hcb_ball.trans ((Metric.ball_subset_ball (min_le_left _ _)).trans hball₁)
  have hcb_ineq : ∀ z ∈ Metric.closedBall u₀ r,
      f u₀ + η₀ (z - u₀) - (ε₀ + δ₀) * ‖z - u₀‖ ≤ f z := fun z hz ↦
    hball₂ ((Metric.mem_ball.mp (hcb_ball hz)).trans_le (min_le_right _ _))
  let α : ℝ := ε₀ + δ₀
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let β : ℝ := (3 * r * δ₀) / (128 * α)
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  let εBP : ℝ := 2 * α * β
  have hεBP_pos : 0 < εBP := by dsimp [εBP]; positivity
  let g : X → ℝ := fun z ↦ -η₀ (z - u₀) + 2 * α * Real.sqrt (‖z - u₀‖ ^ 2 + β ^ 2)
  let fg : X → ℝ := fun z ↦ f z + g z
  let Φ : X → EReal := fun z ↦ if z ∈ Metric.closedBall u₀ r then (fg z : EReal) else ⊤
  have hg_cont : Continuous g :=
    (η₀.continuous.comp (continuous_id.sub continuous_const)).neg.add <|
      continuous_const.mul <| Real.continuous_sqrt.comp <|
        (((continuous_id.sub continuous_const).norm).pow 2).add continuous_const
  have hΦ_lsc : LowerSemicontinuous Φ :=
    lowerSemicontinuous_ite_closed Metric.isClosed_closedBall
      ((hLip.continuousOn.mono hcb_U).add hg_cont.continuousOn)
  have hfg_lb : ∀ z ∈ Metric.closedBall u₀ r, f u₀ ≤ fg z := fun z hz ↦ by
    have h1 := hcb_ineq z hz
    have h2 : ‖z - u₀‖ ≤ Real.sqrt (‖z - u₀‖ ^ 2 + β ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg β])
    dsimp [fg, g, α]
    nlinarith [Real.sqrt_nonneg (‖z - u₀‖ ^ 2 + β ^ 2)]
  have hΦ_bdd : ∃ m : ℝ, ∀ y : X, (m : EReal) ≤ Φ y := ⟨f u₀, fun y ↦ by
    dsimp [Φ]; split_ifs with hy
    · exact EReal.coe_le_coe_iff.mpr (hfg_lb y hy)
    · exact le_top⟩
  have hΦ_u₀ : Φ u₀ = ((f u₀ + εBP : ℝ) : EReal) := by
    have hu₀_mem : u₀ ∈ Metric.closedBall u₀ r := Metric.mem_closedBall_self hr_pos.le
    simp only [Φ, fg, hu₀_mem, ↓reduceIte, g, εBP, sub_self, map_zero, neg_zero,
      norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hβ_pos.le]
  have hΦ_min : ∀ y : X, Φ u₀ ≤ Φ y + (εBP : EReal) := fun y ↦ by
    rw [hΦ_u₀]; dsimp [Φ]; split_ifs with hy
    · exact (EReal.coe_add (fg y) εBP).symm ▸ EReal.coe_le_coe_iff.mpr (by linarith [hfg_lb y hy])
    · rw [EReal.top_add_coe]; exact le_top
  obtain ⟨zHat, ψ, gBP, hzHat_dist, _, _, hmin_zHat, hψ_deriv, hgBP_norm⟩ :=
    VariationalAnalysis.exists_borwein_preiss_min zero_lt_one zero_lt_one
      (fun y : X ↦ ⟨by simp, by simp⟩) norm_zero norm_neg norm_add_le
      (fun y ↦ (hasFDerivAt_norm_sq_hilbert y).differentiableAt) hΦ_lsc hΦ_bdd
      (y₀ := u₀) (ε := εBP) (lam := r / 2) hεBP_pos (half_pos hr_pos)
      (by rw [hΦ_u₀]; exact EReal.coe_ne_top _) hΦ_min
  have hzHat_ball : zHat ∈ Metric.ball u₀ r := Metric.mem_ball.mpr <|
    (dist_eq_norm zHat u₀).trans_lt (hzHat_dist.trans_lt (half_lt_self hr_pos))
  have hzHat_U : zHat ∈ U := hcb_U (Metric.ball_subset_closedBall hzHat_ball)
  have hgBP_le : ‖gBP‖ ≤ δ₀ := hgBP_norm.trans_eq (by
    dsimp [εBP, β]; field_simp [hr_pos.ne', hα_pos.ne']; ring)
  let Ψ : X → EReal := fun y ↦ (f y : EReal) + ((g y + ψ y : ℝ) : EReal)
  have hΨ_eq : ∀ y ∈ Metric.ball u₀ r, Φ y + (ψ y : EReal) = Ψ y := fun y hy ↦ by
    have hy_cb : y ∈ Metric.closedBall u₀ r := Metric.ball_subset_closedBall hy
    simp only [Φ, fg, hy_cb, ↓reduceIte, Ψ, ← EReal.coe_add, add_assoc]
  have hloc_min : IsLocalMin Ψ zHat := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzHat_ball] with y hy
    rw [← hΨ_eq zHat hzHat_ball, ← hΨ_eq y hy]; exact hmin_zHat y
  have hzero_sub : (0 : StrongDual ℝ X) ∈ VariationalAnalysis.frechetSubdiff Ψ zHat :=
    VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
      (by simp [Ψ, ← EReal.coe_add]) (by simp [Ψ, ← EReal.coe_add]) hloc_min
  obtain ⟨hsm_deriv, hsm_norm⟩ := hasFDerivAt_smoothed_norm u₀ zHat hβ_pos
  let s' : StrongDual ℝ X :=
    (2 * α) • ((1 / Real.sqrt (‖zHat - u₀‖ ^ 2 + β ^ 2)) • innerSL ℝ (zHat - u₀))
  have hs'_norm : ‖s'‖ ≤ 2 * α := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hsm_norm (by positivity)).trans_eq (mul_one _)
  have hg_deriv : HasFDerivAt g (-η₀ + s') zHat := by
    have hlin : HasFDerivAt (fun y : X ↦ -η₀ (y - u₀)) (-η₀) zHat := by
      rw [hasFDerivAt_iff_isLittleO]
      convert Asymptotics.isLittleO_zero (· - zHat) (𝓝 zHat) using 1
      ext y
      change -η₀ (y - u₀) - -η₀ (zHat - u₀) - -(η₀ (y - zHat)) = 0
      rw [map_sub, map_sub, map_sub]; ring
    exact hlin.add (by simpa [s', smul_smul] using hsm_deriv.const_mul (2 * α))
  have hpert := (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    (f := fun y ↦ (f y : EReal)) (hg_deriv.add hψ_deriv)).mp hzero_sub
  let ζ : StrongDual ℝ X := (0 : StrongDual ℝ X) - ((-η₀ + s') + gBP)
  have hζ_norm : ‖ζ‖ ≤ K := hsub zHat hzHat_U ζ hpert
  have hη_decomp : η₀ = ζ + s' + gBP := by dsimp [ζ]; abel
  rw [hη_decomp]
  calc ‖ζ + s' + gBP‖ ≤ ‖ζ + s'‖ + ‖gBP‖ := norm_add_le _ _
    _ ≤ (‖ζ‖ + ‖s'‖) + ‖gBP‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ K + 2 * α + δ₀ := by linarith
    _ = K + 2 * ε₀ + 3 * δ₀ := by dsimp [α]; ring

/-- Hilbert-space Fréchet-subdifferential mean value bound via Borwein–Preiss and Mordukhovich's
Asplund constrained sum rule. -/
private lemma sub_le_mul_norm_of_frechetSubdiff_norm_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {U : Set X} (hU : IsOpen U) {f : X → ℝ}
    {L : ℝ≥0} (hLip : LipschitzOnWith L f U) {K : ℝ} (hK : 0 ≤ K)
    (hsub : ∀ x ∈ U, ∀ ζ ∈ VariationalAnalysis.frechetSubdiff (fun z ↦ (f z : EReal)) x, ‖ζ‖ ≤ K)
    {p₁ p₂ : X} (hseg : segment ℝ p₂ p₁ ⊆ U) :
    f p₁ - f p₂ ≤ K * ‖p₁ - p₂‖ := by
  have hmord_le : ∀ x ∈ U, ∀ ξ ∈ VariationalAnalysis.mordukhovichSubdiffReal f x, ‖ξ‖ ≤ K := by
    intro x hx ξ hξ
    rcases VariationalAnalysis.mem_mordukhovichSubdiffReal_iff.mp hξ with
      ⟨u, ε, η, _, hε, hu, _, hmem, hweak⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu.eventually (hU.mem_nhds hx))
    refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
    have hval_le : ∀ v' : X, ξ v' ≤ K * ‖v'‖ := fun v' ↦ by
      have heval : Tendsto (fun n ↦ η (n + N₀) v') atTop (𝓝 (ξ v')) :=
        (((WeakDual.eval_continuous v').tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak).comp
          (tendsto_add_atTop_nat N₀)
      have hbd_tend : Tendsto
          (fun n : ℕ ↦ (K + 2 * ε (n + N₀) + 3 * (1 / (((n + N₀ : ℕ) : ℝ) + 1))) * ‖v'‖)
          atTop (𝓝 (K * ‖v'‖)) := by
        have h1 : Tendsto (fun n : ℕ ↦ ε (n + N₀)) atTop (𝓝 0) :=
          hε.comp (tendsto_add_atTop_nat N₀)
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + N₀ : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat N₀)
        simpa using ((tendsto_const_nhds.add (h1.const_mul 2)).add (h2.const_mul 3)).mul_const ‖v'‖
      refine le_of_tendsto_of_tendsto' heval hbd_tend fun n ↦ ?_
      have hη_norm := norm_le_of_mem_analyticEpsSubdiff_of_frechetSubdiff_le hU hLip hsub
        (hN₀ (n + N₀) (Nat.le_add_left N₀ n)) (δ₀ := 1 / (((n + N₀ : ℕ) : ℝ) + 1))
        (by positivity) (hmem (n + N₀))
      exact ((Real.le_norm_self _).trans ((η (n + N₀)).le_opNorm v')).trans
        (mul_le_mul_of_nonneg_right hη_norm (norm_nonneg v'))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h := hval_le (-v); rw [map_neg, norm_neg] at h; linarith, hval_le v⟩
  rcases eq_or_ne p₁ p₂ with rfl | hp_ne
  · simp
  have hp_pos : 0 < ‖p₁ - p₂‖ := norm_sub_pos_iff.mpr hp_ne
  let Ω : Set X := segment ℝ p₂ p₁
  have hΩ_comp : IsCompact Ω := by
    dsimp only [Ω]
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hΩ_closed : IsClosed Ω := hΩ_comp.isClosed
  have hΩ_conv : Convex ℝ Ω := convex_segment p₂ p₁
  have hp₂_Ω : p₂ ∈ Ω := left_mem_segment ℝ p₂ p₁
  have hp₁_Ω : p₁ ∈ Ω := right_mem_segment ℝ p₂ p₁
  let ℓ : StrongDual ℝ X := ((f p₁ - f p₂) / ‖p₁ - p₂‖ ^ 2) • innerSL ℝ (p₁ - p₂)
  have hℓ_diff : ℓ (p₁ - p₂) = f p₁ - f p₂ := by
    change ((f p₁ - f p₂) / ‖p₁ - p₂‖ ^ 2) * ⟪p₁ - p₂, p₁ - p₂⟫_ℝ = f p₁ - f p₂
    rw [real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 hp_pos.ne')]
  let h : X → ℝ := fun x ↦ f x - ℓ x
  have hh_ends : h p₂ = h p₁ := by
    dsimp [h]
    linarith [show ℓ p₁ - ℓ p₂ = f p₁ - f p₂ by rw [← map_sub, hℓ_diff]]
  have hh_cont : ContinuousOn h Ω :=
    (hLip.continuousOn.mono hseg).sub ℓ.continuous.continuousOn
  obtain ⟨x₀, hx₀_Ω, hx₀_min⟩ := hΩ_comp.exists_isMinOn ⟨p₂, hp₂_Ω⟩ hh_cont
  classical
  let xBar : X := if x₀ = p₁ then p₂ else x₀
  have hxBar_Ω : xBar ∈ Ω := by dsimp [xBar]; split_ifs <;> assumption
  have hxBar_ne : xBar ≠ p₁ := by
    dsimp [xBar]
    split_ifs with hx₀
    · exact hp_ne.symm
    · exact hx₀
  have hxBar_min : IsLocalMinOn h Ω xBar := IsMinOn.isLocalMinOn fun y hy ↦ by
    dsimp [xBar]
    split_ifs with hx₀
    · rw [hh_ends, ← hx₀]
      exact hx₀_min hy
    · exact hx₀_min hy
  let Lh : ℝ≥0 := L + ⟨‖ℓ‖, norm_nonneg ℓ⟩
  have hh_lip : LipschitzOnWith Lh h U :=
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      have hf_d : |f y₁ - f y₂| ≤ (L : ℝ) * ‖y₁ - y₂‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul y₁ hy₁ y₂ hy₂
      have hℓ_d : |ℓ (y₁ - y₂)| ≤ ‖ℓ‖ * ‖y₁ - y₂‖ := by
        simpa [Real.norm_eq_abs] using ℓ.le_opNorm (y₁ - y₂)
      have hsub_eq : h y₁ - h y₂ = (f y₁ - f y₂) - ℓ (y₁ - y₂) := by
        dsimp [h]; rw [map_sub]; ring
      rw [hsub_eq]
      refine (abs_sub _ _).trans ?_
      change |f y₁ - f y₂| + |ℓ (y₁ - y₂)| ≤ ((L : ℝ) + ‖ℓ‖) * ‖y₁ - y₂‖
      linarith [add_mul (L : ℝ) ‖ℓ‖ ‖y₁ - y₂‖]
  have hsum := zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_lipschitzOnWith
    isAsplundSpace_of_hilbert hxBar_Ω hxBar_min (hU.mem_nhds (hseg hxBar_Ω))
    hh_lip ⟨1, zero_lt_one, hΩ_closed.inter Metric.isClosed_closedBall⟩
  rcases Set.mem_add.mp hsum with ⟨ξ', hξ'_sub, ν, hν_norm, hξ'ν⟩
  have hneg_norm : -ξ' ∈ VariationalAnalysis.frechetNormalCone Ω xBar := by
    rw [← VariationalAnalysis.mordukhovichNormalCone_eq_frechetNormalCone_of_convex
      hΩ_conv hxBar_Ω]
    exact (eq_neg_of_add_eq_zero_right hξ'ν) ▸ hν_norm
  have hξ'_p₁ : 0 ≤ ξ' (p₁ - xBar) := by
    have hle := (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hΩ_conv hxBar_Ω).mp
      hneg_norm p₁ hp₁_Ω
    change -(ξ' (p₁ - xBar)) ≤ 0 at hle
    linarith
  obtain ⟨a, b, ha, hb, hab, hxBar_comb⟩ := id hxBar_Ω
  have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 ↦ hxBar_ne <| by
    rw [← hxBar_comb, ← ha0, zero_smul, zero_add]
    have hb1 : b = 1 := by linarith
    rw [hb1, one_smul]
  have hp₁_sub : p₁ - xBar = a • (p₁ - p₂) := by
    calc p₁ - xBar = (a + b) • p₁ - (a • p₂ + b • p₁) := by rw [hab, one_smul, hxBar_comb]
      _ = a • (p₁ - p₂) := by rw [add_smul, smul_sub]; abel
  have hξ'_nonneg : 0 ≤ ξ' (p₁ - p₂) := by
    rw [hp₁_sub, map_smul, smul_eq_mul] at hξ'_p₁
    exact nonneg_of_mul_nonneg_right hξ'_p₁ ha_pos
  have hξ'ℓ_mord : ξ' + ℓ ∈ VariationalAnalysis.mordukhovichSubdiffReal f xBar := by
    rcases VariationalAnalysis.mem_mordukhovichSubdiffReal_iff.mp hξ'_sub with
      ⟨u, ε, η, hε0, hε, hu, hhu, hmem, hweak⟩
    refine VariationalAnalysis.mem_mordukhovichSubdiffReal_iff.mpr
      ⟨u, ε, fun n ↦ η n + ℓ, hε0, hε, hu, ?_, fun n ↦ ?_, ?_⟩
    · have hf_eq : ∀ z, f z = h z + ℓ z := fun z ↦ by dsimp [h]; ring
      simp_rw [hf_eq]
      exact hhu.add ((ℓ.continuous.tendsto xBar).comp hu)
    · rw [VariationalAnalysis.mem_analyticEpsSubdiff_coe_iff]
      refine ⟨hε0 n, fun δ hδ ↦ ?_⟩
      filter_upwards [(VariationalAnalysis.mem_analyticEpsSubdiff_coe_iff.mp (hmem n)).2 δ hδ]
        with y hy
      change f (u n) + (η n (y - u n) + ℓ (y - u n)) - (ε n + δ) * ‖y - u n‖ ≤ f y
      dsimp [h] at hy
      rw [ℓ.map_sub]
      linarith
    · have hc : Continuous (fun w : WeakDual ℝ X ↦ w + WeakDual.toStrongDual.symm ℓ) :=
        continuous_id.add continuous_const
      simpa only [Function.comp_def, map_add] using
        (hc.tendsto (WeakDual.toStrongDual.symm ξ')).comp hweak
  have hnorm_sum : ‖ξ' + ℓ‖ ≤ K := hmord_le xBar (hseg hxBar_Ω) (ξ' + ℓ) hξ'ℓ_mord
  calc f p₁ - f p₂ = ℓ (p₁ - p₂) := hℓ_diff.symm
    _ ≤ (ξ' + ℓ) (p₁ - p₂) := by change ℓ (p₁ - p₂) ≤ ξ' (p₁ - p₂) + ℓ (p₁ - p₂); linarith
    _ ≤ ‖ξ' + ℓ‖ * ‖p₁ - p₂‖ := (Real.le_norm_self _).trans ((ξ' + ℓ).le_opNorm _)
    _ ≤ K * ‖p₁ - p₂‖ := mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg _)

/-- Core inverse-Lipschitz, range-closedness, normal-vanishing, Borwein–Preiss openness, and
firm-nonexpansiveness lemma for a closed `r`-hypomonotone set `G ⊆ X × X` agreeing with `graph T`
on an open set `U_G` where `T` has positive-semidefinite regular coderivative. -/
private lemma closed_hypomonotone_coderivative_core {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {T : X → Set X} {G U_G : Set (X × X)}
    {xBar yBar : X} {r lam : ℝ} (hG_closed : IsClosed G) (hbar : (xBar, yBar) ∈ G)
    (hUG_open : IsOpen U_G) (hG_eq : G ∩ U_G = MonotoneOperator.graph T ∩ U_G)
    (hlam : 0 < lam) (hlam_r : lam * r ≤ 1 / 2)
    (hhypo : ∀ ⦃x₁ y₁ x₂ y₂ : X⦄, (x₁, y₁) ∈ G → (x₂, y₂) ∈ G →
      -r * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ)
    (hpsd : IsCoderivativePosSemidefOn T U_G) :
    let π : X × X → X := fun q ↦ q.1 + lam • q.2
    let D : Set X := π '' G
    (∀ q₁ ∈ G, ∀ q₂ ∈ G, ‖q₁.1 - q₂.1‖ ≤ 2 * ‖π q₁ - π q₂‖ ∧
      ‖q₁ - q₂‖ ≤ max 2 (3 / lam) * ‖π q₁ - π q₂‖) ∧
    (∀ R > (0 : ℝ), (∀ q ∈ G, ‖π q - π (xBar, yBar)‖ < 3 * R → q ∈ U_G) →
      Metric.ball (π (xBar, yBar)) R ⊆ D) ∧
    (∀ B₀ : Set X, IsOpen B₀ → Convex ℝ B₀ → B₀ ⊆ D →
      (∀ q ∈ G, π q ∈ B₀ → q ∈ U_G) →
      ∀ q₁ ∈ G, ∀ q₂ ∈ G, π q₁ ∈ B₀ → π q₂ ∈ B₀ → 0 ≤ ⟪q₁.2 - q₂.2, q₁.1 - q₂.1⟫_ℝ) := by
  intro π D
  have hlip_G : ∀ q₁ ∈ G, ∀ q₂ ∈ G, ‖q₁.1 - q₂.1‖ ≤ 2 * ‖π q₁ - π q₂‖ ∧
      ‖q₁ - q₂‖ ≤ max 2 (3 / lam) * ‖π q₁ - π q₂‖ := by
    intro ⟨x₁, y₁⟩ hq₁ ⟨x₂, y₂⟩ hq₂
    have hinner : (1 / 2 : ℝ) * ‖x₁ - x₂‖ ^ 2 ≤ ⟪(x₁ + lam • y₁) - (x₂ + lam • y₂), x₁ - x₂⟫_ℝ := by
      rw [show (x₁ + lam • y₁) - (x₂ + lam • y₂) = (x₁ - x₂) + lam • (y₁ - y₂) by
        rw [smul_sub]; abel, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (hhypo hq₁ hq₂) hlam.le
      nlinarith [sq_nonneg ‖x₁ - x₂‖]
    have hcs := real_inner_le_norm ((x₁ + lam • y₁) - (x₂ + lam • y₂)) (x₁ - x₂)
    have hx_le : ‖x₁ - x₂‖ ≤ 2 * ‖π (x₁, y₁) - π (x₂, y₂)‖ := by
      dsimp [π]
      rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
      · rw [← h0]; positivity
      · nlinarith
    have hy_le : ‖y₁ - y₂‖ ≤ (3 / lam) * ‖π (x₁, y₁) - π (x₂, y₂)‖ := by
      have hlam_y : lam * ‖y₁ - y₂‖ = ‖(π (x₁, y₁) - π (x₂, y₂)) - (x₁ - x₂)‖ := by
        rw [← Real.norm_of_nonneg hlam.le, ← norm_smul]
        congr 1; dsimp [π]; rw [smul_sub]; abel
      have htri : lam * ‖y₁ - y₂‖ ≤ 3 * ‖π (x₁, y₁) - π (x₂, y₂)‖ := by
        linarith [norm_sub_le (π (x₁, y₁) - π (x₂, y₂)) (x₁ - x₂)]
      rwa [div_mul_eq_mul_div, le_div_iff₀' hlam]
    refine ⟨hx_le, ?_⟩
    change max ‖x₁ - x₂‖ ‖y₁ - y₂‖ ≤ max 2 (3 / lam) * ‖π (x₁, y₁) - π (x₂, y₂)‖
    exact max_le (hx_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (hy_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  have hπ_inj : Set.InjOn π G := fun q₁ hq₁ q₂ hq₂ heq ↦ by
    have h0 := (hlip_G q₁ hq₁ q₂ hq₂).2
    rw [heq, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
    exact h0
  have hD_closed : IsClosed D := by
    rw [← isSeqClosed_iff_isClosed]
    intro pseq pLim hp_mem hp_tend
    choose qseq hq_mem hq_eq using hp_mem
    let C : ℝ := max 2 (3 / lam)
    have hq_cauchy : CauchySeq qseq := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hp_tend.cauchySeq (ε / C) (div_pos hε hC_pos)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      refine ((hlip_G (qseq m) (hq_mem m) (qseq n) (hq_mem n)).2).trans_lt ?_
      rw [hq_eq m, hq_eq n, ← dist_eq_norm]
      exact (lt_div_iff₀' hC_pos).mp (hN m hm n hn)
    obtain ⟨qLim, hq_tend⟩ := cauchySeq_tendsto_of_complete hq_cauchy
    have hqLim_G : qLim ∈ G := hG_closed.mem_of_tendsto hq_tend (Eventually.of_forall hq_mem)
    have hπ_cont : Continuous π := continuous_fst.add (continuous_const.smul continuous_snd)
    have hπ_eq : π qLim = pLim := tendsto_nhds_unique
      ((hπ_cont.tendsto qLim).comp hq_tend) (hp_tend.congr fun n ↦ (hq_eq n).symm)
    exact ⟨qLim, hqLim_G, hπ_eq⟩
  have hnormal_zero : ∀ qHat ∈ G ∩ U_G, ∀ ξ ∈ VariationalAnalysis.frechetNormalCone D (π qHat),
      ξ = 0 := by
    rintro ⟨xHat, yHat⟩ ⟨hq_G, hq_UG⟩ ξ hξ
    let uStar : X := (InnerProductSpace.toDual ℝ X).symm ξ
    have hu_eq : innerSL ℝ uStar = ξ := innerSL_toDual_symm_eq ξ
    have hmem_cod : uStar ∈
        VariationalAnalysis.innerRegularCoderivative T xHat yHat (-lam • uStar) := by
      rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
        VariationalAnalysis.mem_regularCoderivative_iff]
      have hcone_eq : VariationalAnalysis.frechetNormalCone (SetValuedMap.graph T) (xHat, yHat) =
          VariationalAnalysis.frechetNormalCone G (xHat, yHat) :=
        frechetNormalCone_congr_of_inter_nhds (hUG_open.mem_nhds hq_UG)
          (by rw [setValuedMap_graph_eq_monotoneGraph, hG_eq.symm])
      rw [hcone_eq, VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
      refine ⟨hq_G, fun ε hε ↦ ?_⟩
      let M : ℝ := 1 + lam
      have hM_pos : 0 < M := by dsimp [M]; positivity
      obtain ⟨δ_D, hδ_D, hball_D⟩ :=
        (VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos.mp hξ).2 (ε / M)
          (div_pos hε hM_pos)
      refine ⟨δ_D / M, div_pos hδ_D hM_pos, fun q hqG hq_dist ↦ ?_⟩
      have hπ_le : ‖π q - π (xHat, yHat)‖ ≤ M * ‖q - (xHat, yHat)‖ := by
        rw [show π q - π (xHat, yHat) = (q.1 - xHat) + lam • (q.2 - yHat) by
          dsimp [π]; rw [smul_sub]; abel]
        calc ‖(q.1 - xHat) + lam • (q.2 - yHat)‖
            ≤ ‖q.1 - xHat‖ + ‖lam • (q.2 - yHat)‖ := norm_add_le _ _
          _ = ‖q.1 - xHat‖ + lam * ‖q.2 - yHat‖ := by
              rw [norm_smul, Real.norm_of_nonneg hlam.le]
          _ ≤ ‖q - (xHat, yHat)‖ + lam * ‖q - (xHat, yHat)‖ :=
              add_le_add (norm_fst_le (q - (xHat, yHat)))
                (mul_le_mul_of_nonneg_left (norm_snd_le (q - (xHat, yHat))) hlam.le)
          _ = M * ‖q - (xHat, yHat)‖ := by dsimp [M]; ring
      have htest := hball_D (π q) ⟨q, hqG, rfl⟩
        (hπ_le.trans_lt ((lt_div_iff₀' hM_pos).mp hq_dist))
      have heval : ((innerSL ℝ uStar).comp (.fst ℝ X X) -
          (innerSL ℝ (-lam • uStar)).comp (.snd ℝ X X)) (q - (xHat, yHat)) =
          ξ (π q - π (xHat, yHat)) := by
        rw [← hu_eq]
        change ⟪uStar, q.1 - xHat⟫_ℝ - ⟪-lam • uStar, q.2 - yHat⟫_ℝ =
          ⟪uStar, (q.1 + lam • q.2) - (xHat + lam • yHat)⟫_ℝ
        rw [show (q.1 + lam • q.2) - (xHat + lam • yHat) = (q.1 - xHat) + lam • (q.2 - yHat) by
          rw [smul_sub]; abel, inner_add_right, real_inner_smul_right, real_inner_smul_left]
        ring
      rw [heval]
      exact htest.trans ((mul_le_mul_of_nonneg_left hπ_le (by positivity)).trans_eq
        (by rw [← mul_assoc, div_mul_cancel₀ ε hM_pos.ne']))
    have hq_T : (xHat, yHat) ∈ U_G ∩ MonotoneOperator.graph T := by
      have hm : (xHat, yHat) ∈ MonotoneOperator.graph T ∩ U_G := hG_eq ▸ ⟨hq_G, hq_UG⟩
      exact ⟨hm.2, hm.1⟩
    have hnn := hpsd hq_T hmem_cod
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hnn
    have hu_sq : ‖uStar‖ ^ 2 ≤ 0 := by
      by_contra hlt; push Not at hlt; nlinarith
    have hu0 : uStar = 0 := sq_eq_zero_iff.mp (le_antisymm hu_sq (sq_nonneg _)) |> norm_eq_zero.mp
    rw [← hu_eq, hu0, map_zero]
  have hball_sub : ∀ R > (0 : ℝ), (∀ q ∈ G, ‖π q - π (xBar, yBar)‖ < 3 * R → q ∈ U_G) →
      Metric.ball (π (xBar, yBar)) R ⊆ D := by
    intro R _ hR z₀ hz₀_ball
    by_contra hz₀_not
    have hpBar_D : π (xBar, yBar) ∈ D := ⟨(xBar, yBar), hbar, rfl⟩
    let d : ℝ := Metric.infDist z₀ D
    have hz₀_ncl : z₀ ∉ closure D := by rwa [hD_closed.closure_eq]
    have hd_pos : 0 < d := (Metric.infDist_pos_iff_notMem_closure ⟨_, hpBar_D⟩).mp hz₀_ncl
    have hd_lt_R : d < R :=
      (Metric.infDist_le_dist_of_mem hpBar_D).trans_lt (Metric.mem_ball.mp hz₀_ball)
    let ε : ℝ := (3 / 128) * d ^ 2
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    let η : ℝ := min (d / 2) (ε / (3 * d))
    have hη_pos : 0 < η := lt_min (half_pos hd_pos) (by positivity)
    obtain ⟨p₀, hp₀_D, hp₀_dist⟩ :=
      (Metric.infDist_lt_iff ⟨_, hpBar_D⟩).mp (lt_add_of_pos_right d hη_pos)
    rw [dist_comm, dist_eq_norm] at hp₀_dist
    have hp₀_lt1 : ‖p₀ - z₀‖ < (3 / 2) * d := by linarith [min_le_left (d / 2) (ε / (3 * d))]
    classical
    let Φ : X → EReal := fun p ↦ if p ∈ D then ((‖p - z₀‖ ^ 2 : ℝ) : EReal) else ⊤
    have hΦ_lsc : LowerSemicontinuous Φ :=
      lowerSemicontinuous_ite_closed hD_closed
        (((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
    have hΦ_lb : ∀ p ∈ D, d ^ 2 ≤ ‖p - z₀‖ ^ 2 := fun p hp ↦ by
      simpa [dist_comm z₀ p, dist_eq_norm] using
        pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem (x := z₀) hp) 2
    have hΦ_p₀ : Φ p₀ = ((‖p₀ - z₀‖ ^ 2 : ℝ) : EReal) := by simp [Φ, hp₀_D]
    have hΦ_min : ∀ y : X, Φ p₀ ≤ Φ y + (ε : EReal) := fun y ↦ by
      have hp₀_sq : ‖p₀ - z₀‖ ^ 2 ≤ d ^ 2 + ε := by
        have hsq : ‖p₀ - z₀‖ ^ 2 ≤ (d + η) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hp₀_dist.le 2
        have hη1 : η ≤ d / 2 := min_le_left _ _
        have hη2 : 3 * d * η ≤ ε :=
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
            (mul_div_cancel₀ ε (by positivity))
        nlinarith
      rw [hΦ_p₀]; dsimp [Φ]; split_ifs with hy
      · exact (EReal.coe_add (‖y - z₀‖ ^ 2) ε).symm ▸ EReal.coe_le_coe_iff.mpr
          (by linarith [hΦ_lb y hy])
      · rw [EReal.top_add_coe]; exact le_top
    obtain ⟨pHat, ψ, gBP, hpHat_dist, _, hpHat_val, hmin_pHat, hψ_deriv, hgBP_norm⟩ :=
      exists_borwein_preiss_min zero_lt_one zero_lt_one
        (fun y : X ↦ ⟨by simp, by simp⟩) norm_zero norm_neg norm_add_le
        (fun y ↦ (hasFDerivAt_norm_sq_hilbert y).differentiableAt) hΦ_lsc
        ⟨0, fun y ↦ by dsimp [Φ]; split_ifs <;> [exact EReal.coe_nonneg.mpr (sq_nonneg _);
          exact le_top]⟩
        hε_pos (half_pos hd_pos) (by rw [hΦ_p₀]; exact EReal.coe_ne_top _) hΦ_min
    have hpHat_D : pHat ∈ D := by
      by_contra hnot
      simp only [Φ, hnot, ↓reduceIte, EReal.top_add_coe, hΦ_p₀] at hpHat_val
      exact absurd hpHat_val (not_le_of_gt (EReal.coe_lt_top _))
    have hgBP_le : ‖gBP‖ ≤ d / 2 := hgBP_norm.trans_eq (by
      dsimp [ε]; field_simp [hd_pos.ne']; ring)
    obtain ⟨qHat, hqHat_G, hqHat_eq⟩ := id hpHat_D
    have hpHat_lt_3R : ‖π qHat - π (xBar, yBar)‖ < 3 * R := by
      rw [hqHat_eq]
      have hz₀_lt : ‖z₀ - π (xBar, yBar)‖ < R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz₀_ball
      have htri1 := norm_add_le (pHat - p₀) (p₀ - π (xBar, yBar))
      have htri2 := norm_add_le (p₀ - z₀) (z₀ - π (xBar, yBar))
      rw [sub_add_sub_cancel] at htri1 htri2
      linarith
    have hqHat_UG : qHat ∈ U_G := hR qHat hqHat_G hpHat_lt_3R
    have hmin_on : IsLocalMinOn (fun p : X ↦ ‖p - z₀‖ ^ 2 + ψ p) D pHat :=
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun p hp ↦ by
        have hm := hmin_pHat p
        simp only [Φ, hpHat_D, hp, ↓reduceIte] at hm
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
        exact hm
    have hcone := neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hpHat_D hmin_on ((hasFDerivAt_norm_sub_sq_hilbert z₀ pHat).add hψ_deriv)
    have hcone_q : (-(((2 : ℝ) • innerSL ℝ (pHat - z₀)) + gBP)) ∈
        frechetNormalCone D (π qHat) := by rwa [hqHat_eq]
    have hzero := hnormal_zero qHat ⟨hqHat_G, hqHat_UG⟩ _ hcone_q
    have heval0 : (-(((2 : ℝ) • innerSL ℝ (pHat - z₀)) + gBP)) (pHat - z₀) = 0 :=
      DFunLike.congr_fun hzero (pHat - z₀)
    have hexp : (-(((2 : ℝ) • innerSL ℝ (pHat - z₀)) + gBP)) (pHat - z₀) =
        -2 * ‖pHat - z₀‖ ^ 2 - gBP (pHat - z₀) := by
      change -(2 * ⟪pHat - z₀, pHat - z₀⟫_ℝ + gBP (pHat - z₀)) = _
      rw [real_inner_self_eq_norm_sq]; ring
    rw [hexp] at heval0
    have hgBP_app : |gBP (pHat - z₀)| ≤ (d / 2) * ‖pHat - z₀‖ :=
      ((Real.norm_eq_abs _).symm.le.trans (gBP.le_opNorm _)).trans
        (mul_le_mul_of_nonneg_right hgBP_le (norm_nonneg _))
    have hd_le_norm : d ≤ ‖pHat - z₀‖ := by
      simpa [dist_comm z₀ pHat, dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z₀) hpHat_D
    nlinarith [(abs_le.mp hgBP_app).1]
  refine ⟨hlip_G, hball_sub, ?_⟩
  intro B₀ hB₀_open hB₀_conv hB₀_sub hB₀_UG
  classical
  let J : X → X := fun p ↦ if hp : p ∈ D then (Classical.choose hp).1 else 0
  have hJ_apply : ∀ q ∈ G, J (π q) = q.1 := fun q hq ↦ by
    have hp : π q ∈ D := ⟨q, hq, rfl⟩
    have hJ_eq : J (π q) = (Classical.choose hp).1 := by simp only [J, hp, ↓reduceDIte]
    have hspec := Classical.choose_spec hp
    rw [hJ_eq, hπ_inj hspec.1 hq hspec.2]
  have hJ_pair : ∀ p ∈ D, (J p, lam⁻¹ • (p - J p)) ∈ G ∧ π (J p, lam⁻¹ • (p - J p)) = p := by
    intro p hp
    let qp : X × X := Classical.choose hp
    have hqp_G : qp ∈ G := (Classical.choose_spec hp).1
    have hqp_π : qp.1 + lam • qp.2 = p := (Classical.choose_spec hp).2
    have hJ_eq : J p = qp.1 := by simp only [J, hp, ↓reduceDIte, qp]
    have hy_eq : lam⁻¹ • (p - qp.1) = qp.2 := by
      rw [← hqp_π, add_sub_cancel_left, inv_smul_smul₀ hlam.ne']
    have hpair_eq : (J p, lam⁻¹ • (p - J p)) = qp := by
      rw [hJ_eq, hy_eq, Prod.mk.eta]
    rw [hpair_eq]
    exact ⟨hqp_G, hqp_π⟩
  let M : X → X := fun p ↦ J p - (1 / 2 : ℝ) • p
  have hM_lip_bound : ∀ p₁ ∈ B₀, ∀ p₂ ∈ B₀, ‖M p₁ - M p₂‖ ≤ (5 / 2 : ℝ) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨hq₁_G, hq₁_π⟩ := hJ_pair p₁ (hB₀_sub hp₁)
    obtain ⟨hq₂_G, hq₂_π⟩ := hJ_pair p₂ (hB₀_sub hp₂)
    have hJ_le : ‖J p₁ - J p₂‖ ≤ 2 * ‖p₁ - p₂‖ := by
      have h0 := (hlip_G _ hq₁_G _ hq₂_G).1
      rwa [hq₁_π, hq₂_π] at h0
    dsimp [M]
    rw [show (J p₁ - (1 / 2 : ℝ) • p₁) - (J p₂ - (1 / 2 : ℝ) • p₂) =
      (J p₁ - J p₂) - (1 / 2 : ℝ) • (p₁ - p₂) by rw [smul_sub]; abel]
    calc ‖(J p₁ - J p₂) - (1 / 2 : ℝ) • (p₁ - p₂)‖
        ≤ ‖J p₁ - J p₂‖ + ‖(1 / 2 : ℝ) • (p₁ - p₂)‖ := norm_sub_le _ _
      _ = ‖J p₁ - J p₂‖ + (1 / 2) * ‖p₁ - p₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ 2 * ‖p₁ - p₂‖ + (1 / 2) * ‖p₁ - p₂‖ := add_le_add hJ_le le_rfl
      _ = (5 / 2) * ‖p₁ - p₂‖ := by ring
  have hM_half : ∀ p₁ ∈ B₀, ∀ p₂ ∈ B₀, ∀ vStar : X,
      ⟪vStar, M p₁ - M p₂⟫_ℝ ≤ ((1 / 2 : ℝ) * ‖vStar‖) * ‖p₁ - p₂‖ := by
    intro p₁ hp₁ p₂ hp₂ vStar
    let f : X → ℝ := fun p ↦ ⟪vStar, M p⟫_ℝ
    let Lf : ℝ≥0 := ⟨(5 / 2 : ℝ) * ‖vStar‖, by positivity⟩
    have hf_lip : LipschitzOnWith Lf f B₀ :=
      LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]; dsimp [f]; rw [← inner_sub_right]
        refine (abs_real_inner_le_norm vStar (M z₁ - M z₂)).trans ?_
        have hmul := mul_le_mul_of_nonneg_left (hM_lip_bound z₁ hz₁ z₂ hz₂) (norm_nonneg vStar)
        change _ ≤ ((5 / 2 : ℝ) * ‖vStar‖) * ‖z₁ - z₂‖
        linarith
    have hf_sub : ∀ p ∈ B₀, ∀ ζ ∈ frechetSubdiff (fun z ↦ (f z : EReal)) p,
        ‖ζ‖ ≤ (1 / 2 : ℝ) * ‖vStar‖ := by
      intro p hp ζ hζ
      let x₀ : X := J p
      let y₀ : X := lam⁻¹ • (p - J p)
      obtain ⟨hq₀_G, hq₀_π⟩ := hJ_pair p (hB₀_sub hp)
      have hp_eq_xy : x₀ + lam • y₀ = p := hq₀_π
      have hq₀_UG : (x₀, y₀) ∈ U_G := hB₀_UG (x₀, y₀) hq₀_G (hq₀_π.symm ▸ hp)
      let z₀ : X := (InnerProductSpace.toDual ℝ X).symm ζ
      have hz₀_norm : ‖z₀‖ = ‖ζ‖ := (InnerProductSpace.toDual ℝ X).symm.norm_map ζ
      have hz₀_eval : innerSL ℝ z₀ = ζ := innerSL_toDual_symm_eq ζ
      let uStar : X := z₀ + (1 / 2 : ℝ) • vStar
      have hcod : uStar - vStar ∈ innerRegularCoderivative T x₀ y₀ (-lam • uStar) := by
        rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff]
        have hcone_eq : frechetNormalCone (SetValuedMap.graph T) (x₀, y₀) =
            frechetNormalCone G (x₀, y₀) :=
          frechetNormalCone_congr_of_inter_nhds (hUG_open.mem_nhds hq₀_UG)
            (by rw [setValuedMap_graph_eq_monotoneGraph, hG_eq.symm])
        rw [hcone_eq, mem_frechetNormalCone_iff_exists_pos]
        refine ⟨hq₀_G, fun ε hε ↦ ?_⟩
        let C₁ : ℝ := 1 + lam
        have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
        obtain ⟨δ_p, hδ_p, hball_p⟩ := Metric.eventually_nhds_iff.mp
          ((mem_frechetSubdiff_coe_iff.mp hζ) (ε / C₁) (div_pos hε hC₁_pos))
        refine ⟨δ_p / C₁, div_pos hδ_p hC₁_pos, fun q hqG hq_dist ↦ ?_⟩
        let p' : X := π q
        have hp'_sub : p' - p = (q.1 - x₀) + lam • (q.2 - y₀) := by
          rw [← hp_eq_xy]; dsimp [p', π]; rw [smul_sub]; abel
        have hp'_le : ‖p' - p‖ ≤ C₁ * ‖q - (x₀, y₀)‖ := by
          rw [hp'_sub]
          calc ‖(q.1 - x₀) + lam • (q.2 - y₀)‖
              ≤ ‖q.1 - x₀‖ + ‖lam • (q.2 - y₀)‖ := norm_add_le _ _
            _ = ‖q.1 - x₀‖ + lam * ‖q.2 - y₀‖ := by rw [norm_smul, Real.norm_of_nonneg hlam.le]
            _ ≤ ‖q - (x₀, y₀)‖ + lam * ‖q - (x₀, y₀)‖ :=
                add_le_add (norm_fst_le (q - (x₀, y₀)))
                  (mul_le_mul_of_nonneg_left (norm_snd_le (q - (x₀, y₀))) hlam.le)
            _ = C₁ * ‖q - (x₀, y₀)‖ := by dsimp [C₁]; ring
        have hsub_ineq := hball_p (by
          rw [dist_eq_norm]; exact hp'_le.trans_lt ((lt_div_iff₀' hC₁_pos).mp hq_dist))
        have hJ_q : J p' = q.1 := hJ_apply q hqG
        have heval : ((innerSL ℝ (uStar - vStar)).comp (.fst ℝ X X) -
            (innerSL ℝ (-lam • uStar)).comp (.snd ℝ X X)) (q - (x₀, y₀)) =
            ζ (p' - p) - (f p' - f p) := by
          rw [← hz₀_eval]
          change ⟪uStar - vStar, q.1 - x₀⟫_ℝ - ⟪-lam • uStar, q.2 - y₀⟫_ℝ =
            ⟪z₀, p' - p⟫_ℝ - (⟪vStar, J p' - (1 / 2 : ℝ) • p'⟫_ℝ -
              ⟪vStar, J p - (1 / 2 : ℝ) • p⟫_ℝ)
          have hlhs : ⟪uStar - vStar, q.1 - x₀⟫_ℝ - ⟪-lam • uStar, q.2 - y₀⟫_ℝ =
              ⟪z₀, q.1 - x₀⟫_ℝ - (1 / 2 : ℝ) * ⟪vStar, q.1 - x₀⟫_ℝ +
                lam * ⟪z₀, q.2 - y₀⟫_ℝ + (lam / 2) * ⟪vStar, q.2 - y₀⟫_ℝ := by
            dsimp [uStar]
            rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              inner_add_left, real_inner_smul_left]
            ring
          have hrhs1 : ⟪z₀, p' - p⟫_ℝ = ⟪z₀, q.1 - x₀⟫_ℝ + lam * ⟪z₀, q.2 - y₀⟫_ℝ := by
            rw [hp'_sub, inner_add_right, real_inner_smul_right]
          have hrhs2 : ⟪vStar, J p' - (1 / 2 : ℝ) • p'⟫_ℝ -
              ⟪vStar, J p - (1 / 2 : ℝ) • p⟫_ℝ =
              (1 / 2 : ℝ) * ⟪vStar, q.1 - x₀⟫_ℝ - (lam / 2) * ⟪vStar, q.2 - y₀⟫_ℝ := by
            rw [hJ_q, show J p = x₀ from rfl, ← inner_sub_right,
              show (q.1 - (1 / 2 : ℝ) • p') - (x₀ - (1 / 2 : ℝ) • p) =
                (q.1 - x₀) - (1 / 2 : ℝ) • (p' - p) by rw [smul_sub]; abel,
              hp'_sub, inner_sub_right, real_inner_smul_right, inner_add_right,
              real_inner_smul_right]
            ring
          rw [hlhs, hrhs1, hrhs2]
          ring
        rw [heval]
        have hstep : ζ (p' - p) - (f p' - f p) ≤ (ε / C₁) * ‖p' - p‖ := by linarith
        exact hstep.trans ((mul_le_mul_of_nonneg_left hp'_le (by positivity)).trans_eq
          (by rw [← mul_assoc, div_mul_cancel₀ ε hC₁_pos.ne']))
      have hq₀_T : (x₀, y₀) ∈ U_G ∩ MonotoneOperator.graph T := by
        have hm : (x₀, y₀) ∈ MonotoneOperator.graph T ∩ U_G := hG_eq ▸ ⟨hq₀_G, hq₀_UG⟩
        exact ⟨hm.2, hm.1⟩
      have hnn := hpsd hq₀_T hcod
      rw [real_inner_smul_right] at hnn
      have hprod_le : ⟪uStar - vStar, uStar⟫_ℝ ≤ 0 := by
        by_contra hlt; push Not at hlt; nlinarith
      have hdiff_sq : ⟪uStar - vStar, uStar⟫_ℝ = ‖z₀‖ ^ 2 - (1 / 4 : ℝ) * ‖vStar‖ ^ 2 := by
        have hu_sub : uStar - vStar = z₀ - (1 / 2 : ℝ) • vStar := by
          dsimp [uStar]
          calc z₀ + (1 / 2 : ℝ) • vStar - vStar
              = z₀ + ((1 / 2 : ℝ) • vStar - (1 : ℝ) • vStar) := by rw [one_smul, add_sub_assoc]
            _ = z₀ + (-1 / 2 : ℝ) • vStar := by rw [← sub_smul]; norm_num
            _ = z₀ - (1 / 2 : ℝ) • vStar := by rw [neg_div, neg_smul, ← sub_eq_add_neg]
        rw [hu_sub]
        dsimp [uStar]
        rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm vStar z₀, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        ring
      rw [hdiff_sq, hz₀_norm] at hprod_le
      nlinarith [norm_nonneg ζ, norm_nonneg vStar]
    have hdiff_le := sub_le_mul_norm_of_frechetSubdiff_norm_le hB₀_open hf_lip (by positivity)
      hf_sub (hB₀_conv.segment_subset hp₂ hp₁)
    dsimp [f] at hdiff_le
    rwa [← inner_sub_right] at hdiff_le
  intro ⟨x₁, y₁⟩ hq₁ ⟨x₂, y₂⟩ hq₂ hp₁_B₀ hp₂_B₀
  let p₁ : X := π (x₁, y₁)
  let p₂ : X := π (x₂, y₂)
  have hM_norm : ‖M p₁ - M p₂‖ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ := by
    have h1 := hM_half p₁ hp₁_B₀ p₂ hp₂_B₀ (M p₁ - M p₂)
    rw [real_inner_self_eq_norm_sq] at h1
    rcases eq_or_lt_of_le (norm_nonneg (M p₁ - M p₂)) with h0 | hpos
    · rw [← h0]; positivity
    · nlinarith
  have hM_sq : ‖M p₁ - M p₂‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hM_norm 2
    linarith [show ((1 / 2 : ℝ) * ‖p₁ - p₂‖) ^ 2 = (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 by ring]
  have hJ₁ : J p₁ = x₁ := hJ_apply (x₁, y₁) hq₁
  have hJ₂ : J p₂ = x₂ := hJ_apply (x₂, y₂) hq₂
  have hM_exp : ‖M p₁ - M p₂‖ ^ 2 =
      ‖x₁ - x₂‖ ^ 2 - ⟪x₁ - x₂, p₁ - p₂⟫_ℝ + (1 / 4 : ℝ) * ‖p₁ - p₂‖ ^ 2 := by
    have hm_sub : M p₁ - M p₂ = (x₁ - x₂) - (1 / 2 : ℝ) • (p₁ - p₂) := by
      dsimp [M]; rw [hJ₁, hJ₂, smul_sub]; abel
    rw [hm_sub, ← real_inner_self_eq_norm_sq ((x₁ - x₂) - (1 / 2 : ℝ) • (p₁ - p₂)),
      ← real_inner_self_eq_norm_sq (x₁ - x₂), ← real_inner_self_eq_norm_sq (p₁ - p₂)]
    rw [inner_sub_left, inner_sub_right (x₁ - x₂), inner_sub_right ((1 / 2 : ℝ) • (p₁ - p₂)),
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (p₁ - p₂) (x₁ - x₂)]
    ring
  have hfirm : ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, p₁ - p₂⟫_ℝ := by linarith
  have hp_exp : ⟪x₁ - x₂, p₁ - p₂⟫_ℝ = ‖x₁ - x₂‖ ^ 2 + lam * ⟪x₁ - x₂, y₁ - y₂⟫_ℝ := by
    rw [show p₁ - p₂ = (x₁ - x₂) + lam • (y₁ - y₂) by dsimp [p₁, p₂, π]; rw [smul_sub]; abel,
      inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
  rw [real_inner_comm]
  nlinarith

/-- Every globally maximal monotone operator on a real Hilbert space has globally
positive-semidefinite regular coderivative. -/
private lemma isCoderivativePosSemidef_of_isMaximalMonotone {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {T : X → Set X}
    (hT : MonotoneOperator.IsMaximalMonotone T) :
    IsCoderivativePosSemidef T := by
  rw [isCoderivativePosSemidef_iff]
  intro u v huv w z hz
  rcases eq_or_ne z w with rfl | hzw
  · exact real_inner_self_nonneg
  have hD_pos : 0 < ‖z - w‖ := norm_sub_pos_iff.mpr hzw
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  let ε : ℝ := ε' / (2 * ‖z - w‖)
  have hε_pos : 0 < ε := div_pos hε' (by positivity)
  rw [mem_innerRegularCoderivative_iff, mem_regularCoderivative_iff,
    mem_frechetNormalCone_iff_exists_pos] at hz
  obtain ⟨δ, hδ, hball⟩ := hz.2 ε hε_pos
  let t : ℝ := δ / (4 * ‖z - w‖)
  have ht_pos : 0 < t := div_pos hδ (by positivity)
  let p : X := (u + v) + t • (z - w)
  let x_t : X := MonotoneOperator.resolvent T 1 p
  let y_t : X := p - x_t
  have hy_t : y_t ∈ T x_t := by simpa [y_t, x_t] using hT.sub_resolvent_mem zero_lt_one p
  have hu_res : u = MonotoneOperator.resolvent T 1 (u + v) :=
    (hT.eq_resolvent_iff_mem zero_lt_one).mpr (by simpa using huv)
  have hx_dist : ‖x_t - u‖ ≤ t * ‖z - w‖ := by
    have hd := (hT.isFirmlyNonexpansive_resolvent zero_lt_one).lipschitzWith_one.dist_le_mul
      p (u + v)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hu_res] at hd
    exact hd.trans_eq (by dsimp [p]; rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le])
  have hy_dist : ‖y_t - v‖ ≤ 2 * t * ‖z - w‖ := by
    have hy_sub : y_t - v = t • (z - w) - (x_t - u) := by dsimp [y_t, p]; abel
    rw [hy_sub]
    calc ‖t • (z - w) - (x_t - u)‖ ≤ ‖t • (z - w)‖ + ‖x_t - u‖ := norm_sub_le _ _
      _ = t * ‖z - w‖ + ‖x_t - u‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      _ ≤ t * ‖z - w‖ + t * ‖z - w‖ := add_le_add le_rfl hx_dist
      _ = 2 * t * ‖z - w‖ := by ring
  have hprod_le : ‖(x_t, y_t) - (u, v)‖ ≤ 2 * t * ‖z - w‖ := by
    change max ‖x_t - u‖ ‖y_t - v‖ ≤ 2 * t * ‖z - w‖
    exact max_le (hx_dist.trans (by nlinarith)) hy_dist
  have hprod_lt : ‖(x_t, y_t) - (u, v)‖ < δ :=
    hprod_le.trans_lt (by
      have heq : 2 * t * ‖z - w‖ = δ / 2 := by dsimp [t]; field_simp [hD_pos.ne']; ring
      rw [heq]; exact half_lt_self hδ)
  have hcone_ineq := hball (x_t, y_t) (SetValuedMap.mem_graph_iff.mpr hy_t) hprod_lt
  have heval : ((innerSL ℝ z).comp (.fst ℝ X X) - (innerSL ℝ w).comp (.snd ℝ X X))
      ((x_t, y_t) - (u, v)) = ⟪z, x_t - u⟫_ℝ - ⟪w, y_t - v⟫_ℝ := rfl
  rw [heval] at hcone_ineq
  have hupper_t : ⟪z, x_t - u⟫_ℝ - ⟪w, y_t - v⟫_ℝ ≤ t * ε' :=
    hcone_ineq.trans ((mul_le_mul_of_nonneg_left hprod_le hε_pos.le).trans_eq
      (by dsimp [ε]; field_simp [hD_pos.ne']))
  let ξ : X := t⁻¹ • (x_t - u)
  let η : X := t⁻¹ • (y_t - v)
  have hupper : ⟪z, ξ⟫_ℝ - ⟪w, η⟫_ℝ ≤ ε' := by
    dsimp [ξ, η]
    rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub]
    exact (inv_mul_le_iff₀ ht_pos).mpr hupper_t
  have hξη_mono : 0 ≤ ⟪ξ, η⟫_ℝ := by
    dsimp [ξ, η]
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr ht_pos.le)
      (mul_nonneg (inv_nonneg.mpr ht_pos.le) (hT.isSetMonotone hy_t huv))
  have hξ_eq : ξ = z - w - η := by
    have hsum : ξ + η = z - w := by
      dsimp [ξ, η]
      rw [← smul_add, show (x_t - u) + (y_t - v) = p - (u + v) by dsimp [y_t]; abel]
      dsimp [p]; rw [add_sub_cancel_left, inv_smul_smul₀ ht_pos.ne']
    exact eq_sub_of_add_eq hsum
  have hid : ⟪z, w⟫_ℝ + (⟪z, ξ⟫_ℝ - ⟪w, η⟫_ℝ) = ‖η - z‖ ^ 2 + ⟪ξ, η⟫_ℝ := by
    rw [hξ_eq, ← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_right, inner_sub_left,
      inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm η z]
    ring
  nlinarith [sq_nonneg ‖η - z‖]

end VariationalHelpers

/-! ### Coderivative Criteria for Global and Local Maximal Monotonicity -/

section CoderivativeCriteria

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Chieu–Lee–Mordukhovich–Nghia coderivative characterization of global maximal monotonicity**:
a proper set-valued operator $T : X \rightrightarrows X$ of closed graph on a real Hilbert space
$X$ is maximal monotone if and only if $T$ is globally hypomonotone with some modulus $r > 0$ and
its regular coderivative $\widehat{D}^* T$ is positive-semidefinite on $X$. -/
theorem isMaximalMonotone_iff_hypomonotone_and_coderivative_posSemidef {T : X → Set X}
    (hproper : IsProper T) (hclosed : IsClosed (MonotoneOperator.graph T)) :
    MonotoneOperator.IsMaximalMonotone T ↔
      (∃ r > (0 : ℝ), MonotoneOperator.IsSetHypomonotone r T) ∧ IsCoderivativePosSemidef T := by
  refine ⟨fun hT ↦ ⟨⟨1, zero_lt_one, hT.isSetMonotone.isSetHypomonotone zero_le_one⟩,
    isCoderivativePosSemidef_of_isMaximalMonotone hT⟩, ?_⟩
  rintro ⟨⟨r, hr, hhypo⟩, hpsd⟩
  obtain ⟨⟨xBar, yBar⟩, hbar⟩ := isProper_iff_graph_nonempty.mp hproper
  let lam : ℝ := 1 / (4 * r)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlam_r : lam * r ≤ 1 / 2 := by
    have heq : lam * r = 1 / 4 := by dsimp [lam]; field_simp [hr.ne']
    linarith
  obtain ⟨_, hball_D, hmono_B₀⟩ := closed_hypomonotone_coderivative_core (T := T)
    (G := MonotoneOperator.graph T) (U_G := Set.univ) hclosed hbar isOpen_univ rfl hlam hlam_r
    (fun x₁ y₁ x₂ y₂ h₁ h₂ ↦ by
      rw [real_inner_comm]
      exact MonotoneOperator.isSetHypomonotone_iff.mp hhypo h₁ h₂)
    (isCoderivativePosSemidef_iff_on_univ.mp hpsd)
  have hT_mono : MonotoneOperator.IsSetMonotone T := by
    rw [MonotoneOperator.isSetMonotone_iff]
    intro x₁ x₂ y₁ y₂ h₁ h₂
    rw [real_inner_comm]
    exact hmono_B₀ Set.univ isOpen_univ convex_univ
      (fun p _ ↦ hball_D (‖p - (xBar + lam • yBar)‖ + 1) (by positivity)
        (fun _ _ _ ↦ trivial)
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)))
      (fun _ _ _ ↦ trivial) (x₁, y₁) h₁ (x₂, y₂) h₂ trivial trivial
  have hsurj : ∀ p : X, ∃ x : X, p - x ∈ MonotoneOperator.opSmul lam T x := fun p ↦ by
    have hp_D : p ∈ (fun q : X × X ↦ q.1 + lam • q.2) '' MonotoneOperator.graph T :=
      hball_D (‖p - (xBar + lam • yBar)‖ + 1) (by positivity) (fun _ _ _ ↦ trivial)
        (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith))
    rcases hp_D with ⟨⟨x, y⟩, hxy, hp_eq⟩
    exact ⟨x, y, hxy, by dsimp at hp_eq; rw [← hp_eq, add_sub_cancel_left]⟩
  have hmax_lam : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.opSmul lam T) :=
    (MonotoneOperator.isSetMonotone_opSmul hlam.le hT_mono).isMaximalMonotone_of_surjective_id_add
      hsurj
  have hmax_inv := hmax_lam.opSmul (inv_pos.mpr hlam)
  rwa [MonotoneOperator.opSmul_smul, inv_mul_cancel₀ hlam.ne', MonotoneOperator.opSmul_one]
    at hmax_inv

/-- **Khanh–Khoa–Mordukhovich–Phat coderivative characterization of local maximal monotonicity**:
around a graph point $(\bar{x}, \bar{y}) \in \mathrm{gph}(T)$ where $\mathrm{gph}(T)$ is locally
closed on a real Hilbert space $X$, $T$ is locally maximal monotone around $(\bar{x}, \bar{y})$ if
and only if $T$ is locally hypomonotone around $(\bar{x}, \bar{y})$ with some modulus $r > 0$ and
its regular coderivative $\widehat{D}^* T$ is positive-semidefinite on a neighborhood of
$(\bar{x}, \bar{y})$. -/
theorem isHilbertLocallyMaximalAt_iff_locallyHypo_and_coderivPosSemidef
    {T : X → Set X} {xBar yBar : X} (hmem : yBar ∈ T xBar)
    (hlc : IsLocallyClosedAt (MonotoneOperator.graph T) (xBar, yBar)) :
    IsHilbertLocallyMaximalMonotoneAt T xBar yBar ↔
      (∃ r > (0 : ℝ), IsLocallyHypomonotoneAt r T xBar yBar) ∧
        ∃ W ∈ 𝓝 (xBar, yBar), IsCoderivativePosSemidefOn T W := by
  constructor
  · intro hmax
    refine ⟨⟨1, zero_lt_one, hmax.isHilbertLocallyMonotoneAt.isLocallyHypomonotoneAt zero_le_one⟩,
      ?_⟩
    rcases isHilbertLocallyMaximalMonotoneAt_iff.mp hmax with ⟨TBar, W₀, hTBar, hW₀, hEq₀⟩
    have hTBar_psd := isCoderivativePosSemidef_of_isMaximalMonotone hTBar
    refine ⟨interior W₀, interior_mem_nhds.mpr hW₀, ?_⟩
    rw [isCoderivativePosSemidefOn_iff]
    intro u v ⟨huv_int, huv_T⟩ w z hz
    have hW₀_nhds : W₀ ∈ 𝓝 (u, v) := mem_interior_iff_mem_nhds.mp huv_int
    have huv_bar : v ∈ TBar u := by
      have hm : (u, v) ∈ MonotoneOperator.graph TBar ∩ W₀ :=
        hEq₀.symm ▸ ⟨huv_T, interior_subset huv_int⟩
      exact MonotoneOperator.mem_graph_iff.mp hm.1
    rw [← innerRegularCoderivative_congr_of_inter_nhds hW₀_nhds hEq₀ w] at hz
    exact isCoderivativePosSemidef_iff.mp hTBar_psd huv_bar hz
  · rintro ⟨⟨r, hr, hhypo_loc⟩, ⟨W_psd, hW_psd, hpsd_W⟩⟩
    obtain ⟨Z, hZ_closed, hZ_ev⟩ := isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mp hlc
    rcases isLocallyHypomonotoneAt_iff.mp hhypo_loc with ⟨W_hypo, hW_hypo, hhypo_W⟩
    have hW_Z : {q : X × X | (q ∈ MonotoneOperator.graph T) = (q ∈ Z)} ∈ 𝓝 (xBar, yBar) := by
      filter_upwards [hZ_ev] with q hq
      simpa using hq
    obtain ⟨δ', hδ', hball_all⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hW_Z hW_hypo) hW_psd)
    let δ : ℝ := δ' / 2
    have hδ : 0 < δ := half_pos hδ'
    have hcb_sub : Metric.closedBall (xBar, yBar) δ ⊆ Metric.ball (xBar, yBar) δ' :=
      Metric.closedBall_subset_ball (half_lt_self hδ')
    let G : Set (X × X) := MonotoneOperator.graph T ∩ Metric.closedBall (xBar, yBar) δ
    let U_G : Set (X × X) := Metric.ball (xBar, yBar) δ
    have hG_eq_Z : G = Z ∩ Metric.closedBall (xBar, yBar) δ := by
      ext q
      simp only [G, Set.mem_inter_iff]
      refine ⟨fun ⟨hqT, hqB⟩ ↦ ⟨?_, hqB⟩, fun ⟨hqZ, hqB⟩ ↦ ⟨?_, hqB⟩⟩
      · exact ((hball_all (hcb_sub hqB)).1.1 : (q ∈ MonotoneOperator.graph T) = (q ∈ Z)).mp hqT
      · exact ((hball_all (hcb_sub hqB)).1.1 : (q ∈ MonotoneOperator.graph T) = (q ∈ Z)).mpr hqZ
    have hG_closed : IsClosed G := hG_eq_Z ▸ (hZ_closed.inter Metric.isClosed_closedBall)
    have hbar_G : (xBar, yBar) ∈ G :=
      ⟨MonotoneOperator.mem_graph_iff.mpr hmem, Metric.mem_closedBall_self hδ.le⟩
    have hG_inter_UG : G ∩ U_G = MonotoneOperator.graph T ∩ U_G := by
      ext q
      simp only [G, U_G, Set.mem_inter_iff]
      exact ⟨fun ⟨⟨hqT, _⟩, hqU⟩ ↦ ⟨hqT, hqU⟩,
        fun ⟨hqT, hqU⟩ ↦ ⟨⟨hqT, Metric.ball_subset_closedBall hqU⟩, hqU⟩⟩
    let lam : ℝ := 1 / (4 * r)
    have hlam : 0 < lam := by dsimp [lam]; positivity
    have hlam_r : lam * r ≤ 1 / 2 := by
      have heq : lam * r = 1 / 4 := by dsimp [lam]; field_simp [hr.ne']
      linarith
    have hG_hypo : ∀ ⦃x₁ y₁ x₂ y₂ : X⦄, (x₁, y₁) ∈ G → (x₂, y₂) ∈ G →
        -r * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ := fun x₁ y₁ x₂ y₂ h₁ h₂ ↦
      hhypo_W ⟨h₁.1, (hball_all (hcb_sub h₁.2)).1.2⟩ ⟨h₂.1, (hball_all (hcb_sub h₂.2)).1.2⟩
    have hUG_psd : IsCoderivativePosSemidefOn T U_G :=
      hpsd_W.mono fun q hq ↦ (hball_all (hcb_sub (Metric.ball_subset_closedBall hq))).2
    obtain ⟨hlip_G, hball_D, hmono_B₀⟩ := closed_hypomonotone_coderivative_core hG_closed hbar_G
      Metric.isOpen_ball hG_inter_UG hlam hlam_r hG_hypo hUG_psd
    let C_lip : ℝ := max 2 (3 / lam)
    have hC_pos : 0 < C_lip := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    let R : ℝ := δ / (4 * C_lip)
    have hR_pos : 0 < R := div_pos hδ (by positivity)
    let pBar : X := xBar + lam • yBar
    let B₀ : Set X := Metric.ball pBar R
    have hR_UG : ∀ q ∈ G, ‖(q.1 + lam • q.2) - pBar‖ < 3 * R → q ∈ U_G := by
      intro q hqG hq_lt
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖q - (xBar, yBar)‖
          ≤ C_lip * ‖(q.1 + lam • q.2) - pBar‖ := (hlip_G q hqG (xBar, yBar) hbar_G).2
        _ < C_lip * (3 * R) := mul_lt_mul_of_pos_left hq_lt hC_pos
        _ = (3 / 4) * δ := by dsimp [R]; field_simp [hC_pos.ne']
        _ < δ := by linarith
    have hB₀_sub : B₀ ⊆ (fun q : X × X ↦ q.1 + lam • q.2) '' G := hball_D R hR_pos hR_UG
    have hB₀_UG : ∀ q ∈ G, q.1 + lam • q.2 ∈ B₀ → q ∈ U_G := fun q hqG hpB₀ ↦ by
      have hp_lt : ‖(q.1 + lam • q.2) - pBar‖ < R := by
        simpa [B₀, Metric.mem_ball, dist_eq_norm] using hpB₀
      exact hR_UG q hqG (hp_lt.trans (by linarith))
    let W_star : Set (X × X) := U_G ∩ (fun q : X × X ↦ q.1 + lam • q.2) ⁻¹' B₀
    have hW_star_open : IsOpen W_star :=
      Metric.isOpen_ball.inter <| Metric.isOpen_ball.preimage
        (continuous_fst.add (continuous_const.smul continuous_snd))
    have hbar_W_star : (xBar, yBar) ∈ W_star :=
      ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hR_pos⟩
    have hTW_mono : IsHilbertMonotoneRel T W_star := by
      rw [isHilbertMonotoneRel_iff]
      intro x₁ x₂ y₁ y₂ hx₁ hx₂
      exact hmono_B₀ B₀ Metric.isOpen_ball (convex_ball pBar R) hB₀_sub hB₀_UG
        (x₁, y₁) ⟨hx₁.1, Metric.ball_subset_closedBall hx₁.2.1⟩
        (x₂, y₂) ⟨hx₂.1, Metric.ball_subset_closedBall hx₂.2.1⟩ hx₁.2.2 hx₂.2.2
    refine IsHilbertLocallyMaximalMonotoneTypeA.isHilbertLocallyMaximalMonotoneAt ?_
    rw [isHilbertLocallyMaximalMonotoneTypeA_iff_exists]
    refine ⟨W_star, hW_star_open.mem_nhds hbar_W_star, hTW_mono,
      fun S hS_mono hTS ↦ Set.Subset.antisymm hTS ?_⟩
    rintro ⟨x, y⟩ ⟨hxy_S, hxy_W⟩
    obtain ⟨⟨x', y'⟩, hq'_G, hq'_eq⟩ := hB₀_sub hxy_W.2
    have hq'_B₀ : x' + lam • y' ∈ B₀ := by dsimp at hq'_eq; rw [hq'_eq]; exact hxy_W.2
    have hq'_UG : (x', y') ∈ U_G := hB₀_UG (x', y') hq'_G hq'_B₀
    have hq'_TW : (x', y') ∈ MonotoneOperator.graph T ∩ W_star :=
      ⟨hq'_G.1, hq'_UG, hq'_B₀⟩
    have hineq : 0 ≤ ⟪y - y', x - x'⟫_ℝ :=
      isHilbertMonotoneRel_iff.mp hS_mono ⟨hxy_S, hxy_W⟩ (hTS hq'_TW)
    have hlam_ineq : 0 ≤ ⟪lam • (y - y'), x - x'⟫_ℝ := by
      rw [real_inner_smul_left]; exact mul_nonneg hlam.le hineq
    have hdiff : lam • (y - y') = -(x - x') := by
      have hp_eq : x' + lam • y' = x + lam • y := hq'_eq
      calc lam • (y - y') = (x + lam • y) - x - lam • y' := by rw [smul_sub]; abel
        _ = (x' + lam • y') - x - lam • y' := by rw [← hp_eq]
        _ = -(x - x') := by abel
    rw [hdiff, inner_neg_left, real_inner_self_eq_norm_sq] at hlam_ineq
    have hxx' : x = x' := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - x')]))
    have hyy' : y = y' := sub_eq_zero.mp <|
      (smul_eq_zero.mp (by rw [hdiff, hxx', sub_self, neg_zero])).resolve_left hlam.ne'
    rw [hxx', hyy']; exact hq'_TW

/-! ### Equivalence of Global and Local Maximal Monotonicity under Global Hypomonotonicity -/

/-- **Equivalence between global and local maximal monotonicity on Hilbert spaces**: for a proper
globally hypomonotone set-valued mapping $T : X \rightrightarrows X$ of closed graph on a real
Hilbert space $X$, $T$ is globally maximal monotone on $X$ if and only if $T$ is locally maximal
monotone around every point of its graph. -/
theorem isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt {T : X → Set X}
    (hproper : IsProper T) (hhypo : ∃ r > (0 : ℝ), MonotoneOperator.IsSetHypomonotone r T)
    (hclosed : IsClosed (MonotoneOperator.graph T)) :
    MonotoneOperator.IsMaximalMonotone T ↔
      ∀ u v : X, v ∈ T u → IsHilbertLocallyMaximalMonotoneAt T u v := by
  refine ⟨fun hT _ _ _ ↦ isHilbertLocallyMaximalMonotoneAt_iff.mpr ⟨T, Set.univ, hT,
    Filter.univ_mem, rfl⟩, fun hloc ↦ ?_⟩
  refine (isMaximalMonotone_iff_hypomonotone_and_coderivative_posSemidef hproper hclosed).mpr
    ⟨hhypo, isCoderivativePosSemidef_iff.mpr fun u v huv w z hz ↦ ?_⟩
  have hlc : IsLocallyClosedAt (MonotoneOperator.graph T) (u, v) :=
    ⟨Set.univ, Filter.univ_mem, MonotoneOperator.graph T, hclosed, rfl⟩
  obtain ⟨_, W, hW, hpsdW⟩ :=
    (isHilbertLocallyMaximalAt_iff_locallyHypo_and_coderivPosSemidef huv
      hlc).mp (hloc u v huv)
  exact isCoderivativePosSemidefOn_iff.mp hpsdW
    ⟨mem_of_mem_nhds hW, MonotoneOperator.mem_graph_iff.mpr huv⟩ hz

/-- Explicit-modulus form of `isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt` for
a proper closed-graph $r$-hypomonotone operator with $r > 0$. -/
theorem isMaximalMonotone_iff_forall_locallyMaximalAt_of_isSetHypomonotone
    {T : X → Set X} {r : ℝ} (hproper : IsProper T) (hr : 0 < r)
    (hhypo : MonotoneOperator.IsSetHypomonotone r T)
    (hclosed : IsClosed (MonotoneOperator.graph T)) :
    MonotoneOperator.IsMaximalMonotone T ↔
      ∀ u v : X, v ∈ T u → IsHilbertLocallyMaximalMonotoneAt T u v :=
  isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt hproper ⟨r, hr, hhypo⟩ hclosed

end CoderivativeCriteria

/-! ### Sharpness Counterexamples on $\mathbb{R}$ -/

section SharpnessRemarks

/-- Counterexample showing that graph closedness is essential for global-from-local maximal
monotonicity: $T(x) = \{0\}$ for $-1 < x < 1$ and $T(x) = \varnothing$ otherwise. -/
noncomputable def openIntervalZeroOp (x : ℝ) : Set ℝ :=
  if -1 < x ∧ x < 1 then {0} else ∅

/-- Definitional unfolding of `openIntervalZeroOp`. -/
theorem openIntervalZeroOp_def (x : ℝ) :
    openIntervalZeroOp x = if -1 < x ∧ x < 1 then {0} else ∅ := rfl

/-- Membership characterization for `openIntervalZeroOp`. -/
@[simp, grind =] theorem mem_openIntervalZeroOp_iff {x y : ℝ} :
    y ∈ openIntervalZeroOp x ↔ (-1 < x ∧ x < 1) ∧ y = 0 := by
  rw [openIntervalZeroOp_def]; split_ifs with hx <;> simp [hx]

/-- `openIntervalZeroOp` is proper. -/
theorem isProper_openIntervalZeroOp : IsProper openIntervalZeroOp :=
  isProper_iff_graph_nonempty.mpr ⟨(0, 0), by simp⟩

/-- `openIntervalZeroOp` is globally monotone on $\mathbb{R}$. -/
theorem isSetMonotone_openIntervalZeroOp : MonotoneOperator.IsSetMonotone openIntervalZeroOp := by
  rw [isSetMonotone_real_iff]
  intro x y u v hu hv
  rcases mem_openIntervalZeroOp_iff.mp hu with ⟨_, rfl⟩
  rcases mem_openIntervalZeroOp_iff.mp hv with ⟨_, rfl⟩
  simp

/-- `openIntervalZeroOp` is globally $1$-hypomonotone on $\mathbb{R}$. -/
theorem isSetHypomonotone_one_openIntervalZeroOp :
    MonotoneOperator.IsSetHypomonotone 1 openIntervalZeroOp :=
  isSetMonotone_openIntervalZeroOp.isSetHypomonotone zero_le_one

/-- `openIntervalZeroOp` is locally maximal monotone around every point of its graph. -/
theorem isHilbertLocallyMaximalMonotoneAt_openIntervalZeroOp :
    ∀ u v : ℝ, v ∈ openIntervalZeroOp u →
      IsHilbertLocallyMaximalMonotoneAt openIntervalZeroOp u v := by
  intro u v huv
  rcases mem_openIntervalZeroOp_iff.mp huv with ⟨hu, rfl⟩
  rw [isHilbertLocallyMaximalMonotoneAt_iff]
  refine ⟨MonotoneOperator.ofFun (0 : ℝ → ℝ), Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ,
    MonotoneOperator.isMaximalMonotone_zero,
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hu, trivial⟩, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, MonotoneOperator.mem_graph_iff, MonotoneOperator.mem_ofFun_iff,
    Pi.zero_apply, mem_openIntervalZeroOp_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true]
  tauto

/-- The graph $(-1, 1) \times \{0\}$ of `openIntervalZeroOp` is not closed in $\mathbb{R}^2$. -/
theorem not_isClosed_graph_openIntervalZeroOp :
    ¬ IsClosed (MonotoneOperator.graph openIntervalZeroOp) := by
  intro hcl
  let p : ℕ → ℝ × ℝ := fun n ↦ (1 - 1 / ((n : ℝ) + 2), 0)
  have hp_mem : ∀ n : ℕ, p n ∈ MonotoneOperator.graph openIntervalZeroOp := fun n ↦ by
    simp only [p, MonotoneOperator.mem_graph_iff, mem_openIntervalZeroOp_iff, and_true]
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by linarith, by linarith⟩
  have hp_tend : Tendsto p atTop (𝓝 ((1 : ℝ), (0 : ℝ))) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have hs : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      exact hs.congr fun n ↦ by push_cast; ring
    simpa using tendsto_const_nhds.sub h0
  have h1_mem := hcl.mem_of_tendsto hp_tend (Eventually.of_forall hp_mem)
  simp [MonotoneOperator.mem_graph_iff] at h1_mem

/-- `openIntervalZeroOp` is not globally maximal monotone on $\mathbb{R}$. -/
theorem not_isMaximalMonotone_openIntervalZeroOp :
    ¬ MonotoneOperator.IsMaximalMonotone openIntervalZeroOp := by
  rw [isMaximalMonotone_real_iff]
  rintro ⟨_, hmax⟩
  have hmem : (0 : ℝ) ∈ openIntervalZeroOp 1 :=
    hmax 1 0 fun y v hv ↦ by rcases mem_openIntervalZeroOp_iff.mp hv with ⟨_, rfl⟩; simp
  simp at hmem

/-- Counterexample showing that global hypomonotonicity is essential for global-from-local maximal
monotonicity: $T(x) = \mathbb{R}$ for $x \in \{0, 1\}$ and $T(x) = \varnothing$ otherwise. -/
noncomputable def twoVerticalLinesOp (x : ℝ) : Set ℝ :=
  if x = 0 ∨ x = 1 then Set.univ else ∅

/-- Definitional unfolding of `twoVerticalLinesOp`. -/
theorem twoVerticalLinesOp_def (x : ℝ) :
    twoVerticalLinesOp x = if x = 0 ∨ x = 1 then Set.univ else ∅ := rfl

/-- Membership characterization for `twoVerticalLinesOp`. -/
@[simp, grind =] theorem mem_twoVerticalLinesOp_iff {x y : ℝ} :
    y ∈ twoVerticalLinesOp x ↔ x = 0 ∨ x = 1 := by
  rw [twoVerticalLinesOp_def]; split_ifs with hx <;> simp [hx]

/-- `twoVerticalLinesOp` is proper. -/
theorem isProper_twoVerticalLinesOp : IsProper twoVerticalLinesOp :=
  isProper_iff_graph_nonempty.mpr ⟨(0, 0), by simp⟩

/-- The graph $\{0, 1\} \times \mathbb{R}$ of `twoVerticalLinesOp` is closed in $\mathbb{R}^2$. -/
theorem isClosed_graph_twoVerticalLinesOp :
    IsClosed (MonotoneOperator.graph twoVerticalLinesOp) := by
  have heq : MonotoneOperator.graph twoVerticalLinesOp =
      (Prod.fst ⁻¹' ({0} : Set ℝ)) ∪ (Prod.fst ⁻¹' ({1} : Set ℝ)) := by
    ext ⟨x, y⟩; simp [MonotoneOperator.mem_graph_iff]
  rw [heq]
  exact (isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_fst)

/-- `twoVerticalLinesOp` is locally maximal monotone around every point of its graph. -/
theorem isHilbertLocallyMaximalMonotoneAt_twoVerticalLinesOp :
    ∀ u v : ℝ, v ∈ twoVerticalLinesOp u →
      IsHilbertLocallyMaximalMonotoneAt twoVerticalLinesOp u v := by
  intro u v huv
  rcases mem_twoVerticalLinesOp_iff.mp huv with rfl | rfl
  · rw [isHilbertLocallyMaximalMonotoneAt_iff]
    refine ⟨VariationalAnalysis.convexNormalCone ({0} : Set ℝ), Set.Iio (1 / 2 : ℝ) ×ˢ Set.univ,
      MonotoneOperator.isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton
        (convex_singleton 0),
      (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨by norm_num, trivial⟩, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, MonotoneOperator.mem_graph_iff,
      VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff, forall_eq,
      mem_twoVerticalLinesOp_iff, Set.mem_prod, Set.mem_Iio, Set.mem_univ, and_true]
    refine ⟨fun ⟨⟨rfl, _⟩, hx⟩ ↦ ⟨Or.inl rfl, hx⟩, fun ⟨hor, hx⟩ ↦ ⟨⟨?_, ?_⟩, hx⟩⟩
    · rcases hor with rfl | rfl <;> [rfl; linarith]
    · rcases hor with rfl | rfl <;> [simp; linarith]
  · rw [isHilbertLocallyMaximalMonotoneAt_iff]
    refine ⟨VariationalAnalysis.convexNormalCone ({1} : Set ℝ), Set.Ioi (1 / 2 : ℝ) ×ˢ Set.univ,
      MonotoneOperator.isMaximalMonotone_convexNormalCone ⟨1, rfl⟩ isClosed_singleton
        (convex_singleton 1),
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨by norm_num, trivial⟩, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, MonotoneOperator.mem_graph_iff,
      VariationalAnalysis.mem_convexNormalCone_iff, Set.mem_singleton_iff, forall_eq,
      mem_twoVerticalLinesOp_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
    refine ⟨fun ⟨⟨rfl, _⟩, hx⟩ ↦ ⟨Or.inr rfl, hx⟩, fun ⟨hor, hx⟩ ↦ ⟨⟨?_, ?_⟩, hx⟩⟩
    · rcases hor with rfl | rfl <;> [linarith; rfl]
    · rcases hor with rfl | rfl <;> [linarith; simp]

/-- `twoVerticalLinesOp` is not globally $r$-hypomonotone on $\mathbb{R}$ for any $r > 0$. -/
theorem not_isSetHypomonotone_twoVerticalLinesOp :
    ∀ r > (0 : ℝ), ¬ MonotoneOperator.IsSetHypomonotone r twoVerticalLinesOp := by
  intro r _ hhypo
  have h1 : (-(r + 1) : ℝ) ∈ twoVerticalLinesOp 1 := by simp
  have h0 : (0 : ℝ) ∈ twoVerticalLinesOp 0 := by simp
  have hineq := MonotoneOperator.isSetHypomonotone_iff.mp hhypo h1 h0
  simp only [sub_zero, norm_one, one_pow, mul_one, RCLike.inner_apply, conj_trivial] at hineq
  linarith

/-- `twoVerticalLinesOp` is not globally maximal monotone on $\mathbb{R}$. -/
theorem not_isMaximalMonotone_twoVerticalLinesOp :
    ¬ MonotoneOperator.IsMaximalMonotone twoVerticalLinesOp := fun hmax ↦
  not_isSetHypomonotone_twoVerticalLinesOp 1 zero_lt_one
    (hmax.isSetMonotone.isSetHypomonotone zero_le_one)

end SharpnessRemarks

/-! ### Infinite-Dimensional Multi-Valued Intended-Domain Non-Vacuity Witness -/

section InfiniteDimensionalWitness

/-- Normal-cone multifunction of the closed unit ball in the infinite-dimensional real Hilbert
space $\ell^2(\mathbb{N})$. -/
noncomputable def lpUnitBallNormalOp : lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)

/-- Definitional unfolding of `lpUnitBallNormalOp`. -/
theorem lpUnitBallNormalOp_def :
    lpUnitBallNormalOp =
      VariationalAnalysis.convexNormalCone (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := rfl

/-- Membership characterization for `lpUnitBallNormalOp`. -/
@[simp, grind =] theorem mem_lpUnitBallNormalOp_iff {x v : lp (fun _ : ℕ ↦ ℝ) 2} :
    v ∈ lpUnitBallNormalOp x ↔
      x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ∧
        ∀ y ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1, ⟪v, y - x⟫_ℝ ≤ 0 :=
  VariationalAnalysis.mem_convexNormalCone_iff

/-- Joint intended-domain non-vacuity witness on $\ell^2(\mathbb{N})$ (`¬ FiniteDimensional`):
`lpUnitBallNormalOp` is proper, has proper effective domain (`≠ Set.univ`), is genuinely
multi-valued (`¬ IsAtMostSingleValued`), has closed graph, is $1$-hypomonotone, has globally
positive-semidefinite regular coderivative, is locally maximal monotone around every graph point,
and is globally maximal monotone. -/
theorem exists_infiniteDimensional_hilbertMaximal_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      IsProper lpUnitBallNormalOp ∧
      MonotoneOperator.effectiveDomain lpUnitBallNormalOp ≠ Set.univ ∧
      ¬ MonotoneOperator.IsAtMostSingleValued lpUnitBallNormalOp ∧
      IsClosed (MonotoneOperator.graph lpUnitBallNormalOp) ∧
      MonotoneOperator.IsSetHypomonotone 1 lpUnitBallNormalOp ∧
      IsCoderivativePosSemidef lpUnitBallNormalOp ∧
      (∀ u v, v ∈ lpUnitBallNormalOp u →
        IsHilbertLocallyMaximalMonotoneAt lpUnitBallNormalOp u v) ∧
      MonotoneOperator.IsMaximalMonotone lpUnitBallNormalOp := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let C : Set H := Metric.closedBall 0 1
  let e₀ : H := lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by dsimp [e₀]; rw [lp.norm_single (by norm_num), norm_one]
  have he₀_ne_zero : e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm ▸ one_ne_zero)
  have hmax : MonotoneOperator.IsMaximalMonotone lpUnitBallNormalOp := by
    rw [lpUnitBallNormalOp_def]
    exact MonotoneOperator.isMaximalMonotone_convexNormalCone
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall
      (convex_closedBall 0 1)
  have hproper : IsProper lpUnitBallNormalOp :=
    isProper_iff_graph_nonempty.mpr ⟨(0, 0), MonotoneOperator.mem_graph_iff.mpr <| by
      rw [lpUnitBallNormalOp_def]
      exact VariationalAnalysis.zero_mem_convexNormalCone
        (Metric.mem_closedBall_self zero_le_one)⟩
  have hdom_ne : MonotoneOperator.effectiveDomain lpUnitBallNormalOp ≠ Set.univ := by
    intro hdom
    have hmem : (2 : ℝ) • e₀ ∈ MonotoneOperator.effectiveDomain lpUnitBallNormalOp :=
      hdom ▸ trivial
    rcases MonotoneOperator.mem_effectiveDomain_iff.mp hmem with ⟨v, hv⟩
    have hnorm2 : ‖(2 : ℝ) • e₀‖ ≤ 1 := by
      simpa [mem_lpUnitBallNormalOp_iff, Metric.mem_closedBall, dist_zero_right] using hv.1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one] at hnorm2
    norm_num at hnorm2
  have hmulti : ¬ MonotoneOperator.IsAtMostSingleValued lpUnitBallNormalOp := by
    intro hsv
    have he₀_C : e₀ ∈ C := by simp [C, Metric.mem_closedBall, dist_zero_right, he₀_norm]
    have h0_mem : (0 : H) ∈ lpUnitBallNormalOp e₀ := by
      rw [lpUnitBallNormalOp_def]; exact VariationalAnalysis.zero_mem_convexNormalCone he₀_C
    have he₀_mem : e₀ ∈ lpUnitBallNormalOp e₀ := by
      rw [mem_lpUnitBallNormalOp_iff]
      refine ⟨he₀_C, fun y hy ↦ ?_⟩
      have hy_norm : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      rw [inner_sub_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
      have hcs : ⟪e₀, y⟫_ℝ ≤ 1 :=
        (real_inner_le_norm e₀ y).trans (by rw [he₀_norm, one_mul]; exact hy_norm)
      linarith
    exact he₀_ne_zero (hsv e₀ he₀_mem h0_mem)
  have hclosed : IsClosed (MonotoneOperator.graph lpUnitBallNormalOp) := by
    rw [← isSeqClosed_iff_isClosed]
    intro p p₀ hp_mem hp_tend
    rw [MonotoneOperator.mem_graph_iff, lpUnitBallNormalOp_def]
    exact VariationalAnalysis.convexNormalCone_closed_graph Metric.isClosed_closedBall
      ((continuous_fst.tendsto p₀).comp hp_tend) ((continuous_snd.tendsto p₀).comp hp_tend)
      (Eventually.of_forall fun k ↦ by
        rw [← lpUnitBallNormalOp_def]; exact MonotoneOperator.mem_graph_iff.mp (hp_mem k))
  have hhypo : MonotoneOperator.IsSetHypomonotone 1 lpUnitBallNormalOp :=
    hmax.isSetMonotone.isSetHypomonotone zero_le_one
  have hpsd : IsCoderivativePosSemidef lpUnitBallNormalOp :=
    ((isMaximalMonotone_iff_hypomonotone_and_coderivative_posSemidef hproper hclosed).mp hmax).2
  have hloc : ∀ u v, v ∈ lpUnitBallNormalOp u →
      IsHilbertLocallyMaximalMonotoneAt lpUnitBallNormalOp u v :=
    (isMaximalMonotone_iff_forall_isHilbertLocallyMaximalMonotoneAt hproper
      ⟨1, zero_lt_one, hhypo⟩ hclosed).mp hmax
  exact ⟨MonotoneOperator.not_finiteDimensional_lp_two_nat, hproper, hdom_ne, hmulti, hclosed,
    hhypo, hpsd, hloc, hmax⟩

end InfiniteDimensionalWitness

end Papers.arxiv_2403_20227

