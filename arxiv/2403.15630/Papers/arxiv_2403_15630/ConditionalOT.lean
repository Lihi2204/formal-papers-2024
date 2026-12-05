module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Al-Jarrah, Bamdad Hosseini,
   Amirhossein Taghvaei, "Data-Driven Approximation of Stationary Nonlinear Filters with Optimal
   Transport Maps", arXiv:2403.15630, https://arxiv.org/abs/2403.15630. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.MeasureTheory.OptimalTransport.RandomBoundedLipschitz
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.MeasureTheory.OptimalTransport.LipschitzDuality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.MeasureTheory.OptimalTransport.Duality.Attainment
import TauCeti.MeasureTheory.OptimalTransport.Duality.LowerSemicontinuous
/-!
# Conditional Optimal Transport Formulation for Nonlinear Filtering
This module formalizes Section 3.1 of
Al-Jarrah, Hosseini, and Taghvaei (`arXiv:2403.15630`), establishing the minimax optimal transport
characterization of conditional distributions and the strong-convexity
optimality-gap stability bound.
## Main declarations
- `IsCConcaveInX`, `IsCConcaveInXEReal`, `IsAlphaStronglyConvexInX`: quadratic $c$-concavity and
  $\alpha$-strong $c$-concavity in the state variable $x \in E$.
- `otObjective`, `otObjective_add_snd`, `AdmissibleTransportMap`, `infMapObjective`,
  `supDualInfMapObjective`: the minimax stochastic optimization objective $J_{\eta,\nu}(f, T)$
  and its shift invariance in the observation variable $y \in F$.
- `exists_conditional_brenier_map`, `otObjective_conditional_brenier_eq`,
  `conditioning_minimax_duality`: existence, joint measurability, $\eta$-almost-everywhere
  uniqueness, and minimax optimality of the conditional Brenier map $\overline{T}$ pushing
  $\eta_X$ to $\nu_{X \mid Y}(\cdot \mid y)$ for $\nu_Y$-almost every $y$.
- `optGap`, `exists_inner_minimizer_of_isAlphaStronglyConvexInX`, `optGap_l2_error_bound`,
  `optGap_error_bound`: existence of the jointly measurable inner minimizer $T^*$, quadratic
  growth bounds, and the $L^2(\nu_Y)$ bounded-Lipschitz conditional approximation bound.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
namespace Papers.arxiv_2403_15630

/-! ### 1. Quadratic `c`-Concavity and Minimax Optimal Transport Objective -/
section ObjectiveDefinitions
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- A real potential `f : E × F → ℝ` is quadratically `c`-concave in `x` (`f ∈ c-Concave_x`) if
`x ↦ (1 / 2) * ‖x‖ ^ 2 - f (x, y)` is convex on `E` for every `y : F`. -/
def IsCConcaveInX (f : E × F → ℝ) : Prop :=
  ∀ y : F, ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - f (x, y))
/-- Characterization of `IsCConcaveInX`. -/
@[simp, grind =]
theorem isCConcaveInX_iff {f : E × F → ℝ} : IsCConcaveInX f ↔
    ∀ y : F, ConvexOn ℝ Set.univ (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - f (x, y)) := Iff.rfl
/-- Extended-real quadratic `c`-concavity in `x`, expressed via proper convex epigraphs for the
convex dual potential `u (x, y) = (1 / 2) * ‖x‖ ^ 2 - f (x, y)` in each `y`-fiber. -/
def IsCConcaveInXEReal (u : E × F → EReal) : Prop :=
  ∀ y : F, Convex ℝ {p : E × ℝ | u (p.1, y) ≤ p.2} ∧ (∀ x : E, u (x, y) ≠ ⊥)
/-- Characterization of `IsCConcaveInXEReal`. -/
@[simp, grind =]
theorem isCConcaveInXEReal_iff {u : E × F → EReal} : IsCConcaveInXEReal u ↔
    ∀ y : F, Convex ℝ {p : E × ℝ | u (p.1, y) ≤ p.2} ∧ (∀ x : E, u (x, y) ≠ ⊥) := Iff.rfl
/-- A real `c`-concave potential induces an extended-real convex potential via
`u (x, y) = ((1 / 2) * ‖x‖ ^ 2 - f (x, y) : EReal)`. -/
theorem IsCConcaveInX.isCConcaveInXEReal {f : E × F → ℝ} (hf : IsCConcaveInX f) :
    IsCConcaveInXEReal (fun p : E × F ↦ (((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - f p : ℝ) : EReal)) := by
  intro y; refine ⟨?_, fun _ ↦ EReal.coe_ne_bot _⟩
  convert (hf y).convex_epigraph using 1; ext ⟨x, r⟩
  simp only [mem_ofPred_eq, mem_univ, true_and]; exact EReal.coe_le_coe_iff
/-- A real potential `f : E × F → ℝ` is `α`-strongly `c`-concave in `x` if
`x ↦ (1 / 2) * ‖x‖ ^ 2 - f (x, y)` is `α`-strongly convex on `E` for every `y : F`. -/
def IsAlphaStronglyConvexInX (α : ℝ) (f : E × F → ℝ) : Prop :=
  ∀ y : F, StrongConvexOn Set.univ α (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - f (x, y))
/-- Characterization of `IsAlphaStronglyConvexInX`. -/
@[simp, grind =]
theorem isAlphaStronglyConvexInX_iff {α : ℝ} {f : E × F → ℝ} : IsAlphaStronglyConvexInX α f ↔
    ∀ y : F, StrongConvexOn Set.univ α (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 - f (x, y)) := Iff.rfl
/-- Every `α`-strongly `c`-concave potential with `0 ≤ α` is `c`-concave in `x`. -/
theorem IsAlphaStronglyConvexInX.isCConcaveInX {α : ℝ} {f : E × F → ℝ}
    (hf : IsAlphaStronglyConvexInX α f) (hα : 0 ≤ α) : IsCConcaveInX f :=
  fun y ↦ strongConvexOn_zero.mp ((hf y).mono hα)
end ObjectiveDefinitions
section MinimaxObjective
variable {E F : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
/-- The minimax stochastic optimization objective
`J_{η,ν}(f, T) = 𝔼_{(X,Y)~ν}[f(X,Y)] + 𝔼_{(X,Y)~η}[(1/2)‖T(X,Y) - X‖² - f(T(X,Y), Y)]`. -/
def otObjective (η ν : Measure (E × F)) (f : E × F → ℝ) (T : E × F → E) : ℝ :=
  ∫ p, f p ∂ν + ∫ p, ((1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) ∂η
/-- Definitional unfolding of `otObjective`. -/
theorem otObjective_def (η ν : Measure (E × F)) (f : E × F → ℝ) (T : E × F → E) :
    otObjective η ν f T =
      ∫ p, f p ∂ν + ∫ p, ((1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) ∂η := rfl
/-- Shifting `f(x, y)` by an integrable function `c(y)` of the observation coordinate leaves
`otObjective η ν f T` invariant whenever `η = η_X ⊗ ν_Y` with `η_X` a probability measure. -/
theorem otObjective_add_snd {ν : Measure (E × F)} [IsFiniteMeasure ν]
    (η_X : ProbabilityMeasure E) {f : E × F → ℝ} {T : E × F → E} {c : F → ℝ} (hfν : Integrable f ν)
    (hTη : Integrable (fun p ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2))
      ((η_X : Measure E).prod (ν.map Prod.snd))) (hc : Integrable c (ν.map Prod.snd)) :
    otObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν (fun p ↦ f p + c p.2) T =
      otObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν f T := by
  let η : Measure (E × F) := (η_X : Measure E).prod (ν.map Prod.snd)
  have hη_snd : η.map Prod.snd = ν.map Prod.snd := by simp [η]
  have hint_c : ∫ p : E × F, c p.2 ∂η = ∫ p : E × F, c p.2 ∂ν := by
    rw [← integral_map (μ := η) measurable_snd.aemeasurable
      (hη_snd ▸ hc).aestronglyMeasurable, hη_snd,
      integral_map (μ := ν) measurable_snd.aemeasurable hc.aestronglyMeasurable]
  have hrew : (fun p ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - (f (T p, p.2) + c p.2)) =
      fun p ↦ ((1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) - c p.2 := by ext p; ring
  have hcν : Integrable (fun p : E × F ↦ c p.2) ν := hc.comp_measurable measurable_snd
  have hcη : Integrable (fun p : E × F ↦ c p.2) η := (hη_snd ▸ hc).comp_measurable measurable_snd
  rw [otObjective_def, otObjective_def, integral_add hfν hcν, hrew, integral_sub hTη hcη, hint_c]
  ring
/-- A transport map `T : E × F → E` is admissible for `(η, f)` when it is jointly measurable and
the transport integrand `(1 / 2) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)` is `η`-integrable. -/
def AdmissibleTransportMap (η : Measure (E × F)) (f : E × F → ℝ) (T : E × F → E) : Prop :=
  Measurable T ∧ Integrable (fun p ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) η
/-- Characterization of `AdmissibleTransportMap`. -/
@[simp, grind =]
theorem admissibleTransportMap_iff {η : Measure (E × F)} {f : E × F → ℝ} {T : E × F → E} :
    AdmissibleTransportMap η f T ↔
      Measurable T ∧ Integrable (fun p ↦ (1 / 2 : ℝ) * ‖T p - p.1‖ ^ 2 - f (T p, p.2)) η := Iff.rfl
/-- Inner infimum `inf_{T ∈ M(η)} J_{η,ν}(f, T)` over admissible measurable transport maps. -/
def infMapObjective (η ν : Measure (E × F)) (f : E × F → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ T : E × F → E, AdmissibleTransportMap η f T ∧ otObjective η ν f T = r}
/-- Definitional unfolding of `infMapObjective`. -/
theorem infMapObjective_def (η ν : Measure (E × F)) (f : E × F → ℝ) : infMapObjective η ν f =
    sInf {r : ℝ | ∃ T : E × F → E, AdmissibleTransportMap η f T ∧ otObjective η ν f T = r} := rfl
/-- Outer supremum `sup_{f ∈ c-Concave_x} inf_{T ∈ M(η)} J_{η,ν}(f, T)` of the minimax problem. -/
def supDualInfMapObjective [InnerProductSpace ℝ E] (η ν : Measure (E × F)) : ℝ :=
  sSup {r : ℝ | ∃ f : E × F → ℝ, IsCConcaveInX f ∧ Integrable f ν ∧ Integrable f η ∧
    infMapObjective η ν f = r}
/-- Definitional unfolding of `supDualInfMapObjective`. -/
theorem supDualInfMapObjective_def [InnerProductSpace ℝ E] (η ν : Measure (E × F)) :
    supDualInfMapObjective η ν = sSup {r : ℝ | ∃ f : E × F → ℝ,
      IsCConcaveInX f ∧ Integrable f ν ∧ Integrable f η ∧ infMapObjective η ν f = r} := rfl

/-- The max-min optimality gap `ε(f̂, T̂)` (`\eqref{eq:opt-gaps}`):
`(J_{η,ν}(f̂, T̂) - inf_T J_{η,ν}(f̂, T)) + (sup_f inf_T J_{η,ν}(f, T) - inf_T J_{η,ν}(f̂, T))`. -/
def optGap [InnerProductSpace ℝ E] (η ν : Measure (E × F))
    (fHat : E × F → ℝ) (THat : E × F → E) : ℝ :=
  (otObjective η ν fHat THat - infMapObjective η ν fHat) +
    (supDualInfMapObjective η ν - infMapObjective η ν fHat)

/-- Definitional unfolding of `optGap`. -/
theorem optGap_def [InnerProductSpace ℝ E] (η ν : Measure (E × F))
    (fHat : E × F → ℝ) (THat : E × F → E) :
    optGap η ν fHat THat = (otObjective η ν fHat THat - infMapObjective η ν fHat) +
      (supDualInfMapObjective η ν - infMapObjective η ν fHat) := rfl
end MinimaxObjective

/-! ### 2. Strong Convexity Argmin and Jointly Measurable Inner Minimizer -/

section StrongConvexHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma open_eq_iUnion_closedBall_dense {d : ℕ → E}
    (hd : DenseRange d) {U : Set E} (hU : IsOpen U) :
    U = ⋃ q : {q : ℕ × ℕ // Metric.closedBall (d q.1) (1 / ((q.2 : ℝ) + 1)) ⊆ U},
      Metric.closedBall (d q.1.1) (1 / ((q.1.2 : ℝ) + 1)) := by
  ext z; simp only [mem_iUnion]; refine ⟨fun hz ↦ ?_, fun ⟨⟨_, hqU⟩, hz⟩ ↦ hqU hz⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hz; obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk_lt : 2 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hε).mp hk; linarith
  obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hd z) (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨⟨(m, k), fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩,
    by simpa [Metric.mem_closedBall, dist_comm] using hm.le⟩
  rw [Metric.mem_closedBall] at hy; have htri : dist y z ≤ 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) :=
    (dist_triangle y (d m) z).trans (add_le_add hy (dist_comm (d m) z ▸ hm.le))
  linarith [show (1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) by ring]
private lemma strongConvexOn_add_le_of_isMin [InnerProductSpace ℝ E] {α : ℝ} (hα : 0 < α)
    {g : E → ℝ} (hg : StrongConvexOn Set.univ α g) {z₀ : E} (hmin : ∀ z : E, g z₀ ≤ g z) (z : E) :
    g z₀ + (α / 2) * ‖z - z₀‖ ^ 2 ≤ g z := by
  by_contra hlt; push Not at hlt; have hne : z ≠ z₀ := by rintro rfl; simp at hlt
  set c : ℝ := (α / 2) * ‖z - z₀‖ ^ 2
  have hc_pos : 0 < c := by have := norm_pos_iff.mpr (sub_ne_zero.mpr hne); positivity
  set δ : ℝ := (g z₀ + c - g z) / c; have hδ : 0 < δ := div_pos (by linarith) hc_pos
  set t : ℝ := min (1 / 2 : ℝ) (δ / 2); have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ha : 0 ≤ 1 - t := by
    linarith [(min_le_left (1 / 2 : ℝ) (δ / 2)).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)]
  have hab : (1 - t) + t = 1 := by ring
  have hconv := hg.2 (mem_univ z₀) (mem_univ z) ha ht_pos.le hab
  simp only [smul_eq_mul, norm_sub_rev z₀ z] at hconv; have hmin_t := hmin ((1 - t) • z₀ + t • z)
  have htc : t * c < g z₀ + c - g z :=
    (lt_div_iff₀ hc_pos).mp ((min_le_right (1 / 2 : ℝ) (δ / 2)).trans_lt (half_lt_self hδ))
  have hcancel : (1 - t) * c ≤ g z - g z₀ :=
    le_of_mul_le_mul_left (by dsimp only [c]; linarith) ht_pos; linarith
private lemma strongConvexOn_exists_isMin [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {α : ℝ} (hα : 0 < α) {g : E → ℝ} (hg : StrongConvexOn Set.univ α g) :
    ∃ z₀ : E, ∀ z : E, g z₀ ≤ g z := by
  let w : E → ℝ := fun z ↦ g z - α / 2 * ‖z‖ ^ 2
  have hw_conv : ConvexOn ℝ Set.univ w := strongConvexOn_iff_convex.mp hg
  have hw_cont : Continuous w := by
    rw [← continuousOn_univ]; simpa [interior_univ] using hw_conv.continuousOn_interior
  have hg_cont : Continuous g := by
    convert hw_cont.add ((continuous_const (y := α / 2)).mul (continuous_norm.pow 2)) using 1
    ext z; simp [w]
  rcases (Metric.sphere (0 : E) 1).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, fun z ↦ ?_⟩; obtain rfl : z = 0 := by_contra fun hne0 ↦
      absurd (⟨‖z‖⁻¹ • z, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne0)]⟩ :
        (Metric.sphere (0 : E) 1).Nonempty) (Set.not_nonempty_iff_eq_empty.mpr hemp); exact le_rfl
  · obtain ⟨v₀, _, hv₀⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hw_cont.continuousOn
    set B : ℝ := |w v₀ - w 0|
    have hw_lower : ∀ z : E, 1 ≤ ‖z‖ → w 0 - B * ‖z‖ ≤ w z := fun z hz1 ↦ by
      set r : ℝ := ‖z‖; have hr : 0 < r := zero_lt_one.trans_le hz1
      have ha : 0 ≤ 1 - r⁻¹ := by linarith [inv_le_one_of_one_le₀ hz1]
      have hab : (1 - r⁻¹) + r⁻¹ = 1 := by ring
      have hconv := hw_conv.2 (mem_univ (0 : E)) (mem_univ z) ha (inv_nonneg.mpr hr.le) hab
      simp only [smul_zero, zero_add, smul_eq_mul] at hconv; have hmul := mul_le_mul_of_nonneg_left
        ((hv₀ (by simp [norm_smul, r, inv_mul_cancel₀ hr.ne'])).trans hconv) hr.le
      have hrew : r * ((1 - r⁻¹) * w 0 + r⁻¹ * w z) = (r - 1) * w 0 + w z := by
        calc r * ((1 - r⁻¹) * w 0 + r⁻¹ * w z) = (r - r * r⁻¹) * w 0 + r * r⁻¹ * w z := by ring
          _ = (r - 1) * w 0 + w z := by rw [mul_inv_cancel₀ hr.ne']; ring
      have hrB := mul_le_mul_of_nonneg_left (neg_abs_le (w v₀ - w 0)) hr.le
      rw [hrew] at hmul; dsimp only [r] at hmul hrB; linarith
    set R : ℝ := max 1 (2 * (B + |w 0 - g 0| + 1) / α)
    have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨z₀, _, hz₀_min⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hg_cont.continuousOn
    refine ⟨z₀, fun z ↦ ?_⟩; by_cases hzR : ‖z‖ ≤ R
    · exact hz₀_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hzR)
    · push Not at hzR; have hwz := hw_lower z ((le_max_left _ _).trans hzR.le)
      have hαz : B + |w 0 - g 0| + 1 < (α / 2) * ‖z‖ := by
        have := (div_lt_iff₀ hα).mp ((le_max_right _ _).trans_lt hzR); linarith
      have hsq : (B + |w 0 - g 0| + 1) * ‖z‖ ≤ (α / 2) * ‖z‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right hαz.le (norm_nonneg z)).trans_eq (by ring)
      have hB_le : B * ‖z‖ + (|w 0 - g 0| + 1) ≤ (B + |w 0 - g 0| + 1) * ‖z‖ := by
        nlinarith [abs_nonneg (w 0 - g 0), (le_max_left _ _).trans hzR.le]
      have hw0g0 : -(w 0 - g 0) ≤ |w 0 - g 0| := neg_le_abs _; have hg0_le : g 0 ≤ g z := by
        rw [show g z = w z + (α / 2) * ‖z‖ ^ 2 by dsimp [w]; ring]; linarith
      exact (hz₀_min (Metric.mem_closedBall_self hR_pos.le)).trans hg0_le
end StrongConvexHelpers

/-- Existence and joint measurability of the unique inner minimizer `T* : E × F → E` of
`T ↦ otObjective η ν fHat T` when `fHat` is `α`-strongly `c`-concave in `x` (`0 < α`). -/
theorem exists_inner_minimizer_of_isAlphaStronglyConvexInX {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] {η ν : Measure (E × F)} {α : ℝ}
    (hα : 0 < α) {fHat : E × F → ℝ}
    (hf_strong : IsAlphaStronglyConvexInX α fHat) (hf_meas : Measurable fHat)
    (hfη : Integrable fHat η) (hb : ∃ b : E × F → ℝ, Integrable b η ∧
      ∀ z x y, b (x, y) ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 - fHat (z, y)) :
    ∃ TStar : E × F → E, AdmissibleTransportMap η fHat TStar ∧
      infMapObjective η ν fHat = otObjective η ν fHat TStar ∧
      (∀ T : E × F → E, AdmissibleTransportMap η fHat T →
        Integrable (fun p ↦ ‖T p - TStar p‖ ^ 2) η ∧ (α / 2) * ∫ p, ‖T p - TStar p‖ ^ 2 ∂η ≤
          otObjective η ν fHat T - infMapObjective η ν fHat) := by
  let ψ : E × F → E → ℝ := fun p z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - fHat (z, p.2) - ⟪p.1, z⟫
  have hψ_strong : ∀ p : E × F, StrongConvexOn Set.univ α (ψ p) := fun p ↦ by
    rw [strongConvexOn_iff_convex]
    convert (strongConvexOn_iff_convex.mp (hf_strong p.2)).add (g := fun z : E ↦ -⟪p.1, z⟫)
      ⟨convex_univ, fun z₁ _ z₂ _ a b _ _ _ ↦ by
        simp only [inner_add_right, inner_smul_right, smul_eq_mul]; linarith⟩ using 1
    ext z; dsimp [ψ]; ring
  have hψ_cont : ∀ p : E × F, Continuous (ψ p) := fun p ↦ by
    have hw : Continuous (fun z ↦ ψ p z - α / 2 * ‖z‖ ^ 2) := by
      rw [← continuousOn_univ]
      simpa [interior_univ] using (strongConvexOn_iff_convex.mp (hψ_strong p)).continuousOn_interior
    convert hw.add ((continuous_const (y := α / 2)).mul (continuous_norm.pow 2)) using 1
    ext z; dsimp [ψ]; ring
  have hψ_meas : ∀ z : E, Measurable (fun p : E × F ↦ ψ p z) := fun z ↦
    (measurable_const.sub (hf_meas.comp (measurable_const.prodMk measurable_snd))).sub
      ((continuous_id.inner continuous_const).measurable.comp measurable_fst)
  let Φ : E × F → Set E := fun p ↦ {z : E | ∀ w : E, ψ p z ≤ ψ p w}
  have hΦ_ne : ∀ p : E × F, (Φ p).Nonempty := fun p ↦ strongConvexOn_exists_isMin hα (hψ_strong p)
  have hΦ_closed : ∀ p : E × F, IsClosed (Φ p) := fun p ↦ by
    convert isClosed_iInter fun w : E ↦ isClosed_le (hψ_cont p) (continuous_const (y := ψ p w))
    ext z; simp [Φ]
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
  have hΦ_eff : IsEffrosMeasurable Φ := fun U hU ↦ by
    rw [(congrArg (SetValuedMap.preimage Φ) (open_eq_iUnion_closedBall_dense hd_dense hU)).trans
      (SetValuedMap.preimage_iUnion _ _)]
    refine MeasurableSet.iUnion fun q ↦ ?_
    set K : Set E := Metric.closedBall (d q.1.1) (1 / ((q.1.2 : ℝ) + 1))
    have hK_ne : K.Nonempty := ⟨d q.1.1, Metric.mem_closedBall_self (by positivity)⟩
    have : Nonempty K := hK_ne.to_subtype
    obtain ⟨cK, hcK_dense⟩ := TopologicalSpace.exists_dense_seq K; let c : ℕ → E := fun j ↦ (cK j).1
    have hball_eq : SetValuedMap.preimage Φ K =
        {p : E × F | (⨅ j : ℕ, ψ p (c j)) ≤ ⨅ m : ℕ, ψ p (d m)} := by
      ext p; simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq]; obtain ⟨zStar, hzStar⟩ :=
        hΦ_ne p
      have hbdd_d : BddBelow (Set.range fun m : ℕ ↦ ψ p (d m)) :=
        ⟨ψ p zStar, forall_mem_range.mpr fun m ↦ hzStar (d m)⟩
      have hbdd_c : BddBelow (Set.range fun j : ℕ ↦ ψ p (c j)) :=
        ⟨ψ p zStar, forall_mem_range.mpr fun j ↦ hzStar (c j)⟩
      refine ⟨fun ⟨z, hzΦ, hzK⟩ ↦ ?_, fun hle ↦ ?_⟩
      · refine (le_of_forall_pos_le_add fun ε hε ↦ ?_).trans (le_ciInf fun m ↦ hzΦ (d m))
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hψ_cont p).continuousAt ε hε
        obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hcK_dense ⟨z, hzK⟩) δ hδ
        have hdist := hδ_ball (dist_comm (⟨z, hzK⟩ : K) (cK j) ▸ hj); rw [Real.dist_eq] at hdist
        exact (ciInf_le hbdd_c j).trans (by linarith [(abs_lt.mp hdist).2])
      · obtain ⟨z₀, hz₀K, hz₀_min⟩ :=
          (isCompact_closedBall _ _).exists_isMinOn hK_ne (hψ_cont p).continuousOn
        refine ⟨z₀, fun w ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_, hz₀K⟩
        obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hψ_cont p).continuousAt ε hε
        obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp (hd_dense w) δ hδ
        have hdist := hδ_ball (dist_comm w (d m) ▸ hm); rw [Real.dist_eq] at hdist
        exact (((le_ciInf fun j ↦ hz₀_min (cK j).2).trans hle).trans (ciInf_le hbdd_d m)).trans
          (by linarith [(abs_lt.mp hdist).2])
    rw [hball_eq]; exact measurableSet_le (Measurable.iInf fun j ↦ hψ_meas (c j))
      (Measurable.iInf fun m ↦ hψ_meas (d m))
  let TStar : E × F → E := measurableSelection hΦ_ne hΦ_closed hΦ_eff
  have hTStar_meas : Measurable TStar := measurable_measurableSelection hΦ_ne hΦ_closed hΦ_eff
  have hquad_pt : ∀ (p : E × F) (z : E),
      ((1 / 2 : ℝ) * ‖TStar p - p.1‖ ^ 2 - fHat (TStar p, p.2)) + (α / 2) * ‖z - TStar p‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖z - p.1‖ ^ 2 - fHat (z, p.2) := fun p z ↦ by
    have h1 := strongConvexOn_add_le_of_isMin hα (hψ_strong p)
      (measurableSelection_mem hΦ_ne hΦ_closed hΦ_eff p) z
    have hid : ∀ w : E, ψ p w = ((1 / 2 : ℝ) * ‖w - p.1‖ ^ 2 - fHat (w, p.2)) -
        (1 / 2 : ℝ) * ‖p.1‖ ^ 2 := fun w ↦ by
      dsimp [ψ]; rw [norm_sub_sq_real, real_inner_comm]; ring
    rw [hid (TStar p), hid z] at h1; linarith
  obtain ⟨b, hb_int, hb_le⟩ := hb; have hTStar_int : Integrable (fun p : E × F ↦
      (1 / 2 : ℝ) * ‖TStar p - p.1‖ ^ 2 - fHat (TStar p, p.2)) η :=
    integrable_of_le_of_le ((measurable_const.mul ((hTStar_meas.sub measurable_fst).norm.pow_const
      2)).sub (hf_meas.comp (hTStar_meas.prodMk measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ hb_le (TStar p) p.1 p.2) (Eventually.of_forall fun p ↦ by
        have h0 := hquad_pt p p.1; simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, mul_zero, zero_sub] at h0
        have : 0 ≤ (α / 2) * ‖p.1 - TStar p‖ ^ 2 := by positivity
        dsimp [Pi.neg_apply]; linarith) hb_int hfη.neg
  have hgrowth : ∀ T : E × F → E, AdmissibleTransportMap η fHat T →
      Integrable (fun p ↦ ‖T p - TStar p‖ ^ 2) η ∧ (α / 2) * ∫ p, ‖T p - TStar p‖ ^ 2 ∂η ≤
        otObjective η ν fHat T - otObjective η ν fHat TStar := fun T hT ↦ by
    have hdiff_int := hT.2.sub hTStar_int
    have hscaled_int : Integrable (fun p : E × F ↦ (α / 2) * ‖T p - TStar p‖ ^ 2) η :=
      integrable_of_le_of_le
        (measurable_const.mul ((hT.1.sub hTStar_meas).norm.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun p ↦ by dsimp [Pi.sub_apply]; linarith [hquad_pt p (T p)])
        (integrable_zero (E × F) ℝ η) hdiff_int
    refine ⟨(hscaled_int.const_mul (2 / α)).congr
      (Eventually.of_forall fun p ↦ by field_simp [hα.ne']), ?_⟩
    have hint_le := integral_mono hscaled_int hdiff_int fun p ↦ by
      dsimp [Pi.sub_apply]; linarith [hquad_pt p (T p)]
    dsimp only [Pi.sub_apply] at hint_le
    rw [integral_const_mul, integral_sub hT.2 hTStar_int] at hint_le
    rw [otObjective_def, otObjective_def]; linarith
  have hinf_eq : infMapObjective η ν fHat = otObjective η ν fHat TStar := by
    rw [infMapObjective_def]
    have hlb : ∀ r ∈ {r : ℝ | ∃ T, AdmissibleTransportMap η fHat T ∧ otObjective η ν fHat T = r},
        otObjective η ν fHat TStar ≤ r := fun _ ⟨T, hT, hTr⟩ ↦ hTr ▸ by
      have : 0 ≤ (α / 2) * ∫ p, ‖T p - TStar p‖ ^ 2 ∂η :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith [(hgrowth T hT).2]
    exact le_antisymm (csInf_le ⟨otObjective η ν fHat TStar, hlb⟩
      ⟨TStar, ⟨hTStar_meas, hTStar_int⟩, rfl⟩)
      (le_csInf ⟨otObjective η ν fHat TStar, ⟨TStar, ⟨hTStar_meas, hTStar_int⟩, rfl⟩⟩ hlb)
  exact ⟨TStar, ⟨hTStar_meas, hTStar_int⟩, hinf_eq, fun T hT ↦ hinf_eq ▸ hgrowth T hT⟩

/-! ### 3. Jointly Measurable Conditional Brenier Map -/

section ConditionalBrenierHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma measurable_denseIndex {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    [MeasurableSpace β] [BorelSpace β] {f : α → β} (hf : Measurable f) {s : ℕ → β}
    (hs : DenseRange s) {r : ℝ} (hr : 0 < r) :
    ∃ idx : α → ℕ, Measurable idx ∧ ∀ a : α, dist (f a) (s (idx a)) < r := by
  have hex : ∀ a, ∃ k, dist (f a) (s k) < r :=
    fun a ↦ Metric.mem_closure_range_iff.mp (hs (f a)) r hr
  have hset : ∀ k, MeasurableSet {a | dist (f a) (s k) < r} := fun k ↦
    measurableSet_lt ((continuous_id.dist continuous_const).measurable.comp hf) measurable_const
  classical
  refine ⟨fun a ↦ Nat.find (hex a), measurable_to_countable' fun k ↦ ?_,
    fun a ↦ Nat.find_spec (hex a)⟩
  rw [show (fun a ↦ Nat.find (hex a)) ⁻¹' {k} =
      {a | dist (f a) (s k) < r} \ ⋃ j < k, {a | dist (f a) (s j) < r} by
    ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop, not_exists, not_and, Nat.find_eq_iff]]
  exact (hset k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hset j)
private noncomputable def closedBallInter (d : ℕ → E) (s : Finset (ℕ × ℕ)) : Set E :=
  ⋂ a ∈ s, Metric.closedBall (d a.1) (1 / ((a.2 : ℝ) + 1))
private noncomputable def tentFn (d : ℕ → E) (q : Finset (ℕ × ℕ) × ℕ) (x : E) : ℝ :=
  max 0 (1 - ((q.2 : ℝ) + 1) * Metric.infDist x (closedBallInter d q.1))
private lemma tentFn_bounds (d : ℕ → E) (q : Finset (ℕ × ℕ) × ℕ) (x : E) :
    0 ≤ tentFn d q x ∧ tentFn d q x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (mul_nonneg (by positivity)
      Metric.infDist_nonneg))⟩
private lemma continuous_tentFn (d : ℕ → E) (q : Finset (ℕ × ℕ) × ℕ) : Continuous (tentFn d q) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt
      _)))
private lemma eq_of_forall_integral_tentFn
    [MeasurableSpace E] [BorelSpace E] {d : ℕ → E} (hd : DenseRange d) {μ₁ μ₂ : Measure E}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ q : Finset (ℕ × ℕ) × ℕ, ∫ x, tentFn d q x ∂μ₁ = ∫ x, tentFn d q x ∂μ₂) : μ₁ = μ₂ := by
  have hclosed_eq : ∀ s : Finset (ℕ × ℕ), μ₁ (closedBallInter d s) = μ₂ (closedBallInter d s) := by
    intro s; set K : Set E := closedBallInter d s
    have hK_closed : IsClosed K := isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall
    by_cases hKne : K.Nonempty
    · have hlim : ∀ x : E,
          Tendsto (fun j ↦ tentFn d (s, j) x) atTop (𝓝 (K.indicator (1 : E → ℝ) x)) := fun x ↦ by
        by_cases hx : x ∈ K
        · simp [hx, tentFn, K, Metric.infDist_zero_of_mem hx]
        · simp only [hx, not_false_eq_true, indicator_of_notMem]
          have hpos : 0 < Metric.infDist x K := (hK_closed.notMem_iff_infDist_pos hKne).mp hx
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist x K)⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun j hj ↦ max_eq_left ?_
          have hj' : 1 / Metric.infDist x K < (j : ℝ) + 1 := by
            have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj; rw [one_div]; linarith
          linarith [(div_lt_iff₀ hpos).mp hj']
      have ht : ∀ ρ : Measure E, [IsProbabilityMeasure ρ] → Tendsto
          (fun j ↦ ∫ x, tentFn d (s, j) x ∂ρ) atTop (𝓝 (∫ x, K.indicator (1 : E → ℝ) x ∂ρ)) :=
        fun ρ _ ↦ tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun j ↦ (continuous_tentFn d (s, j)).measurable.aestronglyMeasurable)
          (integrable_const 1) (fun j ↦ Eventually.of_forall fun x ↦
            abs_le.mpr ⟨by linarith [(tentFn_bounds d (s, j) x).1], (tentFn_bounds d (s, j) x).2⟩)
          (Eventually.of_forall hlim)
      have ht1 := ht μ₁; simp_rw [h] at ht1; have hind := tendsto_nhds_unique ht1 (ht μ₂)
      rw [integral_indicator_one hK_closed.measurableSet,
        integral_indicator_one hK_closed.measurableSet, Measure.real_def, Measure.real_def] at hind
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hind
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne, measure_empty, measure_empty]
  let C : Set (Set E) := Set.range (closedBallInter d)
  have hpi : IsPiSystem C := fun _ ⟨s₁, hs₁⟩ _ ⟨s₂, hs₂⟩ _ ↦ ⟨s₁ ∪ s₂, by
    rw [← hs₁, ← hs₂]; ext x; simp [closedBallInter, Finset.mem_union, or_imp, forall_and]⟩
  have hgen : (inferInstance : MeasurableSpace E) = MeasurableSpace.generateFrom C :=
    le_antisymm (BorelSpace.measurable_eq (α := E) ▸ MeasurableSpace.generateFrom_le fun U hU ↦
      (open_eq_iUnion_closedBall_dense hd hU) ▸ MeasurableSet.iUnion fun q ↦
        MeasurableSpace.measurableSet_generateFrom ⟨{q.1}, by simp [closedBallInter]⟩)
      (MeasurableSpace.generateFrom_le fun _ ⟨s, hs⟩ ↦
        hs ▸ (isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall).measurableSet)
  exact MeasureTheory.ext_of_generate_finite C hgen hpi (fun _ ⟨s, hs⟩ ↦ hs ▸ hclosed_eq s) (by
      simp)
private lemma continuous_integral_tentFn_lp
    [MeasurableSpace E] [BorelSpace E] (d : ℕ → E) (μ : Measure E) [IsProbabilityMeasure μ]
    (q : Finset (ℕ × ℕ) × ℕ) :
    Continuous (fun g : Lp E 2 μ ↦ ∫ x, tentFn d q ((g : E → E) x) ∂μ) := by
  refine continuous_iff_seqContinuous.mpr fun g g₀ hg ↦ tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, _, hae⟩ := ((tendstoInMeasure_of_tendsto_Lp hg).comp hns).exists_seq_tendsto_ae
  refine ⟨ms, tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ ((continuous_tentFn d q).measurable.comp_aemeasurable
      (Lp.aestronglyMeasurable (g (ns (ms k)))).aemeasurable).aestronglyMeasurable)
    (integrable_const (1 : ℝ)) (fun k ↦ Eventually.of_forall fun x ↦
      abs_le.mpr ⟨by linarith [(tentFn_bounds d q ((g (ns (ms k))) x)).1],
        (tentFn_bounds d q ((g (ns (ms k))) x)).2⟩) ?_⟩
  filter_upwards [hae] with x hx; exact (continuous_tentFn d q).continuousAt.tendsto.comp hx
private noncomputable def lipExt (d : ℕ → E) (k M : ℕ)
    (u : ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) (x : E) : ℝ :=
  ⨅ i : ℕ, ((u i : ℝ) + (k : ℝ) * dist x (d i))
private lemma lipExt_bddBelow (d : ℕ → E) (k M : ℕ) (u : ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) (x : E) :
    BddBelow (Set.range fun i : ℕ ↦ ((u i : ℝ) + (k : ℝ) * dist x (d i))) :=
  ⟨-(M : ℝ), forall_mem_range.mpr fun i ↦ by
    have := (u i).2.1; have : 0 ≤ (k : ℝ) * dist x (d i) := (by positivity); linarith⟩
private lemma lipExt_abs_le {d : ℕ → E} (hd : DenseRange d) (k M : ℕ)
    (u : ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) (x : E) : |lipExt d k M u x| ≤ (M : ℝ) := by
  rw [abs_le]; refine ⟨le_ciInf fun i ↦ ?_, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · have := (u i).2.1; have : 0 ≤ (k : ℝ) * dist x (d i) := (by positivity); linarith
  · by_cases hk : k = 0
    · subst hk; exact (ciInf_le (lipExt_bddBelow d 0 M u x) 0).trans (by simp; linarith [(u 0).2.2])
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hd x) (ε / (k : ℝ)) (div_pos hε hk_pos)
      have hdist : (k : ℝ) * dist x (d i) ≤ ε :=
        (mul_le_mul_of_nonneg_left hi.le hk_pos.le).trans_eq (mul_div_cancel₀ _ hk_pos.ne')
      exact (ciInf_le (lipExt_bddBelow d k M u x) i).trans (by linarith [(u i).2.2])
private lemma lipschitzWith_lipExt (d : ℕ → E) (k M : ℕ) (u : ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) :
    LipschitzWith k (lipExt d k M u) := by
  refine LipschitzWith.of_le_add_mul k fun x₁ x₂ ↦ ?_
  rw [← sub_le_iff_le_add, lipExt]; refine le_ciInf fun i ↦ ?_; rw [sub_le_iff_le_add]
  have h1 := ciInf_le (lipExt_bddBelow d k M u x₁) i
  have hmul : (k : ℝ) * dist x₁ (d i) ≤ (k : ℝ) * dist x₂ (d i) + (k : ℝ) * dist x₁ x₂ :=
    (mul_le_mul_of_nonneg_left ((dist_triangle x₁ x₂ (d i)).trans_eq (add_comm _ _))
      (Nat.cast_nonneg k)).trans_eq (mul_add _ _ _)
  exact h1.trans (by simp only [NNReal.coe_natCast] at *; linarith)
private lemma lipExt_apply_dense (d : ℕ → E) (k M : ℕ) (u : ℕ → Set.Icc (-(M : ℝ)) (M : ℝ))
    (hLip : ∀ i j : ℕ, |(u i : ℝ) - (u j : ℝ)| ≤ (k : ℝ) * dist (d i) (d j)) (j : ℕ) :
    lipExt d k M u (d j) = (u j : ℝ) :=
  le_antisymm (by simpa [lipExt] using ciInf_le (lipExt_bddBelow d k M u (d j)) j)
    (le_ciInf fun i ↦ by linarith [(abs_le.mp (hLip j i)).2])
private lemma tendsto_lipExt {d : ℕ → E} (hd : DenseRange d) (k M : ℕ)
    (u : ℕ → ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) (u₀ : ℕ → Set.Icc (-(M : ℝ)) (M : ℝ))
    (hu : ∀ n i j : ℕ, |(u n i : ℝ) - (u n j : ℝ)| ≤ (k : ℝ) * dist (d i) (d j))
    (hu₀ : ∀ i j : ℕ, |(u₀ i : ℝ) - (u₀ j : ℝ)| ≤ (k : ℝ) * dist (d i) (d j))
    (hpt : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ (u n i : ℝ)) atTop (𝓝 (u₀ i : ℝ))) (x : E) :
    Tendsto (fun n : ℕ ↦ lipExt d k M (u n) x) atTop (𝓝 (lipExt d k M u₀ x)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; by_cases hk : k = 0
  · subst hk; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt 0) ε hε; refine ⟨N, fun n hn ↦ ?_⟩
    have h0 : ∀ v, lipExt d 0 M v x = lipExt d 0 M v (d 0) := fun v ↦ dist_eq_zero.mp
      (le_antisymm (by simpa using (lipschitzWith_lipExt d 0 M v).dist_le_mul x (d 0)) dist_nonneg)
    rw [h0 (u n), h0 u₀, lipExt_apply_dense d 0 M (u n) (hu n) 0,
      lipExt_apply_dense d 0 M u₀ hu₀ 0]; exact hN n hn
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hd x) (ε / (3 * (k : ℝ))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hpt i) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hl1 : dist (lipExt d k M (u n) x) (u n i : ℝ) ≤ (k : ℝ) * dist x (d i) := by
      simpa [lipExt_apply_dense d k M (u n) (hu n) i] using
        (lipschitzWith_lipExt d k M (u n)).dist_le_mul x (d i)
    have hl2 : dist (u₀ i : ℝ) (lipExt d k M u₀ x) ≤ (k : ℝ) * dist x (d i) := by
      simpa [lipExt_apply_dense d k M u₀ hu₀ i, dist_comm] using
        (lipschitzWith_lipExt d k M u₀).dist_le_mul (d i) x
    have hk_mul : (k : ℝ) * dist x (d i) < ε / 3 :=
      (mul_lt_mul_of_pos_left hi hk_pos).trans_eq (by field_simp [hk_pos.ne'])
    exact (dist_triangle4 _ (u n i : ℝ) (u₀ i : ℝ) _).trans_lt (by linarith [hN n hn])
private lemma lipExt_eq_of_lipschitzWith {d : ℕ → E} (hd : DenseRange d) {k M : ℕ}
    {φ : E → ℝ} {Kf : ℝ≥0} (hKf : LipschitzWith Kf φ) (hKf_le : (Kf : ℝ) ≤ (k : ℝ))
    (hφ_le : ∀ x : E, |φ x| ≤ (M : ℝ)) (x : E) :
    lipExt d k M (fun i ↦ ⟨φ (d i), abs_le.mp (hφ_le (d i))⟩) x = φ x := by
  let u : ℕ → Set.Icc (-(M : ℝ)) (M : ℝ) := fun i ↦ ⟨φ (d i), abs_le.mp (hφ_le (d i))⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (le_ciInf fun i ↦ ?_)
  · by_cases hk0 : k = 0
    · subst hk0; have hKf0 : (Kf : ℝ) = 0 := le_antisymm (by simpa using hKf_le) Kf.coe_nonneg
      have h1 : lipExt d 0 M u x ≤ φ (d 0) := by
        simpa [lipExt, u] using ciInf_le (lipExt_bddBelow d 0 M u x) 0
      have hd0 : φ (d 0) = φ x := dist_eq_zero.mp
        (le_antisymm ((hKf.dist_le_mul (d 0) x).trans (by simp [hKf0])) dist_nonneg); linarith
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hd x) (ε / (2 * (k : ℝ))) (by positivity)
      have h3 := (Real.dist_eq _ _ ▸ hKf.dist_le_mul (d i) x).trans
        (mul_le_mul_of_nonneg_right hKf_le dist_nonneg); rw [dist_comm] at h3
      have h4 : (k : ℝ) * dist x (d i) < ε / 2 :=
        (mul_lt_mul_of_pos_left hi hk_pos).trans_eq (by field_simp [hk_pos.ne'])
      exact (ciInf_le (lipExt_bddBelow d k M u x) i).trans
        (by dsimp only [u]; linarith [(abs_le.mp h3).2])
  · have h3 := (Real.dist_eq _ _ ▸ hKf.dist_le_mul x (d i)).trans
      (mul_le_mul_of_nonneg_right hKf_le dist_nonneg); dsimp only [u]; linarith [(abs_le.mp h3).2]
private noncomputable abbrev LipPairDom (d : ℕ → E) (cap : E × E → ℝ) (k M : ℕ) : Type _ :=
  {p : (ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) × (ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) //
    (∀ i j : ℕ, |(p.1 i : ℝ) - (p.1 j : ℝ)| ≤ (k : ℝ) * dist (d i) (d j)) ∧
    (∀ i j : ℕ, |(p.2 i : ℝ) - (p.2 j : ℝ)| ≤ (k : ℝ) * dist (d i) (d j)) ∧
    (∀ i j : ℕ, (p.1 i : ℝ) + (p.2 j : ℝ) ≤ cap (d i, d j))}
private lemma lipPairDom_nonempty (d : ℕ → E) {cap : E × E → ℝ} (hcap_nn : ∀ z, 0 ≤ cap z)
    (k M : ℕ) : Nonempty (LipPairDom d cap k M) :=
  ⟨⟨(fun _ ↦ ⟨0, by simp⟩, fun _ ↦ ⟨0, by simp⟩),
    fun _ _ ↦ by simp only [sub_self, abs_zero]; positivity,
    fun _ _ ↦ by simp only [sub_self, abs_zero]; positivity, fun _ _ ↦ by simpa using hcap_nn _⟩⟩
private lemma lipPairDom_polishSpace (d : ℕ → E) (cap : E × E → ℝ) (k M : ℕ) :
    PolishSpace (LipPairDom d cap k M) := by
  let c1 : ℕ → (ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) × (ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) → ℝ :=
    fun i p ↦ (p.1 i : ℝ)
  let c2 : ℕ → (ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) × (ℕ → Set.Icc (-(M : ℝ)) (M : ℝ)) → ℝ :=
    fun i p ↦ (p.2 i : ℝ); have hc1 : ∀ i, Continuous (c1 i) :=
    fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have hc2 : ∀ i, Continuous (c2 i) :=
    fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  refine IsClosed.polishSpace ((show {p | (∀ i j, |c1 i p - c1 j p| ≤ (k : ℝ) * dist (d i) (d j)) ∧
      (∀ i j, |c2 i p - c2 j p| ≤ (k : ℝ) * dist (d i) (d j)) ∧
      (∀ i j, c1 i p + c2 j p ≤ cap (d i, d j))} =
    (⋂ i, ⋂ j, {p | |c1 i p - c1 j p| ≤ (k : ℝ) * dist (d i) (d j)}) ∩
      ((⋂ i, ⋂ j, {p | |c2 i p - c2 j p| ≤ (k : ℝ) * dist (d i) (d j)}) ∩
        (⋂ i, ⋂ j, {p | c1 i p + c2 j p ≤ cap (d i, d j)})) by ext; simp) ▸
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le ((hc1 i).sub (hc1 j)).abs continuous_const).inter
    ((isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le ((hc2 i).sub (hc2 j)).abs continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le ((hc1 i).add (hc2 j)) continuous_const)))
private lemma lipPairDom_fst_cont (d : ℕ → E) (cap : E × E → ℝ) (k M i : ℕ) :
    Continuous (fun p : LipPairDom d cap k M ↦ (p.1.1 i : ℝ)) := continuous_subtype_val.comp
  ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val))
private lemma lipPairDom_snd_cont (d : ℕ → E) (cap : E × E → ℝ) (k M i : ℕ) :
    Continuous (fun p : LipPairDom d cap k M ↦ (p.1.2 i : ℝ)) := continuous_subtype_val.comp
  ((continuous_apply i).comp (continuous_snd.comp continuous_subtype_val))
private lemma lipPairDom_feasible {d : ℕ → E} (hd_dense : DenseRange d) {cap : E × E → ℝ}
    (hcap_cont : Continuous cap) (k M : ℕ) (p : LipPairDom d cap k M) (x z : E) :
    lipExt d k M p.1.1 x + lipExt d k M p.1.2 z ≤ cap (x, z) := by
  have hle := (isClosed_le ((((lipschitzWith_lipExt d k M p.1.1).continuous.comp
      continuous_fst).add ((lipschitzWith_lipExt d k M p.1.2).continuous.comp
      continuous_snd)).sub hcap_cont) (continuous_const (y := (0 : ℝ)))).closure_subset_iff.mpr
    (range_subset_iff.mpr fun ij : ℕ × ℕ ↦ by
      dsimp only [Set.mem_ofPred_eq, Prod.map, Function.comp_apply, Pi.add_apply, Pi.sub_apply]
      rw [lipExt_apply_dense d k M p.1.1 p.2.1 ij.1, lipExt_apply_dense d k M p.1.2 p.2.2.1 ij.2]
      linarith [p.2.2.2 ij.1 ij.2]) ((hd_dense.prodMap hd_dense) (x, z))
  change lipExt d k M p.1.1 x + lipExt d k M p.1.2 z - cap (x, z) ≤ 0 at hle; linarith
private lemma lipPairDom_integral_proj_continuous [MeasurableSpace E] [BorelSpace E]
    {d : ℕ → E} (hd_dense : DenseRange d) (ρ : Measure E) [IsProbabilityMeasure ρ]
    (cap : E × E → ℝ) (k M : ℕ) (proj : LipPairDom d cap k M → ℕ → Set.Icc (-(M : ℝ)) (M : ℝ))
    (hlip : ∀ p i j, |(proj p i : ℝ) - (proj p j : ℝ)| ≤ (k : ℝ) * dist (d i) (d j))
    (hcont : ∀ i, Continuous (fun p : LipPairDom d cap k M ↦ (proj p i : ℝ))) :
    Continuous (fun p : LipPairDom d cap k M ↦ ∫ x, lipExt d k M (proj p) x ∂ρ) :=
  continuous_iff_seqContinuous.mpr fun p p₀ hp ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ (M : ℝ))
      (fun n ↦ (lipschitzWith_lipExt d k M (proj (p n))).continuous.measurable.aestronglyMeasurable)
      (integrable_const (M : ℝ))
      (fun _ ↦ Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ lipExt_abs_le hd_dense k M _ x)
      (Eventually.of_forall fun x ↦ tendsto_lipExt hd_dense k M (fun n ↦ proj (p n)) (proj p₀)
        (fun n ↦ hlip (p n)) (hlip p₀) (fun i ↦ (hcont i).continuousAt.tendsto.comp hp) x)
private lemma continuous_lipExt_eval {d : ℕ → E} (hd_dense : DenseRange d) (cap : E × E → ℝ)
    (k M : ℕ) (proj : LipPairDom d cap k M → ℕ → Set.Icc (-(M : ℝ)) (M : ℝ))
    (hlip : ∀ p i j, |(proj p i : ℝ) - (proj p j : ℝ)| ≤ (k : ℝ) * dist (d i) (d j))
    (hcont_i : ∀ i, Continuous (fun p : LipPairDom d cap k M ↦ (proj p i : ℝ))) :
    Continuous (fun w : E × LipPairDom d cap k M ↦ lipExt d k M (proj w.2) w.1) := by
  have := lipPairDom_polishSpace d cap k M
  refine continuous_iff_continuousAt.mpr fun w₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h1 : ∀ᶠ w in 𝓝 w₀, (k : ℝ) * dist w.1 w₀.1 < ε / 2 :=
    ((continuous_const.mul (continuous_fst.dist continuous_const)).tendsto w₀).eventually
      (gt_mem_nhds (by simpa using half_pos hε))
  have hcont2 : Continuous (fun w : E × LipPairDom d cap k M ↦ lipExt d k M (proj w.2) w₀.1) :=
    (continuous_iff_seqContinuous.mpr fun p p₀ hp ↦
      tendsto_lipExt hd_dense k M (fun m ↦ proj (p m)) (proj p₀) (fun m ↦ hlip (p m)) (hlip p₀)
        (fun i ↦ (hcont_i i).continuousAt.tendsto.comp hp) w₀.1).comp continuous_snd
  filter_upwards [h1, Metric.tendsto_nhds.mp (hcont2.tendsto w₀) (ε / 2) (half_pos hε)]
    with w hw1 hw2; exact (dist_triangle _ (lipExt d k M (proj w.2) w₀.1) _).trans_lt
    (by have := (lipschitzWith_lipExt d k M (proj w.2)).dist_le_mul w.1 w₀.1
        simp at this; linarith)
private lemma measurable_transportCost_of_continuous {F : Type*} [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel F E) [IsMarkovKernel κ]
    {cap : E × E → ℝ} (hcap_cont : Continuous cap) (hcap_nn : ∀ z, 0 ≤ cap z) :
    Measurable (fun y : F ↦
      TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (cap z)) μ (κ y)) := by
  let c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (cap z)
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
  let seqDom : ∀ (k M : ℕ), ℕ → LipPairDom d cap k M := fun k M ↦
    have := lipPairDom_nonempty d hcap_nn k M; have := lipPairDom_polishSpace d cap k M
    (TopologicalSpace.exists_dense_seq (LipPairDom d cap k M)).choose
  have hdense_seq : ∀ (k M : ℕ), DenseRange (seqDom k M) := fun k M ↦
    have := lipPairDom_nonempty d hcap_nn k M; have := lipPairDom_polishSpace d cap k M
    (TopologicalSpace.exists_dense_seq (LipPairDom d cap k M)).choose_spec
  have hcost_eq : ∀ y : F, TauCeti.transportCost c μ (κ y) = ⨆ (kM : ℕ × ℕ) (r : ℕ),
        ENNReal.ofReal (∫ x, lipExt d kM.1 kM.2 (seqDom kM.1 kM.2 r).1.1 x ∂μ +
          ∫ z, lipExt d kM.1 kM.2 (seqDom kM.1 kM.2 r).1.2 z ∂(κ y)) := fun y ↦ by
    refine le_antisymm ?_ (iSup_le fun kM ↦ iSup_le fun r ↦ ?_)
    · refine (isLUB_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous
          (μ := μ) (ν := κ y) (ENNReal.continuous_ofReal.comp hcap_cont).lowerSemicontinuous).2 ?_
      rintro _ ⟨φ, ψ, ⟨Kf, hKf⟩, ⟨Kg, hKg⟩, hfeas, rfl⟩
      obtain ⟨k, hk⟩ := exists_nat_ge (max (Kf : ℝ) (Kg : ℝ))
      obtain ⟨M, hM⟩ := exists_nat_ge (max ‖φ‖ ‖ψ‖)
      have hKf_le : (Kf : ℝ) ≤ (k : ℝ) := (le_max_left _ _).trans hk
      have hKg_le : (Kg : ℝ) ≤ (k : ℝ) := (le_max_right _ _).trans hk
      have hφ_le : ∀ x, |φ x| ≤ (M : ℝ) :=
        fun x ↦ (Real.norm_eq_abs _ ▸ φ.norm_coe_le_norm x).trans ((le_max_left _ _).trans hM)
      have hψ_le : ∀ z, |ψ z| ≤ (M : ℝ) :=
        fun z ↦ (Real.norm_eq_abs _ ▸ ψ.norm_coe_le_norm z).trans ((le_max_right _ _).trans hM)
      let p₀ : LipPairDom d cap k M := ⟨(fun i ↦ ⟨φ (d i), abs_le.mp (hφ_le (d i))⟩,
          fun j ↦ ⟨ψ (d j), abs_le.mp (hψ_le (d j))⟩),
        fun i j ↦ (Real.dist_eq _ _ ▸ hKf.dist_le_mul (d i) (d j)).trans
          (mul_le_mul_of_nonneg_right hKf_le dist_nonneg),
        fun i j ↦ (Real.dist_eq _ _ ▸ hKg.dist_le_mul (d i) (d j)).trans
          (mul_le_mul_of_nonneg_right hKg_le dist_nonneg),
        fun i j ↦ (TauCeti.dualFeasible_ofReal_iff hcap_nn φ ψ).mp hfeas (d i) (d j)⟩
      rw [TauCeti.kantorovichDualValue_def,
        ← funext (lipExt_eq_of_lipschitzWith hd_dense hKf hKf_le hφ_le),
        ← funext (lipExt_eq_of_lipschitzWith hd_dense hKg hKg_le hψ_le)]
      exact ((isClosed_le (ENNReal.continuous_ofReal.comp
        ((lipPairDom_integral_proj_continuous hd_dense μ cap k M (fun p ↦ p.1.1)
            (fun p ↦ p.2.1) (lipPairDom_fst_cont d cap k M)).add
          (lipPairDom_integral_proj_continuous hd_dense (κ y) cap k M (fun p ↦ p.1.2)
            (fun p ↦ p.2.2.1) (lipPairDom_snd_cont d cap k M))))
        continuous_const).closure_subset_iff.mpr (range_subset_iff.mpr fun r ↦ le_iSup
        (fun r ↦ ENNReal.ofReal (∫ x, lipExt d k M (seqDom k M r).1.1 x ∂μ +
          ∫ z, lipExt d k M (seqDom k M r).1.2 z ∂(κ y))) r) (hdense_seq k M p₀)).trans
        (le_iSup (fun ab : ℕ × ℕ ↦ ⨆ r : ℕ, ENNReal.ofReal
          (∫ x, lipExt d ab.1 ab.2 (seqDom ab.1 ab.2 r).1.1 x ∂μ +
            ∫ z, lipExt d ab.1 ab.2 (seqDom ab.1 ab.2 r).1.2 z ∂(κ y))) (k, M))
    · have hle := ((TauCeti.dualFeasible_ofReal_iff hcap_nn _ _).mpr
        (lipPairDom_feasible hd_dense hcap_cont kM.1 kM.2
          (seqDom kM.1 kM.2 r))).ofReal_kantorovichDualValue_le_transportCost
        ((integrable_const (μ := μ) (kM.2 : ℝ)).mono'
          (lipschitzWith_lipExt d kM.1 kM.2 _).continuous.measurable.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ lipExt_abs_le hd_dense kM.1 kM.2 _ x))
        ((integrable_const (μ := κ y) (kM.2 : ℝ)).mono'
          (lipschitzWith_lipExt d kM.1 kM.2 _).continuous.measurable.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ lipExt_abs_le hd_dense kM.1 kM.2 _ x))
      rwa [TauCeti.kantorovichDualValue_def] at hle
  rw [funext hcost_eq]; refine Measurable.iSup fun kM ↦ Measurable.iSup fun r ↦
    ENNReal.measurable_ofReal.comp (measurable_const.add ?_)
  exact (StronglyMeasurable.integral_kernel_prod_right
    (f := fun (_ : F) (z : E) ↦ lipExt d kM.1 kM.2 (seqDom kM.1 kM.2 r).1.2 z)
    ((lipschitzWith_lipExt d kM.1 kM.2
      (seqDom kM.1 kM.2 r).1.2).continuous.measurable.stronglyMeasurable.comp_measurable
      measurable_snd)).measurable
private lemma measurePreserving_transport_prod {E F : Type*} [MeasurableSpace E]
    [MeasurableSpace F] [StandardBorelSpace E] [Nonempty E]
    {ν : Measure (E × F)} [IsProbabilityMeasure ν] (μ : Measure E) [IsProbabilityMeasure μ]
    {T : E × F → E} (hT : Measurable T)
    (hpush : ∀ᵐ y ∂(ν.map Prod.snd), μ.map (fun x ↦ T (x, y)) = condDistrib Prod.fst Prod.snd ν y) :
    MeasurePreserving (fun p : E × F ↦ (T p, p.2)) (μ.prod (ν.map Prod.snd)) ν := by
  refine ⟨hT.prodMk measurable_snd, ?_⟩
  rw [show ν = ((ν.map Prod.snd) ⊗ₘ condDistrib Prod.fst Prod.snd ν).map Prod.swap by
    rw [compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable,
      Measure.map_map measurable_swap (measurable_snd.prodMk measurable_fst)]
    exact Measure.map_id.symm]
  ext A hA
  rw [Measure.map_apply (hT.prodMk measurable_snd) hA,
    Measure.map_apply (measurable_swap (α := F) (β := E)) hA,
    Measure.prod_apply_symm ((hT.prodMk measurable_snd) hA),
    Measure.map_map measurable_snd measurable_swap]
  change ∫⁻ y : F, μ ((fun x ↦ (x, y)) ⁻¹' ((fun a ↦ (T a, a.2)) ⁻¹' A)) ∂
      ((ν.map Prod.snd) ⊗ₘ condDistrib Prod.fst Prod.snd ν).fst =
    ((ν.map Prod.snd) ⊗ₘ condDistrib Prod.fst Prod.snd ν) ((Prod.swap (α := F) (β := E)) ⁻¹' A)
  rw [Measure.fst_compProd, Measure.compProd_apply ((measurable_swap (α := F) (β := E)) hA)]
  refine lintegral_congr_ae (hpush.mono fun y hy ↦ ?_); dsimp only
  rw [← hy]
  change μ ((fun x : E ↦ (x, y)) ⁻¹' ((fun a : E × F ↦ (T a, a.2)) ⁻¹' A)) =
    (Measure.map (T ∘ fun x : E ↦ (x, y)) μ)
      (Prod.mk y ⁻¹' ((Prod.swap (α := F) (β := E)) ⁻¹' A))
  rw [Measure.map_apply (hT.comp measurable_prodMk_right)
    (measurable_prodMk_left ((measurable_swap (α := F) (β := E)) hA))]; rfl
private lemma toReal_transportCost_quad_eq [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ ν : Measure E) :
    (TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) μ ν).toReal =
      (1 / 2 : ℝ) * (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  have hw2 : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) =
      TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) μ ν := by
    simpa only [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm, ENNReal.rpow_two,
      ENNReal.ofReal_pow (norm_nonneg _)] using
      TauCeti.wassersteinEDist_rpow_eq_transportCost (μ := μ) (ν := ν) (p := 2)
        measurable_edist (by norm_num) (by norm_num)
  rw [show (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) =
      fun z : E × E ↦ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) by
    ext z; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring,
    TauCeti.transportCost_const_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top, ← hw2, ENNReal.rpow_two, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow]
private lemma ae_transportCost_quad_ne_top {F : Type*} [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E] [MeasurableSpace F]
    {ν : Measure (E × F)} [IsProbabilityMeasure ν] (hν_mem : MemLp Prod.fst 2 ν)
    (η_X : ProbabilityMeasure E) (hη_mem : MemLp id 2 (η_X : Measure E)) :
    (∀ᵐ y ∂(ν.map Prod.snd), Integrable (fun x : E ↦ ‖x‖ ^ 2) (condDistrib Prod.fst Prod.snd ν y)) ∧
    (∀ᵐ y ∂(ν.map Prod.snd),
      TauCeti.transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) ≠ ⊤) := by
  have hmom : ∀ {σ : Measure E} [IsFiniteMeasure σ], MemLp id 2 σ → TauCeti.HasFiniteMoment 2 σ :=
    fun {σ} _ hσ ↦ by
      have haes : AEStronglyMeasurable (fun y : E ↦ edist (0 : E) y) σ :=
        (measurable_edist.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      have heq : (fun y : E ↦ edist (0 : E) y) = fun y : E ↦ ‖id y‖ₑ := funext edist_zero_left
      exact (TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : E)) haes).mpr
        (by rw [heq]; exact hσ.eNorm)
  have hswap_sq : Integrable (fun q : F × E ↦ ‖q.2‖ ^ 2)
      ((ν.map Prod.snd) ⊗ₘ condDistrib Prod.fst Prod.snd ν) := by
    rw [compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable]
    change Integrable (fun q : F × E ↦ ‖q.2‖ ^ 2) (ν.map Prod.swap)
    rw [integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
      measurable_swap.aemeasurable]
    exact (memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mp hν_mem
  have hκ_sq := ((Measure.integrable_compProd_iff
    (by exact (measurable_snd.norm.pow_const 2).aestronglyMeasurable)).mp hswap_sq).1
  refine ⟨hκ_sq, hκ_sq.mono fun y hy ↦ ?_⟩; have hκ_mem : MemLp id 2
      ((condDistrib Prod.fst Prod.snd ν y).toProbabilityMeasure : Measure E) := by
    simpa using (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr hy
  have hfin := TauCeti.transportCost_norm_sub_sq_div_two_ne_top
    (TauCeti.WassersteinSpace.mk η_X (hmom hη_mem))
    (TauCeti.WassersteinSpace.mk (condDistrib Prod.fst Prod.snd ν y).toProbabilityMeasure
      (hmom hκ_mem))
  rwa [TauCeti.WassersteinSpace.coe_mk, TauCeti.WassersteinSpace.coe_mk] at hfin
private lemma integral_half_norm_sub_sq_eq [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) {S : E → E} (hS : Measurable S) :
    ∫ x : E, (1 / 2 : ℝ) * ‖S x - x‖ ^ 2 ∂μ =
      (∫⁻ x : E, ENNReal.ofReal (‖x - S x‖ ^ 2 / 2) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x : E ↦ (1 / 2 : ℝ) * ‖S x - x‖ ^ 2)
    (Eventually.of_forall fun _ ↦ by positivity)
    (measurable_const.mul ((continuous_norm.measurable.comp (continuous_sub.measurable.comp
        (hS.prodMk measurable_id))).pow_const 2)).aestronglyMeasurable]
  congr 1; exact lintegral_congr fun x ↦ by congr 1; rw [norm_sub_rev]; ring
private lemma norm_sub_sq_le_two_mul_add (a b c : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a - c‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := by
  have htri : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
    simpa [sub_eq_add_neg, add_assoc] using norm_sub_le (a - c) (b - c)
  nlinarith [sq_nonneg (‖a - c‖ - ‖b - c‖), norm_nonneg (a - b), norm_nonneg (a - c),
    norm_nonneg (b - c)]
private lemma lp_coe_sub_eLpNorm_le [MeasurableSpace E]
    {μ : Measure E} (u v : Lp E 2 μ) {r : ℝ} (hr : 0 ≤ r) (hdist : dist u v ≤ r) :
    eLpNorm ((u : E → E) - (v : E → E)) 2 μ ≤ ENNReal.ofReal r :=
  by
    have hdist' : (eLpNorm ((u - v : Lp E 2 μ) : E → E) 2 μ).toReal ≤ r := by
      rw [MeasureTheory.eLpNorm_congr_ae (Lp.coeFn_sub u v)]
      exact (Lp.dist_def u v).symm.trans_le hdist
    rw [← MeasureTheory.eLpNorm_congr_ae (Lp.coeFn_sub u v)]
    exact (ENNReal.le_ofReal_iff_toReal_le (MemLp.eLpNorm_ne_top (Lp.memLp (u - v))) hr).mpr hdist'
private lemma ae_tendsto_of_lp_close [MeasurableSpace E]
    {μ : Measure E} {f : ℕ → E → E} {g : E → E}
    (hclose : ∀ m : ℕ, eLpNorm (f m - g) 2 μ ≤ (1 / 2 : ℝ≥0∞) ^ m) :
    ∀ᵐ x ∂μ, Tendsto (fun m ↦ f m x) atTop (𝓝 (g x)) := by
  let A : ℕ → Set E := fun m ↦ {x : E | (1 / 2 : ℝ) ^ (m / 2 : ℕ) ≤ ‖f m x - g x‖}
  have hA_le : ∀ m : ℕ, μ (A m) ≤ (1 / 2 : ℝ≥0∞) ^ m := fun m ↦ by
    have hmk := MeasureTheory.mul_meas_ge_le_pow_eLpNorm' (μ := μ) (f := f m - g) (p := 2)
      (by norm_num) (by norm_num) (ε := ENNReal.ofReal ((1 / 2 : ℝ) ^ (m / 2 : ℕ)))
    have hset : {x : E | ENNReal.ofReal ((1 / 2 : ℝ) ^ (m / 2 : ℕ)) ≤ ‖(f m - g) x‖ₑ} = A m := by
      ext x; exact ENNReal.ofReal_le_iff_le_toReal eNorm_ne_top
    rw [hset, ENNReal.toReal_ofNat, ENNReal.rpow_two, ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
      ← pow_mul, mul_comm (m / 2) 2] at hmk
    have hpow2 : eLpNorm (f m - g) 2 μ ^ (2 : ℝ) ≤
        (1 / 2 : ℝ≥0∞) ^ (2 * (m / 2 : ℕ)) * (1 / 2 : ℝ≥0∞) ^ m := by
      rw [ENNReal.rpow_two, ← pow_add, add_comm]
      refine (pow_le_pow_left' (hclose m) 2).trans ?_
      rw [← pow_mul, mul_comm]; exact pow_le_pow_of_le_one bot_le (by norm_num) (by omega)
    exact (ENNReal.mul_le_mul_iff_right
      (pow_ne_zero (2 * (m / 2)) (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0))
      (ENNReal.pow_ne_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤))).mp (hmk.trans hpow2)
  have hgeom : ∑' m : ℕ, (1 / 2 : ℝ≥0∞) ^ m ≠ ⊤ := by
    rw [show (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m) = fun m : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) by
      ext m; rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))]; exact ENNReal.ofReal_ne_top
  have hlim_zero := measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hgeom (tsum_le_tsum hA_le))
  have hae_ev : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, ‖f m x - g x‖ < (1 / 2 : ℝ) ^ (m / 2 : ℕ) := by
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hlim_zero
    simp only [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
      Set.mem_iInter, Set.mem_iUnion]; intro N; by_contra hno; push Not at hno
    exact hx (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ by simpa [A] using hno m hm⟩)
  filter_upwards [hae_ev] with x hx; rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hx.mono fun _ h ↦ h.le)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨2 * N, fun m hm ↦ by omega⟩))
private lemma measurable_lp_ae_limit {F ι : Type*} [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    [MeasurableSpace F] (μ : Measure E) [IsFiniteMeasure μ]
    {mLp : MeasurableSpace (Lp E 2 μ)} [BorelSpace (Lp E 2 μ)] {G : F → Lp E 2 μ}
    (hG_meas : Measurable G) :
    ∃ Tbar : E × F → E, Measurable Tbar ∧ ∀ y : F, (fun x : E ↦ Tbar (x, y)) =ᵐ[μ]
      (G y : E → E) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩; have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp E 2 μ) := inferInstance
  have : MeasurableSMul ℝ E := inferInstance
  obtain ⟨sL, hsL_dense⟩ := TopologicalSpace.exists_dense_seq (Lp E 2 μ)
  let rep : ℕ → E → E := fun k ↦ (Lp.aestronglyMeasurable (sL k)).mk (sL k)
  have hidx_ex : ∀ m : ℕ, ∃ idx : F → ℕ, Measurable idx ∧
      ∀ y : F, dist (G y) (sL (idx y)) < (1 / 2 : ℝ) ^ m :=
    fun m ↦ measurable_denseIndex hG_meas hsL_dense (by positivity)
  let idx : ℕ → F → ℕ := fun m ↦ (hidx_ex m).choose
  let Tseq : ℕ → E × F → E := fun m p ↦ rep (idx m p.2) p.1
  have hTseq_meas : ∀ m : ℕ, Measurable (Tseq m) := fun m U hU ↦ by
    rw [show Tseq m ⁻¹' U = ⋃ k : ℕ, ({p : E × F | idx m p.2 = k} ∩ (rep k ∘ Prod.fst) ⁻¹' U) by
      ext p; simp [Tseq]]
    exact MeasurableSet.iUnion fun k ↦
      ((hidx_ex m).choose_spec.1.comp measurable_snd (measurableSet_singleton k)).inter
        ((Lp.aestronglyMeasurable (sL k)).stronglyMeasurable_mk.measurable.comp measurable_fst hU)
  let coord : ι → E × F → ℝ := fun i p ↦
    (Filter.liminf (fun m ↦ ((EuclideanSpace.proj i (b.repr (Tseq m p)) : ℝ) : EReal)) atTop).toReal
  have hcoord_meas : ∀ i : ι, Measurable (coord i) := fun i ↦
    Measurable.ereal_toReal (Measurable.liminf fun m ↦
      (EReal.continuous_coe_iff.mpr continuous_id).measurable.comp
        (((EuclideanSpace.proj i).continuous.comp b.repr.continuous).measurable.comp
          (hTseq_meas m)))
  refine ⟨fun p ↦ ∑ i, coord i p • b i,
    Finset.measurable_sum Finset.univ fun i _ ↦ (hcoord_meas i).smul_const (b i), fun y ↦ ?_⟩
  filter_upwards [ae_tendsto_of_lp_close (f := fun m ↦ rep (idx m y)) (g := (G y : E → E))
    fun m ↦ by
      rw [MeasureTheory.eLpNorm_congr_ae ((Lp.aestronglyMeasurable (sL (idx m y))).ae_eq_mk.symm.sub
        EventuallyEq.rfl)]
      have hle1 := lp_coe_sub_eLpNorm_le (sL (idx m y)) (G y) (by positivity)
        (dist_comm (G y) _ ▸ ((hidx_ex m).choose_spec.2 y).le)
      rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat] at hle1] with x htend
  have hcoord : ∀ i, coord i (x, y) = EuclideanSpace.proj i (b.repr ((G y : E → E) x)) := fun i ↦ by
    have hlim : Tendsto (fun m ↦ ((EuclideanSpace.proj i (b.repr (Tseq m (x, y))) : ℝ) : EReal))
        atTop (𝓝 ((EuclideanSpace.proj i (b.repr ((G y : E → E) x)) : ℝ) : EReal)) :=
      (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        (((EuclideanSpace.proj i).continuous.comp b.repr.continuous).continuousAt.tendsto.comp
          htend); dsimp only [coord]; rw [hlim.liminf_eq, EReal.toReal_coe]
  simp_rw [hcoord]; exact b.sum_repr ((G y : E → E) x)
end ConditionalBrenierHelpers

/-- Existence and joint Borel measurability of the conditional Brenier optimal transport map
`Tbar : E × F → E`: for `(ν.map Prod.snd)`-almost every `y : F`,
`x ↦ Tbar (x, y)` pushes `η_X` forward to `ProbabilityTheory.condDistrib Prod.fst Prod.snd ν y`
and is a quadratic Kantorovich optimal transport map. -/
theorem exists_conditional_brenier_map {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {ν : Measure (E × F)} [IsProbabilityMeasure ν] (hν_mem : MemLp Prod.fst 2 ν)
    (η_X : ProbabilityMeasure E) (hη_mem : MemLp id 2 (η_X : Measure E))
    (hη_ac : (η_X : Measure E) ≪ ρ) :
    ∃ Tbar : E × F → E, Measurable Tbar ∧ MemLp Tbar 2 ((η_X : Measure E).prod (ν.map Prod.snd)) ∧
      (∀ᵐ y ∂(ν.map Prod.snd), (η_X : Measure E).map (fun x ↦ Tbar (x, y)) =
          condDistrib Prod.fst Prod.snd ν y ∧ TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) (fun x ↦ Tbar (x, y))) := by
  let μ : Measure E := (η_X : Measure E); let νY : Measure F := ν.map Prod.snd
  let κ : Kernel F E := condDistrib Prod.fst Prod.snd ν
  let c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  have hc_cont : Continuous c := ENNReal.continuous_ofReal.comp
    ((continuous_fst.sub continuous_snd).norm.pow 2 |>.div_const 2)
  have hswap_sq : Integrable (fun q : F × E ↦ ‖q.2‖ ^ 2) (νY ⊗ₘ κ) := by
    rw [compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable,
      integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
      (measurable_snd.prodMk measurable_fst).aemeasurable]
    exact (memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable).mp hν_mem
  obtain ⟨hκ_sq, hfin_ae⟩ := ae_transportCost_quad_ne_top hν_mem η_X hη_mem
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩; have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp E 2 μ) := inferInstance
  have : PolishSpace (Lp E 2 μ) := inferInstance
  suffices h : ∀ (mLp : MeasurableSpace (Lp E 2 μ)) [BorelSpace (Lp E 2 μ)],
      ∃ Tbar : E × F → E, Measurable Tbar ∧ MemLp Tbar 2 (μ.prod νY) ∧
        (∀ᵐ y ∂νY, μ.map (fun x ↦ Tbar (x, y)) = κ y ∧
          TauCeti.IsKantorovichOptimalTransportMap c μ (κ y) (fun x ↦ Tbar (x, y))) from
    @h (borel (Lp E 2 μ)) (@BorelSpace.mk _ _ (borel (Lp E 2 μ)) rfl)
  intro mLp _
  let Φ : F → Set (Lp E 2 μ) := fun y ↦ {g : Lp E 2 μ |
    (∀ q : Finset (ℕ × ℕ) × ℕ, ∫ x, tentFn d q ((g : E → E) x) ∂μ = ∫ x, tentFn d q x ∂(κ y)) ∧
    ∫⁻ x, c (x, (g : E → E) x) ∂μ ≤ TauCeti.transportCost c μ (κ y)}
  have hΦ_ne : ∀ᵐ y ∂νY, (Φ y).Nonempty := by
    filter_upwards [hfin_ae] with y hfin_y; obtain ⟨u, _, _, _, _, hopt, _, _⟩ :=
      TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := ρ) hη_ac hfin_y
    let Ty : E → E := gradient fun x ↦ (u x).toReal
    have hTy_meas : Measurable Ty := TauCeti.measurable_gradient _
    have hTy_cost : ∫⁻ x, c (x, Ty x) ∂μ = TauCeti.transportCost c μ (κ y) := by
      rw [← TauCeti.transportMapCost_def]; exact hopt.transportMapCost_eq
    have hTy_mem : MemLp Ty 2 μ := by
      rw [memLp_two_iff_integrable_sq_norm hTy_meas.aestronglyMeasurable]
      have hcost_fin : Integrable (fun x : E ↦ ‖x - Ty x‖ ^ 2 / 2) μ := by
        refine ⟨((measurable_id.sub hTy_meas).norm.pow_const 2 |>.div_const
          2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm, show (fun x : E ↦ ‖‖x - Ty x‖ ^ 2 / 2‖ₑ) =
          fun x : E ↦ c (x, Ty x) by ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
            (by positivity)], hTy_cost]; exact hfin_y.lt_top
      refine ((hcost_fin.const_mul 4).add (((memLp_two_iff_integrable_sq_norm
        aestronglyMeasurable_id).mp hη_mem).const_mul 2)).mono'
        (hTy_meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; have h2 := norm_sub_sq_le_two_mul_add (Ty x) 0 x
          simp only [sub_zero, zero_sub, norm_neg, norm_sub_rev (Ty x) x] at h2
          dsimp only [Pi.add_apply, id_eq]; linarith)
    refine ⟨hTy_mem.toLp Ty, fun q ↦ ?_, ?_⟩
    · rw [integral_congr_ae (hTy_mem.coeFn_toLp.mono fun x hx ↦ congrArg (tentFn d q) hx),
        ← integral_map hTy_meas.aemeasurable (continuous_tentFn d q).aestronglyMeasurable,
        hopt.1.map_eq]
    · rw [lintegral_congr_ae (hTy_mem.coeFn_toLp.mono fun x hx ↦
        congrArg (fun z ↦ c (x, z)) hx), hTy_cost]
  have hcost_lsc : LowerSemicontinuous (fun g : Lp E 2 μ ↦ ∫⁻ x, c (x, (g : E → E) x) ∂μ) :=
    lowerSemicontinuous_iff_isClosed_preimage.mpr fun _ ↦
      IsSeqClosed.isClosed fun g g₀ hg hlim ↦ by
        simp only [Set.mem_preimage, Set.mem_Iic] at hg ⊢
        obtain ⟨ms, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
        rw [lintegral_congr_ae (hae.mono fun x hx ↦
          (((hc_cont.continuousAt (x := (x, (g₀ : E → E) x))).tendsto.comp
            ((tendsto_const_nhds (x := x)).prodMk_nhds hx)).liminf_eq).symm)]
        exact (lintegral_liminf_le' fun k ↦ (hc_cont.measurable.comp (measurable_id.prodMk
          (Lp.aestronglyMeasurable (g (ms k))).stronglyMeasurable_mk.measurable)).aemeasurable.congr
          ((Lp.aestronglyMeasurable (g (ms k))).ae_eq_mk.mono fun x hx ↦ by simp [hx])).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hg (ms k)))
  have hgraph_meas : MeasurableSet (SetValuedMap.graph Φ) := by
    rw [show SetValuedMap.graph Φ = (⋂ q : Finset (ℕ × ℕ) × ℕ, {p : F × Lp E 2 μ |
          ∫ x, tentFn d q ((p.2 : E → E) x) ∂μ = ∫ x, tentFn d q x ∂(κ p.1)}) ∩
        {p : F × Lp E 2 μ | ∫⁻ x, c (x, (p.2 : E → E) x) ∂μ ≤ TauCeti.transportCost c μ (κ p.1)} by
      ext p; simp [SetValuedMap.mem_graph_iff, Φ]]
    exact (MeasurableSet.iInter fun q ↦ measurableSet_eq_fun
      ((continuous_integral_tentFn_lp d μ q).measurable.comp measurable_snd)
      ((StronglyMeasurable.integral_kernel_prod_right (f := fun (_ : F) (x : E) ↦ tentFn d q x)
        ((continuous_tentFn d q).measurable.stronglyMeasurable.comp_measurable
          measurable_snd)).measurable.comp measurable_fst)).inter
      (measurableSet_le (hcost_lsc.measurable.comp measurable_snd)
        ((measurable_transportCost_of_continuous μ κ ((continuous_fst.sub continuous_snd).norm.pow 2
          |>.div_const 2) (fun _ : E × E ↦ div_nonneg (sq_nonneg _) (by norm_num))).comp
        measurable_fst))
  obtain ⟨G, hG_meas, hG_ae⟩ :=
    exists_measurableSelection_of_measurableSet_graph νY hgraph_meas hΦ_ne
  obtain ⟨Tbar, hTbar_meas, hTbar_ae⟩ := measurable_lp_ae_limit (stdOrthonormalBasis ℝ E) μ hG_meas
  have hTbar_y_meas : ∀ y : F, Measurable (fun x : E ↦ Tbar (x, y)) := fun y ↦ hTbar_meas.comp
      measurable_prodMk_right
  have hae_res : ∀ᵐ y ∂νY, μ.map (fun x ↦ Tbar (x, y)) = κ y ∧
      TauCeti.IsKantorovichOptimalTransportMap c μ (κ y) (fun x ↦ Tbar (x, y)) := by
    filter_upwards [hG_ae] with y hy; have hmap_eq : μ.map (fun x ↦ Tbar (x, y)) = κ y := by
      refine eq_of_forall_integral_tentFn hd_dense fun q ↦ ?_
      rw [← hy.1 q, integral_map (hTbar_y_meas y).aemeasurable
        (continuous_tentFn d q).aestronglyMeasurable]
      exact integral_congr_ae ((hTbar_ae y).mono fun x hx ↦ congrArg (tentFn d q) hx)
    refine ⟨hmap_eq, ⟨(hTbar_y_meas y).aemeasurable, hmap_eq⟩, ?_⟩
    rw [TauCeti.transportMapCost_def]; exact le_antisymm
      ((lintegral_congr_ae ((hTbar_ae y).mono fun x hx ↦ congrArg (fun z ↦ c (x, z)) hx)).trans_le
        hy.2) (TauCeti.transportCost_le_lintegral_of_hasLaw
        ⟨(hTbar_y_meas y).aemeasurable, hmap_eq⟩ c)
  refine ⟨Tbar, hTbar_meas, ?_, hae_res⟩
  have hsq : Measurable (fun x : E ↦ ‖x‖ ^ 2) := measurable_id.norm.pow_const 2
  rw [memLp_two_iff_integrable_sq_norm hTbar_meas.aestronglyMeasurable, integrable_prod_iff'
    (hTbar_meas.norm.pow_const 2).aestronglyMeasurable]
  refine ⟨hae_res.and hκ_sq |>.mono fun y ⟨hy, hκy⟩ ↦
    (integrable_map_measure hsq.aestronglyMeasurable (hTbar_y_meas y).aemeasurable).mp (hy.1 ▸ hκy),
    ?_⟩
  rw [integrable_congr (hae_res.mono fun y hy ↦ by
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (integral_map (hTbar_y_meas y).aemeasurable hsq.aestronglyMeasurable).symm.trans
      (by rw [hy.1]))]
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using ((Measure.integrable_compProd_iff
    (measurable_snd.norm.pow_const 2).aestronglyMeasurable).mp hswap_sq).2

/-- Evaluation of `otObjective η ν f Tbar` at any conditional Brenier transport map `Tbar`. -/
theorem otObjective_conditional_brenier_eq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] {ν : Measure (E × F)} [IsProbabilityMeasure ν]
    (η_X : ProbabilityMeasure E) {f : E × F → ℝ} (hf_meas : Measurable f)
    (hfν : Integrable f ν) {Tbar : E × F → E} (hTbar_meas : Measurable Tbar)
    (hTbar_mem : MemLp Tbar 2 ((η_X : Measure E).prod (ν.map Prod.snd)))
    (hη_mem : MemLp Prod.fst 2 ((η_X : Measure E).prod (ν.map Prod.snd)))
    (hpush : ∀ᵐ y ∂(ν.map Prod.snd), (η_X : Measure E).map (fun x ↦ Tbar (x, y)) =
        condDistrib Prod.fst Prod.snd ν y)
    (hopt : ∀ᵐ y ∂(ν.map Prod.snd), TauCeti.IsKantorovichOptimalTransportMap
        (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) (fun x ↦ Tbar (x, y))) :
    AdmissibleTransportMap ((η_X : Measure E).prod (ν.map Prod.snd)) f Tbar ∧
    otObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν f Tbar =
      (1 / 2 : ℝ) * ∫ y, (TauCeti.wassersteinEDist 2 (η_X : Measure E)
        (condDistrib Prod.fst Prod.snd ν y)).toReal ^ 2 ∂(ν.map Prod.snd) := by
  let μ : Measure E := (η_X : Measure E); let νY : Measure F := ν.map Prod.snd
  let η : Measure (E × F) := μ.prod νY; let κ : Kernel F E := condDistrib Prod.fst Prod.snd ν
  have hmp := measurePreserving_transport_prod μ hTbar_meas hpush
  have hf_comp_int : Integrable (fun p : E × F ↦ f (Tbar p, p.2)) η :=
    hmp.integrable_comp_of_integrable hfν
  have hf_comp_eq : ∫ p : E × F, f (Tbar p, p.2) ∂η = ∫ p : E × F, f p ∂ν := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf_meas.aestronglyMeasurable]
  have hquad_int : Integrable (fun p : E × F ↦ (1 / 2 : ℝ) * ‖Tbar p - p.1‖ ^ 2) η :=
    ((memLp_two_iff_integrable_sq_norm
      (hTbar_mem.sub hη_mem).aestronglyMeasurable).mp (hTbar_mem.sub hη_mem)).const_mul (1 / 2)
  refine ⟨⟨hTbar_meas, hquad_int.sub hf_comp_int⟩, ?_⟩
  rw [otObjective_def, integral_sub hquad_int hf_comp_int, hf_comp_eq, add_sub_cancel,
    integral_prod_symm _ hquad_int, ← integral_const_mul]
  refine integral_congr_ae (hopt.mono fun y hy ↦ ?_)
  have hcost_y := hy.transportMapCost_eq; rw [TauCeti.transportMapCost_def] at hcost_y
  dsimp only at hcost_y ⊢; rw [integral_half_norm_sub_sq_eq (S := fun x ↦ Tbar (x, y)) μ
    (hTbar_meas.comp measurable_prodMk_right), hcost_y, toReal_transportCost_quad_eq]
section DualityHelpers

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
private lemma lscApprox_kantorovich_dual_le {ν : Measure (E × F)} [IsProbabilityMeasure ν]
    (hν_mem : MemLp Prod.fst 2 ν) (η_X : ProbabilityMeasure E)
    (hη_fst : MemLp Prod.fst 2 ((η_X : Measure E).prod (ν.map Prod.snd)))
    {W2_int : ℝ} (h_inf_le_W2 : ∀ f : E × F → ℝ, Integrable f ν →
      infMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν f ≤ W2_int) (n : ℕ) :
    ∫ y, (TauCeti.transportCost (fun z ↦ ENNReal.ofReal
        (TauCeti.lscApproxAux (fun w : E × E ↦ ENNReal.ofReal (‖w.1 - w.2‖ ^ 2 / 2)) n z))
      (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y)).toReal ∂(ν.map Prod.snd) ≤
      supDualInfMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν := by
  let μ : Measure E := (η_X : Measure E); let νY : Measure F := ν.map Prod.snd
  let η : Measure (E × F) := μ.prod νY; let κ : Kernel F E := condDistrib Prod.fst Prod.snd ν
  let c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq E
  let cn := TauCeti.lscApproxAux c n; let M := n + 1; let DomN := LipPairDom d cn n M
  have hDomN_ne := lipPairDom_nonempty d (TauCeti.lscApproxAux_nonneg c n) n M
  have hDomN_polish := lipPairDom_polishSpace d cn n M
  have hswap : ν.map Prod.swap = νY ⊗ₘ κ :=
    (compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable).symm
  let Ψ : F → Set DomN := fun y ↦ {p : DomN |
    (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (cn z)) μ (κ y)).toReal ≤
      ∫ x, lipExt d n M p.1.1 x ∂μ + ∫ z, lipExt d n M p.1.2 z ∂(κ y)}
  have hΨ_ne : ∀ y : F, (Ψ y).Nonempty := fun y ↦ by
    obtain ⟨_, φ, ψ, hcert, hφ_conj, hψ_conj⟩ :=
      TauCeti.exists_isDualCertificate_of_continuous (μ := μ) (ν := κ y)
        (TauCeti.continuous_lscApproxAux c n) (TauCeti.lscApproxAux_nonneg c n)
        ⟨n, forall_mem_range.mpr (TauCeti.lscApproxAux_le_natCast c n)⟩
    let a : ℝ := φ (d 0); let φ' : E → ℝ := fun x ↦ φ x - a; let ψ' : E → ℝ := fun z ↦ ψ z + a
    have hfeas_raw : ∀ x z, φ x + ψ z ≤ cn (x, z) :=
      (TauCeti.dualFeasible_ofReal_iff
        (TauCeti.lscApproxAux_nonneg c n) φ ψ).mp hcert.dualFeasible
    have hψ'_le : ∀ z, ψ' z ≤ M := fun z ↦ by
      have h1 := (hψ_conj z).le.trans (ciInf_le ⟨ψ z, forall_mem_range.mpr fun x ↦ by
        have := hfeas_raw x z; linarith⟩ (d 0))
      have := TauCeti.lscApproxAux_le_natCast c n (d 0, z); dsimp [ψ', a, cn, M] at h1 ⊢
      push_cast; linarith
    have hφ'_ge : ∀ x, -(M : ℝ) ≤ φ' x := fun x ↦ by
      dsimp [φ']; rw [hφ_conj x]; refine le_sub_iff_add_le.mpr (le_ciInf fun z ↦ ?_)
      have := TauCeti.lscApproxAux_nonneg c n (x, z); have := hψ'_le z
      dsimp [ψ', cn] at *; linarith
    have hφ'_le : ∀ x, φ' x ≤ M := fun x ↦ by
      obtain ⟨z₁, hz₁⟩ := exists_lt_of_ciInf_lt (show ⨅ z, (cn (d 0, z) - ψ z) < a + 1 by
        rw [← hφ_conj (d 0)]; dsimp [a]; linarith)
      have h1 := (hφ_conj x).le.trans (ciInf_le ⟨φ x, forall_mem_range.mpr fun z ↦ by
        have := hfeas_raw x z; linarith⟩ z₁)
      have := TauCeti.lscApproxAux_le_natCast c n (x, z₁)
      have := TauCeti.lscApproxAux_nonneg c n (d 0, z₁); dsimp [φ', cn, M] at h1 hz₁ ⊢
      push_cast; linarith
    have hψ'_ge : ∀ z, -(M : ℝ) ≤ ψ' z := fun z ↦ by
      dsimp [ψ']; rw [hψ_conj z]; refine sub_le_iff_le_add.mp (le_ciInf fun x ↦ ?_)
      have := TauCeti.lscApproxAux_nonneg c n (x, z); have := hφ'_le x; dsimp [φ', cn] at *;
      linarith
    have hLip_φ' : LipschitzWith (n : ℝ≥0) φ' :=
      LipschitzWith.of_le_add_mul n fun x₁ x₂ ↦ le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt (show ⨅ z, (cn (x₂, z) - ψ z) < φ x₂ + ε by
          rw [← hφ_conj x₂]; linarith)
        have h1 := (hφ_conj x₁).le.trans (ciInf_le ⟨φ x₁, forall_mem_range.mpr fun w ↦ by
          have := hfeas_raw x₁ w; linarith⟩ z)
        have h2 := (TauCeti.lipschitzWith_lscApproxAux c n).dist_le_mul (x₁, z) (x₂, z)
        simp only [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
          NNReal.coe_natCast] at h2 ⊢; dsimp [φ', cn] at h1 h2 ⊢; linarith [(abs_le.mp h2).2]
    have hLip_ψ' : LipschitzWith (n : ℝ≥0) ψ' :=
      LipschitzWith.of_le_add_mul n fun z₁ z₂ ↦ le_of_forall_pos_le_add fun ε hε ↦ by
        obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (show ⨅ x, (cn (x, z₂) - φ x) < ψ z₂ + ε by
          rw [← hψ_conj z₂]; linarith)
        have h1 := (hψ_conj z₁).le.trans (ciInf_le ⟨ψ z₁, forall_mem_range.mpr fun w ↦ by
          have := hfeas_raw w z₁; linarith⟩ x)
        have h2 := (TauCeti.lipschitzWith_lscApproxAux c n).dist_le_mul (x, z₁) (x, z₂)
        simp only [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
          NNReal.coe_natCast] at h2 ⊢; dsimp [ψ', cn] at h1 h2 ⊢; linarith [(abs_le.mp h2).2]
    refine ⟨⟨(fun i ↦ ⟨φ' (d i), ⟨hφ'_ge _, hφ'_le _⟩⟩, fun j ↦ ⟨ψ' (d j), ⟨hψ'_ge _, hψ'_le _⟩⟩),
      fun i j ↦ Real.dist_eq _ _ ▸ hLip_φ'.dist_le_mul (d i) (d j),
      fun i j ↦ Real.dist_eq _ _ ▸ hLip_ψ'.dist_le_mul (d i) (d j),
      fun i j ↦ by have := hfeas_raw (d i) (d j); dsimp [φ', ψ']; linarith⟩, ?_⟩
    dsimp [Ψ, Set.mem_ofPred_eq]; rw [funext (lipExt_eq_of_lipschitzWith hd_dense hLip_φ' le_rfl
      (fun x ↦ abs_le.mpr ⟨hφ'_ge x, hφ'_le x⟩)), funext (lipExt_eq_of_lipschitzWith hd_dense
      hLip_ψ' le_rfl (fun z ↦ abs_le.mpr ⟨hψ'_ge z, hψ'_le z⟩)), hcert.toReal_transportCost_eq,
      TauCeti.kantorovichDualValue_def, show ∫ x, φ' x ∂μ = ∫ x, φ x ∂μ - a by
        simpa [φ'] using integral_sub hcert.integrable_left (integrable_const a),
      show ∫ z, ψ' z ∂(κ y) = ∫ z, ψ z ∂(κ y) + a by
        simpa [ψ'] using integral_add hcert.integrable_right (integrable_const a)]
    ring_nf; exact le_rfl
  let g_right : F × DomN → ℝ := fun q ↦ ∫ z, lipExt d n M q.2.1.2 z ∂(κ q.1)
  have hg_right_meas : Measurable g_right :=
    (StronglyMeasurable.integral_kernel_prod_right (κ := κ.comap Prod.fst measurable_fst)
      (f := fun (q : F × DomN) (z : E) ↦ lipExt d n M q.2.1.2 z)
      ((continuous_lipExt_eval hd_dense cn n M (fun p ↦ p.1.2) (fun p ↦ p.2.2.1)
        (lipPairDom_snd_cont d cn n M)).measurable.stronglyMeasurable.comp_measurable
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).measurable
  have hΨ_graph : MeasurableSet (SetValuedMap.graph Ψ) :=
    (show SetValuedMap.graph Ψ = {q : F × DomN |
        (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (cn z)) μ (κ q.1)).toReal ≤
          ∫ x, lipExt d n M q.2.1.1 x ∂μ + g_right q} by
      ext q; simp [SetValuedMap.mem_graph_iff, Ψ, g_right]) ▸
    measurableSet_le (ENNReal.measurable_toReal.comp ((measurable_transportCost_of_continuous
      μ κ (TauCeti.continuous_lscApproxAux c n) (TauCeti.lscApproxAux_nonneg c n)).comp
      measurable_fst)) ((lipPairDom_integral_proj_continuous hd_dense μ cn n M (fun p ↦ p.1.1)
      (fun p ↦ p.2.1) (lipPairDom_fst_cont d cn n M)).measurable.comp measurable_snd
      |>.add hg_right_meas)
  obtain ⟨pSel, hpSel_meas, hpSel_ae⟩ :=
    exists_measurableSelection_of_measurableSet_graph νY hΨ_graph (Eventually.of_forall hΨ_ne)
  let φn : E × F → ℝ := fun q ↦ lipExt d n M (pSel q.2).1.1 q.1
  let ψn : E × F → ℝ := fun q ↦ lipExt d n M (pSel q.2).1.2 q.1
  have hφn_meas : Measurable φn := (continuous_lipExt_eval hd_dense cn n M (fun p ↦ p.1.1)
    (fun p ↦ p.2.1) (lipPairDom_fst_cont d cn n M)).measurable.comp (measurable_fst.prodMk
      (hpSel_meas.comp measurable_snd))
  have hψn_meas : Measurable ψn := (continuous_lipExt_eval hd_dense cn n M (fun p ↦ p.1.2)
    (fun p ↦ p.2.2.1) (lipPairDom_snd_cont d cn n M)).measurable.comp (measurable_fst.prodMk
      (hpSel_meas.comp measurable_snd))
  have hfeas_n : ∀ (x z : E) (y : F), φn (x, y) + ψn (z, y) ≤ ‖x - z‖ ^ 2 / 2 := fun x z y ↦
    (lipPairDom_feasible hd_dense (TauCeti.continuous_lscApproxAux c n) n M (pSel y) x z).trans
      ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (TauCeti.ofReal_lscApproxAux_le c n _))
  let ftilde : E × F → ℝ := fun q ↦ ⨅ j : ℕ, ((1 / 2 : ℝ) * ‖q.1 - d j‖ ^ 2 - φn (d j, q.2))
  have hftilde_bdd : ∀ q : E × F,
      BddBelow (Set.range fun j ↦ (1 / 2 : ℝ) * ‖q.1 - d j‖ ^ 2 - φn (d j, q.2)) := fun q ↦
    ⟨-(M : ℝ), forall_mem_range.mpr fun j ↦ by
      have := (abs_le.mp (lipExt_abs_le hd_dense n M (pSel q.2).1.1 (d j))).2
      have : 0 ≤ (1 / 2 : ℝ) * ‖q.1 - d j‖ ^ 2 := by positivity
      linarith⟩
  have hdom_sq : ∀ {σ : Measure (E × F)} [IsFiniteMeasure σ],
      Integrable (fun q : E × F ↦ ‖q.1‖ ^ 2) σ → Integrable ftilde σ := fun hσ ↦
    integrable_of_le_of_le (Measurable.iInf fun j ↦ (measurable_const.mul ((measurable_fst.sub
        measurable_const).norm.pow_const 2)).sub (hφn_meas.comp
        (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ le_ciInf fun j ↦ by
        have := (abs_le.mp (lipExt_abs_le hd_dense n M (pSel q.2).1.1 (d j))).2
        have : 0 ≤ (1 / 2 : ℝ) * ‖q.1 - d j‖ ^ 2 := by positivity
        linarith)
      (Eventually.of_forall fun q ↦ by
        have h2 := norm_sub_sq_le_two_mul_add q.1 (d 0) 0; simp only [sub_zero] at h2
        have := (abs_le.mp (lipExt_abs_le hd_dense n M (pSel q.2).1.1 (d 0))).1
        exact (ciInf_le (hftilde_bdd q) 0).trans (by dsimp [Pi.add_apply]; linarith))
      (integrable_const (-(M : ℝ))) (hσ.add (integrable_const (‖d 0‖ ^ 2 + M)))
  have hftilde_int_ν := hdom_sq ((memLp_two_iff_integrable_sq_norm
      measurable_fst.aestronglyMeasurable).mp hν_mem)
  have hftilde_int_η := hdom_sq ((memLp_two_iff_integrable_sq_norm
      measurable_fst.aestronglyMeasurable).mp hη_fst)
  have hftilde_cconc : IsCConcaveInX ftilde := fun y ↦ by
    let gSeq : ℕ → E → ℝ := fun j z ↦ ⟪z, d j⟫ - (1 / 2 : ℝ) * ‖d j‖ ^ 2 + φn (d j, y)
    have hup : ∀ z, BddAbove (Set.range fun i ↦ gSeq i z) := fun z ↦
      ⟨(1 / 2 : ℝ) * ‖z‖ ^ 2 + M, forall_mem_range.mpr fun i ↦ by
        have := (abs_le.mp (lipExt_abs_le hd_dense n M (pSel y).1.1 (d i))).2
        have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - d i‖ ^ 2 := by positivity
        rw [norm_sub_sq_real] at hsq; dsimp [gSeq]; linarith⟩
    rw [show (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - ftilde (z, y)) = fun z : E ↦ ⨆ j : ℕ, gSeq j z by
      ext z; have hid : ∀ j, (1 / 2 : ℝ) * ‖z‖ ^ 2 =
          gSeq j z + ((1 / 2 : ℝ) * ‖z - d j‖ ^ 2 - φn (d j, y)) :=
        fun j ↦ by dsimp [gSeq]; rw [norm_sub_sq_real]; ring
      refine le_antisymm (sub_le_comm.mp (le_ciInf fun j ↦ ?_)) (ciSup_le fun j ↦ ?_)
      · have := le_ciSup (hup z) j; have := hid j; linarith
      · have := ciInf_le (hftilde_bdd (z, y)) j; have := hid j; linarith]
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ciSup_le fun j ↦ ?_⟩
    have hlin : gSeq j (a • z₁ + b • z₂) = a * gSeq j z₁ + b * gSeq j z₂ := by
      dsimp [gSeq]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      calc a * ⟪z₁, d j⟫ + b * ⟪z₂, d j⟫ - (1 / 2 : ℝ) * ‖d j‖ ^ 2 + φn (d j, y)
          = a * (⟪z₁, d j⟫ - (1 / 2 : ℝ) * ‖d j‖ ^ 2 + φn (d j, y)) +
            b * (⟪z₂, d j⟫ - (1 / 2 : ℝ) * ‖d j‖ ^ 2 + φn (d j, y)) -
            (a + b - 1) * (-(1 / 2 : ℝ) * ‖d j‖ ^ 2 + φn (d j, y)) := by ring
        _ = a * (⟪z₁, d j⟫ - (1 / 2 : ℝ) * ‖d j‖ ^ 2 + φn (d j, y)) +
            b * (⟪z₂, d j⟫ - (1 / 2 : ℝ) * ‖d j‖ ^ 2 + φn (d j, y)) := by
          rw [hab, sub_self, zero_mul, sub_zero]
    rw [hlin, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hup z₁) j) ha)
      (mul_le_mul_of_nonneg_left (le_ciSup (hup z₂) j) hb)
  have hφn_le_ftilde : ∀ (q : E × F) (w : E),
      φn q ≤ (1 / 2 : ℝ) * ‖w - q.1‖ ^ 2 - ftilde (w, q.2) := fun q w ↦ by
    suffices ftilde (w, q.2) ≤ (1 / 2 : ℝ) * ‖w - q.1‖ ^ 2 - φn q by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (Continuous.continuousAt (f := fun z : E ↦ (1 / 2 : ℝ) * ‖w - z‖ ^ 2 -
        lipExt d n M (pSel q.2).1.1 z) ((continuous_const.mul ((continuous_const.sub
          continuous_id).norm.pow 2)).sub
        (lipschitzWith_lipExt d n M (pSel q.2).1.1).continuous)) ε hε
    obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hd_dense q.1) δ hδ
    have hdist := Real.dist_eq _ _ ▸ hball (dist_comm q.1 (d j) ▸ hj)
    linarith [ciInf_le (hftilde_bdd (w, q.2)) j, (abs_lt.mp hdist).2]
  have hψn_int_ν : Integrable ψn ν := (integrable_const (M : ℝ)).mono' hψn_meas.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _ ▸ lipExt_abs_le hd_dense n M _ _)
  have hφn_int_η : Integrable φn η := (integrable_const (M : ℝ)).mono' hφn_meas.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _ ▸ lipExt_abs_le hd_dense n M _ _)
  have hint_b : Integrable (fun y : F ↦ ∫ z, lipExt d n M (pSel y).1.2 z ∂(κ y)) νY :=
    (integrable_const (M : ℝ)).mono'
      (hg_right_meas.comp (measurable_id.prodMk hpSel_meas)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
        (abs_integral_le_integral_abs.trans (by
          simpa [Measure.real_def] using integral_mono_of_nonneg (μ := κ y)
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const (M : ℝ))
            (Eventually.of_forall fun z ↦ lipExt_abs_le hd_dense n M _ z))))
  have hcost_n_int : Integrable
      (fun y : F ↦ (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (cn z)) μ (κ y)).toReal) νY :=
    (integrable_const ((n : ℝ) + 1)).mono'
      (ENNReal.measurable_toReal.comp (measurable_transportCost_of_continuous μ κ
        (TauCeti.continuous_lscApproxAux c n)
        (TauCeti.lscApproxAux_nonneg c n))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((TauCeti.transportCost_le_lintegral
          (TauCeti.isCoupling_prod μ (κ y)) (fun z ↦ ENNReal.ofReal (cn z))).trans
          ((lintegral_mono fun z ↦
            ENNReal.ofReal_le_ofReal (TauCeti.lscApproxAux_le_natCast c n z)).trans_eq
              (by rw [lintegral_const, measure_univ, mul_one])))
        rw [ENNReal.toReal_ofReal (Nat.cast_nonneg n)] at this; linarith)
  have hψn_swap : Integrable (fun q : F × E ↦ ψn (q.2, q.1)) (νY ⊗ₘ κ) := by
    change Integrable (ψn ∘ Prod.swap) (νY ⊗ₘ κ)
    rw [← hswap, integrable_map_measure (hψn_meas.comp measurable_swap).aestronglyMeasurable
      measurable_swap.aemeasurable]; exact hψn_int_ν
  have hν_swap : (νY ⊗ₘ κ).map Prod.swap = ν := by
    rw [← hswap, Measure.map_map measurable_swap measurable_swap]; simp
  refine ((by
    rw [integral_add hφn_int_η.integral_prod_right hint_b, integral_prod_symm φn hφn_int_η]
    conv_rhs => rw [← hν_swap, integral_map measurable_swap.aemeasurable
      hψn_meas.aestronglyMeasurable]
    dsimp only [Prod.swap]; rw [Measure.integral_compProd hψn_swap] :
      ∫ y, (∫ x, lipExt d n M (pSel y).1.1 x ∂μ + ∫ z, lipExt d n M (pSel y).1.2 z ∂(κ y)) ∂νY =
        ∫ p, φn p ∂η + ∫ p, ψn p ∂ν) ▸ integral_mono_ae hcost_n_int
    (hφn_int_η.integral_prod_right.add hint_b) hpSel_ae).trans
    ((?_ : ∫ p, φn p ∂η + ∫ p, ψn p ∂ν ≤ infMapObjective η ν ftilde).trans ?_)
  · rw [infMapObjective_def]
    refine le_csInf ⟨otObjective η ν ftilde Prod.fst, ⟨Prod.fst, ⟨measurable_fst,
      hftilde_int_η.neg.congr (Eventually.of_forall fun p ↦ by simp)⟩, rfl⟩⟩
      fun _ ⟨T, hT, hTr⟩ ↦ by
      rw [← hTr, otObjective_def]
      have hi1 := integral_mono hψn_int_ν hftilde_int_ν fun q ↦ le_ciInf fun j ↦ by
        have := hfeas_n (d j) q.1 q.2; rw [norm_sub_rev] at this; linarith
      have hi2 := integral_mono hφn_int_η hT.2 (fun p ↦ hφn_le_ftilde p (T p)); linarith
  · rw [supDualInfMapObjective_def]; exact le_csSup
      ⟨W2_int, by rintro r ⟨f, _, hfν, _, rfl⟩; exact h_inf_le_W2 f hfν⟩
      ⟨ftilde, hftilde_cconc, hftilde_int_ν, hftilde_int_η, rfl⟩
end DualityHelpers

/-- **Theorem 1 (`\label{thm:conditioning}`, `\eqref{eq:OT-formulation-push-forward}`)**:
Strong minimax duality and `η`-a.e. uniqueness of the conditional Brenier map. -/
theorem conditioning_minimax_duality {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {ν : Measure (E × F)} [IsProbabilityMeasure ν] (hν_mem : MemLp Prod.fst 2 ν)
    (η_X : ProbabilityMeasure E) (hη_mem : MemLp id 2 (η_X : Measure E))
    (hη_ac : (η_X : Measure E) ≪ ρ) :
    supDualInfMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν =
      (1 / 2 : ℝ) * ∫ y, (TauCeti.wassersteinEDist 2 (η_X : Measure E)
        (condDistrib Prod.fst Prod.snd ν y)).toReal ^ 2 ∂(ν.map Prod.snd) ∧
    ∃ Tbar : E × F → E, Measurable Tbar ∧ MemLp Tbar 2 ((η_X : Measure E).prod (ν.map Prod.snd)) ∧
      (∀ᵐ y ∂(ν.map Prod.snd), (η_X : Measure E).map (fun x ↦ Tbar (x, y)) =
          condDistrib Prod.fst Prod.snd ν y ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) (fun x ↦ Tbar (x, y))) ∧
      (∀ (f : E × F → ℝ), Measurable f → Integrable f ν →
        AdmissibleTransportMap ((η_X : Measure E).prod (ν.map Prod.snd)) f Tbar ∧
        otObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν f Tbar =
          supDualInfMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν) ∧
      (∀ (T' : E × F → E), Measurable T' → (∀ᵐ y ∂(ν.map Prod.snd),
          (η_X : Measure E).map (fun x ↦ T' (x, y)) = condDistrib Prod.fst Prod.snd ν y) →
        (∃ f : E × F → ℝ, Measurable f ∧ Integrable f ν ∧
          AdmissibleTransportMap ((η_X : Measure E).prod (ν.map Prod.snd)) f T' ∧
          otObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν f T' =
            supDualInfMapObjective ((η_X : Measure E).prod (ν.map Prod.snd)) ν) →
        T' =ᵐ[(η_X : Measure E).prod (ν.map Prod.snd)] Tbar) := by
  let μ : Measure E := (η_X : Measure E); let νY : Measure F := ν.map Prod.snd
  let η : Measure (E × F) := μ.prod νY; let κ : Kernel F E := condDistrib Prod.fst Prod.snd ν
  let c : E × E → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  obtain ⟨Tbar, hTbar_meas, hTbar_mem, hae_res⟩ :=
    exists_conditional_brenier_map (ρ := ρ) hν_mem η_X hη_mem hη_ac
  have hη_fst : MemLp Prod.fst 2 η := by
    rw [memLp_two_iff_integrable_sq_norm measurable_fst.aestronglyMeasurable,
      integrable_prod_iff' (measurable_fst.norm.pow_const 2).aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun _ ↦
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hη_mem,
      by simp only [Real.norm_of_nonneg (sq_nonneg _)]; exact integrable_const _⟩
  let W2_int : ℝ := (1 / 2 : ℝ) * ∫ y, (TauCeti.wassersteinEDist 2 μ (κ y)).toReal ^ 2 ∂νY
  have hmp_bar := measurePreserving_transport_prod μ hTbar_meas (hae_res.mono fun _ h ↦ h.1)
  have h_inf_le_W2 : ∀ f : E × F → ℝ, Integrable f ν → infMapObjective η ν f ≤ W2_int := by
    intro f hfν; have hf_eq := hfν.1.ae_eq_mk
    obtain ⟨hadm₀, hobj₀⟩ := otObjective_conditional_brenier_eq η_X
      hfν.1.stronglyMeasurable_mk.measurable (hfν.congr hf_eq) hTbar_meas hTbar_mem hη_fst
      (hae_res.mono fun _ h ↦ h.1) (hae_res.mono fun _ h ↦ h.2)
    have hae_comp := hmp_bar.quasiMeasurePreserving.ae_eq_comp hf_eq
    have hobj_f : otObjective η ν f Tbar = W2_int := by
      rw [otObjective_def, integral_congr_ae hf_eq, integral_congr_ae (hae_comp.mono fun p hp ↦ by
        dsimp only [Function.comp] at hp; rw [hp]), ← otObjective_def]; exact hobj₀
    rw [infMapObjective_def]
    by_cases hbdd : BddBelow
      {s : ℝ | ∃ T, AdmissibleTransportMap η f T ∧ otObjective η ν f T = s}
    · exact csInf_le hbdd ⟨Tbar, ⟨hTbar_meas, hadm₀.2.congr (hae_comp.mono fun _ hp ↦ by
        simp only [Function.comp_apply] at hp; dsimp only; rw [← hp])⟩, hobj_f⟩
    · rw [Real.sInf_of_not_bddBelow hbdd]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsup_le : supDualInfMapObjective η ν ≤ W2_int := by
    rw [supDualInfMapObjective_def]
    refine csSup_le ⟨infMapObjective η ν 0, 0, fun _ ↦ ?_, integrable_zero _ ℝ ν,
      integrable_zero _ ℝ η, rfl⟩ (fun _ ⟨f, _, hfν, _, hr⟩ ↦ hr ▸ h_inf_le_W2 f hfν)
    convert (((convexOn_univ_norm (E := E)).pow (fun (x : E) _ ↦ norm_nonneg x) 2).smul
      (by positivity : (0 : ℝ) ≤ 1 / 2)) using 1; ext x; simp
  have hW2_eq_cost : W2_int = ∫ y, (TauCeti.transportCost c μ (κ y)).toReal ∂νY :=
    (integral_const_mul _ _).symm.trans (integral_congr_ae (Eventually.of_forall fun y ↦
      (toReal_transportCost_quad_eq μ (κ y)).symm))
  have hcost_int : Integrable (fun y : F ↦ (TauCeti.transportCost c μ (κ y)).toReal) νY := by
    refine ((Measure.measurePreserving_swap (μ := νY) (ν := μ)).integrable_comp_of_integrable
      (((memLp_two_iff_integrable_sq_norm (hTbar_mem.sub hη_fst).aestronglyMeasurable).mp
        (hTbar_mem.sub hη_fst)).const_mul (1 / 2))).integral_prod_left.congr ?_
    filter_upwards [hae_res] with y hy; have hcost_y := hy.2.transportMapCost_eq
    rw [TauCeti.transportMapCost_def] at hcost_y; dsimp only [μ, c] at hcost_y
    dsimp only [Function.comp, Prod.swap, Pi.sub_apply]
    rw [integral_half_norm_sub_sq_eq (S := fun x ↦ Tbar (x, y)) (η_X : Measure E)
      (hTbar_meas.comp measurable_prodMk_right), hcost_y]
  have hfin_ae := (ae_transportCost_quad_ne_top hν_mem η_X hη_mem).2
  have hval_eq : supDualInfMapObjective η ν = W2_int := le_antisymm hsup_le
    (hW2_eq_cost ▸ le_of_tendsto' (tendsto_integral_of_dominated_convergence
      (fun y : F ↦ (TauCeti.transportCost c μ (κ y)).toReal) (fun n ↦
        (ENNReal.measurable_toReal.comp (measurable_transportCost_of_continuous μ κ
          (TauCeti.continuous_lscApproxAux c n)
          (TauCeti.lscApproxAux_nonneg c n))).aestronglyMeasurable) hcost_int
      (fun n ↦ by
        filter_upwards [hfin_ae] with y hy
        simp only [Function.comp_apply, Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hy
          (TauCeti.transportCost_mono (TauCeti.ofReal_lscApproxAux_le c n)))
      (by filter_upwards [hfin_ae] with y hy
          have hc_cont : Continuous c := ENNReal.continuous_ofReal.comp
            ((continuous_fst.sub continuous_snd).norm.pow 2 |>.div_const 2)
          have hsup_y : TauCeti.transportCost c μ (κ y) = ⨆ n : ℕ, TauCeti.transportCost
              (fun z ↦ ENNReal.ofReal (TauCeti.lscApproxAux c n z)) μ (κ y) := by
            simpa only [TauCeti.coe_lscApprox_apply] using
              TauCeti.transportCost_eq_iSup_transportCost_lscApprox
                isTightMeasureSet_singleton isTightMeasureSet_singleton hc_cont.lowerSemicontinuous
          exact (ENNReal.continuousAt_toReal hy).tendsto.comp (hsup_y ▸ tendsto_atTop_iSup
            fun m n hmn ↦ TauCeti.transportCost_mono fun z ↦
              ENNReal.ofReal_le_ofReal (TauCeti.monotone_lscApproxAux c z hmn))))
      (lscApprox_kantorovich_dual_le hν_mem η_X hη_fst h_inf_le_W2))
  refine ⟨hval_eq, Tbar, hTbar_meas, hTbar_mem, hae_res, fun f hf_meas hfν ↦ ?_,
    fun T' hT'_meas hT'_push ⟨f, hf_meas, hfν, hadm', hobj'⟩ ↦ ?_⟩
  · obtain ⟨hadm, hobj⟩ := otObjective_conditional_brenier_eq η_X hf_meas hfν
      hTbar_meas hTbar_mem hη_fst (hae_res.mono fun _ h ↦ h.1) (hae_res.mono fun _ h ↦ h.2)
    exact ⟨hadm, hobj.trans hval_eq.symm⟩
  · have hmp' := measurePreserving_transport_prod μ hT'_meas hT'_push
    have hf_comp : Integrable (fun p : E × F ↦ f (T' p, p.2)) η :=
      hmp'.integrable_comp_of_integrable hfν
    have hquad' : Integrable (fun p : E × F ↦ (1 / 2 : ℝ) * ‖T' p - p.1‖ ^ 2) η :=
      (hadm'.2.add hf_comp).congr (Eventually.of_forall fun p ↦ by dsimp [Pi.add_apply]; ring)
    have hquad'_ae : ∀ᵐ y ∂νY, Integrable (fun x : E ↦ (1 / 2 : ℝ) * ‖T' (x, y) - x‖ ^ 2) μ :=
      ((integrable_prod_iff' ((measurable_const.mul ((hT'_meas.sub measurable_fst).norm.pow_const
        2)).aestronglyMeasurable)).mp hquad').1
    have hobj'_quad : ∫ y, ∫ x, (1 / 2 : ℝ) * ‖T' (x, y) - x‖ ^ 2 ∂μ ∂νY =
        ∫ y, (TauCeti.transportCost c μ (κ y)).toReal ∂νY := by
      rw [← integral_prod_symm _ hquad', ← hW2_eq_cost, ← hval_eq, ← hobj', otObjective_def,
        integral_sub hquad' hf_comp, ← hmp'.map_eq,
        integral_map hmp'.measurable.aemeasurable hf_meas.aestronglyMeasurable, add_sub_cancel]
    have hT'_enorm : ∀ y, (∫⁻ x, c (x, T' (x, y)) ∂μ).toReal =
        ∫ x, (1 / 2 : ℝ) * ‖T' (x, y) - x‖ ^ 2 ∂μ :=
      fun y ↦ (integral_half_norm_sub_sq_eq μ (hT'_meas.comp measurable_prodMk_right)).symm
    have hT'_ne_top : ∀ y, Integrable (fun x ↦ (1 / 2 : ℝ) * ‖T' (x, y) - x‖ ^ 2) μ →
        (∫⁻ x, c (x, T' (x, y)) ∂μ) ≠ ⊤ := fun y hy ↦ (by
      rw [show (fun x ↦ c (x, T' (x, y))) = fun x ↦ ‖(1 / 2 : ℝ) * ‖T' (x, y) - x‖ ^ 2‖ₑ by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]; simp only [c,
          norm_sub_rev]; ring_nf]; exact hy.2.ne)
    have heq_ae := (integral_eq_iff_of_ae_le hcost_int hquad'.integral_prod_right
      (by filter_upwards [hT'_push, hquad'_ae] with y hy_push hy_int; rw [← hT'_enorm y]
          exact ENNReal.toReal_mono (hT'_ne_top y hy_int)
            (TauCeti.transportCost_le_lintegral_of_hasLaw
            ⟨(hT'_meas.comp measurable_prodMk_right).aemeasurable, hy_push⟩ c))).mp hobj'_quad.symm
    have hmeas_swap : MeasurableSet {q : F × E | T' q.swap = Tbar q.swap} :=
      measurableSet_eq_fun (hT'_meas.comp measurable_swap) (hTbar_meas.comp measurable_swap)
    have h0 := ae_iff.mp ((Measure.ae_prod_iff_ae_ae hmeas_swap).mpr (by
      filter_upwards [hfin_ae, hae_res, hT'_push, hquad'_ae,
        heq_ae] with y hfin_y hy_bar hy_push hy_int hy_eq
      obtain ⟨_, _, _, _, _, _, _, huniq⟩ :=
        TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := ρ) hη_ac hfin_y
      exact (huniq (fun x ↦ T' (x, y)) ⟨⟨(hT'_meas.comp measurable_prodMk_right).aemeasurable,
        hy_push⟩, by rw [TauCeti.transportMapCost_def]; exact (ENNReal.toReal_eq_toReal_iff'
          (hT'_ne_top y hy_int) hfin_y).mp ((hT'_enorm y).trans hy_eq.symm)⟩).trans
        (huniq (fun x ↦ Tbar (x, y)) hy_bar.2).symm))
    rw [← (Measure.measurePreserving_swap (μ := μ) (ν := νY)).map_eq] at h0
    change (Measure.map Prod.swap (μ.prod νY)) {q : F × E | T' q.swap = Tbar q.swap}ᶜ = 0 at h0
    rw [Measure.map_apply measurable_swap hmeas_swap.compl] at h0; exact ae_iff.mpr h0

/-! ### 4. Strong-Convexity Optimality-Gap Stability Bound -/

section OptGap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]

/-- **Lemma 1 (`\label{lem:opt-gap}`, $L^2(\eta)$ map error bound)**:
When `fHat` is `α`-strongly `c`-concave in `x` (`0 < α`), the squared $L^2(\eta)$ error between any
admissible map `THat` and the conditional Brenier map `Tbar` is controlled by `(4 / α) * optGap`. -/
theorem optGap_l2_error_bound {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {ν : Measure (E × F)} [IsProbabilityMeasure ν] (hν_mem : MemLp Prod.fst 2 ν)
    (η_X : ProbabilityMeasure E) (hη_mem : MemLp id 2 (η_X : Measure E))
    (hη_ac : (η_X : Measure E) ≪ ρ) {α : ℝ} (hα : 0 < α) {fHat : E × F → ℝ}
    (hf_strong : IsAlphaStronglyConvexInX α fHat) (hf_meas : Measurable fHat)
    (hfη : Integrable fHat ((η_X : Measure E).prod (ν.map Prod.snd))) (hfν : Integrable fHat ν)
    (hb : ∃ b : E × F → ℝ, Integrable b ((η_X : Measure E).prod (ν.map Prod.snd)) ∧
      ∀ z x y, b (x, y) ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 - fHat (z, y)) {THat : E × F → E}
    (hTHat : AdmissibleTransportMap ((η_X : Measure E).prod (ν.map Prod.snd)) fHat THat) :
    ∃ Tbar : E × F → E, Measurable Tbar ∧ (∀ᵐ y ∂(ν.map Prod.snd),
        (η_X : Measure E).map (fun x ↦ Tbar (x, y)) = condDistrib Prod.fst Prod.snd ν y ∧
        TauCeti.IsKantorovichOptimalTransportMap
          (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (η_X : Measure E) (condDistrib Prod.fst Prod.snd ν y) (fun x ↦ Tbar (x, y))) ∧
      Integrable (fun p ↦ ‖THat p - Tbar p‖ ^ 2) ((η_X : Measure E).prod (ν.map Prod.snd)) ∧
      ∫ p, ‖THat p - Tbar p‖ ^ 2 ∂((η_X : Measure E).prod (ν.map Prod.snd)) ≤
        (4 / α) * optGap ((η_X : Measure E).prod (ν.map Prod.snd)) ν fHat THat := by
  let η : Measure (E × F) := (η_X : Measure E).prod (ν.map Prod.snd)
  obtain ⟨TStar, _, _, hgrowth⟩ :=
    exists_inner_minimizer_of_isAlphaStronglyConvexInX (ν := ν) hα hf_strong hf_meas hfη hb
  obtain ⟨_, Tbar, hTbar_meas, _, hae_res, hbar_opt, _⟩ :=
    conditioning_minimax_duality (ρ := ρ) hν_mem η_X hη_mem hη_ac
  obtain ⟨hadm_bar, hobj_bar⟩ := hbar_opt fHat hf_meas hfν
  obtain ⟨hint1, hle1⟩ := hgrowth THat hTHat; obtain ⟨hint2, hle2⟩ := hgrowth Tbar hadm_bar
  have hdom := (hint1.const_mul 2).add (hint2.const_mul 2)
  have hint_diff : Integrable (fun p : E × F ↦ ‖THat p - Tbar p‖ ^ 2) η :=
    hdom.mono' ((hTHat.1.sub hTbar_meas).norm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (norm_sub_sq_le_two_mul_add (THat p) (Tbar p) (TStar p)))
  refine ⟨Tbar, hTbar_meas, hae_res, hint_diff, ?_⟩
  have hmono := integral_mono hint_diff hdom fun p ↦ norm_sub_sq_le_two_mul_add (THat p) (Tbar p)
      (TStar p)
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
    integral_const_mul] at hmono; rw [optGap_def, ← hobj_bar]
  have hdiv : ∫ p : E × F, ‖THat p - Tbar p‖ ^ 2 ∂η ≤
      (2 * ((otObjective η ν fHat THat - infMapObjective η ν fHat) +
        (otObjective η ν fHat Tbar - infMapObjective η ν fHat))) / (α / 2) :=
    (le_div_iff₀' (by positivity)).mpr (by dsimp only [η] at hint_diff hmono ⊢; nlinarith)
  convert hdiv using 1; field_simp [hα.ne']; ring

/-- **Lemma 1 (`\label{lem:opt-gap}`, `\eqref{eq:T-error-opt-gap}`)**:
The $L^2(\nu_Y)$ random bounded-Lipschitz distance between the conditional pushforward
`y ↦ η_X.map (fun x ↦ THat (x, y))` and the true posterior
`y ↦ (ν_{X|Y}(· | y)).toProbabilityMeasure` is bounded above by
`√((4 / α) * optGap η ν fHat THat)`. -/
theorem optGap_error_bound {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {ν : Measure (E × F)} [IsProbabilityMeasure ν] (hν_mem : MemLp Prod.fst 2 ν)
    (η_X : ProbabilityMeasure E) (hη_mem : MemLp id 2 (η_X : Measure E))
    (hη_ac : (η_X : Measure E) ≪ ρ) {α : ℝ} (hα : 0 < α) {fHat : E × F → ℝ}
    (hf_strong : IsAlphaStronglyConvexInX α fHat) (hf_meas : Measurable fHat)
    (hfη : Integrable fHat ((η_X : Measure E).prod (ν.map Prod.snd))) (hfν : Integrable fHat ν)
    (hb : ∃ b : E × F → ℝ, Integrable b ((η_X : Measure E).prod (ν.map Prod.snd)) ∧
      ∀ z x y, b (x, y) ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 - fHat (z, y)) {THat : E × F → E}
    (hTHat : AdmissibleTransportMap ((η_X : Measure E).prod (ν.map Prod.snd)) fHat THat) :
    randomBoundedLipschitzDist (ν.map Prod.snd) (fun y ↦ η_X.map (fun x ↦ THat (x, y)))
        (fun y ↦ (condDistrib Prod.fst Prod.snd ν y).toProbabilityMeasure) ≤
      Real.sqrt ((4 / α) * optGap ((η_X : Measure E).prod (ν.map Prod.snd)) ν fHat THat) := by
  let μ : Measure E := (η_X : Measure E); let νY : Measure F := ν.map Prod.snd
  obtain ⟨Tbar, hTbar_meas, hae_res, hint_diff, hle_sq⟩ :=
    optGap_l2_error_bound (ρ := ρ) hν_mem η_X hη_mem hη_ac hα hf_strong hf_meas hfη hfν hb hTHat
  rw [show randomBoundedLipschitzDist νY (fun y ↦ η_X.map (fun x ↦ THat (x, y)))
        (fun y ↦ (condDistrib Prod.fst Prod.snd ν y).toProbabilityMeasure) =
      randomBoundedLipschitzDist νY (fun y ↦ η_X.map (fun x ↦ THat (x, y)))
        (fun y ↦ η_X.map (fun x ↦ Tbar (x, y))) by
    rw [randomBoundedLipschitzDist_def (X := E), randomBoundedLipschitzDist_def (X := E)]
    refine congrArg sSup (congrArg Set.range (funext fun g ↦ congrArg Real.sqrt
      (integral_congr_ae (hae_res.mono fun y hy ↦ by
        dsimp only; congr 2
        rw [Measure.coe_toProbabilityMeasure, ← hy.1]; rfl))))]
  exact (randomBoundedLipschitzDist_map_le η_X (P := νY) (Y := E) (S₁ := fun y x ↦ THat (x, y))
    (S₂ := fun y x ↦ Tbar (x, y)) (hTHat.1.comp (measurable_swap (α := F) (β := E)))
    (hTbar_meas.comp (measurable_swap (α := F) (β := E)))
    (((Measure.measurePreserving_swap (μ := νY) (ν := μ)).integrable_comp_of_integrable
        hint_diff).congr (Eventually.of_forall fun z ↦ by simp [Prod.swap, dist_eq_norm]))).trans
    ((by rw [integral_prod_symm _ hint_diff]; congr 1; ext y; congr 1; ext x; simp [dist_eq_norm] :
      (∫ y, ∫ x, dist (THat (x, y)) (Tbar (x, y)) ^ 2 ∂μ ∂νY) = ∫ p, ‖THat p
        - Tbar p‖ ^ 2 ∂(μ.prod νY)) ▸ Real.sqrt_le_sqrt hle_sq)
end OptGap
end Papers.arxiv_2403_15630
