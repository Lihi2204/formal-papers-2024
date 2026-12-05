module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragičević,
   "Hyers-Ulam stability for finite-dimensional nonautonomous dynamics",
   arXiv:2401.04516 (v1), https://arxiv.org/abs/2401.04516. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/
public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous-Time Hyers–Ulam Stability, Summable Dichotomy, and Summable Trichotomy
Continuous-time foundations for $x' = A(t)x$ on a real Banach space $E$ (covering $\mathbb{R}^d$
with any norm and operator norm): propagator continuity, variation of constants, Hyers–Ulam
stability (with/without uniqueness), summable and exponential dichotomies/trichotomies, Coppel's
inequality, stable/unstable subspaces, and bounded inhomogeneous admissibility lemmas.

## Main declarations

- **Linear ODE propagators & variation of constants**: `IsLinearODESol`,
  `continuous_uncurry_linearODEEvol`, `hasDerivAt_linearODEEvol_add_integral`,
  `eq_linearODEEvol_add_integral`.
- **Hyers–Ulam stability & uniqueness**: `IsContHyersUlamStableWith`, `IsContHyersUlamStable`,
  `IsContHyersUlamStableUniqueWith`, `IsContHyersUlamStableUnique`,
  `eq_zero_of_bounded_isLinearODESol_of_contHyersUlamStableUnique`.
- **Summable and exponential dichotomies & trichotomies**: `HasSummableDichotomyOnWith`,
  `HasSummableDichotomyOn`, `AdmitsSummableDichotomyOn`, `HasContExpDichotomyOnWith`,
  `HasContExpDichotomyOn`, `AdmitsContExpDichotomyOn`, `HasSummableTrichotomy`,
  `AdmitsSummableTrichotomy`, `HasContExpTrichotomy`, `AdmitsContExpTrichotomy`.
- **Stable/unstable subspaces, Coppel's inequality & complements**: `comp_self_of_idem`,
  `contStableSubspace`, `contUnstableSubspace`,
  `norm_linearODEEvol_comp_proj_le_of_summableDichotomyOn`,
  `norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn`,
  `range_proj_zero_eq_contStableSubspace`, `ker_proj_zero_eq_contUnstableSubspace`,
  `hasSummableDichotomyOn_Ici_of_isCompl`, `hasSummableDichotomyOn_Iic_of_isCompl`,
  `exists_bounded_inhomogeneous_of_contHyersUlam`,
  `contStableSubspace_sup_contUnstableSubspace_eq_top`,
  `isCompl_contStableSubspace_contUnstableSubspace_of_unique`,
  `exists_bounded_inhomogeneous_Ici_of_contHyersUlam`,
  `exists_bounded_inhomogeneous_Iic_of_contHyersUlam`.

## Source correspondence

Section 3 (`\label{LDE}`, `\eqref{sum}`) of Davor Dragičević,
"Hyers-Ulam stability for finite-dimensional nonautonomous dynamics", arXiv:2401.04516v1.

## Formalization Notes

- Lemma `\label{pp}` (`\eqref{split-c}`) writes $\mathbb{R}^d = \mathcal{S} \oplus \mathcal{U}$
  under Hyers–Ulam stability alone, whereas its proof shows $\mathbb{R}^d = \mathcal{S} +
  \mathcal{U}$ (`contStableSubspace_sup_contUnstableSubspace_eq_top`). Direct sum holds under
  `IsContHyersUlamStableUnique` (`isCompl_contStableSubspace_contUnstableSubspace_of_unique`);
  see `ContinuousExamples.lean` for the counterexample `tanhNegGen`.
-/

@[expose] public section
namespace Papers.arxiv_2401_04516
open Dynamics Filter Function MeasureTheory Set
open scoped Topology

/-! ### 1. Linear ODE solutions, propagator continuity, and variation of constants -/
section LinearODESolBasic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsLinearODESol A x` asserts that $x : \mathbb{R} \to E$ is a $C^1$ solution of
$x'(t) = A(t) x(t)$ on $\mathbb{R}$. -/
def IsLinearODESol (A : ℝ → E →L[ℝ] E) (x : ℝ → E) : Prop :=
  ContDiff ℝ 1 x ∧ ∀ t : ℝ, deriv x t = A t (x t)
lemma isLinearODESol_def (A : ℝ → E →L[ℝ] E) (x : ℝ → E) :
    IsLinearODESol A x = (ContDiff ℝ 1 x ∧ ∀ t : ℝ, deriv x t = A t (x t)) := rfl
@[simp, grind =] lemma isLinearODESol_iff {A : ℝ → E →L[ℝ] E} {x : ℝ → E} :
    IsLinearODESol A x ↔ ContDiff ℝ 1 x ∧ ∀ t : ℝ, deriv x t = A t (x t) := Iff.rfl
lemma isLinearODESol_zero (A : ℝ → E →L[ℝ] E) : IsLinearODESol A (0 : ℝ → E) :=
  ⟨contDiff_const, fun _ ↦ by simp⟩
lemma IsLinearODESol.smul {A : ℝ → E →L[ℝ] E} {x : ℝ → E} (hx : IsLinearODESol A x) (c : ℝ) :
    IsLinearODESol A (c • x) := ⟨contDiff_const.smul hx.1, fun t ↦ by
  have hd : HasDerivAt x (A t (x t)) t := hx.2 t ▸ (hx.1.differentiable one_ne_zero t).hasDerivAt
  simpa only [Pi.smul_apply, map_smul] using (hd.const_smul c).deriv⟩
lemma IsLinearODESol.add {A : ℝ → E →L[ℝ] E} {x y : ℝ → E}
    (hx : IsLinearODESol A x) (hy : IsLinearODESol A y) : IsLinearODESol A (x + y) :=
  ⟨hx.1.add hy.1, fun t ↦ by simpa only [Pi.add_apply, map_add, hx.2 t, hy.2 t] using
    (((hx.1.differentiable one_ne_zero t).hasDerivAt).add
      ((hy.1.differentiable one_ne_zero t).hasDerivAt)).deriv⟩
lemma IsLinearODESol.sub {A : ℝ → E →L[ℝ] E} {x y : ℝ → E}
    (hx : IsLinearODESol A x) (hy : IsLinearODESol A y) : IsLinearODESol A (x - y) :=
  ⟨hx.1.sub hy.1, fun t ↦ by simpa only [Pi.sub_apply, map_sub, hx.2 t, hy.2 t] using
    (((hx.1.differentiable one_ne_zero t).hasDerivAt).sub
      ((hy.1.differentiable one_ne_zero t).hasDerivAt)).deriv⟩

/-- When $A$ is continuous, `IsLinearODESol A x` is equivalent to `∀ t, HasDerivAt x (A t (x t)) t`.
-/
theorem isLinearODESol_iff_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {x : ℝ → E} :
    IsLinearODESol A x ↔ ∀ t : ℝ, HasDerivAt x (A t (x t)) t := by
  refine ⟨fun ⟨hc, hd⟩ t ↦ hd t ▸ (hc.differentiable one_ne_zero t).hasDerivAt, fun hx ↦ ?_⟩
  have hdiff : Differentiable ℝ x := fun t ↦ (hx t).differentiableAt
  refine ⟨contDiff_one_iff_deriv.mpr ⟨hdiff, ?_⟩, fun t ↦ (hx t).deriv⟩
  rw [show deriv x = fun t ↦ A t (x t) from funext fun t ↦ (hx t).deriv]
  exact hA.clm_apply hdiff.continuous
end LinearODESolBasic

section PropagatorHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Joint continuity $(t, s) \mapsto T(t, s)$ of `linearODEEvol A` when $A$ is continuous. -/
theorem continuous_uncurry_linearODEEvol {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    Continuous fun p : ℝ × ℝ ↦ linearODEEvol A p.1 p.2 := by
  rw [show (fun p : ℝ × ℝ ↦ linearODEEvol A p.1 p.2) =
      fun p ↦ (TauCeti.dysonSeriesLeft A p.1).comp (TauCeti.dysonSeries (-A) p.2) from
    funext fun p ↦ linearODEEvol_def A p.1 p.2]
  exact (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
    ((TauCeti.continuous_dysonSeriesLeft hA).comp continuous_fst |>.prodMk
      ((TauCeti.continuous_dysonSeries hA.neg).comp continuous_snd))
/-- Continuity of $t \mapsto T(t, s)$ for fixed $s \in \mathbb{R}$ when $A$ is continuous. -/
lemma continuous_linearODEEvol_fst {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (s : ℝ) :
    Continuous fun t : ℝ ↦ linearODEEvol A t s :=
  (continuous_uncurry_linearODEEvol hA).comp (continuous_id.prodMk continuous_const)

/-- Continuity of $s \mapsto T(t, s)$ for fixed $t \in \mathbb{R}$ when $A$ is continuous. -/
lemma continuous_linearODEEvol_snd {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (t : ℝ) :
    Continuous fun s : ℝ ↦ linearODEEvol A t s :=
  (continuous_uncurry_linearODEEvol hA).comp (continuous_const.prodMk continuous_id)

/-- For continuous $A$, $t \mapsto T(t, s) v$ is a $C^1$ solution of $x' = A(t) x$. -/
theorem isLinearODESol_linearODEEvol_apply {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (s : ℝ) (v : E) : IsLinearODESol A (fun t ↦ linearODEEvol A t s v) :=
  (isLinearODESol_iff_hasDerivAt hA).mpr fun t ↦ by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      ((isLinearODEEvol_linearODEEvol hA).hasDerivAt_fst t s).clm_apply (hasDerivAt_const t v)

/-- Any solution of $x' = A(t) x$ satisfies $x(t) = T(t, s) x(s)$ for all $t, s \in \mathbb{R}$. -/
theorem IsLinearODESol.eq_linearODEEvol_apply {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {x : ℝ → E} (hx : IsLinearODESol A x) (t s : ℝ) : x t = linearODEEvol A t s (x s) :=
  congrFun (hA.eq_of_hasDerivAt_clm_apply ((isLinearODESol_iff_hasDerivAt hA).mp hx)
    ((isLinearODESol_iff_hasDerivAt hA).mp (isLinearODESol_linearODEEvol_apply hA s (x s)))
    (t₀ := s) (by simp [(isLinearODEEvol_linearODEEvol hA).diag s])) t
private lemma linearODEEvol_add_integral_eq {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {z : ℝ → E} (hz : Continuous z) (s : ℝ) (x₀ : E) (t : ℝ) :
    linearODEEvol A t s x₀ + ∫ τ in s..t, linearODEEvol A t τ (z τ) =
      TauCeti.dysonSeriesLeft A t ((TauCeti.dysonSeries (-A) s x₀ -
        ∫ τ in (0 : ℝ)..s, TauCeti.dysonSeries (-A) τ (z τ)) +
          ∫ τ in (0 : ℝ)..t, TauCeti.dysonSeries (-A) τ (z τ)) := by
  have hint_fn := (TauCeti.continuous_dysonSeries hA.neg).clm_apply hz
  have h2 : ∫ τ in s..t, linearODEEvol A t τ (z τ) =
      TauCeti.dysonSeriesLeft A t (∫ τ in s..t, TauCeti.dysonSeries (-A) τ (z τ)) := by
    simp_rw [linearODEEvol_apply A t _ _]
    exact (TauCeti.dysonSeriesLeft A t).intervalIntegral_comp_comm
      (hint_fn.intervalIntegrable (μ := volume) s t)
  rw [linearODEEvol_apply, h2, ← intervalIntegral.integral_interval_sub_left
    (hint_fn.intervalIntegrable (μ := volume) 0 t)
    (hint_fn.intervalIntegrable (μ := volume) 0 s), ← map_add]; congr 1; abel

/-- **Variation of constants (existence).** For continuous $A$ and $z$, the curve
$x(t) = T(t, s) x_0 + \int_s^t T(t, \tau) z(\tau)\,\mathrm{d}\tau$ satisfies
`HasDerivAt x (A t (x t) + z t) t` for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearODEEvol_add_integral {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {z : ℝ → E} (hz : Continuous z) (s : ℝ) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun r ↦ linearODEEvol A r s x₀ + ∫ τ in s..r, linearODEEvol A r τ (z τ))
      (A t (linearODEEvol A t s x₀ + ∫ τ in s..t, linearODEEvol A t τ (z τ)) + z t) t := by
  rw [funext (linearODEEvol_add_integral_eq hA hz s x₀)]
  exact (TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hA hz _ t).congr_deriv
    (by rw [linearODEEvol_add_integral_eq hA hz s x₀ t])

/-- **Variation of constants (uniqueness).** Every solution of $x'(t) = A(t) x(t) + z(t)$ on
$\mathbb{R}$ satisfies $x(t) = T(t, s) x(s) + \int_s^t T(t, \tau) z(\tau)\,\mathrm{d}\tau$. -/
theorem eq_linearODEEvol_add_integral {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {z : ℝ → E} (hz : Continuous z) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (A t (x t) + z t) t) (s t : ℝ) :
    x t = linearODEEvol A t s (x s) + ∫ τ in s..t, linearODEEvol A t τ (z τ) := by
  set v : ℝ → E := fun r ↦ linearODEEvol A r s (x s) + ∫ τ in s..r, linearODEEvol A r τ (z τ)
  have hd : ∀ r : ℝ, HasDerivAt (fun q ↦ x q - v q) (A r (x r - v r)) r := fun r ↦
    ((hx r).sub (hasDerivAt_linearODEEvol_add_integral hA hz s (x s) r)).congr_deriv
      (by rw [map_sub]; abel)
  have hvs : v s = x s := by
    dsimp only [v]; rw [intervalIntegral.integral_same, add_zero,
      DFunLike.congr_fun ((isLinearODEEvol_linearODEEvol hA).diag s) (x s),
      ContinuousLinearMap.id_apply]
  exact sub_eq_zero.mp <| congrFun (hA.eq_of_hasDerivAt_clm_apply hd (w := fun _ ↦ (0 : E))
    (fun r ↦ by simpa only [map_zero] using hasDerivAt_const r (0 : E))
    (t₀ := s) (by simp [hvs])) t
end PropagatorHelpers

/-! ### 2. Continuous-time Hyers–Ulam stability -/
section HyersUlam
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsContHyersUlamStableWith A L` holds when $L > 0$ and every $C^1$ approximate solution $y$ of
$x' = A(t) x$ with $\sup_{t \in \mathbb{R}} \|y'(t) - A(t) y(t)\| \le \delta$ ($\delta > 0$) is
$L\delta$-shadowed on $\mathbb{R}$ by an exact $C^1$ solution $x$. -/
def IsContHyersUlamStableWith (A : ℝ → E →L[ℝ] E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ (δ : ℝ), 0 < δ → ∀ y : ℝ → E, ContDiff ℝ 1 y →
    (∀ t : ℝ, ‖deriv y t - A t (y t)‖ ≤ δ) →
      ∃ x : ℝ → E, IsLinearODESol A x ∧ ∀ t : ℝ, ‖x t - y t‖ ≤ L * δ
lemma isContHyersUlamStableWith_def (A : ℝ → E →L[ℝ] E) (L : ℝ) :
    IsContHyersUlamStableWith A L = (0 < L ∧ ∀ (δ : ℝ), 0 < δ → ∀ y : ℝ → E, ContDiff ℝ 1 y →
      (∀ t : ℝ, ‖deriv y t - A t (y t)‖ ≤ δ) →
        ∃ x : ℝ → E, IsLinearODESol A x ∧ ∀ t : ℝ, ‖x t - y t‖ ≤ L * δ) := rfl
@[simp, grind =] lemma isContHyersUlamStableWith_iff {A : ℝ → E →L[ℝ] E} {L : ℝ} :
    IsContHyersUlamStableWith A L ↔ 0 < L ∧ ∀ (δ : ℝ), 0 < δ → ∀ y : ℝ → E, ContDiff ℝ 1 y →
      (∀ t : ℝ, ‖deriv y t - A t (y t)‖ ≤ δ) →
        ∃ x : ℝ → E, IsLinearODESol A x ∧ ∀ t : ℝ, ‖x t - y t‖ ≤ L * δ := Iff.rfl

/-- `IsContHyersUlamStable A` asserts that $x' = A(t) x$ is Hyers–Ulam stable on $\mathbb{R}$. -/
def IsContHyersUlamStable (A : ℝ → E →L[ℝ] E) : Prop := ∃ L : ℝ, IsContHyersUlamStableWith A L
lemma isContHyersUlamStable_def (A : ℝ → E →L[ℝ] E) :
    IsContHyersUlamStable A = ∃ L : ℝ, IsContHyersUlamStableWith A L := rfl
@[simp, grind =] lemma isContHyersUlamStable_iff {A : ℝ → E →L[ℝ] E} :
    IsContHyersUlamStable A ↔ ∃ L : ℝ, IsContHyersUlamStableWith A L := Iff.rfl

/-- `IsContHyersUlamStableUniqueWith A L` strengthens `IsContHyersUlamStableWith A L` by
requiring the $L\delta$-shadowing solution $x$ to be unique. -/
def IsContHyersUlamStableUniqueWith (A : ℝ → E →L[ℝ] E) (L : ℝ) : Prop :=
  0 < L ∧ ∀ (δ : ℝ), 0 < δ → ∀ y : ℝ → E, ContDiff ℝ 1 y →
    (∀ t : ℝ, ‖deriv y t - A t (y t)‖ ≤ δ) →
      ∃! x : ℝ → E, IsLinearODESol A x ∧ ∀ t : ℝ, ‖x t - y t‖ ≤ L * δ
lemma isContHyersUlamStableUniqueWith_def (A : ℝ → E →L[ℝ] E) (L : ℝ) :
    IsContHyersUlamStableUniqueWith A L = (0 < L ∧ ∀ (δ : ℝ), 0 < δ → ∀ y : ℝ → E, ContDiff ℝ 1 y →
      (∀ t : ℝ, ‖deriv y t - A t (y t)‖ ≤ δ) →
        ∃! x : ℝ → E, IsLinearODESol A x ∧ ∀ t : ℝ, ‖x t - y t‖ ≤ L * δ) := rfl
@[simp, grind =] lemma isContHyersUlamStableUniqueWith_iff {A : ℝ → E →L[ℝ] E} {L : ℝ} :
    IsContHyersUlamStableUniqueWith A L ↔ 0 < L ∧ ∀ (δ : ℝ), 0 < δ → ∀ y : ℝ → E, ContDiff ℝ 1 y →
      (∀ t : ℝ, ‖deriv y t - A t (y t)‖ ≤ δ) →
        ∃! x : ℝ → E, IsLinearODESol A x ∧ ∀ t : ℝ, ‖x t - y t‖ ≤ L * δ := Iff.rfl

/-- `IsContHyersUlamStableUnique A` asserts Hyers–Ulam stability with uniqueness on $\mathbb{R}$. -/
def IsContHyersUlamStableUnique (A : ℝ → E →L[ℝ] E) : Prop :=
  ∃ L : ℝ, IsContHyersUlamStableUniqueWith A L
lemma isContHyersUlamStableUnique_def (A : ℝ → E →L[ℝ] E) :
    IsContHyersUlamStableUnique A = ∃ L : ℝ, IsContHyersUlamStableUniqueWith A L := rfl
@[simp, grind =] lemma isContHyersUlamStableUnique_iff {A : ℝ → E →L[ℝ] E} :
    IsContHyersUlamStableUnique A ↔ ∃ L : ℝ, IsContHyersUlamStableUniqueWith A L := Iff.rfl

/-- Hyers–Ulam stability with uniqueness implies Hyers–Ulam stability (with the same constant). -/
theorem IsContHyersUlamStableUniqueWith.isContHyersUlamStableWith {A : ℝ → E →L[ℝ] E} {L : ℝ}
    (h : IsContHyersUlamStableUniqueWith A L) : IsContHyersUlamStableWith A L :=
  ⟨h.1, fun δ hδ y hy hres ↦ (h.2 δ hδ y hy hres).exists⟩

/-- Hyers–Ulam stability with uniqueness implies Hyers–Ulam stability. -/
theorem IsContHyersUlamStableUnique.isContHyersUlamStable {A : ℝ → E →L[ℝ] E}
    (h : IsContHyersUlamStableUnique A) : IsContHyersUlamStable A :=
  let ⟨L, hL⟩ := h; ⟨L, hL.isContHyersUlamStableWith⟩

/-- If $x' = A(t) x$ is Hyers–Ulam stable with uniqueness on $\mathbb{R}$, then the zero function
is the only bounded solution of $x' = A(t) x$ on $\mathbb{R}$. -/
theorem eq_zero_of_bounded_isLinearODESol_of_contHyersUlamStableUnique {A : ℝ → E →L[ℝ] E}
    (hU : IsContHyersUlamStableUnique A) {x : ℝ → E} (hx : IsLinearODESol A x)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, ‖x t‖ ≤ M) : x = 0 := by
  obtain ⟨L, hLpos, hL⟩ := hU; obtain ⟨M, hM⟩ := hbdd
  have hM'_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set c : ℝ := L / max M 1
  have hc_pos : 0 < c := div_pos hLpos hM'_pos
  have hy_sol : IsLinearODESol A (c • x) := hx.smul c
  have hy_res : ∀ t : ℝ, ‖deriv (c • x) t - A t ((c • x) t)‖ ≤ 1 := fun t ↦ by
    rw [hy_sol.2 t, sub_self, norm_zero]; exact zero_le_one
  have hy_sh : IsLinearODESol A (c • x) ∧ ∀ t : ℝ, ‖(c • x) t - (c • x) t‖ ≤ L * 1 :=
    ⟨hy_sol, fun _ ↦ by rw [sub_self, norm_zero]; linarith⟩
  have h0_sh : IsLinearODESol A 0 ∧ ∀ t : ℝ, ‖(0 : ℝ → E) t - (c • x) t‖ ≤ L * 1 :=
    ⟨isLinearODESol_zero A, fun t ↦ by
      rw [Pi.zero_apply, zero_sub, norm_neg, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg hc_pos.le, mul_one]
      exact (mul_le_mul_of_nonneg_left ((hM t).trans (le_max_left M 1)) hc_pos.le).trans_eq
        (div_mul_cancel₀ L hM'_pos.ne')⟩
  have hy0 := (hL 1 zero_lt_one (c • x) hy_sol.1 hy_res).unique hy_sh h0_sh
  funext t; exact (smul_eq_zero.mp (congrFun hy0 t)).resolve_left hc_pos.ne'
end HyersUlam

/-! ### 3. Summable and exponential dichotomies and trichotomies -/
section DichotomiesAndTrichotomies
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `HasSummableDichotomyOnWith J A P K` states that $x' = A(t) x$ admits a summable dichotomy
on $J \subseteq \mathbb{R}$ with projection family $P : \mathbb{R} \to E \to_L E$ and constant
$K > 0$. -/
def HasSummableDichotomyOnWith (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) (K : ℝ) : Prop :=
  0 < K ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧
    (∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
    (∀ t ∈ J, IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (P s)‖) (J ∩ Iic t) volume ∧
      IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖)
        (J ∩ Ici t) volume ∧
      (∫ s in J ∩ Iic t, ‖(linearODEEvol A t s).comp (P s)‖) +
        (∫ s in J ∩ Ici t,
          ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) ≤ K)
lemma hasSummableDichotomyOnWith_def (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) (K : ℝ) :
    HasSummableDichotomyOnWith J A P K = (0 < K ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧
      (∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
      (∀ t ∈ J, IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (P s)‖) (J ∩ Iic t) volume ∧
        IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖)
          (J ∩ Ici t) volume ∧
        (∫ s in J ∩ Iic t, ‖(linearODEEvol A t s).comp (P s)‖) +
          (∫ s in J ∩ Ici t,
            ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) ≤ K)) := rfl
@[simp, grind =] lemma hasSummableDichotomyOnWith_iff {J : Set ℝ} {A P : ℝ → E →L[ℝ] E} {K : ℝ} :
    HasSummableDichotomyOnWith J A P K ↔ 0 < K ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧
      (∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
      (∀ t ∈ J, IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (P s)‖) (J ∩ Iic t) volume ∧
        IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖)
          (J ∩ Ici t) volume ∧
        (∫ s in J ∩ Iic t, ‖(linearODEEvol A t s).comp (P s)‖) +
          (∫ s in J ∩ Ici t,
            ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) ≤ K) := Iff.rfl

/-- `HasSummableDichotomyOn J A P` asserts a summable dichotomy on $J$ with projections $P$. -/
def HasSummableDichotomyOn (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) : Prop :=
  ∃ K : ℝ, HasSummableDichotomyOnWith J A P K
lemma hasSummableDichotomyOn_def (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) :
    HasSummableDichotomyOn J A P = ∃ K : ℝ, HasSummableDichotomyOnWith J A P K := rfl
@[simp, grind =] lemma hasSummableDichotomyOn_iff {J : Set ℝ} {A P : ℝ → E →L[ℝ] E} :
    HasSummableDichotomyOn J A P ↔ ∃ K : ℝ, HasSummableDichotomyOnWith J A P K := Iff.rfl

/-- `AdmitsSummableDichotomyOn J A` asserts that $x' = A(t) x$ admits a summable dichotomy on $J$.
-/
def AdmitsSummableDichotomyOn (J : Set ℝ) (A : ℝ → E →L[ℝ] E) : Prop :=
  ∃ P : ℝ → E →L[ℝ] E, HasSummableDichotomyOn J A P
lemma admitsSummableDichotomyOn_def (J : Set ℝ) (A : ℝ → E →L[ℝ] E) :
    AdmitsSummableDichotomyOn J A = ∃ P : ℝ → E →L[ℝ] E, HasSummableDichotomyOn J A P := rfl
@[simp, grind =] lemma admitsSummableDichotomyOn_iff {J : Set ℝ} {A : ℝ → E →L[ℝ] E} :
    AdmitsSummableDichotomyOn J A ↔ ∃ P : ℝ → E →L[ℝ] E, HasSummableDichotomyOn J A P := Iff.rfl

/-- `HasContExpDichotomyOnWith J A P D lam` states that $x' = A(t) x$ admits an exponential
dichotomy on $J$ with projection family $P$ and constants $D, \lambda > 0$. -/
def HasContExpDichotomyOnWith (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) (D lam : ℝ) : Prop :=
  0 < D ∧ 0 < lam ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧
    (∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
    (∀ t ∈ J, ∀ s ∈ J, s ≤ t →
      ‖(linearODEEvol A t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
    (∀ t ∈ J, ∀ s ∈ J, t ≤ s →
      ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
        D * Real.exp (-lam * (s - t)))
lemma hasContExpDichotomyOnWith_def (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) (D lam : ℝ) :
    HasContExpDichotomyOnWith J A P D lam = (0 < D ∧ 0 < lam ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧
      (∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
      (∀ t ∈ J, ∀ s ∈ J, s ≤ t →
        ‖(linearODEEvol A t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
      (∀ t ∈ J, ∀ s ∈ J, t ≤ s →
        ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
          D * Real.exp (-lam * (s - t)))) := rfl
@[simp, grind =] lemma hasContExpDichotomyOnWith_iff {J : Set ℝ} {A P : ℝ → E →L[ℝ] E} {D lam : ℝ} :
    HasContExpDichotomyOnWith J A P D lam ↔ 0 < D ∧ 0 < lam ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧
      (∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
      (∀ t ∈ J, ∀ s ∈ J, s ≤ t →
        ‖(linearODEEvol A t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
      (∀ t ∈ J, ∀ s ∈ J, t ≤ s →
        ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤
          D * Real.exp (-lam * (s - t))) := Iff.rfl

/-- `HasContExpDichotomyOn J A P` asserts an exponential dichotomy on $J$ with projections $P$. -/
def HasContExpDichotomyOn (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) : Prop :=
  ∃ D lam : ℝ, HasContExpDichotomyOnWith J A P D lam
lemma hasContExpDichotomyOn_def (J : Set ℝ) (A P : ℝ → E →L[ℝ] E) :
    HasContExpDichotomyOn J A P = ∃ D lam : ℝ, HasContExpDichotomyOnWith J A P D lam := rfl
@[simp, grind =] lemma hasContExpDichotomyOn_iff {J : Set ℝ} {A P : ℝ → E →L[ℝ] E} :
    HasContExpDichotomyOn J A P ↔ ∃ D lam : ℝ, HasContExpDichotomyOnWith J A P D lam := Iff.rfl

/-- `AdmitsContExpDichotomyOn J A` asserts that $x' = A(t) x$ admits an exponential dichotomy on
$J$. -/
def AdmitsContExpDichotomyOn (J : Set ℝ) (A : ℝ → E →L[ℝ] E) : Prop :=
  ∃ P : ℝ → E →L[ℝ] E, HasContExpDichotomyOn J A P
lemma admitsContExpDichotomyOn_def (J : Set ℝ) (A : ℝ → E →L[ℝ] E) :
    AdmitsContExpDichotomyOn J A = ∃ P : ℝ → E →L[ℝ] E, HasContExpDichotomyOn J A P := rfl
@[simp, grind =] lemma admitsContExpDichotomyOn_iff {J : Set ℝ} {A : ℝ → E →L[ℝ] E} :
    AdmitsContExpDichotomyOn J A ↔ ∃ P : ℝ → E →L[ℝ] E, HasContExpDichotomyOn J A P := Iff.rfl

/-- `HasSummableTrichotomy A P_pos P_neg` states that $x' = A(t) x$ admits summable dichotomies
on $[0, \infty)$ with $P^+$ and on $(-\infty, 0]$ with $P^-$ satisfying
$P^-(0) = P^-(0) P^+(0) = P^+(0) P^-(0)$. -/
def HasSummableTrichotomy (A P_pos P_neg : ℝ → E →L[ℝ] E) : Prop :=
  HasSummableDichotomyOn (Ici 0) A P_pos ∧ HasSummableDichotomyOn (Iic 0) A P_neg ∧
    P_neg 0 = (P_neg 0).comp (P_pos 0) ∧ (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0)
lemma hasSummableTrichotomy_def (A P_pos P_neg : ℝ → E →L[ℝ] E) :
    HasSummableTrichotomy A P_pos P_neg = (HasSummableDichotomyOn (Ici 0) A P_pos ∧
      HasSummableDichotomyOn (Iic 0) A P_neg ∧ P_neg 0 = (P_neg 0).comp (P_pos 0) ∧
      (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0)) := rfl
@[simp, grind =] lemma hasSummableTrichotomy_iff {A P_pos P_neg : ℝ → E →L[ℝ] E} :
    HasSummableTrichotomy A P_pos P_neg ↔ HasSummableDichotomyOn (Ici 0) A P_pos ∧
      HasSummableDichotomyOn (Iic 0) A P_neg ∧ P_neg 0 = (P_neg 0).comp (P_pos 0) ∧
      (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0) := Iff.rfl

/-- `AdmitsSummableTrichotomy A` asserts that $x' = A(t) x$ admits a summable trichotomy. -/
def AdmitsSummableTrichotomy (A : ℝ → E →L[ℝ] E) : Prop :=
  ∃ P_pos P_neg : ℝ → E →L[ℝ] E, HasSummableTrichotomy A P_pos P_neg
lemma admitsSummableTrichotomy_def (A : ℝ → E →L[ℝ] E) : AdmitsSummableTrichotomy A =
    ∃ P_pos P_neg : ℝ → E →L[ℝ] E, HasSummableTrichotomy A P_pos P_neg := rfl
@[simp, grind =] lemma admitsSummableTrichotomy_iff {A : ℝ → E →L[ℝ] E} :
    AdmitsSummableTrichotomy A ↔
      ∃ P_pos P_neg : ℝ → E →L[ℝ] E, HasSummableTrichotomy A P_pos P_neg := Iff.rfl

/-- `HasContExpTrichotomy A P_pos P_neg` states that $x' = A(t) x$ admits exponential dichotomies
on $[0, \infty)$ with $P^+$ and on $(-\infty, 0]$ with $P^-$ satisfying
$P^-(0) = P^-(0) P^+(0) = P^+(0) P^-(0)$. -/
def HasContExpTrichotomy (A P_pos P_neg : ℝ → E →L[ℝ] E) : Prop :=
  HasContExpDichotomyOn (Ici 0) A P_pos ∧ HasContExpDichotomyOn (Iic 0) A P_neg ∧
    P_neg 0 = (P_neg 0).comp (P_pos 0) ∧ (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0)
lemma hasContExpTrichotomy_def (A P_pos P_neg : ℝ → E →L[ℝ] E) :
    HasContExpTrichotomy A P_pos P_neg = (HasContExpDichotomyOn (Ici 0) A P_pos ∧
      HasContExpDichotomyOn (Iic 0) A P_neg ∧ P_neg 0 = (P_neg 0).comp (P_pos 0) ∧
      (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0)) := rfl
@[simp, grind =] lemma hasContExpTrichotomy_iff {A P_pos P_neg : ℝ → E →L[ℝ] E} :
    HasContExpTrichotomy A P_pos P_neg ↔ HasContExpDichotomyOn (Ici 0) A P_pos ∧
      HasContExpDichotomyOn (Iic 0) A P_neg ∧ P_neg 0 = (P_neg 0).comp (P_pos 0) ∧
      (P_neg 0).comp (P_pos 0) = (P_pos 0).comp (P_neg 0) := Iff.rfl

/-- `AdmitsContExpTrichotomy A` asserts that $x' = A(t) x$ admits an exponential trichotomy. -/
def AdmitsContExpTrichotomy (A : ℝ → E →L[ℝ] E) : Prop :=
  ∃ P_pos P_neg : ℝ → E →L[ℝ] E, HasContExpTrichotomy A P_pos P_neg
lemma admitsContExpTrichotomy_def (A : ℝ → E →L[ℝ] E) : AdmitsContExpTrichotomy A =
    ∃ P_pos P_neg : ℝ → E →L[ℝ] E, HasContExpTrichotomy A P_pos P_neg := rfl
@[simp, grind =] lemma admitsContExpTrichotomy_iff {A : ℝ → E →L[ℝ] E} :
    AdmitsContExpTrichotomy A ↔
      ∃ P_pos P_neg : ℝ → E →L[ℝ] E, HasContExpTrichotomy A P_pos P_neg := Iff.rfl
lemma id_sub_proj_intertwining {J : Set ℝ} {A P : ℝ → E →L[ℝ] E}
    (hcomm : ∀ t ∈ J, ∀ s ∈ J,
      (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s))
    {t s : ℝ} (ht : t ∈ J) (hs : s ∈ J) :
    (linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s) =
      (ContinuousLinearMap.id ℝ E - P t).comp (linearODEEvol A t s) := by
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hcomm t ht s hs]
end DichotomiesAndTrichotomies

section DichotomyProperties
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Intertwining $(T(t, s) \circ P(s) = P(t) \circ T(t, s))$ on $J$ forces
$P(s) = T(s, t_0) \circ P(t_0) \circ T(t_0, s)$ for all $s, t_0 \in J$. -/
theorem proj_eq_conj_of_intertwining {J : Set ℝ} {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hcomm : ∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s))
    {t₀ s : ℝ} (ht₀ : t₀ ∈ J) (hs : s ∈ J) :
    P s = (linearODEEvol A s t₀).comp ((P t₀).comp (linearODEEvol A t₀ s)) := by
  rw [← ContinuousLinearMap.comp_assoc, hcomm s hs t₀ ht₀, ContinuousLinearMap.comp_assoc,
    (isLinearODEEvol_linearODEEvol hA).comp_symm hA s t₀, ContinuousLinearMap.comp_id]

/-- Automatic continuity of any intertwining projection family $P$ on $J$ when $A$ is continuous. -/
theorem continuousOn_proj_of_intertwining {J : Set ℝ} {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hcomm : ∀ t ∈ J, ∀ s ∈ J,
      (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) :
    ContinuousOn P J := by
  by_cases hJ : J.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hJ
    refine (((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp
      ((continuous_linearODEEvol_fst hA t₀).prodMk
        (((ContinuousLinearMap.compL ℝ E E E) (P t₀)).continuous.comp
          (continuous_linearODEEvol_snd hA t₀)))).continuousOn).congr
      fun s hs ↦ proj_eq_conj_of_intertwining hA hcomm ht₀ hs
  · rw [Set.not_nonempty_iff_eq_empty.mp hJ]; exact continuousOn_empty P
/-- A.e. strong measurability of the forward and backward summable-dichotomy integrands on $J$. -/
lemma aeStronglyMeasurable_norm_evol_proj_of_intertwining {J : Set ℝ} (hJ : MeasurableSet J)
    {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hcomm : ∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s))
    (t : ℝ) : AEStronglyMeasurable (fun s ↦ ‖(linearODEEvol A t s).comp (P s)‖)
      (volume.restrict (J ∩ Iic t)) ∧
      AEStronglyMeasurable
        (fun s ↦ ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖)
        (volume.restrict (J ∩ Ici t)) := by
  have hPcont := continuousOn_proj_of_intertwining hA hcomm
  exact ⟨((((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_continuousOn
      ((continuous_linearODEEvol_snd hA t).continuousOn.prodMk hPcont)).norm).mono
      inter_subset_left).aestronglyMeasurable (hJ.inter measurableSet_Iic),
    ((((ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_continuousOn
      ((continuous_linearODEEvol_snd hA t).continuousOn.prodMk
        (continuousOn_const.sub hPcont))).norm).mono
      inter_subset_left).aestronglyMeasurable (hJ.inter measurableSet_Ici)⟩

/-- Equivalence between `HasSummableDichotomyOnWith` and the `ENNReal` Lebesgue integral
(`lintegral`) bound when $A$ is continuous and $J$ is measurable. -/
theorem hasSummableDichotomyOnWith_iff_lintegral {J : Set ℝ} (hJ : MeasurableSet J)
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {P : ℝ → E →L[ℝ] E} {K : ℝ} :
    HasSummableDichotomyOnWith J A P K ↔ 0 < K ∧ (∀ t ∈ J, IsIdempotentElem (P t)) ∧
      (∀ t ∈ J, ∀ s ∈ J, (linearODEEvol A t s).comp (P s) = (P t).comp (linearODEEvol A t s)) ∧
      (∀ t ∈ J, (∫⁻ s in J ∩ Iic t, ENNReal.ofReal ‖(linearODEEvol A t s).comp (P s)‖) +
        (∫⁻ s in J ∩ Ici t,
          ENNReal.ofReal ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖) ≤
        ENNReal.ofReal K) := by
  refine ⟨fun ⟨hK, hidem, hcomm, hint⟩ ↦ ⟨hK, hidem, hcomm, fun t ht ↦ ?_⟩,
    fun ⟨hK, hidem, hcomm, hlint⟩ ↦ ⟨hK, hidem, hcomm, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hi1, hi2, hle⟩ := hint t ht
    rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_add (setIntegral_nonneg (hJ.inter measurableSet_Iic) fun _ _ ↦ norm_nonneg _)
        (setIntegral_nonneg (hJ.inter measurableSet_Ici) fun _ _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hle
  · obtain ⟨hm1, hm2⟩ := aeStronglyMeasurable_norm_evol_proj_of_intertwining hJ hA hcomm t
    have hlt := hlint t ht
    have hi1 : IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (P s)‖) (J ∩ Iic t) volume :=
      ⟨hm1, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _)).mpr
        ((le_add_right le_rfl |>.trans hlt).trans_lt ENNReal.ofReal_lt_top)⟩
    have hi2 : IntegrableOn
        (fun s ↦ ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖)
        (J ∩ Ici t) volume :=
      ⟨hm2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ norm_nonneg _)).mpr
        ((le_add_left le_rfl |>.trans hlt).trans_lt ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← ENNReal.ofReal_add (setIntegral_nonneg (hJ.inter measurableSet_Iic) fun _ _ ↦ norm_nonneg _)
        (setIntegral_nonneg (hJ.inter measurableSet_Ici) fun _ _ ↦ norm_nonneg _)] at hlt
    exact ⟨hi1, hi2, (ENNReal.ofReal_le_ofReal_iff hK.le).mp hlt⟩

/-- Integrability and closed-form value $\int_{-\infty}^t D e^{-\lambda (t - s)}\,\mathrm{d}s =
D / \lambda$ for $\lambda > 0$. -/
lemma integral_exp_sub_Iic {D lam t : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s ↦ D * Real.exp (-lam * (t - s))) (Iic t) ∧
      ∫ s in Iic t, D * Real.exp (-lam * (t - s)) = D / lam := by
  rw [show (fun s : ℝ ↦ D * Real.exp (-lam * (t - s))) =
      fun s ↦ (D * Real.exp (-lam * t)) * Real.exp (lam * s) from
    funext fun s ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
  refine ⟨(integrableOn_exp_mul_Iic hlam t).const_mul _, ?_⟩
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Iic hlam t]
  have hexp : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  exact (by ring : D * Real.exp (-lam * t) * (Real.exp (lam * t) / lam) =
    D * (Real.exp (-lam * t) * Real.exp (lam * t)) / lam).trans (by rw [hexp, mul_one])

/-- Integrability and closed-form value $\int_t^\infty D e^{-\lambda (s - t)}\,\mathrm{d}s =
D / \lambda$ for $\lambda > 0$. -/
lemma integral_exp_sub_Ici {D lam t : ℝ} (hlam : 0 < lam) :
    IntegrableOn (fun s ↦ D * Real.exp (-lam * (s - t))) (Ici t) ∧
      ∫ s in Ici t, D * Real.exp (-lam * (s - t)) = D / lam := by
  rw [show (fun s : ℝ ↦ D * Real.exp (-lam * (s - t))) =
      fun s ↦ (D * Real.exp (lam * t)) * Real.exp (-lam * s) from
    funext fun s ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring]
  have hint_oi : IntegrableOn (fun s ↦ D * Real.exp (lam * t) * Real.exp (-lam * s)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) t).const_mul _
  refine ⟨hint_oi.congr_set_ae Ioi_ae_eq_Ici.symm, ?_⟩
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) t]
  have hexp : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  exact (by ring : D * Real.exp (lam * t) * (-Real.exp (-lam * t) / -lam) =
    D * (Real.exp (lam * t) * Real.exp (-lam * t)) / lam).trans (by rw [hexp, mul_one])

/-- Pointwise domination $0 \le f \le g$ on $S \subseteq T$ transfers integrability and integral
bounds from $g$ on $T$ to $f$ on $S$. -/
lemma integrableOn_and_le_of_dom {S T : Set ℝ} (hS : MeasurableSet S)
    {f g : ℝ → ℝ} (hm : AEStronglyMeasurable f (volume.restrict S))
    (hg : IntegrableOn g T) (hg_nn : 0 ≤ᵐ[volume.restrict T] g)
    (hsub : S ⊆ T) (hfg : ∀ s ∈ S, 0 ≤ f s ∧ f s ≤ g s) :
    IntegrableOn f S ∧ ∫ s in S, f s ≤ ∫ s in T, g s := by
  have hf : IntegrableOn f S := (hg.mono_set hsub).mono' hm <|
    (ae_restrict_mem hS).mono fun s hs ↦ by
      rw [Real.norm_of_nonneg (hfg s hs).1]; exact (hfg s hs).2
  have hsub_ae : S ≤ᵐ[volume] T := Eventually.of_forall fun _ hs ↦ hsub hs
  exact ⟨hf, (setIntegral_mono_on hf (hg.mono_set hsub) hS fun s hs ↦ (hfg s hs).2).trans
    (setIntegral_mono_set hg hg_nn hsub_ae)⟩

/-- Every exponential dichotomy on a measurable set $J \subseteq \mathbb{R}$ for continuous $A$
is a summable dichotomy on $J$ with constant $K = 2D / \lambda$. -/
theorem HasContExpDichotomyOnWith.hasSummableDichotomyOnWith {J : Set ℝ} (hJ : MeasurableSet J)
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {P : ℝ → E →L[ℝ] E} {D lam : ℝ}
    (hexp : HasContExpDichotomyOnWith J A P D lam) :
    HasSummableDichotomyOnWith J A P (2 * D / lam) := by
  rcases hexp with ⟨hD, hlam, hidem, hcomm, hfwd, hbwd⟩
  refine ⟨by positivity, hidem, hcomm, fun t ht ↦ ?_⟩
  obtain ⟨hm1, hm2⟩ := aeStronglyMeasurable_norm_evol_proj_of_intertwining hJ hA hcomm t
  obtain ⟨hi_iic, hv_iic⟩ := integral_exp_sub_Iic (D := D) (lam := lam) (t := t) hlam
  obtain ⟨hi_ici, hv_ici⟩ := integral_exp_sub_Ici (D := D) (lam := lam) (t := t) hlam
  obtain ⟨hi1, hle1⟩ := integrableOn_and_le_of_dom (hJ.inter measurableSet_Iic) hm1 hi_iic
    (Eventually.of_forall fun _ ↦ by positivity) inter_subset_right
    fun s hs ↦ ⟨norm_nonneg _, hfwd t ht s hs.1 hs.2⟩
  obtain ⟨hi2, hle2⟩ := integrableOn_and_le_of_dom (hJ.inter measurableSet_Ici) hm2 hi_ici
    (Eventually.of_forall fun _ ↦ by positivity) inter_subset_right
    fun s hs ↦ ⟨norm_nonneg _, hbwd t ht s hs.1 hs.2⟩
  exact ⟨hi1, hi2, (add_le_add (hle1.trans_eq hv_iic) (hle2.trans_eq hv_ici)).trans_eq (by ring)⟩

/-- Every exponential dichotomy on a measurable set $J \subseteq \mathbb{R}$ for continuous $A$
is a summable dichotomy on $J$. -/
theorem HasContExpDichotomyOn.hasSummableDichotomyOn {J : Set ℝ} (hJ : MeasurableSet J)
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {P : ℝ → E →L[ℝ] E}
    (hexp : HasContExpDichotomyOn J A P) : HasSummableDichotomyOn J A P :=
  let ⟨_, _, h⟩ := hexp; ⟨_, h.hasSummableDichotomyOnWith hJ hA⟩

/-- Admitting an exponential dichotomy on a measurable set $J$ implies admitting a summable
dichotomy on $J$ when $A$ is continuous. -/
theorem AdmitsContExpDichotomyOn.admitsSummableDichotomyOn {J : Set ℝ} (hJ : MeasurableSet J)
    {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (hexp : AdmitsContExpDichotomyOn J A) :
    AdmitsSummableDichotomyOn J A := let ⟨P, hP⟩ := hexp; ⟨P, hP.hasSummableDichotomyOn hJ hA⟩

/-- Every exponential trichotomy for continuous $A$ is a summable trichotomy. -/
theorem HasContExpTrichotomy.hasSummableTrichotomy {A P_pos P_neg : ℝ → E →L[ℝ] E}
    (hA : Continuous A) (hexp : HasContExpTrichotomy A P_pos P_neg) :
    HasSummableTrichotomy A P_pos P_neg :=
  ⟨hexp.1.hasSummableDichotomyOn measurableSet_Ici hA,
    hexp.2.1.hasSummableDichotomyOn measurableSet_Iic hA, hexp.2.2⟩

/-- Admitting an exponential trichotomy implies admitting a summable trichotomy when $A$ is
continuous. -/
theorem AdmitsContExpTrichotomy.admitsSummableTrichotomy {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hexp : AdmitsContExpTrichotomy A) : AdmitsSummableTrichotomy A :=
  let ⟨P_pos, P_neg, h⟩ := hexp; ⟨P_pos, P_neg, h.hasSummableTrichotomy hA⟩
end DichotomyProperties

/-! ### 4. Coppel's integral inequality and stable/unstable subspaces -/
section StableUnstableSubspaces
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Forward-bounded subspace $\mathcal{S} = \{v \in E : \sup_{t \ge 0} \|T(t, 0)v\| < \infty\}$. -/
noncomputable def contStableSubspace (A : ℝ → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ t ≥ (0 : ℝ), ‖linearODEEvol A t 0 v‖ ≤ C}
  add_mem' := fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ ⟨C₁ + C₂, fun t ht ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hC₁ t ht) (hC₂ t ht))⟩
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * max C 0, fun t ht ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC t ht).trans (le_max_left C 0)) (abs_nonneg c)⟩
@[simp, grind =] lemma mem_contStableSubspace_iff {A : ℝ → E →L[ℝ] E} {v : E} :
    v ∈ contStableSubspace A ↔ ∃ C : ℝ, ∀ t ≥ (0 : ℝ), ‖linearODEEvol A t 0 v‖ ≤ C := Iff.rfl

/-- Backward-bounded subspace $\mathcal{U} = \{v \in E : \sup_{t \le 0} \|T(t, 0)v\| < \infty\}$. -/
noncomputable def contUnstableSubspace (A : ℝ → E →L[ℝ] E) : Submodule ℝ E where
  carrier := {v : E | ∃ C : ℝ, ∀ t ≤ (0 : ℝ), ‖linearODEEvol A t 0 v‖ ≤ C}
  add_mem' := fun ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ ↦ ⟨C₁ + C₂, fun t ht ↦ by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (hC₁ t ht) (hC₂ t ht))⟩
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  smul_mem' := fun c _ ⟨C, hC⟩ ↦ ⟨|c| * max C 0, fun t ht ↦ by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC t ht).trans (le_max_left C 0)) (abs_nonneg c)⟩
@[simp, grind =] lemma mem_contUnstableSubspace_iff {A : ℝ → E →L[ℝ] E} {v : E} :
    v ∈ contUnstableSubspace A ↔ ∃ C : ℝ, ∀ t ≤ (0 : ℝ), ‖linearODEEvol A t 0 v‖ ≤ C := Iff.rfl
end StableUnstableSubspaces

section CoppelBoundsAndComplements
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- An idempotent continuous linear map satisfies `P.comp P = P`. -/
lemma comp_self_of_idem {P : E →L[ℝ] E} (h : IsIdempotentElem P) : P.comp P = P := by
  simpa only [← ContinuousLinearMap.mul_def] using h.eq
private lemma evol_comp_proj_pos_of_ne_zero {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P₀ : E →L[ℝ] E} (hP₀ : P₀ ≠ 0) (s : ℝ) : 0 < ‖(linearODEEvol A s 0).comp P₀‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ hP₀ ?_)
  have hzero : (linearODEEvol A s 0).comp P₀ = 0 := norm_eq_zero.mp h0.symm
  rw [← ContinuousLinearMap.id_comp P₀, ← (isLinearODEEvol_linearODEEvol hA).comp_symm hA 0 s,
    ContinuousLinearMap.comp_assoc, hzero, ContinuousLinearMap.comp_zero]
private lemma coppel_lemma1_aux {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {R : ℝ → E →L[ℝ] E} (hR_idem : IsIdempotentElem (R 0)) {a b K : ℝ}
    (hab : a ≤ b) (hba : b - a = 1) {S : Set ℝ}
    (hS : ∀ t ∈ S, t ∈ Icc a b ∨ ∃ u v : ℝ, u ≤ a ∧ b ≤ v ∧ u ≤ v ∧
      (∀ s ∈ Icc u v, (linearODEEvol A s 0).comp (R 0) = (R s).comp (linearODEEvol A s 0)) ∧
      IntegrableOn (fun s ↦ ‖(linearODEEvol A t s).comp (R s)‖) (Icc u v) ∧
      ∫ s in Icc u v, ‖(linearODEEvol A t s).comp (R s)‖ ≤ K) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ t ∈ S, ‖(linearODEEvol A t 0).comp (R 0)‖ ≤ N := by
  by_cases hR0 : R 0 = 0
  · exact ⟨1, le_rfl, fun _ _ ↦ by simp [hR0]⟩
  have hT := isLinearODEEvol_linearODEEvol hA
  let ψ : ℝ → ℝ := fun s ↦ ‖(linearODEEvol A s 0).comp (R 0)‖
  have hψ_cont : Continuous ψ := (((ContinuousLinearMap.compL ℝ E E E).flip (R 0)).continuous.comp
    (continuous_linearODEEvol_fst hA 0)).norm
  have hψ_pos : ∀ s : ℝ, 0 < ψ s := evol_comp_proj_pos_of_ne_zero hA hR0
  set M₁ : ℝ := max 1 (sSup (ψ '' Icc a b))
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁_ge1
  have hψ_le_M₁ : ∀ s ∈ Icc a b, ψ s ≤ M₁ := fun s hs ↦
    (le_csSup (isCompact_Icc.image hψ_cont).bddAbove ⟨s, hs, rfl⟩).trans (le_max_right _ _)
  refine ⟨max 1 K * M₁, one_le_mul_of_one_le_of_one_le (le_max_left 1 K) hM₁_ge1, fun t ht ↦ ?_⟩
  rcases hS t ht with htab | ⟨u, v, hua, hbv, huv, hcomm_uv, hi_uv, hle_uv⟩
  · exact (hψ_le_M₁ t htab).trans <|
      (one_mul M₁).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left 1 K) hM₁_pos.le)
  · have hinv_cont : Continuous fun s : ℝ ↦ (ψ s)⁻¹ := hψ_cont.inv₀ fun s ↦ (hψ_pos s).ne'
    have hsub_le : ∀ s ∈ Icc u v,
        ψ t * (ψ s)⁻¹ ≤ ‖(linearODEEvol A t s).comp (R s)‖ := fun s hs ↦ by
      have hfac : (linearODEEvol A t 0).comp (R 0) =
          ((linearODEEvol A t s).comp (R s)).comp ((linearODEEvol A s 0).comp (R 0)) := by
        calc (linearODEEvol A t 0).comp (R 0)
            = ((linearODEEvol A t s).comp (linearODEEvol A s 0)).comp ((R 0).comp (R 0)) := by
                rw [hT.comp hA t s 0, comp_self_of_idem hR_idem]
          _ = (linearODEEvol A t s).comp (((linearODEEvol A s 0).comp (R 0)).comp (R 0)) := by
                simp only [ContinuousLinearMap.comp_assoc]
          _ = (linearODEEvol A t s).comp (((R s).comp (linearODEEvol A s 0)).comp (R 0)) := by
                rw [hcomm_uv s hs]
          _ = ((linearODEEvol A t s).comp (R s)).comp ((linearODEEvol A s 0).comp (R 0)) := by
                simp only [ContinuousLinearMap.comp_assoc]
      exact (mul_inv_le_iff₀ (hψ_pos s)).mpr
        ((congrArg norm hfac).trans_le (ContinuousLinearMap.opNorm_comp_le _ _))
    have hint_inv : ψ t * ∫ s in u..v, (ψ s)⁻¹ ≤ K := by
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.integral_mono_on huv
        ((hinv_cont.const_mul (ψ t)).intervalIntegrable (μ := volume) u v)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr hi_uv) hsub_le).trans ?_
      rwa [intervalIntegral.integral_of_le huv, ← integral_Icc_eq_integral_Ioc]
    have hi_ua := hinv_cont.intervalIntegrable (μ := volume) u a
    have hi_ab := hinv_cont.intervalIntegrable (μ := volume) a b
    have hi_bv := hinv_cont.intervalIntegrable (μ := volume) b v
    have hnn1 : 0 ≤ ∫ s in u..a, (ψ s)⁻¹ :=
      intervalIntegral.integral_nonneg hua fun s _ ↦ inv_nonneg.mpr (hψ_pos s).le
    have hnn2 : 0 ≤ ∫ s in b..v, (ψ s)⁻¹ :=
      intervalIntegral.integral_nonneg hbv fun s _ ↦ inv_nonneg.mpr (hψ_pos s).le
    have hmid : M₁⁻¹ ≤ ∫ s in a..b, (ψ s)⁻¹ := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, hba] using
        intervalIntegral.integral_mono_on hab intervalIntegrable_const hi_ab fun s hs ↦
          inv_anti₀ (hψ_pos s) (hψ_le_M₁ s hs)
    have hge : M₁⁻¹ ≤ ∫ s in u..v, (ψ s)⁻¹ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_ua.trans hi_ab) hi_bv,
        ← intervalIntegral.integral_add_adjacent_intervals hi_ua hi_ab]; linarith
    have hmul : ψ t * M₁⁻¹ ≤ K := (mul_le_mul_of_nonneg_left hge (hψ_pos t).le).trans hint_inv
    exact (by field_simp : ψ t = (ψ t * M₁⁻¹) * M₁).trans_le
      ((mul_le_mul_of_nonneg_right hmul hM₁_pos.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 K) hM₁_pos.le))

/-- Forward half-line operator-norm bound: if $x' = A(t)x$ admits a summable dichotomy on
$[0, \infty)$ with projections $P(t)$ and $A$ is continuous, then there exists $N \ge 1$ such that
$\|T(t, 0) P(0)\| \le N$ for all $t \ge 0$. -/
theorem norm_linearODEEvol_comp_proj_le_of_summableDichotomyOn {A P : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {K : ℝ} (hdich : HasSummableDichotomyOnWith (Ici 0) A P K) :
    ∃ N : ℝ, 1 ≤ N ∧ ∀ t ≥ (0 : ℝ), ‖(linearODEEvol A t 0).comp (P 0)‖ ≤ N := by
  rcases hdich with ⟨_, hidem, hcomm, hint⟩
  refine coppel_lemma1_aux hA (hidem 0 le_rfl) (K := K) zero_le_one (by ring) (S := Ici 0)
    fun t ht ↦ ?_
  rcases le_or_gt t 1 with ht1 | ht1
  · exact Or.inl ⟨ht, ht1⟩
  · obtain ⟨hi1, -, hleK⟩ := hint t ht
    rw [show Ici (0 : ℝ) ∩ Iic t = Icc 0 t from rfl] at hi1 hleK
    have hnn : 0 ≤ ∫ s in Ici (0 : ℝ) ∩ Ici t,
        ‖(linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ :=
      setIntegral_nonneg (measurableSet_Ici.inter measurableSet_Ici) fun _ _ ↦ norm_nonneg _
    exact Or.inr ⟨0, t, le_rfl, ht1.le, ht, fun s hs ↦ hcomm s hs.1 0 le_rfl, hi1, by linarith⟩

/-- Backward half-line operator-norm bound: if $x' = A(t)x$ admits a summable dichotomy on
$(-\infty, 0]$ with projections $P(t)$ and $A$ is continuous, then there exists $N \ge 1$ such
that $\|T(t, 0) (\mathrm{Id} - P(0))\| \le N$ for all $t \le 0$. -/
theorem norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn {A P : ℝ → E →L[ℝ] E}
    (hA : Continuous A) {K : ℝ} (hdich : HasSummableDichotomyOnWith (Iic 0) A P K) :
    ∃ N : ℝ, 1 ≤ N ∧
      ∀ t ≤ (0 : ℝ), ‖(linearODEEvol A t 0).comp (ContinuousLinearMap.id ℝ E - P 0)‖ ≤ N := by
  rcases hdich with ⟨_, hidem, hcomm, hint⟩
  refine coppel_lemma1_aux hA (R := fun s ↦ ContinuousLinearMap.id ℝ E - P s)
    (hidem 0 le_rfl).one_sub (a := -1) (b := 0) (K := K) (by norm_num) (by ring) (S := Iic 0)
    fun t ht ↦ ?_
  rcases le_or_gt (-1) t with ht1 | ht1
  · exact Or.inl ⟨ht1, ht⟩
  · obtain ⟨-, hi2, hleK⟩ := hint t ht
    have heq_dom : Iic (0 : ℝ) ∩ Ici t = Icc t 0 := by
      ext s; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_Icc]; exact and_comm
    rw [heq_dom] at hi2 hleK
    have hnn : 0 ≤ ∫ s in Iic (0 : ℝ) ∩ Iic t, ‖(linearODEEvol A t s).comp (P s)‖ :=
      setIntegral_nonneg (measurableSet_Iic.inter measurableSet_Iic) fun _ _ ↦ norm_nonneg _
    exact Or.inr ⟨t, 0, ht1.le, le_rfl, ht,
      fun s hs ↦ id_sub_proj_intertwining hcomm hs.2 le_rfl, hi2, by linarith⟩
private lemma eq_zero_of_unbounded_inv_ray {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {R : ℝ → E →L[ℝ] E} {w : E} {Cw K : ℝ} (hCw : 0 < Cw) (hK : 0 < K)
    {J : Set ℝ} (hJ_int : IntegrableOn (fun s ↦ ‖(linearODEEvol A 0 s).comp (R s)‖) J)
    (hJ_le : ∫ s in J, ‖(linearODEEvol A 0 s).comp (R s)‖ ≤ K)
    (hinterval : ∀ L > (0 : ℝ), ∃ a b : ℝ, a ≤ b ∧ b - a = L ∧ Icc a b ⊆ J ∧
      ∀ s ∈ Icc a b, R s (linearODEEvol A s 0 w) = linearODEEvol A s 0 w ∧
        ‖linearODEEvol A s 0 w‖ ≤ Cw) : w = 0 := by
  by_contra hne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
  have hT := isLinearODEEvol_linearODEEvol hA
  obtain ⟨a, b, hab, hba, hsub, hpt⟩ := hinterval ((Cw * K + 1) / ‖w‖) (by positivity)
  have hsub_ae : Icc a b ≤ᵐ[volume] J := Eventually.of_forall fun _ hs ↦ hsub hs
  have h1 : (b - a) * (‖w‖ / Cw) ≤ K := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    refine (intervalIntegral.integral_mono_on hab intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hJ_int.mono_set hsub))
      fun s hs ↦ (div_le_iff₀ hCw).mpr ?_).trans ?_
    · have hw_eq : w = ((linearODEEvol A 0 s).comp (R s)) (linearODEEvol A s 0 w) := by
        rw [ContinuousLinearMap.comp_apply, (hpt s hs).1, hT.comp_symm_apply hA 0 s w]
      exact (congrArg norm hw_eq).trans_le <| (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hpt s hs).2 (norm_nonneg _))
    · rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      exact (setIntegral_mono_set hJ_int (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hsub_ae).trans hJ_le
  have hcontr : (Cw * K + 1) / Cw ≤ K :=
    (by rw [hba]; field_simp [hw_pos.ne', hCw.ne'] :
      (Cw * K + 1) / Cw = (b - a) * (‖w‖ / Cw)).trans_le h1
  linarith [(div_le_iff₀ hCw).mp hcontr |>.trans_eq (mul_comm K Cw)]

/-- If $x' = A(t)x$ admits a summable dichotomy on $[0, \infty)$ with projections $P(t)$ and $A$
is continuous, then $\mathrm{Im}\, P(0) = \mathcal{S}$. -/
theorem range_proj_zero_eq_contStableSubspace {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {K : ℝ} (hdich : HasSummableDichotomyOnWith (Ici 0) A P K) :
    LinearMap.range (P 0 : E →ₗ[ℝ] E) = contStableSubspace A := by
  obtain ⟨N, -, hN⟩ := norm_linearODEEvol_comp_proj_le_of_summableDichotomyOn hA hdich
  rcases hdich with ⟨hK, hidem, hcomm, hint⟩
  have hP0_bd : ∀ u : E, ∀ t ≥ (0 : ℝ), ‖linearODEEvol A t 0 (P 0 u)‖ ≤ N * ‖P 0 u‖ :=
    fun u t ht ↦ by
      have hPP : P 0 (P 0 u) = P 0 u := DFunLike.congr_fun (comp_self_of_idem (hidem 0 le_rfl)) u
      exact (by simp [hPP] : ‖linearODEEvol A t 0 (P 0 u)‖ =
        ‖((linearODEEvol A t 0).comp (P 0)) (P 0 u)‖).trans_le <|
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hN t ht) (norm_nonneg _))
  ext v
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, mem_contStableSubspace_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨N * ‖P 0 u‖, fun t ht ↦ hu ▸ hP0_bd u t ht⟩, fun ⟨C, hC⟩ ↦ ⟨v, ?_⟩⟩
  set w : E := (ContinuousLinearMap.id ℝ E - P 0) v
  set Cw : ℝ := max (C + N * ‖P 0 v‖) 1
  obtain ⟨-, hi2, hleK⟩ := hint 0 le_rfl; rw [inter_self] at hi2 hleK
  have hnn : 0 ≤ ∫ s in Ici (0 : ℝ) ∩ Iic 0, ‖(linearODEEvol A 0 s).comp (P s)‖ :=
    setIntegral_nonneg (measurableSet_Ici.inter measurableSet_Iic) fun _ _ ↦ norm_nonneg _
  have hw0 : w = 0 := eq_zero_of_unbounded_inv_ray hA
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hK hi2 (by linarith) fun L hL ↦
      ⟨0, L, hL.le, sub_zero L, Icc_subset_Ici_self, fun s hs ↦ ⟨by
        have h0 := DFunLike.congr_fun (id_sub_proj_intertwining hcomm hs.1 le_rfl) w
        have hPP : P 0 (P 0 v) = P 0 v := DFunLike.congr_fun (comp_self_of_idem (hidem 0 le_rfl)) v
        simpa [w, hPP] using h0.symm, by
        rw [show w = v - P 0 v from rfl, map_sub]
        exact ((norm_sub_le _ _).trans (add_le_add (hC s hs.1) (hP0_bd v s hs.1))).trans
          (le_max_left _ _)⟩⟩
  exact sub_eq_zero.mp (show v - P 0 v = 0 from hw0) |>.symm

/-- If $x' = A(t)x$ admits a summable dichotomy on $(-\infty, 0]$ with projections $P(t)$ and $A$
is continuous, then $\ker P(0) = \mathcal{U}$. -/
theorem ker_proj_zero_eq_contUnstableSubspace {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {K : ℝ} (hdich : HasSummableDichotomyOnWith (Iic 0) A P K) :
    LinearMap.ker (P 0 : E →ₗ[ℝ] E) = contUnstableSubspace A := by
  obtain ⟨N, -, hN⟩ := norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn hA hdich
  rcases hdich with ⟨hK, hidem, hcomm, hint⟩
  have hQ0_bd : ∀ u : E, P 0 u = 0 → ∀ t ≤ (0 : ℝ), ‖linearODEEvol A t 0 u‖ ≤ N * ‖u‖ :=
    fun u hu t ht ↦ (by simp [hu] : ‖linearODEEvol A t 0 u‖ =
      ‖((linearODEEvol A t 0).comp (ContinuousLinearMap.id ℝ E - P 0)) u‖).trans_le <|
      (ContinuousLinearMap.le_opNorm _ u).trans
        (mul_le_mul_of_nonneg_right (hN t ht) (norm_nonneg _))
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_contUnstableSubspace_iff]
  refine ⟨fun hPv ↦ ⟨N * ‖v‖, hQ0_bd v hPv⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  set w : E := P 0 v; set u₀ : E := (ContinuousLinearMap.id ℝ E - P 0) v
  set Cw : ℝ := max (C + N * ‖u₀‖) 1
  have hPP : P 0 w = w := DFunLike.congr_fun (comp_self_of_idem (hidem 0 le_rfl)) v
  obtain ⟨hi1, -, hleK⟩ := hint 0 le_rfl; rw [inter_self] at hi1 hleK
  have hnn : 0 ≤ ∫ s in Iic (0 : ℝ) ∩ Ici 0,
      ‖(linearODEEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P s)‖ :=
    setIntegral_nonneg (measurableSet_Iic.inter measurableSet_Ici) fun _ _ ↦ norm_nonneg _
  exact eq_zero_of_unbounded_inv_ray hA
    (Cw := Cw) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hK hi1 (by linarith) fun L hL ↦
      ⟨-L, 0, neg_nonpos.mpr hL.le, by ring, fun _ hs ↦ hs.2, fun s hs ↦ ⟨by
        have h0 := DFunLike.congr_fun (hcomm s hs.2 0 le_rfl) w
        simpa [hPP] using h0.symm, by
        rw [show w = v - u₀ by simp [w, u₀], map_sub]
        exact ((norm_sub_le _ _).trans
          (add_le_add (hC s hs.2) (hQ0_bd u₀ (by simp [u₀, w, hPP]) s hs.2))).trans
          (le_max_left _ _)⟩⟩

/-- Conjugating an idempotent operator $P_0$ by the propagator $T(t, 0)$ preserves idempotence. -/
lemma conj_proj_idempotent {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {P₀ : E →L[ℝ] E} (hP₀ : IsIdempotentElem P₀) (t : ℝ) :
    IsIdempotentElem ((linearODEEvol A t 0).comp (P₀.comp (linearODEEvol A 0 t))) := by
  have hT := isLinearODEEvol_linearODEEvol hA
  change ((linearODEEvol A t 0).comp (P₀.comp (linearODEEvol A 0 t))).comp
      ((linearODEEvol A t 0).comp (P₀.comp (linearODEEvol A 0 t))) = _
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (linearODEEvol A 0 t), hT.comp_symm hA 0 t,
    ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc P₀, comp_self_of_idem hP₀]

/-- The conjugated family $P(t) = T(t, 0) P_0 T(0, t)$ intertwines the propagator $T(t, s)$. -/
lemma conj_proj_intertwining {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (P₀ : E →L[ℝ] E) (t s : ℝ) :
    (linearODEEvol A t s).comp ((linearODEEvol A s 0).comp (P₀.comp (linearODEEvol A 0 s))) =
      ((linearODEEvol A t 0).comp (P₀.comp (linearODEEvol A 0 t))).comp (linearODEEvol A t s) := by
  have hT := isLinearODEEvol_linearODEEvol hA
  rw [← ContinuousLinearMap.comp_assoc, hT.comp hA t s 0, ← hT.comp hA 0 t s]
  simp only [ContinuousLinearMap.comp_assoc]
omit [CompleteSpace E] in
private lemma comp_eq_self_of_range_subset {P₁ P₂ : E →L[ℝ] E} (hP₁ : IsIdempotentElem P₁)
    (hsub : LinearMap.range (P₂ : E →ₗ[ℝ] E) ≤ LinearMap.range (P₁ : E →ₗ[ℝ] E)) :
    P₁.comp P₂ = P₂ := by
  ext x; obtain ⟨y, hy⟩ := hsub ⟨x, rfl⟩; change P₁ y = P₂ x at hy
  exact (hy ▸ DFunLike.congr_fun (comp_self_of_idem hP₁) y : P₁ (P₂ x) = P₂ x)
omit [CompleteSpace E] in
private lemma comp_eq_self_of_ker_subset {P₁ P₂ : E →L[ℝ] E} (hP₂ : IsIdempotentElem P₂)
    (hsub : LinearMap.ker (P₂ : E →ₗ[ℝ] E) ≤ LinearMap.ker (P₁ : E →ₗ[ℝ] E)) :
    P₁.comp P₂ = P₁ := by
  ext x; have hPP : P₂ (P₂ x) = P₂ x := DFunLike.congr_fun (comp_self_of_idem hP₂) x
  exact (sub_eq_zero.mp (map_sub P₁ x (P₂ x) ▸ (hsub (by simp [hPP]) : P₁ (x - P₂ x) = 0))).symm
private lemma hasSummableDichotomyOnWith_conj_of_pert_bound {J : Set ℝ} (hJ : MeasurableSet J)
    {A P : ℝ → E →L[ℝ] E} (hA : Continuous A) {K : ℝ}
    (hdich : HasSummableDichotomyOnWith J A P K) {P₀' : E →L[ℝ] E} (hP₀' : IsIdempotentElem P₀')
    {g : ℝ → ℝ} (hg_int : IntegrableOn g J) (hg_nn : ∀ s ∈ J, 0 ≤ g s)
    (hpert : ∀ t ∈ J, ∀ s ∈ J, ‖(linearODEEvol A t s).comp
      ((linearODEEvol A s 0).comp (P₀'.comp (linearODEEvol A 0 s)) - P s)‖ ≤ g s) :
    HasSummableDichotomyOnWith J A
      (fun t ↦ (linearODEEvol A t 0).comp (P₀'.comp (linearODEEvol A 0 t)))
      (K + 2 * ∫ s in J, g s) := by
  let P' : ℝ → E →L[ℝ] E := fun t ↦ (linearODEEvol A t 0).comp (P₀'.comp (linearODEEvol A 0 t))
  rcases hdich with ⟨hK, -, -, hint⟩
  have hg_int_nn : 0 ≤ ∫ s in J, g s := setIntegral_nonneg hJ hg_nn
  have hcomm' : ∀ t ∈ J, ∀ s ∈ J,
      (linearODEEvol A t s).comp (P' s) = (P' t).comp (linearODEEvol A t s) :=
    fun t _ s _ ↦ conj_proj_intertwining hA P₀' t s
  refine ⟨by linarith, fun t _ ↦ conj_proj_idempotent hA hP₀' t, hcomm', fun t ht ↦ ?_⟩
  obtain ⟨hi1, hi2, hleK⟩ := hint t ht
  obtain ⟨hm1, hm2⟩ := aeStronglyMeasurable_norm_evol_proj_of_intertwining hJ hA hcomm' t
  have hg1 : IntegrableOn g (J ∩ Iic t) := hg_int.mono_set inter_subset_left
  have hg2 : IntegrableOn g (J ∩ Ici t) := hg_int.mono_set inter_subset_left
  have hg_ae : 0 ≤ᵐ[volume.restrict J] g := (ae_restrict_iff' hJ).mpr (Eventually.of_forall hg_nn)
  obtain ⟨hi1', hint1⟩ := integrableOn_and_le_of_dom (hJ.inter measurableSet_Iic) hm1 (hi1.add hg1)
    ((ae_restrict_mem (hJ.inter measurableSet_Iic)).mono fun s hs ↦
      add_nonneg (norm_nonneg _) (hg_nn s hs.1)) Subset.rfl fun s hs ↦ ⟨norm_nonneg _, by
      rw [show (linearODEEvol A t s).comp (P' s) =
          (linearODEEvol A t s).comp (P s) + (linearODEEvol A t s).comp (P' s - P s) by
        rw [← ContinuousLinearMap.comp_add, add_sub_cancel]]
      exact (norm_add_le _ _).trans (add_le_add_right (hpert t ht s hs.1) _)⟩
  obtain ⟨hi2', hint2⟩ := integrableOn_and_le_of_dom (hJ.inter measurableSet_Ici) hm2 (hi2.add hg2)
    ((ae_restrict_mem (hJ.inter measurableSet_Ici)).mono fun s hs ↦
      add_nonneg (norm_nonneg _) (hg_nn s hs.1)) Subset.rfl fun s hs ↦ ⟨norm_nonneg _, by
      rw [show (linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P' s) =
          (linearODEEvol A t s).comp (ContinuousLinearMap.id ℝ E - P s) -
            (linearODEEvol A t s).comp (P' s - P s) by
        rw [← ContinuousLinearMap.comp_sub]; congr 1; abel]
      exact (norm_sub_le _ _).trans (add_le_add_right (hpert t ht s hs.1) _)⟩
  have hsub1 : J ∩ Iic t ≤ᵐ[volume] J := Eventually.of_forall fun _ h ↦ h.1
  have hsub2 : J ∩ Ici t ≤ᵐ[volume] J := Eventually.of_forall fun _ h ↦ h.1
  have hb1 := hint1.trans ((integral_add hi1 hg1).le.trans
    (add_le_add_right (setIntegral_mono_set hg_int hg_ae hsub1) _))
  have hb2 := hint2.trans ((integral_add hi2 hg2).le.trans
    (add_le_add_right (setIntegral_mono_set hg_int hg_ae hsub2) _))
  exact ⟨hi1', hi2', by linarith⟩

/-- Any continuous linear projection $P'_0$ onto $\mathcal{S}$ generates a summable dichotomy on
$[0, \infty)$ via $P'(t) = T(t, 0) P'_0 T(0, t)$ whenever $x' = A(t)x$ admits one on $[0, \infty)$.
-/
theorem hasSummableDichotomyOn_Ici_of_proj {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hdich : HasSummableDichotomyOn (Ici 0) A P) {P₀' : E →L[ℝ] E} (hP₀' : IsIdempotentElem P₀')
    (hrange : LinearMap.range (P₀' : E →ₗ[ℝ] E) = contStableSubspace A) :
    HasSummableDichotomyOn (Ici 0) A
      (fun t ↦ (linearODEEvol A t 0).comp (P₀'.comp (linearODEEvol A 0 t))) := by
  obtain ⟨K, hPK⟩ := hdich
  obtain ⟨N, hN1, hN⟩ := norm_linearODEEvol_comp_proj_le_of_summableDichotomyOn hA hPK
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hrange0 := range_proj_zero_eq_contStableSubspace hA hPK
  rcases hPK with ⟨hK, hidem, hcomm, hint⟩
  have hT := isLinearODEEvol_linearODEEvol hA; set D₀ : E →L[ℝ] E := P₀' - P 0
  have hD0_fac : D₀ = (P 0).comp (D₀.comp (ContinuousLinearMap.id ℝ E - P 0)) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, ContinuousLinearMap.sub_comp,
      comp_eq_self_of_range_subset hP₀' (hrange0.trans hrange.symm).le,
      comp_self_of_idem (hidem 0 le_rfl), sub_self, sub_zero, ContinuousLinearMap.comp_sub,
      comp_eq_self_of_range_subset (hidem 0 le_rfl) (hrange.trans hrange0.symm).le,
      comp_self_of_idem (hidem 0 le_rfl)]
  have hi_base : IntegrableOn
      (fun s ↦ ‖(linearODEEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P s)‖) (Ici 0) := by
    simpa [Ici_inter_Ici] using (hint 0 le_rfl).2.1
  refine ⟨_, hasSummableDichotomyOnWith_conj_of_pert_bound measurableSet_Ici hA
    ⟨hK, hidem, hcomm, hint⟩ hP₀' (hi_base.const_mul (N * ‖D₀‖))
    (fun s _ ↦ by positivity) fun t ht s hs ↦ ?_⟩
  have hdiff : (linearODEEvol A t s).comp
        ((linearODEEvol A s 0).comp (P₀'.comp (linearODEEvol A 0 s)) - P s) =
      ((linearODEEvol A t 0).comp (P 0)).comp
        (D₀.comp ((linearODEEvol A 0 s).comp (ContinuousLinearMap.id ℝ E - P s))) := by
    have h1 : (linearODEEvol A s 0).comp (P₀'.comp (linearODEEvol A 0 s)) - P s =
        (linearODEEvol A s 0).comp (D₀.comp (linearODEEvol A 0 s)) := by
      rw [proj_eq_conj_of_intertwining hA hcomm le_rfl hs]
      simp only [D₀, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [h1, ← ContinuousLinearMap.comp_assoc, hT.comp hA t s 0]; nth_rw 1 [hD0_fac]
    simp only [ContinuousLinearMap.comp_assoc, id_sub_proj_intertwining hcomm le_rfl hs]
  rw [hdiff]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hN t ht) (by positivity))

/-- Any closed complement $Z$ of $\mathcal{S}$ arises as $\ker P'(0)$ for a summable dichotomy
projection family $P'$ on $[0, \infty)$. -/
theorem hasSummableDichotomyOn_Ici_of_isCompl {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hdich : HasSummableDichotomyOn (Ici 0) A P) {Z : Submodule ℝ E}
    (hZ_closed : IsClosed (Z : Set E)) (hcompl : IsCompl (contStableSubspace A) Z) :
    ∃ P' : ℝ → E →L[ℝ] E, HasSummableDichotomyOn (Ici 0) A P' ∧
      LinearMap.range (P' 0 : E →ₗ[ℝ] E) = contStableSubspace A ∧
      LinearMap.ker (P' 0 : E →ₗ[ℝ] E) = Z := by
  obtain ⟨K, hPK⟩ := hdich
  have htc := Submodule.IsCompl.isTopCompl_of_isClosed hcompl
    (range_proj_zero_eq_contStableSubspace hA hPK ▸
      (ContinuousLinearMap.IsIdempotentElem.isTopCompl (hPK.2.1 0 le_rfl)).isClosed) hZ_closed
  let P₀' : E →L[ℝ] E := (contStableSubspace A).projectionL Z htc
  have h0 : (linearODEEvol A 0 0).comp (P₀'.comp (linearODEEvol A 0 0)) = P₀' := by
    rw [(isLinearODEEvol_linearODEEvol hA).diag 0, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  exact ⟨fun t ↦ (linearODEEvol A t 0).comp (P₀'.comp (linearODEEvol A 0 t)),
    hasSummableDichotomyOn_Ici_of_proj hA ⟨K, hPK⟩
      (Submodule.isIdempotentElem_projectionL htc) (Submodule.range_projectionL htc),
    by dsimp only; rw [h0]; exact Submodule.range_projectionL htc,
    by dsimp only; rw [h0]; exact Submodule.ker_projectionL htc⟩

/-- Any continuous linear projection $P'_0$ with $\ker P'_0 = \mathcal{U}$ generates a summable
dichotomy on $(-\infty, 0]$ via $P'(t) = T(t, 0) P'_0 T(0, t)$ whenever $x' = A(t)x$ admits one on
$(-\infty, 0]$. -/
theorem hasSummableDichotomyOn_Iic_of_proj {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hdich : HasSummableDichotomyOn (Iic 0) A P) {P₀' : E →L[ℝ] E} (hP₀' : IsIdempotentElem P₀')
    (hker : LinearMap.ker (P₀' : E →ₗ[ℝ] E) = contUnstableSubspace A) :
    HasSummableDichotomyOn (Iic 0) A
      (fun t ↦ (linearODEEvol A t 0).comp (P₀'.comp (linearODEEvol A 0 t))) := by
  obtain ⟨K, hPK⟩ := hdich
  obtain ⟨N, hN1, hN⟩ := norm_linearODEEvol_comp_id_sub_proj_le_of_summableDichotomyOn hA hPK
  have hN0 : 0 ≤ N := zero_le_one.trans hN1
  have hker0 := ker_proj_zero_eq_contUnstableSubspace hA hPK
  rcases hPK with ⟨hK, hidem, hcomm, hint⟩
  have hT := isLinearODEEvol_linearODEEvol hA; set D₀ : E →L[ℝ] E := P₀' - P 0
  have hD0_fac : D₀ = ((ContinuousLinearMap.id ℝ E - P 0).comp D₀).comp (P 0) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_sub,
      comp_eq_self_of_ker_subset hP₀' (hker.trans hker0.symm).le,
      comp_self_of_idem (hidem 0 le_rfl), sub_self, sub_zero, ContinuousLinearMap.sub_comp,
      comp_eq_self_of_ker_subset (hidem 0 le_rfl) (hker0.trans hker.symm).le,
      comp_self_of_idem (hidem 0 le_rfl)]
  have hi_base : IntegrableOn (fun s ↦ ‖(linearODEEvol A 0 s).comp (P s)‖) (Iic 0) := by
    simpa [Iic_inter_Iic] using (hint 0 le_rfl).1
  refine ⟨_, hasSummableDichotomyOnWith_conj_of_pert_bound measurableSet_Iic hA
    ⟨hK, hidem, hcomm, hint⟩ hP₀' (hi_base.const_mul (N * ‖D₀‖))
    (fun s _ ↦ by positivity) fun t ht s hs ↦ ?_⟩
  have hdiff : (linearODEEvol A t s).comp
        ((linearODEEvol A s 0).comp (P₀'.comp (linearODEEvol A 0 s)) - P s) =
      ((linearODEEvol A t 0).comp (ContinuousLinearMap.id ℝ E - P 0)).comp
        (D₀.comp ((linearODEEvol A 0 s).comp (P s))) := by
    have h1 : (linearODEEvol A s 0).comp (P₀'.comp (linearODEEvol A 0 s)) - P s =
        (linearODEEvol A s 0).comp (D₀.comp (linearODEEvol A 0 s)) := by
      rw [proj_eq_conj_of_intertwining hA hcomm le_rfl hs]
      simp only [D₀, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [h1, ← ContinuousLinearMap.comp_assoc, hT.comp hA t s 0]; nth_rw 1 [hD0_fac]
    simp only [ContinuousLinearMap.comp_assoc, ← hcomm 0 le_rfl s hs]
  rw [hdiff]
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hN t ht) (by positivity))

/-- Any closed complement $Z'$ of $\mathcal{U}$ arises as $\mathrm{Im}\, P'(0)$ for a summable
dichotomy projection family $P'$ on $(-\infty, 0]$. -/
theorem hasSummableDichotomyOn_Iic_of_isCompl {A P : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hdich : HasSummableDichotomyOn (Iic 0) A P) {Z' : Submodule ℝ E}
    (hZ'_closed : IsClosed (Z' : Set E)) (hcompl : IsCompl Z' (contUnstableSubspace A)) :
    ∃ P' : ℝ → E →L[ℝ] E, HasSummableDichotomyOn (Iic 0) A P' ∧
      LinearMap.range (P' 0 : E →ₗ[ℝ] E) = Z' ∧
      LinearMap.ker (P' 0 : E →ₗ[ℝ] E) = contUnstableSubspace A := by
  obtain ⟨K, hPK⟩ := hdich
  have htc := Submodule.IsCompl.isTopCompl_of_isClosed hcompl hZ'_closed
    (ker_proj_zero_eq_contUnstableSubspace hA hPK ▸
      (ContinuousLinearMap.IsIdempotentElem.isTopCompl (hPK.2.1 0 le_rfl)).isClosed')
  let P₀' : E →L[ℝ] E := Z'.projectionL (contUnstableSubspace A) htc
  have h0 : (linearODEEvol A 0 0).comp (P₀'.comp (linearODEEvol A 0 0)) = P₀' := by
    rw [(isLinearODEEvol_linearODEEvol hA).diag 0, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
  exact ⟨fun t ↦ (linearODEEvol A t 0).comp (P₀'.comp (linearODEEvol A 0 t)),
    hasSummableDichotomyOn_Iic_of_proj hA ⟨K, hPK⟩
      (Submodule.isIdempotentElem_projectionL htc) (Submodule.ker_projectionL htc),
    by dsimp only; rw [h0]; exact Submodule.range_projectionL htc,
    by dsimp only; rw [h0]; exact Submodule.ker_projectionL htc⟩
end CoppelBoundsAndComplements

section ComplementFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, any complement $Z$ of $\mathcal{S}$ arises as $\ker P'(0)$ for a
summable dichotomy projection family $P'$ on $[0, \infty)$. -/
theorem hasSummableDichotomyOn_Ici_of_isCompl_finiteDimensional {A P : ℝ → E →L[ℝ] E}
    (hA : Continuous A) (hdich : HasSummableDichotomyOn (Ici 0) A P)
    {Z : Submodule ℝ E} (hcompl : IsCompl (contStableSubspace A) Z) :
    ∃ P' : ℝ → E →L[ℝ] E, HasSummableDichotomyOn (Ici 0) A P' ∧
      LinearMap.range (P' 0 : E →ₗ[ℝ] E) = contStableSubspace A ∧
      LinearMap.ker (P' 0 : E →ₗ[ℝ] E) = Z :=
  hasSummableDichotomyOn_Ici_of_isCompl hA hdich Z.isClosed_of_finiteDimensional hcompl

/-- In finite dimensions, any complement $Z'$ of $\mathcal{U}$ arises as $\mathrm{Im}\, P'(0)$ for
a summable dichotomy projection family $P'$ on $(-\infty, 0]$. -/
theorem hasSummableDichotomyOn_Iic_of_isCompl_finiteDimensional {A P : ℝ → E →L[ℝ] E}
    (hA : Continuous A) (hdich : HasSummableDichotomyOn (Iic 0) A P)
    {Z' : Submodule ℝ E} (hcompl : IsCompl Z' (contUnstableSubspace A)) :
    ∃ P' : ℝ → E →L[ℝ] E, HasSummableDichotomyOn (Iic 0) A P' ∧
      LinearMap.range (P' 0 : E →ₗ[ℝ] E) = Z' ∧
      LinearMap.ker (P' 0 : E →ₗ[ℝ] E) = contUnstableSubspace A :=
  hasSummableDichotomyOn_Iic_of_isCompl hA hdich Z'.isClosed_of_finiteDimensional hcompl
end ComplementFiniteDim

/-! ### 5. Bounded inhomogeneous solvability and stable/unstable subspace sum -/
section InhomogeneousAndSplitting
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If $x' = A(t)x$ is Hyers–Ulam stable with constant $L$ and $z$ is continuous and bounded by
$M \ge 0$ on $\mathbb{R}$, then $x'(t) = A(t)x(t) + z(t)$ admits a $C^1$ solution $x$ on
$\mathbb{R}$ bounded by $LM$. -/
theorem exists_bounded_inhomogeneous_of_contHyersUlam {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {L : ℝ} (hHU : IsContHyersUlamStableWith A L) {z : ℝ → E} (hz : Continuous z)
    {M : ℝ} (hM0 : 0 ≤ M) (hz_bd : ∀ t : ℝ, ‖z t‖ ≤ M) :
    ∃ x : ℝ → E, ContDiff ℝ 1 x ∧ (∀ t : ℝ, deriv x t = A t (x t) + z t) ∧
      ∀ t : ℝ, ‖x t‖ ≤ L * M := by
  rcases eq_or_lt_of_le hM0 with rfl | hMpos
  · exact ⟨0, contDiff_const, fun t ↦ by simp [norm_le_zero_iff.mp (hz_bd t)], fun _ ↦ by simp⟩
  · set y : ℝ → E := fun t ↦ linearODEEvol A t 0 0 + ∫ τ in (0 : ℝ)..t, linearODEEvol A t τ (z τ)
    have hy_d := hasDerivAt_linearODEEvol_add_integral hA hz 0 0
    have hy_diff : Differentiable ℝ y := fun t ↦ (hy_d t).differentiableAt
    have hy_c1 : ContDiff ℝ 1 y := contDiff_one_iff_deriv.mpr ⟨hy_diff, by
      rw [show deriv y = fun t ↦ A t (y t) + z t from funext fun t ↦ (hy_d t).deriv]
      exact (hA.clm_apply hy_diff.continuous).add hz⟩
    obtain ⟨x₀, hx₀_sol, hx₀_bd⟩ := hHU.2 M hMpos y hy_c1 fun t ↦ by
      rw [(hy_d t).deriv, add_sub_cancel_left]; exact hz_bd t
    refine ⟨y - x₀, hy_c1.sub hx₀_sol.1, fun t ↦ ?_, fun t ↦ norm_sub_rev (y t) (x₀ t) ▸ hx₀_bd t⟩
    rw [((hy_d t).sub (hx₀_sol.2 t ▸ (hx₀_sol.1.differentiable one_ne_zero t).hasDerivAt)).deriv,
      Pi.sub_apply, map_sub]; abel

/-- Supremum-norm formulation of bounded inhomogeneous solvability under continuous-time
Hyers–Ulam stability on $\mathbb{R}$. -/
theorem exists_bounded_inhomogeneous_of_contHyersUlam_sSup {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {L : ℝ} (hHU : IsContHyersUlamStableWith A L) {z : ℝ → E} (hz : Continuous z)
    (hbdd : BddAbove (range fun t : ℝ ↦ ‖z t‖)) :
    ∃ x : ℝ → E, ContDiff ℝ 1 x ∧ (∀ t : ℝ, deriv x t = A t (x t) + z t) ∧
      ∀ t : ℝ, ‖x t‖ ≤ L * ⨆ s : ℝ, ‖z s‖ :=
  exists_bounded_inhomogeneous_of_contHyersUlam hA hHU hz
    ((norm_nonneg (z 0)).trans (le_ciSup hbdd 0)) (fun t ↦ le_ciSup hbdd t)
private def unitBump (s : ℝ) : ℝ := max 0 (6 * s * (1 - s))
private lemma continuous_unitBump : Continuous unitBump :=
  continuous_const.max <| (continuous_const.mul continuous_id).mul
    (continuous_const.sub continuous_id)
private lemma unitBump_eq_zero_of_notMem {s : ℝ} (hs : s ∉ Icc (0 : ℝ) 1) : unitBump s = 0 :=
  max_eq_left <| (lt_or_ge s 0).elim (fun _ ↦ by nlinarith)
    (fun h0 ↦ by nlinarith [not_le.mp fun h1 ↦ hs ⟨h0, h1⟩])
private lemma integral_unitBump : ∫ s in (0 : ℝ)..1, unitBump s = 1 := by
  have heq : EqOn unitBump (fun s : ℝ ↦ 6 * s - 6 * s ^ 2) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; rintro s ⟨_, _⟩
    dsimp only [unitBump]; rw [max_eq_right (by nlinarith)]; ring
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (f' := fun s : ℝ ↦ 6 * s - 6 * s ^ 2)
    (fun s _ ↦ (((hasDerivAt_pow 2 s).const_mul 3).sub
      ((hasDerivAt_pow 3 s).const_mul 2)).congr_deriv (by ring))
    (((continuous_const.mul continuous_id).sub
      (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1)]; norm_num

/-- If $x' = A(t)x$ is Hyers–Ulam stable on $\mathbb{R}$ and $A$ is continuous, then
$E = \mathcal{S} + \mathcal{U}$. -/
theorem contStableSubspace_sup_contUnstableSubspace_eq_top {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) (hHU : IsContHyersUlamStable A) :
    contStableSubspace A ⊔ contUnstableSubspace A = ⊤ := by
  obtain ⟨L, hL⟩ := hHU; have hT := isLinearODEEvol_linearODEEvol hA; rw [eq_top_iff]; intro v _
  let z : ℝ → E := fun t ↦ unitBump t • linearODEEvol A t 0 v
  have hz_cont : Continuous z :=
    continuous_unitBump.smul ((continuous_linearODEEvol_fst hA 0).clm_apply continuous_const)
  obtain ⟨Mz, hMz_icc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz_cont.continuousOn (s := Icc (0 : ℝ) 1))
  set M : ℝ := max Mz 0
  have hz_bd : ∀ t : ℝ, ‖z t‖ ≤ M := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hMz_icc t ht).trans (le_max_left _ _)
    · dsimp only [z]; rw [unitBump_eq_zero_of_notMem ht, zero_smul, norm_zero]
      exact le_max_right _ _
  obtain ⟨x, hx_c1, hx_eq, hx_bd⟩ :=
    exists_bounded_inhomogeneous_of_contHyersUlam hA hL hz_cont (le_max_right _ _) hz_bd
  have hx_voc : ∀ t : ℝ,
      x t = linearODEEvol A t 0 (x 0) + ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s) :=
    fun t ↦ eq_linearODEEvol_add_integral hA hz_cont
      (fun r ↦ hx_eq r ▸ (hx_c1.differentiable one_ne_zero r).hasDerivAt) 0 t
  have hz_zero : ∀ s : ℝ, s ≤ 0 ∨ 1 ≤ s → z s = 0 := fun s hs ↦ by
    rcases hs with hs0 | hs1
    · rcases lt_or_eq_of_le hs0 with hlt | rfl
      · dsimp only [z]; rw [unitBump_eq_zero_of_notMem (fun h ↦ hlt.not_ge h.1), zero_smul]
      · dsimp only [z, unitBump]; norm_num
    · rcases lt_or_eq_of_le hs1 with hlt | rfl
      · dsimp only [z]; rw [unitBump_eq_zero_of_notMem (fun h ↦ hlt.not_ge h.2), zero_smul]
      · dsimp only [z, unitBump]; norm_num
  have hx0_mem_U : x 0 ∈ contUnstableSubspace A := ⟨L * M, fun t ht ↦ by
    have hint0 : ∫ s in (0 : ℝ)..t, linearODEEvol A t s (z s) = 0 :=
      (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_ge ht] at hs; simp [hz_zero s (Or.inl hs.2)]).trans
        intervalIntegral.integral_zero
    have hxt := hx_voc t; rw [hint0, add_zero] at hxt; exact hxt ▸ hx_bd t⟩
  have hxv_mem_S : x 0 + v ∈ contStableSubspace A := by
    have hgt1 : ∀ t ≥ (1 : ℝ), linearODEEvol A t 0 (x 0 + v) = x t := fun t ht1 ↦ by
      have hcont_int := (continuous_linearODEEvol_snd hA t).clm_apply hz_cont
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont_int.intervalIntegrable (μ := volume) 0 1)
        (hcont_int.intervalIntegrable (μ := volume) 1 t)
      have hint_1t : ∫ s in (1 : ℝ)..t, linearODEEvol A t s (z s) = 0 :=
        (intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ht1] at hs; simp [hz_zero s (Or.inr hs.1)]).trans
          intervalIntegral.integral_zero
      have heq_fn : ∀ s : ℝ, linearODEEvol A t s (z s) = unitBump s • linearODEEvol A t 0 v :=
        fun s ↦ by dsimp only [z]; rw [map_smul, hT.comp_apply hA t s 0]
      have hint_01 : ∫ s in (0 : ℝ)..1, linearODEEvol A t s (z s) = linearODEEvol A t 0 v := by
        simp_rw [heq_fn, intervalIntegral.integral_smul_const, integral_unitBump, one_smul]
      rw [hx_voc t, ← hsplit, hint_01, hint_1t, add_zero, map_add]
    obtain ⟨M01, hM01⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((((continuous_linearODEEvol_fst hA 0).clm_apply continuous_const).norm).continuousOn
        (s := Icc (0 : ℝ) 1))
    refine ⟨max M01 (L * M), fun t ht ↦ (le_or_gt t 1).elim
      (fun ht1 ↦ (by simpa only [Real.norm_eq_abs, abs_norm] using hM01 t ⟨ht, ht1⟩ :
        ‖linearODEEvol A t 0 (x 0 + v)‖ ≤ M01).trans (le_max_left _ _))
      (fun ht1 ↦ (hgt1 t ht1.le).symm ▸ (hx_bd t).trans (le_max_right _ _))⟩
  rw [show v = (x 0 + v) + (-x 0) by abel]
  exact Submodule.add_mem_sup hxv_mem_S (neg_mem hx0_mem_U)

/-- Direct-sum complementarity $E = \mathcal{S} \oplus \mathcal{U}$ holds when $x' = A(t)x$ is
Hyers–Ulam stable **with uniqueness**. -/
theorem isCompl_contStableSubspace_contUnstableSubspace_of_unique {A : ℝ → E →L[ℝ] E}
    (hA : Continuous A) (hU : IsContHyersUlamStableUnique A) :
    IsCompl (contStableSubspace A) (contUnstableSubspace A) := by
  refine IsCompl.of_eq ?_
    (contStableSubspace_sup_contUnstableSubspace_eq_top hA hU.isContHyersUlamStable)
  rw [eq_bot_iff]; rintro v ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩
  have hbdd : ∃ M : ℝ, ∀ t : ℝ, ‖linearODEEvol A t 0 v‖ ≤ M := ⟨max C₁ C₂, fun t ↦
    (le_total 0 t).elim (fun ht ↦ (hC₁ t ht).trans (le_max_left _ _))
      (fun ht ↦ (hC₂ t ht).trans (le_max_right _ _))⟩
  simpa [(isLinearODEEvol_linearODEEvol hA).diag 0] using congrFun
    (eq_zero_of_bounded_isLinearODESol_of_contHyersUlamStableUnique hU
      (isLinearODESol_linearODEEvol_apply hA 0 v) hbdd) 0

/-- Under continuous-time Hyers–Ulam stability on $\mathbb{R}$, bounded continuous forcing on
$[0, \infty)$ yields a $C^1$ solution on $[0, \infty)$ bounded globally by $LM$. -/
theorem exists_bounded_inhomogeneous_Ici_of_contHyersUlam {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {L : ℝ} (hHU : IsContHyersUlamStableWith A L) {z : ℝ → E} (hz : ContinuousOn z (Ici 0))
    {M : ℝ} (hM0 : 0 ≤ M) (hz_bd : ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ M) :
    ∃ x : ℝ → E, ContDiff ℝ 1 x ∧ (∀ t ≥ (0 : ℝ), deriv x t = A t (x t) + z t) ∧
      ∀ t : ℝ, ‖x t‖ ≤ L * M := by
  obtain ⟨x, hx_c1, hx_eq, hx_bd⟩ := exists_bounded_inhomogeneous_of_contHyersUlam hA hHU
    (hz.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0)
    hM0 (fun t ↦ hz_bd (max t 0) (le_max_right t 0))
  exact ⟨x, hx_c1, fun t ht ↦ by simpa [max_eq_left ht] using hx_eq t, hx_bd⟩

/-- Under continuous-time Hyers–Ulam stability on $\mathbb{R}$, bounded continuous forcing on
$(-\infty, 0]$ yields a $C^1$ solution on $(-\infty, 0]$ bounded globally by $LM$. -/
theorem exists_bounded_inhomogeneous_Iic_of_contHyersUlam {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    {L : ℝ} (hHU : IsContHyersUlamStableWith A L) {z : ℝ → E} (hz : ContinuousOn z (Iic 0))
    {M : ℝ} (hM0 : 0 ≤ M) (hz_bd : ∀ t ≤ (0 : ℝ), ‖z t‖ ≤ M) :
    ∃ x : ℝ → E, ContDiff ℝ 1 x ∧ (∀ t ≤ (0 : ℝ), deriv x t = A t (x t) + z t) ∧
      ∀ t : ℝ, ‖x t‖ ≤ L * M := by
  obtain ⟨x, hx_c1, hx_eq, hx_bd⟩ := exists_bounded_inhomogeneous_of_contHyersUlam hA hHU
    (hz.comp_continuous (continuous_id.min continuous_const) fun t ↦ min_le_right t 0)
    hM0 (fun t ↦ hz_bd (min t 0) (min_le_right t 0))
  exact ⟨x, hx_c1, fun t ht ↦ by simpa [min_eq_left ht] using hx_eq t, hx_bd⟩
end InhomogeneousAndSplitting

end Papers.arxiv_2401_04516
