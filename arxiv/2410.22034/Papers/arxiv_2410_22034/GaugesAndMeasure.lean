module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Marks, Dino Rossegger, Theodore
   Slaman, "Hausdorff dimension and countable Borel equivalence relations", arXiv:2410.22034,
   https://arxiv.org/abs/2410.22034, DOI: https://doi.org/10.1090/proc/17496. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.CylinderPremeasure
public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import PaperLib.Topology.Instances.SequenceMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Gauge Functions, Forced Binary Trees, and Frostman Bounds on Cantor Space

This module formalizes the analytic and measure-theoretic preliminaries from Sections 2 and 3 of
Marks, Rossegger, and Slaman, *Hausdorff dimension and countable Borel equivalence relations*:

1. **Metric structure on Cantor space**: installs `PiNat.metricSpace` as a scoped metric space
   instance `instMetricSpaceCantor` on `ℕ → Bool` (whose topology is definitionally the product
   topology, preserving `BorelSpace (ℕ → Bool)`), together with ball-cylinder and diameter APIs.
2. **Gauge functions, higher order, and open-cover Hausdorff measures**: defines `IsGauge`,
   `HigherOrder` ($f \prec g$), and the open-cover gauge measure `openGaugeHausdorffMeasure`
   via `openGaugeDeltaMeasure`, proves `openGaugeHausdorffMeasure_eq_gaugeHausdorffMeasure` on
   any Borel metric space, and establishes measure-zero / positive-measure transfer under
   `HigherOrder`.
3. **Forced binary trees and their uniform branch measure**: defines `forcedTree` ($T_{A, y}$),
   the closed branch space `treeBranches` ($[T_{A, y}]$), the normalized binary premeasure
   `treeWeight`, its Carathéodory–Kolmogorov extension `treeUniformMeasure` ($\mu_{A, y}$),
   and the canonical continuous measurable coding map `branchOf`, proving that the pushforward of
   `cantorUniformMeasure` under `branchOf A y` equals `treeUniformMeasure A y`.
4. **Frostman claim and sparse sets**: proves `frostman_claim`,
   `gaugeHausdorffMeasure_pos_of_sparse`, and `exists_infinite_sparse_set`.
5. **Explicit sublinear logarithmic gauge**: defines `logGauge` ($t \mapsto t (-\log t)$ truncated
   above $e^{-1}$) and proves `isGauge_logGauge`, `higherOrder_logGauge_id`, and
   `higherOrder_rpow_logGauge` for $s < 1$.

## Main declarations

- `instMetricSpaceCantor`, `cantor_ball_eq_cylinder_of_Ioc`, `cantor_ball_two_pow_neg`
- `IsGauge`, `HigherOrder`, `openGaugeDeltaMeasure`, `openGaugeHausdorffMeasure`,
  `openGaugeHausdorffMeasure_eq_gaugeHausdorffMeasure`,
  `gaugeHausdorffMeasure_eq_zero_of_higherOrder`, `gaugeHausdorffMeasure_pos_of_higherOrder`
- `forcedTree`, `treeBranches`, `treeWeight`, `isNormalizedBinaryPremeasure_treeWeight`,
  `treeUniformMeasure`, `treeUniformMeasure_treeBranches`, `branchOf`, `continuous_branchOf`,
  `measurable_branchOf`, `map_branchOf_cantorUniformMeasure`
- `frostman_claim`, `gaugeHausdorffMeasure_pos_of_sparse`, `exists_infinite_sparse_set`
- `logGauge`, `isGauge_logGauge`, `higherOrder_logGauge_id`, `higherOrder_rpow_logGauge`

## Source correspondence

- `main.tex`:
  - Section 2: `instMetricSpaceCantor`, `IsGauge`, `HigherOrder`, `openGaugeHausdorffMeasure`,
    `openGaugeHausdorffMeasure_eq_gaugeHausdorffMeasure`.
  - Section 3: `forcedTree` ($T_{A, y}$), `treeBranches` ($[T_{A, y}]$), `treeUniformMeasure`
    ($\mu_{A, y}$), `branchOf`, `map_branchOf_cantorUniformMeasure`.
  - Section 3, `lem:sparse_measure` & Frostman Claim: `frostman_claim`,
    `gaugeHausdorffMeasure_pos_of_sparse`, `exists_infinite_sparse_set`.
  - Section 3, `thm:bigthm` (gauge repair): `logGauge`, `isGauge_logGauge`,
    `higherOrder_logGauge_id`, `higherOrder_rpow_logGauge`.

## Formalization Notes

- Replaces the divergent candidate $t \mapsto t^{1 - 1/t}$ from the proof of `thm:bigthm` with
  `logGauge` ($t(-\log t)$ truncated above $e^{-1}$); see `Papers/arxiv_2410_22034/Errata.lean` and
  `README.md#formalization-notes`.
-/

open Filter MeasureTheory PiNat Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_22034

@[expose] public section

/-! ### Metric Structure on Cantor Space -/

section CantorMetric

/-- Dyadic ultrametric space structure on Cantor space `ℕ → Bool`, defined via `PiNat.metricSpace`
so that its induced topology is definitionally the product topology. -/
@[instance_reducible]
noncomputable scoped instance instMetricSpaceCantor : MetricSpace (ℕ → Bool) :=
  PiNat.metricSpace

/-- Exact diameter of `wordCylinder w` in Cantor space. -/
@[simp]
theorem cantor_diam_wordCylinder (w : List Bool) :
    Metric.diam (PiNat.wordCylinder w) = (1 / 2 : ℝ) ^ w.length :=
  PiNat.diam_wordCylinder_piNatMetricSpace w

/-- Exact extended diameter of `wordCylinder w` in Cantor space. -/
@[simp]
theorem cantor_ediam_wordCylinder (w : List Bool) :
    Metric.ediam (PiNat.wordCylinder w) = (2⁻¹ : ℝ≥0∞) ^ w.length :=
  PiNat.ediam_wordCylinder_piNatMetricSpace w

/-- Exact diameter of `PiNat.cylinder x n` in Cantor space. -/
@[simp]
theorem cantor_diam_cylinder (x : ℕ → Bool) (n : ℕ) :
    Metric.diam (PiNat.cylinder x n) = (1 / 2 : ℝ) ^ n :=
  PiNat.diam_cylinder_piNatMetricSpace x n

/-- Exact extended diameter of `PiNat.cylinder x n` in Cantor space. -/
@[simp]
theorem cantor_ediam_cylinder (x : ℕ → Bool) (n : ℕ) :
    Metric.ediam (PiNat.cylinder x n) = (2⁻¹ : ℝ≥0∞) ^ n :=
  PiNat.ediam_cylinder_piNatMetricSpace x n

/-- On Cantor space, any open ball of radius `r ∈ ((1 / 2) ^ (n + 1), (1 / 2) ^ n]` equals
`PiNat.cylinder x (n + 1)`. -/
theorem cantor_ball_eq_cylinder_of_Ioc {x : ℕ → Bool} {n : ℕ} {r : ℝ}
    (hr_lo : (1 / 2 : ℝ) ^ (n + 1) < r) (hr_hi : r ≤ (1 / 2 : ℝ) ^ n) :
    Metric.ball x r = PiNat.cylinder x (n + 1) := by
  ext y
  rw [Metric.mem_ball]
  constructor
  · intro hy
    refine PiNat.mem_cylinder_iff_dist_le.mpr ?_
    rcases eq_or_ne y x with rfl | hne
    · rw [dist_self]
      positivity
    · have hlt : dist y x < (1 / 2 : ℝ) ^ n := hy.trans_le hr_hi
      rw [PiNat.dist_eq_of_ne hne] at hlt ⊢
      have hpow : (n : ℕ) < PiNat.firstDiff y x := by
        simpa [one_div, inv_pow, inv_lt_inv₀, pow_lt_pow_iff_right₀, one_lt_two] using hlt
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hpow
  · intro hy
    exact (PiNat.mem_cylinder_iff_dist_le.mp hy).trans_lt hr_lo

/-- On Cantor space, the open ball of radius `(2 ^ n)⁻¹` is `PiNat.cylinder x (n + 1)`. -/
@[simp]
theorem cantor_ball_two_pow_neg (x : ℕ → Bool) (n : ℕ) :
    Metric.ball x (((2 : ℝ) ^ n)⁻¹) = PiNat.cylinder x (n + 1) := by
  simpa [one_div, inv_pow] using cantor_ball_eq_cylinder_of_Ioc
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)) le_rfl

end CantorMetric

/-! ### Gauge Functions, Higher Order, and Open-Cover Hausdorff Measures -/

section GaugesAndHigherOrder

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is a *gauge function* if it is monotone on
$[0, \infty)$, right-continuous at every $x \ge 0$, vanishes at $0$, and is strictly positive on
$(0, \infty)$. -/
def IsGauge (g : ℝ → ℝ) : Prop :=
  MonotoneOn g (Set.Ici 0) ∧
    (∀ x : ℝ, 0 ≤ x → ContinuousWithinAt g (Set.Ici x) x) ∧
    g 0 = 0 ∧
    ∀ t : ℝ, 0 < t → 0 < g t

/-- Definitional unfolding of `IsGauge`. -/
theorem isGauge_def (g : ℝ → ℝ) :
    IsGauge g = (MonotoneOn g (Set.Ici 0) ∧
      (∀ x : ℝ, 0 ≤ x → ContinuousWithinAt g (Set.Ici x) x) ∧
      g 0 = 0 ∧
      ∀ t : ℝ, 0 < t → 0 < g t) :=
  rfl

/-- Equivalence characterizing `IsGauge g`. -/
@[simp, grind =]
theorem isGauge_iff {g : ℝ → ℝ} :
    IsGauge g ↔ MonotoneOn g (Set.Ici 0) ∧
      (∀ x : ℝ, 0 ≤ x → ContinuousWithinAt g (Set.Ici x) x) ∧
      g 0 = 0 ∧
      ∀ t : ℝ, 0 < t → 0 < g t :=
  Iff.rfl

/-- A gauge function is monotone on $[0, \infty)$. -/
theorem IsGauge.monotoneOn {g : ℝ → ℝ} (hg : IsGauge g) : MonotoneOn g (Set.Ici 0) :=
  hg.1

/-- A gauge function is right-continuous at every $x \ge 0$. -/
theorem IsGauge.continuousWithinAt {g : ℝ → ℝ} (hg : IsGauge g) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt g (Set.Ici x) x :=
  hg.2.1 x hx

/-- A gauge function vanishes at $0$. -/
theorem IsGauge.map_zero {g : ℝ → ℝ} (hg : IsGauge g) : g 0 = 0 :=
  hg.2.2.1

/-- A gauge function is strictly positive on $(0, \infty)$. -/
theorem IsGauge.pos {g : ℝ → ℝ} (hg : IsGauge g) {t : ℝ} (ht : 0 < t) : 0 < g t :=
  hg.2.2.2 t ht

/-- A gauge function is nonnegative on $[0, \infty)$. -/
theorem IsGauge.nonneg {g : ℝ → ℝ} (hg : IsGauge g) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact hg.map_zero.symm.le
  · exact (hg.pos ht_pos).le

/-- Right limit of a gauge function at any $x \ge 0$. -/
theorem IsGauge.tendsto_right {g : ℝ → ℝ} (hg : IsGauge g) {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto g (𝓝[>] x) (𝓝 (g x)) :=
  (hg.continuousWithinAt hx).mono_left (nhdsWithin_mono x Ioi_subset_Ici_self)

/-- A gauge function tends to $0$ as $t \to 0^+$. -/
theorem IsGauge.tendsto_zero {g : ℝ → ℝ} (hg : IsGauge g) :
    Filter.Tendsto g (𝓝[>] 0) (𝓝 0) := by
  simpa [hg.map_zero] using hg.tendsto_right le_rfl

/-- The identity map is a gauge function. -/
theorem isGauge_id : IsGauge id :=
  ⟨fun _ _ _ _ hab ↦ hab, fun _ _ ↦ continuous_id.continuousWithinAt, rfl, fun _ ht ↦ ht⟩

/-- Every power map $t \mapsto t^s$ with $s > 0$ is a gauge function. -/
theorem isGauge_rpow {s : ℝ} (hs : 0 < s) : IsGauge (fun t : ℝ ↦ t ^ s) :=
  ⟨fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab hs.le,
    fun _ _ ↦ (Real.continuous_rpow_const hs.le).continuousWithinAt,
    Real.zero_rpow hs.ne',
    fun _ ht ↦ Real.rpow_pos_of_pos ht s⟩

/-- The composition of two gauge functions is a gauge function. -/
theorem IsGauge.comp {f g : ℝ → ℝ} (hf : IsGauge f) (hg : IsGauge g) : IsGauge (f ∘ g) := by
  refine ⟨fun a ha b _ hab ↦ hf.monotoneOn (hg.nonneg ha) (hg.nonneg (ha.trans hab))
      (hg.monotoneOn ha (ha.trans hab) hab), fun x hx ↦ ?_, by simp [hg.map_zero, hf.map_zero],
    fun t ht ↦ hf.pos (hg.pos ht)⟩
  exact (hf.continuousWithinAt (hg.nonneg hx)).comp (hg.continuousWithinAt hx)
    fun y hy ↦ hg.monotoneOn hx (hx.trans hy) hy

/-- Positive constant scalar multiples preserve `IsGauge`. -/
theorem IsGauge.const_mul {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : IsGauge g) :
    IsGauge (fun t : ℝ ↦ c * g t) :=
  ⟨fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (hg.monotoneOn ha hb hab) hc.le,
    fun _ hx ↦ continuousWithinAt_const.mul (hg.continuousWithinAt hx),
    by simp [hg.map_zero], fun _ ht ↦ mul_pos hc (hg.pos ht)⟩

/-- Higher-order relation $f \prec g$: $\lim_{t \to 0^+} g(t) / f(t) = 0$. -/
def HigherOrder (f g : ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ g t / f t) (𝓝[>] 0) (𝓝 0)

/-- Definitional unfolding of `HigherOrder`. -/
theorem higherOrder_def (f g : ℝ → ℝ) :
    HigherOrder f g = Filter.Tendsto (fun t : ℝ ↦ g t / f t) (𝓝[>] 0) (𝓝 0) :=
  rfl

/-- Equivalence characterizing `HigherOrder f g`. -/
@[simp, grind =]
theorem higherOrder_iff {f g : ℝ → ℝ} :
    HigherOrder f g ↔ Filter.Tendsto (fun t : ℝ ↦ g t / f t) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Transitivity of `HigherOrder` when the intermediate function is eventually nonzero on
$\mathcal{N}_>(0)$. -/
theorem HigherOrder.trans {f g h : ℝ → ℝ} (hfg : HigherOrder f g) (hgh : HigherOrder g h)
    (hg_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≠ 0) : HigherOrder f h := by
  have hmul : Filter.Tendsto (fun t : ℝ ↦ (h t / g t) * (g t / f t)) (𝓝[>] 0) (𝓝 (0 * 0)) :=
    hgh.mul hfg
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [hg_ne] with t ht
  exact div_mul_div_cancel₀ ht

/-- Right-composition with a gauge function preserves `HigherOrder`. -/
theorem HigherOrder.comp_isGauge {f g h : ℝ → ℝ} (hh : IsGauge h) (hfg : HigherOrder f g) :
    HigherOrder (f ∘ h) (g ∘ h) := by
  have htend : Filter.Tendsto h (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh.tendsto_zero, eventually_mem_nhdsWithin.mono fun _ ↦ hh.pos⟩
  exact hfg.comp htend

/-- If $f \prec g$ and $f, g$ are eventually positive on $\mathcal{N}_>(0)$, then
$f(t) / g(t) \to +\infty$ as $t \to 0^+$. -/
theorem HigherOrder.tendsto_div_atTop {f g : ℝ → ℝ} (hfg : HigherOrder f g)
    (hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f t ∧ 0 < g t) :
    Filter.Tendsto (fun t : ℝ ↦ f t / g t) (𝓝[>] 0) atTop := by
  have hgt : Filter.Tendsto (fun t : ℝ ↦ g t / f t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hfg, ?_⟩
    filter_upwards [hpos] with t ht
    exact div_pos ht.2 ht.1
  have hinv := tendsto_inv_nhdsGT_zero.comp hgt
  simpa [Function.comp_def, inv_div] using hinv

/-- If $f \prec g$ for gauge functions $f, g$, then $f(t) / g(t) \to +\infty$ as $t \to 0^+$. -/
theorem HigherOrder.tendsto_div_atTop_of_isGauge {f g : ℝ → ℝ} (hf : IsGauge f) (hg : IsGauge g)
    (hfg : HigherOrder f g) :
    Filter.Tendsto (fun t : ℝ ↦ f t / g t) (𝓝[>] 0) atTop :=
  hfg.tendsto_div_atTop <| eventually_mem_nhdsWithin.mono fun _ ht ↦ ⟨hf.pos ht, hg.pos ht⟩

private lemma tendsto_rpow_nhdsGT_zero {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ s) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).tendsto 0).mono_left nhdsWithin_le_nhds
  · exact eventually_mem_nhdsWithin.mono fun _ ht ↦ Real.rpow_pos_of_pos ht s

/-- Equivalence between `HigherOrder g (fun t ↦ t ^ s)` and
`HigherOrder (fun t ↦ g (t ^ (1 / s))) id` for $s > 0$. -/
theorem higherOrder_rpow_iff {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s) :
    HigherOrder g (fun t : ℝ ↦ t ^ s) ↔ HigherOrder (fun t : ℝ ↦ g (t ^ (1 / s))) id := by
  have hinv_pos : 0 < 1 / s := one_div_pos.mpr hs
  constructor
  · intro h
    have hcomp := h.comp (tendsto_rpow_nhdsGT_zero hinv_pos)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_def, id_eq]
    rw [← Real.rpow_mul ht.le, one_div_mul_cancel hs.ne', Real.rpow_one]
  · intro h
    have hcomp := h.comp (tendsto_rpow_nhdsGT_zero hs)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_def, id_eq]
    rw [← Real.rpow_mul ht.le, mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Natural-power specialization of `higherOrder_rpow_iff` for $n > 0$. -/
theorem higherOrder_pow_iff {g : ℝ → ℝ} {n : ℕ} (hn : 0 < n) :
    HigherOrder g (fun t : ℝ ↦ t ^ n) ↔
      HigherOrder (fun t : ℝ ↦ g (t ^ (1 / (n : ℝ)))) id := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heq : (fun t : ℝ ↦ t ^ n) = (fun t : ℝ ↦ t ^ (n : ℝ)) := by
    funext t
    rw [Real.rpow_natCast]
  rw [heq]
  exact higherOrder_rpow_iff hn_pos

/-- Transfer of `HigherOrder g (fun t ↦ t ^ s)` to `HigherOrder (fun t ↦ g (t ^ (1 / s))) id`
for $s > 0$. -/
theorem HigherOrder.comp_rpow_inv {g : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hg : HigherOrder g (fun t : ℝ ↦ t ^ s)) :
    HigherOrder (fun t : ℝ ↦ g (t ^ (1 / s))) id :=
  (higherOrder_rpow_iff hs).mp hg

/-- The $\delta$-approximate open-cover gauge premeasure $H^g_\delta(A)$, defined as the infimum
of $\sum_n g(\mathrm{diam}(U_n))$ over countable open covers $(U_n)$ of $A$ with
$\mathrm{ediam}(U_n) < \delta$. Using extended diameter guards `Metric.diam`'s totalized value
$0$ on unbounded sets. -/
noncomputable def openGaugeDeltaMeasure {X : Type*} [PseudoMetricSpace X]
    (g : ℝ → ℝ) (δ : ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ n, U n) (_ : ∀ n, IsOpen (U n))
    (_ : ∀ n, Metric.ediam (U n) < ENNReal.ofReal δ),
      ∑' n, ENNReal.ofReal (g (Metric.diam (U n)))

/-- Definitional unfolding of `openGaugeDeltaMeasure`. -/
theorem openGaugeDeltaMeasure_def {X : Type*} [PseudoMetricSpace X]
    (g : ℝ → ℝ) (δ : ℝ) (A : Set X) :
    openGaugeDeltaMeasure g δ A =
      ⨅ (U : ℕ → Set X) (_ : A ⊆ ⋃ n, U n) (_ : ∀ n, IsOpen (U n))
        (_ : ∀ n, Metric.ediam (U n) < ENNReal.ofReal δ),
          ∑' n, ENNReal.ofReal (g (Metric.diam (U n))) :=
  rfl

/-- The open-cover gauge Hausdorff outer measure $H^g(A) := \sup_{\delta > 0} H^g_\delta(A)$. -/
noncomputable def openGaugeHausdorffMeasure {X : Type*} [PseudoMetricSpace X]
    (g : ℝ → ℝ) (A : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), openGaugeDeltaMeasure g δ A

/-- Definitional unfolding of `openGaugeHausdorffMeasure`. -/
theorem openGaugeHausdorffMeasure_def {X : Type*} [PseudoMetricSpace X]
    (g : ℝ → ℝ) (A : Set X) :
    openGaugeHausdorffMeasure g A = ⨆ (δ : ℝ) (_ : 0 < δ), openGaugeDeltaMeasure g δ A :=
  rfl

private lemma gaugeWeight_eq_ofReal_diam {X : Type*} [PseudoMetricSpace X] {g : ℝ → ℝ}
    (hg : IsGauge g) {U : Set X} (hfin : Metric.ediam U ≠ ⊤) :
    (⨆ _ : U.Nonempty, gaugeWeight g (Metric.ediam U)) = ENNReal.ofReal (g (Metric.diam U)) := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · simp [hg.map_zero]
  · rw [iSup_pos hne]
    rcases (zero_le : (0 : ℝ≥0∞) ≤ Metric.ediam U).eq_or_lt with hed0 | hed_pos
    · rw [← hed0, gaugeWeight_zero, Metric.diam, ← hed0, ENNReal.toReal_zero, hg.map_zero,
        ENNReal.ofReal_zero]
    · rw [gaugeWeight_eq_ofReal g hed_pos.ne' hfin, Metric.diam]

private lemma tsum_half_pow_succ_mul (ε : ℝ) :
    (∑' n : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))) = ENNReal.ofReal ε := by
  by_cases hε : 0 ≤ ε
  · have hsum : Summable (fun n : ℕ ↦ ε * (1 / 2 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_two.mul_left (1 / 2 : ℝ)).mul_left ε).congr fun n ↦ by
        simp [pow_succ']
    have hval : (∑' n : ℕ, ε * (1 / 2 : ℝ) ^ (n + 1)) = ε := by
      have hgeom : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
        calc
          (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) =
              ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
            congr 1 with n; ring
          _ = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
          _ = (1 / 2 : ℝ) * 2 := by rw [tsum_geometric_two]
          _ = 1 := by norm_num
      calc
        (∑' n : ℕ, ε * (1 / 2 : ℝ) ^ (n + 1)) = ε * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
          tsum_mul_left
        _ = ε * 1 := by rw [hgeom]
        _ = ε := mul_one ε
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum, hval]
  · have hε_le : ε ≤ 0 := le_of_not_ge hε
    have hzero : ∀ n : ℕ, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) = 0 := fun n ↦
      ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hε_le (by positivity))
    simp_rw [hzero]
    simp [ENNReal.ofReal_eq_zero.mpr hε_le]

/-- Equivalence between the open-cover gauge measure `openGaugeHausdorffMeasure` and the
Carathéodory–Hausdorff gauge measure `gaugeHausdorffMeasure` for any gauge function `g` on a
Borel metric space `X`. -/
theorem openGaugeHausdorffMeasure_eq_gaugeHausdorffMeasure {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {g : ℝ → ℝ} (hg : IsGauge g) (A : Set X) :
    openGaugeHausdorffMeasure g A = gaugeHausdorffMeasure g A := by
  refine le_antisymm ?_ ?_
  · rw [openGaugeHausdorffMeasure_def]
    refine iSup₂_le fun δ hδ ↦ ?_
    have hadd : ∀ ε : ℝ, 0 < ε → openGaugeDeltaMeasure g δ A ≤
        gaugeHausdorffMeasure g A + ENNReal.ofReal ε := fun ε hε ↦ by
      have hhalf_pos : 0 < δ / 2 := half_pos hδ
      have hle_mk :
          ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤
              ENNReal.ofReal (δ / 2)),
            ∑' n, ⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n)) ≤
          gaugeHausdorffMeasure g A := by
        rw [gaugeHausdorffMeasure_apply]
        exact le_iSup₂_of_le (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr hhalf_pos) le_rfl
      have hsum_iInf : openGaugeDeltaMeasure g δ A ≤
          (⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤
              ENNReal.ofReal (δ / 2)),
            ∑' n, ⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n))) +
          ENNReal.ofReal ε := by
        rw [ENNReal.iInf_add]
        refine le_iInf fun t ↦ ?_
        rw [ENNReal.iInf_add]
        refine le_iInf fun hAt ↦ ?_
        rw [ENNReal.iInf_add]
        refine le_iInf fun ht_diam ↦ ?_
        have hη : ∀ n : ℕ, ∃ η : ℝ, 0 < η ∧ 2 * η < δ / 2 ∧
            g (Metric.diam (t n) + 2 * η) ≤
              g (Metric.diam (t n)) + ε * (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
          have htend := hg.tendsto_right (Metric.diam_nonneg (s := t n))
          have hεn : 0 < ε * (1 / 2 : ℝ) ^ (n + 1) := by positivity
          obtain ⟨θ, hθ_gt, hθ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
            (htend.eventually (gt_mem_nhds (lt_add_of_pos_right _ hεn)))
          have hθ_pos : 0 < θ - Metric.diam (t n) := sub_pos.mpr hθ_gt
          let η₀ : ℝ := min (δ / 8) ((θ - Metric.diam (t n)) / 3)
          have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
          refine ⟨η₀, hη₀_pos, ?_, ?_⟩
          · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two).trans_lt (by linarith)
          · have hη₀_le : η₀ ≤ (θ - Metric.diam (t n)) / 3 := min_le_right _ _
            have hmem : Metric.diam (t n) + 2 * η₀ ∈ Set.Ioo (Metric.diam (t n)) θ :=
              ⟨lt_add_of_pos_right _ (mul_pos zero_lt_two hη₀_pos), by linarith⟩
            exact (hθ hmem).le
        choose η hη_pos hη_lt hη_g using hη
        let U : ℕ → Set X := fun n ↦ ⋃ x ∈ t n, Metric.ball x (η n)
        have hAU : A ⊆ ⋃ n, U n := hAt.trans (iUnion_mono fun n x hx ↦
          mem_biUnion hx (Metric.mem_ball_self (hη_pos n)))
        have hU_open : ∀ n, IsOpen (U n) := fun n ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
        have hU_ediam_le : ∀ n, Metric.ediam (U n) ≤
            ENNReal.ofReal (Metric.diam (t n) + 2 * η n) := fun n ↦ by
          refine Metric.ediam_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
          simp only [U, mem_iUnion, exists_prop] at hy₁ hy₂
          obtain ⟨x₁, hx₁, hy₁_ball⟩ := hy₁
          obtain ⟨x₂, hx₂, hy₂_ball⟩ := hy₂
          have hed1 : edist y₁ x₁ ≤ ENNReal.ofReal (η n) :=
            (edist_dist y₁ x₁ ▸ ENNReal.ofReal_lt_ofReal_iff (hη_pos n) |>.mpr
              (Metric.mem_ball.mp hy₁_ball)).le
          have hed2 : edist x₂ y₂ ≤ ENNReal.ofReal (η n) := by
            rw [edist_comm]
            exact (edist_dist y₂ x₂ ▸ ENNReal.ofReal_lt_ofReal_iff (hη_pos n) |>.mpr
              (Metric.mem_ball.mp hy₂_ball)).le
          have hed12 : edist x₁ x₂ ≤ ENNReal.ofReal (Metric.diam (t n)) := by
            have hfin : Metric.ediam (t n) ≠ ⊤ :=
              ((ht_diam n).trans_lt ENNReal.ofReal_lt_top).ne
            exact (Metric.edist_le_ediam_of_mem hx₁ hx₂).trans_eq
              (by rw [Metric.diam, ENNReal.ofReal_toReal hfin])
          calc
            edist y₁ y₂ ≤ edist y₁ x₁ + edist x₁ x₂ + edist x₂ y₂ := edist_triangle4 _ _ _ _
            _ ≤ ENNReal.ofReal (η n) + ENNReal.ofReal (Metric.diam (t n)) +
                ENNReal.ofReal (η n) :=
              add_le_add (add_le_add hed1 hed12) hed2
            _ = ENNReal.ofReal (Metric.diam (t n) + 2 * η n) := by
              rw [← ENNReal.ofReal_add (hη_pos n).le Metric.diam_nonneg,
                ← ENNReal.ofReal_add (add_nonneg (hη_pos n).le Metric.diam_nonneg)
                  (hη_pos n).le]
              ring_nf
        have hU_ediam : ∀ n, Metric.ediam (U n) < ENNReal.ofReal δ := fun n ↦ by
          have hdn : Metric.diam (t n) ≤ δ / 2 :=
            ENNReal.toReal_le_of_le_ofReal hhalf_pos.le (ht_diam n)
          refine (hU_ediam_le n).trans_lt ?_
          exact (ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith [hη_lt n])
        rw [openGaugeDeltaMeasure_def]
        refine iInf_le_of_le U <| iInf_le_of_le hAU <| iInf_le_of_le hU_open <|
          iInf_le_of_le hU_ediam ?_
        have hterm : ∀ n, ENNReal.ofReal (g (Metric.diam (U n))) ≤
            (⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n))) +
              ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := fun n ↦ by
          have hfin_t : Metric.ediam (t n) ≠ ⊤ :=
            ((ht_diam n).trans_lt ENNReal.ofReal_lt_top).ne
          have h2η_nn : 0 ≤ 2 * η n := mul_nonneg zero_le_two (hη_pos n).le
          have hdiam_U_le : Metric.diam (U n) ≤ Metric.diam (t n) + 2 * η n :=
            ENNReal.toReal_le_of_le_ofReal (add_nonneg Metric.diam_nonneg h2η_nn)
              (hU_ediam_le n)
          have hg_U : g (Metric.diam (U n)) ≤
              g (Metric.diam (t n)) + ε * (1 / 2 : ℝ) ^ (n + 1) :=
            (hg.monotoneOn Metric.diam_nonneg (add_nonneg Metric.diam_nonneg h2η_nn)
              hdiam_U_le).trans (hη_g n)
          rw [gaugeWeight_eq_ofReal_diam hg hfin_t]
          exact (ENNReal.ofReal_le_ofReal hg_U).trans ENNReal.ofReal_add_le
        calc
          ∑' n, ENNReal.ofReal (g (Metric.diam (U n))) ≤
              ∑' n, ((⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n))) +
                ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1))) := tsum_le_tsum hterm
          _ = (∑' n, ⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n))) +
                ∑' n, ENNReal.ofReal (ε * (1 / 2 : ℝ) ^ (n + 1)) := tsum_add
          _ = (∑' n, ⨆ _ : (t n).Nonempty, gaugeWeight g (Metric.ediam (t n))) +
                ENNReal.ofReal ε := by rw [tsum_half_pow_succ_mul ε]
      exact hsum_iInf.trans (add_le_add_left hle_mk (ENNReal.ofReal ε))
    have htend : Filter.Tendsto
        (fun n : ℕ ↦ gaugeHausdorffMeasure g A + ENNReal.ofReal (((n : ℝ) + 1)⁻¹))
        atTop (𝓝 (gaugeHausdorffMeasure g A + 0)) := by
      refine tendsto_const_nhds.add ?_
      simpa using ENNReal.tendsto_ofReal
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at htend
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
      (Eventually.of_forall fun n ↦ hadd _ (by positivity))
  · rw [gaugeHausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ ?_
    obtain ⟨δ, -, hδ_pos, hδ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hr
    have hδ : 0 < δ := ENNReal.ofReal_pos.mp hδ_pos
    refine le_trans ?_ (le_iSup₂ δ hδ)
    rw [openGaugeDeltaMeasure_def]
    refine le_iInf₂ fun U hAU ↦ le_iInf₂ fun _ hU_ediam ↦ ?_
    refine iInf_le_of_le U <| iInf_le_of_le hAU <| iInf_le_of_le ?_ ?_
    · exact fun n ↦ (hU_ediam n).le.trans hδ_lt.le
    · refine le_of_eq (tsum_congr fun n ↦ ?_)
      have hfin : Metric.ediam (U n) ≠ ⊤ := ((hU_ediam n).trans ENNReal.ofReal_lt_top).ne
      exact gaugeWeight_eq_ofReal_diam hg hfin

/-- If $f \prec g$ with `IsGauge f`, then any set of finite $\mathcal{H}^f$-measure has
$\mathcal{H}^g$-measure zero. -/
theorem gaugeHausdorffMeasure_eq_zero_of_higherOrder {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f g : ℝ → ℝ} (hf : IsGauge f)
    (hfg : HigherOrder f g) {s : Set X} (hs : gaugeHausdorffMeasure f s < ⊤) :
    gaugeHausdorffMeasure g s = 0 :=
  gaugeHausdorffMeasure_eq_zero_of_tendsto_div_zero
    (eventually_mem_nhdsWithin.mono fun _ ht ↦ hf.pos ht) hfg hs

/-- If $f \prec g$ with `IsGauge f`, then any set of positive $\mathcal{H}^g$-measure has infinite
$\mathcal{H}^f$-measure. -/
theorem gaugeHausdorffMeasure_eq_top_of_higherOrder {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f g : ℝ → ℝ} (hf : IsGauge f)
    (hfg : HigherOrder f g) {s : Set X} (hs : 0 < gaugeHausdorffMeasure g s) :
    gaugeHausdorffMeasure f s = ⊤ := by
  by_contra hne
  exact hs.ne' (gaugeHausdorffMeasure_eq_zero_of_higherOrder hf hfg (lt_top_iff_ne_top.mpr hne))

/-- If $f \prec g$ with `IsGauge f`, then positive $\mathcal{H}^g$-measure implies positive
$\mathcal{H}^f$-measure. -/
theorem gaugeHausdorffMeasure_pos_of_higherOrder {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f g : ℝ → ℝ} (hf : IsGauge f)
    (hfg : HigherOrder f g) {s : Set X} (hs : 0 < gaugeHausdorffMeasure g s) :
    0 < gaugeHausdorffMeasure f s := by
  rw [gaugeHausdorffMeasure_eq_top_of_higherOrder hf hfg hs]
  exact ENNReal.zero_lt_top

end GaugesAndHigherOrder

/-! ### Forced Trees, Branch Spaces, and Uniform Measures -/

section ForcedTrees

/-- The forced binary tree $T_{A, y} \subseteq 2^{<\omega}$ determined by a set of forced levels
$A \subseteq \mathbb{N}$ and a selector $y : 2^{<\omega} \to 2$. -/
def forcedTree (A : Set ℕ) (y : List Bool → Bool) : Set (List Bool) :=
  {t : List Bool | ∀ (n : ℕ) (hn : n < t.length), n ∈ A → t[n] = y (t.take n)}

/-- Definitional unfolding of `forcedTree`. -/
theorem forcedTree_def (A : Set ℕ) (y : List Bool → Bool) :
    forcedTree A y =
      {t : List Bool | ∀ (n : ℕ) (hn : n < t.length), n ∈ A → t[n] = y (t.take n)} :=
  rfl

/-- Characterization of membership in `forcedTree A y`. -/
@[simp, grind =]
theorem mem_forcedTree_iff {A : Set ℕ} {y : List Bool → Bool} {t : List Bool} :
    t ∈ forcedTree A y ↔ ∀ (n : ℕ) (hn : n < t.length), n ∈ A → t[n] = y (t.take n) :=
  Iff.rfl

/-- The empty word always belongs to `forcedTree A y`. -/
theorem nil_mem_forcedTree (A : Set ℕ) (y : List Bool → Bool) : [] ∈ forcedTree A y := by
  simp [mem_forcedTree_iff]

/-- `forcedTree A y` is downward closed under prefixes. -/
theorem isPrefix_mem_forcedTree {A : Set ℕ} {y : List Bool → Bool} {s t : List Bool}
    (hst : s <+: t) (ht : t ∈ forcedTree A y) : s ∈ forcedTree A y := by
  intro n hn hnA
  have hnt : n < t.length := hn.trans_le hst.length_le
  have hs_take : s.take n = t.take n := by
    rw [List.prefix_iff_eq_take.mp hst, List.take_take, min_eq_left hn.le]
  rw [hst.getElem hn, hs_take]
  exact ht n hnt hnA

/-- One-step extension characterization for `forcedTree A y`. -/
theorem append_singleton_mem_forcedTree_iff {A : Set ℕ} {y : List Bool → Bool}
    {t : List Bool} {b : Bool} :
    t ++ [b] ∈ forcedTree A y ↔ t ∈ forcedTree A y ∧ (t.length ∈ A → b = y t) := by
  constructor
  · intro h
    refine ⟨isPrefix_mem_forcedTree (List.prefix_append t [b]) h, fun hlen ↦ ?_⟩
    have hspec := h t.length (by simp) hlen
    simpa [List.take_left] using hspec
  · rintro ⟨ht, hb⟩ n hn hnA
    rw [List.length_append, List.length_singleton] at hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn_lt | rfl
    · rw [List.getElem_append_left hn_lt, List.take_append_of_le_length hn_lt.le]
      exact ht n hn_lt hnA
    · simpa [List.take_left] using hb hnA

/-- The set of infinite branches $[T_{A, y}] \subseteq 2^\omega$ of the forced tree $T_{A, y}$. -/
def treeBranches (A : Set ℕ) (y : List Bool → Bool) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | ∀ n : ℕ, n ∈ A → x n = y (PiNat.res x n).reverse}

/-- Definitional unfolding of `treeBranches`. -/
theorem treeBranches_def (A : Set ℕ) (y : List Bool → Bool) :
    treeBranches A y = {x : ℕ → Bool | ∀ n : ℕ, n ∈ A → x n = y (PiNat.res x n).reverse} :=
  rfl

/-- Characterization of membership in `treeBranches A y`. -/
@[simp, grind =]
theorem mem_treeBranches_iff {A : Set ℕ} {y : List Bool → Bool} {x : ℕ → Bool} :
    x ∈ treeBranches A y ↔ ∀ n : ℕ, n ∈ A → x n = y (PiNat.res x n).reverse :=
  Iff.rfl

/-- Characterization of membership in `treeBranches A y` using `List.ofFn`. -/
theorem mem_treeBranches_iff_ofFn {A : Set ℕ} {y : List Bool → Bool} {x : ℕ → Bool} :
    x ∈ treeBranches A y ↔ ∀ n : ℕ, n ∈ A → x n = y (List.ofFn fun i : Fin n ↦ x i) := by
  simp [mem_treeBranches_iff, PiNat.reverse_res]

/-- A point lies in `[T_{A, y}]` if and only if every finite prefix lies in `T_{A, y}`. -/
theorem mem_treeBranches_iff_res_mem {A : Set ℕ} {y : List Bool → Bool} {x : ℕ → Bool} :
    x ∈ treeBranches A y ↔ ∀ n : ℕ, (PiNat.res x n).reverse ∈ forcedTree A y := by
  constructor
  · intro hx n k hk hkA
    have hkn : k < n := by simpa using hk
    have htake : (PiNat.res x n).reverse.take k = (PiNat.res x k).reverse := by
      rw [PiNat.reverse_res, PiNat.reverse_res]
      refine List.ext_getElem (by simp [hkn.le]) fun j hj₁ hj₂ ↦ ?_
      simp [List.getElem_take]
    rw [htake]
    have hx' : x k = y (PiNat.res x k).reverse := hx k hkA
    simpa [PiNat.reverse_res] using hx'
  · intro hx n hnA
    have hspec := hx (n + 1) n (by simp) hnA
    have htake : (PiNat.res x (n + 1)).reverse.take n = (PiNat.res x n).reverse := by
      rw [PiNat.reverse_res, PiNat.reverse_res]
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    rw [htake] at hspec
    simpa [PiNat.reverse_res] using hspec

/-- `[T_{A, y}]` is closed in Cantor space `ℕ → Bool`. -/
theorem isClosed_treeBranches (A : Set ℕ) (y : List Bool → Bool) :
    IsClosed (treeBranches A y) := by
  rw [show treeBranches A y = ⋂ n : ℕ, {x : ℕ → Bool | n ∈ A → x n = y (PiNat.res x n).reverse}
    by ext x; simp]
  refine isClosed_iInter fun n ↦ ?_
  by_cases hnA : n ∈ A
  · simp only [hnA, true_implies]
    let f : (ℕ → Bool) → Bool := fun x ↦ decide (x n = y (PiNat.res x n).reverse)
    have hf_loc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ by
      filter_upwards [(PiNat.isOpen_cylinder (fun _ ↦ Bool) x (n + 1)).mem_nhds
        (PiNat.self_mem_cylinder x (n + 1))] with z hz
      have hzn : z n = x n := PiNat.mem_cylinder_iff.mp hz n (Nat.lt_succ_self n)
      have hz_res : PiNat.res z n = PiNat.res x n := PiNat.res_eq_res.mpr fun m hm ↦
        PiNat.mem_cylinder_iff.mp hz m (hm.trans (Nat.lt_succ_self n))
      simp [f, hzn, hz_res]
    have heq : {x : ℕ → Bool | x n = y (PiNat.res x n).reverse} = f ⁻¹' {true} := by
      ext x
      simp [f]
    rw [heq]
    exact (isClosed_discrete ({true} : Set Bool)).preimage hf_loc.continuous
  · simp [hnA]

/-- `[T_{A, y}]` is compact in Cantor space `ℕ → Bool`. -/
theorem isCompact_treeBranches (A : Set ℕ) (y : List Bool → Bool) :
    IsCompact (treeBranches A y) :=
  (isClosed_treeBranches A y).isCompact

/-- `[T_{A, y}]` is Borel measurable in Cantor space `ℕ → Bool`. -/
@[measurability]
theorem measurableSet_treeBranches (A : Set ℕ) (y : List Bool → Bool) :
    MeasurableSet (treeBranches A y) :=
  (isClosed_treeBranches A y).measurableSet

/-- Premeasure weight on finite binary words inducing the uniform measure on `[T_{A, y}]`. -/
noncomputable def treeWeight (A : Set ℕ) (y : List Bool → Bool) (t : List Bool) : ℝ≥0 := by
  classical
  exact if t ∈ forcedTree A y
    then (2⁻¹ : ℝ≥0) ^ (t.length - ((Finset.range t.length).filter (· ∈ A)).card)
    else 0

/-- Definitional unfolding of `treeWeight`. -/
theorem treeWeight_def (A : Set ℕ) (y : List Bool → Bool) (t : List Bool) :
    treeWeight A y t = by
      classical
      exact if t ∈ forcedTree A y
        then (2⁻¹ : ℝ≥0) ^ (t.length - ((Finset.range t.length).filter (· ∈ A)).card)
        else 0 :=
  rfl

/-- `treeWeight A y` assigns weight `1` to the empty word `[]`. -/
@[simp]
theorem treeWeight_nil (A : Set ℕ) (y : List Bool → Bool) : treeWeight A y [] = 1 := by
  classical
  simp [treeWeight_def]

/-- Evaluation of `treeWeight A y` on words in `forcedTree A y`. -/
theorem treeWeight_of_mem {A : Set ℕ} {y : List Bool → Bool} {t : List Bool}
    (ht : t ∈ forcedTree A y) :
    treeWeight A y t =
      (2⁻¹ : ℝ≥0) ^ (t.length - (@Finset.filter ℕ (· ∈ A) (Classical.decPred _)
        (Finset.range t.length)).card) := by
  classical
  simp [treeWeight_def, ht]

/-- `treeWeight A y` vanishes off `forcedTree A y`. -/
theorem treeWeight_of_notMem {A : Set ℕ} {y : List Bool → Bool} {t : List Bool}
    (ht : t ∉ forcedTree A y) : treeWeight A y t = 0 := by
  classical
  simp [treeWeight_def, ht]

private lemma filter_range_succ_card (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    ((Finset.range (n + 1)).filter (· ∈ A)).card =
      ((Finset.range n).filter (· ∈ A)).card + if n ∈ A then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

/-- `treeWeight A y` is a normalized binary cylinder premeasure. -/
theorem isNormalizedBinaryPremeasure_treeWeight (A : Set ℕ) (y : List Bool → Bool) :
    IsNormalizedBinaryPremeasure (treeWeight A y) := by
  classical
  refine ⟨treeWeight_nil A y, fun u ↦ ?_⟩
  by_cases hu : u ∈ forcedTree A y
  · have hfalse : (u ++ [false]) ∈ forcedTree A y ↔ (u.length ∈ A → false = y u) := by
      rw [append_singleton_mem_forcedTree_iff]
      simp [hu]
    have htrue : (u ++ [true]) ∈ forcedTree A y ↔ (u.length ∈ A → true = y u) := by
      rw [append_singleton_mem_forcedTree_iff]
      simp [hu]
    have hcard_le : ((Finset.range u.length).filter (· ∈ A)).card ≤ u.length :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range u.length)
    by_cases hlenA : u.length ∈ A
    · have hcard_succ : ((Finset.range (u.length + 1)).filter (· ∈ A)).card =
          ((Finset.range u.length).filter (· ∈ A)).card + 1 := by
        rw [filter_range_succ_card A u.length, ite_eq_left hlenA]
      cases hy : y u
      · have hm0 : u ++ [false] ∈ forcedTree A y := hfalse.mpr fun _ ↦ hy.symm
        have hm1 : u ++ [true] ∉ forcedTree A y := fun h ↦ by
          have := (htrue.mp h) hlenA
          simp [hy] at this
        rw [treeWeight_of_mem hu, treeWeight_of_mem hm0, treeWeight_of_notMem hm1, add_zero]
        congr 1
        simp only [List.length_append, List.length_singleton, hcard_succ]
        omega
      · have hm0 : u ++ [false] ∉ forcedTree A y := fun h ↦ by
          have := (hfalse.mp h) hlenA
          simp [hy] at this
        have hm1 : u ++ [true] ∈ forcedTree A y := htrue.mpr fun _ ↦ hy.symm
        rw [treeWeight_of_mem hu, treeWeight_of_notMem hm0, treeWeight_of_mem hm1, zero_add]
        congr 1
        simp only [List.length_append, List.length_singleton, hcard_succ]
        omega
    · have hm0 : u ++ [false] ∈ forcedTree A y := hfalse.mpr fun h ↦ (hlenA h).elim
      have hm1 : u ++ [true] ∈ forcedTree A y := htrue.mpr fun h ↦ (hlenA h).elim
      have hcard_succ : ((Finset.range (u.length + 1)).filter (· ∈ A)).card =
          ((Finset.range u.length).filter (· ∈ A)).card := by
        rw [filter_range_succ_card A u.length, ite_eq_right hlenA, add_zero]
      have hsub : u.length + 1 - ((Finset.range u.length).filter (· ∈ A)).card =
          (u.length - ((Finset.range u.length).filter (· ∈ A)).card) + 1 := by
        omega
      rw [treeWeight_of_mem hu, treeWeight_of_mem hm0, treeWeight_of_mem hm1]
      simp only [List.length_append, List.length_singleton, hcard_succ]
      rw [hsub, pow_succ, ← mul_add]
      norm_num
  · have hm0 : u ++ [false] ∉ forcedTree A y := fun h ↦
      hu (append_singleton_mem_forcedTree_iff.mp h).1
    have hm1 : u ++ [true] ∉ forcedTree A y := fun h ↦
      hu (append_singleton_mem_forcedTree_iff.mp h).1
    rw [treeWeight_of_notMem hu, treeWeight_of_notMem hm0, treeWeight_of_notMem hm1, add_zero]

/-- The uniform Borel probability measure $\mu_{A, y}$ supported on $[T_{A, y}]$. -/
noncomputable def treeUniformMeasure (A : Set ℕ) (y : List Bool → Bool) : Measure (ℕ → Bool) :=
  cylinderPremeasure (treeWeight A y)
    (isNormalizedBinaryPremeasure_treeWeight A y).isCylinderPremeasure

/-- Definitional unfolding of `treeUniformMeasure`. -/
theorem treeUniformMeasure_def (A : Set ℕ) (y : List Bool → Bool) :
    treeUniformMeasure A y =
      cylinderPremeasure (treeWeight A y)
        (isNormalizedBinaryPremeasure_treeWeight A y).isCylinderPremeasure :=
  rfl

/-- `treeUniformMeasure A y` is a Borel probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureTreeUniformMeasure (A : Set ℕ) (y : List Bool → Bool) :
    IsProbabilityMeasure (treeUniformMeasure A y) := by
  refine ⟨?_⟩
  rw [treeUniformMeasure_def, ← wordCylinder_nil, cylinderPremeasure_wordCylinder, treeWeight_nil,
    ENNReal.coe_one]

/-- Evaluation of `treeUniformMeasure A y` on any `wordCylinder σ`. -/
@[simp, grind =]
theorem treeUniformMeasure_wordCylinder (A : Set ℕ) (y : List Bool → Bool) (σ : List Bool) :
    treeUniformMeasure A y (PiNat.wordCylinder σ) = (treeWeight A y σ : ℝ≥0∞) := by
  rw [treeUniformMeasure_def, cylinderPremeasure_wordCylinder]

/-- Evaluation of `treeUniformMeasure A y` on any cylinder `PiNat.cylinder x n`. -/
@[simp, grind =]
theorem treeUniformMeasure_cylinder (A : Set ℕ) (y : List Bool → Bool) (x : ℕ → Bool) (n : ℕ) :
    treeUniformMeasure A y (PiNat.cylinder x n) =
      (treeWeight A y (PiNat.res x n).reverse : ℝ≥0∞) := by
  rw [← PiNat.wordCylinder_reverse_res, treeUniformMeasure_wordCylinder]

/-- For a branch $x \in [T_{A, y}]$, $\mu_{A, y}([x \upharpoonright n]) = 2^{-n + |A \cap n|}$. -/
theorem treeUniformMeasure_cylinder_of_mem {A : Set ℕ} {y : List Bool → Bool} {x : ℕ → Bool}
    (hx : x ∈ treeBranches A y) (n : ℕ) :
    treeUniformMeasure A y (PiNat.cylinder x n) =
      (2⁻¹ : ℝ≥0∞) ^ (n - (@Finset.filter ℕ (· ∈ A) (Classical.decPred _)
        (Finset.range n)).card) := by
  classical
  have hres : (PiNat.res x n).reverse ∈ forcedTree A y :=
    mem_treeBranches_iff_res_mem.mp hx n
  rw [treeUniformMeasure_cylinder, treeWeight_of_mem hres, List.length_reverse, PiNat.res_length]
  push_cast
  rfl

/-- `treeUniformMeasure A y` assigns full measure `1` to `[T_{A, y}]`. -/
@[simp]
theorem treeUniformMeasure_treeBranches (A : Set ℕ) (y : List Bool → Bool) :
    treeUniformMeasure A y (treeBranches A y) = 1 := by
  classical
  let S : ℕ → Set (ℕ → Bool) := fun n ↦ {x : ℕ → Bool | (PiNat.res x n).reverse ∈ forcedTree A y}
  have hcompl : (treeBranches A y)ᶜ = ⋃ n : ℕ, (S n)ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_treeBranches_iff_res_mem, not_forall, mem_iUnion, S,
      mem_ofPred_eq]
  have hnull_n : ∀ n : ℕ, treeUniformMeasure A y (S n)ᶜ = 0 := fun n ↦ by
    have hsub : (S n)ᶜ ⊆
        ⋃ (v : List.Vector Bool n) (_ : v.toList ∉ forcedTree A y),
          PiNat.wordCylinder v.toList := fun x hx ↦ by
      simp only [S, mem_compl_iff, mem_ofPred_eq] at hx
      let v : List.Vector Bool n := ⟨(PiNat.res x n).reverse, by simp⟩
      refine mem_iUnion₂.mpr ⟨v, hx, ?_⟩
      change x ∈ PiNat.wordCylinder (PiNat.res x n).reverse
      rw [PiNat.wordCylinder_reverse_res]
      exact PiNat.self_mem_cylinder x n
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun v ↦ measure_iUnion_null fun hv ↦ ?_
    rw [treeUniformMeasure_wordCylinder, treeWeight_of_notMem hv, ENNReal.coe_zero]
  have hcompl_null : treeUniformMeasure A y (treeBranches A y)ᶜ = 0 := by
    rw [hcompl]
    exact measure_iUnion_null hnull_n
  exact (prob_compl_eq_zero_iff (measurableSet_treeBranches A y)).mp hcompl_null

/-- Canonical coding map sending `(A, y, z)` to the unique branch in `[T_{A, y}]` matching `z` at
all non-forced coordinates `n ∉ A`. -/
noncomputable def branchOf (A : Set ℕ) (y : List Bool → Bool) (z : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.strongRecOn n fun k ih ↦ by
    classical
    exact if k ∈ A then y (List.ofFn fun i : Fin k ↦ ih i.1 i.2) else z k

private lemma branchOf_step (A : Set ℕ) (y : List Bool → Bool) (z : ℕ → Bool) (n : ℕ) :
    branchOf A y z n =
      by classical exact
        if n ∈ A then y (List.ofFn fun i : Fin n ↦ branchOf A y z i.1) else z n := by
  classical
  exact Nat.strongRecOn_eq
    (fun k ih ↦ if k ∈ A then y (List.ofFn fun i : Fin k ↦ ih i.1 i.2) else z k) n

/-- Evaluation of `branchOf A y z n` at a forced coordinate `n ∈ A`. -/
theorem branchOf_apply_mem {A : Set ℕ} (y : List Bool → Bool) (z : ℕ → Bool) {n : ℕ}
    (hn : n ∈ A) :
    branchOf A y z n = y (List.ofFn fun i : Fin n ↦ branchOf A y z i.1) := by
  classical
  simpa [hn] using branchOf_step A y z n

/-- Evaluation of `branchOf A y z n` at an unforced coordinate `n ∉ A`. -/
theorem branchOf_apply_notMem {A : Set ℕ} (y : List Bool → Bool) (z : ℕ → Bool) {n : ℕ}
    (hn : n ∉ A) : branchOf A y z n = z n := by
  classical
  simpa [hn] using branchOf_step A y z n

/-- At a forced coordinate `n ∈ A`, `branchOf A y z n = y (PiNat.res (branchOf A y z) n).reverse`.
-/
theorem branchOf_apply_res {A : Set ℕ} (y : List Bool → Bool) (z : ℕ → Bool) {n : ℕ}
    (hn : n ∈ A) :
    branchOf A y z n = y (PiNat.res (branchOf A y z) n).reverse := by
  rw [branchOf_apply_mem y z hn, PiNat.reverse_res]

/-- Every output of `branchOf A y` lies in `[T_{A, y}]`. -/
theorem branchOf_mem_treeBranches (A : Set ℕ) (y : List Bool → Bool) (z : ℕ → Bool) :
    branchOf A y z ∈ treeBranches A y := fun _ hn ↦
  branchOf_apply_res y z hn

/-- `branchOf A y` restricts to the identity on `[T_{A, y}]`. -/
theorem branchOf_eq_of_mem_treeBranches {A : Set ℕ} {y : List Bool → Bool} {x : ℕ → Bool}
    (hx : x ∈ treeBranches A y) : branchOf A y x = x := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ A
    · rw [branchOf_apply_mem y x hn, hx n hn, PiNat.reverse_res]
      congr 1
      refine List.ofFn_inj.mpr (funext fun i ↦ ih i.1 i.2)
    · exact branchOf_apply_notMem y x hn

private lemma branchOf_coord_continuous (A : Set ℕ) (n : ℕ) :
    Continuous (fun p : (List Bool → Bool) × (ℕ → Bool) ↦ branchOf A p.1 p.2 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ∈ A
    · have hfn : (fun p : (List Bool → Bool) × (ℕ → Bool) ↦ branchOf A p.1 p.2 n) =
          fun p ↦ p.1 (List.ofFn fun i : Fin n ↦ branchOf A p.1 p.2 i.1) := by
        ext p
        exact branchOf_apply_mem p.1 p.2 hn
      rw [hfn]
      refine IsLocallyConstant.continuous <| (IsLocallyConstant.iff_eventually_eq _).2 fun p₀ ↦ ?_
      let U₁ : Set (List Bool → Bool) :=
        ⋂ w : List.Vector Bool n, (fun y : List Bool → Bool ↦ y w.toList) ⁻¹' {p₀.1 w.toList}
      have hU₁_open : IsOpen U₁ := isOpen_iInter_of_finite fun w ↦
        (isOpen_discrete _).preimage (continuous_apply w.toList)
      have hU₁_mem : p₀.1 ∈ U₁ := mem_iInter.mpr fun _ ↦ rfl
      let U₂ : Set ((List Bool → Bool) × (ℕ → Bool)) :=
        ⋂ i : Fin n, (fun p : (List Bool → Bool) × (ℕ → Bool) ↦ branchOf A p.1 p.2 i.1) ⁻¹'
          {branchOf A p₀.1 p₀.2 i.1}
      have hU₂_open : IsOpen U₂ := isOpen_iInter_of_finite fun i ↦
        (isOpen_discrete _).preimage (ih i.1 i.2)
      have hU₂_mem : p₀ ∈ U₂ := mem_iInter.mpr fun _ ↦ rfl
      have hnhds : (U₁ ×ˢ univ) ∩ U₂ ∈ 𝓝 p₀ :=
        ((hU₁_open.prod isOpen_univ).inter hU₂_open).mem_nhds ⟨⟨hU₁_mem, mem_univ _⟩, hU₂_mem⟩
      filter_upwards [hnhds] with p hp
      have hp1 : p.1 ∈ U₁ := hp.1.1
      have hp2 : p ∈ U₂ := hp.2
      have hlist : (List.ofFn fun i : Fin n ↦ branchOf A p.1 p.2 i.1) =
          List.ofFn fun i : Fin n ↦ branchOf A p₀.1 p₀.2 i.1 :=
        List.ofFn_inj.mpr (funext fun i ↦ (mem_iInter.mp hp2 i : _))
      rw [hlist]
      exact mem_iInter.mp hp1 ⟨List.ofFn fun i : Fin n ↦ branchOf A p₀.1 p₀.2 i.1, by simp⟩
    · have hfn : (fun p : (List Bool → Bool) × (ℕ → Bool) ↦ branchOf A p.1 p.2 n) =
          fun p ↦ p.2 n := by
        ext p
        exact branchOf_apply_notMem p.1 p.2 hn
      rw [hfn]
      exact (continuous_apply n).comp continuous_snd

/-- Joint continuity of `(y, z) ↦ branchOf A y z` on `(List Bool → Bool) × (ℕ → Bool)`. -/
@[fun_prop]
theorem continuous_branchOf (A : Set ℕ) :
    Continuous (fun p : (List Bool → Bool) × (ℕ → Bool) ↦ branchOf A p.1 p.2) :=
  continuous_pi fun n ↦ branchOf_coord_continuous A n

/-- Continuity of `z ↦ branchOf A y z` for fixed `y`. -/
@[fun_prop]
theorem continuous_branchOf_snd (A : Set ℕ) (y : List Bool → Bool) :
    Continuous (branchOf A y) :=
  (continuous_branchOf A).comp (continuous_const.prodMk continuous_id)

/-- Joint Borel measurability of `(y, z) ↦ branchOf A y z`. -/
@[fun_prop]
theorem measurable_branchOf (A : Set ℕ) :
    Measurable (fun p : (List Bool → Bool) × (ℕ → Bool) ↦ branchOf A p.1 p.2) :=
  (continuous_branchOf A).measurable

/-- Borel measurability of `z ↦ branchOf A y z` for fixed `y`. -/
@[fun_prop]
theorem measurable_branchOf_snd (A : Set ℕ) (y : List Bool → Bool) :
    Measurable (branchOf A y) :=
  (continuous_branchOf_snd A y).measurable

private lemma branchOf_mem_wordCylinder_iff {A : Set ℕ} {y : List Bool → Bool} {σ : List Bool}
    (hσ : σ ∈ forcedTree A y) (z : ℕ → Bool) :
    branchOf A y z ∈ PiNat.wordCylinder σ ↔
      ∀ (i : ℕ), i < σ.length → i ∉ A → z i = σ[i]? := by
  rw [PiNat.mem_wordCylinder_iff]
  constructor
  · intro hz i hi hiA
    rw [← branchOf_apply_notMem y z hiA]
    simpa [List.getElem?_eq_getElem hi] using hz i hi
  · intro hz i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hiA : i ∈ A
      · have htake : (List.ofFn fun j : Fin i ↦ branchOf A y z j.1) = σ.take i := by
          refine List.ext_getElem (by simp [hi.le]) fun j hj₁ hj₂ ↦ ?_
          have hj_lt : j < i := by simpa using hj₁
          rw [List.getElem_ofFn, List.getElem_take]
          exact ih j hj_lt (hj_lt.trans hi)
        rw [branchOf_apply_mem y z hiA, htake, ← hσ i hi hiA]
      · have hzi := hz i hi hiA
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hzi
        rw [branchOf_apply_notMem y z hiA, hzi]

/-- Pushing forward the fair coin-tossing measure `cantorUniformMeasure` along `branchOf A y`
recovers `treeUniformMeasure A y` for every `A : Set ℕ`. -/
theorem map_branchOf_cantorUniformMeasure (A : Set ℕ) (y : List Bool → Bool) :
    cantorUniformMeasure.map (branchOf A y) = treeUniformMeasure A y := by
  classical
  refine eq_cylinderPremeasure (isNormalizedBinaryPremeasure_treeWeight A y).isCylinderPremeasure
    _ fun σ ↦ ?_
  rw [Measure.map_apply (measurable_branchOf_snd A y) (PiNat.measurableSet_wordCylinder σ)]
  by_cases hσ : σ ∈ forcedTree A y
  · let forcedIdx := {i : Fin σ.length // i.1 ∈ A}
    let S : Finset (List.Vector Bool σ.length) :=
      Finset.univ.filter fun w ↦ ∀ i : Fin σ.length, i.1 ∉ A → w.toList[i.1]? = σ[i.1]?
    have hpre : branchOf A y ⁻¹' PiNat.wordCylinder σ =
        ⋃ w ∈ S, PiNat.wordCylinder w.toList := by
      ext z
      simp only [mem_preimage, branchOf_mem_wordCylinder_iff hσ, mem_iUnion, exists_prop]
      constructor
      · intro hz
        let w : List.Vector Bool σ.length :=
          ⟨List.ofFn fun i : Fin σ.length ↦ z i.1, by simp⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiA ↦ ?_⟩, ?_⟩
        · simpa [w, List.getElem?_eq_getElem i.2] using hz i.1 i.2 hiA
        · refine PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ ?_
          have hil : i < σ.length := by simpa [w] using hi
          simp [w]
      · rintro ⟨w, hw, hzw⟩ i hi hiA
        have hw_spec := (Finset.mem_filter.mp hw).2 ⟨i, hi⟩ hiA
        have hzw_i := PiNat.mem_wordCylinder_iff.mp hzw i (by simpa [w.toList_length] using hi)
        rw [← hw_spec, List.getElem?_eq_getElem (by simpa [w.toList_length] using hi), hzw_i]
    have hdisj : (S : Set (List.Vector Bool σ.length)).PairwiseDisjoint
        (fun w ↦ PiNat.wordCylinder w.toList) := fun w₁ _ w₂ _ hne ↦ by
      refine PiNat.disjoint_wordCylinder_iff.mpr ?_
      rintro (h | h)
      · exact hne (Subtype.ext (h.eq_of_length_le (by simp)))
      · exact hne (Subtype.ext (h.eq_of_length_le (by simp)).symm)
    rw [hpre, measure_biUnion_finset hdisj (fun w _ ↦ PiNat.measurableSet_wordCylinder _)]
    have hconst : ∀ w ∈ S, cantorUniformMeasure (PiNat.wordCylinder w.toList) =
        (2⁻¹ : ℝ≥0∞) ^ σ.length := fun w _ ↦ by
      rw [cantorUniformMeasure_wordCylinder, w.toList_length]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    let e : S ≃ (forcedIdx → Bool) :=
      { toFun := fun w i ↦ w.1.toList[i.1.1]'(by rw [w.1.toList_length]; exact i.1.2)
        invFun := fun g ↦
          ⟨⟨List.ofFn fun i : Fin σ.length ↦
              if hi : i.1 ∈ A then g ⟨i, hi⟩ else σ[i.1], by simp⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiA ↦ by
              simp [hiA]⟩⟩
        left_inv := fun w ↦ by
          ext1
          apply List.Vector.eq
          refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
          have hj : j < σ.length := by simpa using hj₂
          have hget : (if hjA : j ∈ A then w.1.toList[j]'(by rw [w.1.toList_length]; exact hj)
              else σ[j]) = w.1.toList[j] := by
            split_ifs with hjA
            · rfl
            · have hw_spec := (Finset.mem_filter.mp w.2).2 ⟨j, hj⟩ hjA
              rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by simpa using hj₂),
                Option.some.injEq] at hw_spec
              exact hw_spec.symm
          have hval : (List.ofFn fun i : Fin σ.length ↦
              if hi : i.1 ∈ A then w.1.toList[i.1]'(by rw [w.1.toList_length]; exact i.2)
              else σ[i.1])[j]'(by simpa using hj) =
              if hjA : j ∈ A then w.1.toList[j]'(by rw [w.1.toList_length]; exact hj)
              else σ[j] := by
            simp
          exact hval.trans hget
        right_inv := fun g ↦ by
          ext i
          simp [i.2] }
    have hcard_S : S.card = 2 ^ ((Finset.range σ.length).filter (· ∈ A)).card := by
      have h1 : S.card = Fintype.card S := (Fintype.card_coe S).symm
      rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
      congr 1
      let eIdx : forcedIdx ≃ {i : ℕ // i ∈ (Finset.range σ.length).filter (· ∈ A)} :=
        { toFun := fun i ↦ ⟨i.1.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.1.2, i.2⟩⟩
          invFun := fun i ↦ ⟨⟨i.1, (Finset.mem_filter.mp i.2).1 |> Finset.mem_range.mp⟩,
            (Finset.mem_filter.mp i.2).2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Fintype.card_congr eIdx, Fintype.card_coe]
    have hcard_le : ((Finset.range σ.length).filter (· ∈ A)).card ≤ σ.length :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range σ.length)
    let k := ((Finset.range σ.length).filter (· ∈ A)).card
    have hk_le : k ≤ σ.length := hcard_le
    have hpow_eq : (2 : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ σ.length =
        (2⁻¹ : ℝ≥0∞) ^ (σ.length - k) := by
      have hsplit : (2⁻¹ : ℝ≥0∞) ^ σ.length = (2⁻¹ : ℝ≥0∞) ^ (σ.length - k) * (2⁻¹ : ℝ≥0∞) ^ k :=
        by rw [← pow_add, Nat.sub_add_cancel hk_le]
      have hpow2 : (2 : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ k = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
      calc
        (2 : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ σ.length =
            (2 : ℝ≥0∞) ^ k * ((2⁻¹ : ℝ≥0∞) ^ (σ.length - k) * (2⁻¹ : ℝ≥0∞) ^ k) := by rw [hsplit]
        _ = (2⁻¹ : ℝ≥0∞) ^ (σ.length - k) * ((2 : ℝ≥0∞) ^ k * (2⁻¹ : ℝ≥0∞) ^ k) := by ring
        _ = (2⁻¹ : ℝ≥0∞) ^ (σ.length - k) := by rw [hpow2, mul_one]
    rw [hcard_S, treeWeight_of_mem hσ]
    push_cast
    exact hpow_eq
  · have hemp : branchOf A y ⁻¹' PiNat.wordCylinder σ = ∅ := by
      ext z
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro hz
      have hbr := mem_treeBranches_iff_res_mem.mp (branchOf_mem_treeBranches A y z) σ.length
      have hres : (PiNat.res (branchOf A y z) σ.length).reverse = σ := by
        rw [PiNat.reverse_res]
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        rw [List.getElem_ofFn]
        exact PiNat.mem_wordCylinder_iff.mp hz i hi₂
      exact hσ (hres ▸ hbr)
    rw [hemp, measure_empty, treeWeight_of_notMem hσ, ENNReal.coe_zero]

end ForcedTrees

/-! ### Frostman Claim and Sparse-Set Gauge Positivity -/

section FrostmanAndSparse

/-- **Frostman Claim**: if $g$ is a gauge function and $\mu$ is a Borel measure on `ℕ → Bool`
satisfying $\mu(B_r(x)) \le g(r)$ for every $x \in 2^\omega$ and sufficiently small $r > 0$,
then every set $B$ of positive $\mu$-measure has positive $H^g$-measure. -/
theorem frostman_claim {g : ℝ → ℝ} (hg : IsGauge g) (μ : Measure (ℕ → Bool))
    (hμ : ∀ x : ℕ → Bool, ∀ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (g r))
    {B : Set (ℕ → Bool)} (hB : 0 < μ B) : 0 < gaugeHausdorffMeasure g B := by
  have hatom : ∀ x : ℕ → Bool, μ {x} = 0 := fun x ↦ by
    have htend : Filter.Tendsto (fun r : ℝ ↦ ENNReal.ofReal (g r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hg.tendsto_zero
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, μ {x} ≤ ENNReal.ofReal (g r) := by
      filter_upwards [self_mem_nhdsWithin, hμ x] with r (hr : 0 < r) hr_le
      exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hr))).trans hr_le
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto htend hev)
  let E : ℕ → Set (ℕ → Bool) := fun N ↦
    {x : ℕ → Bool | ∀ r : ℝ, 0 < r → r ≤ (1 / 2 : ℝ) ^ N →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (g r)}
  have hcov : B ⊆ ⋃ N : ℕ, B ∩ E N := fun x hxB ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hμ x)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ_pos one_half_lt_one
    exact mem_iUnion.mpr ⟨N, hxB, fun r hr0 hr_le ↦ hδ ⟨hr0, hr_le.trans_lt hN⟩⟩
  have hexists : ∃ N : ℕ, 0 < μ (B ∩ E N) := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ N : ℕ, μ (B ∩ E N) = 0 := fun N ↦ le_bot_iff.mp (hnone N)
    have hle0 : μ B ≤ 0 := (measure_mono hcov).trans <|
      (measure_iUnion_le _).trans_eq (by simp [hzero])
    exact hB.not_ge hle0
  obtain ⟨N, hN_pos⟩ := hexists
  let r₀ : ℝ := (1 / 2 : ℝ) ^ (N + 1)
  have hr₀_pos : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < (1 / 2 : ℝ) ^ N :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self N)
  have hmass : μ (B ∩ E N) ≤ ENNReal.ofReal 1 * gaugeHausdorffMeasure g (B ∩ E N) := by
    refine le_gaugeHausdorffMeasure_of_measure_le (X := ℕ → Bool) (f := g) (μ := μ)
      zero_lt_one hr₀_pos (fun x _ ↦ measure_mono_null inter_subset_right (hatom x))
      fun U hed_pos hed_le ↦ ?_
    rcases ((B ∩ E N) ∩ U).eq_empty_or_nonempty with hemp | ⟨x, ⟨_, hxE⟩, hxU⟩
    · simp [hemp]
    · have hed_top : Metric.ediam U ≠ ⊤ := (hed_le.trans_lt ENNReal.ofReal_lt_top).ne
      have hd_pos : 0 < Metric.diam U := ENNReal.toReal_pos hed_pos.ne' hed_top
      have hd_le : Metric.diam U ≤ r₀ :=
        ENNReal.toReal_le_of_le_ofReal hr₀_pos.le hed_le
      have hd_lt : Metric.diam U < (1 / 2 : ℝ) ^ N := hd_le.trans_lt hr₀_lt
      have htend : Filter.Tendsto (fun r' : ℝ ↦ ENNReal.ofReal (g r'))
          (𝓝[>] (Metric.diam U)) (𝓝 (ENNReal.ofReal (g (Metric.diam U)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (hg.tendsto_right hd_pos.le)
      have hev : ∀ᶠ r' : ℝ in 𝓝[>] (Metric.diam U),
          μ ((B ∩ E N) ∩ U) ≤ ENNReal.ofReal (g r') := by
        filter_upwards [self_mem_nhdsWithin,
          Ioo_mem_nhdsGT hd_lt] with r' (hr' : Metric.diam U < r') hr'_mem
        have hr'_pos : 0 < r' := hd_pos.trans hr'
        have hsubU : U ⊆ Metric.ball x r' := fun z hzU ↦ by
          rw [Metric.mem_ball]
          have hbounded : Bornology.IsBounded U :=
            let _ := PiNat.boundedSpace_piNatMetricSpace Bool
            Bornology.IsBounded.all U
          exact (Metric.dist_le_diam_of_mem hbounded hzU hxU).trans_lt hr'
        exact (measure_mono (inter_subset_right.trans hsubU)).trans
          (hxE r' hr'_pos hr'_mem.2.le)
      have hle_d : μ ((B ∩ E N) ∩ U) ≤ ENNReal.ofReal (g (Metric.diam U)) :=
        ge_of_tendsto htend hev
      rw [ENNReal.ofReal_one, one_mul, gaugeWeight_eq_ofReal g hed_pos.ne' hed_top]
      exact hle_d
  rw [ENNReal.ofReal_one, one_mul] at hmass
  exact hN_pos.trans_le (hmass.trans (measure_mono inter_subset_left))

/-- If $g$ is a gauge function and $A \subseteq \mathbb{N}$ satisfies
$|A \cap n| \le \log_2(g(2^{-n}) / 2^{-n})$ for all sufficiently large $n$, then for every
$y : 2^{<\omega} \to 2$ and every $B \subseteq 2^\omega$ (in particular every $B \subseteq
[T_{A, y}]$) with $\mu_{A, y}(B) > 0$, we have $H^g(B) > 0$. -/
theorem gaugeHausdorffMeasure_pos_of_sparse {g : ℝ → ℝ} (hg : IsGauge g) {A : Set ℕ}
    (hA : ∀ᶠ n : ℕ in atTop,
      (((@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.range n)).card : ℝ)) ≤
        Real.logb 2 (g ((1 / 2 : ℝ) ^ n) / (1 / 2 : ℝ) ^ n))
    (y : List Bool → Bool) {B : Set (ℕ → Bool)} (hμB : 0 < treeUniformMeasure A y B) :
    0 < gaugeHausdorffMeasure g B := by
  classical
  refine frostman_claim hg (treeUniformMeasure A y) (fun x ↦ ?_) hμB
  obtain ⟨M, hM⟩ := eventually_atTop.mp hA
  have hr₀_pos : 0 < (1 / 2 : ℝ) ^ M := by positivity
  filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨hr_pos, hr_lt⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let P : ℕ → Prop := fun n ↦ (1 / 2 : ℝ) ^ n < r
  have hex : ∃ n : ℕ, P n := (hlim.eventually (gt_mem_nhds hr_pos)).exists
  let m := Nat.find hex
  have hm_lt : (1 / 2 : ℝ) ^ m < r := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    rw [hm_eq, pow_zero] at hm_lt
    have hle1 : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hm_ge : M < m := by
    by_contra hle
    have hm_le : m ≤ M := not_lt.mp hle
    have hpow : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_le
    linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hm_lt' : (1 / 2 : ℝ) ^ (n + 1) < r := by simpa [m, hn] using hm_lt
  have hm_ge' : M < n + 1 := by simpa [m, hn] using hm_ge
  have hn_le : r ≤ (1 / 2 : ℝ) ^ n := by
    by_contra hlt
    have hn_lt_m : n < Nat.find hex := by
      change n < m
      rw [hn]
      exact Nat.lt_succ_self n
    exact Nat.find_min hex hn_lt_m (not_le.mp hlt)
  rw [cantor_ball_eq_cylinder_of_Ioc hm_lt' hn_le, treeUniformMeasure_cylinder]
  by_cases hres : (PiNat.res x (n + 1)).reverse ∈ forcedTree A y
  · rw [treeWeight_of_mem hres, List.length_reverse, PiNat.res_length]
    let k := ((Finset.range (n + 1)).filter (· ∈ A)).card
    have hk_le : k ≤ n + 1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range (n + 1))
    have hsparse : (k : ℝ) ≤ Real.logb 2 (g ((1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1)) :=
      hM (n + 1) hm_ge'.le
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hratio_pos : 0 < g ((1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1) :=
      div_pos (hg.pos hpow_pos) hpow_pos
    have h2pow : (2 : ℝ) ^ (k : ℝ) ≤ g ((1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1) := by
      calc
        (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ Real.logb 2
            (g ((1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hsparse
        _ = g ((1 / 2 : ℝ) ^ (n + 1)) / (1 / 2 : ℝ) ^ (n + 1) :=
          Real.rpow_logb zero_lt_two (by norm_num) hratio_pos
    have hle_g : ((2⁻¹ : ℝ≥0) ^ (n + 1 - k) : ℝ) ≤ g ((1 / 2 : ℝ) ^ (n + 1)) := by
      have hsplit : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1 - k) * (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      have hcast : ((2⁻¹ : ℝ≥0) ^ (n + 1 - k) : ℝ) =
          (2 : ℝ) ^ (k : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by
        push_cast
        rw [Real.rpow_natCast, one_div, inv_pow, inv_pow, hsplit]
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h2nk : (2 : ℝ) ^ (n + 1 - k) ≠ 0 := by positivity
        field_simp [h2k, h2nk]
      rw [hcast]
      exact (le_div_iff₀ hpow_pos).mp h2pow
    have hg_mono : g ((1 / 2 : ℝ) ^ (n + 1)) ≤ g r :=
      hg.monotoneOn hpow_pos.le hr_pos.le hm_lt'.le
    calc
      (((2⁻¹ : ℝ≥0) ^ (n + 1 - k) : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal ((2⁻¹ : ℝ≥0) ^ (n + 1 - k) : ℝ) := by simp
      _ ≤ ENNReal.ofReal (g r) := ENNReal.ofReal_le_ofReal (hle_g.trans hg_mono)
  · rw [treeWeight_of_notMem hres, ENNReal.coe_zero]
    exact zero_le

private lemma exists_infinite_sparse_nat_of_tendsto {φ : ℕ → ℝ}
    (hφ : Filter.Tendsto φ atTop atTop) :
    ∃ A : Set ℕ, A.Infinite ∧
      ∀ᶠ n : ℕ in atTop,
        (((@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.range n)).card : ℝ)) ≤ φ n := by
  classical
  have hM : ∀ k : ℕ, ∃ M : ℕ, ∀ n ≥ M, ((k + 1 : ℕ) : ℝ) ≤ φ n := fun k ↦
    eventually_atTop.mp (hφ.eventually_ge_atTop ((k + 1 : ℕ) : ℝ))
  choose M hM_spec using hM
  let a : ℕ → ℕ := Nat.rec (M 0) fun k ak ↦ max (ak + 1) (M (k + 1))
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun k ↦
    (Nat.lt_succ_self (a k)).trans_le (le_max_left _ _)
  have ha_ge_M : ∀ k : ℕ, M k ≤ a k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have ha_ge_id : ∀ k : ℕ, k ≤ a k := fun k ↦ ha_strict.id_le k
  refine ⟨Set.range a, Set.infinite_range_of_injective ha_strict.injective, ?_⟩
  refine eventually_atTop.mpr ⟨a 0, fun n hn ↦ ?_⟩
  rcases hn.eq_or_lt with rfl | hn_gt
  · have hemp : (@Finset.filter ℕ (· ∈ Set.range a) (Classical.decPred _)
        (Finset.range (a 0))) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, mem_range, Finset.notMem_empty,
        iff_false, not_and]
      rintro hx ⟨k, rfl⟩
      exact (ha_strict.monotone (Nat.zero_le k)).not_gt hx
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have h0 := hM_spec 0 (a 0) (ha_ge_M 0)
    linarith
  · let Q : ℕ → Prop := fun m ↦ n ≤ a m
    have hex : ∃ m : ℕ, Q m := ⟨n, ha_ge_id n⟩
    let m₀ := @Nat.find Q (Classical.decPred Q) hex
    have hm₀_spec : n ≤ a m₀ := @Nat.find_spec Q (Classical.decPred Q) hex
    have hm₀_pos : 0 < m₀ := by
      by_contra hm0
      have h0 : n ≤ a 0 := Nat.eq_zero_of_not_pos hm0 ▸ hm₀_spec
      exact hn_gt.not_ge h0
    obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
    have hk₀_lt_m₀ : k₀ < m₀ := by
      rw [hk₀]
      exact Nat.lt_succ_self k₀
    have hk₀_lt : a k₀ < n := not_le.mp (@Nat.find_min Q (Classical.decPred Q) hex k₀ hk₀_lt_m₀)
    have hsub : (@Finset.filter ℕ (· ∈ Set.range a) (Classical.decPred _) (Finset.range n)) ⊆
        (Finset.range (k₀ + 1)).image a := fun x hx ↦ by
      rcases Finset.mem_filter.mp hx with ⟨hx_lt, ⟨k, rfl⟩⟩
      refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      by_contra hge
      have hm₀_le : m₀ ≤ k := hk₀ ▸ (not_lt.mp hge)
      have hn_le_ak : n ≤ a k := hm₀_spec.trans (ha_strict.monotone hm₀_le)
      exact (Finset.mem_range.mp hx_lt).not_ge hn_le_ak
    have hcard : (@Finset.filter ℕ (· ∈ Set.range a) (Classical.decPred _)
        (Finset.range n)).card ≤ k₀ + 1 :=
      (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans_eq (Finset.card_range (k₀ + 1)))
    have hle_real : (((@Finset.filter ℕ (· ∈ Set.range a) (Classical.decPred _)
        (Finset.range n)).card : ℝ)) ≤ ((k₀ + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    exact hle_real.trans (hM_spec k₀ n ((ha_ge_M k₀).trans hk₀_lt.le))

/-- For any gauge function $g$ with $g \prec \mathrm{id}$, there exists an infinite set
$A \subseteq \mathbb{N}$ satisfying the sparsity condition of `gaugeHausdorffMeasure_pos_of_sparse`.
-/
theorem exists_infinite_sparse_set {g : ℝ → ℝ} (hg : IsGauge g) (hg_ord : HigherOrder g id) :
    ∃ A : Set ℕ, A.Infinite ∧
      ∀ᶠ n : ℕ in atTop,
        (((@Finset.filter ℕ (· ∈ A) (Classical.decPred _) (Finset.range n)).card : ℝ)) ≤
          Real.logb 2 (g ((1 / 2 : ℝ) ^ n) / (1 / 2 : ℝ) ^ n) := by
  have hdiv : Filter.Tendsto (fun t : ℝ ↦ g t / t) (𝓝[>] 0) atTop :=
    hg_ord.tendsto_div_atTop_of_isGauge hg isGauge_id
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n ↦ Set.mem_Ioi.mpr (by positivity)⟩
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (g ((1 / 2 : ℝ) ^ n) / (1 / 2 : ℝ) ^ n))
      atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp (hdiv.comp hpow)
  exact exists_infinite_sparse_nat_of_tendsto hlog

end FrostmanAndSparse

/-! ### Explicit Logarithmic Gauge Function -/

section LogGauge

/-- Explicit gauge function $g(t) = t(-\log t)$ on $(0, e^{-1}]$, extended by $0$ on $(-\infty, 0]$
and constant $e^{-1}$ on $[e^{-1}, \infty)$. -/
noncomputable def logGauge (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ Real.exp (-1) then t * (-Real.log t) else Real.exp (-1)

/-- Definitional unfolding of `logGauge`. -/
theorem logGauge_def (t : ℝ) :
    logGauge t =
      if t ≤ 0 then 0 else if t ≤ Real.exp (-1) then t * (-Real.log t) else Real.exp (-1) :=
  rfl

/-- `logGauge t = 0` for `t ≤ 0`. -/
@[simp]
theorem logGauge_of_nonpos {t : ℝ} (ht : t ≤ 0) : logGauge t = 0 := by
  simp [logGauge_def, ht]

/-- On `(0, exp (-1)]`, `logGauge t = t * (-Real.log t)`. -/
theorem logGauge_of_mem_Ioc {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.exp (-1)) :
    logGauge t = t * (-Real.log t) := by
  simp [logGauge_def, not_le.mpr ht0, ht1]

/-- For `Real.exp (-1) ≤ t`, `logGauge t = Real.exp (-1)`. -/
theorem logGauge_of_le {t : ℝ} (ht : Real.exp (-1) ≤ t) : logGauge t = Real.exp (-1) := by
  have ht_pos : 0 < t := (Real.exp_pos (-1)).trans_le ht
  rcases ht.eq_or_lt with rfl | ht_lt
  · simp [logGauge_def, not_le.mpr ht_pos, Real.log_exp]
  · simp [logGauge_def, not_le.mpr ht_pos, not_le.mpr ht_lt]

private theorem logGauge_eq_neg_mul_log (t : ℝ) :
    logGauge t = -(min (max t 0) (Real.exp (-1)) * Real.log (min (max t 0) (Real.exp (-1)))) := by
  by_cases ht0 : t ≤ 0
  · simp [logGauge_of_nonpos ht0, max_eq_right ht0, min_eq_left (Real.exp_pos (-1)).le]
  · have ht_pos : 0 < t := not_le.mp ht0
    by_cases ht1 : t ≤ Real.exp (-1)
    · rw [logGauge_of_mem_Ioc ht_pos ht1, max_eq_left ht_pos.le, min_eq_left ht1]
      ring
    · have h1 : Real.exp (-1) ≤ t := (not_le.mp ht1).le
      rw [logGauge_of_le h1, max_eq_left ht_pos.le, min_eq_right h1, Real.log_exp]
      ring

/-- Global continuity of `logGauge`. -/
theorem continuous_logGauge : Continuous logGauge := by
  have hfun : logGauge = fun t : ℝ ↦
      -(min (max t 0) (Real.exp (-1)) * Real.log (min (max t 0) (Real.exp (-1)))) :=
    funext logGauge_eq_neg_mul_log
  rw [hfun]
  exact (Real.continuous_mul_log.comp
    ((continuous_id.max continuous_const).min continuous_const)).neg

/-- Global monotonicity of `logGauge`. -/
theorem monotone_logGauge : Monotone logGauge := by
  intro a b hab
  rw [logGauge_eq_neg_mul_log a, logGauge_eq_neg_mul_log b]
  refine neg_le_neg (Real.mul_log_strictAntiOn.antitoneOn ?_ ?_ ?_)
  · exact ⟨le_min (le_max_right _ _) (Real.exp_pos (-1)).le, min_le_right _ _⟩
  · exact ⟨le_min (le_max_right _ _) (Real.exp_pos (-1)).le, min_le_right _ _⟩
  · exact min_le_min (max_le_max hab le_rfl) le_rfl

/-- `logGauge` is a gauge function. -/
theorem isGauge_logGauge : IsGauge logGauge := by
  refine ⟨monotone_logGauge.monotoneOn _, fun x _ ↦ continuous_logGauge.continuousWithinAt,
    logGauge_of_nonpos le_rfl, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ Real.exp (-1)
  · rw [logGauge_of_mem_Ioc ht ht1]
    have hlog : Real.log t ≤ -1 := by
      simpa [Real.log_exp] using Real.log_le_log ht ht1
    exact mul_pos ht (by linarith)
  · rw [logGauge_of_le (not_le.mp ht1).le]
    exact Real.exp_pos (-1)

/-- `logGauge` has lower order than the identity (`logGauge ≺ id`). -/
theorem higherOrder_logGauge_id : HigherOrder logGauge id := by
  rw [higherOrder_iff]
  have hev : (fun t : ℝ ↦ id t / logGauge t) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (-Real.log t)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with t ht
    rw [id_eq, logGauge_of_mem_Ioc ht.1 ht.2.le, div_mul_cancel_left₀ ht.1.ne']
  refine Filter.Tendsto.congr' hev.symm ?_
  have hneg : Filter.Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact tendsto_inv_atTop_zero.comp hneg

/-- Every power function $t \mapsto t^s$ with $s < 1$ has lower order than `logGauge`
(`(· ^ s) ≺ logGauge`). -/
theorem higherOrder_rpow_logGauge {s : ℝ} (hs1 : s < 1) :
    HigherOrder (fun t : ℝ ↦ t ^ s) logGauge := by
  rw [higherOrder_iff]
  have hev : (fun t : ℝ ↦ logGauge t / t ^ s) =ᶠ[𝓝[>] 0]
      fun t : ℝ ↦ -(Real.log t * t ^ (1 - s)) := by
    filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with t ht
    rw [logGauge_of_mem_Ioc ht.1 ht.2.le]
    have hpow : t / t ^ s = t ^ (1 - s) := by
      nth_rw 1 [← Real.rpow_one t]
      rw [Real.rpow_sub ht.1]
    calc
      t * -Real.log t / t ^ s = -(Real.log t * (t / t ^ s)) := by ring
      _ = -(Real.log t * t ^ (1 - s)) := by rw [hpow]
  refine Filter.Tendsto.congr' hev.symm ?_
  simpa using (tendsto_log_mul_rpow_nhdsGT_zero (sub_pos.mpr hs1)).neg

end LogGauge

end

end Papers.arxiv_2410_22034
