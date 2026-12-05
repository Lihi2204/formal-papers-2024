module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Phase Portrait, First Integral, and Energy Trichotomy for the Local Shallow Water Model

Formalizes Section 2 (`ode-model`–`quad-peaked`, `zero-mean-toy`, Lemmas 1–2) of Spencer Locke and
Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a local model for shallow water
waves* (`arXiv:2406.06722`).

## Main declarations
- `Papers.arxiv_2406_06722.cStar`, `Papers.arxiv_2406_06722.energyCrit`,
  `Papers.arxiv_2406_06722.firstIntegral`, `Papers.arxiv_2406_06722.sq_lt_of_abs_lt_sqrt`:
  critical speed $c_* = \pi / (2\sqrt{2})$, critical energy $\mathcal{E}_c = c^4 / 8$, first-order
  invariant $E(\eta, \eta')$, and subcritical amplitude bound.
- `Papers.arxiv_2406_06722.IsTravelingWaveODEOn`, `Papers.arxiv_2406_06722.IsSingleLobeProfile`,
  `Papers.arxiv_2406_06722.IsSmoothSingleLobeWave`,
  `Papers.arxiv_2406_06722.IsPeakedSingleLobeWave`,
  `Papers.arxiv_2406_06722.IsSingularSingleLobeWave`: stationary ODE and wave profile predicates.
- `Papers.arxiv_2406_06722.peakedProfile`,
  `Papers.arxiv_2406_06722.isPeakedSingleLobeWave_peakedProfile`: explicit quadratic peaked wave
  at $c = c_*$.
- `Papers.arxiv_2406_06722.lemma_1_first_integral_const`,
  `Papers.arxiv_2406_06722.zero_mean_constraint_of_periodic_ode`: conservation of $E(\eta, \eta')$
  and the induced zero-mean constraint on $2\pi$-periodic solutions.
- `Papers.arxiv_2406_06722.lemma_2_smooth_periodic_energy_range`,
  `Papers.arxiv_2406_06722.lemma_2_critical_parabola`,
  `Papers.arxiv_2406_06722.lemma_2_supercritical_no_bounded_smooth`: phase-plane energy
  trichotomy.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `zero-mean-toy` (line 215): `zero_mean_constraint_of_periodic_ode`.
  - `ode-model` (line 256), `theorem-1` (line 272), `quadratic` (line 286):
    `IsTravelingWaveODEOn`, `IsSingleLobeProfile`, `IsSmoothSingleLobeWave`,
    `IsPeakedSingleLobeWave`, `IsSingularSingleLobeWave`, `peakedProfile`.
  - `lemma-1` (line 400), `first-order` (line 405): `firstIntegral`, `lemma_1_first_integral_const`.
  - `lemma-2` (line 423), `parabola` (line 427), `quad-peaked` (line 443):
    `lemma_2_smooth_periodic_energy_range`, `lemma_2_critical_parabola`,
    `lemma_2_supercritical_no_bounded_smooth`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-! ### Core definitions, shared calculus helpers, and single-lobe wave profiles -/

/-- Critical wave speed $c_* = \frac{\pi}{2\sqrt{2}}$ separating smooth and singular waves. -/
@[expose] noncomputable def cStar : ℝ := Real.pi / (2 * Real.sqrt 2)

/-- Definitional unfolding of `cStar`. -/
theorem cStar_def : cStar = Real.pi / (2 * Real.sqrt 2) := rfl

/-- Critical energy $\mathcal{E}_c = \frac{c^4}{8}$ corresponding to $\eta = \frac{c^2}{2}$. -/
@[expose] noncomputable def energyCrit (c : ℝ) : ℝ := c ^ 4 / 8

/-- Definitional unfolding of `energyCrit`. -/
theorem energyCrit_def (c : ℝ) : energyCrit c = c ^ 4 / 8 := rfl

/-- First-order invariant $E(\eta, \eta') = \frac{1}{2}(c^2 - 2\eta)(\eta')^2 + \frac{1}{2}\eta^2$.
-/
@[expose] noncomputable def firstIntegral (c η η' : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (c ^ 2 - 2 * η) * η' ^ 2 + (1 / 2 : ℝ) * η ^ 2

/-- Definitional unfolding of `firstIntegral`. -/
theorem firstIntegral_def (c η η' : ℝ) :
    firstIntegral c η η' = (1 / 2 : ℝ) * (c ^ 2 - 2 * η) * η' ^ 2 + (1 / 2 : ℝ) * η ^ 2 := rfl

/-- Second-order stationary traveling wave ODE $(c^2 - 2\eta)\eta'' - (\eta')^2 + \eta = 0$. -/
def IsTravelingWaveODEOn (c : ℝ) (η : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 η S ∧
    ∀ u ∈ S, (c ^ 2 - 2 * η u) * deriv (deriv η) u - (deriv η u) ^ 2 + η u = 0

/-- Definitional unfolding of `IsTravelingWaveODEOn`. -/
theorem isTravelingWaveODEOn_iff {c : ℝ} {η : ℝ → ℝ} {S : Set ℝ} :
    IsTravelingWaveODEOn c η S ↔ ContDiffOn ℝ 2 η S ∧
      ∀ u ∈ S, (c ^ 2 - 2 * η u) * deriv (deriv η) u - (deriv η u) ^ 2 + η u = 0 := Iff.rfl

/-- A $2\pi$-periodic, even, continuous single-lobe profile strictly decreasing on $[0, \pi]$. -/
def IsSingleLobeProfile (η : ℝ → ℝ) : Prop :=
  Function.Periodic η (2 * Real.pi) ∧ (∀ u : ℝ, η (-u) = η u) ∧
    Continuous η ∧ StrictAntiOn η (Icc 0 Real.pi)

/-- Definitional unfolding of `IsSingleLobeProfile`. -/
theorem isSingleLobeProfile_iff {η : ℝ → ℝ} :
    IsSingleLobeProfile η ↔ Function.Periodic η (2 * Real.pi) ∧ (∀ u : ℝ, η (-u) = η u) ∧
      Continuous η ∧ StrictAntiOn η (Icc 0 Real.pi) := Iff.rfl

/-- Smooth $2\pi$-periodic single-lobe traveling wave solution of the local model. -/
def IsSmoothSingleLobeWave (c : ℝ) (η : ℝ → ℝ) : Prop :=
  IsSingleLobeProfile η ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ IsTravelingWaveODEOn c η univ

/-- Definitional unfolding of `IsSmoothSingleLobeWave`. -/
theorem isSmoothSingleLobeWave_iff {c : ℝ} {η : ℝ → ℝ} :
    IsSmoothSingleLobeWave c η ↔
      IsSingleLobeProfile η ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧ IsTravelingWaveODEOn c η univ := Iff.rfl

/-- Peaked $2\pi$-periodic single-lobe traveling wave in $C^0_{\mathrm{per}} \cap W^{1,\infty}$,
solving the traveling wave ODE on $(0, \pi)$ and globally in the weak sense against smooth
$2\pi$-periodic test functions. -/
def IsPeakedSingleLobeWave (c : ℝ) (η : ℝ → ℝ) : Prop :=
  IsSingleLobeProfile η ∧ DifferentiableOn ℝ η (Ioo 0 Real.pi) ∧
    IsTravelingWaveODEOn c η (Ioo 0 Real.pi) ∧ (∃ K : NNReal, LipschitzWith K η) ∧
    ∀ φ : ℝ → ℝ, Function.Periodic φ (2 * Real.pi) → ContDiff ℝ 1 φ →
      ∫ u in (-Real.pi)..Real.pi,
        (-(c ^ 2 - 2 * η u) * deriv η u * deriv φ u + ((deriv η u) ^ 2 + η u) * φ u) = 0

/-- Definitional unfolding of `IsPeakedSingleLobeWave`. -/
theorem isPeakedSingleLobeWave_iff {c : ℝ} {η : ℝ → ℝ} :
    IsPeakedSingleLobeWave c η ↔
      IsSingleLobeProfile η ∧ DifferentiableOn ℝ η (Ioo 0 Real.pi) ∧
        IsTravelingWaveODEOn c η (Ioo 0 Real.pi) ∧ (∃ K : NNReal, LipschitzWith K η) ∧
        ∀ φ : ℝ → ℝ, Function.Periodic φ (2 * Real.pi) → ContDiff ℝ 1 φ →
          ∫ u in (-Real.pi)..Real.pi,
            (-(c ^ 2 - 2 * η u) * deriv η u * deriv φ u + ((deriv η u) ^ 2 + η u) * φ u) = 0 :=
  Iff.rfl

/-- Singular $2\pi$-periodic single-lobe traveling wave at supercritical energy
$\mathcal{E} > \mathcal{E}_c$ whose derivative blows up at the crest $u = 0$. -/
def IsSingularSingleLobeWave (c : ℝ) (η : ℝ → ℝ) : Prop :=
  IsSingleLobeProfile η ∧ IsTravelingWaveODEOn c η (Ioo 0 Real.pi) ∧
    (∀ u ∈ Ioo 0 Real.pi, η u < c ^ 2 / 2) ∧
    (∃ ℰ > energyCrit c, ∀ u ∈ Ioo 0 Real.pi, firstIntegral c (η u) (deriv η u) = ℰ) ∧
    Tendsto (fun u ↦ |deriv η u|) (nhdsWithin 0 (Ioi 0)) atTop

/-- Definitional unfolding of `IsSingularSingleLobeWave`. -/
theorem isSingularSingleLobeWave_iff {c : ℝ} {η : ℝ → ℝ} :
    IsSingularSingleLobeWave c η ↔
      IsSingleLobeProfile η ∧ IsTravelingWaveODEOn c η (Ioo 0 Real.pi) ∧
        (∀ u ∈ Ioo 0 Real.pi, η u < c ^ 2 / 2) ∧
        (∃ ℰ > energyCrit c, ∀ u ∈ Ioo 0 Real.pi, firstIntegral c (η u) (deriv η u) = ℰ) ∧
        Tendsto (fun u ↦ |deriv η u|) (nhdsWithin 0 (Ioi 0)) atTop := Iff.rfl

/-- Positivity of the critical wave speed $c_*$. -/
lemma cStar_pos : 0 < cStar := by unfold cStar; positivity

/-- Square of the critical wave speed $c_*^2 = \pi^2 / 8$. -/
lemma cStar_sq : cStar ^ 2 = Real.pi ^ 2 / 8 := by
  unfold cStar; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Lower bound $1 < c_* = \pi / (2\sqrt{2})$. -/
lemma one_lt_cStar : 1 < cStar := by
  have hpi : 3 < Real.pi := by linarith [Real.pi_gt_d2]
  have hsq : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold cStar; rw [lt_div_iff₀ (by positivity)]; linarith

/-- Positivity of the critical energy $\mathcal{E}_c = c^4 / 8$ for $c > 0$. -/
lemma energyCrit_pos {c : ℝ} (hc : 0 < c) : 0 < energyCrit c := by unfold energyCrit; positivity

/-- Value of the critical energy at $c = c_*$: $\mathcal{E}_{c_*} = \pi^4 / 512$. -/
lemma energyCrit_cStar : energyCrit cStar = Real.pi ^ 4 / 512 := by
  unfold energyCrit; rw [show cStar ^ 4 = (cStar ^ 2) ^ 2 by ring, cStar_sq]; ring

/-- Subcritical amplitude bound $\sqrt{2\mathcal{E}} < c^2 / 2$ for
$\mathcal{E} < \mathcal{E}_c$. -/
lemma sqrt_two_mul_lt_half_sq {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ < energyCrit c) :
    Real.sqrt (2 * ℰ) < c ^ 2 / 2 := by
  rw [Real.sqrt_lt' (by positivity)]; unfold energyCrit at hℰ; linarith

/-- Squaring bound $|x| < \sqrt{2\mathcal{E}} \implies x^2 < 2\mathcal{E}$. -/
lemma sq_lt_of_abs_lt_sqrt {ℰ x : ℝ} (hℰ : 0 ≤ ℰ) (hx : |x| < Real.sqrt (2 * ℰ)) :
    x ^ 2 < 2 * ℰ := by nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * ℰ), sq_abs x, abs_nonneg x]

/-- Negative branch of the first-integral relation when $\eta' \le 0$ and $c^2 - 2\eta > 0$. -/
lemma neg_deriv_of_energy_and_nonpos {c ℰ η η' : ℝ}
    (hden : 0 < c ^ 2 - 2 * η) (hen : firstIntegral c η η' = ℰ) (hnp : η' ≤ 0) :
    η' = -Real.sqrt (2 * ℰ - η ^ 2) / Real.sqrt (c ^ 2 - 2 * η) := by
  unfold firstIntegral at hen
  have hsq : η' ^ 2 = (2 * ℰ - η ^ 2) / (c ^ 2 - 2 * η) := by rw [eq_div_iff hden.ne']; linarith
  have hnum_nn : 0 ≤ 2 * ℰ - η ^ 2 := by nlinarith [sq_nonneg η']
  have hsq_r : (-Real.sqrt (2 * ℰ - η ^ 2) / Real.sqrt (c ^ 2 - 2 * η)) ^ 2 =
      (2 * ℰ - η ^ 2) / (c ^ 2 - 2 * η) := by
    rw [div_pow, neg_sq, Real.sq_sqrt hnum_nn, Real.sq_sqrt hden.le]
  nlinarith [div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Real.sqrt_nonneg (2 * ℰ - η ^ 2))) (Real.sqrt_nonneg (c ^ 2 - 2 * η))]

/-- Symmetric fundamental domain $(-L, L]$ representative via `toIocMod`. -/
lemma toIocMod_symm_Ioc {L : ℝ} (hL : 0 < L) (u : ℝ) :
    toIocMod (by positivity : 0 < 2 * L) (-L) u ∈ Ioc (-L) L ∧
      ∃ z : ℤ, u = toIocMod (by positivity : 0 < 2 * L) (-L) u + z • (2 * L) := by
  have hp : 0 < 2 * L := by positivity
  obtain ⟨_, z, hz⟩ := (toIocMod_eq_iff (hp := hp)).mp (rfl : toIocMod hp (-L) u = _)
  exact ⟨by simpa [neg_add_eq_sub, show 2 * L - L = L by ring] using toIocMod_mem_Ioc hp (-L) u,
    z, hz⟩

/-- Reduction of an even $2\pi$-periodic function to $[0, \pi]$. -/
lemma periodic_even_range_Icc {g : ℝ → ℝ} (hper : Function.Periodic g (2 * Real.pi))
    (heven : ∀ u : ℝ, g (-u) = g u) (u : ℝ) : ∃ x ∈ Icc 0 Real.pi, g u = g x := by
  obtain ⟨hmem, z, hz⟩ := toIocMod_symm_Ioc Real.pi_pos u
  set y := toIocMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) u
  have hsh : g u = g y := hz ▸ hper.zsmul z y
  rcases le_total 0 y with hy0 | hy0
  · exact ⟨y, ⟨hy0, hmem.2⟩, hsh⟩
  · exact ⟨-y, ⟨by linarith, by linarith [hmem.1]⟩, hsh.trans (heven y).symm⟩

/-- Derivative of a quadratic polynomial $a + b t + c t^2$. -/
lemma hasDerivAt_quad (a b c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + b * t + c * t ^ 2) (b + 2 * c * x) x := by
  have h2 : HasDerivAt (fun t ↦ c * t ^ 2) (2 * c * x) x :=
    (((hasDerivAt_id x).pow 2).const_mul c).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  exact (((hasDerivAt_const x a).add ((hasDerivAt_id x).const_mul b)).add h2).congr_deriv (by ring)

/-- Comparison principle on $[a, b]$ from pointwise derivative inequality $f' \le g'$ on
$(a, b)$. -/
lemma le_of_hasDerivAt_le {f g : ℝ → ℝ} {f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hgd : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x)
    (hle : ∀ x ∈ Ioo a b, f' x ≤ g' x) : f b - f a ≤ g b - g a := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hgc.sub hfc)
    (fun x hx ↦ ((hgd x (by rwa [interior_Icc] at hx)).sub
      (hfd x (by rwa [interior_Icc] at hx))).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
      rw [((hgd x hx').sub (hfd x hx')).deriv]; linarith [hle x hx'])
  linarith [show g a - f a ≤ g b - f b from hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]

/-- Constancy on $[a, b]$ when $f$ is continuous on $[a, b]$ and has zero derivative on $(a, b)$. -/
lemma eq_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) : f b = f a := by
  have h1 := le_of_hasDerivAt_le hab hfc (by fun_prop) hfd
    (fun x _ ↦ hasDerivAt_const x (0 : ℝ)) (fun _ _ ↦ le_rfl)
  have h2 := le_of_hasDerivAt_le hab (by fun_prop) hfc
    (fun x _ ↦ hasDerivAt_const x (0 : ℝ)) hfd (fun _ _ ↦ le_rfl)
  linarith

/-- Lower linear bound $m(u_2 - u_1) \le f(u_2)$ from $f(u_1) = 0$ and $m \le f'$. -/
lemma le_mul_sub_of_hasDerivAt {f f' : ℝ → ℝ} {u₁ u₂ m : ℝ} (hu : u₁ ≤ u₂)
    (hfc : ContinuousOn f (Icc u₁ u₂)) (hfd : ∀ x ∈ Ioo u₁ u₂, HasDerivAt f (f' x) x)
    (hf0 : f u₁ = 0) (hm : ∀ x ∈ Ioo u₁ u₂, m ≤ f' x) : m * (u₂ - u₁) ≤ f u₂ := by
  have h := le_of_hasDerivAt_le (f := fun x ↦ m * (x - u₁)) hu (by fun_prop) hfc
    (fun x _ ↦ (((hasDerivAt_id x).sub_const u₁).const_mul m).congr_deriv (by ring)) hfd hm
  simp only [sub_self, mul_zero, sub_zero, hf0] at h; exact h

/-- Upper linear bound $f(u_2) \le M(u_2 - u_1)$ from $f(u_1) = 0$ and $f' \le M$. -/
lemma mul_sub_ge_of_hasDerivAt {f f' : ℝ → ℝ} {u₁ u₂ M : ℝ} (hu : u₁ ≤ u₂)
    (hfc : ContinuousOn f (Icc u₁ u₂)) (hfd : ∀ x ∈ Ioo u₁ u₂, HasDerivAt f (f' x) x)
    (hf0 : f u₁ = 0) (hM : ∀ x ∈ Ioo u₁ u₂, f' x ≤ M) : f u₂ ≤ M * (u₂ - u₁) := by
  have h := le_of_hasDerivAt_le (g := fun x ↦ M * (x - u₁)) hu hfc (by fun_prop) hfd
    (fun x _ ↦ (((hasDerivAt_id x).sub_const u₁).const_mul M).congr_deriv (by ring)) hM
  simp only [sub_self, mul_zero, sub_zero, hf0] at h; exact h

/-- Nonpositivity of the derivative of an antitone function at an interior point. -/
lemma antitoneOn_deriv_nonpos {f : ℝ → ℝ} {a b x : ℝ}
    (hant : AntitoneOn f (Icc a b)) (hx : x ∈ Ioo a b) (hd : DifferentiableAt ℝ f x) :
    deriv f x ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt) (deriv f x) hpos
  set y := x + min ((b - x) / 2) (δ / 2)
  have hxy : x < y := by linarith [lt_min (half_pos (sub_pos.mpr hx.2)) (half_pos hδ)]
  have hslope := hb hxy.ne' (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]; linarith [min_le_right ((b - x) / 2) (δ / 2)])
  rw [slope_def_field, Real.dist_eq, abs_lt] at hslope
  have hle0 : (f y - f x) / (y - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hant (Ioo_subset_Icc_self hx)
      ⟨hx.1.le.trans hxy.le, by linarith [min_le_left ((b - x) / 2) (δ / 2), hx.2]⟩ hxy.le))
    (sub_pos.mpr hxy).le
  linarith

/-- Even $2L$-periodic folding map sending $\mathbb{R}$ onto $[0, L]$. -/
noncomputable def evenPeriodicFold (L u : ℝ) : ℝ :=
  if hL : 0 < L then |toIocMod (by positivity : 0 < 2 * L) (-L) u| else 0

/-- Range of `evenPeriodicFold L` is contained in $[0, L]$ for $L > 0$. -/
lemma evenPeriodicFold_mem_Icc {L : ℝ} (hL : 0 < L) (u : ℝ) : evenPeriodicFold L u ∈ Icc 0 L := by
  simp only [evenPeriodicFold, hL, ↓reduceDIte]
  have hm := (toIocMod_symm_Ioc hL u).1; exact ⟨abs_nonneg _, abs_le.mpr ⟨hm.1.le, hm.2⟩⟩

/-- Periodicity of `evenPeriodicFold L` with period $2L$. -/
lemma evenPeriodicFold_periodic {L : ℝ} (hL : 0 < L) :
    Function.Periodic (evenPeriodicFold L) (2 * L) := fun u ↦ by
  simp only [evenPeriodicFold, hL, ↓reduceDIte, toIocMod_add_right]

/-- Evenness of `evenPeriodicFold L`. -/
lemma evenPeriodicFold_neg {L : ℝ} (hL : 0 < L) (u : ℝ) :
    evenPeriodicFold L (-u) = evenPeriodicFold L u := by
  simp only [evenPeriodicFold, hL, ↓reduceDIte]; have hp : 0 < 2 * L := by positivity
  obtain ⟨hy, z, hz⟩ := toIocMod_symm_Ioc hL u; set y := toIocMod hp (-L) u
  have hy1 : -L < y := hy.1; have hy2 : y ≤ L := hy.2
  rcases lt_or_eq_of_le hy2 with hlt | heq
  · have hmod : toIocMod hp (-L) (-u) = -y :=
      (toIocMod_eq_iff (hp := hp)).mpr ⟨by
        rw [neg_add_eq_sub, show 2 * L - L = L by ring]; exact ⟨by linarith, by linarith⟩,
        -z, by simp only [hz, zsmul_eq_mul, Int.cast_neg]; ring⟩
    rw [hmod, abs_neg]
  · have hmod : toIocMod hp (-L) (-u) = L :=
      (toIocMod_eq_iff (hp := hp)).mpr ⟨by
        rw [neg_add_eq_sub, show 2 * L - L = L by ring]; exact ⟨by linarith, le_rfl⟩,
        -z - 1, by
          simp only [hz, heq, zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_one]; ring⟩
    rw [hmod, heq]

/-- Evaluation `evenPeriodicFold L u = |u|` on $[-L, L]$. -/
lemma evenPeriodicFold_eq_abs_of_mem_Icc {L u : ℝ} (hL : 0 < L) (hu : u ∈ Icc (-L) L) :
    evenPeriodicFold L u = |u| := by
  simp only [evenPeriodicFold, hL, ↓reduceDIte]; have hp : 0 < 2 * L := by positivity
  rcases eq_or_lt_of_le hu.1 with rfl | hgt
  · rw [toIocMod_apply_left, neg_add_eq_sub, show 2 * L - L = L by ring, abs_neg]
  · rw [(toIocMod_eq_self hp).mpr
      (by rw [neg_add_eq_sub, show 2 * L - L = L by ring]; exact ⟨hgt, hu.2⟩)]

/-- Evaluation `evenPeriodicFold L u = u` on $[0, L]$. -/
lemma evenPeriodicFold_eq_self_of_mem_Icc {L u : ℝ} (hL : 0 < L) (hu : u ∈ Icc 0 L) :
    evenPeriodicFold L u = u := by
  rw [evenPeriodicFold_eq_abs_of_mem_Icc hL ⟨by linarith [hu.1], hu.2⟩, abs_of_nonneg hu.1]

private lemma evenPeriodicFold_lipschitz {L : ℝ} (hL : 0 < L) (x y : ℝ) :
    |evenPeriodicFold L x - evenPeriodicFold L y| ≤ |x - y| := by
  have hp : 0 < 2 * L := by positivity
  obtain ⟨hrx, zx, hzx⟩ := toIocMod_symm_Ioc hL x; obtain ⟨hry, zy, hzy⟩ := toIocMod_symm_Ioc hL y
  set rx := toIocMod hp (-L) x; set ry := toIocMod hp (-L) y
  have hrx_le : |rx| ≤ L := abs_le.mpr ⟨hrx.1.le, hrx.2⟩
  have hry_le : |ry| ≤ L := abs_le.mpr ⟨hry.1.le, hry.2⟩
  simp only [evenPeriodicFold, hL, ↓reduceDIte]; change |(|rx| - |ry|)| ≤ |x - y|
  have hdiff : x - y = (rx - ry) + ((zx - zy : ℤ) : ℝ) * (2 * L) := by
    simp only [hzx, hzy, zsmul_eq_mul, Int.cast_sub]; ring
  rcases eq_or_ne (zx - zy) 0 with h0 | hne
  · rw [hdiff, h0, Int.cast_zero, zero_mul, add_zero]
    exact abs_le.mpr ⟨by linarith [abs_sub_abs_le_abs_sub ry rx, abs_sub_comm rx ry],
      abs_sub_abs_le_abs_sub rx ry⟩
  · have hk : (1 : ℝ) ≤ |((zx - zy : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    have hsum_le : |(|rx| - |ry|)| + |rx - ry| ≤ 2 * L := by
      have htri : |rx - ry| ≤ |rx| + |ry| := abs_sub rx ry
      rcases le_total |rx| |ry| with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
    have habs : |((zx - zy : ℤ) : ℝ) * (2 * L)| ≤ |rx - ry| + |x - y| := by
      calc |((zx - zy : ℤ) : ℝ) * (2 * L)| = |(x - y) - (rx - ry)| := by rw [hdiff]; ring_nf
        _ ≤ |x - y| + |rx - ry| := abs_sub _ _
        _ = |rx - ry| + |x - y| := add_comm _ _
    rw [abs_mul, abs_of_pos hp] at habs; nlinarith

/-- Continuity of `evenPeriodicFold L` on $\mathbb{R}$. -/
lemma evenPeriodicFold_continuous {L : ℝ} (hL : 0 < L) : Continuous (evenPeriodicFold L) :=
  (LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact evenPeriodicFold_lipschitz hL x y).continuous

/-- Explicit quadratic peaked wave $\eta(u) = \frac{1}{16}(\pi^2 - 4\pi|u| + 2u^2)$ on
$[-\pi, \pi]$, extended evenly and $2\pi$-periodically to $\mathbb{R}$. -/
noncomputable def peakedProfile (u : ℝ) : ℝ :=
  let r := evenPeriodicFold Real.pi u
  (1 / 16 : ℝ) * (Real.pi ^ 2 - 4 * Real.pi * r + 2 * r ^ 2)

/-- Evaluation of `peakedProfile` on $[0, \pi]$. -/
lemma peakedProfile_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Icc 0 Real.pi) :
    peakedProfile u = (1 / 16 : ℝ) * (Real.pi ^ 2 - 4 * Real.pi * u + 2 * u ^ 2) := by
  simp only [peakedProfile, evenPeriodicFold_eq_self_of_mem_Icc Real.pi_pos hu]

/-- The explicit quadratic profile `peakedProfile` is a peaked single-lobe traveling wave at
$c = c_* = \pi / (2\sqrt{2})$. -/
lemma isPeakedSingleLobeWave_peakedProfile : IsPeakedSingleLobeWave cStar peakedProfile := by
  have hpi := Real.pi_pos
  have heq_on : EqOn peakedProfile
      (fun u ↦ Real.pi ^ 2 / 16 + (-Real.pi / 4) * u + (1 / 8 : ℝ) * u ^ 2) (Ioo 0 Real.pi) :=
    fun u hu ↦ by rw [peakedProfile_eq_of_mem_Icc (Ioo_subset_Icc_self hu)]; ring
  have hpoly : ContDiff ℝ ⊤
      (fun u : ℝ ↦ Real.pi ^ 2 / 16 + (-Real.pi / 4) * u + (1 / 8 : ℝ) * u ^ 2) := by fun_prop
  have hd1 : ∀ u ∈ Ioo 0 Real.pi, deriv peakedProfile u = (u - Real.pi) / 4 := fun u hu ↦ by
    rw [heq_on.deriv isOpen_Ioo hu, (hasDerivAt_quad _ _ _ u).deriv]; ring
  have hd2 : ∀ u ∈ Ioo 0 Real.pi, deriv (deriv peakedProfile) u = 1 / 4 := fun u hu ↦ by
    rw [(show EqOn (deriv peakedProfile) (fun x ↦ (-Real.pi / 4) + (1 / 4) * x + 0 * x ^ 2)
      (Ioo 0 Real.pi) from fun x hx ↦ by rw [hd1 x hx]; ring).deriv isOpen_Ioo hu,
      (hasDerivAt_quad _ _ _ u).deriv]; ring
  have heven_p : ∀ u : ℝ, peakedProfile (-u) = peakedProfile u := fun u ↦ by
    simp only [peakedProfile, evenPeriodicFold_neg hpi u]
  have heq_neg : EqOn peakedProfile
      (fun u ↦ Real.pi ^ 2 / 16 + (Real.pi / 4) * u + (1 / 8 : ℝ) * u ^ 2)
      (Ioo (-Real.pi) 0) := fun u hu ↦ by
    rw [← heven_p u, peakedProfile_eq_of_mem_Icc ⟨by linarith [hu.2], by linarith [hu.1]⟩]; ring
  have hd1_neg : ∀ u ∈ Ioo (-Real.pi) 0, deriv peakedProfile u = (u + Real.pi) / 4 := fun u hu ↦ by
    rw [heq_neg.deriv isOpen_Ioo hu, (hasDerivAt_quad _ _ _ u).deriv]; ring
  refine ⟨⟨fun u ↦ by simp only [peakedProfile, evenPeriodicFold_periodic hpi u], heven_p,
      by have hc := evenPeriodicFold_continuous hpi; unfold peakedProfile; dsimp only; fun_prop,
      fun x hx y hy hxy ↦ by
        rw [peakedProfile_eq_of_mem_Icc hx, peakedProfile_eq_of_mem_Icc hy]
        nlinarith [hx.1, hy.2]⟩,
    (hpoly.differentiable (by simp)).differentiableOn.congr heq_on,
    ⟨(hpoly.of_le le_top).contDiffOn.congr heq_on, fun u hu ↦ by
      rw [peakedProfile_eq_of_mem_Icc (Ioo_subset_Icc_self hu), hd1 u hu, hd2 u hu, cStar_sq]
      ring⟩,
    ⟨Real.toNNReal (Real.pi / 4), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩,
    fun φ _ hφ_c1 ↦ ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    set a := evenPeriodicFold Real.pi x; set b := evenPeriodicFold Real.pi y
    have ha := evenPeriodicFold_mem_Icc hpi x; have hb := evenPeriodicFold_mem_Icc hpi y
    have hdiff_eq : peakedProfile x - peakedProfile y = (a - b) * ((a + b - 2 * Real.pi) / 8) := by
      simp only [peakedProfile]
      change (1 / 16 : ℝ) * (Real.pi ^ 2 - 4 * Real.pi * a + 2 * a ^ 2) -
        (1 / 16 : ℝ) * (Real.pi ^ 2 - 4 * Real.pi * b + 2 * b ^ 2) = _; ring
    have hfac : |(a + b - 2 * Real.pi) / 8| ≤ Real.pi / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        div_le_div_iff₀ (by norm_num) (by norm_num)]
      have h1 : |a + b - 2 * Real.pi| ≤ 2 * Real.pi :=
        abs_le.mpr ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
      linarith
    rw [hdiff_eq, abs_mul]
    calc |a - b| * |(a + b - 2 * Real.pi) / 8| ≤ |x - y| * (Real.pi / 4) :=
          mul_le_mul (evenPeriodicFold_lipschitz hpi x y) hfac (abs_nonneg _) (abs_nonneg _)
      _ = Real.pi / 4 * |x - y| := mul_comm _ _
  · set F : ℝ → ℝ := fun u ↦
      -(cStar ^ 2 - 2 * peakedProfile u) * deriv peakedProfile u * deriv φ u +
        ((deriv peakedProfile u) ^ 2 + peakedProfile u) * φ u
    let p_pos : ℝ → ℝ := fun u ↦ Real.pi ^ 2 / 16 + (-Real.pi / 4) * u + (1 / 8 : ℝ) * u ^ 2
    let p_neg : ℝ → ℝ := fun u ↦ Real.pi ^ 2 / 16 + (Real.pi / 4) * u + (1 / 8 : ℝ) * u ^ 2
    let q_pos : ℝ → ℝ := fun u ↦ (u ^ 3 - 3 * Real.pi * u ^ 2 + 2 * Real.pi ^ 2 * u) / 16
    let q_neg : ℝ → ℝ := fun u ↦ (u ^ 3 + 3 * Real.pi * u ^ 2 + 2 * Real.pi ^ 2 * u) / 16
    let g_pos : ℝ → ℝ := fun u ↦ q_pos u * φ u
    let g_neg : ℝ → ℝ := fun u ↦ q_neg u * φ u
    have hφ_diff : ∀ u, HasDerivAt φ (deriv φ u) u := fun u ↦
      ((hφ_c1.differentiable (by decide)) u).hasDerivAt
    have hφ'_cont : Continuous (deriv φ) :=
      ((contDiff_succ_iff_deriv (n := 0)).mp hφ_c1).2.2.continuous
    have hq_pos_d : ∀ u, HasDerivAt q_pos
        ((3 * u ^ 2 - 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) u := fun u ↦ by
      have hid := hasDerivAt_id u
      have hsq := hid.mul hid
      have hcu := hsq.mul hid
      have h1 := (hcu.sub (hsq.const_mul (3 * Real.pi))).add (hid.const_mul (2 * Real.pi ^ 2))
      convert h1.div_const 16 using 1
      · ext x; simp [q_pos]; ring
      · simp; ring
    have hq_neg_d : ∀ u, HasDerivAt q_neg
        ((3 * u ^ 2 + 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) u := fun u ↦ by
      have hid := hasDerivAt_id u
      have hsq := hid.mul hid
      have hcu := hsq.mul hid
      have h1 := (hcu.add (hsq.const_mul (3 * Real.pi))).add (hid.const_mul (2 * Real.pi ^ 2))
      convert h1.div_const 16 using 1
      · ext x; simp [q_neg]; ring
      · simp; ring
    have hg_pos_d : ∀ u, HasDerivAt g_pos
        (q_pos u * deriv φ u +
          ((3 * u ^ 2 - 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) * φ u) u := fun u ↦ by
      convert (hq_pos_d u).mul (hφ_diff u) using 1; ring
    have hg_neg_d : ∀ u, HasDerivAt g_neg
        (q_neg u * deriv φ u +
          ((3 * u ^ 2 + 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) * φ u) u := fun u ↦ by
      convert (hq_neg_d u).mul (hφ_diff u) using 1; ring
    have hg_pos_rhs_cont : Continuous (fun u ↦ q_pos u * deriv φ u +
        ((3 * u ^ 2 - 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) * φ u) := by
      have := hφ_c1.continuous; fun_prop
    have hg_neg_rhs_cont : Continuous (fun u ↦ q_neg u * deriv φ u +
        ((3 * u ^ 2 + 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) * φ u) := by
      have := hφ_c1.continuous; fun_prop
    have hg_pos_cont : Continuous (deriv g_pos) := by
      have : deriv g_pos = fun u ↦ q_pos u * deriv φ u +
          ((3 * u ^ 2 - 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) * φ u :=
        funext fun u ↦ (hg_pos_d u).deriv
      rwa [this]
    have hg_neg_cont : Continuous (deriv g_neg) := by
      have : deriv g_neg = fun u ↦ q_neg u * deriv φ u +
          ((3 * u ^ 2 + 6 * Real.pi * u + 2 * Real.pi ^ 2) / 16) * φ u :=
        funext fun u ↦ (hg_neg_d u).deriv
      rwa [this]
    have hae_ne : ∀ a : ℝ, ∀ᵐ u ∂volume, u ≠ a := fun a ↦ by rw [ae_iff]; simp
    have hae_pos : ∀ᵐ u ∂volume, u ∈ Set.uIoc 0 Real.pi → F u = deriv g_pos u := by
      filter_upwards [hae_ne Real.pi] with u hupi hu
      rw [Set.uIoc_of_le hpi.le] at hu
      have hu_ioo : u ∈ Ioo 0 Real.pi := ⟨hu.1, lt_of_le_of_ne hu.2 hupi⟩
      rw [(hg_pos_d u).deriv]; dsimp only [F]; rw [heq_on hu_ioo, hd1 u hu_ioo, cStar_sq]
      dsimp only [q_pos]; ring
    have hae_neg : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-Real.pi) 0 → F u = deriv g_neg u := by
      filter_upwards [hae_ne 0] with u hu0 hu
      rw [Set.uIoc_of_le (neg_nonpos.mpr hpi.le)] at hu
      have hu_ioo : u ∈ Ioo (-Real.pi) 0 := ⟨hu.1, lt_of_le_of_ne hu.2 hu0⟩
      rw [(hg_neg_d u).deriv]; dsimp only [F]; rw [heq_neg hu_ioo, hd1_neg u hu_ioo, cStar_sq]
      dsimp only [q_neg]; ring
    have hint_pos : IntervalIntegrable F volume 0 Real.pi :=
      (hg_pos_cont.intervalIntegrable 0 Real.pi).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_pos.mono fun _ h hm ↦ (h hm).symm))
    have hint_neg : IntervalIntegrable F volume (-Real.pi) 0 :=
      (hg_neg_cont.intervalIntegrable (-Real.pi) 0).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (hae_neg.mono fun _ h hm ↦ (h hm).symm))
    have hi_pos : ∫ u in (0 : ℝ)..Real.pi, F u = 0 := by
      rw [intervalIntegral.integral_congr_ae hae_pos,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ (hg_pos_d u).differentiableAt.hasDerivAt)
          (hg_pos_cont.intervalIntegrable 0 Real.pi)]
      dsimp only [g_pos, q_pos]; ring
    have hi_neg : ∫ u in (-Real.pi)..0, F u = 0 := by
      rw [intervalIntegral.integral_congr_ae hae_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ (hg_neg_d u).differentiableAt.hasDerivAt)
          (hg_neg_cont.intervalIntegrable (-Real.pi) 0)]
      dsimp only [g_neg, q_neg]; ring
    change ∫ u in (-Real.pi)..Real.pi, F u = 0
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos, hi_neg, hi_pos,
      add_zero]

/-! ### Lemma 1 and the zero-mean constraint -/

/-- Derivative of $t \mapsto E(\eta(t), \eta'(t))$ along a $C^2$ curve. -/
lemma hasDerivAt_firstIntegral {c u : ℝ} {η : ℝ → ℝ}
    (h1 : HasDerivAt η (deriv η u) u) (h2 : HasDerivAt (deriv η) (deriv (deriv η) u) u) :
    HasDerivAt (fun t ↦ firstIntegral c (η t) (deriv η t))
      (deriv η u * ((c ^ 2 - 2 * η u) * deriv (deriv η) u - (deriv η u) ^ 2 + η u)) u := by
  have hd := (((hasDerivAt_const u (c ^ 2)).sub (h1.const_mul 2)).const_mul (1 / 2 : ℝ)).mul
    (h2.pow 2) |>.add ((h1.pow 2).const_mul (1 / 2 : ℝ))
  exact hd.congr_deriv
    (by simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)

/-- **Lemma 1** (`lemma-1`): Along every $C^2(a, b)$ solution of the stationary traveling wave
ODE, the first integral $E(\eta, \eta')$ is constant on $(a, b)$. -/
theorem lemma_1_first_integral_const {c a b : ℝ} {η : ℝ → ℝ} (_hab : a < b)
    (hode : IsTravelingWaveODEOn c η (Ioo a b)) :
    ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b,
      firstIntegral c (η u) (deriv η u) = firstIntegral c (η v) (deriv η v) := by
  have hd1_on : ContDiffOn ℝ 1 (deriv η) (Ioo a b) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hode.1).2.2
  intro u hu v hv; wlog huv : u ≤ v generalizing u v
  · exact (this v hv u hu (le_of_not_ge huv)).symm
  have hsub : Icc u v ⊆ Ioo a b := Icc_subset_Ioo hu.1 hv.2
  have hcont_fi : ContinuousOn (fun t ↦ firstIntegral c (η t) (deriv η t)) (Icc u v) := by
    have h1c := hode.1.continuousOn.mono hsub; have h2c := hd1_on.continuousOn.mono hsub
    unfold firstIntegral; fun_prop
  exact (eq_of_hasDerivAt_zero_Icc huv hcont_fi fun x hx ↦ by
    have hx' : x ∈ Ioo a b := hsub (Ioo_subset_Icc_self hx)
    have hd := hasDerivAt_firstIntegral (c := c)
      ((hode.1.differentiableOn (by decide)).differentiableAt (isOpen_Ioo.mem_nhds hx')).hasDerivAt
      ((hd1_on.differentiableOn (by decide)).differentiableAt (isOpen_Ioo.mem_nhds hx')).hasDerivAt
    rw [hode.2 x hx', mul_zero] at hd; exact hd).symm

/-- On all of $\mathbb{R}$, every $C^2(\mathbb{R})$ solution of the traveling wave ODE has a
constant energy level $\mathcal{E} \in \mathbb{R}$. -/
theorem firstIntegral_const_of_univ {c : ℝ} {η : ℝ → ℝ}
    (hode : IsTravelingWaveODEOn c η univ) :
    ∃ ℰ : ℝ, ∀ u : ℝ, firstIntegral c (η u) (deriv η u) = ℰ :=
  ⟨firstIntegral c (η 0) (deriv η 0), fun u ↦
    lemma_1_first_integral_const
      (by linarith [min_le_max (a := u) (b := 0)] : min u 0 - 1 < max u 0 + 1)
      ⟨hode.1.mono (subset_univ _), fun x _ ↦ hode.2 x trivial⟩
      u ⟨by linarith [min_le_left u 0], by linarith [le_max_left u 0]⟩
      0 ⟨by linarith [min_le_right u 0], by linarith [le_max_right u 0]⟩⟩

/-- Any $2\pi$-periodic $C^2(\mathbb{R})$ solution of the stationary equation automatically
satisfies the zero-mean constraint $\int_{-\pi}^{\pi} (\eta(u) + (\eta'(u))^2)\,du = 0$
(`zero-mean-toy`). -/
theorem zero_mean_constraint_of_periodic_ode {c : ℝ} {η : ℝ → ℝ}
    (hper : Function.Periodic η (2 * Real.pi)) (hode : IsTravelingWaveODEOn c η univ) :
    ∫ u in (-Real.pi)..Real.pi, (η u + (deriv η u) ^ 2) = 0 := by
  have hc2 : ContDiff ℝ 2 η := contDiffOn_univ.mp hode.1
  have h1 : Differentiable ℝ η := hc2.differentiable (by decide)
  have h2 : Differentiable ℝ (deriv η) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2.differentiable (by decide)
  have hftc := integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
    (fun u _ ↦ (((hasDerivAt_const u (c ^ 2)).sub ((h1 u).hasDerivAt.const_mul 2)).mul
      (h2 u).hasDerivAt).congr_deriv (by
        dsimp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
        linear_combination hode.2 u trivial))
    ((h1.continuous.add (h2.continuous.pow 2)).neg.intervalIntegrable _ _)
  have hper_fn : (fun t ↦ η (t + 2 * Real.pi)) = η := funext fun t ↦ hper t
  have hper_d : Function.Periodic (deriv η) (2 * Real.pi) := fun x ↦ by
    have hd := ((h1 (x + 2 * Real.pi)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (2 * Real.pi))).congr_deriv (by ring)
    have hd' : HasDerivAt (fun t ↦ η (t + 2 * Real.pi)) (deriv η x) x := by
      simpa only [hper_fn] using (h1 x).hasDerivAt
    exact hd.unique hd'
  have h1' : η Real.pi = η (-Real.pi) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hper (-Real.pi)
  have h2' : deriv η Real.pi = deriv η (-Real.pi) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hper_d (-Real.pi)
  simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, h1', h2',
    sub_self, intervalIntegral.integral_neg, neg_eq_zero] at hftc
  exact hftc

/-! ### Lemma 2: Phase-plane energy range, critical parabola, and supercritical nonexistence -/

/-- **Lemma 2 (Part 1)** (`lemma-2`): For $c > 0$, every nonconstant $2\pi$-periodic $C^2$
solution $\eta$ has constant energy $\mathcal{E} \in (0, \mathcal{E}_c)$ and satisfies
$|\eta(u)| \le \sqrt{2\mathcal{E}}$ and $\eta(u) < \frac{c^2}{2}$ for all $u \in \mathbb{R}$. -/
theorem lemma_2_smooth_periodic_energy_range {c : ℝ} {η : ℝ → ℝ} (hc : 0 < c)
    (hnonconst : ∃ u v, η u ≠ η v) (hper : Function.Periodic η (2 * Real.pi))
    (hode : IsTravelingWaveODEOn c η univ) :
    ∃ ℰ ∈ Ioo 0 (energyCrit c),
      (∀ u : ℝ, firstIntegral c (η u) (deriv η u) = ℰ) ∧
      (∀ u : ℝ, |η u| ≤ Real.sqrt (2 * ℰ) ∧ η u < c ^ 2 / 2) := by
  obtain ⟨ℰ, hℰ_eq⟩ := firstIntegral_const_of_univ hode
  have hcont : Continuous η := (contDiffOn_univ.mp hode.1).continuous
  obtain ⟨u_max, _, hu_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by positivity))
    (hcont.continuousOn : ContinuousOn η (Icc 0 (2 * Real.pi)))
  obtain ⟨u_min, _, hu_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by positivity))
    (hcont.continuousOn : ContinuousOn η (Icc 0 (2 * Real.pi)))
  have hshift : ∀ u : ℝ, ∃ y ∈ Icc 0 (2 * Real.pi), η u = η y := fun u ↦ by
    set y := toIocMod Real.two_pi_pos 0 u
    obtain ⟨_, z, hz⟩ := (toIocMod_eq_iff (hp := Real.two_pi_pos)).mp (rfl : y = y)
    exact ⟨y, Ioc_subset_Icc_self (by simpa using toIocMod_mem_Ioc Real.two_pi_pos 0 u),
      hz ▸ hper.zsmul z y⟩
  have hglobal_max : ∀ u, η u ≤ η u_max := fun u ↦ by
    obtain ⟨y, hy, heq⟩ := hshift u; exact heq ▸ hu_max hy
  have hglobal_min : ∀ u, η u_min ≤ η u := fun u ↦ by
    obtain ⟨y, hy, heq⟩ := hshift u; exact heq ▸ hu_min hy
  have hmax_loc : IsLocalMax η u_max := Filter.Eventually.of_forall hglobal_max
  have hderiv_max : deriv η u_max = 0 := hmax_loc.deriv_eq_zero
  have hderiv_min : deriv η u_min = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hglobal_min)
  have hmax_sq : η u_max ^ 2 = 2 * ℰ := by
    have := hℰ_eq u_max; simp only [firstIntegral, hderiv_max] at this; linarith
  have hmin_sq : η u_min ^ 2 = 2 * ℰ := by
    have := hℰ_eq u_min; simp only [firstIntegral, hderiv_min] at this; linarith
  have hmin_lt_max : η u_min < η u_max := by
    refine lt_of_le_of_ne (hglobal_min u_max) fun heq ↦ ?_
    obtain ⟨u, v, huv⟩ := hnonconst
    exact huv ((le_antisymm (hglobal_max u) (heq ▸ hglobal_min u)).trans
      (le_antisymm (hglobal_max v) (heq ▸ hglobal_min v)).symm)
  have hℰ_pos : 0 < ℰ := by
    refine lt_of_le_of_ne (by nlinarith [sq_nonneg (η u_max)]) fun h0 ↦ ?_
    have hmax0 : η u_max = 0 := by nlinarith
    have hmin0 : η u_min = 0 := by nlinarith
    linarith
  have hmax_eq : η u_max = Real.sqrt (2 * ℰ) := by rw [← hmax_sq, Real.sqrt_sq (by nlinarith)]
  have hmin_eq : η u_min = -Real.sqrt (2 * ℰ) := by
    rw [hmax_eq] at hmin_lt_max; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * ℰ)]
  have hd2_nonpos : deriv (deriv η) u_max ≤ 0 :=
    TauCeti.deriv_deriv_nonpos_of_isLocalMax hcont.continuousAt hmax_loc
  have hode_max := hode.2 u_max trivial; rw [hderiv_max, hmax_eq] at hode_max
  have hsqrt_pos : 0 < Real.sqrt (2 * ℰ) := Real.sqrt_pos.mpr (by positivity)
  have hsub_pos : 0 < c ^ 2 - 2 * Real.sqrt (2 * ℰ) := by
    by_contra hle; push Not at hle; have := mul_nonneg_of_nonpos_of_nonpos hle hd2_nonpos; linarith
  have hℰ_lt : ℰ < energyCrit c := by
    have h2 : (2 * Real.sqrt (2 * ℰ)) ^ 2 < (c ^ 2) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at h2; unfold energyCrit; linarith
  refine ⟨ℰ, ⟨hℰ_pos, hℰ_lt⟩, hℰ_eq, fun u ↦ ⟨abs_le.mpr ⟨hmin_eq ▸ hglobal_min u,
    hmax_eq ▸ hglobal_max u⟩, ?_⟩⟩
  calc η u ≤ η u_max := hglobal_max u
    _ = Real.sqrt (2 * ℰ) := hmax_eq
    _ < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ_lt

/-- Every shifted parabola $\eta(u) = -\frac{c^2}{2} + \frac{(u - u_0)^2}{8}$ solves the
stationary traveling wave ODE on $\mathbb{R}$ with critical energy $\mathcal{E}_c = c^4 / 8$. -/
theorem critical_parabola_solves_ode {c u₀ : ℝ} :
    IsTravelingWaveODEOn c (fun u ↦ -c ^ 2 / 2 + (u - u₀) ^ 2 / 8) univ ∧
      ∀ u : ℝ, firstIntegral c (-c ^ 2 / 2 + (u - u₀) ^ 2 / 8)
        (deriv (fun u ↦ -c ^ 2 / 2 + (u - u₀) ^ 2 / 8) u) = energyCrit c := by
  let f : ℝ → ℝ := fun u ↦ -c ^ 2 / 2 + (u - u₀) ^ 2 / 8
  have hsmooth : ContDiff ℝ ⊤ f := by unfold f; fun_prop
  have hd1 : ∀ u : ℝ, deriv f u = (u - u₀) / 4 := fun u ↦ by
    rw [show f = fun t ↦ (-c ^ 2 / 2 + u₀ ^ 2 / 8) + (-u₀ / 4) * t + (1 / 8 : ℝ) * t ^ 2 from
      funext fun t ↦ by dsimp only [f]; ring, (hasDerivAt_quad _ _ _ u).deriv]; ring
  have hd2 : ∀ u : ℝ, deriv (deriv f) u = 1 / 4 := fun u ↦ by
    rw [show deriv f = fun t ↦ (-u₀ / 4) + (1 / 4) * t + 0 * t ^ 2 from
      funext fun t ↦ by rw [hd1 t]; ring, (hasDerivAt_quad _ _ _ u).deriv]; ring
  refine ⟨⟨(hsmooth.of_le le_top).contDiffOn, fun u _ ↦ ?_⟩, fun u ↦ ?_⟩
  · rw [hd1 u, hd2 u]; ring
  · rw [hd1 u]; unfold firstIntegral energyCrit; ring

/-- **Lemma 2 (Part 2)** (`lemma-2`, `parabola`): For $c > 0$, any $C^2(\mathbb{R})$ solution
of the traveling wave ODE with critical energy $E(\eta, \eta') = \mathcal{E}_c$ is a shifted
parabola $\eta(u) = -\frac{c^2}{2} + \frac{(u - u_0)^2}{8}$. -/
theorem lemma_2_critical_parabola {c : ℝ} {η : ℝ → ℝ} (hc : 0 < c)
    (hode : IsTravelingWaveODEOn c η univ)
    (henergy : ∀ u : ℝ, firstIntegral c (η u) (deriv η u) = energyCrit c) :
    ∃ u₀ : ℝ, ∀ u : ℝ, η u = -c ^ 2 / 2 + (u - u₀) ^ 2 / 8 := by
  have hc2 : ContDiff ℝ 2 η := contDiffOn_univ.mp hode.1
  have h1 : Differentiable ℝ η := hc2.differentiable (by decide)
  have h2 : Differentiable ℝ (deriv η) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2.differentiable (by decide)
  have hquad : ∀ u : ℝ,
      (c ^ 2 - 2 * η u) * ((deriv η u) ^ 2 - (1 / 4 : ℝ) * (c ^ 2 + 2 * η u)) = 0 := fun u ↦ by
    have he := henergy u; unfold firstIntegral energyCrit at he; linarith
  have hd2_on_ne : ∀ u : ℝ, c ^ 2 - 2 * η u ≠ 0 → deriv (deriv η) u = 1 / 4 := fun u hne ↦ by
    have hq : (deriv η u) ^ 2 = (1 / 4 : ℝ) * (c ^ 2 + 2 * η u) := by
      linarith [(mul_eq_zero.mp (hquad u)).resolve_left hne]
    rcases eq_or_ne (deriv η u) 0 with hd0 | hdne
    · have hη_val : η u = -c ^ 2 / 2 := by rw [hd0] at hq; linarith
      have hode_u := hode.2 u trivial; rw [hη_val, hd0] at hode_u
      have hfac := (mul_eq_zero.mp
        (by linear_combination hode_u : (2 * c ^ 2) * (deriv (deriv η) u - 1 / 4) = 0)).resolve_left
        (by positivity)
      linarith
    · have hopen : IsOpen {x : ℝ | c ^ 2 - 2 * η x ≠ 0} :=
        isOpen_ne.preimage (continuous_const.sub (continuous_const.mul h1.continuous))
      have heq_nhds : (fun x ↦ (1 / 4 : ℝ) * (c ^ 2 + 2 * η x)) =ᶠ[𝓝 u]
          (fun x ↦ (deriv η x) ^ 2) := by
        filter_upwards [hopen.mem_nhds hne] with x hx
        linarith [(mul_eq_zero.mp (hquad x)).resolve_left hx]
      have hd_lhs : HasDerivAt (fun x ↦ (deriv η x) ^ 2) (2 * deriv η u * deriv (deriv η) u) u := by
        convert (h2 u).hasDerivAt.pow 2 using 1; norm_num
      have hd_rhs : HasDerivAt (fun x ↦ (1 / 4 : ℝ) * (c ^ 2 + 2 * η x))
          ((1 / 2 : ℝ) * deriv η u) u := by
        convert ((hasDerivAt_const u (c ^ 2)).add ((h1 u).hasDerivAt.const_mul 2)).const_mul
          (1 / 4 : ℝ) using 1; ring
      have heq_deriv := (hd_lhs.congr_of_eventuallyEq heq_nhds).unique hd_rhs
      have hfac := (mul_eq_zero.mp
        (by linarith : deriv η u * (2 * deriv (deriv η) u - 1 / 2) = 0)).resolve_left hdne
      linarith
  have hd2_all : ∀ u : ℝ, deriv (deriv η) u = 1 / 4 := fun u ↦ by
    by_cases hne : c ^ 2 - 2 * η u ≠ 0
    · exact hd2_on_ne u hne
    · push Not at hne; have hηu : η u = c ^ 2 / 2 := by linarith
      have hode_u := hode.2 u trivial; rw [hne, hηu] at hode_u
      have hd_ne : deriv η u ≠ 0 := fun hd0 ↦ by rw [hd0] at hode_u; nlinarith [sq_pos_of_pos hc]
      have hderiv_sub : HasDerivAt (fun x ↦ c ^ 2 - 2 * η x) (-2 * deriv η u) u := by
        convert (hasDerivAt_const u (c ^ 2)).sub ((h1 u).hasDerivAt.const_mul 2) using 1; ring
      obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp hderiv_sub) _
        (abs_pos.mpr (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hd_ne))
      have hev_ne : ∀ᶠ x in 𝓝[≠] u, c ^ 2 - 2 * η x ≠ 0 := by
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun x hdist hxu h0 ↦ ?_⟩
        have hs := hb hxu hdist; rw [slope_def_field, h0, hne, sub_zero, zero_div, Real.dist_eq,
          zero_sub, abs_neg, lt_self_iff_false] at hs; exact hs
      have hc_d2 : Continuous (deriv (deriv η)) :=
        ((contDiff_succ_iff_deriv (n := 0)).mp
          ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2).2.2.continuous
      exact tendsto_nhds_unique (hc_d2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr'
          (by filter_upwards [hev_ne] with x hx; exact (hd2_on_ne x hx).symm))
  have hd1_all : ∀ u : ℝ, deriv η u = deriv η 0 + u / 4 := fun u ↦ by
    have hconst := is_const_of_deriv_eq_zero (h2.sub (differentiable_fun_id.div_const 4)) fun x ↦ by
      have hd := (h2 x).hasDerivAt.sub (by simpa using (hasDerivAt_id x).div_const 4)
      rw [hd.deriv, hd2_all x]; ring
    have := hconst u 0; change deriv η u - u / 4 = deriv η 0 - 0 / 4 at this; linarith
  have hη_quad : ∀ u : ℝ, η u = η 0 + deriv η 0 * u + u ^ 2 / 8 := fun u ↦ by
    have hconst := is_const_of_deriv_eq_zero
      (h1.sub (by fun_prop : Differentiable ℝ fun t ↦ 0 + deriv η 0 * t + (1 / 8 : ℝ) * t ^ 2))
      fun x ↦ by
        rw [((h1 x).hasDerivAt.sub (hasDerivAt_quad 0 (deriv η 0) (1 / 8) x)).deriv, hd1_all x]
        ring
    have := hconst u 0
    change η u - (0 + deriv η 0 * u + (1 / 8 : ℝ) * u ^ 2) =
      η 0 - (0 + deriv η 0 * 0 + (1 / 8 : ℝ) * 0 ^ 2) at this; linarith
  have h0_rel : (deriv η 0) ^ 2 = (1 / 4 : ℝ) * (c ^ 2 + 2 * η 0) := by
    by_cases hne0 : c ^ 2 - 2 * η 0 = 0
    · have hη0 : η 0 = c ^ 2 / 2 := by linarith
      have hode0 := hode.2 0 trivial; rw [hne0, hη0] at hode0; linarith
    · linarith [(mul_eq_zero.mp (hquad 0)).resolve_left hne0]
  refine ⟨-4 * deriv η 0, fun u ↦ ?_⟩; rw [hη_quad u]; linarith

/-- **Lemma 2 (Part 3)** (`lemma-2`): For $c > 0$ and supercritical energy
$\mathcal{E} > \mathcal{E}_c$, there exists no bounded $C^2(\mathbb{R})$ solution of the
stationary traveling wave ODE with energy $\mathcal{E}$. -/
theorem lemma_2_supercritical_no_bounded_smooth {c ℰ : ℝ} {η : ℝ → ℝ} (_hc : 0 < c)
    (hℰ : energyCrit c < ℰ) (hode : IsTravelingWaveODEOn c η univ)
    (henergy : ∀ u : ℝ, firstIntegral c (η u) (deriv η u) = ℰ) :
    ¬ ∃ M : ℝ, ∀ u : ℝ, |η u| ≤ M := by
  rintro ⟨M, hM⟩; have hc2 : ContDiff ℝ 2 η := contDiffOn_univ.mp hode.1
  have h1 : Differentiable ℝ η := hc2.differentiable (by decide)
  have h2 : Differentiable ℝ (deriv η) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2.differentiable (by decide)
  have hM_nonneg : 0 ≤ M := (abs_nonneg (η 0)).trans (hM 0)
  have hℰ_sub : 0 < 2 * (ℰ - energyCrit c) := by linarith
  have hd2_lower : ∀ u : ℝ, 2 * (ℰ - energyCrit c) / (c ^ 2 + 2 * M) ^ 2 ≤ deriv (deriv η) u :=
    fun u ↦ by
      have hode_u := hode.2 u trivial; have he_u := henergy u; unfold firstIntegral at he_u
      have hid : (c ^ 2 - 2 * η u) ^ 2 * deriv (deriv η) u =
          (η u - c ^ 2 / 2) ^ 2 + 2 * (ℰ - energyCrit c) := by
        unfold energyCrit
        have hmul : (c ^ 2 - 2 * η u) * ((c ^ 2 - 2 * η u) * deriv (deriv η) u) =
            (c ^ 2 - 2 * η u) * ((deriv η u) ^ 2 - η u) := by
          linear_combination (c ^ 2 - 2 * η u) * hode_u
        calc (c ^ 2 - 2 * η u) ^ 2 * deriv (deriv η) u
            = (c ^ 2 - 2 * η u) * ((c ^ 2 - 2 * η u) * deriv (deriv η) u) := by ring
          _ = (c ^ 2 - 2 * η u) * (deriv η u) ^ 2 - (c ^ 2 - 2 * η u) * η u := by rw [hmul]; ring
          _ = (2 * ℰ - η u ^ 2) - (c ^ 2 - 2 * η u) * η u := by linarith
          _ = (η u - c ^ 2 / 2) ^ 2 + 2 * (ℰ - c ^ 4 / 8) := by ring
      have hnum : 2 * (ℰ - energyCrit c) ≤ (c ^ 2 - 2 * η u) ^ 2 * deriv (deriv η) u := by
        linarith [sq_nonneg (η u - c ^ 2 / 2)]
      have habs_le : |c ^ 2 - 2 * η u| ≤ c ^ 2 + 2 * M := by
        calc |c ^ 2 - 2 * η u| ≤ |c ^ 2| + |2 * η u| := abs_sub _ _
          _ = c ^ 2 + 2 * |η u| := by
            rw [abs_of_nonneg (sq_nonneg c), abs_mul, abs_of_pos (by norm_num)]
          _ ≤ c ^ 2 + 2 * M := by linarith [hM u]
      have hden_le : (c ^ 2 - 2 * η u) ^ 2 ≤ (c ^ 2 + 2 * M) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      have hden_pos : 0 < (c ^ 2 - 2 * η u) ^ 2 := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (sq_nonneg _), zero_mul] at hnum; linarith
      have hd2_pos : 0 < deriv (deriv η) u := by nlinarith
      rw [div_le_iff₀ (lt_of_lt_of_le hden_pos hden_le)]; nlinarith
  set δ : ℝ := 2 * (ℰ - energyCrit c) / (c ^ 2 + 2 * M) ^ 2; have hδ_pos : 0 < δ := by positivity
  have hd1_lower : ∀ u : ℝ, 0 ≤ u → deriv η 0 + δ * u ≤ deriv η u := fun u hu ↦ by
    have h := le_of_hasDerivAt_le hu (by fun_prop) h2.continuous.continuousOn
      (fun x _ ↦ hasDerivAt_quad 0 δ 0 x) (fun x _ ↦ (h2 x).hasDerivAt)
      (fun x _ ↦ by linarith [hd2_lower x])
    change 0 + δ * u + 0 * u ^ 2 - (0 + δ * 0 + 0 * 0 ^ 2) ≤ deriv η u - deriv η 0 at h; linarith
  have hη_lower : ∀ u : ℝ, 0 ≤ u → η 0 + deriv η 0 * u + δ * u ^ 2 / 2 ≤ η u := fun u hu ↦ by
    have h := le_of_hasDerivAt_le hu (by fun_prop) h1.continuous.continuousOn
      (fun x _ ↦ hasDerivAt_quad 0 (deriv η 0) (δ / 2) x) (fun x _ ↦ (h1 x).hasDerivAt)
      (fun x hx ↦ by linarith [hd1_lower x hx.1.le])
    change 0 + deriv η 0 * u + (δ / 2) * u ^ 2 - (0 + deriv η 0 * 0 + (δ / 2) * 0 ^ 2) ≤
      η u - η 0 at h; linarith
  set u : ℝ := max 1 (2 * (|deriv η 0| + |η 0| + M + 1) / δ)
  have hu_ge_one : 1 ≤ u := le_max_left _ _
  have hu1 : |deriv η 0| + |η 0| + M + 1 ≤ δ * u / 2 := by
    have := (div_le_iff₀ hδ_pos).mp (le_max_right 1 (2 * (|deriv η 0| + |η 0| + M + 1) / δ))
    linarith
  have h2' : -|deriv η 0| * u ≤ deriv η 0 * u := by nlinarith [neg_abs_le (deriv η 0)]
  have h3' : -|η 0| ≤ η 0 := neg_abs_le (η 0); have hu_sq : u ≤ u ^ 2 := by nlinarith
  have hbig : M < η 0 + deriv η 0 * u + δ * u ^ 2 / 2 := by
    nlinarith [abs_nonneg (deriv η 0), abs_nonneg (η 0)]
  linarith [hη_lower u (zero_le_one.trans hu_ge_one), (abs_le.mp (hM u)).2]

end Papers.arxiv_2406_06722
