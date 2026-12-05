module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Domains, Sublinear Reaction, Initial Data, and Exponents for $[F(p)]$

This module develops the foundational space-time domains, sublinear reaction $[u^p]^+$ and its
Hölder/concavity estimates, admissible initial data class $K^+(\mathbb{R})$ built on
`TauCeti.IsPiecewiseC1On`, spatially homogeneous background state $u_h(t)$, and critical and
transitional exponents for the one-dimensional sublinear Fujita evolution problem $[F(p)]$ studied
in Needham and Meyer (`arXiv:2411.07437v1`), using space-first coordinates `(x, t) : ℝ × ℝ` matching
`u(x, t)` in the source paper.

## Main declarations

* `Papers.«arxiv-2411.07437».parabolicDomain`, `Papers.«arxiv-2411.07437».parabolicDomainClosed`,
  `Papers.«arxiv-2411.07437».parabolicDomainInfty`,
  `Papers.«arxiv-2411.07437».parabolicDomainInftyClosed`,
  `Papers.«arxiv-2411.07437».parabolicSlab`, `Papers.«arxiv-2411.07437».parabolicSlabClosed`:
  space-time domains $D_T$, $\overline{D}_T$, $D_\infty$, $\overline{D}_\infty$,
  $\mathbb{R} \times (t_0, T]$, and $\mathbb{R} \times [t_0, T]$.
* `Papers.«arxiv-2411.07437».sublinearReaction`, `Papers.«arxiv-2411.07437».rpow_add_le_add_rpow`,
  `Papers.«arxiv-2411.07437».abs_sublinearReaction_sub_le`,
  `Papers.«arxiv-2411.07437».holderWith_sublinearReaction`,
  `Papers.«arxiv-2411.07437».continuous_sublinearReaction`,
  `Papers.«arxiv-2411.07437».sublinearReaction_sub_le_mul_rpow_max`,
  `Papers.«arxiv-2411.07437».sublinearReaction_add_le`: the sublinear reaction $[u^p]^+$, its
  degree-$p$ Hölder continuity, and its upper tangent (concavity) inequality on $(0, \infty)$.
* `Papers.«arxiv-2411.07437».IsPiecewiseC1`, `Papers.«arxiv-2411.07437».IsSublinearInitialData`,
  `Papers.«arxiv-2411.07437».supNorm`, `Papers.«arxiv-2411.07437».tentInitialData`,
  `Papers.«arxiv-2411.07437».isSublinearInitialData_tentInitialData`,
  `Papers.«arxiv-2411.07437».not_isSublinearInitialData_zero`,
  `Papers.«arxiv-2411.07437».not_isPiecewiseC1_sqrt_abs`: piecewise-$C^1$ regularity on
  `TauCeti.IsPiecewiseC1On`, admissible initial data class $K^+(\mathbb{R})$, uniform norm, explicit
  tent witness $\max(0, 1 - |x|)$, and negative benchmark checks.
* `Papers.«arxiv-2411.07437».homogeneousSublinearState`,
  `Papers.«arxiv-2411.07437».transitionalExponent`,
  `Papers.«arxiv-2411.07437».fujitaCriticalExponent`,
  `Papers.«arxiv-2411.07437».fujitaCriticalExponent_mul_transitionalExponent`: spatially
  homogeneous state $u_h(t) = ((1 - p)t)^{1/(1 - p)}$ and reciprocal exponents
  $p_c^-(N) = N/(N + 2)$ and $p_c^+(N) = 1 + 2/N$.

## Source correspondence

* `\label{sec:intro}` (`\tag{F1}`--`\tag{F3}`): `parabolicDomain`, `parabolicDomainClosed`,
  `parabolicDomainInfty`, `parabolicDomainInftyClosed`, `sublinearReaction`, `IsPiecewiseC1`,
  `IsSublinearInitialData`, `supNorm`.
* `\label{4}`: `homogeneousSublinearState`, `transitionalExponent`, `fujitaCriticalExponent`,
  `fujitaCriticalExponent_mul_transitionalExponent`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Parabolic Space-Time Domains -/

section Domains

/-- The parabolic space-time slab $D_T = \mathbb{R} \times (0, T]$ in space-first coordinates
`(x, t)`. -/
def parabolicDomain (T : ℝ) : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioc 0 T

/-- The closed parabolic space-time slab $\overline{D}_T = \mathbb{R} \times [0, T]$ in space-first
coordinates `(x, t)`. -/
def parabolicDomainClosed (T : ℝ) : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T

/-- The infinite parabolic space-time half-space $D_\infty = \mathbb{R} \times (0, \infty)$ in
space-first coordinates `(x, t)`. -/
def parabolicDomainInfty : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi 0

/-- The closed infinite parabolic space-time half-space
$\overline{D}_\infty = \mathbb{R} \times [0, \infty)$ in space-first coordinates `(x, t)`. -/
def parabolicDomainInftyClosed : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ici 0

/-- The shifted parabolic space-time slab $\mathbb{R} \times (t_0, T]$ in space-first coordinates
`(x, t)`. -/
def parabolicSlab (t₀ T : ℝ) : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioc t₀ T

/-- The closed shifted parabolic space-time slab $\mathbb{R} \times [t_0, T]$ in space-first
coordinates `(x, t)`. -/
def parabolicSlabClosed (t₀ T : ℝ) : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc t₀ T

theorem parabolicDomain_def (T : ℝ) : parabolicDomain T = Set.univ ×ˢ Set.Ioc 0 T := by rfl

theorem parabolicDomainClosed_def (T : ℝ) : parabolicDomainClosed T = Set.univ ×ˢ Set.Icc 0 T := by
  rfl

theorem parabolicDomainInfty_def : parabolicDomainInfty = Set.univ ×ˢ Set.Ioi 0 := by rfl

theorem parabolicDomainInftyClosed_def : parabolicDomainInftyClosed = Set.univ ×ˢ Set.Ici 0 := by
  rfl

theorem parabolicSlab_def (t₀ T : ℝ) : parabolicSlab t₀ T = Set.univ ×ˢ Set.Ioc t₀ T := by rfl

theorem parabolicSlabClosed_def (t₀ T : ℝ) : parabolicSlabClosed t₀ T = Set.univ ×ˢ Set.Icc t₀ T :=
  by rfl

@[simp, grind =]
theorem mem_parabolicDomain {T : ℝ} {p : ℝ × ℝ} :
    p ∈ parabolicDomain T ↔ 0 < p.2 ∧ p.2 ≤ T := by simp [parabolicDomain]

@[simp, grind =]
theorem mem_parabolicDomainClosed {T : ℝ} {p : ℝ × ℝ} :
    p ∈ parabolicDomainClosed T ↔ 0 ≤ p.2 ∧ p.2 ≤ T := by simp [parabolicDomainClosed]

@[simp, grind =]
theorem mem_parabolicDomainInfty {p : ℝ × ℝ} :
    p ∈ parabolicDomainInfty ↔ 0 < p.2 := by simp [parabolicDomainInfty]

@[simp, grind =]
theorem mem_parabolicDomainInftyClosed {p : ℝ × ℝ} :
    p ∈ parabolicDomainInftyClosed ↔ 0 ≤ p.2 := by simp [parabolicDomainInftyClosed]

@[simp, grind =]
theorem mem_parabolicSlab {t₀ T : ℝ} {p : ℝ × ℝ} :
    p ∈ parabolicSlab t₀ T ↔ t₀ < p.2 ∧ p.2 ≤ T := by simp [parabolicSlab]

@[simp, grind =]
theorem mem_parabolicSlabClosed {t₀ T : ℝ} {p : ℝ × ℝ} :
    p ∈ parabolicSlabClosed t₀ T ↔ t₀ ≤ p.2 ∧ p.2 ≤ T := by simp [parabolicSlabClosed]

@[simp, grind =]
theorem parabolicSlab_zero (T : ℝ) : parabolicSlab 0 T = parabolicDomain T := by rfl

@[simp, grind =]
theorem parabolicSlabClosed_zero (T : ℝ) : parabolicSlabClosed 0 T = parabolicDomainClosed T := by
  rfl

/-- Every parabolic slab $\mathbb{R} \times (t_0, T]$ is contained in its closure
$\mathbb{R} \times [t_0, T]$. -/
theorem parabolicSlab_subset_closed (t₀ T : ℝ) :
    parabolicSlab t₀ T ⊆ parabolicSlabClosed t₀ T :=
  prod_mono le_rfl Ioc_subset_Icc_self

/-- Every parabolic domain $D_T$ is contained in $\overline{D}_T$. -/
theorem parabolicDomain_subset_closed (T : ℝ) :
    parabolicDomain T ⊆ parabolicDomainClosed T :=
  parabolicSlab_subset_closed 0 T

end Domains

/-! ### 2. Sublinear Reaction $[u^p]^+$ -/

section SublinearReaction

/-- The truncated power reaction $[u^p]^+$ equal to $u^p$ for $u \ge 0$ and $0$ for $u < 0$. -/
def sublinearReaction (p u : ℝ) : ℝ := if 0 ≤ u then u ^ p else 0

theorem sublinearReaction_def (p u : ℝ) : sublinearReaction p u = if 0 ≤ u then u ^ p else 0 := by
  rfl

@[simp]
theorem sublinearReaction_of_nonneg {p u : ℝ} (hu : 0 ≤ u) : sublinearReaction p u = u ^ p := by
  simp [sublinearReaction, hu]

@[simp]
theorem sublinearReaction_of_neg {p u : ℝ} (hu : u < 0) : sublinearReaction p u = 0 := by
  simp [sublinearReaction, hu.not_ge]

/-- For $p > 0$ and $u \le 0$, the reaction $[u^p]^+$ vanishes. -/
theorem sublinearReaction_of_nonpos {p u : ℝ} (hp : 0 < p) (hu : u ≤ 0) :
    sublinearReaction p u = 0 := by
  rcases hu.lt_or_eq with hlt | rfl
  · exact sublinearReaction_of_neg hlt
  · simp [sublinearReaction, Real.zero_rpow hp.ne']

theorem sublinearReaction_zero {p : ℝ} (hp : 0 < p) : sublinearReaction p 0 = 0 :=
  sublinearReaction_of_nonpos hp le_rfl

/-- The reaction $[u^p]^+$ is everywhere nonnegative for all real $p$ and $u$. -/
theorem sublinearReaction_nonneg (p u : ℝ) : 0 ≤ sublinearReaction p u := by
  by_cases hu : 0 ≤ u
  · simpa [sublinearReaction_of_nonneg hu] using Real.rpow_nonneg hu p
  · simp [sublinearReaction_of_neg (not_le.mp hu)]

/-- For $p > 0$, the reaction $[u^p]^+$ is strictly positive if and only if $u > 0$. -/
theorem sublinearReaction_pos_iff {p u : ℝ} (hp : 0 < p) :
    0 < sublinearReaction p u ↔ 0 < u := by
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · by_contra hle
    exact (sublinearReaction_of_nonpos hp (not_lt.mp hle) ▸ h).false
  · rw [sublinearReaction_of_nonneg hu.le]
    exact Real.rpow_pos_of_pos hu p

/-- For $p \ge 0$, the reaction $u \mapsto [u^p]^+$ is monotone on $\mathbb{R}$. -/
theorem sublinearReaction_mono {p : ℝ} (hp : 0 ≤ p) : Monotone (sublinearReaction p) := by
  intro a b hab
  by_cases hb : 0 ≤ b
  · by_cases ha : 0 ≤ a
    · simp only [sublinearReaction_of_nonneg ha, sublinearReaction_of_nonneg hb]
      exact Real.rpow_le_rpow ha hab hp
    · simp only [sublinearReaction_of_neg (not_le.mp ha), sublinearReaction_of_nonneg hb]
      exact Real.rpow_nonneg hb p
  · have ha : a < 0 := hab.trans_lt (not_le.mp hb)
    simp [sublinearReaction_of_neg ha, sublinearReaction_of_neg (not_le.mp hb)]

/-- Subadditivity $(a + b)^p \le a^p + b^p$ for $a, b \ge 0$ and $0 < p \le 1$. -/
theorem rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (a + b) ^ p ≤ a ^ p + b ^ p :=
  Real.rpow_add_le_add_rpow ha hb hp₀.le hp₁

/-- Global $p$-Hölder difference bound $|[u^p]^+ - [v^p]^+| \le |u - v|^p$ for $0 < p \le 1$. -/
theorem abs_sublinearReaction_sub_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) (u v : ℝ) :
    |sublinearReaction p u - sublinearReaction p v| ≤ |u - v| ^ p := by
  wlog hvu : v ≤ u generalizing u v
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact this v u (le_of_not_ge hvu)
  have hsub : 0 ≤ u - v := sub_nonneg.mpr hvu
  rw [abs_of_nonneg (sub_nonneg.mpr (sublinearReaction_mono hp₀.le hvu)), abs_of_nonneg hsub]
  by_cases hu : u ≤ 0
  · rw [sublinearReaction_of_nonpos hp₀ hu, sublinearReaction_of_nonpos hp₀ (hvu.trans hu),
      sub_zero]
    exact Real.rpow_nonneg hsub p
  · push Not at hu
    by_cases hv : v ≤ 0
    · rw [sublinearReaction_of_nonneg hu.le, sublinearReaction_of_nonpos hp₀ hv, sub_zero]
      exact Real.rpow_le_rpow hu.le (by linarith) hp₀.le
    · push Not at hv
      rw [sublinearReaction_of_nonneg hu.le, sublinearReaction_of_nonneg hv.le]
      have hadd := rpow_add_le_add_rpow hv.le hsub hp₀ hp₁
      rw [add_sub_cancel] at hadd
      linarith

/-- For $0 < p \le 1$, `sublinearReaction p` is globally Hölder continuous of exponent $p$ with
constant $1$. -/
theorem holderWith_sublinearReaction {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    HolderWith 1 ⟨p, hp₀.le⟩ (sublinearReaction p) := by
  intro u v
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  change ENNReal.ofReal (dist (sublinearReaction p u) (sublinearReaction p v)) ≤
    ENNReal.ofReal (dist u v) ^ p
  rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp₀.le]
  exact ENNReal.ofReal_le_ofReal
    (by simpa only [Real.dist_eq] using abs_sublinearReaction_sub_le hp₀ hp₁ u v)

/-- For every $p > 0$, the reaction $u \mapsto [u^p]^+$ is continuous on $\mathbb{R}$. -/
theorem continuous_sublinearReaction {p : ℝ} (hp₀ : 0 < p) :
    Continuous (sublinearReaction p) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ sublinearReaction_of_neg hy)
  · rw [ContinuousAt, sublinearReaction_zero hp₀]
    have hpow : Tendsto (fun y : ℝ ↦ |y| ^ p) (𝓝 0) (𝓝 0) := by
      have h := (continuous_abs.rpow_const fun _ ↦ Or.inr hp₀.le).continuousAt (x := (0 : ℝ))
      simpa [Real.zero_rpow hp₀.ne'] using h.tendsto
    refine squeeze_zero_norm (fun y ↦ ?_) hpow
    by_cases hy : 0 ≤ y
    · simp [sublinearReaction_of_nonneg hy, abs_of_nonneg hy, abs_of_nonneg (Real.rpow_nonneg hy p)]
    · simp [sublinearReaction_of_neg (not_le.mp hy), Real.rpow_nonneg (abs_nonneg y) p]
  · have hpow : ContinuousAt (fun y : ℝ ↦ y ^ p) x :=
      ContinuousAt.rpow_const continuousAt_id (Or.inl hx.ne')
    exact hpow.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y (hy : 0 < y) ↦
        sublinearReaction_of_nonneg hy.le)

/-- Concavity upper-tangent bound on $(0, \infty)$: for $0 < p < 1$ and $b > 0$,
$[a^p]^+ - [b^p]^+ \le p b^{p - 1} \max(a - b, 0)$ for all $a \in \mathbb{R}$. -/
theorem sublinearReaction_sub_le_mul_rpow_max {p a b : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hb : 0 < b) :
    sublinearReaction p a - sublinearReaction p b ≤ p * b ^ (p - 1) * max (a - b) 0 := by
  by_cases hab : a ≤ b
  · rw [max_eq_right (sub_nonpos.mpr hab), mul_zero]
    exact sub_nonpos.mpr (sublinearReaction_mono hp₀.le hab)
  · push Not at hab
    have ha : 0 < a := hb.trans hab
    rw [sublinearReaction_of_nonneg ha.le, sublinearReaction_of_nonneg hb.le,
      max_eq_left (sub_pos.mpr hab).le]
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Icc b a) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl (hb.trans_le hx.1).ne'
    have hderiv : ∀ x ∈ Ioo b a, HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      fun x hx ↦ by simpa using (hasDerivAt_id x).rpow_const (Or.inl (hb.trans hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ p)
      (fun x ↦ p * x ^ (p - 1)) hab hcont hderiv
    have hc_le : c ^ (p - 1) ≤ b ^ (p - 1) := by
      rw [show p - 1 = -(1 - p) by ring, Real.rpow_neg (hb.trans hc.1).le, Real.rpow_neg hb.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hb _) (Real.rpow_le_rpow hb.le hc.1.le (by linarith))
    have hsub_pos : 0 < a - b := sub_pos.mpr hab
    rw [eq_div_iff hsub_pos.ne'] at hslope
    nlinarith [mul_le_mul_of_nonneg_left hc_le hp₀.le]

/-- Concavity upper-tangent bound $[ (b + w)^p ]^+ \le b^p + p b^{p - 1} w$ for $0 < p < 1$,
$b > 0$, and $w \ge 0$. -/
theorem sublinearReaction_add_le {p b w : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hb : 0 < b)
    (hw : 0 ≤ w) :
    sublinearReaction p (b + w) ≤ b ^ p + p * b ^ (p - 1) * w := by
  have h := sublinearReaction_sub_le_mul_rpow_max (a := b + w) hp₀ hp₁ hb
  rw [sublinearReaction_of_nonneg hb.le, add_sub_cancel_left, max_eq_left hw] at h
  linarith

end SublinearReaction

/-! ### 3. Admissible Initial Data $K^+(\mathbb{R})$ & Supremum Norm -/

section InitialData

/-- Global piecewise $C^1$ regularity $PC^1(\mathbb{R})$, defined via the canonical upstream carrier
`TauCeti.IsPiecewiseC1On` on every compact interval. -/
def IsPiecewiseC1 (u₀ : ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, TauCeti.IsPiecewiseC1On u₀ a b

theorem isPiecewiseC1_def (u₀ : ℝ → ℝ) :
    IsPiecewiseC1 u₀ = ∀ a b : ℝ, TauCeti.IsPiecewiseC1On u₀ a b := by rfl

@[simp, grind =]
theorem isPiecewiseC1_iff {u₀ : ℝ → ℝ} :
    IsPiecewiseC1 u₀ ↔ ∀ a b : ℝ, TauCeti.IsPiecewiseC1On u₀ a b := by rfl

/-- Partition extraction for `IsPiecewiseC1`: on every compact interval $[a, b]$ with $a < b$, there
exists a strictly increasing partition $a = x_0 < x_1 < \dots < x_m = b$ such that $u_0$ is $C^1$ on
each closed subinterval $[x_i, x_{i+1}]$. -/
theorem IsPiecewiseC1.exists_partition {u₀ : ℝ → ℝ} (hu₀ : IsPiecewiseC1 u₀)
    {a b : ℝ} (hab : a < b) :
    ∃ (m : ℕ) (pts : Fin (m + 1) → ℝ),
      StrictMono pts ∧ pts 0 = a ∧ pts (Fin.last m) = b ∧
      ∀ i : Fin m, ContDiffOn ℝ 1 u₀ (Set.Icc (pts i.castSucc) (pts i.succ)) := by
  classical
  obtain ⟨bp, hbp_sub, hC1⟩ := (hu₀ a b).exists_breakpoints
  rw [min_eq_left hab.le, max_eq_right hab.le] at hbp_sub
  let S : Finset ℝ := {a, b} ∪ bp
  have haS : a ∈ S := Finset.mem_union_left _ (Finset.mem_insert_self a {b})
  have hbS : b ∈ S :=
    Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hcard_ge : 2 ≤ S.card :=
    Finset.card_pair hab.ne ▸ Finset.card_le_card Finset.subset_union_left
  set m := S.card - 1
  have hm : S.card = m + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ S.card)).symm
  let emb := S.orderEmbOfFin hm
  have hS_bounds : ∀ z ∈ S, a ≤ z ∧ z ≤ b := by
    intro z hz
    rcases Finset.mem_union.mp hz with hpair | hbp
    · rcases Finset.mem_insert.mp hpair with rfl | hb'
      · exact ⟨le_rfl, hab.le⟩
      · rw [Finset.mem_singleton.mp hb']; exact ⟨hab.le, le_rfl⟩
    · have hz_ioo := hbp_sub hbp
      exact ⟨hz_ioo.1.le, hz_ioo.2.le⟩
  have hmem_range : ∀ z ∈ S, ∃ k : Fin (m + 1), emb k = z := fun z hz ↦ by
    have hzc : z ∈ (S : Set ℝ) := hz
    rwa [← Finset.range_orderEmbOfFin S hm] at hzc
  have h0 : emb 0 = a := by
    obtain ⟨k, hk⟩ := hmem_range a haS
    exact le_antisymm (hk ▸ emb.monotone (Fin.zero_le k))
      ((hS_bounds (emb 0) (Finset.orderEmbOfFin_mem S hm 0)).1)
  have hlast : emb (Fin.last m) = b := by
    obtain ⟨k, hk⟩ := hmem_range b hbS
    exact le_antisymm
      ((hS_bounds (emb (Fin.last m)) (Finset.orderEmbOfFin_mem S hm (Fin.last m))).2)
      (hk ▸ emb.monotone (Fin.le_last k))
  refine ⟨m, emb, emb.strictMono, h0, hlast, fun i ↦ ?_⟩
  have hsub : Icc (emb i.castSucc) (emb i.succ) ⊆ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact Icc_subset_Icc (h0 ▸ emb.monotone (Fin.zero_le _))
      (hlast ▸ emb.monotone (Fin.le_last _))
  refine hC1 (emb i.castSucc) (emb i.succ) hsub (Set.disjoint_left.mpr fun z hzbp hzioo ↦ ?_)
  obtain ⟨k, rfl⟩ := hmem_range z (Finset.mem_union_right _ hzbp)
  have hik1 : i.1 < k.1 := emb.strictMono.lt_iff_lt.mp hzioo.1
  have hik2 : k.1 < i.1 + 1 := emb.strictMono.lt_iff_lt.mp hzioo.2
  omega

/-- Negative benchmark: the unbounded-derivative cusp $x \mapsto \sqrt{|x|}$ is not in
$PC^1(\mathbb{R})$. -/
theorem not_isPiecewiseC1_sqrt_abs : ¬ IsPiecewiseC1 (fun x : ℝ ↦ √|x|) := by
  intro h
  obtain ⟨R, hR⟩ :=
    Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp (h 0 1).isBounded_image_deriv
  set M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  set x₀ : ℝ := 1 / (4 * M) ^ 2
  have hx₀_pos : 0 < x₀ := by positivity
  have hx₀_le : x₀ ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [le_max_right R 1]
  have hx₀_mem : x₀ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact ⟨hx₀_pos.le, hx₀_le⟩
  have hderiv : deriv (fun x : ℝ ↦ √|x|) x₀ = 2 * M := by
    have hev : (fun x : ℝ ↦ √|x|) =ᶠ[𝓝 x₀] fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx₀_pos) fun x (hx : 0 < x) ↦ by
        dsimp only
        rw [abs_of_pos hx, Real.sqrt_eq_rpow]
    have hd_rpow : HasDerivAt (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2))
        (((1 : ℝ) / 2) * x₀ ^ (-(1 : ℝ) / 2)) x₀ := by
      refine ((hasDerivAt_id x₀).rpow_const (Or.inl hx₀_pos.ne')).congr_deriv ?_
      rw [id_eq, one_mul, show (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 by ring]
    have hd := hd_rpow.congr_of_eventuallyEq hev
    rw [hd.deriv, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hx₀_pos.le,
      ← Real.sqrt_eq_rpow]
    have hsqrt : √x₀ = 1 / (4 * M) := by
      simp only [x₀, one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity : 0 ≤ 4 * M)]
    rw [hsqrt]
    field_simp [hM.ne']
    ring
  have hmem_ball := hR ⟨x₀, hx₀_mem, hderiv⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    at hmem_ball
  linarith [le_max_left R 1]

/-- Admissible initial data class $K^+(\mathbb{R})$ for the sublinear Fujita problem: continuous,
piecewise $C^1$, nontrivial, nonnegative, and compactly supported inside $[-1, 1]$. -/
def IsSublinearInitialData (u₀ : ℝ → ℝ) : Prop :=
  Continuous u₀ ∧ IsPiecewiseC1 u₀ ∧ (∃ x, u₀ x ≠ 0) ∧ (∀ x, 0 ≤ u₀ x) ∧
    tsupport u₀ ⊆ Set.Icc (-1) 1

theorem isSublinearInitialData_def (u₀ : ℝ → ℝ) :
    IsSublinearInitialData u₀ ↔
      Continuous u₀ ∧ IsPiecewiseC1 u₀ ∧ (∃ x, u₀ x ≠ 0) ∧ (∀ x, 0 ≤ u₀ x) ∧
        tsupport u₀ ⊆ Set.Icc (-1) 1 := by rfl

/-- Negative benchmark: the identically zero profile does not belong to $K^+(\mathbb{R})$. -/
theorem not_isSublinearInitialData_zero : ¬ IsSublinearInitialData 0 := by
  rintro ⟨-, -, ⟨x, hx⟩, -⟩
  exact hx rfl

/-- Uniform supremum norm $\|f\|_\infty = \sup_{x \in \mathbb{R}} |f(x)|$. -/
def supNorm (f : ℝ → ℝ) : ℝ := sSup (Set.range fun x ↦ |f x|)

theorem supNorm_def (f : ℝ → ℝ) : supNorm f = sSup (Set.range fun x ↦ |f x|) := by rfl

/-- `supNorm f` is nonnegative for every function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem supNorm_nonneg (f : ℝ → ℝ) : 0 ≤ supNorm f := by
  by_cases h : BddAbove (Set.range fun x ↦ |f x|)
  · exact (abs_nonneg (f 0)).trans (le_csSup h (Set.mem_range_self 0))
  · simp [supNorm, Real.sSup_of_not_bddAbove h]

namespace IsSublinearInitialData

variable {u₀ : ℝ → ℝ}

theorem continuous (hu₀ : IsSublinearInitialData u₀) : Continuous u₀ := hu₀.1

theorem isPiecewiseC1 (hu₀ : IsSublinearInitialData u₀) : IsPiecewiseC1 u₀ := hu₀.2.1

theorem exists_ne_zero (hu₀ : IsSublinearInitialData u₀) : ∃ x, u₀ x ≠ 0 := hu₀.2.2.1

theorem nonneg (hu₀ : IsSublinearInitialData u₀) (x : ℝ) : 0 ≤ u₀ x := hu₀.2.2.2.1 x

theorem tsupport_subset (hu₀ : IsSublinearInitialData u₀) : tsupport u₀ ⊆ Set.Icc (-1) 1 :=
  hu₀.2.2.2.2

/-- Every $u_0 \in K^+(\mathbb{R})$ vanishes outside $[-1, 1]$. -/
theorem eq_zero_of_notMem_Icc (hu₀ : IsSublinearInitialData u₀) {x : ℝ}
    (hx : x ∉ Set.Icc (-1) 1) : u₀ x = 0 :=
  Function.notMem_support.mp fun hmem ↦ hx (hu₀.tsupport_subset (subset_tsupport u₀ hmem))

/-- By continuity and support in $[-1, 1]$, $u_0(-1) = 0$. -/
theorem apply_neg_one (hu₀ : IsSublinearInitialData u₀) : u₀ (-1) = 0 := by
  have hne : (𝓝[<] (-1 : ℝ)).NeBot := nhdsLT_neBot (-1 : ℝ)
  have htend1 : Tendsto u₀ (𝓝[<] (-1 : ℝ)) (𝓝 (u₀ (-1))) :=
    hu₀.continuous.continuousAt.continuousWithinAt
  have htend0 : Tendsto u₀ (𝓝[<] (-1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun x (hx : x < -1) ↦
      (hu₀.eq_zero_of_notMem_Icc fun h ↦ hx.not_ge h.1).symm
  exact tendsto_nhds_unique htend1 htend0

/-- By continuity and support in $[-1, 1]$, $u_0(1) = 0$. -/
theorem apply_one (hu₀ : IsSublinearInitialData u₀) : u₀ 1 = 0 := by
  have hne : (𝓝[>] (1 : ℝ)).NeBot := nhdsGT_neBot (1 : ℝ)
  have htend1 : Tendsto u₀ (𝓝[>] (1 : ℝ)) (𝓝 (u₀ 1)) :=
    hu₀.continuous.continuousAt.continuousWithinAt
  have htend0 : Tendsto u₀ (𝓝[>] (1 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' <| eventually_nhdsWithin_of_forall fun x (hx : 1 < x) ↦
      (hu₀.eq_zero_of_notMem_Icc fun h ↦ hx.not_ge h.2).symm
  exact tendsto_nhds_unique htend1 htend0

/-- Every $u_0 \in K^+(\mathbb{R})$ vanishes whenever $|x| \ge 1$. -/
theorem eq_zero_of_abs_ge_one (hu₀ : IsSublinearInitialData u₀) {x : ℝ} (hx : 1 ≤ |x|) :
    u₀ x = 0 := by
  rcases hx.lt_or_eq with hlt | heq
  · exact hu₀.eq_zero_of_notMem_Icc fun hmem ↦ hlt.not_ge (abs_le.mpr ⟨hmem.1, hmem.2⟩)
  · rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
    · exact hu₀.apply_one
    · exact hu₀.apply_neg_one

/-- Every $u_0 \in K^+(\mathbb{R})$ is strictly positive at some point $x_0 \in (-1, 1)$. -/
theorem exists_pos_mem_Ioo (hu₀ : IsSublinearInitialData u₀) :
    ∃ x₀ ∈ Set.Ioo (-1) 1, 0 < u₀ x₀ := by
  obtain ⟨x₀, hx₀⟩ := hu₀.exists_ne_zero
  have hpos : 0 < u₀ x₀ := lt_of_le_of_ne' (hu₀.nonneg x₀) hx₀
  have habs : |x₀| < 1 := by
    by_contra hge
    exact hx₀ (hu₀.eq_zero_of_abs_ge_one (not_lt.mp hge))
  exact ⟨x₀, abs_lt.mp habs, hpos⟩

/-- Every $u_0 \in K^+(\mathbb{R})$ has compact topological support. -/
theorem hasCompactSupport (hu₀ : IsSublinearInitialData u₀) : HasCompactSupport u₀ :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport u₀) hu₀.tsupport_subset

/-- The range of $|u_0|$ is bounded above on $\mathbb{R}$. -/
theorem bddAbove_range_abs (hu₀ : IsSublinearInitialData u₀) :
    BddAbove (Set.range fun x ↦ |u₀ x|) :=
  hu₀.continuous.abs.bddAbove_range_of_hasCompactSupport
    (hu₀.hasCompactSupport.comp_left abs_zero)

/-- The range of $u_0$ is bounded above on $\mathbb{R}$. -/
theorem bddAbove_range (hu₀ : IsSublinearInitialData u₀) : BddAbove (Set.range u₀) := by
  have heq : (fun x ↦ |u₀ x|) = u₀ := funext fun x ↦ abs_of_nonneg (hu₀.nonneg x)
  exact heq ▸ hu₀.bddAbove_range_abs

/-- Pointwise bound $|u_0(x)| \le \|u_0\|_\infty$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem abs_le_supNorm (hu₀ : IsSublinearInitialData u₀) (x : ℝ) : |u₀ x| ≤ supNorm u₀ :=
  le_csSup hu₀.bddAbove_range_abs (Set.mem_range_self x)

/-- Pointwise bound $u_0(x) \le \|u_0\|_\infty$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem le_supNorm (hu₀ : IsSublinearInitialData u₀) (x : ℝ) : u₀ x ≤ supNorm u₀ :=
  (le_abs_self (u₀ x)).trans (hu₀.abs_le_supNorm x)

/-- Strict positivity $\|u_0\|_\infty > 0$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem supNorm_pos (hu₀ : IsSublinearInitialData u₀) : 0 < supNorm u₀ := by
  obtain ⟨x₀, _, hx₀⟩ := hu₀.exists_pos_mem_Ioo
  exact hx₀.trans_le (hu₀.le_supNorm x₀)

/-- Every $u_0 \in K^+(\mathbb{R})$ attains its supremum norm on $[-1, 1]$. -/
theorem exists_eq_supNorm (hu₀ : IsSublinearInitialData u₀) :
    ∃ x₀ ∈ Set.Icc (-1) 1, u₀ x₀ = supNorm u₀ := by
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨0, by norm_num, by norm_num⟩ hu₀.continuous.continuousOn
  refine ⟨x₀, hx₀, le_antisymm (hu₀.le_supNorm x₀) (csSup_le (Set.range_nonempty _) ?_)⟩
  rintro _ ⟨x, rfl⟩; dsimp only; rw [abs_of_nonneg (hu₀.nonneg x)]
  by_cases hx : x ∈ Set.Icc (-1) 1
  · exact isMaxOn_iff.mp hmax x hx
  · rw [hu₀.eq_zero_of_notMem_Icc hx]; exact hu₀.nonneg x₀

/-- Every $u_0 \in K^+(\mathbb{R})$ takes a value strictly below $\|u_0\|_\infty$. -/
theorem exists_lt_supNorm (hu₀ : IsSublinearInitialData u₀) :
    ∃ x₁ : ℝ, u₀ x₁ < supNorm u₀ :=
  ⟨1, hu₀.apply_one.symm ▸ hu₀.supNorm_pos⟩

/-- Every $u_0 \in K^+(\mathbb{R})$ is integrable with respect to Lebesgue measure on
$\mathbb{R}$. -/
theorem integrable (hu₀ : IsSublinearInitialData u₀) : Integrable u₀ volume :=
  hu₀.continuous.integrable_of_hasCompactSupport hu₀.hasCompactSupport

/-- Every $u_0 \in K^+(\mathbb{R})$ is interval-integrable on $[a, b]$ for all
$a, b \in \mathbb{R}$. -/
theorem intervalIntegrable (hu₀ : IsSublinearInitialData u₀) (a b : ℝ) :
    IntervalIntegrable u₀ volume a b :=
  hu₀.continuous.intervalIntegrable a b

/-- Since $\mathrm{supp}(u_0) \subseteq [-1, 1]$, the whole-line integral of $u_0$ equals
$\int_{-1}^1 u_0(s)\,ds$. -/
theorem integral_eq_intervalIntegral (hu₀ : IsSublinearInitialData u₀) :
    (∫ s, u₀ s) = ∫ s in (-1 : ℝ)..1, u₀ s := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      fun s hs ↦ hu₀.eq_zero_of_notMem_Icc hs]

/-- Strict positivity $\int_{-1}^1 u_0(s)\,ds > 0$ for $u_0 \in K^+(\mathbb{R})$. -/
theorem intervalIntegral_pos (hu₀ : IsSublinearInitialData u₀) :
    0 < ∫ s in (-1 : ℝ)..1, u₀ s := by
  obtain ⟨x₀, hx₀, hpos⟩ := hu₀.exists_pos_mem_Ioo
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ ↦ (0 : ℝ)) (g := u₀) (by norm_num : (-1 : ℝ) < 1)
    continuousOn_const hu₀.continuous.continuousOn (fun x _ ↦ hu₀.nonneg x)
    ⟨x₀, Ioo_subset_Icc_self hx₀, hpos⟩

private lemma abs_sub_le_of_partition {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) :
    ∀ (m : ℕ) (pts : Fin (m + 1) → ℝ), StrictMono pts →
      (∀ i : Fin m, ∀ x ∈ Icc (pts i.castSucc) (pts i.succ),
        ∀ y ∈ Icc (pts i.castSucc) (pts i.succ), |f y - f x| ≤ K * |y - x|) →
      ∀ x ∈ Icc (pts 0) (pts (Fin.last m)), ∀ y ∈ Icc (pts 0) (pts (Fin.last m)),
        x ≤ y → |f y - f x| ≤ K * (y - x)
  | 0, pts, _, _, x, hx, y, hy, _ => by
      have hxy : y = x := by
        have hlast : Fin.last 0 = (0 : Fin 1) := rfl
        rw [hlast] at hx hy
        linarith [hx.1, hx.2, hy.1, hy.2]
      subst hxy; simp
  | m + 1, pts, hmono, hseg, x, hx, y, hy, hxy => by
      let pts' : Fin (m + 1) → ℝ := fun j ↦ pts j.castSucc
      have hmono' : StrictMono pts' := fun j₁ j₂ hj ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr hj)
      have hseg' : ∀ j : Fin m, ∀ u ∈ Icc (pts' j.castSucc) (pts' j.succ),
          ∀ v ∈ Icc (pts' j.castSucc) (pts' j.succ), |f v - f u| ≤ K * |v - u| := by
        intro j
        have h2 : pts' j.succ = pts j.castSucc.succ := by simp [pts']
        rw [show pts' j.castSucc = pts j.castSucc.castSucc from rfl, h2]
        exact hseg j.castSucc
      have ih := abs_sub_le_of_partition hK m pts' hmono' hseg'
      set p := pts (Fin.last m).castSucc
      have hp0 : pts 0 ≤ p := hmono.monotone (Fin.zero_le _)
      have hp1 : p ≤ pts (Fin.last (m + 1)) :=
        Fin.succ_last m ▸ (hmono (Fin.last m).castSucc_lt_succ).le
      have hlast_seg := hseg (Fin.last m)
      rw [Fin.succ_last m] at hlast_seg
      by_cases hyp : y ≤ p
      · exact ih x ⟨hx.1, hxy.trans hyp⟩ y ⟨hy.1, hyp⟩ hxy
      · push Not at hyp
        by_cases hpx : p ≤ x
        · simpa [abs_of_nonneg (sub_nonneg.mpr hxy)] using
            hlast_seg x ⟨hpx, hx.2⟩ y ⟨hpx.trans hxy, hy.2⟩
        · push Not at hpx
          have h1 : |f p - f x| ≤ K * (p - x) := ih x ⟨hx.1, hpx.le⟩ p ⟨hp0, le_rfl⟩ hpx.le
          have h2 : |f y - f p| ≤ K * (y - p) := by
            simpa [abs_of_nonneg (sub_nonneg.mpr hyp.le)] using
              hlast_seg p ⟨le_rfl, hp1⟩ y ⟨hyp.le, hy.2⟩
          calc
            |f y - f x| = |(f y - f p) + (f p - f x)| := by ring_nf
            _ ≤ |f y - f p| + |f p - f x| := abs_add_le _ _
            _ ≤ K * (y - p) + K * (p - x) := add_le_add h2 h1
            _ = K * (y - x) := by ring

/-- Every $u_0 \in K^+(\mathbb{R})$ is globally Lipschitz (hence $1$-Hölder) on $\mathbb{R}$. -/
theorem exists_holderWith_one (hu₀ : IsSublinearInitialData u₀) :
    ∃ L : NNReal, HolderWith L 1 u₀ := by
  classical
  obtain ⟨m, pts, hmono, h0, hlast, hcd⟩ := hu₀.isPiecewiseC1.exists_partition
    (a := -1) (b := 1) (by norm_num)
  have hseg_lip : ∀ i : Fin m, ∃ Ki : ℝ, 0 ≤ Ki ∧
      ∀ x ∈ Icc (pts i.castSucc) (pts i.succ), ∀ y ∈ Icc (pts i.castSucc) (pts i.succ),
        |u₀ y - u₀ x| ≤ Ki * |y - x| := by
    intro i
    set a := pts i.castSucc
    set b := pts i.succ
    have hab : a < b := hmono i.castSucc_lt_succ
    have hcd_d : ContinuousOn (fun x ↦ ‖derivWithin u₀ (Icc a b) x‖) (Icc a b) :=
      ((hcd i).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm
    obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩ hcd_d
    refine ⟨‖derivWithin u₀ (Icc a b) x_max‖, norm_nonneg _, fun x hx y hy ↦ ?_⟩
    simpa [Real.norm_eq_abs] using
      (convex_Icc a b).norm_image_sub_le_of_norm_derivWithin_le
        ((hcd i).differentiableOn one_ne_zero) (fun z hz ↦ isMaxOn_iff.mp hmax z hz) hx hy
  choose Kseg hKseg_nonneg hKseg using hseg_lip
  set K : ℝ := ∑ i : Fin m, Kseg i
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ hKseg_nonneg i
  have hsegK : ∀ i : Fin m, ∀ x ∈ Icc (pts i.castSucc) (pts i.succ),
      ∀ y ∈ Icc (pts i.castSucc) (pts i.succ), |u₀ y - u₀ x| ≤ K * |y - x| := fun i x hx y hy ↦
    (hKseg i x hx y hy).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hKseg_nonneg j) (Finset.mem_univ i)) (abs_nonneg _))
  have hIcc : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |u₀ y - u₀ x| ≤ K * |y - x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact abs_sub_le_of_partition hK m pts hmono hsegK x (h0.symm ▸ hlast.symm ▸ hx)
        y (h0.symm ▸ hlast.symm ▸ hy) hxy
    · rw [abs_sub_comm (u₀ y) (u₀ x), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact abs_sub_le_of_partition hK m pts hmono hsegK y (h0.symm ▸ hlast.symm ▸ hy)
        x (h0.symm ▸ hlast.symm ▸ hx) hyx
  set clamp : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hclamp_mem : ∀ x, clamp x ∈ Icc (-1 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ x, u₀ (clamp x) = u₀ x := by
    intro x
    by_cases hx1 : x < -1
    · rw [show clamp x = -1 from max_eq_left ((min_le_right 1 x).trans hx1.le),
        hu₀.apply_neg_one, hu₀.eq_zero_of_notMem_Icc fun h ↦ hx1.not_ge h.1]
    · by_cases hx2 : 1 < x
      · rw [show clamp x = 1 by simp only [clamp, min_eq_left hx2.le]; norm_num,
          hu₀.apply_one, hu₀.eq_zero_of_notMem_Icc fun h ↦ hx2.not_ge h.2]
      · rw [show clamp x = x by simp [clamp, min_eq_right (not_lt.mp hx2),
          max_eq_right (not_lt.mp hx1)]]
  have hclamp_lip : ∀ x y, |clamp x - clamp y| ≤ |x - y| := by
    have hmax : ∀ a b : ℝ, |max (-1) a - max (-1) b| ≤ |a - b| := fun a b ↦ by
      rcases le_total (-1) a with ha | ha <;> rcases le_total (-1) b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_le]
        exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
      · rw [max_eq_left ha, max_eq_right hb, abs_le]
        exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
      · simp [max_eq_left ha, max_eq_left hb]
    have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b ↦ by
      rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
      · simp [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_le]
        exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
      · rw [min_eq_right ha, min_eq_left hb, abs_le]
        exact ⟨by linarith [neg_le_abs (a - b)], by linarith [abs_nonneg (a - b)]⟩
      · rw [min_eq_right ha, min_eq_right hb]
    exact fun x y ↦ (hmax _ _).trans (hmin x y)
  refine ⟨⟨K, hK⟩, (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).holderWith⟩
  change dist (u₀ x) (u₀ y) ≤ K * dist x y
  rw [Real.dist_eq, Real.dist_eq, ← hclamp_eq x, ← hclamp_eq y, abs_sub_comm]
  exact (hIcc (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)).trans
    (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hclamp_lip x y) hK)

end IsSublinearInitialData

/-- Explicit tent profile $u_0(x) = \max(0, 1 - |x|) \in K^+(\mathbb{R})$. -/
def tentInitialData (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem tentInitialData_def (x : ℝ) : tentInitialData x = max 0 (1 - |x|) := by rfl

/-- `tentInitialData` belongs to the admissible initial data class $K^+(\mathbb{R})$. -/
theorem isSublinearInitialData_tentInitialData : IsSublinearInitialData tentInitialData := by
  have hcont : Continuous tentInitialData :=
    continuous_const.max (continuous_const.sub continuous_abs)
  refine ⟨hcont, ?_, ⟨0, by simp [tentInitialData]⟩, fun x ↦ le_max_left 0 _, ?_⟩
  · intro a b
    classical
    let bp : Finset ℝ := ({-1, 0, 1} : Finset ℝ).filter fun z ↦ min a b < z ∧ z < max a b
    refine TauCeti.IsPiecewiseC1On.of_breakpoints hcont.continuousOn bp
      (fun z hz ↦ (Finset.mem_filter.mp hz).2) fun c d hcd hdisj ↦ ?_
    rcases le_or_gt d c with hdc | hcd_lt
    · rcases hdc.lt_or_eq with hlt | rfl
      · rw [Icc_eq_empty_of_lt hlt]
        exact contDiffOn_empty
      · rw [Icc_self]
        exact (contDiffOn_const (c := tentInitialData d)).congr fun x hx ↦ by
          rw [mem_singleton_iff.mp hx]
    have hno_brk : ∀ z ∈ ({-1, 0, 1} : Finset ℝ), ¬(c < z ∧ z < d) := by
      intro z hz hczd
      have hlo : min a b ≤ c := (hcd (left_mem_Icc.mpr hcd_lt.le)).1
      have hhi : d ≤ max a b := (hcd (right_mem_Icc.mpr hcd_lt.le)).2
      exact Set.disjoint_left.mp hdisj
        (Finset.mem_filter.mpr ⟨hz, hlo.trans_lt hczd.1, hczd.2.trans_le hhi⟩) hczd
    by_cases hd_neg1 : d ≤ -1
    · refine contDiffOn_const (c := (0 : ℝ)).congr fun x hx ↦ ?_
      have hx1 : x ≤ -1 := hx.2.trans hd_neg1
      rw [tentInitialData, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    · push Not at hd_neg1
      have hc_neg1 : -1 ≤ c := by
        by_contra hlt; exact hno_brk (-1) (by simp) ⟨not_le.mp hlt, hd_neg1⟩
      by_cases hd0 : d ≤ 0
      · refine ((contDiffOn_const (c := (1 : ℝ))).add contDiffOn_id).congr fun x hx ↦ ?_
        rw [tentInitialData, abs_of_nonpos (hx.2.trans hd0), sub_neg_eq_add,
          max_eq_right (by linarith [hc_neg1.trans hx.1])]; rfl
      · push Not at hd0
        have hc0 : 0 ≤ c := by by_contra hlt; exact hno_brk 0 (by simp) ⟨not_le.mp hlt, hd0⟩
        by_cases hd1 : d ≤ 1
        · refine ((contDiffOn_const (c := (1 : ℝ))).sub contDiffOn_id).congr fun x hx ↦ ?_
          rw [tentInitialData, abs_of_nonneg (hc0.trans hx.1),
            max_eq_right (by linarith [hx.2.trans hd1])]; rfl
        · push Not at hd1
          have hc1 : 1 ≤ c := by by_contra hlt; exact hno_brk 1 (by simp) ⟨not_le.mp hlt, hd1⟩
          refine contDiffOn_const (c := (0 : ℝ)).congr fun x hx ↦ ?_
          have hx1 : 1 ≤ x := hc1.trans hx.1
          rw [tentInitialData, abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_Icc
    by_contra hnot; refine hx ?_
    have habs : 1 < |x| := not_le.mp fun hle ↦ hnot (abs_le.mp hle)
    rw [tentInitialData, max_eq_left (by linarith)]

/-- The supremum norm of `tentInitialData` is $1$. -/
theorem supNorm_tentInitialData : supNorm tentInitialData = 1 := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨x, rfl⟩; dsimp only [tentInitialData]; rw [abs_of_nonneg (le_max_left (0 : ℝ) _)]
    exact max_le zero_le_one (by linarith [abs_nonneg x])
  · have h0 : tentInitialData 0 = 1 := by simp [tentInitialData]
    exact h0 ▸ isSublinearInitialData_tentInitialData.le_supNorm 0

/-- The integral of `tentInitialData` over $[-1, 1]$ is $1$. -/
theorem intervalIntegral_tentInitialData :
    (∫ s in (-1 : ℝ)..1, tentInitialData s) = 1 := by
  have hint1 := isSublinearInitialData_tentInitialData.intervalIntegrable (-1) 0
  have hint2 := isSublinearInitialData_tentInitialData.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : (∫ s in (-1 : ℝ)..0, tentInitialData s) = ∫ s in (-1 : ℝ)..0, (1 + s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
    rw [tentInitialData, abs_of_nonpos hs.2, sub_neg_eq_add, max_eq_right (by linarith [hs.1])]
  have hright : (∫ s in (0 : ℝ)..1, tentInitialData s) = ∫ s in (0 : ℝ)..1, (1 - s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [tentInitialData, abs_of_nonneg hs.1, max_eq_right (by linarith [hs.2])]
  have hftc1 : (∫ s in (-1 : ℝ)..0, (1 + s)) = 1 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + s) s := fun s _ ↦
      ((hasDerivAt_id s).fun_add ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.add continuous_id).intervalIntegrable _ _)]
    norm_num
  have hftc2 : (∫ s in (0 : ℝ)..1, (1 - s)) = 1 / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) (1 - s) s := fun s _ ↦
      ((hasDerivAt_id s).fun_sub ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  rw [hleft, hright, hftc1, hftc2]
  norm_num

end InitialData

/-! ### 4. Spatially Homogeneous State $u_h(t)$ & Exponents $p_c^-(N), p_c^+(N)$ -/

section HomogeneousAndExponents

/-- Spatially homogeneous background solution $u_h(t) = ((1 - p)t)^{1 / (1 - p)}$ to the sublinear
Fujita equation. -/
def homogeneousSublinearState (p t : ℝ) : ℝ := ((1 - p) * t) ^ (1 / (1 - p))

theorem homogeneousSublinearState_def (p t : ℝ) :
    homogeneousSublinearState p t = ((1 - p) * t) ^ (1 / (1 - p)) := by rfl

/-- At $t = 0$, the homogeneous state $u_h(0)$ vanishes for every $p < 1$. -/
theorem homogeneousSublinearState_zero {p : ℝ} (hp₁ : p < 1) :
    homogeneousSublinearState p 0 = 0 := by
  rw [homogeneousSublinearState, mul_zero, Real.zero_rpow (one_div_ne_zero (sub_pos.mpr hp₁).ne')]

/-- Nonnegativity $u_h(t) \ge 0$ for $p \le 1$ and $t \ge 0$. -/
theorem homogeneousSublinearState_nonneg {p t : ℝ} (hp₁ : p ≤ 1) (ht : 0 ≤ t) :
    0 ≤ homogeneousSublinearState p t :=
  Real.rpow_nonneg (mul_nonneg (sub_nonneg.mpr hp₁) ht) _

/-- Strict positivity $u_h(t) > 0$ for $p < 1$ and $t > 0$. -/
theorem homogeneousSublinearState_pos {p t : ℝ} (hp₁ : p < 1) (ht : 0 < t) :
    0 < homogeneousSublinearState p t :=
  Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr hp₁) ht) _

/-- Time derivative $\frac{d}{dt} u_h(t) = ((1 - p)t)^{p / (1 - p)}$ for $p < 1$ and $t > 0$. -/
theorem hasDerivAt_homogeneousSublinearState {p t : ℝ} (hp₁ : p < 1) (ht : 0 < t) :
    HasDerivAt (homogeneousSublinearState p) (((1 - p) * t) ^ (p / (1 - p))) t := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have inner : HasDerivAt (fun s : ℝ ↦ (1 - p) * s) (1 - p) t := by
    simpa using (hasDerivAt_id t).const_mul (1 - p)
  have outer := inner.rpow_const (p := 1 / (1 - p)) (Or.inl (mul_pos h1p ht).ne')
  have hexp : 1 / (1 - p) - 1 = p / (1 - p) := by field_simp [h1p.ne']; ring
  exact outer.congr_deriv (by rw [hexp]; field_simp [h1p.ne'])

/-- Pointwise derivative formula `deriv (homogeneousSublinearState p) t` for $p < 1$ and $t > 0$. -/
theorem deriv_homogeneousSublinearState {p t : ℝ} (hp₁ : p < 1) (ht : 0 < t) :
    deriv (homogeneousSublinearState p) t = ((1 - p) * t) ^ (p / (1 - p)) :=
  (hasDerivAt_homogeneousSublinearState hp₁ ht).deriv

/-- Sublinear transitional stability exponent $p_c^-(N) = \frac{N}{N + 2}$ in spatial dimension
$N$. -/
def transitionalExponent (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 2)

theorem transitionalExponent_def (N : ℕ) :
    transitionalExponent N = (N : ℝ) / ((N : ℝ) + 2) := by rfl

/-- Classical superlinear Fujita critical blow-up exponent $p_c^+(N) = 1 + \frac{2}{N}$ in spatial
dimension $N$. -/
def fujitaCriticalExponent (N : ℕ) : ℝ := 1 + 2 / (N : ℝ)

theorem fujitaCriticalExponent_def (N : ℕ) :
    fujitaCriticalExponent N = 1 + 2 / (N : ℝ) := by rfl

@[simp]
theorem transitionalExponent_one : transitionalExponent 1 = 1 / 3 := by
  norm_num [transitionalExponent]

@[simp]
theorem fujitaCriticalExponent_one : fujitaCriticalExponent 1 = 3 := by
  norm_num [fujitaCriticalExponent]

/-- For every positive dimension $N \ge 1$, the transitional exponent satisfies
$0 < p_c^-(N) < 1$. -/
theorem transitionalExponent_mem_Ioo {N : ℕ} (hN : 0 < N) :
    transitionalExponent N ∈ Set.Ioo 0 1 := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨div_pos hN' (by positivity), ?_⟩
  rw [transitionalExponent, div_lt_one (by positivity)]
  linarith

/-- For every positive dimension $N \ge 1$, the Fujita critical exponent satisfies
$1 < p_c^+(N)$. -/
theorem one_lt_fujitaCriticalExponent {N : ℕ} (hN : 0 < N) :
    1 < fujitaCriticalExponent N := by
  have hN' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fujitaCriticalExponent]
  linarith [div_pos zero_lt_two hN']

/-- Exact reciprocity $p_c^+(N) \, p_c^-(N) = 1$ between the superlinear Fujita critical blow-up
exponent and the sublinear transitional stability exponent for all $N \ge 1$. -/
theorem fujitaCriticalExponent_mul_transitionalExponent {N : ℕ} (hN : 0 < N) :
    fujitaCriticalExponent N * transitionalExponent N = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  rw [fujitaCriticalExponent, transitionalExponent]
  field_simp [hN', hN2]

end HomogeneousAndExponents

end Papers.arxiv_2411_07437

end
