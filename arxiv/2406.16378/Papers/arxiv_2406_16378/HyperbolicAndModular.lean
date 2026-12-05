module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. I. Bot, C. Zalinescu, "On a variant of
   Schu's lemma", arXiv:2406.16378, https://arxiv.org/abs/2406.16378. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ModularSpace.Basic
public import PaperLib.Analysis.ModularSpace.UniformConvex
public import PaperLib.Geometry.Metric.UniformHyperbolic.Basic
public import PaperLib.Geometry.Metric.UniformHyperbolic.SchuLemma
public import TauCeti.Topology.MetricSpace.CATZero

/-!
# Hyperbolic, CAT(0), and Modular Space Extensions of Schu's Lemma

This module formalizes the hyperbolic, $\mathrm{CAT}(0)$, and modular function space versions of
Schu's lemma discussed by R. I. Boț and C. Zălinescu in `arXiv:2406.16378` (*On a variant of
Schu's lemma*):
1. **Superfluous parameter condition bound (lines 179–187)**: whenever $b, c \in (0, 1)$ and
   there exists $t \in [b, c]$ (hence $0 < b \le c < 1$), Boț and Zălinescu's quadratic identity
   $b^2 + (b - 1)^2 = 2b^2 - 2b + 1 > 0$ proves $0 < b(1 - c) < \frac{1}{2}$, showing that the
   extra hypothesis $0 < b(1 - c) \le \frac{1}{2}$ in `[ChWaLeChYa12, Lemma 3.2]` is superfluous.
2. **Laowang–Panyanak's Lemma 2.9 (`[LaoPan10, Lemma 2.9]`, lines 146–154)**: Schu's lemma in
   uniformly convex hyperbolic spaces whose modulus $\eta(r, \varepsilon)$ increases with $r$, in
   both convex-combination orderings $(1 - t_n)x_n \oplus t_n y_n$ and
   $t_n x_n \oplus (1 - t_n) y_n$ (plus guarded real-valued `limsup`).
3. **$\mathrm{CAT}(0)$ Schu lemma (`[LaoPan09, Lemma 2.7]`, `[ChWaLeChYa12, Lemma 3.2]`,
   lines 137, 179–187)**: specialization to $\mathrm{CAT}(0)$ metric spaces without the
   superfluous $b(1 - c) \le \frac{1}{2}$ condition.
4. **Dehaish–Kozlowski's Lemma 3.2 (`[DehKoz12, Lemma 3.2]`, `[KhaKoz15, Lemma 4.2]`,
   lines 195–200)**: Schu's lemma for convex $(\mathrm{UUC1})$ function modulars, including
   $L^p(\mu)$ ($1 < p < \infty$).

## Main declarations

* `Papers.arxiv_2406_16378.zero_lt_mul_one_sub_and_lt_half`: Boț and Zălinescu's algebraic
  proof that `b, c ∈ (0, 1)` and `t ∈ [b, c]` imply `0 < b * (1 - c) < 1 / 2`.
* `Papers.arxiv_2406_16378.laowang_panyanak_lemma_2_9`,
  `Papers.arxiv_2406_16378.laowang_panyanak_lemma_2_9_swap`,
  `Papers.arxiv_2406_16378.laowang_panyanak_lemma_2_9_real`: Laowang–Panyanak's extension of
  Schu's lemma to uniformly convex conical geodesic bicombings.
* `Papers.arxiv_2406_16378.cat0_schu_lemma`,
  `Papers.arxiv_2406_16378.cat0_schu_lemma_real`: specializations to $\mathrm{CAT}(0)$ metric
  spaces.
* `Papers.arxiv_2406_16378.dehaish_kozlowski_lemma_3_2`,
  `Papers.arxiv_2406_16378.dehaish_kozlowski_lp_lemma`: Dehaish–Kozlowski's modular space
  lemma and its $L^p(\mu)$ ($1 < p < \infty$) specialization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.16378`):
* Lines 135–154 (`[LaoPan10, Lemma 2.9]`): `laowang_panyanak_lemma_2_9`,
  `laowang_panyanak_lemma_2_9_swap`, `laowang_panyanak_lemma_2_9_real`.
* Lines 179–187 (`[LaoPan09, Lemma 2.7]`, `[ChWaLeChYa12, Lemma 3.2]`, superfluous condition
  $0 < b(1 - c) \le \frac{1}{2}$): `zero_lt_mul_one_sub_and_lt_half`, `cat0_schu_lemma`,
  `cat0_schu_lemma_real`.
* Lines 191–200 (`[DehKoz12, Lemma 3.2]`, `[KhaKoz15, Lemma 4.2]`):
  `dehaish_kozlowski_lemma_3_2`, `dehaish_kozlowski_lp_lemma`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2406_16378

/-! ### 1. Superfluous Parameter Condition in CAT(0) Variants (Lines 179–187) -/

section ParameterBound

/-- **Boț–Zălinescu observation (lines 182–187)**: if `b, c ∈ (0, 1)` and there exists
`t ∈ [b, c]` (so `0 < b ≤ c < 1`), then `0 < b * (1 - c)` and `b * (1 - c) < 1 / 2` via
`b ^ 2 + (b - 1) ^ 2 = 2 * b ^ 2 - 2 * b + 1 > 0`. Hence the supplementary condition
`0 < b * (1 - c) ≤ 1 / 2` in `[ChWaLeChYa12, Lemma 3.2]` is superfluous. -/
theorem zero_lt_mul_one_sub_and_lt_half {b c t : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc b c) :
    0 < b * (1 - c) ∧ b * (1 - c) < 1 / 2 := by
  have hbc : b ≤ c := ht.1.trans ht.2
  have hpos : 0 < b * (1 - c) := mul_pos hb.1 (sub_pos.2 hc.2)
  have hquad : 0 < 2 * b ^ 2 - 2 * b + 1 := by
    have hsum : 2 * b ^ 2 - 2 * b + 1 = b ^ 2 + (b - 1) ^ 2 := by ring
    rw [hsum]
    nlinarith [sq_nonneg (b - 1), sq_pos_of_pos hb.1]
  have hhalf : b * (1 - c) < 1 / 2 := by
    have h1 : b * (1 - c) ≤ b * (1 - b) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hbc 1) hb.1.le
    linarith
  exact ⟨hpos, hhalf⟩

end ParameterBound

/-! ### 2. Laowang–Panyanak's Lemma 2.9 and the CAT(0) Schu Lemma -/

section HyperbolicAndCATZero

/-- **Laowang–Panyanak's Lemma 2.9 (`[LaoPan10, Lemma 2.9]`, lines 146–154)**: if `(X, d)` is a
metric space equipped with a uniformly convex conical geodesic bicombing `σ` whose modulus
`η(r, ε)` is nondecreasing in `r > 0`, `b, c ∈ (0, 1)`, `t n ∈ [b, c]`, `r ≥ 0`,
`limsup dist (x n) x ≤ r`, `limsup dist (y n) x ≤ r`, and
`lim dist (σ (x n) (y n) (t n)) x = r` (representing `(1 - t_n) x_n ⊕ t_n y_n`), then
`lim dist (x n) (y n) = 0`. -/
theorem laowang_panyanak_lemma_2_9 {X : Type*} [MetricSpace X]
    (σ : Metric.ConicalBicombing X) {η : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η)
    (hmono : ∀ ε ∈ Ioc (0 : ℝ) 2, MonotoneOn (fun r ↦ η r ε) (Ioi 0))
    {x : X} {b c r : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {xSeq ySeq : ℕ → X}
    (hx : Filter.limsup (fun n ↦ (dist (xSeq n) x : EReal)) atTop ≤ (r : EReal))
    (hy : Filter.limsup (fun n ↦ (dist (ySeq n) x : EReal)) atTop ≤ (r : EReal))
    (hlim : Tendsto (fun n ↦ dist (σ (xSeq n) (ySeq n) (t n)) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (xSeq n) (ySeq n)) atTop (𝓝 0) :=
  PaperLib.Metric.ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le
    σ hη hmono hb.1 ((ht 0).1.trans (ht 0).2) hc.2 hr ht hx hy hlim

/-- Reversed-argument variant of Laowang–Panyanak's Lemma 2.9 for `σ (y n) (x n) (t n)`
(representing `t_n x_n ⊕ (1 - t_n) y_n`). -/
theorem laowang_panyanak_lemma_2_9_swap {X : Type*} [MetricSpace X]
    (σ : Metric.ConicalBicombing X) {η : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η)
    (hmono : ∀ ε ∈ Ioc (0 : ℝ) 2, MonotoneOn (fun r ↦ η r ε) (Ioi 0))
    {x : X} {b c r : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {xSeq ySeq : ℕ → X}
    (hx : Filter.limsup (fun n ↦ (dist (xSeq n) x : EReal)) atTop ≤ (r : EReal))
    (hy : Filter.limsup (fun n ↦ (dist (ySeq n) x : EReal)) atTop ≤ (r : EReal))
    (hlim : Tendsto (fun n ↦ dist (σ (ySeq n) (xSeq n) (t n)) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (xSeq n) (ySeq n)) atTop (𝓝 0) := by
  have h := PaperLib.Metric.ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le
    σ hη hmono hb.1 ((ht 0).1.trans (ht 0).2) hc.2 hr ht hy hx hlim
  simpa only [dist_comm] using h

/-- Guarded real-valued `limsup` form of Laowang–Panyanak's Lemma 2.9 (`[LaoPan10, Lemma 2.9]`).
-/
theorem laowang_panyanak_lemma_2_9_real {X : Type*} [MetricSpace X]
    (σ : Metric.ConicalBicombing X) {η : ℝ → ℝ → ℝ}
    (hη : σ.IsUniformlyConvexWith η)
    (hmono : ∀ ε ∈ Ioc (0 : ℝ) 2, MonotoneOn (fun r ↦ η r ε) (Ioi 0))
    {x : X} {b c r : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {xSeq ySeq : ℕ → X}
    (hx_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (xSeq n) x))
    (hy_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (ySeq n) x))
    (hx : Filter.limsup (fun n ↦ dist (xSeq n) x) atTop ≤ r)
    (hy : Filter.limsup (fun n ↦ dist (ySeq n) x) atTop ≤ r)
    (hlim : Tendsto (fun n ↦ dist (σ (xSeq n) (ySeq n) (t n)) x) atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (xSeq n) (ySeq n)) atTop (𝓝 0) :=
  PaperLib.Metric.ConicalBicombing.tendsto_dist_zero_of_monotone_limsup_le_real
    σ hη hmono hb.1 ((ht 0).1.trans (ht 0).2) hc.2 hr ht hx_bdd hy_bdd hx hy hlim

/-- **$\mathrm{CAT}(0)$ Schu Lemma (`[LaoPan09, Lemma 2.7]`, `[ChWaLeChYa12, Lemma 3.2]`,
lines 137, 179–187)**: in any $\mathrm{CAT}(0)$ metric space `X`, for `b, c ∈ (0, 1)`,
`t n ∈ [b, c]`, `r ≥ 0`, `limsup dist (x n) x ≤ r`, `limsup dist (y n) x ≤ r`, and
`lim dist (TauCeti.catZeroGeodesic (x n) (y n) (t n)) x = r`, we have `lim dist (x n) (y n) = 0`
without any extra condition on `b * (1 - c)`. -/
theorem cat0_schu_lemma {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {x : X} {b c r : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {xSeq ySeq : ℕ → X}
    (hx : Filter.limsup (fun n ↦ (dist (xSeq n) x : EReal)) atTop ≤ (r : EReal))
    (hy : Filter.limsup (fun n ↦ (dist (ySeq n) x : EReal)) atTop ≤ (r : EReal))
    (hlim : Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (xSeq n) (ySeq n) (t n)) x)
      atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (xSeq n) (ySeq n)) atTop (𝓝 0) :=
  PaperLib.Metric.tendsto_dist_zero_of_catZeroGeodesic_limsup_le
    hb.1 ((ht 0).1.trans (ht 0).2) hc.2 hr ht hx hy hlim

/-- Guarded real-valued `limsup` form of the $\mathrm{CAT}(0)$ Schu lemma. -/
theorem cat0_schu_lemma_real {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]
    {x : X} {b c r : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1) (hr : 0 ≤ r)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {xSeq ySeq : ℕ → X}
    (hx_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (xSeq n) x))
    (hy_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ dist (ySeq n) x))
    (hx : Filter.limsup (fun n ↦ dist (xSeq n) x) atTop ≤ r)
    (hy : Filter.limsup (fun n ↦ dist (ySeq n) x) atTop ≤ r)
    (hlim : Tendsto (fun n ↦ dist (TauCeti.catZeroGeodesic (xSeq n) (ySeq n) (t n)) x)
      atTop (𝓝 r)) :
    Tendsto (fun n ↦ dist (xSeq n) (ySeq n)) atTop (𝓝 0) :=
  PaperLib.Metric.tendsto_dist_zero_of_catZeroGeodesic_limsup_le_real
    hb.1 ((ht 0).1.trans (ht 0).2) hc.2 hr ht hx_bdd hy_bdd hx hy hlim

end HyperbolicAndCATZero

/-! ### 3. Dehaish–Kozlowski's Lemma 3.2 in Modular Function Spaces -/

section ModularSpaces

/-- **Dehaish–Kozlowski's Lemma 3.2 (`[DehKoz12, Lemma 3.2]`, `[KhaKoz15, Lemma 4.2]`,
lines 195–200)**: if `ρ` is a convex function modular satisfying `(UUC1)`, `0 < b ≤ c < 1`,
`t n ∈ [b, c]` for all `n`, `R > 0`, `limsup ρ(f n) ≤ R`, `limsup ρ(g n) ≤ R`, and
`lim ρ(t n • f n + (1 - t n) • g n) = R`, then `lim ρ(f n - g n) = 0`. -/
theorem dehaish_kozlowski_lemma_3_2 {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ρ : FunctionModular ℝ X} [ρ.IsConvex] (hρ : ρ.IsUUC1) {b c R : ℝ} (hb : 0 < b)
    (hbc : b ≤ c) (hc : c < 1) (hR : 0 < R) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c)
    {f g : ℕ → X}
    (hf : Filter.limsup (fun n ↦ ρ (f n)) atTop ≤ ENNReal.ofReal R)
    (hg : Filter.limsup (fun n ↦ ρ (g n)) atTop ≤ ENNReal.ofReal R)
    (hfg : Tendsto (fun n ↦ ρ (t n • f n + (1 - t n) • g n)) atTop (𝓝 (ENNReal.ofReal R))) :
    Tendsto (fun n ↦ ρ (f n - g n)) atTop (𝓝 0) :=
  hρ.tendsto_sub_zero_of_limsup_le hb hbc hc hR ht hf hg hfg

/-- Specialization of Dehaish–Kozlowski's Lemma 3.2 to `Lᵖ(μ)` (`1 < p < ∞`) with values in a
uniformly convex real normed space `E`. -/
theorem dehaish_kozlowski_lp_lemma {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [UniformConvexSpace E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞) {b c R : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1)
    (hR : 0 < R) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {f g : ℕ → MeasureTheory.Lp E p μ}
    (hf : Filter.limsup (fun n ↦ FunctionModular.lpModular α E μ p hp_top (f n)) atTop ≤
      ENNReal.ofReal R)
    (hg : Filter.limsup (fun n ↦ FunctionModular.lpModular α E μ p hp_top (g n)) atTop ≤
      ENNReal.ofReal R)
    (hfg : Tendsto (fun n ↦ FunctionModular.lpModular α E μ p hp_top
        (t n • f n + (1 - t n) • g n))
      atTop (𝓝 (ENNReal.ofReal R))) :
    Tendsto (fun n ↦ FunctionModular.lpModular α E μ p hp_top (f n - g n)) atTop (𝓝 0) :=
  FunctionModular.tendsto_lpModular_sub_zero_of_limsup_le μ hp hp_top hb hbc hc hR ht hf hg hfg

end ModularSpaces

end Papers.arxiv_2406_16378
