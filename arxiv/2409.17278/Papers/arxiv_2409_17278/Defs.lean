module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for the Kermack--McKendrick Double-Threshold Model

This module defines the shared mathematical objects, nonlinearities, integral operators,
final-size iterations, and threshold quantities studied in Joan Ponce and Horst R. Thieme,
*"A Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
application to Covid-19)"* (`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations

- `posPart`, `skellam`, `skellamRoot`: the positive part $[r]_+ = \max(r, 0)$, the
  Ivlev--Skellam nonlinearity $f(y) = 1 - e^{-y}$, and the unique positive fixed point of
  $x = c f(x)$ for $c > 1$.
- `finalSizeIter`, `finalSizeCurve`, `kernelLimit`, `excessMap`, `jumpThreshold`: the monotone
  recursion $z_n(x)$, the minimal final-size curve $z(x)$ solving $z(x) = F(z(x)) + x$, the
  asymptotic limit $F(\infty)$, the auxiliary map $E(y) = y - F(y)$, and $\mathcal{T} = \sup F'$.
- `ageDensity`, `infectiveInfluence`, `cumForceFromInfluence`, `cumIncidence`,
  `initialForceAgeForm`, `initialForceRate`, `initialCumForce`, `initialCumForceFinal`,
  `susceptibles`, `finalSusceptibles`, `thresholdDelaySet`, `tauInf`, `tauSup`,
  `infectivityKernel`, `basicReproductionNumber`, `susceptibleThreshold`: infectivity-age
  densities, forces of infection, susceptible dynamics, threshold-delay sets, and basic
  reproduction numbers.
- `fixedVolterraOp`, `fixedVolterraIter`, `fixedCumForce`, `fixedKernel`: the Volterra operator,
  monotone iteration, cumulative force of infection, and final-size kernel for fixed resistance.
- `distributedResponse`, `distributedVolterraOp`, `distributedVolterraIter`,
  `distributedCumForce`, `distributedKernel`, `distributedDerivIntegral`,
  `distributedJumpThreshold`: the distributed-resistance Volterra operator and final-size objects.
- `gammaScale`, `gammaDensity`, `gammaKernel`, `gammaThreshold`: the Gamma-distributed
  resistance density $\sigma(m) = \beta m^\alpha e^{-m}$, final-size kernel, and jump threshold.

## Source correspondence

- `main.tex`, equations `(eq:force-cum)`, `(eq:thres-cum-force)`,
  `(eq:final-size-sus)`, `(eq:infectiv-influence)`--`(eq:kernel)`, `(eq:cum-init-infec-influ-fin)`,
  `(eq:bas-rep-no)`, `(def:R0interpret)`, `(eq:susc-thresh)`, `(eq:model-Volt-int-dist1)`--
  `(eq:sus-cumforce-fin-dist)`, `(eq:final-size-function)`--`(eq:functionE)`,
  `(eq:threshold-jumps-exist)`, `(eq:map-dis)`--`(eq:Leibniz)`,
  `(eq:threshold-jumps-exist-dist)`, and `(eq:Gamma)`--`(eq:threshold-par-Gamma)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes on downstream
sections.
-/

public section

namespace Papers.arxiv_2409_17278

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### Positive part and Ivlev--Skellam nonlinearity -/

/-- Positive part $[r]_+ = \max(r, 0)$ of a real number. -/
def posPart (r : ℝ) : ℝ := max r 0

theorem posPart_def : posPart = fun r ↦ max r 0 := by rfl

@[simp, grind =]
theorem posPart_apply (r : ℝ) : posPart r = max r 0 := by rfl

theorem posPart_nonneg (r : ℝ) : 0 ≤ posPart r := le_max_right r 0

theorem posPart_of_nonpos {r : ℝ} (hr : r ≤ 0) : posPart r = 0 := by
  rw [posPart_apply]
  exact max_eq_right hr

theorem posPart_of_nonneg {r : ℝ} (hr : 0 ≤ r) : posPart r = r := by
  rw [posPart_apply]
  exact max_eq_left hr

theorem posPart_mono : Monotone posPart := fun _ _ h ↦ by
  rw [posPart_apply, posPart_apply]
  exact max_le_max_right 0 h

theorem lipschitzWith_posPart : LipschitzWith 1 posPart := by
  simpa [posPart_def] using LipschitzWith.id.max (LipschitzWith.const 0)

/-- The Ivlev--Skellam nonlinearity $f(y) = 1 - e^{-y}$. -/
noncomputable def skellam (y : ℝ) : ℝ := 1 - Real.exp (-y)

theorem skellam_def : skellam = fun y ↦ 1 - Real.exp (-y) := by rfl

@[simp, grind =]
theorem skellam_apply (y : ℝ) : skellam y = 1 - Real.exp (-y) := by rfl

theorem skellam_zero : skellam 0 = 0 := by simp

theorem skellam_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ skellam y := by
  rw [skellam_apply, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)

theorem skellam_pos {y : ℝ} (hy : 0 < y) : 0 < skellam y := by
  rw [skellam_apply, sub_pos]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy)

theorem skellam_lt_one (y : ℝ) : skellam y < 1 := by
  rw [skellam_apply, sub_lt_self_iff]
  exact Real.exp_pos (-y)

theorem skellam_le_one (y : ℝ) : skellam y ≤ 1 := (skellam_lt_one y).le

theorem skellam_strictMono : StrictMono skellam := fun _ _ h ↦ by
  rw [skellam_apply, skellam_apply, sub_lt_sub_iff_left]
  exact Real.exp_lt_exp.mpr (neg_lt_neg h)

theorem skellam_mono : Monotone skellam := skellam_strictMono.monotone

theorem hasDerivAt_skellam (y : ℝ) : HasDerivAt skellam (Real.exp (-y)) y := by
  simpa [skellam_def] using ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).const_sub 1

theorem continuous_skellam : Continuous skellam := by
  rw [skellam_def]
  fun_prop

theorem tendsto_skellam_atTop : Tendsto skellam atTop (𝓝 1) := by
  rw [skellam_def]
  simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

theorem skellam_lt_self {y : ℝ} (hy : 0 < y) : skellam y < y := by
  rw [skellam_apply]
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hy.ne')]

theorem skellam_le_self {y : ℝ} (hy : 0 ≤ y) : skellam y ≤ y := by
  rcases hy.eq_or_lt with rfl | hpos
  · simp
  · exact (skellam_lt_self hpos).le

theorem strictConcaveOn_skellam : StrictConcaveOn ℝ univ skellam := by
  apply StrictAntiOn.strictConcaveOn_of_deriv convex_univ continuous_skellam.continuousOn
  intro x _ y _ hxy
  rw [(hasDerivAt_skellam x).deriv, (hasDerivAt_skellam y).deriv]
  exact Real.exp_lt_exp.mpr (neg_lt_neg hxy)

theorem lipschitzWith_skellam_posPart (m : ℝ) :
    LipschitzWith 1 (fun r ↦ skellam (posPart (r - m))) := by
  have h1 : LipschitzWith 1 (fun u : ℝ ↦ skellam (posPart u)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, dist_comm u v]
      exact this v u (le_of_not_ge huv)
    have hpu : 0 ≤ posPart u := posPart_nonneg u
    have hpv : posPart u ≤ posPart v := posPart_mono huv
    have hdiff : skellam (posPart v) - skellam (posPart u) ≤ posPart v - posPart u := by
      rw [skellam_apply, skellam_apply]
      have hmul : Real.exp (-posPart u) * (1 - (posPart v - posPart u)) ≤
          Real.exp (-posPart v) := by
        have hle := mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp (-(posPart v - posPart u))) (Real.exp_pos (-posPart u)).le
        rw [← Real.exp_add] at hle
        convert hle using 2 <;> ring
      have he1 : Real.exp (-posPart u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpu)
      have hsub_nn : 0 ≤ posPart v - posPart u := sub_nonneg.mpr hpv
      nlinarith
    have hnonneg : 0 ≤ skellam (posPart v) - skellam (posPart u) :=
      sub_nonneg.mpr (skellam_mono hpv)
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnonneg, NNReal.coe_one, one_mul,
      Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hdiff.trans (by
      have hlip := lipschitzWith_posPart.dist_le_mul v u
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hpv), NNReal.coe_one, one_mul,
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv)] at hlip)
  simpa [Function.comp_def] using h1.comp (LipschitzWith.id.sub (LipschitzWith.const m))

/-- The secant ratio $y \mapsto f(y) / y = (1 - e^{-y}) / y$ is strictly decreasing on
$(0, \infty)$. -/
theorem strictAntiOn_skellam_div : StrictAntiOn (fun y ↦ skellam y / y) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact (continuous_skellam.continuousOn.div continuousOn_id fun x hx ↦ ne_of_gt hx)
  · intro y hy
    rw [interior_Ioi] at hy
    have hy0 : y ≠ 0 := hy.ne'
    have hd : HasDerivAt (fun u ↦ skellam u / u)
        ((Real.exp (-y) * y - skellam y) / y ^ 2) y := by
      convert (hasDerivAt_skellam y).div (hasDerivAt_id y) hy0 using 2 <;> simp
    rw [hd.deriv]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hy)
    have hexp : 1 + y < Real.exp y := by
      simpa [add_comm] using Real.add_one_lt_exp hy0
    have hmul : (1 + y) * Real.exp (-y) < 1 := by
      have := mul_lt_mul_of_pos_right hexp (Real.exp_pos (-y))
      simpa [← Real.exp_add] using this
    rw [skellam_apply]
    linarith

/-- The unique positive solution $x > 0$ of $x = c f(x)$ when $c > 1$. -/
noncomputable def skellamRoot (c : ℝ) : ℝ :=
  sInf {x ∈ Ioi (0 : ℝ) | x = c * skellam x}

theorem skellamRoot_def (c : ℝ) :
    skellamRoot c = sInf {x ∈ Ioi (0 : ℝ) | x = c * skellam x} := by rfl

private lemma exists_pos_skellam_eq {c : ℝ} (hc : 1 < c) : ∃ x > 0, x = c * skellam x := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  set g : ℝ → ℝ := fun y ↦ skellam y / y
  have hlim0 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt skellam 1 0 := by simpa using hasDerivAt_skellam 0
    rw [hasDerivAt_iff_tendsto_slope] at hd
    refine (hd.mono_left (nhdsWithin_mono 0 fun _ hu ↦ ne_of_gt hu)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [g, slope_def_field]
  have h1c : 1 / c < 1 := (div_lt_one hc0).mpr hc
  have hev0 : ∀ᶠ y in 𝓝[>] (0 : ℝ), 1 / c < g y := hlim0.eventually (Ioi_mem_nhds h1c)
  rw [eventually_nhdsWithin_iff] at hev0
  rcases Metric.eventually_nhds_iff.mp hev0 with ⟨δ, hδ, hball⟩
  set a := min (δ / 2) (c / 2)
  have ha_pos : 0 < a := lt_min (half_pos hδ) (half_pos hc0)
  have ha_lt_δ : dist a 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hga : 1 / c < g a := hball ha_lt_δ ha_pos
  set b := c + 1
  have hab : a ≤ b := (min_le_right _ _).trans (by linarith)
  have hgb : g b < 1 / c := by
    change skellam b / b < 1 / c
    rw [div_lt_div_iff₀ (by linarith) hc0, one_mul]
    calc skellam b * c < 1 * c := mul_lt_mul_of_pos_right (skellam_lt_one b) hc0
      _ < b := by simp [b]
  have hcont : ContinuousOn g (Icc a b) :=
    continuous_skellam.continuousOn.div continuousOn_id fun y hy ↦ (ha_pos.trans_le hy.1).ne'
  have hmem : 1 / c ∈ Icc (g b) (g a) := ⟨hgb.le, hga.le⟩
  rcases intermediate_value_Icc' hab hcont hmem with ⟨x, hxIcc, hxg⟩
  have hx_pos : 0 < x := ha_pos.trans_le hxIcc.1
  refine ⟨x, hx_pos, ?_⟩
  have : skellam x / x = 1 / c := hxg
  rw [div_eq_div_iff hx_pos.ne' hc0.ne'] at this
  linarith

theorem skellamRoot_spec {c : ℝ} (hc : 1 < c) :
    0 < skellamRoot c ∧ skellamRoot c = c * skellam (skellamRoot c) := by
  rcases exists_pos_skellam_eq hc with ⟨x, hx_pos, hxeq⟩
  have hsub : {u ∈ Ioi (0 : ℝ) | u = c * skellam u} = {x} := by
    ext u
    simp only [mem_ofPred_eq, mem_Ioi, mem_singleton_iff]
    constructor
    · rintro ⟨hu_pos, hueq⟩
      have hc0 : 0 < c := zero_lt_one.trans hc
      have hgu : skellam u / u = 1 / c := by
        rw [div_eq_div_iff hu_pos.ne' hc0.ne']; linarith
      have hgx : skellam x / x = 1 / c := by
        rw [div_eq_div_iff hx_pos.ne' hc0.ne']; linarith
      exact strictAntiOn_skellam_div.injOn hu_pos hx_pos (hgu.trans hgx.symm)
    · rintro rfl
      exact ⟨hx_pos, hxeq⟩
  rw [skellamRoot_def, hsub, csInf_singleton]
  exact ⟨hx_pos, hxeq⟩

theorem skellamRoot_pos {c : ℝ} (hc : 1 < c) : 0 < skellamRoot c :=
  (skellamRoot_spec hc).1

theorem skellamRoot_eq {c : ℝ} (hc : 1 < c) :
    skellamRoot c = c * skellam (skellamRoot c) :=
  (skellamRoot_spec hc).2

theorem skellamRoot_unique {c : ℝ} (hc : 1 < c) {x : ℝ} (hx : 0 < x)
    (heq : x = c * skellam x) : x = skellamRoot c := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hroot := skellamRoot_spec hc
  have hgx : skellam x / x = 1 / c := by
    rw [div_eq_div_iff hx.ne' hc0.ne']; linarith
  have hgr : skellam (skellamRoot c) / skellamRoot c = 1 / c := by
    rw [div_eq_div_iff hroot.1.ne' hc0.ne']; linarith [hroot.2]
  exact strictAntiOn_skellam_div.injOn hx hroot.1 (hgx.trans hgr.symm)

theorem existsUnique_pos_skellam_fixedPoint {c : ℝ} (hc : 1 < c) :
    ∃! x : ℝ, 0 < x ∧ x = c * skellam x :=
  ⟨skellamRoot c, skellamRoot_spec hc, fun _ hx ↦ skellamRoot_unique hc hx.1 hx.2⟩

/-! ### Abstract final-size recursion and curve -/

/-- Recursive approximants $z_0(x) = x$, $z_{n+1}(x) = F(z_n(x)) + x$ to the final-size curve. -/
def finalSizeIter (F : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => F (finalSizeIter F n x) + x

@[simp, grind =]
theorem finalSizeIter_zero (F : ℝ → ℝ) (x : ℝ) : finalSizeIter F 0 x = x := by rfl

@[simp, grind =]
theorem finalSizeIter_succ (F : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    finalSizeIter F (n + 1) x = F (finalSizeIter F n x) + x := by rfl

/-- The minimal final-size curve $z(x) = \sup_{n \in \mathbb{N}} z_n(x)$ solving
$z(x) = F(z(x)) + x$. -/
noncomputable def finalSizeCurve (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ⨆ n : ℕ, finalSizeIter F n x

theorem finalSizeCurve_def (F : ℝ → ℝ) :
    finalSizeCurve F = fun x ↦ ⨆ n : ℕ, finalSizeIter F n x := by rfl

theorem finalSizeCurve_apply (F : ℝ → ℝ) (x : ℝ) :
    finalSizeCurve F x = ⨆ n : ℕ, finalSizeIter F n x := by rfl

/-- Asymptotic supremum $F(\infty) = \sup_{y \ge 0} F(y)$ of an increasing bounded kernel $F$. -/
noncomputable def kernelLimit (F : ℝ → ℝ) : ℝ :=
  sSup (F '' Ici 0)

theorem kernelLimit_def (F : ℝ → ℝ) : kernelLimit F = sSup (F '' Ici 0) := by rfl

/-- The auxiliary excess map $E(y) = y - F(y)$ whose minimal right-inverse is the final-size
curve. -/
def excessMap (F : ℝ → ℝ) (y : ℝ) : ℝ := y - F y

theorem excessMap_def (F : ℝ → ℝ) : excessMap F = fun y ↦ y - F y := by rfl

@[simp, grind =]
theorem excessMap_apply (F : ℝ → ℝ) (y : ℝ) : excessMap F y = y - F y := by rfl

/-- The jump threshold parameter $\mathcal{T} = \sup_{y \ge 0} F'(y)$ for a differentiable
final-size kernel $F$ on $\mathbb{R}_+$. -/
noncomputable def jumpThreshold (F : ℝ → ℝ) : ℝ :=
  sSup (derivWithin F (Ici 0) '' Ici 0)

theorem jumpThreshold_def (F : ℝ → ℝ) :
    jumpThreshold F = sSup (derivWithin F (Ici 0) '' Ici 0) := by rfl

/-! ### Infectivity-age epidemic model quantities -/

/-- Infectivity-age density $u(t, a)$ of infective hosts at time $t \ge 0$ and infectivity age
$a \ge 0$, combining newly infective hosts ($a < t$) and surviving initial infectives ($t < a$). -/
noncomputable def ageDensity (u₀ B P : ℝ → ℝ) (t a : ℝ) : ℝ :=
  if a < t then B (t - a) * P a
  else if t < a then u₀ (a - t) * (P a / P (a - t))
  else 0

theorem ageDensity_def (u₀ B P : ℝ → ℝ) :
    ageDensity u₀ B P = fun t a ↦
      if a < t then B (t - a) * P a
      else if t < a then u₀ (a - t) * (P a / P (a - t))
      else 0 := by rfl

theorem ageDensity_of_lt {u₀ B P : ℝ → ℝ} {t a : ℝ} (h : a < t) :
    ageDensity u₀ B P t a = B (t - a) * P a := by
  simp [ageDensity, h]

theorem ageDensity_of_gt {u₀ B P : ℝ → ℝ} {t a : ℝ} (h : t < a) :
    ageDensity u₀ B P t a = u₀ (a - t) * (P a / P (a - t)) := by
  simp [ageDensity, not_lt_of_gt h, h]

/-- Infective influence (force of infection) $I(t) = \int_0^\infty u(t, a) \kappa(a) \, da$. -/
noncomputable def infectiveInfluence (u : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ici (0 : ℝ), u t a * κ a

theorem infectiveInfluence_def (u : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) :
    infectiveInfluence u κ = fun t ↦ ∫ a in Ici (0 : ℝ), u t a * κ a := by rfl

@[simp, grind =]
theorem infectiveInfluence_apply (u : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) (t : ℝ) :
    infectiveInfluence u κ t = ∫ a in Ici (0 : ℝ), u t a * κ a := by rfl

/-- Cumulative force of infection $J(t) = \int_0^t I(s) \, ds$. -/
noncomputable def cumForceFromInfluence (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, I s

theorem cumForceFromInfluence_def (I : ℝ → ℝ) :
    cumForceFromInfluence I = fun t ↦ ∫ s in (0 : ℝ)..t, I s := by rfl

@[simp, grind =]
theorem cumForceFromInfluence_apply (I : ℝ → ℝ) (t : ℝ) :
    cumForceFromInfluence I t = ∫ s in (0 : ℝ)..t, I s := by rfl

/-- Cumulative incidence $C(t) = \int_0^t B(s) \, ds$ for $t \ge 0$, extended by $0$ for $t < 0$. -/
noncomputable def cumIncidence (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then ∫ s in (0 : ℝ)..t, B s else 0

theorem cumIncidence_def (B : ℝ → ℝ) :
    cumIncidence B = fun t ↦ if 0 ≤ t then ∫ s in (0 : ℝ)..t, B s else 0 := by rfl

theorem cumIncidence_of_nonneg {B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    cumIncidence B t = ∫ s in (0 : ℝ)..t, B s := by
  simp [cumIncidence, ht]

theorem cumIncidence_of_neg {B : ℝ → ℝ} {t : ℝ} (ht : t < 0) :
    cumIncidence B t = 0 := by
  simp [cumIncidence, not_le_of_gt ht]

/-- Initial cumulative force of infection written in infectivity-age order before Tonelli's
change of variables. -/
noncomputable def initialForceAgeForm (u₀ P κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ a in Ici (0 : ℝ), (∫ r in (0 : ℝ)..t, u₀ (a - r) * (P a / P (a - r))) * κ a

theorem initialForceAgeForm_def (u₀ P κ : ℝ → ℝ) :
    initialForceAgeForm u₀ P κ = fun t ↦
      ∫ a in Ici (0 : ℝ), (∫ r in (0 : ℝ)..t, u₀ (a - r) * (P a / P (a - r))) * κ a := by rfl

@[simp, grind =]
theorem initialForceAgeForm_apply (u₀ P κ : ℝ → ℝ) (t : ℝ) :
    initialForceAgeForm u₀ P κ t =
      ∫ a in Ici (0 : ℝ), (∫ r in (0 : ℝ)..t, u₀ (a - r) * (P a / P (a - r))) * κ a := by rfl

/-- Instantaneous force of infection due to initial infectives at time $r \ge 0$,
$\int_0^\infty u_0(s) \frac{P(s + r)}{P(s)} \kappa(s + r) \, ds$. -/
noncomputable def initialForceRate (u₀ P κ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in Ici (0 : ℝ), u₀ s * (P (s + r) / P s) * κ (s + r)

theorem initialForceRate_def (u₀ P κ : ℝ → ℝ) :
    initialForceRate u₀ P κ = fun r ↦
      ∫ s in Ici (0 : ℝ), u₀ s * (P (s + r) / P s) * κ (s + r) := by rfl

@[simp, grind =]
theorem initialForceRate_apply (u₀ P κ : ℝ → ℝ) (r : ℝ) :
    initialForceRate u₀ P κ r =
      ∫ s in Ici (0 : ℝ), u₀ s * (P (s + r) / P s) * κ (s + r) := by rfl

/-- Cumulative initial force of infection $J_0(t) = \int_0^t \int_0^\infty u_0(s)
\frac{P(s + r)}{P(s)} \kappa(s + r) \, ds \, dr$. -/
noncomputable def initialCumForce (u₀ P κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, initialForceRate u₀ P κ r

theorem initialCumForce_def (u₀ P κ : ℝ → ℝ) :
    initialCumForce u₀ P κ = fun t ↦ ∫ r in (0 : ℝ)..t, initialForceRate u₀ P κ r := by rfl

@[simp, grind =]
theorem initialCumForce_apply (u₀ P κ : ℝ → ℝ) (t : ℝ) :
    initialCumForce u₀ P κ t = ∫ r in (0 : ℝ)..t, initialForceRate u₀ P κ r := by rfl

/-- Final cumulative initial force of infection $J_0^\infty = \int_0^\infty \int_0^\infty u_0(s)
\frac{P(s + r)}{P(s)} \kappa(s + r) \, ds \, dr$. -/
noncomputable def initialCumForceFinal (u₀ P κ : ℝ → ℝ) : ℝ :=
  ∫ r in Ici (0 : ℝ), initialForceRate u₀ P κ r

theorem initialCumForceFinal_def (u₀ P κ : ℝ → ℝ) :
    initialCumForceFinal u₀ P κ = ∫ r in Ici (0 : ℝ), initialForceRate u₀ P κ r := by rfl

/-- Number of susceptible hosts $S(t) = S_0 e^{-J(t)}$ at time $t$. -/
noncomputable def susceptibles (S₀ : ℝ) (J : ℝ → ℝ) (t : ℝ) : ℝ :=
  S₀ * Real.exp (-J t)

theorem susceptibles_def (S₀ : ℝ) (J : ℝ → ℝ) :
    susceptibles S₀ J = fun t ↦ S₀ * Real.exp (-J t) := by rfl

@[simp, grind =]
theorem susceptibles_apply (S₀ : ℝ) (J : ℝ → ℝ) (t : ℝ) :
    susceptibles S₀ J t = S₀ * Real.exp (-J t) := by rfl

/-- Final size of susceptible hosts $S(\infty) = S_0 e^{-J(\infty)}$. -/
noncomputable def finalSusceptibles (S₀ J_inf : ℝ) : ℝ :=
  S₀ * Real.exp (-J_inf)

theorem finalSusceptibles_def :
    finalSusceptibles = fun S₀ J_inf ↦ S₀ * Real.exp (-J_inf) := by rfl

@[simp, grind =]
theorem finalSusceptibles_apply (S₀ J_inf : ℝ) :
    finalSusceptibles S₀ J_inf = S₀ * Real.exp (-J_inf) := by rfl

/-- The threshold-delay set $L(t, m) = \{r \in [0, t] \mid \int_r^t I(s) \, ds = m\}$ of
infection times whose cumulative dosage up to time $t$ equals the resistance $m$. -/
def thresholdDelaySet (I : ℝ → ℝ) (t m : ℝ) : Set ℝ :=
  {r ∈ Icc 0 t | (∫ s in r..t, I s) = m}

theorem thresholdDelaySet_def (I : ℝ → ℝ) (t m : ℝ) :
    thresholdDelaySet I t m = {r ∈ Icc 0 t | (∫ s in r..t, I s) = m} := by rfl

@[simp, grind =]
theorem mem_thresholdDelaySet_iff {I : ℝ → ℝ} {t m r : ℝ} :
    r ∈ thresholdDelaySet I t m ↔ r ∈ Icc 0 t ∧ (∫ s in r..t, I s) = m := by rfl

/-- Lower threshold-delay time $\tau_\diamond(t, m) = \inf L(t, m)$. -/
noncomputable def tauInf (I : ℝ → ℝ) (t m : ℝ) : ℝ :=
  sInf (thresholdDelaySet I t m)

theorem tauInf_def (I : ℝ → ℝ) (t m : ℝ) :
    tauInf I t m = sInf (thresholdDelaySet I t m) := by rfl

/-- Upper threshold-delay time $\tau^\diamond(t, m) = \sup L(t, m)$. -/
noncomputable def tauSup (I : ℝ → ℝ) (t m : ℝ) : ℝ :=
  sSup (thresholdDelaySet I t m)

theorem tauSup_def (I : ℝ → ℝ) (t m : ℝ) :
    tauSup I t m = sSup (thresholdDelaySet I t m) := by rfl

/-- Effective infectivity kernel $\xi(a) = S_0 P(a) \kappa(a)$ at infectivity age $a$. -/
def infectivityKernel (S₀ : ℝ) (P κ : ℝ → ℝ) (a : ℝ) : ℝ :=
  S₀ * P a * κ a

theorem infectivityKernel_def (S₀ : ℝ) (P κ : ℝ → ℝ) :
    infectivityKernel S₀ P κ = fun a ↦ S₀ * P a * κ a := by rfl

@[simp, grind =]
theorem infectivityKernel_apply (S₀ : ℝ) (P κ : ℝ → ℝ) (a : ℝ) :
    infectivityKernel S₀ P κ a = S₀ * P a * κ a := by rfl

/-- Basic reproduction number without resistance,
$\mathcal{R}_0 = \mathcal{R}_\diamond = S_0 \int_0^\infty P(a) \kappa(a) \, da$: the average
number of secondary infections generated by a typical freshly infective host in a completely
susceptible population of size $S_0$ with zero resistance. -/
noncomputable def basicReproductionNumber (S₀ : ℝ) (P κ : ℝ → ℝ) : ℝ :=
  S₀ * ∫ a in Ici (0 : ℝ), P a * κ a

theorem basicReproductionNumber_def (S₀ : ℝ) (P κ : ℝ → ℝ) :
    basicReproductionNumber S₀ P κ = S₀ * ∫ a in Ici (0 : ℝ), P a * κ a := by rfl

theorem integral_infectivityKernel (S₀ : ℝ) (P κ : ℝ → ℝ) :
    (∫ a in Ici (0 : ℝ), infectivityKernel S₀ P κ a) = basicReproductionNumber S₀ P κ := by
  simp_rw [infectivityKernel_apply, mul_assoc, integral_const_mul, basicReproductionNumber_def]

/-- Threshold number of initial susceptibles $S^\sharp = (\int_0^\infty P(a) \kappa(a) \, da)^{-1}$
corresponding to $\mathcal{R}_0 = 1$. -/
noncomputable def susceptibleThreshold (P κ : ℝ → ℝ) : ℝ :=
  (∫ a in Ici (0 : ℝ), P a * κ a)⁻¹

theorem susceptibleThreshold_def (P κ : ℝ → ℝ) :
    susceptibleThreshold P κ = (∫ a in Ici (0 : ℝ), P a * κ a)⁻¹ := by rfl

/-! ### Fixed-resistance Volterra operator and final-size kernel -/

/-- The Volterra integral operator $G(J)(t) = \int_0^t f([J(t - a) - m]_+) \xi(a) \, da + J_0(t)$
for fixed host resistance $m$. -/
noncomputable def fixedVolterraOp (ξ : ℝ → ℝ) (m : ℝ) (J₀ J : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ a in (0 : ℝ)..t, skellam (posPart (J (t - a) - m)) * ξ a) + J₀ t

theorem fixedVolterraOp_def (ξ : ℝ → ℝ) (m : ℝ) (J₀ J : ℝ → ℝ) :
    fixedVolterraOp ξ m J₀ J = fun t ↦
      (∫ a in (0 : ℝ)..t, skellam (posPart (J (t - a) - m)) * ξ a) + J₀ t := by rfl

@[simp, grind =]
theorem fixedVolterraOp_apply (ξ : ℝ → ℝ) (m : ℝ) (J₀ J : ℝ → ℝ) (t : ℝ) :
    fixedVolterraOp ξ m J₀ J t =
      (∫ a in (0 : ℝ)..t, skellam (posPart (J (t - a) - m)) * ξ a) + J₀ t := by rfl

/-- Monotone Picard iteration $J_0, G(J_0), G^2(J_0), \dots$ for the fixed-resistance Volterra
equation. -/
noncomputable def fixedVolterraIter (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => J₀
  | n + 1 => fixedVolterraOp ξ m J₀ (fixedVolterraIter ξ m J₀ n)

@[simp, grind =]
theorem fixedVolterraIter_zero (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) :
    fixedVolterraIter ξ m J₀ 0 = J₀ := by rfl

@[simp, grind =]
theorem fixedVolterraIter_succ (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) (n : ℕ) :
    fixedVolterraIter ξ m J₀ (n + 1) =
      fixedVolterraOp ξ m J₀ (fixedVolterraIter ξ m J₀ n) := by rfl

/-- The cumulative force of infection $J(t) = \sup_{n \in \mathbb{N}} J_n(t)$ for fixed
resistance $m$. -/
noncomputable def fixedCumForce (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ n : ℕ, fixedVolterraIter ξ m J₀ n t

theorem fixedCumForce_def (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) :
    fixedCumForce ξ m J₀ = fun t ↦ ⨆ n : ℕ, fixedVolterraIter ξ m J₀ n t := by rfl

theorem fixedCumForce_apply (ξ : ℝ → ℝ) (m : ℝ) (J₀ : ℝ → ℝ) (t : ℝ) :
    fixedCumForce ξ m J₀ t = ⨆ n : ℕ, fixedVolterraIter ξ m J₀ n t := by rfl

/-- Final-size kernel $F(y) = \mathcal{R}_0 f([y - m]_+)$ for fixed resistance $m$. -/
noncomputable def fixedKernel (R₀ m y : ℝ) : ℝ :=
  R₀ * skellam (posPart (y - m))

theorem fixedKernel_def (R₀ m : ℝ) :
    fixedKernel R₀ m = fun y ↦ R₀ * skellam (posPart (y - m)) := by rfl

@[simp, grind =]
theorem fixedKernel_apply (R₀ m y : ℝ) :
    fixedKernel R₀ m y = R₀ * skellam (posPart (y - m)) := by rfl

/-! ### Distributed-resistance Volterra operator and final-size kernel -/

/-- Population-averaged incidence response $\int_0^\infty \sigma(m) f([y - m]_+) \, dm$ under
resistance density $\sigma$. -/
noncomputable def distributedResponse (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ m in Ici (0 : ℝ), σ m * skellam (posPart (y - m))

theorem distributedResponse_def (σ : ℝ → ℝ) :
    distributedResponse σ = fun y ↦ ∫ m in Ici (0 : ℝ), σ m * skellam (posPart (y - m)) := by rfl

@[simp, grind =]
theorem distributedResponse_apply (σ : ℝ → ℝ) (y : ℝ) :
    distributedResponse σ y = ∫ m in Ici (0 : ℝ), σ m * skellam (posPart (y - m)) := by rfl

/-- The Volterra integral operator for distributed host resistance with density $\sigma$. -/
noncomputable def distributedVolterraOp (ξ σ J₀ J : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ a in (0 : ℝ)..t, distributedResponse σ (J (t - a)) * ξ a) + J₀ t

theorem distributedVolterraOp_def (ξ σ J₀ J : ℝ → ℝ) :
    distributedVolterraOp ξ σ J₀ J = fun t ↦
      (∫ a in (0 : ℝ)..t, distributedResponse σ (J (t - a)) * ξ a) + J₀ t := by rfl

@[simp, grind =]
theorem distributedVolterraOp_apply (ξ σ J₀ J : ℝ → ℝ) (t : ℝ) :
    distributedVolterraOp ξ σ J₀ J t =
      (∫ a in (0 : ℝ)..t, distributedResponse σ (J (t - a)) * ξ a) + J₀ t := by rfl

/-- Monotone Picard iteration for the distributed-resistance Volterra equation. -/
noncomputable def distributedVolterraIter (ξ σ J₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => J₀
  | n + 1 => distributedVolterraOp ξ σ J₀ (distributedVolterraIter ξ σ J₀ n)

@[simp, grind =]
theorem distributedVolterraIter_zero (ξ σ J₀ : ℝ → ℝ) :
    distributedVolterraIter ξ σ J₀ 0 = J₀ := by rfl

@[simp, grind =]
theorem distributedVolterraIter_succ (ξ σ J₀ : ℝ → ℝ) (n : ℕ) :
    distributedVolterraIter ξ σ J₀ (n + 1) =
      distributedVolterraOp ξ σ J₀ (distributedVolterraIter ξ σ J₀ n) := by rfl

/-- The cumulative force of infection $J(t) = \sup_{n \in \mathbb{N}} J_n(t)$ for distributed
resistance with density $\sigma$. -/
noncomputable def distributedCumForce (ξ σ J₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ⨆ n : ℕ, distributedVolterraIter ξ σ J₀ n t

theorem distributedCumForce_def (ξ σ J₀ : ℝ → ℝ) :
    distributedCumForce ξ σ J₀ = fun t ↦ ⨆ n : ℕ, distributedVolterraIter ξ σ J₀ n t := by rfl

theorem distributedCumForce_apply (ξ σ J₀ : ℝ → ℝ) (t : ℝ) :
    distributedCumForce ξ σ J₀ t = ⨆ n : ℕ, distributedVolterraIter ξ σ J₀ n t := by rfl

/-- Final-size kernel $F(y) = \mathcal{R}_\diamond \int_0^y \sigma(m) f(y - m) \, dm$ for
distributed resistance on $\mathbb{R}_+$. -/
noncomputable def distributedKernel (R_d : ℝ) (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  R_d * ∫ m in (0 : ℝ)..y, σ m * skellam (y - m)

theorem distributedKernel_def (R_d : ℝ) (σ : ℝ → ℝ) :
    distributedKernel R_d σ = fun y ↦ R_d * ∫ m in (0 : ℝ)..y, σ m * skellam (y - m) := by rfl

@[simp, grind =]
theorem distributedKernel_apply (R_d : ℝ) (σ : ℝ → ℝ) (y : ℝ) :
    distributedKernel R_d σ y = R_d * ∫ m in (0 : ℝ)..y, σ m * skellam (y - m) := by rfl

/-- Convolution integral $\int_0^y \sigma(m) e^{m - y} \, dm$ appearing in $F'(y)$ for
distributed resistance. -/
noncomputable def distributedDerivIntegral (σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ m in (0 : ℝ)..y, σ m * Real.exp (m - y)

theorem distributedDerivIntegral_def (σ : ℝ → ℝ) :
    distributedDerivIntegral σ = fun y ↦ ∫ m in (0 : ℝ)..y, σ m * Real.exp (m - y) := by rfl

@[simp, grind =]
theorem distributedDerivIntegral_apply (σ : ℝ → ℝ) (y : ℝ) :
    distributedDerivIntegral σ y = ∫ m in (0 : ℝ)..y, σ m * Real.exp (m - y) := by rfl

/-- Jump threshold parameter $\mathcal{T} = \mathcal{R}_\diamond \sup_{y \ge 0}
\int_0^y \sigma(m) e^{m - y} \, dm$ for distributed resistance. -/
noncomputable def distributedJumpThreshold (R_d : ℝ) (σ : ℝ → ℝ) : ℝ :=
  R_d * sSup (distributedDerivIntegral σ '' Ici 0)

theorem distributedJumpThreshold_def (R_d : ℝ) (σ : ℝ → ℝ) :
    distributedJumpThreshold R_d σ = R_d * sSup (distributedDerivIntegral σ '' Ici 0) := by rfl

/-! ### Gamma-distributed resistance -/

/-- Normalization factor $\beta = 1 / \Gamma(\alpha + 1)$ for the Gamma resistance density. -/
noncomputable def gammaScale (α : ℝ) : ℝ :=
  (Real.Gamma (α + 1))⁻¹

theorem gammaScale_def : gammaScale = fun α ↦ (Real.Gamma (α + 1))⁻¹ := by rfl

@[simp, grind =]
theorem gammaScale_apply (α : ℝ) : gammaScale α = (Real.Gamma (α + 1))⁻¹ := by rfl

/-- Gamma resistance probability density $\sigma(m) = \beta m^\alpha e^{-m}$ on $\mathbb{R}_+$. -/
noncomputable def gammaDensity (α m : ℝ) : ℝ :=
  gammaScale α * m ^ α * Real.exp (-m)

theorem gammaDensity_def (α : ℝ) :
    gammaDensity α = fun m ↦ gammaScale α * m ^ α * Real.exp (-m) := by rfl

@[simp, grind =]
theorem gammaDensity_apply (α m : ℝ) :
    gammaDensity α m = gammaScale α * m ^ α * Real.exp (-m) := by rfl

/-- Final-size kernel $F(y)$ for Gamma-distributed resistance with parameter $\alpha > -1$. -/
noncomputable def gammaKernel (R_d α y : ℝ) : ℝ :=
  distributedKernel R_d (gammaDensity α) y

theorem gammaKernel_def (R_d α : ℝ) :
    gammaKernel R_d α = distributedKernel R_d (gammaDensity α) := by rfl

@[simp, grind =]
theorem gammaKernel_apply (R_d α y : ℝ) :
    gammaKernel R_d α y = distributedKernel R_d (gammaDensity α) y := by rfl

/-- Explicit jump threshold $\mathcal{T} = \mathcal{R}_\diamond \beta (\alpha + 1)^\alpha
e^{-(\alpha + 1)}$ for Gamma-distributed resistance. -/
noncomputable def gammaThreshold (R_d α : ℝ) : ℝ :=
  R_d * gammaScale α * (α + 1) ^ α * Real.exp (-(α + 1))

theorem gammaThreshold_def (R_d α : ℝ) :
    gammaThreshold R_d α = R_d * gammaScale α * (α + 1) ^ α * Real.exp (-(α + 1)) := by rfl

end Papers.arxiv_2409_17278
