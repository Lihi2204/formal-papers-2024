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

public import Papers.arxiv_2406_06722.ExistenceWaves
public import Papers.arxiv_2406_06722.ConformalReduction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Formalization Notes for Lemma 3 and `full-single-eq` of `arXiv:2406.06722`

Formal counterexamples and repairs for Lemma 3 (`\label{lemma-3}`, line 461) and the Appendix A
moving-frame scalar equation (`\label{full-single-eq}`, line 1271) of Spencer Locke and Dmitry E.
Pelinovsky, *"On smooth and peaked traveling waves in a local model for shallow water waves"*
(`ToyModelBabenkoFin.tex`, `arXiv:2406.06722`).

## Main declarations

- `Papers.arxiv_2406_06722.errata_lemma_3_literal_sign_counterexample`: refutes the literal
  endpoint hypothesis $\eta(u) \to -c^2 / 2$ as $u \to u_-^+$ together with the claimed
  asymptotic expansion around $c^2 / 2$ for any $c > 0$, $\mathcal{E} > c^4 / 8$, and $u_- < u_+$.
- `Papers.arxiv_2406_06722.lemma3CounterexampleLength` and
  `Papers.arxiv_2406_06722.lemma3LiteralCounterexampleProfile`: genuine supercritical
  ($\mathcal{E} > \mathcal{E}_c$) ODE solution built from `singularOrbit` on
  $(u_1, u_1 + u_0)$ satisfying `IsTravelingWaveODEOn`, constant first integral $\mathcal{E}$,
  $\eta < c^2/2$, $\eta(u) \to -c^2 / 2$ as $u \to u_1^+$, and $\eta(u) \to c^2 / 2$ as
  $u \to u_2^-$ while failing `(\ref{sol-expansion})` around $+c^2 / 2$.
- `Papers.arxiv_2406_06722.exists_lemma_3_literal_sign_counterexample`: existence of such a
  genuine supercritical ODE counterexample for any $c > 0$, $\mathcal{E} > c^4/8$, and $u_1$.
- `Papers.arxiv_2406_06722.errata_lemma_3_corrected_endpoint_limit` and
  `Papers.arxiv_2406_06722.lemma3LeadingSingularProfile`: repaired zero-order limit under
  $\eta(u) \to c^2 / 2$ as $u \to u_1^+$.
- `Papers.arxiv_2406_06722.SatisfiesLiteralFullSingleEqAt`,
  `Papers.arxiv_2406_06722.errata_full_single_eq_literal_counterexample`,
  `Papers.arxiv_2406_06722.exists_full_single_eq_literal_counterexample`: literal printed version
  of `(\ref{full-single-eq})` (line 1271, missing speed factor $c$) and compiling `CircleSobolev`
  counterexample satisfying `SatisfiesEtaZetaSystemAt` and `SatisfiesFullSingleEqAt` while
  refuting `SatisfiesLiteralFullSingleEqAt`.

## Source correspondence

- `ToyModelBabenkoFin.tex`:
  - Section 2, Lemma 3 (`\label{lemma-3}`, lines 458–466) and `(\ref{sol-expansion})` (line 464).
  - Appendix A, `(\ref{system-eta-zeta})` (lines 1258–1265) and `(\ref{full-single-eq})`
    (lines 1266–1275).

## Formalization Notes

1. In `ToyModelBabenkoFin.tex`, line 461, the endpoint hypothesis is printed as
   $\eta(u) \to \pm \frac{c^2}{2}$ as $u \to u_{\pm}$, whereas both endpoints $u_-$ and $u_+$ lie
   on $\eta = +\frac{c^2}{2}$. Under the literal negative sign at $u_-^+$, the supercritical orbit
   crosses $-\frac{c^2}{2}$ inside $(0, L(\mathcal{E}, c))$ and fails `(\ref{sol-expansion})` by
   $c^2 > 0$. Replacing $\pm \frac{c^2}{2}$ by $+\frac{c^2}{2}$ restores consistency.
2. In `ToyModelBabenkoFin.tex`, line 1271, expanding $c x_t$ via
   $x_t = h'(t)(\partial_h T_h^{-1})\eta + T_h^{-1}\eta_t$ yields $+(c h'(t))(\partial_h
   T_h^{-1})\eta$, whereas line 1271 omits the speed factor $c$ and prints $+h'(t)(\partial_h
   T_h^{-1})\eta$. Whenever $c \ne 1$, $h'(t) \ne 0$, and $(\partial_h T_h^{-1})\eta \ne 0$, any
   solution of `(\ref{system-eta-zeta})` fails the literal line 1271 formula while satisfying the
   repaired `SatisfiesFullSingleEqAt`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06722

local instance instFactTwoPiPosErrata : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private theorem tendsto_abs_sub_rpow_two_thirds (u₁ : ℝ) :
    Filter.Tendsto (fun u : ℝ ↦ |u - u₁| ^ ((2 : ℝ) / 3))
      (nhdsWithin u₁ (Set.Ioi u₁)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨ε ^ ((3 : ℝ) / 2), Real.rpow_pos_of_pos hε _, fun u _ hu ↦ ?_⟩
  rw [Real.dist_eq] at hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |u - u₁| ^ ((2 : ℝ) / 3)
      < (ε ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) :=
        Real.rpow_lt_rpow (abs_nonneg _) hu (by norm_num)
    _ = ε := by
        rw [← show ((3 : ℝ) / 2)⁻¹ = (2 : ℝ) / 3 by norm_num]
        exact Real.rpow_rpow_inv (le_of_lt hε) (by norm_num)

/-- Disproof of the literal sign choice $\eta(u) \to -c^2 / 2$ as $u \to u_-^+$ in Lemma 3
(`\label{lemma-3}`, line 461 of `ToyModelBabenkoFin.tex`): for any $c > 0$, $\mathcal{E} > c^4 / 8$,
and $u_1 < u_2$, no profile $\eta : \mathbb{R} \to \mathbb{R}$ approaching $-c^2 / 2$ from the right
at $u_1$ can satisfy the claimed asymptotic expansion around $+c^2 / 2$. -/
theorem errata_lemma_3_literal_sign_counterexample
    {c ℰ u₁ u₂ : ℝ} (hc : 0 < c) (hℰ : c ^ 4 / 8 < ℰ) (hu : u₁ < u₂)
    {η : ℝ → ℝ}
    (hη : Filter.Tendsto η (nhdsWithin u₁ (Set.Ioi u₁)) (nhds (-c ^ 2 / 2))) :
    ¬Filter.Tendsto
      (fun u ↦ η u - (c ^ 2 / 2 -
        (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - c ^ 4 / 8) ^ ((1 : ℝ) / 3) *
          |u - u₁| ^ ((2 : ℝ) / 3)))
      (nhdsWithin u₁ (Set.Ioi u₁)) (nhds 0) := by
  intro hexp
  have hℰ' : energyCrit c < ℰ := by rw [energyCrit_def]; exact hℰ
  have hC : 0 < singularLeadingCoeff c ℰ := singularLeadingCoeff_pos hℰ'
  have hc2 : 0 < c ^ 2 / 4 := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hη (c ^ 2 / 4) hc2
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hexp (c ^ 2 / 4) hc2
  set δ₃ : ℝ := (c ^ 2 / (2 * singularLeadingCoeff c ℰ)) ^ ((3 : ℝ) / 2)
  have hδ₃_pos : 0 < δ₃ := Real.rpow_pos_of_pos (by positivity) _
  set δ : ℝ := min (min δ₁ δ₂) (min δ₃ (u₂ - u₁))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁_pos hδ₂_pos) (lt_min hδ₃_pos (sub_pos.mpr hu))
  set u : ℝ := u₁ + δ / 2
  have hu_mem : u ∈ Set.Ioi u₁ := show u₁ < u₁ + δ / 2 by linarith
  have hu_dist : dist u u₁ = δ / 2 := by
    rw [Real.dist_eq, show u - u₁ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
  have h1 : dist (η u) (-c ^ 2 / 2) < c ^ 2 / 4 := by
    have hδ_le : δ ≤ min δ₁ δ₂ := min_le_left (min δ₁ δ₂) (min δ₃ (u₂ - u₁))
    exact hδ₁ hu_mem (by rw [hu_dist]; linarith [min_le_left δ₁ δ₂])
  have h2 :
      dist (η u - (c ^ 2 / 2 -
        (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - c ^ 4 / 8) ^ ((1 : ℝ) / 3) *
          |u - u₁| ^ ((2 : ℝ) / 3))) 0 < c ^ 2 / 4 := by
    have hδ_le : δ ≤ min δ₁ δ₂ := min_le_left (min δ₁ δ₂) (min δ₃ (u₂ - u₁))
    exact hδ₂ hu_mem (by rw [hu_dist]; linarith [min_le_right δ₁ δ₂])
  have h3 : |u - u₁| < δ₃ := by
    rw [← Real.dist_eq, hu_dist]
    have hδ_le : δ ≤ min δ₃ (u₂ - u₁) := min_le_right (min δ₁ δ₂) (min δ₃ (u₂ - u₁))
    linarith [min_le_left δ₃ (u₂ - u₁)]
  have hpow : |u - u₁| ^ ((2 : ℝ) / 3) < c ^ 2 / (2 * singularLeadingCoeff c ℰ) := by
    calc |u - u₁| ^ ((2 : ℝ) / 3)
        < δ₃ ^ ((2 : ℝ) / 3) := Real.rpow_lt_rpow (abs_nonneg _) h3 (by norm_num)
      _ = c ^ 2 / (2 * singularLeadingCoeff c ℰ) := by
          dsimp [δ₃]
          rw [← show ((3 : ℝ) / 2)⁻¹ = (2 : ℝ) / 3 by norm_num]
          exact Real.rpow_rpow_inv (by positivity) (by norm_num)
  have hterm : singularLeadingCoeff c ℰ * |u - u₁| ^ ((2 : ℝ) / 3) < c ^ 2 / 2 := by
    have hmul := mul_lt_mul_of_pos_left hpow hC
    have hcancel :
        singularLeadingCoeff c ℰ * (c ^ 2 / (2 * singularLeadingCoeff c ℰ)) = c ^ 2 / 2 := by
      field_simp [ne_of_gt hC]
    linarith
  rw [Real.dist_eq, abs_lt] at h1
  rw [Real.dist_eq, sub_zero, abs_lt] at h2
  rw [← energyCrit_def c, ← singularLeadingCoeff_def] at h2
  linarith [h1.2, h2.1]

/-- Repair of the endpoint condition in Lemma 3: when $\eta(u) \to +c^2 / 2$
as $u \to u_1^+$, the difference $\eta(u) - (c^2 / 2 - C |u - u_1|^{2/3})$ tends to $0$ as
$u \to u_1^+$ for every $C \in \mathbb{R}$, matching the zero-order limit of the asymptotic
expansion `(\ref{sol-expansion})`. -/
theorem errata_lemma_3_corrected_endpoint_limit
    {c u₁ : ℝ} (C : ℝ) {η : ℝ → ℝ}
    (hη : Filter.Tendsto η (nhdsWithin u₁ (Set.Ioi u₁)) (nhds (c ^ 2 / 2))) :
    Filter.Tendsto
      (fun u ↦ η u - (c ^ 2 / 2 - C * |u - u₁| ^ ((2 : ℝ) / 3)))
      (nhdsWithin u₁ (Set.Ioi u₁)) (nhds 0) := by
  have hpow := (tendsto_abs_sub_rpow_two_thirds u₁).const_mul C
  have hsub := hη.sub ((tendsto_const_nhds (x := c ^ 2 / 2)).sub hpow)
  rw [mul_zero, sub_zero, sub_self] at hsub
  exact hsub

private theorem singularOrbit_halfPeriod {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    singularOrbit c ℰ (halfPeriodIntegral ℰ c) = -Real.sqrt (2 * ℰ) := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ
  have hL_pos : 0 < halfPeriodIntegral ℰ c := halfPeriodIntegral_pos hc hℰ_pos
  set a := Real.sqrt (2 * ℰ)
  have hlt_sqrt : c ^ 2 / 2 < a := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [energyCrit_def] at hℰ
    linarith
  have hle_ac : -a ≤ c ^ 2 / 2 := by
    linarith [sq_pos_of_pos hc, Real.sqrt_nonneg (2 * ℰ)]
  obtain ⟨_, _, hF_mono⟩ := halfPeriodAntideriv_props hc hℰ_pos
  rw [min_eq_right hlt_sqrt.le] at hF_mono
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
  have hmem_neg_a : (-a) ∈ Set.Icc (-a) (c ^ 2 / 2) := ⟨le_rfl, hle_ac⟩
  have hF_neg_a : F (-a) = 0 := by simp [F]
  have himg : (0 : ℝ) ∈ F '' Set.Icc (-a) (c ^ 2 / 2) := ⟨-a, hmem_neg_a, hF_neg_a⟩
  have hmem_inv := Function.invFunOn_mem himg
  have heq_inv := Function.invFunOn_eq himg
  rw [singularOrbit_def, evenPeriodicFold_eq_self_of_mem_Icc hL_pos ⟨hL_pos.le, le_rfl⟩,
    singularHalfProfile_def, sub_self]
  exact hF_mono.injOn hmem_inv hmem_neg_a (heq_inv.trans hF_neg_a.symm)

/-- Existence of an interior half-period point $u_0 \in (0, L(\mathcal{E}, c))$ where the
supercritical orbit `singularOrbit c ℰ` attains $-c^2 / 2$. -/
theorem exists_crossing_neg_half_sq {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    ∃ u₀ ∈ Set.Ioo 0 (halfPeriodIntegral ℰ c), singularOrbit c ℰ u₀ = -c ^ 2 / 2 := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ
  have hL_pos : 0 < halfPeriodIntegral ℰ c := halfPeriodIntegral_pos hc hℰ_pos
  obtain ⟨h0, _, hcont, _, _, _, _, _⟩ := singularOrbit_props hc hℰ
  have hL := singularOrbit_halfPeriod hc hℰ
  have hlt_sqrt : c ^ 2 / 2 < Real.sqrt (2 * ℰ) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [energyCrit_def] at hℰ
    linarith
  have hmem_range : (-c ^ 2 / 2 : ℝ) ∈
      Set.Icc (singularOrbit c ℰ (halfPeriodIntegral ℰ c)) (singularOrbit c ℰ 0) := by
    rw [h0, hL]
    exact ⟨by linarith, by linarith [sq_pos_of_pos hc]⟩
  obtain ⟨u₀, hu₀_icc, hu₀_eq⟩ := intermediate_value_Icc' hL_pos.le hcont.continuousOn hmem_range
  refine ⟨u₀, ⟨lt_of_le_of_ne hu₀_icc.1 ?_, lt_of_le_of_ne hu₀_icc.2 ?_⟩, hu₀_eq⟩
  · intro h; rw [← h, h0] at hu₀_eq; linarith [sq_pos_of_pos hc]
  · intro h; rw [h, hL] at hu₀_eq; linarith

/-- Sub-interval length $u_0 \in (0, L(\mathcal{E}, c))$ where the supercritical singular orbit
`singularOrbit c ℰ` attains $-c^2 / 2$ for $c > 0$ and $\mathcal{E} > \mathcal{E}_c$. -/
noncomputable def lemma3CounterexampleLength (c ℰ : ℝ) : ℝ :=
  if h : 0 < c ∧ energyCrit c < ℰ then (exists_crossing_neg_half_sq h.1 h.2).choose else 1

/-- Explicit supercritical traveling-wave solution $\eta(u) = \eta_{\mathrm{sing}}(u_0 - (u - u_1))$
built from `singularOrbit c ℰ` on $(u_1, u_1 + u_0)$ satisfying all ODE, energy, and bound
hypotheses of Lemma 3 while realizing the literal left-endpoint sign $\eta(u) \to -c^2 / 2$. -/
noncomputable def lemma3LiteralCounterexampleProfile (c ℰ u₁ u : ℝ) : ℝ :=
  singularOrbit c ℰ (lemma3CounterexampleLength c ℰ - (u - u₁))

/-- Properties of `lemma3LiteralCounterexampleProfile` for any $c > 0$ and
$\mathcal{E} > c^4 / 8$: on $(u_1, u_2)$ with
$u_2 = u_1 + \mathrm{lemma3CounterexampleLength}\,c\,\mathcal{E}$, it is a genuine continuous
$C^2(u_1, u_2)$ solution of `(ode-model)` with first integral $\mathcal{E} > \mathcal{E}_c$,
$\eta(u) < c^2 / 2$ on $(u_1, u_2)$, $\eta(u) \to -c^2 / 2$ as $u \to u_1^+$, and
$\eta(u) \to c^2 / 2$ as $u \to u_2^-$. -/
theorem lemma3LiteralCounterexampleProfile_props
    {c ℰ : ℝ} (hc : 0 < c) (hℰ : c ^ 4 / 8 < ℰ) (u₁ : ℝ) :
    let u₂ := u₁ + lemma3CounterexampleLength c ℰ
    let η := lemma3LiteralCounterexampleProfile c ℰ u₁
    u₁ < u₂ ∧ Continuous η ∧ IsTravelingWaveODEOn c η (Set.Ioo u₁ u₂) ∧
      (∀ u ∈ Set.Ioo u₁ u₂, η u < c ^ 2 / 2) ∧
      (∀ u ∈ Set.Ioo u₁ u₂, firstIntegral c (η u) (deriv η u) = ℰ) ∧
      Filter.Tendsto η (nhdsWithin u₁ (Set.Ioi u₁)) (nhds (-c ^ 2 / 2)) ∧
      Filter.Tendsto η (nhdsWithin u₂ (Set.Iio u₂)) (nhds (c ^ 2 / 2)) := by
  have hℰ' : energyCrit c < ℰ := by rw [energyCrit_def]; exact hℰ
  have hlen_def : lemma3CounterexampleLength c ℰ =
      (exists_crossing_neg_half_sq hc hℰ').choose := by
    dsimp only [lemma3CounterexampleLength]
    split_ifs with h
    · rfl
    · exact absurd ⟨hc, hℰ'⟩ h
  set u₀ := lemma3CounterexampleLength c ℰ
  have hu₀_spec : u₀ ∈ Set.Ioo 0 (halfPeriodIntegral ℰ c) ∧ singularOrbit c ℰ u₀ = -c ^ 2 / 2 := by
    rw [hlen_def]; exact (exists_crossing_neg_half_sq hc hℰ').choose_spec
  set u₂ := u₁ + u₀
  set φ : ℝ → ℝ := fun u ↦ u₀ - (u - u₁)
  set g : ℝ → ℝ := singularOrbit c ℰ
  set η : ℝ → ℝ := fun u ↦ g (φ u)
  obtain ⟨hg0, _, hg_cont, _, _, hg_ode, hg_lt, hg_en⟩ := singularOrbit_props hc hℰ'
  have hφ_mem : ∀ u ∈ Set.Ioo u₁ u₂, φ u ∈ Set.Ioo 0 (halfPeriodIntegral ℰ c) := fun u hu ↦
    ⟨by dsimp [φ]; linarith [hu.2], by dsimp [φ]; linarith [hu.1, hu₀_spec.1.2]⟩
  have hφ_deriv : ∀ u, HasDerivAt φ (-1) u := fun u ↦ by
    have h : HasDerivAt (fun v ↦ u₀ - (v - u₁)) (0 - 1) u :=
      (hasDerivAt_const u u₀).sub ((hasDerivAt_id u).sub_const u₁)
    exact h.congr_deriv (by ring)
  have hg_c2 : ContDiffOn ℝ 2 g (Set.Ioo 0 (halfPeriodIntegral ℰ c)) :=
    (isTravelingWaveODEOn_iff.mp hg_ode).1
  have hg_eq : ∀ u ∈ Set.Ioo 0 (halfPeriodIntegral ℰ c),
      (c ^ 2 - 2 * g u) * deriv (deriv g) u - (deriv g u) ^ 2 + g u = 0 :=
    (isTravelingWaveODEOn_iff.mp hg_ode).2
  have hg_d1 : ContDiffOn ℝ 1 (deriv g) (Set.Ioo 0 (halfPeriodIntegral ℰ c)) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hg_c2).2.2
  have hφ_c2 : ContDiff ℝ 2 φ :=
    ContDiff.sub contDiff_const (ContDiff.sub contDiff_id contDiff_const)
  have hη_c2 : ContDiffOn ℝ 2 η (Set.Ioo u₁ u₂) :=
    hg_c2.comp hφ_c2.contDiffOn hφ_mem
  have hη_d1_eq : ∀ u ∈ Set.Ioo u₁ u₂, deriv η u = -deriv g (φ u) := fun u hu ↦ by
    have hdiff_g : DifferentiableAt ℝ g (φ u) :=
      (hg_c2.differentiableOn (by decide)).differentiableAt
        (isOpen_Ioo.mem_nhds (hφ_mem u hu))
    simpa [η, Function.comp_def, mul_neg_one] using
      (HasDerivAt.comp u hdiff_g.hasDerivAt (hφ_deriv u)).deriv
  have hη_d2_eq : ∀ u ∈ Set.Ioo u₁ u₂, deriv (deriv η) u = deriv (deriv g) (φ u) := fun u hu ↦ by
    have hdiff_dg : DifferentiableAt ℝ (deriv g) (φ u) :=
      (hg_d1.differentiableOn (by decide)).differentiableAt
        (isOpen_Ioo.mem_nhds (hφ_mem u hu))
    have hd_comp : HasDerivAt (fun v ↦ -deriv g (φ v)) (-(deriv (deriv g) (φ u) * (-1))) u :=
      (HasDerivAt.comp u hdiff_dg.hasDerivAt (hφ_deriv u)).neg
    have hev : deriv η =ᶠ[nhds u] fun v ↦ -deriv g (φ v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
      exact hη_d1_eq v hv
    have hd := hd_comp.congr_of_eventuallyEq hev
    rw [show -(deriv (deriv g) (φ u) * -1) = deriv (deriv g) (φ u) by ring] at hd
    exact hd.deriv
  change u₁ < u₂ ∧ Continuous η ∧ IsTravelingWaveODEOn c η (Set.Ioo u₁ u₂) ∧
    (∀ u ∈ Set.Ioo u₁ u₂, η u < c ^ 2 / 2) ∧
    (∀ u ∈ Set.Ioo u₁ u₂, firstIntegral c (η u) (deriv η u) = ℰ) ∧
    Filter.Tendsto η (nhdsWithin u₁ (Set.Ioi u₁)) (nhds (-c ^ 2 / 2)) ∧
    Filter.Tendsto η (nhdsWithin u₂ (Set.Iio u₂)) (nhds (c ^ 2 / 2))
  refine ⟨by linarith [hu₀_spec.1.1], hg_cont.comp hφ_c2.continuous,
    isTravelingWaveODEOn_iff.mpr ⟨hη_c2, fun u hu ↦ ?_⟩,
    fun u hu ↦ hg_lt (φ u) (hφ_mem u hu),
    fun u hu ↦ ?_, ?_, ?_⟩
  · rw [hη_d2_eq u hu, hη_d1_eq u hu, neg_sq]
    exact hg_eq (φ u) (hφ_mem u hu)
  · rw [hη_d1_eq u hu, firstIntegral_def, neg_sq, ← firstIntegral_def]
    exact hg_en (φ u) (hφ_mem u hu)
  · have hc_at : ContinuousAt η u₁ := (hg_cont.comp hφ_c2.continuous).continuousAt
    have hval : η u₁ = -c ^ 2 / 2 := by
      simp only [η, φ, sub_self, sub_zero, hu₀_spec.2]
    rw [← hval]
    exact hc_at.tendsto.mono_left nhdsWithin_le_nhds
  · have hc_at : ContinuousAt η u₂ := (hg_cont.comp hφ_c2.continuous).continuousAt
    have hval : η u₂ = c ^ 2 / 2 := by
      simp only [η, φ, u₂, add_sub_cancel_left, sub_self, g, hg0]
    rw [← hval]
    exact hc_at.tendsto.mono_left nhdsWithin_le_nhds

/-- For every $c > 0$, $\mathcal{E} > c^4 / 8$, and $u_1 \in \mathbb{R}$, the concrete genuine ODE
profile `lemma3LiteralCounterexampleProfile` satisfies all standing and local ODE/energy hypotheses
while refuting `(\ref{sol-expansion})` around $+c^2 / 2$. -/
theorem lemma3LiteralCounterexampleProfile_fails_expansion
    {c ℰ : ℝ} (hc : 0 < c) (hℰ : c ^ 4 / 8 < ℰ) (u₁ : ℝ) :
    ¬Filter.Tendsto
      (fun u ↦ lemma3LiteralCounterexampleProfile c ℰ u₁ u - (c ^ 2 / 2 -
        (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - c ^ 4 / 8) ^ ((1 : ℝ) / 3) *
          |u - u₁| ^ ((2 : ℝ) / 3)))
      (nhdsWithin u₁ (Set.Ioi u₁)) (nhds 0) := by
  have hp := lemma3LiteralCounterexampleProfile_props hc hℰ u₁
  exact errata_lemma_3_literal_sign_counterexample hc hℰ hp.1 hp.2.2.2.2.2.1

/-- For any $c > 0$, $\mathcal{E} > c^4 / 8$, and $u_1 \in \mathbb{R}$, there exists a genuine
supercritical $C^2(u_1, u_2)$ solution $\eta$ of `(\ref{ode-model})` satisfying $\eta < c^2/2$ on
$(u_1, u_2)$, `firstIntegral c (η u) (deriv η u) = ℰ`, $\eta(u) \to -c^2 / 2$ as $u \to u_1^+$, and
$\eta(u) \to c^2 / 2$ as $u \to u_2^-$ that fails the literal asymptotic expansion
`(\ref{sol-expansion})`. -/
theorem exists_lemma_3_literal_sign_counterexample
    {c ℰ : ℝ} (hc : 0 < c) (hℰ : c ^ 4 / 8 < ℰ) (u₁ : ℝ) :
    ∃ u₂ > u₁, ∃ η : ℝ → ℝ,
      ContinuousOn η (Set.Icc u₁ u₂) ∧
      IsTravelingWaveODEOn c η (Set.Ioo u₁ u₂) ∧
      (∀ u ∈ Set.Ioo u₁ u₂, η u < c ^ 2 / 2) ∧
      (∀ u ∈ Set.Ioo u₁ u₂, firstIntegral c (η u) (deriv η u) = ℰ) ∧
      Filter.Tendsto η (nhdsWithin u₁ (Set.Ioi u₁)) (nhds (-c ^ 2 / 2)) ∧
      Filter.Tendsto η (nhdsWithin u₂ (Set.Iio u₂)) (nhds (c ^ 2 / 2)) ∧
      ¬Filter.Tendsto
        (fun u ↦ η u - (c ^ 2 / 2 -
          (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - c ^ 4 / 8) ^ ((1 : ℝ) / 3) *
            |u - u₁| ^ ((2 : ℝ) / 3)))
        (nhdsWithin u₁ (Set.Ioi u₁)) (nhds 0) := by
  have hp := lemma3LiteralCounterexampleProfile_props hc hℰ u₁
  exact ⟨u₁ + lemma3CounterexampleLength c ℰ, hp.1, lemma3LiteralCounterexampleProfile c ℰ u₁,
    hp.2.1.continuousOn, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2,
    lemma3LiteralCounterexampleProfile_fails_expansion hc hℰ u₁⟩

/-- Explicit leading-order cusped profile
$\eta(u) = c^2 / 2 - (3/2)^{2/3} (\mathcal{E} - c^4 / 8)^{1/3} |u - u_1|^{2/3}$ from
`(\ref{sol-expansion})` witnessing the repaired endpoint limit $\eta(u) \to +c^2 / 2$ as
$u \to u_1^+$. -/
noncomputable def lemma3LeadingSingularProfile (c ℰ u₁ u : ℝ) : ℝ :=
  c ^ 2 / 2 - singularLeadingCoeff c ℰ * |u - u₁| ^ ((2 : ℝ) / 3)

/-- The leading-order singular profile approaches $+c^2 / 2$ as $u \to u_1^+$. -/
theorem tendsto_lemma3LeadingSingularProfile (c ℰ u₁ : ℝ) :
    Filter.Tendsto (lemma3LeadingSingularProfile c ℰ u₁)
      (nhdsWithin u₁ (Set.Ioi u₁)) (nhds (c ^ 2 / 2)) := by
  have hpow := (tendsto_abs_sub_rpow_two_thirds u₁).const_mul (singularLeadingCoeff c ℰ)
  have hsub := tendsto_const_nhds (x := c ^ 2 / 2) |>.sub hpow
  rw [mul_zero, sub_zero] at hsub
  exact hsub

/-- The leading-order singular profile satisfies the repaired Lemma 3 asymptotic limit at $u_1^+$.
-/
theorem lemma3LeadingSingularProfile_satisfies_limit (c ℰ u₁ : ℝ) :
    Filter.Tendsto
      (fun u ↦ lemma3LeadingSingularProfile c ℰ u₁ u - (c ^ 2 / 2 -
        (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - c ^ 4 / 8) ^ ((1 : ℝ) / 3) *
          |u - u₁| ^ ((2 : ℝ) / 3)))
      (nhdsWithin u₁ (Set.Ioi u₁)) (nhds 0) := by
  simpa only [singularLeadingCoeff_def, energyCrit_def] using
    errata_lemma_3_corrected_endpoint_limit (singularLeadingCoeff c ℰ)
      (tendsto_lemma3LeadingSingularProfile c ℰ u₁)

/-! ### Appendix A `full-single-eq` Missing Speed Factor Counterexample -/

/-- Literal printed version of (`full-single-eq`, line 1271 of `ToyModelBabenkoFin.tex`),
where $+c h'(t)(\partial_h T_h^{-1})\eta$ appears without the speed factor $c$ as
$+h'(t)(\partial_h T_h^{-1})\eta$. -/
def SatisfiesLiteralFullSingleEqAt (h : ℝ → ℝ) (c : ℝ)
    (η ζ : ℝ → TauCeti.CircleSobolev 2 ℂ) (t : ℝ) : Prop :=
  h t ≠ 0 ∧ IsRealValued (η t) ∧ IsRealValued (ζ t) ∧
    ∃ (h' : ℝ) (ηt ζt : TauCeti.CircleSobolev 1 ℂ),
      HasDerivAt h h' t ∧
      HasDerivAt
        (fun s ↦ TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
      HasDerivAt
        (fun s ↦ TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s)) ζt t ∧
      let xu := conformalXu (h t) (η t)
      let xt := conformalXt (h t) h' (η t) ηt
      let ηu := TauCeti.CircleSobolev.derivative (2 * Real.pi)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
      let ζu := TauCeti.CircleSobolev.derivative (2 * Real.pi)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
      let η₁ := TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
      conformalMul ζt xu - conformalMul ζu xt +
        opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) +
        h' • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt -
        c ^ 2 • opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) +
        conformalMul η₁ xu + (1 / 2 : ℝ) •
          opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
            (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) = 0

/-- Definitional characterization of `SatisfiesLiteralFullSingleEqAt`. -/
theorem satisfiesLiteralFullSingleEqAt_iff (h : ℝ → ℝ) (c : ℝ)
    (η ζ : ℝ → TauCeti.CircleSobolev 2 ℂ) (t : ℝ) :
    SatisfiesLiteralFullSingleEqAt h c η ζ t ↔
      h t ≠ 0 ∧ IsRealValued (η t) ∧ IsRealValued (ζ t) ∧
        ∃ (h' : ℝ) (ηt ζt : TauCeti.CircleSobolev 1 ℂ),
          HasDerivAt h h' t ∧
          HasDerivAt
            (fun s ↦ TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η s)) ηt t ∧
          HasDerivAt
            (fun s ↦ TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (ζ s)) ζt t ∧
          let xu := conformalXu (h t) (η t)
          let xt := conformalXt (h t) h' (η t) ηt
          let ηu := TauCeti.CircleSobolev.derivative (2 * Real.pi)
            (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t)
          let ζu := TauCeti.CircleSobolev.derivative (2 * Real.pi)
            (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ t)
          let η₁ := TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)
          conformalMul ζt xu - conformalMul ζu xt +
            opThInv (h t) (conformalMul ζt ηu - conformalMul ζu ηt) +
            h' • opDhThInv (h t) η₁ + (2 * c) • opThInv (h t) ηt -
            c ^ 2 • opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η t) +
            conformalMul η₁ xu + (1 / 2 : ℝ) •
              opKh (h t) (by norm_num : (1 : ℝ) + 1 ≤ 2)
                (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) (η t) (η t)) = 0 :=
  Iff.rfl

/-- General disproof of the literal `(\ref{full-single-eq})` equation (line 1271 of
`ToyModelBabenkoFin.tex`): any pointwise solution of `SatisfiesEtaZetaSystemAt` for which
$((c - 1) h'(t))(\partial_h T_{h(t)}^{-1})\eta(t) \ne 0$ refutes `SatisfiesLiteralFullSingleEqAt`.
-/
theorem errata_full_single_eq_literal_counterexample
    {h : ℝ → ℝ} {c : ℝ} {η ζ : ℝ → TauCeti.CircleSobolev 2 ℂ} {t : ℝ}
    (hsys : SatisfiesEtaZetaSystemAt h c η ζ t)
    (hres : ∀ h' : ℝ, HasDerivAt h h' t →
      ((c - 1) * h') •
        opDhThInv (h t) (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)) ≠ 0) :
    ¬SatisfiesLiteralFullSingleEqAt h c η ζ t := by
  intro hlit
  obtain ⟨_, _, _, h'₁, ηt₁, ζt₁, hdh₁, hdη₁, hdζ₁, heq₁⟩ :=
    (satisfiesFullSingleEqAt_iff h c η ζ t).mp (fullSingleEqAt_of_etaZetaSystemAt hsys)
  obtain ⟨_, _, _, h'₂, ηt₂, ζt₂, hdh₂, hdη₂, hdζ₂, heq₂⟩ := hlit
  have hh' : h'₂ = h'₁ := hdh₂.unique hdh₁
  have hηt : ηt₂ = ηt₁ := hdη₂.unique hdη₁
  have hζt : ζt₂ = ζt₁ := hdζ₂.unique hdζ₁
  subst hh'; subst hηt; subst hζt
  have hsub :
      ((c - 1) * h'₂) •
        opDhThInv (h t)
          (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (η t)) = 0 := by
    have hd := congrArg₂ (· - ·) heq₁ heq₂
    rw [sub_zero] at hd
    refine Eq.trans ?_ hd
    rw [show (c - 1) * h'₂ = c * h'₂ - h'₂ by ring, sub_smul]
    abel
  exact hres h'₂ hdh₁ hsub

private lemma incl_opKh_err (h₀ : ℝ) (a : TauCeti.CircleSobolev 3 ℂ) :
    TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (opKh h₀ (by norm_num : (2 : ℝ) + 1 ≤ 3) a) =
      opKh h₀ (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (TauCeti.CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) a) := by
  refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
  simp [TauCeti.CircleSobolev.coeff_inclusion]

private lemma incl_deriv_err (a : TauCeti.CircleSobolev 3 ℂ) :
    TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) a) =
      TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (TauCeti.CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) a) := by
  refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
  simp

private lemma incl_opThInv_err (h₀ : ℝ) (a : TauCeti.CircleSobolev 2 ℂ) :
    TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (opThInv h₀ a) =
      opThInv h₀ (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a) := by
  refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
  simp

private lemma incl_conformalMul_err (a b : TauCeti.CircleSobolev 2 ℂ) :
    TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) a b) =
      conformalMul (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) a)
        (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) b) := by
  refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
  rw [conformalMul_def, TauCeti.CircleSobolev.coeff_inclusion, coeff_sobolevMul_apply,
    coeff_sobolevMul_apply]
  simp only [TauCeti.CircleSobolev.coeff_inclusion]

private lemma isRealValued_add_err {s : ℝ} {a b : TauCeti.CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (a + b) := fun n ↦ by
  simp only [TauCeti.CircleSobolev.coeff_add, Pi.add_apply, ha n, hb n, map_add]

private lemma isRealValued_sub_err {s : ℝ} {a b : TauCeti.CircleSobolev s ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) : IsRealValued (a - b) := fun n ↦ by
  simp only [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply, ha n, hb n, map_sub]

private lemma isRealValued_neg_err {s : ℝ} {a : TauCeti.CircleSobolev s ℂ}
    (ha : IsRealValued a) : IsRealValued (-a) := fun n ↦ by
  simp only [TauCeti.CircleSobolev.coeff_neg, Pi.neg_apply, ha n, map_neg]

private lemma isRealValued_rsmul_err (r : ℝ) {s : ℝ} {a : TauCeti.CircleSobolev s ℂ}
    (ha : IsRealValued a) : IsRealValued (r • a) := fun n ↦ by
  simp only [TauCeti.CircleSobolev.coeff_real_smul, Pi.smul_apply, Complex.real_smul, map_mul,
    Complex.conj_ofReal, ha n]

private lemma isRealValued_single_zero_err (s : ℝ) :
    IsRealValued (TauCeti.CircleSobolev.single (s := s) 0 (1 : ℂ)) := fun n ↦ by
  simp only [TauCeti.CircleSobolev.coeff_single, Pi.single_apply, neg_eq_zero]
  split_ifs <;> simp

private noncomputable def ceBase3 : TauCeti.CircleSobolev 3 ℂ :=
  TauCeti.CircleSobolev.single 1 1 + TauCeti.CircleSobolev.single (-1) 1

private lemma isRealValued_ceBase3 : IsRealValued ceBase3 := fun n ↦ by
  simp only [ceBase3, TauCeti.CircleSobolev.coeff_add, Pi.add_apply,
    TauCeti.CircleSobolev.coeff_single, Pi.single_apply]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rcases eq_or_ne n (-1) with rfl | hn_neg1
    · simp
    · have h1 : -n ≠ 1 := fun h ↦ hn_neg1 (by omega)
      have h2 : -n ≠ -1 := fun h ↦ hn1 (by omega)
      simp [hn1, hn_neg1, h1, h2]

private noncomputable def ceKhBase2 : TauCeti.CircleSobolev 2 ℂ :=
  opKh 1 (by norm_num : (2 : ℝ) + 1 ≤ 3) ceBase3

private noncomputable def ceDerivBase2 : TauCeti.CircleSobolev 2 ℂ :=
  TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ceBase3

private noncomputable def ceErrUnitOp :
    TauCeti.CircleSobolev 2 ℂ →L[ℂ] TauCeti.CircleSobolev 2 ℂ :=
  ((sobolevMul (by norm_num : (1 / 2 : ℝ) < 2)).flip ceKhBase2) +
    ((opThInv 1).comp ((sobolevMul (by norm_num : (1 / 2 : ℝ) < 2)).flip ceDerivBase2))

private noncomputable def ceEps : ℝ := (2 * (‖ceErrUnitOp‖ + 1))⁻¹

private lemma ceEps_pos : 0 < ceEps := by
  dsimp [ceEps]
  have h := norm_nonneg ceErrUnitOp
  positivity

private noncomputable def ceErrOp :
    TauCeti.CircleSobolev 2 ℂ →L[ℂ] TauCeti.CircleSobolev 2 ℂ :=
  (ceEps : ℂ) • ceErrUnitOp

private lemma norm_ceErrOp_lt_half : ‖ceErrOp‖ < 1 / 2 := by
  have h0 : 0 ≤ ‖ceErrUnitOp‖ := norm_nonneg _
  have h1 : ‖ceErrOp‖ ≤ ‖(ceEps : ℂ)‖ * ‖ceErrUnitOp‖ :=
    ContinuousLinearMap.opNorm_smul_le (ceEps : ℂ) ceErrUnitOp
  have h2 : ‖(ceEps : ℂ)‖ = ceEps := by
    rw [Complex.norm_real, Real.norm_of_nonneg ceEps_pos.le]
  rw [h2] at h1
  have h3 : ceEps * ‖ceErrUnitOp‖ < 1 / 2 := by
    dsimp [ceEps]
    rw [← div_eq_inv_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

private lemma isRealValued_ceErrOp {z : TauCeti.CircleSobolev 2 ℂ} (hz : IsRealValued z) :
    IsRealValued (ceErrOp z) := by
  have hkh : IsRealValued ceKhBase2 :=
    isRealValued_opKh 1 (by norm_num : (2 : ℝ) + 1 ≤ 3) isRealValued_ceBase3
  have hbu : IsRealValued ceDerivBase2 :=
    isRealValued_deriv_conf (by norm_num : (2 : ℝ) + 1 ≤ 3) isRealValued_ceBase3
  have hu : IsRealValued (ceErrUnitOp z) := by
    change IsRealValued (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) z ceKhBase2 +
      opThInv 1 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) z ceDerivBase2))
    exact isRealValued_add_err (isRealValued_sobolevMul _ hz hkh)
      (isRealValued_opThInv 1 (isRealValued_sobolevMul _ hz hbu))
  change IsRealValued ((ceEps : ℂ) • ceErrUnitOp z)
  simpa [Complex.coe_smul] using isRealValued_rsmul_err ceEps hu

private noncomputable def ceNeumannInv (y : TauCeti.CircleSobolev 2 ℂ) :
    TauCeti.CircleSobolev 2 ℂ :=
  ∑' k : ℕ, ((-ceErrOp) ^ k) y

private lemma ceNeumann_pow_norm_le (y : TauCeti.CircleSobolev 2 ℂ) :
    ∀ k : ℕ, ‖((-ceErrOp) ^ k) y‖ ≤ (1 / 2 : ℝ) ^ k * ‖y‖
  | 0 => by simp
  | k + 1 => by
      have ih := ceNeumann_pow_norm_le y k
      have hsucc : ((-ceErrOp) ^ (k + 1)) y = (-ceErrOp) (((-ceErrOp) ^ k) y) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc]
      calc ‖(-ceErrOp) (((-ceErrOp) ^ k) y)‖
          ≤ ‖-ceErrOp‖ * ‖((-ceErrOp) ^ k) y‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖ceErrOp‖ * ‖((-ceErrOp) ^ k) y‖ := by rw [norm_neg]
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖y‖) :=
            mul_le_mul norm_ceErrOp_lt_half.le ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖y‖ := by rw [pow_succ']; ring

private lemma ceNeumann_summable (y : TauCeti.CircleSobolev 2 ℂ) :
    Summable fun k : ℕ ↦ ((-ceErrOp) ^ k) y := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right ‖y‖)
    (ceNeumann_pow_norm_le y)

private lemma ceNeumannInv_add (y : TauCeti.CircleSobolev 2 ℂ) :
    ceNeumannInv y + ceErrOp (ceNeumannInv y) = y := by
  have hs := ceNeumann_summable y
  have hts : ceErrOp (ceNeumannInv y) = ∑' k : ℕ, ceErrOp (((-ceErrOp) ^ k) y) :=
    ceErrOp.map_tsum hs
  have hneg : ∀ k : ℕ, ceErrOp (((-ceErrOp) ^ k) y) = -(((-ceErrOp) ^ (k + 1)) y) := fun k ↦ by
    have hsucc : ((-ceErrOp) ^ (k + 1)) y = -(ceErrOp (((-ceErrOp) ^ k) y)) := by
      rw [pow_succ', mul_apply_eq_comp, neg_apply]
    rw [hsucc, neg_neg]
  rw [hts]
  simp_rw [hneg, tsum_neg]
  dsimp [ceNeumannInv]
  calc (∑' k : ℕ, ((-ceErrOp) ^ k) y) + -∑' k : ℕ, ((-ceErrOp) ^ (k + 1)) y
      = (y + ∑' k : ℕ, ((-ceErrOp) ^ (k + 1)) y) + -∑' k : ℕ, ((-ceErrOp) ^ (k + 1)) y := by
        rw [hs.tsum_eq_zero_add]; simp
    _ = y := add_neg_cancel_right _ _

private lemma isRealValued_ceNeumann_pow {y : TauCeti.CircleSobolev 2 ℂ} (hy : IsRealValued y) :
    ∀ k : ℕ, IsRealValued (((-ceErrOp) ^ k) y)
  | 0 => by simpa using hy
  | k + 1 => by
      have ih := isRealValued_ceNeumann_pow hy k
      rw [pow_succ', mul_apply_eq_comp, neg_apply]
      exact isRealValued_neg_err (isRealValued_ceErrOp ih)

private lemma isRealValued_ceNeumannInv {y : TauCeti.CircleSobolev 2 ℂ} (hy : IsRealValued y) :
    IsRealValued (ceNeumannInv y) := by
  have hs := ceNeumann_summable y
  intro n
  have h1 := ((TauCeti.CircleSobolev.coeffCLM (s := 2) (E := ℂ) (-n)).restrictScalars ℝ).map_tsum
    hs
  have h2 := (Complex.conjCLE.toContinuousLinearMap.comp
    ((TauCeti.CircleSobolev.coeffCLM (s := 2) (E := ℂ) n).restrictScalars ℝ)).map_tsum hs
  rw [← TauCeti.CircleSobolev.coeffCLM_apply (-n), ← TauCeti.CircleSobolev.coeffCLM_apply n]
  change ((TauCeti.CircleSobolev.coeffCLM (s := 2) (E := ℂ) (-n)).restrictScalars ℝ)
      (ceNeumannInv y) =
    (Complex.conjCLE.toContinuousLinearMap.comp
      ((TauCeti.CircleSobolev.coeffCLM (s := 2) (E := ℂ) n).restrictScalars ℝ))
      (ceNeumannInv y)
  rw [ceNeumannInv, h1, h2]
  refine tsum_congr fun k ↦ ?_
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  rw [TauCeti.CircleSobolev.coeffCLM_apply, TauCeti.CircleSobolev.coeffCLM_apply]
  exact isRealValued_ceNeumann_pow hy k n

private noncomputable def ceEta0₃ : TauCeti.CircleSobolev 3 ℂ := ceEps • ceBase3

private noncomputable def ceEta0₂ : TauCeti.CircleSobolev 2 ℂ :=
  TauCeti.CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) ceEta0₃

private noncomputable def ceKh₂ : TauCeti.CircleSobolev 2 ℂ :=
  opKh 1 (by norm_num : (2 : ℝ) + 1 ≤ 3) ceEta0₃

private noncomputable def ceEtau₂ : TauCeti.CircleSobolev 2 ℂ :=
  TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ceEta0₃

private noncomputable def ceXu₂ : TauCeti.CircleSobolev 2 ℂ :=
  TauCeti.CircleSobolev.single 0 1 + ceKh₂

private noncomputable def ceXt₂ : TauCeti.CircleSobolev 2 ℂ := opDhThInv 1 ceEta0₂

private noncomputable def ceR0 : ℝ :=
  ((sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂).coeff 0).re

private noncomputable def ceEtaT₂ : TauCeti.CircleSobolev 2 ℂ :=
  ceR0 • TauCeti.CircleSobolev.single 0 1

private noncomputable def ceW1₂ : TauCeti.CircleSobolev 2 ℂ :=
  -(sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtaT₂ ceXu₂ -
    sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂)

private lemma ceBase3_coeff_out {m : ℤ} (hm : m ≠ 1 ∧ m ≠ -1) : ceBase3.coeff m = 0 := by
  simp [ceBase3, hm.1, hm.2]

private lemma ceW1₂_coeff_zero : ceW1₂.coeff 0 = 0 := by
  have h1 : (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtaT₂ ceXu₂).coeff 0 =
      (ceR0 : ℂ) := by
    rw [coeff_sobolevMul_apply, tsum_eq_single (0 : ℤ)]
    · simp [ceEtaT₂, ceXu₂, ceKh₂]
    · intro m hm
      simp [ceEtaT₂, neg_ne_zero.mpr hm]
  have hr_etau : IsRealValued ceEtau₂ :=
    isRealValued_deriv_conf (by norm_num : (2 : ℝ) + 1 ≤ 3)
      (isRealValued_rsmul_err ceEps isRealValued_ceBase3)
  have hr_xt : IsRealValued ceXt₂ :=
    isRealValued_opDhThInv 1
      (isRealValued_incl_conf (by norm_num : (2 : ℝ) ≤ 3)
        (isRealValued_rsmul_err ceEps isRealValued_ceBase3))
  have hr_prod : IsRealValued (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂) :=
    isRealValued_sobolevMul _ hr_etau hr_xt
  have h0_conj := hr_prod 0
  rw [neg_zero] at h0_conj
  have him : ((sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂).coeff 0).im = 0 := by
    have h := congrArg Complex.im h0_conj
    simp only [Complex.conj_im] at h
    linarith
  have h2 : (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂).coeff 0 =
      (ceR0 : ℂ) := Complex.ext rfl (by simp [him])
  simp [ceW1₂, h1, h2]

private lemma ceW1₂_coeff_out {n : ℤ} (hn : n ∉ ({-2, -1, 1, 2} : Finset ℤ)) :
    ceW1₂.coeff n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ceW1₂_coeff_zero
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have h1 : (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtaT₂ ceXu₂).coeff n = 0 := by
    rw [coeff_sobolevMul_apply, tsum_eq_single n]
    · have hk : ceKh₂.coeff n = 0 := by
        simp [ceKh₂, ceEta0₃, ceBase3_coeff_out (by omega : n ≠ 1 ∧ n ≠ -1)]
      simp [ceXu₂, hn0, hk]
    · intro m hm
      have hnm : n - m ≠ 0 := sub_ne_zero.mpr hm.symm
      simp [ceEtaT₂, hnm]
  have h2 : (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂).coeff n = 0 := by
    rw [coeff_sobolevMul_apply, tsum_congr fun m ↦ ?_, tsum_zero]
    by_cases hm1 : m = 1 ∨ m = -1
    · have hnm : n - m ≠ 1 ∧ n - m ≠ -1 := by omega
      have hzero : ceEtau₂.coeff (n - m) = 0 := by
        simp [ceEtau₂, ceEta0₃, ceBase3_coeff_out hnm]
      rw [hzero, zero_mul]
    · have hm' : m ≠ 1 ∧ m ≠ -1 := not_or.mp hm1
      have hzero : ceXt₂.coeff m = 0 := by
        simp [ceXt₂, ceEta0₂, ceEta0₃, TauCeti.CircleSobolev.coeff_inclusion,
          ceBase3_coeff_out hm']
      rw [hzero, mul_zero]
  simp [ceW1₂, h1, h2]

private noncomputable def ceZeta0₃ : TauCeti.CircleSobolev 3 ℂ :=
  ∑ n ∈ ({-2, -1, 1, 2} : Finset ℤ),
    TauCeti.CircleSobolev.single n (-(((n : ℝ) * Real.tanh (n : ℝ) : ℂ))⁻¹ * ceW1₂.coeff n)

private lemma ceZeta0₃_coeff (k : ℤ) :
    ceZeta0₃.coeff k =
      ∑ n ∈ ({-2, -1, 1, 2} : Finset ℤ),
        (TauCeti.CircleSobolev.single (s := 3) n
          (-(((n : ℝ) * Real.tanh (n : ℝ) : ℂ))⁻¹ * ceW1₂.coeff n)).coeff k := by
  rw [← TauCeti.CircleSobolev.coeffCLM_apply k ceZeta0₃, ceZeta0₃, map_sum]
  simp_rw [TauCeti.CircleSobolev.coeffCLM_apply]

private lemma ceZeta0₃_eq_solve :
    opTh 1 (TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ceZeta0₃)) =
      TauCeti.CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) ceW1₂ := by
  refine TauCeti.CircleSobolev.ext (funext fun k ↦ ?_)
  simp only [coeff_opTh, TauCeti.CircleSobolev.coeff_inclusion,
    TauCeti.CircleSobolev.coeff_derivative, smul_eq_mul, ceZeta0₃_coeff k]
  by_cases hk : k ∈ ({-2, -1, 1, 2} : Finset ℤ)
  · have hsum : (∑ n ∈ ({-2, -1, 1, 2} : Finset ℤ),
        (TauCeti.CircleSobolev.single (s := 3) n
          (-(((n : ℝ) * Real.tanh (n : ℝ) : ℂ))⁻¹ * ceW1₂.coeff n)).coeff k) =
        -(((k : ℝ) * Real.tanh (k : ℝ) : ℂ))⁻¹ * ceW1₂.coeff k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro n _ hnk; simp [hnk.symm]
      · intro hnk; exact absurd hk hnk
    rw [hsum]
    have hk0 : k ≠ 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have hth : Real.tanh (k : ℝ) ≠ 0 :=
      fun h0 ↦ (Int.cast_ne_zero.mpr hk0) (Real.tanh_strictMono.injective (by simpa using h0))
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hthC : (Real.tanh (k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hth
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have h_op : (Real.tanh ((1 : ℝ) * (k : ℤ)) : ℂ) = (Real.tanh (k : ℝ) : ℂ) := by simp
    have h_sym : ((k : ℝ) * Real.tanh (k : ℝ) : ℂ) = (k : ℂ) * (Real.tanh (k : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h_op, h_sym,
      show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) from by push_cast; rfl]
    calc Complex.I * (Real.tanh (k : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (2 * (Real.pi : ℂ)) *
            (-((k : ℂ) * (Real.tanh (k : ℝ) : ℂ))⁻¹ * ceW1₂.coeff k))
        = -(Complex.I * Complex.I) *
            ((2 * (Real.pi : ℂ) / (2 * (Real.pi : ℂ))) *
              ((k : ℂ) * (Real.tanh (k : ℝ) : ℂ) * ((k : ℂ) * (Real.tanh (k : ℝ) : ℂ))⁻¹)) *
            ceW1₂.coeff k := by ring
      _ = ceW1₂.coeff k := by
          rw [Complex.I_mul_I, neg_neg, div_self hpi, mul_inv_cancel₀ (mul_ne_zero hkC hthC),
            mul_one, one_mul, one_mul]
  · have hsum : (∑ n ∈ ({-2, -1, 1, 2} : Finset ℤ),
        (TauCeti.CircleSobolev.single (s := 3) n
          (-(((n : ℝ) * Real.tanh (n : ℝ) : ℂ))⁻¹ * ceW1₂.coeff n)).coeff k) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hnk : n ≠ k := fun h ↦ hk (h ▸ hn)
      simp [hnk]
    rw [hsum, mul_zero, mul_zero, ceW1₂_coeff_out hk]

private lemma isRealValued_ceZeta0₃ : IsRealValued ceZeta0₃ := by
  have hr_w : IsRealValued ceW1₂ := by
    have hr_etau : IsRealValued ceEtau₂ :=
      isRealValued_deriv_conf (by norm_num : (2 : ℝ) + 1 ≤ 3)
        (isRealValued_rsmul_err ceEps isRealValued_ceBase3)
    have hr_xt : IsRealValued ceXt₂ :=
      isRealValued_opDhThInv 1
        (isRealValued_incl_conf (by norm_num : (2 : ℝ) ≤ 3)
          (isRealValued_rsmul_err ceEps isRealValued_ceBase3))
    have hr_xu : IsRealValued ceXu₂ :=
      isRealValued_add_err (isRealValued_single_zero_err 2)
        (isRealValued_opKh 1 (by norm_num : (2 : ℝ) + 1 ≤ 3)
          (isRealValued_rsmul_err ceEps isRealValued_ceBase3))
    have hr_etat : IsRealValued ceEtaT₂ :=
      isRealValued_rsmul_err ceR0 (isRealValued_single_zero_err 2)
    exact isRealValued_neg_err (isRealValued_sub_err
      (isRealValued_sobolevMul _ hr_etat hr_xu) (isRealValued_sobolevMul _ hr_etau hr_xt))
  intro k
  rw [ceZeta0₃_coeff (-k), ceZeta0₃_coeff k]
  by_cases hk : k ∈ ({-2, -1, 1, 2} : Finset ℤ)
  · have hnk : -k ∈ ({-2, -1, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; omega
    rw [Finset.sum_eq_single (-k) (fun n _ hn ↦ by simp [hn.symm]) (fun h ↦ absurd hnk h),
      Finset.sum_eq_single k (fun n _ hn ↦ by simp [hn.symm]) (fun h ↦ absurd hk h)]
    rw [TauCeti.CircleSobolev.coeff_single, TauCeti.CircleSobolev.coeff_single,
      Pi.single_eq_same, Pi.single_eq_same]
    simp only [Int.cast_neg, Real.tanh_neg, Complex.ofReal_neg, neg_mul_neg, map_mul, map_neg,
      map_inv₀, Complex.conj_ofReal, hr_w k]
  · have hnk : -k ∉ ({-2, -1, 1, 2} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk ⊢; omega
    rw [Finset.sum_eq_zero (fun n hn ↦ by simp [show n ≠ -k from fun h ↦ hnk (h ▸ hn)]),
      Finset.sum_eq_zero (fun n hn ↦ by simp [show n ≠ k from fun h ↦ hk (h ▸ hn)]), map_zero]

private noncomputable def ceZeta0₂ : TauCeti.CircleSobolev 2 ℂ :=
  TauCeti.CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) ceZeta0₃

private noncomputable def ceZetau₂ : TauCeti.CircleSobolev 2 ℂ :=
  TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (2 : ℝ) + 1 ≤ 3) ceZeta0₃

private noncomputable def ceForce₂ : TauCeti.CircleSobolev 2 ℂ :=
  -sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetau₂ ceXt₂ +
    sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEta0₂ ceXu₂ -
    (2 : ℝ) • ceZetau₂ + (2 : ℝ) • ceXt₂ - (4 : ℝ) • ceKh₂ +
    opThInv 1 (-sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetau₂ ceEtaT₂ +
      sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEta0₂ ceEtau₂ +
      (2 : ℝ) • sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂ -
      (2 : ℝ) • sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtaT₂ ceKh₂)

private lemma isRealValued_ceForce₂ : IsRealValued ceForce₂ := by
  have hr_eta0 : IsRealValued ceEta0₂ :=
    isRealValued_incl_conf _ (isRealValued_rsmul_err ceEps isRealValued_ceBase3)
  have hr_kh : IsRealValued ceKh₂ :=
    isRealValued_opKh 1 (by norm_num : (2 : ℝ) + 1 ≤ 3)
      (isRealValued_rsmul_err ceEps isRealValued_ceBase3)
  have hr_etau : IsRealValued ceEtau₂ :=
    isRealValued_deriv_conf (by norm_num : (2 : ℝ) + 1 ≤ 3)
      (isRealValued_rsmul_err ceEps isRealValued_ceBase3)
  have hr_xu : IsRealValued ceXu₂ := isRealValued_add_err (isRealValued_single_zero_err 2) hr_kh
  have hr_xt : IsRealValued ceXt₂ := isRealValued_opDhThInv 1 hr_eta0
  have hr_etat : IsRealValued ceEtaT₂ :=
    isRealValued_rsmul_err ceR0 (isRealValued_single_zero_err 2)
  have hr_zetau : IsRealValued ceZetau₂ :=
    isRealValued_deriv_conf (by norm_num : (2 : ℝ) + 1 ≤ 3) isRealValued_ceZeta0₃
  refine isRealValued_add_err (isRealValued_sub_err (isRealValued_add_err
    (isRealValued_sub_err (isRealValued_add_err
      (isRealValued_neg_err (isRealValued_sobolevMul _ hr_zetau hr_xt))
      (isRealValued_sobolevMul _ hr_eta0 hr_xu))
      (isRealValued_rsmul_err 2 hr_zetau))
    (isRealValued_rsmul_err 2 hr_xt)) (isRealValued_rsmul_err 4 hr_kh))
    (isRealValued_opThInv 1 (isRealValued_sub_err (isRealValued_add_err (isRealValued_add_err
      (isRealValued_neg_err (isRealValued_sobolevMul _ hr_zetau hr_etat))
      (isRealValued_sobolevMul _ hr_eta0 hr_etau))
      (isRealValued_rsmul_err 2 (isRealValued_sobolevMul _ hr_etau hr_xt)))
      (isRealValued_rsmul_err 2 (isRealValued_sobolevMul _ hr_etat hr_kh))))

private noncomputable def ceZetaT₂ : TauCeti.CircleSobolev 2 ℂ := ceNeumannInv (-ceForce₂)

/-- Explicit real-valued solution tuple `(h, c, η, ζ)` satisfying `SatisfiesEtaZetaSystemAt`
and the repaired `SatisfiesFullSingleEqAt` at `t = 0` with $c = 2 \ne 1$, $h(0) = 1$,
$h'(0) = 1$, and $(\partial_h T_1^{-1})\eta(0) \ne 0$, refuting the literal printed
`(\ref{full-single-eq})` equation (`ToyModelBabenkoFin.tex:1271`, missing speed factor $c$). -/
theorem exists_full_single_eq_literal_counterexample :
    ∃ (h : ℝ → ℝ) (c : ℝ) (η ζ : ℝ → TauCeti.CircleSobolev 2 ℂ),
      0 < c ∧ c ≠ 1 ∧
      SatisfiesEtaZetaSystemAt h c η ζ 0 ∧
      SatisfiesFullSingleEqAt h c η ζ 0 ∧
      (∃ h' : ℝ, HasDerivAt h h' 0 ∧ h' ≠ 0) ∧
      ¬SatisfiesLiteralFullSingleEqAt h c η ζ 0 := by
  let h : ℝ → ℝ := fun t ↦ 1 + t
  let c : ℝ := 2
  let η : ℝ → TauCeti.CircleSobolev 2 ℂ := fun t ↦ ceEta0₂ + t • ceEtaT₂
  let ζ : ℝ → TauCeti.CircleSobolev 2 ℂ := fun t ↦ ceZeta0₂ + t • ceZetaT₂
  let incl := TauCeti.CircleSobolev.inclusion (E := ℂ) (by norm_num : (1 : ℝ) ≤ 2)
  let ηt := incl ceEtaT₂
  let ζt := incl ceZetaT₂
  have hd_h : HasDerivAt h 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
  have hd_η : HasDerivAt (fun s ↦ incl (η s)) ηt 0 := by
    have hfn : (fun s ↦ incl (η s)) = fun s ↦ incl ceEta0₂ + s • ηt := by
      ext s; simp [η, incl, ηt, map_add, ContinuousLinearMap.map_smul_of_tower]
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ηt).const_add (incl ceEta0₂)
  have hd_ζ : HasDerivAt (fun s ↦ incl (ζ s)) ζt 0 := by
    have hfn : (fun s ↦ incl (ζ s)) = fun s ↦ incl ceZeta0₂ + s • ζt := by
      ext s; simp [ζ, incl, ζt, map_add, ContinuousLinearMap.map_smul_of_tower]
    rw [hfn]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζt).const_add (incl ceZeta0₂)
  have hη0 : η 0 = ceEta0₂ := by simp [η]
  have hζ0 : ζ 0 = ceZeta0₂ := by simp [ζ]
  have hh0 : h 0 = 1 := by simp [h]
  have hr_eta0 : IsRealValued (η 0) := by
    rw [hη0]; exact isRealValued_incl_conf _ (isRealValued_rsmul_err ceEps isRealValued_ceBase3)
  have hr_zeta0 : IsRealValued (ζ 0) := by
    rw [hζ0]; exact isRealValued_incl_conf _ isRealValued_ceZeta0₃
  have hxu_eq : conformalXu (h 0) (η 0) = incl ceXu₂ := by
    rw [hh0, hη0, conformalXu_def]
    have h1 : TauCeti.CircleSobolev.single (s := 1) 0 (1 : ℂ) =
        incl (TauCeti.CircleSobolev.single 0 1) := by simp [incl]
    rw [h1, ceEta0₂, ← incl_opKh_err 1 ceEta0₃, ← map_add]
    rfl
  have hηu_eq : TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (η 0) = incl ceEtau₂ := by
    rw [hη0, ceEta0₂]; exact (incl_deriv_err ceEta0₃).symm
  have hζu_eq : TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2)
      (ζ 0) = incl ceZetau₂ := by
    rw [hζ0, ceZeta0₂]; exact (incl_deriv_err ceZeta0₃).symm
  have hkh_eq : opKh (h 0) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η 0) = incl ceKh₂ := by
    rw [hh0, hη0, ceEta0₂]; exact (incl_opKh_err 1 ceEta0₃).symm
  have hxt_eq : conformalXt (h 0) 1 (η 0) ηt = incl ceXt₂ := by
    rw [hh0, hη0, conformalXt_def, one_smul]
    have hinv0 : opThInv 1 ηt = 0 := by
      refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp [ηt, incl, ceEtaT₂, hn]
    rw [hinv0, add_zero]
    refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
    simp [incl, ceXt₂, TauCeti.CircleSobolev.coeff_inclusion]
  have heq1 : conformalMul ηt (conformalXu (h 0) (η 0)) -
      conformalMul (TauCeti.CircleSobolev.derivative (2 * Real.pi)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) (η 0)) (conformalXt (h 0) 1 (η 0) ηt) +
      opTh (h 0) (TauCeti.CircleSobolev.derivative (2 * Real.pi)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ 0)) = 0 := by
    rw [hxu_eq, hηu_eq, hxt_eq, hh0, hζ0, ceZeta0₂, ← incl_deriv_err ceZeta0₃,
      ← incl_conformalMul_err ceEtaT₂ ceXu₂, ← incl_conformalMul_err ceEtau₂ ceXt₂,
      ceZeta0₃_eq_solve, ← map_sub, ← map_add,
      show sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtaT₂ ceXu₂ -
          sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceEtau₂ ceXt₂ + ceW1₂ = 0 from
        add_neg_cancel _,
      map_zero]
  have herr_id : ceErrOp ceZetaT₂ =
      sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceKh₂ +
      opThInv 1 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceEtau₂) := by
    have hkh_sc : ceKh₂ = ceEps • ceKhBase2 := by
      refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
      simp [ceKh₂, ceEta0₃, ceKhBase2, TauCeti.CircleSobolev.coeff_real_smul]
    have hbu_sc : ceEtau₂ = ceEps • ceDerivBase2 := by
      refine TauCeti.CircleSobolev.ext (funext fun n ↦ ?_)
      simp [ceEtau₂, ceEta0₃, ceDerivBase2, TauCeti.CircleSobolev.coeff_real_smul]
    have hunit : ceErrUnitOp ceZetaT₂ =
        sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceKhBase2 +
        opThInv 1 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceDerivBase2) := rfl
    rw [ceErrOp, smul_apply, hunit, hkh_sc, hbu_sc, Complex.coe_smul, smul_add,
      ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower,
      ContinuousLinearMap.map_smul_of_tower]
  have hinv_solve : ceZetaT₂ +
      sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceKh₂ +
      opThInv 1 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceEtau₂) +
      ceForce₂ = 0 := by
    have hs := ceNeumannInv_add (-ceForce₂)
    change ceZetaT₂ + ceErrOp ceZetaT₂ = -ceForce₂ at hs
    rw [herr_id] at hs
    calc ceZetaT₂ + sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceKh₂ +
          opThInv 1 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceEtau₂) +
          ceForce₂
        = (ceZetaT₂ + (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceKh₂ +
            opThInv 1 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceEtau₂))) +
            ceForce₂ := by abel
      _ = -ceForce₂ + ceForce₂ := by rw [hs]
      _ = 0 := neg_add_cancel _
  have heq2 : conformalMul ζt (conformalXu (h 0) (η 0)) -
      conformalMul (TauCeti.CircleSobolev.derivative (2 * Real.pi)
        (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ 0)) (conformalXt (h 0) 1 (η 0) ηt) +
      conformalMul (incl (η 0)) (conformalXu (h 0) (η 0)) -
      c • TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ 0) +
      c • conformalXt (h 0) 1 (η 0) ηt -
      c ^ 2 • opKh (h 0) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η 0) +
      opThInv (h 0) (conformalMul ζt
        (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η 0)) -
        conformalMul (TauCeti.CircleSobolev.derivative (2 * Real.pi)
          (by norm_num : (1 : ℝ) + 1 ≤ 2) (ζ 0)) ηt +
        conformalMul (incl (η 0))
          (TauCeti.CircleSobolev.derivative (2 * Real.pi) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η 0)) +
        c • conformalMul (TauCeti.CircleSobolev.derivative (2 * Real.pi)
          (by norm_num : (1 : ℝ) + 1 ≤ 2) (η 0)) (conformalXt (h 0) 1 (η 0) ηt) -
        c • conformalMul ηt (opKh (h 0) (by norm_num : (1 : ℝ) + 1 ≤ 2) (η 0))) = 0 := by
    rw [hxu_eq, hηu_eq, hζu_eq, hkh_eq, hxt_eq, hh0, hη0]
    have hmul_xu : conformalMul ζt (incl ceXu₂) =
        ζt + incl (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceKh₂) := by
      have h1 : TauCeti.CircleSobolev.single (s := 1) 0 (1 : ℂ) =
          incl (TauCeti.CircleSobolev.single 0 1) := by simp [incl]
      change conformalMul ζt (incl (TauCeti.CircleSobolev.single 0 1 + ceKh₂)) = _
      rw [map_add incl, ← h1,
        show conformalMul ζt (TauCeti.CircleSobolev.single (s := 1) 0 (1 : ℂ) + incl ceKh₂) =
            conformalMul ζt (TauCeti.CircleSobolev.single 0 1) + conformalMul ζt (incl ceKh₂)
          from map_add _ _ _,
        conformalMul_single_zero, show ζt = incl ceZetaT₂ from rfl,
        ← incl_conformalMul_err ceZetaT₂ ceKh₂]
    have hsplit : conformalMul ζt (incl ceXu₂) - conformalMul (incl ceZetau₂) (incl ceXt₂) +
        conformalMul (incl ceEta0₂) (incl ceXu₂) - c • incl ceZetau₂ + c • incl ceXt₂ -
        c ^ 2 • incl ceKh₂ +
        opThInv 1 (conformalMul ζt (incl ceEtau₂) - conformalMul (incl ceZetau₂) ηt +
          conformalMul (incl ceEta0₂) (incl ceEtau₂) +
          c • conformalMul (incl ceEtau₂) (incl ceXt₂) - c • conformalMul ηt (incl ceKh₂)) =
        incl (ceZetaT₂ + sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceKh₂ +
          opThInv 1 (sobolevMul (by norm_num : (1 / 2 : ℝ) < 2) ceZetaT₂ ceEtau₂) +
          ceForce₂) := by
      rw [hmul_xu]
      dsimp only [incl, ζt, ηt]
      simp only [c, ceForce₂, map_add, map_sub, map_neg, ContinuousLinearMap.map_smul_of_tower,
        incl_opThInv_err, incl_conformalMul_err]
      norm_num
      abel
    rw [hsplit, hinv_solve, map_zero]
  have hsys0 : SatisfiesEtaZetaSystemAt h c η ζ 0 :=
    (satisfiesEtaZetaSystemAt_iff h c η ζ 0).mpr
      ⟨by rw [hh0]; norm_num, hr_eta0, hr_zeta0, 1, ηt, ζt, hd_h, hd_η, hd_ζ, heq1, heq2⟩
  have hfull0 : SatisfiesFullSingleEqAt h c η ζ 0 := fullSingleEqAt_of_etaZetaSystemAt hsys0
  have hres : ∀ h' : ℝ, HasDerivAt h h' 0 →
      ((c - 1) * h') • opDhThInv (h 0) (incl (η 0)) ≠ 0 := by
    intro h' hdh' hzero
    have hh'1 : h' = 1 := hdh'.unique hd_h
    subst hh'1
    have hc1 : (c - 1) * 1 = 1 := by norm_num [c]
    have hcoeff := congrArg (fun x : TauCeti.CircleSobolev 1 ℂ ↦ x.coeff 1) hzero
    rw [hc1, one_smul, hh0, hη0, coeff_opDhThInv, TauCeti.CircleSobolev.coeff_inclusion] at hcoeff
    have h_op : ceEta0₂.coeff 1 = (ceEps : ℂ) := by simp [ceEta0₂, ceEta0₃, ceBase3]
    rw [h_op] at hcoeff
    have hnz : Complex.I * (((1 : ℝ) / Real.sinh 1 ^ 2 : ℝ) : ℂ) * (ceEps : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_)
        (Complex.ofReal_ne_zero.mpr ceEps_pos.ne')
      exact Complex.ofReal_ne_zero.mpr
        (div_ne_zero one_ne_zero (pow_ne_zero 2 (Real.sinh_ne_zero.mpr one_ne_zero)))
    exact hnz (by simpa using hcoeff)
  exact ⟨h, c, η, ζ, by norm_num [c], by norm_num [c], hsys0, hfull0, ⟨1, hd_h, one_ne_zero⟩,
    errata_full_single_eq_literal_counterexample hsys0 hres⟩

end Papers.arxiv_2406_06722
