module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The hanging chain problem
   with respect to a circle", arXiv:2405.12947 (v1), https://arxiv.org/abs/2405.12947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12947.PhasePlaneAndFirstIntegral

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Maximal Symmetric Solutions and Uniqueness for Circle Catenaries

This module establishes uniqueness, reflection symmetry, and canonical maximal symmetric solutions
for the initial-value problems `IsCatenaryIVP` and `IsPowerCatenaryIVP` in Lean with standard
axioms:

1. **Uniqueness and even symmetry**: Picard--Lindelöf uniqueness `eqOn_of_isPowerCatenaryIVP` on
   any open preconnected interval containing $0$, and reflection symmetry
   `even_of_isPowerCatenaryIVP` and `even_of_isCatenaryIVP` ($r(-s) = r(s)$).
2. **Canonical maximal symmetric IVP solutions**: global existence predicate `IsGlobalPowerIVP`,
   maximal positive half-span `maxPowerHalfSpan α r₀`, canonical open symmetric domain
   `maxPowerDomain α r₀`, canonical maximal solution `maxPowerSol α r₀`, and their $\alpha = 1$
   specializations `IsGlobalCatenaryIVP`, `maxCatenaryHalfSpan`, `maxCatenaryDomain`, and
   `maxCatenarySol`.
3. **Maximality, component preservation, and compact exit**: universal maximality
   `subset_and_eqOn_maxPowerSol_of_isPowerCatenaryIVP`, preservation of the interior $(0, 1)$ and
   exterior $(1, \infty)$ components (`maxPowerSol_mem_Ioo_zero_one`, `one_lt_maxPowerSol`),
   compact-exit behavior `eventually_not_mem_compact_maxPowerSol` when the half-span is finite,
   and global existence `isGlobalPowerIVP_of_compact_bounds` under uniform compact phase bounds.

## Main declarations

- `Papers.arxiv_2405_12947.eqOn_of_isPowerCatenaryIVP`,
  `Papers.arxiv_2405_12947.even_of_isPowerCatenaryIVP`,
  `Papers.arxiv_2405_12947.even_of_isCatenaryIVP`
- `Papers.arxiv_2405_12947.IsGlobalPowerIVP`, `Papers.arxiv_2405_12947.maxPowerHalfSpan`,
  `Papers.arxiv_2405_12947.maxPowerDomain`, `Papers.arxiv_2405_12947.maxPowerSol`,
  `Papers.arxiv_2405_12947.IsGlobalCatenaryIVP`, `Papers.arxiv_2405_12947.maxCatenaryHalfSpan`,
  `Papers.arxiv_2405_12947.maxCatenaryDomain`, `Papers.arxiv_2405_12947.maxCatenarySol`
- `Papers.arxiv_2405_12947.maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP`,
  `Papers.arxiv_2405_12947.isOpen_maxPowerDomain`,
  `Papers.arxiv_2405_12947.isPreconnected_maxPowerDomain`,
  `Papers.arxiv_2405_12947.zero_mem_maxPowerDomain`,
  `Papers.arxiv_2405_12947.neg_mem_maxPowerDomain_iff`,
  `Papers.arxiv_2405_12947.maxPowerSol_neg`, `Papers.arxiv_2405_12947.maxPowerSol_zero`,
  `Papers.arxiv_2405_12947.isPowerCatenaryIVP_maxPowerSol`,
  `Papers.arxiv_2405_12947.isCatenaryIVP_maxCatenarySol`,
  `Papers.arxiv_2405_12947.subset_and_eqOn_maxPowerSol_of_isPowerCatenaryIVP`,
  `Papers.arxiv_2405_12947.maxPowerSol_mem_Ioo_zero_one`,
  `Papers.arxiv_2405_12947.one_lt_maxPowerSol`,
  `Papers.arxiv_2405_12947.eventually_not_mem_compact_maxPowerSol`,
  `Papers.arxiv_2405_12947.isGlobalPowerIVP_of_compact_bounds`

## Source correspondence

Corresponds to `arXiv:2405.12947v1` (Rafael López, *The hanging chain problem with respect to a
circle*):
- Section `\label{s2}` (lines 160--238, `\eqref{ini}`, `\eqref{eqs}`): uniqueness
  of symmetric initial-value problems, even symmetry $r(-s) = r(s)$ about $s = 0$, and maximal
  symmetric circle-catenary solutions `maxCatenarySol`.
- Section `\label{s3}` (lines 355--406, `\eqref{eqs2}`): uniqueness, reflection symmetry, maximal
  symmetric $\alpha$-power solutions `maxPowerSol`, interior/exterior component invariance, and
  compact-exit vs. global existence dichotomy.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace Papers.arxiv_2405_12947

private lemma isLocalForwardODESol_of_ivp_nonneg {α r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hivp : IsPowerCatenaryIVP α r₀ I r)
    {s : ℝ} (hs : s ∈ I) (hs0 : 0 ≤ s) :
    ODE.IsLocalForwardODESol (powerPhaseField α) phaseDomain (r₀, 0) s
      (fun t ↦ (r t, deriv r t)) := by
  rw [isPowerCatenaryIVP_iff] at hivp
  obtain ⟨h0I, hode, hr0_eq, hdr0, hdom⟩ := hivp
  have hsub : Icc 0 s ⊆ I := hI_conn.ordConnected.out h0I hs
  refine ⟨hs0, Prod.ext hr0_eq hdr0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact mem_phaseDomain_iff.mpr (hdom t (hsub ht))
  · have htI := hsub ht
    exact (hasDerivAt_pair_powerPhaseField hI_open hode htI
      (hdom t htI).1 (hdom t htI).2).hasDerivWithinAt

private lemma isPowerCatenaryIVP_neg {α r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hivp : IsPowerCatenaryIVP α r₀ I r) :
    IsPowerCatenaryIVP α r₀ {t : ℝ | -t ∈ I} (fun t ↦ r (-t)) := by
  rw [isPowerCatenaryIVP_iff] at hivp ⊢
  obtain ⟨h0I, hode, hr0_eq, hdr0, hdom⟩ := hivp
  rw [isPowerCatenaryODE_iff] at hode ⊢
  set J : Set ℝ := {t : ℝ | -t ∈ I}
  have hJ_open : IsOpen J := hI_open.preimage continuous_neg
  have hc2 : ContDiffOn ℝ 2 (fun t ↦ r (-t)) J :=
    hode.1.comp contDiff_neg.contDiffOn (fun _ ht ↦ ht)
  have hd1 : ∀ t ∈ J, deriv (fun u ↦ r (-u)) t = -deriv r (-t) := fun t ht ↦ by
    have hcd : ContDiffAt ℝ 2 r (-t) := hode.1.contDiffAt (hI_open.mem_nhds ht)
    have hd : HasDerivAt (fun u ↦ r (-u)) (-deriv r (-t)) t :=
      ((hcd.differentiableAt (by decide)).hasDerivAt.comp t
        (hasDerivAt_id t).neg).congr_deriv (by ring)
    exact hd.deriv
  have hd2 : ∀ t ∈ J, deriv (deriv (fun u ↦ r (-u))) t = deriv (deriv r) (-t) := fun t ht ↦ by
    have hev : deriv (fun u ↦ r (-u)) =ᶠ[𝓝 t] fun u ↦ -deriv r (-u) :=
      Filter.eventually_of_mem (hJ_open.mem_nhds ht) fun u hu ↦ hd1 u hu
    have hcd : ContDiffAt ℝ 2 r (-t) := hode.1.contDiffAt (hI_open.mem_nhds ht)
    have hdd : DifferentiableAt ℝ (deriv r) (-t) := by
      have hcd' : ContDiffAt ℝ ((1 : ℕ) + 1) r (-t) := hcd
      obtain ⟨f', ⟨u, hu, hfd⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hcd'
      have heq : deriv r =ᶠ[𝓝 (-t)] fun w ↦ f' w 1 := by
        filter_upwards [hu] with w hw using (hfd w hw).hasDerivAt.deriv
      exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (-t)
        hf').differentiableAt one_ne_zero).congr_of_eventuallyEq heq
    have hcomp : HasDerivAt (fun u ↦ -deriv r (-u)) (deriv (deriv r) (-t)) t :=
      ((hdd.hasDerivAt.comp t (hasDerivAt_id t).neg).neg).congr_deriv (by ring)
    exact (hcomp.congr_of_eventuallyEq hev).deriv
  refine ⟨by simpa [J] using h0I, ⟨hc2, fun s hs ↦ ?_⟩, by simpa using hr0_eq,
    by rw [hd1 0 (by simpa [J] using h0I), neg_zero, hdr0, neg_zero],
    fun s hs ↦ hdom (-s) hs⟩
  rw [hd1 s hs, hd2 s hs, neg_sq]
  exact hode.2 (-s) hs

/-- **Uniqueness for the $\alpha$-power initial-value problem**: any two solutions `r₁`, `r₂` of
`IsPowerCatenaryIVP α r₀ I` on the same open preconnected domain `I` agree everywhere on `I`. -/
theorem eqOn_of_isPowerCatenaryIVP {α r₀ : ℝ} {I : Set ℝ} {r₁ r₂ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (h₁ : IsPowerCatenaryIVP α r₀ I r₁) (h₂ : IsPowerCatenaryIVP α r₀ I r₂) :
    EqOn r₁ r₂ I := by
  intro s hs
  rcases le_total 0 s with hs0 | hs0
  · have hsol₁ := isLocalForwardODESol_of_ivp_nonneg hI_open hI_conn h₁ hs hs0
    have hsol₂ := isLocalForwardODESol_of_ivp_nonneg hI_open hI_conn h₂ hs hs0
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_powerPhaseField α)
      hsol₁ hsol₂ ⟨hs0, le_rfl⟩
    exact congrArg Prod.fst heq
  · set J : Set ℝ := {t : ℝ | -t ∈ I}
    have hJ_open : IsOpen J := hI_open.preimage continuous_neg
    have hJ_conn : IsPreconnected J := by
      rw [isPreconnected_iff_ordConnected]
      refine ⟨fun x hx y hy z hz ↦ ?_⟩
      exact hI_conn.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
    have hsol₁ := isLocalForwardODESol_of_ivp_nonneg hJ_open hJ_conn
      (isPowerCatenaryIVP_neg hI_open h₁) (s := -s) (by simpa [J] using hs) (neg_nonneg.mpr hs0)
    have hsol₂ := isLocalForwardODESol_of_ivp_nonneg hJ_open hJ_conn
      (isPowerCatenaryIVP_neg hI_open h₂) (s := -s) (by simpa [J] using hs) (neg_nonneg.mpr hs0)
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_powerPhaseField α)
      hsol₁ hsol₂ ⟨neg_nonneg.mpr hs0, le_rfl⟩
    simpa using congrArg Prod.fst heq

/-- **Even symmetry of $\alpha$-power catenary IVP solutions**: any solution `r` of
`IsPowerCatenaryIVP α r₀ I r` on an open preconnected domain `I` satisfies `r (-s) = r s` whenever
both `s ∈ I` and `-s ∈ I`. -/
theorem even_of_isPowerCatenaryIVP {α r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsPowerCatenaryIVP α r₀ I r) {s : ℝ} (hs : s ∈ I) (hns : -s ∈ I) :
    r (-s) = r s := by
  have hivp_neg := isPowerCatenaryIVP_neg hI_open hivp
  rw [isPowerCatenaryIVP_iff] at hivp hivp_neg
  obtain ⟨h0I, hode, hr0_eq, hdr0, hdom⟩ := hivp
  obtain ⟨h0I_neg, hode_neg, hr0_neg, hdr0_neg, hdom_neg⟩ := hivp_neg
  rw [isPowerCatenaryODE_iff] at hode hode_neg
  let K : Set ℝ := I ∩ {t : ℝ | -t ∈ I}
  have hK_open : IsOpen K := hI_open.inter (hI_open.preimage continuous_neg)
  have hK_conn : IsPreconnected K := by
    rw [isPreconnected_iff_ordConnected]
    refine ⟨fun x hx y hy z hz ↦ ⟨hI_conn.ordConnected.out hx.1 hy.1 hz, ?_⟩⟩
    exact hI_conn.ordConnected.out hy.2 hx.2 ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  have hivp_r : IsPowerCatenaryIVP α r₀ K r :=
    (isPowerCatenaryIVP_iff).mpr
      ⟨⟨h0I, h0I_neg⟩,
        (isPowerCatenaryODE_iff).mpr
          ⟨hode.1.mono inter_subset_left, fun t ht ↦ hode.2 t ht.1⟩,
        hr0_eq, hdr0, fun t ht ↦ hdom t ht.1⟩
  have hivp_rneg : IsPowerCatenaryIVP α r₀ K (fun t ↦ r (-t)) :=
    (isPowerCatenaryIVP_iff).mpr
      ⟨⟨h0I, h0I_neg⟩,
        (isPowerCatenaryODE_iff).mpr
          ⟨hode_neg.1.mono inter_subset_right, fun t ht ↦ hode_neg.2 t ht.2⟩,
        hr0_neg, hdr0_neg, fun t ht ↦ hdom_neg t ht.2⟩
  exact eqOn_of_isPowerCatenaryIVP hK_open hK_conn hivp_rneg hivp_r ⟨hs, hns⟩

/-- **Even symmetry of circle-catenary IVP solutions** ($\alpha = 1$): any solution `r` of
`IsCatenaryIVP r₀ I r` on an open preconnected domain `I` satisfies `r (-s) = r s` whenever both
`s ∈ I` and `-s ∈ I`. -/
theorem even_of_isCatenaryIVP {r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsCatenaryIVP r₀ I r) {s : ℝ} (hs : s ∈ I) (hns : -s ∈ I) :
    r (-s) = r s :=
  even_of_isPowerCatenaryIVP hI_open hI_conn (isPowerCatenaryIVP_one_iff.mpr hivp) hs hns

/-- Predicate asserting that the forward phase trajectory of `powerPhaseField α` starting at
`(r₀, 0)` in `phaseDomain` exists for arbitrarily large positive times (i.e. its forward existence
set is unbounded above). -/
def IsGlobalPowerIVP (α r₀ : ℝ) : Prop :=
  ¬ BddAbove (ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0))

/-- Unfolding identity for `IsGlobalPowerIVP`. -/
theorem isGlobalPowerIVP_def (α r₀ : ℝ) :
    IsGlobalPowerIVP α r₀ =
      (¬ BddAbove (ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0))) := by rfl

/-- Maximal positive half-span $T_{\max}(\alpha, r_0) = \sup \mathcal{T}_+(\alpha, r_0)$ of the
forward phase trajectory starting at `(r₀, 0)`. -/
noncomputable def maxPowerHalfSpan (α r₀ : ℝ) : ℝ :=
  sSup (ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0))

/-- Unfolding identity for `maxPowerHalfSpan`. -/
theorem maxPowerHalfSpan_def (α r₀ : ℝ) :
    maxPowerHalfSpan α r₀ =
      sSup (ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0)) := by rfl

/-- Canonical maximal symmetric domain `maxPowerDomain α r₀`: equals `Set.univ` when
`IsGlobalPowerIVP α r₀` holds, and `(-maxPowerHalfSpan α r₀, maxPowerHalfSpan α r₀)` otherwise. -/
noncomputable def maxPowerDomain (α r₀ : ℝ) : Set ℝ :=
  let := Classical.dec (IsGlobalPowerIVP α r₀)
  if IsGlobalPowerIVP α r₀ then Set.univ
  else Set.Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀)

/-- Characterization of `maxPowerDomain` in the global existence regime. -/
theorem maxPowerDomain_eq_univ {α r₀ : ℝ} (hg : IsGlobalPowerIVP α r₀) :
    maxPowerDomain α r₀ = Set.univ := by
  simp [maxPowerDomain, hg]

/-- Characterization of `maxPowerDomain` in the finite half-span regime. -/
theorem maxPowerDomain_eq_Ioo {α r₀ : ℝ} (hng : ¬ IsGlobalPowerIVP α r₀) :
    maxPowerDomain α r₀ = Set.Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) := by
  simp [maxPowerDomain, hng]

private lemma exists_forward_power_phase_trajectory {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    let := Classical.dec (IsGlobalPowerIVP α r₀)
    if IsGlobalPowerIVP α r₀ then
      ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (powerPhaseField α) phaseDomain (r₀, 0) x ∧
        ∀ y : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (powerPhaseField α) phaseDomain (r₀, 0) y →
          EqOn y x (Ici 0)
    else
      0 < maxPowerHalfSpan α r₀ ∧
        ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0) =
          Ico 0 (maxPowerHalfSpan α r₀) ∧
        ∃ x : ℝ → ℝ × ℝ,
          ODE.IsForwardODESolIco (powerPhaseField α) phaseDomain (r₀, 0)
            (maxPowerHalfSpan α r₀) x ∧
          (∀ y : ℝ → ℝ × ℝ,
            ODE.IsForwardODESolIco (powerPhaseField α) phaseDomain (r₀, 0)
              (maxPowerHalfSpan α r₀) y →
            EqOn y x (Ico 0 (maxPowerHalfSpan α r₀))) ∧
          ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ phaseDomain →
            ∃ t₀ ∈ Ico 0 (maxPowerHalfSpan α r₀),
              ∀ t ∈ Ico t₀ (maxPowerHalfSpan α r₀), x t ∉ K := by
  let := Classical.dec (IsGlobalPowerIVP α r₀)
  have hp₀ : (r₀, (0 : ℝ)) ∈ phaseDomain := mem_phaseDomain_iff.mpr ⟨hr0, hr1⟩
  have hdich := ODE.exists_globalForwardODESol_or_compact_exit isOpen_phaseDomain
    (locallyLipschitzOn_powerPhaseField α) hp₀
  by_cases hglob : IsGlobalPowerIVP α r₀
  · rw [ite_eq_left hglob]
    rcases hdich with h1 | ⟨T_max, hT_pos, _, hS_eq, _⟩
    · exact h1
    · exfalso
      apply hglob
      rw [hS_eq]
      exact bddAbove_Ico
  · rw [ite_eq_right hglob]
    rcases hdich with ⟨x, hx, _⟩ | ⟨T_max, hT_pos, x, hS_eq, hx, huniq, hexit⟩
    · exfalso
      have hunb : ¬ BddAbove
          (ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0)) := by
        rw [not_bddAbove_iff]
        intro R
        refine ⟨max R 0 + 1, ⟨x, hx.restrict_Icc (by positivity)⟩, ?_⟩
        linarith [le_max_left R 0]
      exact hglob hunb
    · have hT_eq : maxPowerHalfSpan α r₀ = T_max := by
        rw [maxPowerHalfSpan_def, hS_eq, csSup_Ico hT_pos]
      rw [hT_eq]
      exact ⟨hT_pos, hS_eq, x, hx, huniq, hexit⟩

private noncomputable def forwardPowerPhaseCurve (α r₀ : ℝ) : ℝ → ℝ × ℝ :=
  let := Classical.dec (0 < r₀ ∧ r₀ ≠ 1)
  let := Classical.dec (IsGlobalPowerIVP α r₀)
  if h : 0 < r₀ ∧ r₀ ≠ 1 then
    if hg : IsGlobalPowerIVP α r₀ then
      Classical.choose (by
        have hex := exists_forward_power_phase_trajectory (α := α) h.1 h.2
        rw [ite_eq_left hg] at hex
        exact hex)
    else
      Classical.choose (by
        have hex := exists_forward_power_phase_trajectory (α := α) h.1 h.2
        rw [ite_eq_right hg] at hex
        exact hex.2.2)
  else fun _ ↦ (r₀, 0)

/-- Canonical maximal symmetric radial solution `maxPowerSol α r₀` of `IsPowerCatenaryIVP α r₀` on
`maxPowerDomain α r₀`, obtained by extending the unique forward phase trajectory evenly via `|s|`
when `0 < r₀` and `r₀ ≠ 1` (and constant `r₀` outside that parameter regime). -/
noncomputable def maxPowerSol (α r₀ : ℝ) (s : ℝ) : ℝ :=
  (forwardPowerPhaseCurve α r₀ |s|).1

/-- Specialization of `IsGlobalPowerIVP` to $\alpha = 1$. -/
def IsGlobalCatenaryIVP (r₀ : ℝ) : Prop := IsGlobalPowerIVP 1 r₀

/-- Unfolding identity for `IsGlobalCatenaryIVP`. -/
@[simp, grind =]
theorem isGlobalCatenaryIVP_iff {r₀ : ℝ} :
    IsGlobalCatenaryIVP r₀ ↔ IsGlobalPowerIVP 1 r₀ := by rfl

/-- Specialization of `maxPowerHalfSpan` to $\alpha = 1$. -/
noncomputable def maxCatenaryHalfSpan (r₀ : ℝ) : ℝ := maxPowerHalfSpan 1 r₀

/-- Bridge from `maxCatenaryHalfSpan` to `maxPowerHalfSpan 1`. -/
@[simp, grind =]
theorem maxCatenaryHalfSpan_eq (r₀ : ℝ) :
    maxCatenaryHalfSpan r₀ = maxPowerHalfSpan 1 r₀ := by rfl

/-- Specialization of `maxPowerDomain` to $\alpha = 1$. -/
noncomputable def maxCatenaryDomain (r₀ : ℝ) : Set ℝ := maxPowerDomain 1 r₀

/-- Bridge from `maxCatenaryDomain` to `maxPowerDomain 1`. -/
@[simp, grind =]
theorem maxCatenaryDomain_eq (r₀ : ℝ) :
    maxCatenaryDomain r₀ = maxPowerDomain 1 r₀ := by rfl

/-- Specialization of `maxPowerSol` to $\alpha = 1$. -/
noncomputable def maxCatenarySol (r₀ : ℝ) : ℝ → ℝ := maxPowerSol 1 r₀

/-- Bridge from `maxCatenarySol` to `maxPowerSol 1`. -/
@[simp, grind =]
theorem maxCatenarySol_eq (r₀ : ℝ) : maxCatenarySol r₀ = maxPowerSol 1 r₀ := by rfl

/-- When `¬ IsGlobalPowerIVP α r₀` and `0 < r₀`, `r₀ ≠ 1`, the half-span `maxPowerHalfSpan α r₀` is
strictly positive and `ODE.forwardExistenceSet` equals `[0, maxPowerHalfSpan α r₀)`. -/
theorem maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP {α r₀ : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hng : ¬ IsGlobalPowerIVP α r₀) :
    0 < maxPowerHalfSpan α r₀ ∧
      ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0) =
        Ico 0 (maxPowerHalfSpan α r₀) := by
  have hex := exists_forward_power_phase_trajectory (α := α) hr0 hr1
  rw [ite_eq_right hng] at hex
  exact ⟨hex.1, hex.2.1⟩

/-- `maxPowerDomain α r₀` is open in `ℝ`. -/
theorem isOpen_maxPowerDomain (α r₀ : ℝ) : IsOpen (maxPowerDomain α r₀) := by
  by_cases hg : IsGlobalPowerIVP α r₀
  · rw [maxPowerDomain_eq_univ hg]
    exact isOpen_univ
  · rw [maxPowerDomain_eq_Ioo hg]
    exact isOpen_Ioo

/-- `maxPowerDomain α r₀` is preconnected in `ℝ`. -/
theorem isPreconnected_maxPowerDomain (α r₀ : ℝ) : IsPreconnected (maxPowerDomain α r₀) := by
  by_cases hg : IsGlobalPowerIVP α r₀
  · rw [maxPowerDomain_eq_univ hg]
    exact isPreconnected_univ
  · rw [maxPowerDomain_eq_Ioo hg]
    exact isPreconnected_Ioo

/-- For `0 < r₀` and `r₀ ≠ 1`, `0` belongs to `maxPowerDomain α r₀`. -/
theorem zero_mem_maxPowerDomain {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    (0 : ℝ) ∈ maxPowerDomain α r₀ := by
  by_cases hg : IsGlobalPowerIVP α r₀
  · rw [maxPowerDomain_eq_univ hg]
    exact mem_univ 0
  · rw [maxPowerDomain_eq_Ioo hg]
    have hpos := (maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP hr0 hr1 hg).1
    exact ⟨neg_neg_of_pos hpos, hpos⟩

/-- `maxPowerDomain α r₀` is symmetric under negation:
`-s ∈ maxPowerDomain α r₀ ↔ s ∈ maxPowerDomain α r₀`. -/
@[simp, grind =]
theorem neg_mem_maxPowerDomain_iff (α r₀ s : ℝ) :
    -s ∈ maxPowerDomain α r₀ ↔ s ∈ maxPowerDomain α r₀ := by
  by_cases hg : IsGlobalPowerIVP α r₀
  · simp [maxPowerDomain_eq_univ hg]
  · simp only [maxPowerDomain_eq_Ioo hg, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Membership in `maxPowerDomain α r₀` in terms of `|s|`. -/
private lemma mem_maxPowerDomain_iff_abs {α r₀ s : ℝ} :
    s ∈ maxPowerDomain α r₀ ↔
      (IsGlobalPowerIVP α r₀ ∨ |s| < maxPowerHalfSpan α r₀) := by
  by_cases hg : IsGlobalPowerIVP α r₀
  · simp [maxPowerDomain_eq_univ hg, hg]
  · simp [maxPowerDomain_eq_Ioo hg, hg, abs_lt]

/-- Evenness of `maxPowerSol α r₀`: `maxPowerSol α r₀ (-s) = maxPowerSol α r₀ s` for all `s`. -/
@[simp, grind =]
theorem maxPowerSol_neg (α r₀ s : ℝ) : maxPowerSol α r₀ (-s) = maxPowerSol α r₀ s := by
  simp [maxPowerSol]

/-- Initial value `maxPowerSol α r₀ 0 = r₀` for all `α, r₀`. -/
@[simp, grind =]
theorem maxPowerSol_zero (α r₀ : ℝ) : maxPowerSol α r₀ 0 = r₀ := by
  dsimp [maxPowerSol, forwardPowerPhaseCurve]
  rw [abs_zero]
  split_ifs with h hg
  · have hex := exists_forward_power_phase_trajectory (α := α) h.1 h.2
    rw [ite_eq_left hg] at hex
    exact congrArg Prod.fst (Classical.choose_spec hex).1.apply_zero
  · have hex := exists_forward_power_phase_trajectory (α := α) h.1 h.2
    rw [ite_eq_right hg] at hex
    exact congrArg Prod.fst (Classical.choose_spec hex.2.2).1.apply_zero
  · rfl

private lemma forwardPowerPhaseCurve_spec {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    let x := forwardPowerPhaseCurve α r₀
    x 0 = (r₀, 0) ∧
      (∀ t ≥ 0, t ∈ maxPowerDomain α r₀ → x t ∈ phaseDomain) ∧
      (∀ t ≥ 0, t ∈ maxPowerDomain α r₀ →
        HasDerivWithinAt x (powerPhaseField α (x t)) (Ici 0) t) ∧
      (∀ t > 0, t ∈ maxPowerDomain α r₀ →
        HasDerivAt x (powerPhaseField α (x t)) t) := by
  intro x
  have hcond : 0 < r₀ ∧ r₀ ≠ 1 := ⟨hr0, hr1⟩
  by_cases hg : IsGlobalPowerIVP α r₀
  · have hex : ∃ y : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (powerPhaseField α) phaseDomain (r₀, 0) y ∧
        ∀ z : ℝ → ℝ × ℝ,
          ODE.IsGlobalForwardODESol (powerPhaseField α) phaseDomain (r₀, 0) z →
          EqOn z y (Ici 0) := by
      have h := exists_forward_power_phase_trajectory (α := α) hr0 hr1
      rw [ite_eq_left hg] at h
      exact h
    have hx_eq : x = Classical.choose hex := by
      dsimp [x, forwardPowerPhaseCurve]
      rw [dite_eq_left hcond, dite_eq_left hg]
    have hspec : ODE.IsGlobalForwardODESol (powerPhaseField α) phaseDomain (r₀, 0) x := by
      rw [hx_eq]
      exact (Classical.choose_spec hex).1
    exact ⟨hspec.apply_zero, fun t ht _ ↦ hspec.mem_domain ht,
      fun t ht _ ↦ hspec.hasDerivWithinAt ht, fun t ht _ ↦ hspec.hasDerivAt ht⟩
  · have hex : ∃ y : ℝ → ℝ × ℝ,
        ODE.IsForwardODESolIco (powerPhaseField α) phaseDomain (r₀, 0)
          (maxPowerHalfSpan α r₀) y ∧
        (∀ z : ℝ → ℝ × ℝ,
          ODE.IsForwardODESolIco (powerPhaseField α) phaseDomain (r₀, 0)
            (maxPowerHalfSpan α r₀) z →
          EqOn z y (Ico 0 (maxPowerHalfSpan α r₀))) ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ phaseDomain →
          ∃ t₀ ∈ Ico 0 (maxPowerHalfSpan α r₀),
            ∀ t ∈ Ico t₀ (maxPowerHalfSpan α r₀), y t ∉ K := by
      have h := exists_forward_power_phase_trajectory (α := α) hr0 hr1
      rw [ite_eq_right hg] at h
      exact h.2.2
    have hx_eq : x = Classical.choose hex := by
      dsimp [x, forwardPowerPhaseCurve]
      rw [dite_eq_left hcond, dite_eq_right hg]
    have hspec : ODE.IsForwardODESolIco (powerPhaseField α) phaseDomain (r₀, 0)
        (maxPowerHalfSpan α r₀) x := by
      rw [hx_eq]
      exact (Classical.choose_spec hex).1
    have hmem_ico : ∀ {t : ℝ}, 0 ≤ t → t ∈ maxPowerDomain α r₀ →
        t ∈ Ico 0 (maxPowerHalfSpan α r₀) := fun {t} ht hdom ↦ by
      rw [maxPowerDomain_eq_Ioo hg] at hdom
      exact ⟨ht, hdom.2⟩
    refine ⟨hspec.apply_zero,
      fun t ht hdom ↦ hspec.mem_domain (hmem_ico ht hdom),
      fun t ht hdom ↦ ?_,
      fun t ht hdom ↦ hspec.hasDerivAt ⟨ht, (hmem_ico ht.le hdom).2⟩⟩
    have hico := hmem_ico ht hdom
    exact (hspec.hasDerivWithinAt hico).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hico.2))
        fun _ hs ↦ ⟨hs.1, hs.2⟩)

private lemma hasDerivAt_maxPowerSol_and_vel {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    let x := forwardPowerPhaseCurve α r₀
    let v : ℝ → ℝ := fun s ↦ if 0 ≤ s then (x s).2 else -(x (-s)).2
    (∀ s ∈ maxPowerDomain α r₀, (maxPowerSol α r₀ s, v s) ∈ phaseDomain) ∧
      (∀ s ∈ maxPowerDomain α r₀, HasDerivAt (maxPowerSol α r₀) (v s) s) ∧
      (∀ s ∈ maxPowerDomain α r₀,
        HasDerivAt v ((powerPhaseField α (maxPowerSol α r₀ s, v s)).2) s) := by
  intro x v
  obtain ⟨hx0, hx_dom, hx_d0, hx_dpos⟩ := forwardPowerPhaseCurve_spec (α := α) hr0 hr1
  have hx0_1 : (x 0).1 = r₀ := congrArg Prod.fst hx0
  have hx0_2 : (x 0).2 = 0 := congrArg Prod.snd hx0
  have hv0 : v 0 = 0 := by simp [v, hx0_2]
  have hdom0 : (0 : ℝ) ∈ maxPowerDomain α r₀ := zero_mem_maxPowerDomain hr0 hr1
  have hmem_phase : ∀ s ∈ maxPowerDomain α r₀, (maxPowerSol α r₀ s, v s) ∈ phaseDomain := by
    intro s hs
    have habs_dom : |s| ∈ maxPowerDomain α r₀ := by
      rcases le_total 0 s with hs0 | hs0
      · rwa [abs_of_nonneg hs0]
      · rw [abs_of_nonpos hs0]; exact (neg_mem_maxPowerDomain_iff α r₀ s).mpr hs
    have hxp := hx_dom |s| (abs_nonneg s) habs_dom
    rw [mem_phaseDomain_iff] at hxp ⊢
    exact hxp
  have hdr : ∀ s ∈ maxPowerDomain α r₀, HasDerivAt (maxPowerSol α r₀) (v s) s := by
    intro s hs
    rcases lt_trichotomy 0 s with hpos | rfl | hneg
    · have hev : maxPowerSol α r₀ =ᶠ[𝓝 s] fun t ↦ (x t).1 := by
        filter_upwards [Ioi_mem_nhds hpos] with t ht
        dsimp [maxPowerSol]
        rw [abs_of_pos ht]
      have hd : HasDerivAt (fun t ↦ (x t).1) ((x s).2) s := by
        have h1 : HasDerivAt (fun t ↦ (x t).1) ((powerPhaseField α (x s)).1) s :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp s (hx_dpos s hpos hs)
        rwa [powerPhaseField_fst] at h1
      rw [show v s = (x s).2 from ite_eq_left hpos.le]
      exact hd.congr_of_eventuallyEq hev
    · rw [hv0, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union ?_ ?_
      · have heq : EqOn (maxPowerSol α r₀) (fun t ↦ (x (-t)).1) (Iic 0) := fun t ht ↦ by
          dsimp [maxPowerSol]
          rw [abs_of_nonpos ht]
        have hmaps : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici 0) := fun t ht ↦ neg_nonneg.mpr ht
        have hd_right : HasDerivWithinAt (fun t ↦ (x t).1) 0 (Ici 0) 0 := by
          have h1 : HasDerivWithinAt (fun t ↦ (x t).1) ((powerPhaseField α (x 0)).1) (Ici 0) 0 :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
              (hx_d0 0 le_rfl hdom0)
          rwa [powerPhaseField_fst, hx0_2] at h1
        have hd_comp : HasDerivWithinAt (fun t ↦ (x (-t)).1) 0 (Iic 0) 0 := by
          have hd0 : HasDerivWithinAt (fun t ↦ (x t).1) 0 (Ici 0) (-0) := by rwa [neg_zero]
          exact (hd0.comp (0 : ℝ) (hasDerivAt_id 0).neg.hasDerivWithinAt hmaps).congr_deriv
            (by ring)
        exact hd_comp.congr heq (by simp [maxPowerSol_zero, hx0_1])
      · have heq : EqOn (maxPowerSol α r₀) (fun t ↦ (x t).1) (Ici 0) := fun t ht ↦ by
          dsimp [maxPowerSol]
          rw [abs_of_nonneg ht]
        have hd_right : HasDerivWithinAt (fun t ↦ (x t).1) 0 (Ici 0) 0 := by
          have h1 : HasDerivWithinAt (fun t ↦ (x t).1) ((powerPhaseField α (x 0)).1) (Ici 0) 0 :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
              (hx_d0 0 le_rfl hdom0)
          rwa [powerPhaseField_fst, hx0_2] at h1
        exact hd_right.congr heq (by simp [maxPowerSol_zero, hx0_1])
    · have hev : maxPowerSol α r₀ =ᶠ[𝓝 s] fun t ↦ (x (-t)).1 := by
        filter_upwards [Iio_mem_nhds hneg] with t ht
        dsimp [maxPowerSol]
        rw [abs_of_neg ht]
      have hns_dom : -s ∈ maxPowerDomain α r₀ := (neg_mem_maxPowerDomain_iff α r₀ s).mpr hs
      have hd_x : HasDerivAt (fun t ↦ (x t).1) ((x (-s)).2) (-s) := by
        have h1 : HasDerivAt (fun t ↦ (x t).1) ((powerPhaseField α (x (-s))).1) (-s) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (-s)
            (hx_dpos (-s) (neg_pos.mpr hneg) hns_dom)
        rwa [powerPhaseField_fst] at h1
      have hd : HasDerivAt (fun t ↦ (x (-t)).1) (-(x (-s)).2) s :=
        (hd_x.comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
      rw [show v s = -(x (-s)).2 from ite_eq_right (not_le.mpr hneg)]
      exact hd.congr_of_eventuallyEq hev
  have hdv : ∀ s ∈ maxPowerDomain α r₀,
      HasDerivAt v ((powerPhaseField α (maxPowerSol α r₀ s, v s)).2) s := by
    intro s hs
    rcases lt_trichotomy 0 s with hpos | rfl | hneg
    · have hev : v =ᶠ[𝓝 s] fun t ↦ (x t).2 := by
        filter_upwards [Ioi_mem_nhds hpos] with t ht
        exact ite_eq_left ht.le
      have hd : HasDerivAt (fun t ↦ (x t).2) ((powerPhaseField α (x s)).2) s :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp s (hx_dpos s hpos hs)
      have hpair_eq : (maxPowerSol α r₀ s, v s) = x s := by
        ext
        · dsimp [maxPowerSol]; rw [abs_of_pos hpos]
        · exact ite_eq_left hpos.le
      rw [hpair_eq]
      exact hd.congr_of_eventuallyEq hev
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      have hval0 : (powerPhaseField α (maxPowerSol α r₀ 0, v 0)).2 =
          (powerPhaseField α (r₀, 0)).2 := by
        rw [maxPowerSol_zero, hv0]
      rw [hval0]
      refine HasDerivWithinAt.union ?_ ?_
      · have heq : EqOn v (fun t ↦ -(x (-t)).2) (Iic 0) := fun t ht ↦ by
          rcases eq_or_lt_of_le ht with rfl | hlt
          · simp [hv0, hx0_2]
          · exact ite_eq_right (not_le.mpr hlt)
        have hmaps : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici 0) := fun t ht ↦ neg_nonneg.mpr ht
        have hd_right : HasDerivWithinAt (fun t ↦ (x t).2) ((powerPhaseField α (r₀, 0)).2)
            (Ici 0) 0 := by
          have h1 : HasDerivWithinAt (fun t ↦ (x t).2) ((powerPhaseField α (x 0)).2) (Ici 0) 0 :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
              (hx_d0 0 le_rfl hdom0)
          dsimp [x] at h1
          rwa [hx0] at h1
        have hd_comp : HasDerivWithinAt (fun t ↦ -(x (-t)).2)
            ((powerPhaseField α (r₀, 0)).2) (Iic 0) 0 := by
          have hd0 : HasDerivWithinAt (fun t ↦ (x t).2) ((powerPhaseField α (r₀, 0)).2)
              (Ici 0) (-0) := by rwa [neg_zero]
          exact ((hd0.comp (0 : ℝ) (hasDerivAt_id 0).neg.hasDerivWithinAt hmaps).neg).congr_deriv
            (by ring)
        exact hd_comp.congr heq (by simp [hv0, hx0_2])
      · have heq : EqOn v (fun t ↦ (x t).2) (Ici 0) := fun t ht ↦ ite_eq_left ht
        have hd_right : HasDerivWithinAt (fun t ↦ (x t).2) ((powerPhaseField α (r₀, 0)).2)
            (Ici 0) 0 := by
          have h1 : HasDerivWithinAt (fun t ↦ (x t).2) ((powerPhaseField α (x 0)).2) (Ici 0) 0 :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0
              (hx_d0 0 le_rfl hdom0)
          dsimp [x] at h1
          rwa [hx0] at h1
        exact hd_right.congr heq (by simp [hv0, hx0_2])
    · have hev : v =ᶠ[𝓝 s] fun t ↦ -(x (-t)).2 := by
        filter_upwards [Iio_mem_nhds hneg] with t ht
        exact ite_eq_right (not_le.mpr ht)
      have hns_dom : -s ∈ maxPowerDomain α r₀ := (neg_mem_maxPowerDomain_iff α r₀ s).mpr hs
      have hd_x : HasDerivAt (fun t ↦ (x t).2) ((powerPhaseField α (x (-s))).2) (-s) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (-s)
          (hx_dpos (-s) (neg_pos.mpr hneg) hns_dom)
      have hd : HasDerivAt (fun t ↦ -(x (-t)).2) ((powerPhaseField α (x (-s))).2) s :=
        ((hd_x.comp s (hasDerivAt_id s).neg).neg).congr_deriv (by ring)
      have hfield_eq : (powerPhaseField α (maxPowerSol α r₀ s, v s)).2 =
          (powerPhaseField α (x (-s))).2 := by
        have hr_eq : maxPowerSol α r₀ s = (x (-s)).1 := by
          dsimp [maxPowerSol]; rw [abs_of_neg hneg]
        have hv_eq : v s = -(x (-s)).2 := ite_eq_right (not_le.mpr hneg)
        simp [powerPhaseField_snd, hr_eq, hv_eq]
      rw [hfield_eq]
      exact hd.congr_of_eventuallyEq hev
  exact ⟨hmem_phase, hdr, hdv⟩

/-- **Canonical maximal IVP theorem**: for every `α : ℝ` and `r₀ : ℝ` with `0 < r₀` and `r₀ ≠ 1`,
`maxPowerSol α r₀` solves `IsPowerCatenaryIVP α r₀ (maxPowerDomain α r₀) (maxPowerSol α r₀)`. -/
theorem isPowerCatenaryIVP_maxPowerSol {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    IsPowerCatenaryIVP α r₀ (maxPowerDomain α r₀) (maxPowerSol α r₀) := by
  let D := maxPowerDomain α r₀
  have hD_open : IsOpen D := isOpen_maxPowerDomain α r₀
  obtain ⟨hphase, hdr, hdv⟩ := hasDerivAt_maxPowerSol_and_vel (α := α) hr0 hr1
  set v : ℝ → ℝ := fun s ↦
    if 0 ≤ s then (forwardPowerPhaseCurve α r₀ s).2 else -(forwardPowerPhaseCurve α r₀ (-s)).2
  have hderiv_eq : EqOn (deriv (maxPowerSol α r₀)) v D :=
    fun s hs ↦ (hdr s hs).deriv
  have hd2_eq : ∀ s ∈ D,
      deriv (deriv (maxPowerSol α r₀)) s =
        (powerPhaseField α (maxPowerSol α r₀ s, v s)).2 := fun s hs ↦ by
    have hev : deriv (maxPowerSol α r₀) =ᶠ[𝓝 s] v :=
      Filter.eventually_of_mem (hD_open.mem_nhds hs) fun t ht ↦ hderiv_eq ht
    exact ((hdv s hs).congr_of_eventuallyEq hev).deriv
  have hr_cont : ContinuousOn (maxPowerSol α r₀) D :=
    fun s hs ↦ (hdr s hs).continuousAt.continuousWithinAt
  have hv_cont : ContinuousOn v D :=
    fun s hs ↦ (hdv s hs).continuousAt.continuousWithinAt
  have hdv_cont : ContinuousOn (deriv v) D := by
    have hcomp : ContinuousOn
        (fun s ↦ (powerPhaseField α (maxPowerSol α r₀ s, v s)).2) D :=
      continuous_snd.comp_continuousOn <|
        (contDiffOn_powerPhaseField (α := α) 0).continuousOn.comp
          (hr_cont.prodMk hv_cont) hphase
    exact hcomp.congr fun s hs ↦ (hdv s hs).deriv
  have hv_c1 : ContDiffOn ℝ 1 v D := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hD_open]
    exact ⟨fun s hs ↦ (hdv s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, contDiffOn_zero.mpr hdv_cont⟩
  have hderiv_c1 : ContDiffOn ℝ 1 (deriv (maxPowerSol α r₀)) D :=
    hv_c1.congr hderiv_eq
  have hr_c2 : ContDiffOn ℝ 2 (maxPowerSol α r₀) D := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hD_open]
    exact ⟨fun s hs ↦ (hdr s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, hderiv_c1⟩
  have h0D : (0 : ℝ) ∈ D := zero_mem_maxPowerDomain hr0 hr1
  have hx0 := (forwardPowerPhaseCurve_spec (α := α) hr0 hr1).1
  have hv0 : v 0 = 0 := by simp [v, congrArg Prod.snd hx0]
  refine (isPowerCatenaryIVP_iff).mpr
    ⟨h0D, (isPowerCatenaryODE_iff).mpr ⟨hr_c2, fun s hs ↦ ?_⟩, maxPowerSol_zero α r₀,
      by rw [hderiv_eq h0D, hv0], fun s hs ↦ by
        have hp := hphase s hs
        rw [mem_phaseDomain_iff] at hp
        exact hp⟩
  rw [hd2_eq s hs, hderiv_eq hs, powerPhaseField_snd]
  have hp := hphase s hs
  rw [mem_phaseDomain_iff] at hp
  obtain ⟨hrs0, hrs1⟩ := hp
  have hr_ne : maxPowerSol α r₀ s ≠ 0 := hrs0.ne'
  have hsub_ne : maxPowerSol α r₀ s - 1 ≠ 0 := sub_ne_zero.mpr hrs1
  field_simp [hr_ne, hsub_ne]
  ring

/-- For `0 < r₀` and `r₀ ≠ 1`, `maxCatenarySol r₀` solves
`IsCatenaryIVP r₀ (maxCatenaryDomain r₀) (maxCatenarySol r₀)`. -/
theorem isCatenaryIVP_maxCatenarySol {r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) :
    IsCatenaryIVP r₀ (maxCatenaryDomain r₀) (maxCatenarySol r₀) :=
  isPowerCatenaryIVP_one_iff.mp (isPowerCatenaryIVP_maxPowerSol hr0 hr1)

/-- **Universal maximality of `maxPowerSol`**: for any open preconnected set `I` and any solution
`r` of `IsPowerCatenaryIVP α r₀ I r` (`0 < r₀`, `r₀ ≠ 1`), we have `I ⊆ maxPowerDomain α r₀` and
`Set.EqOn r (maxPowerSol α r₀) I`. -/
theorem subset_and_eqOn_maxPowerSol_of_isPowerCatenaryIVP {α r₀ : ℝ} {I : Set ℝ} {r : ℝ → ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1)
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I)
    (hivp : IsPowerCatenaryIVP α r₀ I r) :
    I ⊆ maxPowerDomain α r₀ ∧ EqOn r (maxPowerSol α r₀) I := by
  have hsub : I ⊆ maxPowerDomain α r₀ := by
    intro s hs
    rw [mem_maxPowerDomain_iff_abs]
    by_cases hg : IsGlobalPowerIVP α r₀
    · exact Or.inl hg
    · right
      have hS_eq := (maxPowerHalfSpan_pos_of_not_isGlobalPowerIVP hr0 hr1 hg).2
      rcases le_total 0 s with hs0 | hs0
      · rw [abs_of_nonneg hs0]
        have hsol := isLocalForwardODESol_of_ivp_nonneg hI_open hI_conn hivp hs hs0
        have hmem : s ∈ ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0) :=
          ⟨fun t ↦ (r t, deriv r t), hsol⟩
        rw [hS_eq] at hmem
        exact hmem.2
      · rw [abs_of_nonpos hs0]
        set J : Set ℝ := {t : ℝ | -t ∈ I}
        have hJ_open : IsOpen J := hI_open.preimage continuous_neg
        have hJ_conn : IsPreconnected J := by
          rw [isPreconnected_iff_ordConnected]
          exact ⟨fun x hx y hy z hz ↦
            hI_conn.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
        have hsol := isLocalForwardODESol_of_ivp_nonneg hJ_open hJ_conn
          (isPowerCatenaryIVP_neg hI_open hivp) (s := -s) (by simpa [J] using hs)
          (neg_nonneg.mpr hs0)
        have hmem : -s ∈ ODE.forwardExistenceSet (powerPhaseField α) phaseDomain (r₀, 0) :=
          ⟨_, hsol⟩
        rw [hS_eq] at hmem
        exact hmem.2
  have hivp0 := hivp
  have hivp_max := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1
  rw [isPowerCatenaryIVP_iff] at hivp hivp_max
  obtain ⟨h0I, _, _, _, _⟩ := hivp
  obtain ⟨_, hode_max, hr0_max, hdr0_max, hdom_max⟩ := hivp_max
  rw [isPowerCatenaryODE_iff] at hode_max
  have hivp_rest : IsPowerCatenaryIVP α r₀ I (maxPowerSol α r₀) :=
    (isPowerCatenaryIVP_iff).mpr
      ⟨h0I, (isPowerCatenaryODE_iff).mpr
          ⟨hode_max.1.mono hsub, fun s hs ↦ hode_max.2 s (hsub hs)⟩,
        hr0_max, hdr0_max, fun s hs ↦ hdom_max s (hsub hs)⟩
  exact ⟨hsub, eqOn_of_isPowerCatenaryIVP hI_open hI_conn hivp0 hivp_rest⟩

/-- **Interior-component preservation**: if `0 < r₀` and `r₀ < 1`, then
`0 < maxPowerSol α r₀ s ∧ maxPowerSol α r₀ s < 1` for every `s ∈ maxPowerDomain α r₀`. -/
theorem maxPowerSol_mem_Ioo_zero_one {α r₀ : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    0 < maxPowerSol α r₀ s ∧ maxPowerSol α r₀ s < 1 := by
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne
  rw [isPowerCatenaryIVP_iff] at hivp
  obtain ⟨_, hode, _, _, hdom⟩ := hivp
  rw [isPowerCatenaryODE_iff] at hode
  refine ⟨(hdom s hs).1, ?_⟩
  by_contra hge
  push Not at hge
  have hgt : 1 < maxPowerSol α r₀ s := lt_of_le_of_ne hge (hdom s hs).2.symm
  have h0D : (0 : ℝ) ∈ maxPowerDomain α r₀ := zero_mem_maxPowerDomain hr0 hr1.ne
  have hcont : ContinuousOn (maxPowerSol α r₀) (uIcc 0 s) :=
    hode.1.continuousOn.mono
      ((isPreconnected_maxPowerDomain α r₀).ordConnected.uIcc_subset h0D hs)
  have hivt := intermediate_value_uIcc hcont
  have h1_mem : (1 : ℝ) ∈ uIcc (maxPowerSol α r₀ 0) (maxPowerSol α r₀ s) := by
    rw [maxPowerSol_zero, uIcc_of_le (hr1.le.trans hgt.le)]
    exact ⟨hr1.le, hgt.le⟩
  obtain ⟨t, ht_uIcc, ht1⟩ := hivt h1_mem
  have htD : t ∈ maxPowerDomain α r₀ :=
    (isPreconnected_maxPowerDomain α r₀).ordConnected.uIcc_subset h0D hs ht_uIcc
  exact (hdom t htD).2 ht1

/-- **Exterior-component preservation**: if `1 < r₀`, then `1 < maxPowerSol α r₀ s` for every
`s ∈ maxPowerDomain α r₀`. -/
theorem one_lt_maxPowerSol {α r₀ : ℝ} (hr1 : 1 < r₀)
    {s : ℝ} (hs : s ∈ maxPowerDomain α r₀) :
    1 < maxPowerSol α r₀ s := by
  have hr0 : 0 < r₀ := zero_lt_one.trans hr1
  have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1.ne'
  rw [isPowerCatenaryIVP_iff] at hivp
  obtain ⟨_, hode, _, _, hdom⟩ := hivp
  rw [isPowerCatenaryODE_iff] at hode
  by_contra hle
  push Not at hle
  have hlt : maxPowerSol α r₀ s < 1 := lt_of_le_of_ne hle (hdom s hs).2
  have h0D : (0 : ℝ) ∈ maxPowerDomain α r₀ := zero_mem_maxPowerDomain hr0 hr1.ne'
  have hcont : ContinuousOn (maxPowerSol α r₀) (uIcc 0 s) :=
    hode.1.continuousOn.mono
      ((isPreconnected_maxPowerDomain α r₀).ordConnected.uIcc_subset h0D hs)
  have hivt := intermediate_value_uIcc hcont
  have h1_mem : (1 : ℝ) ∈ uIcc (maxPowerSol α r₀ 0) (maxPowerSol α r₀ s) := by
    rw [maxPowerSol_zero, uIcc_of_ge (hlt.le.trans hr1.le)]
    exact ⟨hlt.le, hr1.le⟩
  obtain ⟨t, ht_uIcc, ht1⟩ := hivt h1_mem
  have htD : t ∈ maxPowerDomain α r₀ :=
    (isPreconnected_maxPowerDomain α r₀).ordConnected.uIcc_subset h0D hs ht_uIcc
  exact (hdom t htD).2 ht1

/-- **Compact-exit theorem for `maxPowerSol`**: if `0 < r₀`, `r₀ ≠ 1`, and
`¬ IsGlobalPowerIVP α r₀`, then `0 < maxPowerHalfSpan α r₀`,
`maxPowerDomain α r₀ = (-maxPowerHalfSpan α r₀, maxPowerHalfSpan α r₀)`, and for every compact
`K ⊆ phaseDomain`, `(maxPowerSol α r₀ s, deriv (maxPowerSol α r₀) s) ∉ K` eventually as
`s → (maxPowerHalfSpan α r₀)⁻`. -/
theorem eventually_not_mem_compact_maxPowerSol {α r₀ : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (hng : ¬ IsGlobalPowerIVP α r₀) :
    0 < maxPowerHalfSpan α r₀ ∧
      maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ phaseDomain →
        ∀ᶠ s in 𝓝[<] (maxPowerHalfSpan α r₀),
          (maxPowerSol α r₀ s, deriv (maxPowerSol α r₀) s) ∉ K := by
  have hcond : 0 < r₀ ∧ r₀ ≠ 1 := ⟨hr0, hr1⟩
  have hex := exists_forward_power_phase_trajectory (α := α) hr0 hr1
  rw [ite_eq_right hng] at hex
  have hT_pos : 0 < maxPowerHalfSpan α r₀ := hex.1
  have hdom_eq : maxPowerDomain α r₀ = Ioo (-maxPowerHalfSpan α r₀) (maxPowerHalfSpan α r₀) :=
    maxPowerDomain_eq_Ioo hng
  refine ⟨hT_pos, hdom_eq, fun K hK hK_sub ↦ ?_⟩
  have hspec := Classical.choose_spec hex.2.2
  have hx_eq : forwardPowerPhaseCurve α r₀ = Classical.choose hex.2.2 := by
    dsimp [forwardPowerPhaseCurve]
    rw [dite_eq_left hcond, dite_eq_right hng]
  obtain ⟨t₀, ht₀, hout⟩ := hspec.2.2 K hK hK_sub
  obtain ⟨_, hdr, _⟩ := hasDerivAt_maxPowerSol_and_vel (α := α) hr0 hr1
  filter_upwards [Ioo_mem_nhdsLT (max_lt hT_pos ht₀.2)] with s hs
  have hs_pos : 0 < s := (le_max_left 0 t₀).trans_lt hs.1
  have hs_dom : s ∈ maxPowerDomain α r₀ := by
    rw [hdom_eq]
    exact ⟨(neg_neg_of_pos hT_pos).trans hs_pos, hs.2⟩
  have hpair_eq : (maxPowerSol α r₀ s, deriv (maxPowerSol α r₀) s) =
      Classical.choose hex.2.2 s := by
    have hd := (hdr s hs_dom).deriv
    dsimp only at hd
    ext
    · dsimp [maxPowerSol]; rw [abs_of_pos hs_pos, hx_eq]
    · rw [hd, ite_eq_left hs_pos.le, hx_eq]
  rw [hpair_eq]
  exact hout s ⟨(le_max_right 0 t₀).trans hs.1.le, hs.2⟩

/-- **Global existence criterion from compact phase bounds**: if `0 < r₀`, `r₀ ≠ 1`, and there
exist `a > 0`, `b`, `M` with `1 ∉ [a, b]` such that every solution of `IsPowerCatenaryIVP α r₀ I r`
on an open preconnected set `I` satisfies `r s ∈ [a, b]` and `|deriv r s| ≤ M` on `I`, then
`IsGlobalPowerIVP α r₀` holds and `maxPowerDomain α r₀ = Set.univ`. -/
theorem isGlobalPowerIVP_of_compact_bounds {α r₀ a b M : ℝ}
    (hr0 : 0 < r₀) (hr1 : r₀ ≠ 1) (ha : 0 < a) (h1_not : (1 : ℝ) ∉ Icc a b)
    (hbound : ∀ (I : Set ℝ) (r : ℝ → ℝ), IsOpen I → IsPreconnected I →
      IsPowerCatenaryIVP α r₀ I r → ∀ s ∈ I, r s ∈ Icc a b ∧ |deriv r s| ≤ M) :
    IsGlobalPowerIVP α r₀ ∧ maxPowerDomain α r₀ = Set.univ := by
  have hg : IsGlobalPowerIVP α r₀ := by
    by_contra hng
    obtain ⟨hT_pos, hdom_eq, hexit⟩ := eventually_not_mem_compact_maxPowerSol hr0 hr1 hng
    let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-M) M
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_sub : K ⊆ phaseDomain := by
      rintro ⟨u, v⟩ ⟨hu, _⟩
      rw [mem_phaseDomain_iff]
      exact ⟨lt_of_lt_of_le ha hu.1, fun hu1 ↦ h1_not (hu1 ▸ hu)⟩
    have hev := hexit K hK_comp hK_sub
    have hivp := isPowerCatenaryIVP_maxPowerSol (α := α) hr0 hr1
    have hmem_ev : ∀ᶠ s in 𝓝[<] (maxPowerHalfSpan α r₀),
        (maxPowerSol α r₀ s, deriv (maxPowerSol α r₀) s) ∈ K := by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with s hs
      have hs_dom : s ∈ maxPowerDomain α r₀ := by
        rw [hdom_eq]
        exact ⟨by linarith [hs.1], hs.2⟩
      obtain ⟨h1, h2⟩ := hbound (maxPowerDomain α r₀) (maxPowerSol α r₀)
        (isOpen_maxPowerDomain α r₀) (isPreconnected_maxPowerDomain α r₀) hivp s hs_dom
      exact ⟨h1, abs_le.mp h2⟩
    have hbot : ∀ᶠ _ : ℝ in 𝓝[<] (maxPowerHalfSpan α r₀), False :=
      hev.and hmem_ev |>.mono fun _ ⟨h1, h2⟩ ↦ h1 h2
    have hne : (𝓝[<] (maxPowerHalfSpan α r₀)).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, hT_pos⟩
    exact hne.ne (Filter.empty_mem_iff_bot.mp hbot)
  exact ⟨hg, maxPowerDomain_eq_univ hg⟩

end Papers.arxiv_2405_12947
