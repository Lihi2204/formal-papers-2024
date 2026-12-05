/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janina Tikko, "Introduction: Swarm-based
   gradient descent for non convex optimization", arXiv:2404.00005,
   https://arxiv.org/abs/2404.00005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00005.Algorithm

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SBGD Implementation Bounds, Tolerance Operators, and Step-Size Lower Bound

Formalization of the active-agent elimination bounds and tolerance-factor operators from
Section 4, together with the backtracking step-size lower
bound and per-agent sufficient decrease (`\eqref{eg:5.1.3}`,
`\eqref{eg:descentproperty}`) from Section 5.1.

## Main declarations

* `activeAgents_massUpdate_subset`, `card_activeAgents_massUpdate_lt`: active-agent shrinkage and
  strict elimination of the worst agent under `massUpdate`.
* `defaultTolm`, `defaultTolmerge`, `defaultTolres`, `pruneSmallMass`, `mergeCloseAgents`,
  `IsWithinResidualTol`: tolerance-based mass pruning (`tolm`), proximity merging (`tolmerge`),
  and residual stopping (`tolres`).
* `armijo_of_hasLipschitzGrad_of_le`, `exists_armijo_of_hasLipschitzGrad`: quadratic smoothness
  guarantee for Armijo sufficient decrease.
* `backtrackingStepSize_ge_of_hasLipschitzGrad`, `backtrackingStepSize_defaultInit_ge`,
  `backtrackingStepSize_defaultInit_armijo`: lower bound on backtracking step size and Armijo
  descent for `L`-smooth objectives.
* `sbgdStep_agent_descent`, `sbgdStep_apply_le`: one-step objective decrease for every agent in
  `sbgdStep`.

## Source correspondence

From `Thesis.tex` (`arXiv:2404.00005`), Sections 4 and 5.1:

* Section 4.1–4.3 (`\label{alg:backtracking}`, eq. (4.1)):
  `activeAgents_massUpdate_subset`, `card_activeAgents_massUpdate_lt`, `defaultTolm`,
  `defaultTolmerge`, `defaultTolres`, `pruneSmallMass`, `mergeCloseAgents`,
  `isSimplexMass_mergeCloseAgents`, `IsWithinResidualTol`.
* Section 5.1 (`\label{lemma1}`, `\eqref{eg:lipbound}`, `\eqref{eg:5.1.3}`) and Section 5.2
  (`\eqref{eg:descentproperty}`): `armijo_of_hasLipschitzGrad_of_le`,
  `backtrackingStepSize_ge_of_hasLipschitzGrad`, `backtrackingStepSize_defaultInit_ge`,
  `backtrackingStepSize_defaultInit_armijo`, `sbgdStep_agent_descent`, `sbgdStep_apply_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00005

open Filter Finset

section ActiveAgents

variable {E : Type*} {ι : Type*} [Fintype ι]

/-- Under `massUpdate`, the active set is a subset of the previous active set whenever the
chosen minimizer is active (no inactive agent becomes active). -/
theorem activeAgents_massUpdate_subset [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (p : ℝ) (iStar : ι) (hiStar : 0 < m iStar) :
    activeAgents (massUpdate F x m hne p iStar) ⊆ activeAgents m := by
  intro i hi
  rw [mem_activeAgents] at hi ⊢
  by_cases hidx : i = iStar
  · exact hidx ▸ hiStar
  · by_contra hle
    have hnonpos : m i ≤ 0 := not_lt.1 hle
    rw [massUpdate_ne_of_nonpos F x m hne p hidx hnonpos] at hi
    exact lt_irrefl 0 hi

/-- Active-agent count never increases under `massUpdate`. -/
theorem card_activeAgents_massUpdate_le [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (p : ℝ) (iStar : ι) (hiStar : 0 < m iStar) :
    (activeAgents (massUpdate F x m hne p iStar)).card ≤ (activeAgents m).card :=
  Finset.card_le_card (activeAgents_massUpdate_subset F x m hne p iStar hiStar)

/-- When `fMin < fMax` and an active non-minimizer `iMax ≠ iStar` attains `fMax`, the active-agent
count strictly decreases by at least `1` under `massUpdate`. -/
theorem card_activeAgents_massUpdate_lt [DecidableEq ι] (F : E → ℝ) (x : ι → E) (m : ι → ℝ)
    (hne : (activeAgents m).Nonempty) (hlt : fMin F x m hne < fMax F x m hne) (p : ℝ) (iStar : ι)
    (hiStar : 0 < m iStar) {iMax : ι} (hiMax_pos : 0 < m iMax) (hne_idx : iMax ≠ iStar)
    (hmax : F (x iMax) = fMax F x m hne) :
    (activeAgents (massUpdate F x m hne p iStar)).card < (activeAgents m).card := by
  refine Finset.card_lt_card ⟨activeAgents_massUpdate_subset F x m hne p iStar hiStar, ?_⟩
  intro hsub
  have hmem : iMax ∈ activeAgents (massUpdate F x m hne p iStar) :=
    hsub (mem_activeAgents.2 hiMax_pos)
  rw [mem_activeAgents, massUpdate_max_eq_zero F x m hne hlt p iStar hne_idx hmax] at hmem
  exact lt_irrefl 0 hmem

end ActiveAgents

section Tolerances

/-- Default mass-pruning threshold `tolm = 10⁻⁴` from Section 4.3 (eq. (4.1)). -/
def defaultTolm : ℝ :=
  1e-4

/-- Positivity of `defaultTolm`. -/
theorem defaultTolm_pos : 0 < defaultTolm := by
  unfold defaultTolm
  norm_num

/-- Default spatial proximity merging radius `tolmerge = 10⁻³` from Section 4.3 (eq. (4.1)). -/
def defaultTolmerge : ℝ :=
  1e-3

/-- Positivity of `defaultTolmerge`. -/
theorem defaultTolmerge_pos : 0 < defaultTolmerge := by
  unfold defaultTolmerge
  norm_num

/-- Default minimizer residual stopping tolerance `tolres = 10⁻⁴` from Section 4.3 (eq. (4.1)). -/
def defaultTolres : ℝ :=
  1e-4

/-- Positivity of `defaultTolres`. -/
theorem defaultTolres_pos : 0 < defaultTolres := by
  unfold defaultTolres
  norm_num

/-- Algorithm 4.3 mass pruning: non-minimizer agents with `m i < (1 / activeCount) * tolm` are
eliminated (`mass = 0`). -/
def pruneSmallMass {ι : Type*} [DecidableEq ι] (m : ι → ℝ) (iStar : ι) (activeCount : ℕ)
    (tolm : ℝ) : ι → ℝ :=
  fun i ↦
    if i = iStar then m iStar
    else if m i < (1 / (activeCount : ℝ)) * tolm then 0
    else m i

/-- Defining formula for `pruneSmallMass`. -/
theorem pruneSmallMass_def {ι : Type*} [DecidableEq ι] (m : ι → ℝ) (iStar : ι)
    (activeCount : ℕ) (tolm : ℝ) (i : ι) :
    pruneSmallMass m iStar activeCount tolm i =
      if i = iStar then m iStar
      else if m i < (1 / (activeCount : ℝ)) * tolm then 0
      else m i := by
  unfold pruneSmallMass
  rfl

/-- `pruneSmallMass` preserves nonnegativity of masses. -/
theorem pruneSmallMass_nonneg {ι : Type*} [DecidableEq ι] {m : ι → ℝ} (hm : ∀ i : ι, 0 ≤ m i)
    (iStar : ι) (activeCount : ℕ) (tolm : ℝ) :
    ∀ i : ι, 0 ≤ pruneSmallMass m iStar activeCount tolm i := by
  intro i
  unfold pruneSmallMass
  split_ifs with h1 h2
  · exact hm iStar
  · exact (le_rfl : (0 : ℝ) ≤ 0)
  · exact hm i

/-- `pruneSmallMass` never increases any agent's mass. -/
theorem pruneSmallMass_le {ι : Type*} [DecidableEq ι] {m : ι → ℝ} (hm : ∀ i : ι, 0 ≤ m i)
    (iStar : ι) (activeCount : ℕ) (tolm : ℝ) (i : ι) :
    pruneSmallMass m iStar activeCount tolm i ≤ m i := by
  unfold pruneSmallMass
  split_ifs with h1 h2
  · rw [h1]
  · exact hm i
  · exact le_rfl

section ProximityAndResidual

variable {E : Type*} {ι : Type*} [Fintype ι] [PseudoMetricSpace E] [DecidableEq ι] [LinearOrder ι]

/-- Canonical representative index in `ι` of the cluster of agents within distance `< tolmerge`
of agent `i`. -/
def mergeClusterRep (x : ι → E) (tolmerge : ℝ) (i : ι) : ι :=
  if h : ∃ j : ι, dist (x i) (x j) < tolmerge then
    (Finset.univ.filter (fun j ↦ dist (x i) (x j) < tolmerge)).min'
      (by
        obtain ⟨j, hj⟩ := h
        exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩)
  else i

/-- Algorithm 4.3 proximity mass merge: each agent transfers its mass to its canonical cluster
representative `mergeClusterRep x tolmerge i`. -/
def mergeCloseAgents (x : ι → E) (m : ι → ℝ) (tolmerge : ℝ) : ι → ℝ :=
  fun r ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ mergeClusterRep x tolmerge i = r), m i

/-- Defining formula for `mergeCloseAgents`. -/
theorem mergeCloseAgents_def (x : ι → E) (m : ι → ℝ) (tolmerge : ℝ) (r : ι) :
    mergeCloseAgents x m tolmerge r =
      ∑ i ∈ Finset.univ.filter (fun i ↦ mergeClusterRep x tolmerge i = r), m i := by
  unfold mergeCloseAgents
  rfl

/-- Proximity merging conserves total swarm mass identically. -/
theorem sum_mergeCloseAgents (x : ι → E) (m : ι → ℝ) (tolmerge : ℝ) :
    ∑ r : ι, mergeCloseAgents x m tolmerge r = ∑ i : ι, m i := by
  unfold mergeCloseAgents
  exact Finset.sum_fiberwise_of_maps_to (g := mergeClusterRep x tolmerge)
    (fun _ _ ↦ Finset.mem_univ _) m

/-- Proximity merging maps probability-simplex masses to probability-simplex masses. -/
theorem isSimplexMass_mergeCloseAgents (x : ι → E) {m : ι → ℝ} (hm : IsSimplexMass m)
    (tolmerge : ℝ) : IsSimplexMass (mergeCloseAgents x m tolmerge) := by
  rw [isSimplexMass_iff] at hm ⊢
  refine ⟨fun r ↦ Finset.sum_nonneg fun i _ ↦ hm.1 i, ?_⟩
  exact (sum_mergeCloseAgents x m tolmerge).trans hm.2

/-- Algorithm 4.3 residual stopping criterion `dist xNext xCurr < tolres`. -/
def IsWithinResidualTol (xCurr xNext : E) (tolres : ℝ) : Prop :=
  dist xNext xCurr < tolres

/-- Defining characterization of `IsWithinResidualTol`. -/
theorem isWithinResidualTol_def (xCurr xNext : E) (tolres : ℝ) :
    IsWithinResidualTol xCurr xNext tolres = (dist xNext xCurr < tolres) := by
  unfold IsWithinResidualTol
  rfl

/-- Unfolding characterization of `IsWithinResidualTol`. -/
@[simp, grind =]
theorem isWithinResidualTol_iff {xCurr xNext : E} {tolres : ℝ} :
    IsWithinResidualTol xCurr xNext tolres ↔ dist xNext xCurr < tolres := by
  unfold IsWithinResidualTol
  rfl

end ProximityAndResidual

end Tolerances

section StepSizeLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Quadratic smoothness guarantee for Armijo descent:** if `F` has `L`-Lipschitz gradient `g`
(`0 < L`) and `0 ≤ h ≤ (2 / L) * (1 - c)`, then `h` satisfies the Armijo sufficient decrease
condition `IsArmijoStep F g c x h`. -/
theorem armijo_of_hasLipschitzGrad_of_le {L c h : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hh0 : 0 ≤ h)
    (hh : h ≤ (2 / L) * (1 - c)) (x : E) :
    IsArmijoStep F g c x h := by
  rw [isArmijoStep_iff]
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - h • g x)
  have hsub : x - h • g x - x = (-h) • g x := by
    rw [neg_smul]
    abel
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg hh0] at hquad
  have hL_ne : L ≠ 0 := hL.ne'
  have hLh : L * h ≤ 2 * (1 - c) := by
    have hmul := mul_le_mul_of_nonneg_left hh hL.le
    have hsimp : L * ((2 / L) * (1 - c)) = 2 * (1 - c) := by
      field_simp [hL_ne]
    linarith
  have hcoeff : c * h ≤ h - L / 2 * h ^ 2 := by
    have hquad_h : L / 2 * h ^ 2 ≤ (1 - c) * h := by nlinarith
    linarith
  have hnorm_nonneg : 0 ≤ ‖g x‖ ^ 2 := sq_nonneg _
  have hmul_norm : c * h * ‖g x‖ ^ 2 ≤ (h - L / 2 * h ^ 2) * ‖g x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcoeff hnorm_nonneg
  linarith

/-- For any `L`-smooth objective (`0 < L`), `0 < γ < 1`, `c < 1`, and `0 < h₀`, there exists a
nonnegative integer `k : ℕ` such that `h₀ * γ ^ k` satisfies `IsArmijoStep`. -/
theorem exists_armijo_of_hasLipschitzGrad {L h₀ γ c : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hh₀ : 0 < h₀) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hc1 : c < 1) (x : E) :
    ∃ k : ℕ, IsArmijoStep F g c x (h₀ * γ ^ k) := by
  have hthr : 0 < (2 / L) * (1 - c) := mul_pos (div_pos two_pos hL) (sub_pos.2 hc1)
  have htend : Tendsto (fun k : ℕ ↦ h₀ * γ ^ k) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).const_mul h₀
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 htend).2 _ hthr)
  refine ⟨N, armijo_of_hasLipschitzGrad_of_le hsmooth hL ?_ (hN N le_rfl).le x⟩
  exact mul_nonneg hh₀.le (pow_nonneg hγ0.le N)

/-- **Lemma 5.1, general form:** if `F` has `L`-Lipschitz gradient `g` (`0 < L`),
`0 < γ < 1`, `c < 1`, and the initial step satisfies `(2 / L) * (1 - c) ≤ h₀`, then the
backtracking step size satisfies `(2 / L) * γ * (1 - c) ≤ backtrackingStepSize F g h₀ γ c x`. -/
theorem backtrackingStepSize_ge_of_hasLipschitzGrad {L h₀ γ c : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc1 : c < 1) (hh₀ : (2 / L) * (1 - c) ≤ h₀) (x : E) :
    (2 / L) * γ * (1 - c) ≤ backtrackingStepSize F g h₀ γ c x := by
  have hthr : 0 < (2 / L) * (1 - c) := mul_pos (div_pos two_pos hL) (sub_pos.2 hc1)
  rcases Nat.eq_zero_or_pos (backtrackStepCount F g h₀ γ c x) with hk0 | hk_pos
  · rw [backtrackingStepSize_def, hk0, pow_zero, mul_one]
    have hle : (2 / L) * γ * (1 - c) ≤ (2 / L) * (1 - c) := by
      have : (2 / L) * (1 - c) * γ ≤ (2 / L) * (1 - c) * 1 :=
        mul_le_mul_of_nonneg_left hγ1.le hthr.le
      linarith
    exact hle.trans hh₀
  · have hnot := backtrackingStepSize_prev_not_armijo hγ0.ne' hk_pos
    have hdiv_nonneg : 0 ≤ backtrackingStepSize F g h₀ γ c x / γ :=
      div_nonneg (backtrackingStepSize_pos F g (hthr.trans_le hh₀) hγ0 c x).le hγ0.le
    have hgt : (2 / L) * (1 - c) < backtrackingStepSize F g h₀ γ c x / γ := by
      by_contra hle
      exact hnot (armijo_of_hasLipschitzGrad_of_le hsmooth hL hdiv_nonneg (not_lt.1 hle) x)
    have hmul := (lt_div_iff₀ hγ0).1 hgt
    linarith [hmul.le]

/-- **Lemma 5.1, SBGD specialization:** starting from
`h₀ = defaultInitStep L lam q mTilde` with `c = lam * stepModulation q mTilde`, the backtracking
step size satisfies
`h_i^n ≥ (2 / L) * γ * (1 - lam * ψ_q(m̃_i^{n+1}))`. -/
theorem backtrackingStepSize_defaultInit_ge {L γ lam q mTilde : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hq : 0 ≤ q) (hm0 : 0 ≤ mTilde) (hm1 : mTilde ≤ 1)
    (x : E) :
    (2 / L) * γ * (1 - lam * stepModulation q mTilde) ≤
      backtrackingStepSize F g (defaultInitStep L lam q mTilde) γ
        (lam * stepModulation q mTilde) x := by
  have hpsi0 : 0 ≤ stepModulation q mTilde := stepModulation_nonneg hm0
  have hpsi1 : stepModulation q mTilde ≤ 1 := stepModulation_le_one hq hm0 hm1
  have hc1 : lam * stepModulation q mTilde < 1 := by nlinarith
  exact backtrackingStepSize_ge_of_hasLipschitzGrad hsmooth hL hγ0 hγ1 hc1
    (le_of_eq (defaultInitStep_def L lam q mTilde).symm) x

/-- **Armijo descent (`\eqref{eg:5.1.3}`):** for `L`-smooth `F`, the backtracking step from
`defaultInitStep L lam q mTilde` always satisfies `IsArmijoStep`. -/
theorem backtrackingStepSize_defaultInit_armijo {L γ lam q mTilde : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hq : 0 ≤ q) (hm0 : 0 ≤ mTilde) (hm1 : mTilde ≤ 1)
    (x : E) :
    IsArmijoStep F g (lam * stepModulation q mTilde) x
      (backtrackingStepSize F g (defaultInitStep L lam q mTilde) γ
        (lam * stepModulation q mTilde) x) := by
  have hpsi0 : 0 ≤ stepModulation q mTilde := stepModulation_nonneg hm0
  have hpsi1 : stepModulation q mTilde ≤ 1 := stepModulation_le_one hq hm0 hm1
  have hc1 : lam * stepModulation q mTilde < 1 := by nlinarith
  have hh₀ : 0 < defaultInitStep L lam q mTilde := by
    rw [defaultInitStep_def]
    exact mul_pos (div_pos two_pos hL) (sub_pos.2 hc1)
  exact backtrackingStepSize_isArmijoStep
    (exists_armijo_of_hasLipschitzGrad hsmooth hL hh₀ hγ0 hγ1 hc1 x)

/-- **Per-agent descent property (`\eqref{eg:descentproperty}`):** in one `sbgdStep`, every agent
`i : ι` achieves objective decrease
`F(x_i^{n+1}) ≤ F(x_i^n) - (2γ/L)(1 - λ ψ_q(m̃_i^{n+1})) λ ψ_q(m̃_i^{n+1}) ‖∇F(x_i^n)‖²`. -/
theorem sbgdStep_agent_descent {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {L γ lam p q : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q)
    (s : Swarm E ι) (hm : IsSimplexMass s.mass) (i : ι) :
    let m' := (sbgdStep F g L γ lam p q s hm).mass
    F ((sbgdStep F g L γ lam p q s hm).pos i) ≤
      F (s.pos i) -
        (2 * γ / L) * (1 - lam * stepModulation q (relMass m' i)) *
          (lam * stepModulation q (relMass m' i)) * ‖g (s.pos i)‖ ^ 2 := by
  intro m'
  have hm' : IsSimplexMass m' := isSimplexMass_sbgdStep F g L γ lam p q hp s hm
  rw [sbgdStep_pos]
  by_cases hi : 0 < m' i
  · rw [positionUpdate_of_pos F g L γ lam q s.pos m' hi]
    have hrm0 : 0 ≤ relMass m' i := relMass_nonneg hm' i
    have hrm1 : relMass m' i ≤ 1 := relMass_le_one hm' i
    have harm := backtrackingStepSize_defaultInit_armijo hsmooth hL hγ0 hγ1 hlam0 hlam1 hq.le
      hrm0 hrm1 (s.pos i)
    rw [isArmijoStep_iff] at harm
    have hh_ge := backtrackingStepSize_defaultInit_ge hsmooth hL hγ0 hγ1 hlam0 hlam1 hq.le
      hrm0 hrm1 (s.pos i)
    set c := lam * stepModulation q (relMass m' i)
    set h := backtrackingStepSize F g (defaultInitStep L lam q (relMass m' i)) γ c (s.pos i)
    have hc0 : 0 ≤ c := mul_nonneg hlam0.le (stepModulation_nonneg hrm0)
    have hcoeff_eq : (2 * γ / L) * (1 - c) = (2 / L) * γ * (1 - c) := by ring
    have hprod : (2 * γ / L) * (1 - c) * c ≤ c * h := by
      rw [hcoeff_eq]
      nlinarith
    have hnorm : 0 ≤ ‖g (s.pos i)‖ ^ 2 := sq_nonneg _
    nlinarith
  · have hnonpos : m' i ≤ 0 := not_lt.1 hi
    rw [positionUpdate_of_nonpos F g L γ lam q s.pos m' hnonpos]
    have hmi0 : m' i = 0 := le_antisymm hnonpos ((isSimplexMass_iff.1 hm').1 i)
    have hrm0 : relMass m' i = 0 := by
      rw [relMass_def, hmi0, zero_div]
    rw [hrm0, stepModulation_at_zero hq, mul_zero, mul_zero, zero_mul, sub_zero]

/-- In one `sbgdStep`, every agent's objective value is non-increasing:
`F((sbgdStep ... s hm).pos i) ≤ F(s.pos i)`. -/
theorem sbgdStep_apply_le {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {L γ lam p q : ℝ} {F : E → ℝ} {g : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L F g) (hL : 0 < L) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hp : 0 < p) (hq : 0 < q)
    (s : Swarm E ι) (hm : IsSimplexMass s.mass) (i : ι) :
    F ((sbgdStep F g L γ lam p q s hm).pos i) ≤ F (s.pos i) := by
  have hdesc := sbgdStep_agent_descent hsmooth hL hγ0 hγ1 hlam0 hlam1 hp hq s hm i
  dsimp only at hdesc
  set m' := (sbgdStep F g L γ lam p q s hm).mass
  have hm' : IsSimplexMass m' := isSimplexMass_sbgdStep F g L γ lam p q hp s hm
  have hrm0 : 0 ≤ relMass m' i := relMass_nonneg hm' i
  have hrm1 : relMass m' i ≤ 1 := relMass_le_one hm' i
  have hpsi0 : 0 ≤ stepModulation q (relMass m' i) := stepModulation_nonneg hrm0
  have hpsi1 : stepModulation q (relMass m' i) ≤ 1 := stepModulation_le_one hq.le hrm0 hrm1
  have hc0 : 0 ≤ lam * stepModulation q (relMass m' i) := mul_nonneg hlam0.le hpsi0
  have h1c : 0 ≤ 1 - lam * stepModulation q (relMass m' i) := by nlinarith
  have h2gL : 0 ≤ 2 * γ / L := div_nonneg (mul_nonneg two_pos.le hγ0.le) hL.le
  have hterm : 0 ≤ (2 * γ / L) * (1 - lam * stepModulation q (relMass m' i)) *
      (lam * stepModulation q (relMass m' i)) * ‖g (s.pos i)‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg h2gL h1c) hc0) (sq_nonneg _)
  linarith

end StepSizeLowerBound

end Papers.arxiv_2404_00005
