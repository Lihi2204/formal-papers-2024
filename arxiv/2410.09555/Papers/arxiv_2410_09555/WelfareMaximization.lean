module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdoulaye Ndiaye, "Parallel Execution Fee
   Mechanisms", arXiv:2410.09555 (v1), https://arxiv.org/abs/2410.09555. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_2410_09555.Model

/-!
# Social Welfare Maximization Serves All Queues

Formalization of Section 4.2 (*Welfare Maximization*, Proposition 2) of Abdoulaye Ndiaye,
*Parallel Execution Fee Mechanisms* (`arXiv:2410.09555v1`), under standard Lean axioms.

When each queue's expected net social welfare function
$W_i(\lambda_i) = V_i(\lambda_i)\overline{D}_i(\lambda_i) - \lambda_i\overline{C}_i(\lambda_i)$
is strictly concave and differentiable on its feasible domain $D_i \ni 0$, and there exists a
shadow-price threshold $\nu > 0$ with $W_i'(0) > \nu$ for all $i$ and an interior threshold
demand vector $\hat{\boldsymbol{\lambda}}$ satisfying $W_i'(\hat{\lambda}_i) = \nu$ and
$\sum_{i=1}^N \hat{\lambda}_i = \kappa$, both the Karush–Kuhn–Tucker optimality conditions and
global social welfare maximization under the global capacity constraint force every queue to
receive strictly positive capacity ($\lambda_i^* > 0$ for all $i$, so
$\mathcal{S} = \{1, \dots, N\}$) with $\boldsymbol{\lambda}^* = \hat{\boldsymbol{\lambda}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_09555

open scoped BigOperators

variable {N : ℕ}

/-- Strict concavity and differentiability of $W_i$ on $D_i$ imply that $W_i'$ is strictly
decreasing (`StrictAntiOn`) on $D_i$. -/
theorem strictAntiOn_queueWelfare_deriv {M : ParallelQueueMarket N} {D : Fin N → Set ℝ}
    {W' : Fin N → ℝ → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    (i : Fin N) :
    StrictAntiOn (W' i) (D i) := by
  intro x hx y hy hxy
  exact lt_trans
    ((hconc i).lt_slope_of_hasDerivWithinAt hx hy hxy (hderiv i y hy))
    ((hconc i).slope_lt_of_hasDerivWithinAt hx hy hxy (hderiv i x hx))

/-- Strict first-order tangent upper bound for a strictly concave differentiable queue welfare
function: $W_i(x) - W_i(y) < W_i'(y)(x - y)$ for all distinct $x, y \in D_i$. -/
theorem queueWelfare_sub_lt_deriv_mul {M : ParallelQueueMarket N} {D : Fin N → Set ℝ}
    {W' : Fin N → ℝ → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    {i : Fin N} {x y : ℝ} (hx : x ∈ D i) (hy : y ∈ D i) (hxy : x ≠ y) :
    queueWelfare M i x - queueWelfare M i y < W' i y * (x - y) := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · have hsl := (hconc i).lt_slope_of_hasDerivWithinAt hx hy hlt (hderiv i y hy)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · have hsl := (hconc i).slope_lt_of_hasDerivWithinAt hy hx hgt (hderiv i y hy)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- Weak first-order tangent upper bound for a strictly concave differentiable queue welfare
function: $W_i(x) - W_i(y) \le W_i'(y)(x - y)$ for all $x, y \in D_i$. -/
theorem queueWelfare_sub_le_deriv_mul {M : ParallelQueueMarket N} {D : Fin N → Set ℝ}
    {W' : Fin N → ℝ → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    {i : Fin N} {x y : ℝ} (hx : x ∈ D i) (hy : y ∈ D i) :
    queueWelfare M i x - queueWelfare M i y ≤ W' i y * (x - y) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · exact le_of_lt (queueWelfare_sub_lt_deriv_mul hconc hderiv hx hy hxy)

/-- Since $W_i'(0) > \nu = W_i'(\hat{\lambda}_i)$ and $W_i'$ is strictly decreasing on
$D_i \ni 0$, the threshold demand rate $\hat{\lambda}_i = (W_i')^{-1}(\nu)$ is strictly positive
in every queue. -/
theorem interior_threshold_demand_pos {M : ParallelQueueMarket N} {D : Fin N → Set ℝ}
    {W' : Fin N → ℝ → ℝ} {ν : ℝ} {lamHat : Fin N → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    (h0 : ∀ i, (0 : ℝ) ∈ D i)
    (hW0 : ∀ i, ν < W' i 0)
    (hlamHat_mem : ∀ i, lamHat i ∈ D i)
    (hlamHat_deriv : ∀ i, W' i (lamHat i) = ν)
    (i : Fin N) :
    0 < lamHat i := by
  have hanti := strictAntiOn_queueWelfare_deriv hconc hderiv i
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hgt : W' i 0 < W' i (lamHat i) := hanti (hlamHat_mem i) (h0 i) hlt
    linarith [hW0 i, hlamHat_deriv i]
  · have h0' := hW0 i
    rw [← heq, hlamHat_deriv i] at h0'
    exact lt_irrefl ν h0'

/-- Karush–Kuhn–Tucker argument for Proposition 2: any capacity-feasible demand allocation
$\boldsymbol{\lambda}^*$ satisfying the first-order KKT conditions with multiplier $\mu \ge 0$
must allocate strictly positive demand $\lambda_i^* > 0$ to every queue, equal
$\hat{\boldsymbol{\lambda}}$, and serve $\mathcal{S} = \{1, \dots, N\}$. -/
theorem kkt_capacity_solution_serves_all_queues
    {M : ParallelQueueMarket N} {D : Fin N → Set ℝ} {W' : Fin N → ℝ → ℝ}
    {ν κ μ : ℝ} {lamHat lamStar : Fin N → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    (h0 : ∀ i, (0 : ℝ) ∈ D i)
    (hν_pos : 0 < ν)
    (hW0 : ∀ i, ν < W' i 0)
    (hlamHat_mem : ∀ i, lamHat i ∈ D i)
    (hlamHat_deriv : ∀ i, W' i (lamHat i) = ν)
    (hlamHat_sum : totalDemand lamHat = κ)
    (hfeasStar : IsCapacityFeasible κ lamStar)
    (hlamStar_mem : ∀ i, lamStar i ∈ D i)
    (hkkt_pos : ∀ i, 0 < lamStar i → W' i (lamStar i) = μ)
    (hkkt_zero : ∀ i, lamStar i = 0 → W' i 0 ≤ μ)
    (hcs : μ * (κ - totalDemand lamStar) = 0) :
    (∀ i, 0 < lamStar i) ∧ lamStar = lamHat ∧ servedQueues lamStar = Finset.univ := by
  obtain ⟨hlamStar_nonneg, hlamStar_sum⟩ := (isCapacityFeasible_iff κ lamStar).mp hfeasStar
  have hpos : ∀ i, 0 < lamStar i := by
    by_contra hall
    push Not at hall
    obtain ⟨j, hj_le⟩ := hall
    have hj0 : lamStar j = 0 := le_antisymm hj_le (hlamStar_nonneg j)
    have hμ_gt_ν : ν < μ := lt_of_lt_of_le (hW0 j) (hkkt_zero j hj0)
    have hμ_pos : 0 < μ := lt_trans hν_pos hμ_gt_ν
    have hcap_eq : totalDemand lamStar = κ := by
      rcases mul_eq_zero.mp hcs with hμ0 | hslack
      · exact absurd hμ0 (ne_of_gt hμ_pos)
      · linarith
    have hlt_all : ∀ i, lamStar i < lamHat i := by
      intro i
      rcases lt_or_eq_of_le (hlamStar_nonneg i) with hi_pos | hi_zero
      · have hanti := strictAntiOn_queueWelfare_deriv hconc hderiv i
        have hW_gt : W' i (lamHat i) < W' i (lamStar i) := by
          rw [hlamHat_deriv i, hkkt_pos i hi_pos]
          exact hμ_gt_ν
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hgt | heq
        · exact not_lt_of_gt (hanti (hlamHat_mem i) (hlamStar_mem i) hgt) hW_gt
        · rw [heq] at hW_gt
          exact lt_irrefl _ hW_gt
      · rw [← hi_zero]
        exact interior_threshold_demand_pos hconc hderiv h0 hW0 hlamHat_mem hlamHat_deriv i
    have hsum_lt : totalDemand lamStar < totalDemand lamHat := by
      simp only [totalDemand_apply]
      exact Finset.sum_lt_sum_of_nonempty ⟨j, Finset.mem_univ j⟩ fun i _ ↦ hlt_all i
    linarith [hcap_eq, hlamHat_sum]
  have heq : lamStar = lamHat := by
    funext i
    have hanti := strictAntiOn_queueWelfare_deriv hconc hderiv i
    have hWi_eq_μ : ∀ k, W' k (lamStar k) = μ := fun k ↦ hkkt_pos k (hpos k)
    rcases lt_trichotomy μ ν with hlt | rfl | hgt
    · have hlt_all : ∀ k, lamHat k < lamStar k := by
        intro k
        have hW_lt : W' k (lamStar k) < W' k (lamHat k) := by
          rw [hWi_eq_μ k, hlamHat_deriv k]
          exact hlt
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hgt' | heq'
        · exact not_lt_of_gt
            ((strictAntiOn_queueWelfare_deriv hconc hderiv k) (hlamStar_mem k) (hlamHat_mem k) hgt')
            hW_lt
        · rw [heq'] at hW_lt
          exact lt_irrefl _ hW_lt
      have hsum_lt : totalDemand lamHat < totalDemand lamStar := by
        simp only [totalDemand_apply]
        exact Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun k _ ↦ hlt_all k
      linarith [hlamHat_sum, hlamStar_sum]
    · apply hanti.injOn (hlamStar_mem i) (hlamHat_mem i)
      rw [hWi_eq_μ i, hlamHat_deriv i]
    · have hμ_pos : 0 < μ := lt_trans hν_pos hgt
      have hcap_eq : totalDemand lamStar = κ := by
        rcases mul_eq_zero.mp hcs with hμ0 | hslack
        · exact absurd hμ0 (ne_of_gt hμ_pos)
        · linarith
      have hlt_all : ∀ k, lamStar k < lamHat k := by
        intro k
        have hW_gt : W' k (lamHat k) < W' k (lamStar k) := by
          rw [hWi_eq_μ k, hlamHat_deriv k]
          exact hgt
        by_contra hge
        push Not at hge
        rcases lt_or_eq_of_le hge with hgt' | heq'
        · exact not_lt_of_gt
            ((strictAntiOn_queueWelfare_deriv hconc hderiv k) (hlamHat_mem k) (hlamStar_mem k) hgt')
            hW_gt
        · rw [heq'] at hW_gt
          exact lt_irrefl _ hW_gt
      have hsum_lt : totalDemand lamStar < totalDemand lamHat := by
        simp only [totalDemand_apply]
        exact Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun k _ ↦ hlt_all k
      linarith [hcap_eq, hlamHat_sum]
  exact ⟨hpos, heq, servedQueues_eq_univ_iff.mpr hpos⟩

private lemma welfare_eq_threshold_of_ge
    {M : ParallelQueueMarket N} {D : Fin N → Set ℝ} {W' : Fin N → ℝ → ℝ}
    {ν κ : ℝ} {lamHat lamStar : Fin N → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    (hν_pos : 0 < ν)
    (hlamHat_mem : ∀ i, lamHat i ∈ D i)
    (hlamHat_deriv : ∀ i, W' i (lamHat i) = ν)
    (hlamHat_sum : totalDemand lamHat = κ)
    (hlamStar_mem : ∀ i, lamStar i ∈ D i)
    (hlamStar_sum : totalDemand lamStar ≤ κ)
    (hw_ge : totalWelfare M lamHat ≤ totalWelfare M lamStar) :
    lamStar = lamHat := by
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hle_all : ∀ i ∈ Finset.univ,
      queueWelfare M i (lamStar i) - queueWelfare M i (lamHat i) ≤
        ν * (lamStar i - lamHat i) := by
    intro i _
    have hsub := queueWelfare_sub_le_deriv_mul hconc hderiv (hlamStar_mem i) (hlamHat_mem i)
    rwa [hlamHat_deriv i] at hsub
  have hlt_i₀ :
      queueWelfare M i₀ (lamStar i₀) - queueWelfare M i₀ (lamHat i₀) <
        ν * (lamStar i₀ - lamHat i₀) := by
    have hsub :=
      queueWelfare_sub_lt_deriv_mul hconc hderiv (hlamStar_mem i₀) (hlamHat_mem i₀) hi₀
    rwa [hlamHat_deriv i₀] at hsub
  have hsum_lt :
      ∑ i, (queueWelfare M i (lamStar i) - queueWelfare M i (lamHat i)) <
        ∑ i, ν * (lamStar i - lamHat i) :=
    Finset.sum_lt_sum hle_all ⟨i₀, Finset.mem_univ i₀, hlt_i₀⟩
  have hsum_lhs :
      ∑ i, (queueWelfare M i (lamStar i) - queueWelfare M i (lamHat i)) =
        totalWelfare M lamStar - totalWelfare M lamHat := by
    simp [totalWelfare_apply, Finset.sum_sub_distrib]
  have hsum_rhs :
      ∑ i, ν * (lamStar i - lamHat i) = ν * (totalDemand lamStar - κ) := by
    simp only [totalDemand_apply, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hlamHat_sum]
  have hrhs_nonpos : ν * (totalDemand lamStar - κ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hν_pos) (sub_nonpos.mpr hlamStar_sum)
  linarith

/-- Proposition 2 (global social welfare maximization): under strict concavity of each queue's
welfare function $W_i$ on $D_i \ni 0$ and existence of a threshold $\nu > 0$ with $W_i'(0) > \nu$
and $\sum_{i=1}^N (W_i')^{-1}(\nu) = \kappa$, any capacity-feasible demand vector
$\boldsymbol{\lambda}^*$ maximizing total social welfare equals the interior threshold vector
$\hat{\boldsymbol{\lambda}}$, allocates strictly positive demand to every queue, and serves
$\mathcal{S} = \{1, \dots, N\}$. -/
theorem proposition_two_welfare_max_serves_all_queues
    {M : ParallelQueueMarket N} {D : Fin N → Set ℝ} {W' : Fin N → ℝ → ℝ}
    {ν κ : ℝ} {lamHat lamStar : Fin N → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    (h0 : ∀ i, (0 : ℝ) ∈ D i)
    (hν_pos : 0 < ν)
    (hW0 : ∀ i, ν < W' i 0)
    (hlamHat_mem : ∀ i, lamHat i ∈ D i)
    (hlamHat_deriv : ∀ i, W' i (lamHat i) = ν)
    (hlamHat_sum : totalDemand lamHat = κ)
    (hfeasStar : IsCapacityFeasible κ lamStar)
    (hlamStar_mem : ∀ i, lamStar i ∈ D i)
    (hmax : ∀ lam, IsCapacityFeasible κ lam → (∀ i, lam i ∈ D i) →
      totalWelfare M lam ≤ totalWelfare M lamStar) :
    lamStar = lamHat ∧ (∀ i, 0 < lamStar i) ∧ servedQueues lamStar = Finset.univ := by
  have hlamHat_pos : ∀ i, 0 < lamHat i :=
    interior_threshold_demand_pos hconc hderiv h0 hW0 hlamHat_mem hlamHat_deriv
  have hfeasHat : IsCapacityFeasible κ lamHat :=
    (isCapacityFeasible_iff κ lamHat).mpr ⟨fun i ↦ le_of_lt (hlamHat_pos i), le_of_eq hlamHat_sum⟩
  have hw_ge : totalWelfare M lamHat ≤ totalWelfare M lamStar :=
    hmax lamHat hfeasHat hlamHat_mem
  have heq : lamStar = lamHat :=
    welfare_eq_threshold_of_ge hconc hderiv hν_pos hlamHat_mem hlamHat_deriv hlamHat_sum
      hlamStar_mem ((isCapacityFeasible_iff κ lamStar).mp hfeasStar).2 hw_ge
  have hpos : ∀ i, 0 < lamStar i := by
    rw [heq]
    exact hlamHat_pos
  exact ⟨heq, hpos, servedQueues_eq_univ_iff.mpr hpos⟩

/-- Relative-price equilibrium formulation of Proposition 2: when the interior threshold demand
profile $\hat{\boldsymbol{\lambda}}$ is supported by nonnegative equilibrium prices
$p_i(\hat{\lambda}_i) \ge 0$, any capacity-feasible relative-price equilibrium
$(\mathbf{p}^*, \boldsymbol{\lambda}^*)$ maximizing social welfare over all capacity-feasible
relative-price equilibria equals $(\mathbf{p}(\hat{\boldsymbol{\lambda}}),
\hat{\boldsymbol{\lambda}})$ and serves every queue ($\mathcal{S} = \{1, \dots, N\}$). -/
theorem proposition_two_relative_price_optimum_serves_all_queues
    {M : ParallelQueueMarket N} {D : Fin N → Set ℝ} {W' : Fin N → ℝ → ℝ}
    {ν κ : ℝ} {lamHat pStar lamStar : Fin N → ℝ}
    (hconc : ∀ i, StrictConcaveOn ℝ (D i) (queueWelfare M i))
    (hderiv : ∀ i, ∀ x ∈ D i, HasDerivWithinAt (queueWelfare M i) (W' i x) (D i) x)
    (h0 : ∀ i, (0 : ℝ) ∈ D i)
    (hν_pos : 0 < ν)
    (hW0 : ∀ i, ν < W' i 0)
    (hlamHat_mem : ∀ i, lamHat i ∈ D i)
    (hlamHat_deriv : ∀ i, W' i (lamHat i) = ν)
    (hlamHat_sum : totalDemand lamHat = κ)
    (hpHat : ∀ i, 0 ≤ equilibriumPrice M i (lamHat i))
    (heqmStar : IsRelativePriceEqm M pStar lamStar)
    (hlamStar_mem : ∀ i, lamStar i ∈ D i)
    (hlamStar_sum : totalDemand lamStar ≤ κ)
    (hmax : ∀ p lam, IsRelativePriceEqm M p lam → (∀ i, lam i ∈ D i) →
      totalDemand lam ≤ κ → totalWelfare M lam ≤ totalWelfare M lamStar) :
    lamStar = lamHat ∧ (∀ i, 0 < lamStar i) ∧ servedQueues lamStar = Finset.univ ∧
      ∀ i, pStar i = equilibriumPrice M i (lamHat i) := by
  have hlamHat_pos : ∀ i, 0 < lamHat i :=
    interior_threshold_demand_pos hconc hderiv h0 hW0 hlamHat_mem hlamHat_deriv
  have heqmHat : IsRelativePriceEqm M (fun i ↦ equilibriumPrice M i (lamHat i)) lamHat :=
    isRelativePriceEqm_of_nonneg_equilibriumPrice M (fun i ↦ le_of_lt (hlamHat_pos i)) hpHat
  have hw_ge : totalWelfare M lamHat ≤ totalWelfare M lamStar :=
    hmax _ lamHat heqmHat hlamHat_mem (le_of_eq hlamHat_sum)
  have heq : lamStar = lamHat :=
    welfare_eq_threshold_of_ge hconc hderiv hν_pos hlamHat_mem hlamHat_deriv hlamHat_sum
      hlamStar_mem hlamStar_sum hw_ge
  have hpos : ∀ i, 0 < lamStar i := by
    rw [heq]
    exact hlamHat_pos
  have hp_eq : ∀ i, pStar i = equilibriumPrice M i (lamHat i) := by
    intro i
    have hloc := ((isRelativePriceEqm_iff M pStar lamStar).mp heqmStar).2 i
    rcases (isLocalEqmDemand_iff M i (pStar i) (lamStar i)).mp hloc with ⟨_, hp⟩ | ⟨hz, _⟩
    · rw [← hp, heq]
    · exact absurd hz (ne_of_gt (hpos i))
  exact ⟨heq, hpos, servedQueues_eq_univ_iff.mpr hpos, hp_eq⟩

end Papers.arxiv_2410_09555
