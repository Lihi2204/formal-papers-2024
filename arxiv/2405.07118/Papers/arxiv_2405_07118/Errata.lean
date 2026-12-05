module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "A two-point generalisation of
   the Agmon estimate for Schr\"odinger operators on connected graphs", arXiv:2405.07118,
   https://arxiv.org/abs/2405.07118. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07118.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formalization Notes Counterexample for Two-Point Discrete Agmon Estimates (`arXiv:2405.07118`)

Counterexample and repair verification for Yi C. Huang, *"A two-point generalisation of the Agmon
estimate for Schr\"odinger operators on connected graphs"* (`arXiv:2405.07118`), Sections 1--2.

## Mathematical summary

When both vertices $u, v$ lie in the classically forbidden region
$\mathcal{F}_V = \{x \in V : E < W(x)\}$, the unadjusted two-point Agmon distance
$\rho(u, v) = \min\{\rho_1(u, v), \rho_2(u, v)\}$ requires walks starting at $u$ (respectively
$v$) to terminate at a vertex $w$ satisfying
$(W(w) - E)_+ / \mathrm{deg}(w) \ge (W(v) - E)_+ / \mathrm{deg}(v)$ (respectively with $u$ and
$v$ swapped), without allowing termination upon entering the classically allowed region
$\mathcal{A}_V$.

On the 4-vertex path graph $P_4$ ($0 \sim 1 \sim 2 \sim 3$) with $E = 0$, potential
$W = (-3/4, 12/5, 21/2, -9/10)$, and eigenfunction $\phi = (1, 1/4, 1/10, 1)$, we have
$0, 3 \in \mathcal{A}_V$, $1, 2 \in \mathcal{F}_V$, $\|\phi\|_{\ell^\infty(V)} = 1$, and
$\rho(1, 2) = \log(55/4)$, so
$$\min\{|\phi(1)|, |\phi(2)|\} = \frac{1}{10} > \frac{4}{55}
  = \frac{\|\phi\|_{\ell^\infty(V)}}{e^{\rho(1, 2)}}.$$
Moreover, no non-trivial walk from $1$ can satisfy both the target-ratio stopping condition
for $v = 2$ and the corresponding exponential decay bound, whereas the repaired two-point
distance `Papers.arxiv_2405_07118.correctedAgmonDist` satisfies
$\tilde{\rho}(1, 2) \le \log(11/5)$ and restores the two-point estimate.

## Main declarations

* `Papers.arxiv_2405_07118.pathGraph4`, `Papers.arxiv_2405_07118.pathGraph4_connected`
* `Papers.arxiv_2405_07118.potential4`, `Papers.arxiv_2405_07118.eigenfun4`,
  `Papers.arxiv_2405_07118.isSchrodingerSolution_pathGraph4`
* `Papers.arxiv_2405_07118.zero_mem_allowedRegion4`,
  `Papers.arxiv_2405_07118.three_mem_allowedRegion4`,
  `Papers.arxiv_2405_07118.one_mem_forbiddenRegion4`,
  `Papers.arxiv_2405_07118.two_mem_forbiddenRegion4`
* `Papers.arxiv_2405_07118.linfNorm_eigenfun4`
* `Papers.arxiv_2405_07118.agmonRatio_pathGraph4_one`,
  `Papers.arxiv_2405_07118.agmonRatio_pathGraph4_two`,
  `Papers.arxiv_2405_07118.agmonDist_pathGraph4_one_two`
* `Papers.arxiv_2405_07118.not_twopointAgmon_pathGraph4`,
  `Papers.arxiv_2405_07118.exists_counterexample_twopointAgmon`,
  `Papers.arxiv_2405_07118.not_exists_greedy_stop_pathGraph4`
* `Papers.arxiv_2405_07118.correctedAgmonDist_pathGraph4_one_two_le`,
  `Papers.arxiv_2405_07118.repaired_twopointAgmon_pathGraph4`

## Source correspondence

* Two-point Agmon inequality `\label{eqn:twopointAgmon}`:
  refuted on $\mathcal{F}_V \times \mathcal{F}_V$ by
  `Papers.arxiv_2405_07118.not_twopointAgmon_pathGraph4` and
  `Papers.arxiv_2405_07118.exists_counterexample_twopointAgmon`.
* Section 2 greedy walk stopping condition `\label{eqn:stop}`: refuted by
  `Papers.arxiv_2405_07118.not_exists_greedy_stop_pathGraph4`.
* Repaired two-point Agmon distance on $\mathcal{F}_V \times \mathcal{F}_V$: verified on $P_4$ by
  `Papers.arxiv_2405_07118.correctedAgmonDist_pathGraph4_one_two_le` and
  `Papers.arxiv_2405_07118.repaired_twopointAgmon_pathGraph4`.

## Formalization Notes

Statement discrepancy in `Hua-AgmonTwoPoint.ltx`
(`arXiv:2405.07118`), Section 1 and
Section 2: when $u, v \in \mathcal{F}_V$, a greedy walk maximizing $|\phi|$
among neighbors can enter $\mathcal{A}_V$ before visiting any vertex whose excess ratio matches
$\max\{(W(u) - E)_+/\mathrm{deg}(u), (W(v) - E)_+/\mathrm{deg}(v)\}$. Allowing walks in
$\mathcal{F}_V \times \mathcal{F}_V$ to stop upon entering $\mathcal{A}_V$ with zero terminal
weight resolves the discrepancy (`Papers.arxiv_2405_07118.correctedAgmonDist`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2405_07118

section CounterexampleGraph

/-- The 4-vertex path graph $P_4$ on $\{0, 1, 2, 3\}$ with edges $0 \sim 1 \sim 2 \sim 3$. -/
def pathGraph4 : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by omega⟩

/-- Decidable adjacency instance for `pathGraph4`. -/
instance instDecidableRelAdjPathGraph4 : DecidableRel pathGraph4.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

private lemma pathGraph4_adj_iff (i j : Fin 4) :
    pathGraph4.Adj i j ↔ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) :=
  Iff.rfl

private lemma pathGraph4_reachable_zero (i : Fin 4) : pathGraph4.Reachable 0 i := by
  fin_cases i
  · exact Reachable.refl 0
  · exact Adj.reachable (by decide)
  · exact (Adj.reachable (by decide : pathGraph4.Adj 0 1)).trans
      (Adj.reachable (by decide : pathGraph4.Adj 1 2))
  · exact ((Adj.reachable (by decide : pathGraph4.Adj 0 1)).trans
      (Adj.reachable (by decide : pathGraph4.Adj 1 2))).trans
      (Adj.reachable (by decide : pathGraph4.Adj 2 3))

/-- The 4-vertex path graph $P_4$ is connected. -/
theorem pathGraph4_connected : pathGraph4.Connected :=
  Connected.mk fun u v ↦ (pathGraph4_reachable_zero u).symm.trans (pathGraph4_reachable_zero v)

/-- Potential $W$ on $P_4$ with allowed endpoints $0, 3$ and forbidden interior $1, 2$. -/
noncomputable def potential4 : Fin 4 → ℝ :=
  ![(-3 : ℝ) / 4, 12 / 5, 21 / 2, (-9 : ℝ) / 10]

/-- Eigenfunction $\phi$ on $P_4$ solving $(L + W)\phi = 0 \cdot \phi$. -/
noncomputable def eigenfun4 : Fin 4 → ℝ :=
  ![1, 1 / 4, 1 / 10, 1]

private lemma pathGraph4_neighborFinset_eq (v : Fin 4) :
    pathGraph4.neighborFinset v = Finset.univ.filter (pathGraph4.Adj v) := by
  ext w
  simp

private lemma pathGraph4_degree_eq (v : Fin 4) :
    pathGraph4.degree v = if v = 0 ∨ v = 3 then 1 else 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, pathGraph4_neighborFinset_eq]
  fin_cases v <;> decide

/-- `eigenfun4` solves the stationary Schrödinger equation $(L + W)\phi = 0 \cdot \phi$ on $P_4$. -/
theorem isSchrodingerSolution_pathGraph4 :
    IsSchrodingerSolution pathGraph4 potential4 0 eigenfun4 := by
  rw [isSchrodingerSolution_iff]
  intro v
  rw [discreteLaplacian_def, pathGraph4_degree_eq, pathGraph4_neighborFinset_eq,
    Finset.sum_filter, Fin.sum_univ_four]
  fin_cases v <;>
    simp [potential4, eigenfun4, pathGraph4_adj_iff] <;>
    norm_num

/-- Vertex $0$ lies in the classically allowed region $\mathcal{A}_V$. -/
theorem zero_mem_allowedRegion4 : (0 : Fin 4) ∈ allowedRegion potential4 0 := by
  rw [mem_allowedRegion_iff]
  simp [potential4]
  norm_num

/-- Vertex $3$ lies in the classically allowed region $\mathcal{A}_V$. -/
theorem three_mem_allowedRegion4 : (3 : Fin 4) ∈ allowedRegion potential4 0 := by
  rw [mem_allowedRegion_iff]
  simp [potential4]
  norm_num

/-- Vertex $1$ lies in the classically forbidden region $\mathcal{F}_V$. -/
theorem one_mem_forbiddenRegion4 : (1 : Fin 4) ∈ forbiddenRegion potential4 0 := by
  rw [mem_forbiddenRegion_iff]
  simp [potential4]

/-- Vertex $2$ lies in the classically forbidden region $\mathcal{F}_V$. -/
theorem two_mem_forbiddenRegion4 : (2 : Fin 4) ∈ forbiddenRegion potential4 0 := by
  rw [mem_forbiddenRegion_iff]
  simp [potential4]

/-- The global $\ell^\infty$ norm of `eigenfun4` on $P_4$ equals $1$. -/
theorem linfNorm_eigenfun4 : linfNorm eigenfun4 = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := exists_abs_eq_linfNorm eigenfun4
    rw [← hv]
    fin_cases v <;> simp [eigenfun4] <;> norm_num
  · have h0 : |eigenfun4 0| = 1 := by simp [eigenfun4]
    exact h0 ▸ abs_le_linfNorm eigenfun4 0

end CounterexampleGraph

section AgmonCalculations

/-- At vertex $1 \in \mathcal{F}_V$, the excess potential-to-degree ratio equals $6/5$. -/
theorem agmonRatio_pathGraph4_one :
    agmonRatio pathGraph4 potential4 0 1 = 6 / 5 := by
  rw [agmonRatio_def, pathGraph4_degree_eq]
  simp [potential4]
  norm_num

/-- At vertex $2 \in \mathcal{F}_V$, the excess potential-to-degree ratio equals $21/4$. -/
theorem agmonRatio_pathGraph4_two :
    agmonRatio pathGraph4 potential4 0 2 = 21 / 4 := by
  rw [agmonRatio_def, pathGraph4_degree_eq]
  simp [potential4]
  norm_num

private lemma agmonVertexWeight_pathGraph4_one :
    agmonVertexWeight pathGraph4 potential4 0 1 = Real.log (11 / 5) := by
  rw [agmonVertexWeight_def, agmonRatio_pathGraph4_one]
  norm_num

private lemma agmonVertexWeight_pathGraph4_two :
    agmonVertexWeight pathGraph4 potential4 0 2 = Real.log (25 / 4) := by
  rw [agmonVertexWeight_def, agmonRatio_pathGraph4_two]
  norm_num

private lemma agmonVertexWeight_one_add_two :
    agmonVertexWeight pathGraph4 potential4 0 1 +
      agmonVertexWeight pathGraph4 potential4 0 2 = Real.log (55 / 4) := by
  rw [agmonVertexWeight_pathGraph4_one, agmonVertexWeight_pathGraph4_two,
    ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- The unadjusted two-point Agmon distance $\rho(1, 2)$ on $P_4$ equals $\log(55/4)$. -/
theorem agmonDist_pathGraph4_one_two :
    agmonDist pathGraph4 potential4 0 1 2 = Real.log (55 / 4) := by
  refine le_antisymm ?_ ?_
  · let p : pathGraph4.Walk 1 2 := Walk.cons (by decide : pathGraph4.Adj 1 2) Walk.nil
    have hp : ¬ p.Nil := Walk.not_nil_cons
    have hle : agmonDirectedDist₁ pathGraph4 potential4 0 1 2 ≤
        agmonWalkCost pathGraph4 potential4 0 p 2 :=
      agmonDirectedDist₁_le_of_walk pathGraph4 p hp le_rfl
    have hcost : agmonWalkCost pathGraph4 potential4 0 p 2 = Real.log (55 / 4) := by
      rw [agmonWalkCost_def, walkVertexSum_cons, walkVertexSum_nil, add_zero, add_comm,
        agmonVertexWeight_one_add_two]
    exact (agmonDist_le_agmonDirectedDist₁ pathGraph4 potential4 0 1 2).trans (hle.trans_eq hcost)
  · have hnot : ¬ ((1 : Fin 4) ∈ allowedRegion potential4 0 ∧
        (2 : Fin 4) ∈ allowedRegion potential4 0) :=
      fun ⟨h1, _⟩ ↦ one_mem_forbiddenRegion4 h1
    have hlow := agmonVertexWeight_add_le_agmonDist pathGraph4 pathGraph4_connected hnot
    rwa [agmonVertexWeight_one_add_two] at hlow

/-- On $P_4$, the pair $(1, 2) \in \mathcal{F}_V \times \mathcal{F}_V$ violates the unadjusted
two-point Agmon inequality: $\min\{|\phi(1)|, |\phi(2)|\} = 1/10 > 4/55
= \|\phi\|_{\ell^\infty(V)} / e^{\rho(1, 2)}$. -/
theorem not_twopointAgmon_pathGraph4 :
    ¬ (min |eigenfun4 1| |eigenfun4 2| ≤
      linfNorm eigenfun4 / Real.exp (agmonDist pathGraph4 potential4 0 1 2)) := by
  rw [linfNorm_eigenfun4, agmonDist_pathGraph4_one_two, Real.exp_log (by norm_num)]
  have h1 : |eigenfun4 1| = 1 / 4 := by simp [eigenfun4]
  have h2 : |eigenfun4 2| = 1 / 10 := by simp [eigenfun4]
  rw [h1, h2]
  norm_num

/-- Existential counterexample showing that the unadjusted two-point Agmon inequality fails on
connected graphs when both vertices lie in the forbidden region. -/
theorem exists_counterexample_twopointAgmon :
    ∃ (G : SimpleGraph (Fin 4)) (W : Fin 4 → ℝ) (E : ℝ) (φ : Fin 4 → ℝ) (u v : Fin 4),
      G.Connected ∧ IsSchrodingerSolution G W E φ ∧
        ¬ (min |φ u| |φ v| ≤ linfNorm φ / Real.exp (agmonDist G W E u v)) :=
  ⟨pathGraph4, potential4, 0, eigenfun4, 1, 2,
    pathGraph4_connected, isSchrodingerSolution_pathGraph4, not_twopointAgmon_pathGraph4⟩

/-- On $P_4$ with $u = 1$ and $v = 2$, no non-trivial walk from $1$ satisfies both the
target-ratio stopping condition for $v = 2$ and the corresponding exponential decay bound. -/
theorem not_exists_greedy_stop_pathGraph4 :
    ¬ ∃ (w : Fin 4) (p : pathGraph4.Walk 1 w),
      ¬ p.Nil ∧ agmonRatio pathGraph4 potential4 0 2 ≤ agmonRatio pathGraph4 potential4 0 w ∧
        |eigenfun4 1| ≤ Real.exp (-agmonWalkCost pathGraph4 potential4 0 p 2) * |eigenfun4 w| := by
  rintro ⟨w, p, hp, hratio, hineq⟩
  have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by fin_cases w <;> simp
  have hw : w = 2 := by
    rcases hw_cases with rfl | rfl | rfl | rfl
    · have h0 := agmonRatio_eq_zero_of_mem_allowedRegion pathGraph4 zero_mem_allowedRegion4
      rw [h0, agmonRatio_pathGraph4_two] at hratio
      norm_num at hratio
    · rw [agmonRatio_pathGraph4_one, agmonRatio_pathGraph4_two] at hratio
      norm_num at hratio
    · rfl
    · have h3 := agmonRatio_eq_zero_of_mem_allowedRegion pathGraph4 three_mem_allowedRegion4
      rw [h3, agmonRatio_pathGraph4_two] at hratio
      norm_num at hratio
  subst hw
  have hcost : Real.log (55 / 4) ≤ agmonWalkCost pathGraph4 potential4 0 p 2 := by
    have hadd := agmonVertexWeight_add_le_agmonWalkCost pathGraph4 potential4 0 hp 2
    rwa [add_comm, agmonVertexWeight_one_add_two] at hadd
  have hexp : Real.exp (-agmonWalkCost pathGraph4 potential4 0 p 2) ≤ 4 / 55 := by
    have h1 : Real.exp (-agmonWalkCost pathGraph4 potential4 0 p 2) ≤
        Real.exp (-Real.log (55 / 4)) :=
      Real.exp_le_exp.mpr (neg_le_neg hcost)
    have h2 : Real.exp (-Real.log (55 / 4)) = 4 / 55 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    exact h1.trans_eq h2
  have he1 : |eigenfun4 1| = 1 / 4 := by simp [eigenfun4]
  have he2 : |eigenfun4 2| = 1 / 10 := by simp [eigenfun4]
  rw [he1, he2] at hineq
  have hprod : Real.exp (-agmonWalkCost pathGraph4 potential4 0 p 2) * ((1 : ℝ) / 10) ≤
      (4 / 55) * (1 / 10) :=
    mul_le_mul_of_nonneg_right hexp (by norm_num)
  linarith

/-- Witnessed by the 1-step walk $1 \sim 0$ terminating in $\mathcal{A}_V$, the repaired two-point
Agmon distance $\tilde{\rho}(1, 2)$ on $P_4$ is bounded above by $\log(11/5)$. -/
theorem correctedAgmonDist_pathGraph4_one_two_le :
    correctedAgmonDist pathGraph4 potential4 0 1 2 ≤ Real.log (11 / 5) := by
  rw [correctedAgmonDist_eq_min_of_mem_forbidden pathGraph4
    one_mem_forbiddenRegion4 two_mem_forbiddenRegion4]
  refine (min_le_left _ _).trans ?_
  let p : pathGraph4.Walk 1 0 := Walk.cons (by decide : pathGraph4.Adj 1 0) Walk.nil
  have hp : ¬ p.Nil := Walk.not_nil_cons
  have hstop : (0 : Fin 4) ∈ allowedRegion potential4 0 ∨
      agmonRatio pathGraph4 potential4 0 2 ≤ agmonRatio pathGraph4 potential4 0 0 :=
    Or.inl zero_mem_allowedRegion4
  have hle := correctedAgmonDirectedDist₁_le_of_walk pathGraph4 p hp hstop
  have hcost : correctedAgmonWalkCost pathGraph4 potential4 0 p 2 = Real.log (11 / 5) := by
    rw [correctedAgmonWalkCost_def,
      agmonVertexWeight_eq_zero_of_mem_allowedRegion pathGraph4 zero_mem_allowedRegion4,
      min_eq_right (agmonVertexWeight_nonneg pathGraph4 potential4 0 2),
      zero_add, walkVertexSum_cons, walkVertexSum_nil, add_zero,
      agmonVertexWeight_pathGraph4_one]
  exact hle.trans_eq hcost

/-- The repaired two-point Agmon inequality holds on $P_4$ for $(1, 2) \in
\mathcal{F}_V \times \mathcal{F}_V$. -/
theorem repaired_twopointAgmon_pathGraph4 :
    min |eigenfun4 1| |eigenfun4 2| ≤
      linfNorm eigenfun4 / Real.exp (correctedAgmonDist pathGraph4 potential4 0 1 2) := by
  rw [linfNorm_eigenfun4]
  have h1 : |eigenfun4 1| = 1 / 4 := by simp [eigenfun4]
  have h2 : |eigenfun4 2| = 1 / 10 := by simp [eigenfun4]
  rw [h1, h2]
  have hexp_le : Real.exp (correctedAgmonDist pathGraph4 potential4 0 1 2) ≤ 11 / 5 := by
    calc
      Real.exp (correctedAgmonDist pathGraph4 potential4 0 1 2)
        ≤ Real.exp (Real.log (11 / 5)) :=
          Real.exp_le_exp.mpr correctedAgmonDist_pathGraph4_one_two_le
      _ = 11 / 5 := Real.exp_log (by norm_num)
  have hexp_pos : 0 < Real.exp (correctedAgmonDist pathGraph4 potential4 0 1 2) :=
    Real.exp_pos _
  have hdiv : (5 : ℝ) / 11 ≤ 1 / Real.exp (correctedAgmonDist pathGraph4 potential4 0 1 2) := by
    rw [le_div_iff₀ hexp_pos]
    linarith
  have hmin : min ((1 : ℝ) / 4) (1 / 10) ≤ 5 / 11 := by norm_num
  exact hmin.trans hdiv

end AgmonCalculations

end Papers.arxiv_2405_07118
