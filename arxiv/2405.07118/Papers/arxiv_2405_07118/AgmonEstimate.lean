module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "A two-point generalisation of
   the Agmon estimate for Schrödinger operators on connected graphs", arXiv:2405.07118v1,
   https://arxiv.org/abs/2405.07118. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07118.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Point Discrete Agmon Estimate and Maximum Principle (`arXiv:2405.07118v1`)

Main results and remarks for Yi C. Huang, *"A two-point generalisation of the Agmon estimate for
Schrödinger operators on connected graphs"* (`arXiv:2405.07118v1`):

1. **Maximum principle on the allowed region**:
   - `Papers.arxiv_2405_07118.linfNorm_eq_linfNormOn_allowedRegion`: any solution $\phi$ to
     $L\phi + W\phi = E\phi$ attains its global $\ell^\infty(V)$ norm on $\mathcal{A}_V$.
2. **Forbidden-region identities and greedy neighbor ascent**:
   - `Papers.arxiv_2405_07118.schrodingerSolution_forbidden_eq`: local averaging identity on
     $\mathcal{F}_V$.
   - `Papers.arxiv_2405_07118.abs_le_inv_mul_max_neighbor_of_forbidden`: strict neighbor ascent
     with exponential Agmon step factor on $\mathcal{F}_V$.
   - `Papers.arxiv_2405_07118.degree_pos_of_forbidden_ne_zero`: positivity of vertex degree at
     nonvanishing points of $\mathcal{F}_V$.
   - `Papers.arxiv_2405_07118.exists_walk_to_allowedRegion_of_forbidden`: greedy ascent walks
     reach $\mathcal{A}_V$.
   - `Papers.arxiv_2405_07118.exists_walk_agmonStop_of_mem_allowedRegion` and
     `Papers.arxiv_2405_07118.exists_walk_correctedStop_of_forbidden`: walk existence witnesses
     for $\rho_1$ and the repaired directed Agmon distance.
3. **Two-point Agmon estimates and Steinerberger reduction**:
   - `Papers.arxiv_2405_07118.abs_le_div_exp_agmonDist_of_mem_allowedRegion`,
     `Papers.arxiv_2405_07118.abs_le_div_exp_agmonDist_allowed_eq`,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_of_mem_allowedRegion`,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_of_not_mem_forbidden_prod`,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_allowed_eq`: the two-point estimate
     on $(V \times V) \setminus (\mathcal{F}_V \times \mathcal{F}_V)$ and its $\mathcal{A}_V$
     reduction.
4. **Repaired global two-point estimates**:
   - `Papers.arxiv_2405_07118.min_abs_le_div_exp_correctedAgmonDist`,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_correctedAgmonDist_allowed_eq`,
     `Papers.arxiv_2405_07118.min_abs_le_div_exp_max_agmonDist_allowedRegion`: unconditional
     two-point exponential decay bounds valid across all pairs $(u, v) \in V \times V$.
5. **Disconnected allowed-region example**:
   - `Papers.arxiv_2405_07118.pathGraph3`, `Papers.arxiv_2405_07118.potential3`,
     `Papers.arxiv_2405_07118.eigenfun3`,
     `Papers.arxiv_2405_07118.remark2_disconnected_allowedRegion_witness`: explicit 3-vertex
     connected graph witnessing a disconnected $\mathcal{A}_V$.

## Source correspondence

Corresponds to `Hua-AgmonTwoPoint.ltx` (`arXiv:2405.07118v1`):

* Theorem 1.1:
  `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_of_not_mem_forbidden_prod` (for
  $(V \times V) \setminus (\mathcal{F}_V \times \mathcal{F}_V)$) and
  `Papers.arxiv_2405_07118.min_abs_le_div_exp_correctedAgmonDist` (for all $u, v \in V$).
* Remark 1 (maximum principle and Steinerberger reduction):
  `Papers.arxiv_2405_07118.linfNorm_eq_linfNormOn_allowedRegion`,
  `Papers.arxiv_2405_07118.abs_le_div_exp_agmonDist_allowed_eq`,
  `Papers.arxiv_2405_07118.min_abs_le_div_exp_agmonDist_allowed_eq`.
* Remark 2 (disconnected $\mathcal{A}_V$ example):
  `Papers.arxiv_2405_07118.pathGraph3`, `Papers.arxiv_2405_07118.potential3`,
  `Papers.arxiv_2405_07118.eigenfun3`,
  `Papers.arxiv_2405_07118.remark2_disconnected_allowedRegion_witness`.
* Section 2 identities, greedy ascent, and stopping condition:
  `Papers.arxiv_2405_07118.schrodingerSolution_forbidden_eq`,
  `Papers.arxiv_2405_07118.abs_le_inv_mul_max_neighbor_of_forbidden`,
  `Papers.arxiv_2405_07118.exists_walk_agmonStop_of_mem_allowedRegion`.

## Formalization Notes

In `arXiv:2405.07118v1` (Section 2, proof of Theorem 1.1 on $\mathcal{F}_V \times \mathcal{F}_V$),
when both $u, v \in \mathcal{F}_V$ and $v$ has a larger potential-to-degree ratio than all vertices
on the greedy ascent walk from $u$, the directed distance $\rho_1(u, v)$ can exceed the sum of
step weights along the walk to $\mathcal{A}_V$. We state the original $\rho$ bound on its valid
domain $(V \times V) \setminus (\mathcal{F}_V \times \mathcal{F}_V)$ and prove the sharp global
estimate for all $u, v \in V$ using `Papers.arxiv_2405_07118.correctedAgmonDist`; see
`README.md#formalization-notes` and `Papers.arxiv_2405_07118.Errata`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2405_07118

section MaximumPrinciple

/-- Any solution $\phi$ of $L\phi + W\phi = E\phi$ attains its global $\ell^\infty(V)$ norm on
the classically allowed region $\mathcal{A}_V = \{v \in V : W(v) \le E\}$. -/
theorem linfNorm_eq_linfNormOn_allowedRegion {V : Type*} (G : SimpleGraph V) [Fintype V]
    (W : V → ℝ) (E : ℝ) (φ : V → ℝ) (hφ : IsSchrodingerSolution G W E φ) :
    linfNorm φ = linfNormOn (allowedRegion W E) φ := by
  classical
  refine le_antisymm ?_ (linfNormOn_mono (Set.subset_univ _) φ)
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [linfNorm_def, Set.univ_eq_empty_iff.mpr hEmpty, linfNormOn_def, Set.image_empty,
      Real.sSup_empty]
    exact linfNormOn_nonneg (allowedRegion W E) φ
  · obtain ⟨v₀, hv₀⟩ := exists_abs_eq_linfNorm φ
    by_cases hmem : v₀ ∈ allowedRegion W E
    · rw [← hv₀]
      exact abs_le_linfNormOn hmem
    · have hEW : E < W v₀ := (mem_forbiddenRegion_iff W E v₀).mp hmem
      have hsol : (G.degree v₀ : ℝ) * φ v₀ - ∑ w ∈ G.neighborFinset v₀, φ w + W v₀ * φ v₀ =
          E * φ v₀ := by
        simpa [discreteLaplacian_def] using hφ v₀
      have heq : ((G.degree v₀ : ℝ) + (W v₀ - E)) * φ v₀ = ∑ w ∈ G.neighborFinset v₀, φ w := by
        linarith
      have hcoef : 0 < (G.degree v₀ : ℝ) + (W v₀ - E) := by positivity
      have habs : ((G.degree v₀ : ℝ) + (W v₀ - E)) * |φ v₀| =
          |∑ w ∈ G.neighborFinset v₀, φ w| := by
        rw [← abs_of_pos hcoef, ← abs_mul, heq]
      have hsum : |∑ w ∈ G.neighborFinset v₀, φ w| ≤ (G.degree v₀ : ℝ) * |φ v₀| := by
        calc
          |∑ w ∈ G.neighborFinset v₀, φ w| ≤ ∑ w ∈ G.neighborFinset v₀, |φ w| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _w ∈ G.neighborFinset v₀, |φ v₀| := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            rw [hv₀]
            exact abs_le_linfNorm φ w
          _ = (G.degree v₀ : ℝ) * |φ v₀| := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
      have hle0 : (W v₀ - E) * |φ v₀| ≤ 0 := by linarith
      have habs0 : |φ v₀| ≤ 0 := by nlinarith
      rw [← hv₀]
      exact habs0.trans (linfNormOn_nonneg (allowedRegion W E) φ)

end MaximumPrinciple

section GreedyAscent

private noncomputable def higherCount {V : Type*} [Fintype V] (φ : V → ℝ) (u : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun y ↦ |φ u| < |φ y|).card

private lemma higherCount_lt {V : Type*} [Fintype V] {φ : V → ℝ} {u w : V}
    (hlt : |φ u| < |φ w|) : higherCount φ w < higherCount φ u := by
  classical
  rw [higherCount, higherCount]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨w, ?_, ?_⟩)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hlt.trans hy
  · simp [hlt]
  · simp

/-- Rewritten Schrödinger identity $\phi(v) = \bigl(1 + (W(v)-E)/\mathrm{deg}(v)\bigr)^{-1}
\mathrm{deg}(v)^{-1} \sum_{w \sim v} \phi(w)$ at a vertex $v \in \mathcal{F}_V$ with positive
degree. -/
theorem schrodingerSolution_forbidden_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {W : V → ℝ} {E : ℝ} {φ : V → ℝ}
    (hφ : IsSchrodingerSolution G W E φ) {v : V} (hv : v ∈ forbiddenRegion W E)
    (hdeg : 0 < G.degree v) :
    φ v = (1 + (W v - E) / (G.degree v : ℝ))⁻¹ *
      ((G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, φ w) := by
  have hEW : 0 < W v - E := sub_pos.mpr ((mem_forbiddenRegion_iff W E v).mp hv)
  have hdegR : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hdeg
  have hden : 1 + (W v - E) / (G.degree v : ℝ) ≠ 0 := by positivity
  have hdeg0 : (G.degree v : ℝ) ≠ 0 := hdegR.ne'
  have hsol : (G.degree v : ℝ) * φ v - ∑ w ∈ G.neighborFinset v, φ w + W v * φ v =
      E * φ v := by
    simpa [discreteLaplacian_def] using hφ v
  field_simp
  linarith

/-- Greedy neighbor ascent step at a vertex $v \in \mathcal{F}_V$ with positive degree: there exists
a neighbor $w \sim v$ satisfying $|\phi(v)| \le e^{-\mathrm{weight}(v)} |\phi(w)|$ and strict
ascent $|\phi(v)| < |\phi(w)|$ whenever $\phi(v) \neq 0$. -/
theorem abs_le_inv_mul_max_neighbor_of_forbidden {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {v : V} (hv : v ∈ forbiddenRegion W E) (hdeg : 0 < G.degree v) :
    ∃ w : V, G.Adj v w ∧
      |φ v| ≤ Real.exp (-agmonVertexWeight G W E v) * |φ w| ∧
      (φ v ≠ 0 → |φ v| < |φ w|) := by
  have hne : (G.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg)
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image (G.neighborFinset v) (fun x ↦ |φ x|) hne
  have hdegR : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hdeg
  have hratio_pos : 0 < agmonRatio G W E v := agmonRatio_pos_of_mem_forbiddenRegion G hv hdeg
  have hexp_pos : 0 < Real.exp (-agmonVertexWeight G W E v) := Real.exp_pos _
  have hbound : |φ v| ≤ Real.exp (-agmonVertexWeight G W E v) * |φ w| := by
    have h1 : |∑ x ∈ G.neighborFinset v, φ x| ≤ (G.degree v : ℝ) * |φ w| := by
      calc
        |∑ x ∈ G.neighborFinset v, φ x| ≤ ∑ x ∈ G.neighborFinset v, |φ x| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ G.neighborFinset v, |φ w| :=
          Finset.sum_le_sum fun x hx ↦ hw_max x hx
        _ = (G.degree v : ℝ) * |φ w| := by
          rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hsum : (G.degree v : ℝ)⁻¹ * |∑ x ∈ G.neighborFinset v, φ x| ≤ |φ w| := by
      calc
        (G.degree v : ℝ)⁻¹ * |∑ x ∈ G.neighborFinset v, φ x|
            ≤ (G.degree v : ℝ)⁻¹ * ((G.degree v : ℝ) * |φ w|) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hdegR.le)
        _ = |φ w| := inv_mul_cancel_left₀ hdegR.ne' |φ w|
    have heq := schrodingerSolution_forbidden_eq G hφ hv hdeg
    have hfactor : Real.exp (-agmonVertexWeight G W E v) =
        (1 + (W v - E) / (G.degree v : ℝ))⁻¹ := by
      rw [exp_neg_agmonVertexWeight, agmonRatio_eq_sub_div_of_mem_forbiddenRegion G hv]
    have habs_eq : |φ v| = Real.exp (-agmonVertexWeight G W E v) *
        ((G.degree v : ℝ)⁻¹ * |∑ x ∈ G.neighborFinset v, φ x|) := by
      rw [heq, abs_mul, abs_mul, ← hfactor, abs_of_pos hexp_pos, abs_of_pos (inv_pos.mpr hdegR)]
    rw [habs_eq]
    exact mul_le_mul_of_nonneg_left hsum hexp_pos.le
  refine ⟨w, (G.mem_neighborFinset v w).mp hw_mem, hbound, fun hphi0 ↦ ?_⟩
  have hexp_lt : Real.exp (-agmonVertexWeight G W E v) < 1 := by
    rw [exp_neg_agmonVertexWeight]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hw_pos : 0 < |φ w| := by nlinarith [abs_pos.mpr hphi0]
  exact lt_of_le_of_lt hbound (by nlinarith)

/-- Every vertex $v \in \mathcal{F}_V$ at which a Schrödinger solution $\phi$ is nonzero must have
strictly positive degree. -/
theorem degree_pos_of_forbidden_ne_zero {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {W : V → ℝ} {E : ℝ} {φ : V → ℝ}
    (hφ : IsSchrodingerSolution G W E φ) {v : V} (hv : v ∈ forbiddenRegion W E)
    (hne : φ v ≠ 0) :
    0 < G.degree v := by
  by_contra hdeg
  have hdeg0 : G.degree v = 0 := by omega
  have hneigh : G.neighborFinset v = ∅ :=
    Finset.card_eq_zero.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg0])
  have hsol : (G.degree v : ℝ) * φ v - ∑ w ∈ G.neighborFinset v, φ w + W v * φ v =
      E * φ v := by
    simpa [discreteLaplacian_def] using hφ v
  rw [hdeg0, hneigh] at hsol
  simp only [CharP.cast_eq_zero, zero_mul, Finset.sum_empty, sub_zero] at hsol
  have hsub : W v - E = 0 := by
    have hmul : (W v - E) * φ v = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right hne
  have hlt : E < W v := (mem_forbiddenRegion_iff W E v).mp hv
  linarith

/-- Starting at any vertex $u \in \mathcal{F}_V$ with $\phi(u) \neq 0$, greedy neighbor ascent
produces a non-trivial walk $u = v_1 \sim \cdots \sim v_{\ell+1} = w$ terminating in $\mathcal{A}_V$
with $|\phi(u)| \le \exp\bigl(-\sum_{i=1}^\ell \mathrm{weight}(v_i)\bigr)|\phi(w)|$. -/
theorem exists_walk_to_allowedRegion_of_forbidden {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u : V} (hu : u ∈ forbiddenRegion W E) (hne : φ u ≠ 0) :
    ∃ (w : V) (p : G.Walk u w), w ∈ allowedRegion W E ∧ ¬ p.Nil ∧
      |φ u| ≤ Real.exp (-walkVertexSum (agmonVertexWeight G W E) p) * |φ w| := by
  classical
  have hdeg : 0 < G.degree u := degree_pos_of_forbidden_ne_zero G hφ hu hne
  obtain ⟨w, hadj, hstep, hstrict⟩ := abs_le_inv_mul_max_neighbor_of_forbidden G hφ hu hdeg
  have hlt : |φ u| < |φ w| := hstrict hne
  have hw_ne : φ w ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hlt
    linarith [abs_nonneg (φ u)]
  by_cases hw_allow : w ∈ allowedRegion W E
  · refine ⟨w, .cons hadj .nil, hw_allow, by simp, ?_⟩
    simpa [walkVertexSum_cons, walkVertexSum_nil] using hstep
  · have _hdec : higherCount φ w < higherCount φ u := higherCount_lt hlt
    obtain ⟨z, q, hz_allow, _, hq_bound⟩ :=
      exists_walk_to_allowedRegion_of_forbidden G hφ hw_allow hw_ne
    refine ⟨z, .cons hadj q, hz_allow, by simp, ?_⟩
    have hexp_split :
        Real.exp (-walkVertexSum (agmonVertexWeight G W E) (.cons hadj q)) =
          Real.exp (-agmonVertexWeight G W E u) *
            Real.exp (-walkVertexSum (agmonVertexWeight G W E) q) := by
      rw [walkVertexSum_cons, neg_add, Real.exp_add]
    rw [hexp_split, mul_assoc]
    calc
      |φ u| ≤ Real.exp (-agmonVertexWeight G W E u) * |φ w| := hstep
      _ ≤ Real.exp (-agmonVertexWeight G W E u) *
          (Real.exp (-walkVertexSum (agmonVertexWeight G W E) q) * |φ z|) :=
        mul_le_mul_of_nonneg_left hq_bound (Real.exp_pos _).le
termination_by higherCount φ u

/-- Walk witness for $\rho_1(u, v)$ when $u \in \mathcal{F}_V$, $\phi(u) \neq 0$, and
$v \in \mathcal{A}_V$. -/
theorem exists_walk_agmonStop_of_mem_allowedRegion {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u : V} (hu : u ∈ forbiddenRegion W E) (hne : φ u ≠ 0)
    {v : V} (hv : v ∈ allowedRegion W E) :
    ∃ (w : V) (p : G.Walk u w), ¬ p.Nil ∧ agmonRatio G W E v ≤ agmonRatio G W E w ∧
      |φ u| ≤ Real.exp (-agmonWalkCost G W E p v) * |φ w| := by
  obtain ⟨w, p, _, hp, hbound⟩ := exists_walk_to_allowedRegion_of_forbidden G hφ hu hne
  refine ⟨w, p, hp, ?_, ?_⟩
  · rw [agmonRatio_eq_zero_of_mem_allowedRegion G hv]
    exact agmonRatio_nonneg G W E w
  · simpa [agmonWalkCost_def, agmonVertexWeight_eq_zero_of_mem_allowedRegion G hv] using hbound

/-- Walk witness for the repaired directed Agmon distance from any vertex $u \in \mathcal{F}_V$
with $\phi(u) \neq 0$ toward an arbitrary vertex $v \in V$. -/
theorem exists_walk_correctedStop_of_forbidden {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u : V} (hu : u ∈ forbiddenRegion W E) (hne : φ u ≠ 0) (v : V) :
    ∃ (w : V) (p : G.Walk u w), ¬ p.Nil ∧
      (w ∈ allowedRegion W E ∨ agmonRatio G W E v ≤ agmonRatio G W E w) ∧
      |φ u| ≤ Real.exp (-correctedAgmonWalkCost G W E p v) * |φ w| := by
  obtain ⟨w, p, hw, hp, hbound⟩ := exists_walk_to_allowedRegion_of_forbidden G hφ hu hne
  refine ⟨w, p, hp, Or.inl hw, ?_⟩
  have hwt : agmonVertexWeight G W E w = 0 :=
    agmonVertexWeight_eq_zero_of_mem_allowedRegion G hw
  have hmin : min (agmonVertexWeight G W E v) (agmonVertexWeight G W E w) = 0 := by
    rw [hwt]
    exact min_eq_right (agmonVertexWeight_nonneg G W E v)
  rwa [correctedAgmonWalkCost_def, hmin, zero_add]

end GreedyAscent

section TwoPointAgmon

/-- One-point decay bound $|\phi(u)| \le \|\phi\|_{\ell^\infty(V)} / e^{\rho(u, v)}$ when
$u \in \mathcal{F}_V$ and $v \in \mathcal{A}_V$. -/
theorem abs_le_div_exp_agmonDist_of_mem_allowedRegion {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u v : V} (hu : u ∈ forbiddenRegion W E) (hv : v ∈ allowedRegion W E) :
    |φ u| ≤ linfNorm φ / Real.exp (agmonDist G W E u v) := by
  by_cases h0 : φ u = 0
  · rw [h0, abs_zero]
    exact div_nonneg (linfNorm_nonneg φ) (Real.exp_pos _).le
  · obtain ⟨w, p, hp, hr, hbound⟩ := exists_walk_agmonStop_of_mem_allowedRegion G hφ hu h0 hv
    have hdist : agmonDist G W E u v ≤ agmonWalkCost G W E p v :=
      (agmonDist_le_agmonDirectedDist₁ G W E u v).trans (agmonDirectedDist₁_le_of_walk G p hp hr)
    have hexp :
        Real.exp (-agmonWalkCost G W E p v) ≤ Real.exp (-agmonDist G W E u v) :=
      Real.exp_le_exp.mpr (neg_le_neg hdist)
    calc
      |φ u| ≤ Real.exp (-agmonWalkCost G W E p v) * |φ w| := hbound
      _ ≤ Real.exp (-agmonWalkCost G W E p v) * linfNorm φ :=
        mul_le_mul_of_nonneg_left (abs_le_linfNorm φ w) (Real.exp_pos _).le
      _ ≤ Real.exp (-agmonDist G W E u v) * linfNorm φ :=
        mul_le_mul_of_nonneg_right hexp (linfNorm_nonneg φ)
      _ = linfNorm φ / Real.exp (agmonDist G W E u v) := by
        rw [Real.exp_neg, inv_mul_eq_div]

/-- Steinerberger's one-point Agmon estimate with $\ell^\infty(\mathcal{A}_V)$ norm on the
right-hand side when $u \in \mathcal{F}_V$ and $v \in \mathcal{A}_V$. -/
theorem abs_le_div_exp_agmonDist_allowed_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u v : V} (hu : u ∈ forbiddenRegion W E) (hv : v ∈ allowedRegion W E) :
    |φ u| ≤ linfNormOn (allowedRegion W E) φ / Real.exp (agmonDist G W E u v) := by
  rw [← linfNorm_eq_linfNormOn_allowedRegion G W E φ hφ]
  exact abs_le_div_exp_agmonDist_of_mem_allowedRegion G hφ hu hv

/-- Two-point Agmon estimate $\min\{|\phi(u)|, |\phi(v)|\} \le
\|\phi\|_{\ell^\infty(V)} / e^{\rho(u, v)}$ whenever at least one of $u, v$ lies in
$\mathcal{A}_V$. -/
theorem min_abs_le_div_exp_agmonDist_of_mem_allowedRegion
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u v : V} (huv : u ∈ allowedRegion W E ∨ v ∈ allowedRegion W E) :
    min |φ u| |φ v| ≤ linfNorm φ / Real.exp (agmonDist G W E u v) := by
  rcases huv with hu | hv
  · by_cases hv : v ∈ allowedRegion W E
    · rw [agmonDist_eq_zero_of_mem_allowedRegion G hu hv, Real.exp_zero, div_one]
      exact (min_le_left _ _).trans (abs_le_linfNorm φ u)
    · rw [agmonDist_comm]
      exact (min_le_right _ _).trans (abs_le_div_exp_agmonDist_of_mem_allowedRegion G hφ hv hu)
  · by_cases hu : u ∈ allowedRegion W E
    · rw [agmonDist_eq_zero_of_mem_allowedRegion G hu hv, Real.exp_zero, div_one]
      exact (min_le_left _ _).trans (abs_le_linfNorm φ u)
    · exact (min_le_left _ _).trans (abs_le_div_exp_agmonDist_of_mem_allowedRegion G hφ hu hv)

/-- Two-point Agmon estimate on $(V \times V) \setminus (\mathcal{F}_V \times \mathcal{F}_V)$. -/
theorem min_abs_le_div_exp_agmonDist_of_not_mem_forbidden_prod
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u v : V} (huv : ¬ (u ∈ forbiddenRegion W E ∧ v ∈ forbiddenRegion W E)) :
    min |φ u| |φ v| ≤ linfNorm φ / Real.exp (agmonDist G W E u v) := by
  have hor : u ∈ allowedRegion W E ∨ v ∈ allowedRegion W E := by
    rw [← notMem_forbiddenRegion_iff W E u, ← notMem_forbiddenRegion_iff W E v]
    exact not_and_or.mp huv
  exact min_abs_le_div_exp_agmonDist_of_mem_allowedRegion G hφ hor

/-- Two-point Agmon estimate with $\ell^\infty(\mathcal{A}_V)$ norm whenever at least one of $u, v$
lies in $\mathcal{A}_V$. -/
theorem min_abs_le_div_exp_agmonDist_allowed_eq
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u v : V} (huv : u ∈ allowedRegion W E ∨ v ∈ allowedRegion W E) :
    min |φ u| |φ v| ≤ linfNormOn (allowedRegion W E) φ / Real.exp (agmonDist G W E u v) := by
  rw [← linfNorm_eq_linfNormOn_allowedRegion G W E φ hφ]
  exact min_abs_le_div_exp_agmonDist_of_mem_allowedRegion G hφ huv

end TwoPointAgmon

section RepairedAgmon

private lemma abs_le_div_exp_correctedAgmonDirectedDist₁
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    {W : V → ℝ} {E : ℝ} {φ : V → ℝ} (hφ : IsSchrodingerSolution G W E φ)
    {u : V} (hu : u ∈ forbiddenRegion W E) (v : V) :
    |φ u| ≤ linfNorm φ / Real.exp (correctedAgmonDirectedDist₁ G W E u v) := by
  by_cases h0 : φ u = 0
  · rw [h0, abs_zero]
    exact div_nonneg (linfNorm_nonneg φ) (Real.exp_pos _).le
  · obtain ⟨w, p, hp, hstop, hbound⟩ :=
      exists_walk_correctedStop_of_forbidden G hφ hu h0 v
    have hdist : correctedAgmonDirectedDist₁ G W E u v ≤ correctedAgmonWalkCost G W E p v :=
      correctedAgmonDirectedDist₁_le_of_walk G p hp hstop
    have hexp :
        Real.exp (-correctedAgmonWalkCost G W E p v) ≤
          Real.exp (-correctedAgmonDirectedDist₁ G W E u v) :=
      Real.exp_le_exp.mpr (neg_le_neg hdist)
    calc
      |φ u| ≤ Real.exp (-correctedAgmonWalkCost G W E p v) * |φ w| := hbound
      _ ≤ Real.exp (-correctedAgmonWalkCost G W E p v) * linfNorm φ :=
        mul_le_mul_of_nonneg_left (abs_le_linfNorm φ w) (Real.exp_pos _).le
      _ ≤ Real.exp (-correctedAgmonDirectedDist₁ G W E u v) * linfNorm φ :=
        mul_le_mul_of_nonneg_right hexp (linfNorm_nonneg φ)
      _ = linfNorm φ / Real.exp (correctedAgmonDirectedDist₁ G W E u v) := by
        rw [Real.exp_neg, inv_mul_eq_div]

/-- Global repaired two-point Agmon estimate valid for all pairs $u, v \in V$:
$\min\{|\phi(u)|, |\phi(v)|\} \le \|\phi\|_{\ell^\infty(V)} / e^{\tilde{\rho}(u, v)}$. -/
theorem min_abs_le_div_exp_correctedAgmonDist
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    (W : V → ℝ) (E : ℝ) (φ : V → ℝ) (hφ : IsSchrodingerSolution G W E φ) (u v : V) :
    min |φ u| |φ v| ≤ linfNorm φ / Real.exp (correctedAgmonDist G W E u v) := by
  by_cases huv : u ∈ forbiddenRegion W E ∧ v ∈ forbiddenRegion W E
  · rcases huv with ⟨hu, hv⟩
    rw [correctedAgmonDist_eq_min_of_mem_forbidden G hu hv]
    rcases le_total
        (correctedAgmonDirectedDist₁ G W E u v)
        (correctedAgmonDirectedDist₁ G W E v u) with hle | hle
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans (abs_le_div_exp_correctedAgmonDirectedDist₁ G hφ hu v)
    · rw [min_eq_right hle]
      exact (min_le_right _ _).trans (abs_le_div_exp_correctedAgmonDirectedDist₁ G hφ hv u)
  · rw [correctedAgmonDist_eq_agmonDist_of_not_mem_forbidden G huv]
    exact min_abs_le_div_exp_agmonDist_of_not_mem_forbidden_prod G hφ huv

/-- Global repaired two-point Agmon estimate with $\ell^\infty(\mathcal{A}_V)$ norm on the
right-hand side for all $u, v \in V$. -/
theorem min_abs_le_div_exp_correctedAgmonDist_allowed_eq
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    (W : V → ℝ) (E : ℝ) (φ : V → ℝ) (hφ : IsSchrodingerSolution G W E φ) (u v : V) :
    min |φ u| |φ v| ≤
      linfNormOn (allowedRegion W E) φ / Real.exp (correctedAgmonDist G W E u v) := by
  rw [← linfNorm_eq_linfNormOn_allowedRegion G W E φ hφ]
  exact min_abs_le_div_exp_correctedAgmonDist G W E φ hφ u v

private lemma abs_le_div_exp_sInf_agmonDist
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    (W : V → ℝ) (E : ℝ) (φ : V → ℝ) (hφ : IsSchrodingerSolution G W E φ)
    (hne : (allowedRegion W E).Nonempty) (x : V) :
    |φ x| ≤ linfNorm φ /
      Real.exp (sInf ((fun a ↦ agmonDist G W E x a) '' allowedRegion W E)) := by
  obtain ⟨a, ha⟩ := hne
  have hbdd : BddBelow ((fun b ↦ agmonDist G W E x b) '' allowedRegion W E) :=
    ⟨0, fun r ⟨b, _, hr⟩ ↦ hr ▸ agmonDist_nonneg G W E x b⟩
  have hle : sInf ((fun b ↦ agmonDist G W E x b) '' allowedRegion W E) ≤
      agmonDist G W E x a :=
    csInf_le hbdd ⟨a, ha, rfl⟩
  by_cases hx : x ∈ allowedRegion W E
  · have hzero_dist : agmonDist G W E x a = 0 :=
      agmonDist_eq_zero_of_mem_allowedRegion G hx ha
    have hnonneg : 0 ≤ sInf ((fun b ↦ agmonDist G W E x b) '' allowedRegion W E) :=
      Real.sInf_nonneg fun r ⟨b, _, hr⟩ ↦ hr ▸ agmonDist_nonneg G W E x b
    have hsInf0 : sInf ((fun b ↦ agmonDist G W E x b) '' allowedRegion W E) = 0 :=
      le_antisymm (hle.trans hzero_dist.le) hnonneg
    rw [hsInf0, Real.exp_zero, div_one]
    exact abs_le_linfNorm φ x
  · calc
      |φ x| ≤ linfNorm φ / Real.exp (agmonDist G W E x a) :=
        abs_le_div_exp_agmonDist_of_mem_allowedRegion G hφ hx ha
      _ ≤ linfNorm φ /
          Real.exp (sInf ((fun b ↦ agmonDist G W E x b) '' allowedRegion W E)) :=
        div_le_div_of_nonneg_left (linfNorm_nonneg φ) (Real.exp_pos _) (Real.exp_le_exp.mpr hle)

/-- Two-point Agmon decay bound in terms of the maximum distance from $u$ and $v$ to the
nonempty allowed region $\mathcal{A}_V$. -/
theorem min_abs_le_div_exp_max_agmonDist_allowedRegion
    {V : Type*} (G : SimpleGraph V) [Fintype V]
    (W : V → ℝ) (E : ℝ) (φ : V → ℝ) (hφ : IsSchrodingerSolution G W E φ)
    (hne : (allowedRegion W E).Nonempty) (u v : V) :
    min |φ u| |φ v| ≤ linfNorm φ / Real.exp
      (max (sInf ((fun a ↦ agmonDist G W E u a) '' allowedRegion W E))
           (sInf ((fun a ↦ agmonDist G W E v a) '' allowedRegion W E))) := by
  rcases le_total
      (sInf ((fun a ↦ agmonDist G W E u a) '' allowedRegion W E))
      (sInf ((fun a ↦ agmonDist G W E v a) '' allowedRegion W E)) with hle | hle
  · rw [max_eq_right hle]
    exact (min_le_right _ _).trans (abs_le_div_exp_sInf_agmonDist G W E φ hφ hne v)
  · rw [max_eq_left hle]
    exact (min_le_left _ _).trans (abs_le_div_exp_sInf_agmonDist G W E φ hφ hne u)

end RepairedAgmon

section Remark2Witness

/-- The 3-vertex path graph $0 \sim 1 \sim 2$. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

/-- Potential $W = (-1/2, 2, -1/2)$ on `pathGraph3` separating the allowed region $\{0, 2\}$ by a
forbidden barrier vertex $1$. -/
noncomputable def potential3 : Fin 3 → ℝ :=
  ![(-1 : ℝ) / 2, 2, (-1 : ℝ) / 2]

/-- Zero-energy eigenfunction $\phi = (1, 1/2, 1)$ for `potential3` on `pathGraph3`. -/
noncomputable def eigenfun3 : Fin 3 → ℝ :=
  ![1, 1 / 2, 1]

/-- The 3-vertex path graph `pathGraph3` is connected. -/
theorem pathGraph3_connected : pathGraph3.Connected := by
  refine ⟨fun i j ↦ ?_⟩
  have hreach : ∀ k : Fin 3, pathGraph3.Reachable 0 k := by
    intro k
    fin_cases k
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp [pathGraph3])
    · exact (Adj.reachable (by simp [pathGraph3] : pathGraph3.Adj 0 1)).trans
        (Adj.reachable (by simp [pathGraph3] : pathGraph3.Adj 1 2))
  exact (hreach i).symm.trans (hreach j)

/-- The function `eigenfun3` solves $(L + W)\phi = 0$ on `pathGraph3` with potential
`potential3`. -/
theorem isSchrodingerSolution_pathGraph3 :
    IsSchrodingerSolution pathGraph3 potential3 0 eigenfun3 := by
  classical
  intro v
  rw [discreteLaplacian_def]
  have hneigh : ∀ f : Fin 3 → ℝ,
      ∑ w ∈ pathGraph3.neighborFinset v, f w =
        ∑ w : Fin 3, if pathGraph3.Adj v w then f w else 0 := by
    intro f
    have hset : pathGraph3.neighborFinset v = Finset.univ.filter (pathGraph3.Adj v) := by
      ext w
      simp
    rw [hset, Finset.sum_filter]
  have hdeg : (pathGraph3.degree v : ℝ) =
      ∑ w : Fin 3, if pathGraph3.Adj v w then (1 : ℝ) else 0 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
    simpa using hneigh (fun _ ↦ (1 : ℝ))
  rw [hdeg, hneigh]
  simp only [Fin.sum_univ_three]
  fin_cases v <;> simp [pathGraph3, potential3, eigenfun3] <;> norm_num

/-- Connected 3-vertex path graph witness whose allowed-region vertices `0` and `2` attain the
global $\ell^\infty$ norm of `eigenfun3`, while every walk between `0` and `2` traverses the
forbidden vertex `1`. -/
theorem remark2_disconnected_allowedRegion_witness :
    (0 : Fin 3) ∈ allowedRegion potential3 0 ∧
    (2 : Fin 3) ∈ allowedRegion potential3 0 ∧
    |eigenfun3 0| = linfNorm eigenfun3 ∧
    |eigenfun3 2| = linfNorm eigenfun3 ∧
    ∀ p : pathGraph3.Walk 0 2, ∃ v ∈ p.support, v ∈ forbiddenRegion potential3 0 := by
  have h0_mem : (0 : Fin 3) ∈ allowedRegion potential3 0 := by
    rw [mem_allowedRegion_iff]
    norm_num [potential3]
  have h2_mem : (2 : Fin 3) ∈ allowedRegion potential3 0 := by
    rw [mem_allowedRegion_iff]
    norm_num [potential3]
  have hnorm_le : linfNorm eigenfun3 ≤ 1 := by
    rw [linfNorm_def, linfNormOn_def]
    refine csSup_le (Set.univ_nonempty.image _) fun r hr ↦ ?_
    rcases hr with ⟨i, _, rfl⟩
    fin_cases i <;> norm_num [eigenfun3]
  have h0_norm : |eigenfun3 0| = linfNorm eigenfun3 :=
    le_antisymm (abs_le_linfNorm eigenfun3 0) (by norm_num [eigenfun3]; exact hnorm_le)
  have h2_norm : |eigenfun3 2| = linfNorm eigenfun3 :=
    le_antisymm (abs_le_linfNorm eigenfun3 2) (by norm_num [eigenfun3]; exact hnorm_le)
  refine ⟨h0_mem, h2_mem, h0_norm, h2_norm, fun p ↦ ?_⟩
  cases p with
  | @cons _ w _ hadj q =>
    have hw1 : w = 1 := by
      fin_cases w
      · norm_num [pathGraph3] at hadj
      · rfl
      · norm_num [pathGraph3] at hadj
    subst hw1
    refine ⟨1, ?_, ?_⟩
    · cases q with
      | cons _ _ => simp
    · rw [mem_forbiddenRegion_iff]
      norm_num [potential3]

end Remark2Witness

end Papers.arxiv_2405_07118
