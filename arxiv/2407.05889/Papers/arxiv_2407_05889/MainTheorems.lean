module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Pranshu Gupta,
   Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia, "Dirac's theorem for graphs of
   bounded bandwidth", arXiv:2407.05889v1, https://arxiv.org/abs/2407.05889v1, DOI:
   https://doi.org/10.37236/13474. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Conjectures
public import Papers.arxiv_2407_05889.Constructions

import Mathlib.Data.Fin.Tuple.Sort
import Papers.arxiv_2407_05889.GreedyAlgorithm

/-!
# Main Theorems for Bounded-Bandwidth Spanning Subdivisions and Hamiltonicity

This module formalizes the main theorems, boundary witnesses and sharp formulations, remarks,
degree-sequence comparisons, conjecture comparisons, and joint intended-domain non-vacuity
witnesses of *Dirac's theorem for graphs of bounded bandwidth* (`main.tex`):

1. **Path-power spanning subdivision lemma**:
   `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_graphPower_pathGraph` establishes that
   `(pathGraph n).graphPower ℓ` contains a spanning subdivision of `K_{2, ℓ}` rooted at `0` and
   `n - 1` whenever `1 ≤ ℓ` and `ℓ + 2 ≤ n`.
2. **Theorem 3 boundary witnesses and sharp formulations**:
   - Boundary witnesses for `ℓ + 2 ≤ n ≤ k + 1` (`ncard_neighborSet_graphPower_pathGraph_ne_of_le`,
     `erratum_one_concrete_disproof_three_three_one`,
     `ncard_neighborSet_graphPower_pathGraph_all_eq_of_succ`,
     `erratum_one_concrete_disproof_three_two_one`).
   - Full-range formulation across `1 ≤ ℓ ≤ k`, `ℓ + 2 ≤ n`:
     `isRootedKTwoLSpanningSubdivision_fin_of_hasEffectiveMinDegree`,
     `isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree`,
     `isRootedKTwoLSpanningSubdivision_of_le_bandwidthEffectiveMinDegree`,
     `isRootedKTwoLSpanningSubdivision_fin_of_hasBandwidthEffectiveMinDegree`.
   - Unique degree-`k` endpoints formulation (`k + 2 ≤ n`):
     `exists_deg_eq_isRootedKTwoLSpanningSubdivision`,
     `exists_deg_eq_isRootedKTwoLSpanningSubdivision_of_le`.
   - Corollaries (`ℓ = 1` Hamiltonian path): `hasHamiltonianPath_of_hasBandwidthEffectiveMinDegree`,
     `hasHamiltonianPath_of_le_bandwidthEffectiveMinDegree`.
3. **Theorem 2 and remarks (`main.tex:66-69, 73, 74, 77`)**:
   - Main Hamiltonicity theorems: `isHamiltonian_of_hasBandwidthEffectiveMinDegree`,
     `isHamiltonian_of_le_bandwidthEffectiveMinDegree`.
   - Special-range direct proofs: `isHamiltonian_of_hasBandwidthEffectiveMinDegree_three` (`n = 3`),
     `isHamiltonian_of_hasBandwidthEffectiveMinDegree_dirac` (`k < n ≤ 2 * k`),
     `isHamiltonian_of_hasBandwidthEffectiveMinDegree_posa` (`4 ≤ k`, `2 * k + 1 ≤ n ≤ 2 * k + 4`).
   - Pósa remark counterexamples on `(pathGraph n).graphPower k` for
     `(n, k) ∈ {(6, 2), (7, 2), (8, 2), (10, 3)}`: `graphPower_pathGraph_fails_posa_two`,
     `graphPower_pathGraph_fails_posa_ten_three`, `graphPower_pathGraph_fails_posa_counterexamples`.
   - Optimality summaries: `cycle_optimality_extremalConstructionGraph`,
     `general_optimality_extremalConstructionGraph`.
4. **Degree comparison (`main.tex:116`)**:
   `hasEffectiveMinDegree_degree_comparison`, `comparison_boundary_counterexample_five_four_two`,
   `comparison_boundary_counterexample_six_four_two`.
5. **Conjecture comparisons (`main.tex:244-248`)**:
   - `hasEffectiveMinDegree_imp_halfDegree_iff` (and vacuous `Fin 0` note),
     `isHamiltonian_of_pathPowerHalfDegreeConjecture_ge_five_four`,
     `thm_cycle_of_pathPowerHalfDegreeConjecture`, `pathPowerSevenFourSubgraph_strictness_witness`.
   - `degSeq_incomparable_pathPowerHalfDegree`.
   - `MirroredDegSeqConjectureAt`, `MirroredDegSeqConjecture`,
     `mirroredDegSeqConjecture_imp_pathPowerHalfDegree`,
     `mirroredDegSeqConjecture_imp_cyclePower_add_two`.
6. **Joint intended-domain non-vacuity**:
   `properPathPowerSubgraphTenThree_nonvacuity`.

## Main declarations

* `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_graphPower_pathGraph`
* `Papers.arxiv_2407_05889.ncard_neighborSet_graphPower_pathGraph_ne_of_le`,
  `Papers.arxiv_2407_05889.erratum_one_concrete_disproof_three_three_one`,
  `Papers.arxiv_2407_05889.ncard_neighborSet_graphPower_pathGraph_all_eq_of_succ`,
  `Papers.arxiv_2407_05889.erratum_one_concrete_disproof_three_two_one`
* `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_fin_of_hasEffectiveMinDegree`,
  `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree`,
  `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_of_le_bandwidthEffectiveMinDegree`,
  `Papers.arxiv_2407_05889.isRootedKTwoLSpanningSubdivision_fin_of_hasBandwidthEffectiveMinDegree`,
  `Papers.arxiv_2407_05889.exists_deg_eq_isRootedKTwoLSpanningSubdivision`,
  `Papers.arxiv_2407_05889.exists_deg_eq_isRootedKTwoLSpanningSubdivision_of_le`,
  `Papers.arxiv_2407_05889.hasHamiltonianPath_of_hasBandwidthEffectiveMinDegree`,
  `Papers.arxiv_2407_05889.hasHamiltonianPath_of_le_bandwidthEffectiveMinDegree`
* `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree`,
  `Papers.arxiv_2407_05889.isHamiltonian_of_le_bandwidthEffectiveMinDegree`,
  `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree_three`,
  `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree_dirac`,
  `Papers.arxiv_2407_05889.isHamiltonian_of_hasBandwidthEffectiveMinDegree_posa`,
  `Papers.arxiv_2407_05889.graphPower_pathGraph_fails_posa_two`,
  `Papers.arxiv_2407_05889.graphPower_pathGraph_fails_posa_ten_three`,
  `Papers.arxiv_2407_05889.graphPower_pathGraph_fails_posa_counterexamples`,
  `Papers.arxiv_2407_05889.cycle_optimality_extremalConstructionGraph`,
  `Papers.arxiv_2407_05889.general_optimality_extremalConstructionGraph`
* `Papers.arxiv_2407_05889.hasEffectiveMinDegree_degree_comparison`,
  `Papers.arxiv_2407_05889.comparison_boundary_counterexample_five_four_two`,
  `Papers.arxiv_2407_05889.comparison_boundary_counterexample_six_four_two`
* `Papers.arxiv_2407_05889.hasEffectiveMinDegree_imp_halfDegree_iff`,
  `Papers.arxiv_2407_05889.hasEffectiveMinDegree_imp_halfDegree_zero`,
  `Papers.arxiv_2407_05889.isHamiltonian_of_pathPowerHalfDegreeConjecture_ge_five_four`,
  `Papers.arxiv_2407_05889.thm_cycle_of_pathPowerHalfDegreeConjecture`,
  `Papers.arxiv_2407_05889.pathPowerSevenFourSubgraph_strictness_witness`,
  `Papers.arxiv_2407_05889.degSeq_incomparable_pathPowerHalfDegree`,
  `Papers.arxiv_2407_05889.MirroredDegSeqConjectureAt`,
  `Papers.arxiv_2407_05889.MirroredDegSeqConjecture`,
  `Papers.arxiv_2407_05889.mirroredDegSeqConjecture_imp_pathPowerHalfDegree`,
  `Papers.arxiv_2407_05889.mirroredDegSeqConjecture_imp_cyclePower_add_two`
* `Papers.arxiv_2407_05889.properPathPowerSubgraphTenThree_nonvacuity`

## Source correspondence

* Theorem 3 (`main.tex:85-88`) and Example 4 (`main.tex:93-103`): Section 2 and Section 3
  optimality.
* Theorem 2 (`main.tex:66-69`) and remarks (`main.tex:73, 74, 77`): Section 3.
* `main.tex:116` (Theorem 3 vs Theorem 5): Section 4.
* `main.tex:244-248` (Conjecture 6, Conjecture 1, Theorem 2, Theorem 5): Section 5.

## Formalization notes

* **Theorem 3 (`main.tex:85-88`)**: the clause "rooted at its two vertices of degree `k`" fails
  whenever `ℓ + 2 ≤ n ≤ k + 1`: for `n ≤ k` every vertex of `(pathGraph n).graphPower k` has
  degree `n - 1 < k` (zero degree-`k` vertices), and for `n = k + 1` with `ℓ + 1 ≤ k` all
  `k + 1 ≥ 3` vertices have degree `k`. Formalized across all `n ≥ ℓ + 2` by existential
  endpoint-rooted form and under `k + 2 ≤ n` for unique degree-`k` endpoints.
* **Comparison threshold note (`main.tex:116`)**: `deg(v_i) = k + i - 1` (`i ∈ [ℓ]`) and the
  Theorem 5 inequality hold from `k + ℓ ≤ n` (failing at `n = k + ℓ - 1`, e.g. `(5, 4, 2)`),
  while `deg(v_i) ≥ k + ℓ` on `i ∈ [k] \ [ℓ]` requires `k + ℓ + 1 ≤ n` (failing at `n = k + ℓ`,
  e.g. `(6, 4, 2)`).
* **Pointwise Conjecture 6 vs Theorem 2 note (`main.tex:245`)**: the pointwise degree implication
  holds on `1 ≤ n` iff `5 ≤ n ∧ 4 ≤ k` (while `n = 0` holds vacuously over empty `Fin 0`).
-/

@[expose] public section

namespace Papers.arxiv_2407_05889

open SimpleGraph

/-! ### 1. Path-Power Spanning Subdivision Lemma -/

private def strideWalk (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ (steps start : ℕ) (hbound : start + steps * ℓ < n),
      ((pathGraph n).graphPower ℓ).Walk ⟨start, by omega⟩ ⟨start + steps * ℓ, hbound⟩
  | 0, start, hbound =>
    (Walk.nil : ((pathGraph n).graphPower ℓ).Walk ⟨start, by omega⟩ ⟨start, by omega⟩).copy
      rfl (Fin.ext (by simp))
  | steps + 1, start, hbound =>
    have hmul : (steps + 1) * ℓ = ℓ + steps * ℓ := by ring
    have hadj : ((pathGraph n).graphPower ℓ).Adj ⟨start, by omega⟩ ⟨start + ℓ, by omega⟩ := by
      rw [graphPower_pathGraph_adj]
      exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega⟩
    let w := strideWalk n ℓ hℓ steps (start + ℓ) (by omega)
    (Walk.cons hadj w).copy rfl (Fin.ext (by dsimp; omega))

private lemma strideWalk_mem_support (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ (steps start : ℕ) (hbound : start + steps * ℓ < n) (x : Fin n),
      x ∈ (strideWalk n ℓ hℓ steps start hbound).support ↔
        ∃ r ≤ steps, x.val = start + r * ℓ
  | 0, start, hbound, x => by
    simp only [strideWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton, Fin.ext_iff,
      Nat.le_zero]
    constructor
    · intro h; exact ⟨0, rfl, by simpa using h⟩
    · rintro ⟨r, rfl, h⟩; simpa using h
  | steps + 1, start, hbound, x => by
    have hmul : (steps + 1) * ℓ = ℓ + steps * ℓ := by ring
    simp only [strideWalk, Walk.support_copy, Walk.support_cons, List.mem_cons]
    rw [strideWalk_mem_support n ℓ hℓ steps (start + ℓ) (by omega) x]
    constructor
    · rintro (rfl | ⟨r, hr, hval⟩)
      · exact ⟨0, Nat.zero_le _, by simp⟩
      · have hr1 : (r + 1) * ℓ = ℓ + r * ℓ := by ring
        exact ⟨r + 1, Nat.succ_le_succ hr, by omega⟩
    · rintro ⟨r, hr, hval⟩
      rcases r with _ | r
      · left; exact Fin.ext (by simpa using hval)
      · right; refine ⟨r, Nat.le_of_succ_le_succ hr, ?_⟩
        have hr1 : (r + 1) * ℓ = ℓ + r * ℓ := by ring
        omega

private lemma strideWalk_isPath (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∀ (steps start : ℕ) (hbound : start + steps * ℓ < n),
      (strideWalk n ℓ hℓ steps start hbound).IsPath
  | 0, start, hbound => by
    simp only [strideWalk, Walk.isPath_copy]
    exact Walk.IsPath.nil
  | steps + 1, start, hbound => by
    have hmul : (steps + 1) * ℓ = ℓ + steps * ℓ := by ring
    simp only [strideWalk, Walk.isPath_copy, Walk.cons_isPath_iff]
    refine ⟨strideWalk_isPath n ℓ hℓ steps (start + ℓ) (by omega), fun hmem ↦ ?_⟩
    rw [strideWalk_mem_support n ℓ hℓ steps (start + ℓ) (by omega)] at hmem
    rcases hmem with ⟨r, _, hval⟩
    dsimp at hval
    omega

/-- For `1 ≤ ℓ` and `ℓ + 2 ≤ n`, the `ℓ`-th power `(pathGraph n).graphPower ℓ` contains a
spanning subdivision of `K_{2, ℓ}` rooted at the two endpoints `0` and `n - 1`. -/
theorem isRootedKTwoLSpanningSubdivision_graphPower_pathGraph {n ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hn : ℓ + 2 ≤ n) :
    ((pathGraph n).graphPower ℓ).IsRootedKTwoLSpanningSubdivision ℓ
      ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨n - 1, by omega⟩
  have huv : u ≠ v := Fin.ext_iff.ne.mpr (by dsimp [u, v]; omega)
  let len : Fin ℓ → ℕ := fun j ↦ (n - 2 - (1 + j.val)) / ℓ
  have hlen_bound : ∀ j : Fin ℓ, 1 + j.val + len j * ℓ ≤ n - 2 := fun j ↦ by
    have hmul : len j * ℓ ≤ n - 2 - (1 + j.val) := Nat.div_mul_le_self _ ℓ
    have hj : j.val < ℓ := j.isLt
    omega
  let s : Fin ℓ → Fin n := fun j ↦ ⟨1 + j.val, by have := j.isLt; omega⟩
  let t : Fin ℓ → Fin n := fun j ↦ ⟨1 + j.val + len j * ℓ, by have := hlen_bound j; omega⟩
  let P : ∀ j : Fin ℓ, ((pathGraph n).graphPower ℓ).Walk (s j) (t j) :=
    fun j ↦ strideWalk n ℓ hℓ (len j) (1 + j.val) (by have := hlen_bound j; omega)
  have hsupp : ∀ j (x : Fin n),
      x ∈ (P j).support ↔ ∃ r ≤ len j, x.val = 1 + j.val + r * ℓ :=
    fun j x ↦ strideWalk_mem_support n ℓ hℓ (len j) (1 + j.val) _ x
  refine IsRootedKTwoLSpanningSubdivision.of_paths huv P
    (fun j ↦ strideWalk_isPath n ℓ hℓ (len j) (1 + j.val) _)
    (fun j₁ j₂ hjne ↦ List.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_)
    (fun z ↦ ?_) (fun j ↦ .inr ?_) (fun j ↦ .inr ?_)
    (fun j hu ↦ ?_) (fun j hv ↦ ?_) (fun j ↦ ?_)
  · rw [hsupp] at hx₁ hx₂
    rcases hx₁ with ⟨r₁, _, hval₁⟩
    rcases hx₂ with ⟨r₂, _, hval₂⟩
    have hm₁ : (x.val - 1) % ℓ = j₁.val := by
      rw [show x.val - 1 = j₁.val + r₁ * ℓ by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt j₁.isLt]
    have hm₂ : (x.val - 1) % ℓ = j₂.val := by
      rw [show x.val - 1 = j₂.val + r₂ * ℓ by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt j₂.isLt]
    exact hjne (Fin.ext (hm₁.symm.trans hm₂))
  · by_cases hz0 : z.val = 0
    · exact .inl (Fin.ext hz0)
    · by_cases hzn : z.val = n - 1
      · exact .inr (.inl (Fin.ext hzn))
      · have hz_ge : 1 ≤ z.val := by omega
        have hz_le : z.val ≤ n - 2 := by have := z.isLt; omega
        let j : Fin ℓ := ⟨(z.val - 1) % ℓ, Nat.mod_lt _ hℓ⟩
        let r : ℕ := (z.val - 1) / ℓ
        have hr_eq : z.val = 1 + j.val + r * ℓ := by
          have hdm := Nat.div_add_mod (z.val - 1) ℓ
          rw [Nat.mul_comm ℓ] at hdm
          dsimp [j, r]
          omega
        have hr_le : r ≤ len j := by
          refine (Nat.le_div_iff_mul_le hℓ).mpr ?_
          omega
        exact .inr (.inr ⟨j, (hsupp j z).mpr ⟨r, hr_le, hr_eq⟩⟩)
  · rw [graphPower_pathGraph_adj]
    have hj : j.val < ℓ := j.isLt
    exact ⟨Fin.ext_iff.ne.mpr (by dsimp [u, s]; omega), by dsimp [u, s]; omega⟩
  · rw [graphPower_pathGraph_adj]
    have hlt_rem : n - 2 - (1 + j.val) < len j * ℓ + ℓ := by
      have h1 := Nat.div_add_mod (n - 2 - (1 + j.val)) ℓ
      have h2 := Nat.mod_lt (n - 2 - (1 + j.val)) hℓ
      rw [Nat.mul_comm ℓ] at h1
      dsimp [len]
      omega
    have hbd := hlen_bound j
    exact ⟨Fin.ext_iff.ne.mpr (by dsimp [t, v]; omega), by dsimp [t, v]; omega⟩
  · rw [hsupp] at hu
    rcases hu with ⟨r, _, hval⟩
    dsimp [u] at hval
    omega
  · rw [hsupp] at hv
    rcases hv with ⟨r, hr, hval⟩
    have hbd := hlen_bound j
    have hmul : r * ℓ ≤ len j * ℓ := Nat.mul_le_mul_right ℓ hr
    dsimp [v] at hval
    omega
  · refine ⟨s j, (P j).start_mem_support, ?_, ?_⟩
    · exact Fin.ext_iff.ne.mpr (by dsimp [s, u]; omega)
    · have hj : j.val < ℓ := j.isLt
      exact Fin.ext_iff.ne.mpr (by dsimp [s, v]; omega)

/-! ### 2. Theorem 3, Boundary Witnesses, and Sharp Formulations -/

private lemma ncard_neighborSet_comap_eq {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (w : W) :
    ((G.comap e).neighborSet w).ncard = (G.neighborSet (e w)).ncard := by
  let hiso : G.comap e ≃g G := Iso.comap e G
  rw [← Set.ncard_image_of_injective _ hiso.injective, hiso.image_neighborSet]
  rfl

/-- **Boundary witness (`n ≤ k`)**: for `1 ≤ ℓ ≤ k` and `ℓ + 2 ≤ n ≤ k`,
`(pathGraph n).graphPower k` satisfies all remaining hypotheses of Theorem 3
(`HasBandwidthEffectiveMinDegree k (k + ℓ)` and `↑(k + ℓ) ≤ bandwidthEffectiveMinDegree k`), yet no
vertex has degree `k` and no degree-`k`-rooted spanning subdivision exists. -/
theorem ncard_neighborSet_graphPower_pathGraph_ne_of_le {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : ℓ + 2 ≤ n) (hnk : n ≤ k) :
    ((pathGraph n).graphPower k).HasBandwidthEffectiveMinDegree k (k + ℓ) ∧
      ((k + ℓ : ℕ) : ℕ∞) ≤ ((pathGraph n).graphPower k).bandwidthEffectiveMinDegree k ∧
      ((pathGraph n).graphPower k).IsRootedKTwoLSpanningSubdivision ℓ
        ⟨0, by omega⟩ ⟨n - 1, by omega⟩ ∧
      (∀ v : Fin n, (((pathGraph n).graphPower k).neighborSet v).ncard ≠ k) ∧
      ¬ ∃ u v : Fin n, u ≠ v ∧
        (∀ w : Fin n, (((pathGraph n).graphPower k).neighborSet w).ncard = k ↔ w = u ∨ w = v) ∧
        ((pathGraph n).graphPower k).IsRootedKTwoLSpanningSubdivision ℓ u v := by
  have hno : ∀ v : Fin n, (((pathGraph n).graphPower k).neighborSet v).ncard ≠ k := fun v ↦ by
    rw [ncard_neighborSet_graphPower_pathGraph]
    have hv : v.val < n := v.isLt
    omega
  have hsub : ((pathGraph n).graphPower k).IsRootedKTwoLSpanningSubdivision ℓ
      ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    (isRootedKTwoLSpanningSubdivision_graphPower_pathGraph hℓ hn).mono
      (graphPower_mono le_rfl hℓk)
  refine ⟨hasBandwidthEffectiveMinDegree_graphPower_pathGraph n k (k + ℓ), ?_, hsub, hno, ?_⟩
  · rw [bandwidthEffectiveMinDegree_graphPower_pathGraph]; exact le_top
  · rintro ⟨u, _, _, hdeg, _⟩
    exact hno u ((hdeg u).mpr (.inl rfl))

/-- **Concrete boundary witness (`(n, k, ℓ) = (3, 3, 1)`)**: `(pathGraph 3).graphPower 3`
satisfies `1 ≤ 1 ≤ 3`, `1 + 2 ≤ 3`, `HasBandwidthEffectiveMinDegree 3 4`, and
`4 ≤ bandwidthEffectiveMinDegree 3`, yet admits no pair `{u, v}` of degree-`3` vertices. -/
theorem erratum_one_concrete_disproof_three_three_one :
    (1 ≤ 1 ∧ 1 ≤ 3 ∧ 1 + 2 ≤ 3) ∧
      ((pathGraph 3).graphPower 3).HasBandwidthEffectiveMinDegree 3 (3 + 1) ∧
      ((3 + 1 : ℕ) : ℕ∞) ≤ ((pathGraph 3).graphPower 3).bandwidthEffectiveMinDegree 3 ∧
      ¬ ∃ u v : Fin 3, u ≠ v ∧
        (∀ w : Fin 3, (((pathGraph 3).graphPower 3).neighborSet w).ncard = 3 ↔ w = u ∨ w = v) ∧
        ((pathGraph 3).graphPower 3).IsRootedKTwoLSpanningSubdivision 1 u v := by
  obtain ⟨h1, h2, _, _, h5⟩ := ncard_neighborSet_graphPower_pathGraph_ne_of_le
    (n := 3) (k := 3) (ℓ := 1) le_rfl (by decide) le_rfl le_rfl
  exact ⟨⟨le_rfl, by decide, le_rfl⟩, h1, h2, h5⟩

/-- **Boundary witness (`n = k + 1`)**: for `1 ≤ ℓ` and `ℓ + 1 ≤ k`,
`(pathGraph (k + 1)).graphPower k` satisfies all remaining hypotheses of Theorem 3, yet
all `k + 1 ≥ 3` vertices have degree `k`, so no pair `{u, v}` exhausts `{w | deg w = k}`. -/
theorem ncard_neighborSet_graphPower_pathGraph_all_eq_of_succ {k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hk : ℓ + 1 ≤ k) :
    ((pathGraph (k + 1)).graphPower k).HasBandwidthEffectiveMinDegree k (k + ℓ) ∧
      ((k + ℓ : ℕ) : ℕ∞) ≤ ((pathGraph (k + 1)).graphPower k).bandwidthEffectiveMinDegree k ∧
      (∀ v : Fin (k + 1), (((pathGraph (k + 1)).graphPower k).neighborSet v).ncard = k) ∧
      ¬ ∃ u v : Fin (k + 1), u ≠ v ∧
        (∀ w : Fin (k + 1),
          (((pathGraph (k + 1)).graphPower k).neighborSet w).ncard = k ↔ w = u ∨ w = v) ∧
        ((pathGraph (k + 1)).graphPower k).IsRootedKTwoLSpanningSubdivision ℓ u v := by
  have hall : ∀ v : Fin (k + 1),
      (((pathGraph (k + 1)).graphPower k).neighborSet v).ncard = k := fun v ↦ by
    rw [ncard_neighborSet_graphPower_pathGraph]
    have hv : v.val < k + 1 := v.isLt
    omega
  refine ⟨hasBandwidthEffectiveMinDegree_graphPower_pathGraph (k + 1) k (k + ℓ), ?_, hall, ?_⟩
  · rw [bandwidthEffectiveMinDegree_graphPower_pathGraph]; exact le_top
  · rintro ⟨u, v, _, hdeg, _⟩
    have hcard : ({u, v} : Finset (Fin (k + 1))).card ≤ 2 := Finset.card_le_two
    have huniv : 3 ≤ (Finset.univ : Finset (Fin (k + 1))).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    have hne : (Finset.univ \ {u, v} : Finset (Fin (k + 1))).Nonempty := by
      rw [← Finset.card_pos]
      have hle := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (k + 1))) {u, v}
      have hinter : (Finset.univ ∩ ({u, v} : Finset (Fin (k + 1)))).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hcard
      omega
    obtain ⟨w, hw⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rcases (hdeg w).mp (hall w) with hwu | hwv
    · exact hw.2.1 hwu
    · exact hw.2.2 hwv

/-- **Concrete boundary witness (`(n, k, ℓ) = (3, 2, 1)`)**: `(pathGraph 3).graphPower 2`
satisfies `1 ≤ 1 ≤ 2`, `1 + 2 ≤ 3`, `HasBandwidthEffectiveMinDegree 2 3`, and
`3 ≤ bandwidthEffectiveMinDegree 2`, yet all three vertices have degree `2`. -/
theorem erratum_one_concrete_disproof_three_two_one :
    (1 ≤ 1 ∧ 1 ≤ 2 ∧ 1 + 2 ≤ 3) ∧
      ((pathGraph 3).graphPower 2).HasBandwidthEffectiveMinDegree 2 (2 + 1) ∧
      ((2 + 1 : ℕ) : ℕ∞) ≤ ((pathGraph 3).graphPower 2).bandwidthEffectiveMinDegree 2 ∧
      ¬ ∃ u v : Fin 3, u ≠ v ∧
        (∀ w : Fin 3, (((pathGraph 3).graphPower 2).neighborSet w).ncard = 2 ↔ w = u ∨ w = v) ∧
        ((pathGraph 3).graphPower 2).IsRootedKTwoLSpanningSubdivision 1 u v := by
  obtain ⟨h1, h2, _, h4⟩ := ncard_neighborSet_graphPower_pathGraph_all_eq_of_succ
    (k := 2) (ℓ := 1) le_rfl le_rfl
  exact ⟨⟨le_rfl, by decide, le_rfl⟩, h1, h2, h4⟩

/-- Endpoint-rooted `Fin n` version of Theorem 3: if
`G.HasEffectiveMinDegree ((pathGraph n).graphPower k) (k + ℓ)` with `1 ≤ ℓ ≤ k` and `ℓ + 2 ≤ n`,
then `G` contains a spanning subdivision of `K_{2, ℓ}` rooted at `0` and `n - 1`. -/
theorem isRootedKTwoLSpanningSubdivision_fin_of_hasEffectiveMinDegree {n k ℓ : ℕ}
    {G : SimpleGraph (Fin n)} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : ℓ + 2 ≤ n)
    (hdeg : G.HasEffectiveMinDegree ((pathGraph n).graphPower k) (k + ℓ)) :
    G.IsRootedKTwoLSpanningSubdivision ℓ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [hasEffectiveMinDegree_iff] at hdeg
  obtain ⟨hGK, hdeg⟩ := hdeg
  by_cases hlt : n < k + ℓ
  · have hKG : (pathGraph n).graphPower k ≤ G := by
      intro x y hxy
      have hnx : (((pathGraph n).graphPower k).neighborSet x).ncard < k + ℓ := by
        rw [ncard_neighborSet_graphPower_pathGraph]
        have hx : x.val < n := x.isLt
        omega
      have hmin : min (k + ℓ) (((pathGraph n).graphPower k).neighborSet x).ncard =
          (((pathGraph n).graphPower k).neighborSet x).ncard := min_eq_right (le_of_lt hnx)
      have hset : G.neighborSet x = ((pathGraph n).graphPower k).neighborSet x :=
        Set.eq_of_subset_of_ncard_le (neighborSet_mono hGK x) (hmin ▸ hdeg x) (Set.toFinite _)
      have hy : y ∈ ((pathGraph n).graphPower k).neighborSet x := (mem_neighborSet _ _ _).mpr hxy
      rw [← hset, mem_neighborSet] at hy
      exact hy
    exact (isRootedKTwoLSpanningSubdivision_graphPower_pathGraph hℓ hn).mono
      ((graphPower_mono (le_rfl : pathGraph n ≤ pathGraph n) hℓk).trans hKG)
  · have hge : k + ℓ ≤ n := le_of_not_gt hlt
    refine isRootedKTwoLSpanningSubdivision_fin_of_degree_seq hℓ hℓk hn hGK fun i ↦ ?_
    have hi := hdeg i
    rw [ncard_neighborSet_graphPower_pathGraph] at hi
    have hilt : i.val < n := i.isLt
    exact le_trans (by omega) hi

/-- **Theorem 3** (arbitrary carrier `{V : Type*}`): across the full range
`1 ≤ ℓ ≤ k`, `ℓ + 2 ≤ n`, any `n`-vertex graph `G` with `HasBandwidthEffectiveMinDegree k (k + ℓ)`
contains a spanning subdivision of `K_{2, ℓ}` rooted at some two vertices `u, v : V`. -/
theorem isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree {V : Type*}
    {n k ℓ : ℕ} {G : SimpleGraph V} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : ℓ + 2 ≤ n)
    (hnV : Nat.card V = n) (hdeg : G.HasBandwidthEffectiveMinDegree k (k + ℓ)) :
    ∃ u v : V, G.IsRootedKTwoLSpanningSubdivision ℓ u v := by
  rw [hasBandwidthEffectiveMinDegree_iff] at hdeg
  obtain ⟨m, v, hv⟩ := hdeg
  have hmn : m = n := by rw [← hnV, ← Nat.card_fin m]; exact Nat.card_congr v
  subst hmn
  have hsub := isRootedKTwoLSpanningSubdivision_fin_of_hasEffectiveMinDegree hℓ hℓk hn hv
  exact ⟨v ⟨0, by omega⟩, v ⟨m - 1, by omega⟩,
    ((Iso.comap v G).isRootedKTwoLSpanningSubdivision_iff ℓ ⟨0, by omega⟩ ⟨m - 1, by omega⟩).mp
      hsub⟩

/-- **Theorem 3** (`ℕ∞` `bandwidthEffectiveMinDegree` form): for
`1 ≤ ℓ ≤ k`, `ℓ + 2 ≤ n`, and `[Finite V]` with `Nat.card V = n`,
`↑(k + ℓ) ≤ G.bandwidthEffectiveMinDegree k` implies
`∃ u v : V, G.IsRootedKTwoLSpanningSubdivision ℓ u v`. -/
theorem isRootedKTwoLSpanningSubdivision_of_le_bandwidthEffectiveMinDegree {V : Type*} [Finite V]
    {n k ℓ : ℕ} {G : SimpleGraph V} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : ℓ + 2 ≤ n)
    (hnV : Nat.card V = n) (hdeg : ((k + ℓ : ℕ) : ℕ∞) ≤ G.bandwidthEffectiveMinDegree k) :
    ∃ u v : V, G.IsRootedKTwoLSpanningSubdivision ℓ u v :=
  isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree hℓ hℓk hn hnV
    ((coe_le_bandwidthEffectiveMinDegree_iff_of_pos (by omega)).mp hdeg)

/-- **Theorem 3** (`Fin n` specialization). -/
theorem isRootedKTwoLSpanningSubdivision_fin_of_hasBandwidthEffectiveMinDegree {n k ℓ : ℕ}
    {G : SimpleGraph (Fin n)} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : ℓ + 2 ≤ n)
    (hdeg : G.HasBandwidthEffectiveMinDegree k (k + ℓ)) :
    ∃ u v : Fin n, G.IsRootedKTwoLSpanningSubdivision ℓ u v :=
  isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree hℓ hℓk hn (Nat.card_fin n)
    hdeg

/-- **Theorem 3 (`k + 2 ≤ n` unique degree-`k` endpoints form)**: when
`1 ≤ ℓ ≤ k`, `k + 2 ≤ n`, and `Nat.card V = n`, `G.HasBandwidthEffectiveMinDegree k (k + ℓ)` yields
a spanning `K_{2, ℓ}`-subdivision rooted at the unique two vertices `u ≠ v` of degree `k`. -/
theorem exists_deg_eq_isRootedKTwoLSpanningSubdivision {V : Type*} {n k ℓ : ℕ}
    {G : SimpleGraph V} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : k + 2 ≤ n) (hnV : Nat.card V = n)
    (hdeg : G.HasBandwidthEffectiveMinDegree k (k + ℓ)) :
    ∃ u v : V, u ≠ v ∧
      (∀ w : V, (G.neighborSet w).ncard = k ↔ w = u ∨ w = v) ∧
      G.IsRootedKTwoLSpanningSubdivision ℓ u v := by
  rw [hasBandwidthEffectiveMinDegree_iff] at hdeg
  obtain ⟨m, v, hv⟩ := hdeg
  have hmn : m = n := by rw [← hnV, ← Nat.card_fin m]; exact Nat.card_congr v
  subst hmn
  have hsub := isRootedKTwoLSpanningSubdivision_fin_of_hasEffectiveMinDegree hℓ hℓk (by omega) hv
  have hsubV : G.IsRootedKTwoLSpanningSubdivision ℓ (v ⟨0, by omega⟩) (v ⟨m - 1, by omega⟩) :=
    ((Iso.comap v G).isRootedKTwoLSpanningSubdivision_iff ℓ ⟨0, by omega⟩ ⟨m - 1, by omega⟩).mp
      hsub
  refine ⟨v ⟨0, by omega⟩, v ⟨m - 1, by omega⟩, hsubV.ne, fun w ↦ ?_, hsubV⟩
  rw [hasEffectiveMinDegree_iff] at hv
  obtain ⟨hGK, hdeg_m⟩ := hv
  obtain ⟨i, rfl⟩ := v.surjective w
  rw [← ncard_neighborSet_comap_eq v G i]
  have hle_H : ((G.comap v).neighborSet i).ncard ≤
      (((pathGraph m).graphPower k).neighborSet i).ncard :=
    Set.ncard_le_ncard (neighborSet_mono hGK i) (Set.toFinite _)
  have hge_H := hdeg_m i
  rw [ncard_neighborSet_graphPower_pathGraph] at hle_H hge_H
  have hvi_lt : i.val < m := i.isLt
  have hiv : i = ⟨0, by omega⟩ ∨ i = ⟨m - 1, by omega⟩ ↔ i.val = 0 ∨ i.val = m - 1 := by
    simp [Fin.ext_iff]
  rw [show v i = v ⟨0, by omega⟩ ∨ v i = v ⟨m - 1, by omega⟩ ↔
      i = ⟨0, by omega⟩ ∨ i = ⟨m - 1, by omega⟩ by
    simp [v.injective.eq_iff], hiv]
  omega

/-- **Theorem 3** (`ℕ∞` `bandwidthEffectiveMinDegree` form for `k + 2 ≤ n`). -/
theorem exists_deg_eq_isRootedKTwoLSpanningSubdivision_of_le {V : Type*} [Finite V] {n k ℓ : ℕ}
    {G : SimpleGraph V} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hn : k + 2 ≤ n) (hnV : Nat.card V = n)
    (hdeg : ((k + ℓ : ℕ) : ℕ∞) ≤ G.bandwidthEffectiveMinDegree k) :
    ∃ u v : V, u ≠ v ∧
      (∀ w : V, (G.neighborSet w).ncard = k ↔ w = u ∨ w = v) ∧
      G.IsRootedKTwoLSpanningSubdivision ℓ u v :=
  exists_deg_eq_isRootedKTwoLSpanningSubdivision hℓ hℓk hn hnV
    ((coe_le_bandwidthEffectiveMinDegree_iff_of_pos (by omega)).mp hdeg)

/-- **Corollary of Theorem 3 (`ℓ = 1`, `main.tex:90`)**: if `1 ≤ k`, `3 ≤ n`, and
`G.HasBandwidthEffectiveMinDegree k (k + 1)`, then `G` contains a Hamiltonian path. -/
theorem hasHamiltonianPath_of_hasBandwidthEffectiveMinDegree {V : Type*} [DecidableEq V]
    {n k : ℕ} {G : SimpleGraph V} (hk : 1 ≤ k) (hn : 3 ≤ n) (hnV : Nat.card V = n)
    (hdeg : G.HasBandwidthEffectiveMinDegree k (k + 1)) : G.HasHamiltonianPath := by
  obtain ⟨_, _, hsub⟩ :=
    isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree le_rfl hk hn hnV hdeg
  exact hsub.hasHamiltonianPath

/-- **Corollary of Theorem 3 (`ℓ = 1`, `ℕ∞` form)**: if `1 ≤ k`, `3 ≤ n`,
`[Finite V]`, and `↑(k + 1) ≤ G.bandwidthEffectiveMinDegree k`, then `G` has a Hamiltonian path. -/
theorem hasHamiltonianPath_of_le_bandwidthEffectiveMinDegree {V : Type*} [Finite V] [DecidableEq V]
    {n k : ℕ} {G : SimpleGraph V} (hk : 1 ≤ k) (hn : 3 ≤ n) (hnV : Nat.card V = n)
    (hdeg : ((k + 1 : ℕ) : ℕ∞) ≤ G.bandwidthEffectiveMinDegree k) : G.HasHamiltonianPath :=
  hasHamiltonianPath_of_hasBandwidthEffectiveMinDegree hk hn hnV
    ((coe_le_bandwidthEffectiveMinDegree_iff_of_pos (by omega)).mp hdeg)

/-! ### 3. Theorem 2, Remarks, and Optimality -/

/-- **Theorem 2 (`main.tex:66-69`)**: for `2 ≤ k` and `4 ≤ n`, every `n`-vertex
graph `G` with `G.HasBandwidthEffectiveMinDegree k (k + 2)` is Hamiltonian. -/
theorem isHamiltonian_of_hasBandwidthEffectiveMinDegree {V : Type*} [Fintype V] [DecidableEq V]
    {n k : ℕ} {G : SimpleGraph V} (hk : 2 ≤ k) (hn : 4 ≤ n) (hnV : Fintype.card V = n)
    (hdeg : G.HasBandwidthEffectiveMinDegree k (k + 2)) : G.IsHamiltonian := by
  have hnat : Nat.card V = n := Nat.card_eq_fintype_card.trans hnV
  obtain ⟨_, _, hsub⟩ :=
    isRootedKTwoLSpanningSubdivision_of_hasBandwidthEffectiveMinDegree
      (by omega : 1 ≤ 2) hk hn hnat hdeg
  exact hsub.isHamiltonian

/-- **Theorem 2 (`ℕ∞` `bandwidthEffectiveMinDegree` form)**: for `2 ≤ k` and
`4 ≤ n`, `((k + 2 : ℕ) : ℕ∞) ≤ G.bandwidthEffectiveMinDegree k` implies `G.IsHamiltonian`. -/
theorem isHamiltonian_of_le_bandwidthEffectiveMinDegree {V : Type*} [Fintype V] [DecidableEq V]
    {n k : ℕ} {G : SimpleGraph V} (hk : 2 ≤ k) (hn : 4 ≤ n) (hnV : Fintype.card V = n)
    (hdeg : ((k + 2 : ℕ) : ℕ∞) ≤ G.bandwidthEffectiveMinDegree k) : G.IsHamiltonian :=
  isHamiltonian_of_hasBandwidthEffectiveMinDegree hk hn hnV
    ((coe_le_bandwidthEffectiveMinDegree_iff_of_pos (by omega)).mp hdeg)

/-- **Remark (`main.tex:74`, `n = 3`)**: for `n = 3` and `2 ≤ k`, `HasBandwidthEffectiveMinDegree k
(k + 2)` forces every vertex to have degree `2`, yielding Hamiltonicity directly via Dirac's
theorem. -/
theorem isHamiltonian_of_hasBandwidthEffectiveMinDegree_three {V : Type*} [Fintype V]
    [DecidableEq V] {k : ℕ} {G : SimpleGraph V} (hk : 2 ≤ k) (hnV : Fintype.card V = 3)
    (hdeg : G.HasBandwidthEffectiveMinDegree k (k + 2)) : G.IsHamiltonian := by
  classical
  rw [hasBandwidthEffectiveMinDegree_iff] at hdeg
  obtain ⟨m, v, _, hdeg_m⟩ := hdeg
  have hm : m = 3 := by rw [← hnV, ← Fintype.card_fin m]; exact Fintype.card_congr v
  subst hm
  refine isHamiltonian_of_dirac (by rw [hnV]) fun w ↦ ?_
  obtain ⟨i, rfl⟩ := v.surjective w
  have hi := hdeg_m i
  rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet_comap_eq,
    ncard_neighborSet] at hi
  have hilt : i.val < 3 := i.isLt
  rw [hnV]
  omega

/-- **Dirac remark (`main.tex:73`, `k < n ≤ 2 * k`)**: when `2 ≤ k`, `k < n`, and `n ≤ 2 * k`,
`HasBandwidthEffectiveMinDegree k (k + 2)` directly implies Dirac's degree bound
`n ≤ 2 * G.degree w`, yielding Hamiltonicity via `isHamiltonian_of_dirac`. -/
theorem isHamiltonian_of_hasBandwidthEffectiveMinDegree_dirac {V : Type*} [Fintype V]
    [DecidableEq V] {n k : ℕ} {G : SimpleGraph V} (hk : 2 ≤ k) (hkn : k < n) (hn2k : n ≤ 2 * k)
    (hnV : Fintype.card V = n) (hdeg : G.HasBandwidthEffectiveMinDegree k (k + 2)) :
    G.IsHamiltonian := by
  classical
  rw [hasBandwidthEffectiveMinDegree_iff] at hdeg
  obtain ⟨m, v, _, hdeg_m⟩ := hdeg
  have hm : m = n := by rw [← hnV, ← Fintype.card_fin m]; exact Fintype.card_congr v
  subst m
  refine isHamiltonian_of_dirac (by rw [hnV]; omega) fun w ↦ ?_
  obtain ⟨i, rfl⟩ := v.surjective w
  have hi := hdeg_m i
  rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet_comap_eq,
    ncard_neighborSet] at hi
  have hilt : i.val < n := i.isLt
  rw [hnV]
  omega

/-- **Pósa remark (`main.tex:73`, `4 ≤ k`, `2 * k + 1 ≤ n ≤ 2 * k + 4`)**: direct proof of
Theorem 2 via `SimpleGraph.isHamiltonian_of_posa` using `Tuple.sort` to arrange `V`
in nondecreasing degree order. -/
theorem isHamiltonian_of_hasBandwidthEffectiveMinDegree_posa {V : Type*} [Fintype V]
    [DecidableEq V] {n k : ℕ} {G : SimpleGraph V} (hk : 4 ≤ k) (hn1 : 2 * k + 1 ≤ n)
    (hn2 : n ≤ 2 * k + 4) (hnV : Fintype.card V = n)
    (hdeg : G.HasBandwidthEffectiveMinDegree k (k + 2)) : G.IsHamiltonian := by
  classical
  rw [hasBandwidthEffectiveMinDegree_iff] at hdeg
  obtain ⟨m, u, _, hdeg_m⟩ := hdeg
  have hm : m = n := by rw [← hnV, ← Fintype.card_fin m]; exact Fintype.card_congr u
  subst m
  have hu_deg : ∀ i : Fin n,
      min (k + 2) (min i.val k + min (n - 1 - i.val) k) ≤ G.degree (u i) := fun i ↦ by
    have hi := hdeg_m i
    rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet_comap_eq,
      ncard_neighborSet] at hi
    exact hi
  let v : Fin n ≃ V := (Tuple.sort fun i ↦ G.degree (u i)).trans u
  have hv_mono : Monotone fun i ↦ G.degree (v i) := Tuple.monotone_sort fun i ↦ G.degree (u i)
  have hge_k : ∀ i : Fin n, k ≤ G.degree (v i) := fun i ↦ by
    obtain ⟨j, hj⟩ := u.surjective (v i)
    have hdj := hu_deg j
    have hjlt : j.val < n := j.isLt
    rw [← hj]
    omega
  have hcount_lt : ∀ (d : ℕ) (S : Finset (Fin n)),
      (∀ i : Fin n, min (k + 2) (min i.val k + min (n - 1 - i.val) k) < d → i ∈ S) →
      ∀ r : Fin n, G.degree (v r) < d → r.val + 1 ≤ S.card := fun d S hS r hr ↦ by
    let P : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val ≤ r.val
    have hP_card : P.card = r.val + 1 := by
      have hcard : P.card = (Finset.univ : Finset (Fin (r.val + 1))).card := by
        symm
        refine Finset.card_bij (fun a _ ↦ ⟨a.val, by have := r.isLt; have := a.isLt; omega⟩)
          (fun a _ ↦ by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            have := a.isLt; omega)
          (fun a _ b _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun j hj ↦ by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simpa using hcard
    have hinj : Finset.card P ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ u.symm (v j)) (fun j hj ↦ ?_)
        fun _ _ _ _ heq ↦ v.injective (u.symm.injective heq)
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine hS (u.symm (v j)) ?_
      have hdv : G.degree (u (u.symm (v j))) ≤ G.degree (v r) := by
        rw [u.apply_symm_apply]
        exact hv_mono hj
      have hdu := hu_deg (u.symm (v j))
      omega
    omega
  have hge_k1 : ∀ r : Fin n, 2 ≤ r.val → k + 1 ≤ G.degree (v r) := fun r hr2 ↦ by
    by_contra! hlt
    let S₁ : Finset (Fin n) := {⟨0, by omega⟩, ⟨n - 1, by omega⟩}
    have hS₁ : ∀ i : Fin n, min (k + 2) (min i.val k + min (n - 1 - i.val) k) < k + 1 →
        i ∈ S₁ := fun i hi ↦ by
      have hilt : i.val < n := i.isLt
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hle := hcount_lt (k + 1) S₁ hS₁ r hlt
    have hS₁_card : S₁.card ≤ 2 := Finset.card_le_two
    omega
  have hge_k2 : ∀ r : Fin n, 4 ≤ r.val → k + 2 ≤ G.degree (v r) := fun r hr4 ↦ by
    by_contra! hlt
    let S₂ : Finset (Fin n) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩}
    have hS₂ : ∀ i : Fin n, min (k + 2) (min i.val k + min (n - 1 - i.val) k) < k + 2 →
        i ∈ S₂ := fun i hi ↦ by
      have hilt : i.val < n := i.isLt
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    have hle := hcount_lt (k + 2) S₂ hS₂ r hlt
    have hS₂_card : S₂.card ≤ 4 :=
      Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ
        (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ Finset.card_le_two)))
    omega
  refine isHamiltonian_of_posa v (by omega) hv_mono (fun r hr ↦ ?_) (fun r hr ↦ ?_)
  · by_cases hrk2 : r.val + 2 ≤ k
    · exact hrk2.trans (hge_k r)
    · by_cases hrk1 : r.val = k - 1
      · have h1 := hge_k1 r (by omega)
        omega
      · have h2 := hge_k2 r (by omega)
        omega
  · by_cases hrk : r.val + 1 = k
    · have h1 := hge_k1 ⟨r.val + 1, val_add_one_lt_of_two_mul_eq_sub_one hr⟩ (by dsimp; omega)
      omega
    · have h2 := hge_k2 ⟨r.val + 1, val_add_one_lt_of_two_mul_eq_sub_one hr⟩ (by dsimp; omega)
      omega

/-- **Pósa remark nuance (`(n, 2)` for `n ∈ {6, 7, 8}`)**: `(pathGraph n).graphPower 2` itself
violates Pósa's degree-sequence condition at index `m = 1` under every nondecreasing vertex
ordering. -/
theorem graphPower_pathGraph_fails_posa_two {n : ℕ} (hn6 : 6 ≤ n) (hn8 : n ≤ 8)
    (v : Fin n ≃ Fin n)
    (hmono : Monotone fun i ↦ ((pathGraph n).graphPower 2).degree (v i)) :
    ∃ m : Fin n, 2 * (m.val + 1) < n - 1 ∧
      ((pathGraph n).graphPower 2).degree (v m) < m.val + 2 := by
  refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_⟩
  let j₀ : Fin n := v.symm ⟨0, by omega⟩
  let j₁ : Fin n := v.symm ⟨n - 1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by
    have := v.symm.injective h
    simp only [Fin.ext_iff] at this
    omega
  have hge1 : (⟨1, by omega⟩ : Fin n) ≤ j₀ ∨ (⟨1, by omega⟩ : Fin n) ≤ j₁ := by
    rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
    have hval := Fin.val_injective.ne hne
    dsimp
    omega
  have hdeg0 : ((pathGraph n).graphPower 2).degree ⟨0, by omega⟩ = 2 := by
    rw [degree_graphPower_pathGraph]; dsimp; omega
  have hdeg1 : ((pathGraph n).graphPower 2).degree ⟨n - 1, by omega⟩ = 2 := by
    rw [degree_graphPower_pathGraph]; dsimp; omega
  rcases hge1 with h0 | h1
  · have hm := hmono h0
    dsimp [j₀] at hm
    rw [v.apply_symm_apply, hdeg0] at hm
    dsimp; omega
  · have hm := hmono h1
    dsimp [j₁] at hm
    rw [v.apply_symm_apply, hdeg1] at hm
    dsimp; omega

/-- **Pósa remark nuance (`(10, 3)`)**: `(pathGraph 10).graphPower 3` violates Pósa's
degree-sequence condition at index `m = 3` under every nondecreasing vertex ordering. -/
theorem graphPower_pathGraph_fails_posa_ten_three (v : Fin 10 ≃ Fin 10)
    (hmono : Monotone fun i ↦ ((pathGraph 10).graphPower 3).degree (v i)) :
    ∃ m : Fin 10, 2 * (m.val + 1) < 10 - 1 ∧
      ((pathGraph 10).graphPower 3).degree (v m) < m.val + 2 := by
  refine ⟨3, by decide, ?_⟩
  let L : Finset (Fin 10) := {0, 1, 8, 9}
  have hL_card : L.card = 4 := by decide
  have hL_deg : ∀ x ∈ L, ((pathGraph 10).graphPower 3).degree x ≤ 4 := fun x hx ↦ by
    rw [degree_graphPower_pathGraph]
    fin_cases x <;> simp_all [L]
  let P : Finset (Fin 10) := L.image v.symm
  have hP_card : P.card = 4 := by
    rw [Finset.card_image_of_injective L v.symm.injective, hL_card]
  have hex : ∃ j ∈ P, (3 : Fin 10) ≤ j := by
    by_contra hnot
    push Not at hnot
    have hsub : P ⊆ Finset.univ.filter fun j : Fin 10 ↦ j.val < 3 := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hnot j hj
    have hle := Finset.card_le_card hsub
    have hfilt : (Finset.univ.filter fun j : Fin 10 ↦ j.val < 3).card = 3 := by decide
    omega
  obtain ⟨j, hjP, hj3⟩ := hex
  obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hjP
  have hm := hmono hj3
  dsimp only at hm
  rw [v.apply_symm_apply] at hm
  exact lt_of_le_of_lt (hm.trans (hL_deg x hxL)) (by decide)

/-- Bundled Pósa remark nuance counterexamples for `(n, k) ∈ {(6, 2), (7, 2), (8, 2), (10, 3)}`. -/
theorem graphPower_pathGraph_fails_posa_counterexamples :
    (∀ v : Fin 6 ≃ Fin 6, Monotone (fun i ↦ ((pathGraph 6).graphPower 2).degree (v i)) →
      ∃ m : Fin 6, 2 * (m.val + 1) < 6 - 1 ∧
        ((pathGraph 6).graphPower 2).degree (v m) < m.val + 2) ∧
    (∀ v : Fin 7 ≃ Fin 7, Monotone (fun i ↦ ((pathGraph 7).graphPower 2).degree (v i)) →
      ∃ m : Fin 7, 2 * (m.val + 1) < 7 - 1 ∧
        ((pathGraph 7).graphPower 2).degree (v m) < m.val + 2) ∧
    (∀ v : Fin 8 ≃ Fin 8, Monotone (fun i ↦ ((pathGraph 8).graphPower 2).degree (v i)) →
      ∃ m : Fin 8, 2 * (m.val + 1) < 8 - 1 ∧
        ((pathGraph 8).graphPower 2).degree (v m) < m.val + 2) ∧
    (∀ v : Fin 10 ≃ Fin 10, Monotone (fun i ↦ ((pathGraph 10).graphPower 3).degree (v i)) →
      ∃ m : Fin 10, 2 * (m.val + 1) < 10 - 1 ∧
        ((pathGraph 10).graphPower 3).degree (v m) < m.val + 2) :=
  ⟨graphPower_pathGraph_fails_posa_two (by decide) (by decide),
    graphPower_pathGraph_fails_posa_two (by decide) (by decide),
    graphPower_pathGraph_fails_posa_two (by decide) (by decide),
    graphPower_pathGraph_fails_posa_ten_three⟩

/-- **Optimality of Theorem 2 (`main.tex:77`)**: for `2 ≤ k` and `2 * k + 3 ≤ n`,
`extremalConstructionGraph n k 2` has bandwidth at most `k`, effective minimum degree `k + 1`
relative to `(pathGraph n).graphPower k`, bandwidth-`k` effective minimum degree `k + 1`, and
is not Hamiltonian. -/
theorem cycle_optimality_extremalConstructionGraph {n k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 3 ≤ n) :
    (extremalConstructionGraph n k 2).HasBandwidthLe k ∧
      (extremalConstructionGraph n k 2).effectiveMinDegree ((pathGraph n).graphPower k) =
        ↑(k + 1) ∧
      (extremalConstructionGraph n k 2).bandwidthEffectiveMinDegree k = ↑(k + 1) ∧
      ¬ (extremalConstructionGraph n k 2).IsHamiltonian := by
  have heff := extremalConstructionGraph_effectiveMinDegree_eq (n := n) (k := k) (ℓ := 2)
    (by decide) hk hn
  have hbw := extremalConstructionGraph_bandwidthEffectiveMinDegree_eq (n := n) (k := k) (ℓ := 2)
    (by decide) hk hn
  rw [show k + 2 - 1 = k + 1 by omega] at heff hbw
  exact ⟨extremalConstructionGraph_hasBandwidthLe n k 2, heff, hbw,
    not_isHamiltonian_extremalConstructionGraph_two (by omega)⟩

/-- **Optimality of Theorem 3 (Example 4)**: for `1 ≤ ℓ ≤ k` and
`2 * k + ℓ + 1 ≤ n`, `extremalConstructionGraph n k ℓ` has bandwidth at most `k`, effective minimum
degree `k + ℓ - 1`, bandwidth-`k` effective minimum degree `k + ℓ - 1`, and contains no spanning
`K_{2, ℓ}`-subdivision rooted at `0` and `n - 1`. -/
theorem general_optimality_extremalConstructionGraph {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : 2 * k + ℓ + 1 ≤ n) :
    (extremalConstructionGraph n k ℓ).HasBandwidthLe k ∧
      (extremalConstructionGraph n k ℓ).effectiveMinDegree ((pathGraph n).graphPower k) =
        ↑(k + ℓ - 1) ∧
      (extremalConstructionGraph n k ℓ).bandwidthEffectiveMinDegree k = ↑(k + ℓ - 1) ∧
      ¬ (extremalConstructionGraph n k ℓ).IsRootedKTwoLSpanningSubdivision ℓ
        ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
  ⟨extremalConstructionGraph_hasBandwidthLe n k ℓ,
    extremalConstructionGraph_effectiveMinDegree_eq hℓ hℓk hn,
    extremalConstructionGraph_bandwidthEffectiveMinDegree_eq hℓ hℓk hn,
    not_isRootedKTwoLSpanningSubdivision_extremalConstructionGraph hℓ (by omega)⟩

/-! ### 4. Comparison Between Theorem 3 and Theorem 5 (`main.tex:116`) -/

/-- **Degree comparison (`main.tex:116`)**: when `ℓ ≤ k` and `k + ℓ ≤ n`,
`G.HasEffectiveMinDegree ((pathGraph n).graphPower k) (k + ℓ)` implies `deg_G(i) = k + i` for
`i < ℓ`, the Theorem 5 bound for every `i : Fin n`, and (under `k + ℓ + 1 ≤ n`)
`k + ℓ ≤ deg_G(i)` for `ℓ ≤ i < k`. -/
theorem hasEffectiveMinDegree_degree_comparison {n k ℓ : ℕ} {G : SimpleGraph (Fin n)}
    (hℓk : ℓ ≤ k) (hn : k + ℓ ≤ n)
    (hdeg : G.HasEffectiveMinDegree ((pathGraph n).graphPower k) (k + ℓ)) :
    (∀ i : Fin n, i.val < ℓ → (G.neighborSet i).ncard = k + i.val) ∧
      (k + ℓ + 1 ≤ n → ∀ i : Fin n, ℓ ≤ i.val → i.val < k → k + ℓ ≤ (G.neighborSet i).ncard) ∧
      (∀ i : Fin n,
        min (ℓ + i.val) (min (k + ℓ) (k + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard) := by
  rw [hasEffectiveMinDegree_iff] at hdeg
  obtain ⟨hGK, hdeg⟩ := hdeg
  have hbd : ∀ i : Fin n, min (k + ℓ) (min i.val k + min (n - 1 - i.val) k) ≤
      (G.neighborSet i).ncard ∧
      (G.neighborSet i).ncard ≤ min i.val k + min (n - 1 - i.val) k := fun i ↦ by
    have h1 := hdeg i
    have h2 := Set.ncard_le_ncard (neighborSet_mono hGK i) (Set.toFinite _)
    rw [ncard_neighborSet_graphPower_pathGraph] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨fun i hi ↦ ?_, fun hn1 i hi1 hi2 ↦ ?_, fun i ↦ ?_⟩
  · have h := hbd i
    omega
  · have h := hbd i
    omega
  · have h := hbd i
    have hilt : i.val < n := i.isLt
    omega

/-- **Boundary counterexample (`n = k + ℓ - 1`, `(n, k, ℓ) = (5, 4, 2)`)**:
`(pathGraph 5).graphPower 4` satisfies `HasEffectiveMinDegree ((pathGraph 5).graphPower 4) (4 + 2)`
yet fails both `deg(1) = 4 + 1` (`4 ≠ 5`) and the Theorem 5 inequality at `i = 3`
(`4 < 5`). -/
theorem comparison_boundary_counterexample_five_four_two :
    ((pathGraph 5).graphPower 4).HasEffectiveMinDegree ((pathGraph 5).graphPower 4) (4 + 2) ∧
      (((pathGraph 5).graphPower 4).neighborSet ⟨1, by decide⟩).ncard ≠ 4 + 1 ∧
      (((pathGraph 5).graphPower 4).neighborSet ⟨3, by decide⟩).ncard <
        min (2 + (3 : Fin 5).val) (min (4 + 2) (4 + (5 - 1 - (3 : Fin 5).val))) := by
  refine ⟨hasEffectiveMinDegree_self _ _, ?_, ?_⟩
  · rw [ncard_neighborSet_graphPower_pathGraph]; decide
  · rw [ncard_neighborSet_graphPower_pathGraph]; decide

/-- **Boundary counterexample (`n = k + ℓ`, `(n, k, ℓ) = (6, 4, 2)`)**:
`(pathGraph 6).graphPower 4` satisfies `HasEffectiveMinDegree ((pathGraph 6).graphPower 4) (4 + 2)`
yet fails `4 + 2 ≤ deg(2)` (`5 < 6`), showing `k + ℓ + 1 ≤ n` is sharp for the interior `k + ℓ`
lower bound on `ℓ ≤ i < k`. -/
theorem comparison_boundary_counterexample_six_four_two :
    ((pathGraph 6).graphPower 4).HasEffectiveMinDegree ((pathGraph 6).graphPower 4) (4 + 2) ∧
      (((pathGraph 6).graphPower 4).neighborSet ⟨2, by decide⟩).ncard < 4 + 2 := by
  refine ⟨hasEffectiveMinDegree_self _ _, ?_⟩
  rw [ncard_neighborSet_graphPower_pathGraph]; decide

/-! ### 5. Conjecture Comparisons (`main.tex:244-248`) -/

/-- For `1 ≤ n`, the pointwise implication from `HasEffectiveMinDegree ((pathGraph n).graphPower k)
(k + 2)` to the half-degree condition `deg_{P_n^k}(v) + 4 ≤ 2 * deg_G(v)` holds if and only if
`5 ≤ n` and `4 ≤ k`. -/
theorem hasEffectiveMinDegree_imp_halfDegree_iff {n k : ℕ} (hn : 1 ≤ n) :
    (∀ G : SimpleGraph (Fin n),
      G.HasEffectiveMinDegree ((pathGraph n).graphPower k) (k + 2) →
      ∀ v : Fin n,
        (((pathGraph n).graphPower k).neighborSet v).ncard + 4 ≤ 2 * (G.neighborSet v).ncard) ↔
      5 ≤ n ∧ 4 ≤ k := by
  constructor
  · intro h
    have h0 := h ((pathGraph n).graphPower k) (hasEffectiveMinDegree_self _ _) ⟨0, hn⟩
    rw [ncard_neighborSet_graphPower_pathGraph] at h0
    dsimp at h0
    omega
  · rintro ⟨hn5, hk4⟩ G hdeg v
    rw [hasEffectiveMinDegree_iff] at hdeg
    have hv := hdeg.2 v
    rw [ncard_neighborSet_graphPower_pathGraph] at hv ⊢
    have hvlt : v.val < n := v.isLt
    omega

/-- Vacuity note at `n = 0`: on empty `Fin 0`, the universal over `v : Fin 0` holds trivially for
every `k : ℕ`. -/
theorem hasEffectiveMinDegree_imp_halfDegree_zero (k : ℕ) :
    ∀ G : SimpleGraph (Fin 0),
      G.HasEffectiveMinDegree ((pathGraph 0).graphPower k) (k + 2) →
      ∀ v : Fin 0,
        (((pathGraph 0).graphPower k).neighborSet v).ncard + 4 ≤ 2 * (G.neighborSet v).ncard :=
  fun _ _ v ↦ v.elim0

private lemma isHamiltonian_comap_iff {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} (e : W ≃ V) :
    (G.comap e).IsHamiltonian ↔ G.IsHamiltonian := by
  have hiso : G.comap e ≃g G := Iso.comap e G
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr e
  refine ⟨fun hW hV ↦ ?_, fun hV hW ↦ ?_⟩
  · obtain ⟨a, c, hc⟩ := hW (hcard.symm ▸ hV)
    exact ⟨hiso a, c.map hiso.toHom, hc.map hiso.bijective⟩
  · obtain ⟨a, c, hc⟩ := hV (hcard ▸ hW)
    exact ⟨hiso.symm a, c.map hiso.symm.toHom, hc.map hiso.symm.bijective⟩

/-- Direct derivation of Theorem 2 from `PathPowerHalfDegreeHamiltonianConjecture` on
the non-vacuous domain `5 ≤ n`, `4 ≤ k`. -/
theorem isHamiltonian_of_pathPowerHalfDegreeConjecture_ge_five_four
    (hconj : PathPowerHalfDegreeHamiltonianConjecture) {n k : ℕ} (hn : 5 ≤ n) (hk : 4 ≤ k)
    {V : Type*} [Fintype V] [DecidableEq V] (hnV : Fintype.card V = n) (G : SimpleGraph V)
    (hdeg : G.HasBandwidthEffectiveMinDegree k (k + 2)) : G.IsHamiltonian := by
  rw [hasBandwidthEffectiveMinDegree_iff] at hdeg
  obtain ⟨m, v, hv⟩ := hdeg
  have hm : m = n := by rw [← hnV, ← Fintype.card_fin m]; exact Fintype.card_congr v
  subst hm
  have hhalf :=
    (hasEffectiveMinDegree_imp_halfDegree_iff (n := m) (k := k) (by omega)).mpr ⟨hn, hk⟩
      (G.comap v) hv
  rw [hasEffectiveMinDegree_iff] at hv
  have hH : (G.comap v).IsHamiltonian :=
    hconj (by omega : 4 ≤ m) (by omega : 2 ≤ k) (G.comap v) hv.1 hhalf
  exact (isHamiltonian_comap_iff v).mp hH

/-- **Global implication (`main.tex:245`)**: `PathPowerHalfDegreeHamiltonianConjecture` implies
Theorem 2 across all `4 ≤ n` and `2 ≤ k` (directly on `5 ≤ n ∧ 4 ≤ k`, and via
Theorem 2 on the boundary `n = 4 ∨ k ≤ 3` where the half-degree hypothesis is
vacuous). -/
theorem thm_cycle_of_pathPowerHalfDegreeConjecture :
    PathPowerHalfDegreeHamiltonianConjecture →
      ∀ ⦃n k : ℕ⦄, 4 ≤ n → 2 ≤ k → ∀ {V : Type*} [Fintype V] [DecidableEq V],
        Fintype.card V = n → ∀ G : SimpleGraph V,
          G.HasBandwidthEffectiveMinDegree k (k + 2) → G.IsHamiltonian := by
  intro hconj n k hn hk V _ _ hnV G hdeg
  by_cases h54 : 5 ≤ n ∧ 4 ≤ k
  · exact isHamiltonian_of_pathPowerHalfDegreeConjecture_ge_five_four hconj h54.1 h54.2 hnV G hdeg
  · exact isHamiltonian_of_hasBandwidthEffectiveMinDegree hk hn hnV hdeg

/-- **Strictness witness (`main.tex:245`)**: `pathPowerSevenFourSubgraph` satisfies the half-degree
hypothesis of `PathPowerHalfDegreeHamiltonianConjectureAt 7 4` while failing
`HasBandwidthEffectiveMinDegree 4 6` (and `6 ≤ bandwidthEffectiveMinDegree 4`). -/
theorem pathPowerSevenFourSubgraph_strictness_witness :
    pathPowerSevenFourSubgraph ≤ (pathGraph 7).graphPower 4 ∧
      (∀ v : Fin 7,
        (((pathGraph 7).graphPower 4).neighborSet v).ncard + 4 ≤
          2 * (pathPowerSevenFourSubgraph.neighborSet v).ncard) ∧
      ¬ pathPowerSevenFourSubgraph.HasBandwidthEffectiveMinDegree 4 6 ∧
      ¬ ((6 : ℕ) : ℕ∞) ≤ pathPowerSevenFourSubgraph.bandwidthEffectiveMinDegree 4 := by
  refine ⟨pathPowerSevenFourSubgraph_le_graphPower, halfDegree_pathPowerSevenFourSubgraph,
    not_hasBandwidthEffectiveMinDegree_pathPowerSevenFourSubgraph, fun hle ↦ ?_⟩
  rw [coe_le_bandwidthEffectiveMinDegree_iff_of_pos (by decide)] at hle
  exact not_hasBandwidthEffectiveMinDegree_pathPowerSevenFourSubgraph hle

/-- **Incomparability (`main.tex:246`)**: the Hamiltonicity case of Theorem 5 (`ℓ = 2`)
and Conjecture 6 are incomparable even up to arbitrary vertex relabellings, witnessed by
`degSeqNotConjMainGraph` on `Fin 8` and `conjMainNotDegSeqGraph` on `Fin 12`. -/
theorem degSeq_incomparable_pathPowerHalfDegree :
    (degSeqNotConjMainGraph ≤ (pathGraph 8).graphPower 4 ∧
      (∀ i : Fin 8,
        min (2 + i.val) (min (4 + 2) (4 + (8 - 1 - i.val))) ≤
          (degSeqNotConjMainGraph.neighborSet i).ncard) ∧
      degSeqNotConjMainGraph.IsHamiltonian ∧
      ∀ w : Fin 8 ≃ Fin 8, ∃ v : Fin 8,
        2 * ((degSeqNotConjMainGraph.comap w).neighborSet v).ncard <
          (((pathGraph 8).graphPower 4).neighborSet v).ncard + 4) ∧
    (conjMainNotDegSeqGraph ≤ (pathGraph 12).graphPower 5 ∧
      (∀ v : Fin 12,
        (((pathGraph 12).graphPower 5).neighborSet v).ncard + 4 ≤
          2 * (conjMainNotDegSeqGraph.neighborSet v).ncard) ∧
      ∀ w : Fin 12 ≃ Fin 12, ∃ i : Fin 12,
        ((conjMainNotDegSeqGraph.comap w).neighborSet i).ncard <
          min (2 + i.val) (min (5 + 2) (5 + (12 - 1 - i.val)))) := by
  have hham : degSeqNotConjMainGraph.IsHamiltonian :=
    (isRootedKTwoLSpanningSubdivision_fin_of_degree_seq (n := 8) (k := 4) (ℓ := 2)
      (by decide) (by decide) (by decide) degSeqNotConjMainGraph_le_graphPower
      degSeq_hyp_degSeqNotConjMainGraph).isHamiltonian
  exact ⟨⟨degSeqNotConjMainGraph_le_graphPower, degSeq_hyp_degSeqNotConjMainGraph, hham,
      not_halfDegree_comap_degSeqNotConjMainGraph⟩,
    ⟨conjMainNotDegSeqGraph_le_graphPower, halfDegree_conjMainNotDegSeqGraph,
      not_degSeq_comap_conjMainNotDegSeqGraph⟩⟩

/-- Object-wise `(n, k)` case of the mirrored degree-sequence conjecture (`main.tex:248`): every
spanning subgraph `G ≤ (pathGraph n).graphPower k` satisfying
`min (2 + i.val) (min (k + 2) (2 + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard` for every
`i : Fin n` is Hamiltonian. -/
def MirroredDegSeqConjectureAt (n k : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    G ≤ (pathGraph n).graphPower k →
    (∀ i : Fin n,
      min (2 + i.val) (min (k + 2) (2 + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard) →
    G.IsHamiltonian

/-- Definitional expansion of `Papers.arxiv_2407_05889.MirroredDegSeqConjectureAt`. -/
lemma mirroredDegSeqConjectureAt_def (n k : ℕ) :
    MirroredDegSeqConjectureAt n k =
      (∀ G : SimpleGraph (Fin n),
        G ≤ (pathGraph n).graphPower k →
        (∀ i : Fin n,
          min (2 + i.val) (min (k + 2) (2 + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard) →
        G.IsHamiltonian) := rfl

/-- Characterization of `Papers.arxiv_2407_05889.MirroredDegSeqConjectureAt`. -/
@[simp, grind =]
lemma mirroredDegSeqConjectureAt_iff (n k : ℕ) :
    MirroredDegSeqConjectureAt n k ↔
      ∀ G : SimpleGraph (Fin n),
        G ≤ (pathGraph n).graphPower k →
        (∀ i : Fin n,
          min (2 + i.val) (min (k + 2) (2 + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard) →
        G.IsHamiltonian := Iff.rfl

/-- **Mirrored degree-sequence conjecture (`main.tex:248`)**: for all `4 ≤ n` and `2 ≤ k`, every
spanning subgraph `G ≤ (pathGraph n).graphPower k` satisfying the mirrored degree-sequence lower
bound `min (2 + i.val) (min (k + 2) (2 + (n - 1 - i.val))) ≤ (G.neighborSet i).ncard` is
Hamiltonian. -/
def MirroredDegSeqConjecture : Prop :=
  ∀ ⦃n k : ℕ⦄, 4 ≤ n → 2 ≤ k → MirroredDegSeqConjectureAt n k

/-- Definitional expansion of `Papers.arxiv_2407_05889.MirroredDegSeqConjecture`. -/
lemma mirroredDegSeqConjecture_def :
    MirroredDegSeqConjecture =
      (∀ ⦃n k : ℕ⦄, 4 ≤ n → 2 ≤ k → MirroredDegSeqConjectureAt n k) := rfl

/-- Characterization of `Papers.arxiv_2407_05889.MirroredDegSeqConjecture`. -/
@[simp, grind =]
lemma mirroredDegSeqConjecture_iff :
    MirroredDegSeqConjecture ↔
      ∀ ⦃n k : ℕ⦄, 4 ≤ n → 2 ≤ k → MirroredDegSeqConjectureAt n k := Iff.rfl

/-- `MirroredDegSeqConjecture` implies `PathPowerHalfDegreeHamiltonianConjecture` (`main.tex:248`).
-/
theorem mirroredDegSeqConjecture_imp_pathPowerHalfDegree :
    MirroredDegSeqConjecture → PathPowerHalfDegreeHamiltonianConjecture := by
  rw [mirroredDegSeqConjecture_iff, pathPowerHalfDegreeHamiltonianConjecture_iff]
  intro hmir n k hn hk
  rw [pathPowerHalfDegreeHamiltonianConjectureAt_iff]
  intro G hGK hdeg
  refine hmir hn hk G hGK fun i ↦ ?_
  have hdi := hdeg i
  rw [ncard_neighborSet_graphPower_pathGraph] at hdi
  have hilt : i.val < n := i.isLt
  omega

/-- **Additive-`2` cycle-power conjecture implication (`main.tex:248`)**: assuming
`MirroredDegSeqConjecture`, for all `3 ≤ n`, `1 ≤ k`, and `2 * k ≤ n`, every spanning subgraph
`G ≤ (cycleGraph n).graphPower k` with minimum degree at least `k + 2` is Hamiltonian. -/
theorem mirroredDegSeqConjecture_imp_cyclePower_add_two :
    MirroredDegSeqConjecture →
      ∀ ⦃n k : ℕ⦄, 3 ≤ n → 1 ≤ k → 2 * k ≤ n →
        ∀ G : SimpleGraph (Fin n),
          G ≤ (cycleGraph n).graphPower k →
          (∀ v : Fin n, k + 2 ≤ (G.neighborSet v).ncard) →
          G.IsHamiltonian := by
  rw [mirroredDegSeqConjecture_iff]
  intro hmir n k hn hk h2k G hGK hdeg
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exfalso
    rcases eq_or_lt_of_le hn with rfl | hn4
    · have h0 := hdeg (0 : Fin 3)
      have hle := Set.ncard_le_ncard (neighborSet_mono hGK (0 : Fin 3)) (Set.toFinite _)
      have hsub : ((cycleGraph 3).graphPower 1).neighborSet (0 : Fin 3) ⊆ Set.univ \ {0} :=
        fun w hw ↦ ⟨Set.mem_univ _, fun hmem ↦
          ((cycleGraph 3).graphPower 1).ne_of_adj hw (Set.mem_singleton_iff.mp hmem).symm⟩
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      have huniv : (Set.univ \ ({(0 : Fin 3)} : Set (Fin 3))).ncard = 2 := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)) (Set.toFinite _)]
        simp
      omega
    · have h0 := hdeg ⟨0, by omega⟩
      have hle := Set.ncard_le_ncard (neighborSet_mono hGK ⟨0, by omega⟩) (Set.toFinite _)
      rw [ncard_neighborSet_graphPower_cycleGraph (by omega)] at hle
      omega
  · let P := (pathGraph n).graphPower k
    let H := (cycleGraph n).graphPower k
    let G' : SimpleGraph (Fin n) := G ⊓ P
    have hG'H : G'.IsHamiltonian := by
      refine hmir (by omega) hk2 G' inf_le_right fun i ↦ ?_
      have hinter : G'.neighborSet i = G.neighborSet i ∩ P.neighborSet i := by
        ext w; simp [G']
      have hunion : G.neighborSet i ∪ P.neighborSet i ⊆ H.neighborSet i := fun w hw ↦ by
        rcases hw with hw | hw
        · exact hGK hw
        · exact graphPower_pathGraph_le_cycleGraph n k hw
      have hinc := Set.ncard_inter_add_ncard_union (G.neighborSet i) (P.neighborSet i)
        (Set.toFinite _) (Set.toFinite _)
      have hun_le := Set.ncard_le_ncard hunion (Set.toFinite _)
      have hP_deg : (P.neighborSet i).ncard = min i.val k + min (n - 1 - i.val) k :=
        ncard_neighborSet_graphPower_pathGraph n k i
      have hH_le : (H.neighborSet i).ncard ≤ 2 * k := by
        rcases eq_or_lt_of_le h2k with h2k_eq | h2k_lt
        · have hsub : H.neighborSet i ⊆ Set.univ \ {i} := fun w hw ↦
            ⟨Set.mem_univ _, fun hmem ↦ H.ne_of_adj hw (Set.mem_singleton_iff.mp hmem).symm⟩
          have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
          have huniv : (Set.univ \ ({i} : Set (Fin n))).ncard = n - 1 := by
            rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Set.mem_univ _)) (Set.toFinite _)]
            simp
          omega
        · rw [ncard_neighborSet_graphPower_cycleGraph h2k_lt]
      have hGi := hdeg i
      have hilt : i.val < n := i.isLt
      rw [hinter]
      omega
    exact hG'H.mono inf_le_left

/-! ### 6. Joint Intended-Domain Non-Vacuity -/

/-- **Joint intended-domain non-vacuity**: applies both Theorem 3 (endpoint-rooted and
unique degree-`3` endpoints forms) and Theorem 2 directly to the strict proper subgraph
`properPathPowerSubgraphTenThree < (pathGraph 10).graphPower 3` with `effectiveMinDegree = 5`. -/
theorem properPathPowerSubgraphTenThree_nonvacuity :
    properPathPowerSubgraphTenThree < (pathGraph 10).graphPower 3 ∧
      properPathPowerSubgraphTenThree.effectiveMinDegree ((pathGraph 10).graphPower 3) = 5 ∧
      properPathPowerSubgraphTenThree.IsRootedKTwoLSpanningSubdivision 2 0 9 ∧
      (∃ u v : Fin 10, u ≠ v ∧
        (∀ w : Fin 10, (properPathPowerSubgraphTenThree.neighborSet w).ncard = 3 ↔ w = u ∨ w = v) ∧
        properPathPowerSubgraphTenThree.IsRootedKTwoLSpanningSubdivision 2 u v) ∧
      properPathPowerSubgraphTenThree.IsHamiltonian := by
  have hbw := hasBandwidthEffectiveMinDegree_properPathPowerSubgraphTenThree
  have hle_bd : ((3 + 2 : ℕ) : ℕ∞) ≤
      properPathPowerSubgraphTenThree.bandwidthEffectiveMinDegree 3 :=
    (coe_le_bandwidthEffectiveMinDegree_iff_of_pos (by decide)).mpr hbw
  exact ⟨properPathPowerSubgraphTenThree_lt_graphPower,
    effectiveMinDegree_properPathPowerSubgraphTenThree,
    isRootedKTwoLSpanningSubdivision_fin_of_hasEffectiveMinDegree (n := 10) (k := 3) (ℓ := 2)
      (by decide) (by decide) (by decide) hasEffectiveMinDegree_properPathPowerSubgraphTenThree,
    exists_deg_eq_isRootedKTwoLSpanningSubdivision_of_le (n := 10) (k := 3) (ℓ := 2)
      (by decide) (by decide) (by decide) (Nat.card_fin 10) hle_bd,
    isHamiltonian_of_le_bandwidthEffectiveMinDegree (n := 10) (k := 3)
      (by decide) (by decide) (Fintype.card_fin 10) hle_bd⟩

end Papers.arxiv_2407_05889
