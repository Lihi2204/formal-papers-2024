module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Nana Kumbhar, B. N. Waphare,
   "Strong zero-divisor graph of p.q.-Baer $*$-rings", arXiv:2408.05949,
   https://arxiv.org/abs/2408.05949. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Papers.arxiv_2408_05949.Defs

import Mathlib.Tactic.FinCases

/-!
# Connectedness and Cut Vertices of Strong Zero-Divisor Graphs of $*$-Rings

This module formalizes under standard Lean axioms Section 2 of `arXiv:2408.05949` (*Strong
zero-divisor graph of p.q.-Baer $*$-rings*, by Anil Khairnar, Nana Kumbhar, and B. N. Waphare) on
the strong zero-divisor graph $\Gamma_s^*(R)$ of a general $*$-ring $R$.

## Main declarations

* `Papers.«arxiv-2408.05949».ex2_2_patilWaphareGraph_adj`,
  `Papers.«arxiv-2408.05949».ex2_2_not_strongZeroDivisorGraph_adj`,
  `Papers.«arxiv-2408.05949».ex2_3_akbariMohammadianGraph_adj`,
  `Papers.«arxiv-2408.05949».ex2_3_not_strongZeroDivisorGraph_adj`: Matrix witnesses in
  $M_2(\mathbb{Z}_6)$ separating $\Gamma_s^*(R)$ from $\Gamma^*(R)$ and $\bar{\Gamma}(R)$.
* `Papers.«arxiv-2408.05949».strongZeroDivisorGraph_prod_connected`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorGraph_prod_ediam_le_four`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorGraph_prod_diam_le_four`: Connectedness and diameter
  bound $\mathrm{diam}(\Gamma_s^*(R_1 \times R_2)) \le 4$.
* `Papers.«arxiv-2408.05949».strongZeroDivisorGraph_connected_of_exists_centralProjection`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorGraph_pi_connected`,
  `Papers.«arxiv-2408.05949».strongZeroDivisorGraph_connected_of_starRingEquiv_pi`: Connectedness
  from a nontrivial central projection and for direct products with $\ge 2$ nontrivial factors.
* `Papers.«arxiv-2408.05949».twoSidedIdeal_pair_of_isCutVertex`,
  `Papers.«arxiv-2408.05949».twoSidedIdeal_pair_of_isGraphSplit`: Two-sided ideal $\{0, a\}$ at any
  cut vertex $a$ of $\Gamma_s^*(R)$.
* `Papers.«arxiv-2408.05949».counterexample_thm2_8_not_twoSidedIdeal`,
  `Papers.«arxiv-2408.05949».twoSidedIdeal_verts_union_zero_of_isGraphSplit`,
  `Papers.«arxiv-2408.05949».exists_witness_twoSidedIdeal_verts_union_zero_of_isGraphSplit`,
  `Papers.«arxiv-2408.05949».converse_thm2_8_counterexample_fig1`: Counterexample on
  $\mathbb{Z}_2 \times \mathbb{Z}_3$, sharp repaired ideal theorem under $b R b^* = \{0\}$,
  non-vacuity witness on $\mathbb{Z}_2[x,y]/(x^2,y^2)$, and $\mathbb{Z}_2 \times \mathbb{Z}_4$
  converse counterexample.
* `Papers.«arxiv-2408.05949».add_mem_strongZeroDivisorSet_union_zero_of_isCutVertex`,
  `Papers.«arxiv-2408.05949».converse_prop2_9_counterexample_zmod_four`: Sum property outside
  $V(\Gamma_s^*(R)) \cup \{0\}$ and $\mathbb{Z}_4$ converse counterexample.
* `Papers.«arxiv-2408.05949».isProperlyMaximalAnnihilator_of_isCutVertex`,
  `Papers.«arxiv-2408.05949».not_isProperlyMaximalAnnihilator_four_zmod_six`,
  `Papers.«arxiv-2408.05949».converse_prop2_11_counterexample_zmod_four`,
  `Papers.«arxiv-2408.05949».converse_prop2_11_counterexample_zmod_two_prod`: Proper maximality of
  $r_R(aR)$ at cut vertices, disproof on $\mathbb{Z}_6$ for $a = 4$, and repaired counterexamples.

## Source correspondence

* Section 2 (`main.tex`, lines 89–145): Examples 2.2–2.3, Theorem 2.4, and Corollaries 2.5–2.6.
* Section 2 (`main.tex`, lines 150–218): Theorems 2.7–2.8, Figure 1, Propositions 2.9 and 2.11,
  Definition 2.10, and Example 2.12.
-/

@[expose] public section

namespace Papers.arxiv_2408_05949

/-! ### 1. Matrix Comparison Examples on $M_2(\mathbb{Z}_6)$ -/

section MatrixComparisonExamples

private lemma sum_fin_two {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    (∑ k : Fin 2, f k) = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma two_mul_three_zmod_six (x : ZMod 6) : (2 : ZMod 6) * x * 3 = 0 := by
  have h23 : (2 : ZMod 6) * 3 = 0 := by decide
  rw [mul_right_comm, h23, zero_mul]

/-- The matrix $\begin{bmatrix} 0 & 2 \\ 0 & 2 \end{bmatrix} \in M_2(\mathbb{Z}_6)$ comparing
$\Gamma^*(R)$ and $\Gamma_s^*(R)$. -/
def ex2_2_a : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![0, 2], ![0, 2]]

/-- The matrix $\begin{bmatrix} 2 & 0 \\ 2 & 0 \end{bmatrix} \in M_2(\mathbb{Z}_6)$ comparing
$\Gamma^*(R)$ and $\Gamma_s^*(R)$. -/
def ex2_2_b : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![2, 0], ![2, 0]]

/-- The witness matrix $\begin{bmatrix} 3 & 3 \\ 3 & 3 \end{bmatrix} \in M_2(\mathbb{Z}_6)$
annihilating `ex2_2_a * R` and `ex2_2_b * R` on the right. -/
def ex2_2_c : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![3, 3], ![3, 3]]

private lemma ex2_2_a_mul_star_b : ex2_2_a * star ex2_2_b = 0 := by decide

/-- `ex2_2_a` belongs to the strong zero-divisor vertex set of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_2_a_mem_strongZeroDivisorSet :
    ex2_2_a ∈ strongZeroDivisorSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  refine mem_strongZeroDivisorSet_iff_exists.mpr ⟨by decide, star ex2_2_c, by decide, fun r ↦ ?_⟩
  rw [show star ex2_2_c = ex2_2_c by decide]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex2_2_a, ex2_2_c, Matrix.mul_apply, sum_fin_two, two_mul_three_zmod_six]

/-- `ex2_2_b` belongs to the strong zero-divisor vertex set of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_2_b_mem_strongZeroDivisorSet :
    ex2_2_b ∈ strongZeroDivisorSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  refine mem_strongZeroDivisorSet_iff_exists.mpr ⟨by decide, star ex2_2_c, by decide, fun r ↦ ?_⟩
  rw [show star ex2_2_c = ex2_2_c by decide]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex2_2_b, ex2_2_c, Matrix.mul_apply, sum_fin_two, two_mul_three_zmod_six]

/-- `ex2_2_a` belongs to `patilWaphareSet` of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_2_a_mem_patilWaphareSet :
    ex2_2_a ∈ patilWaphareSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  mem_patilWaphareSet.mpr ⟨by decide, star ex2_2_b, by decide, ex2_2_a_mul_star_b⟩

/-- `ex2_2_b` belongs to `patilWaphareSet` of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_2_b_mem_patilWaphareSet :
    ex2_2_b ∈ patilWaphareSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  mem_patilWaphareSet.mpr ⟨by decide, star ex2_2_a, by decide, by decide⟩

/-- `ex2_2_a` and `ex2_2_b` are adjacent in $\Gamma^*(M_2(\mathbb{Z}_6))$. -/
theorem ex2_2_patilWaphareGraph_adj :
    (patilWaphareGraph (Matrix (Fin 2) (Fin 2) (ZMod 6))).Adj
      ⟨ex2_2_a, ex2_2_a_mem_patilWaphareSet⟩ ⟨ex2_2_b, ex2_2_b_mem_patilWaphareSet⟩ :=
  patilWaphareGraph_adj.mpr ⟨fun h ↦ (by decide : ex2_2_a ≠ ex2_2_b) (congrArg Subtype.val h),
    ex2_2_a_mul_star_b⟩

/-- `ex2_2_a` and `ex2_2_b` are not adjacent in $\Gamma_s^*(M_2(\mathbb{Z}_6))$. -/
theorem ex2_2_not_strongZeroDivisorGraph_adj :
    ¬(strongZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 6))).Adj
      ⟨ex2_2_a, ex2_2_a_mem_strongZeroDivisorSet⟩
      ⟨ex2_2_b, ex2_2_b_mem_strongZeroDivisorSet⟩ := by
  rw [strongZeroDivisorGraph_adj]; rintro ⟨-, hall⟩
  have h00 := congrFun (congrFun (hall (Matrix.of ![![0, 0], ![1, 0]])) 0) 0
  revert h00; decide

/-- The matrix $\begin{bmatrix} 0 & 2 \\ 0 & 2 \end{bmatrix} \in M_2(\mathbb{Z}_6)$ comparing
$\bar{\Gamma}(R)$ and $\Gamma_s^*(R)$. -/
def ex2_3_a : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![0, 2], ![0, 2]]

/-- The matrix $\begin{bmatrix} 2 & 2 \\ 0 & 0 \end{bmatrix} \in M_2(\mathbb{Z}_6)$ comparing
$\bar{\Gamma}(R)$ and $\Gamma_s^*(R)$. -/
def ex2_3_b : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![2, 2], ![0, 0]]

/-- The witness matrix $\begin{bmatrix} 3 & 3 \\ 3 & 3 \end{bmatrix} \in M_2(\mathbb{Z}_6)$
annihilating `ex2_3_a * R` and `ex2_3_b * R` on the right. -/
def ex2_3_c : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![3, 3], ![3, 3]]

private lemma ex2_3_a_mul_b : ex2_3_a * ex2_3_b = 0 := by decide

/-- `ex2_3_a` belongs to the strong zero-divisor vertex set of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_3_a_mem_strongZeroDivisorSet :
    ex2_3_a ∈ strongZeroDivisorSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  ex2_2_a_mem_strongZeroDivisorSet

/-- `ex2_3_b` belongs to the strong zero-divisor vertex set of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_3_b_mem_strongZeroDivisorSet :
    ex2_3_b ∈ strongZeroDivisorSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  rw [mem_strongZeroDivisorSet_iff_exists]
  refine ⟨by decide, star ex2_3_c, by decide, fun r ↦ ?_⟩
  rw [show star ex2_3_c = ex2_3_c by decide]
  ext i j; fin_cases i
  · fin_cases j <;>
      simp [ex2_3_b, ex2_3_c, Matrix.mul_apply, sum_fin_two, add_mul, two_mul_three_zmod_six]
  · fin_cases j <;> simp [ex2_3_b, Matrix.mul_apply, sum_fin_two]

/-- `ex2_3_a` belongs to `akbariMohammadianSet` of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_3_a_mem_akbariMohammadianSet :
    ex2_3_a ∈ akbariMohammadianSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  mem_akbariMohammadianSet.mpr ⟨by decide, ex2_3_b, by decide, Or.inl ex2_3_a_mul_b⟩

/-- `ex2_3_b` belongs to `akbariMohammadianSet` of $M_2(\mathbb{Z}_6)$. -/
theorem ex2_3_b_mem_akbariMohammadianSet :
    ex2_3_b ∈ akbariMohammadianSet (Matrix (Fin 2) (Fin 2) (ZMod 6)) :=
  mem_akbariMohammadianSet.mpr ⟨by decide, ex2_3_a, by decide, Or.inr ex2_3_a_mul_b⟩

/-- `ex2_3_a` and `ex2_3_b` are adjacent in $\bar{\Gamma}(M_2(\mathbb{Z}_6))$. -/
theorem ex2_3_akbariMohammadianGraph_adj :
    (akbariMohammadianGraph (Matrix (Fin 2) (Fin 2) (ZMod 6))).Adj
      ⟨ex2_3_a, ex2_3_a_mem_akbariMohammadianSet⟩
      ⟨ex2_3_b, ex2_3_b_mem_akbariMohammadianSet⟩ :=
  akbariMohammadianGraph_adj.mpr ⟨fun h ↦ (by decide : ex2_3_a ≠ ex2_3_b) (congrArg Subtype.val h),
    Or.inl ex2_3_a_mul_b⟩

/-- `ex2_3_a` and `ex2_3_b` are not adjacent in $\Gamma_s^*(M_2(\mathbb{Z}_6))$. -/
theorem ex2_3_not_strongZeroDivisorGraph_adj :
    ¬(strongZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 6))).Adj
      ⟨ex2_3_a, ex2_3_a_mem_strongZeroDivisorSet⟩
      ⟨ex2_3_b, ex2_3_b_mem_strongZeroDivisorSet⟩ := by
  rw [strongZeroDivisorGraph_adj]
  rintro ⟨-, hall⟩
  have h00 := congrFun (congrFun (hall 1) 0) 0
  revert h00; decide

end MatrixComparisonExamples

/-! ### 2. Connectedness and Diameter of Direct Products and Central Projections -/

section ProductConnectednessAndDiameter

private lemma fst_mem_strongZeroDivisorSet_prod {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {u : R₁} (hu : u ≠ 0) {b : R₂} (hb : b ≠ 0) :
    (u, (0 : R₂)) ∈ strongZeroDivisorSet (R₁ × R₂) := by
  rw [mem_strongZeroDivisorSet_iff_exists]
  refine ⟨fun h ↦ hu (congrArg Prod.fst h), ((0 : R₁), b), fun h ↦ hb (congrArg Prod.snd h),
    fun r ↦ ?_⟩
  ext <;> simp

private lemma snd_mem_strongZeroDivisorSet_prod {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    {a : R₁} (ha : a ≠ 0) {v : R₂} (hv : v ≠ 0) :
    ((0 : R₁), v) ∈ strongZeroDivisorSet (R₁ × R₂) := by
  rw [mem_strongZeroDivisorSet_iff_exists]
  refine ⟨fun h ↦ hv (congrArg Prod.snd h), (a, (0 : R₂)), fun h ↦ ha (congrArg Prod.fst h),
    fun r ↦ ?_⟩
  ext <;> simp

private lemma adj_axis_prod {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁] [Ring R₂] [StarRing R₂]
    {z w : strongZeroDivisorSet (R₁ × R₂)}
    (hz : (z : R₁ × R₂).2 = 0) (hw : (w : R₁ × R₂).1 = 0) :
    (strongZeroDivisorGraph (R₁ × R₂)).Adj z w := by
  have hz1 : (z : R₁ × R₂).1 ≠ 0 := fun h1 ↦
    (mem_strongZeroDivisorSet.mp z.2).1 (Prod.ext h1 hz)
  rw [strongZeroDivisorGraph_adj]
  refine ⟨fun h ↦ hz1 ((congrArg (fun x : strongZeroDivisorSet (R₁ × R₂) ↦ x.1.1) h).trans hw),
    fun r ↦ ?_⟩
  ext
  · simp [hw]
  · simp [hz]

private lemma edist_axis_le_two_prod {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁]
    [Ring R₂] [StarRing R₂]
    (p₁ p₂ : strongZeroDivisorSet (R₁ × R₂))
    (hp₁ : (p₁ : R₁ × R₂).2 = 0) (hp₂ : (p₂ : R₁ × R₂).1 = 0)
    {z w : strongZeroDivisorSet (R₁ × R₂)}
    (hz : (z : R₁ × R₂).1 = 0 ∨ (z : R₁ × R₂).2 = 0)
    (hw : (w : R₁ × R₂).1 = 0 ∨ (w : R₁ × R₂).2 = 0) :
    (strongZeroDivisorGraph (R₁ × R₂)).edist z w ≤ 2 := by
  rcases hz with hz1 | hz2 <;> rcases hw with hw1 | hw2
  · refine (SimpleGraph.edist_triangle (v := p₁)).trans ?_
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (adj_axis_prod hp₁ hz1).symm,
      SimpleGraph.edist_eq_one_iff_adj.mpr (adj_axis_prod hp₁ hw1), one_add_one_eq_two]
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (adj_axis_prod hw2 hz1).symm]; decide
  · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (adj_axis_prod hz2 hw1)]; decide
  · refine (SimpleGraph.edist_triangle (v := p₂)).trans ?_
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (adj_axis_prod hz2 hp₂),
      SimpleGraph.edist_eq_one_iff_adj.mpr (adj_axis_prod hw2 hp₂).symm, one_add_one_eq_two]

private lemma exists_axis_edist_le_one_prod {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁]
    [Ring R₂] [StarRing R₂]
    {a₁ : R₁} (ha₁ : a₁ ≠ 0) {a₂ : R₂} (ha₂ : a₂ ≠ 0)
    (x : strongZeroDivisorSet (R₁ × R₂)) :
    ∃ z : strongZeroDivisorSet (R₁ × R₂),
      ((z : R₁ × R₂).1 = 0 ∨ (z : R₁ × R₂).2 = 0) ∧
        (strongZeroDivisorGraph (R₁ × R₂)).edist x z ≤ 1 := by
  by_cases hx1 : (x : R₁ × R₂).1 = 0
  · exact ⟨x, Or.inl hx1, by simp⟩
  · by_cases hx2 : (x : R₁ × R₂).2 = 0
    · exact ⟨x, Or.inr hx2, by simp⟩
    · obtain ⟨-, c, hc0, hxc⟩ := mem_strongZeroDivisorSet_iff_exists.mp x.2
      by_cases hc1 : c.1 = 0
      · have hc2 : c.2 ≠ 0 := fun h2 ↦ hc0 (Prod.ext hc1 h2)
        let z : strongZeroDivisorSet (R₁ × R₂) :=
          ⟨(0, star c.2), snd_mem_strongZeroDivisorSet_prod ha₁ (star_ne_zero.mpr hc2)⟩
        refine ⟨z, Or.inl rfl, (SimpleGraph.edist_eq_one_iff_adj.mpr (strongZeroDivisorGraph_adj.mpr
          ⟨fun h ↦ hx1 (congrArg (fun v : strongZeroDivisorSet (R₁ × R₂) ↦ v.1.1) h),
            fun r ↦ Prod.ext (by simp [z]) ?_⟩)).le⟩
        simpa [z] using congrArg Prod.snd (hxc r)
      · let z : strongZeroDivisorSet (R₁ × R₂) :=
          ⟨(star c.1, 0), fst_mem_strongZeroDivisorSet_prod (star_ne_zero.mpr hc1) ha₂⟩
        refine ⟨z, Or.inr rfl, (SimpleGraph.edist_eq_one_iff_adj.mpr (strongZeroDivisorGraph_adj.mpr
          ⟨fun h ↦ hx2 (congrArg (fun v : strongZeroDivisorSet (R₁ × R₂) ↦ v.1.2) h),
            fun r ↦ Prod.ext ?_ (by simp [z])⟩)).le⟩
        simpa [z] using congrArg Prod.fst (hxc r)

/-- For any $*$-rings $R_1$ and $R_2$ whose strong zero-divisor vertex sets are both nonempty,
the extended diameter of $\Gamma_s^*(R_1 \times R_2)$ is at most $4$. -/
theorem strongZeroDivisorGraph_prod_ediam_le_four {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁]
    [Ring R₂] [StarRing R₂]
    (h₁ : Nonempty (strongZeroDivisorSet R₁)) (h₂ : Nonempty (strongZeroDivisorSet R₂)) :
    (strongZeroDivisorGraph (R₁ × R₂)).ediam ≤ 4 := by
  obtain ⟨⟨a₁, ha₁⟩⟩ := h₁; obtain ⟨⟨a₂, ha₂⟩⟩ := h₂
  have ha₁0 : a₁ ≠ 0 := (mem_strongZeroDivisorSet.mp ha₁).1
  have ha₂0 : a₂ ≠ 0 := (mem_strongZeroDivisorSet.mp ha₂).1
  let p₁ : strongZeroDivisorSet (R₁ × R₂) := ⟨(a₁, 0), fst_mem_strongZeroDivisorSet_prod ha₁0 ha₂0⟩
  let p₂ : strongZeroDivisorSet (R₁ × R₂) := ⟨(0, a₂), snd_mem_strongZeroDivisorSet_prod ha₁0 ha₂0⟩
  refine SimpleGraph.ediam_le_of_edist_le fun u w ↦ ?_
  obtain ⟨z₁, hz₁, hu₁⟩ := exists_axis_edist_le_one_prod ha₁0 ha₂0 u
  obtain ⟨z₂, hz₂, hw₂⟩ := exists_axis_edist_le_one_prod ha₁0 ha₂0 w
  have hz₂w : (strongZeroDivisorGraph (R₁ × R₂)).edist z₂ w ≤ 1 := by
    rwa [SimpleGraph.edist_comm]
  calc
    (strongZeroDivisorGraph (R₁ × R₂)).edist u w
      ≤ (strongZeroDivisorGraph (R₁ × R₂)).edist u z₁ +
          (strongZeroDivisorGraph (R₁ × R₂)).edist z₁ w := SimpleGraph.edist_triangle
    _ ≤ (strongZeroDivisorGraph (R₁ × R₂)).edist u z₁ +
          ((strongZeroDivisorGraph (R₁ × R₂)).edist z₁ z₂ +
            (strongZeroDivisorGraph (R₁ × R₂)).edist z₂ w) :=
        add_le_add le_rfl SimpleGraph.edist_triangle
    _ ≤ 1 + (2 + 1) :=
        add_le_add hu₁ (add_le_add (edist_axis_le_two_prod p₁ p₂ rfl rfl hz₁ hz₂) hz₂w)
    _ = 4 := by decide

/-- For any $*$-rings $R_1$ and $R_2$ whose strong zero-divisor vertex sets are both nonempty,
$\Gamma_s^*(R_1 \times R_2)$ is connected. -/
theorem strongZeroDivisorGraph_prod_connected {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁]
    [Ring R₂] [StarRing R₂]
    (h₁ : Nonempty (strongZeroDivisorSet R₁)) (h₂ : Nonempty (strongZeroDivisorSet R₂)) :
    (strongZeroDivisorGraph (R₁ × R₂)).Connected := by
  obtain ⟨⟨a₁, ha₁⟩⟩ := h₁; obtain ⟨⟨a₂, ha₂⟩⟩ := h₂
  have : Nonempty (strongZeroDivisorSet (R₁ × R₂)) :=
    ⟨⟨(a₁, 0), fst_mem_strongZeroDivisorSet_prod (mem_strongZeroDivisorSet.mp ha₁).1
      (mem_strongZeroDivisorSet.mp ha₂).1⟩⟩
  exact SimpleGraph.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide)
    (strongZeroDivisorGraph_prod_ediam_le_four ⟨⟨a₁, ha₁⟩⟩ ⟨⟨a₂, ha₂⟩⟩))

/-- For any $*$-rings $R_1$ and $R_2$ whose strong zero-divisor vertex sets are both nonempty,
the diameter of $\Gamma_s^*(R_1 \times R_2)$ is at most $4$. -/
theorem strongZeroDivisorGraph_prod_diam_le_four {R₁ R₂ : Type*} [Ring R₁] [StarRing R₁]
    [Ring R₂] [StarRing R₂]
    (h₁ : Nonempty (strongZeroDivisorSet R₁)) (h₂ : Nonempty (strongZeroDivisorSet R₂)) :
    (strongZeroDivisorGraph (R₁ × R₂)).diam ≤ 4 :=
  ENat.toNat_le_toNat (strongZeroDivisorGraph_prod_ediam_le_four h₁ h₂) (by decide)

private lemma centralProjection_mem_strongZeroDivisorSet_general {R : Type*} [Ring R] [StarRing R]
    {e : R} (he : IsCentralProjection e) (he0 : e ≠ 0) (he1 : e ≠ 1) :
    e ∈ strongZeroDivisorSet R := by
  rw [mem_strongZeroDivisorSet_iff_exists]
  refine ⟨he0, 1 - e, fun h ↦ he1 (sub_eq_zero.mp h).symm, fun r ↦ ?_⟩
  rw [mul_assoc, he.one_sub.comm r, ← mul_assoc, he.isStarProjection.mul_one_sub_self, zero_mul]

private lemma exists_adj_of_mul_proj_ne_zero {R : Type*} [Ring R] [StarRing R]
    {g h : R} (hg : IsCentralProjection g) (hh : IsCentralProjection h)
    (hh0 : h ≠ 0) (hgh : g * h = 0)
    {vx : strongZeroDivisorSet R} (hxh : (vx : R) * h ≠ 0)
    {y : R} (hyg : y * g ≠ 0) (hxy : ∀ r : R, (vx : R) * r * star y = 0) :
    ∃ vz : strongZeroDivisorSet R, (vz : R) * h = 0 ∧ (strongZeroDivisorGraph R).Adj vx vz := by
  have hzh : (y * g) * h = 0 := by rw [mul_assoc, hgh, mul_zero]
  have hz_mem : y * g ∈ strongZeroDivisorSet R :=
    mem_strongZeroDivisorSet_iff_exists.mpr ⟨hyg, h, hh0, fun r ↦ by
      rw [mul_assoc, hh.comm r, ← mul_assoc, hzh, zero_mul]⟩
  refine ⟨⟨y * g, hz_mem⟩, hzh, strongZeroDivisorGraph_adj.mpr ⟨fun heq ↦
    hxh ((congrArg (fun u : strongZeroDivisorSet R ↦ (u : R) * h) heq).trans hzh), fun r ↦ ?_⟩⟩
  change (vx : R) * r * star (y * g) = 0
  rw [star_mul, hg.star_eq, ← mul_assoc ((vx : R) * r) g (star y), mul_assoc (vx : R) r g]
  exact hxy (r * g)

/-- If a $*$-ring $R$ contains a nontrivial central projection $e \notin \{0, 1\}$, then its
strong zero-divisor graph $\Gamma_s^*(R)$ is connected. -/
theorem strongZeroDivisorGraph_connected_of_exists_centralProjection {R : Type*} [Ring R]
    [StarRing R] (h : ∃ e : R, IsCentralProjection e ∧ e ≠ 0 ∧ e ≠ 1) :
    (strongZeroDivisorGraph R).Connected := by
  obtain ⟨e, he, he0, he1⟩ := h
  let f : R := 1 - e
  have hf : IsCentralProjection f := he.one_sub
  have hf0 : f ≠ 0 := fun h0 ↦ he1 (sub_eq_zero.mp h0).symm
  have hf1 : f ≠ 1 := fun h1 ↦ he0 (sub_eq_self.mp h1)
  have hef : e * f = 0 := he.isStarProjection.mul_one_sub_self
  have hfe : f * e = 0 := (he.comm f).trans hef
  have hef_ne : e ≠ f := fun heq ↦ he0 <| by
    calc e = e * e := he.mul_self.symm
      _ = e * f := by nth_rw 2 [heq]
      _ = 0 := hef
  let ve : strongZeroDivisorSet R :=
    ⟨e, centralProjection_mem_strongZeroDivisorSet_general he he0 he1⟩
  let vf : strongZeroDivisorSet R :=
    ⟨f, centralProjection_mem_strongZeroDivisorSet_general hf hf0 hf1⟩
  have hadj_ef : (strongZeroDivisorGraph R).Adj ve vf :=
    strongZeroDivisorGraph_adj.mpr ⟨fun h ↦ hef_ne (congrArg Subtype.val h), fun r ↦ by
      rw [hf.star_eq, mul_assoc, hf.comm r, ← mul_assoc, hef, zero_mul]⟩
  have hreach_f : ∀ vx : strongZeroDivisorSet R, (vx : R) * f = 0 →
      (strongZeroDivisorGraph R).Reachable ve vx := fun vx hxf ↦ by
    by_cases hvxf : vx = vf
    · subst hvxf; exact hadj_ef.reachable
    · refine hadj_ef.reachable.trans
        (strongZeroDivisorGraph_adj.mpr ⟨hvxf, fun r ↦ ?_⟩).symm.reachable
      rw [hf.star_eq, mul_assoc, hf.comm r, ← mul_assoc, hxf, zero_mul]
  have hreach_e : ∀ vx : strongZeroDivisorSet R, (vx : R) * e = 0 →
      (strongZeroDivisorGraph R).Reachable ve vx := fun vx hxe ↦ by
    by_cases hvxe : vx = ve
    · subst hvxe; exact SimpleGraph.Reachable.refl ve
    · refine (strongZeroDivisorGraph_adj.mpr ⟨hvxe, fun r ↦ ?_⟩).symm.reachable
      rw [he.star_eq, mul_assoc, he.comm r, ← mul_assoc, hxe, zero_mul]
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨ve, fun vx ↦ ?_⟩
  by_cases hxf : (vx : R) * f = 0
  · exact hreach_f vx hxf
  · by_cases hxe : (vx : R) * e = 0
    · exact hreach_e vx hxe
    · obtain ⟨-, c, hc0, hxc⟩ := mem_strongZeroDivisorSet_iff_exists.mp vx.2
      have hxy : ∀ r : R, (vx : R) * r * star (star c) = 0 := fun r ↦ by simpa using hxc r
      by_cases hye : star c * e = 0
      · have hyf : star c * f ≠ 0 := fun hyf0 ↦ star_ne_zero.mpr hc0 <| by
          calc star c = star c * (e + f) := by rw [add_sub_cancel, mul_one]
            _ = 0 := by rw [mul_add, hye, hyf0, add_zero]
        obtain ⟨vz, hze, hadj⟩ := exists_adj_of_mul_proj_ne_zero hf he he0 hfe hxe hyf hxy
        exact (hreach_e vz hze).trans hadj.symm.reachable
      · obtain ⟨vz, hzf, hadj⟩ := exists_adj_of_mul_proj_ne_zero he hf hf0 hef hxf hye hxy
        exact (hreach_f vz hzf).trans hadj.symm.reachable

private lemma isCentralProjection_pi_single {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, StarRing (A i)] (i : ι) :
    IsCentralProjection (Pi.single i 1 : ∀ k : ι, A k) := by
  refine isCentralProjection_iff.mpr ⟨⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩,
    Subring.mem_center_iff.mpr fun r ↦ funext fun k ↦ ?_⟩
  · by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]
  · by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]
  · by_cases hk : k = i <;> [subst hk; skip] <;> simp [*]

/-- The strong zero-divisor graph of an indexed product $\prod_{i \in \iota} A_i$ of $*$-rings is
connected whenever at least two distinct factors $A_i$ and $A_j$ are nontrivial. -/
theorem strongZeroDivisorGraph_pi_connected {ι : Type*} {A : ι → Type*}
    [∀ i, Ring (A i)] [∀ i, StarRing (A i)]
    (h : ∃ i j : ι, i ≠ j ∧ Nontrivial (A i) ∧ Nontrivial (A j)) :
    (strongZeroDivisorGraph (∀ i : ι, A i)).Connected := by
  classical
  obtain ⟨i, j, hij, hAi, hAj⟩ := h
  have : Nontrivial (A i) := hAi
  have : Nontrivial (A j) := hAj
  refine strongZeroDivisorGraph_connected_of_exists_centralProjection
    ⟨Pi.single i 1, isCentralProjection_pi_single i,
      fun h0 ↦ by have hi := congrFun h0 i; simp at hi,
      fun h1 ↦ by have hj := congrFun h1 j; simp [hij.symm] at hj⟩

/-- If a $*$-ring $A$ is $*$-isomorphic to a finite direct sum $\bigoplus_{i=1}^n B_i$ of $n \ge 2$
nontrivial $*$-rings, then $\Gamma_s^*(A)$ is connected. -/
theorem strongZeroDivisorGraph_connected_of_starRingEquiv_pi
    {A : Type*} [Ring A] [StarRing A] {n : ℕ} (hn : 2 ≤ n)
    {B : Fin n → Type*} [∀ i, Ring (B i)] [∀ i, StarRing (B i)] [∀ i, Nontrivial (B i)]
    (f : A ≃⋆+* ∀ i : Fin n, B i) :
    (strongZeroDivisorGraph A).Connected := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let e' : ∀ i : Fin n, B i := Pi.single i₀ 1
  have he' : IsCentralProjection e' := isCentralProjection_pi_single i₀
  have he_cent : f.symm e' ∈ Subring.center A := Subring.mem_center_iff.mpr fun r ↦
    EquivLike.injective f <| by rw [map_mul, map_mul, f.apply_symm_apply, he'.comm (f r)]
  have he0 : f.symm e' ≠ 0 := fun h0 ↦ by
    have hi := congrFun ((f.apply_symm_apply e').symm.trans (congrArg f h0)) i₀
    simp [e'] at hi
  have he1 : f.symm e' ≠ 1 := fun h1 ↦ by
    have hj := congrFun ((f.apply_symm_apply e').symm.trans (congrArg f h1)) i₁
    have h10 : i₁ ≠ i₀ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
    simp [e', h10] at hj
  exact strongZeroDivisorGraph_connected_of_exists_centralProjection
    ⟨f.symm e', isCentralProjection_iff.mpr ⟨he'.isStarProjection.map f.symm, he_cent⟩, he0, he1⟩

end ProductConnectednessAndDiameter

/-! ### 3. Cut Vertices, Ideal Pair $\{0, a\}$, and Graph Splittings -/

section CutVerticesAndIdeals

/-- Key domination property of cut vertices in $\Gamma_s^*(R)$: if $a$ is a cut vertex and every
neighbor $c$ of $a$ satisfies $z R c^* = \{0\}$, then $z \in \{0, a\}$. -/
private theorem eq_zero_or_eq_of_isCutVertex_of_forall_adj {R : Type*} [Ring R] [StarRing R]
    {a : strongZeroDivisorSet R} (ha : (strongZeroDivisorGraph R).IsCutVertex a)
    {z : R} (hz : ∀ c : strongZeroDivisorSet R,
      (strongZeroDivisorGraph R).Adj a c → ∀ r : R, z * r * star (c : R) = 0) :
    z = 0 ∨ z = (a : R) := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨hz0, hza⟩ := hnot
  obtain ⟨u, w, hua, hwa, huw, hall⟩ :=
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp ha
  obtain ⟨p, hp⟩ := huw.exists_isPath
  obtain ⟨q, r, hq, hr, -⟩ := hp.mem_support_iff_exists_append.mp (hall p)
  have hqr_path : q.reverse.IsPath := hq.reverse
  rcases hqr : q.reverse with _ | @⟨_, x, _, hax, q₁⟩
  · exact hua rfl
  · rw [hqr, SimpleGraph.Walk.cons_isPath_iff] at hqr_path
    rcases hr_eq : r with _ | @⟨_, y, _, hay, r₁⟩
    · exact hwa rfl
    · rw [hr_eq, SimpleGraph.Walk.cons_isPath_iff] at hr
      let vz : strongZeroDivisorSet R := ⟨z, mem_strongZeroDivisorSet_iff_exists.mpr
        ⟨hz0, star (x : R), star_ne_zero.mpr (mem_strongZeroDivisorSet.mp x.2).1, hz x hax⟩⟩
      have hvza : vz ≠ a := fun h ↦ hza (congrArg Subtype.val h)
      have hex_mid : ∃ mid : (strongZeroDivisorGraph R).Walk x y, a ∉ mid.support := by
        by_cases hvzx : vz = x
        · by_cases hvzy : vz = y
          · exact ⟨SimpleGraph.Walk.copy .nil rfl (hvzx.symm.trans hvzy), by simp [hax.ne]⟩
          · exact ⟨(strongZeroDivisorGraph_adj.mpr ⟨hvzx ▸ hvzy, hvzx ▸ hz y hay⟩).toWalk,
              by simp [hax.ne, hay.ne]⟩
        · by_cases hvzy : vz = y
          · exact ⟨(strongZeroDivisorGraph_adj.mpr ⟨hvzy ▸ hvzx, hvzy ▸ hz x hax⟩).symm.toWalk,
              by simp [hax.ne, hay.ne]⟩
          · refine ⟨SimpleGraph.Walk.cons
              (strongZeroDivisorGraph_adj.mpr ⟨hvzx, hz x hax⟩).symm
              (SimpleGraph.Walk.cons (strongZeroDivisorGraph_adj.mpr ⟨hvzy, hz y hay⟩) .nil), ?_⟩
            simp [hax.ne, hvza.symm, hay.ne]
      obtain ⟨mid, hmid⟩ := hex_mid
      have ha_detour := hall ((q₁.reverse.append mid).append r₁)
      simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at ha_detour
      exact ha_detour.elim (fun h ↦ h.elim hqr_path.2 hmid) hr.2

/-- For any $*$-ring $R$, if $a$ is a cut vertex of $\Gamma_s^*(R)$, then $\{0, a\}$ is a two-sided
ideal of $R$. -/
theorem twoSidedIdeal_pair_of_isCutVertex {R : Type*} [Ring R] [StarRing R]
    {a : strongZeroDivisorSet R} (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    ∃ I : TwoSidedIdeal R, (I : Set R) = {0, (a : R)} := by
  have ha0 : (a : R) ≠ 0 := (mem_strongZeroDivisorSet.mp a.2).1
  have ha_add : (a : R) + (a : R) = 0 :=
    (eq_zero_or_eq_of_isCutVertex_of_forall_adj ha (z := (a : R) + (a : R)) fun c hac r ↦ by
      rw [add_mul, add_mul, (strongZeroDivisorGraph_adj.mp hac).2 r, add_zero]).resolve_right
      fun heq ↦ ha0 (add_left_cancel (heq.trans (add_zero (a : R)).symm))
  refine ⟨TwoSidedIdeal.mk' ({0, (a : R)} : Set R) (Or.inl rfl) ?_ ?_ ?_ ?_,
    TwoSidedIdeal.coe_mk' _ _ _ _ _ _⟩
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> [simp; simp; simp; exact Or.inl ha_add]
  · rintro _ (rfl | rfl) <;> [simp; exact Or.inr (neg_eq_iff_add_eq_zero.mpr ha_add)]
  · rintro s _ (rfl | rfl)
    · simp
    · exact eq_zero_or_eq_of_isCutVertex_of_forall_adj ha fun c hac r ↦ by
        rw [mul_assoc s (a : R) r, mul_assoc s ((a : R) * r),
          (strongZeroDivisorGraph_adj.mp hac).2 r, mul_zero]
  · rintro _ s (rfl | rfl)
    · simp
    · exact eq_zero_or_eq_of_isCutVertex_of_forall_adj ha fun c hac r ↦ by
        rw [mul_assoc (a : R) s r, (strongZeroDivisorGraph_adj.mp hac).2 (s * r)]

/-- If $\Gamma_s^*(R)$ splits into two subgraphs $X$ and $Y$ via $a$, then $\{0, a\}$ is a
two-sided ideal of $R$. -/
theorem twoSidedIdeal_pair_of_isGraphSplit {R : Type*} [Ring R] [StarRing R]
    {X Y : (strongZeroDivisorGraph R).Subgraph} {a : strongZeroDivisorSet R}
    (h : IsGraphSplit (strongZeroDivisorGraph R) X Y a) :
    ∃ I : TwoSidedIdeal R, (I : Set R) = {0, (a : R)} :=
  twoSidedIdeal_pair_of_isCutVertex (isGraphSplit_iff.mp h).2.2.2.1

/-! ### 4. Counterexample, Sharp Repair, Non-Vacuity Witness, and Converse Counterexample -/

/-- General helper constructing a graph splitting `IsGraphSplit G X Y a` from induced subgraphs on
two vertex sets covering `Set.univ` with intersection `{a}` and no cross-edges. -/
private lemma isGraphSplit_induce_of_cover {V : Type*} (G : SimpleGraph V) (S T : Set V) (a : V)
    (hcov : S ∪ T = Set.univ) (hinter : S ∩ T = {a})
    (hcross : ∀ x ∈ S \ {a}, ∀ y ∈ T \ {a}, ¬G.Adj x y)
    {x₀ y₀ : V} (hx₀ : x₀ ∈ S \ {a}) (hy₀ : y₀ ∈ T \ {a})
    (hadj_x : G.Adj a x₀) (hadj_y : G.Adj a y₀) :
    IsGraphSplit G ((⊤ : G.Subgraph).induce S) ((⊤ : G.Subgraph).induce T) a := by
  have haST : a ∈ S ∩ T := hinter ▸ Set.mem_singleton a
  have hcardS : 2 ≤ ENat.card ((⊤ : G.Subgraph).induce S).verts :=
    Order.succ_le_of_lt ((ENat.one_lt_card_iff_nontrivial S).mpr
      ⟨⟨a, haST.1⟩, ⟨x₀, hx₀.1⟩, fun h ↦ hx₀.2 (congrArg Subtype.val h).symm⟩)
  have hcardT : 2 ≤ ENat.card ((⊤ : G.Subgraph).induce T).verts :=
    Order.succ_le_of_lt ((ENat.one_lt_card_iff_nontrivial T).mpr
      ⟨⟨a, haST.2⟩, ⟨y₀, hy₀.1⟩, fun h ↦ hy₀.2 (congrArg Subtype.val h).symm⟩)
  have hsup : (⊤ : G.Subgraph).induce S ⊔ (⊤ : G.Subgraph).induce T = ⊤ := by
    ext u v
    · simp [hcov]
    · simp only [SimpleGraph.Subgraph.sup_adj, SimpleGraph.Subgraph.induce_adj,
        SimpleGraph.Subgraph.top_adj]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) fun h2 ↦ h2.2.2, fun huv ↦ ?_⟩
      rcases (hcov ▸ Set.mem_univ u : u ∈ S ∪ T) with huS | huT <;>
        rcases (hcov ▸ Set.mem_univ v : v ∈ S ∪ T) with hvS | hvT
      · exact Or.inl ⟨huS, hvS, huv⟩
      · by_cases hua : u = a
        · exact Or.inr ⟨hua ▸ haST.2, hvT, huv⟩
        · by_cases hva : v = a
          · exact Or.inl ⟨huS, hva ▸ haST.1, huv⟩
          · exact (hcross u ⟨huS, hua⟩ v ⟨hvT, hva⟩ huv).elim
      · by_cases hua : u = a
        · exact Or.inl ⟨hua ▸ haST.1, hvS, huv⟩
        · by_cases hva : v = a
          · exact Or.inr ⟨huT, hva ▸ haST.2, huv⟩
          · exact (hcross v ⟨hvS, hva⟩ u ⟨huT, hua⟩ huv.symm).elim
      · exact Or.inr ⟨huT, hvT, huv⟩
  have hwalk_hit : ∀ {u w : V} (p : G.Walk u w), u ∈ S → w ∈ T → a ∈ p.support := by
    intro u w p; induction p with
    | @nil u =>
      intro huS huT
      simp [Set.mem_singleton_iff.mp (by rw [← hinter]; exact ⟨huS, huT⟩ : u ∈ ({a} : Set V))]
    | @cons u z w huz q ih =>
      intro huS hwT; simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
      by_cases hua : u = a
      · exact Or.inl hua.symm
      · right
        rcases (hcov ▸ Set.mem_univ z : z ∈ S ∪ T) with hzS | hzT
        · exact ih hzS hwT
        · by_cases hza : z = a
          · exact hza ▸ q.start_mem_support
          · exact (hcross u ⟨huS, hua⟩ z ⟨hzT, hza⟩ huz).elim
  exact isGraphSplit_iff.mpr ⟨⟨hcardS, hcardT⟩, hsup, hinter,
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
      ⟨x₀, y₀, hx₀.2, hy₀.2, hadj_x.symm.reachable.trans hadj_y.reachable,
        fun p ↦ hwalk_hit p hx₀.1 hy₀.1⟩, hcross⟩

private lemma mem_strongZeroDivisorSet_zmod2_prod_zmod3 {x : ZMod 2 × ZMod 3} :
    x ∈ strongZeroDivisorSet (ZMod 2 × ZMod 3) ↔ x = (1, 0) ∨ x = (0, 1) ∨ x = (0, 2) := by
  simp only [mem_strongZeroDivisorSet_iff_exists]
  revert x; decide

/-- Counterexample showing that if $\Gamma_s^*(R)$ splits into $X$ and $Y$ via $a$ with
$X \setminus \{a\}$ (and even $X$ itself) complete, $V(X) \cup \{0\}$ need not be an ideal of $R$
without the loop condition $b R b^* = \{0\}$: on the commutative Baer $*$-ring
$R = \mathbb{Z}_2 \times \mathbb{Z}_3$, $V(X) \cup \{0\} = \{(0, 0), (1, 0), (0, 1)\}$ is not
closed under addition since $(0, 1) + (0, 1) = (0, 2)$. -/
theorem counterexample_thm2_8_not_twoSidedIdeal :
    ∃ (X Y : (strongZeroDivisorGraph (ZMod 2 × ZMod 3)).Subgraph)
      (a : strongZeroDivisorSet (ZMod 2 × ZMod 3)),
      Nonempty (strongZeroDivisorSet (ZMod 2 × ZMod 3)) ∧
        IsGraphSplit (strongZeroDivisorGraph (ZMod 2 × ZMod 3)) X Y a ∧
        (strongZeroDivisorGraph (ZMod 2 × ZMod 3)).IsClique (X.verts \ {a}) ∧
        (strongZeroDivisorGraph (ZMod 2 × ZMod 3)).IsClique X.verts ∧
        ¬∃ I : TwoSidedIdeal (ZMod 2 × ZMod 3),
          (I : Set (ZMod 2 × ZMod 3)) = (Subtype.val '' X.verts) ∪ {0} := by
  let v10 : strongZeroDivisorSet (ZMod 2 × ZMod 3) :=
    ⟨(1, 0), mem_strongZeroDivisorSet_zmod2_prod_zmod3.mpr (Or.inl rfl)⟩
  let v01 : strongZeroDivisorSet (ZMod 2 × ZMod 3) :=
    ⟨(0, 1), mem_strongZeroDivisorSet_zmod2_prod_zmod3.mpr (Or.inr (Or.inl rfl))⟩
  let v02 : strongZeroDivisorSet (ZMod 2 × ZMod 3) :=
    ⟨(0, 2), mem_strongZeroDivisorSet_zmod2_prod_zmod3.mpr (Or.inr (Or.inr rfl))⟩
  let G := strongZeroDivisorGraph (ZMod 2 × ZMod 3)
  let S : Set (strongZeroDivisorSet (ZMod 2 × ZMod 3)) := {v10, v01}
  let T : Set (strongZeroDivisorSet (ZMod 2 × ZMod 3)) := {v10, v02}
  have h01_ne_10 : v01 ≠ v10 := fun h ↦ by have h1 := congrArg Subtype.val h; revert h1; decide
  have h02_ne_10 : v02 ≠ v10 := fun h ↦ by have h1 := congrArg Subtype.val h; revert h1; decide
  have h01_ne_02 : v01 ≠ v02 := fun h ↦ by have h1 := congrArg Subtype.val h; revert h1; decide
  have hcov : S ∪ T = Set.univ := Set.ext fun v ↦ by
    simp only [S, T, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    rcases mem_strongZeroDivisorSet_zmod2_prod_zmod3.mp v.2 with h | h | h
    · exact Or.inl (Or.inl (Subtype.ext h))
    · exact Or.inl (Or.inr (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hinter : S ∩ T = {v10} := Set.ext fun v ↦ by
    simp only [S, T, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hS, hT⟩ ↦ hS.elim id fun h1 ↦ hT.elim id fun h2 ↦ (h01_ne_02 (h1 ▸ h2)).elim,
      fun hv ↦ ⟨Or.inl hv, Or.inl hv⟩⟩
  have hnot_adj_01_02 : ¬G.Adj v01 v02 := fun hadj ↦ by
    have h1 : ((0, 1) : ZMod 2 × ZMod 3) * 1 * star (0, 2) = 0 :=
      (strongZeroDivisorGraph_adj.mp hadj).2 1
    revert h1; decide
  have hcross : ∀ x ∈ S \ {v10}, ∀ y ∈ T \ {v10}, ¬G.Adj x y := by
    rintro x ⟨rfl | rfl, hxa⟩ y ⟨rfl | rfl, hya⟩
    · exact (hxa rfl).elim
    · exact (hxa rfl).elim
    · exact (hya rfl).elim
    · exact hnot_adj_01_02
  let X := (⊤ : G.Subgraph).induce S
  let Y := (⊤ : G.Subgraph).induce T
  have hsplit : IsGraphSplit G X Y v10 :=
    isGraphSplit_induce_of_cover G S T v10 hcov hinter hcross
      ⟨Or.inr rfl, h01_ne_10⟩ ⟨Or.inr rfl, h02_ne_10⟩
      (adj_axis_prod rfl rfl) (adj_axis_prod rfl rfl)
  have hclq_diff : G.IsClique (X.verts \ {v10}) :=
    SimpleGraph.IsClique.of_subsingleton fun _ hx _ hy ↦
      (hx.1.resolve_left hx.2).trans (hy.1.resolve_left hy.2).symm
  have hclq_X : G.IsClique X.verts :=
    (SimpleGraph.isClique_pair (G := G)).mpr fun _ ↦ adj_axis_prod rfl rfl
  refine ⟨X, Y, v10, ⟨v10⟩, hsplit, hclq_diff, hclq_X, fun ⟨I, hI⟩ ↦ ?_⟩
  have hmem01 : ((0, 1) : ZMod 2 × ZMod 3) ∈ (I : Set (ZMod 2 × ZMod 3)) :=
    hI ▸ Or.inl ⟨v01, Or.inr rfl, rfl⟩
  have hmem02 : ((0, 1) + (0, 1) : ZMod 2 × ZMod 3) ∈ (Subtype.val '' X.verts) ∪ {0} :=
    hI ▸ I.add_mem hmem01 hmem01
  rcases hmem02 with ⟨v, rfl | rfl, hv⟩ | h0
  · change ((1, 0) : ZMod 2 × ZMod 3) = (0, 1) + (0, 1) at hv; revert hv; decide
  · change ((0, 1) : ZMod 2 × ZMod 3) = (0, 1) + (0, 1) at hv; revert hv; decide
  · revert h0; decide

/-- Sharp repaired theorem for ideal subgraphs of graph splittings: if $\Gamma_s^*(R)$ splits into
$X$ and $Y$ via $a$, $X \setminus \{a\}$ is a clique in $\Gamma_s^*(R)$, and $X \setminus \{a\}$
contains a neighbor $b$ of $a$ satisfying $b R b^* = \{0\}$, then $V(X) \cup \{0\}$ is a two-sided
ideal of $R$ (specifically $\{z \in R \mid b R z^* = \{0\}\}$). -/
theorem twoSidedIdeal_verts_union_zero_of_isGraphSplit {R : Type*} [Ring R] [StarRing R]
    {X Y : (strongZeroDivisorGraph R).Subgraph} {a : strongZeroDivisorSet R}
    (hsplit : IsGraphSplit (strongZeroDivisorGraph R) X Y a)
    (hclique : (strongZeroDivisorGraph R).IsClique (X.verts \ {a}))
    (hb : ∃ b ∈ X.verts \ {a}, (strongZeroDivisorGraph R).Adj a b ∧
      ∀ r : R, (b : R) * r * star (b : R) = 0) :
    ∃ I : TwoSidedIdeal R, (I : Set R) = (Subtype.val '' X.verts) ∪ {0} := by
  obtain ⟨b, hbX, hab, hbb⟩ := hb
  obtain ⟨-, hsup, hinter, -, hcross⟩ := isGraphSplit_iff.mp hsplit
  let J_set : Set R := {z : R | ∀ r : R, (b : R) * r * star z = 0}
  let J : TwoSidedIdeal R := TwoSidedIdeal.mk' J_set
    (fun r ↦ by simp)
    (fun {x y} hx hy r ↦ by rw [star_add, mul_add, hx r, hy r, add_zero])
    (fun {x} hx r ↦ by rw [star_neg, mul_neg, hx r, neg_zero])
    (fun {s x} hx r ↦ by rw [star_mul, ← mul_assoc, hx r, zero_mul])
    (fun {x s} hx r ↦ by rw [star_mul, ← mul_assoc, mul_assoc (b : R) r (star s), hx (r * star s)])
  refine ⟨J, (TwoSidedIdeal.coe_mk' _ _ _ _ _ _).trans ?_⟩
  ext z
  simp only [J_set, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inr hz0
    · left
      have hb0 : (b : R) ≠ 0 := (mem_strongZeroDivisorSet.mp b.2).1
      have hz_mem : z ∈ strongZeroDivisorSet R :=
        mem_strongZeroDivisorSet_iff_exists.mpr ⟨hz0, star (b : R), star_ne_zero.mpr hb0, fun r ↦ by
          simpa [star_mul, mul_assoc] using congrArg star (hz (star r))⟩
      let vz : strongZeroDivisorSet R := ⟨z, hz_mem⟩
      refine ⟨vz, ?_, rfl⟩
      have hv_univ : vz ∈ X.verts ∪ Y.verts := by
        rw [← SimpleGraph.Subgraph.verts_sup, hsup]; exact Set.mem_univ vz
      rcases hv_univ with hvX | hvY
      · exact hvX
      · by_cases hvza : vz = a
        · exact hvza ▸ (hinter ▸ Set.mem_singleton a : a ∈ X.verts ∩ Y.verts).1
        · have hbvz_ne : b ≠ vz := fun h ↦
            hbX.2 (Set.mem_singleton_iff.mp (hinter ▸ ⟨hbX.1, h ▸ hvY⟩))
          exact (hcross b hbX vz ⟨hvY, hvza⟩ (strongZeroDivisorGraph_adj.mpr ⟨hbvz_ne, hz⟩)).elim
  · rintro (⟨x, hxX, rfl⟩ | rfl)
    · by_cases hxa : x = a
      · subst hxa; exact (strongZeroDivisorGraph_adj.mp hab.symm).2
      · by_cases hbx : b = x
        · subst hbx; exact hbb
        · exact (strongZeroDivisorGraph_adj.mp (hclique hbX ⟨hxX, hxa⟩ hbx)).2
    · exact fun r ↦ by simp

/-! #### Non-Vacuity Witness for Repaired Ideal Theorem on $\mathbb{Z}_2[x, y]/(x^2, y^2)$ -/

section NonVacuityWitness

/-- The local commutative ring $\mathbb{Z}_2[x]/(x^2)$ realized as a trivial square-zero
extension. -/
abbrev ZMod2Dual := TrivSqZeroExt (ZMod 2) (ZMod 2)

/-- The local commutative $*$-ring $\mathbb{Z}_2[x, y]/(x^2, y^2)$ realized as an iterated trivial
square-zero extension with identity involution. -/
abbrev ZMod2DoubleDual := TrivSqZeroExt ZMod2Dual ZMod2Dual

/-- Trivial `StarRing` structure on `ZMod2DoubleDual`. -/
scoped instance instStarRingZMod2DoubleDual : StarRing ZMod2DoubleDual := starRingOfComm

/-- `ZMod2DoubleDual` carries the identity involution. -/
scoped instance instTrivialStarZMod2DoubleDual : TrivialStar ZMod2DoubleDual := ⟨fun _ ↦ rfl⟩

private lemma eq_one_of_ne_zero_zmod2 {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x <;> [exact (hx rfl).elim; rfl]

private lemma add_self_zmod2 (u : ZMod 2) : u + u = 0 := by fin_cases u <;> decide
private lemma add_self_zmod2Dual (s : ZMod2Dual) : s + s = 0 := by ext <;> simp [add_self_zmod2]

private lemma ext_zmod2DoubleDual {u v : ZMod2DoubleDual}
    (h11 : u.fst.fst = v.fst.fst) (h12 : u.fst.snd = v.fst.snd)
    (h21 : u.snd.fst = v.snd.fst) (h22 : u.snd.snd = v.snd.snd) : u = v :=
  TrivSqZeroExt.ext (TrivSqZeroExt.ext h11 h12) (TrivSqZeroExt.ext h21 h22)

private lemma sq_eq_one_of_fst_fst_ne_zero {u : ZMod2DoubleDual} (hu : u.fst.fst ≠ 0) :
    u * u = 1 := by
  have hsnd : u.fst * u.snd + u.snd * u.fst = 0 := by rw [mul_comm u.snd, add_self_zmod2Dual]
  refine ext_zmod2DoubleDual ?_ ?_ (congrArg TrivSqZeroExt.fst hsnd)
    (congrArg TrivSqZeroExt.snd hsnd)
  · change u.fst.fst * u.fst.fst = 1; rw [eq_one_of_ne_zero_zmod2 hu, mul_one]
  · change u.fst.fst * u.fst.snd + u.fst.snd * u.fst.fst = 0
    rw [mul_comm u.fst.snd, add_self_zmod2]

private lemma mul_eq_of_fst_fst_eq_zero {u v : ZMod2DoubleDual}
    (hu : u.fst.fst = 0) (hv : v.fst.fst = 0) :
    u * v = TrivSqZeroExt.inr
      (TrivSqZeroExt.inr (u.fst.snd * v.snd.fst + u.snd.fst * v.fst.snd)) :=
  ext_zmod2DoubleDual
    (by change u.fst.fst * v.fst.fst = 0; rw [hu, zero_mul])
    (by change u.fst.fst * v.fst.snd + u.fst.snd * v.fst.fst = 0; simp [hu, hv])
    (by change u.fst.fst * v.snd.fst + u.snd.fst * v.fst.fst = 0; simp [hu, hv])
    (by
      change (u.fst.fst * v.snd.snd + u.fst.snd * v.snd.fst) +
        (u.snd.fst * v.fst.snd + u.snd.snd * v.fst.fst) = _
      rw [hu, hv, zero_mul, mul_zero, zero_add, add_zero]; rfl)

private lemma mem_strongZeroDivisorSet_zmod2DoubleDual {u : ZMod2DoubleDual} :
    u ∈ strongZeroDivisorSet ZMod2DoubleDual ↔ u ≠ 0 ∧ u.fst.fst = 0 := by
  refine ⟨fun hu ↦ ?_, fun ⟨hu0, hff⟩ ↦ ?_⟩
  · obtain ⟨hu0, c, hc0, huc⟩ := mem_strongZeroDivisorSet_iff_exists.mp hu
    refine ⟨hu0, ?_⟩
    by_contra hff; exact hc0 (by simpa [sq_eq_one_of_fst_fst_ne_zero hff] using huc u)
  · refine mem_strongZeroDivisorSet_iff_exists.mpr ⟨hu0, TrivSqZeroExt.inr (TrivSqZeroExt.inr 1),
      fun h ↦ one_ne_zero (congrArg (fun w : ZMod2DoubleDual ↦ w.snd.snd) h), fun r ↦ ?_⟩
    have hur_ff : (u * r).fst.fst = 0 := by change u.fst.fst * r.fst.fst = 0; rw [hff, zero_mul]
    rw [mul_eq_of_fst_fst_eq_zero hur_ff rfl]; simp

private lemma strongZeroDivisorGraph_zmod2DoubleDual_adj
    {u v : strongZeroDivisorSet ZMod2DoubleDual} :
    (strongZeroDivisorGraph ZMod2DoubleDual).Adj u v ↔
      u ≠ v ∧ (u : ZMod2DoubleDual).fst.snd * (v : ZMod2DoubleDual).snd.fst +
        (u : ZMod2DoubleDual).snd.fst * (v : ZMod2DoubleDual).fst.snd = 0 := by
  have hu := (mem_strongZeroDivisorSet_zmod2DoubleDual.mp u.2).2
  have hv := (mem_strongZeroDivisorSet_zmod2DoubleDual.mp v.2).2
  refine strongZeroDivisorGraph_adj.trans (and_congr_right fun _ ↦ ⟨fun hall ↦ ?_, fun hdet r ↦ ?_⟩)
  · have h1 := hall 1
    rw [mul_one, star_trivial, mul_eq_of_fst_fst_eq_zero hu hv] at h1
    exact congrArg (fun w : ZMod2DoubleDual ↦ w.snd.snd) h1
  · rw [star_trivial, mul_right_comm, mul_eq_of_fst_fst_eq_zero hu hv, hdet]; simp

/-- Intended-domain non-vacuity witness on $R = \mathbb{Z}_2[x, y]/(x^2, y^2)$ (`ZMod2DoubleDual`)
verifying that all hypotheses of `twoSidedIdeal_verts_union_zero_of_isGraphSplit` hold
simultaneously with $|V(X)| = 3 > 2$. -/
theorem exists_witness_twoSidedIdeal_verts_union_zero_of_isGraphSplit :
    ∃ (X Y : (strongZeroDivisorGraph ZMod2DoubleDual).Subgraph)
      (a b : strongZeroDivisorSet ZMod2DoubleDual),
      ENat.card X.verts = 3 ∧
        IsGraphSplit (strongZeroDivisorGraph ZMod2DoubleDual) X Y a ∧
        (strongZeroDivisorGraph ZMod2DoubleDual).IsClique (X.verts \ {a}) ∧
        b ∈ X.verts \ {a} ∧
        (strongZeroDivisorGraph ZMod2DoubleDual).Adj a b ∧
        (∀ r : ZMod2DoubleDual, (b : ZMod2DoubleDual) * r * star (b : ZMod2DoubleDual) = 0) ∧
        ∃ I : TwoSidedIdeal ZMod2DoubleDual,
          (I : Set ZMod2DoubleDual) = (Subtype.val '' X.verts) ∪ {0} := by
  let G := strongZeroDivisorGraph ZMod2DoubleDual
  let a : strongZeroDivisorSet ZMod2DoubleDual :=
    ⟨TrivSqZeroExt.inr (TrivSqZeroExt.inr 1), mem_strongZeroDivisorSet_zmod2DoubleDual.mpr
      ⟨fun h ↦ one_ne_zero (congrArg (fun w : ZMod2DoubleDual ↦ w.snd.snd) h), rfl⟩⟩
  let b : strongZeroDivisorSet ZMod2DoubleDual :=
    ⟨TrivSqZeroExt.inr (TrivSqZeroExt.inl 1), mem_strongZeroDivisorSet_zmod2DoubleDual.mpr
      ⟨fun h ↦ one_ne_zero (congrArg (fun w : ZMod2DoubleDual ↦ w.snd.fst) h), rfl⟩⟩
  let b₂ : strongZeroDivisorSet ZMod2DoubleDual :=
    ⟨TrivSqZeroExt.inr (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1),
      mem_strongZeroDivisorSet_zmod2DoubleDual.mpr
        ⟨fun h ↦ one_ne_zero (congrArg (fun w : ZMod2DoubleDual ↦ w.snd.fst) h), rfl⟩⟩
  let y₀ : strongZeroDivisorSet ZMod2DoubleDual :=
    ⟨TrivSqZeroExt.inl (TrivSqZeroExt.inr 1), mem_strongZeroDivisorSet_zmod2DoubleDual.mpr
      ⟨fun h ↦ one_ne_zero (congrArg (fun w : ZMod2DoubleDual ↦ w.fst.snd) h), rfl⟩⟩
  let S : Set (strongZeroDivisorSet ZMod2DoubleDual) := {u | (u : ZMod2DoubleDual).fst.snd = 0}
  let T : Set (strongZeroDivisorSet ZMod2DoubleDual) :=
    {u | u = a ∨ (u : ZMod2DoubleDual).fst.snd ≠ 0}
  have hcov : S ∪ T = Set.univ := Set.ext fun u ↦ by
    simp only [S, T, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (em _).imp_right Or.inr
  have hinter : S ∩ T = {a} := Set.ext fun u ↦ by
    simp only [S, T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_right (not_not.mpr h1), fun hu ↦ ⟨hu ▸ rfl, Or.inl hu⟩⟩
  have hS_snd_fst : ∀ x ∈ S \ {a}, (x : ZMod2DoubleDual).snd.fst = 1 := fun x ⟨hxS, hxa⟩ ↦ by
    obtain ⟨hx0, hxff⟩ := mem_strongZeroDivisorSet_zmod2DoubleDual.mp x.2
    exact eq_one_of_ne_zero_zmod2 fun hsf0 ↦ hxa (Subtype.ext (ext_zmod2DoubleDual hxff hxS hsf0
      (eq_one_of_ne_zero_zmod2 fun hss0 ↦ hx0 (ext_zmod2DoubleDual hxff hxS hsf0 hss0))))
  have hcross : ∀ x ∈ S \ {a}, ∀ y ∈ T \ {a}, ¬G.Adj x y := fun x hx y ⟨hyT, hya⟩ hxy ↦ by
    have hdet := (strongZeroDivisorGraph_zmod2DoubleDual_adj.mp hxy).2
    rw [hx.1, hS_snd_fst x hx, eq_one_of_ne_zero_zmod2 (hyT.resolve_left hya),
      zero_mul, zero_add, mul_one] at hdet
    exact one_ne_zero hdet
  have hba : b ≠ a := fun h ↦
    one_ne_zero (congrArg (fun u : strongZeroDivisorSet ZMod2DoubleDual ↦ u.1.snd.fst) h)
  have hy₀a : y₀ ≠ a := fun h ↦
    one_ne_zero (congrArg (fun u : strongZeroDivisorSet ZMod2DoubleDual ↦ u.1.fst.snd) h)
  have hadj_ab : G.Adj a b :=
    strongZeroDivisorGraph_zmod2DoubleDual_adj.mpr ⟨hba.symm, by simp [a, b]⟩
  have hadj_ay₀ : G.Adj a y₀ :=
    strongZeroDivisorGraph_zmod2DoubleDual_adj.mpr ⟨hy₀a.symm, by simp [a, y₀]⟩
  let X := (⊤ : G.Subgraph).induce S
  let Y := (⊤ : G.Subgraph).induce T
  have hsplit : IsGraphSplit G X Y a :=
    isGraphSplit_induce_of_cover G S T a hcov hinter hcross
      ⟨rfl, hba⟩ ⟨Or.inr one_ne_zero, hy₀a⟩ hadj_ab hadj_ay₀
  have hclique : G.IsClique (X.verts \ {a}) := fun u hu v hv huv ↦
    strongZeroDivisorGraph_zmod2DoubleDual_adj.mpr
      ⟨huv, by rw [hu.1, hv.1, zero_mul, mul_zero, add_zero]⟩
  have hbb : ∀ r : ZMod2DoubleDual, (b : ZMod2DoubleDual) * r * star (b : ZMod2DoubleDual) = 0 :=
    fun r ↦ by rw [star_trivial, mul_right_comm, TrivSqZeroExt.inr_mul_inr, zero_mul]
  have hcard3 : ENat.card X.verts = 3 := by
    let e3 : Fin 3 ≃ S :=
      { toFun := ![⟨a, rfl⟩, ⟨b, rfl⟩, ⟨b₂, rfl⟩]
        invFun := fun u ↦
          if u.1.1.snd.fst = 0 then 0 else if u.1.1.snd.snd = 0 then 1 else 2
        left_inv := fun i ↦ by fin_cases i <;> simp [a, b, b₂]
        right_inv := fun ⟨u, huS⟩ ↦ Subtype.ext <| Subtype.ext <| by
          obtain ⟨hu0, huff⟩ := mem_strongZeroDivisorSet_zmod2DoubleDual.mp u.2
          by_cases h1 : u.1.snd.fst = 0
          · simp only [h1, ↓reduceIte]
            exact ext_zmod2DoubleDual huff.symm huS.symm h1.symm
              (eq_one_of_ne_zero_zmod2 fun hss0 ↦ hu0 (ext_zmod2DoubleDual huff huS h1 hss0)).symm
          · by_cases h2 : u.1.snd.snd = 0 <;> simp only [h1, h2, ↓reduceIte]
            · exact ext_zmod2DoubleDual huff.symm huS.symm (eq_one_of_ne_zero_zmod2 h1).symm h2.symm
            · exact ext_zmod2DoubleDual huff.symm huS.symm (eq_one_of_ne_zero_zmod2 h1).symm
                (eq_one_of_ne_zero_zmod2 h2).symm }
    change ENat.card S = 3; rw [ENat.card_congr e3.symm]; simp
  exact ⟨X, Y, a, b, hcard3, hsplit, hclique, ⟨rfl, hba⟩, hadj_ab, hbb,
    twoSidedIdeal_verts_union_zero_of_isGraphSplit hsplit hclique ⟨b, ⟨rfl, hba⟩, hadj_ab, hbb⟩⟩

end NonVacuityWitness

/-! #### Converse Counterexample on $\mathbb{Z}_2 \times \mathbb{Z}_4$ -/

private lemma mem_strongZeroDivisorSet_zmod2_prod_zmod4 {x : ZMod 2 × ZMod 4} :
    x ∈ strongZeroDivisorSet (ZMod 2 × ZMod 4) ↔
      x = (1, 0) ∨ x = (0, 2) ∨ x = (1, 2) ∨ x = (0, 1) ∨ x = (0, 3) := by
  simp only [mem_strongZeroDivisorSet_iff_exists]; revert x; decide

/-- Counterexample on $R = \mathbb{Z}_2 \times \mathbb{Z}_4$: $\Gamma_s^*(R)$ splits into
$X = \{(1, 0), (0, 2), (1, 2)\}$ and $Y = \{(0, 1), (1, 0), (0, 3)\}$ via $(1, 0)$ such that
$V(X) \cup \{(0, 0)\}$ is a two-sided ideal of $R$, while $X$ is not a complete subgraph since
$(1, 0)$ and $(1, 2)$ are not adjacent. -/
theorem converse_thm2_8_counterexample_fig1 :
    ∃ (X Y : (strongZeroDivisorGraph (ZMod 2 × ZMod 4)).Subgraph)
      (a : strongZeroDivisorSet (ZMod 2 × ZMod 4)),
      IsGraphSplit (strongZeroDivisorGraph (ZMod 2 × ZMod 4)) X Y a ∧
        (∃ I : TwoSidedIdeal (ZMod 2 × ZMod 4),
          (I : Set (ZMod 2 × ZMod 4)) = (Subtype.val '' X.verts) ∪ {0}) ∧
        ¬(strongZeroDivisorGraph (ZMod 2 × ZMod 4)).IsClique X.verts := by
  let G := strongZeroDivisorGraph (ZMod 2 × ZMod 4)
  let mkV (x : ZMod 2 × ZMod 4)
      (hx : x = (1, 0) ∨ x = (0, 2) ∨ x = (1, 2) ∨ x = (0, 1) ∨ x = (0, 3)) :
      strongZeroDivisorSet (ZMod 2 × ZMod 4) :=
    ⟨x, mem_strongZeroDivisorSet_zmod2_prod_zmod4.mpr hx⟩
  let v10 := mkV (1, 0) (by simp); let v02 := mkV (0, 2) (by simp)
  let v12 := mkV (1, 2) (by simp); let v01 := mkV (0, 1) (by simp)
  let v03 := mkV (0, 3) (by simp)
  let S : Set (strongZeroDivisorSet (ZMod 2 × ZMod 4)) := {v10, v02, v12}
  let T : Set (strongZeroDivisorSet (ZMod 2 × ZMod 4)) := {v01, v10, v03}
  have hcov : S ∪ T = Set.univ := Set.ext fun v ↦ by
    simp only [S, T, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    rcases mem_strongZeroDivisorSet_zmod2_prod_zmod4.mp v.2 with h | h | h | h | h
    · exact Or.inl (Or.inl (Subtype.ext h))
    · exact Or.inl (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inl (Or.inr (Or.inr (Subtype.ext h)))
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have hinter : S ∩ T = {v10} := Set.ext fun v ↦ by
    simp only [S, T, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hv ↦ ⟨Or.inl hv, Or.inr (Or.inl hv)⟩⟩
    rintro ⟨rfl | rfl | rfl, h | h | h⟩ <;>
      first | rfl | exact h | (exfalso; have h' := congrArg Subtype.val h; revert h'; decide)
  have hnot_adj_pair : ∀ (x y : strongZeroDivisorSet (ZMod 2 × ZMod 4)),
      ((x : ZMod 2 × ZMod 4) * 1 * star (y : ZMod 2 × ZMod 4) ≠ 0) → ¬G.Adj x y :=
    fun _ _ hne hadj ↦ hne ((strongZeroDivisorGraph_adj.mp hadj).2 1)
  have hcross : ∀ x ∈ S \ {v10}, ∀ y ∈ T \ {v10}, ¬G.Adj x y := by
    rintro x ⟨rfl | rfl | rfl, hxa⟩ y ⟨rfl | rfl | rfl, hya⟩ <;>
      first
      | exact (hxa rfl).elim
      | exact (hya rfl).elim
      | exact hnot_adj_pair _ _ (by decide)
  let X := (⊤ : G.Subgraph).induce S; let Y := (⊤ : G.Subgraph).induce T
  have hsplit : IsGraphSplit G X Y v10 :=
    isGraphSplit_induce_of_cover G S T v10 hcov hinter hcross
      ⟨Or.inr (Or.inl rfl), fun h ↦ by have h1 := congrArg Subtype.val h; revert h1; decide⟩
      ⟨Or.inl rfl, fun h ↦ by have h1 := congrArg Subtype.val h; revert h1; decide⟩
      (adj_axis_prod rfl rfl) (adj_axis_prod rfl rfl)
  have hideal : ∃ I : TwoSidedIdeal (ZMod 2 × ZMod 4),
      (I : Set (ZMod 2 × ZMod 4)) = (Subtype.val '' X.verts) ∪ {0} := by
    have hiff : ∀ z : ZMod 2 × ZMod 4,
        (∀ r : ZMod 2 × ZMod 4, ((0, 2) : ZMod 2 × ZMod 4) * r * z = 0) ↔
          z = (1, 0) ∨ z = (0, 2) ∨ z = (1, 2) ∨ z = 0 := by decide
    refine ⟨rightAnnihilatorTwoSidedIdeal ((0, 2) : ZMod 2 × ZMod 4), ?_⟩
    rw [coe_rightAnnihilatorTwoSidedIdeal]; ext z
    simp only [mem_rightAnnihilator_principalRightIdealSet_iff, hiff, X,
      SimpleGraph.Subgraph.induce_verts, S, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨v10, Or.inl rfl, h1.symm⟩) fun h ↦
        h.elim (fun h2 ↦ Or.inl ⟨v02, Or.inr (Or.inl rfl), h2.symm⟩) fun h ↦
          h.elim (fun h3 ↦ Or.inl ⟨v12, Or.inr (Or.inr rfl), h3.symm⟩) Or.inr,
      by rintro (⟨_, rfl | rfl | rfl, rfl⟩ | rfl) <;>
        [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl));
          exact Or.inr (Or.inr (Or.inr rfl))]⟩
  have hnot_clq : ¬G.IsClique X.verts := fun hclq ↦
    hnot_adj_pair v10 v12 (by change ((1, 0) : ZMod 2 × ZMod 4) * 1 * (1, 2) ≠ 0; decide)
      (hclq (Or.inl rfl) (Or.inr (Or.inr rfl))
        fun h ↦ by have h1 := congrArg Subtype.val h; revert h1; decide)
  exact ⟨X, Y, v10, hsplit, hideal, hnot_clq⟩

end CutVerticesAndIdeals

/-! ### 5. Sum Property Outside $V(\Gamma_s^*(R)) \cup \{0\}$ and Proper Maximality -/

section SumPropertyAndProperMaximality

/-- For any $*$-ring $R$, if $\Gamma_s^*(R)$ contains a cut vertex, then for all
$x, y \notin V(\Gamma_s^*(R)) \cup \{0\}$ we have $x + y \in V(\Gamma_s^*(R)) \cup \{0\}$. -/
theorem add_mem_strongZeroDivisorSet_union_zero_of_isCutVertex {R : Type*} [Ring R] [StarRing R]
    (h : ∃ a : strongZeroDivisorSet R, (strongZeroDivisorGraph R).IsCutVertex a)
    {x y : R} (hx : x ∉ strongZeroDivisorSet R ∪ {0})
    (hy : y ∉ strongZeroDivisorSet R ∪ {0}) :
    x + y ∈ strongZeroDivisorSet R ∪ {0} := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨I, hI⟩ := twoSidedIdeal_pair_of_isCutVertex ha
  have ha0 : (a : R) ≠ 0 := (mem_strongZeroDivisorSet.mp a.2).1
  have ha_mem : (a : R) ∈ (I : Set R) := hI ▸ Or.inr rfl
  have ha_add : (a : R) + (a : R) = 0 :=
    (hI ▸ I.add_mem ha_mem ha_mem : (a : R) + (a : R) ∈ ({0, (a : R)} : Set R)).resolve_right
      fun heq ↦ ha0 (add_left_cancel (heq.trans (add_zero (a : R)).symm))
  have hmem_of_mul_zero : ∀ z : R, z * (a : R) = 0 → z ∈ strongZeroDivisorSet R ∪ {0} :=
    fun z hza ↦ by
      by_cases hz0 : z = 0
      · exact Or.inr hz0
      · refine Or.inl (mem_strongZeroDivisorSet_iff_exists.mpr ⟨hz0, (a : R), ha0, fun r ↦ ?_⟩)
        rw [mul_assoc]
        rcases (hI ▸ I.mul_mem_left r (a : R) ha_mem : r * (a : R) ∈ ({0, (a : R)} : Set R)) with
          hr0 | hra_eq <;> [rw [hr0, mul_zero]; rw [hra_eq, hza]]
  have hxa : x * (a : R) = (a : R) :=
    (hI ▸ I.mul_mem_left x (a : R) ha_mem : x * (a : R) ∈ ({0, (a : R)} : Set R)).resolve_left
      fun hx0 ↦ hx (hmem_of_mul_zero x hx0)
  have hya : y * (a : R) = (a : R) :=
    (hI ▸ I.mul_mem_left y (a : R) ha_mem : y * (a : R) ∈ ({0, (a : R)} : Set R)).resolve_left
      fun hy0 ↦ hy (hmem_of_mul_zero y hy0)
  apply hmem_of_mul_zero (x + y)
  rw [add_mul, hxa, hya, ha_add]

/-- Explicit description of $V(\Gamma_s^*(\mathbb{Z}_4)) = \{2\}$. -/
theorem strongZeroDivisorSet_zmod_four : strongZeroDivisorSet (ZMod 4) = {2} := by
  ext x; simp only [mem_strongZeroDivisorSet_iff_exists, Set.mem_singleton_iff]; revert x; decide

/-- Counterexample on $\mathbb{Z}_4$ showing that the sum property outside
$V(\Gamma_s^*(R)) \cup \{0\}$ does not imply the existence of a cut vertex in $\Gamma_s^*(R)$. -/
theorem converse_prop2_9_counterexample_zmod_four :
    strongZeroDivisorSet (ZMod 4) = {2} ∧
      (∀ x y : ZMod 4, x ∉ strongZeroDivisorSet (ZMod 4) ∪ {0} →
        y ∉ strongZeroDivisorSet (ZMod 4) ∪ {0} →
        x + y ∈ strongZeroDivisorSet (ZMod 4) ∪ {0}) ∧
      ∀ v : strongZeroDivisorSet (ZMod 4), ¬(strongZeroDivisorGraph (ZMod 4)).IsCutVertex v := by
  refine ⟨strongZeroDivisorSet_zmod_four, fun x y hx hy ↦ ?_, fun v hv ↦ ?_⟩
  · rw [strongZeroDivisorSet_zmod_four] at hx hy ⊢
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy ⊢
    revert x y hx hy; decide
  · obtain ⟨u, -, huv, -⟩ := SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hv
    have hu2 : (u : ZMod 4) = 2 := by simpa [strongZeroDivisorSet_zmod_four] using u.2
    have hv2 : (v : ZMod 4) = 2 := by simpa [strongZeroDivisorSet_zmod_four] using v.2
    exact huv (Subtype.ext (hu2.trans hv2.symm))

/-- If $a$ is a cut vertex of $\Gamma_s^*(R)$, then $r_R(aR)$ is properly maximal. -/
theorem isProperlyMaximalAnnihilator_of_isCutVertex {R : Type*} [Ring R] [StarRing R]
    {a : strongZeroDivisorSet R} (ha : (strongZeroDivisorGraph R).IsCutVertex a) :
    IsProperlyMaximalAnnihilator (a : R) := by
  rw [isProperlyMaximalAnnihilator_iff]
  refine ⟨(mem_strongZeroDivisorSet.mp a.2).1, fun b hb0 hba hsub ↦ ?_⟩
  have hba' := eq_zero_or_eq_of_isCutVertex_of_forall_adj ha (z := b) fun c hac ↦
    mem_rightAnnihilator_principalRightIdealSet_iff.mp (hsub
      (mem_rightAnnihilator_principalRightIdealSet_iff.mpr (strongZeroDivisorGraph_adj.mp hac).2))
  exact hba'.elim hb0 hba

/-- In $\mathbb{Z}_6$, the right annihilators of $4\mathbb{Z}_6$ and $2\mathbb{Z}_6$ coincide
(both equal $\{0, 3\}$). -/
theorem rightAnnihilator_four_eq_two_zmod_six :
    rightAnnihilator (principalRightIdealSet (4 : ZMod 6)) =
      rightAnnihilator (principalRightIdealSet (2 : ZMod 6)) := by
  ext x; simp only [mem_rightAnnihilator_principalRightIdealSet_iff]; revert x; decide

/-- Disproof of proper maximality of $r_{\mathbb{Z}_6}(4\mathbb{Z}_6)$ in $\mathbb{Z}_6$:
$2 \notin \{0, 4\}$ has the same right annihilator $\{0, 3\}$ as $4$. -/
theorem not_isProperlyMaximalAnnihilator_four_zmod_six :
    ¬IsProperlyMaximalAnnihilator (4 : ZMod 6) := by
  rw [isProperlyMaximalAnnihilator_iff]
  rintro ⟨-, hmax⟩
  exact hmax 2 (by decide) (by decide) rightAnnihilator_four_eq_two_zmod_six.le

/-- Repaired counterexample on $\mathbb{Z}_4$: $a = 2 \in V(\Gamma_s^*(\mathbb{Z}_4))$ has properly
maximal right annihilator $r_{\mathbb{Z}_4}(2\mathbb{Z}_4) = \{0, 2\}$, while $2$ is not a cut
vertex of $\Gamma_s^*(\mathbb{Z}_4)$. -/
theorem converse_prop2_11_counterexample_zmod_four :
    ∃ a : strongZeroDivisorSet (ZMod 4),
      (a : ZMod 4) = 2 ∧
        IsProperlyMaximalAnnihilator (a : ZMod 4) ∧
        ¬(strongZeroDivisorGraph (ZMod 4)).IsCutVertex a := by
  have h2 : (2 : ZMod 4) ∈ strongZeroDivisorSet (ZMod 4) := by
    rw [strongZeroDivisorSet_zmod_four]; exact Set.mem_singleton 2
  have hmax : IsProperlyMaximalAnnihilator (2 : ZMod 4) := by
    rw [isProperlyMaximalAnnihilator_iff]
    simp only [Set.subset_def, mem_rightAnnihilator_principalRightIdealSet_iff]; decide
  exact ⟨⟨2, h2⟩, rfl, hmax, converse_prop2_9_counterexample_zmod_four.2.2 ⟨2, h2⟩⟩

/-- Repaired counterexample on the commutative Baer $*$-ring $\mathbb{Z}_2 \times \mathbb{Z}_2$:
$a = (1, 0) \in V(\Gamma_s^*(\mathbb{Z}_2 \times \mathbb{Z}_2))$ has properly maximal right
annihilator $r_R(aR) = \{0\} \times \mathbb{Z}_2$, while $(1, 0)$ is not a cut vertex of
$\Gamma_s^*(\mathbb{Z}_2 \times \mathbb{Z}_2)$. -/
theorem converse_prop2_11_counterexample_zmod_two_prod :
    ∃ a : strongZeroDivisorSet (ZMod 2 × ZMod 2),
      (a : ZMod 2 × ZMod 2) = (1, 0) ∧
        IsProperlyMaximalAnnihilator (a : ZMod 2 × ZMod 2) ∧
        ¬(strongZeroDivisorGraph (ZMod 2 × ZMod 2)).IsCutVertex a := by
  have hset : ∀ x : ZMod 2 × ZMod 2,
      x ∈ strongZeroDivisorSet (ZMod 2 × ZMod 2) ↔ x = (1, 0) ∨ x = (0, 1) := fun x ↦ by
    simp only [mem_strongZeroDivisorSet_iff_exists]; revert x; decide
  let a : strongZeroDivisorSet (ZMod 2 × ZMod 2) := ⟨(1, 0), (hset (1, 0)).mpr (Or.inl rfl)⟩
  have hmax : IsProperlyMaximalAnnihilator ((1, 0) : ZMod 2 × ZMod 2) := by
    rw [isProperlyMaximalAnnihilator_iff]
    refine ⟨by decide, fun b hb0 hba hsub ↦ ?_⟩
    have h01 : ((0, 1) : ZMod 2 × ZMod 2) ∈
        rightAnnihilator (principalRightIdealSet ((1, 0) : ZMod 2 × ZMod 2)) :=
      mem_rightAnnihilator_principalRightIdealSet_iff.mpr fun _ ↦ by ext <;> simp
    have h1 := mem_rightAnnihilator_principalRightIdealSet_iff.mp (hsub h01) 1
    clear hsub h01; revert b hb0 hba h1; decide
  refine ⟨a, rfl, hmax, fun hcut ↦ ?_⟩
  obtain ⟨u, w, hua, hwa, -, hall⟩ :=
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
  have hu01 : (u : ZMod 2 × ZMod 2) = (0, 1) :=
    ((hset u).mp u.2).resolve_left fun h ↦ hua (Subtype.ext h)
  have hw01 : (w : ZMod 2 × ZMod 2) = (0, 1) :=
    ((hset w).mp w.2).resolve_left fun h ↦ hwa (Subtype.ext h)
  have huw : u = w := Subtype.ext (hu01.trans hw01.symm)
  subst huw
  have hmem := hall SimpleGraph.Walk.nil
  simp [hua.symm] at hmem

end SumPropertyAndProperMaximality

end Papers.arxiv_2408_05949
