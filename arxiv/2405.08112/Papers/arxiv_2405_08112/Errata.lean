module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Camps-Moreno, Hiram H. López,
   Eliseo Sarmiento, Ivan Soprunov, "On the affine permutation group of certain decreasing
   Cartesian codes", arXiv:2405.08112, https://arxiv.org/abs/2405.08112. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2405_08112.AdditiveSubgroups
public import Papers.arxiv_2405_08112.Defs
public import Papers.arxiv_2405_08112.MultiplicativeSubgroups

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Diagonal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Statement Discrepancies and Concrete Counterexamples for `arXiv:2405.08112`

This module formalizes concrete counterexamples, under standard Lean axioms only, witnessing the
five local statement discrepancies in Camps-Moreno, López, Sarmiento, and Soprunov
(`arXiv:2405.08112`, `ISIT.tex`). Each witness satisfies all
standing hypotheses of Section II (including $|A_i| \ge 2$, reduced exponent sets, divisibility
closure, and Borel closure where assumed), complementing the repaired theorems proved in
`MultiplicativeSubgroups.lean` and `AdditiveSubgroups.lean`.

## Main declarations

* `Papers.arxiv_2405_08112.erratum1_lemma14_witness`,
  `Papers.arxiv_2405_08112.erratum1_lemma14_counterexample`: over $\mathbb{F}_5$ with
  $G_0 = G_1 = \{1, 4\}$ and $G_2 = \mathbb{F}_5^*$, the weight-$2$ vector $a = (1, 2, 0)$ satisfies
  $a \cdot g \in G_2$ for all $g \in G_0 \times G_1 \times G_2$, refuting the unguarded claim of
  `\label{LA}` (`ISIT.tex:318-324`).
* `Papers.arxiv_2405_08112.erratum2_cor18_singular_counterexample`,
  `Papers.arxiv_2405_08112.erratum2_theorem20_singular_counterexample`,
  `Papers.arxiv_2405_08112.erratum2_theorem20_non_lower_triangular_counterexample`: witnesses over
  $\mathbb{F}_3$ showing that nonsingularity (and, in `ISIT.tex:428-437`, lower triangularity) of
  the affine block $A_1$ / $A_0$ cannot be omitted.
* `Papers.arxiv_2405_08112.erratum3_example22_zero_not_bij`: witness over $\mathbb{F}_{16}$
  showing $a = 0 \in \mathbb{F}_4, b = 0 \in G$ fails to define a bijection of
  `example20G` (`ISIT.tex:519-521`).
* `Papers.arxiv_2405_08112.erratum4_eq24_transposed_counterexample`,
  `Papers.arxiv_2405_08112.erratum4_example25_printed_table_transposed`: witnesses over
  $\mathbb{F}_{16}$ showing that preserving $\prod_i G_i$ requires $A_{ij} \in H_{ji}$ rather than
  $A_{ij} \in H_{ij}$ (`\eqref{24.01.29}`, `ISIT.tex:551-552`) and that `\label{24.01.24-ex1}`
  (`ISIT.tex:558-567`) prints $(H_{ji})$ in place of $(H_{ij})$.
* `Papers.arxiv_2405_08112.erratum5_example26_char2_formula_counterexample`,
  `Papers.arxiv_2405_08112.erratum5_example26_nontrivial_diag_affinePerm`: witnesses over
  $\mathbb{F}_{16}$ showing the characteristic-$2$ expansion mismatch (`T(x_1^3)` / cross terms at
  `ISIT.tex:575` for a valid $\mathcal{A}$-preserving map with $b = \alpha_{16}^{-1} \in H_{10}$)
  and exhibiting a nontrivial diagonal affine permutation $\mathrm{diag}(1, \alpha_{16}^5, 1)$
  (`ISIT.tex:576`).

## Source correspondence

* `ISIT.tex` (`arXiv:2405.08112`):
  `\label{LA}` (`ISIT.tex:318-324`), `\label{24.01.24-2}` (`ISIT.tex:388-396`),
  main block-subgroup theorem (`ISIT.tex:428-437`), additive example (`ISIT.tex:519-521`),
  `\eqref{24.01.29}` (`ISIT.tex:549-553`), `\label{24.01.24-ex1}` (`ISIT.tex:558-567`),
  and final example (`ISIT.tex:569-577`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08112

open CodingTheory Finset MvPolynomial Submodule
open scoped BigOperators Matrix

/-! ### 1. Cardinality condition in `\label{LA}` (`ISIT.tex:318-324`) -/

section ErratumOne

local instance instFactPrimeFiveErrata : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma mem_zpowers_neg_one_zmod5 {u : (ZMod 5)ˣ}
    (hu : u ∈ Subgroup.zpowers (-1 : (ZMod 5)ˣ)) : u = 1 ∨ u = -1 := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hu
  have h2 : (-1 : (ZMod 5)ˣ) ^ (2 : ℤ) = 1 := by decide
  have hmod : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  have hk_eq : (-1 : (ZMod 5)ˣ) ^ k = (-1 : (ZMod 5)ˣ) ^ (k % 2) := by
    conv_lhs => rw [hmod, zpow_add, zpow_mul, h2, one_zpow, one_mul]
  rw [← hk, hk_eq]
  have hr : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hr with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

private lemma orderOf_neg_one_zmod5 : orderOf (-1 : (ZMod 5)ˣ) = 2 := by
  have h1 := (Nat.dvd_prime Nat.prime_two).mp
    (orderOf_dvd_iff_pow_eq_one.mpr (by decide : (-1 : (ZMod 5)ˣ) ^ 2 = 1))
  rcases h1 with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) (by decide : (-1 : (ZMod 5)ˣ) ≠ 1)
  · exact h2

/-- Concrete counterexample over $\mathbb{F}_5$ showing that when $\lvert G_i\rvert >
\lvert G_j\rvert$, a weight-$2$ linear form can land entirely inside $G_i$. Here
$G_0 = G_1 = \{1, 4\}$, $G_2 = \mathbb{F}_5^*$, and $(1, 2, 0) \cdot g + 0 \in G_2$ for every
$g \in G_0 \times G_1 \times G_2$. -/
theorem erratum1_lemma14_witness :
    ∃ (G : Fin 3 → Subgroup (ZMod 5)ˣ) (_ : ∀ k, Fintype (G k))
      (a : Fin 3 → ZMod 5),
      (∀ k, 1 < Fintype.card (G k)) ∧
      2 ≤ #{k : Fin 3 | a k ≠ 0} ∧
      ∀ g ∈ cartesianSet (fun k ↦ multSubgroupSet (G k)),
        (∑ k, a k * g k) + 0 ∈ multSubgroupSet (G 2) := by
  classical
  let G : Fin 3 → Subgroup (ZMod 5)ˣ :=
    ![Subgroup.zpowers (-1 : (ZMod 5)ˣ), Subgroup.zpowers (-1 : (ZMod 5)ˣ), ⊤]
  let instFG : ∀ k, Fintype (G k) := fun k ↦ Fintype.ofFinite (G k)
  let a : Fin 3 → ZMod 5 := ![1, 2, 0]
  have hG : ∀ k, 1 < Fintype.card (G k) := fun k ↦ by
    rw [Fintype.card_eq_nat_card]
    fin_cases k
    · change 1 < Nat.card (Subgroup.zpowers (-1 : (ZMod 5)ˣ))
      rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_neg_one_zmod5]; decide
    · change 1 < Nat.card (Subgroup.zpowers (-1 : (ZMod 5)ˣ))
      rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, orderOf_neg_one_zmod5]; decide
    · change 1 < Nat.card (⊤ : Subgroup (ZMod 5)ˣ)
      rw [Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]; decide
  have hwt : 2 ≤ #{k : Fin 3 | a k ≠ 0} := by
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun k : Fin 3 ↦ a k ≠ 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, a] <;>
        decide
    exact (by decide : 2 ≤ #({0, 1} : Finset (Fin 3))).trans (Finset.card_le_card hsub)
  refine ⟨G, instFG, a, hG, hwt, fun g hg ↦ ?_⟩
  rw [mem_cartesianSet_iff] at hg
  obtain ⟨h0_ne, hu0⟩ := mem_multSubgroupSet_iff.mp (hg 0)
  obtain ⟨h1_ne, hu1⟩ := mem_multSubgroupSet_iff.mp (hg 1)
  have hg0 : g 0 = 1 ∨ g 0 = 4 := by
    rcases mem_zpowers_neg_one_zmod5 hu0 with h | h
    · left; exact (congrArg Units.val h : (g 0 : ZMod 5) = (1 : (ZMod 5)ˣ))
    · right; exact (congrArg Units.val h : (g 0 : ZMod 5) = (-1 : (ZMod 5)ˣ))
  have hg1 : g 1 = 1 ∨ g 1 = 4 := by
    rcases mem_zpowers_neg_one_zmod5 hu1 with h | h
    · left; exact (congrArg Units.val h : (g 1 : ZMod 5) = (1 : (ZMod 5)ˣ))
    · right; exact (congrArg Units.val h : (g 1 : ZMod 5) = (-1 : (ZMod 5)ˣ))
  have hsum_ne : (∑ k : Fin 3, a k * g k) + 0 ≠ 0 := by
    rw [Fin.sum_univ_three]
    have ha0 : a 0 = 1 := rfl
    have ha1 : a 1 = 2 := rfl
    have ha2 : a 2 = 0 := rfl
    rw [ha0, ha1, ha2, one_mul, zero_mul, add_zero, add_zero]
    rcases hg0 with h0 | h0 <;> rcases hg1 with h1 | h1 <;> rw [h0, h1] <;> decide
  exact mem_multSubgroupSet_iff.mpr ⟨hsum_ne, Subgroup.mem_top _⟩

/-- Refutation of the unguarded universal claim in `\label{LA}` (`ISIT.tex:318-324`): without a
cardinality comparison such as $\lvert G_i\rvert \le \lvert G_j\rvert$ for some $a_j \ne 0$, the
inner product `a ⬝ᵥ g + b` need not leave `G i`. -/
theorem erratum1_lemma14_counterexample :
    ¬ (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
        (G : Fin m → Subgroup Fˣ) [∀ k, Fintype (G k)],
        (∀ k, 1 < Fintype.card (G k)) →
        ∀ (i : Fin m) (a : Fin m → F), 2 ≤ #{k : Fin m | a k ≠ 0} → ∀ b : F,
          ∃ g ∈ cartesianSet (fun k ↦ multSubgroupSet (G k)),
            (∑ k, a k * g k) + b ∉ multSubgroupSet (G i)) := by
  classical
  intro hall
  obtain ⟨G, instFG, a, hG, hwt, hmem⟩ := erratum1_lemma14_witness
  let _ : ∀ k, Fintype (G k) := instFG
  obtain ⟨g, hg, hnot⟩ := hall (ZMod 5) G hG 2 a hwt 0
  exact hnot (hmem g hg)

end ErratumOne

/-! ### 2. Missing nonsingularity and lower triangularity in `ISIT.tex:388-396, 428-437` -/

section ErratumTwo

local instance instFactPrimeThreeErrata : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Counterexample over $\mathbb{F}_3$ showing that the nonsingularity condition `IsUnit A₁.det`
cannot be omitted from `\label{24.01.24-2}` (`ISIT.tex:388-396`): with $s = 1$, $m = 2$,
$L = \{1, x_0\}$ (reduced, divisibility-closed, and Borel-closed), and lower triangular singular
block $A_1 = (0)$, the matrix $A = \mathrm{diag}(0, 1)$ fails `IsAffinePermutation`. -/
theorem erratum2_cor18_singular_counterexample :
    ∃ (L : Set (Fin 2 → ℕ)) (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) (b : Fin 2 → ZMod 3),
      L ⊆ cartesianReducedExponents (mixedTorusSet (ZMod 3) 1 2) ∧
      IsDivisibilityClosed L ∧
      HasBorelProperty L ∧
      (∀ i : Fin 2, 1 ≤ i.1 → b i = 0) ∧
      (∀ i j : Fin 2, i.1 < 1 → 1 ≤ j.1 → A i j = 0) ∧
      (∀ i j : Fin 2, 1 ≤ i.1 → j.1 < 1 → A i j = 0) ∧
      (∀ i j : Fin 2, 1 ≤ i.1 → 1 ≤ j.1 → A i j = if i = j then 1 else 0) ∧
      Matrix.IsLowerTriangular
        (Matrix.of fun i j : Fin 1 ↦ A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) ∧
      ¬ IsAffinePermutation (mixedTorusSet (ZMod 3) 1 2) L A b := by
  classical
  let L : Set (Fin 2 → ℕ) := ({![0, 0], ![1, 0]} : Finset (Fin 2 → ℕ))
  let A : Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.of ![![0, 0], ![0, 1]]
  let b : Fin 2 → ZMod 3 := 0
  have hL : L ⊆ cartesianReducedExponents (mixedTorusSet (ZMod 3) 1 2) := by
    intro ν hν
    simp only [L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hν
    rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
    intro i
    fin_cases i <;> dsimp
    · have h0 : mixedTorusSet (ZMod 3) 1 2 0 = Set.univ := mixedTorusSet_of_lt (by decide)
      have hcard : Fintype.card ↥(mixedTorusSet (ZMod 3) 1 2 0) = 3 := by
        rw [Fintype.card_congr (Equiv.mk Subtype.val (fun x ↦ ⟨x, h0 ▸ Set.mem_univ x⟩)
          (fun _ ↦ rfl) fun _ ↦ rfl), ZMod.card]
      rw [hcard]
      rcases hν with rfl | rfl <;> decide
    · have h1 : mixedTorusSet (ZMod 3) 1 2 1 = multSubgroupSet (⊤ : Subgroup (ZMod 3)ˣ) :=
        mixedTorusSet_of_le (by decide)
      have hcard : Fintype.card ↥(mixedTorusSet (ZMod 3) 1 2 1) = 2 := by
        have heq := congrArg (fun S : Set (ZMod 3) ↦ Nat.card S) h1
        rw [Fintype.card_eq_nat_card, heq, ← Fintype.card_eq_nat_card, card_multSubgroupSet,
          ← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_units,
          Nat.card_eq_fintype_card, ZMod.card]
      rw [hcard]
      rcases hν with rfl | rfl <;> decide
  have hdec : IsDivisibilityClosed L := by
    rw [isDivisibilityClosed_iff]
    intro u v hu hvu
    simp only [L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    have hv_eq : ∀ x y : ℕ, v 0 = x → v 1 = y → v = ![x, y] := by
      rintro x y rfl rfl; ext k; fin_cases k <;> rfl
    have hv0 := hvu 0
    have hv1 := hvu 1
    rcases hu with rfl | rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv0 hv1
      exact Or.inl (hv_eq 0 0 (by omega) (by omega))
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv0 hv1
      have h10 : v 1 = 0 := by omega
      rcases (by omega : v 0 = 0 ∨ v 0 = 1) with hv0' | hv0'
      · exact Or.inl (hv_eq 0 0 hv0' h10)
      · exact Or.inr (hv_eq 1 0 hv0' h10)
  have hB : HasBorelProperty L := by
    rw [hasBorelProperty_iff]
    intro u hu i j hji hui
    simp only [L, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
    fin_cases i <;> fin_cases j <;> rcases hu with rfl | rfl <;> simp at hji hui
  have hA_top : ∀ i j : Fin 2, i.1 < 1 → 1 ≤ j.1 → A i j = 0 := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> dsimp at hi hj
    · omega
    · simp [A]
    · omega
    · omega
  have hA_bot : ∀ i j : Fin 2, 1 ≤ i.1 → j.1 < 1 → A i j = 0 := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> dsimp at hi hj
    · omega
    · omega
    · simp [A]
    · omega
  have hA_id : ∀ i j : Fin 2, 1 ≤ i.1 → 1 ≤ j.1 → A i j = if i = j then 1 else 0 := by
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> dsimp at hi hj
    · omega
    · omega
    · omega
    · simp [A]
  have hlt : Matrix.IsLowerTriangular
      (Matrix.of fun i j : Fin 1 ↦ A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩) := by
    intro i j (hij : i < j)
    fin_cases i; fin_cases j; dsimp at hij; omega
  refine ⟨L, A, b, hL, hdec, hB, fun i hi ↦ rfl, hA_top, hA_bot, hA_id, hlt, fun hperm ↦ ?_⟩
  · have himg := (isAffinePermutation_iff.mp hperm).1
    have hP1 : (![1, 1] : Fin 2 → ZMod 3) ∈ cartesianSet (mixedTorusSet (ZMod 3) 1 2) :=
      mem_cartesianSet_iff.mpr fun i ↦ by fin_cases i <;> simp [mem_mixedTorusSet_iff]
    have hmem : (![1, 1] : Fin 2 → ZMod 3) ∈
        affineVec A b '' cartesianSet (mixedTorusSet (ZMod 3) 1 2) := himg.symm ▸ hP1
    obtain ⟨P, _, hPQ⟩ := hmem
    have h0 := congrFun hPQ 0
    simp only [affineVec_apply, Fin.sum_univ_two, A, b, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero, Pi.zero_apply] at h0
    revert h0; decide

/-- Counterexample over $\mathbb{F}_3$ showing that the main block-subgroup theorem
(`ISIT.tex:428-437`) also fails when the upper-left block $A_0$ is singular. -/
theorem erratum2_theorem20_singular_counterexample :
    ∃ (m₀ l : ℕ) (m_block : Fin l → ℕ) (G : Fin l → Subgroup (ZMod 3)ˣ)
      (_ : ∀ k, Fintype (G k))
      (_ : ∀ i, Fintype ↥(blockTorusSet (ZMod 3) m₀ m_block G i))
      (L : Set (Fin (m₀ + ∑ k : Fin l, m_block k) → ℕ))
      (A : Matrix (Fin (m₀ + ∑ k : Fin l, m_block k))
        (Fin (m₀ + ∑ k : Fin l, m_block k)) (ZMod 3))
      (b : Fin (m₀ + ∑ k : Fin l, m_block k) → ZMod 3),
      0 < m₀ ∧ 0 < l ∧ (∀ k, 0 < m_block k) ∧
      Function.Injective G ∧ (∀ k, 1 < Fintype.card (G k)) ∧
      L ⊆ cartesianReducedExponents (blockTorusSet (ZMod 3) m₀ m_block G) ∧
      IsDivisibilityClosed L ∧ HasBorelProperty L ∧
      (∀ i, m₀ ≤ i.1 → b i = 0) ∧
      (∀ i j, i.1 < m₀ → m₀ ≤ j.1 → A i j = 0) ∧
      (∀ i j, m₀ ≤ i.1 → j.1 < m₀ → A i j = 0) ∧
      (∀ i j, m₀ ≤ i.1 → m₀ ≤ j.1 → A i j = if i = j then 1 else 0) ∧
      Matrix.IsLowerTriangular (Matrix.of fun i j : Fin m₀ ↦
        A (Fin.castAdd (∑ k : Fin l, m_block k) i)
          (Fin.castAdd (∑ k : Fin l, m_block k) j)) ∧
      ¬ IsAffinePermutation (blockTorusSet (ZMod 3) m₀ m_block G) L A b := by
  classical
  let m₀ : ℕ := 1
  let l : ℕ := 1
  let m_block : Fin l → ℕ := fun _ ↦ 1
  let G : Fin l → Subgroup (ZMod 3)ˣ := fun _ ↦ ⊤
  let instFG : ∀ k, Fintype (G k) := fun k ↦ inferInstance
  let instFB : ∀ i, Fintype ↥(blockTorusSet (ZMod 3) m₀ m_block G i) :=
    fun i ↦ instFintypeBlockTorusSet m₀ m_block G i
  let m : ℕ := m₀ + ∑ k : Fin l, m_block k
  have hm : m = 2 := by
    dsimp only [m, m₀, l, m_block]
    rw [Fin.sum_univ_one]
  let L : Set (Fin m → ℕ) := {ν | ν ⟨0, by omega⟩ ≤ 1 ∧ ∀ k : Fin m, k.1 ≠ 0 → ν k = 0}
  let A : Matrix (Fin m) (Fin m) (ZMod 3) := Matrix.of fun i j ↦
    if i.1 = 1 ∧ j.1 = 1 then 1 else 0
  let b : Fin m → ZMod 3 := 0
  have hG_nt : ∀ k, 1 < @Fintype.card (G k) (instFG k) := fun k ↦ by
    rw [Fintype.card_eq_nat_card]; change 1 < Nat.card (⊤ : Subgroup (ZMod 3)ˣ)
    rw [Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]; decide
  have hL : L ⊆ cartesianReducedExponents (blockTorusSet (ZMod 3) m₀ m_block G) := by
    intro ν hν
    rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
    intro i
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have hbi : blockTorusSet (ZMod 3) m₀ m_block G i = Set.univ :=
        blockTorusSet_of_lt (by omega : i.1 < m₀)
      have hcard : Fintype.card ↥(blockTorusSet (ZMod 3) m₀ m_block G i) = 3 := by
        rw [Fintype.card_congr (Equiv.mk Subtype.val (fun x ↦ ⟨x, hbi ▸ Set.mem_univ x⟩)
          (fun _ ↦ rfl) fun _ ↦ rfl), ZMod.card]
      have hν0 := hν.1
      rw [← hi_eq] at hν0
      omega
    · have hbi : blockTorusSet (ZMod 3) m₀ m_block G i =
          multSubgroupSet (⊤ : Subgroup (ZMod 3)ˣ) := by
        rcases hcoord : blockSubgroupCoord m₀ m_block i with _ | k
        · exfalso
          exact hi0 (by
            have := (blockSubgroupCoord_eq_none_iff m₀ m_block i).mp hcoord
            omega)
        · obtain ⟨t, rfl⟩ := (blockSubgroupCoord_eq_some_iff m₀ m_block i k).mp hcoord
          exact blockTorusSet_natAdd_finSigmaFinEquiv (ZMod 3) m₀ m_block G k t
      have hcard : Fintype.card ↥(blockTorusSet (ZMod 3) m₀ m_block G i) = 2 := by
        have heq := congrArg (fun S : Set (ZMod 3) ↦ Nat.card S) hbi
        rw [Fintype.card_eq_nat_card, heq, ← Fintype.card_eq_nat_card, card_multSubgroupSet,
          ← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_units,
          Nat.card_eq_fintype_card, ZMod.card]
      have hνi := hν.2 i hi0
      omega
  have hdec : IsDivisibilityClosed L := by
    rw [isDivisibilityClosed_iff]
    intro u v hu hvu
    refine ⟨(hvu _).trans hu.1, fun k hk ↦ Nat.eq_zero_of_le_zero ((hvu k).trans (hu.2 k hk).le)⟩
  have hB : HasBorelProperty L := by
    rw [hasBorelProperty_iff]
    intro u hu i j hji hui
    have hi0 : i.1 ≠ 0 := by
      have := j.isLt
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hji)
    exact absurd (hu.2 i hi0) hui.ne'
  have hA₀_lt : Matrix.IsLowerTriangular
      (Matrix.of fun i j : Fin m₀ ↦
        A (Fin.castAdd (∑ k : Fin l, m_block k) i)
          (Fin.castAdd (∑ k : Fin l, m_block k) j)) := by
    intro i j (hij : i < j)
    dsimp only [m₀] at i j
    fin_cases i; fin_cases j; dsimp at hij; omega
  refine ⟨m₀, l, m_block, G, instFG, instFB, L, A, b,
    by decide, by decide, fun _ ↦ by decide,
    fun k₁ k₂ _ ↦ Subsingleton.elim k₁ k₂, hG_nt, hL, hdec, hB,
    fun i _ ↦ rfl, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_,
    hA₀_lt, fun hperm ↦ ?_⟩
  · simp only [A, Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  · simp only [A, Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  · simp only [A, Matrix.of_apply]
    have hi1 : i.1 = 1 := by omega
    have hj1 : j.1 = 1 := by omega
    have hij : i = j := Fin.ext (hi1.trans hj1.symm)
    simp [hij, hj1]
  · have himg := (isAffinePermutation_iff.mp hperm).1
    have hP1 : (fun _ : Fin m ↦ (1 : ZMod 3)) ∈
        cartesianSet (blockTorusSet (ZMod 3) m₀ m_block G) := by
      rw [mem_cartesianSet_iff]; intro i
      rcases hcoord : blockSubgroupCoord m₀ m_block i with _ | k
      · rw [blockTorusSet_of_lt ((blockSubgroupCoord_eq_none_iff m₀ m_block i).mp hcoord)]
        exact Set.mem_univ _
      · obtain ⟨t, rfl⟩ := (blockSubgroupCoord_eq_some_iff m₀ m_block i k).mp hcoord
        rw [blockTorusSet_natAdd_finSigmaFinEquiv]
        exact one_mem_multSubgroupSet _
    have hmem : (fun _ : Fin m ↦ (1 : ZMod 3)) ∈
        affineVec A b '' cartesianSet (blockTorusSet (ZMod 3) m₀ m_block G) := himg.symm ▸ hP1
    obtain ⟨P, _, hPQ⟩ := hmem
    have h0 := congrFun hPQ ⟨0, by omega⟩
    have hsum0 : (affineVec A b P) ⟨0, by omega⟩ = 0 := by
      rw [affineVec_apply]
      have hz : ∑ j : Fin m, A ⟨0, by omega⟩ j * P j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hA0j : A ⟨0, by omega⟩ j = 0 := by
            simp only [A, Matrix.of_apply]
            exact ite_eq_right_iff.mpr fun h ↦ by omega
          rw [hA0j, zero_mul]
      rw [hz, zero_add]
      rfl
    rw [hsum0] at h0
    exact zero_ne_one h0

/-- Counterexample over $\mathbb{F}_3$ showing that the main block-subgroup theorem
(`ISIT.tex:428-437`) also fails when the upper-left block $A_0$ is invertible yet not lower
triangular: for $m_0 = 2$, $l = 1$, $m_1 = 1$, $L = \{1, x_0\}$ (Borel-closed), and
$A_0 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($\det A_0 = -1 \ne 0$), $T(x_0) = x_1 \notin
\mathrm{Span}(L)$. -/
theorem erratum2_theorem20_non_lower_triangular_counterexample :
    ∃ (m₀ l : ℕ) (m_block : Fin l → ℕ) (G : Fin l → Subgroup (ZMod 3)ˣ)
      (_ : ∀ k, Fintype (G k))
      (_ : ∀ i, Fintype ↥(blockTorusSet (ZMod 3) m₀ m_block G i))
      (L : Set (Fin (m₀ + ∑ k : Fin l, m_block k) → ℕ))
      (A : Matrix (Fin (m₀ + ∑ k : Fin l, m_block k))
        (Fin (m₀ + ∑ k : Fin l, m_block k)) (ZMod 3))
      (b : Fin (m₀ + ∑ k : Fin l, m_block k) → ZMod 3),
      1 < m₀ ∧ 0 < l ∧ (∀ k, 0 < m_block k) ∧
      Function.Injective G ∧ (∀ k, 1 < Fintype.card (G k)) ∧
      L ⊆ cartesianReducedExponents (blockTorusSet (ZMod 3) m₀ m_block G) ∧
      IsDivisibilityClosed L ∧ HasBorelProperty L ∧
      (∀ i, m₀ ≤ i.1 → b i = 0) ∧
      (∀ i j, i.1 < m₀ → m₀ ≤ j.1 → A i j = 0) ∧
      (∀ i j, m₀ ≤ i.1 → j.1 < m₀ → A i j = 0) ∧
      (∀ i j, m₀ ≤ i.1 → m₀ ≤ j.1 → A i j = if i = j then 1 else 0) ∧
      IsUnit (Matrix.of fun i j : Fin m₀ ↦
        A (Fin.castAdd (∑ k : Fin l, m_block k) i)
          (Fin.castAdd (∑ k : Fin l, m_block k) j)).det ∧
      ¬ IsAffinePermutation (blockTorusSet (ZMod 3) m₀ m_block G) L A b := by
  classical
  let m₀ : ℕ := 2
  let l : ℕ := 1
  let m_block : Fin l → ℕ := fun _ ↦ 1
  let G : Fin l → Subgroup (ZMod 3)ˣ := fun _ ↦ ⊤
  let instFG : ∀ k, Fintype (G k) := fun k ↦ inferInstance
  let instFB : ∀ i, Fintype ↥(blockTorusSet (ZMod 3) m₀ m_block G i) :=
    fun i ↦ instFintypeBlockTorusSet m₀ m_block G i
  let m : ℕ := m₀ + ∑ k : Fin l, m_block k
  have hm : m = 3 := by
    dsimp only [m, m₀, l, m_block]
    rw [Fin.sum_univ_one]
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let L : Set (Fin m → ℕ) := {ν | ν i₀ ≤ 1 ∧ ∀ k : Fin m, k.1 ≠ 0 → ν k = 0}
  let A : Matrix (Fin m) (Fin m) (ZMod 3) := Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 2) then 1 else 0
  let b : Fin m → ZMod 3 := 0
  have hG_nt : ∀ k, 1 < @Fintype.card (G k) (instFG k) := fun k ↦ by
    rw [Fintype.card_eq_nat_card]; change 1 < Nat.card (⊤ : Subgroup (ZMod 3)ˣ)
    rw [Subgroup.card_top, Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]; decide
  have hL : L ⊆ cartesianReducedExponents (blockTorusSet (ZMod 3) m₀ m_block G) := by
    intro ν hν
    rw [Finset.mem_coe, mem_cartesianReducedExponents_iff]
    intro i
    by_cases hi2 : i.1 < 2
    · have hbi : blockTorusSet (ZMod 3) m₀ m_block G i = Set.univ :=
        blockTorusSet_of_lt (by omega : i.1 < m₀)
      have hcard : Fintype.card ↥(blockTorusSet (ZMod 3) m₀ m_block G i) = 3 := by
        rw [Fintype.card_congr (Equiv.mk Subtype.val (fun x ↦ ⟨x, hbi ▸ Set.mem_univ x⟩)
          (fun _ ↦ rfl) fun _ ↦ rfl), ZMod.card]
      by_cases hi0 : i.1 = 0
      · have hieq : i = i₀ := Fin.ext hi0
        have h0 := hν.1
        rw [← hieq] at h0; omega
      · have hi0' := hν.2 i hi0; omega
    · have hi0 : i.1 ≠ 0 := by omega
      have hbi : blockTorusSet (ZMod 3) m₀ m_block G i =
          multSubgroupSet (⊤ : Subgroup (ZMod 3)ˣ) := by
        rcases hcoord : blockSubgroupCoord m₀ m_block i with _ | k
        · exfalso; exact hi2 (by
            have := (blockSubgroupCoord_eq_none_iff m₀ m_block i).mp hcoord
            omega)
        · obtain ⟨t, rfl⟩ := (blockSubgroupCoord_eq_some_iff m₀ m_block i k).mp hcoord
          exact blockTorusSet_natAdd_finSigmaFinEquiv (ZMod 3) m₀ m_block G k t
      have hcard : Fintype.card ↥(blockTorusSet (ZMod 3) m₀ m_block G i) = 2 := by
        have heq := congrArg (fun S : Set (ZMod 3) ↦ Nat.card S) hbi
        rw [Fintype.card_eq_nat_card, heq, ← Fintype.card_eq_nat_card, card_multSubgroupSet,
          ← Nat.card_eq_fintype_card, Subgroup.card_top, Nat.card_units,
          Nat.card_eq_fintype_card, ZMod.card]
      have hνi := hν.2 i hi0; omega
  have hdec : IsDivisibilityClosed L := by
    rw [isDivisibilityClosed_iff]
    intro u v hu hvu
    refine ⟨(hvu _).trans hu.1, fun k hk ↦ Nat.eq_zero_of_le_zero ((hvu k).trans (hu.2 k hk).le)⟩
  have hB : HasBorelProperty L := by
    rw [hasBorelProperty_iff]
    intro u hu i j hji hui
    have hi0 : i.1 ≠ 0 := by
      have := j.isLt
      exact Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hji)
    exact absurd (hu.2 i hi0) hui.ne'
  have hA₀_unit : IsUnit
      (Matrix.of fun i j : Fin m₀ ↦
        A (Fin.castAdd (∑ k : Fin l, m_block k) i)
          (Fin.castAdd (∑ k : Fin l, m_block k) j)).det := by
    dsimp only [m₀]
    rw [Matrix.det_fin_two]
    have hdet : A (Fin.castAdd _ 0) (Fin.castAdd _ 0) * A (Fin.castAdd _ 1) (Fin.castAdd _ 1) -
        A (Fin.castAdd _ 0) (Fin.castAdd _ 1) * A (Fin.castAdd _ 1) (Fin.castAdd _ 0) =
        (-1 : ZMod 3) := by
      simp only [A, Matrix.of_apply, Fin.val_castAdd, Fin.val_zero, Fin.val_one]
      decide
    dsimp only [Matrix.of_apply]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by decide)
  refine ⟨m₀, l, m_block, G, instFG, instFB, L, A, b,
    by decide, by decide, fun _ ↦ by decide,
    fun k₁ k₂ _ ↦ Subsingleton.elim k₁ k₂, hG_nt, hL, hdec, hB,
    fun i _ ↦ rfl, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_, fun i j hi hj ↦ ?_,
    hA₀_unit, fun hperm ↦ ?_⟩
  · simp only [A, Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  · simp only [A, Matrix.of_apply]; exact ite_eq_right_iff.mpr fun h ↦ by omega
  · simp only [A, Matrix.of_apply]
    have hi2 : i.1 = 2 := by omega
    have hj2 : j.1 = 2 := by omega
    have hij : i = j := Fin.ext (hi2.trans hj2.symm)
    simp [hij, hj2]
  · let ν₀ : Fin m → ℕ := Pi.single i₀ 1
    let ν₁ : Fin m → ℕ := Pi.single i₁ 1
    have hν₀_mem : ν₀ ∈ L := ⟨by simp [ν₀], fun k hk ↦ by
      have hne : k ≠ i₀ := fun h ↦ hk (congrArg Fin.val h)
      simp [ν₀, hne]⟩
    have hred_span := (isAffinePermutation_iff.mp hperm).2 ν₀ hν₀_mem
    have hmon₀ : cartesianMonomial (ZMod 3) ν₀ = MvPolynomial.X i₀ := by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm ν₀)
          (fun k n ↦ (MvPolynomial.X k : MvPolynomial (Fin m) (ZMod 3)) ^ n) (fun _ ↦ pow_zero _),
        Finset.prod_eq_single i₀]
      · simp [ν₀, Finsupp.equivFunOnFinite]
      · intro k _ hk; simp [ν₀, Finsupp.equivFunOnFinite, hk]
      · intro hm0; exact (hm0 (Finset.mem_univ i₀)).elim
    have hmon₁ : cartesianMonomial (ZMod 3) ν₁ = MvPolynomial.X i₁ := by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm ν₁)
          (fun k n ↦ (MvPolynomial.X k : MvPolynomial (Fin m) (ZMod 3)) ^ n) (fun _ ↦ pow_zero _),
        Finset.prod_eq_single i₁]
      · simp [ν₁, Finsupp.equivFunOnFinite]
      · intro k _ hk; simp [ν₁, Finsupp.equivFunOnFinite, hk]
      · intro hm1; exact (hm1 (Finset.mem_univ i₁)).elim
    have hT_eq : affinePoly A b (cartesianMonomial (ZMod 3) ν₀) =
        cartesianMonomial (ZMod 3) ν₁ := by
      rw [hmon₀, affinePoly_X, hmon₁]
      have hsum : ∑ j : Fin m, MvPolynomial.C (A i₀ j) * MvPolynomial.X j = MvPolynomial.X i₁ := by
        rw [Finset.sum_eq_single i₁]
        · have hA01 : A i₀ i₁ = 1 := by simp [A, i₀, i₁]
          rw [hA01, map_one, one_mul]
        · intro j _ hji
          have hA0j : A i₀ j = 0 := by
            simp only [A, Matrix.of_apply, i₀]
            exact ite_eq_right_iff.mpr fun h ↦ by
              rcases h with ⟨_, hj1⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
              · exact absurd (Fin.ext hj1) hji
              · exact absurd h01 (by decide)
              · exact absurd h02 (by decide)
          rw [hA0j, map_zero, zero_mul]
        · intro hm1; exact (hm1 (Finset.mem_univ i₁)).elim
      simp [hsum, b]
    have hν₁_red : ν₁ ∈ cartesianReducedExponents (blockTorusSet (ZMod 3) m₀ m_block G) := by
      rw [mem_cartesianReducedExponents_iff]
      intro i
      by_cases hi_eq : i = i₁
      · subst hi_eq
        have hbi : blockTorusSet (ZMod 3) m₀ m_block G i₁ = Set.univ :=
          blockTorusSet_of_lt (by simp [i₁, m₀])
        have hcard : Fintype.card ↥(blockTorusSet (ZMod 3) m₀ m_block G i₁) = 3 := by
          rw [Fintype.card_congr (Equiv.mk Subtype.val (fun x ↦ ⟨x, hbi ▸ Set.mem_univ x⟩)
            (fun _ ↦ rfl) fun _ ↦ rfl), ZMod.card]
        rw [hcard]; simp [ν₁]
      · have h0 : ν₁ i = 0 := by simp [ν₁, hi_eq]
        rw [h0, Fintype.card_eq_nat_card]
        rcases hcoord : blockSubgroupCoord m₀ m_block i with _ | k
        · rw [blockTorusSet_of_lt ((blockSubgroupCoord_eq_none_iff m₀ m_block i).mp hcoord),
            ← Fintype.card_eq_nat_card, Fintype.card_pos_iff]
          exact ⟨⟨0, Set.mem_univ _⟩⟩
        · obtain ⟨t, rfl⟩ := (blockSubgroupCoord_eq_some_iff m₀ m_block i k).mp hcoord
          rw [blockTorusSet_natAdd_finSigmaFinEquiv, ← Fintype.card_eq_nat_card,
            card_multSubgroupSet]
          exact lt_trans Nat.zero_lt_one (hG_nt k)
    have hred_self : cartesianReduce (blockTorusSet (ZMod 3) m₀ m_block G)
        (cartesianMonomial (ZMod 3) ν₁) = cartesianMonomial (ZMod 3) ν₁ :=
      cartesianReduce_eq_self_of_mem _ (by
        rw [cartesianSpanOfExponents_def]
        exact Submodule.subset_span ⟨ν₁, hν₁_red, rfl⟩)
    rw [hT_eq, hred_self, cartesianSpanOfExponents_def] at hred_span
    have hcoeff0 : (cartesianMonomial (ZMod 3) ν₁).coeff
        (Finsupp.equivFunOnFinite.symm ν₁) = 0 := by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun c x _ hx ↦ by simp [hx]) hred_span
      rintro _ ⟨μ, hμ, rfl⟩
      rw [cartesianMonomial_def, MvPolynomial.coeff_monomial]
      have hne : Finsupp.equivFunOnFinite.symm μ ≠ Finsupp.equivFunOnFinite.symm ν₁ := fun h ↦ by
        have hmu : μ = ν₁ := Finsupp.equivFunOnFinite.symm.injective h
        have h10 : ν₁ i₁ = 1 := by simp [ν₁]
        have hmu0 : μ i₁ = 0 := hμ.2 i₁ (by simp [i₁])
        rw [hmu, h10] at hmu0; exact one_ne_zero hmu0
      simp [hne]
    rw [cartesianMonomial_def, MvPolynomial.coeff_monomial] at hcoeff0
    simp at hcoeff0

end ErratumTwo

/-! ### 3. Missing $a \ne 0$ in `ISIT.tex:519-521` -/

section ErratumThree

/-- Counterexample in `example20G`: $a = 0 \in \mathbb{F}_4$ and $b = 0 \in G$ do not yield a
bijection of `example20G`, showing the hypothesis $a \ne 0$ omitted from `ISIT.tex:520-521` is
necessary. -/
theorem erratum3_example22_zero_not_bij :
    (0 : F16) ∈ example20G ∧ (0 : F16) ∈ example20SubfieldF4 ∧
      (fun x : F16 ↦ 0 * x + 0) '' (example20G : Set F16) ≠ (example20G : Set F16) ∧
      ¬ Set.BijOn (fun x : F16 ↦ 0 * x + 0) (example20G : Set F16) (example20G : Set F16) := by
  refine ⟨example20G.zero_mem, example20SubfieldF4.zero_mem, ?_, ?_⟩
  · intro himg
    have h := (example20_repaired_bij_iff 0 0).mp himg
    exact h.2.2 rfl
  · intro hbij
    exact ((example20_repaired_bij_iff 0 0).mp
      ((image_affine_eq_iff_bijOn example20G 0 0).mpr hbij)).2.2 rfl

end ErratumThree

/-! ### 4. Transposed $H_{ij}$ indices in `\eqref{24.01.29}` and `\label{24.01.24-ex1}` -/

section ErratumFour

/-- Counterexample to the literal index order $A_{ij} \in H_{ij}$ printed in `\eqref{24.01.29}`
(`ISIT.tex:551-552`): in the setting of `\label{24.01.24-ex1}` (`ex23G`), the matrix
$A = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ preserves
$G_0 \times G_1 \times G_2$, yet $A_{0,2} = 1 \notin H_{0,2} = \{0\}$ (instead
$A_{0,2} \in H_{2,0}$). -/
theorem erratum4_eq24_transposed_counterexample :
    let A : Matrix (Fin 3) (Fin 3) F16 := Matrix.of ![![1, 0, 1], ![0, 1, 0], ![0, 0, 1]]
    affineVec A 0 '' cartesianSet (fun i ↦ (ex23G i : Set F16)) =
        cartesianSet (fun i ↦ (ex23G i : Set F16)) ∧
      A 0 2 ∉ addPairStabilizer (ex23G 0) (ex23G 2) ∧
      A 0 2 ∈ addPairStabilizer (ex23G 2) (ex23G 0) := by
  intro A
  have h20 : ex23G 2 ≤ ex23G 0 := ex23G_two_lt_zero_and_stabilizer_lt_pair.1.le
  have himg : affineVec A 0 '' cartesianSet (fun i ↦ (ex23G i : Set F16)) =
      cartesianSet (fun i ↦ (ex23G i : Set F16)) := by
    ext Q; constructor
    · rintro ⟨P, hP, rfl⟩
      rw [mem_cartesianSet_iff] at hP ⊢
      intro i
      fin_cases i
      · change affineVec A 0 P 0 ∈ ex23G 0
        have hval : affineVec A 0 P 0 = P 0 + P 2 := by
          simp [affineVec_apply, Fin.sum_univ_three, A]
        rw [hval]
        exact (ex23G 0).add_mem (hP 0) (h20 (hP 2))
      · change affineVec A 0 P 1 ∈ ex23G 1
        have hval : affineVec A 0 P 1 = P 1 := by
          simp [affineVec_apply, Fin.sum_univ_three, A]
        rw [hval]
        exact hP 1
      · change affineVec A 0 P 2 ∈ ex23G 2
        have hval : affineVec A 0 P 2 = P 2 := by
          simp [affineVec_apply, Fin.sum_univ_three, A]
        rw [hval]
        exact hP 2
    · intro hQ
      rw [mem_cartesianSet_iff] at hQ
      let P : Fin 3 → F16 := ![Q 0 - Q 2, Q 1, Q 2]
      refine ⟨P, mem_cartesianSet_iff.mpr fun i ↦ by
        fin_cases i
        · exact (ex23G 0).sub_mem (hQ 0) (h20 (hQ 2))
        · exact hQ 1
        · exact hQ 2, ?_⟩
      ext i
      fin_cases i
      · simp [affineVec_apply, Fin.sum_univ_three, A, P]
      · simp [affineVec_apply, Fin.sum_univ_three, A, P]
      · simp [affineVec_apply, Fin.sum_univ_three, A, P]
  have hnot : A 0 2 ∉ addPairStabilizer (ex23G 0) (ex23G 2) := by
    rw [addPairStabilizer_ex23G_02, AddSubgroup.mem_bot]
    simp [A]
  have hmem : A 0 2 ∈ addPairStabilizer (ex23G 2) (ex23G 0) := by
    have hA02 : A 0 2 = 1 := by simp [A]
    rw [addPairStabilizer_ex23G_20, hA02]
    exact h20 (mem_ex23G_two_iff.mpr (Or.inr rfl))
  exact ⟨himg, hnot, hmem⟩

/-- Direct witness showing that the printed matrix of $H_{ij}$ in `\label{24.01.24-ex1}`
(`ISIT.tex:560-564`) has its off-diagonal entries transposed: the actual pair stabilizers above the
diagonal ($H_{01}, H_{02}, H_{12}$) are all $\{0\}$, whereas the printed entries lie in the
transposed subgroups $H_{10}, H_{20}, H_{21}$. -/
theorem erratum4_example25_printed_table_transposed :
    addPairStabilizer (ex23G 0) (ex23G 1) = ⊥ ∧
      α16⁻¹ ∈ addPairStabilizer (ex23G 1) (ex23G 0) ∧ α16⁻¹ ≠ 0 ∧
    addPairStabilizer (ex23G 0) (ex23G 2) = ⊥ ∧
      (1 : F16) ∈ addPairStabilizer (ex23G 2) (ex23G 0) ∧ (1 : F16) ≠ 0 ∧
    addPairStabilizer (ex23G 1) (ex23G 2) = ⊥ ∧
      α16 ∈ addPairStabilizer (ex23G 2) (ex23G 1) ∧ α16 ≠ 0 := by
  have hα_ne : α16 ≠ 0 := isPrimitiveRoot_α16.ne_zero (by decide)
  refine ⟨addPairStabilizer_ex23G_01, addPairStabilizer_ex23G_10_not_mul_closed.1,
    inv_ne_zero hα_ne, addPairStabilizer_ex23G_02, ?_, one_ne_zero,
    addPairStabilizer_ex23G_12, ?_, hα_ne⟩
  · rw [addPairStabilizer_ex23G_20]
    exact ex23G_two_lt_zero_and_stabilizer_lt_pair.1.le (mem_ex23G_two_iff.mpr (Or.inr rfl))
  · rw [addPairStabilizer_ex23G_21]
    exact mem_ex23G_one_iff.mpr (Or.inr (Or.inl rfl))

end ErratumFour

/-! ### 5. Characteristic-$2$ typo and nontrivial diagonal family in `ISIT.tex:569-577` -/

section ErratumFive

/-- Counterexample showing that for $a = 1, b = \alpha_{16}^{-1} \in H_{10}, c = 0$, the matrix
$A$ satisfies all standing conditions ($A_{ij} \in H_{ji}$, $T(\mathcal{A}) = \mathcal{A}$, and
$\det A$ a unit), yet $T(x_0^2)$ (and $T(x_0^3)$) differs from the printed formula of
`ISIT.tex:575` containing cross terms $a b x_0 x_1$. -/
theorem erratum5_example26_char2_formula_counterexample :
    let a : F16 := 1
    let b : F16 := α16⁻¹
    let c : F16 := 0
    let A : Matrix (Fin 3) (Fin 3) F16 := Matrix.of ![![a, b, c], ![0, 1, 0], ![0, 0, 1]]
    let printedRhs : MvPolynomial (Fin 3) F16 :=
      MvPolynomial.C (a ^ 2) * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.C (a * b) * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.C (a * c) * MvPolynomial.X 0 * MvPolynomial.X 2 +
        MvPolynomial.C (b * c) * MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.C (b ^ 2) * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C (c ^ 2) * MvPolynomial.X 2 ^ 2
    (∀ i j, A i j ∈ addPairStabilizer (ex23G j) (ex23G i)) ∧
      affineVec A 0 '' cartesianSet (fun i ↦ (ex23G i : Set F16)) =
        cartesianSet (fun i ↦ (ex23G i : Set F16)) ∧
      IsUnit A.det ∧
      affinePoly A 0 (MvPolynomial.X 0 ^ 2) ≠ printedRhs ∧
      affinePoly A 0 (MvPolynomial.X 0 ^ 3) ≠ printedRhs := by
  intro a b c A printedRhs
  have hA_stab : ∀ i j : Fin 3, A i j ∈ addPairStabilizer (ex23G j) (ex23G i) := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [A, a, b, c]
    · rw [addPairStabilizer_ex23G_00, Subfield.mem_toAddSubgroup]
      exact (⊥ : Subfield F16).one_mem
    · exact addPairStabilizer_ex23G_10_not_mul_closed.1
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.zero_mem _
    · rw [addPairStabilizer_ex23G_11, Subfield.mem_toAddSubgroup]
      exact example20SubfieldF4.one_mem
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.zero_mem _
    · rw [addPairStabilizer_ex23G_22, mem_ex23G_two_iff]
      exact Or.inr rfl
  have hdet_eq : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [A, a]
  have hA_det : IsUnit A.det := hdet_eq ▸ isUnit_one
  have hA_img : affineVec A 0 '' cartesianSet (fun i ↦ (ex23G i : Set F16)) =
      cartesianSet (fun i ↦ (ex23G i : Set F16)) := by
    let Gset : Fin 3 → Set F16 := fun i ↦ (ex23G i : Set F16)
    have hmaps : Set.MapsTo (affineVec A 0) (cartesianSet Gset) (cartesianSet Gset) := by
      intro P hP
      rw [mem_cartesianSet_iff] at hP ⊢
      intro i
      rw [affineVec_apply, Pi.zero_apply, add_zero]
      exact (ex23G i).sum_mem fun j _ ↦ mem_addPairStabilizer_iff.mp (hA_stab i j) (P j) (hP j)
    have hinj : Function.Injective (affineVec A 0) :=
      ((affineVec_bijective_iff A 0).mpr hA_det).1
    let φ : ↥(cartesianSet Gset) → ↥(cartesianSet Gset) :=
      fun P ↦ ⟨affineVec A 0 P.1, hmaps P.2⟩
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp fun P Q hPQ ↦
      Subtype.ext (hinj (congrArg Subtype.val hPQ))
    refine Set.Subset.antisymm (fun _ ⟨P, hP, hPQ⟩ ↦ hPQ ▸ hmaps hP) fun Q hQ ↦ ?_
    obtain ⟨P, hPQ⟩ := hφ_surj ⟨Q, hQ⟩
    exact ⟨P.1, P.2, congrArg Subtype.val hPQ⟩
  have hb_ne : b ≠ 0 := inv_ne_zero (isPrimitiveRoot_α16.ne_zero (by decide))
  have hb_ne' : α16⁻¹ ≠ 0 := hb_ne
  let μ₁₁ : Fin 3 → ℕ := ![1, 1, 0]
  have hcoeff_rhs : printedRhs.coeff (Finsupp.equivFunOnFinite.symm μ₁₁) = α16⁻¹ := by
    classical
    have hm : ∀ (p q r : ℕ) (x : F16),
        (MvPolynomial.C x * (MvPolynomial.X 0 : MvPolynomial (Fin 3) F16) ^ p *
          MvPolynomial.X 1 ^ q * MvPolynomial.X 2 ^ r) =
          MvPolynomial.C x * cartesianMonomial F16 ![p, q, r] := fun p q r x ↦ by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) F16) ^ e)
          (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp [mul_assoc]
    have h_eq : printedRhs =
        MvPolynomial.C (a ^ 2) * cartesianMonomial F16 ![2, 0, 0] +
          MvPolynomial.C (a * b) * cartesianMonomial F16 ![1, 1, 0] +
          MvPolynomial.C (b ^ 2) * cartesianMonomial F16 ![0, 2, 0] := by
      dsimp only [printedRhs, c]
      simp only [mul_zero, map_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero]
      rw [show MvPolynomial.C (a ^ 2) * MvPolynomial.X 0 ^ 2 =
          MvPolynomial.C (a ^ 2) * cartesianMonomial F16 ![2, 0, 0] by
        have := hm 2 0 0 (a ^ 2); simpa using this]
      rw [show MvPolynomial.C (a * b) * MvPolynomial.X 0 * MvPolynomial.X 1 =
          MvPolynomial.C (a * b) * cartesianMonomial F16 ![1, 1, 0] by
        have := hm 1 1 0 (a * b); simpa [mul_assoc] using this]
      rw [show MvPolynomial.C (b ^ 2) * MvPolynomial.X 1 ^ 2 =
          MvPolynomial.C (b ^ 2) * cartesianMonomial F16 ![0, 2, 0] by
        have := hm 0 2 0 (b ^ 2); simpa using this]
    rw [h_eq]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, cartesianMonomial_def,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have h20 : Finsupp.equivFunOnFinite.symm (![2, 0, 0] : Fin 3 → ℕ) ≠
        Finsupp.equivFunOnFinite.symm μ₁₁ := fun h ↦ by
      have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
    have h02 : Finsupp.equivFunOnFinite.symm (![0, 2, 0] : Fin 3 → ℕ) ≠
        Finsupp.equivFunOnFinite.symm μ₁₁ := fun h ↦ by
      have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
    simp [h20, h02, a, b, μ₁₁]
  have hcoeff_sq : (affinePoly A 0 (MvPolynomial.X 0 ^ 2)).coeff
      (Finsupp.equivFunOnFinite.symm μ₁₁) = 0 := by
    classical
    rw [ex24_affinePoly_X0_sq]
    have hm : ∀ (p q r : ℕ) (x : F16),
        (MvPolynomial.C x * (MvPolynomial.X 0 : MvPolynomial (Fin 3) F16) ^ p *
          MvPolynomial.X 1 ^ q * MvPolynomial.X 2 ^ r) =
          MvPolynomial.C x * cartesianMonomial F16 ![p, q, r] := fun p q r x ↦ by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) F16) ^ e)
          (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp [mul_assoc]
    have hA00 : A 0 0 = a := by simp [A]
    have hA01 : A 0 1 = b := by simp [A]
    have hA02 : A 0 2 = 0 := by simp [A, c]
    rw [hA00, hA01, hA02]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, map_zero, zero_mul,
      add_zero, Pi.zero_apply]
    rw [show MvPolynomial.C (a ^ 2) * MvPolynomial.X 0 ^ 2 =
        MvPolynomial.C (a ^ 2) * cartesianMonomial F16 ![2, 0, 0] by
      have := hm 2 0 0 (a ^ 2); simpa using this]
    rw [show MvPolynomial.C (b ^ 2) * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.C (b ^ 2) * cartesianMonomial F16 ![0, 2, 0] by
      have := hm 0 2 0 (b ^ 2); simpa using this]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, cartesianMonomial_def,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have h20 : Finsupp.equivFunOnFinite.symm (![2, 0, 0] : Fin 3 → ℕ) ≠
        Finsupp.equivFunOnFinite.symm μ₁₁ := fun h ↦ by
      have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
    have h02 : Finsupp.equivFunOnFinite.symm (![0, 2, 0] : Fin 3 → ℕ) ≠
        Finsupp.equivFunOnFinite.symm μ₁₁ := fun h ↦ by
      have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
    simp [h20, h02]
  have hcoeff_cube : (affinePoly A 0 (MvPolynomial.X 0 ^ 3)).coeff
      (Finsupp.equivFunOnFinite.symm ![3, 0, 0]) = 1 ∧
      printedRhs.coeff (Finsupp.equivFunOnFinite.symm ![3, 0, 0]) = 0 := by
    classical
    have hX03 : affinePoly A 0 ((MvPolynomial.X (0 : Fin 3)) ^ 3) =
        (MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1) ^ 3 := by
      rw [map_pow, affinePoly_X, Fin.sum_univ_three]
      simp [A, a, c]
    have hm : ∀ (p q r : ℕ) (x : F16),
        (MvPolynomial.C x * (MvPolynomial.X 0 : MvPolynomial (Fin 3) F16) ^ p *
          MvPolynomial.X 1 ^ q * MvPolynomial.X 2 ^ r) =
          MvPolynomial.C x * cartesianMonomial F16 ![p, q, r] := fun p q r x ↦ by
      rw [cartesianMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin 3) F16) ^ e)
          (fun _ ↦ pow_zero _), Fin.prod_univ_three]
      simp [mul_assoc]
    have hexp : (MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 :
          MvPolynomial (Fin 3) F16) ^ 3 =
        cartesianMonomial F16 ![3, 0, 0] +
          MvPolynomial.C (3 * b) * cartesianMonomial F16 ![2, 1, 0] +
          MvPolynomial.C (3 * b ^ 2) * cartesianMonomial F16 ![1, 2, 0] +
          MvPolynomial.C (b ^ 3) * cartesianMonomial F16 ![0, 3, 0] := by
      have h30 := hm 3 0 0 1
      have h21 := hm 2 1 0 (3 * b)
      have h12 := hm 1 2 0 (3 * b ^ 2)
      have h03 := hm 0 3 0 (b ^ 3)
      simp only [map_one, one_mul, pow_zero, mul_one, pow_one] at h30 h21 h12 h03
      rw [← h30, ← h21, ← h12, ← h03]
      simp only [map_mul, map_ofNat, map_pow]
      ring
    constructor
    · rw [hX03, hexp]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, cartesianMonomial_def,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have h21 : Finsupp.equivFunOnFinite.symm (![2, 1, 0] : Fin 3 → ℕ) ≠
          Finsupp.equivFunOnFinite.symm ![3, 0, 0] := fun h ↦ by
        have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
      have h12 : Finsupp.equivFunOnFinite.symm (![1, 2, 0] : Fin 3 → ℕ) ≠
          Finsupp.equivFunOnFinite.symm ![3, 0, 0] := fun h ↦ by
        have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
      have h03 : Finsupp.equivFunOnFinite.symm (![0, 3, 0] : Fin 3 → ℕ) ≠
          Finsupp.equivFunOnFinite.symm ![3, 0, 0] := fun h ↦ by
        have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
      simp [h21, h12, h03]
    · have h_eq : printedRhs =
          MvPolynomial.C (a ^ 2) * cartesianMonomial F16 ![2, 0, 0] +
            MvPolynomial.C (a * b) * cartesianMonomial F16 ![1, 1, 0] +
            MvPolynomial.C (b ^ 2) * cartesianMonomial F16 ![0, 2, 0] := by
        dsimp only [printedRhs, c]
        simp only [mul_zero, map_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        rw [show MvPolynomial.C (a ^ 2) * MvPolynomial.X 0 ^ 2 =
            MvPolynomial.C (a ^ 2) * cartesianMonomial F16 ![2, 0, 0] by
          have := hm 2 0 0 (a ^ 2); simpa using this]
        rw [show MvPolynomial.C (a * b) * MvPolynomial.X 0 * MvPolynomial.X 1 =
            MvPolynomial.C (a * b) * cartesianMonomial F16 ![1, 1, 0] by
          have := hm 1 1 0 (a * b); simpa [mul_assoc] using this]
        rw [show MvPolynomial.C (b ^ 2) * MvPolynomial.X 1 ^ 2 =
            MvPolynomial.C (b ^ 2) * cartesianMonomial F16 ![0, 2, 0] by
          have := hm 0 2 0 (b ^ 2); simpa using this]
      rw [h_eq]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, cartesianMonomial_def,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      have h20 : Finsupp.equivFunOnFinite.symm (![2, 0, 0] : Fin 3 → ℕ) ≠
          Finsupp.equivFunOnFinite.symm ![3, 0, 0] := fun h ↦ by
        have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
      have h11 : Finsupp.equivFunOnFinite.symm (![1, 1, 0] : Fin 3 → ℕ) ≠
          Finsupp.equivFunOnFinite.symm ![3, 0, 0] := fun h ↦ by
        have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
      have h02 : Finsupp.equivFunOnFinite.symm (![0, 2, 0] : Fin 3 → ℕ) ≠
          Finsupp.equivFunOnFinite.symm ![3, 0, 0] := fun h ↦ by
        have := Finsupp.equivFunOnFinite.symm.injective h; revert this; decide
      simp [h20, h11, h02]
  refine ⟨hA_stab, hA_img, hA_det, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcf := congrArg
        (fun p : MvPolynomial (Fin 3) F16 ↦ p.coeff (Finsupp.equivFunOnFinite.symm μ₁₁)) h
    rw [hcoeff_sq, hcoeff_rhs] at hcf
    exact hb_ne' hcf.symm
  · have hcf := congrArg (fun p : MvPolynomial (Fin 3) F16 ↦
        p.coeff (Finsupp.equivFunOnFinite.symm ![3, 0, 0])) h
    rw [hcoeff_cube.1, hcoeff_cube.2] at hcf
    exact one_ne_zero hcf

/-- Counterexample to the uniqueness claim $T(x) = x + b$ at the end of `ISIT.tex:576`: the
non-identity diagonal matrix $A = \mathrm{diag}(1, \alpha_{16}^5, 1) \ne I_3$ defines an affine
permutation of `ex24L(∏ ex23G_i)`. -/
theorem erratum5_example26_nontrivial_diag_affinePerm :
    let A : Matrix (Fin 3) (Fin 3) F16 := Matrix.diagonal ![1, α16 ^ 5, 1]
    A ≠ 1 ∧ IsAffinePermutation (fun i ↦ (ex23G i : Set F16)) ex24L A 0 := by
  intro A
  have h15 : (α16 ^ 5 : F16) ≠ 1 := by
    have hcard : Fintype.card example20SubfieldF4 = 4 := card_example20SubfieldF4
    intro h
    have hpow : α16 ^ 5 = 1 := h
    have heq : (α16 ^ 10 : F16) = 1 := by
      rw [show α16 ^ 10 = (α16 ^ 5) ^ 2 by ring, hpow, one_pow]
    have hsub : (example20SubfieldF4 : Set F16) ⊆ {0, 1} := by
      intro x hx
      rcases mem_example20SubfieldF4_iff.mp hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr hpow
      · exact Or.inr heq
    have hle : Fintype.card example20SubfieldF4 ≤ 2 := by
      classical
      have hsub_fin : Finset.univ.image (Subtype.val : example20SubfieldF4 → F16) ⊆ {0, 1} := by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        simpa [Finset.mem_insert, Finset.mem_singleton] using hsub y.2
      calc Fintype.card example20SubfieldF4
        _ = (Finset.univ.image (Subtype.val : example20SubfieldF4 → F16)).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
        _ ≤ ({0, 1} : Finset F16).card := Finset.card_le_card hsub_fin
        _ ≤ 2 := Finset.card_le_two
    omega
  have h0 : α16 ^ 5 ≠ 0 := fun h ↦ by
    have hp15 : (α16 ^ 15 : F16) = 0 := by rw [show α16 ^ 15 = (α16 ^ 5) ^ 3 by ring, h]; simp
    exact one_ne_zero (isPrimitiveRoot_α16.pow_eq_one.symm.trans hp15)
  constructor
  · intro hA
    have h11 : A 1 1 = 1 := by
      have := congrFun (congrFun hA 1) 1
      simpa using this
    have hA11 : A 1 1 = α16 ^ 5 := by simp [A]
    exact h15 (hA11.symm.trans h11)
  · exact (example24_repaired_isAffinePermutation_iff A 0).mpr
      ⟨fun i ↦ (ex23G i).zero_mem, α16 ^ 5,
        mem_example20SubfieldF4_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), h0, rfl⟩

end ErratumFive

end Papers.arxiv_2405_08112
