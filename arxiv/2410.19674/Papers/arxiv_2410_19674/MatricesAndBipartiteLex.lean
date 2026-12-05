module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Tarkeshwar
   Singh, "Some Results on Local Distance Antimagic Chromatic Number of Graphs",
   arXiv:2410.19674, https://arxiv.org/abs/2410.19674. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Interval.Set.Defs

import PaperLib.Combinatorics.BlockDesign.MagicRectangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Matrices A, B, C and Local Distance Antimagic Lexicographic Products of Bipartite Graphs

Formalizes the matrix constructions `matrixA`, `matrixB`, `matrixC` and the bipartite
lexicographic product results from Section 4 (`work1.tex` L222–394) of Almeida and Singh,
"Some Results on Local Distance Antimagic Chromatic Number of Graphs" (`arXiv:2410.19674`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Matrix constructions**: `matrixA`, `matrixB`, `matrixC`, together with `matrixA_bijOn`,
  `matrixA_sum_col`, `matrixBC_bijOn`, `matrixB_sum_col`, `matrixB_sum_col_add`,
  `matrixC_sum_col`, and `matrixB_sum_col_ne_matrixC_sum_col`.
- **General lexicographic-product upper bounds**: `lexProd_bot_le_of_eq_degree` and
  `lexProd_bot_le_of_isRegular`.
- **Regular bipartite graphs**: `bipartitelexi1`, `cycleemptycomposition1`, and
  `complete_bipartite_eq_lex`.
- **Semi-regular non-regular bipartite graphs**: `nonreglemma1`, `nonreglemma2`, and
  `nonregcomplete`.
- **Lower bound and tree characterization**: `nonregbipartite` and
  `tree_lex_bot_eq_two_iff_star`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_19674

open SimpleGraph

/-! ### 1. Generic Combinatorial Helpers -/

private lemma bijOn_Icc_of_injective {α : Type*} [Fintype α] {f : α → ℕ} {N : ℕ}
    (hcard : Fintype.card α = N) (hbnd : ∀ a, 1 ≤ f a ∧ f a ≤ N)
    (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 N) := by
  let im : Finset ℕ := Finset.univ.image f
  have hsub : im ⊆ Finset.Icc 1 N :=
    Finset.image_subset_iff.mpr fun a _ ↦ Finset.mem_Icc.mpr (hbnd a)
  have hle : (Finset.Icc 1 N).card ≤ im.card := by
    rw [Nat.card_Icc, Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
    omega
  have him : im = Finset.Icc 1 N := Finset.eq_of_subset_of_card_le hsub hle
  refine ⟨fun a _ ↦ hbnd a, hinj.injOn, fun y hy ↦ ?_⟩
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (him ▸ Finset.mem_Icc.mpr hy)
  exact ⟨a, Set.mem_univ a, ha⟩

private lemma sum_fin_two_step (f : ℕ → ℕ) (k : ℕ) :
    ∑ i : Fin (k + 2), f i.val = (∑ i : Fin k, f i.val) + (f k + f (k + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
  rfl

private lemma two_mul_sum_fin_succ (n : ℕ) :
    2 * ∑ i : Fin n, (i.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    ring

private lemma sum_fin_succ (n : ℕ) :
    ∑ i : Fin n, (i.val + 1) = n * (n + 1) / 2 := by
  have h := two_mul_sum_fin_succ n
  omega

private lemma degree_le_neighborSum_of_one_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} (h1 : ∀ v : V, 1 ≤ f v) (v : V) :
    G.degree v ≤ G.neighborSum f v := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborSum_def, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun u _ ↦ h1 u

private lemma sum_sub_one_eq {α : Type*} (s : Finset α) {f : α → ℕ}
    (h1 : ∀ a : α, 1 ≤ f a) :
    ∑ a ∈ s, (f a - 1) = (∑ a ∈ s, f a) - s.card := by
  have hadd : (∑ a ∈ s, (f a - 1)) + s.card = ∑ a ∈ s, f a := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have := h1 a
    omega
  omega

private lemma two_le_chi_ld_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hadj : (G.lexProd (⊥ : SimpleGraph (Fin n))).Adj (u, i₀) (v, i₀) :=
    lexProd_bot_adj.mpr huv
  exact (two_le_chromaticNumber_of_adj hadj).trans
    (chromaticNumber_le_localDistanceAntimagicChromaticNumber _)

private lemma lexProd_bot_le_two_of_bipartite_weights
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hbw : G.IsBipartiteWith (A : Set V) (B : Set V))
    {n : ℕ} [DecidableRel (G.lexProd (⊥ : SimpleGraph (Fin n))).Adj] {f : V × Fin n → ℕ}
    (hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (V × Fin n))))
    {wA wB : ℕ} (hw_ne : wA ≠ wB)
    (hw_val : ∀ p : V × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p =
        if p.1 ∈ A then wA else wB) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤ 2 := by
  classical
  have hf_proper : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f := by
    intro p q hpq
    rw [hw_val p, hw_val q]
    rcases hbw.mem_of_adj (lexProd_bot_adj.mp hpq) with ⟨hpA, hqB⟩ | ⟨hpB, hqA⟩
    · have hqn : q.1 ∉ A := fun ha ↦ Set.disjoint_left.mp hbw.disjoint ha hqB
      simp [Finset.mem_coe.mp hpA, hqn, hw_ne]
    · have hpn : p.1 ∉ A := fun ha ↦ Set.disjoint_left.mp hbw.disjoint ha hpB
      simp [hpn, Finset.mem_coe.mp hqA, hw_ne.symm]
  have hf_lda : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, hf_proper⟩
  have hw_sub :
      (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {wA, wB} := by
    rintro y hy
    obtain ⟨p, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    rw [hw_val p]
    split_ifs <;> simp
  have hnc : ((G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 2 :=
    (Set.ncard_le_ncard hw_sub (Set.toFinite _)).trans (Set.ncard_pair hw_ne).le
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf_lda).trans
    (Nat.cast_le.mpr hnc)

/-! ### 2. Matrices A, B, and C (`work1.tex:240-273`) -/

/-- Even-row-count `n × m` snake matrix `A` (`work1.tex` Eq. `(matrixA)`). -/
def matrixA (n m : ℕ) : Matrix (Fin n) (Fin m) ℕ :=
  Matrix.of fun i j ↦
    if i.val % 2 = 0 then i.val * m + j.val + 1 else (i.val + 1) * m - j.val

/-- Definitional expansion of `matrixA`. -/
lemma matrixA_def (n m : ℕ) :
    matrixA n m = Matrix.of fun (i : Fin n) (j : Fin m) ↦
      if i.val % 2 = 0 then i.val * m + j.val + 1 else (i.val + 1) * m - j.val := by rfl

/-- Entry evaluation of `matrixA`. -/
@[simp]
lemma matrixA_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    matrixA n m i j =
      if i.val % 2 = 0 then i.val * m + j.val + 1 else (i.val + 1) * m - j.val := by rfl

private lemma matrixA_row_bounds {n m : ℕ} (i : Fin n) (j : Fin m) :
    i.val * m < matrixA n m i j ∧ matrixA n m i j ≤ (i.val + 1) * m := by
  have hj : j.val < m := j.isLt
  have hmul : (i.val + 1) * m = i.val * m + m := by ring
  rw [matrixA_apply]
  split_ifs <;> omega

/-- Every entry of `matrixA n m` is at least `1`. -/
lemma matrixA_one_le {n m : ℕ} (i : Fin n) (j : Fin m) : 1 ≤ matrixA n m i j := by
  have h := (matrixA_row_bounds i j).1
  omega

/-- Every entry of `matrixA n m` is at most `n * m`. -/
lemma matrixA_le {n m : ℕ} (i : Fin n) (j : Fin m) : matrixA n m i j ≤ n * m := by
  have h1 := (matrixA_row_bounds i j).2
  have h2 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.isLt
  omega

private lemma matrixA_injective (n m : ℕ) :
    Function.Injective fun p : Fin n × Fin m ↦ matrixA n m p.1 p.2 := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  change matrixA n m i₁ j₁ = matrixA n m i₂ j₂ at heq
  have hi : i₁ = i₂ := by
    apply Fin.ext
    rcases lt_trichotomy i₁.val i₂.val with hlt | hveq | hgt
    · have h1 := (matrixA_row_bounds i₁ j₁).2
      have h2 := (matrixA_row_bounds i₂ j₂).1
      have h3 : (i₁.val + 1) * m ≤ i₂.val * m := Nat.mul_le_mul_right m hlt
      omega
    · exact hveq
    · have h1 := (matrixA_row_bounds i₂ j₂).2
      have h2 := (matrixA_row_bounds i₁ j₁).1
      have h3 : (i₂.val + 1) * m ≤ i₁.val * m := Nat.mul_le_mul_right m hgt
      omega
  subst hi
  have hj₁ : j₁.val < m := j₁.isLt
  have hj₂ : j₂.val < m := j₂.isLt
  have hmul : m ≤ (i₁.val + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos i₁.val)
  simp only [matrixA_apply] at heq
  split_ifs at heq <;> exact congrArg (Prod.mk i₁) (Fin.ext (by omega))

/-- `matrixA n m` bijects `Fin n × Fin m` onto `Set.Icc 1 (n * m)`. -/
theorem matrixA_bijOn (n m : ℕ) :
    Set.BijOn (fun p : Fin n × Fin m ↦ matrixA n m p.1 p.2)
      Set.univ (Set.Icc 1 (n * m)) :=
  bijOn_Icc_of_injective (by simp [Fintype.card_prod])
    (fun p ↦ ⟨matrixA_one_le p.1 p.2, matrixA_le p.1 p.2⟩) (matrixA_injective n m)

private def entryA (m i j : ℕ) : ℕ :=
  if i % 2 = 0 then i * m + j + 1 else (i + 1) * m - j

private lemma two_mul_sum_entryA (k m j : ℕ) (hj : j < m) :
    2 * ∑ i : Fin (2 * k), entryA m i.val j = 2 * k * (2 * k * m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have heq : ∑ i : Fin (2 * (k + 1)), entryA m i.val j =
        ∑ i : Fin (2 * k + 2), entryA m i.val j :=
      Fintype.sum_equiv (finCongr h2) _ _ fun _ ↦ rfl
    have hpair : entryA m (2 * k) j + entryA m (2 * k + 1) j = (4 * k + 2) * m + 1 := by
      have h0 : (2 * k) % 2 = 0 := by omega
      have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
      simp only [entryA, h0, ↓reduceIte, h1]
      have hm_le : j ≤ (2 * k + 1 + 1) * m := by
        have : m ≤ (2 * k + 1 + 1) * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      zify [hm_le]
      ring
    rw [heq, sum_fin_two_step (entryA m · j) (2 * k), hpair, mul_add, ih]
    ring

/-- Twice the column sum of `matrixA n m` equals `n * (n * m + 1)` whenever `n` is even. -/
theorem matrixA_two_mul_sum_col {n m : ℕ} (hn : Even n) (j : Fin m) :
    2 * ∑ i : Fin n, matrixA n m i j = n * (n * m + 1) := by
  obtain ⟨k, rfl⟩ := hn
  have h2 : k + k = 2 * k := by omega
  have heq : ∑ i : Fin (k + k), matrixA (k + k) m i j =
      ∑ i : Fin (2 * k), entryA m i.val j.val :=
    Fintype.sum_equiv (finCongr h2) _ _ fun _ ↦ rfl
  rw [heq, two_mul_sum_entryA k m j.val j.isLt, h2]

/-- Every column sum of `matrixA n m` equals `n * (n * m + 1) / 2` whenever `n` is even. -/
theorem matrixA_sum_col {n m : ℕ} (hn : Even n) (j : Fin m) :
    ∑ i : Fin n, matrixA n m i j = n * (n * m + 1) / 2 := by
  have h := matrixA_two_mul_sum_col hn j
  omega

/-- First odd-row-count `n × m` matrix `B` (`work1.tex` Eq. `(matrixB)`). -/
def matrixB (n m : ℕ) : Matrix (Fin n) (Fin m) ℕ :=
  Matrix.of fun i j ↦
    if i.val = 0 then j.val + 1
    else if i.val = 1 then j.val + 1 + m
    else if i.val = 2 then 4 * m - 2 * j.val
    else if i.val % 2 = 1 then 6 * m + 2 * j.val + 1 + 2 * m * (i.val - 3)
    else 2 * (i.val + 1) * m - (2 * j.val + 1)

/-- Definitional expansion of `matrixB`. -/
lemma matrixB_def (n m : ℕ) :
    matrixB n m = Matrix.of fun (i : Fin n) (j : Fin m) ↦
      if i.val = 0 then j.val + 1
      else if i.val = 1 then j.val + 1 + m
      else if i.val = 2 then 4 * m - 2 * j.val
      else if i.val % 2 = 1 then 6 * m + 2 * j.val + 1 + 2 * m * (i.val - 3)
      else 2 * (i.val + 1) * m - (2 * j.val + 1) := by rfl

/-- Entry evaluation of `matrixB`. -/
@[simp]
lemma matrixB_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    matrixB n m i j =
      if i.val = 0 then j.val + 1
      else if i.val = 1 then j.val + 1 + m
      else if i.val = 2 then 4 * m - 2 * j.val
      else if i.val % 2 = 1 then 6 * m + 2 * j.val + 1 + 2 * m * (i.val - 3)
      else 2 * (i.val + 1) * m - (2 * j.val + 1) := by rfl

/-- Second odd-row-count `n × m` matrix `C` (`work1.tex` Eq. `(matrixC)`). -/
def matrixC (n m : ℕ) : Matrix (Fin n) (Fin m) ℕ :=
  Matrix.of fun i j ↦
    if i.val = 0 then 4 * m - 1 - 2 * j.val
    else if i.val = 1 then 4 * m + j.val + 1
    else if i.val = 2 then 5 * m + j.val + 1
    else if i.val % 2 = 1 then 6 * m + 2 * j.val + 2 + 2 * m * (i.val - 3)
    else 2 * (i.val + 1) * m - 2 * j.val

/-- Definitional expansion of `matrixC`. -/
lemma matrixC_def (n m : ℕ) :
    matrixC n m = Matrix.of fun (i : Fin n) (j : Fin m) ↦
      if i.val = 0 then 4 * m - 1 - 2 * j.val
      else if i.val = 1 then 4 * m + j.val + 1
      else if i.val = 2 then 5 * m + j.val + 1
      else if i.val % 2 = 1 then 6 * m + 2 * j.val + 2 + 2 * m * (i.val - 3)
      else 2 * (i.val + 1) * m - 2 * j.val := by rfl

/-- Entry evaluation of `matrixC`. -/
@[simp]
lemma matrixC_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    matrixC n m i j =
      if i.val = 0 then 4 * m - 1 - 2 * j.val
      else if i.val = 1 then 4 * m + j.val + 1
      else if i.val = 2 then 5 * m + j.val + 1
      else if i.val % 2 = 1 then 6 * m + 2 * j.val + 2 + 2 * m * (i.val - 3)
      else 2 * (i.val + 1) * m - 2 * j.val := by rfl

private lemma row_ge3_mul_aux {m i : ℕ} (hi : 3 ≤ i) :
    2 * m * (i - 3) = 2 * (m * (i - 3)) ∧
      2 * m * (i - 2) = 2 * (m * (i - 3)) + 2 * m ∧
      2 * (i + 1) * m = 6 * m + 2 * (m * (i - 3)) + 2 * m := by
  obtain ⟨t, rfl⟩ : ∃ t, i = t + 3 := ⟨i - 3, by omega⟩
  have h1 : t + 3 - 3 = t := by omega
  have h2 : t + 3 - 2 = t + 1 := by omega
  refine ⟨?_, ?_, ?_⟩ <;> [rw [h1]; rw [h1, h2]; rw [h1]] <;> ring

private lemma matrixB_row_spec {n m : ℕ} (i : Fin n) (j : Fin m) :
    if i.val = 0 then 1 ≤ matrixB n m i j ∧ matrixB n m i j ≤ m
    else if i.val = 1 then m < matrixB n m i j ∧ matrixB n m i j ≤ 2 * m
    else if i.val = 2 then 2 * m < matrixB n m i j ∧ matrixB n m i j ≤ 4 * m ∧
      matrixB n m i j % 2 = 0
    else 6 * m + 2 * m * (i.val - 3) < matrixB n m i j ∧
      matrixB n m i j ≤ 6 * m + 2 * m * (i.val - 2) ∧ matrixB n m i j % 2 = 1 := by
  have hj : j.val < m := j.isLt
  simp only [matrixB_apply]
  split_ifs with h0 h1 h2 hodd
  · omega
  · omega
  · omega
  · obtain ⟨ha, hb, _⟩ := row_ge3_mul_aux (show 3 ≤ i.val by omega)
    rw [ha, hb]; omega
  · obtain ⟨ha, hb, hc⟩ := row_ge3_mul_aux (show 3 ≤ i.val by omega)
    rw [ha, hb, hc]; omega

private lemma matrixC_row_spec {n m : ℕ} (i : Fin n) (j : Fin m) :
    if i.val = 0 then 2 * m < matrixC n m i j ∧ matrixC n m i j ≤ 4 * m ∧
      matrixC n m i j % 2 = 1
    else if i.val = 1 then 4 * m < matrixC n m i j ∧ matrixC n m i j ≤ 5 * m
    else if i.val = 2 then 5 * m < matrixC n m i j ∧ matrixC n m i j ≤ 6 * m
    else 6 * m + 2 * m * (i.val - 3) < matrixC n m i j ∧
      matrixC n m i j ≤ 6 * m + 2 * m * (i.val - 2) ∧ matrixC n m i j % 2 = 0 := by
  have hj : j.val < m := j.isLt
  simp only [matrixC_apply]
  split_ifs with h0 h1 h2 hodd
  · omega
  · omega
  · omega
  · obtain ⟨ha, hb, _⟩ := row_ge3_mul_aux (show 3 ≤ i.val by omega)
    rw [ha, hb]; omega
  · obtain ⟨ha, hb, hc⟩ := row_ge3_mul_aux (show 3 ≤ i.val by omega)
    rw [ha, hb, hc]; omega

/-- Every entry of `matrixB n m` is at least `1`. -/
lemma matrixB_one_le {n m : ℕ} (i : Fin n) (j : Fin m) : 1 ≤ matrixB n m i j := by
  have h := matrixB_row_spec i j
  split_ifs at h <;> omega

/-- Every entry of `matrixB n m` is at most `2 * m * n` when `3 ≤ n`. -/
lemma matrixB_le {n m : ℕ} (hn3 : 3 ≤ n) (i : Fin n) (j : Fin m) :
    matrixB n m i j ≤ 2 * m * n := by
  have h := matrixB_row_spec i j
  have h6 : 6 * m ≤ 2 * m * n := by nlinarith
  split_ifs at h <;> try omega
  have hmul : 2 * m * (i.val - 2) ≤ 2 * m * (n - 3) := Nat.mul_le_mul_left _ (by omega)
  have htot : 6 * m + 2 * m * (n - 3) = 2 * m * n := by zify [hn3]; ring
  omega

/-- Every entry of `matrixC n m` is at least `1`. -/
lemma matrixC_one_le {n m : ℕ} (i : Fin n) (j : Fin m) : 1 ≤ matrixC n m i j := by
  have h := matrixC_row_spec i j
  split_ifs at h <;> omega

/-- Every entry of `matrixC n m` is at most `2 * m * n` when `3 ≤ n`. -/
lemma matrixC_le {n m : ℕ} (hn3 : 3 ≤ n) (i : Fin n) (j : Fin m) :
    matrixC n m i j ≤ 2 * m * n := by
  have h := matrixC_row_spec i j
  have h6 : 6 * m ≤ 2 * m * n := by nlinarith
  split_ifs at h <;> try omega
  have hmul : 2 * m * (i.val - 2) ≤ 2 * m * (n - 3) := Nat.mul_le_mul_left _ (by omega)
  have htot : 6 * m + 2 * m * (n - 3) = 2 * m * n := by zify [hn3]; ring
  omega

private lemma matrixB_ne_matrixC (n m : ℕ) (i₁ i₂ : Fin n) (j₁ j₂ : Fin m) :
    matrixB n m i₁ j₁ ≠ matrixC n m i₂ j₂ := by
  have hB := matrixB_row_spec i₁ j₁
  have hC := matrixC_row_spec i₂ j₂
  split_ifs at hB <;> split_ifs at hC <;> omega

private lemma matrixB_injective (n m : ℕ) :
    Function.Injective fun p : Fin n × Fin m ↦ matrixB n m p.1 p.2 := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  change matrixB n m i₁ j₁ = matrixB n m i₂ j₂ at heq
  have hm1 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hi : i₁ = i₂ := by
    apply Fin.ext
    have h1 := matrixB_row_spec i₁ j₁
    have h2 := matrixB_row_spec i₂ j₂
    have h6a : 6 * m ≤ 6 * m + 2 * m * (i₁.val - 3) := Nat.le_add_right _ _
    have h6b : 6 * m ≤ 6 * m + 2 * m * (i₂.val - 3) := Nat.le_add_right _ _
    split_ifs at h1 with a0 a1 a2 <;> split_ifs at h2 with b0 b1 b2 <;> try omega
    rcases lt_trichotomy i₁.val i₂.val with hlt | hveq | hgt
    · have := Nat.mul_le_mul_left (2 * m) (show i₁.val - 2 ≤ i₂.val - 3 by omega); omega
    · exact hveq
    · have := Nat.mul_le_mul_left (2 * m) (show i₂.val - 2 ≤ i₁.val - 3 by omega); omega
  subst hi
  have hj₁ : j₁.val < m := j₁.isLt; have hj₂ : j₂.val < m := j₂.isLt
  have hmul : 2 * m ≤ 2 * (i₁.val + 1) * m := Nat.mul_le_mul_right m (by omega)
  simp only [matrixB_apply] at heq
  split_ifs at heq <;> exact congrArg (Prod.mk i₁) (Fin.ext (by omega))

private lemma matrixC_injective (n m : ℕ) :
    Function.Injective fun p : Fin n × Fin m ↦ matrixC n m p.1 p.2 := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  change matrixC n m i₁ j₁ = matrixC n m i₂ j₂ at heq
  have hm1 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hi : i₁ = i₂ := by
    apply Fin.ext
    have h1 := matrixC_row_spec i₁ j₁
    have h2 := matrixC_row_spec i₂ j₂
    have h6a : 6 * m ≤ 6 * m + 2 * m * (i₁.val - 3) := Nat.le_add_right _ _
    have h6b : 6 * m ≤ 6 * m + 2 * m * (i₂.val - 3) := Nat.le_add_right _ _
    split_ifs at h1 with a0 a1 a2 <;> split_ifs at h2 with b0 b1 b2 <;> try omega
    rcases lt_trichotomy i₁.val i₂.val with hlt | hveq | hgt
    · have := Nat.mul_le_mul_left (2 * m) (show i₁.val - 2 ≤ i₂.val - 3 by omega); omega
    · exact hveq
    · have := Nat.mul_le_mul_left (2 * m) (show i₂.val - 2 ≤ i₁.val - 3 by omega); omega
  subst hi
  have hj₁ : j₁.val < m := j₁.isLt; have hj₂ : j₂.val < m := j₂.isLt
  have hmul : 2 * m ≤ 2 * (i₁.val + 1) * m := Nat.mul_le_mul_right m (by omega)
  simp only [matrixC_apply] at heq
  split_ifs at heq <;> exact congrArg (Prod.mk i₁) (Fin.ext (by omega))

/-- `matrixB n m` and `matrixC n m` jointly biject `(Fin n × Fin m) ⊕ (Fin n × Fin m)` onto
`Set.Icc 1 (2 * m * n)` for all `n ≥ 3` and `m : ℕ` (GENERALIZES: drops `Odd n` and `1 ≤ m`). -/
theorem matrixBC_bijOn {n m : ℕ} (hn3 : 3 ≤ n) :
    Set.BijOn
      (Sum.elim (fun p : Fin n × Fin m ↦ matrixB n m p.1 p.2)
        (fun p : Fin n × Fin m ↦ matrixC n m p.1 p.2))
      Set.univ (Set.Icc 1 (2 * m * n)) := by
  refine bijOn_Icc_of_injective ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  · rintro (⟨i, j⟩ | ⟨i, j⟩)
    · exact ⟨matrixB_one_le i j, matrixB_le hn3 i j⟩
    · exact ⟨matrixC_one_le i j, matrixC_le hn3 i j⟩
  · rintro (p | p) (q | q) heq
    · exact congrArg Sum.inl (matrixB_injective n m heq)
    · exact absurd heq (matrixB_ne_matrixC n m p.1 q.1 p.2 q.2)
    · exact absurd heq.symm (matrixB_ne_matrixC n m q.1 p.1 q.2 p.2)
    · exact congrArg Sum.inr (matrixC_injective n m heq)

private def entryB (m i j : ℕ) : ℕ :=
  if i = 0 then j + 1
  else if i = 1 then j + 1 + m
  else if i = 2 then 4 * m - 2 * j
  else if i % 2 = 1 then 6 * m + 2 * j + 1 + 2 * m * (i - 3)
  else 2 * (i + 1) * m - (2 * j + 1)

private def entryC (m i j : ℕ) : ℕ :=
  if i = 0 then 4 * m - 1 - 2 * j
  else if i = 1 then 4 * m + j + 1
  else if i = 2 then 5 * m + j + 1
  else if i % 2 = 1 then 6 * m + 2 * j + 2 + 2 * m * (i - 3)
  else 2 * (i + 1) * m - 2 * j

private lemma sum_entryB_aux (k m j : ℕ) (hj : j < m) :
    (∑ i : Fin (2 * k + 3), entryB m i.val j) + 4 * m = m * (2 * k + 3) ^ 2 + 2 := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_three]
    simp [entryB]; omega
  | succ k ih =>
    have hstep : ∑ i : Fin (2 * (k + 1) + 3), entryB m i.val j =
        ∑ i : Fin ((2 * k + 3) + 2), entryB m i.val j := rfl
    have hpair : entryB m (2 * k + 3) j + entryB m (2 * k + 4) j = (8 * k + 16) * m := by
      rcases (by omega : 2 * k + 3 ≠ 0 ∧ 2 * k + 3 ≠ 1 ∧ 2 * k + 3 ≠ 2 ∧
        (2 * k + 3) % 2 = 1 ∧ 2 * k + 3 - 3 = 2 * k) with ⟨ha0, ha1, ha2, hap, hasub⟩
      rcases (by omega : 2 * k + 4 ≠ 0 ∧ 2 * k + 4 ≠ 1 ∧ 2 * k + 4 ≠ 2 ∧
        (2 * k + 4) % 2 ≠ 1) with ⟨hb0, hb1, hb2, hbp⟩
      simp only [entryB, ha0, ha1, ha2, hap, hasub, hb0, hb1, hb2, hbp, ↓reduceIte]
      have hm_le : 2 * j + 1 ≤ 2 * (2 * k + 4 + 1) * m := by nlinarith
      zify [hm_le]; ring
    rw [hstep, sum_fin_two_step (entryB m · j) (2 * k + 3), hpair, add_right_comm, ih]; ring

/-- Shifted column-sum identity for `matrixB n m` (subtraction-free). -/
theorem matrixB_sum_col_add {n m : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) (j : Fin m) :
    (∑ i : Fin n, matrixB n m i j) + 4 * m = m * n ^ 2 + 2 := by
  obtain ⟨r, rfl⟩ := hn
  have hnk : 2 * r + 1 = 2 * (r - 1) + 3 := by omega
  have heq : ∑ i : Fin (2 * r + 1), matrixB (2 * r + 1) m i j =
      ∑ i : Fin (2 * (r - 1) + 3), entryB m i.val j.val :=
    Fintype.sum_equiv (finCongr hnk) _ _ fun _ ↦ rfl
  rw [heq, hnk]
  exact sum_entryB_aux (r - 1) m j.val j.isLt

/-- Every column sum of `matrixB n m` equals `m * n ^ 2 - 4 * m + 2`. -/
theorem matrixB_sum_col {n m : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) (hm : 1 ≤ m) (j : Fin m) :
    ∑ i : Fin n, matrixB n m i j = m * n ^ 2 - 4 * m + 2 := by
  have h := matrixB_sum_col_add hn3 hn j
  have h4 : 4 * m ≤ m * n ^ 2 := by
    have hn2 : 9 ≤ n ^ 2 := by nlinarith
    nlinarith
  omega

private lemma sum_entryC_aux (k m j : ℕ) (hm : 1 ≤ m) (hj : j < m) :
    ∑ i : Fin (2 * k + 3), entryC m i.val j = m * (2 * k + 3) ^ 2 + 4 * m + (2 * k + 1) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_three]
    simp [entryC]; omega
  | succ k ih =>
    have hstep : ∑ i : Fin (2 * (k + 1) + 3), entryC m i.val j =
        ∑ i : Fin ((2 * k + 3) + 2), entryC m i.val j := rfl
    have hpair : entryC m (2 * k + 3) j + entryC m (2 * k + 4) j = (8 * k + 16) * m + 2 := by
      rcases (by omega : 2 * k + 3 ≠ 0 ∧ 2 * k + 3 ≠ 1 ∧ 2 * k + 3 ≠ 2 ∧
        (2 * k + 3) % 2 = 1 ∧ 2 * k + 3 - 3 = 2 * k) with ⟨ha0, ha1, ha2, hap, hasub⟩
      rcases (by omega : 2 * k + 4 ≠ 0 ∧ 2 * k + 4 ≠ 1 ∧ 2 * k + 4 ≠ 2 ∧
        (2 * k + 4) % 2 ≠ 1) with ⟨hb0, hb1, hb2, hbp⟩
      simp only [entryC, ha0, ha1, ha2, hap, hasub, hb0, hb1, hb2, hbp, ↓reduceIte]
      have hm_le : 2 * j ≤ 2 * (2 * k + 4 + 1) * m := by nlinarith
      zify [hm_le]; ring
    rw [hstep, sum_fin_two_step (entryC m · j) (2 * k + 3), hpair, ih]; ring

/-- Every column sum of `matrixC n m` equals `m * n ^ 2 + 4 * m + n - 2`. -/
theorem matrixC_sum_col {n m : ℕ} (hn3 : 3 ≤ n) (hn : Odd n) (hm : 1 ≤ m) (j : Fin m) :
    ∑ i : Fin n, matrixC n m i j = m * n ^ 2 + 4 * m + n - 2 := by
  obtain ⟨r, rfl⟩ := hn
  have hnk : 2 * r + 1 = 2 * (r - 1) + 3 := by omega
  have heq : ∑ i : Fin (2 * r + 1), matrixC (2 * r + 1) m i j =
      ∑ i : Fin (2 * (r - 1) + 3), entryC m i.val j.val :=
    Fintype.sum_equiv (finCongr hnk) _ _ fun _ ↦ rfl
  rw [heq, hnk, sum_entryC_aux (r - 1) m j.val hm j.isLt]
  omega

/-- The column sums of `matrixB` and `matrixC` are always distinct for odd `n` and `m ≥ 1`. -/
theorem matrixB_sum_col_ne_matrixC_sum_col {n m : ℕ} (hn : Odd n) (hm : 1 ≤ m) :
    m * n ^ 2 - 4 * m + 2 ≠ m * n ^ 2 + 4 * m + n - 2 := by
  obtain ⟨r, rfl⟩ := hn
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [mul_zero, zero_add, one_pow, mul_one]
    have hsub : m - 4 * m = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  · have h4 : 4 * m ≤ m * (2 * r + 1) ^ 2 := by
      have hn2 : 9 ≤ (2 * r + 1) ^ 2 := by nlinarith
      nlinarith
    omega

/-! ### 3. General Lexicographic-Product Upper Bounds (`work1.tex:222-238`) -/

/-- Repaired upper bound on `χ_{ld}(G[K_n^c])` (`work1.tex:222-238`; GENERALIZES: `work1.tex`
states `n > 1`, whereas this holds for all `n : ℕ`): if an `n`-fold blowup labeling built from a
local distance antimagic labeling `f` of `G` sends vertices of equal weight to equal degrees and
separates adjacent vertices, then `χ_{ld}(G[K_n^c])` is at most the number of distinct weights of
`f`. -/
theorem lexProd_bot_le_of_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {n : ℕ}
    (hf : G.IsLocalDistanceAntimagicLabeling f)
    (hdeg : ∀ u v : V, G.neighborSum f u = G.neighborSum f v → G.degree u = G.degree v)
    (hadj : ∀ u v : V, G.Adj u v →
      n * (n + 1) / 2 * G.degree v + (G.neighborSum f v - G.degree v) * n ^ 2 ≠
        n * (n + 1) / 2 * G.degree u + (G.neighborSum f u - G.degree u) * n ^ 2) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      ((G.localDistanceWeightSet f).ncard : ℕ∞) := by
  classical
  let g : V × Fin n → ℕ := fun p ↦ p.2.val + 1 + (f p.1 - 1) * n
  have hg_bij : Set.BijOn g Set.univ (Set.Icc 1 (Fintype.card (V × Fin n))) := by
    refine bijOn_Icc_of_injective rfl ?_ ?_
    · intro ⟨u, i⟩
      have hu1 : 1 ≤ f u := hf.one_le u
      have hu2 : f u ≤ Fintype.card V := hf.le_card u
      have hi : i.val < n := i.isLt
      have hcard : Fintype.card (V × Fin n) = Fintype.card V * n := by simp
      rw [hcard]
      have hmul : (f u - 1) * n + n ≤ Fintype.card V * n := by
        have : (f u - 1) + 1 ≤ Fintype.card V := by omega
        nlinarith
      refine ⟨by dsimp [g]; omega, by dsimp [g]; omega⟩
    · rintro ⟨u₁, i₁⟩ ⟨u₂, i₂⟩ heq
      have heq' : i₁.val + 1 + (f u₁ - 1) * n = i₂.val + 1 + (f u₂ - 1) * n := heq
      have hi₁ : i₁.val < n := i₁.isLt
      have hi₂ : i₂.val < n := i₂.isLt
      have hu₁ : 1 ≤ f u₁ := hf.one_le u₁
      have hu₂ : 1 ≤ f u₂ := hf.one_le u₂
      have hf_eq : f u₁ = f u₂ := by
        rcases lt_trichotomy (f u₁) (f u₂) with hlt | hveq | hgt
        · have hmul : ((f u₁ - 1) + 1) * n ≤ (f u₂ - 1) * n := Nat.mul_le_mul_right n (by omega)
          nlinarith
        · exact hveq
        · have hmul : ((f u₂ - 1) + 1) * n ≤ (f u₁ - 1) * n := Nat.mul_le_mul_right n (by omega)
          nlinarith
      have hu_eq : u₁ = u₂ := hf.injective hf_eq
      subst hu_eq
      exact congrArg (Prod.mk u₁) (Fin.ext (by omega))
  let W : V → ℕ := fun u ↦
    n * (n + 1) / 2 * G.degree u + (G.neighborSum f u - G.degree u) * n ^ 2
  have hg_weight : ∀ p : V × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum g p = W p.1 := fun p ↦ by
    rw [neighborSum_lexProd_bot]
    have hfib : ∀ u : V, ∑ i : Fin n, g (u, i) = n * (n + 1) / 2 + (f u - 1) * n ^ 2 :=
      fun u ↦ by
        simp only [g]
        rw [Finset.sum_add_distrib, sum_fin_succ, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        ring
    simp_rw [hfib]
    rw [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul,
      ← Finset.sum_mul, sum_sub_one_eq _ hf.one_le, G.card_neighborFinset_eq_degree,
      ← G.neighborSum_def]
    dsimp [W]
    rw [mul_comm (G.degree p.1)]
  have hg_proper : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum g := by
    intro p q hpq
    rw [hg_weight p, hg_weight q]
    exact (hadj p.1 q.1 (lexProd_bot_adj.mp hpq)).symm
  have hg_lda : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling g :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hg_bij, hg_proper⟩
  let φ : ℕ → ℕ := fun c ↦
    if hc : c ∈ G.localDistanceWeightSet f then
      let u := (mem_localDistanceWeightSet_iff.mp hc).choose
      n * (n + 1) / 2 * G.degree u + (c - G.degree u) * n ^ 2
    else 0
  have hw_sub : (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet g ⊆
      φ '' G.localDistanceWeightSet f := by
    rintro c hc
    obtain ⟨p, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
    have hmem : G.neighborSum f p.1 ∈ G.localDistanceWeightSet f :=
      mem_localDistanceWeightSet_iff.mpr ⟨p.1, rfl⟩
    refine ⟨G.neighborSum f p.1, hmem, ?_⟩
    have hu : G.neighborSum f (mem_localDistanceWeightSet_iff.mp hmem).choose =
        G.neighborSum f p.1 := (mem_localDistanceWeightSet_iff.mp hmem).choose_spec
    have hdu : G.degree (mem_localDistanceWeightSet_iff.mp hmem).choose = G.degree p.1 :=
      hdeg _ p.1 hu
    simp only [φ, hmem, ↓reduceDIte, hdu]
    exact (hg_weight p).symm
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]
    exact Set.finite_range _
  have hnc : ((G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet g).ncard ≤
      (G.localDistanceWeightSet f).ncard :=
    (Set.ncard_le_ncard hw_sub (hfin.image φ)).trans (Set.ncard_image_le hfin)
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hg_lda).trans
    (Nat.cast_le.mpr hnc)

/-- Regular-graph corollary (`work1.tex:222-238`): for any `r`-regular graph `G` and `n ≥ 2`,
`χ_{ld}(G[K_n^c]) ≤ χ_{ld}(G)`. -/
theorem lexProd_bot_le_of_isRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r n : ℕ} (hn : 2 ≤ n) (hreg : G.IsRegularOfDegree r) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      G.localDistanceAntimagicChromaticNumber := by
  by_cases hlda : G.IsLocalDistanceAntimagic
  · obtain ⟨f, hf, hcard⟩ := hlda.exists_labeling_ncard_eq
    rw [← hcard]
    refine lexProd_bot_le_of_eq_degree hf (fun u v _ ↦ by
      rw [hreg.degree_eq u, hreg.degree_eq v]) (fun u v huv heq ↦ ?_)
    rw [hreg.degree_eq u, hreg.degree_eq v] at heq
    have hadd : (G.neighborSum f v - r) * n ^ 2 = (G.neighborSum f u - r) * n ^ 2 :=
      Nat.add_left_cancel heq
    have hsub : G.neighborSum f v - r = G.neighborSum f u - r :=
      Nat.mul_right_cancel (by positivity) hadd
    have hru : r ≤ G.neighborSum f u :=
      hreg.degree_eq u ▸ degree_le_neighborSum_of_one_le hf.one_le u
    have hrv : r ≤ G.neighborSum f v :=
      hreg.degree_eq v ▸ degree_le_neighborSum_of_one_le hf.one_le v
    exact hf.neighborSum_ne huv (by omega)
  · rw [(localDistanceAntimagicChromaticNumber_eq_top_iff G).mpr hlda]
    exact le_top

/-! ### 4. Regular Bipartite Graphs (`work1.tex:275-323`) -/

/-- Exact value `χ_{ld}(G[K_n^c]) = 2` for every nonempty `r`-regular bipartite graph `G`
with `r ≥ 1` and `n ≥ 2` (`work1.tex`). -/
theorem bipartitelexi1 {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r n : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r)
    (hreg : G.IsRegularOfDegree r) (hcol : G.Colorable 2) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  classical
  obtain ⟨c⟩ := hcol
  let A : Finset V := Finset.univ.filter fun u ↦ c u = 0
  let B : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hvA hvB
      omega
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    omega
  have hbw : G.IsBipartiteWith (A : Set V) (B : Set V) :=
    { disjoint := Finset.disjoint_coe.mpr hdisj
      mem_of_adj := fun u v huv ↦ by
        have hc := c.valid huv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
        omega }
  have hsum_deg : ∑ u ∈ A, G.degree u = ∑ v ∈ B, G.degree v :=
    isBipartiteWith_sum_degrees_eq hbw
  have hA_sum : ∑ u ∈ A, G.degree u = A.card * r := by
    rw [Finset.sum_congr rfl fun u _ ↦ hreg.degree_eq u, Finset.sum_const, smul_eq_mul]
  have hB_sum : ∑ v ∈ B, G.degree v = B.card * r := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg.degree_eq v, Finset.sum_const, smul_eq_mul]
  have hcard_eq : A.card = B.card :=
    Nat.mul_right_cancel hr (hA_sum ▸ hB_sum ▸ hsum_deg)
  let s : ℕ := A.card
  have hcardV : Fintype.card V = 2 * s := by
    have hu : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hu
    omega
  have hs1 : 1 ≤ s := by
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  have hBcard : B.card = s := hcard_eq.symm
  let eA : A ≃ Fin s := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let eB : B ≃ Fin s := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe B, hBcard])
  let eV : V ≃ Fin s ⊕ Fin s :=
    { toFun := fun v ↦ if hv : v ∈ A then Sum.inl (eA ⟨v, hv⟩)
        else Sum.inr (eB ⟨v, by
          have : v ∈ A ∪ B := hunion ▸ Finset.mem_univ v
          exact (Finset.mem_union.mp this).resolve_left hv⟩)
      invFun := fun
        | Sum.inl j => (eA.symm j).1
        | Sum.inr j => (eB.symm j).1
      left_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv]
      right_inv := by
        rintro (j | j)
        · simp [(eA.symm j).2]
        · have hm : (eB.symm j).1 ∈ B := (eB.symm j).2
          have hna : (eB.symm j).1 ∉ A := fun ha ↦ Finset.disjoint_left.mp hdisj ha hm
          simp [hna] }
  have heV_inl : ∀ {v : V} {j : Fin s}, eV v = Sum.inl j → v ∈ A := fun {v j} hv ↦ by
    dsimp [eV] at hv; split_ifs at hv with h; exact h
  have heV_inr : ∀ {v : V} {j : Fin s}, eV v = Sum.inr j → v ∈ B := fun {v j} hv ↦ by
    dsimp [eV] at hv; split_ifs at hv with h
    exact (Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left h
  have hlower :
      2 ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hdeg0 : 0 < (G.neighborFinset v₀).card := by
      rw [G.card_neighborFinset_eq_degree, hreg.degree_eq v₀]; omega
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hdeg0
    exact two_le_chi_ld_of_adj ((G.mem_neighborFinset v₀ u₀).mp hu₀) (by omega)
  let ψ : V × Fin n ≃ (Fin n × Fin s) ⊕ (Fin n × Fin s) :=
    { toFun := fun p ↦ match eV p.1 with
        | Sum.inl j => Sum.inl (p.2, j)
        | Sum.inr j => Sum.inr (p.2, j)
      invFun := fun
        | Sum.inl q => (eV.symm (Sum.inl q.2), q.1)
        | Sum.inr q => (eV.symm (Sum.inr q.2), q.1)
      left_inv := fun ⟨v, i⟩ ↦ by
        dsimp only
        cases hv : eV v with
        | inl j => simp [← hv, eV.symm_apply_apply]
        | inr j => simp [← hv, eV.symm_apply_apply]
      right_inv := by rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp }
  refine le_antisymm ?_ hlower
  by_cases hne : Even n
  · let f : V × Fin n → ℕ := fun p ↦
      match eV p.1 with
      | Sum.inl j => matrixA n s p.2 j
      | Sum.inr j => matrixA n s p.2 j + n * s
    have hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (V × Fin n))) := by
      have hcard_vf : Fintype.card (V × Fin n) = 2 * (n * s) := by
        rw [Fintype.card_prod, Fintype.card_fin, hcardV]; ring
      have hf_eq : f = Sum.elim (fun q : Fin n × Fin s ↦ matrixA n s q.1 q.2)
          (fun q : Fin n × Fin s ↦ matrixA n s q.1 q.2 + n * s) ∘ ψ := by
        ext ⟨v, i⟩; dsimp [f, ψ]; cases eV v <;> rfl
      rw [hcard_vf, hf_eq]
      refine Set.BijOn.comp ?_ ψ.bijective.bijOn_univ
      have hA := matrixA_bijOn n s
      refine ⟨?_, ?_, ?_⟩
      · rintro (q | q) _
        · exact ⟨by dsimp; exact matrixA_one_le q.1 q.2,
            by have := matrixA_le q.1 q.2; dsimp; omega⟩
        · exact ⟨by have := matrixA_one_le q.1 q.2; dsimp; omega,
            by have := matrixA_le q.1 q.2; dsimp; omega⟩
      · rintro (p | p) _ (q | q) _ heq
        · exact congrArg Sum.inl (hA.injOn (Set.mem_univ p) (Set.mem_univ q) heq)
        · have hp := matrixA_le p.1 p.2; have hq := matrixA_one_le q.1 q.2
          dsimp at heq; omega
        · have hp := matrixA_one_le p.1 p.2; have hq := matrixA_le q.1 q.2
          dsimp at heq; omega
        · exact congrArg Sum.inr
            (hA.injOn (Set.mem_univ p) (Set.mem_univ q) (by dsimp at heq; omega))
      · intro y hy
        rw [Set.mem_Icc] at hy
        by_cases hyn : y ≤ n * s
        · obtain ⟨q, _, hq⟩ := hA.surjOn (show y ∈ Set.Icc 1 (n * s) from ⟨hy.1, hyn⟩)
          exact ⟨Sum.inl q, Set.mem_univ _, hq⟩
        · obtain ⟨q, _, hq⟩ :=
            hA.surjOn (show y - n * s ∈ Set.Icc 1 (n * s) from ⟨by omega, by omega⟩)
          dsimp only at hq
          exact ⟨Sum.inr q, Set.mem_univ _, by dsimp; omega⟩
    let wA : ℕ := r * (n * (n * s + 1) / 2 + n ^ 2 * s)
    let wB : ℕ := r * (n * (n * s + 1) / 2)
    have hw_ne : wA ≠ wB := by
      have hpos : 0 < r * (n ^ 2 * s) := by positivity
      have hexp : wA = wB + r * (n ^ 2 * s) := by dsimp [wA, wB]; ring
      omega
    have hw_val : ∀ p : V × Fin n,
        (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p =
          if p.1 ∈ A then wA else wB := fun ⟨u, i⟩ ↦ by
      rw [neighborSum_lexProd_bot]
      split_ifs with hu
      · have hnbr : ∀ v ∈ G.neighborFinset u,
            ∑ k : Fin n, f (v, k) = n * (n * s + 1) / 2 + n ^ 2 * s := fun v hv ↦ by
          have hvB : v ∈ B := hbw.mem_of_mem_adj hu ((G.mem_neighborFinset u v).mp hv)
          have hvnotA : v ∉ A := fun ha ↦ Finset.disjoint_left.mp hdisj ha hvB
          cases hev : eV v with
          | inl j => exact absurd (heV_inl hev) hvnotA
          | inr j =>
            have hsum : ∑ k : Fin n, f (v, k) =
                (∑ k : Fin n, matrixA n s k j) + n * (n * s) := by
              simp only [f, hev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
            rw [hsum, matrixA_sum_col hne j]; ring
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hreg.degree_eq u, smul_eq_mul]
      · have huB : u ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ u)).resolve_left hu
        have hnbr : ∀ v ∈ G.neighborFinset u,
            ∑ k : Fin n, f (v, k) = n * (n * s + 1) / 2 := fun v hv ↦ by
          have hvA : v ∈ A := hbw.mem_of_mem_adj' huB ((G.mem_neighborFinset u v).mp hv).symm
          have hvnotB : v ∉ B := fun hb ↦ Finset.disjoint_left.mp hdisj hvA hb
          cases hev : eV v with
          | inl j =>
            have hsum : ∑ k : Fin n, f (v, k) = ∑ k : Fin n, matrixA n s k j := by
              simp only [f, hev]
            rw [hsum, matrixA_sum_col hne j]
          | inr j => exact absurd (heV_inr hev) hvnotB
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hreg.degree_eq u, smul_eq_mul]
    exact lexProd_bot_le_two_of_bipartite_weights hbw hf_bij hw_ne hw_val
  · have hno : Odd n := Nat.not_even_iff_odd.mp hne
    have hn3 : 3 ≤ n := by
      by_contra h
      have h2 : n = 2 := by omega
      exact hne (h2 ▸ (by decide : Even 2))
    let f : V × Fin n → ℕ := fun p ↦
      match eV p.1 with
      | Sum.inl j => matrixB n s p.2 j
      | Sum.inr j => matrixC n s p.2 j
    have hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (V × Fin n))) := by
      have hcard_vf : Fintype.card (V × Fin n) = 2 * s * n := by
        rw [Fintype.card_prod, Fintype.card_fin, hcardV]
      have hf_eq : f = Sum.elim (fun q : Fin n × Fin s ↦ matrixB n s q.1 q.2)
          (fun q : Fin n × Fin s ↦ matrixC n s q.1 q.2) ∘ ψ := by
        ext ⟨v, i⟩; dsimp [f, ψ]; cases eV v <;> rfl
      rw [hcard_vf, hf_eq]
      exact (matrixBC_bijOn hn3).comp ψ.bijective.bijOn_univ
    let wA : ℕ := r * (s * n ^ 2 + 4 * s + n - 2)
    let wB : ℕ := r * (s * n ^ 2 - 4 * s + 2)
    have hw_ne : wA ≠ wB := fun h ↦
      matrixB_sum_col_ne_matrixC_sum_col hno hs1 (Nat.mul_left_cancel hr h.symm)
    have hw_val : ∀ p : V × Fin n,
        (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p =
          if p.1 ∈ A then wA else wB := fun ⟨u, i⟩ ↦ by
      rw [neighborSum_lexProd_bot]
      split_ifs with hu
      · have hnbr : ∀ v ∈ G.neighborFinset u,
            ∑ k : Fin n, f (v, k) = s * n ^ 2 + 4 * s + n - 2 := fun v hv ↦ by
          have hvB : v ∈ B := hbw.mem_of_mem_adj hu ((G.mem_neighborFinset u v).mp hv)
          have hvnotA : v ∉ A := fun ha ↦ Finset.disjoint_left.mp hdisj ha hvB
          cases hev : eV v with
          | inl j => exact absurd (heV_inl hev) hvnotA
          | inr j =>
            have hsum : ∑ k : Fin n, f (v, k) = ∑ k : Fin n, matrixC n s k j := by
              simp only [f, hev]
            rw [hsum, matrixC_sum_col hn3 hno hs1 j]
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hreg.degree_eq u, smul_eq_mul]
      · have huB : u ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_univ u)).resolve_left hu
        have hnbr : ∀ v ∈ G.neighborFinset u,
            ∑ k : Fin n, f (v, k) = s * n ^ 2 - 4 * s + 2 := fun v hv ↦ by
          have hvA : v ∈ A := hbw.mem_of_mem_adj' huB ((G.mem_neighborFinset u v).mp hv).symm
          have hvnotB : v ∉ B := fun hb ↦ Finset.disjoint_left.mp hdisj hvA hb
          cases hev : eV v with
          | inl j =>
            have hsum : ∑ k : Fin n, f (v, k) = ∑ k : Fin n, matrixB n s k j := by
              simp only [f, hev]
            rw [hsum, matrixB_sum_col hn3 hno hs1 j]
          | inr j => exact absurd (heV_inr hev) hvnotB
        rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
          hreg.degree_eq u, smul_eq_mul]
    exact lexProd_bot_le_two_of_bipartite_weights hbw hf_bij hw_ne hw_val

/-- Exact value `χ_{ld}(C_m[K_n^c]) = 2` for every even `m ≥ 4` and `n ≥ 2`
(`work1.tex`). -/
theorem cycleemptycomposition1 {m n : ℕ} (hn : 2 ≤ n) (hm4 : 4 ≤ m) (hm : Even m) :
    ((cycleGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber =
      2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have : Nonempty (Fin (k + 3)) := Fin.pos_iff_nonempty.mp (by omega)
  have hreg : (cycleGraph (k + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  let c : (cycleGraph (k + 3)).Coloring (Fin 2) :=
    Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} huv ↦ by
      rw [cycleGraph_adj'] at huv
      intro heq
      have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
      have hu : u.val < k + 3 := u.isLt
      have hv : v.val < k + 3 := v.isLt
      obtain ⟨t, ht⟩ := hm
      rcases huv with h | h
      · rw [Fin.val_sub] at h
        by_cases hle : v.val ≤ u.val
        · have hsub : (k + 3 - v.val + u.val) = (u.val - v.val) + (k + 3) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · rw [Fin.val_sub] at h
        by_cases hle : u.val ≤ v.val
        · have hsub : (k + 3 - u.val + v.val) = (v.val - u.val) + (k + 3) := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  exact bipartitelexi1 hn (by omega : 1 ≤ 2) hreg ⟨c⟩

/-- Exact value `χ_{ld}(K_{p,p}[K_n^c]) = 2` for `p ≥ 2` and `n ≥ 2`
(`work1.tex:321-323`). -/
theorem complete_bipartite_eq_lex {p n : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    ((completeMultipartiteGraphFin ![p, p]).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  have : Nonempty (Σ i : Fin 2, Fin (![p, p] i)) := ⟨⟨0, ⟨0, by simp; omega⟩⟩⟩
  have hreg : (completeMultipartiteGraphFin ![p, p]).IsRegularOfDegree p := by
    rintro ⟨k, j⟩
    rw [degree_completeMultipartiteGraphFin]
    fin_cases k <;> simp [Fin.sum_univ_two]
  let c : (completeMultipartiteGraphFin ![p, p]).Coloring (Fin 2) :=
    Coloring.mk (fun u ↦ u.1) fun {u v} huv ↦ completeMultipartiteGraphFin_adj.mp huv
  exact bipartitelexi1 hn (by omega : 1 ≤ p) hreg ⟨c⟩

/-! ### 5. Semi-Regular Non-Regular Bipartite Graphs (`work1.tex:325-376`) -/

private lemma lexProd_bot_eq_two_of_color_const_deg_matrix
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (a b n S : ℕ)
    (ha : ∀ u, c u = false → G.degree u = a)
    (hb : ∀ v, c v = true → G.degree v = b)
    (hnreg : ¬ ∃ d, G.IsRegularOfDegree d)
    (hn : 1 ≤ n) (hS : 0 < S)
    (M : Matrix (Fin n) (Fin (Fintype.card V)) ℕ)
    (hM_bij : Set.BijOn (fun p : Fin n × Fin (Fintype.card V) ↦ M p.1 p.2) Set.univ
      (Set.Icc 1 (n * Fintype.card V)))
    (hM_sum : ∀ j : Fin (Fintype.card V), ∑ i : Fin n, M i j = S) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  classical
  have hab : a ≠ b := by
    rintro rfl
    refine hnreg ⟨a, fun u ↦ ?_⟩
    cases hc : c u
    · exact ha u hc
    · exact hb u hc
  let A : Finset V := Finset.univ.filter fun u ↦ c u = false
  let B : Finset V := Finset.univ.filter fun v ↦ c v = true
  have hA_ne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine hnreg ⟨b, fun u ↦ hb u ?_⟩
    have hmem : u ∉ A := h ▸ Finset.notMem_empty u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at hmem
    exact Bool.eq_true_of_not_eq_false hmem
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    refine hnreg ⟨a, fun u ↦ ha u ?_⟩
    have hmem : u ∉ B := h ▸ Finset.notMem_empty u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hmem
    exact Bool.eq_false_of_not_eq_true hmem
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun v hvA hvB ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hvA hvB
      rw [hvA] at hvB
      exact Bool.false_ne_true hvB
  have hbw : G.IsBipartiteWith (A : Set V) (B : Set V) :=
    { disjoint := Finset.disjoint_coe.mpr hdisj
      mem_of_adj := fun u v huv ↦ by
        have hc := c.valid huv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
        cases hcu : c u <;> cases hcv : c v <;> simp_all }
  have hdeg_sum : ∑ u ∈ A, G.degree u = ∑ v ∈ B, G.degree v :=
    isBipartiteWith_sum_degrees_eq hbw
  have hA_sum : ∑ u ∈ A, G.degree u = A.card * a := by
    rw [Finset.sum_congr rfl fun u hu ↦ ha u (Finset.mem_filter.mp hu).2, Finset.sum_const,
      smul_eq_mul]
  have hB_sum : ∑ v ∈ B, G.degree v = B.card * b := by
    rw [Finset.sum_congr rfl fun v hv ↦ hb v (Finset.mem_filter.mp hv).2, Finset.sum_const,
      smul_eq_mul]
  have hcard_mul : A.card * a = B.card * b := hA_sum ▸ hB_sum ▸ hdeg_sum
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · have hB0 : B.card * b = 0 := by omega
      rcases Nat.mul_eq_zero.mp hB0 with hcB | rfl
      · exact absurd (Finset.card_eq_zero.mp hcB) hB_ne.ne_empty
      · exact absurd rfl hab
    · exact hpos
  have hlower :
      2 ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
    obtain ⟨u₀, hu₀⟩ := hA_ne
    have hdeg0 : 0 < (G.neighborFinset u₀).card := by
      rw [G.card_neighborFinset_eq_degree, ha u₀ (Finset.mem_filter.mp hu₀).2]
      omega
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdeg0
    exact two_le_chi_ld_of_adj ((G.mem_neighborFinset u₀ v₀).mp hv₀) hn
  refine le_antisymm ?_ hlower
  let e := Fintype.equivFin V
  let f : V × Fin n → ℕ := fun p ↦ M p.2 (e p.1)
  have hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (V × Fin n))) := by
    let ψ : V × Fin n ≃ Fin n × Fin (Fintype.card V) :=
      (Equiv.prodComm V (Fin n)).trans (Equiv.prodCongr (Equiv.refl (Fin n)) e)
    have hcard : Fintype.card (V × Fin n) = n * Fintype.card V := by
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    have hf_eq : f = (fun q : Fin n × Fin (Fintype.card V) ↦ M q.1 q.2) ∘ ψ := rfl
    rw [hcard, hf_eq]
    exact hM_bij.comp ψ.bijective.bijOn_univ
  have hw_val : ∀ p : V × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p = G.degree p.1 * S := fun ⟨u, i⟩ ↦ by
    rw [neighborSum_lexProd_bot]
    have hnbr : ∀ v ∈ G.neighborFinset u, ∑ k : Fin n, f (v, k) = S := fun v _ ↦ hM_sum (e v)
    rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
  have hw_ne : a * S ≠ b * S := fun h ↦ hab (Nat.mul_right_cancel hS h)
  have hf_proper : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f := by
    intro p q hpq
    rw [hw_val p, hw_val q]
    have hc := c.valid (lexProd_bot_adj.mp hpq)
    cases hcp : c p.1 <;> cases hcq : c q.1
    · exact absurd (hcp.trans hcq.symm) hc
    · rw [ha p.1 hcp, hb q.1 hcq]; exact hw_ne
    · rw [hb p.1 hcp, ha q.1 hcq]; exact hw_ne.symm
    · exact absurd (hcp.trans hcq.symm) hc
  have hf_lda : (G.lexProd (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, hf_proper⟩
  have hw_sub :
      (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {a * S, b * S} := by
    rintro y hy
    obtain ⟨p, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    rw [hw_val p]
    cases hcp : c p.1
    · rw [ha p.1 hcp]; simp
    · rw [hb p.1 hcp]; simp
  have hnc : ((G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 2 :=
    (Set.ncard_le_ncard hw_sub (Set.toFinite _)).trans (Set.ncard_pair hw_ne).le
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf_lda).trans
    (Nat.cast_le.mpr hnc)

/-- Non-regular bipartite graph with constant part degrees and even `n ≥ 2`
(`work1.tex`). -/
theorem nonreglemma1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (a b n : ℕ)
    (ha : ∀ u, c u = false → G.degree u = a)
    (hb : ∀ v, c v = true → G.degree v = b)
    (hnreg : ¬ ∃ d, G.IsRegularOfDegree d)
    (hn2 : 2 ≤ n) (hne : Even n) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  have hS : 0 < n * (n * Fintype.card V + 1) / 2 := by
    have h2 : 2 ≤ n * (n * Fintype.card V + 1) :=
      Nat.le_trans hn2 (Nat.le_mul_of_pos_right n (Nat.succ_pos _))
    omega
  exact lexProd_bot_eq_two_of_color_const_deg_matrix c a b n _ ha hb hnreg (by omega) hS
    (matrixA n (Fintype.card V)) (matrixA_bijOn n (Fintype.card V))
    (fun j ↦ matrixA_sum_col hne j)

/-- Non-regular bipartite graph with constant part degrees, odd order, and odd `n ≥ 3`
(`work1.tex`). -/
theorem nonreglemma2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : G.Coloring Bool) (a b n : ℕ)
    (ha : ∀ u, c u = false → G.degree u = a)
    (hb : ∀ v, c v = true → G.degree v = b)
    (hnreg : ¬ ∃ d, G.IsRegularOfDegree d)
    (hn3 : 3 ≤ n) (hno : Odd n) (hmo : Odd (Fintype.card V)) :
    (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  have hm1 : 1 ≤ Fintype.card V := Nat.one_le_iff_ne_zero.mpr (by
    rintro h0
    rw [h0] at hmo
    exact Nat.not_odd_zero hmo)
  obtain ⟨M, hM⟩ := Matrix.exists_isColumnMagicRectangle_of_odd hn3 hno hm1 hmo
  have hS : 0 < n * (n * Fintype.card V + 1) / 2 := by
    have h2 : 2 ≤ n * (n * Fintype.card V + 1) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_right n (Nat.succ_pos _))
    omega
  have hM_bij : Set.BijOn (fun p : Fin n × Fin (Fintype.card V) ↦ M p.1 p.2) Set.univ
      (Set.Icc 1 (n * Fintype.card V)) := by
    simpa [Fintype.card_fin] using hM.bijOn
  have hM_sum : ∀ j : Fin (Fintype.card V),
      ∑ i : Fin n, M i j = n * (n * Fintype.card V + 1) / 2 := fun j ↦ by
    simpa [Fintype.card_fin] using hM.sum_col j
  exact lexProd_bot_eq_two_of_color_const_deg_matrix c a b n _ ha hb hnreg (by omega) hS
    M hM_bij hM_sum

private lemma fin_two_eq_one_of_ne_zero {k : Fin 2} (hk : k ≠ 0) : k = 1 := by
  rcases k with ⟨_ | _ | m, hm⟩
  · exact absurd rfl hk
  · rfl
  · omega

private lemma nonregcomplete_odd_even_of_lt {a b n : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (hab : a < b) :
    ((completeMultipartiteGraphFin ![a, b]).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  classical
  let G := completeMultipartiteGraphFin ![a, b]
  have hlower :
      2 ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
    have hadj : G.Adj ⟨0, ⟨0, by simp; omega⟩⟩ ⟨1, ⟨0, by simp; omega⟩⟩ :=
      completeMultipartiteGraphFin_adj.mpr (by simp)
    exact two_le_chi_ld_of_adj hadj (by omega)
  refine le_antisymm ?_ hlower
  let f : (Σ i : Fin 2, Fin (![a, b] i)) × Fin n → ℕ := fun p ↦
    if p.1.1 = 0 then p.2.val * a + p.1.2.val + 1
    else a * n + p.2.val * b + p.1.2.val + 1
  have hf0_val : ∀ (j : Fin (![a, b] 0)) (i : Fin n),
      f (⟨0, j⟩, i) = i.val * a + j.val + 1 :=
    fun j i ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hf1_val : ∀ (j : Fin (![a, b] 1)) (i : Fin n),
      f (⟨1, j⟩, i) = a * n + i.val * b + j.val + 1 :=
    fun j i ↦ ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero
  have hcard : Fintype.card ((Σ i : Fin 2, Fin (![a, b] i)) × Fin n) = (a + b) * n := by
    simp [Fintype.card_sigma, Fin.sum_univ_two]
  have hf_bij :
      Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card ((Σ i : Fin 2, Fin (![a, b] i)) × Fin n))) := by
    rw [hcard]
    refine bijOn_Icc_of_injective hcard ?_ ?_
    · rintro ⟨⟨k, j⟩, i⟩
      by_cases hk : k = 0
      · subst hk
        have hj : j.val < a := j.isLt; have hi : i.val < n := i.isLt
        have : (i.val + 1) * a ≤ n * a := Nat.mul_le_mul_right a hi
        rw [hf0_val]; exact ⟨by omega, by nlinarith⟩
      · have hk1 : k = 1 := fin_two_eq_one_of_ne_zero hk
        subst hk1
        have hj : j.val < b := j.isLt; have hi : i.val < n := i.isLt
        have : (i.val + 1) * b ≤ n * b := Nat.mul_le_mul_right b hi
        rw [hf1_val]; exact ⟨by omega, by nlinarith⟩
    · rintro ⟨⟨k₁, j₁⟩, i₁⟩ ⟨⟨k₂, j₂⟩, i₂⟩ heq
      by_cases hk₁ : k₁ = 0 <;> by_cases hk₂ : k₂ = 0
      · subst hk₁; subst hk₂
        change f (⟨0, j₁⟩, i₁) = f (⟨0, j₂⟩, i₂) at heq
        rw [hf0_val, hf0_val] at heq
        have hj₁ : j₁.val < a := j₁.isLt; have hj₂ : j₂.val < a := j₂.isLt
        have hi : i₁ = i₂ := Fin.ext (by
          rcases lt_trichotomy i₁.val i₂.val with hlt | hveq | hgt
          · have : (i₁.val + 1) * a ≤ i₂.val * a := Nat.mul_le_mul_right a hlt
            nlinarith
          · exact hveq
          · have : (i₂.val + 1) * a ≤ i₁.val * a := Nat.mul_le_mul_right a hgt
            nlinarith)
        subst hi; exact Prod.ext (congrArg (Sigma.mk 0) (Fin.ext (by omega))) rfl
      · have hk₂' : k₂ = 1 := fin_two_eq_one_of_ne_zero hk₂
        subst hk₁; subst hk₂'
        change f (⟨0, j₁⟩, i₁) = f (⟨1, j₂⟩, i₂) at heq
        rw [hf0_val, hf1_val] at heq
        have hj₁ : j₁.val < a := j₁.isLt; have hi₁ : i₁.val < n := i₁.isLt
        have : (i₁.val + 1) * a ≤ n * a := Nat.mul_le_mul_right a hi₁
        nlinarith
      · have hk₁' : k₁ = 1 := fin_two_eq_one_of_ne_zero hk₁
        subst hk₁'; subst hk₂
        change f (⟨1, j₁⟩, i₁) = f (⟨0, j₂⟩, i₂) at heq
        rw [hf1_val, hf0_val] at heq
        have hj₂ : j₂.val < a := j₂.isLt; have hi₂ : i₂.val < n := i₂.isLt
        have : (i₂.val + 1) * a ≤ n * a := Nat.mul_le_mul_right a hi₂
        nlinarith
      · have hk₁' : k₁ = 1 := fin_two_eq_one_of_ne_zero hk₁
        have hk₂' : k₂ = 1 := fin_two_eq_one_of_ne_zero hk₂
        subst hk₁'; subst hk₂'
        change f (⟨1, j₁⟩, i₁) = f (⟨1, j₂⟩, i₂) at heq
        rw [hf1_val, hf1_val] at heq
        have hj₁ : j₁.val < b := j₁.isLt; have hj₂ : j₂.val < b := j₂.isLt
        have hi : i₁ = i₂ := Fin.ext (by
          rcases lt_trichotomy i₁.val i₂.val with hlt | hveq | hgt
          · have : (i₁.val + 1) * b ≤ i₂.val * b := Nat.mul_le_mul_right b hlt
            nlinarith
          · exact hveq
          · have : (i₂.val + 1) * b ≤ i₁.val * b := Nat.mul_le_mul_right b hgt
            nlinarith)
        subst hi; exact Prod.ext (congrArg (Sigma.mk 1) (Fin.ext (by omega))) rfl
  have hsum_block : ∀ (m r : ℕ),
      2 * ∑ i : Fin r, ∑ j : Fin m, (i.val * m + j.val + 1) = (m * r) * (m * r + 1) := by
    intro m r
    have hinner : ∀ x : ℕ,
        2 * ∑ j : Fin m, (x * m + j.val + 1) = m * (2 * x * m + m + 1) := fun x ↦ by
      have hsplit : ∑ j : Fin m, (x * m + j.val + 1) =
          m * (x * m) + ∑ j : Fin m, (j.val + 1) := by
        simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [hsplit, mul_add, two_mul_sum_fin_succ m]; ring
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ihr, hinner r]; ring
  let A : Finset (Σ i : Fin 2, Fin (![a, b] i)) := Finset.univ.filter fun u ↦ u.1 = 0
  let B : Finset (Σ i : Fin 2, Fin (![a, b] i)) := Finset.univ.filter fun u ↦ u.1 = 1
  have hbw : G.IsBipartiteWith (A : Set _) (B : Set _) :=
    { disjoint := Finset.disjoint_coe.mpr (Finset.disjoint_left.mpr fun ⟨k, j⟩ hA hB ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hA hB
        omega)
      mem_of_adj := fun ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ huv ↦ by
        have hne : k₁ ≠ k₂ := completeMultipartiteGraphFin_adj.mp huv
        fin_cases k₁ <;> fin_cases k₂ <;> simp_all [A, B] }
  let w0 : ℕ := a * b * n ^ 2 + (b * n) * (b * n + 1) / 2
  let w1 : ℕ := (a * n) * (a * n + 1) / 2
  have hw_ne : w0 ≠ w1 := by
    have han_lt : a * n < b * n := Nat.mul_lt_mul_of_pos_right hab (by omega)
    have hmul_le : (a * n) * (a * n + 1) ≤ (b * n) * (b * n + 1) := by nlinarith
    have hdiv_le : w1 ≤ (b * n) * (b * n + 1) / 2 := Nat.div_le_div_right hmul_le
    have hb : 0 < b := by omega
    have hpos : 0 < a * b * n ^ 2 := by positivity
    dsimp [w0]; omega
  have hw_val : ∀ p : (Σ i : Fin 2, Fin (![a, b] i)) × Fin n,
      (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p =
        if p.1 ∈ A then w0 else w1 := by
    rintro ⟨⟨k, j⟩, i⟩
    rw [neighborSum_lexProd_bot]
    have hnbr_eq : G.neighborFinset ⟨k, j⟩ = Finset.univ.filter fun v ↦ v.1 ≠ k := by
      ext v; simp [G, mem_neighborFinset, eq_comm]
    rw [hnbr_eq, Finset.sum_filter, Fintype.sum_sigma, Fin.sum_univ_two]
    by_cases hk : k = 0
    · subst hk
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_const_zero, one_ne_zero,
        not_false_eq_true, zero_add]
      have hf1 : ∑ y : Fin (![a, b] 1), ∑ x : Fin n, f (⟨1, y⟩, x) =
          n * b * (a * n) + ∑ x : Fin n, ∑ y : Fin b, (x.val * b + y.val + 1) := by
        rw [Finset.sum_comm]
        have hswap : ∑ x : Fin n, ∑ y : Fin (![a, b] 1), f (⟨1, y⟩, x) =
            ∑ x : Fin n, ∑ y : Fin b, (a * n + x.val * b + y.val + 1) :=
          Finset.sum_congr rfl fun x _ ↦
            Fintype.sum_equiv (finCongr (by simp)) _ _ fun y ↦ by rw [hf1_val]; rfl
        rw [hswap]
        simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        ring
      have h2b := hsum_block b n
      have heq : ∑ x : Fin n, ∑ y : Fin b, (x.val * b + y.val + 1) = (b * n) * (b * n + 1) / 2 :=
        by omega
      have hmem : (⟨0, j⟩ : Σ i : Fin 2, Fin (![a, b] i)) ∈ A := by simp [A]
      rw [hf1, heq]
      simp only [hmem, ↓reduceIte, w0]
      ring
    · have hk1 : k = 1 := fin_two_eq_one_of_ne_zero hk
      subst hk1
      simp only [ne_eq, zero_ne_one, not_false_eq_true, ↓reduceIte, not_true_eq_false,
        Finset.sum_const_zero, add_zero]
      have hf0 : ∑ y : Fin (![a, b] 0), ∑ x : Fin n, f (⟨0, y⟩, x) =
          ∑ x : Fin n, ∑ y : Fin a, (x.val * a + y.val + 1) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦
          Fintype.sum_equiv (finCongr (by simp)) _ _ fun y ↦ by rw [hf0_val]; rfl
      have h2a := hsum_block a n
      have heq : ∑ x : Fin n, ∑ y : Fin a, (x.val * a + y.val + 1) = (a * n) * (a * n + 1) / 2 :=
        by omega
      have hnmem : (⟨1, j⟩ : Σ i : Fin 2, Fin (![a, b] i)) ∉ A := by simp [A]
      rw [hf0, heq]
      simp [hnmem, w1]
  exact lexProd_bot_le_two_of_bipartite_weights hbw hf_bij hw_ne hw_val

private def completeMultipartiteTwoSwapIso (a b : ℕ) :
    completeMultipartiteGraphFin ![a, b] ≃g completeMultipartiteGraphFin ![b, a] :=
  { toFun := fun
      | ⟨0, j⟩ => ⟨1, j⟩
      | ⟨1, j⟩ => ⟨0, j⟩
    invFun := fun
      | ⟨0, j⟩ => ⟨1, j⟩
      | ⟨1, j⟩ => ⟨0, j⟩
    left_inv := fun ⟨k, j⟩ ↦ by fin_cases k <;> rfl
    right_inv := fun ⟨k, j⟩ ↦ by fin_cases k <;> rfl
    map_rel_iff' := by
      rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩
      fin_cases k₁ <;> fin_cases k₂ <;> simp }

/-- Exact value `χ_{ld}(K_{a,b}[K_n^c]) = 2` for `a ≠ b`, `a, b ≥ 1`, and `n ≥ 2`
(`work1.tex`). -/
theorem nonregcomplete {a b n : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    ((completeMultipartiteGraphFin ![a, b]).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 := by
  let G := completeMultipartiteGraphFin ![a, b]
  let c : G.Coloring Bool :=
    Coloring.mk (fun u ↦ if u.1 = 0 then false else true) fun {u v} huv ↦ by
      have hne : u.1 ≠ v.1 := completeMultipartiteGraphFin_adj.mp huv
      rcases u with ⟨k₁, _⟩; rcases v with ⟨k₂, _⟩
      fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  have hdeg_f : ∀ u, c u = false → G.degree u = b := fun ⟨k, j⟩ hc ↦ by
    by_cases hk : k = 0
    · subst hk; rw [degree_completeMultipartiteGraphFin]; simp [Fin.sum_univ_two]
    · change (if k = 0 then false else true) = false at hc; simp [hk] at hc
  have hdeg_t : ∀ v, c v = true → G.degree v = a := fun ⟨k, j⟩ hc ↦ by
    by_cases hk : k = 0
    · change (if k = 0 then false else true) = true at hc; simp [hk] at hc
    · have hk1 : k = 1 := fin_two_eq_one_of_ne_zero hk
      subst hk1; rw [degree_completeMultipartiteGraphFin]; simp [Fin.sum_univ_two]
  have hnreg : ¬ ∃ d, G.IsRegularOfDegree d := by
    rintro ⟨d, hd⟩
    have h0 : G.degree ⟨0, ⟨0, by simp; omega⟩⟩ = b := hdeg_f _ rfl
    have h1 : G.degree ⟨1, ⟨0, by simp; omega⟩⟩ = a := hdeg_t _ rfl
    have := hd.degree_eq ⟨0, ⟨0, by simp; omega⟩⟩
    have := hd.degree_eq ⟨1, ⟨0, by simp; omega⟩⟩
    omega
  by_cases hne : Even n
  · exact nonreglemma1 c b a n hdeg_f hdeg_t hnreg hn hne
  · have hno : Odd n := Nat.not_even_iff_odd.mp hne
    have hn3 : 3 ≤ n := by
      by_contra h
      have h2 : n = 2 := by omega
      exact hne (h2 ▸ (by decide : Even 2))
    have hcard : Fintype.card (Σ i : Fin 2, Fin (![a, b] i)) = a + b := by
      simp [Fintype.card_sigma, Fin.sum_univ_two]
    by_cases hodd : Odd (a + b)
    · exact nonreglemma2 c b a n hdeg_f hdeg_t hnreg hn3 hno (hcard ▸ hodd)
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact nonregcomplete_odd_even_of_lt hn ha hlt
      · have e := (completeMultipartiteTwoSwapIso a b).lexProdCongr
          (Iso.refl (G := (⊥ : SimpleGraph (Fin n))))
        rw [e.localDistanceAntimagicChromaticNumber_eq]
        exact nonregcomplete_odd_even_of_lt hn hb hgt

/-! ### 6. Neighborhood-Inclusion Lower Bound and Tree Characterization (`work1.tex:382-394`) -/

private lemma three_le_ncard_weightSet_of_triple {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {f : V → ℕ} {a b c : V}
    (hab : G.neighborSum f a ≠ G.neighborSum f b)
    (hac : G.neighborSum f a ≠ G.neighborSum f c)
    (hbc : G.neighborSum f b ≠ G.neighborSum f c) :
    3 ≤ (G.localDistanceWeightSet f).ncard := by
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]
    exact Set.finite_range _
  have hsub :
      ({G.neighborSum f a, G.neighborSum f b, G.neighborSum f c} : Set ℕ) ⊆
        G.localDistanceWeightSet f := by
    rintro y (rfl | rfl | rfl)
    · exact mem_localDistanceWeightSet_iff.mpr ⟨a, rfl⟩
    · exact mem_localDistanceWeightSet_iff.mpr ⟨b, rfl⟩
    · exact mem_localDistanceWeightSet_iff.mpr ⟨c, rfl⟩
  have h3 :
      ({G.neighborSum f a, G.neighborSum f b, G.neighborSum f c} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
  exact h3.symm.trans_le (Set.ncard_le_ncard hsub hfin)

/-- Lower bound `χ_{ld}(G[K_n^c]) ≥ 3` when two vertices `x, y` satisfy `N_G(x) ⊂ N_G(y)`
(`work1.tex`; GENERALIZES: `work1.tex` assumes `G` is bipartite and
`x, y` share a color class, which is redundant since `N_G(x) ⊂ N_G(y)` already forces
`¬ G.Adj x y` for loopless `G`). -/
theorem nonregbipartite {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} (hsub : G.neighborFinset x ⊂ G.neighborFinset y) {n : ℕ} (hn : 1 ≤ n) :
    3 ≤ (G.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
  classical
  rw [le_localDistanceAntimagicChromaticNumber_iff]
  intro f hf
  let i₀ : Fin n := ⟨0, hn⟩
  have hpos_fib : ∀ v : V, 0 < ∑ i : Fin n, f (v, i) := fun v ↦
    Nat.lt_of_lt_of_le (hf.one_le (v, i₀))
      (Finset.single_le_sum (f := fun i ↦ f (v, i)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀))
  by_cases hne : (G.neighborFinset x).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hz
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp (hsub.subset hz)
    have hwxz := hf.neighborSum_ne (u := (x, i₀)) (v := (z, i₀)) (lexProd_bot_adj.mpr hxz)
    have hwyz := hf.neighborSum_ne (u := (y, i₀)) (v := (z, i₀)) (lexProd_bot_adj.mpr hyz)
    have hwxy :
        (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (x, i₀) <
          (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (y, i₀) := by
      rw [neighborSum_lexProd_bot, neighborSum_lexProd_bot]
      obtain ⟨u, huy, hux⟩ := Finset.exists_of_ssubset hsub
      exact Finset.sum_lt_sum_of_subset hsub.subset huy hux (hpos_fib u)
        (fun _ _ _ ↦ Nat.zero_le _)
    exact Nat.cast_le.mpr (three_le_ncard_weightSet_of_triple hwxy.ne hwxz hwyz)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hny : (G.neighborFinset y).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr
        (hne ▸ (Finset.ssubset_iff_subset_ne.mp hsub).2.symm)
    obtain ⟨z, hz⟩ := hny
    have hyz : G.Adj y z := (G.mem_neighborFinset y z).mp hz
    have hwx0 : (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (x, i₀) = 0 := by
      rw [neighborSum_lexProd_bot, hne, Finset.sum_empty]
    have hwy_pos : 0 < (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (y, i₀) := by
      rw [neighborSum_lexProd_bot]
      exact Nat.lt_of_lt_of_le (hpos_fib z)
        (Finset.single_le_sum (f := fun v ↦ ∑ i : Fin n, f (v, i))
          (fun _ _ ↦ Nat.zero_le _) hz)
    have hwz_pos : 0 < (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (z, i₀) := by
      rw [neighborSum_lexProd_bot]
      exact Nat.lt_of_lt_of_le (hpos_fib y)
        (Finset.single_le_sum (f := fun v ↦ ∑ i : Fin n, f (v, i))
          (fun _ _ ↦ Nat.zero_le _) ((G.mem_neighborFinset z y).mpr hyz.symm))
    have hwyz := hf.neighborSum_ne (u := (y, i₀)) (v := (z, i₀)) (lexProd_bot_adj.mpr hyz)
    have hxy0 : (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (x, i₀) ≠
        (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (y, i₀) := by omega
    have hxz0 : (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (x, i₀) ≠
        (G.lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (z, i₀) := by omega
    exact Nat.cast_le.mpr (three_le_ncard_weightSet_of_triple hxy0 hxz0 hwyz)

/-- Tree characterization (`work1.tex:388-394`; GENERALIZES: `work1.tex` proof invokes
`Theorem \ref{nonregcomplete}` for `n > 1`, whereas the equivalence holds for all `n ≥ 1`):
for any tree `T` on at least `3` vertices and any `n ≥ 1`, `χ_{ld}(T[K_n^c]) = 2` if and only if
`T` is a star graph. -/
theorem tree_lex_bot_eq_two_iff_star {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hm : 3 ≤ Fintype.card V) {n : ℕ} (hn : 1 ≤ n) :
    (T.lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber = 2 ↔
      ∃ r : V, T = starGraph r := by
  classical
  constructor
  · intro hchi
    by_contra hnot
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hdeg_u⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hu_leaf : T.IsLeaf u := isLeaf_iff_degree_eq_one.mpr hdeg_u
    obtain ⟨x, hx_nbr⟩ := isLeaf_iff_exists_neighborSet_eq_singleton.mp hu_leaf
    have hux : T.Adj u x := by
      have : x ∈ T.neighborSet u := by rw [hx_nbr]; exact Set.mem_singleton x
      exact this
    have hu_fin : T.neighborFinset u = {x} := by
      ext v
      simp only [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun huv ↦ by
        have : v ∈ T.neighborSet u := huv
        rw [hx_nbr] at this
        exact Set.mem_singleton_iff.mp this, fun hv ↦ hv ▸ hux⟩
    have hnx : ¬ T.IsUniversal x := fun huniv ↦
      hnot ⟨x, eq_starGraph_of_isUniversal_of_cliqueFree_three huniv hT.isAcyclic.cliqueFree_three⟩
    have hex_z : ∃ z : V, x ≠ z ∧ ¬ T.Adj x z := by
      by_contra h
      push Not at h
      exact hnx fun z hxz ↦ h z hxz
    obtain ⟨z, hxz, hnxz⟩ := hex_z
    obtain ⟨p⟩ := hT.connected x z
    rcases p.toPath with ⟨q, hq_path⟩
    cases q with
    | nil => exact hxz rfl
    | @cons _ y _ hxy r =>
      cases r with
      | nil => exact hnxz hxy
      | @cons _ w _ hyw s =>
        have hnodup := hq_path.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnodup
        have hxw : x ≠ w := fun h ↦ hnodup.1 (List.mem_cons_of_mem y (h ▸ s.start_mem_support))
        have hsub : T.neighborFinset u ⊂ T.neighborFinset y := by
          rw [hu_fin, Finset.ssubset_iff_of_subset
            (Finset.singleton_subset_iff.mpr ((T.mem_neighborFinset y x).mpr hxy.symm))]
          exact ⟨w, (T.mem_neighborFinset y w).mpr hyw, by simp [hxw.symm]⟩
        have h3 := nonregbipartite hsub hn
        rw [hchi] at h3
        exact absurd h3 (by decide)
  · rintro ⟨r, rfl⟩
    let m := Fintype.card V
    have hcard_ne : Fintype.card {v : V // v ≠ r} = m - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    let e' : {v : V // v ≠ r} ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hcard_ne
    let eIso : starGraph r ≃g completeMultipartiteGraphFin ![1, m - 1] :=
      { toFun := fun v ↦ if hv : v = r then ⟨0, ⟨0, by simp⟩⟩ else ⟨1, e' ⟨v, hv⟩⟩
        invFun := fun
          | ⟨0, _⟩ => r
          | ⟨1, k⟩ => (e'.symm k).1
        left_inv := fun v ↦ by by_cases hv : v = r <;> simp [hv]
        right_inv := by
          rintro ⟨k, j⟩
          fin_cases k
          · have hj : j = ⟨0, by simp⟩ := Fin.ext (by have := j.isLt; simp at this; omega)
            subst hj; simp
          · dsimp only [Fin.isValue]
            have hne : (e'.symm j).1 ≠ r := (e'.symm j).2
            simp only [hne, ↓reduceDIte]
            exact congrArg (Sigma.mk 1) (e'.apply_symm_apply j)
        map_rel_iff' := by
          intro u v
          by_cases hu : u = r <;> by_cases hv : v = r
          · simp [hu, hv]
          · simpa [hu, hv, starGraph_adj] using Ne.symm hv
          · simp [hu, hv, starGraph_adj]
          · simp [hu, hv, starGraph_adj] }
    have eProd := eIso.lexProdCongr (Iso.refl (G := (⊥ : SimpleGraph (Fin n))))
    rw [eProd.localDistanceAntimagicChromaticNumber_eq]
    by_cases hn1 : n = 1
    · subst hn1
      have eOne := lexProdUniqueRightIso (completeMultipartiteGraphFin ![1, m - 1])
        (⊥ : SimpleGraph (Fin 1))
      rw [eOne.localDistanceAntimagicChromaticNumber_eq]
      have hpos : ∀ i : Fin 2, 1 ≤ (![1, m - 1] : Fin 2 → ℕ) i := by
        intro i; fin_cases i <;> dsimp <;> omega
      exact localDistanceAntimagicChromaticNumber_completeMultipartiteGraphFin ![1, m - 1] hpos
    · exact nonregcomplete (by omega) (le_refl 1) (by omega) (by omega)

end Papers.arxiv_2410_19674
