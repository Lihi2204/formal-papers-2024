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

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.BlockDesign.MagicRectangle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Papers.arxiv_2410_19674.MatricesAndBipartiteLex

/-!
# Lexicographic Products of Path Graphs (`arXiv:2410.19674`, Section 4)

Formalization of the path lexicographic product results from Section 4 (`work1.tex` lines
396–525) of Almeida and Singh, *"Some Results on Local Distance Antimagic Chromatic Number of
Graphs"* (`arXiv:2410.19674`):

- `three_le_localDistanceAntimagicChromaticNumber_pathGraph_lexProd_bot`: sharp lower bound
  `3 ≤ χ_{ld}(P_m[K_n^c])` for `4 ≤ m` and `1 ≤ n` (`work1.tex:396-398` requires `m ≥ 4`, as
  `P_3 = K_{1,2}` has `χ_{ld}(P_3[K_n^c]) = 2` by `nonregcomplete`).
- `pathcomposition1`: `χ_{ld}(P_m[K_n^c]) ≤ 3` for odd `m ≥ 3` and `≤ 4` for even `m ≥ 3` when
  `n ≥ 2` is even (`work1.tex:399-451`).
- `pathcomposition2`: `χ_{ld}(P_m[K_n^c]) ≤ 3` for `m ≡ 3 (mod 4)` and `≤ 4` otherwise when
  `n ≥ 3` is odd and `m ≥ 3` (`work1.tex:452-525`, correcting the
  index typo `(j + 2)/2` to `(j + 2)/4` in the `m ≡ 1 (mod 4)` case).
- `pathGraph_lexProd_bot_labeling_weights`: bundled labeling witness with at most `4` distinct
  weights and non-collision against `S_P - S_{K_1}` for `4 ≤ m`, `2 ≤ n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_19674

open SimpleGraph

/-! ### 1. Path Graph Neighborhood and Bijection Helpers -/

private lemma bijOn_Icc_of_injective {α : Type*} [Fintype α] {f : α → ℕ} {N : ℕ}
    (hcard : Fintype.card α = N) (hbnd : ∀ a, 1 ≤ f a ∧ f a ≤ N)
    (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card α)) := by
  rw [hcard]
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

private lemma two_mul_div_two_mul_succ (a : ℕ) :
    2 * (a * (a + 1) / 2) = a * (a + 1) := by
  rcases Nat.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) * (k + k + 1) = 2 * (k * (k + k + 1)) := by ring
    omega
  · have : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
    omega

private lemma pathGraph_neighborFinset_zero {m : ℕ} (hm : 2 ≤ m) :
    (pathGraph m).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma pathGraph_neighborFinset_last {m : ℕ} (hm : 2 ≤ m) :
    (pathGraph m).neighborFinset ⟨m - 1, by omega⟩ = {⟨m - 2, by omega⟩} := by
  ext v
  have hv := v.isLt
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma pathGraph_neighborFinset_mid {m : ℕ} (j : Fin m) (hj0 : 0 < j.val)
    (hjm : j.val + 1 < m) :
    (pathGraph m).neighborFinset j = {⟨j.val - 1, by omega⟩, ⟨j.val + 1, by omega⟩} := by
  ext v
  have hv := v.isLt
  simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  omega

private lemma neighborSum_pathGraph_lexProd_bot {m n : ℕ} (hm : 2 ≤ m)
    [DecidableRel ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).Adj]
    (f : Fin m × Fin n → ℕ) (j : Fin m) (i : Fin n) :
    ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (j, i) =
      if _h0 : j.val = 0 then ∑ k : Fin n, f (⟨1, by omega⟩, k)
      else if _hm1 : j.val + 1 = m then ∑ k : Fin n, f (⟨m - 2, by omega⟩, k)
      else (∑ k : Fin n, f (⟨j.val - 1, by omega⟩, k)) +
        ∑ k : Fin n, f (⟨j.val + 1, by omega⟩, k) := by
  rw [neighborSum_lexProd_bot]
  split_ifs with h0 hm1
  · have hnb : (pathGraph m).neighborFinset (j, i).1 = {⟨1, by omega⟩} := by
      rw [show (j, i).1 = ⟨0, by omega⟩ from Fin.ext h0, pathGraph_neighborFinset_zero hm]
    rw [hnb, Finset.sum_singleton]
  · have hnb : (pathGraph m).neighborFinset (j, i).1 = {⟨m - 2, by omega⟩} := by
      rw [show (j, i).1 = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
        pathGraph_neighborFinset_last hm]
    rw [hnb, Finset.sum_singleton]
  · have hj0 : 0 < j.val := Nat.pos_of_ne_zero h0
    have hjm : j.val + 1 < m := lt_of_le_of_ne (Nat.lt_iff_add_one_le.mp j.isLt) hm1
    have hne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
      simp only [ne_eq, Fin.ext_iff]
      omega
    rw [pathGraph_neighborFinset_mid j hj0 hjm, Finset.sum_pair hne]

private lemma isProperNeighborSum_pathGraph_of_parity {m n : ℕ}
    [DecidableRel ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).Adj]
    {f : Fin m × Fin n → ℕ}
    (hsep : ∀ p q : Fin m × Fin n, p.1.val % 2 = 0 → q.1.val % 2 = 1 →
      ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p ≠
        ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f q) :
    ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f := by
  intro p q hpq
  have hadj := (pathGraph_adj).mp (lexProd_bot_adj.mp hpq)
  rcases hadj with h | h
  · by_cases hp : p.1.val % 2 = 0
    · exact hsep p q hp (by omega)
    · exact (hsep q p (by omega) (by omega)).symm
  · by_cases hq : q.1.val % 2 = 0
    · exact (hsep q p hq (by omega)).symm
    · exact hsep p q (by omega) (by omega)

private lemma ncard_le_three_of_subset {s : Set ℕ} {a b c : ℕ} (hs : s ⊆ {a, b, c}) :
    s.ncard ≤ 3 := by
  have h1 := Set.ncard_insert_le a ({b, c} : Set ℕ)
  have h2 := Set.ncard_insert_le b ({c} : Set ℕ)
  have h3 : ({c} : Set ℕ).ncard = 1 := Set.ncard_singleton c
  exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans (by omega)

private lemma ncard_le_four_of_subset {s : Set ℕ} {a b c d : ℕ} (hs : s ⊆ {a, b, c, d}) :
    s.ncard ≤ 4 := by
  have h1 := Set.ncard_insert_le a ({b, c, d} : Set ℕ)
  have h2 := Set.ncard_insert_le b ({c, d} : Set ℕ)
  have h3 := Set.ncard_insert_le c ({d} : Set ℕ)
  have h4 : ({d} : Set ℕ).ncard = 1 := Set.ncard_singleton d
  exact (Set.ncard_le_ncard hs (Set.toFinite _)).trans (by omega)

/-! ### 2. Lower Bound (`work1.tex:396-398`, `m ≥ 4`) -/

/-- **Sharp lower bound for path lexicographic products** (`work1.tex:396-398` requires `4 ≤ m`,
as `P_3 = K_{1,2}` has `χ_{ld}(P_3[K_n^c]) = 2` by `nonregcomplete`): for all `m ≥ 4` and
`n ≥ 1`, `3 ≤ χ_{ld}(P_m[K_n^c])`. -/
theorem three_le_localDistanceAntimagicChromaticNumber_pathGraph_lexProd_bot
    {m n : ℕ} (hm : 4 ≤ m) (hn : 1 ≤ n) :
    3 ≤ ((pathGraph m).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber := by
  classical
  let x : Fin m := ⟨0, by omega⟩
  let y : Fin m := ⟨2, by omega⟩
  have hx : (pathGraph m).neighborFinset x = {⟨1, by omega⟩} :=
    pathGraph_neighborFinset_zero (by omega)
  have hsub : (pathGraph m).neighborFinset x ⊂ (pathGraph m).neighborFinset y := by
    rw [hx, Finset.ssubset_iff_of_subset]
    · refine ⟨⟨3, by omega⟩, ((pathGraph m).mem_neighborFinset y ⟨3, by omega⟩).mpr ?_, ?_⟩
      · rw [pathGraph_adj]; left; rfl
      · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    · rw [Finset.singleton_subset_iff, (pathGraph m).mem_neighborFinset]
      rw [pathGraph_adj]; right; rfl
  exact nonregbipartite hsub hn

/-! ### 3. Even `n ≥ 2`: `pathcomposition1` (`work1.tex:399-451`) -/

private lemma pathcomposition1_odd_witness {k n : ℕ} (hk : 1 ≤ k) (hn2 : 2 ≤ n) (hne : Even n) :
    ∃ f : Fin (2 * k + 1) × Fin n → ℕ,
      ((pathGraph (2 * k + 1)).lexProd
        (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f ∧
      (((pathGraph (2 * k + 1)).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 3 ∧
      (4 ≤ 2 * k + 1 → ∀ p,
        ((pathGraph (2 * k + 1)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p +
          ((2 * k + 1) * n ^ 2 + n * (n + 1) / 2) ≠
          (2 * k + 1) * n * ((2 * k + 1) * n + 1) / 2) := by
  classical
  let f : Fin (2 * k + 1) × Fin n → ℕ := fun p ↦
    if _hp : p.1.val % 2 = 0 then matrixA n (k + 1) p.2 ⟨p.1.val / 2, by omega⟩
    else matrixA n k p.2 ⟨p.1.val / 2, by omega⟩ + n * (k + 1)
  have hf_even : ∀ (j : Fin (2 * k + 1)) (i : Fin n) (hj : j.val % 2 = 0),
      f (j, i) = matrixA n (k + 1) i ⟨j.val / 2, by omega⟩ := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hf_odd : ∀ (j : Fin (2 * k + 1)) (i : Fin n) (hj : j.val % 2 ≠ 0),
      f (j, i) = matrixA n k i ⟨j.val / 2, by omega⟩ + n * (k + 1) := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hf_bij : Set.BijOn f Set.univ
      (Set.Icc 1 (Fintype.card (Fin (2 * k + 1) × Fin n))) := by
    have hcard : Fintype.card (Fin (2 * k + 1) × Fin n) = (2 * k + 1) * n := by simp
    refine bijOn_Icc_of_injective hcard ?_ ?_
    · rintro ⟨j, i⟩
      by_cases hj : j.val % 2 = 0
      · rw [hf_even j i hj]
        have h1 := matrixA_one_le (n := n) (m := k + 1) i ⟨j.val / 2, by omega⟩
        have h2 := matrixA_le (n := n) (m := k + 1) i ⟨j.val / 2, by omega⟩
        have hm : n * (k + 1) ≤ (2 * k + 1) * n := by nlinarith only [hk, hn2]
        omega
      · rw [hf_odd j i hj]
        have h1 := matrixA_one_le (n := n) (m := k) i ⟨j.val / 2, by omega⟩
        have h2 := matrixA_le (n := n) (m := k) i ⟨j.val / 2, by omega⟩
        have hm : n * k + n * (k + 1) = (2 * k + 1) * n := by ring
        omega
    · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      change f (j₁, i₁) = f (j₂, i₂) at heq
      by_cases hj₁ : j₁.val % 2 = 0 <;> by_cases hj₂ : j₂.val % 2 = 0
      · rw [hf_even j₁ i₁ hj₁, hf_even j₂ i₂ hj₂] at heq
        have hinj := (matrixA_bijOn n (k + 1)).injOn
          (Set.mem_univ (i₁, ⟨j₁.val / 2, by omega⟩))
          (Set.mem_univ (i₂, ⟨j₂.val / 2, by omega⟩)) heq
        have hi : i₁ = i₂ := congrArg Prod.fst hinj
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hinj)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj hi
      · rw [hf_even j₁ i₁ hj₁, hf_odd j₂ i₂ hj₂] at heq
        have h1 := matrixA_le (n := n) (m := k + 1) i₁ ⟨j₁.val / 2, by omega⟩
        have h2 := matrixA_one_le (n := n) (m := k) i₂ ⟨j₂.val / 2, by omega⟩
        omega
      · rw [hf_odd j₁ i₁ hj₁, hf_even j₂ i₂ hj₂] at heq
        have h1 := matrixA_one_le (n := n) (m := k) i₁ ⟨j₁.val / 2, by omega⟩
        have h2 := matrixA_le (n := n) (m := k + 1) i₂ ⟨j₂.val / 2, by omega⟩
        omega
      · rw [hf_odd j₁ i₁ hj₁, hf_odd j₂ i₂ hj₂] at heq
        have heq' : matrixA n k i₁ ⟨j₁.val / 2, by omega⟩ =
            matrixA n k i₂ ⟨j₂.val / 2, by omega⟩ := Nat.add_right_cancel heq
        have hinj := (matrixA_bijOn n k).injOn
          (Set.mem_univ (i₁, ⟨j₁.val / 2, by omega⟩))
          (Set.mem_univ (i₂, ⟨j₂.val / 2, by omega⟩)) heq'
        have hi : i₁ = i₂ := congrArg Prod.fst hinj
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hinj)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj hi
  let cE : ℕ := n * (n * (k + 1) + 1) / 2
  let cO : ℕ := n * (n * k + 1) / 2 + n ^ 2 * (k + 1)
  have hcE_mul : 2 * cE = k * n ^ 2 + n ^ 2 + n := by
    dsimp [cE]
    rcases hne with ⟨t, rfl⟩
    have hdiv : 2 * ((t + t) * ((t + t) * (k + 1) + 1) / 2) =
        (t + t) * ((t + t) * (k + 1) + 1) := by
      have : (t + t) * ((t + t) * (k + 1) + 1) = 2 * (t * ((t + t) * (k + 1) + 1)) := by ring
      omega
    linarith only [hdiv, show (t + t) * ((t + t) * (k + 1) + 1) =
      k * (t + t) ^ 2 + (t + t) ^ 2 + (t + t) by ring]
  have hcO_mul : 2 * cO = 3 * (k * n ^ 2) + 2 * n ^ 2 + n := by
    dsimp [cO]
    rcases hne with ⟨t, rfl⟩
    have hdiv : 2 * ((t + t) * ((t + t) * k + 1) / 2) = (t + t) * ((t + t) * k + 1) := by
      have : (t + t) * ((t + t) * k + 1) = 2 * (t * ((t + t) * k + 1)) := by ring
      omega
    linarith only [hdiv, show (t + t) * ((t + t) * k + 1) + 2 * ((t + t) ^ 2 * (k + 1)) =
      3 * (k * (t + t) ^ 2) + 2 * (t + t) ^ 2 + (t + t) by ring]
  have hcol_even : ∀ (j : Fin (2 * k + 1)), j.val % 2 = 0 →
      ∑ i : Fin n, f (j, i) = cE := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) = ∑ i : Fin n, matrixA n (k + 1) i ⟨j.val / 2, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ hf_even j i hj
    rw [heq, matrixA_sum_col hne ⟨j.val / 2, by omega⟩]
  have hcol_odd : ∀ (j : Fin (2 * k + 1)), j.val % 2 ≠ 0 →
      ∑ i : Fin n, f (j, i) = cO := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) =
        (∑ i : Fin n, matrixA n k i ⟨j.val / 2, by omega⟩) + n * (n * (k + 1)) := by
      simp_rw [hf_odd j _ hj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [heq, matrixA_sum_col hne ⟨j.val / 2, by omega⟩]
    dsimp [cO]; ring
  let wEnd : ℕ := cO
  let wEven : ℕ := 2 * cO
  let wOdd : ℕ := 2 * cE
  have hw_val : ∀ (j : Fin (2 * k + 1)) (i : Fin n),
      ((pathGraph (2 * k + 1)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (j, i) =
        if j.val = 0 ∨ j.val + 1 = 2 * k + 1 then wEnd
        else if j.val % 2 = 0 then wEven else wOdd := fun j i ↦ by
    rw [neighborSum_pathGraph_lexProd_bot (by omega)]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, true_or, ↓reduceIte]
      exact hcol_odd _ (by dsimp; omega)
    · by_cases hm1 : j.val + 1 = 2 * k + 1
      · simp only [h0, hm1, ↓reduceDIte, or_true, ↓reduceIte]
        have hpar_pred : ((2 * k + 1 - 2 : ℕ) % 2) ≠ 0 := by omega
        exact hcol_odd _ hpar_pred
      · by_cases hpar : j.val % 2 = 0
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          have hp1 : (j.val - 1) % 2 ≠ 0 := by omega
          have hp2 : (j.val + 1) % 2 ≠ 0 := by omega
          rw [hcol_odd _ hp1, hcol_odd _ hp2]; dsimp [wEven]; ring
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          have hp1 : (j.val - 1) % 2 = 0 := by omega
          have hp2 : (j.val + 1) % 2 = 0 := by omega
          rw [hcol_even _ hp1, hcol_even _ hp2]; dsimp [wOdd]; ring
  have hord1 : wOdd < wEnd := by
    have hn2' : n < k * n ^ 2 := by nlinarith only [hk, hn2]
    have h2 : 2 * wOdd < 2 * wEnd := by
      dsimp [wOdd, wEnd]; linarith only [hcE_mul, hcO_mul, hn2']
    omega
  have hord2 : wEnd < wEven := by
    have hpos2 : 0 < 2 * wEnd := by
      have hkn : 0 < 3 * (k * n ^ 2) := by nlinarith only [hk, hn2]
      dsimp [wEnd]; omega
    dsimp [wEven]; omega
  have hproper :
      ((pathGraph (2 * k + 1)).lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f :=
    isProperNeighborSum_pathGraph_of_parity fun p q hp hq ↦ by
      rw [hw_val p.1 p.2, hw_val q.1 q.2]
      have hqnot : ¬ (q.1.val = 0 ∨ q.1.val + 1 = 2 * k + 1) := by omega
      simp only [hp, hqnot, ↓reduceIte, show q.1.val % 2 ≠ 0 by omega]
      split_ifs <;> omega
  have hlda : ((pathGraph (2 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, hproper⟩
  have hw_sub : ((pathGraph (2 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {wEnd, wEven, wOdd} := by
    rintro y hy
    obtain ⟨⟨j, i⟩, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    rw [hw_val j i]
    split_ifs <;> simp
  refine ⟨f, hlda, ncard_le_three_of_subset hw_sub, fun hm4 p heq ↦ ?_⟩
  have hk2 : 2 ≤ k := by omega
  have hSP : 2 * ((2 * k + 1) * n * ((2 * k + 1) * n + 1) / 2) =
      (2 * k + 1) * n * ((2 * k + 1) * n + 1) :=
    two_mul_div_two_mul_succ ((2 * k + 1) * n)
  have hSK : 2 * ((2 * k + 1) * n ^ 2 + n * (n + 1) / 2) =
      2 * (2 * k + 1) * n ^ 2 + n * (n + 1) := by
    have := two_mul_div_two_mul_succ n
    linarith only [this, show 2 * ((2 * k + 1) * n ^ 2) = 2 * (2 * k + 1) * n ^ 2 by ring]
  have h2eq : 2 * ((pathGraph (2 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p +
      (2 * (2 * k + 1) * n ^ 2 + n * (n + 1)) =
      (2 * k + 1) * n * ((2 * k + 1) * n + 1) := by omega
  have hw_le : ((pathGraph (2 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p ≤ wEven := by
    rw [hw_val p.1 p.2]
    split_ifs <;> omega
  have hge3 : 3 ≤ k →
      2 * wEven + (2 * (2 * k + 1) * n ^ 2 + n * (n + 1)) <
        (2 * k + 1) * n * ((2 * k + 1) * n + 1) := by
    intro hk3
    have hmn : (2 * k + 1) * n * ((2 * k + 1) * n + 1) =
        (4 * k ^ 2 + 4 * k + 1) * n ^ 2 + (2 * k + 1) * n := by ring
    have hskm : 2 * (2 * k + 1) * n ^ 2 + n * (n + 1) =
        4 * (k * n ^ 2) + 3 * n ^ 2 + n := by ring
    have hw2 : 2 * wEven = 6 * (k * n ^ 2) + 4 * n ^ 2 + 2 * n := by
      dsimp [wEven]; linarith only [hcO_mul]
    have hcoef : 10 * k + 7 < 4 * k ^ 2 + 4 * k + 1 := by nlinarith only [hk3]
    have hcmul : (10 * k + 7) * n ^ 2 < (4 * k ^ 2 + 4 * k + 1) * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hcoef (by nlinarith only [hn2])
    have hcmul' : 10 * (k * n ^ 2) + 7 * n ^ 2 < (4 * k ^ 2 + 4 * k + 1) * n ^ 2 := by
      linarith only [hcmul, show (10 * k + 7) * n ^ 2 = 10 * (k * n ^ 2) + 7 * n ^ 2 by ring]
    have hn3 : 3 * n ≤ (2 * k + 1) * n := Nat.mul_le_mul_right n (by omega)
    rw [hmn, hskm]
    linarith only [hw2, hcmul', hn3]
  rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
  · rw [hw_val p.1 p.2] at h2eq
    have hn_sq : n < n ^ 2 := by nlinarith only [hn2]
    have hmn5 : (2 * 2 + 1) * n * ((2 * 2 + 1) * n + 1) = 25 * n ^ 2 + 5 * n := by ring
    have hsk5 : 2 * (2 * 2 + 1) * n ^ 2 + n * (n + 1) = 11 * n ^ 2 + n := by ring
    have hcO5 : 2 * cO = 8 * n ^ 2 + n := by linarith only [hcO_mul]
    have hcE5 : 2 * cE = 3 * n ^ 2 + n := by linarith only [hcE_mul]
    rw [hmn5, hsk5] at h2eq
    split_ifs at h2eq
    · dsimp [wEnd] at h2eq; linarith only [h2eq, hcO5, hn_sq, hn2]
    · dsimp [wEven] at h2eq; linarith only [h2eq, hcO5, hn_sq]
    · dsimp [wOdd] at h2eq; linarith only [h2eq, hcE5, hn_sq, hn2]
  · have := hge3 hk3
    omega

private lemma pathcomposition1_even_witness {k n : ℕ} (hk : 2 ≤ k) (hn2 : 2 ≤ n) (hne : Even n) :
    ∃ f : Fin (2 * k) × Fin n → ℕ,
      ((pathGraph (2 * k)).lexProd
        (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f ∧
      (((pathGraph (2 * k)).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 4 ∧
      (4 ≤ 2 * k → ∀ p,
        ((pathGraph (2 * k)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p +
          (2 * k * n ^ 2 + n * (n + 1) / 2) ≠ 2 * k * n * (2 * k * n + 1) / 2) := by
  classical
  let f : Fin (2 * k) × Fin n → ℕ := fun p ↦
    if _hp : p.1.val % 2 = 0 then matrixA n k p.2 ⟨p.1.val / 2, by omega⟩
    else matrixA n k p.2 ⟨p.1.val / 2, by omega⟩ + n * k
  have hf_even : ∀ (j : Fin (2 * k)) (i : Fin n) (hj : j.val % 2 = 0),
      f (j, i) = matrixA n k i ⟨j.val / 2, by omega⟩ := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hf_odd : ∀ (j : Fin (2 * k)) (i : Fin n) (hj : j.val % 2 ≠ 0),
      f (j, i) = matrixA n k i ⟨j.val / 2, by omega⟩ + n * k := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (Fin (2 * k) × Fin n))) := by
    have hcard : Fintype.card (Fin (2 * k) × Fin n) = 2 * k * n := by simp
    refine bijOn_Icc_of_injective hcard ?_ ?_
    · rintro ⟨j, i⟩
      by_cases hj : j.val % 2 = 0
      · rw [hf_even j i hj]
        have h1 := matrixA_one_le (n := n) (m := k) i ⟨j.val / 2, by omega⟩
        have h2 := matrixA_le (n := n) (m := k) i ⟨j.val / 2, by omega⟩
        have hm : n * k ≤ 2 * k * n := by nlinarith only [hk, hn2]
        omega
      · rw [hf_odd j i hj]
        have h1 := matrixA_one_le (n := n) (m := k) i ⟨j.val / 2, by omega⟩
        have h2 := matrixA_le (n := n) (m := k) i ⟨j.val / 2, by omega⟩
        have hm : n * k + n * k = 2 * k * n := by ring
        omega
    · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      change f (j₁, i₁) = f (j₂, i₂) at heq
      by_cases hj₁ : j₁.val % 2 = 0 <;> by_cases hj₂ : j₂.val % 2 = 0
      · rw [hf_even j₁ i₁ hj₁, hf_even j₂ i₂ hj₂] at heq
        have hinj := (matrixA_bijOn n k).injOn
          (Set.mem_univ (i₁, ⟨j₁.val / 2, by omega⟩))
          (Set.mem_univ (i₂, ⟨j₂.val / 2, by omega⟩)) heq
        have hi : i₁ = i₂ := congrArg Prod.fst hinj
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hinj)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj hi
      · rw [hf_even j₁ i₁ hj₁, hf_odd j₂ i₂ hj₂] at heq
        have h1 := matrixA_le (n := n) (m := k) i₁ ⟨j₁.val / 2, by omega⟩
        have h2 := matrixA_one_le (n := n) (m := k) i₂ ⟨j₂.val / 2, by omega⟩
        omega
      · rw [hf_odd j₁ i₁ hj₁, hf_even j₂ i₂ hj₂] at heq
        have h1 := matrixA_one_le (n := n) (m := k) i₁ ⟨j₁.val / 2, by omega⟩
        have h2 := matrixA_le (n := n) (m := k) i₂ ⟨j₂.val / 2, by omega⟩
        omega
      · rw [hf_odd j₁ i₁ hj₁, hf_odd j₂ i₂ hj₂] at heq
        have heq' : matrixA n k i₁ ⟨j₁.val / 2, by omega⟩ =
            matrixA n k i₂ ⟨j₂.val / 2, by omega⟩ := Nat.add_right_cancel heq
        have hinj := (matrixA_bijOn n k).injOn
          (Set.mem_univ (i₁, ⟨j₁.val / 2, by omega⟩))
          (Set.mem_univ (i₂, ⟨j₂.val / 2, by omega⟩)) heq'
        have hi : i₁ = i₂ := congrArg Prod.fst hinj
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hinj)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj hi
  let cE : ℕ := n * (n * k + 1) / 2
  let cO : ℕ := cE + n ^ 2 * k
  have hcE_mul : 2 * cE = k * n ^ 2 + n := by
    dsimp [cE]
    rcases hne with ⟨t, rfl⟩
    have hdiv : 2 * ((t + t) * ((t + t) * k + 1) / 2) = (t + t) * ((t + t) * k + 1) := by
      have : (t + t) * ((t + t) * k + 1) = 2 * (t * ((t + t) * k + 1)) := by ring
      omega
    linarith only [hdiv, show (t + t) * ((t + t) * k + 1) = k * (t + t) ^ 2 + (t + t) by ring]
  have hcO_mul : 2 * cO = 3 * (k * n ^ 2) + n := by
    dsimp [cO]; linarith only [hcE_mul, show 2 * (n ^ 2 * k) = 2 * (k * n ^ 2) by ring]
  have hcol_even : ∀ (j : Fin (2 * k)), j.val % 2 = 0 → ∑ i : Fin n, f (j, i) = cE :=
    fun j hj ↦ by
      have heq : ∑ i : Fin n, f (j, i) = ∑ i : Fin n, matrixA n k i ⟨j.val / 2, by omega⟩ :=
        Finset.sum_congr rfl fun i _ ↦ hf_even j i hj
      rw [heq, matrixA_sum_col hne ⟨j.val / 2, by omega⟩]
  have hcol_odd : ∀ (j : Fin (2 * k)), j.val % 2 ≠ 0 → ∑ i : Fin n, f (j, i) = cO :=
    fun j hj ↦ by
      have heq : ∑ i : Fin n, f (j, i) =
          (∑ i : Fin n, matrixA n k i ⟨j.val / 2, by omega⟩) + n * (n * k) := by
        simp_rw [hf_odd j _ hj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [heq, matrixA_sum_col hne ⟨j.val / 2, by omega⟩]
      dsimp [cO]; ring
  let w0 : ℕ := cO
  let wLast : ℕ := cE
  let wEven : ℕ := 2 * cO
  let wOdd : ℕ := 2 * cE
  have hw_val : ∀ (j : Fin (2 * k)) (i : Fin n),
      ((pathGraph (2 * k)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (j, i) =
        if j.val = 0 then w0
        else if j.val + 1 = 2 * k then wLast
        else if j.val % 2 = 0 then wEven else wOdd := fun j i ↦ by
    rw [neighborSum_pathGraph_lexProd_bot (by omega)]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
      exact hcol_odd _ (by dsimp; omega)
    · by_cases hm1 : j.val + 1 = 2 * k
      · simp only [h0, hm1, ↓reduceDIte, ↓reduceIte]
        have hpar_pred : ((2 * k - 2 : ℕ) % 2) = 0 := by omega
        exact hcol_even _ hpar_pred
      · by_cases hpar : j.val % 2 = 0
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          have hp1 : (j.val - 1) % 2 ≠ 0 := by omega
          have hp2 : (j.val + 1) % 2 ≠ 0 := by omega
          rw [hcol_odd _ hp1, hcol_odd _ hp2]; dsimp [wEven]; ring
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          have hp1 : (j.val - 1) % 2 = 0 := by omega
          have hp2 : (j.val + 1) % 2 = 0 := by omega
          rw [hcol_even _ hp1, hcol_even _ hp2]; dsimp [wOdd]; ring
  have hpos_E : 0 < cE := by
    have hkn : 0 < k * n ^ 2 := by nlinarith only [hk, hn2]
    have : 0 < 2 * cE := by linarith only [hcE_mul, hkn]
    omega
  have hord_last_odd : wLast < wOdd := by dsimp [wLast, wOdd]; omega
  have hord_odd_0 : wOdd < w0 := by
    have hn2' : n < k * n ^ 2 := by nlinarith only [hk, hn2]
    have h2 : 2 * wOdd < 2 * w0 := by
      dsimp [wOdd, w0]; linarith only [hcE_mul, hcO_mul, hn2']
    omega
  have hord_0_even : w0 < wEven := by dsimp [w0, wEven]; omega
  have hproper :
      ((pathGraph (2 * k)).lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f :=
    isProperNeighborSum_pathGraph_of_parity fun p q hp hq ↦ by
      rw [hw_val p.1 p.2, hw_val q.1 q.2]
      have hq0 : q.1.val ≠ 0 := by omega
      have hp_last : p.1.val + 1 ≠ 2 * k := by omega
      simp only [hp, hq0, hp_last, ↓reduceIte, show q.1.val % 2 ≠ 0 by omega]
      split_ifs <;> omega
  have hlda : ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, hproper⟩
  have hw_sub : ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {w0, wLast, wEven, wOdd} := by
    rintro y hy
    obtain ⟨⟨j, i⟩, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    rw [hw_val j i]
    split_ifs <;> simp
  refine ⟨f, hlda, ncard_le_four_of_subset hw_sub, fun _ p heq ↦ ?_⟩
  have hSP : 2 * (2 * k * n * (2 * k * n + 1) / 2) = 2 * k * n * (2 * k * n + 1) :=
    two_mul_div_two_mul_succ (2 * k * n)
  have hSK : 2 * (2 * k * n ^ 2 + n * (n + 1) / 2) =
      4 * k * n ^ 2 + n * (n + 1) := by
    have := two_mul_div_two_mul_succ n
    linarith only [this, show 2 * (2 * k * n ^ 2) = 4 * k * n ^ 2 by ring]
  have h2eq : 2 * ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p +
      (4 * k * n ^ 2 + n * (n + 1)) = 2 * k * n * (2 * k * n + 1) := by omega
  have hw_le : ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p ≤ wEven := by
    rw [hw_val p.1 p.2]
    split_ifs <;> omega
  have hge3 : 3 ≤ k →
      2 * wEven + (4 * k * n ^ 2 + n * (n + 1)) < 2 * k * n * (2 * k * n + 1) := by
    intro hk3
    have hmn : 2 * k * n * (2 * k * n + 1) = 4 * k ^ 2 * n ^ 2 + 2 * k * n := by ring
    have hskm : 4 * k * n ^ 2 + n * (n + 1) = 4 * (k * n ^ 2) + n ^ 2 + n := by ring
    have hw2 : 2 * wEven = 6 * (k * n ^ 2) + 2 * n := by
      dsimp [wEven]; linarith only [hcO_mul]
    have hcoef : 10 * k + 1 < 4 * k ^ 2 := by nlinarith only [hk3]
    have hcmul : (10 * k + 1) * n ^ 2 < (4 * k ^ 2) * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right hcoef (by nlinarith only [hn2])
    have hcmul' : 10 * (k * n ^ 2) + n ^ 2 < 4 * k ^ 2 * n ^ 2 := by
      linarith only [hcmul,
        show (10 * k + 1) * n ^ 2 = 10 * (k * n ^ 2) + n ^ 2 by ring,
        show (4 * k ^ 2) * n ^ 2 = 4 * k ^ 2 * n ^ 2 by ring]
    have hn3 : 3 * n ≤ 2 * k * n := Nat.mul_le_mul_right n (by omega)
    rw [hmn, hskm]
    linarith only [hw2, hcmul', hn3]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk3
  · rw [hw_val p.1 p.2] at h2eq
    have hn_sq : n < 5 * n ^ 2 := by nlinarith only [hn2]
    have hn_pos : 0 < n ^ 2 := by nlinarith only [hn2]
    have hmn4 : 2 * 2 * n * (2 * 2 * n + 1) = 16 * n ^ 2 + 4 * n := by ring
    have hsk4 : 4 * 2 * n ^ 2 + n * (n + 1) = 9 * n ^ 2 + n := by ring
    have hcO4 : 2 * cO = 6 * n ^ 2 + n := by linarith only [hcO_mul]
    have hcE4 : 2 * cE = 2 * n ^ 2 + n := by linarith only [hcE_mul]
    rw [hmn4, hsk4] at h2eq
    split_ifs at h2eq
    · dsimp [w0] at h2eq; linarith only [h2eq, hcO4, hn_pos, hn2]
    · dsimp [wLast] at h2eq; linarith only [h2eq, hcE4, hn_pos, hn2]
    · dsimp [wEven] at h2eq; linarith only [h2eq, hcO4, hn_sq]
    · dsimp [wOdd] at h2eq; linarith only [h2eq, hcE4, hn_pos, hn2]
  · have := hge3 hk3
    omega

/-- **Upper bound for `P_m[K_n^c]` with even `n ≥ 2`** (`work1.tex:399-451`): for `m ≥ 3` and
even `n ≥ 2`,
`χ_{ld}(P_m[K_n^c]) ≤ 4` if `m` is even, and `≤ 3` if `m` is odd. -/
theorem pathcomposition1 {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n) (hne : Even n) :
    ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      if Even m then 4 else 3 := by
  by_cases hm_ev : Even m
  · obtain ⟨k, rfl⟩ := hm_ev
    have hk : 2 ≤ k := by omega
    have hm_eq : k + k = 2 * k := by omega
    rw [hm_eq]
    obtain ⟨f, hlda, hnc, _⟩ := pathcomposition1_even_witness hk hn hne
    have hev : Even (2 * k) := ⟨k, by ring⟩
    simp only [hev, ↓reduceIte]
    exact (localDistanceAntimagicChromaticNumber_le_of_labeling hlda).trans
      (Nat.cast_le.mpr hnc)
  · have hmo : Odd m := Nat.not_even_iff_odd.mp hm_ev
    obtain ⟨k, rfl⟩ := hmo
    have hk : 1 ≤ k := by omega
    obtain ⟨f, hlda, hnc, _⟩ := pathcomposition1_odd_witness hk hn hne
    have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
    simp only [hnot, ↓reduceIte]
    exact (localDistanceAntimagicChromaticNumber_le_of_labeling hlda).trans
      (Nat.cast_le.mpr hnc)

/-! ### 4. Odd `n ≥ 3`: `pathcomposition2` (`work1.tex:452-525`) -/

private lemma pathcomposition2_mod1_witness {k n : ℕ} (hk : 1 ≤ k) (hn3 : 3 ≤ n) (hno : Odd n) :
    ∃ f : Fin (4 * k + 1) × Fin n → ℕ,
      ((pathGraph (4 * k + 1)).lexProd
        (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f ∧
      (((pathGraph (4 * k + 1)).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 4 ∧
      (4 ≤ 4 * k + 1 → ∀ p,
        ((pathGraph (4 * k + 1)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p +
          ((4 * k + 1) * n ^ 2 + n * (n + 1) / 2) ≠
          (4 * k + 1) * n * ((4 * k + 1) * n + 1) / 2) := by
  classical
  obtain ⟨A, hA⟩ := Matrix.exists_isColumnMagicRectangle_of_odd hn3 hno
    (show 1 ≤ 2 * k + 1 by omega) ⟨k, rfl⟩
  let f : Fin (4 * k + 1) × Fin n → ℕ := fun p ↦
    if _hp : p.1.val % 2 = 0 then A p.2 ⟨p.1.val / 2, by omega⟩ + 2 * n * k
    else if _hp4 : p.1.val % 4 = 1 then matrixB n k p.2 ⟨p.1.val / 4, by omega⟩
    else matrixC n k p.2 ⟨p.1.val / 4, by omega⟩
  have hf_even : ∀ (j : Fin (4 * k + 1)) (i : Fin n) (hj : j.val % 2 = 0),
      f (j, i) = A i ⟨j.val / 2, by omega⟩ + 2 * n * k := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hf_mod1 : ∀ (j : Fin (4 * k + 1)) (i : Fin n) (hj : j.val % 4 = 1),
      f (j, i) = matrixB n k i ⟨j.val / 4, by omega⟩ := fun j i hj ↦ by
    dsimp [f]
    have h2 : j.val % 2 ≠ 0 := by omega
    simp only [h2, hj, ↓reduceDIte]
  have hf_mod3 : ∀ (j : Fin (4 * k + 1)) (i : Fin n) (hj : j.val % 4 = 3),
      f (j, i) = matrixC n k i ⟨j.val / 4, by omega⟩ := fun j i hj ↦ by
    dsimp [f]
    have h2 : j.val % 2 ≠ 0 := by omega
    have h1 : j.val % 4 ≠ 1 := by omega
    simp only [h2, h1, ↓reduceDIte]
  have hB_le : ∀ i t, matrixB n k i t ≤ 2 * k * n := fun i t ↦ by
    have := matrixB_le (n := n) (m := k) hn3 i t; linarith
  have hC_le : ∀ i t, matrixC n k i t ≤ 2 * k * n := fun i t ↦ by
    have := matrixC_le (n := n) (m := k) hn3 i t; linarith
  have hf_bij : Set.BijOn f Set.univ
      (Set.Icc 1 (Fintype.card (Fin (4 * k + 1) × Fin n))) := by
    have hcard : Fintype.card (Fin (4 * k + 1) × Fin n) = (4 * k + 1) * n := by simp
    refine bijOn_Icc_of_injective hcard ?_ ?_
    · rintro ⟨j, i⟩
      rcases (by omega : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨
          j.val % 4 = 2 ∨ j.val % 4 = 3) with h4 | h4 | h4 | h4
      · rw [hf_even j i (by omega)]
        have h1 := hA.one_le i ⟨j.val / 2, by omega⟩
        have h2 := hA.le_card i ⟨j.val / 2, by omega⟩
        simp only [Fintype.card_fin] at h2
        have hm : n * (2 * k + 1) + 2 * n * k = (4 * k + 1) * n := by ring
        omega
      · rw [hf_mod1 j i h4]
        have h1 := matrixB_one_le (n := n) (m := k) i ⟨j.val / 4, by omega⟩
        have h2 := hB_le i ⟨j.val / 4, by omega⟩
        have hm : 2 * k * n ≤ (4 * k + 1) * n := by nlinarith
        omega
      · rw [hf_even j i (by omega)]
        have h1 := hA.one_le i ⟨j.val / 2, by omega⟩
        have h2 := hA.le_card i ⟨j.val / 2, by omega⟩
        simp only [Fintype.card_fin] at h2
        have hm : n * (2 * k + 1) + 2 * n * k = (4 * k + 1) * n := by ring
        omega
      · rw [hf_mod3 j i h4]
        have h1 := matrixC_one_le (n := n) (m := k) i ⟨j.val / 4, by omega⟩
        have h2 := hC_le i ⟨j.val / 4, by omega⟩
        have hm : 2 * k * n ≤ (4 * k + 1) * n := by nlinarith
        omega
    · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      change f (j₁, i₁) = f (j₂, i₂) at heq
      have hBC := matrixBC_bijOn (n := n) (m := k) hn3
      by_cases hp₁ : j₁.val % 2 = 0 <;> by_cases hp₂ : j₂.val % 2 = 0
      · rw [hf_even j₁ i₁ hp₁, hf_even j₂ i₂ hp₂] at heq
        have hinj := hA.injective (a₁ := (i₁, ⟨j₁.val / 2, by omega⟩))
          (a₂ := (i₂, ⟨j₂.val / 2, by omega⟩)) (Nat.add_right_cancel heq)
        have hi : i₁ = i₂ := congrArg Prod.fst hinj
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hinj)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj hi
      · rw [hf_even j₁ i₁ hp₁] at heq
        have h1 := hA.one_le i₁ ⟨j₁.val / 2, by omega⟩
        rcases (by omega : j₂.val % 4 = 1 ∨ j₂.val % 4 = 3) with h4 | h4
        · rw [hf_mod1 j₂ i₂ h4] at heq; have h2 := hB_le i₂ ⟨j₂.val / 4, by omega⟩; nlinarith
        · rw [hf_mod3 j₂ i₂ h4] at heq; have h2 := hC_le i₂ ⟨j₂.val / 4, by omega⟩; nlinarith
      · rw [hf_even j₂ i₂ hp₂] at heq
        have h1 := hA.one_le i₂ ⟨j₂.val / 2, by omega⟩
        rcases (by omega : j₁.val % 4 = 1 ∨ j₁.val % 4 = 3) with h4 | h4
        · rw [hf_mod1 j₁ i₁ h4] at heq; have h2 := hB_le i₁ ⟨j₁.val / 4, by omega⟩; nlinarith
        · rw [hf_mod3 j₁ i₁ h4] at heq; have h2 := hC_le i₁ ⟨j₁.val / 4, by omega⟩; nlinarith
      · rcases (by omega : j₁.val % 4 = 1 ∨ j₁.val % 4 = 3) with h1 | h1 <;>
          rcases (by omega : j₂.val % 4 = 1 ∨ j₂.val % 4 = 3) with h2 | h2
        · rw [hf_mod1 j₁ i₁ h1, hf_mod1 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inl (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inl (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          have hpair := Sum.inl.inj (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq')
          have hi : i₁ = i₂ := congrArg Prod.fst hpair
          have hdiv : j₁.val / 4 = j₂.val / 4 := Fin.ext_iff.mp (congrArg Prod.snd hpair)
          have hj : j₁ = j₂ := Fin.ext (by omega)
          exact Prod.ext hj hi
        · rw [hf_mod1 j₁ i₁ h1, hf_mod3 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inl (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inr (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          exact absurd (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq') (by simp)
        · rw [hf_mod3 j₁ i₁ h1, hf_mod1 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inr (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inl (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          exact absurd (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq') (by simp)
        · rw [hf_mod3 j₁ i₁ h1, hf_mod3 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inr (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                  (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                  (Sum.inr (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          have hpair := Sum.inr.inj (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq')
          have hi : i₁ = i₂ := congrArg Prod.fst hpair
          have hdiv : j₁.val / 4 = j₂.val / 4 := Fin.ext_iff.mp (congrArg Prod.snd hpair)
          have hj : j₁ = j₂ := Fin.ext (by omega)
          exact Prod.ext hj hi
  let sa : ℕ := n * (n * (2 * k + 1) + 1) / 2 + 2 * n ^ 2 * k
  let sb : ℕ := k * n ^ 2 - 4 * k + 2
  let sc : ℕ := k * n ^ 2 + 4 * k + n - 2
  have hsa_mul : 2 * sa = (6 * k + 1) * n ^ 2 + n := by
    have hsum2 : 2 * (n * (n * (2 * k + 1) + 1) / 2) = n * (n * (2 * k + 1) + 1) := by
      have h2 := hA.two_mul_sum_col ⟨0, by omega⟩
      have h1 := hA.sum_col ⟨0, by omega⟩
      simp only [Fintype.card_fin] at h1 h2
      omega
    dsimp [sa]
    linarith [show n * (n * (2 * k + 1) + 1) + 2 * (2 * n ^ 2 * k) =
      (6 * k + 1) * n ^ 2 + n by ring]
  have hcol_even : ∀ (j : Fin (4 * k + 1)), j.val % 2 = 0 →
      ∑ i : Fin n, f (j, i) = sa := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) =
        (∑ i : Fin n, A i ⟨j.val / 2, by omega⟩) + n * (2 * n * k) := by
      simp_rw [hf_even j _ hj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hAcol := hA.sum_col ⟨j.val / 2, by omega⟩
    simp only [Fintype.card_fin] at hAcol
    rw [heq, hAcol]
    dsimp [sa]; ring
  have hcol_mod1 : ∀ (j : Fin (4 * k + 1)), j.val % 4 = 1 →
      ∑ i : Fin n, f (j, i) = sb := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) = ∑ i : Fin n, matrixB n k i ⟨j.val / 4, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ hf_mod1 j i hj
    rw [heq, matrixB_sum_col hn3 hno hk ⟨j.val / 4, by omega⟩]
  have hcol_mod3 : ∀ (j : Fin (4 * k + 1)), j.val % 4 = 3 →
      ∑ i : Fin n, f (j, i) = sc := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) = ∑ i : Fin n, matrixC n k i ⟨j.val / 4, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ hf_mod3 j i hj
    rw [heq, matrixC_sum_col hn3 hno hk ⟨j.val / 4, by omega⟩]
  have h4k_le : 4 * k ≤ k * n ^ 2 := by
    have : 9 ≤ n ^ 2 := by nlinarith
    nlinarith
  have hsbc : sb + sc = 2 * k * n ^ 2 + n := by
    have h2 : 2 ≤ k * n ^ 2 + 4 * k + n := by nlinarith
    dsimp [sb, sc]; zify [h4k_le, h2]; ring
  let wB := sb
  let wC := sc
  let wMidE := sb + sc
  let wMidO := 2 * sa
  have hw_val : ∀ (j : Fin (4 * k + 1)) (i : Fin n),
      ((pathGraph (4 * k + 1)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (j, i) =
        if j.val = 0 then wB
        else if j.val + 1 = 4 * k + 1 then wC
        else if j.val % 2 = 0 then wMidE else wMidO := fun j i ↦ by
    rw [neighborSum_pathGraph_lexProd_bot (by omega)]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
      exact hcol_mod1 _ (by simp)
    · by_cases hm1 : j.val + 1 = 4 * k + 1
      · simp only [h0, hm1, ↓reduceDIte, ↓reduceIte]
        have hpar3 : ((4 * k + 1 - 2 : ℕ) % 4) = 3 := by omega
        exact hcol_mod3 _ hpar3
      · by_cases hpar : j.val % 2 = 0
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          rcases (by omega : j.val % 4 = 0 ∨ j.val % 4 = 2) with h4 | h4
          · have h1 : (j.val - 1) % 4 = 3 := by omega
            have h2 : (j.val + 1) % 4 = 1 := by omega
            rw [hcol_mod3 _ h1, hcol_mod1 _ h2]; dsimp [wMidE]; ring
          · have h1 : (j.val - 1) % 4 = 1 := by omega
            have h2 : (j.val + 1) % 4 = 3 := by omega
            rw [hcol_mod1 _ h1, hcol_mod3 _ h2]
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          have h1 : (j.val - 1) % 2 = 0 := by omega
          have h2 : (j.val + 1) % 2 = 0 := by omega
          rw [hcol_even _ h1, hcol_even _ h2]; dsimp [wMidO]; ring
  have hB_pos : 0 < wB := by dsimp [wB, sb]; omega
  have hC_pos : 0 < wC := by dsimp [wC, sc]; omega
  have hB_lt_C : wB < wC := by dsimp [wB, wC, sb, sc]; omega
  have hC_lt_midE : wC < wMidE := by dsimp [wC, wMidE]; omega
  have hmidE_lt_midO : wMidE < wMidO := by
    have h2 : 2 * wMidE < 2 * wMidO := by dsimp [wMidE, wMidO]; nlinarith
    omega
  have hproper :
      ((pathGraph (4 * k + 1)).lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f :=
    isProperNeighborSum_pathGraph_of_parity fun p q hp hq ↦ by
      rw [hw_val p.1 p.2, hw_val q.1 q.2]
      have hq0 : q.1.val ≠ 0 := by omega
      have hqm : q.1.val + 1 ≠ 4 * k + 1 := by omega
      simp only [hq0, hqm, show q.1.val % 2 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> omega
  have hlda : ((pathGraph (4 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, hproper⟩
  have hw_sub : ((pathGraph (4 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {wB, wC, wMidE, wMidO} := by
    rintro y hy
    obtain ⟨⟨j, i⟩, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    rw [hw_val j i]
    split_ifs <;> simp
  refine ⟨f, hlda, ncard_le_four_of_subset hw_sub, fun _ p heq ↦ ?_⟩
  have hSP : 2 * ((4 * k + 1) * n * ((4 * k + 1) * n + 1) / 2) =
      (4 * k + 1) * n * ((4 * k + 1) * n + 1) :=
    two_mul_div_two_mul_succ ((4 * k + 1) * n)
  have hSK : 2 * ((4 * k + 1) * n ^ 2 + n * (n + 1) / 2) =
      2 * (4 * k + 1) * n ^ 2 + n * (n + 1) := by
    have := two_mul_div_two_mul_succ n
    linarith [show 2 * ((4 * k + 1) * n ^ 2) = 2 * (4 * k + 1) * n ^ 2 by ring]
  have h2eq : 2 * ((pathGraph (4 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p +
      (2 * (4 * k + 1) * n ^ 2 + n * (n + 1)) =
      (4 * k + 1) * n * ((4 * k + 1) * n + 1) := by omega
  have hmn : (4 * k + 1) * n * ((4 * k + 1) * n + 1) =
      (16 * k ^ 2 + 8 * k + 1) * n ^ 2 + (4 * k + 1) * n := by ring
  have hskm : 2 * (4 * k + 1) * n ^ 2 + n * (n + 1) = (8 * k + 3) * n ^ 2 + n := by ring
  have h4k_sq : 20 * k + 5 ≤ 16 * k ^ 2 + 8 * k + 1 := by nlinarith
  have h4kmul : (20 * k + 5) * n ^ 2 ≤ (16 * k ^ 2 + 8 * k + 1) * n ^ 2 :=
    Nat.mul_le_mul_right _ h4k_sq
  have hn3' : 3 * n < (4 * k + 1) * n := by nlinarith
  have hw_le : ((pathGraph (4 * k + 1)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p ≤ wMidO := by
    rw [hw_val p.1 p.2]
    split_ifs <;> omega
  have hw_lt : 2 * wMidO + ((8 * k + 3) * n ^ 2 + n) <
      (16 * k ^ 2 + 8 * k + 1) * n ^ 2 + (4 * k + 1) * n := by
    have hsum : 2 * wMidO + ((8 * k + 3) * n ^ 2 + n) =
        (20 * k + 5) * n ^ 2 + 3 * n := by dsimp [wMidO]; linarith
    linarith
  rw [hmn, hskm] at h2eq
  omega

private lemma pathcomposition2_mod3_witness {k n : ℕ} (hn3 : 3 ≤ n) (hno : Odd n) :
    ∃ f : Fin (4 * k + 3) × Fin n → ℕ,
      ((pathGraph (4 * k + 3)).lexProd
        (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f ∧
      (((pathGraph (4 * k + 3)).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 3 ∧
      (4 ≤ 4 * k + 3 → ∀ p,
        ((pathGraph (4 * k + 3)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p +
          ((4 * k + 3) * n ^ 2 + n * (n + 1) / 2) ≠
          (4 * k + 3) * n * ((4 * k + 3) * n + 1) / 2) := by
  classical
  obtain ⟨A, hA⟩ := Matrix.exists_isColumnMagicRectangle_of_odd hn3 hno
    (show 1 ≤ 2 * k + 1 by omega) ⟨k, rfl⟩
  let f : Fin (4 * k + 3) × Fin n → ℕ := fun p ↦
    if _hp : p.1.val % 2 = 1 then A p.2 ⟨p.1.val / 2, by omega⟩ + 2 * n * (k + 1)
    else if _hp4 : p.1.val % 4 = 0 then matrixB n (k + 1) p.2 ⟨p.1.val / 4, by omega⟩
    else matrixC n (k + 1) p.2 ⟨p.1.val / 4, by omega⟩
  have hf_odd : ∀ (j : Fin (4 * k + 3)) (i : Fin n) (hj : j.val % 2 = 1),
      f (j, i) = A i ⟨j.val / 2, by omega⟩ + 2 * n * (k + 1) := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hf_mod0 : ∀ (j : Fin (4 * k + 3)) (i : Fin n) (hj : j.val % 4 = 0),
      f (j, i) = matrixB n (k + 1) i ⟨j.val / 4, by omega⟩ := fun j i hj ↦ by
    dsimp [f]
    have h2 : j.val % 2 ≠ 1 := by omega
    simp only [h2, hj, ↓reduceDIte]
  have hf_mod2 : ∀ (j : Fin (4 * k + 3)) (i : Fin n) (hj : j.val % 4 = 2),
      f (j, i) = matrixC n (k + 1) i ⟨j.val / 4, by omega⟩ := fun j i hj ↦ by
    dsimp [f]
    have h2 : j.val % 2 ≠ 1 := by omega
    have h0 : j.val % 4 ≠ 0 := by omega
    simp only [h2, h0, ↓reduceDIte]
  have hB_le : ∀ i t, matrixB n (k + 1) i t ≤ 2 * (k + 1) * n := fun i t ↦ by
    have := matrixB_le (n := n) (m := k + 1) hn3 i t; linarith
  have hC_le : ∀ i t, matrixC n (k + 1) i t ≤ 2 * (k + 1) * n := fun i t ↦ by
    have := matrixC_le (n := n) (m := k + 1) hn3 i t; linarith
  have hf_bij : Set.BijOn f Set.univ
      (Set.Icc 1 (Fintype.card (Fin (4 * k + 3) × Fin n))) := by
    have hcard : Fintype.card (Fin (4 * k + 3) × Fin n) = (4 * k + 3) * n := by simp
    refine bijOn_Icc_of_injective hcard ?_ ?_
    · rintro ⟨j, i⟩
      rcases (by omega : j.val % 4 = 0 ∨ j.val % 4 = 1 ∨
          j.val % 4 = 2 ∨ j.val % 4 = 3) with h4 | h4 | h4 | h4
      · rw [hf_mod0 j i h4]
        have h1 := matrixB_one_le (n := n) (m := k + 1) i ⟨j.val / 4, by omega⟩
        have h2 := hB_le i ⟨j.val / 4, by omega⟩
        have hm : 2 * (k + 1) * n ≤ (4 * k + 3) * n := by nlinarith
        omega
      · rw [hf_odd j i (by omega)]
        have h1 := hA.one_le i ⟨j.val / 2, by omega⟩
        have h2 := hA.le_card i ⟨j.val / 2, by omega⟩
        simp only [Fintype.card_fin] at h2
        have hm : n * (2 * k + 1) + 2 * n * (k + 1) = (4 * k + 3) * n := by ring
        omega
      · rw [hf_mod2 j i h4]
        have h1 := matrixC_one_le (n := n) (m := k + 1) i ⟨j.val / 4, by omega⟩
        have h2 := hC_le i ⟨j.val / 4, by omega⟩
        have hm : 2 * (k + 1) * n ≤ (4 * k + 3) * n := by nlinarith
        omega
      · rw [hf_odd j i (by omega)]
        have h1 := hA.one_le i ⟨j.val / 2, by omega⟩
        have h2 := hA.le_card i ⟨j.val / 2, by omega⟩
        simp only [Fintype.card_fin] at h2
        have hm : n * (2 * k + 1) + 2 * n * (k + 1) = (4 * k + 3) * n := by ring
        omega
    · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      change f (j₁, i₁) = f (j₂, i₂) at heq
      have hBC := matrixBC_bijOn (n := n) (m := k + 1) hn3
      by_cases hp₁ : j₁.val % 2 = 1 <;> by_cases hp₂ : j₂.val % 2 = 1
      · rw [hf_odd j₁ i₁ hp₁, hf_odd j₂ i₂ hp₂] at heq
        have hinj := hA.injective (a₁ := (i₁, ⟨j₁.val / 2, by omega⟩))
          (a₂ := (i₂, ⟨j₂.val / 2, by omega⟩)) (Nat.add_right_cancel heq)
        have hi : i₁ = i₂ := congrArg Prod.fst hinj
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hinj)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj hi
      · rw [hf_odd j₁ i₁ hp₁] at heq
        have h1 := hA.one_le i₁ ⟨j₁.val / 2, by omega⟩
        rcases (by omega : j₂.val % 4 = 0 ∨ j₂.val % 4 = 2) with h4 | h4
        · rw [hf_mod0 j₂ i₂ h4] at heq; have h2 := hB_le i₂ ⟨j₂.val / 4, by omega⟩; nlinarith
        · rw [hf_mod2 j₂ i₂ h4] at heq; have h2 := hC_le i₂ ⟨j₂.val / 4, by omega⟩; nlinarith
      · rw [hf_odd j₂ i₂ hp₂] at heq
        have h1 := hA.one_le i₂ ⟨j₂.val / 2, by omega⟩
        rcases (by omega : j₁.val % 4 = 0 ∨ j₁.val % 4 = 2) with h4 | h4
        · rw [hf_mod0 j₁ i₁ h4] at heq; have h2 := hB_le i₁ ⟨j₁.val / 4, by omega⟩; nlinarith
        · rw [hf_mod2 j₁ i₁ h4] at heq; have h2 := hC_le i₁ ⟨j₁.val / 4, by omega⟩; nlinarith
      · rcases (by omega : j₁.val % 4 = 0 ∨ j₁.val % 4 = 2) with h1 | h1 <;>
          rcases (by omega : j₂.val % 4 = 0 ∨ j₂.val % 4 = 2) with h2 | h2
        · rw [hf_mod0 j₁ i₁ h1, hf_mod0 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inl (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inl (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          have hpair := Sum.inl.inj (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq')
          have hi : i₁ = i₂ := congrArg Prod.fst hpair
          have hdiv : j₁.val / 4 = j₂.val / 4 := Fin.ext_iff.mp (congrArg Prod.snd hpair)
          have hj : j₁ = j₂ := Fin.ext (by omega)
          exact Prod.ext hj hi
        · rw [hf_mod0 j₁ i₁ h1, hf_mod2 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inl (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inr (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          exact absurd (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq') (by simp)
        · rw [hf_mod2 j₁ i₁ h1, hf_mod0 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inr (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inl (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          exact absurd (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq') (by simp)
        · rw [hf_mod2 j₁ i₁ h1, hf_mod2 j₂ i₂ h2] at heq
          have heq' :
              Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inr (i₁, ⟨j₁.val / 4, by omega⟩)) =
                Sum.elim (fun p : Fin n × Fin (k + 1) ↦ matrixB n (k + 1) p.1 p.2)
                  (fun p : Fin n × Fin (k + 1) ↦ matrixC n (k + 1) p.1 p.2)
                  (Sum.inr (i₂, ⟨j₂.val / 4, by omega⟩)) := heq
          have hpair := Sum.inr.inj (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq')
          have hi : i₁ = i₂ := congrArg Prod.fst hpair
          have hdiv : j₁.val / 4 = j₂.val / 4 := Fin.ext_iff.mp (congrArg Prod.snd hpair)
          have hj : j₁ = j₂ := Fin.ext (by omega)
          exact Prod.ext hj hi
  let sa : ℕ := n * (n * (2 * k + 1) + 1) / 2 + 2 * n ^ 2 * (k + 1)
  let sb : ℕ := (k + 1) * n ^ 2 - 4 * (k + 1) + 2
  let sc : ℕ := (k + 1) * n ^ 2 + 4 * (k + 1) + n - 2
  have hsa_mul : 2 * sa = (6 * k + 5) * n ^ 2 + n := by
    have hsum2 : 2 * (n * (n * (2 * k + 1) + 1) / 2) = n * (n * (2 * k + 1) + 1) := by
      have h2 := hA.two_mul_sum_col ⟨0, by omega⟩
      have h1 := hA.sum_col ⟨0, by omega⟩
      simp only [Fintype.card_fin] at h1 h2
      omega
    dsimp [sa]
    linarith [show n * (n * (2 * k + 1) + 1) + 2 * (2 * n ^ 2 * (k + 1)) =
      (6 * k + 5) * n ^ 2 + n by ring]
  have hcol_odd : ∀ (j : Fin (4 * k + 3)), j.val % 2 = 1 →
      ∑ i : Fin n, f (j, i) = sa := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) =
        (∑ i : Fin n, A i ⟨j.val / 2, by omega⟩) + n * (2 * n * (k + 1)) := by
      simp_rw [hf_odd j _ hj, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hAcol := hA.sum_col ⟨j.val / 2, by omega⟩
    simp only [Fintype.card_fin] at hAcol
    rw [heq, hAcol]
    dsimp [sa]; ring
  have hcol_mod0 : ∀ (j : Fin (4 * k + 3)), j.val % 4 = 0 →
      ∑ i : Fin n, f (j, i) = sb := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) =
        ∑ i : Fin n, matrixB n (k + 1) i ⟨j.val / 4, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ hf_mod0 j i hj
    rw [heq, matrixB_sum_col hn3 hno (Nat.succ_pos k) ⟨j.val / 4, by omega⟩]
  have hcol_mod2 : ∀ (j : Fin (4 * k + 3)), j.val % 4 = 2 →
      ∑ i : Fin n, f (j, i) = sc := fun j hj ↦ by
    have heq : ∑ i : Fin n, f (j, i) =
        ∑ i : Fin n, matrixC n (k + 1) i ⟨j.val / 4, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ hf_mod2 j i hj
    rw [heq, matrixC_sum_col hn3 hno (Nat.succ_pos k) ⟨j.val / 4, by omega⟩]
  have h4k_le : 4 * (k + 1) ≤ (k + 1) * n ^ 2 := by
    have : 9 ≤ n ^ 2 := by nlinarith
    nlinarith
  have hsbc : sb + sc = (2 * k + 2) * n ^ 2 + n := by
    have h2 : 2 ≤ (k + 1) * n ^ 2 + 4 * (k + 1) + n := by nlinarith
    dsimp [sb, sc]; zify [h4k_le, h2]; ring
  let wEnd := sa
  let wEven := 2 * sa
  let wOdd := sb + sc
  have hw_val : ∀ (j : Fin (4 * k + 3)) (i : Fin n),
      ((pathGraph (4 * k + 3)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (j, i) =
        if j.val = 0 ∨ j.val + 1 = 4 * k + 3 then wEnd
        else if j.val % 2 = 0 then wEven else wOdd := fun j i ↦ by
    rw [neighborSum_pathGraph_lexProd_bot (by omega)]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, true_or, ↓reduceIte]
      exact hcol_odd _ (by simp)
    · by_cases hm1 : j.val + 1 = 4 * k + 3
      · simp only [h0, hm1, ↓reduceDIte, or_true, ↓reduceIte]
        have hpar_pred : ((4 * k + 3 - 2 : ℕ) % 2) = 1 := by omega
        exact hcol_odd _ hpar_pred
      · by_cases hpar : j.val % 2 = 0
        · simp only [h0, hm1, hpar, false_or, ↓reduceDIte, ↓reduceIte]
          have h1 : (j.val - 1) % 2 = 1 := by omega
          have h2 : (j.val + 1) % 2 = 1 := by omega
          rw [hcol_odd _ h1, hcol_odd _ h2]; dsimp [wEven]; ring
        · simp only [h0, hm1, hpar, false_or, ↓reduceDIte, ↓reduceIte]
          rcases (by omega : j.val % 4 = 1 ∨ j.val % 4 = 3) with h4 | h4
          · have h1 : (j.val - 1) % 4 = 0 := by omega
            have h2 : (j.val + 1) % 4 = 2 := by omega
            rw [hcol_mod0 _ h1, hcol_mod2 _ h2]
          · have h1 : (j.val - 1) % 4 = 2 := by omega
            have h2 : (j.val + 1) % 4 = 0 := by omega
            rw [hcol_mod2 _ h1, hcol_mod0 _ h2]; dsimp [wOdd]; ring
  have hodd_lt_end : wOdd < wEnd := by
    have h2 : 2 * wOdd < 2 * wEnd := by
      have : 2 * ((2 * k + 2) * n ^ 2 + n) < (6 * k + 5) * n ^ 2 + n := by nlinarith
      dsimp [wOdd, wEnd]; linarith
    omega
  have hend_lt_even : wEnd < wEven := by
    have hpos2 : 0 < 2 * wEnd := by dsimp [wEnd]; nlinarith
    dsimp [wEven]; omega
  have hproper :
      ((pathGraph (4 * k + 3)).lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f :=
    isProperNeighborSum_pathGraph_of_parity fun p q hp hq ↦ by
      rw [hw_val p.1 p.2, hw_val q.1 q.2]
      have hqnot : ¬ (q.1.val = 0 ∨ q.1.val + 1 = 4 * k + 3) := by omega
      simp only [hp, hqnot, show q.1.val % 2 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> omega
  have hlda : ((pathGraph (4 * k + 3)).lexProd
      (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, hproper⟩
  have hw_sub : ((pathGraph (4 * k + 3)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {wEnd, wEven, wOdd} := by
    rintro y hy
    obtain ⟨⟨j, i⟩, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    rw [hw_val j i]
    split_ifs <;> simp
  refine ⟨f, hlda, ncard_le_three_of_subset hw_sub, fun hm4 p heq ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hSP : 2 * ((4 * k + 3) * n * ((4 * k + 3) * n + 1) / 2) =
      (4 * k + 3) * n * ((4 * k + 3) * n + 1) :=
    two_mul_div_two_mul_succ ((4 * k + 3) * n)
  have hSK : 2 * ((4 * k + 3) * n ^ 2 + n * (n + 1) / 2) =
      2 * (4 * k + 3) * n ^ 2 + n * (n + 1) := by
    have := two_mul_div_two_mul_succ n
    linarith [show 2 * ((4 * k + 3) * n ^ 2) = 2 * (4 * k + 3) * n ^ 2 by ring]
  have h2eq : 2 * ((pathGraph (4 * k + 3)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p +
      (2 * (4 * k + 3) * n ^ 2 + n * (n + 1)) =
      (4 * k + 3) * n * ((4 * k + 3) * n + 1) := by omega
  have hmn : (4 * k + 3) * n * ((4 * k + 3) * n + 1) =
      (16 * k ^ 2 + 24 * k + 9) * n ^ 2 + (4 * k + 3) * n := by ring
  have hskm : 2 * (4 * k + 3) * n ^ 2 + n * (n + 1) = (8 * k + 7) * n ^ 2 + n := by ring
  have h4k_sq : 20 * k + 17 ≤ 16 * k ^ 2 + 24 * k + 9 := by nlinarith
  have h4kmul : (20 * k + 17) * n ^ 2 ≤ (16 * k ^ 2 + 24 * k + 9) * n ^ 2 :=
    Nat.mul_le_mul_right _ h4k_sq
  have hn3' : 3 * n < (4 * k + 3) * n := by nlinarith
  have hw_le : ((pathGraph (4 * k + 3)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p ≤ wEven := by
    rw [hw_val p.1 p.2]
    split_ifs <;> omega
  have hw_lt : 2 * wEven + ((8 * k + 7) * n ^ 2 + n) <
      (16 * k ^ 2 + 24 * k + 9) * n ^ 2 + (4 * k + 3) * n := by
    have hsum : 2 * wEven + ((8 * k + 7) * n ^ 2 + n) =
        (20 * k + 17) * n ^ 2 + 3 * n := by dsimp [wEven]; linarith
    linarith
  rw [hmn, hskm] at h2eq
  omega

private lemma pathcomposition2_even_witness {k n : ℕ} (hk : 2 ≤ k) (hn3 : 3 ≤ n) (hno : Odd n) :
    ∃ f : Fin (2 * k) × Fin n → ℕ,
      ((pathGraph (2 * k)).lexProd
        (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f ∧
      (((pathGraph (2 * k)).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 4 ∧
      (4 ≤ 2 * k → ∀ p,
        ((pathGraph (2 * k)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p +
          (2 * k * n ^ 2 + n * (n + 1) / 2) ≠ 2 * k * n * (2 * k * n + 1) / 2) := by
  classical
  let f : Fin (2 * k) × Fin n → ℕ := fun p ↦
    if _hp : p.1.val % 2 = 0 then matrixB n k p.2 ⟨p.1.val / 2, by omega⟩
    else matrixC n k p.2 ⟨p.1.val / 2, by omega⟩
  have hf_even : ∀ (j : Fin (2 * k)) (i : Fin n) (hj : j.val % 2 = 0),
      f (j, i) = matrixB n k i ⟨j.val / 2, by omega⟩ := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hf_odd : ∀ (j : Fin (2 * k)) (i : Fin n) (hj : j.val % 2 ≠ 0),
      f (j, i) = matrixC n k i ⟨j.val / 2, by omega⟩ := fun j i hj ↦ by
    dsimp [f]; simp only [hj, ↓reduceDIte]
  have hBC := matrixBC_bijOn (n := n) (m := k) hn3
  have hf_bij : Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card (Fin (2 * k) × Fin n))) := by
    have hcard : Fintype.card (Fin (2 * k) × Fin n) = 2 * k * n := by simp
    refine bijOn_Icc_of_injective hcard ?_ ?_
    · rintro ⟨j, i⟩
      by_cases hj : j.val % 2 = 0
      · rw [hf_even j i hj]
        exact ⟨matrixB_one_le i _, matrixB_le hn3 i _⟩
      · rw [hf_odd j i hj]
        exact ⟨matrixC_one_le i _, matrixC_le hn3 i _⟩
    · rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
      change f (j₁, i₁) = f (j₂, i₂) at heq
      by_cases hj₁ : j₁.val % 2 = 0 <;> by_cases hj₂ : j₂.val % 2 = 0
      · rw [hf_even j₁ i₁ hj₁, hf_even j₂ i₂ hj₂] at heq
        have heq' :
            Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inl (i₁, ⟨j₁.val / 2, by omega⟩)) =
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inl (i₂, ⟨j₂.val / 2, by omega⟩)) := heq
        have hpair := Sum.inl.inj (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq')
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hpair)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj (congrArg Prod.fst hpair)
      · rw [hf_even j₁ i₁ hj₁, hf_odd j₂ i₂ hj₂] at heq
        have heq' :
            Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inl (i₁, ⟨j₁.val / 2, by omega⟩)) =
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inr (i₂, ⟨j₂.val / 2, by omega⟩)) := heq
        exact absurd (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq') (by simp)
      · rw [hf_odd j₁ i₁ hj₁, hf_even j₂ i₂ hj₂] at heq
        have heq' :
            Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inr (i₁, ⟨j₁.val / 2, by omega⟩)) =
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inl (i₂, ⟨j₂.val / 2, by omega⟩)) := heq
        exact absurd (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq') (by simp)
      · rw [hf_odd j₁ i₁ hj₁, hf_odd j₂ i₂ hj₂] at heq
        have heq' :
            Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inr (i₁, ⟨j₁.val / 2, by omega⟩)) =
              Sum.elim (fun p : Fin n × Fin k ↦ matrixB n k p.1 p.2)
                (fun p : Fin n × Fin k ↦ matrixC n k p.1 p.2)
                (Sum.inr (i₂, ⟨j₂.val / 2, by omega⟩)) := heq
        have hpair := Sum.inr.inj (hBC.injOn (Set.mem_univ _) (Set.mem_univ _) heq')
        have hdiv : j₁.val / 2 = j₂.val / 2 := Fin.ext_iff.mp (congrArg Prod.snd hpair)
        have hj : j₁ = j₂ := Fin.ext (by omega)
        exact Prod.ext hj (congrArg Prod.fst hpair)
  let sb : ℕ := k * n ^ 2 - 4 * k + 2
  let sc : ℕ := k * n ^ 2 + 4 * k + n - 2
  have h4k_le : 4 * k ≤ k * n ^ 2 := by
    have : 9 ≤ n ^ 2 := by nlinarith only [hn3]
    nlinarith only [this, hk]
  have hcol_even : ∀ (j : Fin (2 * k)), j.val % 2 = 0 → ∑ i : Fin n, f (j, i) = sb :=
    fun j hj ↦ by
      have heq : ∑ i : Fin n, f (j, i) = ∑ i : Fin n, matrixB n k i ⟨j.val / 2, by omega⟩ :=
        Finset.sum_congr rfl fun i _ ↦ hf_even j i hj
      rw [heq, matrixB_sum_col hn3 hno (by omega) ⟨j.val / 2, by omega⟩]
  have hcol_odd : ∀ (j : Fin (2 * k)), j.val % 2 ≠ 0 → ∑ i : Fin n, f (j, i) = sc :=
    fun j hj ↦ by
      have heq : ∑ i : Fin n, f (j, i) = ∑ i : Fin n, matrixC n k i ⟨j.val / 2, by omega⟩ :=
        Finset.sum_congr rfl fun i _ ↦ hf_odd j i hj
      rw [heq, matrixC_sum_col hn3 hno (by omega) ⟨j.val / 2, by omega⟩]
  let w0 := sc
  let wLast := sb
  let wEven := 2 * sc
  let wOdd := 2 * sb
  have hw_val : ∀ (j : Fin (2 * k)) (i : Fin n),
      ((pathGraph (2 * k)).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f (j, i) =
        if j.val = 0 then w0
        else if j.val + 1 = 2 * k then wLast
        else if j.val % 2 = 0 then wEven else wOdd := fun j i ↦ by
    rw [neighborSum_pathGraph_lexProd_bot (by omega)]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceDIte, ↓reduceIte]
      exact hcol_odd _ (by simp)
    · by_cases hm1 : j.val + 1 = 2 * k
      · simp only [h0, hm1, ↓reduceDIte, ↓reduceIte]
        have hp : ((2 * k - 2 : ℕ) % 2) = 0 := by omega
        exact hcol_even _ hp
      · by_cases hpar : j.val % 2 = 0
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          have h1 : (j.val - 1) % 2 ≠ 0 := by omega
          have h2 : (j.val + 1) % 2 ≠ 0 := by omega
          rw [hcol_odd _ h1, hcol_odd _ h2]; dsimp [wEven]; ring
        · simp only [h0, hm1, hpar, ↓reduceDIte, ↓reduceIte]
          have h1 : (j.val - 1) % 2 = 0 := by omega
          have h2 : (j.val + 1) % 2 = 0 := by omega
          rw [hcol_even _ h1, hcol_even _ h2]; dsimp [wOdd]; ring
  have hB_pos : 0 < sb := by dsimp [sb]; omega
  have hC_pos : 0 < sc := by dsimp [sc]; omega
  have hB_lt_C : sb < sc := by dsimp [sb, sc]; omega
  have hsc_ne_2sb : sc ≠ 2 * sb := fun heq ↦ by
    rcases Nat.eq_or_lt_of_le hn3 with rfl | hn4
    · dsimp [sb, sc] at heq; omega
    · have hn5 : 5 ≤ n := by
        obtain ⟨r, rfl⟩ := hno
        omega
      have hsq : 25 ≤ n ^ 2 := by nlinarith only [hn5]
      have h12 : 12 ≤ n ^ 2 := by omega
      have hge : 12 * k + 2 * n ^ 2 ≤ k * n ^ 2 + 24 := by nlinarith only [hk, h12]
      have h2n : n + 18 < 2 * n ^ 2 := by nlinarith only [hn5, hsq]
      have hsb_add : sb + 4 * k = k * n ^ 2 + 2 := by dsimp [sb]; omega
      have hsc_add : sc + 2 = k * n ^ 2 + 4 * k + n := by dsimp [sc]; omega
      omega
  have hproper :
      ((pathGraph (2 * k)).lexProd (⊥ : SimpleGraph (Fin n))).IsProperNeighborSum f :=
    isProperNeighborSum_pathGraph_of_parity fun p q hp hq ↦ by
      rw [hw_val p.1 p.2, hw_val q.1 q.2]
      have hq0 : q.1.val ≠ 0 := by omega
      have hp_last : p.1.val + 1 ≠ 2 * k := by omega
      simp only [hp, hq0, hp_last, show q.1.val % 2 ≠ 0 by omega, ↓reduceIte]
      split_ifs <;> [omega; exact hsc_ne_2sb; omega; omega]
  have hlda : ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨hf_bij, hproper⟩
  have hw_sub : ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f ⊆ {w0, wLast, wEven, wOdd} := by
    rintro y hy
    obtain ⟨⟨j, i⟩, rfl⟩ := mem_localDistanceWeightSet_iff.mp hy
    rw [hw_val j i]
    split_ifs <;> simp
  refine ⟨f, hlda, ncard_le_four_of_subset hw_sub, fun _ p heq ↦ ?_⟩
  have hSP : 2 * (2 * k * n * (2 * k * n + 1) / 2) = 2 * k * n * (2 * k * n + 1) :=
    two_mul_div_two_mul_succ (2 * k * n)
  have hSK : 2 * (2 * k * n ^ 2 + n * (n + 1) / 2) =
      4 * k * n ^ 2 + n * (n + 1) := by
    have := two_mul_div_two_mul_succ n
    linarith only [this, show 2 * (2 * k * n ^ 2) = 4 * k * n ^ 2 by ring]
  have h2eq : 2 * ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p +
      (4 * k * n ^ 2 + n * (n + 1)) = 2 * k * n * (2 * k * n + 1) := by omega
  have hw_le : ((pathGraph (2 * k)).lexProd
      (⊥ : SimpleGraph (Fin n))).neighborSum f p ≤ wEven := by
    rw [hw_val p.1 p.2]
    split_ifs <;> omega
  have hge3 : 3 ≤ k →
      2 * wEven + (4 * k * n ^ 2 + n * (n + 1)) < 2 * k * n * (2 * k * n + 1) := by
    intro hk3
    have hsc_le : sc ≤ k * n ^ 2 + 4 * k + n := by dsimp [sc]; omega
    have h5n : 5 * n < 2 * n ^ 2 := by nlinarith only [hn3]
    have h16k : 16 * k < 2 * (k * n ^ 2) := by
      have : 9 ≤ n ^ 2 := by nlinarith only [hn3]
      nlinarith only [this, hk3]
    have hcoef : 10 * k + 3 ≤ 4 * k ^ 2 := by nlinarith only [hk3]
    have hcmul : (10 * k + 3) * n ^ 2 ≤ (4 * k ^ 2) * n ^ 2 :=
      Nat.mul_le_mul_right _ hcoef
    have hcmul' : 10 * (k * n ^ 2) + 3 * n ^ 2 ≤ 4 * k ^ 2 * n ^ 2 := by
      linarith only [hcmul,
        show (10 * k + 3) * n ^ 2 = 10 * (k * n ^ 2) + 3 * n ^ 2 by ring,
        show (4 * k ^ 2) * n ^ 2 = 4 * k ^ 2 * n ^ 2 by ring]
    have hmn : 2 * k * n * (2 * k * n + 1) = 4 * k ^ 2 * n ^ 2 + 2 * k * n := by ring
    have hskm : 4 * k * n ^ 2 + n * (n + 1) = 4 * (k * n ^ 2) + n ^ 2 + n := by ring
    have hw_ub : 2 * wEven ≤ 4 * (k * n ^ 2) + 16 * k + 4 * n := by
      dsimp [wEven]; omega
    rw [hmn, hskm]
    linarith only [hw_ub, h5n, h16k, hcmul', Nat.zero_le (2 * k * n)]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk3
  · rw [hw_val p.1 p.2] at h2eq
    have hsb_eq : sb + 6 = 2 * n ^ 2 := by dsimp [sb]; omega
    have hsc_eq : sc = 2 * n ^ 2 + n + 6 := by dsimp [sc]; omega
    have hn_sq : 9 ≤ n ^ 2 := by nlinarith only [hn3]
    have hmn2 : 2 * 2 * n * (2 * 2 * n + 1) = 16 * n ^ 2 + 4 * n := by ring
    have hsk2 : 4 * 2 * n ^ 2 + n * (n + 1) = 9 * n ^ 2 + n := by ring
    rw [hmn2, hsk2] at h2eq
    split_ifs at h2eq
    · dsimp [w0] at h2eq; linarith only [h2eq, hsc_eq, hn_sq, hn3]
    · dsimp [wLast] at h2eq; linarith only [h2eq, hsb_eq, hn_sq, hn3]
    · dsimp [wEven] at h2eq; linarith only [h2eq, hsc_eq, hn_sq, hn3]
    · have hsq : n ^ 2 = 3 * n + 24 := by
        dsimp [wOdd] at h2eq; linarith only [h2eq, hsb_eq]
      have hmul : n * (n - 3) = 24 := by
        zify [hn3]; nlinarith only [hsq]
      by_cases hn6 : n ≤ 6
      · have : n * (n - 3) ≤ 6 * (6 - 3) := Nat.mul_le_mul hn6 (by omega)
        omega
      · have : 7 * (7 - 3) ≤ n * (n - 3) := Nat.mul_le_mul (by omega) (by omega)
        omega
  · have := hge3 hk3
    omega

private lemma pathcomposition2_witness {m n : ℕ} (hm : 3 ≤ m) (hn3 : 3 ≤ n) (hno : Odd n) :
    ∃ f : Fin m × Fin n → ℕ,
      ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f ∧
      (((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤
        (if m % 4 = 3 then 3 else 4) ∧
      (4 ≤ m → ∀ p,
        ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p +
          (m * n ^ 2 + n * (n + 1) / 2) ≠ m * n * (m * n + 1) / 2) := by
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with
    hm4 | hm4 | hm4 | hm4
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have hk : 2 ≤ k := by omega
    have hm4not : (2 * k) % 4 ≠ 3 := by omega
    simp only [hm4not, ↓reduceIte]
    exact pathcomposition2_even_witness hk hn3 hno
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
    have hk : 1 ≤ k := by omega
    have hm4not : (4 * k + 1) % 4 ≠ 3 := by omega
    simp only [hm4not, ↓reduceIte]
    exact pathcomposition2_mod1_witness hk hn3 hno
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have hk : 2 ≤ k := by omega
    have hm4not : (2 * k) % 4 ≠ 3 := by omega
    simp only [hm4not, ↓reduceIte]
    exact pathcomposition2_even_witness hk hn3 hno
  · obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 3 := ⟨m / 4, by omega⟩
    have hm4yes : (4 * k + 3) % 4 = 3 := by omega
    simp only [hm4yes, ↓reduceIte]
    exact pathcomposition2_mod3_witness hn3 hno

/-- **Upper bound for `P_m[K_n^c]` with odd `n ≥ 3`** (`work1.tex:452-525`): for `m ≥ 3` and odd
`n ≥ 3`,
`χ_{ld}(P_m[K_n^c]) ≤ 3` if `m ≡ 3 (mod 4)`, and `≤ 4` otherwise. Note this repairs the
index typo `(j + 2)/2` to `(j + 2)/4` in the `m ≡ 1 (mod 4)` labeling of `work1.tex:467`. -/
theorem pathcomposition2 {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hno : Odd n) :
    ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).localDistanceAntimagicChromaticNumber ≤
      if m % 4 = 3 then 3 else 4 := by
  obtain ⟨f, hlda, hnc, _⟩ := pathcomposition2_witness hm hn hno
  have hle := (localDistanceAntimagicChromaticNumber_le_of_labeling hlda).trans
    (Nat.cast_le.mpr hnc)
  split_ifs at hle ⊢ <;> exact hle

/-! ### 5. Exported Labeling Witness for Tree Upper Bounds -/

/-- Bundled labeling witness for `P_m[K_n^c]` (`4 ≤ m`, `2 ≤ n`) used to construct
`5`-colorable local distance antimagic labelings of `T_m[K_n^c]` (`work1.tex:822-827`): provides a
local distance antimagic labeling `f` with at most `4` distinct weights, none equal to
`m * n * (m * n + 1) / 2 - (m * n ^ 2 + n * (n + 1) / 2)`. -/
theorem pathGraph_lexProd_bot_labeling_weights {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n) :
    ∃ f : Fin m × Fin n → ℕ,
      ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).IsLocalDistanceAntimagicLabeling f ∧
      (((pathGraph m).lexProd
        (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 4 ∧
      ∀ p : Fin m × Fin n,
        ((pathGraph m).lexProd (⊥ : SimpleGraph (Fin n))).neighborSum f p +
          (m * n ^ 2 + n * (n + 1) / 2) ≠ m * n * (m * n + 1) / 2 := by
  by_cases hne : Even n
  · by_cases hm_ev : Even m
    · obtain ⟨k, rfl⟩ := hm_ev
      have hk : 2 ≤ k := by omega
      have hm_eq : k + k = 2 * k := by omega
      rw [hm_eq] at hm ⊢
      obtain ⟨f, hlda, hnc, hne_sum⟩ := pathcomposition1_even_witness hk hn hne
      exact ⟨f, hlda, hnc, hne_sum hm⟩
    · have hmo : Odd m := Nat.not_even_iff_odd.mp hm_ev
      obtain ⟨k, rfl⟩ := hmo
      have hk : 1 ≤ k := by omega
      obtain ⟨f, hlda, hnc, hne_sum⟩ := pathcomposition1_odd_witness hk hn hne
      exact ⟨f, hlda, hnc.trans (by decide), hne_sum hm⟩
  · have hno : Odd n := Nat.not_even_iff_odd.mp hne
    have hn3 : 3 ≤ n := by
      by_contra h
      have h2 : n = 2 := by omega
      exact hne (h2 ▸ (by decide : Even 2))
    obtain ⟨f, hlda, hnc, hne_sum⟩ :=
      pathcomposition2_witness (m := m) (n := n) (by omega) hn3 hno
    have hnc4 :
        (((pathGraph m).lexProd
          (⊥ : SimpleGraph (Fin n))).localDistanceWeightSet f).ncard ≤ 4 :=
      hnc.trans (by split_ifs <;> omega)
    exact ⟨f, hlda, hnc4, hne_sum hm⟩

end Papers.arxiv_2410_19674
