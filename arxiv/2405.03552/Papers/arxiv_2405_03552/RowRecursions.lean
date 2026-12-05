module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Shakov, "Polynomials whose divisors
   are enumerated by $SL_2(N_0)$", arXiv:2405.03552 (v1), https://arxiv.org/abs/2405.03552v1.
   Original paper copyright (c) 2024 Anton Shakov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ContinuedFractions.SpecialLinearNat.CalkinWilf
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2405_03552.Classification

/-!
# Row Recursions, Closed Forms, and Calkin–Wilf Bridges for the $\Phi_0$ Tree

This module formalizes Section 5 (`\label{section_phi0recursions}`, lines 1343--1550) of Anton
Shakov, *Polynomials in $\mathbf{Z}[x]$ whose divisors are enumerated by $SL_2(\mathbf{N}_0)$*
(`arXiv:2405.03552v1`): the binary tree rows of $SL_2(\mathbb{N}_0)$ and $\Phi_0$, the interior
reformulation of Landau's fourth problem, the recursions and closed forms for $M_k(\Phi_0)$,
$N_k(\Phi_0)$, and $R_k(\Phi_0)$, the limiting row ratio average $3 / 2$, and the Calkin–Wilf and
Stern diatomic bridges.

## Main declarations

* **Tree rows and Landau's problem (`main.tex:198-307, 693-746, 1345-1385, 1846-2133`)**:
  `treeRow`, `treeRow_succ`, `treeRow_reverse`, `treeRow_first_four_rows_words`,
  `treeRow_first_four_rows`, `treeRow_map_FHat_first_three_rows`, `phi0Row`, `phi0Row_eq_map_FHat`,
  `phi0Row_succ`, `phi0Row_reverse`, `phi0Row_first_four_rows`, `phi1Row_first_four_rows`,
  `psi2Row_first_four_rows`, `phi3Row_first_four_rows`,
  `interior_iff_nontrivial_divisor_of_isEnumerable`, `prime_natAbs_eval_iff_not_exists_interior`,
  `prime_sq_add_one_iff_not_exists_interior_phi0`,
  `landau_iff_infinite_absent_from_phi0_interior`,
  `infinite_absent_from_phi0_interior_of_bunyakovskyConjecture`.
* **Row sums and recursions**: `rowSumM`,
  `rowSumN`, `rowSumR`, `rowSumM_succ`, `rowSumN_succ`, `rowSumM_add_two_nat`, `rowSumM_add_two`,
  `rowSumN_add_two_nat`, `rowSumN_add_two`, `tBar_phiPoly_zero_eq`, `phi0_four_child_ratio_sum`,
  `rowSumR_succ`, `rowSumR_eq_sub_one_add`, `phi0_row_recursions`.
* **Closed forms and limiting average**:
  `rowSumM_closed_form`, `rowSumN_closed_form`, `rowSumR_closed_form`, `rowSumR_closed_form_real`,
  `tendsto_rowSumR_div_two_pow`.
* **Calkin–Wilf and Stern bridges (`main.tex:1484-1548`)**: `cwLeft_eq_sBar`,
  `calkinWilfRow_eq_map_treeRow`, `calkinWilfRow_first_four_rows`, `cwRowRatioSum_swap_eq`,
  `tendsto_phi0_and_calkinWilf_row_averages`, `calkinWilf_rat_enumeration`,
  `calkinWilf_stern_zero_indexed`, `sternOneIndexed`, `sternOneIndexed_two_mul_sub_one`,
  `sternOneIndexed_two_mul`, `calkinWilfPair_eq_sternOneIndexed`,
  `stern_unshifted_one_indexed_discrepancy`.

## Source correspondence

* Sections 1, 2, 5 & 6 TikZ trees & `\label{section_phi0recursions}`: `treeRow`,
  `treeRow_first_four_rows_words`, `treeRow_first_four_rows`, `treeRow_map_FHat_first_three_rows`,
  `phi0Row`, `phi0Row_first_four_rows`, `phi1Row_first_four_rows`, `psi2Row_first_four_rows`,
  `phi3Row_first_four_rows`,
  Remark `\label{landauremark}` (`landau_iff_infinite_absent_from_phi0_interior`), Definition
  `\label{sumsandavgsdefns}` (`rowSumM`, `rowSumN`, `rowSumR`), Theorem `\label{phi0recursions}`
  (`phi0_row_recursions`), Corollary `\label{closed_forms}` (`rowSumM_closed_form`,
  `rowSumN_closed_form`, `rowSumR_closed_form`), Corollary `\label{phi0average}`
  (`tendsto_rowSumR_div_two_pow`), Calkin–Wilf mean-row remark
  (`tendsto_phi0_and_calkinWilf_row_averages`), Remark `\label{calkinwilfrationals}`
  (`calkinWilf_rat_enumeration`), and Stern generation (`calkinWilf_stern_zero_indexed`,
  `sternOneIndexed`, `calkinWilfPair_eq_sternOneIndexed`).

## Formalization Notes

* Section 5 (`arXiv:2405.03552v1`, lines 1540--1547): Stern's recursion $a(2n) = a(n)$,
  $a(2n + 1) = a(n) + a(n + 1)$ and pair formula $(a(n), a(n + 1))$ are paired with 1-indexed
  initial conditions $a(1) = 0, a(2) = 1$, giving $1 = a(2) = a(1) = 0$ at $n = 1$
  (`stern_unshifted_one_indexed_discrepancy`). Under 0-indexing $a(0) = 0, a(1) = 1$ (`Nat.fusc`),
  both formulas hold (`calkinWilf_stern_zero_indexed`); under $b(m) = \mathrm{fusc}(m - 1)$
  (`sternOneIndexed`), $b(2m - 1) = b(m)$, $b(2m) = b(m) + b(m + 1)$, and the $k$-th pair is
  $(b(k + 1), b(k + 2))$ (`calkinWilfPair_eq_sternOneIndexed`).
-/

public section

namespace Papers.arxiv_2405_03552

open PaperLib Matrix SpecialLinearNat Polynomial

section TreeRowsAndLandau

/-- The $k$-th row (level $k$, indexed from $k = 0$) of the binary tree of `SpecialLinearNat`. -/
def treeRow (k : ℕ) : List SpecialLinearNat :=
  (List.range (2 ^ k)).map fun j ↦
    treeEnum ⟨2 ^ k + j, Nat.le_add_right_of_le Nat.one_le_two_pow⟩

theorem treeRow_def (k : ℕ) :
    treeRow k = (List.range (2 ^ k)).map fun j ↦
      treeEnum ⟨2 ^ k + j, Nat.le_add_right_of_le Nat.one_le_two_pow⟩ := by rfl

@[simp, grind =] theorem length_treeRow (k : ℕ) : (treeRow k).length = 2 ^ k := by
  rw [treeRow_def, List.length_map, List.length_range]

@[simp, grind =] theorem treeRow_zero : treeRow 0 = [1] := by rw [treeRow_def]; simp

/-- Indexing formula for `treeRow k`: the $j$-th entry ($j < 2^k$) is `treeEnum (2 ^ k + j)`. -/
theorem treeRow_getElem (k j : ℕ) (hidx : j < (treeRow k).length) :
    (treeRow k)[j]'hidx = treeEnum ⟨2 ^ k + j, Nat.le_add_right_of_le Nat.one_le_two_pow⟩ := by
  have hj : j < 2 ^ k := by simpa using hidx
  have h1 : (treeRow k)[j]'hidx =
      ((List.range (2 ^ k)).map fun i ↦
        treeEnum ⟨2 ^ k + i, Nat.le_add_right_of_le Nat.one_le_two_pow⟩)[j]'(by simp [hj]) := by
    congr 1
  rw [h1, List.getElem_map, List.getElem_range]

private lemma map_range_two_mul {α : Type*} (m : ℕ) (f : ℕ → α) :
    (List.range (2 * m)).map f = (List.range m).flatMap fun j ↦ [f (2 * j), f (2 * j + 1)] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, ih, List.range_succ, List.flatMap_append]
    simp [List.append_assoc]

/-- Row-generation recursion: each `A ∈ treeRow k` produces `[genS * A, genT * A]`. -/
theorem treeRow_succ (k : ℕ) :
    treeRow (k + 1) = (treeRow k).flatMap fun A ↦ [genS * A, genT * A] := by
  let f : ℕ → SpecialLinearNat := fun j ↦
    treeEnum ⟨2 ^ (k + 1) + j, Nat.le_add_right_of_le Nat.one_le_two_pow⟩
  change (List.range (2 ^ (k + 1))).map f = _
  rw [Nat.pow_succ', map_range_two_mul, treeRow_def, List.flatMap_map]
  refine List.flatMap_congr fun j _ ↦ ?_
  have hpos : 1 ≤ 2 ^ k + j := Nat.le_add_right_of_le Nat.one_le_two_pow
  have h0 : (⟨2 ^ (k + 1) + 2 * j, Nat.le_add_right_of_le Nat.one_le_two_pow⟩ :
      {m : ℕ // 1 ≤ m}) = ⟨2 * (2 ^ k + j), by omega⟩ :=
    Subtype.ext (by dsimp; rw [Nat.pow_succ']; omega)
  have h1 : (⟨2 ^ (k + 1) + (2 * j + 1), Nat.le_add_right_of_le Nat.one_le_two_pow⟩ :
      {m : ℕ // 1 ≤ m}) = ⟨2 * (2 ^ k + j) + 1, by omega⟩ :=
    Subtype.ext (by dsimp; rw [Nat.pow_succ']; omega)
  dsimp only [f]; rw [h0, h1, treeEnum_two_mul, treeEnum_two_mul_add_one hpos]

private lemma reverse_flatMap_genChildren (l : List SpecialLinearNat) :
    (l.flatMap fun A ↦ [genS * A, genT * A]).reverse =
      ((l.reverse.map SpecialLinearNat.comp).flatMap
        fun B ↦ [genS * B, genT * B]).map SpecialLinearNat.comp := by
  induction l with
  | nil => rfl
  | cons A As ih =>
    simp only [List.flatMap_cons, List.reverse_append, ih, List.reverse_cons, List.map_append,
      List.flatMap_append]
    simp [map_mul]

/-- Complement-reversal symmetry of `treeRow`: reversing `treeRow k` applies `comp` entrywise. -/
theorem treeRow_reverse (k : ℕ) : (treeRow k).reverse = (treeRow k).map SpecialLinearNat.comp := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [treeRow_succ, reverse_flatMap_genChildren, ih, List.map_map]
    have hcomp : (SpecialLinearNat.comp ∘ SpecialLinearNat.comp :
        SpecialLinearNat → SpecialLinearNat) = id := funext SpecialLinearNat.comp_comp
    rw [hcomp, List.map_id]

/-- Explicit word evaluation of the first four rows of `treeRow` (`main.tex:200--231`). -/
theorem treeRow_first_four_rows_words :
    treeRow 0 = [1] ∧ treeRow 1 = [genS, genT] ∧
      treeRow 2 = [genS ^ 2, genT * genS, genS * genT, genT ^ 2] ∧
      treeRow 3 = [genS ^ 3, genT * genS ^ 2, genS * (genT * genS), genT ^ 2 * genS,
        genS ^ 2 * genT, genT * (genS * genT), genS * genT ^ 2, genT ^ 3] := by
  have h1 : treeRow 1 = [genS, genT] := by rw [treeRow_succ, treeRow_zero]; simp
  have h2 : treeRow 2 = [genS ^ 2, genT * genS, genS * genT, genT ^ 2] := by
    rw [treeRow_succ, h1]; simp [sq]
  have h3 : treeRow 3 = [genS ^ 3, genT * genS ^ 2, genS * (genT * genS), genT ^ 2 * genS,
      genS ^ 2 * genT, genT * (genS * genT), genS * genT ^ 2, genT ^ 3] := by
    rw [treeRow_succ, h2]; simp [pow_succ', mul_assoc]
  exact ⟨treeRow_zero, h1, h2, h3⟩

/-- Explicit $2 \times 2$ matrix evaluation of the first four rows of `treeRow`
(`main.tex:235--266, 1846--1877`). -/
theorem treeRow_first_four_rows :
    (treeRow 0).map toNatMatrix = [!![1, 0; 0, 1]] ∧
      (treeRow 1).map toNatMatrix = [!![1, 0; 1, 1], !![1, 1; 0, 1]] ∧
      (treeRow 2).map toNatMatrix =
        [!![1, 0; 2, 1], !![2, 1; 1, 1], !![1, 1; 1, 2], !![1, 2; 0, 1]] ∧
      (treeRow 3).map toNatMatrix =
        [!![1, 0; 3, 1], !![3, 1; 2, 1], !![2, 1; 3, 2], !![3, 2; 1, 1],
          !![1, 1; 2, 3], !![2, 3; 1, 2], !![1, 2; 1, 3], !![1, 3; 0, 1]] := by
  have h1 : treeRow 1 = [ofEntries 1 0 1 1 rfl, ofEntries 1 1 0 1 rfl] := by
    rw [treeRow_succ, treeRow_zero, ← ofEntries_one, genS_def, genT_def]; simp
  have h2 : treeRow 2 = [ofEntries 1 0 2 1 rfl, ofEntries 2 1 1 1 rfl,
      ofEntries 1 1 1 2 rfl, ofEntries 1 2 0 1 rfl] := by
    rw [treeRow_succ, h1, genS_def, genT_def]; simp
  have h3 : treeRow 3 = [ofEntries 1 0 3 1 rfl, ofEntries 3 1 2 1 rfl,
      ofEntries 2 1 3 2 rfl, ofEntries 3 2 1 1 rfl, ofEntries 1 1 2 3 rfl,
      ofEntries 2 3 1 2 rfl, ofEntries 1 2 1 3 rfl, ofEntries 1 3 0 1 rfl] := by
    rw [treeRow_succ, h2, genS_def, genT_def]; simp
  exact ⟨by rw [treeRow_zero, List.map_singleton, ← ofEntries_one, toNatMatrix_ofEntries],
    by rw [h1]; simp, by rw [h2]; simp, by rw [h3]; simp⟩

/-- First three rows of `(treeRow k).map (FHat f)` (`main.tex:724--746`). -/
theorem treeRow_map_FHat_first_three_rows {f : ℤ[X]} (hf : ∀ n : ℕ, f.eval (n : ℤ) ≠ 0)
    (hf0 : (f.eval 0).natAbs = 1) :
    (treeRow 0).map (FHat f) = [(1, 0)] ∧
      (treeRow 1).map (FHat f) = [(1, 1), ((f.eval 1).natAbs, 1)] ∧
      (treeRow 2).map (FHat f) = [(1, 2),
        ((f.eval ((1 + (f.eval 1).natAbs : ℕ) : ℤ)).natAbs / (f.eval 1).natAbs,
          1 + (f.eval 1).natAbs),
        ((f.eval 1).natAbs, 1 + (f.eval 1).natAbs), ((f.eval 2).natAbs, 2)] := by
  obtain ⟨hw0, hw1, hw2, _⟩ := treeRow_first_four_rows_words
  obtain ⟨hf1, hfS, hfT, hfSS, hfTS, hfST, hfTT⟩ := FHat_first_three_rows hf hf0
  exact ⟨by simp [hw0, hf1], by simp [hw1, hfS, hfT], by simp [hw2, hfSS, hfTS, hfST, hfTT]⟩

private lemma map_FHat_treeRow_succ (f : ℤ[X]) (k : ℕ) :
    (treeRow (k + 1)).map (FHat f) =
      ((treeRow k).map (FHat f)).flatMap fun p ↦ [sBar p, tBar f p] := by
  rw [treeRow_succ, List.map_flatMap, List.flatMap_map]
  exact List.flatMap_congr fun A _ ↦ by simp

/-- The $k$-th row $\mathrm{row}_k(\Phi_0)$ of the $\Phi_0$ divisor-pair tree. -/
def phi0Row (k : ℕ) : List (ℕ × ℕ) := (treeRow k).map fun A ↦ (PhiMap 0 A : ℕ × ℕ)

theorem phi0Row_def (k : ℕ) : phi0Row k = (treeRow k).map fun A ↦ (PhiMap 0 A : ℕ × ℕ) := by rfl

/-- Equivalence between `phi0Row k` and mapping `FHat (phiPoly 0)` across `treeRow k`. -/
theorem phi0Row_eq_map_FHat (k : ℕ) : phi0Row k = (treeRow k).map (FHat (phiPoly 0)) := by
  rw [phi0Row_def]; simp

@[simp, grind =] theorem length_phi0Row (k : ℕ) : (phi0Row k).length = 2 ^ k := by
  rw [phi0Row_def, List.length_map, length_treeRow]

@[simp, grind =] theorem phi0Row_zero : phi0Row 0 = [(1, 0)] := by
  rw [phi0Row_def, treeRow_zero, List.map_singleton, PhiMap_one]

/-- Pair-operator recursion for `phi0Row` (`main.tex:1345`). -/
theorem phi0Row_succ (k : ℕ) :
    phi0Row (k + 1) = (phi0Row k).flatMap fun p ↦ [sBar p, tBar (phiPoly 0) p] := by
  rw [phi0Row_def, phi0Row_def, treeRow_succ, List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun A _ ↦ ?_
  simp only [List.map_cons, List.map_nil, (isEquivariantMap_phiMap 0).map_genS_mul,
    (isEquivariantMap_phiMap 0).map_genT_mul, Nat.cast_zero]

/-- Divisor-complement reversal symmetry of `phi0Row`. -/
theorem phi0Row_reverse (k : ℕ) : (phi0Row k).reverse = (phi0Row k).map (cBar (phiPoly 0)) := by
  rw [phi0Row_def, ← List.map_reverse, treeRow_reverse, List.map_map, List.map_map]
  exact List.map_congr_left fun A _ ↦ PhiMap_comp 0 A

theorem mem_phi0Row_divisorPairs {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ phi0Row k) :
    p ∈ divisorPairs (phiPoly 0) := by
  rw [phi0Row_def, List.mem_map] at hp; rcases hp with ⟨A, _, rfl⟩; exact (PhiMap 0 A).2

theorem mem_phi0Row_fst_pos {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ phi0Row k) : 0 < p.1 := by
  rw [phi0Row_def, List.mem_map] at hp; rcases hp with ⟨A, _, rfl⟩; exact PhiMap_fst_pos 0 A

/-- Explicit evaluation of the first four rows `phi0Row 0, 1, 2, 3`
(`main.tex:272-307, 1900-1933`). -/
theorem phi0Row_first_four_rows :
    phi0Row 0 = [(1, 0)] ∧ phi0Row 1 = [(1, 1), (2, 1)] ∧
      phi0Row 2 = [(1, 2), (5, 3), (2, 3), (5, 2)] ∧
      phi0Row 3 = [(1, 3), (10, 7), (5, 8), (13, 5), (2, 5), (13, 8), (5, 7), (10, 3)] := by
  have h1 : phi0Row 1 = [(1, 1), (2, 1)] := by rw [phi0Row_succ, phi0Row_zero]; simp [tBar_def]
  have h2 : phi0Row 2 = [(1, 2), (5, 3), (2, 3), (5, 2)] := by
    rw [phi0Row_succ, h1]; simp [tBar_def]
  have h3 : phi0Row 3 =
      [(1, 3), (10, 7), (5, 8), (13, 5), (2, 5), (13, 8), (5, 7), (10, 3)] := by
    rw [phi0Row_succ, h2]; simp [tBar_def]
  exact ⟨phi0Row_zero, h1, h2, h3⟩

/-- First four rows of the $\Phi_1$ divisor-pair TikZ tree (`main.tex:1966--1998`). -/
theorem phi1Row_first_four_rows :
    (treeRow 0).map (fun A ↦ (PhiMap 1 A : ℕ × ℕ)) = [(1, 0)] ∧
      (treeRow 1).map (fun A ↦ (PhiMap 1 A : ℕ × ℕ)) = [(1, 1), (3, 1)] ∧
      (treeRow 2).map (fun A ↦ (PhiMap 1 A : ℕ × ℕ)) = [(1, 2), (7, 4), (3, 4), (7, 2)] ∧
      (treeRow 3).map (fun A ↦ (PhiMap 1 A : ℕ × ℕ)) =
        [(1, 3), (13, 9), (7, 11), (19, 7), (3, 7), (19, 11), (7, 9), (13, 3)] := by
  simp only [← FHat_phiPoly_one]
  have h0 : (treeRow 0).map (FHat (phiPoly 1)) = [(1, 0)] := by simp
  have h1 : (treeRow 1).map (FHat (phiPoly 1)) = [(1, 1), (3, 1)] := by
    rw [map_FHat_treeRow_succ, h0]; simp [tBar_def]
  have h2 : (treeRow 2).map (FHat (phiPoly 1)) = [(1, 2), (7, 4), (3, 4), (7, 2)] := by
    rw [map_FHat_treeRow_succ, h1]; simp [tBar_def]
  have h3 : (treeRow 3).map (FHat (phiPoly 1)) =
      [(1, 3), (13, 9), (7, 11), (19, 7), (3, 7), (19, 11), (7, 9), (13, 3)] := by
    rw [map_FHat_treeRow_succ, h2]; simp [tBar_def]
  exact ⟨h0, h1, h2, h3⟩

/-- First four rows of the $\Psi_2$ divisor-pair TikZ tree (`main.tex:2033--2065`). -/
theorem psi2Row_first_four_rows :
    (treeRow 0).map (fun A ↦ (PsiMap 2 A : ℕ × ℕ)) = [(1, 0)] ∧
      (treeRow 1).map (fun A ↦ (PsiMap 2 A : ℕ × ℕ)) = [(1, 1), (2, 1)] ∧
      (treeRow 2).map (fun A ↦ (PsiMap 2 A : ℕ × ℕ)) = [(1, 2), (7, 3), (2, 3), (7, 2)] ∧
      (treeRow 3).map (fun A ↦ (PsiMap 2 A : ℕ × ℕ)) =
        [(1, 3), (14, 9), (7, 10), (17, 5), (2, 5), (17, 10), (7, 9), (14, 3)] := by
  simp only [← FHat_psiPoly_two]
  have h0 : (treeRow 0).map (FHat (psiPoly 2)) = [(1, 0)] := by simp
  have h1 : (treeRow 1).map (FHat (psiPoly 2)) = [(1, 1), (2, 1)] := by
    rw [map_FHat_treeRow_succ, h0]; simp [tBar_def]
  have h2 : (treeRow 2).map (FHat (psiPoly 2)) = [(1, 2), (7, 3), (2, 3), (7, 2)] := by
    rw [map_FHat_treeRow_succ, h1]; simp [tBar_def]
  have h3 : (treeRow 3).map (FHat (psiPoly 2)) =
      [(1, 3), (14, 9), (7, 10), (17, 5), (2, 5), (17, 10), (7, 9), (14, 3)] := by
    rw [map_FHat_treeRow_succ, h2]; simp [tBar_def]
  exact ⟨h0, h1, h2, h3⟩

/-- First four rows of the $\Phi_3$ divisor-pair TikZ tree (`main.tex:2101--2133`). -/
theorem phi3Row_first_four_rows :
    (treeRow 0).map (fun A ↦ (PhiMap 3 A : ℕ × ℕ)) = [(1, 0)] ∧
      (treeRow 1).map (fun A ↦ (PhiMap 3 A : ℕ × ℕ)) = [(1, 1), (5, 1)] ∧
      (treeRow 2).map (fun A ↦ (PhiMap 3 A : ℕ × ℕ)) = [(1, 2), (11, 6), (5, 6), (11, 2)] ∧
      (treeRow 3).map (fun A ↦ (PhiMap 3 A : ℕ × ℕ)) =
        [(1, 3), (19, 13), (11, 17), (31, 11), (5, 11), (31, 17), (11, 13), (19, 3)] := by
  simp only [← FHat_phiPoly_three]
  have h0 : (treeRow 0).map (FHat (phiPoly 3)) = [(1, 0)] := by simp
  have h1 : (treeRow 1).map (FHat (phiPoly 3)) = [(1, 1), (5, 1)] := by
    rw [map_FHat_treeRow_succ, h0]; simp [tBar_def]
  have h2 : (treeRow 2).map (FHat (phiPoly 3)) = [(1, 2), (11, 6), (5, 6), (11, 2)] := by
    rw [map_FHat_treeRow_succ, h1]; simp [tBar_def]
  have h3 : (treeRow 3).map (FHat (phiPoly 3)) =
      [(1, 3), (19, 13), (11, 17), (31, 11), (5, 11), (31, 17), (11, 13), (19, 3)] := by
    rw [map_FHat_treeRow_succ, h2]; simp [tBar_def]
  exact ⟨h0, h1, h2, h3⟩

/-- For enumerable `f`, `A` lies in $SL_2(\mathbb{N})$ iff `FHat f A` is a nontrivial divisor
pair (`main.tex:750`). -/
theorem interior_iff_nontrivial_divisor_of_isEnumerable {f : ℤ[X]} (hf : IsEnumerable f)
    (A : SpecialLinearNat) :
    IsInterior A ↔
      (FHat f A).1 ≠ 1 ∧ (FHat f A).1 ≠ (f.eval ((FHat f A).2 : ℤ)).natAbs := by
  have hf_ne := hf.eval_ne_zero; have hf0 := hf.natAbs_eval_zero
  have hbij := (isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf
  constructor
  · intro hint
    refine ⟨fun h1 ↦ ?_, fun htop ↦ ?_⟩
    · have heq : FHatDiv f hf_ne A = FHatDiv f hf_ne (genS ^ (FHat f A).2) :=
        Subtype.ext (by rw [FHatDiv_coe, FHatDiv_coe, FHat_genS_pow]; exact Prod.ext h1 rfl)
      exact ((isInterior_iff_ne_pow A).mp hint).1 _ (hbij.1 heq)
    · have heq : FHatDiv f hf_ne A = FHatDiv f hf_ne (genT ^ (FHat f A).2) := Subtype.ext (by
        rw [FHatDiv_coe, FHatDiv_coe, FHat_genT_pow hf_ne hf0]; exact Prod.ext htop rfl)
      exact ((isInterior_iff_ne_pow A).mp hint).2 _ (hbij.1 heq)
  · rintro ⟨hne1, hnetop⟩
    rw [isInterior_iff_ne_pow]
    exact ⟨fun k hk ↦ hne1 (by rw [hk, FHat_genS_pow]),
      fun k hk ↦ hnetop (by rw [hk, FHat_genT_pow hf_ne hf0])⟩

/-- For enumerable `f` and `n ≥ 1`, `|f(n)|` is prime iff `n` never appears as `(FHat f A).2` on
the interior of $SL_2(\mathbb{N}_0)$. -/
theorem prime_natAbs_eval_iff_not_exists_interior {f : ℤ[X]} (hf : IsEnumerable f)
    {n : ℕ} (hn : 1 ≤ n) :
    (f.eval (n : ℤ)).natAbs.Prime ↔
      ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (FHat f A).2 = n := by
  have hf_ne := hf.eval_ne_zero
  have hbij := (isEnumerable_iff_bijective_FHatDiv hf_ne).mp hf
  constructor
  · rintro hp ⟨A, hint, hAn⟩
    have hmem : FHat f A ∈ divisorPairs f := FHat_mem_divisorPairs hf_ne A
    rw [mem_divisorPairs_iff, hAn] at hmem
    obtain ⟨hne1, hnetop⟩ := (interior_iff_nontrivial_divisor_of_isEnumerable hf A).mp hint
    rw [hAn] at hnetop
    exact (hp.eq_one_or_self_of_dvd _ (Int.natCast_dvd.mp hmem)).elim hne1 hnetop
  · intro hno
    rw [Nat.prime_def]
    refine ⟨by have := lt_natAbs_eval_of_pos hf hn; omega, fun m hm_dvd ↦ ?_⟩
    obtain ⟨A, hA⟩ := hbij.2 ⟨(m, n), mem_divisorPairs_iff.mpr (Int.natCast_dvd.mpr hm_dvd)⟩
    have hFA : FHat f A = (m, n) := by simpa using congrArg Subtype.val hA
    have hnot_int : ¬ IsInterior A := fun hint ↦ hno ⟨A, hint, by rw [hFA]⟩
    rw [interior_iff_nontrivial_divisor_of_isEnumerable hf A, hFA] at hnot_int
    by_contra hneither
    exact hnot_int ⟨fun h1 ↦ hneither (Or.inl h1), fun h2 ↦ hneither (Or.inr h2)⟩

/-- For `n ≥ 1`, `n ^ 2 + 1` is prime iff `n` never appears on the interior of $\Phi_0$. -/
theorem prime_sq_add_one_iff_not_exists_interior_phi0 {n : ℕ} (hn : 1 ≤ n) :
    (n ^ 2 + 1).Prime ↔
      ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (PhiMap 0 A : ℕ × ℕ).2 = n := by
  have h := prime_natAbs_eval_iff_not_exists_interior isEnumerable_phiPoly_zero hn
  have habs : ((phiPoly 0).eval (n : ℤ)).natAbs = n ^ 2 + 1 := by
    have hev : (phiPoly 0).eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
      rw [eval_phiPoly]; push_cast; ring
    rw [hev, Int.natAbs_natCast]
  simpa only [habs, FHat_phiPoly_zero] using h

/-- **Remark `\label{landauremark}`** (`main.tex:1383-1385`): infinitely many primes of the form
$n^2 + 1$ exist iff infinitely many $n \ge 1$ never appear on the interior of $\Phi_0$. -/
theorem landau_iff_infinite_absent_from_phi0_interior :
    {n : ℕ | (n ^ 2 + 1).Prime}.Infinite ↔
      {n : ℕ | 1 ≤ n ∧
        ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (PhiMap 0 A : ℕ × ℕ).2 = n}.Infinite := by
  suffices {n : ℕ | (n ^ 2 + 1).Prime} =
      {n : ℕ | 1 ≤ n ∧
        ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (PhiMap 0 A : ℕ × ℕ).2 = n} by rw [this]
  ext n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.not_prime_one]
  · simp [Nat.succ_le_of_lt hn, prime_sq_add_one_iff_not_exists_interior_phi0 hn]

/-- Unrestricted-`ℕ` form of Remark `\label{landauremark}`. -/
theorem landau_iff_infinite_absent_from_phi0_interior_nat :
    {n : ℕ | (n ^ 2 + 1).Prime}.Infinite ↔
      {n : ℕ | ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (PhiMap 0 A : ℕ × ℕ).2 = n}.Infinite := by
  rw [landau_iff_infinite_absent_from_phi0_interior]
  have heq : {n : ℕ | ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (PhiMap 0 A : ℕ × ℕ).2 = n} =
      insert 0 {n : ℕ | 1 ≤ n ∧
        ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (PhiMap 0 A : ℕ × ℕ).2 = n} := by
    ext n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ⟨A, hint, h0⟩ ↦ ?_⟩
      have hge := isEnumerable_phiPoly_zero.interior_FHat_snd_ge hint
      rw [FHat_phiPoly_zero, h0] at hge; omega
    · simp [Nat.ne_of_gt hn, Nat.succ_le_of_lt hn]
  rw [heq]; simp only [Set.Infinite, Set.finite_insert]

/-- Conditional corollary of `Polynomial.BunyakovskyConjecture` for the $\Phi_0$ interior. -/
theorem infinite_absent_from_phi0_interior_of_bunyakovskyConjecture
    (hB : Polynomial.BunyakovskyConjecture) :
    {n : ℕ | 1 ≤ n ∧
      ¬ ∃ A : SpecialLinearNat, IsInterior A ∧ (PhiMap 0 A : ℕ × ℕ).2 = n}.Infinite :=
  landau_iff_infinite_absent_from_phi0_interior.mp (landau_of_bunyakovskyConjecture hB)

end TreeRowsAndLandau

section RowSumsAndRecursions

/-- First-component row sum $M_k(\Phi_0)$ (`Definition \label{sumsandavgsdefns}`). -/
def rowSumM (k : ℕ) : ℕ := ((phi0Row k).map Prod.fst).sum

/-- Second-component row sum $N_k(\Phi_0)$ (`Definition \label{sumsandavgsdefns}`). -/
def rowSumN (k : ℕ) : ℕ := ((phi0Row k).map Prod.snd).sum

/-- Ratio row sum $R_k(\Phi_0) \in \mathbb{Q}$ (`Definition \label{sumsandavgsdefns}`). -/
def rowSumR (k : ℕ) : ℚ := ((phi0Row k).map fun p ↦ (p.2 : ℚ) / (p.1 : ℚ)).sum

theorem rowSumM_def (k : ℕ) : rowSumM k = ((phi0Row k).map Prod.fst).sum := by rfl
theorem rowSumN_def (k : ℕ) : rowSumN k = ((phi0Row k).map Prod.snd).sum := by rfl
theorem rowSumR_def (k : ℕ) :
    rowSumR k = ((phi0Row k).map fun p ↦ (p.2 : ℚ) / (p.1 : ℚ)).sum := by rfl

@[simp, grind =] theorem rowSumM_zero : rowSumM 0 = 1 := by simp [rowSumM_def]
@[simp, grind =] theorem rowSumM_one : rowSumM 1 = 3 := by
  rw [rowSumM_def, phi0Row_first_four_rows.2.1]; norm_num
@[simp, grind =] theorem rowSumN_zero : rowSumN 0 = 0 := by simp [rowSumN_def]
@[simp, grind =] theorem rowSumN_one : rowSumN 1 = 2 := by
  rw [rowSumN_def, phi0Row_first_four_rows.2.1]; norm_num
@[simp, grind =] theorem rowSumR_zero : rowSumR 0 = 0 := by simp [rowSumR_def]
@[simp, grind =] theorem rowSumR_one : rowSumR 1 = 3 / 2 := by
  rw [rowSumR_def, phi0Row_first_four_rows.2.1]; norm_num

private lemma sum_flatMap_pair {α M : Type*} [AddCommMonoid M] (l : List α) (g₁ g₂ : α → M) :
    (l.flatMap fun x ↦ [g₁ x, g₂ x]).sum = (l.map fun x ↦ g₁ x + g₂ x).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, add_assoc]

private lemma sum_map_add {α M : Type*} [AddCommMonoid M] (l : List α) (f g : α → M) :
    (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ac_rfl

private lemma sum_map_const_mul_nat {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x ↦ c * f x).sum = c * (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma rowSumMN_succ_aux (k : ℕ) :
    rowSumM (k + 1) = 3 * rowSumM k + 2 * rowSumN k ∧
      rowSumN (k + 1) = 2 * rowSumM k + 2 * rowSumN k := by
  let u : SpecialLinearNat → ℕ := fun A ↦ (PhiMap 0 A : ℕ × ℕ).1
  let v : SpecialLinearNat → ℕ := fun A ↦ toNatMatrix A 1 0 ^ 2 + toNatMatrix A 1 1 ^ 2
  let w : SpecialLinearNat → ℕ := fun A ↦ (PhiMap 0 A : ℕ × ℕ).2
  have hM : ((treeRow k).map u).sum = rowSumM k := by
    rw [rowSumM_def, phi0Row_def, List.map_map]; rfl
  have hN : ((treeRow k).map w).sum = rowSumN k := by
    rw [rowSumN_def, phi0Row_def, List.map_map]; rfl
  have hV : ((treeRow k).map v).sum = rowSumM k := by
    have hc : (treeRow k).map v = ((treeRow k).map SpecialLinearNat.comp).map u := by
      rw [List.map_map]; exact List.map_congr_left fun A _ ↦ by simp [u, v, add_comm]
    rw [hc, ← treeRow_reverse, List.map_reverse, List.sum_reverse, hM]
  have hu : ∀ A, u (genS * A) + u (genT * A) = 2 * u A + v A + 2 * w A := fun A ↦ by
    simp only [u, v, w, PhiMap_coe, toNatMatrix_mul, toNatMatrix_genS, toNatMatrix_genT,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]; ring
  have hw : ∀ A, w (genS * A) + w (genT * A) = u A + v A + 2 * w A := fun A ↦ by
    simp only [u, v, w, PhiMap_coe, toNatMatrix_mul, toNatMatrix_genS, toNatMatrix_genT,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]; ring
  refine ⟨?_, ?_⟩
  · rw [rowSumM_def, phi0Row_def, treeRow_succ, List.map_map, List.map_flatMap]
    change ((treeRow k).flatMap fun A ↦ [u (genS * A), u (genT * A)]).sum = _
    rw [sum_flatMap_pair, List.map_congr_left fun A _ ↦ hu A, sum_map_add, sum_map_add,
      sum_map_const_mul_nat, sum_map_const_mul_nat, hM, hV, hN]; ring
  · rw [rowSumN_def, phi0Row_def, treeRow_succ, List.map_map, List.map_flatMap]
    change ((treeRow k).flatMap fun A ↦ [w (genS * A), w (genT * A)]).sum = _
    rw [sum_flatMap_pair, List.map_congr_left fun A _ ↦ hw A, sum_map_add, sum_map_add,
      sum_map_const_mul_nat, hM, hV, hN]; ring

/-- Coupled first-order step $M_{k+1}(\Phi_0) = 3 M_k(\Phi_0) + 2 N_k(\Phi_0)$. -/
theorem rowSumM_succ (k : ℕ) : rowSumM (k + 1) = 3 * rowSumM k + 2 * rowSumN k :=
  (rowSumMN_succ_aux k).1

/-- Coupled first-order step $N_{k+1}(\Phi_0) = 2 M_k(\Phi_0) + 2 N_k(\Phi_0)$. -/
theorem rowSumN_succ (k : ℕ) : rowSumN (k + 1) = 2 * rowSumM k + 2 * rowSumN k :=
  (rowSumMN_succ_aux k).2

/-- Subtraction-free `ℕ` recurrence $M_{k+2}(\Phi_0) + 2 M_k(\Phi_0) = 5 M_{k+1}(\Phi_0)$. -/
theorem rowSumM_add_two_nat (k : ℕ) : rowSumM (k + 2) + 2 * rowSumM k = 5 * rowSumM (k + 1) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, rowSumM_succ, rowSumM_succ, rowSumN_succ]; ring

/-- Natural-number form $M_{k+2}(\Phi_0) = 5 M_{k+1}(\Phi_0) - 2 M_k(\Phi_0)$. -/
theorem rowSumM_add_two_eq_sub (k : ℕ) : rowSumM (k + 2) = 5 * rowSumM (k + 1) - 2 * rowSumM k := by
  have := rowSumM_add_two_nat k; omega

/-- Signed `ℤ` recurrence $M_{k+2}(\Phi_0) = 5 M_{k+1}(\Phi_0) - 2 M_k(\Phi_0)$. -/
theorem rowSumM_add_two (k : ℕ) :
    (rowSumM (k + 2) : ℤ) = 5 * (rowSumM (k + 1) : ℤ) - 2 * (rowSumM k : ℤ) := by
  have h : (rowSumM (k + 2) : ℤ) + 2 * (rowSumM k : ℤ) = 5 * (rowSumM (k + 1) : ℤ) := by
    exact_mod_cast rowSumM_add_two_nat k
  linarith

/-- Subtraction-free `ℕ` recurrence $N_{k+2}(\Phi_0) + 2 N_k(\Phi_0) = 5 N_{k+1}(\Phi_0)$. -/
theorem rowSumN_add_two_nat (k : ℕ) : rowSumN (k + 2) + 2 * rowSumN k = 5 * rowSumN (k + 1) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, rowSumN_succ, rowSumM_succ, rowSumN_succ]; ring

/-- Natural-number form $N_{k+2}(\Phi_0) = 5 N_{k+1}(\Phi_0) - 2 N_k(\Phi_0)$. -/
theorem rowSumN_add_two_eq_sub (k : ℕ) : rowSumN (k + 2) = 5 * rowSumN (k + 1) - 2 * rowSumN k := by
  have := rowSumN_add_two_nat k; omega

/-- Signed `ℤ` recurrence $N_{k+2}(\Phi_0) = 5 N_{k+1}(\Phi_0) - 2 N_k(\Phi_0)$. -/
theorem rowSumN_add_two (k : ℕ) :
    (rowSumN (k + 2) : ℤ) = 5 * (rowSumN (k + 1) : ℤ) - 2 * (rowSumN k : ℤ) := by
  have h : (rowSumN (k + 2) : ℤ) + 2 * (rowSumN k : ℤ) = 5 * (rowSumN (k + 1) : ℤ) := by
    exact_mod_cast rowSumN_add_two_nat k
  linarith

/-- Explicit formula for `tBar (phiPoly 0) p` on `p ∈ divisorPairs (phiPoly 0)`. -/
theorem tBar_phiPoly_zero_eq {p : ℕ × ℕ} (hp : p ∈ divisorPairs (phiPoly 0)) :
    tBar (phiPoly 0) p =
      (p.1 + 2 * p.2 + (cBar (phiPoly 0) p).1, (cBar (phiPoly 0) p).1 + p.2) := by
  set m := p.1; set n := p.2; set m' := (cBar (phiPoly 0) p).1
  have hf_ne := phiPoly_nonvanishing_of_nonneg (β := 0) le_rfl
  have hm'_pos : 0 < m' := Nat.pos_of_ne_zero (cBar_fst_ne_zero hp (hf_ne n))
  have hmul : m * m' = n ^ 2 + 1 := by
    have h := mul_cBar_fst_eq hp
    have habs : ((phiPoly 0).eval (n : ℤ)).natAbs = n ^ 2 + 1 := by
      have hev : (phiPoly 0).eval (n : ℤ) = ((n ^ 2 + 1 : ℕ) : ℤ) := by
        rw [eval_phiPoly]; push_cast; ring
      rw [hev, Int.natAbs_natCast]
    rwa [habs] at h
  have heval_sum : ((phiPoly 0).eval ((m' + n : ℕ) : ℤ)).natAbs = (m + 2 * n + m') * m' := by
    have hev : (phiPoly 0).eval ((m' + n : ℕ) : ℤ) = (((m + 2 * n + m') * m' : ℕ) : ℤ) := by
      rw [eval_phiPoly]
      have hz : (m : ℤ) * m' = (n : ℤ) ^ 2 + 1 := by exact_mod_cast hmul
      push_cast; nlinarith
    rw [hev, Int.natAbs_natCast]
  ext
  · rw [tBar_fst, ← cBar_fst (phiPoly 0) p]
    change ((phiPoly 0).eval ((m' + n : ℕ) : ℤ)).natAbs / m' = m + 2 * n + m'
    rw [heval_sum, Nat.mul_div_left _ hm'_pos]
  · rw [tBar_snd, ← cBar_fst (phiPoly 0) p]

/-- Four-child ratio identity for `phiPoly 0` (`main.tex:1435-1441`). -/
theorem phi0_four_child_ratio_sum {p : ℕ × ℕ} (hp : p ∈ divisorPairs (phiPoly 0)) :
    let r : ℕ × ℕ → ℚ := fun x ↦ (x.2 : ℚ) / (x.1 : ℚ)
    let q := cBar (phiPoly 0) p
    r (sBar p) + r (tBar (phiPoly 0) p) + (r (sBar q) + r (tBar (phiPoly 0) q)) =
      3 + r p + r q := by
  intro r q
  have hf_ne := phiPoly_nonvanishing_of_nonneg (β := 0) le_rfl
  have hm_pos : 0 < p.1 := Nat.pos_of_ne_zero (fst_ne_zero_of_mem_divisorPairs hp (hf_ne p.2))
  have hq_mem : q ∈ divisorPairs (phiPoly 0) := cBar_mem_divisorPairs hp (Nat.ne_of_gt hm_pos)
  have hq_pos : 0 < q.1 := Nat.pos_of_ne_zero (cBar_fst_ne_zero hp (hf_ne p.2))
  have hinv : cBar (phiPoly 0) q = p := cBar_cBar_eq hp (hf_ne p.2)
  rw [tBar_phiPoly_zero_eq hp, tBar_phiPoly_zero_eq hq_mem, hinv]
  dsimp only [r]; rw [sBar_fst, sBar_snd, sBar_fst, sBar_snd, cBar_snd (phiPoly 0) p]
  have hm0 : (p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hq0 : (q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq_pos)
  have hsum0 : (p.1 : ℚ) + 2 * (p.2 : ℚ) + (q.1 : ℚ) ≠ 0 :=
    ne_of_gt (by positivity : (0 : ℚ) < (p.1 : ℚ) + 2 * (p.2 : ℚ) + (q.1 : ℚ))
  have hsum0' : (q.1 : ℚ) + 2 * (p.2 : ℚ) + (p.1 : ℚ) ≠ 0 :=
    ne_of_gt (by positivity : (0 : ℚ) < (q.1 : ℚ) + 2 * (p.2 : ℚ) + (p.1 : ℚ))
  push_cast; field_simp; ring

private lemma sum_map_const_rat {α : Type*} (l : List α) (c : ℚ) :
    (l.map fun _ ↦ c).sum = (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]; ring

private lemma sum_map_cBar_phi0Row (k : ℕ) (h : ℕ × ℕ → ℚ) :
    ((phi0Row k).map fun p ↦ h (cBar (phiPoly 0) p)).sum = ((phi0Row k).map h).sum := by
  have hmap : ((phi0Row k).map fun p ↦ h (cBar (phiPoly 0) p)) =
      ((phi0Row k).map (cBar (phiPoly 0))).map h := by rw [List.map_map]; rfl
  rw [hmap, ← phi0Row_reverse, List.map_reverse, List.sum_reverse]

/-- Exact ratio row-sum recurrence $R_{k+1}(\Phi_0) = R_k(\Phi_0) + 3 \cdot 2^{k - 1}$ in `ℚ`. -/
theorem rowSumR_succ (k : ℕ) : rowSumR (k + 1) = rowSumR k + 3 * (2 : ℚ) ^ ((k : ℤ) - 1) := by
  let r : ℕ × ℕ → ℚ := fun p ↦ (p.2 : ℚ) / (p.1 : ℚ)
  let childSum : ℕ × ℕ → ℚ := fun p ↦ r (sBar p) + r (tBar (phiPoly 0) p)
  have hstep : rowSumR (k + 1) = ((phi0Row k).map childSum).sum := by
    rw [rowSumR_def, phi0Row_succ, List.map_flatMap]
    simpa [r, childSum] using
      sum_flatMap_pair (phi0Row k) (fun p ↦ r (sBar p)) (fun p ↦ r (tBar (phiPoly 0) p))
  have hc_child := sum_map_cBar_phi0Row k childSum
  have hc_r : ((phi0Row k).map fun p ↦ r (cBar (phiPoly 0) p)).sum = rowSumR k :=
    sum_map_cBar_phi0Row k r
  have hpair : ((phi0Row k).map fun p ↦ childSum p + childSum (cBar (phiPoly 0) p)) =
      ((phi0Row k).map fun p ↦ (3 : ℚ) + (r p + r (cBar (phiPoly 0) p))) := by
    refine List.map_congr_left fun p hp ↦ ?_
    have h4 := phi0_four_child_ratio_sum (mem_phi0Row_divisorPairs hp)
    dsimp only [childSum, r] at h4 ⊢; linarith
  have hsum := congrArg List.sum hpair
  rw [sum_map_add (phi0Row k) childSum, sum_map_add (phi0Row k) (fun _ ↦ (3 : ℚ)),
    sum_map_add (phi0Row k) r, sum_map_const_rat, length_phi0Row, Nat.cast_pow, Nat.cast_ofNat,
    hc_child, hc_r, ← hstep, ← rowSumR_def] at hsum
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]; linarith

/-- Indexed-from-`1` form $R_k(\Phi_0) = R_{k-1}(\Phi_0) + 3 \cdot 2^{k - 2}$ (`main.tex:1419`). -/
theorem rowSumR_eq_sub_one_add {k : ℕ} (hk : 1 ≤ k) :
    rowSumR k = rowSumR (k - 1) + 3 * (2 : ℚ) ^ ((k : ℤ) - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by omega, rowSumR_succ]

/-- **Theorem `\label{phi0recursions}`** (`main.tex:1413-1421`): combined recursions and initial
conditions for $M_k(\Phi_0)$, $N_k(\Phi_0)$, and $R_k(\Phi_0)$. -/
theorem phi0_row_recursions :
    (rowSumM 0 = 1 ∧ rowSumM 1 = 3 ∧
      ∀ k : ℕ, 2 ≤ k →
        (rowSumM k : ℤ) = 5 * (rowSumM (k - 1) : ℤ) - 2 * (rowSumM (k - 2) : ℤ)) ∧
    (rowSumN 0 = 0 ∧ rowSumN 1 = 2 ∧
      ∀ k : ℕ, 2 ≤ k →
        (rowSumN k : ℤ) = 5 * (rowSumN (k - 1) : ℤ) - 2 * (rowSumN (k - 2) : ℤ)) ∧
    (rowSumR 0 = 0 ∧
      ∀ k : ℕ, 1 ≤ k → rowSumR k = rowSumR (k - 1) + 3 * (2 : ℚ) ^ ((k : ℤ) - 2)) := by
  refine ⟨⟨rowSumM_zero, rowSumM_one, fun k hk ↦ ?_⟩,
    ⟨rowSumN_zero, rowSumN_one, fun k hk ↦ ?_⟩,
    ⟨rowSumR_zero, fun k hk ↦ rowSumR_eq_sub_one_add hk⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simpa using rowSumM_add_two m
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; simpa using rowSumN_add_two m

end RowSumsAndRecursions

section ClosedFormsAndAverage

private lemma char_root_sq {s : ℝ} (hs : s ^ 2 = 17) :
    ((5 + s) / 2) ^ 2 = 5 * ((5 + s) / 2) - 2 := by
  have hid : ((5 + s) / 2) ^ 2 - (5 * ((5 + s) / 2) - 2) = (s ^ 2 - 17) / 4 := by ring
  linarith

/-- **Corollary `\label{closed_forms}` (first formula, `main.tex:1456-1457`)**: exact Binet-type
closed form for $M_k(\Phi_0)$. -/
theorem rowSumM_closed_form (k : ℕ) :
    (rowSumM k : ℝ) =
      (1 / 34 : ℝ) *
        (-((5 - Real.sqrt 17) / 2) ^ k * (-17 + Real.sqrt 17) +
          ((5 + Real.sqrt 17) / 2) ^ k * (17 + Real.sqrt 17)) := by
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsub : ((5 - Real.sqrt 17) / 2) ^ 2 = 5 * ((5 - Real.sqrt 17) / 2) - 2 := by
    simpa [sub_eq_add_neg] using char_root_sq (s := -Real.sqrt 17) (by rw [neg_sq]; exact hsq)
  have hadd := char_root_sq hsq
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [rowSumM_zero]; norm_num; ring
    · rw [rowSumM_one]; push_cast
      have hid : (1 / 34 : ℝ) * (-((5 - Real.sqrt 17) / 2) ^ 1 * (-17 + Real.sqrt 17) +
          ((5 + Real.sqrt 17) / 2) ^ 1 * (17 + Real.sqrt 17)) - 3 =
          (Real.sqrt 17 ^ 2 - 17) / 34 := by ring
      linarith
    · have hrec : (rowSumM (m + 2) : ℝ) = 5 * (rowSumM (m + 1) : ℝ) - 2 * (rowSumM m : ℝ) := by
        exact_mod_cast rowSumM_add_two m
      rw [hrec, ih (m + 1) (by omega), ih m (by omega), pow_add _ m 2, pow_add _ m 2,
        pow_succ _ m, pow_succ _ m, hsub, hadd]; ring

private lemma rowSumN_closed_form_aux (k : ℕ) :
    (rowSumN k : ℝ) =
      (2 / Real.sqrt 17) * (-((5 - Real.sqrt 17) / 2) ^ k + ((5 + Real.sqrt 17) / 2) ^ k) := by
  have hs : Real.sqrt 17 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsub : ((5 - Real.sqrt 17) / 2) ^ 2 = 5 * ((5 - Real.sqrt 17) / 2) - 2 := by
    simpa [sub_eq_add_neg] using char_root_sq (s := -Real.sqrt 17) (by rw [neg_sq]; exact hsq)
  have hadd := char_root_sq hsq
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [rowSumN_zero]; simp
    · rw [rowSumN_one]; push_cast; field_simp; ring
    · have hrec : (rowSumN (m + 2) : ℝ) = 5 * (rowSumN (m + 1) : ℝ) - 2 * (rowSumN m : ℝ) := by
        exact_mod_cast rowSumN_add_two m
      rw [hrec, ih (m + 1) (by omega), ih m (by omega), pow_add _ m 2, pow_add _ m 2,
        pow_succ _ m, pow_succ _ m, hsub, hadd]; ring

/-- **Corollary `\label{closed_forms}` (second formula, `main.tex:1461-1462`)**: exact closed form
$N_k(\Phi_0) = 2^{1 - k} (-(5 - \sqrt{17})^k + (5 + \sqrt{17})^k) / \sqrt{17}$. -/
theorem rowSumN_closed_form (k : ℕ) :
    (rowSumN k : ℝ) =
      (2 : ℝ) ^ (1 - (k : ℤ)) *
        (-(5 - Real.sqrt 17) ^ k + (5 + Real.sqrt 17) ^ k) / Real.sqrt 17 := by
  rw [rowSumN_closed_form_aux, div_pow, div_pow, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one,
    zpow_natCast]
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hs : Real.sqrt 17 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp

/-- **Corollary `\label{closed_forms}` (third formula, `main.tex:1467`)**: exact rational closed
form $R_k(\Phi_0) = \frac{3}{2} (2^k - 1)$. -/
theorem rowSumR_closed_form (k : ℕ) : rowSumR k = (3 / 2 : ℚ) * ((2 : ℚ) ^ k - 1) := by
  induction k with
  | zero => rw [rowSumR_zero]; norm_num
  | succ k ih =>
    rw [rowSumR_succ, ih, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one,
      _root_.pow_succ']; ring

/-- Real-cast version of `rowSumR_closed_form`. -/
theorem rowSumR_closed_form_real (k : ℕ) : (rowSumR k : ℝ) = (3 / 2 : ℝ) * ((2 : ℝ) ^ k - 1) := by
  rw [rowSumR_closed_form]; push_cast; ring

/-- **Corollary `\label{phi0average}`** (`main.tex:1474-1478`): $R_k(\Phi_0) / 2^k \to 3 / 2$. -/
theorem tendsto_rowSumR_div_two_pow :
    Filter.Tendsto (fun k : ℕ ↦ (rowSumR k : ℝ) / (2 : ℝ) ^ k)
      Filter.atTop (nhds (3 / 2 : ℝ)) := by
  have hfun : (fun k : ℕ ↦ (rowSumR k : ℝ) / (2 : ℝ) ^ k) =
      fun k : ℕ ↦ (3 / 2 : ℝ) - (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    funext k; rw [rowSumR_closed_form_real, one_div, inv_pow]
    have hpow : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp
  rw [hfun]
  have hzero : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub (hzero.const_mul (3 / 2 : ℝ))

end ClosedFormsAndAverage

section CalkinWilfAndSternBridges

/-- The Calkin–Wilf left-child map `Nat.cwLeft` coincides with `sBar` (`main.tex:1485`). -/
theorem cwLeft_eq_sBar : Nat.cwLeft = sBar := by funext ⟨a, b⟩; simp

/-- Node-by-node matrix bridge between `treeRow k` and `Nat.calkinWilfRow k` via `A *ᵥ ![1, 1]`. -/
theorem calkinWilfRow_eq_map_treeRow (k : ℕ) :
    Nat.calkinWilfRow k =
      (treeRow k).map fun A ↦
        (toNatMatrix A 0 0 + toNatMatrix A 0 1, toNatMatrix A 1 0 + toNatMatrix A 1 1) := by
  rw [Nat.calkinWilfRow_eq_map_range, treeRow_def, List.map_map]
  refine List.map_congr_left fun j _ ↦ ?_
  set idx : {m : ℕ // 1 ≤ m} := ⟨2 ^ k + j, Nat.le_add_right_of_le Nat.one_le_two_pow⟩
  have hvec := mulVec_toNatMatrix_treeEnum_one_one_eq_fusc idx
  have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue, mul_one, idx] at h0 h1
  exact Prod.ext h0.symm h1.symm

/-- First four Calkin–Wilf rows matching the diagram in `main.tex:1488-1519`. -/
theorem calkinWilfRow_first_four_rows :
    Nat.calkinWilfRow 0 = [(1, 1)] ∧ Nat.calkinWilfRow 1 = [(1, 2), (2, 1)] ∧
      Nat.calkinWilfRow 2 = [(1, 3), (3, 2), (2, 3), (3, 1)] ∧
      Nat.calkinWilfRow 3 =
        [(1, 4), (4, 3), (3, 5), (5, 2), (2, 5), (5, 3), (3, 4), (4, 1)] := by decide

/-- Coordinate-swap invariance of Calkin–Wilf row ratio sums. -/
theorem cwRowRatioSum_swap_eq (k : ℕ) :
    ((Nat.calkinWilfRow k).map fun p ↦ (p.2 : ℝ) / p.1).sum = Nat.cwRowRatioSum k := by
  have hmap : ((Nat.calkinWilfRow k).map fun p ↦ (p.2 : ℝ) / p.1) =
      ((Nat.calkinWilfRow k).map Prod.swap).map fun p ↦ (p.1 : ℝ) / p.2 := by
    rw [List.map_map]; rfl
  rw [hmap, ← Nat.calkinWilfRow_reverse, List.map_reverse, List.sum_reverse, Nat.cwRowRatioSum_def]

/-- **Mean-row comparison remark (`main.tex:1524-1528`)**: both $\Phi_0$ and $\mathcal{CW}$ have
limiting row ratio average $3 / 2$. -/
theorem tendsto_phi0_and_calkinWilf_row_averages :
    Filter.Tendsto (fun k : ℕ ↦ (rowSumR k : ℝ) / (2 : ℝ) ^ k)
        Filter.atTop (nhds (3 / 2 : ℝ)) ∧
      Filter.Tendsto (fun k : ℕ ↦ Nat.cwRowRatioSum k / (2 : ℝ) ^ k)
        Filter.atTop (nhds (3 / 2 : ℝ)) :=
  ⟨tendsto_rowSumR_div_two_pow, Nat.tendsto_cwRowRatioSum_div_two_pow⟩

/-- **Remark `\label{calkinwilfrationals}` (`main.tex:1530-1536`)**: `Nat.calkinWilfRat` sends the
$k$-th pair `(a, b)` to `a / b ∈ ℚ_{>0}`, bijects `{k : ℕ // 1 ≤ k}` onto `{q : ℚ // 0 < q}`, and
begins `1, 1/2, 2, 1/3, 3/2, 2/3`. -/
theorem calkinWilf_rat_enumeration :
    Function.Bijective Nat.calkinWilfRat ∧
      (∀ k : {k : ℕ // 1 ≤ k},
        (Nat.calkinWilfRat k : ℚ) =
          ((Nat.calkinWilfPair k).1 : ℚ) / ((Nat.calkinWilfPair k).2 : ℚ)) ∧
      (Nat.calkinWilfRat ⟨1, by decide⟩ : ℚ) = 1 ∧
      (Nat.calkinWilfRat ⟨2, by decide⟩ : ℚ) = 1 / 2 ∧
      (Nat.calkinWilfRat ⟨3, by decide⟩ : ℚ) = 2 ∧
      (Nat.calkinWilfRat ⟨4, by decide⟩ : ℚ) = 1 / 3 ∧
      (Nat.calkinWilfRat ⟨5, by decide⟩ : ℚ) = 3 / 2 ∧
      (Nat.calkinWilfRat ⟨6, by decide⟩ : ℚ) = 2 / 3 := by
  have hr1 : (Nat.calkinWilfRat ⟨1, by decide⟩ : ℚ) = 1 := by simp
  have hr2 : (Nat.calkinWilfRat ⟨2, by decide⟩ : ℚ) = 1 / 2 := by
    rw [show (⟨2, by decide⟩ : {k : ℕ // 1 ≤ k}) = ⟨2 * 1, by decide⟩ from rfl,
      Nat.calkinWilfRat_two_mul le_rfl, hr1]; norm_num
  have hr3 : (Nat.calkinWilfRat ⟨3, by decide⟩ : ℚ) = 2 := by
    rw [show (⟨3, by decide⟩ : {k : ℕ // 1 ≤ k}) = ⟨2 * 1 + 1, by decide⟩ from rfl,
      Nat.calkinWilfRat_two_mul_add_one le_rfl, hr1]; norm_num
  have hr4 : (Nat.calkinWilfRat ⟨4, by decide⟩ : ℚ) = 1 / 3 := by
    rw [show (⟨4, by decide⟩ : {k : ℕ // 1 ≤ k}) = ⟨2 * 2, by decide⟩ from rfl,
      Nat.calkinWilfRat_two_mul (by decide), hr2]; norm_num
  have hr5 : (Nat.calkinWilfRat ⟨5, by decide⟩ : ℚ) = 3 / 2 := by
    rw [show (⟨5, by decide⟩ : {k : ℕ // 1 ≤ k}) = ⟨2 * 2 + 1, by decide⟩ from rfl,
      Nat.calkinWilfRat_two_mul_add_one (by decide), hr2]; norm_num
  have hr6 : (Nat.calkinWilfRat ⟨6, by decide⟩ : ℚ) = 2 / 3 := by
    rw [show (⟨6, by decide⟩ : {k : ℕ // 1 ≤ k}) = ⟨2 * 3, by decide⟩ from rfl,
      Nat.calkinWilfRat_two_mul (by decide), hr3]; norm_num
  refine ⟨Nat.calkinWilfRat_bijective, fun k ↦ ?_, hr1, hr2, hr3, hr4, hr5, hr6⟩
  rw [Nat.coe_calkinWilfRat, Nat.calkinWilfPair_fst, Nat.calkinWilfPair_snd]

/-- Standard 0-indexed Stern diatomic (`Nat.fusc`, OEIS A002487) generation of Calkin–Wilf pairs
(`main.tex:1538-1548`). -/
theorem calkinWilf_stern_zero_indexed :
    Nat.fusc 0 = 0 ∧ Nat.fusc 1 = 1 ∧
      (∀ n : ℕ, Nat.fusc (2 * n) = Nat.fusc n) ∧
      (∀ n : ℕ, Nat.fusc (2 * n + 1) = Nat.fusc n + Nat.fusc (n + 1)) ∧
      (∀ k : {k : ℕ // 1 ≤ k}, Nat.calkinWilfPair k = (Nat.fusc k.1, Nat.fusc (k.1 + 1))) :=
  ⟨Nat.fusc_zero, Nat.fusc_one, Nat.fusc_two_mul, Nat.fusc_two_mul_add_one,
    Nat.calkinWilfPair_eq_fusc⟩

/-- 1-indexed Stern diatomic sequence $b(n) = \mathrm{fusc}(n - 1)$ ($n \ge 1$) matching
$b(1) = 0$ and $b(2) = 1$ in `main.tex:1545`. -/
def sternOneIndexed (n : ℕ) : ℕ := Nat.fusc (n - 1)

theorem sternOneIndexed_def (n : ℕ) : sternOneIndexed n = Nat.fusc (n - 1) := by rfl

@[simp, grind =]
theorem sternOneIndexed_one : sternOneIndexed 1 = 0 := by simp [sternOneIndexed_def]

@[simp, grind =]
theorem sternOneIndexed_two : sternOneIndexed 2 = 1 := by simp [sternOneIndexed_def]

/-- Odd-index recurrence `sternOneIndexed (2 * m - 1) = sternOneIndexed m` for `1 ≤ m`. -/
theorem sternOneIndexed_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    sternOneIndexed (2 * m - 1) = sternOneIndexed m := by
  rw [sternOneIndexed_def, sternOneIndexed_def, show 2 * m - 1 - 1 = 2 * (m - 1) by omega,
    Nat.fusc_two_mul]

/-- Even-index recurrence `sternOneIndexed (2 * m) = sternOneIndexed m + sternOneIndexed (m + 1)`
for `1 ≤ m`. -/
theorem sternOneIndexed_two_mul {m : ℕ} (hm : 1 ≤ m) :
    sternOneIndexed (2 * m) = sternOneIndexed m + sternOneIndexed (m + 1) := by
  rw [sternOneIndexed_def, sternOneIndexed_def, sternOneIndexed_def,
    show 2 * m - 1 = 2 * (m - 1) + 1 by omega, show m + 1 - 1 = (m - 1) + 1 by omega,
    Nat.fusc_two_mul_add_one]

/-- Row-by-row pair generation via `sternOneIndexed`. -/
theorem calkinWilfPair_eq_sternOneIndexed (k : {k : ℕ // 1 ≤ k}) :
    Nat.calkinWilfPair k = (sternOneIndexed (k.1 + 1), sternOneIndexed (k.1 + 2)) := by
  rw [Nat.calkinWilfPair_eq_fusc, sternOneIndexed_def, sternOneIndexed_def]; rfl

/-- Discrepancy witness for `main.tex:1540-1545`: no sequence `a : ℕ → ℕ` simultaneously satisfies
`a 1 = 0`, `a 2 = 1`, and `a (2 * n) = a n` for all `1 ≤ n`. -/
theorem stern_unshifted_one_indexed_discrepancy :
    ¬ ∃ a : ℕ → ℕ, a 1 = 0 ∧ a 2 = 1 ∧ ∀ n : ℕ, 1 ≤ n → a (2 * n) = a n := by
  rintro ⟨a, ha1, ha2, heven⟩; have h := heven 1 le_rfl; change a 2 = a 1 at h; omega

end CalkinWilfAndSternBridges

end Papers.arxiv_2405_03552
