module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "In How
   Ways Can You Play Stanley Solitaire?", arXiv:2406.15980, https://arxiv.org/abs/2406.15980.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15980.Defs
public import Papers.arxiv_2406_15980.LehmerSolitaire
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import PaperLib.Combinatorics.Young.EdelmanGreene.Vexillary
public import PaperLib.Combinatorics.Young.EdelmanGreene.Dominant
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import PaperLib.Combinatorics.PermutationPattern.Catalan

/-!
# Theorem 1, Stanley's Amazing Theorem, and the `231`-Avoiding Comment

This module formalizes the Young--Frobenius--MacMahon `(YFM)` hook-length equivalence, Stanley's
Amazing Theorem, Theorem 1, the Preface staircase formula, and the analysis of the `231`-avoiding
comment from Shalosh B. Ekhad and Doron Zeilberger,
*In How Ways Can You Play Stanley Solitaire?* (`arXiv:2406.15980v1`):

1. **Equivalence of `(YFM)` with `TauCeti.standardCount`** (`main.tex`, lines 146--150):
   `standardCount_partitionDiagram_mul_yfmDenominator`, `yfmDenominator_dvd_yfmNumerator`,
   `standardCount_partitionDiagram_eq_yfmFormula`, and
   `cast_standardCount_partitionDiagram_eq_yfmFormulaRat`.
2. **Stanley's Amazing Theorem** (`main.tex`, lines 153--157, citing `[St, Cor. 4.2]`):
   `stanleyLambda`, `stanleyMuTranspose`, `stanleyMu`, `stanley_amazing_theorem`,
   `stanley_amazing_theorem_yfm`, and `stanley_amazing_theorem_of_eq`.
3. **Theorem 1 and Preface staircase formula** (`main.tex`, lines 43--52 and 142--165):
   `strictDominantPermOfPartition`, `theorem_one`, `theorem_one_mul_denominator`,
   `theorem_one_rat`, `theorem_one_nonvacuous`,
   `solitaireCount_staircasePosition_eq_yfmFormula`,
   `solitaireCount_staircasePosition_eq_standardCount_staircase`, and
   `cardReducedWords_revPerm_eq_standardCount_staircase`.
4. **Analysis of the `231`-avoiding comment** (`main.tex`, lines 195--198):
   `card_avoidsPerm231_eq_catalan`, `solitaireCount_permuted_eq_yfmFormula_of_avoids_perm2143`,
   `solitaireCount_comp_perm_eq_yfmFormula_of_avoids_perm2143`,
   `comment_231_counterexample_weak_k3`, `comment_231_counterexample_strict_k4`,
   `comment_231_not_forall_weak`, `comment_231_not_forall_strict`,
   `comment_231_standing_nonvacuous`, and `comment_non_231_example_213`.
-/

public section

namespace Papers.arxiv_2406_15980

open Finset TauCeti

/-! ### Part 1: Young Diagram of a Partition and the `(YFM)` Formula -/

/-- A pairwise non-increasing list `a : List ℕ` defines an antitone indexing function on
`Fin a.length`. -/
theorem antitone_getElem_of_pairwise {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) :
    Antitone (fun i : Fin a.length ↦ a[i.1]) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp ha) i.1 j.1 i.2 j.2 hlt

/-- The Young diagram associated to a weakly decreasing list of pile sizes `a = [a₁, ..., aₖ]`
with `a.Pairwise (· ≥ ·)` (`main.tex`, lines 144--156). -/
@[expose] def partitionDiagram (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin a.length ↦ a[i.1]) (antitone_getElem_of_pairwise ha)

/-- Defining equation for `partitionDiagram`. -/
theorem partitionDiagram_def (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    partitionDiagram a ha =
      YoungDiagram.ofRowLensFin (fun i : Fin a.length ↦ a[i.1])
        (antitone_getElem_of_pairwise ha) := rfl

@[simp, grind =]
theorem rowLen_partitionDiagram (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) (i : Fin a.length) :
    (partitionDiagram a ha).rowLen i.1 = a[i.1] := by
  rw [partitionDiagram_def]
  exact YoungDiagram.rowLen_ofRowLensFin _ _ i

@[simp, grind =]
theorem rowLen_partitionDiagram_eq_zero_of_le (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) {i : ℕ}
    (hi : a.length ≤ i) :
    (partitionDiagram a ha).rowLen i = 0 := by
  rw [partitionDiagram_def]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

theorem colLen_zero_partitionDiagram_le (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    (partitionDiagram a ha).colLen 0 ≤ a.length := by
  rw [partitionDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

@[simp, grind =]
theorem betaNumber_partitionDiagram (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) (i : Fin a.length) :
    (partitionDiagram a ha).betaNumber a.length i.1 = a[i.1] + (a.length - 1 - i.1) := by
  rw [YoungDiagram.betaNumber_def, rowLen_partitionDiagram]

@[simp, grind =]
theorem card_partitionDiagram (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    (partitionDiagram a ha).card = a.sum := by
  rw [partitionDiagram_def, YoungDiagram.card_ofRowLensFin]
  have hofFn : List.ofFn (fun i : Fin a.length ↦ a[i.1]) = a := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp
  rw [← List.sum_ofFn, hofFn]

private theorem prod_betaNumber_factorial_partitionDiagram (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    (∏ i ∈ Finset.range a.length, ((partitionDiagram a ha).betaNumber a.length i).factorial) =
      yfmDenominator a := by
  rw [← Fin.prod_univ_eq_prod_range
    (fun i ↦ ((partitionDiagram a ha).betaNumber a.length i).factorial) a.length,
    yfmDenominator_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [betaNumber_partitionDiagram]

private theorem prod_betaNumber_diff_partitionDiagram (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    (∏ k ∈ Finset.range a.length, ∏ l ∈ Finset.Ico (k + 1) a.length,
      ((partitionDiagram a ha).betaNumber a.length k -
        (partitionDiagram a ha).betaNumber a.length l)) =
      ∏ i : Fin a.length, ∏ j ∈ Finset.Ioi i, ((a[i.1] + j.1) - (a[j.1] + i.1)) := by
  rw [← Fin.prod_univ_eq_prod_range
    (fun k ↦ ∏ l ∈ Finset.Ico (k + 1) a.length,
      ((partitionDiagram a ha).betaNumber a.length k -
        (partitionDiagram a ha).betaNumber a.length l)) a.length]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  symm
  refine Finset.prod_bij (fun (j : Fin a.length) _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ioi, Fin.lt_def] at hj
    exact Finset.mem_Ico.mpr ⟨hj, j.2⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro l hl
    rw [Finset.mem_Ico] at hl
    exact ⟨⟨l, hl.2⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr hl.1), rfl⟩
  · intro j hj
    rw [Finset.mem_Ioi] at hj
    have hge : a[j.1] ≤ a[i.1] := antitone_getElem_of_pairwise ha (le_of_lt hj)
    have hlt : i.1 < j.1 := Fin.lt_def.mp hj
    have hj_lt : j.1 < a.length := j.2
    rw [betaNumber_partitionDiagram a ha i, betaNumber_partitionDiagram a ha j]
    omega

/-- The Young--Frobenius--MacMahon identity `f^λ * yfmDenominator a = yfmNumerator a` for the
Young diagram `partitionDiagram a ha` (`main.tex`, lines 148--150). -/
theorem standardCount_partitionDiagram_mul_yfmDenominator (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    TauCeti.standardCount (partitionDiagram a ha) * yfmDenominator a = yfmNumerator a := by
  have h := TauCeti.standardCount_mul_prod_factorial_betaNumber (partitionDiagram a ha)
    (colLen_zero_partitionDiagram_le a ha)
  rw [prod_betaNumber_factorial_partitionDiagram a ha, card_partitionDiagram a ha,
    prod_betaNumber_diff_partitionDiagram a ha, ← yfmNumerator_def] at h
  exact h

/-- For any non-increasing list `a : List ℕ`, `yfmDenominator a` divides `yfmNumerator a`, so the
natural-number division in `yfmFormula a` is exact (`main.tex`, lines 148--150). -/
theorem yfmDenominator_dvd_yfmNumerator (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    yfmDenominator a ∣ yfmNumerator a :=
  ⟨TauCeti.standardCount (partitionDiagram a ha),
    by rw [mul_comm, standardCount_partitionDiagram_mul_yfmDenominator a ha]⟩

/-- The number of standard Young tableaux of shape `partitionDiagram a ha` is given by the
Young--Frobenius--MacMahon formula `yfmFormula a` (`main.tex`, lines 148--150). -/
theorem standardCount_partitionDiagram_eq_yfmFormula (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    TauCeti.standardCount (partitionDiagram a ha) = yfmFormula a := by
  rw [yfmFormula_def, ← standardCount_partitionDiagram_mul_yfmDenominator a ha,
    Nat.mul_div_cancel _ (yfmDenominator_pos a)]

/-- Rational form of the Young--Frobenius--MacMahon formula `(YFM)` for the number of standard
Young tableaux of shape `partitionDiagram a ha` (`main.tex`, lines 148--150). -/
theorem cast_standardCount_partitionDiagram_eq_yfmFormulaRat
    (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    (TauCeti.standardCount (partitionDiagram a ha) : ℚ) = yfmFormulaRat a := by
  have hmul : (TauCeti.standardCount (partitionDiagram a ha) : ℚ) * (yfmDenominator a : ℚ) =
      (yfmNumerator a : ℚ) := by
    exact_mod_cast standardCount_partitionDiagram_mul_yfmDenominator a ha
  have hden_ne : (yfmDenominator a : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (yfmDenominator_pos a)
  rw [eq_div_iff_mul_eq hden_ne |>.symm] at hmul
  rw [hmul, yfmNumerator_def, yfmDenominator_def, yfmFormulaRat_def, Nat.cast_mul, Nat.cast_prod,
    Nat.cast_prod, mul_div_right_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ioi] at hj
  have hge : a[j.1] ≤ a[i.1] := antitone_getElem_of_pairwise ha (le_of_lt hj)
  have hlt : i.1 < j.1 := Fin.lt_def.mp hj
  have hsub : a[j.1] + i.1 ≤ a[i.1] + j.1 := by omega
  rw [Nat.cast_sub hsub, Nat.cast_add, Nat.cast_add]
  ring

/-! ### Part 2: Stanley's Amazing Theorem (`main.tex`, Lines 153--157) -/

/-- Stanley's right-inversion partition `λ(w)` (`[St, p. 367]`, `main.tex`, line 155), obtained by
sorting the Lehmer code of `w` in weakly decreasing order. -/
@[expose] def stanleyLambda {n : ℕ} (w : Equiv.Perm (Fin n)) : YoungDiagram :=
  EdelmanGreene.rightInversionDiagram w

/-- Defining equation for `stanleyLambda`. -/
theorem stanleyLambda_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    stanleyLambda w = EdelmanGreene.rightInversionDiagram w := rfl

/-- Stanley's transposed left-inversion partition `μ(w)` (`[St, p. 367]`, `main.tex`, line 155),
defined as the conjugate of the left-inversion diagram of `w`. -/
@[expose] def stanleyMuTranspose {n : ℕ} (w : Equiv.Perm (Fin n)) : YoungDiagram :=
  (EdelmanGreene.leftInversionDiagram w).transpose

/-- Defining equation for `stanleyMuTranspose`. -/
theorem stanleyMuTranspose_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    stanleyMuTranspose w = (EdelmanGreene.leftInversionDiagram w).transpose := rfl

/-- Stanley's transposed left-inversion partition `μ(w)` (`[St, p. 367]`, `main.tex`, line 155). -/
public abbrev stanleyMu {n : ℕ} (w : Equiv.Perm (Fin n)) : YoungDiagram :=
  stanleyMuTranspose w

/-- Defining equation for `stanleyMu`. -/
theorem stanleyMu_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    stanleyMu w = (EdelmanGreene.leftInversionDiagram w).transpose := rfl

/-- Stanley's condition `λ(w) = μ(w)` holds if and only if `w` is `2143`-avoiding (vexillary). -/
theorem stanleyLambda_eq_stanleyMuTranspose_iff {n : ℕ} (w : Equiv.Perm (Fin n)) :
    stanleyLambda w = stanleyMuTranspose w ↔ w.AvoidsPattern PatternPerm.perm2143 := by
  rw [stanleyLambda_def, stanleyMuTranspose_def,
    ← EdelmanGreene.leftInversionDiagram_eq_transpose_rightInversionDiagram_iff]
  constructor
  · intro h
    rw [h, YoungDiagram.transpose_transpose]
  · intro h
    rw [h, YoungDiagram.transpose_transpose]

private theorem card_filter_lt_getElem_eq_countP (l : List ℕ) (k : ℕ) :
    (Finset.univ.filter fun i : Fin l.length ↦ k < l[i.1]).card =
      l.countP (fun x ↦ decide (k < x)) := by
  have hofFn : List.ofFn (fun i : Fin l.length ↦ l[i.1]) = l := by
    refine List.ext_getElem (by simp) fun i _ _ ↦ by simp
  conv_rhs => rw [← hofFn, List.countP_ofFn]
  congr 1

/-- The `k`-th column length of `partitionDiagram a ha` equals the number of entries of `a` strictly
greater than `k`. -/
@[simp, grind =]
theorem colLen_partitionDiagram (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) (k : ℕ) :
    (partitionDiagram a ha).colLen k = a.countP (fun x ↦ decide (k < x)) := by
  rw [← card_filter_lt_getElem_eq_countP]
  have hfilt :
      (Finset.univ.filter fun i : Fin a.length ↦ k < a[i.1]) =
        Finset.univ.filter fun i : Fin a.length ↦ i.1 < (partitionDiagram a ha).colLen k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← rowLen_partitionDiagram a ha i, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_colLen]
  rw [hfilt]
  have hcol_le : (partitionDiagram a ha).colLen k ≤ a.length :=
    ((partitionDiagram a ha).colLen_anti 0 k (Nat.zero_le k)).trans
      (colLen_zero_partitionDiagram_le a ha)
  symm
  conv_rhs => rw [← Finset.card_range ((partitionDiagram a ha).colLen k)]
  refine Finset.card_bij (fun (i : Fin a.length) _ ↦ i.1) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Finset.mem_range.mpr hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext h
  · intro r hr
    rw [Finset.mem_range] at hr
    exact ⟨⟨r, Nat.lt_of_lt_of_le hr hcol_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩

/-- For any permutation `w : Equiv.Perm (Fin n)` whose Lehmer code agrees with a list `l : List ℕ`
of length `l.length ≤ n` padded with trailing zeroes, the `k`-th column length of `stanleyLambda w`
is the number of entries of `l` strictly greater than `k`. -/
theorem colLen_stanleyLambda_of_lehmerCode_eq_getD {n : ℕ} {l : List ℕ} {w : Equiv.Perm (Fin n)}
    (hlen : l.length ≤ n) (hw : ∀ i : Fin n, w.lehmerCode i = l.getD i.1 0) (k : ℕ) :
    (stanleyLambda w).colLen k = l.countP (fun x ↦ decide (k < x)) := by
  rw [stanleyLambda_def, EdelmanGreene.colLen_rightInversionDiagram,
    ← card_filter_lt_getElem_eq_countP]
  refine Finset.card_bij
    (fun (i : Fin n) (hi : i ∈ Finset.univ.filter fun j : Fin n ↦ k < w.lehmerCode j) ↦
      (⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw] at hi
        by_contra hge
        rw [List.getD_eq_default l 0 (not_lt.mp hge)] at hi
        exact Nat.not_lt_zero k hi⟩ : Fin l.length)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw] at hi ⊢
    have hlt : i.1 < l.length := by
      by_contra hge
      rw [List.getD_eq_default l 0 (not_lt.mp hge)] at hi
      exact Nat.not_lt_zero k hi
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj_iff.mp h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hlen⟩, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.2, Option.getD_some]
    exact hj

/-- If the Lehmer code of `w : Equiv.Perm (Fin n)` is a rearrangement `l` of a non-increasing list
`a` padded with trailing zeroes, then `stanleyLambda w = partitionDiagram a ha`. -/
theorem stanleyLambda_eq_partitionDiagram_of_perm {n : ℕ} {a l : List ℕ}
    (ha : a.Pairwise (· ≥ ·)) (hperm : l.Perm a) {w : Equiv.Perm (Fin n)}
    (hlen : l.length ≤ n) (hw : ∀ i : Fin n, w.lehmerCode i = l.getD i.1 0) :
    stanleyLambda w = partitionDiagram a ha := by
  refine YoungDiagram.ext (Finset.ext fun ⟨r, k⟩ ↦ ?_)
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    colLen_stanleyLambda_of_lehmerCode_eq_getD hlen hw k, hperm.countP_eq,
    colLen_partitionDiagram a ha k]

/-- If the Lehmer code of `w : Equiv.Perm (Fin n)` agrees with a non-increasing list `a` padded with
trailing zeroes, then `stanleyLambda w = partitionDiagram a ha`. -/
theorem stanleyLambda_eq_partitionDiagram {n : ℕ} {a : List ℕ} (ha : a.Pairwise (· ≥ ·))
    {w : Equiv.Perm (Fin n)} (hlen : a.length ≤ n)
    (hw : ∀ i : Fin n, w.lehmerCode i = a.getD i.1 0) :
    stanleyLambda w = partitionDiagram a ha :=
  stanleyLambda_eq_partitionDiagram_of_perm ha (List.Perm.refl a) hlen hw

/-- **Stanley's Amazing Theorem** (`[St, Cor. 4.2, p. 368]`, `main.tex`, lines 154--156): if
`stanleyLambda w = stanleyMuTranspose w`, then both the number of reduced words of `w` and the
number of ways to play Stanley Solitaire on `permPosition w` equal the number of standard Young
tableaux `TauCeti.standardCount (stanleyLambda w)`. -/
theorem stanley_amazing_theorem {n : ℕ} {w : Equiv.Perm (Fin n)}
    (h : stanleyLambda w = stanleyMuTranspose w) :
    cardReducedWords n w = TauCeti.standardCount (stanleyLambda w) ∧
      solitaireCount (permPosition w) = TauCeti.standardCount (stanleyLambda w) := by
  have htr : EdelmanGreene.leftInversionDiagram w =
      (EdelmanGreene.rightInversionDiagram w).transpose := by
    have h' := congrArg YoungDiagram.transpose h
    rw [stanleyLambda_def, stanleyMuTranspose_def, YoungDiagram.transpose_transpose] at h'
    exact h'.symm
  have hred : cardReducedWords n w = TauCeti.standardCount (stanleyLambda w) := by
    change Fintype.card {ω : List (Fin (n - 1)) //
        (permCoxeterSystem n).IsReduced ω ∧ (permCoxeterSystem n).wordProd ω = w} =
      TauCeti.standardCount (stanleyLambda w)
    rw [EdelmanGreene.card_reducedWords_eq_standardCount_of_leftInversionDiagram_eq_transpose htr,
      ← TauCeti.standardCount_transpose, ← stanleyMuTranspose_def, ← h]
  refine ⟨hred, ?_⟩
  rw [solitaireCount_permPosition_eq_cardReducedWords, hred]

/-- **Stanley's Amazing Theorem in `(YFM)` Form** (`main.tex`, lines 154--156): if
`stanleyLambda w = stanleyMuTranspose w` and `stanleyLambda w = partitionDiagram a ha`, then the
number of reduced words of `w` and the number of ways to play Stanley Solitaire on `permPosition w`
are given by `yfmFormula a`. -/
theorem stanley_amazing_theorem_yfm {n : ℕ} {w : Equiv.Perm (Fin n)} {a : List ℕ}
    (ha : a.Pairwise (· ≥ ·)) (h : stanleyLambda w = stanleyMuTranspose w)
    (hlam : stanleyLambda w = partitionDiagram a ha) :
    cardReducedWords n w = yfmFormula a ∧
      solitaireCount (permPosition w) = yfmFormula a := by
  obtain ⟨h1, h2⟩ := stanley_amazing_theorem h
  rw [hlam, standardCount_partitionDiagram_eq_yfmFormula a ha] at h1 h2
  exact ⟨h1, h2⟩

/-- **Stanley's Amazing Theorem** (`[St, Cor. 4.2, p. 368]`, `main.tex`, lines 154--156): if
`stanleyLambda w` and `stanleyMu w` are both equal to `partitionDiagram a ha`, then both
`cardReducedWords n w` and `solitaireCount (permPosition w)` equal `yfmFormula a`. -/
theorem stanley_amazing_theorem_of_eq {n : ℕ} {w : Equiv.Perm (Fin n)} {a : List ℕ}
    (ha : a.Pairwise (· ≥ ·)) (hlam : stanleyLambda w = partitionDiagram a ha)
    (hmu : stanleyMu w = partitionDiagram a ha) :
    cardReducedWords n w = yfmFormula a ∧
      solitaireCount (permPosition w) = yfmFormula a :=
  stanley_amazing_theorem_yfm ha (hlam.trans hmu.symm) hlam

/-! ### Part 3: Theorem 1 and Proof (`main.tex`, Lines 142--165) -/

/-- For any list `a : List ℕ`, every entry `a.getD i 0` (`i < a.length + a.sum + 1`) satisfies the
Lehmer code bound `a.getD i 0 < (a.length + a.sum + 1) - i`. -/
theorem getD_lt_length_add_sum_add_one_sub (a : List ℕ)
    (i : Fin (a.length + a.sum + 1)) :
    a.getD i.1 0 < a.length + a.sum + 1 - i.1 := by
  by_cases hi : i.1 < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have hle : a[i.1] ≤ a.sum := List.le_sum_of_mem (List.getElem_mem hi)
    omega
  · rw [List.getD_eq_default a 0 (not_lt.mp hi)]
    omega

private theorem antitone_getD_of_pairwise {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) :
    Antitone (fun i : ℕ ↦ a.getD i 0) := by
  intro i j hij
  dsimp only
  by_cases hj : j < a.length
  · have hi : i < a.length := Nat.lt_of_le_of_lt hij hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.getD_some, Option.getD_some]
    exact @antitone_getElem_of_pairwise a ha ⟨i, hi⟩ ⟨j, hj⟩ hij
  · rw [List.getD_eq_default a 0 (not_lt.mp hj)]
    exact Nat.zero_le _

/-- The dominant (`132`-avoiding) permutation associated to a non-increasing pile configuration
`a : List ℕ` (`main.tex`, lines 160--165). -/
@[expose] noncomputable def dominantPermOfPartition (a : List ℕ) :
    Equiv.Perm (Fin (a.length + a.sum + 1)) :=
  permOfPosition (a.length + a.sum + 1) a (getD_lt_length_add_sum_add_one_sub a)

/-- Defining equation for `dominantPermOfPartition`. -/
theorem dominantPermOfPartition_def (a : List ℕ) :
    dominantPermOfPartition a =
      permOfPosition (a.length + a.sum + 1) a (getD_lt_length_add_sum_add_one_sub a) := rfl

theorem avoidsPattern_perm132_dominantPermOfPartition {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) :
    (dominantPermOfPartition a).AvoidsPattern PatternPerm.perm132 := by
  rw [← EdelmanGreene.antitone_lehmerCode_iff_avoidsPattern_perm132]
  intro i j hij
  rw [dominantPermOfPartition_def, lehmerCode_permOfPosition, lehmerCode_permOfPosition]
  exact antitone_getD_of_pairwise ha hij

theorem stanleyLambda_dominantPermOfPartition_eq_stanleyMuTranspose
    {a : List ℕ} (ha : a.Pairwise (· ≥ ·)) :
    stanleyLambda (dominantPermOfPartition a) =
      stanleyMuTranspose (dominantPermOfPartition a) :=
  (stanleyLambda_eq_stanleyMuTranspose_iff _).mpr
    (EdelmanGreene.avoidsPattern_perm2143_of_avoidsPattern_perm132
      (avoidsPattern_perm132_dominantPermOfPartition ha))

theorem stanleyLambda_dominantPermOfPartition_eq_partitionDiagram
    (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    stanleyLambda (dominantPermOfPartition a) = partitionDiagram a ha :=
  stanleyLambda_eq_partitionDiagram ha (by omega)
    (lehmerCode_permOfPosition (a.length + a.sum + 1) a (getD_lt_length_add_sum_add_one_sub a))

private theorem getElem_add_sub_le_of_pairwise_gt {a : List ℕ} (hstrict : a.Pairwise (· > ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < a.length) :
    a[j] + (j - i) ≤ a[i] := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hj_lt : j < a.length := Nat.lt_of_succ_lt hj
      have hij' : i ≤ j := Nat.lt_succ_iff.mp hlt
      have hstep : a[j + 1] < a[j] :=
        (List.pairwise_iff_getElem.mp hstrict) j (j + 1) hj_lt hj (Nat.lt_succ_self j)
      have ih' := ih hij' hj_lt
      omega

private theorem val_apply_eq_lehmerCode_add_card_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (σ r).val =
      σ.lehmerCode r + (Finset.univ.filter fun q : Fin n ↦ q < r ∧ σ q < σ r).card := by
  rw [Equiv.Perm.lehmerCode_def]
  have hdisj : Disjoint
      (Finset.univ.filter fun q : Fin n ↦ r < q ∧ σ q < σ r)
      (Finset.univ.filter fun q : Fin n ↦ q < r ∧ σ q < σ r) := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    exact lt_asymm h1.1 h2.1
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter fun q : Fin n ↦ r < q ∧ σ q < σ r) ∪
        (Finset.univ.filter fun q : Fin n ↦ q < r ∧ σ q < σ r) =
      Finset.univ.filter fun q : Fin n ↦ σ q < σ r := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hne : q ≠ r := fun heq ↦ by subst heq; exact lt_irrefl _ h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hlt, h⟩
      · exact Or.inl ⟨hgt, h⟩
  rw [hunion, ← Finset.card_image_of_injective _ σ.injective]
  have himg : (Finset.univ.filter fun q : Fin n ↦ σ q < σ r).image σ = Finset.Iio (σ r) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ hq, fun hv ↦ ⟨σ.symm v, by simpa using hv, σ.apply_symm_apply v⟩⟩
  rw [himg, Fin.card_Iio]

/-- For a strictly decreasing list `a : List ℕ`, every entry `a.getD i 0` (`i < a.headD 0 + 1`)
satisfies the tight Lehmer code bound `a.getD i 0 < a.headD 0 + 1 - i`. -/
theorem getD_lt_headD_add_one_sub {a : List ℕ} (hstrict : a.Pairwise (· > ·))
    (i : Fin (a.headD 0 + 1)) :
    a.getD i.1 0 < a.headD 0 + 1 - i.1 := by
  by_cases hi : i.1 < a.length
  · have h0 : 0 < a.length := Nat.zero_lt_of_lt hi
    have hhead : a.headD 0 = a[0] := by
      cases a with
      | nil => simp at h0
      | cons x xs => rfl
    have hgap := getElem_add_sub_le_of_pairwise_gt hstrict (Nat.zero_le i.1) hi
    rw [← hhead] at hgap
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    omega
  · rw [List.getD_eq_default a 0 (not_lt.mp hi)]
    omega

/-- The explicit dominant (`132`-avoiding) permutation on `Fin (a.headD 0 + 1)` associated to a
strictly decreasing list `a = [a₁, ..., aₖ]` (`main.tex`, lines 161--165), whose first `k` values
in `0`-based indexing are `a₁, ..., aₖ` (corresponding to `a₁ + 1, ..., aₖ + 1` in `1`-based
indexing) followed by the remaining elements in increasing order. -/
@[expose] noncomputable def strictDominantPermOfPartition (a : List ℕ)
    (hstrict : a.Pairwise (· > ·)) : Equiv.Perm (Fin (a.headD 0 + 1)) :=
  permOfPosition (a.headD 0 + 1) a (getD_lt_headD_add_one_sub hstrict)

/-- Defining equation for `strictDominantPermOfPartition`. -/
theorem strictDominantPermOfPartition_def (a : List ℕ) (hstrict : a.Pairwise (· > ·)) :
    strictDominantPermOfPartition a hstrict =
      permOfPosition (a.headD 0 + 1) a (getD_lt_headD_add_one_sub hstrict) := rfl

/-- The first `k = a.length` values of `strictDominantPermOfPartition a hstrict` in `0`-based
indexing are `a[0], ..., a[k - 1]` (corresponding to `a₁ + 1, ..., aₖ + 1` in `main.tex`,
line 163). -/
theorem strictDominantPermOfPartition_apply_lt {a : List ℕ} (hstrict : a.Pairwise (· > ·))
    (i : Fin a.length) (hi : i.1 < a.headD 0 + 1) :
    (strictDominantPermOfPartition a hstrict ⟨i.1, hi⟩).val = a[i.1] := by
  let n : ℕ := a.headD 0 + 1
  let w : Equiv.Perm (Fin n) := strictDominantPermOfPartition a hstrict
  have hstrong : ∀ r : ℕ, ∀ (hr : r < a.length) (hr' : r < n), (w ⟨r, hr'⟩).val = a[r] := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr hr'
      let rFin : Fin n := ⟨r, hr'⟩
      let S : Finset (Fin n) :=
        Finset.univ.filter fun q : Fin n ↦ q < rFin ∧ w q < w rFin
      have hval : (w rFin).val = a[r] + S.card := by
        have hcode : w.lehmerCode rFin = a[r] := by
          dsimp only [w]
          rw [strictDominantPermOfPartition_def, lehmerCode_permOfPosition,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
        rw [val_apply_eq_lehmerCode_add_card_lt w rFin, hcode]
      have hcard_zero : S.card = 0 := by
        by_contra hne
        have hpos : 0 < S.card := Nat.pos_of_ne_zero hne
        have himg : S.image Fin.val ⊆ Finset.Ico (r + 1 - S.card) r := by
          intro x hx
          rw [Finset.mem_image] at hx
          rcases hx with ⟨q, hqS, rfl⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hqS
          rcases hqS with ⟨hqr, hwq⟩
          change q.val < r at hqr
          have hq_len : q.val < a.length := Nat.lt_trans hqr hr
          have hq_val : (w q).val = a[q.val] := by
            simpa using ih q.val hqr hq_len q.isLt
          have hgap : a[r] + (r - q.val) ≤ a[q.val] :=
            getElem_add_sub_le_of_pairwise_gt hstrict (Nat.le_of_lt hqr) hr
          have hw_lt : (w q).val < (w rFin).val := hwq
          rw [Finset.mem_Ico]
          omega
        have hle := Finset.card_le_card himg
        rw [Finset.card_image_of_injective S Fin.val_injective, Nat.card_Ico] at hle
        omega
      rw [hval, hcard_zero, add_zero]
  exact hstrong i.1 i.2 hi

private theorem length_le_headD_add_one {a : List ℕ} (hstrict : a.Pairwise (· > ·)) :
    a.length ≤ a.headD 0 + 1 := by
  cases a with
  | nil => simp
  | cons x xs =>
    have hlt : xs.length < (x :: xs).length := by simp
    have hgap := getElem_add_sub_le_of_pairwise_gt hstrict (Nat.zero_le xs.length) hlt
    have h0 : (x :: xs)[0] = x := rfl
    rw [h0] at hgap
    simp only [List.headD_cons, List.length_cons]
    omega

/-- The right-inversion partition `stanleyLambda` of `strictDominantPermOfPartition a hstrict`
equals `partitionDiagram a` (`main.tex`, line 165). -/
theorem stanleyLambda_strictDominantPermOfPartition (a : List ℕ)
    (hstrict : a.Pairwise (· > ·)) :
    stanleyLambda (strictDominantPermOfPartition a hstrict) =
      partitionDiagram a (hstrict.imp (fun h ↦ Nat.le_of_lt h)) :=
  stanleyLambda_eq_partitionDiagram (hstrict.imp (fun h ↦ Nat.le_of_lt h))
    (length_le_headD_add_one hstrict)
    (lehmerCode_permOfPosition (a.headD 0 + 1) a (getD_lt_headD_add_one_sub hstrict))

/-- The transposed left-inversion partition `stanleyMu` of
`strictDominantPermOfPartition a hstrict` equals `partitionDiagram a` (`main.tex`, line 165). -/
theorem stanleyMu_strictDominantPermOfPartition (a : List ℕ)
    (hstrict : a.Pairwise (· > ·)) :
    stanleyMu (strictDominantPermOfPartition a hstrict) =
      partitionDiagram a (hstrict.imp (fun h ↦ Nat.le_of_lt h)) := by
  have ha : a.Pairwise (· ≥ ·) := hstrict.imp (fun h ↦ Nat.le_of_lt h)
  have hav132 : (strictDominantPermOfPartition a hstrict).AvoidsPattern PatternPerm.perm132 := by
    rw [← EdelmanGreene.antitone_lehmerCode_iff_avoidsPattern_perm132]
    intro i j hij
    rw [strictDominantPermOfPartition_def, lehmerCode_permOfPosition, lehmerCode_permOfPosition]
    exact antitone_getD_of_pairwise ha hij
  have heq : stanleyLambda (strictDominantPermOfPartition a hstrict) =
      stanleyMu (strictDominantPermOfPartition a hstrict) :=
    (stanleyLambda_eq_stanleyMuTranspose_iff _).mpr
      (EdelmanGreene.avoidsPattern_perm2143_of_avoidsPattern_perm132 hav132)
  rw [← heq, stanleyLambda_strictDominantPermOfPartition a hstrict]

/-- **Theorem 1** (`main.tex`, lines 142--151): for any non-increasing position
`a = [a₁, ..., aₖ]` (`a₁ ≥ a₂ ≥ ... ≥ aₖ`), the number of ways to play Stanley Solitaire starting
from `a` is given by the Young--Frobenius--MacMahon formula `yfmFormula a`. -/
theorem theorem_one (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    solitaireCount a = yfmFormula a := by
  rw [solitaireCount_eq_cardReducedWords_permOfPosition
    (getD_lt_length_add_sum_add_one_sub a) (by omega), ← dominantPermOfPartition_def]
  exact (stanley_amazing_theorem_yfm ha
    (stanleyLambda_dominantPermOfPartition_eq_stanleyMuTranspose ha)
    (stanleyLambda_dominantPermOfPartition_eq_partitionDiagram a ha)).1

/-- Multiplicative form of **Theorem 1** (`main.tex`, lines 142--151):
`solitaireCount a * yfmDenominator a = yfmNumerator a`. -/
theorem theorem_one_mul_denominator (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    solitaireCount a * yfmDenominator a = yfmNumerator a := by
  rw [theorem_one a ha, ← standardCount_partitionDiagram_eq_yfmFormula a ha,
    standardCount_partitionDiagram_mul_yfmDenominator a ha]

/-- Rational form of **Theorem 1** (`main.tex`, lines 142--151):
`(solitaireCount a : ℚ) = yfmFormulaRat a`. -/
theorem theorem_one_rat (a : List ℕ) (ha : a.Pairwise (· ≥ ·)) :
    (solitaireCount a : ℚ) = yfmFormulaRat a := by
  rw [theorem_one a ha, ← standardCount_partitionDiagram_eq_yfmFormula a ha,
    cast_standardCount_partitionDiagram_eq_yfmFormulaRat a ha]

/-- Joint-hypothesis non-vacuity witness for **Theorem 1** (`main.tex`, lines 142--151) on the
strictly decreasing positive partition `a = [4, 2, 1]`. -/
theorem theorem_one_nonvacuous :
    let a : List ℕ := [4, 2, 1]
    IsNormalizedPosition a ∧
      (∀ x ∈ a, 0 < x) ∧
      a.Pairwise (· ≥ ·) ∧
      a.Pairwise (· > ·) ∧
      yfmDenominator a ∣ yfmNumerator a ∧
      solitaireCount a = yfmFormula a ∧
      solitaireCount a = 35 := by
  dsimp only
  have hweak : ([4, 2, 1] : List ℕ).Pairwise (· ≥ ·) := by decide
  have hstrict : ([4, 2, 1] : List ℕ).Pairwise (· > ·) := by decide
  refine ⟨rfl, by simp, hweak, hstrict,
    yfmDenominator_dvd_yfmNumerator [4, 2, 1] hweak,
    theorem_one [4, 2, 1] hweak, by decide⟩

theorem pairwise_staircasePosition (n : ℕ) : (staircasePosition n).Pairwise (· ≥ ·) := by
  rw [staircasePosition_def, List.pairwise_reverse]
  exact ((List.pairwise_lt_range (n := n)).imp (fun h ↦ Nat.le_of_lt h)).drop

/-- Preface staircase formula (`main.tex`, lines 43--52): the number of ways to play Stanley
Solitaire from the staircase position `[n - 1, n - 2, ..., 1]` is given by `(YFM)`. -/
theorem solitaireCount_staircasePosition_eq_yfmFormula (n : ℕ) :
    solitaireCount (staircasePosition n) = yfmFormula (staircasePosition n) :=
  theorem_one (staircasePosition n) (pairwise_staircasePosition n)

/-- Preface staircase Young-tableau theorem (`main.tex`, lines 49--50): the number of ways to play
Stanley Solitaire from the staircase position `[n - 1, n - 2, ..., 1]` equals the number of
standard Young tableaux of staircase shape `[n - 1, n - 2, ..., 1]`. -/
theorem solitaireCount_staircasePosition_eq_standardCount_staircase (n : ℕ) :
    solitaireCount (staircasePosition n) =
      TauCeti.standardCount
        (partitionDiagram (staircasePosition n) (pairwise_staircasePosition n)) := by
  rw [solitaireCount_staircasePosition_eq_yfmFormula, standardCount_partitionDiagram_eq_yfmFormula]

/-- Preface staircase theorem (`main.tex`, lines 43--50): the number of reduced decompositions of
the longest permutation `Fin.revPerm : Equiv.Perm (Fin n)` equals the number of standard Young
tableaux of staircase shape `[n - 1, n - 2, ..., 1]`. -/
theorem cardReducedWords_revPerm_eq_standardCount_staircase (n : ℕ) :
    cardReducedWords n (Fin.revPerm : Equiv.Perm (Fin n)) =
      TauCeti.standardCount
        (partitionDiagram (staircasePosition n) (pairwise_staircasePosition n)) := by
  rw [← solitaireCount_staircasePosition_eq_cardReducedWords_revPerm,
    solitaireCount_staircasePosition_eq_standardCount_staircase]

/-! ### Part 4: Analysis of the `231`-Avoiding Comment (`main.tex`, Lines 195--198) -/

/-- The number of `231`-avoiding permutations of length `k` is the Catalan number `C_k`
(`main.tex`, line 195). -/
theorem card_avoidsPerm231_eq_catalan (k : ℕ) :
    (Equiv.Perm.avoidsFinset k PatternPerm.perm231).card = catalan k :=
  Equiv.Perm.card_avoidsFinset_perm231 k

/-- **Vexillary Rearrangement Theorem for Stanley Solitaire**: if `l` is a rearrangement of a
non-increasing position `a` (`l.Perm a`) such that the associated permutation
`w = permOfPosition n l hl` is `2143`-avoiding (vexillary, equivalently
`stanleyLambda w = stanleyMuTranspose w`), then `solitaireCount l = yfmFormula a`. -/
theorem solitaireCount_permuted_eq_yfmFormula_of_avoids_perm2143 {n : ℕ} {a l : List ℕ}
    (ha : a.Pairwise (· ≥ ·)) (hperm : l.Perm a) (hlen : l.length ≤ n)
    (hl : ∀ i : Fin n, l.getD i.1 0 < n - i.1)
    (hav : (permOfPosition n l hl).AvoidsPattern PatternPerm.perm2143) :
    solitaireCount l = yfmFormula a := by
  rw [solitaireCount_eq_cardReducedWords_permOfPosition hl hlen]
  exact (stanley_amazing_theorem_yfm ha
    ((stanleyLambda_eq_stanleyMuTranspose_iff _).mpr hav)
    (stanleyLambda_eq_partitionDiagram_of_perm ha hperm hlen
      (lehmerCode_permOfPosition n l hl))).1

private theorem pairwise_ofFn_of_antitone {k : ℕ} {a : Fin k → ℕ} (ha : Antitone a) :
    (List.ofFn a).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact ha (Fin.le_def.mpr (Nat.le_of_lt hij))

private theorem ofFn_comp_perm {k : ℕ} (a : Fin k → ℕ) (π : Equiv.Perm (Fin k)) :
    (List.ofFn (a ∘ π)).Perm (List.ofFn a) := by
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  refine List.Perm.map a ?_
  refine (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange k).map π.injective) (List.nodup_finRange k)).mpr fun x ↦ ?_
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨π.symm x, π.apply_symm_apply x⟩

/-- **Function-Indexed Vexillary Rearrangement Corollary**: for an antitone tuple `a : Fin k → ℕ`
and a permutation `π : Equiv.Perm (Fin k)`, if `permOfPosition n (List.ofFn (a ∘ π)) hl` is
`2143`-avoiding (vexillary), then
`solitaireCount (List.ofFn (a ∘ π)) = yfmFormula (List.ofFn a)`. -/
theorem solitaireCount_comp_perm_eq_yfmFormula_of_avoids_perm2143
    {n k : ℕ} {a : Fin k → ℕ} (ha : Antitone a) {π : Equiv.Perm (Fin k)}
    (hlen : k ≤ n) (hl : ∀ i : Fin n, (List.ofFn (a ∘ π)).getD i.1 0 < n - i.1)
    (hav : (permOfPosition n (List.ofFn (a ∘ π)) hl).AvoidsPattern PatternPerm.perm2143) :
    solitaireCount (List.ofFn (a ∘ π)) = yfmFormula (List.ofFn a) :=
  solitaireCount_permuted_eq_yfmFormula_of_avoids_perm2143
    (pairwise_ofFn_of_antitone ha) (ofFn_comp_perm a π)
    (by simpa [List.length_ofFn] using hlen) hl hav

/-- The permutation `[1, 3, 2]` in `Equiv.Perm (Fin 3)` (transposing indices `1` and `2`), which is
`231`-avoiding. -/
@[expose] def perm132Fin3 : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

/-- Defining equation for `perm132Fin3`. -/
theorem perm132Fin3_def : perm132Fin3 = Equiv.swap 1 2 := rfl

/-- The permutation `[1, 4, 3, 2]` in `Equiv.Perm (Fin 4)` (transposing indices `1` and `3`), which
is `231`-avoiding. -/
@[expose] def perm1432Fin4 : Equiv.Perm (Fin 4) :=
  Equiv.swap 1 3

/-- Defining equation for `perm1432Fin4`. -/
theorem perm1432Fin4_def : perm1432Fin4 = Equiv.swap 1 3 := rfl

/-- Disproof of the unrestricted `231`-avoiding comment for `k = 3` under weak inequalities
`a₁ ≥ a₂ ≥ a₃ > 0` (`main.tex`, lines 195--196): for `a = ![2, 2, 1]` and the `231`-avoiding
permutation `π = perm132Fin3` (`[1, 3, 2]`), the permuted position is `[2, 1, 2]`, for which
`solitaireCount [2, 1, 2] = 11 ≠ 5 = yfmFormula [2, 2, 1]`. -/
theorem comment_231_counterexample_weak_k3 :
    let a : Fin 3 → ℕ := ![2, 2, 1]
    perm132Fin3.AvoidsPattern PatternPerm.perm231 ∧
      List.ofFn (a ∘ perm132Fin3) = [2, 1, 2] ∧
      solitaireCount [2, 1, 2] = 11 ∧
      yfmFormula [2, 2, 1] = 5 ∧
      solitaireCount (List.ofFn (a ∘ perm132Fin3)) ≠ yfmFormula (List.ofFn a) := by
  decide

/-- Literal universal negation of the `231`-avoiding comment under weak antitone inequalities
(`main.tex`, lines 195--196). -/
theorem comment_231_not_forall_weak :
    ¬ (∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → Antitone a →
      ∀ π : Equiv.Perm (Fin k), π.AvoidsPattern PatternPerm.perm231 →
        solitaireCount (List.ofFn (a ∘ π)) = yfmFormula (List.ofFn a)) := by
  intro hall
  let a : Fin 3 → ℕ := ![2, 2, 1]
  have hpos : ∀ i : Fin 3, 0 < a i := by decide
  have hanti : Antitone a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  obtain ⟨hav, _, _, _, hne⟩ := comment_231_counterexample_weak_k3
  exact hne (hall 3 a hpos hanti perm132Fin3 hav)

/-- Disproof of the unrestricted `231`-avoiding comment for `k = 4` under strict inequalities
`a₁ > a₂ > a₃ > a₄ > 0` (`main.tex`, lines 195--196): for `a = ![4, 3, 2, 1]` and the `231`-avoiding
permutation `π = perm1432Fin4` (`[1, 4, 3, 2]`), the permuted position `[4, 1, 2, 3]` has
`solitaireCount [4, 1, 2, 3] = 1293 ≠ 768 = yfmFormula [4, 3, 2, 1]`. -/
theorem comment_231_counterexample_strict_k4 :
    let a : Fin 4 → ℕ := ![4, 3, 2, 1]
    perm1432Fin4.AvoidsPattern PatternPerm.perm231 ∧
      List.ofFn (a ∘ perm1432Fin4) = [4, 1, 2, 3] ∧
      solitaireCount [4, 1, 2, 3] = 1293 ∧
      yfmFormula [4, 3, 2, 1] = 768 ∧
      solitaireCount (List.ofFn (a ∘ perm1432Fin4)) ≠ yfmFormula (List.ofFn a) := by
  decide

/-- Literal universal negation of the `231`-avoiding comment under strict antitone inequalities
(`main.tex`, lines 195--196). -/
theorem comment_231_not_forall_strict :
    ¬ (∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → StrictAnti a →
      ∀ π : Equiv.Perm (Fin k), π.AvoidsPattern PatternPerm.perm231 →
        solitaireCount (List.ofFn (a ∘ π)) = yfmFormula (List.ofFn a)) := by
  intro hall
  let a : Fin 4 → ℕ := ![4, 3, 2, 1]
  have hpos : ∀ i : Fin 4, 0 < a i := by decide
  have hstrict : StrictAnti a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [a]
  obtain ⟨hav, _, _, _, hne⟩ := comment_231_counterexample_strict_k4
  exact hne (hall 4 a hpos hstrict perm1432Fin4 hav)

/-- Standing-hypothesis non-vacuity witness for the `231`-avoiding comment (`main.tex`,
lines 195--196) on `k = 3`, `a = ![3, 2, 1]`, and `π = 1`. -/
theorem comment_231_standing_nonvacuous :
    let a : Fin 3 → ℕ := ![3, 2, 1]
    let π : Equiv.Perm (Fin 3) := 1
    (∀ i, 0 < a i) ∧
      Antitone a ∧
      StrictAnti a ∧
      π.AvoidsPattern PatternPerm.perm231 ∧
      solitaireCount (List.ofFn (a ∘ π)) = yfmFormula (List.ofFn a) ∧
      solitaireCount (List.ofFn (a ∘ π)) = 16 := by
  refine ⟨by decide, fun i j hij ↦ ?_, fun i j hij ↦ ?_, by decide, by decide, by decide⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all

/-- Non-`231`-avoiding example (`main.tex`, lines 198 and 208--215): rearranging `[3, 2, 1]` by the
`231`-containing permutation `[2, 3, 1]` yields `[2, 1, 3]`, which has
`solitaireCount [2, 1, 3] = 26 ≠ 16 = yfmFormula [3, 2, 1]`. -/
theorem comment_non_231_example_213 :
    let a : Fin 3 → ℕ := ![3, 2, 1]
    let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    π.ContainsPattern PatternPerm.perm231 ∧
      List.ofFn (a ∘ π) = [2, 1, 3] ∧
      solitaireCount [2, 1, 3] = 26 ∧
      yfmFormula [3, 2, 1] = 16 ∧
      solitaireCount (List.ofFn (a ∘ π)) ≠ yfmFormula (List.ofFn a) := by
  decide

end Papers.arxiv_2406_15980
