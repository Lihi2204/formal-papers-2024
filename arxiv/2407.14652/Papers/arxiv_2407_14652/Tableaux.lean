module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Bhattacharya, "The monomial
   expansion formula for Hall-Littlewood $P$-polynomials", arXiv:2407.14652,
   https://arxiv.org/abs/2407.14652. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.TableauCriterion
public import Mathlib.Data.List.Chain
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.Order.Interval.Finset.Fin

/-!
# Weights, Columns, Semistandard Fillings, and Bounded SSYT Equivalence

This module develops the combinatorial foundations for the monomial expansion of Hall--Littlewood
$P$-polynomials (`arXiv:2407.14652`): dominant weights, fundamental weights, the associated
`YoungDiagram` and its column-length decomposition, columns $B(\varpi_\ell)$ with the symmetric
group action, column partial order, highest-weight column, and sign function $\sigma^j_C$, as well
as column-strict fillings, semistandardness, highest-weight tableaux $T^0_\lambda$, the suffix
reflection operator $\Omega^j_k$, and the content-preserving bijection with
`TauCeti.BoundedSSYT`.

## Main declarations

* `Papers.arxiv_2407_14652.IsDominant`, `IsDominantNat`, `weightToInt`, `fundWeightNat`,
  `fundWeight`, `weightLen`, `youngDiagramOfWeight`, `colLensOfWeight`:
  dominant weights, fundamental weights $\varpi_k$, partition length $\ell(\lambda)$, canonical
  Young diagrams, and column-length decompositions $\lambda = \sum \varpi_{\ell_i}$.
* `Papers.arxiv_2407_14652.Col`, `colVec`, `colVecNat`, `colAct`, `hwCol`, `colSum`, `colSign`:
  columns of length $\ell$ as subsets of `Fin n`, the $S_n$-action, comparison with adjacent
  transpositions, highest-weight columns with descent induction measure, and signs $\sigma^j_C$.
* `Papers.arxiv_2407_14652.ColPairSSYT`, `IsPartitionShape`, `IsSemistandard`, `fillingShape`,
  `fillingContent`, `fillingContentInt`, `hwTableau`, `omegaAct`:
  column-strict fillings ordered left-to-right, pairwise and chain semistandardness, shape and
  content weights, highest-weight tableaux $T^0_\lambda$, and the operator $\Omega^j_k$.
* `Papers.arxiv_2407_14652.ssytEquivBoundedSSYT`, `content_ssytEquivBoundedSSYT`,
  `ssytEquivBoundedSSYT_hwTableau`, `instFintypeSSYT`:
  the canonical bijection between semistandard column-strict fillings of shape $\lambda$ and
  `TauCeti.BoundedSSYT n (youngDiagramOfWeight λ hλ)`, preserving content and highest-weight
  tableaux.

## Source correspondence

Compiled source: `Klostermann_arxiv.tex` (`arXiv:2407.14652`):

* `\label{Znplusdef}`, `\label{varpikdef}` (§2.5): `IsDominant`, `IsDominantNat`, `fundWeightNat`,
  `fundWeight`.
* `\label{columndef}`, `\label{lemma:sjEcomparison}` (§2.6): `Col`,
  `colVec`, `colAct`, `colAct_transposition_lt_iff`, `colAct_transposition_gt_iff`,
  `colAct_transposition_eq_self_iff`.
* §4.1--§4.2: `weightLen`, `youngDiagramOfWeight`, `colLensOfWeight`, `ColPairSSYT`,
  `IsPartitionShape`, `IsSemistandard`, `fillingShape`, `fillingContent`, `ssytEquivBoundedSSYT`.
* §6.1--§6.2: `hwCol`, `hwTableau`, `colSign`, `omegaAct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14652

open TauCeti TauCeti.BraidGroup

/-! ### Dominant weights, fundamental weights, and Young diagrams -/

section WeightsAndDiagrams

variable {n : ℕ}

/-- A weight `μ : Fin n → ℤ` is dominant if its coordinates are weakly decreasing. -/
def IsDominant (μ : Fin n → ℤ) : Prop := Antitone μ

@[simp] theorem isDominant_iff (μ : Fin n → ℤ) : IsDominant μ ↔ Antitone μ := Iff.rfl

/-- A nonnegative weight `lam : Fin n → ℕ` is dominant if its coordinates are weakly decreasing. -/
def IsDominantNat (lam : Fin n → ℕ) : Prop := Antitone lam

@[simp] theorem isDominantNat_iff (lam : Fin n → ℕ) : IsDominantNat lam ↔ Antitone lam := Iff.rfl

/-- Coerce a nonnegative weight `Fin n → ℕ` pointwise into `Fin n → ℤ`. -/
def weightToInt (lam : Fin n → ℕ) : Fin n → ℤ := fun i ↦ (lam i : ℤ)

theorem weightToInt_def (lam : Fin n → ℕ) : weightToInt lam = fun i ↦ (lam i : ℤ) := (rfl)

@[simp]
theorem weightToInt_apply (lam : Fin n → ℕ) (i : Fin n) : weightToInt lam i = (lam i : ℤ) := (rfl)

@[simp]
theorem weightToInt_zero : weightToInt (0 : Fin n → ℕ) = 0 := by funext i; simp

@[simp]
theorem weightToInt_add (lam μ : Fin n → ℕ) :
    weightToInt (lam + μ) = weightToInt lam + weightToInt μ := by funext i; simp

/-- A nonnegative weight is dominant if and only if its integer coercion is dominant. -/
theorem isDominant_weightToInt_iff (lam : Fin n → ℕ) :
    IsDominant (weightToInt lam) ↔ IsDominantNat lam := by
  simp only [isDominant_iff, isDominantNat_iff]
  exact ⟨fun h _ _ hij ↦ Nat.cast_le.mp (h hij), fun h _ _ hij ↦ Nat.cast_le.mpr (h hij)⟩

/-- The `k`-th fundamental weight `ϖ_k` in `ℕ^n`: `1` in the first `k` coordinates and `0`
elsewhere. -/
def fundWeightNat (n k : ℕ) : Fin n → ℕ := fun i ↦ if i.1 < k then 1 else 0

theorem fundWeightNat_def (n k : ℕ) :
    fundWeightNat n k = fun i ↦ if i.1 < k then 1 else 0 := (rfl)

@[simp]
theorem fundWeightNat_apply (n k : ℕ) (i : Fin n) :
    fundWeightNat n k i = if i.1 < k then 1 else 0 := (rfl)

@[simp]
theorem fundWeightNat_zero (n : ℕ) : fundWeightNat n 0 = 0 := by funext i; simp

/-- Every fundamental weight in `ℕ^n` is weakly decreasing. -/
theorem antitone_fundWeightNat (n k : ℕ) : Antitone (fundWeightNat n k) := by
  intro i j hij
  have : i.1 ≤ j.1 := hij
  simp only [fundWeightNat_apply]; split_ifs <;> omega

/-- The `k`-th fundamental weight `ϖ_k` in `ℤ^n`: `1` in the first `k` coordinates and `0`
elsewhere. -/
def fundWeight (n k : ℕ) : Fin n → ℤ := fun i ↦ if i.1 < k then 1 else 0

theorem fundWeight_def (n k : ℕ) : fundWeight n k = fun i ↦ if i.1 < k then 1 else 0 := (rfl)

@[simp]
theorem fundWeight_apply (n k : ℕ) (i : Fin n) :
    fundWeight n k i = if i.1 < k then 1 else 0 := (rfl)

@[simp]
theorem fundWeight_zero (n : ℕ) : fundWeight n 0 = 0 := by funext i; simp

@[simp]
theorem weightToInt_fundWeightNat (n k : ℕ) :
    weightToInt (fundWeightNat n k) = fundWeight n k := by
  funext i; simp only [weightToInt_apply, fundWeightNat_apply, fundWeight_apply]; split_ifs <;> simp

/-- Every fundamental weight in `ℤ^n` is weakly decreasing. -/
theorem antitone_fundWeight (n k : ℕ) : Antitone (fundWeight n k) := by
  rw [← weightToInt_fundWeightNat]
  exact (isDominant_weightToInt_iff _).mpr (antitone_fundWeightNat n k)

private theorem card_filter_val_lt (n k : ℕ) :
    (Finset.univ.filter fun x : Fin n ↦ x.1 < k).card = min k n := by
  simpa [Equiv.Perm.prefixImage_def] using Equiv.Perm.card_prefixImage (1 : Equiv.Perm (Fin n)) k

private theorem nat_eq_of_lt_iff {a b : ℕ} (h : ∀ k : ℕ, k < a ↔ k < b) : a = b :=
  le_antisymm (not_lt.mp fun hgt ↦ (not_lt.mpr le_rfl) ((h _).mp hgt))
    (not_lt.mp fun hgt ↦ (not_lt.mpr le_rfl) ((h _).mpr hgt))

private theorem mem_filter_of_downward_iff_lt_card {P : Fin n → Prop} [DecidablePred P]
    (hP : ∀ ⦃i j : Fin n⦄, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ i.1 < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hle := Finset.card_le_card (s := Finset.Iic i) (t := Finset.univ.filter P) fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP (Finset.mem_Iic.mp hj) hi⟩
    rw [Fin.card_Iic] at hle; omega
  · intro hlt
    by_contra hni
    have hle := Finset.card_le_card (s := Finset.univ.filter P) (t := Finset.Iio i) fun j hj ↦ by
      rw [Finset.mem_Iio]
      by_contra hge
      exact hni (hP (not_lt.mp hge) (Finset.mem_filter.mp hj).2)
    rw [Fin.card_Iio] at hle; omega

/-- The length `ℓ(λ)` of a nonnegative weight `lam : Fin n → ℕ`, counting its positive parts. -/
def weightLen (lam : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ 0 < lam i).card

theorem weightLen_def (lam : Fin n → ℕ) :
    weightLen lam = (Finset.univ.filter fun i : Fin n ↦ 0 < lam i).card := (rfl)

@[simp]
theorem weightLen_zero (n : ℕ) : weightLen (0 : Fin n → ℕ) = 0 := by simp [weightLen_def]

/-- The length of a weight on `Fin n` is at most `n`. -/
theorem weightLen_le (lam : Fin n → ℕ) : weightLen lam ≤ n := by
  simpa only [weightLen_def, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ 0 < lam i)

/-- The length of the fundamental weight `ϖ_k` in `ℕ^n` is `min k n`. -/
theorem weightLen_fundWeightNat (n k : ℕ) : weightLen (fundWeightNat n k) = min k n := by
  rw [weightLen_def, ← card_filter_val_lt n k]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, fundWeightNat_apply]
  split_ifs <;> omega

/-- For an antitone weight `lam`, coordinate `i` is positive if and only if `i < weightLen lam`. -/
theorem lt_weightLen_iff {lam : Fin n → ℕ} (hlam : Antitone lam) (i : Fin n) :
    i.1 < weightLen lam ↔ 0 < lam i :=
  (mem_filter_of_downward_iff_lt_card
    (fun _ _ hij hj ↦ lt_of_lt_of_le hj (hlam hij)) i).symm

/-- A nonnegative weight has length `0` if and only if it is identically `0`. -/
theorem weightLen_eq_zero_iff {lam : Fin n → ℕ} : weightLen lam = 0 ↔ lam = 0 := by
  rw [weightLen_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h i _ ↦ by simp [h]⟩
  have := h (Finset.mem_univ i); simp only [Pi.zero_apply]; omega

/-- Adding `ϖ_k` (`k ≤ n`) to a dominant weight of length at most `k` produces length `k`. -/
theorem weightLen_add_fundWeightNat {k : ℕ} (hk : k ≤ n) {μ : Fin n → ℕ} (hμ : Antitone μ)
    (hlen : weightLen μ ≤ k) : weightLen (fundWeightNat n k + μ) = k := by
  rw [weightLen_def]
  trans (Finset.univ.filter fun x : Fin n ↦ x.1 < k).card
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, fundWeightNat_apply]
    have := (lt_weightLen_iff hμ i).symm; split_ifs <;> omega
  · rw [card_filter_val_lt, min_eq_left hk]

/-- The canonical Mathlib `YoungDiagram` associated to a weakly decreasing weight `lam : Fin n → ℕ`,
whose `i`-th row has length `lam i` for `i < n` and `0` for `i ≥ n`. -/
def youngDiagramOfWeight (lam : Fin n → ℕ) (hlam : Antitone lam) : YoungDiagram :=
  YoungDiagram.ofRowLens ((List.finRange n).map lam) <|
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_map, List.getElem_finRange]
      exact hlam (Fin.le_def.mpr hij.le)).sortedGE

/-- Membership in `youngDiagramOfWeight lam hlam`. -/
theorem mem_youngDiagramOfWeight {lam : Fin n → ℕ} (hlam : Antitone lam) {i j : ℕ} :
    (i, j) ∈ youngDiagramOfWeight lam hlam ↔ ∃ hi : i < n, j < lam ⟨i, hi⟩ := by
  change (i, j) ∈ YoungDiagram.ofRowLens ((List.finRange n).map lam) _ ↔ _
  rw [YoungDiagram.mem_ofRowLens]
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
  exact ⟨fun ⟨h, hj⟩ ↦ ⟨h, hj⟩, fun ⟨h, hj⟩ ↦ ⟨h, hj⟩⟩

/-- The `i`-th row length of `youngDiagramOfWeight lam hlam` is `lam i` for `i < n` and `0`
otherwise. -/
theorem rowLen_youngDiagramOfWeight {lam : Fin n → ℕ} (hlam : Antitone lam) (i : ℕ) :
    (youngDiagramOfWeight lam hlam).rowLen i = if h : i < n then lam ⟨i, h⟩ else 0 := by
  refine nat_eq_of_lt_iff fun j ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_youngDiagramOfWeight]
  split_ifs with h
  · exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨h, hj⟩⟩
  · exact ⟨fun ⟨hi, _⟩ ↦ absurd hi h, fun hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- The `c`-th column length of `youngDiagramOfWeight lam hlam` counts the parts of `lam`
strictly exceeding `c`. -/
theorem colLen_youngDiagramOfWeight {lam : Fin n → ℕ} (hlam : Antitone lam) (c : ℕ) :
    (youngDiagramOfWeight lam hlam).colLen c =
      (Finset.univ.filter fun i : Fin n ↦ c < lam i).card := by
  set S := Finset.univ.filter fun i : Fin n ↦ c < lam i
  have hSle : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
  refine nat_eq_of_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_youngDiagramOfWeight]
  refine ⟨fun ⟨hi, hci⟩ ↦ (mem_filter_of_downward_iff_lt_card
    (fun _ _ hxy hy ↦ lt_of_lt_of_le hy (hlam hxy)) ⟨i, hi⟩).mp hci, fun hi ↦ ?_⟩
  have hin : i < n := lt_of_lt_of_le hi hSle
  exact ⟨hin, (mem_filter_of_downward_iff_lt_card
    (fun _ _ hxy hy ↦ lt_of_lt_of_le hy (hlam hxy)) ⟨i, hin⟩).mpr hi⟩

/-- The length of column `0` of `youngDiagramOfWeight lam hlam` is `weightLen lam`. -/
theorem colLen_zero_youngDiagramOfWeight {lam : Fin n → ℕ} (hlam : Antitone lam) :
    (youngDiagramOfWeight lam hlam).colLen 0 = weightLen lam :=
  colLen_youngDiagramOfWeight hlam 0

/-- The length of column `0` of `youngDiagramOfWeight lam hlam` is at most `n`. -/
theorem colLen_zero_youngDiagramOfWeight_le {lam : Fin n → ℕ} (hlam : Antitone lam) :
    (youngDiagramOfWeight lam hlam).colLen 0 ≤ n :=
  colLen_zero_youngDiagramOfWeight hlam ▸ weightLen_le lam

/-- The Young diagram of the zero weight is `⊥`. -/
theorem youngDiagramOfWeight_zero (h0 : Antitone (0 : Fin n → ℕ)) :
    youngDiagramOfWeight (0 : Fin n → ℕ) h0 = ⊥ := by
  ext ⟨i, j⟩; simp [mem_youngDiagramOfWeight]

/-- The list of column lengths of `youngDiagramOfWeight lam hlam`, read from left to right. -/
def colLensOfWeight (lam : Fin n → ℕ) (hlam : Antitone lam) : List ℕ :=
  (List.range ((youngDiagramOfWeight lam hlam).rowLen 0)).map
    (youngDiagramOfWeight lam hlam).colLen

theorem colLensOfWeight_def (lam : Fin n → ℕ) (hlam : Antitone lam) :
    colLensOfWeight lam hlam =
      (List.range ((youngDiagramOfWeight lam hlam).rowLen 0)).map
        (youngDiagramOfWeight lam hlam).colLen := (rfl)

/-- The number of columns of `youngDiagramOfWeight lam hlam` is `lam 0` (or `0` when `n = 0`). -/
theorem length_colLensOfWeight (lam : Fin n → ℕ) (hlam : Antitone lam) :
    (colLensOfWeight lam hlam).length = if h : 0 < n then lam ⟨0, h⟩ else 0 := by
  rw [colLensOfWeight_def, List.length_map, List.length_range, rowLen_youngDiagramOfWeight]

/-- The length of `colLensOfWeight lam hlam` equals the length of the top row of the diagram. -/
theorem length_colLensOfWeight_eq_rowLen (lam : Fin n → ℕ) (hlam : Antitone lam) :
    (colLensOfWeight lam hlam).length = (youngDiagramOfWeight lam hlam).rowLen 0 := by
  rw [colLensOfWeight_def, List.length_map, List.length_range]

/-- Reading the `c`-th entry of `colLensOfWeight lam hlam` gives the `c`-th column length. -/
theorem getElem_colLensOfWeight (lam : Fin n → ℕ) (hlam : Antitone lam) {c : ℕ}
    (hc : c < (colLensOfWeight lam hlam).length) :
    (colLensOfWeight lam hlam)[c] = (youngDiagramOfWeight lam hlam).colLen c := by
  simp only [colLensOfWeight_def, List.getElem_map, List.getElem_range]

/-- The zero weight has an empty list of column lengths. -/
@[simp]
theorem colLensOfWeight_zero (h0 : Antitone (0 : Fin n → ℕ)) :
    colLensOfWeight (0 : Fin n → ℕ) h0 = [] := by
  rw [List.eq_nil_iff_length_eq_zero, length_colLensOfWeight]; split_ifs <;> rfl

/-- `colLensOfWeight lam hlam` is empty if and only if `lam = 0`. -/
theorem colLensOfWeight_eq_nil_iff {lam : Fin n → ℕ} (hlam : Antitone lam) :
    colLensOfWeight lam hlam = [] ↔ lam = 0 := by
  rw [List.eq_nil_iff_length_eq_zero, length_colLensOfWeight]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; split_ifs <;> rfl⟩
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [dite_eq_left hn] at h
  have hle : lam i ≤ lam ⟨0, hn⟩ := hlam (Fin.le_def.mpr (Nat.zero_le _))
  simp only [Pi.zero_apply]; omega

/-- The column lengths of `youngDiagramOfWeight lam hlam` are pairwise weakly decreasing. -/
theorem colLensOfWeight_pairwise (lam : Fin n → ℕ) (hlam : Antitone lam) :
    (colLensOfWeight lam hlam).Pairwise (· ≥ ·) := by
  rw [colLensOfWeight_def]
  exact (List.pairwise_lt_range.imp le_of_lt).map _ fun _ _ h ↦
    (youngDiagramOfWeight lam hlam).colLen_anti _ _ h

/-- The column lengths of `youngDiagramOfWeight lam hlam` form a weakly decreasing chain. -/
theorem colLensOfWeight_chain (lam : Fin n → ℕ) (hlam : Antitone lam) :
    (colLensOfWeight lam hlam).IsChain (· ≥ ·) :=
  (colLensOfWeight_pairwise lam hlam).isChain

/-- Every column length in `colLensOfWeight lam hlam` lies in `[1, n]`. -/
theorem mem_colLensOfWeight_bounds {lam : Fin n → ℕ} (hlam : Antitone lam) {k : ℕ}
    (hk : k ∈ colLensOfWeight lam hlam) : 1 ≤ k ∧ k ≤ n := by
  rw [colLensOfWeight_def, List.mem_map] at hk
  obtain ⟨c, hc, rfl⟩ := hk
  have hpos : 0 < (youngDiagramOfWeight lam hlam).colLen c :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (List.mem_range.mp hc))
  exact ⟨hpos, ((youngDiagramOfWeight lam hlam).colLen_anti 0 c (Nat.zero_le c)).trans
    (colLen_zero_youngDiagramOfWeight_le hlam)⟩

private theorem foldr_fundWeightNat_apply (L : List ℕ) (i : Fin n) :
    (L.foldr (fun k acc ↦ fundWeightNat n k + acc) 0) i =
      (L.map fun k ↦ if i.1 < k then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons k L ih => simp only [List.foldr_cons, Pi.add_apply, fundWeightNat_apply, ih,
      List.map_cons, List.sum_cons]

private theorem sum_range_ite_lt (m a : ℕ) (ha : a ≤ m) :
    ((List.range m).map fun c ↦ if c < a then 1 else 0).sum = a := by
  induction m generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rcases Nat.eq_or_lt_of_le ha with rfl | hlt
    · have h1 : ((List.range m).map fun c ↦ if c < m + 1 then 1 else 0).sum =
          ((List.range m).map fun c ↦ if c < m then 1 else 0).sum := by
        congr 1; refine List.map_congr_left fun c hc ↦ ?_
        have hcm := List.mem_range.mp hc; simp [hcm, Nat.lt_succ_of_lt hcm]
      rw [h1, ih m le_rfl, ite_eq_left (Nat.lt_succ_self m)]
    · rw [ih a (Nat.lt_succ_iff.mp hlt), ite_eq_right (by omega), add_zero]

/-- **Fundamental-weight decomposition of a dominant weight**: summing `ϖ_k` over the column
lengths of `youngDiagramOfWeight lam hlam` recovers `lam`. -/
theorem sum_fundWeightNat_colLens (lam : Fin n → ℕ) (hlam : Antitone lam) :
    (colLensOfWeight lam hlam).foldr (fun k acc ↦ fundWeightNat n k + acc) 0 = lam := by
  funext i
  rw [foldr_fundWeightNat_apply, colLensOfWeight_def, List.map_map]
  set μ := youngDiagramOfWeight lam hlam
  have hle : lam i ≤ μ.rowLen 0 := by
    rw [rowLen_youngDiagramOfWeight hlam 0, dite_eq_left (Nat.zero_lt_of_lt i.isLt)]
    exact hlam (Fin.le_def.mpr (Nat.zero_le _))
  have hcongr : (List.range (μ.rowLen 0)).map
      ((fun k ↦ if i.1 < k then 1 else 0) ∘ μ.colLen) =
      (List.range (μ.rowLen 0)).map fun c ↦ if c < lam i then 1 else 0 := by
    refine List.map_congr_left fun c _ ↦ ?_
    simp only [Function.comp_apply]
    have hiff : i.1 < μ.colLen c ↔ c < lam i := by
      rw [← YoungDiagram.mem_iff_lt_colLen, mem_youngDiagramOfWeight]
      exact ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨i.isLt, hc⟩⟩
    by_cases h : c < lam i
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rw [hcongr, sum_range_ite_lt (μ.rowLen 0) (lam i) hle]

/-- Prepending a fundamental weight `ϖ_ℓ` (`1 ≤ ℓ ≤ n`, `weightLen μ ≤ ℓ`) prepends `ℓ` to the
list of column lengths. -/
theorem colLensOfWeight_add_fundWeight {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {μ : Fin n → ℕ} (hμ : Antitone μ) (hlen : weightLen μ ≤ ℓ)
    (hsum : Antitone (fundWeightNat n ℓ + μ)) :
    colLensOfWeight (fundWeightNat n ℓ + μ) hsum = ℓ :: colLensOfWeight μ hμ := by
  have hn : 0 < n := by omega
  refine List.ext_getElem ?_ fun c hc1 hc2 ↦ ?_
  · rw [length_colLensOfWeight, List.length_cons, length_colLensOfWeight,
      dite_eq_left hn, dite_eq_left hn]
    simp only [Pi.add_apply, fundWeightNat_apply, ite_eq_left (show 0 < ℓ by omega)]; omega
  · rw [getElem_colLensOfWeight _ hsum hc1, colLen_youngDiagramOfWeight hsum]
    cases c with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [← weightLen_def]
      exact weightLen_add_fundWeightNat hℓn hμ hlen
    | succ c =>
      simp only [List.getElem_cons_succ]
      rw [getElem_colLensOfWeight μ hμ (by simpa using hc2), colLen_youngDiagramOfWeight hμ]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, fundWeightNat_apply]
      by_cases hi : i.1 < ℓ
      · rw [ite_eq_left hi]; omega
      · rw [ite_eq_right hi]
        have : ¬ (0 < μ i) := by rw [← lt_weightLen_iff hμ i]; omega
        omega

end WeightsAndDiagrams

/-! ### Columns, symmetric group action, highest-weight column, and sign function -/

section Columns

variable {n : ℕ}

/-- A column of length `ℓ` in the alphabet `Fin n`, represented as an `ℓ`-element subset. -/
abbrev Col (n ℓ : ℕ) : Type := {C : Finset (Fin n) // C.card = ℓ}

/-- The indicator weight `vec(C) = ∑_{c ∈ C} ε_c` of a column `C` in `ℤ^n`. -/
def colVec (C : Finset (Fin n)) : Fin n → ℤ := fun i ↦ if i ∈ C then 1 else 0

theorem colVec_def (C : Finset (Fin n)) : colVec C = fun i ↦ if i ∈ C then 1 else 0 := (rfl)

@[simp]
theorem colVec_apply (C : Finset (Fin n)) (i : Fin n) :
    colVec C i = if i ∈ C then 1 else 0 := (rfl)

/-- The nonnegative indicator weight of a column `C` in `ℕ^n`. -/
def colVecNat (C : Finset (Fin n)) : Fin n → ℕ := fun i ↦ if i ∈ C then 1 else 0

theorem colVecNat_def (C : Finset (Fin n)) : colVecNat C = fun i ↦ if i ∈ C then 1 else 0 := (rfl)

@[simp]
theorem colVecNat_apply (C : Finset (Fin n)) (i : Fin n) :
    colVecNat C i = if i ∈ C then 1 else 0 := (rfl)

@[simp]
theorem weightToInt_colVecNat (C : Finset (Fin n)) : weightToInt (colVecNat C) = colVec C := by
  funext i; simp only [weightToInt_apply, colVecNat_apply, colVec_apply]; split_ifs <;> simp

/-- Left action of a permutation `w ∈ S_n` on a column `C ⊆ Fin n` by pointwise image. -/
def colAct (w : Equiv.Perm (Fin n)) (C : Finset (Fin n)) : Finset (Fin n) := C.image w

theorem colAct_def (w : Equiv.Perm (Fin n)) (C : Finset (Fin n)) : colAct w C = C.image w := (rfl)

@[simp]
theorem card_colAct (w : Equiv.Perm (Fin n)) (C : Finset (Fin n)) : (colAct w C).card = C.card :=
  Finset.card_image_of_injective C w.injective

@[simp]
theorem mem_colAct (w : Equiv.Perm (Fin n)) (C : Finset (Fin n)) (x : Fin n) :
    x ∈ colAct w C ↔ w⁻¹ x ∈ C := by
  rw [colAct_def, Finset.mem_image]
  exact ⟨fun ⟨_, ha, h⟩ ↦ by subst h; simpa using ha, fun hx ↦ ⟨w⁻¹ x, hx, by simp⟩⟩

@[simp] theorem colAct_one (C : Finset (Fin n)) : colAct 1 C = C := by ext x; simp

/-- The permutation action on columns is a left group action. -/
theorem colAct_mul (u v : Equiv.Perm (Fin n)) (C : Finset (Fin n)) :
    colAct (u * v) C = colAct u (colAct v C) := by ext x; simp [mul_inv_rev]

@[simp]
theorem colAct_transposition_involutive (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colAct (transposition j) (colAct (transposition j) C) = C := by
  rw [← colAct_mul, transposition_mul_self, colAct_one]

/-- The permutation action on columns agrees with permuting coordinates of `colVec`. -/
theorem colVec_colAct (w : Equiv.Perm (Fin n)) (C : Finset (Fin n)) (i : Fin n) :
    colVec (colAct w C) i = colVec C (w⁻¹ i) := by simp only [colVec_apply, mem_colAct]

private theorem transposition_inv_eq (j : Fin (n - 1)) : (transposition j)⁻¹ = transposition j :=
  inv_eq_of_mul_eq_one_right (transposition_mul_self j)

/-- Membership in `colAct (transposition j) C` reduces to applying `transposition j`. -/
theorem mem_colAct_transposition (j : Fin (n - 1)) (C : Finset (Fin n)) (x : Fin n) :
    x ∈ colAct (transposition j) C ↔ transposition j x ∈ C := by
  rw [mem_colAct, transposition_inv_eq]

/-- `s_j` fixes `C` if and only if `j` and `j + 1` have the same membership status in `C`. -/
theorem colAct_transposition_eq_self_iff {j : Fin (n - 1)} {C : Finset (Fin n)} :
    colAct (transposition j) C = C ↔ (strand j ∈ C ↔ strandSucc j ∈ C) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg (fun S ↦ strand j ∈ S) h
    simpa only [mem_colAct_transposition, transposition_apply_strand, eq_iff_iff] using this.symm
  · ext x; rw [mem_colAct_transposition, transposition_eq_swap, Equiv.swap_apply_def]
    split_ifs with hx1 hx2
    · subst hx1; exact h.symm
    · subst hx2; exact h
    · exact Iff.rfl

/-- If both `j` and `j + 1` belong to `C`, then `s_j` fixes `C`. -/
theorem colAct_transposition_eq_self_of_mem {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h1 : strand j ∈ C) (h2 : strandSucc j ∈ C) : colAct (transposition j) C = C :=
  colAct_transposition_eq_self_iff.mpr ⟨fun _ ↦ h2, fun _ ↦ h1⟩

/-- If neither `j` nor `j + 1` belongs to `C`, then `s_j` fixes `C`. -/
theorem colAct_transposition_eq_self_of_notMem {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h1 : strand j ∉ C) (h2 : strandSucc j ∉ C) : colAct (transposition j) C = C :=
  colAct_transposition_eq_self_iff.mpr ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩

/-- If `j ∈ C` and `j + 1 ∉ C`, then `s_j C` replaces `j` by `j + 1`. -/
theorem colAct_transposition_of_mem_notMem {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h1 : strand j ∈ C) (h2 : strandSucc j ∉ C) :
    colAct (transposition j) C = insert (strandSucc j) (C.erase (strand j)) := by
  ext x
  rw [mem_colAct_transposition, Finset.mem_insert, Finset.mem_erase, transposition_eq_swap,
    Equiv.swap_apply_def]
  split_ifs with hx1 hx2
  · subst hx1
    exact ⟨fun h ↦ absurd h h2,
      fun h ↦ h.elim (fun e ↦ absurd e (strand_ne_strandSucc j)) fun ⟨e, _⟩ ↦ absurd rfl e⟩
  · subst hx2; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h1⟩
  · exact ⟨fun hx ↦ Or.inr ⟨hx1, hx⟩, fun h ↦ h.elim (fun e ↦ absurd e hx2) (·.2)⟩

/-- If `j ∉ C` and `j + 1 ∈ C`, then `s_j C` replaces `j + 1` by `j`. -/
theorem colAct_transposition_of_notMem_mem {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h1 : strand j ∉ C) (h2 : strandSucc j ∈ C) :
    colAct (transposition j) C = insert (strand j) (C.erase (strandSucc j)) := by
  ext x
  rw [mem_colAct_transposition, Finset.mem_insert, Finset.mem_erase, transposition_eq_swap,
    Equiv.swap_apply_def]
  split_ifs with hx1 hx2
  · subst hx1; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h2⟩
  · subst hx2
    exact ⟨fun h ↦ absurd h h1,
      fun h ↦ h.elim (fun e ↦ absurd e.symm (strand_ne_strandSucc j)) fun ⟨e, _⟩ ↦ absurd rfl e⟩
  · exact ⟨fun hx ↦ Or.inr ⟨hx2, hx⟩, fun h ↦ h.elim (fun e ↦ absurd e hx1) (·.2)⟩

private theorem rankCount_colAct_transposition_of_ne (j : Fin (n - 1)) (C : Finset (Fin n))
    {m : ℕ} (hm : m ≠ j.1 + 1) :
    Equiv.Perm.rankCount (colAct (transposition j) C) m = Equiv.Perm.rankCount C m := by
  rw [Equiv.Perm.rankCount_def, Equiv.Perm.rankCount_def, colAct_def, Finset.filter_image,
    Finset.card_image_of_injective _ (transposition j).injective]
  congr 1; ext x; simp only [Finset.mem_filter, val_transposition_apply]
  refine and_congr_right fun _ ↦ ?_; split_ifs <;> omega

private theorem rankCount_colAct_transposition_succ_of_mem_notMem {j : Fin (n - 1)}
    {C : Finset (Fin n)} (h1 : strand j ∈ C) (h2 : strandSucc j ∉ C) :
    Equiv.Perm.rankCount (colAct (transposition j) C) (j.1 + 1) + 1 =
      Equiv.Perm.rankCount C (j.1 + 1) := by
  rw [colAct_transposition_of_mem_notMem h1 h2, Equiv.Perm.rankCount_def, Equiv.Perm.rankCount_def]
  have hflt : (insert (strandSucc j) (C.erase (strand j))).filter (fun x : Fin n ↦ x.1 < j.1 + 1) =
      (C.filter fun x : Fin n ↦ x.1 < j.1 + 1).erase (strand j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun ⟨hne, hx, hlt⟩ ↦ ⟨Or.inr ⟨hne, hx⟩, hlt⟩⟩
    rcases hx with rfl | ⟨hne, hx⟩
    · simp only [val_strandSucc] at hlt; omega
    · exact ⟨hne, hx, hlt⟩
  rw [hflt, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨h1, by simp⟩)]

private theorem rankCount_colAct_transposition_succ_of_notMem_mem {j : Fin (n - 1)}
    {C : Finset (Fin n)} (h1 : strand j ∉ C) (h2 : strandSucc j ∈ C) :
    Equiv.Perm.rankCount (colAct (transposition j) C) (j.1 + 1) =
      Equiv.Perm.rankCount C (j.1 + 1) + 1 := by
  have h := rankCount_colAct_transposition_succ_of_mem_notMem (j := j)
    (C := colAct (transposition j) C)
    (by rw [mem_colAct_transposition, transposition_apply_strand]; exact h2)
    (by rw [mem_colAct_transposition, transposition_apply_strandSucc]; exact h1)
  rw [colAct_transposition_involutive] at h; omega

/-- In the column partial order, `s_j C < C` if and only if `j ∉ C` and `j + 1 ∈ C`. -/
theorem colAct_transposition_lt_iff {j : Fin (n - 1)} {C : Finset (Fin n)} :
    (Equiv.Perm.ColLE (colAct (transposition j) C) C ∧ colAct (transposition j) C ≠ C) ↔
      strand j ∉ C ∧ strandSucc j ∈ C := by
  rw [Equiv.Perm.colLE_iff_rankCount (card_colAct (transposition j) C),
    ne_eq, colAct_transposition_eq_self_iff]
  constructor
  · rintro ⟨hle, hne⟩
    by_cases h1 : strand j ∈ C <;> by_cases h2 : strandSucc j ∈ C
    · exact absurd ⟨fun _ ↦ h2, fun _ ↦ h1⟩ hne
    · have := hle (j.1 + 1)
      have := rankCount_colAct_transposition_succ_of_mem_notMem h1 h2; omega
    · exact ⟨h1, h2⟩
    · exact absurd ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩ hne
  · rintro ⟨h1, h2⟩
    refine ⟨fun m ↦ ?_, fun h ↦ h1 (h.mpr h2)⟩
    by_cases hm : m = j.1 + 1
    · subst hm; rw [rankCount_colAct_transposition_succ_of_notMem_mem h1 h2]; omega
    · rw [rankCount_colAct_transposition_of_ne j C hm]

/-- In the column partial order, `C < s_j C` if and only if `j ∈ C` and `j + 1 ∉ C`. -/
theorem colAct_transposition_gt_iff {j : Fin (n - 1)} {C : Finset (Fin n)} :
    (Equiv.Perm.ColLE C (colAct (transposition j) C) ∧ C ≠ colAct (transposition j) C) ↔
      strand j ∈ C ∧ strandSucc j ∉ C := by
  have h := colAct_transposition_lt_iff (j := j) (C := colAct (transposition j) C)
  rw [colAct_transposition_involutive, mem_colAct_transposition, mem_colAct_transposition,
    transposition_apply_strand, transposition_apply_strandSucc] at h
  tauto

/-- In the column partial order, `s_j C ≤ C` if and only if `¬ (j ∈ C ∧ j + 1 ∉ C)`. -/
theorem colAct_transposition_le_iff {j : Fin (n - 1)} {C : Finset (Fin n)} :
    Equiv.Perm.ColLE (colAct (transposition j) C) C ↔ ¬ (strand j ∈ C ∧ strandSucc j ∉ C) := by
  by_cases h1 : strand j ∈ C <;> by_cases h2 : strandSucc j ∈ C
  · simp [colAct_transposition_eq_self_of_mem h1 h2, Equiv.Perm.colLE_refl, h1, h2]
  · simp only [h1, h2, not_false_eq_true, and_self, not_true_eq_false, iff_false]
    intro hle; have hgt := colAct_transposition_gt_iff.mpr ⟨h1, h2⟩
    exact hgt.2 (hgt.1.antisymm hle)
  · simp only [h1, h2, not_true_eq_false, and_false, not_false_eq_true, iff_true]
    exact (colAct_transposition_lt_iff.mpr ⟨h1, h2⟩).1
  · simp [colAct_transposition_eq_self_of_notMem h1 h2, Equiv.Perm.colLE_refl, h1, h2]

/-- In the column partial order, `C ≤ s_j C` if and only if `¬ (j ∉ C ∧ j + 1 ∈ C)`. -/
theorem colAct_transposition_ge_iff {j : Fin (n - 1)} {C : Finset (Fin n)} :
    Equiv.Perm.ColLE C (colAct (transposition j) C) ↔ ¬ (strand j ∉ C ∧ strandSucc j ∈ C) := by
  have h := colAct_transposition_le_iff (j := j) (C := colAct (transposition j) C)
  rw [colAct_transposition_involutive, mem_colAct_transposition, mem_colAct_transposition,
    transposition_apply_strand, transposition_apply_strandSucc] at h
  tauto

/-- The highest-weight column `(0, …, k - 1)` in `Fin n`. -/
def hwCol (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < k

theorem hwCol_def (n k : ℕ) : hwCol n k = Finset.univ.filter fun i : Fin n ↦ i.1 < k := (rfl)

@[simp]
theorem mem_hwCol (n k : ℕ) (i : Fin n) : i ∈ hwCol n k ↔ i.1 < k := by simp [hwCol_def]

@[simp] theorem hwCol_zero (n : ℕ) : hwCol n 0 = ∅ := by ext i; simp

/-- The cardinality of `hwCol n k` is `min k n`. -/
theorem card_hwCol_eq_min (n k : ℕ) : (hwCol n k).card = min k n := card_filter_val_lt n k

/-- For `k ≤ n`, `hwCol n k` has cardinality `k`. -/
theorem card_hwCol {k : ℕ} (hk : k ≤ n) : (hwCol n k).card = k := by
  rw [card_hwCol_eq_min, min_eq_left hk]

@[simp] theorem colVecNat_hwCol (n k : ℕ) : colVecNat (hwCol n k) = fundWeightNat n k := by
  funext i; simp

@[simp] theorem colVec_hwCol (n k : ℕ) : colVec (hwCol n k) = fundWeight n k := by
  funext i; simp

/-- The `r`-th smallest element of `hwCol n k` (`k ≤ n`) has value `r`. -/
theorem sortedGet_hwCol {k : ℕ} (hk : k ≤ n) (r : Fin (hwCol n k).card) :
    (Equiv.Perm.sortedGet (hwCol n k) r).1 = r.1 := by
  have hcard : (hwCol n k).card = k := card_hwCol hk
  let f : Fin (hwCol n k).card → Fin n := fun x ↦ ⟨x.1, lt_of_lt_of_le x.isLt (by omega)⟩
  have hf_eq : f = (hwCol n k).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl
      (fun x ↦ (mem_hwCol n k (f x)).mpr (by dsimp [f]; have := x.isLt; omega))
      (fun _ _ h ↦ h)
  rw [Equiv.Perm.sortedGet_def, ← hf_eq]

/-- The Grassmannian permutation of the highest-weight column `hwCol n k` (`k ≤ n`) is `1`. -/
theorem grassmannianPerm_hwCol {k : ℕ} (hk : k ≤ n) :
    Equiv.Perm.grassmannianPerm (hwCol n k) = 1 :=
  Equiv.Perm.grassmannianPerm_Iio hk

/-- The highest-weight column `hwCol n C.card` is the minimum element of its cardinality class
under the column partial order `Equiv.Perm.ColLE`. -/
theorem hwCol_colLE (C : Finset (Fin n)) : Equiv.Perm.ColLE (hwCol n C.card) C := by
  have hCle : C.card ≤ n := by simpa using Finset.card_le_univ C
  rw [Equiv.Perm.colLE_iff_rankCount (card_hwCol hCle)]
  intro m
  have hhw : Equiv.Perm.rankCount (hwCol n C.card) m = min C.card m := by
    rw [Equiv.Perm.rankCount_def]
    have hflt : (hwCol n C.card).filter (fun x : Fin n ↦ x.1 < m) =
        Finset.univ.filter fun x : Fin n ↦ x.1 < min C.card m := by ext x; simp [lt_min_iff]
    rw [hflt, card_filter_val_lt]; omega
  rw [hhw]
  refine le_min (Equiv.Perm.rankCount_le_card C m) ?_
  rw [Equiv.Perm.rankCount_def]
  calc (C.filter fun x : Fin n ↦ x.1 < m).card
      ≤ (Finset.univ.filter fun x : Fin n ↦ x.1 < m).card :=
        Finset.card_le_card fun _ hx ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    _ = min m n := card_filter_val_lt n m
    _ ≤ m := min_le_left m n

/-- Every column `C` other than the highest-weight column admits a lowering adjacent transposition
`s_j` with `j ∉ C` and `j + 1 ∈ C`. -/
theorem exists_descent_of_ne_hwCol {C : Finset (Fin n)} (hC : C ≠ hwCol n C.card) :
    ∃ j : Fin (n - 1), strand j ∉ C ∧ strandSucc j ∈ C := by
  by_contra hnone; push Not at hnone
  have hdown : ∀ ⦃x y : Fin n⦄, x ≤ y → y ∈ C → x ∈ C := by
    intro x y hxy hy
    obtain ⟨d, hd⟩ : ∃ d : ℕ, y.1 - x.1 = d := ⟨_, rfl⟩
    induction d generalizing y with
    | zero => exact (Fin.ext (by have : x.1 ≤ y.1 := hxy; omega) : x = y) ▸ hy
    | succ d ih =>
      let j : Fin (n - 1) := ⟨y.1 - 1, by have := y.isLt; have : x.1 ≤ y.1 := hxy; omega⟩
      have hsucc : strandSucc j = y := Fin.ext (by simp only [val_strandSucc, j]; omega)
      have hprev : strand j ∈ C := by by_contra hnot; exact hnone j hnot (hsucc ▸ hy)
      exact ih (Fin.le_def.mpr (by simp only [val_strand, j]; omega)) hprev
        (by simp only [val_strand, j]; omega)
  apply hC; ext x; rw [mem_hwCol]
  have hflt : Finset.univ.filter (fun y : Fin n ↦ y ∈ C) = C := by ext y; simp
  simpa only [hflt] using mem_filter_of_downward_iff_lt_card hdown x

/-- The sum of entries of a column `C`, serving as a well-founded induction measure for lowering
moves `s_j C < C`. -/
def colSum (C : Finset (Fin n)) : ℕ := ∑ x ∈ C, x.1

theorem colSum_def (C : Finset (Fin n)) : colSum C = ∑ x ∈ C, x.1 := (rfl)

/-- A lowering adjacent transposition strictly decreases `colSum` by `1`. -/
theorem colSum_transposition_add_one {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h1 : strand j ∉ C) (h2 : strandSucc j ∈ C) :
    colSum (colAct (transposition j) C) + 1 = colSum C := by
  rw [colAct_transposition_of_notMem_mem h1 h2, colSum_def, colSum_def]
  have hnot : strand j ∉ C.erase (strandSucc j) := fun h ↦ h1 (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hnot, ← Finset.add_sum_erase C (fun x : Fin n ↦ x.1) h2]
  simp only [val_strand, val_strandSucc]; omega

/-- A lowering adjacent transposition strictly decreases `colSum`. -/
theorem colSum_transposition_lt {j : Fin (n - 1)} {C : Finset (Fin n)}
    (h1 : strand j ∉ C) (h2 : strandSucc j ∈ C) :
    colSum (colAct (transposition j) C) < colSum C := by
  have := colSum_transposition_add_one h1 h2; omega

/-- The sign `σ^j_C ∈ {-1, 1}` of an adjacent transposition `s_j` on a column `C`: `-1` when
`s_j C > C` (`j ∈ C, j + 1 ∉ C`) and `+1` otherwise (`s_j C ≤ C`). -/
def colSign (j : Fin (n - 1)) (C : Finset (Fin n)) : ℤ :=
  if strand j ∈ C ∧ strandSucc j ∉ C then -1 else 1

theorem colSign_def (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colSign j C = if strand j ∈ C ∧ strandSucc j ∉ C then -1 else 1 := (rfl)

/-- `colSign j C = -1` if and only if `j ∈ C` and `j + 1 ∉ C`. -/
theorem colSign_eq_neg_one_iff (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colSign j C = -1 ↔ strand j ∈ C ∧ strandSucc j ∉ C := by
  rw [colSign_def]; split_ifs with h <;> simp [h]

/-- `colSign j C = 1` if and only if `¬ (j ∈ C ∧ j + 1 ∉ C)`. -/
theorem colSign_eq_one_iff (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colSign j C = 1 ↔ ¬ (strand j ∈ C ∧ strandSucc j ∉ C) := by
  rw [colSign_def]; split_ifs with h <;> simp [h]

@[simp]
theorem colSign_mul_self (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colSign j C * colSign j C = 1 := by rw [colSign_def]; split_ifs <;> norm_num

/-- `colSign j C = -1` if and only if `s_j C > C` in the column partial order. -/
theorem colSign_eq_neg_one_iff_gt (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colSign j C = -1 ↔
      Equiv.Perm.ColLE C (colAct (transposition j) C) ∧ C ≠ colAct (transposition j) C := by
  rw [colSign_eq_neg_one_iff, colAct_transposition_gt_iff]

/-- `colSign j C = 1` if and only if `s_j C ≤ C` in the column partial order. -/
theorem colSign_eq_one_iff_le (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colSign j C = 1 ↔ Equiv.Perm.ColLE (colAct (transposition j) C) C := by
  rw [colSign_eq_one_iff, colAct_transposition_le_iff]

end Columns

/-! ### Column-strict fillings, semistandardness, highest-weight tableaux, and `BoundedSSYT` -/

section FillingsAndTableaux

variable {n : ℕ}

/-- The `r`-th smallest element of any subset `S ⊆ Fin n` has value at least `r`. -/
theorem le_val_sortedGet (S : Finset (Fin n)) (r : Fin S.card) :
    r.1 ≤ (Equiv.Perm.sortedGet S r).1 := by
  obtain ⟨k, hk⟩ := r
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt := Equiv.Perm.sortedGet_strictMono S
      (Fin.lt_def.mpr (Nat.lt_succ_self k) :
        (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin S.card) < ⟨k + 1, hk⟩)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) hlt)

/-- Two adjacent columns `F` (left) and `E` (right) form a semistandard pair if `E.card ≤ F.card`
and each row entry in `F` is at most the corresponding entry in `E`. -/
def ColPairSSYT (F E : Finset (Fin n)) : Prop :=
  ∃ h : E.card ≤ F.card,
    ∀ r : Fin E.card, Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le r.2 h⟩ ≤ Equiv.Perm.sortedGet E r

theorem colPairSSYT_def (F E : Finset (Fin n)) :
    ColPairSSYT F E ↔
      ∃ h : E.card ≤ F.card,
        ∀ r : Fin E.card,
          Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le r.2 h⟩ ≤ Equiv.Perm.sortedGet E r := Iff.rfl

/-- In a semistandard column pair `F ⊗ E`, the right column is no longer than the left column. -/
theorem ColPairSSYT.card_le {F E : Finset (Fin n)} (h : ColPairSSYT F E) : E.card ≤ F.card := h.1

@[refl]
theorem colPairSSYT_refl (C : Finset (Fin n)) : ColPairSSYT C C := ⟨le_rfl, fun _ ↦ le_rfl⟩

/-- `ColPairSSYT` is transitive. -/
@[trans]
theorem ColPairSSYT.trans {F G E : Finset (Fin n)} (h1 : ColPairSSYT F G) (h2 : ColPairSSYT G E) :
    ColPairSSYT F E :=
  ⟨h2.1.trans h1.1, fun r ↦ (h1.2 ⟨r.1, lt_of_lt_of_le r.2 h2.1⟩).trans (h2.2 r)⟩

/-- On columns of equal length, `ColPairSSYT` coincides with the column partial order `ColLE`. -/
theorem colPairSSYT_iff_of_eq {F E : Finset (Fin n)} (h : F.card = E.card) :
    ColPairSSYT F E ↔ Equiv.Perm.ColLE F E := by
  rw [colPairSSYT_def, Equiv.Perm.colLE_iff_sortedGet h]
  refine ⟨fun ⟨_, hle⟩ r ↦ by simpa [Fin.cast] using hle (r.cast h),
    fun hle ↦ ⟨h.symm.le, fun r ↦ by simpa [Fin.cast] using hle (r.cast h.symm)⟩⟩

/-- A column `F` forms a semistandard pair with `hwCol n a` (`a ≤ n`) if and only if
`a ≤ F.card` and `F` contains every element `< a` (so its top `a` entries are `0, …, a - 1`). -/
theorem colPairSSYT_hwCol_iff {F : Finset (Fin n)} {a : ℕ} (ha : a ≤ n) :
    ColPairSSYT F (hwCol n a) ↔ a ≤ F.card ∧ ∀ i : Fin n, i.1 < a → i ∈ F := by
  have hcard : (hwCol n a).card = a := card_hwCol ha
  rw [colPairSSYT_def]
  constructor
  · rintro ⟨hle, hrow⟩
    refine ⟨hcard ▸ hle, fun i hi ↦ ?_⟩
    let r : Fin (hwCol n a).card := ⟨i.1, by omega⟩
    have h1 : (Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le r.2 hle⟩).1 ≤ i.1 := by
      have := hrow r; rw [Fin.le_def, sortedGet_hwCol ha r] at this; exact this
    have h2 : i.1 ≤ (Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le r.2 hle⟩).1 :=
      le_val_sortedGet F ⟨r.1, lt_of_lt_of_le r.2 hle⟩
    have heq : Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le r.2 hle⟩ = i :=
      Fin.ext (le_antisymm h1 h2)
    rw [← heq]; exact Equiv.Perm.sortedGet_mem F _
  · rintro ⟨haF, hmem⟩
    have hle : (hwCol n a).card ≤ F.card := by omega
    refine ⟨hle, fun r ↦ ?_⟩
    rw [Fin.le_def, sortedGet_hwCol ha r]
    have hr : r.1 < a := by have := r.2; omega
    have hrc : r.1 + 1 ≤ Equiv.Perm.rankCount F (r.1 + 1) := by
      rw [Equiv.Perm.rankCount_def]
      calc r.1 + 1 = (hwCol n (r.1 + 1)).card := (card_hwCol (by omega)).symm
        _ ≤ _ := Finset.card_le_card fun x hx ↦ by
          rw [mem_hwCol] at hx; exact Finset.mem_filter.mpr ⟨hmem x (by omega), hx⟩
    have hlt := (Equiv.Perm.sortedGet_val_lt_iff_le_rankCount F
      ⟨r.1, lt_of_lt_of_le r.2 hle⟩ (r.1 + 1)).mpr hrc
    omega

/-- Decreasing the left column in `ColLE` preserves `ColPairSSYT`. -/
theorem colPairSSYT_of_colLE_left {F' F E : Finset (Fin n)}
    (hF : Equiv.Perm.ColLE F' F) (hFE : ColPairSSYT F E) : ColPairSSYT F' E :=
  ((colPairSSYT_iff_of_eq hF.card_eq).mpr hF).trans hFE

/-- Increasing the right column in `ColLE` preserves `ColPairSSYT`. -/
theorem colPairSSYT_of_colLE_right {F E E' : Finset (Fin n)}
    (hE : Equiv.Perm.ColLE E E') (hFE : ColPairSSYT F E) : ColPairSSYT F E' :=
  hFE.trans ((colPairSSYT_iff_of_eq hE.card_eq).mpr hE)

/-- For `E.card ≤ F.card`, the pair `F ⊗ E` is semistandard if and only if the `E.card`-prefix
image of `grassmannianPerm F` lies below `E` in `ColLE`. -/
theorem colPairSSYT_iff_prefixImage {F E : Finset (Fin n)} (hcard : E.card ≤ F.card) :
    ColPairSSYT F E ↔ Equiv.Perm.ColLE ((Equiv.Perm.grassmannianPerm F).prefixImage E.card) E := by
  set P := (Equiv.Perm.grassmannianPerm F).prefixImage E.card
  have hEn : E.card ≤ n := by simpa using Finset.card_le_univ E
  have hPcard : P.card = E.card := by simp only [P, Equiv.Perm.card_prefixImage, min_eq_left hEn]
  let f : Fin P.card → Fin n :=
    fun r ↦ Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le (hPcard ▸ r.2) hcard⟩
  have hf_mem : ∀ r, f r ∈ P := fun r ↦ by
    have hrn : r.1 < n := lt_of_lt_of_le (hPcard ▸ r.2) hEn
    simp only [P, Equiv.Perm.prefixImage_def, Finset.mem_image]
    refine ⟨⟨r.1, hrn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPcard ▸ r.2⟩, ?_⟩
    rw [Equiv.Perm.grassmannianPerm_apply_lt F (lt_of_lt_of_le (hPcard ▸ r.2) hcard)]
  have hf_eq : f = P.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl hf_mem fun _ _ hr ↦
      Equiv.Perm.sortedGet_strictMono F (Fin.lt_def.mpr hr)
  rw [colPairSSYT_def, Equiv.Perm.colLE_iff_sortedGet hPcard]
  refine ⟨fun ⟨_, hle⟩ r ↦ ?_, fun hle ↦ ⟨hcard, fun r ↦ ?_⟩⟩
  · rw [Equiv.Perm.sortedGet_def, ← hf_eq]; simpa [f, Fin.cast] using hle (r.cast hPcard)
  · have h := hle (r.cast hPcard.symm)
    rw [Equiv.Perm.sortedGet_def, ← hf_eq] at h; simpa [f, Fin.cast] using h

/-- A list of columns `T = [C_r, …, C_1]` (left-to-right) has partition shape if every column is
nonempty and column lengths are weakly decreasing from left to right. -/
def IsPartitionShape (T : List (Finset (Fin n))) : Prop :=
  (∀ C ∈ T, 1 ≤ C.card) ∧ T.Pairwise (fun F E ↦ E.card ≤ F.card)

theorem isPartitionShape_def (T : List (Finset (Fin n))) :
    IsPartitionShape T ↔ (∀ C ∈ T, 1 ≤ C.card) ∧ T.Pairwise (fun F E ↦ E.card ≤ F.card) := Iff.rfl

@[simp]
theorem isPartitionShape_nil : IsPartitionShape ([] : List (Finset (Fin n))) :=
  ⟨fun _ h ↦ absurd h (List.not_mem_nil), List.Pairwise.nil⟩

@[simp]
theorem isPartitionShape_singleton (C : Finset (Fin n)) : IsPartitionShape [C] ↔ 1 ≤ C.card := by
  simp [isPartitionShape_def]

/-- Characterization of `IsPartitionShape` on a `cons` list. -/
theorem isPartitionShape_cons (C : Finset (Fin n)) (T : List (Finset (Fin n))) :
    IsPartitionShape (C :: T) ↔
      1 ≤ C.card ∧ (∀ E ∈ T, E.card ≤ C.card) ∧ IsPartitionShape T := by
  simp only [isPartitionShape_def, List.forall_mem_cons, List.pairwise_cons]; tauto

/-- A filling whose column lengths match `colLensOfWeight lam hlam` has partition shape. -/
theorem isPartitionShape_of_map_card_eq_colLens {lam : Fin n → ℕ} (hlam : Antitone lam)
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam) :
    IsPartitionShape T :=
  ⟨fun _ hC ↦ (mem_colLensOfWeight_bounds hlam (hT ▸ List.mem_map_of_mem hC)).1,
   List.pairwise_map.mp (hT ▸ colLensOfWeight_pairwise lam hlam)⟩

/-- A column-strict filling `T = [C_r, …, C_1]` is semistandard if every adjacent pair of columns
satisfies `ColPairSSYT`. -/
def IsSemistandard (T : List (Finset (Fin n))) : Prop := T.IsChain ColPairSSYT

theorem isSemistandard_def (T : List (Finset (Fin n))) :
    IsSemistandard T ↔ T.IsChain ColPairSSYT := Iff.rfl

@[simp]
theorem isSemistandard_nil : IsSemistandard ([] : List (Finset (Fin n))) := List.IsChain.nil

@[simp]
theorem isSemistandard_singleton (C : Finset (Fin n)) : IsSemistandard [C] :=
  List.IsChain.singleton C

@[simp]
theorem isSemistandard_cons_cons (F E : Finset (Fin n)) (T : List (Finset (Fin n))) :
    IsSemistandard (F :: E :: T) ↔ ColPairSSYT F E ∧ IsSemistandard (E :: T) :=
  List.isChain_cons_cons

/-- Since `ColPairSSYT` is transitive, semistandardness of a filling is equivalent to pairwise
`ColPairSSYT`. -/
theorem isSemistandard_iff_pairwise (T : List (Finset (Fin n))) :
    IsSemistandard T ↔ T.Pairwise ColPairSSYT := by
  have : Trans (ColPairSSYT (n := n)) ColPairSSYT ColPairSSYT := ⟨ColPairSSYT.trans⟩
  exact ⟨List.IsChain.pairwise, List.Pairwise.isChain⟩

/-- Concatenation of two column-strict fillings is semistandard if and only if both factors are
semistandard and every column of the left factor pairs semistandardly with every column of the
right factor. -/
theorem isSemistandard_append_iff (T₁ T₂ : List (Finset (Fin n))) :
    IsSemistandard (T₁ ++ T₂) ↔
      IsSemistandard T₁ ∧ IsSemistandard T₂ ∧ ∀ F ∈ T₁, ∀ E ∈ T₂, ColPairSSYT F E := by
  rw [isSemistandard_iff_pairwise, isSemistandard_iff_pairwise, isSemistandard_iff_pairwise,
    List.pairwise_append]

/-- Dropping the leftmost column of a semistandard filling leaves a semistandard filling. -/
theorem IsSemistandard.tail {C : Finset (Fin n)} {T : List (Finset (Fin n))}
    (h : IsSemistandard (C :: T)) : IsSemistandard T :=
  (isSemistandard_iff_pairwise _).mpr ((List.pairwise_cons.mp
    ((isSemistandard_iff_pairwise _).mp h)).2)

/-- The shape `λ = ∑ ϖ_{|C_i|}` of a column-strict filling `T = [C_r, …, C_1]`. -/
def fillingShape (T : List (Finset (Fin n))) : Fin n → ℕ :=
  T.foldr (fun C acc ↦ fundWeightNat n C.card + acc) 0

theorem fillingShape_def (T : List (Finset (Fin n))) :
    fillingShape T = T.foldr (fun C acc ↦ fundWeightNat n C.card + acc) 0 := (rfl)

@[simp] theorem fillingShape_nil : fillingShape ([] : List (Finset (Fin n))) = 0 := (rfl)

@[simp]
theorem fillingShape_cons (C : Finset (Fin n)) (T : List (Finset (Fin n))) :
    fillingShape (C :: T) = fundWeightNat n C.card + fillingShape T := (rfl)

@[simp]
theorem fillingShape_append (T₁ T₂ : List (Finset (Fin n))) :
    fillingShape (T₁ ++ T₂) = fillingShape T₁ + fillingShape T₂ := by
  induction T₁ with | nil => simp | cons C T₁ ih => simp [ih, add_assoc]

/-- The shape of any column-strict filling is weakly decreasing (dominant). -/
theorem antitone_fillingShape (T : List (Finset (Fin n))) : Antitone (fillingShape T) := by
  induction T with
  | nil => exact antitone_const
  | cons C T ih => exact (antitone_fundWeightNat n C.card).add ih

/-- If the column lengths of `T` match `colLensOfWeight lam hlam`, then `fillingShape T = lam`. -/
theorem fillingShape_eq_of_map_card {lam : Fin n → ℕ} (hlam : Antitone lam)
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam) :
    fillingShape T = lam := by
  have hfold : ∀ L : List (Finset (Fin n)),
      fillingShape L = (L.map Finset.card).foldr (fun k acc ↦ fundWeightNat n k + acc) 0 := by
    intro L; induction L with | nil => rfl | cons C L ih => simp [ih]
  rw [hfold T, hT, sum_fundWeightNat_colLens]

/-- The content weight (monomial exponent) of a column-strict filling `T` in `ℕ^n`. -/
def fillingContent (T : List (Finset (Fin n))) : Fin n → ℕ :=
  T.foldr (fun C acc ↦ colVecNat C + acc) 0

theorem fillingContent_def (T : List (Finset (Fin n))) :
    fillingContent T = T.foldr (fun C acc ↦ colVecNat C + acc) 0 := (rfl)

@[simp] theorem fillingContent_nil : fillingContent ([] : List (Finset (Fin n))) = 0 := (rfl)

@[simp]
theorem fillingContent_cons (C : Finset (Fin n)) (T : List (Finset (Fin n))) :
    fillingContent (C :: T) = colVecNat C + fillingContent T := (rfl)

@[simp]
theorem fillingContent_append (T₁ T₂ : List (Finset (Fin n))) :
    fillingContent (T₁ ++ T₂) = fillingContent T₁ + fillingContent T₂ := by
  induction T₁ with | nil => simp | cons C T₁ ih => simp [ih, add_assoc]

/-- The content weight of a column-strict filling `T` in `ℤ^n`. -/
def fillingContentInt (T : List (Finset (Fin n))) : Fin n → ℤ :=
  fun i ↦ (fillingContent T i : ℤ)

theorem fillingContentInt_def (T : List (Finset (Fin n))) :
    fillingContentInt T = fun i ↦ (fillingContent T i : ℤ) := (rfl)

@[simp]
theorem fillingContentInt_apply (T : List (Finset (Fin n))) (i : Fin n) :
    fillingContentInt T i = (fillingContent T i : ℤ) := (rfl)

@[simp]
theorem fillingContentInt_nil : fillingContentInt ([] : List (Finset (Fin n))) = 0 := by
  funext i; simp

@[simp]
theorem fillingContentInt_cons (C : Finset (Fin n)) (T : List (Finset (Fin n))) :
    fillingContentInt (C :: T) = colVec C + fillingContentInt T := by
  funext i
  simp only [fillingContentInt_apply, fillingContent_cons, Pi.add_apply, Nat.cast_add,
    colVecNat_apply, colVec_apply]
  split_ifs <;> simp

@[simp]
theorem fillingContentInt_append (T₁ T₂ : List (Finset (Fin n))) :
    fillingContentInt (T₁ ++ T₂) = fillingContentInt T₁ + fillingContentInt T₂ := by
  funext i; simp

/-- The unique highest-weight tableau `T^0_λ` of dominant shape `lam : Fin n → ℕ`, whose `c`-th
column is `hwCol n (colLen c)`. -/
def hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) : List (Finset (Fin n)) :=
  (colLensOfWeight lam hlam).map (hwCol n)

theorem hwTableau_def (lam : Fin n → ℕ) (hlam : Antitone lam) :
    hwTableau lam hlam = (colLensOfWeight lam hlam).map (hwCol n) := (rfl)

/-- The column lengths of `hwTableau lam hlam` equal `colLensOfWeight lam hlam`. -/
theorem colLens_hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) :
    (hwTableau lam hlam).map Finset.card = colLensOfWeight lam hlam := by
  rw [hwTableau_def, List.map_map]
  conv_rhs => rw [← List.map_id (colLensOfWeight lam hlam)]
  exact List.map_congr_left fun _ hk ↦ card_hwCol (mem_colLensOfWeight_bounds hlam hk).2

/-- The highest-weight tableau `hwTableau lam hlam` has partition shape. -/
theorem isPartitionShape_hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) :
    IsPartitionShape (hwTableau lam hlam) :=
  isPartitionShape_of_map_card_eq_colLens hlam (colLens_hwTableau lam hlam)

/-- The highest-weight tableau `hwTableau lam hlam` is semistandard. -/
theorem isSemistandard_hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) :
    IsSemistandard (hwTableau lam hlam) := by
  rw [isSemistandard_iff_pairwise, hwTableau_def, List.pairwise_map]
  refine (colLensOfWeight_pairwise lam hlam).imp_of_mem fun {b a} hb ha hba ↦ ?_
  rw [colPairSSYT_hwCol_iff (mem_colLensOfWeight_bounds hlam ha).2,
    card_hwCol (mem_colLensOfWeight_bounds hlam hb).2]
  exact ⟨hba, fun i hi ↦ (mem_hwCol n b i).mpr (lt_of_lt_of_le hi hba)⟩

/-- The shape of `hwTableau lam hlam` is `lam`. -/
theorem fillingShape_hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) :
    fillingShape (hwTableau lam hlam) = lam :=
  fillingShape_eq_of_map_card hlam (colLens_hwTableau lam hlam)

/-- The content of `hwTableau lam hlam` is `lam`. -/
theorem fillingContent_hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) :
    fillingContent (hwTableau lam hlam) = lam := by
  have hfold : ∀ L : List ℕ,
      fillingContent (L.map (hwCol n)) = L.foldr (fun k acc ↦ fundWeightNat n k + acc) 0 := by
    intro L; induction L with | nil => rfl | cons k L ih => simp [ih]
  rw [hwTableau_def, hfold, sum_fundWeightNat_colLens]

/-- The highest-weight tableau of the zero weight is empty. -/
@[simp]
theorem hwTableau_zero (h0 : Antitone (0 : Fin n → ℕ)) : hwTableau (0 : Fin n → ℕ) h0 = [] := by
  simp [hwTableau_def]

/-- Prepending `hwCol n ℓ` to `hwTableau μ hμ` (`1 ≤ ℓ ≤ n`, `weightLen μ ≤ ℓ`) gives the
highest-weight tableau of `ϖ_ℓ + μ`. -/
theorem hwTableau_add_fundWeight {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    {μ : Fin n → ℕ} (hμ : Antitone μ) (hlen : weightLen μ ≤ ℓ)
    (hsum : Antitone (fundWeightNat n ℓ + μ)) :
    hwCol n ℓ :: hwTableau μ hμ = hwTableau (fundWeightNat n ℓ + μ) hsum := by
  rw [hwTableau_def, hwTableau_def, colLensOfWeight_add_fundWeight hℓ1 hℓn hμ hlen hsum,
    List.map_cons]

/-- `F :: hwTableau μ hμ` is semistandard if and only if `weightLen μ ≤ F.card` and `F` contains
every element `< weightLen μ`. -/
theorem isSemistandard_cons_hwTableau_iff (F : Finset (Fin n)) {μ : Fin n → ℕ} (hμ : Antitone μ) :
    IsSemistandard (F :: hwTableau μ hμ) ↔
      weightLen μ ≤ F.card ∧ ∀ i : Fin n, i.1 < weightLen μ → i ∈ F := by
  cases h : hwTableau μ hμ with
  | nil =>
    have hμ0 : μ = 0 := (colLensOfWeight_eq_nil_iff hμ).mp (by simpa [hwTableau_def] using h)
    subst hμ0; simp
  | cons E S =>
    have hpos : 0 < (colLensOfWeight μ hμ).length := by
      have : (hwTableau μ hμ).length = (colLensOfWeight μ hμ).length := by simp [hwTableau_def]
      rw [h] at this; simp at this; omega
    have hE : E = hwCol n (weightLen μ) := by
      have h0 : (hwTableau μ hμ)[0]'(by rw [h]; simp) = E := by simp [h]
      rw [← h0]; simp only [hwTableau_def, List.getElem_map, getElem_colLensOfWeight μ hμ hpos,
        colLen_zero_youngDiagramOfWeight]
    rw [isSemistandard_cons_cons, hE, colPairSSYT_hwCol_iff (weightLen_le μ)]
    have hss : IsSemistandard (hwCol n (weightLen μ) :: S) := by
      rw [← hE, ← h]; exact isSemistandard_hwTableau μ hμ
    simp [hss]

/-- The suffix reflection operator `Ω^j_k` acting by `s_j` on the rightmost `k` columns of a
left-to-right filling `T = [C_r, …, C_1]` and fixing the leftmost `r - k` columns. -/
def omegaAct (j : Fin (n - 1)) (k : ℕ) (T : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  T.take (T.length - k) ++ (T.drop (T.length - k)).map (colAct (transposition j))

theorem omegaAct_def (j : Fin (n - 1)) (k : ℕ) (T : List (Finset (Fin n))) :
    omegaAct j k T =
      T.take (T.length - k) ++ (T.drop (T.length - k)).map (colAct (transposition j)) := (rfl)

@[simp]
theorem omegaAct_nil (j : Fin (n - 1)) (k : ℕ) :
    omegaAct j k ([] : List (Finset (Fin n))) = [] := by simp [omegaAct_def]

@[simp]
theorem omegaAct_zero (j : Fin (n - 1)) (T : List (Finset (Fin n))) :
    omegaAct j 0 T = T := by simp [omegaAct_def]

@[simp]
theorem length_omegaAct (j : Fin (n - 1)) (k : ℕ) (T : List (Finset (Fin n))) :
    (omegaAct j k T).length = T.length := by
  simp only [omegaAct_def, List.length_append, List.length_take, List.length_map, List.length_drop]
  omega

@[simp]
theorem map_card_omegaAct (j : Fin (n - 1)) (k : ℕ) (T : List (Finset (Fin n))) :
    (omegaAct j k T).map Finset.card = T.map Finset.card := by
  rw [omegaAct_def, List.map_append, List.map_map]
  have hmap : (Finset.card ∘ colAct (transposition j)) = Finset.card :=
    funext fun C ↦ card_colAct (transposition j) C
  rw [hmap, ← List.map_append, List.take_append_drop]

/-- When `T.length ≤ k`, `omegaAct j k T` applies `s_j` to every column of `T`. -/
theorem omegaAct_of_le (j : Fin (n - 1)) {k : ℕ} {T : List (Finset (Fin n))} (hk : T.length ≤ k) :
    omegaAct j k T = T.map (colAct (transposition j)) := by
  simp [omegaAct_def, Nat.sub_eq_zero_of_le hk]

@[simp]
theorem omegaAct_length (j : Fin (n - 1)) (T : List (Finset (Fin n))) :
    omegaAct j T.length T = T.map (colAct (transposition j)) :=
  omegaAct_of_le j le_rfl

/-- For `k ≤ S.length`, `omegaAct j k (C :: S)` leaves the leftmost column `C` fixed. -/
theorem omegaAct_cons_of_le (j : Fin (n - 1)) {k : ℕ} (C : Finset (Fin n))
    {S : List (Finset (Fin n))} (hk : k ≤ S.length) :
    omegaAct j k (C :: S) = C :: omegaAct j k S := by
  rw [omegaAct_def, omegaAct_def]
  have hsub : (C :: S).length - k = (S.length - k) + 1 := by simp only [List.length_cons]; omega
  rw [hsub, List.take_succ_cons, List.drop_succ_cons, List.cons_append]

/-- For `k = S.length + 1`, `omegaAct j k (C :: S)` applies `s_j` to `C` and to every column of
`S`. -/
theorem omegaAct_cons_succ_length (j : Fin (n - 1)) (C : Finset (Fin n))
    (S : List (Finset (Fin n))) :
    omegaAct j (S.length + 1) (C :: S) = colAct (transposition j) C :: omegaAct j S.length S := by
  rw [omegaAct_of_le j (by simp), omegaAct_length, List.map_cons]

@[simp]
theorem omegaAct_involutive (j : Fin (n - 1)) (k : ℕ) (T : List (Finset (Fin n))) :
    omegaAct j k (omegaAct j k T) = T := by
  rw [omegaAct_def, length_omegaAct, omegaAct_def]
  set m := T.length - k
  have hm : (T.take m).length = m := by rw [List.length_take]; omega
  rw [List.take_append_of_le_length hm.ge, List.take_of_length_le hm.le,
    List.drop_append_of_le_length hm.ge, List.drop_of_length_le hm.le, List.nil_append,
    List.map_map]
  have hcomp : colAct (transposition j) ∘ colAct (transposition j) = id :=
    funext fun C ↦ colAct_transposition_involutive j C
  rw [hcomp, List.map_id, List.take_append_drop]

/-! #### Canonical equivalence with `TauCeti.BoundedSSYT` -/

private theorem length_of_map_card_eq_colLens {lam : Fin n → ℕ} {hlam : Antitone lam}
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam) :
    T.length = (youngDiagramOfWeight lam hlam).rowLen 0 := by
  have h := congrArg List.length hT
  rwa [List.length_map, length_colLensOfWeight_eq_rowLen] at h

private theorem card_getElem_of_map_card_eq_colLens {lam : Fin n → ℕ} {hlam : Antitone lam}
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam)
    {c : ℕ} (hc : c < T.length) :
    T[c].card = (youngDiagramOfWeight lam hlam).colLen c := by
  have hc' : c < (colLensOfWeight lam hlam).length := by
    rw [length_colLensOfWeight_eq_rowLen, ← length_of_map_card_eq_colLens hT]; exact hc
  have h := congrArg (fun L ↦ L[c]?) hT
  rw [List.getElem?_eq_getElem (by simpa using hc), List.getElem_map,
    List.getElem?_eq_getElem hc', getElem_colLensOfWeight lam hlam hc'] at h
  exact Option.some.inj h

private def toBoundedSSYT (lam : Fin n → ℕ) (hlam : Antitone lam)
    (T : {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T}) :
    TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam) :=
  let μ := youngDiagramOfWeight lam hlam
  have hlen := length_of_map_card_eq_colLens T.2.1
  have hc_lt : ∀ {r c : ℕ}, (r, c) ∈ μ → c < T.1.length := fun {r c} hrc ↦
    hlen.symm ▸ lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hrc)
      (μ.rowLen_anti 0 r (Nat.zero_le r))
  have hr_lt : ∀ {r c : ℕ} (hrc : (r, c) ∈ μ), r < (T.1[c]'(hc_lt hrc)).card := fun {r c} hrc ↦
    (card_getElem_of_map_card_eq_colLens T.2.1 (hc_lt hrc)).symm ▸
      YoungDiagram.mem_iff_lt_colLen.mp hrc
  ⟨{ entry := fun r c ↦
      if h : (r, c) ∈ μ then (Equiv.Perm.sortedGet (T.1[c]'(hc_lt h)) ⟨r, hr_lt h⟩).1 else 0
     row_weak' := fun {r c₁ c₂} hc hcell ↦ by
       have hcell₁ : (r, c₁) ∈ μ := μ.up_left_mem le_rfl hc.le hcell
       rw [dite_eq_left hcell₁, dite_eq_left hcell]
       exact (List.pairwise_iff_getElem.mp ((isSemistandard_iff_pairwise T.1).mp T.2.2)
         c₁ c₂ (hc_lt hcell₁) (hc_lt hcell) hc).2 ⟨r, hr_lt hcell⟩
     col_strict' := fun {r₁ r₂ c} hr hcell ↦ by
       have hcell₁ : (r₁, c) ∈ μ := μ.up_left_mem hr.le le_rfl hcell
       rw [dite_eq_left hcell₁, dite_eq_left hcell]
       exact Equiv.Perm.sortedGet_strictMono _ (Fin.lt_def.mpr hr)
     zeros' := fun hnot ↦ dite_eq_right hnot },
   fun r c hrc ↦ by
     change (if h : (r, c) ∈ μ then _ else 0) < n
     rw [dite_eq_left hrc]; exact (Equiv.Perm.sortedGet _ _).isLt⟩

private theorem toBoundedSSYT_apply_mem (lam : Fin n → ℕ) (hlam : Antitone lam)
    (T : {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T})
    {r c : ℕ} (hrc : (r, c) ∈ youngDiagramOfWeight lam hlam)
    (hc : c < T.1.length) (hr : r < T.1[c].card) :
    (toBoundedSSYT lam hlam T).1 r c = (Equiv.Perm.sortedGet T.1[c] ⟨r, hr⟩).1 := by
  dsimp only [toBoundedSSYT, SemistandardYoungTableau.to_fun_eq_coe]
  exact dite_eq_left hrc

private def colOfBoundedSSYT (lam : Fin n → ℕ) (hlam : Antitone lam)
    (B : TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam)) (c : ℕ) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin ((youngDiagramOfWeight lam hlam).colLen c))).image fun r ↦
    ⟨B.1 r.1 c, B.2 r.1 c (YoungDiagram.mem_iff_lt_colLen.mpr r.2)⟩

private theorem card_colOfBoundedSSYT (lam : Fin n → ℕ) (hlam : Antitone lam)
    (B : TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam)) (c : ℕ) :
    (colOfBoundedSSYT lam hlam B c).card = (youngDiagramOfWeight lam hlam).colLen c := by
  rw [colOfBoundedSSYT, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  have hmono : StrictMono fun r : Fin ((youngDiagramOfWeight lam hlam).colLen c) ↦
      (⟨B.1 r.1 c, B.2 r.1 c (YoungDiagram.mem_iff_lt_colLen.mpr r.2)⟩ : Fin n) :=
    fun _ r₂ hr ↦ B.1.col_strict hr (YoungDiagram.mem_iff_lt_colLen.mpr r₂.2)
  exact hmono.injective

private theorem sortedGet_colOfBoundedSSYT (lam : Fin n → ℕ) (hlam : Antitone lam)
    (B : TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam)) (c : ℕ)
    (r : Fin (colOfBoundedSSYT lam hlam B c).card) :
    (Equiv.Perm.sortedGet (colOfBoundedSSYT lam hlam B c) r).1 = B.1 r.1 c := by
  have hcard := card_colOfBoundedSSYT lam hlam B c
  let f : Fin (colOfBoundedSSYT lam hlam B c).card → Fin n := fun x ↦
    ⟨B.1 x.1 c, B.2 x.1 c (YoungDiagram.mem_iff_lt_colLen.mpr (hcard ▸ x.2))⟩
  have hf_eq : f = (colOfBoundedSSYT lam hlam B c).orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl
      (fun x ↦ Finset.mem_image.mpr ⟨⟨x.1, hcard ▸ x.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ x₂ hx ↦ B.1.col_strict hx (YoungDiagram.mem_iff_lt_colLen.mpr (hcard ▸ x₂.2)))
  rw [Equiv.Perm.sortedGet_def, ← hf_eq]

private def ofBoundedSSYT (lam : Fin n → ℕ) (hlam : Antitone lam)
    (B : TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam)) :
    {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T} :=
  let μ := youngDiagramOfWeight lam hlam
  let L := (List.range (μ.rowLen 0)).map (colOfBoundedSSYT lam hlam B)
  ⟨L,
   by
     rw [colLensOfWeight_def]; simp only [L, List.map_map]
     exact List.map_congr_left fun c _ ↦ card_colOfBoundedSSYT lam hlam B c,
   by
     rw [isSemistandard_iff_pairwise, List.pairwise_iff_getElem]
     intro c₁ c₂ hc₁ hc₂ hlt
     have h1 : L[c₁] = colOfBoundedSSYT lam hlam B c₁ := by simp [L]
     have h2 : L[c₂] = colOfBoundedSSYT lam hlam B c₂ := by simp [L]
     rw [h1, h2, colPairSSYT_def]
     refine ⟨by rw [card_colOfBoundedSSYT, card_colOfBoundedSSYT]; exact μ.colLen_anti _ _ hlt.le,
       fun r ↦ ?_⟩
     rw [Fin.le_def, sortedGet_colOfBoundedSSYT, sortedGet_colOfBoundedSSYT]
     have hr : r.1 < μ.colLen c₂ := by rw [← card_colOfBoundedSSYT lam hlam B c₂]; exact r.2
     exact B.1.row_weak hlt (YoungDiagram.mem_iff_lt_colLen.mpr hr)⟩

/-- **Canonical equivalence with `TauCeti.BoundedSSYT`**: semistandard column-strict fillings of
shape `lam` correspond bijectively to `TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam)`. -/
def ssytEquivBoundedSSYT (lam : Fin n → ℕ) (hlam : Antitone lam) :
    {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T} ≃
      TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam) where
  toFun := toBoundedSSYT lam hlam
  invFun := ofBoundedSSYT lam hlam
  left_inv T := by
    apply Subtype.ext
    have hTlen := length_of_map_card_eq_colLens T.2.1
    refine List.ext_getElem (by simp [ofBoundedSSYT, hTlen]) fun c hc1 hc2 ↦ ?_
    have hTcard := card_getElem_of_map_card_eq_colLens T.2.1 hc2
    have hget : (ofBoundedSSYT lam hlam (toBoundedSSYT lam hlam T)).1[c] =
        colOfBoundedSSYT lam hlam (toBoundedSSYT lam hlam T) c := by simp [ofBoundedSSYT]
    rw [hget]; ext x; rw [colOfBoundedSSYT, Finset.mem_image]
    constructor
    · rintro ⟨r, -, rfl⟩
      have hrc : (r.1, c) ∈ youngDiagramOfWeight lam hlam := YoungDiagram.mem_iff_lt_colLen.mpr r.2
      have hr : r.1 < T.1[c].card := by rw [hTcard]; exact r.2
      have hval := toBoundedSSYT_apply_mem lam hlam T hrc hc2 hr
      have heq : (⟨(toBoundedSSYT lam hlam T).1 r.1 c,
          (toBoundedSSYT lam hlam T).2 r.1 c hrc⟩ : Fin n) =
          Equiv.Perm.sortedGet T.1[c] ⟨r.1, hr⟩ := Fin.ext hval
      rw [heq]; exact Equiv.Perm.sortedGet_mem T.1[c] _
    · intro hx
      have hmem : x ∈ Finset.univ.map (T.1[c].orderEmbOfFin rfl).toEmbedding := by
        rwa [Finset.map_orderEmbOfFin_univ]
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hmem
      have hrc : (r.1, c) ∈ youngDiagramOfWeight lam hlam :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by rw [← hTcard]; exact r.2)
      refine ⟨⟨r.1, by rw [← hTcard]; exact r.2⟩, Finset.mem_univ _, Fin.ext ?_⟩
      dsimp only
      rw [toBoundedSSYT_apply_mem lam hlam T hrc hc2 r.2, Equiv.Perm.sortedGet_def]; rfl
  right_inv B := by
    apply Subtype.ext; ext r c
    by_cases hrc : (r, c) ∈ youngDiagramOfWeight lam hlam
    · have hc : c < (ofBoundedSSYT lam hlam B).1.length := by
        simp only [ofBoundedSSYT, List.length_map, List.length_range]
        exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hrc)
          ((youngDiagramOfWeight lam hlam).rowLen_anti 0 r (Nat.zero_le r))
      have hget : (ofBoundedSSYT lam hlam B).1[c] = colOfBoundedSSYT lam hlam B c := by
        simp [ofBoundedSSYT]
      have hr : r < ((ofBoundedSSYT lam hlam B).1[c]).card := by
        rw [hget, card_colOfBoundedSSYT]; exact YoungDiagram.mem_iff_lt_colLen.mp hrc
      rw [toBoundedSSYT_apply_mem lam hlam _ hrc hc hr]
      generalize hC : (ofBoundedSSYT lam hlam B).1[c] = C at hr hget ⊢
      subst hget; exact sortedGet_colOfBoundedSSYT lam hlam B c ⟨r, hr⟩
    · rw [(toBoundedSSYT lam hlam _).1.zeros hrc, B.1.zeros hrc]

/-- Evaluation of `ssytEquivBoundedSSYT lam hlam T` on a cell `(r, c)` inside the diagram. -/
theorem ssytEquivBoundedSSYT_apply_mem (lam : Fin n → ℕ) (hlam : Antitone lam)
    (T : {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T})
    {r c : ℕ} (hrc : (r, c) ∈ youngDiagramOfWeight lam hlam)
    (hc : c < T.1.length) (hr : r < T.1[c].card) :
    (ssytEquivBoundedSSYT lam hlam T).1 r c = (Equiv.Perm.sortedGet T.1[c] ⟨r, hr⟩).1 :=
  toBoundedSSYT_apply_mem lam hlam T hrc hc hr

/-- Membership in the `c`-th column of `(ssytEquivBoundedSSYT lam hlam).symm B`. -/
theorem mem_ssytEquivBoundedSSYT_symm_getElem (lam : Fin n → ℕ) (hlam : Antitone lam)
    (B : TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam))
    {c : ℕ} (hc : c < ((ssytEquivBoundedSSYT lam hlam).symm B).1.length) (x : Fin n) :
    x ∈ ((ssytEquivBoundedSSYT lam hlam).symm B).1[c] ↔
      ∃ r < (youngDiagramOfWeight lam hlam).colLen c, B.1 r c = x.1 := by
  have hget : ((ssytEquivBoundedSSYT lam hlam).symm B).1[c] = colOfBoundedSSYT lam hlam B c := by
    simp [ssytEquivBoundedSSYT, ofBoundedSSYT]
  rw [hget, colOfBoundedSSYT, Finset.mem_image]
  exact ⟨fun ⟨r, _, hr⟩ ↦ ⟨r.1, r.2, congrArg Fin.val hr⟩,
    fun ⟨r, hr, hBx⟩ ↦ ⟨⟨r, hr⟩, Finset.mem_univ _, Fin.ext hBx⟩⟩

private theorem fillingContent_apply_eq_sum (L : List (Finset (Fin n))) (i : Fin n) :
    fillingContent L i = ∑ c ∈ Finset.range L.length, colVecNat (L.getD c ∅) i := by
  induction L with
  | nil => simp
  | cons C L ih =>
    rw [fillingContent_cons, Pi.add_apply, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

/-- `ssytEquivBoundedSSYT` preserves tableau content. -/
theorem content_ssytEquivBoundedSSYT (lam : Fin n → ℕ) (hlam : Antitone lam)
    (T : {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T}) (i : Fin n) :
    (ssytEquivBoundedSSYT lam hlam T).1.content i.1 = fillingContent T.1 i := by
  set μ := youngDiagramOfWeight lam hlam
  set B := ssytEquivBoundedSSYT lam hlam T
  have hTlen : T.1.length = μ.rowLen 0 := length_of_map_card_eq_colLens T.2.1
  rw [SemistandardYoungTableau.content_apply, fillingContent_apply_eq_sum]
  have hmaps : ∀ cell ∈ μ.cells.filter fun cell ↦ B.1 cell.1 cell.2 = i.1,
      cell.2 ∈ Finset.range T.1.length := fun cell hcell ↦ by
    rw [Finset.mem_range, hTlen]
    exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp (Finset.mem_filter.mp hcell).1)
      (μ.rowLen_anti 0 cell.1 (Nat.zero_le _))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcl : c < T.1.length := Finset.mem_range.mp hc
  have hTcard : T.1[c].card = μ.colLen c := card_getElem_of_map_card_eq_colLens T.2.1 hcl
  rw [List.getD_eq_getElem T.1 ∅ hcl, colVecNat_apply]
  by_cases hi : i ∈ T.1[c]
  · rw [ite_eq_left hi]
    have hmem : i ∈ Finset.univ.map (T.1[c].orderEmbOfFin rfl).toEmbedding := by
      rwa [Finset.map_orderEmbOfFin_univ]
    obtain ⟨r₀, -, hr₀⟩ := Finset.mem_map.mp hmem
    have hcell₀ : (r₀.1, c) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (hTcard ▸ r₀.2)
    have hB₀ : B.1 r₀.1 c = i.1 := by
      rw [ssytEquivBoundedSSYT_apply_mem lam hlam T hcell₀ hcl r₀.2, Equiv.Perm.sortedGet_def]
      exact congrArg Fin.val hr₀
    have hsing : ((μ.cells.filter fun cell ↦ B.1 cell.1 cell.2 = i.1).filter
        fun cell ↦ cell.2 = c) = {(r₀.1, c)} := by
      ext ⟨r, c'⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hrc', hB⟩, rfl⟩
        have hr : r < T.1[c'].card := hTcard.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hrc'
        rw [ssytEquivBoundedSSYT_apply_mem lam hlam T hrc' hcl hr] at hB
        have hEq : Equiv.Perm.sortedGet T.1[c'] ⟨r, hr⟩ = Equiv.Perm.sortedGet T.1[c'] r₀ :=
          Fin.ext (by rw [hB, Equiv.Perm.sortedGet_def]; exact (congrArg Fin.val hr₀).symm)
        exact ⟨congrArg Fin.val ((Equiv.Perm.sortedGet_strictMono T.1[c']).injective hEq), rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨hcell₀, hB₀⟩, rfl⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right hi, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨r, c'⟩ hcell hc'
    dsimp only at hc'; subst hc'
    have hrc : (r, c') ∈ μ := (Finset.mem_filter.mp hcell).1
    have hB : B.1 r c' = i.1 := (Finset.mem_filter.mp hcell).2
    have hr : r < T.1[c'].card := hTcard.symm ▸ YoungDiagram.mem_iff_lt_colLen.mp hrc
    rw [ssytEquivBoundedSSYT_apply_mem lam hlam T hrc hcl hr] at hB
    exact hi ((Fin.ext hB : Equiv.Perm.sortedGet T.1[c'] ⟨r, hr⟩ = i) ▸
      Equiv.Perm.sortedGet_mem T.1[c'] ⟨r, hr⟩)

/-- `ssytEquivBoundedSSYT` maps the highest-weight filling `hwTableau lam hlam` to
`SemistandardYoungTableau.highestWeight (youngDiagramOfWeight lam hlam)`. -/
theorem ssytEquivBoundedSSYT_hwTableau (lam : Fin n → ℕ) (hlam : Antitone lam) :
    (ssytEquivBoundedSSYT lam hlam
      ⟨hwTableau lam hlam, colLens_hwTableau lam hlam, isSemistandard_hwTableau lam hlam⟩).1 =
      SemistandardYoungTableau.highestWeight (youngDiagramOfWeight lam hlam) := by
  ext r c
  by_cases hrc : (r, c) ∈ youngDiagramOfWeight lam hlam
  · have hc : c < (hwTableau lam hlam).length := by
      rw [hwTableau_def, List.length_map, length_colLensOfWeight_eq_rowLen]
      exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hrc)
        ((youngDiagramOfWeight lam hlam).rowLen_anti 0 r (Nat.zero_le _))
    have hc' : c < (colLensOfWeight lam hlam).length := by simpa [hwTableau_def] using hc
    have hget : (hwTableau lam hlam)[c] = hwCol n ((youngDiagramOfWeight lam hlam).colLen c) := by
      simp only [hwTableau_def, List.getElem_map, getElem_colLensOfWeight lam hlam hc']
    have hcolle : (youngDiagramOfWeight lam hlam).colLen c ≤ n :=
      ((youngDiagramOfWeight lam hlam).colLen_anti 0 c (Nat.zero_le c)).trans
        (colLen_zero_youngDiagramOfWeight_le hlam)
    have hr : r < (hwTableau lam hlam)[c].card := by
      rw [hget, card_hwCol hcolle]; exact YoungDiagram.mem_iff_lt_colLen.mp hrc
    rw [ssytEquivBoundedSSYT_apply_mem lam hlam _ hrc hc hr,
      SemistandardYoungTableau.highestWeight_apply, ite_eq_left hrc]
    generalize hC : (hwTableau lam hlam)[c] = C at hr hget ⊢
    subst hget; exact sortedGet_hwCol hcolle ⟨r, hr⟩
  · rw [(ssytEquivBoundedSSYT lam hlam _).1.zeros hrc,
      SemistandardYoungTableau.highestWeight_apply, ite_eq_right hrc]

/-- The semistandard column-strict fillings of a fixed dominant shape form a finite type. -/
noncomputable instance instFintypeSSYT (lam : Fin n → ℕ) (hlam : Antitone lam) :
    Fintype {T : List (Finset (Fin n)) //
      T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T} :=
  Fintype.ofEquiv _ (ssytEquivBoundedSSYT lam hlam).symm

end FillingsAndTableaux

end Papers.arxiv_2407_14652
