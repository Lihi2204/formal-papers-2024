module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Nazar Korniichuk,
   Kostiantyn Molokanov, Severyn Khomych, "The diagonal derivative of a skew Schur polynomial",
   arXiv:2402.14217, https://arxiv.org/abs/2402.14217v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.OfRowLens
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew

/-!
# Bounded Partition Tuples, Shifted Tuples, and Tuple Skew Schur Polynomials

Formalization of Section 1 of Grinberg, Korniichuk, Molokanov, and Khomych (`arXiv:2402.14217v1`):

1. **Bounded partition tuples ($\mathcal{P}_N \subseteq \mathbb{Z}^N$)**: the predicate
   `IsBoundedPartTuple` cutting out weakly decreasing nonnegative integer `N`-tuples, the order
   isomorphism `boundedPartTupleOrderIso` with Young diagrams of at most `N` rows, and exact
   correspondences between subtracting or adding a standard basis vector `Pi.single i 1` and
   erasing a corner or adding an addable cell of the associated Young diagram.
2. **Shifted partition tuples**: the 1-based shifted tuple `shiftedPartTuple` sending `a` to
   $a_i - i$ (written $a_i - (i + 1)$ on 0-based `Fin N`), commuting with unit basis shifts and
   satisfying $\ell_i - m_j = \lambda_i - \mu_j - i + j$.
3. **Tuple skew Schur polynomials**: `tupleSkewSchurPoly` built from `TauCeti.skewSchurPoly` on
   bounded partition tuples, its Jacobi–Trudi determinantal formula, and vanishing when
   containment $\mu \le \lambda$ fails.

## Main declarations

- `Papers.arxiv_2402_14217.IsBoundedPartTuple`,
  `Papers.arxiv_2402_14217.IsBoundedPartTuple.toYoungDiagram`,
  `Papers.arxiv_2402_14217.boundedPartTupleOrderIso`: bounded partition tuples $\mathcal{P}_N$
  and their order isomorphism with Young diagrams of at most `N` rows.
- `Papers.arxiv_2402_14217.isBoundedPartTuple_sub_single_iff_corner`,
  `Papers.arxiv_2402_14217.toYoungDiagram_sub_single`,
  `Papers.arxiv_2402_14217.isBoundedPartTuple_add_single_iff_addable`,
  `Papers.arxiv_2402_14217.toYoungDiagram_add_single`: box-removal and box-addition
  correspondences with corners and addable cells.
- `Papers.arxiv_2402_14217.shiftedPartTuple`,
  `Papers.arxiv_2402_14217.shiftedPartTuple_sub_shiftedPartTuple`: shifted tuples
  $\ell_i = \lambda_i - i$ and $m_i = \mu_i - i$.
- `Papers.arxiv_2402_14217.tupleSkewSchurPoly`,
  `Papers.arxiv_2402_14217.tupleSkewSchurPoly_eq_det_hsymmInt`,
  `Papers.arxiv_2402_14217.tupleSkewSchurPoly_eq_zero_of_not_le`: skew Schur polynomials indexed
  by `N`-tuples, Jacobi–Trudi determinant identity, and non-containment vanishing.

## Source correspondence

Source file: `main.tex` (`arXiv:2402.14217v1`, Section 1)

- Section 1 (`\mathcal{P}_N` and Young diagrams, lines 147–185): `IsBoundedPartTuple`,
  `isBoundedPartTuple_three_examples`, `IsBoundedPartTuple.toYoungDiagram`,
  `boundedPartTupleOrderIso`, `isBoundedPartTuple_sub_single_iff_corner`,
  `toYoungDiagram_sub_single`, `isBoundedPartTuple_add_single_iff_addable`,
  `toYoungDiagram_add_single`, `isBoundedPartTuple_zero_add_single_iff`.
- `\label{pf.thm.1.JT}` and `\label{pf.thm.1.s=0}` (lines 200–233): `tupleSkewSchurPoly`,
  `tupleSkewSchurPoly_eq_det_hsymmInt`, `tupleSkewSchurPoly_eq_zero_of_not_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14217

open Finset MvPolynomial TauCeti

/-! ### Bounded Partition Tuples ($\mathcal{P}_N \subseteq \mathbb{Z}^N$) -/

section BoundedPartTuple

/-- An integer tuple `a : Fin N → ℤ` belongs to $\mathcal{P}_N$ (a **bounded partition tuple** of
length at most `N`) if it is weakly decreasing (`Antitone a`) and entrywise nonnegative. -/
def IsBoundedPartTuple {N : ℕ} (a : Fin N → ℤ) : Prop :=
  Antitone a ∧ ∀ i : Fin N, 0 ≤ a i

/-- Definitional unfolding of `IsBoundedPartTuple`. -/
theorem isBoundedPartTuple_def {N : ℕ} (a : Fin N → ℤ) :
    IsBoundedPartTuple a = (Antitone a ∧ ∀ i : Fin N, 0 ≤ a i) :=
  (rfl)

/-- Logical characterization of `IsBoundedPartTuple` as antitonicity and entrywise
nonnegativity. (Not tagged `@[simp]` so that `IsBoundedPartTuple` remains the `simp`-normal head
for `isBoundedPartTuple_zero` and `tupleSkewSchurPoly_of_isBoundedPartTuple`.) -/
@[grind =]
theorem isBoundedPartTuple_iff {N : ℕ} {a : Fin N → ℤ} :
    IsBoundedPartTuple a ↔ Antitone a ∧ ∀ i : Fin N, 0 ≤ a i :=
  Iff.rfl

/-- Decidability of `IsBoundedPartTuple` on finite integer tuples. -/
instance instDecidableIsBoundedPartTuple {N : ℕ} (a : Fin N → ℤ) :
    Decidable (IsBoundedPartTuple a) :=
  decidable_of_iff (Antitone a ∧ ∀ i : Fin N, 0 ≤ a i) isBoundedPartTuple_iff.symm

/-- The all-zeros tuple `(0, …, 0)` belongs to $\mathcal{P}_N$ for every `N`. -/
@[simp]
theorem isBoundedPartTuple_zero (N : ℕ) : IsBoundedPartTuple (0 : Fin N → ℤ) :=
  ⟨antitone_const, fun _ ↦ le_rfl⟩

/-- Concrete membership and non-membership checks for $\mathcal{P}_3$: `(3, 1, 0)` and `(2, 2, 1)`
belong to $\mathcal{P}_3$, whereas `(2, 1, -1)` and `(1, 2, 1)` do not. -/
theorem isBoundedPartTuple_three_examples :
    IsBoundedPartTuple ![3, 1, 0] ∧
      IsBoundedPartTuple ![2, 2, 1] ∧
      ¬ IsBoundedPartTuple ![2, 1, -1] ∧
      ¬ IsBoundedPartTuple ![1, 2, 1] := by
  decide

/-- Antitonicity of a bounded partition tuple. -/
theorem IsBoundedPartTuple.antitone {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a) :
    Antitone a :=
  (isBoundedPartTuple_iff.mp ha).1

/-- Entrywise nonnegativity of a bounded partition tuple. -/
theorem IsBoundedPartTuple.nonneg {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a)
    (i : Fin N) : 0 ≤ a i :=
  (isBoundedPartTuple_iff.mp ha).2 i

/-- The Young diagram associated to a bounded partition tuple `a : Fin N → ℤ`, whose `i`-th row
has length `(a i).toNat` for `i : Fin N` and `0` for rows `r ≥ N`. -/
def IsBoundedPartTuple.toYoungDiagram {N : ℕ} {a : Fin N → ℤ}
    (ha : IsBoundedPartTuple a) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i ↦ (a i).toNat)
    fun _ _ hij ↦ Int.toNat_le_toNat (ha.antitone hij)

/-- Definitional unfolding of `IsBoundedPartTuple.toYoungDiagram` via
`YoungDiagram.ofRowLensFin`. -/
theorem toYoungDiagram_def {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a) :
    ha.toYoungDiagram =
      YoungDiagram.ofRowLensFin (fun i ↦ (a i).toNat)
        (fun _ _ hij ↦ Int.toNat_le_toNat (ha.antitone hij)) :=
  (rfl)

/-- For `i : Fin N`, the `i`-th row length of `ha.toYoungDiagram` in `ℕ` is `(a i).toNat`. -/
@[simp]
theorem rowLen_toYoungDiagram_nat {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a)
    (i : Fin N) : ha.toYoungDiagram.rowLen i = (a i).toNat := by
  rw [toYoungDiagram_def]
  exact YoungDiagram.rowLen_ofRowLensFin _ _ i

/-- For `i : Fin N`, the `i`-th row length of `ha.toYoungDiagram` cast to `ℤ` recovers `a i`.
(Not tagged `@[simp]` alongside `rowLen_toYoungDiagram_nat` because `simp` rewrites the inner
`rowLen` first.) -/
theorem rowLen_toYoungDiagram_int {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a)
    (i : Fin N) : (ha.toYoungDiagram.rowLen i : ℤ) = a i := by
  rw [rowLen_toYoungDiagram_nat, Int.toNat_of_nonneg (ha.nonneg i)]

/-- Every row of `ha.toYoungDiagram` at index `r ≥ N` has length `0`. -/
@[simp]
theorem rowLen_toYoungDiagram_of_le {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a)
    {r : ℕ} (hr : N ≤ r) : ha.toYoungDiagram.rowLen r = 0 := by
  rw [toYoungDiagram_def]
  exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hr

/-- The Young diagram of a bounded `N`-tuple has at most `N` rows. -/
theorem colLen_zero_toYoungDiagram_le {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a) :
    ha.toYoungDiagram.colLen 0 ≤ N := by
  rw [toYoungDiagram_def]
  exact YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- The number of cells of `ha.toYoungDiagram` is `∑ i : Fin N, (a i).toNat`. -/
@[simp]
theorem card_toYoungDiagram {N : ℕ} {a : Fin N → ℤ} (ha : IsBoundedPartTuple a) :
    ha.toYoungDiagram.card = ∑ i : Fin N, (a i).toNat := by
  rw [toYoungDiagram_def]
  exact YoungDiagram.card_ofRowLensFin _ _

/-- The Young diagram of the zero `N`-tuple is the empty diagram `⊥`. -/
@[simp]
theorem toYoungDiagram_zero (N : ℕ) : (isBoundedPartTuple_zero N).toYoungDiagram = ⊥ := by
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  by_cases hr : r < N
  · simpa using rowLen_toYoungDiagram_nat (isBoundedPartTuple_zero N) ⟨r, hr⟩
  · simp [rowLen_toYoungDiagram_of_le (isBoundedPartTuple_zero N) (Nat.not_lt.mp hr)]

/-- Bounded partition tuples of length `N` are uniquely determined by their Young diagrams. -/
theorem toYoungDiagram_injective {N : ℕ} {a b : Fin N → ℤ}
    {ha : IsBoundedPartTuple a} {hb : IsBoundedPartTuple b}
    (h : ha.toYoungDiagram = hb.toYoungDiagram) : a = b := by
  funext i
  have hi := congrArg (fun μ : YoungDiagram ↦ (μ.rowLen i : ℤ)) h
  simpa only [rowLen_toYoungDiagram_int] using hi

/-- Containment of Young diagrams associated to bounded `N`-tuples is equivalent to entrywise
inequality of tuples. -/
@[simp]
theorem toYoungDiagram_le_iff {N : ℕ} {lam mu : Fin N → ℤ}
    (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    hmu.toYoungDiagram ≤ hlam.toYoungDiagram ↔ mu ≤ lam := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  constructor
  · intro h i
    have hi : (hmu.toYoungDiagram.rowLen i : ℤ) ≤ (hlam.toYoungDiagram.rowLen i : ℤ) :=
      Nat.cast_le.mpr (h i)
    rwa [rowLen_toYoungDiagram_int, rowLen_toYoungDiagram_int] at hi
  · intro h r
    by_cases hr : r < N
    · rw [rowLen_toYoungDiagram_nat hmu ⟨r, hr⟩, rowLen_toYoungDiagram_nat hlam ⟨r, hr⟩]
      exact Int.toNat_le_toNat (h ⟨r, hr⟩)
    · rw [rowLen_toYoungDiagram_of_le hmu (Nat.not_lt.mp hr)]
      exact Nat.zero_le _

/-- Order isomorphism between bounded partition tuples $\mathcal{P}_N$ and Young diagrams with at
most `N` rows. -/
def boundedPartTupleOrderIso (N : ℕ) :
    {a : Fin N → ℤ // IsBoundedPartTuple a} ≃o {μ : YoungDiagram // μ.colLen 0 ≤ N} where
  toFun a := ⟨a.2.toYoungDiagram, colLen_zero_toYoungDiagram_le a.2⟩
  invFun μ := ⟨fun i ↦ (μ.1.rowLen i : ℤ),
    ⟨fun _ _ hij ↦ Nat.cast_le.mpr (μ.1.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩⟩
  left_inv a := by
    ext i
    exact rowLen_toYoungDiagram_int a.2 i
  right_inv μ := by
    ext1
    refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
    dsimp only
    by_cases hr : r < N
    · have h1 := rowLen_toYoungDiagram_nat
        (a := fun i : Fin N ↦ (μ.1.rowLen i : ℤ))
        ⟨fun _ _ hij ↦ Nat.cast_le.mpr (μ.1.rowLen_anti _ _ hij), fun _ ↦ Nat.cast_nonneg _⟩
        ⟨r, hr⟩
      simpa using h1
    · rw [rowLen_toYoungDiagram_of_le _ (Nat.not_lt.mp hr),
        YoungDiagram.rowLen_eq_zero_of_colLen_le (μ.2.trans (Nat.not_lt.mp hr))]
  map_rel_iff' {a b} := toYoungDiagram_le_iff b.2 a.2

/-- Forward evaluation of `boundedPartTupleOrderIso` on the underlying Young diagram. -/
@[simp]
theorem boundedPartTupleOrderIso_apply (N : ℕ) (a : {a : Fin N → ℤ // IsBoundedPartTuple a}) :
    (boundedPartTupleOrderIso N a : YoungDiagram) = a.2.toYoungDiagram :=
  (rfl)

/-- Inverse evaluation of `boundedPartTupleOrderIso` at row index `i : Fin N`. -/
@[simp]
theorem boundedPartTupleOrderIso_symm_apply (N : ℕ)
    (μ : {μ : YoungDiagram // μ.colLen 0 ≤ N}) (i : Fin N) :
    ((boundedPartTupleOrderIso N).symm μ : Fin N → ℤ) i = (μ.1.rowLen i : ℤ) :=
  (rfl)

/-- Subtracting `1` from the `i`-th entry of $\lambda \in \mathcal{P}_N$ stays in $\mathcal{P}_N$
if and only if $\lambda_i > 0$ and the final box `(i, (lam i).toNat - 1)` of row `i` is a corner
of `hlam.toYoungDiagram`. -/
theorem isBoundedPartTuple_sub_single_iff_corner {N : ℕ} {lam : Fin N → ℤ}
    (hlam : IsBoundedPartTuple lam) (i : Fin N) :
    IsBoundedPartTuple (lam - Pi.single i 1) ↔
      0 < lam i ∧ ((i : ℕ), (lam i).toNat - 1) ∈ hlam.toYoungDiagram.corners := by
  rw [isBoundedPartTuple_iff, YoungDiagram.mem_corners, YoungDiagram.isCorner_def]
  constructor
  · rintro ⟨hanti, hnn⟩
    have hpos : 0 < lam i := by
      have hi := hnn i
      simp only [Pi.sub_apply, Pi.single_eq_same] at hi
      omega
    refine ⟨hpos, ?_, ?_, ?_⟩
    · rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_toYoungDiagram_nat]
      omega
    · rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_toYoungDiagram_nat]
      omega
    · rw [YoungDiagram.mem_iff_lt_rowLen]
      by_cases hlt : (i : ℕ) + 1 < N
      · let i' : Fin N := ⟨(i : ℕ) + 1, hlt⟩
        have hii' : i ≤ i' := Fin.le_def.mpr (Nat.le_succ _)
        have hne : i' ≠ i := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [i'] at this; omega
        have hstep := hanti hii'
        simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hstep
        have hrow : hlam.toYoungDiagram.rowLen ((i : ℕ) + 1) = (lam i').toNat :=
          rowLen_toYoungDiagram_nat hlam i'
        rw [hrow]
        omega
      · rw [rowLen_toYoungDiagram_of_le hlam (Nat.not_lt.mp hlt)]
        omega
  · rintro ⟨hpos, -, -, hbelow⟩
    rw [YoungDiagram.mem_iff_lt_rowLen, not_lt] at hbelow
    refine ⟨fun u v huv ↦ ?_, fun k ↦ ?_⟩
    · rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · simp only [Pi.sub_apply]
        by_cases hui : u = i
        · subst hui
          have hne : v ≠ u := hlt.ne'
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne]
          have hv1 : (u : ℕ) + 1 ≤ (v : ℕ) := hlt
          have hrv : hlam.toYoungDiagram.rowLen v ≤ (lam u).toNat - 1 :=
            (hlam.toYoungDiagram.rowLen_anti ((u : ℕ) + 1) v hv1).trans hbelow
          rw [rowLen_toYoungDiagram_nat] at hrv
          have hnnv := hlam.nonneg v
          omega
        · rw [Pi.single_eq_of_ne hui, sub_zero]
          have hvu := hlam.antitone huv
          by_cases hvi : v = i
          · subst hvi
            rw [Pi.single_eq_same]
            omega
          · rw [Pi.single_eq_of_ne hvi]
            omega
    · simp only [Pi.sub_apply]
      by_cases hki : k = i
      · subst hki
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hki, sub_zero]
        exact hlam.nonneg k

/-- When $\lambda - e_i \in \mathcal{P}_N$, its Young diagram is obtained from that of $\lambda$
by erasing the corner `(i, (lam i).toNat - 1)`. -/
theorem toYoungDiagram_sub_single {N : ℕ} {lam : Fin N → ℤ}
    (hlam : IsBoundedPartTuple lam) {i : Fin N}
    (hi : IsBoundedPartTuple (lam - Pi.single i 1)) :
    hi.toYoungDiagram = hlam.toYoungDiagram.erase ((i : ℕ), (lam i).toNat - 1) := by
  obtain ⟨hpos, hmem⟩ := (isBoundedPartTuple_sub_single_iff_corner hlam i).mp hi
  have hcor : hlam.toYoungDiagram.IsCorner ((i : ℕ), (lam i).toNat - 1) :=
    YoungDiagram.mem_corners.mp hmem
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [hcor.rowLen_erase]
  by_cases hr : r < N
  · rw [rowLen_toYoungDiagram_nat hi ⟨r, hr⟩, rowLen_toYoungDiagram_nat hlam ⟨r, hr⟩]
    by_cases hir : (i : ℕ) = r
    · have hfin : (⟨r, hr⟩ : Fin N) = i := Fin.ext hir.symm
      simp only [hir, ite_true, hfin, Pi.sub_apply, Pi.single_eq_same]
      omega
    · have hfin : (⟨r, hr⟩ : Fin N) ≠ i := fun h ↦ hir (congrArg Fin.val h).symm
      simp only [hir, ite_false, Pi.sub_apply, Pi.single_eq_of_ne hfin, sub_zero]
  · have hir : (i : ℕ) ≠ r := by have := i.isLt; omega
    simp only [hir, ite_false, rowLen_toYoungDiagram_of_le hi (Nat.not_lt.mp hr),
      rowLen_toYoungDiagram_of_le hlam (Nat.not_lt.mp hr)]

/-- Adding `1` to the `i`-th entry of $\mu \in \mathcal{P}_N$ stays in $\mathcal{P}_N$ if and only
if the cell `(i, (mu i).toNat)` is addable to `hmu.toYoungDiagram`. -/
theorem isBoundedPartTuple_add_single_iff_addable {N : ℕ} {mu : Fin N → ℤ}
    (hmu : IsBoundedPartTuple mu) (i : Fin N) :
    IsBoundedPartTuple (mu + Pi.single i 1) ↔
      ((i : ℕ), (mu i).toNat) ∈ hmu.toYoungDiagram.addables := by
  rw [isBoundedPartTuple_iff, YoungDiagram.mem_addables, YoungDiagram.isAddable_iff_rowLen,
    rowLen_toYoungDiagram_nat hmu i]
  constructor
  · rintro ⟨hanti, -⟩
    refine ⟨rfl, fun r' hr' ↦ ?_⟩
    have hlt : r' < N := by have := i.isLt; omega
    let i' : Fin N := ⟨r', hlt⟩
    have hii' : i' ≤ i := Fin.le_def.mpr (by dsimp only [i']; omega)
    have hne : i' ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [i'] at this; omega
    have hstep := hanti hii'
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at hstep
    have hrow : hmu.toYoungDiagram.rowLen r' = (mu i').toNat := rowLen_toYoungDiagram_nat hmu i'
    rw [hrow]
    have hnn := hmu.nonneg i
    omega
  · rintro ⟨-, hprev⟩
    refine ⟨fun u v huv ↦ ?_, fun k ↦ ?_⟩
    · rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · simp only [Pi.add_apply]
        by_cases hvi : v = i
        · subst hvi
          have hne : u ≠ v := hlt.ne
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero]
          have hvpos : 0 < (v : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
          have hlt_prev := hprev ((v : ℕ) - 1) (by omega)
          let v' : Fin N := ⟨(v : ℕ) - 1, by have := v.isLt; omega⟩
          have hrow : hmu.toYoungDiagram.rowLen ((v : ℕ) - 1) = (mu v').toNat :=
            rowLen_toYoungDiagram_nat hmu v'
          rw [hrow] at hlt_prev
          have huv' : u ≤ v' := Fin.le_def.mpr (by
            dsimp only [v']
            have : (u : ℕ) < (v : ℕ) := hlt
            omega)
          have hmu_uv' := hmu.antitone huv'
          have hnn_v := hmu.nonneg v
          have hnn_v' := hmu.nonneg v'
          omega
        · rw [Pi.single_eq_of_ne hvi, add_zero]
          have hvu := hmu.antitone huv
          by_cases hui : u = i
          · subst hui
            rw [Pi.single_eq_same]
            omega
          · rw [Pi.single_eq_of_ne hui]
            omega
    · simp only [Pi.add_apply]
      by_cases hki : k = i
      · subst hki
        rw [Pi.single_eq_same]
        have := hmu.nonneg k
        omega
      · rw [Pi.single_eq_of_ne hki, add_zero]
        exact hmu.nonneg k

/-- When $\mu + e_i \in \mathcal{P}_N$, its Young diagram is obtained from that of $\mu$ by adding
the cell `(i, (mu i).toNat)`. -/
theorem toYoungDiagram_add_single {N : ℕ} {mu : Fin N → ℤ}
    (hmu : IsBoundedPartTuple mu) {i : Fin N}
    (hi : IsBoundedPartTuple (mu + Pi.single i 1)) :
    hi.toYoungDiagram = hmu.toYoungDiagram.addCell ((i : ℕ), (mu i).toNat) := by
  have hadd : hmu.toYoungDiagram.IsAddable ((i : ℕ), (mu i).toNat) :=
    YoungDiagram.mem_addables.mp ((isBoundedPartTuple_add_single_iff_addable hmu i).mp hi)
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [hadd.rowLen_addCell]
  by_cases hr : r < N
  · rw [rowLen_toYoungDiagram_nat hi ⟨r, hr⟩, rowLen_toYoungDiagram_nat hmu ⟨r, hr⟩]
    by_cases hir : (i : ℕ) = r
    · have hfin : (⟨r, hr⟩ : Fin N) = i := Fin.ext hir.symm
      have hnn := hmu.nonneg i
      simp only [hir, ite_true, hfin, Pi.add_apply, Pi.single_eq_same]
      omega
    · have hfin : (⟨r, hr⟩ : Fin N) ≠ i := fun h ↦ hir (congrArg Fin.val h).symm
      simp only [hir, ite_false, Pi.add_apply, Pi.single_eq_of_ne hfin, add_zero]
  · have hir : (i : ℕ) ≠ r := by have := i.isLt; omega
    simp only [hir, ite_false, rowLen_toYoungDiagram_of_le hi (Nat.not_lt.mp hr),
      rowLen_toYoungDiagram_of_le hmu (Nat.not_lt.mp hr)]

/-- Adding `1` to the `i`-th entry of the zero `N`-tuple stays in $\mathcal{P}_N$
if and only if `(i : ℕ) = 0`. -/
theorem isBoundedPartTuple_zero_add_single_iff {N : ℕ} (i : Fin N) :
    IsBoundedPartTuple ((0 : Fin N → ℤ) + Pi.single i 1) ↔ (i : ℕ) = 0 := by
  rw [isBoundedPartTuple_add_single_iff_addable (isBoundedPartTuple_zero N) i,
    toYoungDiagram_zero, YoungDiagram.mem_addables, YoungDiagram.isAddable_iff_rowLen,
    YoungDiagram.rowLen_bot]
  simp only [Pi.zero_apply, Int.toNat_zero, true_and]
  constructor
  · intro h
    by_contra hi
    have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi
    have hlt := h ((i : ℕ) - 1) (by omega)
    simp at hlt
  · intro hi r' hr'
    omega

end BoundedPartTuple

/-! ### Shifted Partition Tuples ($\ell_i = \lambda_i - i$) -/

section ShiftedPartTuple

/-- The **shifted tuple** associated to `a : Fin N → ℤ`, sending `0`-based index `i : Fin N`
(corresponding to `1`-based index `i + 1 ∈ [N]`) to `a i - ((i : ℤ) + 1)`. -/
def shiftedPartTuple {N : ℕ} (a : Fin N → ℤ) (i : Fin N) : ℤ :=
  a i - ((i : ℤ) + 1)

/-- Definitional unfolding of `shiftedPartTuple`. -/
theorem shiftedPartTuple_def {N : ℕ} (a : Fin N → ℤ) :
    shiftedPartTuple a = fun i ↦ a i - ((i : ℤ) + 1) :=
  (rfl)

/-- Pointwise evaluation of `shiftedPartTuple`. -/
@[simp, grind =]
theorem shiftedPartTuple_apply {N : ℕ} (a : Fin N → ℤ) (i : Fin N) :
    shiftedPartTuple a i = a i - ((i : ℤ) + 1) :=
  (rfl)

/-- Subtracting a single-entry vector commutes with `shiftedPartTuple`. -/
@[simp]
theorem shiftedPartTuple_sub_single {N : ℕ} (a : Fin N → ℤ) (k : Fin N) (v : ℤ) :
    shiftedPartTuple (a - Pi.single k v) = shiftedPartTuple a - Pi.single k v := by
  ext i
  simp only [shiftedPartTuple_apply, Pi.sub_apply]
  ring

/-- Adding a single-entry vector commutes with `shiftedPartTuple`. -/
@[simp]
theorem shiftedPartTuple_add_single {N : ℕ} (a : Fin N → ℤ) (k : Fin N) (v : ℤ) :
    shiftedPartTuple (a + Pi.single k v) = shiftedPartTuple a + Pi.single k v := by
  ext i
  simp only [shiftedPartTuple_apply, Pi.add_apply]
  ring

/-- Differences of shifted tuple entries cancel the `+ 1` index offset:
$\ell_i - m_j = \lambda_i - \mu_j - i + j$. -/
theorem shiftedPartTuple_sub_shiftedPartTuple {N : ℕ} (lam mu : Fin N → ℤ) (i j : Fin N) :
    shiftedPartTuple lam i - shiftedPartTuple mu j = lam i - mu j - (i : ℤ) + (j : ℤ) := by
  simp only [shiftedPartTuple_apply]
  ring

end ShiftedPartTuple

/-! ### Tuple Skew Schur Polynomials and Jacobi–Trudi -/

section TupleSkewSchur

/-- The **skew Schur polynomial** $s_{\lambda/\mu}(x_0, \dots, x_{N-1})$ indexed by `N`-tuples
`lam mu : Fin N → ℤ`, equal to `TauCeti.skewSchurPoly` on their Young diagrams when both tuples
belong to $\mathcal{P}_N$, and `0` otherwise. -/
noncomputable def tupleSkewSchurPoly (R : Type*) [CommSemiring R] {N : ℕ}
    (lam mu : Fin N → ℤ) : MvPolynomial (Fin N) R :=
  if h : IsBoundedPartTuple lam ∧ IsBoundedPartTuple mu then
    skewSchurPoly N R h.2.toYoungDiagram h.1.toYoungDiagram
  else 0

/-- Definitional unfolding of `tupleSkewSchurPoly`. -/
theorem tupleSkewSchurPoly_def (R : Type*) [CommSemiring R] {N : ℕ} (lam mu : Fin N → ℤ) :
    tupleSkewSchurPoly R lam mu =
      if h : IsBoundedPartTuple lam ∧ IsBoundedPartTuple mu then
        skewSchurPoly N R h.2.toYoungDiagram h.1.toYoungDiagram
      else 0 :=
  (rfl)

/-- On bounded partition tuples $\lambda, \mu \in \mathcal{P}_N$, `tupleSkewSchurPoly` reduces to
`TauCeti.skewSchurPoly` on their Young diagrams. -/
@[simp]
theorem tupleSkewSchurPoly_of_isBoundedPartTuple (R : Type*) [CommSemiring R] {N : ℕ}
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    tupleSkewSchurPoly R lam mu =
      skewSchurPoly N R hmu.toYoungDiagram hlam.toYoungDiagram := by
  simp only [tupleSkewSchurPoly_def, hlam, hmu, and_self, ↓reduceDIte]

/-- `tupleSkewSchurPoly` vanishes when the outer tuple `lam` is not in $\mathcal{P}_N$. -/
theorem tupleSkewSchurPoly_eq_zero_of_not_left (R : Type*) [CommSemiring R] {N : ℕ}
    {lam mu : Fin N → ℤ} (hlam : ¬ IsBoundedPartTuple lam) :
    tupleSkewSchurPoly R lam mu = 0 := by
  simp only [tupleSkewSchurPoly_def, hlam, false_and, ↓reduceDIte]

/-- `tupleSkewSchurPoly` vanishes when the inner tuple `mu` is not in $\mathcal{P}_N$. -/
theorem tupleSkewSchurPoly_eq_zero_of_not_right (R : Type*) [CommSemiring R] {N : ℕ}
    {lam mu : Fin N → ℤ} (hmu : ¬ IsBoundedPartTuple mu) :
    tupleSkewSchurPoly R lam mu = 0 := by
  simp only [tupleSkewSchurPoly_def, hmu, and_false, ↓reduceDIte]

/-- Pushing coefficients along a ring homomorphism preserves `tupleSkewSchurPoly`. -/
@[simp]
theorem map_tupleSkewSchurPoly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {N : ℕ} (lam mu : Fin N → ℤ) :
    MvPolynomial.map f (tupleSkewSchurPoly R lam mu) = tupleSkewSchurPoly S lam mu := by
  rw [tupleSkewSchurPoly_def, tupleSkewSchurPoly_def]
  split_ifs with h
  · exact map_skewSchurPoly f
  · exact map_zero _

/-- Evaluating `tupleSkewSchurPoly` at inner tuple `0` gives the straight Schur polynomial
`TauCeti.diagramSchurPoly` when $\lambda \in \mathcal{P}_N$, and `0` otherwise. -/
@[simp]
theorem tupleSkewSchurPoly_zero_right (R : Type*) [CommSemiring R] {N : ℕ} (lam : Fin N → ℤ) :
    tupleSkewSchurPoly R lam 0 =
      if hlam : IsBoundedPartTuple lam then diagramSchurPoly N R hlam.toYoungDiagram else 0 := by
  by_cases hlam : IsBoundedPartTuple lam
  · simp only [hlam, ↓reduceDIte,
      tupleSkewSchurPoly_of_isBoundedPartTuple R hlam (isBoundedPartTuple_zero N),
      toYoungDiagram_zero, skewSchurPoly_bot]
  · simp only [hlam, ↓reduceDIte, tupleSkewSchurPoly_eq_zero_of_not_left R hlam]

/-- For a bounded partition tuple $\lambda \in \mathcal{P}_N$, evaluating `tupleSkewSchurPoly` at
inner tuple `0` gives the straight Schur polynomial `TauCeti.diagramSchurPoly`. -/
theorem tupleSkewSchurPoly_zero_right_of_isBoundedPartTuple (R : Type*) [CommSemiring R] {N : ℕ}
    {lam : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) :
    tupleSkewSchurPoly R lam 0 = diagramSchurPoly N R hlam.toYoungDiagram := by
  simp [hlam]

/-- **Jacobi–Trudi formula for tuple skew Schur polynomials**: for any commutative ring `R` and
bounded partition tuples $\lambda, \mu \in \mathcal{P}_N$,
$s_{\lambda/\mu} = \det(h_{\lambda_i - \mu_j - i + j})_{0 \le i, j < N}$. -/
theorem tupleSkewSchurPoly_eq_det_hsymmInt {N : ℕ} (R : Type*) [CommRing R]
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    tupleSkewSchurPoly R lam mu =
      (Matrix.of fun i j : Fin N ↦
        hsymmInt (Fin N) R (lam i - mu j - (i : ℤ) + (j : ℤ))).det := by
  rw [tupleSkewSchurPoly_of_isBoundedPartTuple R hlam hmu,
    skewSchurPoly_eq_det_hsymmInt N R hmu.toYoungDiagram hlam.toYoungDiagram
      (colLen_zero_toYoungDiagram_le hmu) (colLen_zero_toYoungDiagram_le hlam)]
  congr 1
  ext i j : 1
  simp only [Matrix.of_apply, rowLen_toYoungDiagram_int]
  congr 1
  ring

/-- `tupleSkewSchurPoly` vanishes unless $\mu \le \lambda$ entrywise. -/
theorem tupleSkewSchurPoly_eq_zero_of_not_le {N : ℕ} (R : Type*) [CommSemiring R]
    {lam mu : Fin N → ℤ} (hnot : ¬ mu ≤ lam) :
    tupleSkewSchurPoly R lam mu = 0 := by
  rw [tupleSkewSchurPoly_def]
  split_ifs with h
  · exact skewSchurPoly_eq_zero_of_not_le ((toYoungDiagram_le_iff h.1 h.2).not.mpr hnot)
  · rfl

end TupleSkewSchur

end Papers.arxiv_2402_14217
