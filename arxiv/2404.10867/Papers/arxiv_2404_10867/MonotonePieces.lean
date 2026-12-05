module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10867.EntropyDef
public import Papers.arxiv_2404_10867.PiecewiseRefinement

import Mathlib.Topology.Order.Compact

/-!
# Monotonicity Partitions and Minimal Piece Counts for Iterated Pc-Maps

Formalization of `\eqref{Emily}` (`main.tex:179-183`, $\Phi(f^n)$ and $c_n$), subdivision-based
construction of monotonicity partitions on `[a, b]`, and existence of finite monotonicity
partitions ($1 \le c_n$) for every iterate `f^[n]` of a pc-map (`arXiv:2404.10867`).
Submultiplicativity $c_{m+n} \le c_m c_n$ and Fekete convergence of $\frac{1}{n}\log c_n$ continue
in `LapEntropy.lean`.

## Main declarations

- `Papers.arxiv_2404_10867.IsMonoContExtOn`,
  `Papers.arxiv_2404_10867.IsMonotonePartition`,
  `Papers.arxiv_2404_10867.monotonePartitions`,
  `Papers.arxiv_2404_10867.monotonePieceCount`:
  monotonicity-and-continuous-extension predicate, partitions $\Phi(g)$, and minimal count $c_g$.
- `Papers.arxiv_2404_10867.monotonePieceCount_congr_finite`:
  invariance under changing `g` on a finite set (e.g. adding removable discontinuities).
- `Papers.arxiv_2404_10867.isMonotonePartition_subdiv_of_Ioo`,
  `Papers.arxiv_2404_10867.isMonotonePartition_subdiv_of_disjoint_iterBoundarySet`,
  `Papers.arxiv_2404_10867.monotonePartitions_iterate_nonempty`,
  `Papers.arxiv_2404_10867.one_le_monotonePieceCount_iterate`:
  subdivision partition builder, existence of finite monotonicity partitions, and $1 \le c_n$.

## Source correspondence

- `main.tex:179-183` (`\eqref{Emily}`): `IsMonoContExtOn`, `IsMonotonePartition`,
  `monotonePartitions`, `monotonePieceCount`, `monotonePieceCount_congr_finite`,
  `monotonePartitions_iterate_nonempty`, `one_le_monotonePieceCount_iterate`.

## Formalization Notes

None in this module (`NaturalCover.lean` and `MisiurewiczSzlenk.lean` document the `main.tex:1046`,
`main.tex:1071`, and `main.tex:203-205` errata).
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section MonotonePartitionsDef

/-- `g` is monotonic and continuously extendable on `S ⊆ Set.Icc a b`: there exists `F`
continuous and monotone or antitone on `S` such that `g` tends to `F x` along `𝓝[≠] x` for every
`x ∈ S` (`\eqref{Emily}`, `main.tex:183`). -/
def IsMonoContExtOn {a b : ℝ} (g : Set.Icc a b → Set.Icc a b) (S : Set (Set.Icc a b)) : Prop :=
  ∃ F : Set.Icc a b → Set.Icc a b,
    ContinuousOn F S ∧ (MonotoneOn F S ∨ AntitoneOn F S) ∧
    ∀ x ∈ S, Tendsto g (𝓝[≠] x) (𝓝 (F x))

/-- Definitional expansion of `IsMonoContExtOn`. -/
theorem isMonoContExtOn_def {a b : ℝ} (g : Set.Icc a b → Set.Icc a b)
    (S : Set (Set.Icc a b)) :
    IsMonoContExtOn g S =
      (∃ F : Set.Icc a b → Set.Icc a b,
        ContinuousOn F S ∧ (MonotoneOn F S ∨ AntitoneOn F S) ∧
        ∀ x ∈ S, Tendsto g (𝓝[≠] x) (𝓝 (F x))) := by rfl

/-- Characterization of `IsMonoContExtOn`. -/
@[simp, grind =]
theorem isMonoContExtOn_iff {a b : ℝ} {g : Set.Icc a b → Set.Icc a b}
    {S : Set (Set.Icc a b)} :
    IsMonoContExtOn g S ↔
      ∃ F : Set.Icc a b → Set.Icc a b,
        ContinuousOn F S ∧ (MonotoneOn F S ∨ AntitoneOn F S) ∧
        ∀ x ∈ S, Tendsto g (𝓝[≠] x) (𝓝 (F x)) := by rfl

/-- Restriction of `IsMonoContExtOn` to a subset. -/
theorem IsMonoContExtOn.mono {a b : ℝ} {g : Set.Icc a b → Set.Icc a b}
    {S T : Set (Set.Icc a b)} (hg : IsMonoContExtOn g T) (hST : S ⊆ T) :
    IsMonoContExtOn g S := by
  rcases hg with ⟨F, hcont, hmono, hlim⟩
  exact ⟨F, hcont.mono hST, hmono.elim (fun h ↦ Or.inl (h.mono hST))
    (fun h ↦ Or.inr (h.mono hST)), fun x hx ↦ hlim x (hST hx)⟩

/-- Modifying `g` on a finite set (e.g. adding removable discontinuities) preserves
`IsMonoContExtOn` (`main.tex:183`). -/
theorem isMonoContExtOn_congr_finite {a b : ℝ} {g₁ g₂ : Set.Icc a b → Set.Icc a b}
    (hfin : {x : Set.Icc a b | g₁ x ≠ g₂ x}.Finite) (S : Set (Set.Icc a b)) :
    IsMonoContExtOn g₁ S ↔ IsMonoContExtOn g₂ S := by
  have heq : ∀ x : Set.Icc a b, ∀ᶠ t in 𝓝[≠] x, g₁ t = g₂ t := fun x ↦ by
    have hclosed : IsClosed ({t : Set.Icc a b | g₁ t ≠ g₂ t} \ {x}) :=
      (hfin.subset Set.sdiff_subset).isClosed
    have hmem : ({t : Set.Icc a b | g₁ t ≠ g₂ t} \ {x})ᶜ ∈ 𝓝 x :=
      hclosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht1 ht2
    by_contra hne
    exact ht1 ⟨hne, ht2⟩
  constructor <;> rintro ⟨F, hcont, hmono, hlim⟩
  · exact ⟨F, hcont, hmono, fun x hx ↦ (hlim x hx).congr' (heq x)⟩
  · exact ⟨F, hcont, hmono, fun x hx ↦ (hlim x hx).congr' ((heq x).mono fun _ h ↦ h.symm)⟩

/-- A partition `part` of `Set.Icc a b` into intervals with non-empty interior on each of whose
interiors `g` is monotonic and continuously extendable (`\eqref{Emily}`, `main.tex:181-183`). -/
def IsMonotonePartition {a b : ℝ} (g : Set.Icc a b → Set.Icc a b)
    (part : Finset (Set (Set.Icc a b))) : Prop :=
  (part : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id ∧
  (⋃ P ∈ part, P) = Set.univ ∧
  ∀ P ∈ part, P.OrdConnected ∧ (interior P).Nonempty ∧ IsMonoContExtOn g (interior P)

/-- Definitional expansion of `IsMonotonePartition`. -/
theorem isMonotonePartition_def {a b : ℝ} (g : Set.Icc a b → Set.Icc a b)
    (part : Finset (Set (Set.Icc a b))) :
    IsMonotonePartition g part =
      ((part : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id ∧
        (⋃ P ∈ part, P) = Set.univ ∧
        ∀ P ∈ part, P.OrdConnected ∧ (interior P).Nonempty ∧ IsMonoContExtOn g (interior P)) := by
  rfl

/-- Characterization of `IsMonotonePartition`. -/
@[simp, grind =]
theorem isMonotonePartition_iff {a b : ℝ} {g : Set.Icc a b → Set.Icc a b}
    {part : Finset (Set (Set.Icc a b))} :
    IsMonotonePartition g part ↔
      (part : Set (Set (Set.Icc a b))).PairwiseDisjoint _root_.id ∧
      (⋃ P ∈ part, P) = Set.univ ∧
      ∀ P ∈ part, P.OrdConnected ∧ (interior P).Nonempty ∧ IsMonoContExtOn g (interior P) := by
  rfl

/-- Modifying `g` on a finite set preserves `IsMonotonePartition` (`main.tex:183`). -/
theorem isMonotonePartition_congr_finite {a b : ℝ} {g₁ g₂ : Set.Icc a b → Set.Icc a b}
    (hfin : {x : Set.Icc a b | g₁ x ≠ g₂ x}.Finite) (part : Finset (Set (Set.Icc a b))) :
    IsMonotonePartition g₁ part ↔ IsMonotonePartition g₂ part := by
  simp only [isMonotonePartition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun P _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact isMonoContExtOn_congr_finite hfin (interior P)

/-- Collection `\Phi(g)` of all monotonicity partitions of `g` (`main.tex:182`). -/
def monotonePartitions {a b : ℝ} (g : Set.Icc a b → Set.Icc a b) :
    Set (Finset (Set (Set.Icc a b))) :=
  {part | IsMonotonePartition g part}

/-- Definitional expansion of `monotonePartitions`. -/
theorem monotonePartitions_def {a b : ℝ} (g : Set.Icc a b → Set.Icc a b) :
    monotonePartitions g = {part | IsMonotonePartition g part} := by rfl

/-- Membership characterization for `monotonePartitions`. -/
@[simp, grind =]
theorem mem_monotonePartitions_iff {a b : ℝ} {g : Set.Icc a b → Set.Icc a b}
    {part : Finset (Set (Set.Icc a b))} :
    part ∈ monotonePartitions g ↔ IsMonotonePartition g part := by rfl

/-- Minimal number of monotonicity-and-continuous-extension pieces of `g`,
`c_g := min {#part : part ∈ Φ(g)}` (`\eqref{Emily}`, `main.tex:181`). -/
noncomputable def monotonePieceCount {a b : ℝ} (_hab : a < b)
    (g : Set.Icc a b → Set.Icc a b) : ℕ :=
  sInf {k : ℕ | ∃ part ∈ monotonePartitions g, part.card = k}

/-- Definitional expansion of `monotonePieceCount`. -/
theorem monotonePieceCount_def {a b : ℝ} (hab : a < b) (g : Set.Icc a b → Set.Icc a b) :
    monotonePieceCount hab g = sInf {k : ℕ | ∃ part ∈ monotonePartitions g, part.card = k} := by
  rfl

/-- Adding removable discontinuities (modifying `g` on finitely many points) does not change
`monotonePieceCount` (`main.tex:183`). -/
theorem monotonePieceCount_congr_finite {a b : ℝ} (hab : a < b)
    {g₁ g₂ : Set.Icc a b → Set.Icc a b} (hfin : {x : Set.Icc a b | g₁ x ≠ g₂ x}.Finite) :
    monotonePieceCount hab g₁ = monotonePieceCount hab g₂ := by
  have hpart : monotonePartitions g₁ = monotonePartitions g₂ := by
    ext part
    exact isMonotonePartition_congr_finite hfin part
  rw [monotonePieceCount_def, monotonePieceCount_def, hpart]

/-- `monotonePieceCount hab g ≤ part.card` for any `part ∈ Φ(g)`. -/
theorem monotonePieceCount_le_of_isMonotonePartition {a b : ℝ} {hab : a < b}
    {g : Set.Icc a b → Set.Icc a b} {part : Finset (Set (Set.Icc a b))}
    (hpart : IsMonotonePartition g part) :
    monotonePieceCount hab g ≤ part.card :=
  Nat.sInf_le ⟨part, hpart, rfl⟩

/-- Any partition of `[a, b]` (`a < b`) is non-empty, hence `1 ≤ part.card`. -/
theorem IsMonotonePartition.one_le_card {a b : ℝ} (hab : a < b)
    {g : Set.Icc a b → Set.Icc a b} {part : Finset (Set (Set.Icc a b))}
    (hpart : IsMonotonePartition g part) : 1 ≤ part.card := by
  rw [isMonotonePartition_iff] at hpart
  have hx : PcMap.leftEnd (hab := hab) ∈ ⋃ P ∈ part, P := hpart.2.1.symm ▸ Set.mem_univ _
  obtain ⟨P, hP, _⟩ := Set.mem_iUnion₂.mp hx
  exact Finset.card_pos.mpr ⟨P, hP⟩

/-- Whenever `Φ(g)` is non-empty, there exists a partition achieving `monotonePieceCount hab g` and
`1 ≤ monotonePieceCount hab g`. -/
theorem exists_isMonotonePartition_card_eq {a b : ℝ} (hab : a < b)
    {g : Set.Icc a b → Set.Icc a b} (hne : (monotonePartitions g).Nonempty) :
    1 ≤ monotonePieceCount hab g ∧
      ∃ part ∈ monotonePartitions g, part.card = monotonePieceCount hab g := by
  obtain ⟨part₀, hpart₀⟩ := hne
  have hS : {k : ℕ | ∃ part ∈ monotonePartitions g, part.card = k}.Nonempty :=
    ⟨part₀.card, part₀, hpart₀, rfl⟩
  obtain ⟨part, hpart, hcard⟩ := Nat.sInf_mem hS
  rw [← monotonePieceCount_def hab g] at hcard
  exact ⟨hcard ▸ IsMonotonePartition.one_le_card hab hpart, part, hpart, hcard⟩

end MonotonePartitionsDef

section SubdivisionPartitions

private noncomputable def midIcc {a b : ℝ} (x y : Set.Icc a b) : Set.Icc a b :=
  ⟨((x : ℝ) + y) / 2, ⟨by linarith [x.2.1, y.2.1], by linarith [x.2.2, y.2.2]⟩⟩

private lemma lt_midIcc {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : x < midIcc x y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private lemma midIcc_lt {a b : ℝ} {x y : Set.Icc a b} (hxy : x < y) : midIcc x y < y :=
  Subtype.coe_lt_coe.mp (by dsimp [midIcc]; linarith [Subtype.coe_lt_coe.mpr hxy])

private def subdivOpenCell {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b) (i : Fin M) :
    Set (Set.Icc a b) :=
  {x | (i.1 = 0 ∨ s i.castSucc < x) ∧ (i.1 + 1 = M ∨ x < s i.succ)}

private lemma isOpen_subdivOpenCell {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b)
    (i : Fin M) : IsOpen (subdivOpenCell s i) := by
  have h1 : IsOpen {x : Set.Icc a b | i.1 = 0 ∨ s i.castSucc < x} := by
    by_cases h : i.1 = 0 <;> [simp [h]; (simp only [h, false_or]; exact isOpen_Ioi)]
  have h2 : IsOpen {x : Set.Icc a b | i.1 + 1 = M ∨ x < s i.succ} := by
    by_cases h : i.1 + 1 = M <;> [simp [h]; (simp only [h, false_or]; exact isOpen_Iio)]
  exact h1.inter h2

private lemma Ioo_subset_subdivOpenCell {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b)
    (i : Fin M) : Set.Ioo (s i.castSucc) (s i.succ) ⊆ subdivOpenCell s i :=
  fun _ hx ↦ ⟨Or.inr hx.1, Or.inr hx.2⟩

private def subdivPartCell {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b) (i : Fin M) :
    Set (Set.Icc a b) :=
  if i.1 = 0 then Set.Icc (s i.castSucc) (s i.succ) else Set.Ioc (s i.castSucc) (s i.succ)

private lemma ordConnected_subdivPartCell {a b : ℝ} {M : ℕ} (s : Fin (M + 1) → Set.Icc a b)
    (i : Fin M) : (subdivPartCell s i).OrdConnected := by
  dsimp only [subdivPartCell]
  split_ifs <;> [exact Set.ordConnected_Icc; exact Set.ordConnected_Ioc]

private lemma pairwiseDisjoint_subdivPartCell {a b : ℝ} {M : ℕ} {s : Fin (M + 1) → Set.Icc a b}
    (hs : Monotone s) : (Set.univ : Set (Fin M)).PairwiseDisjoint (subdivPartCell s) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hj0 : j.1 ≠ 0 := by have := Fin.lt_def.mp hlt; omega
    have his : i.succ ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hlt)
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hx_le : x ≤ s i.succ := by
      dsimp only [subdivPartCell] at hxi
      split_ifs at hxi
      · exact (Set.mem_Icc.mp hxi).2
      · exact (Set.mem_Ioc.mp hxi).2
    have hxj_lt : s j.castSucc < x := by
      simp only [subdivPartCell, hj0, ↓reduceIte] at hxj
      exact (Set.mem_Ioc.mp hxj).1
    exact (hx_le.trans (hs his)).not_gt hxj_lt
  · have hi0 : i.1 ≠ 0 := by have := Fin.lt_def.mp hgt; omega
    have hjs : j.succ ≤ i.castSucc := Fin.le_iff_val_le_val.mpr (Fin.lt_def.mp hgt)
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    have hxi_lt : s i.castSucc < x := by
      simp only [subdivPartCell, hi0, ↓reduceIte] at hxi
      exact (Set.mem_Ioc.mp hxi).1
    have hxj_le : x ≤ s j.succ := by
      dsimp only [subdivPartCell] at hxj
      split_ifs at hxj
      · exact (Set.mem_Icc.mp hxj).2
      · exact (Set.mem_Ioc.mp hxj).2
    exact (hxj_le.trans (hs hjs)).not_gt hxi_lt

private lemma inj_subdivPartCell {a b : ℝ} {M : ℕ} {s : Fin (M + 1) → Set.Icc a b}
    (hs : StrictMono s) : Function.Injective (subdivPartCell s) := by
  intro i j hij
  by_contra hne
  have hdisj := pairwiseDisjoint_subdivPartCell hs.monotone (Set.mem_univ i) (Set.mem_univ j) hne
  have hm : midIcc (s i.castSucc) (s i.succ) ∈ subdivPartCell s i := by
    have hlt : s i.castSucc < s i.succ := hs (Fin.lt_def.mpr (Nat.lt_succ_self i.1))
    dsimp only [subdivPartCell]
    split_ifs <;> exact ⟨by first | exact (lt_midIcc hlt).le | exact lt_midIcc hlt,
      (midIcc_lt hlt).le⟩
  exact Set.disjoint_left.mp hdisj hm (hij ▸ hm)

private lemma iUnion_subdivPartCell_eq_univ {a b : ℝ} {hab : a < b} {M : ℕ} (hM : 1 ≤ M)
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) :
    (⋃ i : Fin M, subdivPartCell s i) = Set.univ := by
  have heq : (⋃ i : Fin M, subdivPartCell s i) =
      insert (PcMap.leftEnd (hab := hab)) (⋃ i : Fin M, Set.Ioc (s i.castSucc) (s i.succ)) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [subdivPartCell] at hi
      split_ifs at hi with hi0
      · rcases eq_or_lt_of_le (Set.mem_Icc.mp hi).1 with rfl | hlt
        · exact Or.inl ((Fin.ext hi0 : i.castSucc = 0) ▸ hs.isIntervalSubdivision.apply_zero)
        · exact Or.inr ⟨i, hlt, (Set.mem_Icc.mp hi).2⟩
      · exact Or.inr ⟨i, hi⟩
    · rintro (rfl | ⟨i, hi⟩)
      · refine ⟨⟨0, hM⟩, ?_⟩
        simp only [subdivPartCell, ↓reduceIte, Set.mem_Icc]
        exact ⟨hs.isIntervalSubdivision.apply_zero.le,
          hs.isIntervalSubdivision.apply_zero ▸ (hs.apply_castSucc_lt_succ ⟨0, hM⟩).le⟩
      · refine ⟨i, ?_⟩
        dsimp only [subdivPartCell]
        split_ifs
        · exact ⟨hi.1.le, hi.2⟩
        · exact hi
  rw [heq, hs.isIntervalSubdivision.insert_iUnion_Ioc_castSucc_succ]
  ext x
  exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ⟨PcMap.leftEnd_le x, PcMap.le_rightEnd x⟩⟩

private lemma interior_subdivPartCell_eq {a b : ℝ} {hab : a < b} {M : ℕ}
    {s : Fin (M + 1) → Set.Icc a b} (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab))) (i : Fin M) :
    interior (subdivPartCell s i) = subdivOpenCell s i := by
  have hsub : subdivOpenCell s i ⊆ subdivPartCell s i := fun x hx ↦ by
    dsimp only [subdivPartCell]
    split_ifs with hi0
    · refine ⟨hx.1.elim (fun _ ↦ (Fin.ext hi0 : i.castSucc = 0) ▸
          hs.isIntervalSubdivision.apply_zero ▸ PcMap.leftEnd_le x) le_of_lt, ?_⟩
      exact hx.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
        hs.isIntervalSubdivision.apply_last ▸ PcMap.le_rightEnd x) le_of_lt
    · exact ⟨hx.1.resolve_left hi0, hx.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
        hs.isIntervalSubdivision.apply_last ▸ PcMap.le_rightEnd x) le_of_lt⟩
  refine le_antisymm ?_ (interior_maximal hsub (isOpen_subdivOpenCell s i))
  intro x hx
  have hxp := interior_subset hx
  refine ⟨?_, ?_⟩
  · by_cases hi0 : i.1 = 0
    · exact Or.inl hi0
    · simp only [subdivPartCell, hi0, ↓reduceIte] at hxp
      exact Or.inr (Set.mem_Ioc.mp hxp).1
  · by_cases hiM : i.1 + 1 = M
    · exact Or.inl hiM
    · right
      have hle : x ≤ s i.succ := by
        dsimp only [subdivPartCell] at hxp
        split_ifs at hxp
        · exact (Set.mem_Icc.mp hxp).2
        · exact (Set.mem_Ioc.mp hxp).2
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hlt_top : s i.succ < PcMap.rightEnd (hab := hab) :=
        hs.isIntervalSubdivision.apply_last ▸
          hs.strictMono (Fin.lt_def.mpr (by dsimp; omega))
      rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
      have hx_lt_b : (x : ℝ) < b := by
        have h1 : ((s i.succ : Set.Icc a b) : ℝ) < b := by
          simpa only [PcMap.coe_rightEnd] using Subtype.coe_lt_coe.mpr hlt_top
        exact heq.symm ▸ h1
      let y : Set.Icc a b := ⟨min b ((x : ℝ) + ε / 2),
        ⟨le_min hab.le (by linarith [x.2.1]), min_le_left _ _⟩⟩
      have hxy : x < y := Subtype.coe_lt_coe.mp (lt_min hx_lt_b (by linarith))
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hy1 : (x : ℝ) < y := hxy
        have hy2 : (y : ℝ) ≤ (x : ℝ) + ε / 2 := min_le_right _ _
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hyp := interior_subset (hball hy_ball)
      have hy_le : y ≤ s i.succ := by
        dsimp only [subdivPartCell] at hyp
        split_ifs at hyp
        · exact (Set.mem_Icc.mp hyp).2
        · exact (Set.mem_Ioc.mp hyp).2
      exact (heq ▸ hxy).not_ge hy_le

private lemma exists_tendsto_nhdsLT_mono_or_anti {a b : ℝ} {F : Set.Icc a b → Set.Icc a b}
    {u y : Set.Icc a b} (huy : u < y)
    (hmono : MonotoneOn F (Set.Ioo u y) ∨ AntitoneOn F (Set.Ioo u y)) :
    ∃ L : Set.Icc a b, Tendsto F (𝓝[<] y) (𝓝 L) := by
  let S : Set ℝ := (fun z ↦ (F z : ℝ)) '' Set.Ioo u y
  let mid := midIcc u y
  have hmid : mid ∈ Set.Ioo u y := ⟨lt_midIcc huy, midIcc_lt huy⟩
  have hSne : S.Nonempty := ⟨(F mid : ℝ), mid, hmid, rfl⟩
  have hSbelow : BddBelow S := ⟨a, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1⟩
  have hSabove : BddAbove S := ⟨b, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.2⟩
  rcases hmono with hm | ha
  · let ℓ : ℝ := sSup S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_trans (F mid).2.1 (le_csSup hSabove ⟨mid, hmid, rfl⟩),
        csSup_le hSne (by rintro _ ⟨z, _, rfl⟩; exact (F z).2.2)⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1gt⟩ := (lt_csSup_iff hSabove hSne).mp (by linarith : ℓ - ε < ℓ)
    have ho : IsOpen (Set.Ioi z₁) := isOpen_lt continuous_const continuous_id
    have hmem : (Set.Ioo z₁ y : Set (Set.Icc a b)) ∈ 𝓝[<] y := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem (nhdsWithin_le_nhds (ho.mem_nhds hz₁.2)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo u y := ⟨hz₁.1.trans hz.1, hz.2⟩
    have hle1 : (F z₁ : ℝ) ≤ (F z : ℝ) := Subtype.coe_le_coe.mpr (hm hz₁ hz_mem hz.1.le)
    have hle2 : (F z : ℝ) ≤ ℓ := le_csSup hSabove ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · let ℓ : ℝ := sInf S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_csInf hSne (by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1),
        (csInf_le hSbelow ⟨mid, hmid, rfl⟩).trans (F mid).2.2⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1lt⟩ := (csInf_lt_iff hSbelow hSne).mp (by linarith : ℓ < ℓ + ε)
    have ho : IsOpen (Set.Ioi z₁) := isOpen_lt continuous_const continuous_id
    have hmem : (Set.Ioo z₁ y : Set (Set.Icc a b)) ∈ 𝓝[<] y := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem (nhdsWithin_le_nhds (ho.mem_nhds hz₁.2)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo u y := ⟨hz₁.1.trans hz.1, hz.2⟩
    have hle1 : (F z : ℝ) ≤ (F z₁ : ℝ) := Subtype.coe_le_coe.mpr (ha hz₁ hz_mem hz.1.le)
    have hle2 : ℓ ≤ (F z : ℝ) := csInf_le hSbelow ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma exists_tendsto_nhdsGT_mono_or_anti {a b : ℝ} {F : Set.Icc a b → Set.Icc a b}
    {y v : Set.Icc a b} (hyv : y < v)
    (hmono : MonotoneOn F (Set.Ioo y v) ∨ AntitoneOn F (Set.Ioo y v)) :
    ∃ L : Set.Icc a b, Tendsto F (𝓝[>] y) (𝓝 L) := by
  let S : Set ℝ := (fun z ↦ (F z : ℝ)) '' Set.Ioo y v
  let mid := midIcc y v
  have hmid : mid ∈ Set.Ioo y v := ⟨lt_midIcc hyv, midIcc_lt hyv⟩
  have hSne : S.Nonempty := ⟨(F mid : ℝ), mid, hmid, rfl⟩
  have hSbelow : BddBelow S := ⟨a, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1⟩
  have hSabove : BddAbove S := ⟨b, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.2⟩
  rcases hmono with hm | ha
  · let ℓ : ℝ := sInf S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_csInf hSne (by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1),
        (csInf_le hSbelow ⟨mid, hmid, rfl⟩).trans (F mid).2.2⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1lt⟩ := (csInf_lt_iff hSbelow hSne).mp (by linarith : ℓ < ℓ + ε)
    have ho : IsOpen (Set.Iio z₁) := isOpen_lt continuous_id continuous_const
    have hmem : (Set.Ioo y z₁ : Set (Set.Icc a b)) ∈ 𝓝[>] y := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ho.mem_nhds hz₁.1))
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo y v := ⟨hz.1, hz.2.trans hz₁.2⟩
    have hle1 : (F z : ℝ) ≤ (F z₁ : ℝ) := Subtype.coe_le_coe.mpr (hm hz_mem hz₁ hz.2.le)
    have hle2 : ℓ ≤ (F z : ℝ) := csInf_le hSbelow ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · let ℓ : ℝ := sSup S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_trans (F mid).2.1 (le_csSup hSabove ⟨mid, hmid, rfl⟩),
        csSup_le hSne (by rintro _ ⟨z, _, rfl⟩; exact (F z).2.2)⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1gt⟩ := (lt_csSup_iff hSabove hSne).mp (by linarith : ℓ - ε < ℓ)
    have ho : IsOpen (Set.Iio z₁) := isOpen_lt continuous_id continuous_const
    have hmem : (Set.Ioo y z₁ : Set (Set.Icc a b)) ∈ 𝓝[>] y := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ho.mem_nhds hz₁.1))
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo y v := ⟨hz.1, hz.2.trans hz₁.2⟩
    have hle1 : (F z₁ : ℝ) ≤ (F z : ℝ) := Subtype.coe_le_coe.mpr (ha hz_mem hz₁ hz.2.le)
    have hle2 : (F z : ℝ) ≤ ℓ := le_csSup hSabove ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma nhdsWithin_ne_leftEnd {a b : ℝ} {hab : a < b} :
    𝓝[≠] (PcMap.leftEnd (hab := hab)) = 𝓝[>] (PcMap.leftEnd (hab := hab)) := by
  have heq : ({PcMap.leftEnd (hab := hab)}ᶜ : Set (Set.Icc a b)) =
      Set.Ioi (PcMap.leftEnd (hab := hab)) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ lt_of_le_of_ne (PcMap.leftEnd_le x) (Ne.symm h), ne_of_gt⟩
  rw [nhdsWithin, heq]
  rfl

private lemma nhdsWithin_ne_rightEnd {a b : ℝ} {hab : a < b} :
    𝓝[≠] (PcMap.rightEnd (hab := hab)) = 𝓝[<] (PcMap.rightEnd (hab := hab)) := by
  have heq : ({PcMap.rightEnd (hab := hab)}ᶜ : Set (Set.Icc a b)) =
      Set.Iio (PcMap.rightEnd (hab := hab)) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Iio]
    exact ⟨fun h ↦ lt_of_le_of_ne (PcMap.le_rightEnd x) h, ne_of_lt⟩
  rw [nhdsWithin, heq]
  rfl

private lemma exists_disjoint_Ioo_left {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.Finite) {a₀ y : α} (hay : a₀ < y) :
    ∃ u : α, u < y ∧ Disjoint S (Set.Ioo u y) := by
  classical
  let B : Finset α := hS.toFinset.filter (fun z ↦ z < y)
  by_cases hB : B.Nonempty
  · refine ⟨B.max' hB, (Finset.mem_filter.mp (B.max'_mem hB)).2, Set.disjoint_left.mpr ?_⟩
    intro z hzS ⟨huz, hzy⟩
    have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hzy⟩
    exact absurd (B.le_max' z hzB) huz.not_ge
  · refine ⟨a₀, hay, Set.disjoint_left.mpr fun z hzS ⟨_, hzy⟩ ↦ ?_⟩
    exact hB ⟨z, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hzy⟩⟩

private lemma exists_disjoint_Ioo_right {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.Finite) {y b₀ : α} (hyb : y < b₀) :
    ∃ v : α, y < v ∧ Disjoint S (Set.Ioo y v) := by
  classical
  let B : Finset α := hS.toFinset.filter (fun z ↦ y < z)
  by_cases hB : B.Nonempty
  · refine ⟨B.min' hB, (Finset.mem_filter.mp (B.min'_mem hB)).2, Set.disjoint_left.mpr ?_⟩
    intro z hzS ⟨hyz, hzv⟩
    have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hyz⟩
    exact absurd (B.min'_le z hzB) hzv.not_ge
  · refine ⟨b₀, hyb, Set.disjoint_left.mpr fun z hzS ⟨hyz, _⟩ ↦ ?_⟩
    exact hB ⟨z, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hyz⟩⟩

private lemma isMonoContExtOn_subdivOpenCell_of_Ioo {a b : ℝ} {hab : a < b}
    {g : Set.Icc a b → Set.Icc a b} {M : ℕ} {s : Fin (M + 1) → Set.Icc a b}
    (hs : Order.IsStrictIntervalSubdivision s
      (PcMap.leftEnd (hab := hab)) (PcMap.rightEnd (hab := hab)))
    (hcont_ae : ∃ D : Set (Set.Icc a b), D.Finite ∧ ∀ t ∉ D, ContinuousAt g t)
    (i : Fin M) (hg : IsMonoContExtOn g (Set.Ioo (s i.castSucc) (s i.succ))) :
    IsMonoContExtOn g (subdivOpenCell s i) := by
  classical
  have huv := hs.apply_castSucc_lt_succ i
  rcases hcont_ae with ⟨D, hDfin, hDcont⟩
  rcases hg with ⟨F₀, hF₀cont, hF₀mono, hF₀lim⟩
  obtain ⟨Lbot, hLbot⟩ := exists_tendsto_nhdsGT_mono_or_anti huv hF₀mono
  obtain ⟨Ltop, hLtop⟩ := exists_tendsto_nhdsLT_mono_or_anti huv hF₀mono
  let F : Set.Icc a b → Set.Icc a b := fun x ↦
    if x = PcMap.leftEnd (hab := hab) then Lbot
    else if x = PcMap.rightEnd (hab := hab) then Ltop
    else F₀ x
  have hFeq : ∀ x ∈ Set.Ioo (s i.castSucc) (s i.succ), F x = F₀ x := fun x hx ↦ by
    have hx1 : x ≠ PcMap.leftEnd (hab := hab) :=
      ((PcMap.leftEnd_le (s i.castSucc)).trans_lt hx.1).ne'
    have hx2 : x ≠ PcMap.rightEnd (hab := hab) :=
      (hx.2.trans_le (PcMap.le_rightEnd (s i.succ))).ne
    simp only [F, hx1, hx2, ↓reduceIte]
  have hg_eq_F0 : ∀ t ∈ Set.Ioo (s i.castSucc) (s i.succ), t ∉ D → g t = F₀ t := by
    intro t ht htD
    have hle : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t fun _ h ↦ ne_of_gt h
    have := (nhdsGT_neBot_of_lt ht.2).mono hle
    exact tendsto_nhds_unique (hDcont t htD).continuousWithinAt (hF₀lim t ht)
  have hmem_gt_Ioo : Set.Ioo (s i.castSucc) (s i.succ) ∈ 𝓝[>] (s i.castSucc) := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds huv))
  have hmem_lt_Ioo : Set.Ioo (s i.castSucc) (s i.succ) ∈ 𝓝[<] (s i.succ) := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds huv)) self_mem_nhdsWithin
  have hF_nhdsGT : Tendsto F (𝓝[>] (s i.castSucc)) (𝓝 Lbot) :=
    hLbot.congr' (Filter.eventually_of_mem hmem_gt_Ioo fun x hx ↦ (hFeq x hx).symm)
  have hF_nhdsLT : Tendsto F (𝓝[<] (s i.succ)) (𝓝 Ltop) :=
    hLtop.congr' (Filter.eventually_of_mem hmem_lt_Ioo fun x hx ↦ (hFeq x hx).symm)
  have hcont_cell : ContinuousOn F (subdivOpenCell s i) := fun x hx ↦ by
    rcases eq_or_lt_of_le (PcMap.leftEnd_le (hab := hab) x) with hax | hax
    · have hi0 : i.1 = 0 := by
        by_contra h0
        exact hax.not_lt
          ((PcMap.leftEnd_le (hab := hab) (s i.castSucc)).trans_lt (hx.1.resolve_left h0))
      have hs0 : s i.castSucc = PcMap.leftEnd (hab := hab) :=
        (Fin.ext hi0 : i.castSucc = 0) ▸ hs.isIntervalSubdivision.apply_zero
      rw [← hax]
      have hFl : F (PcMap.leftEnd (hab := hab)) = Lbot := by simp [F]
      have hF_ge : Tendsto F (𝓝[≥] (PcMap.leftEnd (hab := hab))) (𝓝 Lbot) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hgt := (Metric.tendsto_nhdsWithin_nhds.mp (hs0 ▸ hF_nhdsGT)) ε hε
        rcases hgt with ⟨δ, hδ, hdist⟩
        refine ⟨δ, hδ, fun {t} hle hdt ↦ ?_⟩
        rcases eq_or_lt_of_le hle with hteq | hlt
        · rw [← Subtype.ext hteq]; simpa [hFl] using hε
        · exact hdist hlt hdt
      have hsub : subdivOpenCell s i ⊆ Set.Ici (PcMap.leftEnd (hab := hab)) :=
        fun z _ ↦ PcMap.leftEnd_le z
      exact (hFl ▸ hF_ge).mono_left (nhdsWithin_mono _ hsub)
    · rcases eq_or_lt_of_le (PcMap.le_rightEnd (hab := hab) x) with hxb | hxb
      · have hiM : i.1 + 1 = M := by
          by_contra hM
          exact hxb.not_lt
            ((hx.2.resolve_left hM).trans_le (PcMap.le_rightEnd (hab := hab) (s i.succ)))
        have hsM : s i.succ = PcMap.rightEnd (hab := hab) :=
          (Fin.ext hiM : i.succ = Fin.last M) ▸ hs.isIntervalSubdivision.apply_last
        rw [hxb]
        have hFr : F (PcMap.rightEnd (hab := hab)) = Ltop := by
          simp [F, (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne']
        have hF_le : Tendsto F (𝓝[≤] (PcMap.rightEnd (hab := hab))) (𝓝 Ltop) := by
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          have hlt := (Metric.tendsto_nhdsWithin_nhds.mp (hsM ▸ hF_nhdsLT)) ε hε
          rcases hlt with ⟨δ, hδ, hdist⟩
          refine ⟨δ, hδ, fun {t} hle hdt ↦ ?_⟩
          rcases eq_or_lt_of_le hle with hteq | hlt_r
          · rw [Subtype.ext hteq]; simpa [hFr] using hε
          · exact hdist hlt_r hdt
        have hsub : subdivOpenCell s i ⊆ Set.Iic (PcMap.rightEnd (hab := hab)) :=
          fun z _ ↦ PcMap.le_rightEnd z
        exact (hFr ▸ hF_le).mono_left (nhdsWithin_mono _ hsub)
      · have hxIoo : x ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
          ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
            hs.isIntervalSubdivision.apply_zero.symm ▸ hax) id,
           hx.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
            hs.isIntervalSubdivision.apply_last.symm ▸ hxb) id⟩
        have hcat := ((hF₀cont x hxIoo).continuousAt (isOpen_Ioo.mem_nhds hxIoo)).congr
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hxIoo) fun z hz ↦ (hFeq z hz).symm)
        exact hcat.continuousWithinAt
  have hmono_cell : MonotoneOn F (subdivOpenCell s i) ∨ AntitoneOn F (subdivOpenCell s i) := by
    have hbot_le : ∀ z ∈ Set.Ioo (s i.castSucc) (s i.succ),
        MonotoneOn F₀ (Set.Ioo (s i.castSucc) (s i.succ)) → Lbot ≤ F₀ z := fun z hz hm ↦ by
      have := nhdsGT_neBot_of_lt (hz.1)
      refine Subtype.coe_le_coe.mp (le_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp
        hLbot) ?_)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hz.1), self_mem_nhdsWithin] with
        w hw1 hw2
      exact Subtype.coe_le_coe.mpr (hm ⟨hw2, hw1.trans hz.2⟩ hz hw1.le)
    have htop_ge : ∀ z ∈ Set.Ioo (s i.castSucc) (s i.succ),
        MonotoneOn F₀ (Set.Ioo (s i.castSucc) (s i.succ)) → F₀ z ≤ Ltop := fun z hz hm ↦ by
      have := nhdsLT_neBot_of_lt (hz.2)
      refine Subtype.coe_le_coe.mp (ge_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp
        hLtop) ?_)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hz.2), self_mem_nhdsWithin] with
        w hw1 hw2
      exact Subtype.coe_le_coe.mpr (hm hz ⟨hz.1.trans hw1, hw2⟩ hw1.le)
    have hbot_ge : ∀ z ∈ Set.Ioo (s i.castSucc) (s i.succ),
        AntitoneOn F₀ (Set.Ioo (s i.castSucc) (s i.succ)) → F₀ z ≤ Lbot := fun z hz ha ↦ by
      have := nhdsGT_neBot_of_lt (hz.1)
      refine Subtype.coe_le_coe.mp (ge_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp
        hLbot) ?_)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hz.1), self_mem_nhdsWithin] with
        w hw1 hw2
      exact Subtype.coe_le_coe.mpr (ha ⟨hw2, hw1.trans hz.2⟩ hz hw1.le)
    have htop_le : ∀ z ∈ Set.Ioo (s i.castSucc) (s i.succ),
        AntitoneOn F₀ (Set.Ioo (s i.castSucc) (s i.succ)) → Ltop ≤ F₀ z := fun z hz ha ↦ by
      have := nhdsLT_neBot_of_lt (hz.2)
      refine Subtype.coe_le_coe.mp (le_of_tendsto (continuous_subtype_val.continuousAt.tendsto.comp
        hLtop) ?_)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hz.2), self_mem_nhdsWithin] with
        w hw1 hw2
      exact Subtype.coe_le_coe.mpr (ha hz ⟨hz.1.trans hw1, hw2⟩ hw1.le)
    rcases hF₀mono with hm | ha
    · refine Or.inl fun x hx y hy hxy ↦ ?_
      rcases eq_or_lt_of_le hxy with rfl | hxy
      · exact le_rfl
      · rcases eq_or_lt_of_le (PcMap.leftEnd_le (hab := hab) x) with hax | hax
        · have hFx : F x = Lbot := by rw [← hax]; simp [F]
          rcases eq_or_lt_of_le (PcMap.le_rightEnd (hab := hab) y) with hyb | hyb
          · have hFy : F y = Ltop := by
              rw [hyb]; simp [F, (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne']
            let m := midIcc (s i.castSucc) (s i.succ)
            have hm_mem : m ∈ Set.Ioo (s i.castSucc) (s i.succ) := ⟨lt_midIcc huv, midIcc_lt huv⟩
            exact hFx ▸ hFy ▸ (hbot_le m hm_mem hm).trans (htop_ge m hm_mem hm)
          · have hyIoo : y ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
              ⟨hy.1.elim (fun h0 ↦ by
                  rw [(Fin.ext h0 : i.castSucc = 0), hs.isIntervalSubdivision.apply_zero, hax]
                  exact hxy) id,
               hy.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
                hs.isIntervalSubdivision.apply_last.symm ▸ hyb) id⟩
            rw [hFx, hFeq y hyIoo]
            exact hbot_le y hyIoo hm
        · have hxIoo : x ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
            ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
              hs.isIntervalSubdivision.apply_zero.symm ▸ hax) id,
             hxy.trans_le (hy.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
              hs.isIntervalSubdivision.apply_last.symm ▸ PcMap.le_rightEnd (hab := hab) y)
              le_of_lt)⟩
          rcases eq_or_lt_of_le (PcMap.le_rightEnd (hab := hab) y) with hyb | hyb
          · have hFy : F y = Ltop := by
              rw [hyb]; simp [F, (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne']
            rw [hFeq x hxIoo, hFy]
            exact htop_ge x hxIoo hm
          · have hyIoo : y ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
              ⟨hxIoo.1.trans hxy,
               hy.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
                hs.isIntervalSubdivision.apply_last.symm ▸ hyb) id⟩
            rw [hFeq x hxIoo, hFeq y hyIoo]
            exact hm hxIoo hyIoo hxy.le
    · refine Or.inr fun x hx y hy hxy ↦ ?_
      rcases eq_or_lt_of_le hxy with rfl | hxy
      · exact le_rfl
      · rcases eq_or_lt_of_le (PcMap.leftEnd_le (hab := hab) x) with hax | hax
        · have hFx : F x = Lbot := by rw [← hax]; simp [F]
          rcases eq_or_lt_of_le (PcMap.le_rightEnd (hab := hab) y) with hyb | hyb
          · have hFy : F y = Ltop := by
              rw [hyb]; simp [F, (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne']
            let m := midIcc (s i.castSucc) (s i.succ)
            have hm_mem : m ∈ Set.Ioo (s i.castSucc) (s i.succ) := ⟨lt_midIcc huv, midIcc_lt huv⟩
            exact hFx ▸ hFy ▸ (htop_le m hm_mem ha).trans (hbot_ge m hm_mem ha)
          · have hyIoo : y ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
              ⟨hy.1.elim (fun h0 ↦ by
                  rw [(Fin.ext h0 : i.castSucc = 0), hs.isIntervalSubdivision.apply_zero, hax]
                  exact hxy) id,
               hy.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
                hs.isIntervalSubdivision.apply_last.symm ▸ hyb) id⟩
            rw [hFx, hFeq y hyIoo]
            exact hbot_ge y hyIoo ha
        · have hxIoo : x ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
            ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
              hs.isIntervalSubdivision.apply_zero.symm ▸ hax) id,
             hxy.trans_le (hy.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
              hs.isIntervalSubdivision.apply_last.symm ▸ PcMap.le_rightEnd (hab := hab) y)
              le_of_lt)⟩
          rcases eq_or_lt_of_le (PcMap.le_rightEnd (hab := hab) y) with hyb | hyb
          · have hFy : F y = Ltop := by
              rw [hyb]; simp [F, (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne']
            rw [hFeq x hxIoo, hFy]
            exact htop_le x hxIoo ha
          · have hyIoo : y ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
              ⟨hxIoo.1.trans hxy,
               hy.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
                hs.isIntervalSubdivision.apply_last.symm ▸ hyb) id⟩
            rw [hFeq x hxIoo, hFeq y hyIoo]
            exact ha hxIoo hyIoo hxy.le
  refine ⟨F, hcont_cell, hmono_cell, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (PcMap.leftEnd_le (hab := hab) x) with hax | hax
  · have hi0 : i.1 = 0 := by
      by_contra h0
      exact hax.not_lt
        ((PcMap.leftEnd_le (hab := hab) (s i.castSucc)).trans_lt (hx.1.resolve_left h0))
    have hs0 : s i.castSucc = PcMap.leftEnd (hab := hab) :=
      (Fin.ext hi0 : i.castSucc = 0) ▸ hs.isIntervalSubdivision.apply_zero
    rw [← hax, nhdsWithin_ne_leftEnd]
    have hFx : F (PcMap.leftEnd (hab := hab)) = Lbot := by simp [F]
    rw [hFx, ← hs0]
    obtain ⟨v, hsv, hdisjD⟩ := exists_disjoint_Ioo_right hDfin huv
    let w := min v (s i.succ)
    have hsw : s i.castSucc < w := lt_min hsv huv
    have hmem_w : Set.Ioo (s i.castSucc) w ∈ 𝓝[>] (s i.castSucc) := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hsw))
    refine hLbot.congr' (Filter.eventually_of_mem hmem_w fun t ht ↦ ?_)
    have htIoo : t ∈ Set.Ioo (s i.castSucc) (s i.succ) := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
    have htD : t ∉ D := Set.disjoint_right.mp hdisjD ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    exact (hg_eq_F0 t htIoo htD).symm
  · rcases eq_or_lt_of_le (PcMap.le_rightEnd (hab := hab) x) with hxb | hxb
    · have hiM : i.1 + 1 = M := by
        by_contra hM
        exact hxb.not_lt
          ((hx.2.resolve_left hM).trans_le (PcMap.le_rightEnd (hab := hab) (s i.succ)))
      have hsM : s i.succ = PcMap.rightEnd (hab := hab) :=
        (Fin.ext hiM : i.succ = Fin.last M) ▸ hs.isIntervalSubdivision.apply_last
      rw [hxb, nhdsWithin_ne_rightEnd]
      have hFx : F (PcMap.rightEnd (hab := hab)) = Ltop := by
        simp [F, (PcMap.leftEnd_lt_rightEnd (hab := hab)).ne']
      rw [hFx, ← hsM]
      obtain ⟨u, hus, hdisjD⟩ := exists_disjoint_Ioo_left hDfin huv
      let w := max u (s i.castSucc)
      have hws : w < s i.succ := max_lt hus huv
      have hmem_w : Set.Ioo w (s i.succ) ∈ 𝓝[<] (s i.succ) := by
        rw [← Set.Ioi_inter_Iio]
        exact Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hws)) self_mem_nhdsWithin
      refine hLtop.congr' (Filter.eventually_of_mem hmem_w fun t ht ↦ ?_)
      have htIoo : t ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
        ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
      have htD : t ∉ D := Set.disjoint_right.mp hdisjD ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
      exact (hg_eq_F0 t htIoo htD).symm
    · have hxIoo : x ∈ Set.Ioo (s i.castSucc) (s i.succ) :=
        ⟨hx.1.elim (fun h0 ↦ (Fin.ext h0 : i.castSucc = 0) ▸
          hs.isIntervalSubdivision.apply_zero.symm ▸ hax) id,
         hx.2.elim (fun hM ↦ (Fin.ext hM : i.succ = Fin.last M) ▸
          hs.isIntervalSubdivision.apply_last.symm ▸ hxb) id⟩
      rw [hFeq x hxIoo]
      exact hF₀lim x hxIoo

private lemma strictMonoOn_or_strictAntiOn_iterate_Ioo {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {n : ℕ} {u v : Set.Icc a b} (huv : u < v)
    (hdisj : Disjoint (f.critRefinement.iterBoundarySet n) (Set.Ioo u v)) :
    ContinuousOn (f^[n]) (Set.Ioo u v) ∧
      (StrictMonoOn (f^[n]) (Set.Ioo u v) ∨ StrictAntiOn (f^[n]) (Set.Ioo u v)) := by
  have hsub_bd : f.iterBoundarySet n ⊆ f.critRefinement.iterBoundarySet n := by
    intro x hx
    rcases f.mem_iterBoundarySet_iff.mp hx with ⟨j, hj, hbd⟩
    refine f.critRefinement.mem_iterBoundarySet_iff.mpr ⟨j, hj, ?_⟩
    rw [funext f.critRefinement_apply, f.boundarySet_critRefinement]
    exact Or.inl hbd
  have hdisj_f : Disjoint (Set.Ioo u v) (f.iterBoundarySet n) :=
    (hdisj.mono_left hsub_bd).symm
  have hcont := f.continuousOn_iterate_of_disjoint_iterBoundarySet hdisj_f
  have hnocrit : ∀ x ∈ Set.Ioo u v, ¬ IsCriticalPoint (f^[n]) (Set.Ioo u v) x := fun x hx hc ↦
    Set.disjoint_left.mp hdisj
      (f.critSet_iterate_subset (Set.subset_compl_iff_disjoint_right.mpr hdisj_f) hc) hx
  exact ⟨hcont, strictMonoOn_or_strictAntiOn_Ioo_of_no_crit huv Subset.rfl hcont hnocrit⟩

/-- Any strict interval subdivision of `[a, b]` whose open cells satisfy `IsMonoContExtOn g`
(with `g` continuous outside a finite set) yields a partition in `monotonePartitions g` of
cardinality `M`. -/
theorem isMonotonePartition_subdiv_of_Ioo {a b : ℝ} {hab : a < b}
    (g : Set.Icc a b → Set.Icc a b)
    (hcont_ae : ∃ D : Set (Set.Icc a b), D.Finite ∧ ∀ t ∉ D, ContinuousAt g t)
    {M : ℕ} (hM : 1 ≤ M) {s : Fin (M + 1) → Set.Icc a b}
    (hs : Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
      (PcMap.rightEnd (hab := hab)))
    (hIoo : ∀ i : Fin M, IsMonoContExtOn g (Set.Ioo (s i.castSucc) (s i.succ))) :
    ∃ part ∈ monotonePartitions g, part.card = M := by
  classical
  let part : Finset (Set (Set.Icc a b)) := Finset.univ.image (subdivPartCell s)
  have hcard : part.card = M := by
    rw [Finset.card_image_of_injective _ (inj_subdivPartCell hs.strictMono), Finset.card_fin]
  have hpart : IsMonotonePartition g part := by
    rw [isMonotonePartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro P hP Q hQ hPQ
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hQ) with ⟨j, _, rfl⟩
      exact pairwiseDisjoint_subdivPartCell hs.strictMono.monotone (Set.mem_univ i)
        (Set.mem_univ j) (fun hij ↦ hPQ (hij ▸ rfl))
    · have hbi : (⋃ P ∈ part, P) = ⋃ i : Fin M, subdivPartCell s i := by
        ext x; simp [part]
      rw [hbi]
      exact iUnion_subdivPartCell_eq_univ hM hs
    · intro P hP
      rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
      refine ⟨ordConnected_subdivPartCell s i, ?_, ?_⟩
      · rw [interior_subdivPartCell_eq hs i]
        exact ⟨midIcc (s i.castSucc) (s i.succ), Ioo_subset_subdivOpenCell s i
          ⟨lt_midIcc (hs.apply_castSucc_lt_succ i), midIcc_lt (hs.apply_castSucc_lt_succ i)⟩⟩
      · rw [interior_subdivPartCell_eq hs i]
        exact isMonoContExtOn_subdivOpenCell_of_Ioo hs hcont_ae i (hIoo i)
  exact ⟨part, hpart, hcard⟩

/-- Any strict interval subdivision of `[a, b]` whose open cells avoid
`f.critRefinement.iterBoundarySet n` gives a monotonicity partition in `Φ(f^[n])` of size `M`. -/
theorem isMonotonePartition_subdiv_of_disjoint_iterBoundarySet {a b : ℝ} {hab : a < b}
    (f : PcMap hab) {n M : ℕ} (hM : 1 ≤ M) {s : Fin (M + 1) → Set.Icc a b}
    (hs : Order.IsStrictIntervalSubdivision s (PcMap.leftEnd (hab := hab))
      (PcMap.rightEnd (hab := hab)))
    (hdisj : ∀ i : Fin M, Disjoint (f.critRefinement.iterBoundarySet n)
      (Set.Ioo (s i.castSucc) (s i.succ))) :
    ∃ part ∈ monotonePartitions (f^[n]), part.card = M := by
  refine isMonotonePartition_subdiv_of_Ioo (f^[n])
    ⟨f.iterBoundarySet n, f.finite_iterBoundarySet n,
      fun _ ht ↦ f.continuousAt_iterate_of_notMem_iterBoundarySet ht⟩
    hM hs fun i ↦ ?_
  obtain ⟨hcont, hmono⟩ :=
    strictMonoOn_or_strictAntiOn_iterate_Ioo f (hs.apply_castSucc_lt_succ i) (hdisj i)
  exact ⟨f^[n], hcont, hmono.elim (fun h ↦ Or.inl h.monotoneOn) (fun h ↦ Or.inr h.antitoneOn),
    fun x hx ↦ (hcont.continuousAt (isOpen_Ioo.mem_nhds hx)).continuousWithinAt⟩

/-- Every iterate `f^[n]` of a `PcMap` admits a finite monotonicity partition (`\eqref{Emily}`,
`main.tex:181-183`). -/
theorem monotonePartitions_iterate_nonempty {a b : ℝ} {hab : a < b} (f : PcMap hab) (n : ℕ) :
    (monotonePartitions (f^[n])).Nonempty := by
  obtain ⟨M, s, hM, hs, _, hdisj, _, _⟩ :=
    f.critRefinement.exists_strictIntervalSubdivision_iterBoundarySet n
  obtain ⟨part, hpart, _⟩ := isMonotonePartition_subdiv_of_disjoint_iterBoundarySet f hM hs hdisj
  exact ⟨part, hpart⟩

/-- Every iterate `f^[n]` satisfies `1 ≤ monotonePieceCount hab (f^[n])` (`c_n ≥ 1`,
`main.tex:179`). -/
theorem one_le_monotonePieceCount_iterate {a b : ℝ} {hab : a < b} (f : PcMap hab) (n : ℕ) :
    1 ≤ monotonePieceCount hab (f^[n]) :=
  (exists_isMonotonePartition_card_eq hab (monotonePartitions_iterate_nonempty f n)).1

/-- At `n = 0`, `monotonePieceCount hab (f^[0]) = 1`. -/
theorem monotonePieceCount_iterate_zero {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    monotonePieceCount hab (f^[0]) = 1 := by
  refine le_antisymm ?_ (one_le_monotonePieceCount_iterate f 0)
  have hpart : IsMonotonePartition (f^[0]) ({Set.univ} : Finset (Set (Set.Icc a b))) := by
    rw [isMonotonePartition_iff]
    refine ⟨by simp, by simp, fun P hP ↦ ?_⟩
    rcases Finset.mem_singleton.mp hP with rfl
    refine ⟨Set.ordConnected_univ, ⟨PcMap.leftEnd (hab := hab), by simp⟩, _root_.id,
      continuousOn_id, Or.inl (fun _ _ _ _ h ↦ h), fun x _ ↦ ?_⟩
    exact continuousAt_id.continuousWithinAt
  exact (monotonePieceCount_le_of_isMonotonePartition hpart).trans_eq (Finset.card_singleton _)

end SubdivisionPartitions

end Papers.arxiv_2404_10867
