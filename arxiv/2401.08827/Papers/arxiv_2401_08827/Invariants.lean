module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Cyclotomic.Eisenstein.Realizability
public import Papers.arxiv_2401_08827.Parallelogram

/-!
# ELEP Predicates, Planar Congruence, and Diagonal/Height/Altitude Invariants

This module defines Eisenstein lattice equable parallelograms (`IsELEP`), $\sqrt{3}$-scaled
integer side-length pairs (`HasSideLengths`), dihedral relabelling (`IsDihedralRelabel`), planar
Euclidean congruence (`IsCongruent`), and the diagonal, side-height, and diagonal-altitude
invariants (`shortDiagLength`, `longDiagLength`, `sideHeight`, `diagAltitude`, `shortHeight`,
`longHeight`, `shortAltitude`, `longAltitude`) for Christian Aebi and Grant Cairns, *Equable
Parallelograms on the Eisenstein Lattice* (`arXiv:2401.08827v1`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **ELEPs and side lengths**: `IsELEP`, `isELEP_def`, `isELEP_iff`, `isELEP_rotate_iff`,
  `isELEP_reverse_iff`, `HasSideLengths`, `hasSideLengths_def`, `hasSideLengths_iff`,
  `HasSideLengths.symm`, `IsParallelogram.hasSideLengths_rotate_iff`,
  `IsParallelogram.hasSideLengths_reverse_iff`.
- **Dihedral relabelling and planar congruence**: `IsDihedralRelabel`, `isDihedralRelabel_def`,
  `equivalence_isDihedralRelabel`, `IsCongruent`, `isCongruent_def`, `equivalence_isCongruent`,
  `IsCongruent.isParallelogram_iff`, `IsCongruent.isEquable_iff`, `IsCongruent.edgeLength_pair_eq`,
  `IsCongruent.hasSideLengths_iff`.
- **Diagonals, heights, and altitudes**: `shortDiagLength`, `longDiagLength`, `sideHeight`,
  `diagAltitude`, `shortHeight`, `longHeight`, `shortAltitude`, `longAltitude`,
  `infDist_affineSpan_pair_eq_abs_areaForm_div`, `IsParallelogram.sideHeight_zero`,
  `IsParallelogram.sideHeight_one`, `IsParallelogram.diagAltitude_zero`,
  `IsParallelogram.diagAltitude_one`, and congruence invariance lemmas.

## Source correspondence

- `arXiv:2401.08827v1`:
  - Section 1 (Definition 1): `IsELEP`, `HasSideLengths`.
  - Section 6 (`\label{S:dah}`, Definition): `shortDiagLength`, `longDiagLength`, `sideHeight`,
    `diagAltitude`, `shortHeight`, `longHeight`, `shortAltitude`, `longAltitude`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib PaperLib.Polygon Polygon EuclideanGeometry MeasureTheory
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### ELEPs and Side-Length Pairs -/

section ELEPAndSideLengths

/-- An **Eisenstein lattice equable parallelogram** (**ELEP**) is an equable parallelogram in
`EuclideanSpace ℝ (Fin 2)` whose vertices lie on the Eisenstein lattice $\mathbb{Z}[\omega]$. -/
def IsELEP (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  IsParallelogram poly ∧ IsEisensteinLatticePolygon poly ∧ IsEquable poly

/-- Definitional unfolding of `IsELEP`. -/
theorem isELEP_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsELEP poly ↔ IsParallelogram poly ∧ IsEisensteinLatticePolygon poly ∧ IsEquable poly :=
  Iff.rfl

/-- Characterization of `IsELEP`. -/
@[simp, grind =]
theorem isELEP_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} :
    IsELEP poly ↔ IsParallelogram poly ∧ IsEisensteinLatticePolygon poly ∧ IsEquable poly :=
  Iff.rfl

/-- Cyclic vertex relabelling preserves and reflects `IsELEP`. -/
theorem isELEP_rotate_iff (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsELEP poly.rotate ↔ IsELEP poly := by
  rw [isELEP_iff, isELEP_iff, isParallelogram_rotate_iff,
    isEisensteinLatticePolygon_rotate_iff, isEquable_rotate_iff]

/-- Orientation reversal preserves and reflects `IsELEP`. -/
theorem isELEP_reverse_iff (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsELEP poly.reverse ↔ IsELEP poly := by
  rw [isELEP_iff, isELEP_iff, isParallelogram_reverse_iff,
    isEisensteinLatticePolygon_reverse_iff, isEquable_reverse_iff]

/-- An ELEP is a parallelogram. -/
theorem IsELEP.isParallelogram {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : IsParallelogram poly := h.1

/-- An ELEP is an Eisenstein lattice polygon. -/
theorem IsELEP.isEisensteinLatticePolygon {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : IsEisensteinLatticePolygon poly := h.2.1

/-- An ELEP is equable. -/
theorem IsELEP.isEquable {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : IsEquable poly := h.2.2

/-- An ELEP is a simple polygon over `ℝ`. -/
theorem IsELEP.isSimple {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : poly.IsSimple ℝ := h.1.1

/-- An ELEP has nondegenerate edges. -/
theorem IsELEP.hasNondegenerateEdges {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : poly.HasNondegenerateEdges := h.1.1.hasNondegenerateEdges

/-- A `4`-gon `poly` has **side lengths** `(a√3, b√3)` (in either adjacent order) if its first
two edges have lengths `a * √3` and `b * √3`, or `b * √3` and `a * √3`. -/
def HasSideLengths (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (a b : ℕ) : Prop :=
  (poly.edgeLength 0 = (a : ℝ) * Real.sqrt 3 ∧ poly.edgeLength 1 = (b : ℝ) * Real.sqrt 3) ∨
    (poly.edgeLength 0 = (b : ℝ) * Real.sqrt 3 ∧ poly.edgeLength 1 = (a : ℝ) * Real.sqrt 3)

/-- Definitional unfolding of `HasSideLengths`. -/
theorem hasSideLengths_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (a b : ℕ) :
    HasSideLengths poly a b ↔
      (poly.edgeLength 0 = (a : ℝ) * Real.sqrt 3 ∧ poly.edgeLength 1 = (b : ℝ) * Real.sqrt 3) ∨
        (poly.edgeLength 0 = (b : ℝ) * Real.sqrt 3 ∧ poly.edgeLength 1 = (a : ℝ) * Real.sqrt 3) :=
  Iff.rfl

/-- Characterization of `HasSideLengths`. -/
@[simp, grind =]
theorem hasSideLengths_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} {a b : ℕ} :
    HasSideLengths poly a b ↔
      (poly.edgeLength 0 = (a : ℝ) * Real.sqrt 3 ∧ poly.edgeLength 1 = (b : ℝ) * Real.sqrt 3) ∨
        (poly.edgeLength 0 = (b : ℝ) * Real.sqrt 3 ∧ poly.edgeLength 1 = (a : ℝ) * Real.sqrt 3) :=
  Iff.rfl

/-- Symmetry of `HasSideLengths` in the two natural-number parameters. -/
theorem HasSideLengths.symm {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} {a b : ℕ}
    (h : HasSideLengths poly a b) : HasSideLengths poly b a :=
  Or.symm h

/-- Cyclic vertex relabelling preserves and reflects `HasSideLengths` for a parallelogram. -/
theorem IsParallelogram.hasSideLengths_rotate_iff
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsParallelogram poly) {a b : ℕ} :
    HasSideLengths poly.rotate a b ↔ HasSideLengths poly a b := by
  have hr0 : poly.rotate.edgeLength 0 = poly.edgeLength 1 := by
    simpa only [finRotate_apply, Fin.reduceAdd] using poly.edgeLength_rotate 0
  have hr1 : poly.rotate.edgeLength 1 = poly.edgeLength 0 := by
    have he1 : poly.rotate.edgeLength 1 = poly.edgeLength 2 := by
      simpa only [finRotate_apply, Fin.reduceAdd] using poly.edgeLength_rotate 1
    rw [he1, ← h.edgeLength_zero_eq_two]
  rw [hasSideLengths_iff, hasSideLengths_iff, hr0, hr1]; tauto

/-- Orientation reversal preserves and reflects `HasSideLengths` for a parallelogram. -/
theorem IsParallelogram.hasSideLengths_reverse_iff
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsParallelogram poly) {a b : ℕ} :
    HasSideLengths poly.reverse a b ↔ HasSideLengths poly a b := by
  have hr0 : poly.reverse.edgeLength 0 = poly.edgeLength 1 := by
    rw [poly.edgeLength_reverse 0, show -finRotate 4 0 = 3 by decide, ← h.edgeLength_one_eq_three]
  have hr1 : poly.reverse.edgeLength 1 = poly.edgeLength 0 := by
    rw [poly.edgeLength_reverse 1, show -finRotate 4 1 = 2 by decide, ← h.edgeLength_zero_eq_two]
  rw [hasSideLengths_iff, hasSideLengths_iff, hr0, hr1]; tauto

end ELEPAndSideLengths

/-! ### Dihedral Relabelling and Planar Congruence -/

section Congruence

/-- Two `4`-gons `p` and `q` differ by a **dihedral relabelling** if `q` is obtained from `p`
or `p.reverse` by cyclically rotating the vertex indices `k` steps (`k : Fin 4`). -/
def IsDihedralRelabel {P : Type*} (p q : Polygon P 4) : Prop :=
  ∃ k : Fin 4, q = Polygon.rotate^[k.1] p ∨ q = Polygon.rotate^[k.1] p.reverse

/-- Definitional unfolding of `IsDihedralRelabel`. -/
theorem isDihedralRelabel_def {P : Type*} (p q : Polygon P 4) :
    IsDihedralRelabel p q ↔
      ∃ k : Fin 4, q = Polygon.rotate^[k.1] p ∨ q = Polygon.rotate^[k.1] p.reverse :=
  Iff.rfl

private lemma rotate_iterate_apply {P : Type*} (k : ℕ) (p : Polygon P 4) (i : Fin 4) :
    (Polygon.rotate^[k] p) i = p ((finRotate 4)^[k] i) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih, rotate_apply]

private lemma rotate_four {P : Type*} (p : Polygon P 4) : Polygon.rotate^[4] p = p := by
  ext i; rw [rotate_iterate_apply]; exact congrArg p (by fin_cases i <;> decide)

private lemma rotate_iterate_add {P : Type*} (m n : ℕ) (p : Polygon P 4) :
    Polygon.rotate^[m] (Polygon.rotate^[n] p) = Polygon.rotate^[(m + n) % 4] p := by
  rw [← Function.iterate_add_apply]
  have hmod : ∀ k : ℕ, Polygon.rotate^[k] p = Polygon.rotate^[k % 4] p := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : k < 4
      · rw [Nat.mod_eq_of_lt hk]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ k)
        rw [Function.iterate_add_apply, rotate_four, ih d (by omega), Nat.add_mod_right]
  exact hmod (m + n)

private lemma rotate_reverse_eq {P : Type*} (k : Fin 4) (p : Polygon P 4) :
    (Polygon.rotate^[k.1] p).reverse = Polygon.rotate^[(-k).1] p.reverse := by
  ext i
  rw [reverse_apply, rotate_iterate_apply, rotate_iterate_apply, reverse_apply]
  exact congrArg p (by fin_cases k <;> fin_cases i <;> decide)

private lemma rotate_reverse_reverse_eq {P : Type*} (k : Fin 4) (p : Polygon P 4) :
    (Polygon.rotate^[k.1] p.reverse).reverse = Polygon.rotate^[(-k).1] p := by
  rw [rotate_reverse_eq, reverse_reverse]

private lemma rotate_iterate_map {P P' : Type*} (f : P → P') (k : ℕ) (p : Polygon P 4) :
    (Polygon.rotate^[k] p).map f = Polygon.rotate^[k] (p.map f) := by
  ext i; rw [map_apply, rotate_iterate_apply, rotate_iterate_apply, map_apply]

private lemma isDihedralRelabel_map {P P' : Type*} (f : P → P') {p q : Polygon P 4}
    (h : IsDihedralRelabel p q) : IsDihedralRelabel (p.map f) (q.map f) := by
  obtain ⟨k, rfl | rfl⟩ := h
  · exact ⟨k, Or.inl (rotate_iterate_map f k.1 p)⟩
  · have hrev : p.reverse.map f = (p.map f).reverse := by ext i; simp [map_apply]
    exact ⟨k, Or.inr (by rw [rotate_iterate_map, hrev])⟩

/-- `IsDihedralRelabel` is an equivalence relation on `Polygon P 4`. -/
theorem equivalence_isDihedralRelabel {P : Type*} : Equivalence (@IsDihedralRelabel P) where
  refl p := ⟨0, Or.inl rfl⟩
  symm := by
    rintro p q ⟨k, rfl | rfl⟩
    · refine ⟨-k, Or.inl ?_⟩
      rw [rotate_iterate_add, show ((-k).1 + k.1) % 4 = 0 by fin_cases k <;> decide]; rfl
    · refine ⟨k, Or.inr ?_⟩
      rw [rotate_reverse_reverse_eq, rotate_iterate_add,
        show (k.1 + (-k).1) % 4 = 0 by fin_cases k <;> decide]; rfl
  trans := by
    rintro p q r ⟨k, rfl | rfl⟩ ⟨m, rfl | rfl⟩
    · refine ⟨m + k, Or.inl ?_⟩
      rw [rotate_iterate_add,
        show (m.1 + k.1) % 4 = (m + k).1 by fin_cases k <;> fin_cases m <;> decide]
    · refine ⟨m - k, Or.inr ?_⟩
      rw [rotate_reverse_eq, rotate_iterate_add,
        show (m.1 + (-k).1) % 4 = (m - k).1 by fin_cases k <;> fin_cases m <;> decide]
    · refine ⟨m + k, Or.inr ?_⟩
      rw [rotate_iterate_add,
        show (m.1 + k.1) % 4 = (m + k).1 by fin_cases k <;> fin_cases m <;> decide]
    · refine ⟨m - k, Or.inl ?_⟩
      rw [rotate_reverse_reverse_eq, rotate_iterate_add,
        show (m.1 + (-k).1) % 4 = (m - k).1 by fin_cases k <;> fin_cases m <;> decide]

/-- Two `4`-gons `p` and `q` in `EuclideanSpace ℝ (Fin 2)` are **congruent** if there exists a
Euclidean affine isometry equivalence `f` carrying `p` to a dihedral relabelling of `q`. -/
def IsCongruent (p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2), IsDihedralRelabel (p.map f) q

/-- Definitional unfolding of `IsCongruent`. -/
theorem isCongruent_def (p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsCongruent p q ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
        IsDihedralRelabel (p.map f) q :=
  Iff.rfl

/-- `IsCongruent` is an equivalence relation on planar `4`-gons. -/
theorem equivalence_isCongruent : Equivalence IsCongruent where
  refl p := by
    refine ⟨AffineIsometryEquiv.refl ℝ _, ?_⟩
    have hid : p.map (AffineIsometryEquiv.refl ℝ _) = p := by ext i; simp
    rw [hid]; exact equivalence_isDihedralRelabel.refl _
  symm := by
    rintro p q ⟨f, hf⟩
    refine ⟨f.symm, ?_⟩
    have h2 := isDihedralRelabel_map f.symm (equivalence_isDihedralRelabel.symm hf)
    have hpf : (p.map f).map f.symm = p := by ext i; simp [map_apply]
    rwa [hpf] at h2
  trans := by
    rintro p q r ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f.trans g, ?_⟩
    have h1 := isDihedralRelabel_map g hf
    have hcomp : (p.map f).map g = p.map (f.trans g) := by ext i; simp [map_apply]
    rw [hcomp] at h1; exact equivalence_isDihedralRelabel.trans h1 hg

private lemma iterate_rotate_iff {P : Type*} (Q : Polygon P 4 → Prop)
    (hrot : ∀ p : Polygon P 4, Q p.rotate ↔ Q p) (k : ℕ) (p : Polygon P 4) :
    Q (Polygon.rotate^[k] p) ↔ Q p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, hrot]

private lemma iterate_rotate_eq {P α : Type*} (g : Polygon P 4 → α)
    (hrot : ∀ p : Polygon P 4, g p.rotate = g p) (k : ℕ) (p : Polygon P 4) :
    g (Polygon.rotate^[k] p) = g p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, hrot]

/-- Congruence preserves and reflects `IsParallelogram`. -/
theorem IsCongruent.isParallelogram_iff {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) : IsParallelogram p ↔ IsParallelogram q := by
  obtain ⟨f, ⟨k, rfl | rfl⟩⟩ := h
  · rw [iterate_rotate_iff IsParallelogram isParallelogram_rotate_iff,
      isParallelogram_map_affineIsometryEquiv_iff]
  · rw [iterate_rotate_iff IsParallelogram isParallelogram_rotate_iff,
      isParallelogram_reverse_iff, isParallelogram_map_affineIsometryEquiv_iff]

/-- Congruence preserves and reflects `IsEquable`. -/
theorem IsCongruent.isEquable_iff {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) : IsEquable p ↔ IsEquable q := by
  obtain ⟨f, ⟨k, rfl | rfl⟩⟩ := h
  · rw [iterate_rotate_iff IsEquable isEquable_rotate_iff,
      isEquable_map_affineIsometryEquiv_iff]
  · rw [iterate_rotate_iff IsEquable isEquable_rotate_iff, isEquable_reverse_iff,
      isEquable_map_affineIsometryEquiv_iff]

/-- Congruent planar parallelograms have the same unordered pair of adjacent side lengths. -/
theorem IsCongruent.edgeLength_pair_eq {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) (hp : IsParallelogram p) :
    (p.edgeLength 0 = q.edgeLength 0 ∧ p.edgeLength 1 = q.edgeLength 1) ∨
      (p.edgeLength 0 = q.edgeLength 1 ∧ p.edgeLength 1 = q.edgeLength 0) := by
  have hrot : ∀ (k : ℕ) (r : Polygon (EuclideanSpace ℝ (Fin 2)) 4), IsParallelogram r →
      ((Polygon.rotate^[k] r).edgeLength 0 = r.edgeLength 0 ∧
        (Polygon.rotate^[k] r).edgeLength 1 = r.edgeLength 1) ∨
      ((Polygon.rotate^[k] r).edgeLength 0 = r.edgeLength 1 ∧
        (Polygon.rotate^[k] r).edgeLength 1 = r.edgeLength 0) := by
    intro k r hr
    induction k generalizing r with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hr0 : r.rotate.edgeLength 0 = r.edgeLength 1 := by
        simpa only [finRotate_apply, Fin.reduceAdd] using r.edgeLength_rotate 0
      have hr1 : r.rotate.edgeLength 1 = r.edgeLength 0 := by
        have h1 : r.rotate.edgeLength 1 = r.edgeLength 2 := by
          simpa only [finRotate_apply, Fin.reduceAdd] using r.edgeLength_rotate 1
        rw [h1, ← hr.edgeLength_zero_eq_two]
      rcases ih r.rotate ((isParallelogram_rotate_iff r).mpr hr) with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact Or.inr ⟨h0.trans hr0, h1.trans hr1⟩
      · exact Or.inl ⟨h0.trans hr1, h1.trans hr0⟩
  obtain ⟨f, hf⟩ := h
  have hpf : IsParallelogram (p.map f) := hp.map_affineEquiv f.toAffineEquiv
  have he0 : (p.map f).edgeLength 0 = p.edgeLength 0 := by simp [edgeLength_def]
  have he1 : (p.map f).edgeLength 1 = p.edgeLength 1 := by simp [edgeLength_def]
  rcases hf with ⟨k, rfl | rfl⟩
  · rcases hrot k.1 (p.map f) hpf with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨(h0.trans he0).symm, (h1.trans he1).symm⟩
    · exact Or.inr ⟨(h1.trans he0).symm, (h0.trans he1).symm⟩
  · have hrev : IsParallelogram (p.map f).reverse :=
      (isParallelogram_reverse_iff (p.map f)).mpr hpf
    have hre0 : (p.map f).reverse.edgeLength 0 = p.edgeLength 1 := by
      rw [(p.map f).edgeLength_reverse 0, show -finRotate 4 0 = 3 by decide,
        ← hpf.edgeLength_one_eq_three, he1]
    have hre1 : (p.map f).reverse.edgeLength 1 = p.edgeLength 0 := by
      rw [(p.map f).edgeLength_reverse 1, show -finRotate 4 1 = 2 by decide,
        ← hpf.edgeLength_zero_eq_two, he0]
    rcases hrot k.1 (p.map f).reverse hrev with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inr ⟨(h1.trans hre1).symm, (h0.trans hre0).symm⟩
    · exact Or.inl ⟨(h0.trans hre1).symm, (h1.trans hre0).symm⟩

/-- Congruence preserves and reflects `HasSideLengths` for parallelograms. -/
theorem IsCongruent.hasSideLengths_iff {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) (hp : IsParallelogram p) {a b : ℕ} :
    HasSideLengths p a b ↔ HasSideLengths q a b := by
  rw [hasSideLengths_def, hasSideLengths_def]
  rcases h.edgeLength_pair_eq hp with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1]
  · rw [h0, h1]; tauto

end Congruence

/-! ### Diagonals, Heights, and Altitudes -/

section DiagonalsHeightsAltitudes

/-- The length of the shorter diagonal `min (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3))`
of a planar `4`-gon. -/
noncomputable def shortDiagLength (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  min (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3))

/-- Definitional unfolding of `shortDiagLength`. -/
theorem shortDiagLength_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    shortDiagLength poly = min (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3)) := rfl

/-- The length of the longer diagonal `max (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3))`
of a planar `4`-gon. -/
noncomputable def longDiagLength (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  max (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3))

/-- Definitional unfolding of `longDiagLength`. -/
theorem longDiagLength_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    longDiagLength poly = max (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3)) := rfl

/-- `shortDiagLength poly ≤ longDiagLength poly` for every planar `4`-gon. -/
theorem shortDiagLength_le_longDiagLength (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    shortDiagLength poly ≤ longDiagLength poly :=
  min_le_max

/-- The sum of squares of `shortDiagLength` and `longDiagLength` equals twice the sum of
squares of adjacent side lengths for any planar parallelogram. -/
theorem IsParallelogram.shortDiagLength_sq_add_longDiagLength_sq
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsParallelogram poly) :
    shortDiagLength poly ^ 2 + longDiagLength poly ^ 2 =
      2 * (poly.edgeLength 0 ^ 2 + poly.edgeLength 1 ^ 2) := by
  rw [shortDiagLength_def, longDiagLength_def]
  rcases le_total (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3)) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle, h.dist_diag_sq_add_diag_sq]
  · rw [min_eq_right hle, max_eq_left hle, add_comm, h.dist_diag_sq_add_diag_sq]

/-- The product `shortDiagLength poly * longDiagLength poly` equals the product of the two
diagonal lengths. -/
theorem shortDiagLength_mul_longDiagLength (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    shortDiagLength poly * longDiagLength poly = dist (poly 0) (poly 2) * dist (poly 1) (poly 3) :=
  min_mul_max _ _

/-- The geometric height to side `i` of a planar `4`-gon, defined as the infimum distance from
the opposite vertex `poly (finRotate 4 (finRotate 4 i))` to the affine line spanned by
`{poly i, poly (finRotate 4 i)}`. -/
noncomputable def sideHeight (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) : ℝ :=
  Metric.infDist (poly (finRotate 4 (finRotate 4 i)))
    (affineSpan ℝ ({poly i, poly (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `sideHeight`. -/
theorem sideHeight_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) :
    sideHeight poly i =
      Metric.infDist (poly (finRotate 4 (finRotate 4 i)))
        (affineSpan ℝ ({poly i, poly (finRotate 4 i)} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- The geometric altitude onto diagonal `i` of a planar `4`-gon, defined as the infimum distance
from vertex `poly (finRotate 4 i)` to the affine line spanned by diagonal vertices
`{poly i, poly (finRotate 4 (finRotate 4 i))}`. -/
noncomputable def diagAltitude (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) : ℝ :=
  Metric.infDist (poly (finRotate 4 i))
    (affineSpan ℝ
      ({poly i, poly (finRotate 4 (finRotate 4 i))} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `diagAltitude`. -/
theorem diagAltitude_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) (i : Fin 4) :
    diagAltitude poly i =
      Metric.infDist (poly (finRotate 4 i))
        (affineSpan ℝ
          ({poly i, poly (finRotate 4 (finRotate 4 i))} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- The shorter side height `min (sideHeight poly 0) (sideHeight poly 1)` of a planar `4`-gon. -/
noncomputable def shortHeight (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  min (sideHeight poly 0) (sideHeight poly 1)

/-- Definitional unfolding of `shortHeight`. -/
theorem shortHeight_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    shortHeight poly = min (sideHeight poly 0) (sideHeight poly 1) := rfl

/-- The longer side height `max (sideHeight poly 0) (sideHeight poly 1)` of a planar `4`-gon. -/
noncomputable def longHeight (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  max (sideHeight poly 0) (sideHeight poly 1)

/-- Definitional unfolding of `longHeight`. -/
theorem longHeight_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    longHeight poly = max (sideHeight poly 0) (sideHeight poly 1) := rfl

/-- The shorter diagonal altitude `min (diagAltitude poly 0) (diagAltitude poly 1)` of a planar
`4`-gon. -/
noncomputable def shortAltitude (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  min (diagAltitude poly 0) (diagAltitude poly 1)

/-- Definitional unfolding of `shortAltitude`. -/
theorem shortAltitude_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    shortAltitude poly = min (diagAltitude poly 0) (diagAltitude poly 1) := rfl

/-- The longer diagonal altitude `max (diagAltitude poly 0) (diagAltitude poly 1)` of a planar
`4`-gon. -/
noncomputable def longAltitude (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) : ℝ :=
  max (diagAltitude poly 0) (diagAltitude poly 1)

/-- Definitional unfolding of `longAltitude`. -/
theorem longAltitude_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    longAltitude poly = max (diagAltitude poly 0) (diagAltitude poly 1) := rfl

/-- Exact area-divided-by-base formula for the infimum distance from `q` to the affine line
through distinct points `p ≠ r` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem infDist_affineSpan_pair_eq_abs_areaForm_div
    {p r : EuclideanSpace ℝ (Fin 2)} (hp : p ≠ r) (q : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist q
        (affineSpan ℝ ({p, r} : Set (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))) =
      |stdPlaneOrientation.areaForm (r -ᵥ p) (q -ᵥ p)| / dist p r := by
  set u := r -ᵥ p
  set w := q -ᵥ p
  have hu : u ≠ 0 := vsub_ne_zero.mpr hp.symm
  have hd_pos : 0 < dist p r := dist_pos.mpr hp
  have hd_eq : dist p r = ‖u‖ := by rw [dist_comm, dist_eq_norm_vsub]
  have hline_dist : ∀ t : ℝ,
      ‖u‖ ^ 2 * dist q (AffineMap.lineMap p r t) ^ 2 =
        (t * ‖u‖ ^ 2 - ⟪u, w⟫) ^ 2 + stdPlaneOrientation.areaForm u w ^ 2 := fun t ↦ by
    have hdiff : AffineMap.lineMap p r t -ᵥ q = t • u - w := by
      rw [AffineMap.lineMap_apply, ← vsub_sub_vsub_cancel_right (t • u +ᵥ p) q p, vadd_vsub]
    have hdist : dist q (AffineMap.lineMap p r t) = ‖t • u - w‖ := by
      rw [dist_comm, dist_eq_norm_vsub, hdiff]
    rw [hdist, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_left]
    have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
    have hlag := stdPlaneOrientation.inner_sq_add_areaForm_sq u w
    linear_combination ‖u‖ ^ 2 * ‖u‖ ^ 2 * hsq - hlag
  have hne : (affineSpan ℝ ({p, r} : Set (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))).Nonempty := ⟨p, left_mem_affineSpan_pair ℝ p r⟩
  apply le_antisymm
  · set t₀ : ℝ := ⟪u, w⟫ / ‖u‖ ^ 2
    have hdist₀_sq : dist q (AffineMap.lineMap p r t₀) ^ 2 =
        (|stdPlaneOrientation.areaForm u w| / dist p r) ^ 2 := by
      have hu2_ne : ‖u‖ ^ 2 ≠ 0 := by positivity
      have ht₀ : t₀ * ‖u‖ ^ 2 - ⟪u, w⟫ = 0 := by dsimp [t₀]; field_simp; ring
      have h1 := hline_dist t₀
      rw [ht₀, zero_pow two_ne_zero, zero_add] at h1
      rw [hd_eq, div_pow, sq_abs]
      exact (eq_div_iff hu2_ne).mpr (by linear_combination h1)
    exact ((sq_eq_sq₀ dist_nonneg (by positivity)).mp hdist₀_sq) ▸
      Metric.infDist_le_dist_of_mem (AffineMap.lineMap_mem_affineSpan_pair t₀ p r)
  · refine (Metric.le_infDist hne).mpr fun x hx ↦ ?_
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    have hsq_le : (|stdPlaneOrientation.areaForm u w| / dist p r) ^ 2 ≤
        dist q (AffineMap.lineMap p r t) ^ 2 := by
      have h1 := hline_dist t
      have hnn : 0 ≤ (t * ‖u‖ ^ 2 - ⟪u, w⟫) ^ 2 := sq_nonneg _
      rw [hd_eq, div_pow, sq_abs, div_le_iff₀ (by positivity : 0 < ‖u‖ ^ 2)]
      linarith
    exact (abs_le_of_sq_le_sq' hsq_le dist_nonneg).2

private lemma vsub_zero_two (poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    poly 2 -ᵥ poly 0 = poly.edgeVec 0 + poly.edgeVec 1 := by
  rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd]
  rw [add_comm, vsub_add_vsub_cancel]

private lemma IsParallelogram.vsub_one_three {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) : poly 3 -ᵥ poly 1 = poly.edgeVec 1 - poly.edgeVec 0 := by
  have h21 : poly 2 -ᵥ poly 1 = poly.edgeVec 1 := by simp [edgeVec_def, finRotate_apply]
  have he2 : poly 3 -ᵥ poly 2 = poly.edgeVec 2 := by simp [edgeVec_def, finRotate_apply]
  rw [← vsub_add_vsub_cancel (poly 3) (poly 2) (poly 1), he2, h21, h.edgeVec_two, add_comm,
    sub_eq_add_neg]

private lemma IsParallelogram.diag_zero_ne_two {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) : poly 0 ≠ poly 2 := fun heq ↦ by
  have hzero : poly.edgeVec 0 + poly.edgeVec 1 = 0 := by
    rw [← vsub_zero_two, heq, vsub_self]
  exact h.areaForm_ne_zero (by
    rw [eq_neg_of_add_eq_zero_right hzero, map_neg, stdPlaneOrientation.areaForm_apply_self,
      neg_zero])

private lemma IsParallelogram.diag_one_ne_three {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) : poly 1 ≠ poly 3 := fun heq ↦
  ((isParallelogram_rotate_iff poly).mpr h).diag_zero_ne_two
    (by simpa only [rotate_apply, finRotate_apply, Fin.reduceAdd] using heq)

/-- The side height at side `0` of a planar parallelogram equals
`volume.real poly.enclosedRegion / poly.edgeLength 0`. -/
theorem IsParallelogram.sideHeight_zero {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    sideHeight poly 0 = MeasureTheory.volume.real poly.enclosedRegion / poly.edgeLength 0 := by
  have hne : poly 0 ≠ poly 1 := by
    simpa only [finRotate_apply, Fin.reduceAdd] using h.isSimple.hasNondegenerateEdges 0
  rw [sideHeight_def, show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
    infDist_affineSpan_pair_eq_abs_areaForm_div hne, edgeLength_def,
    show finRotate 4 0 = 1 by decide,
    show poly 1 -ᵥ poly 0 = poly.edgeVec 0 by simp [edgeVec_def, finRotate_apply],
    vsub_zero_two, map_add, stdPlaneOrientation.areaForm_apply_self, zero_add,
    h.measureReal_enclosedRegion_eq_abs_areaForm]

/-- The side height at side `1` of a planar parallelogram equals
`volume.real poly.enclosedRegion / poly.edgeLength 1`. -/
theorem IsParallelogram.sideHeight_one {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    sideHeight poly 1 = MeasureTheory.volume.real poly.enclosedRegion / poly.edgeLength 1 := by
  have hne : poly 1 ≠ poly 2 := by
    simpa only [finRotate_apply, Fin.reduceAdd] using h.isSimple.hasNondegenerateEdges 1
  rw [sideHeight_def, show finRotate 4 1 = 2 by decide, show finRotate 4 2 = 3 by decide,
    infDist_affineSpan_pair_eq_abs_areaForm_div hne, edgeLength_def,
    show finRotate 4 1 = 2 by decide,
    show poly 2 -ᵥ poly 1 = poly.edgeVec 1 by simp [edgeVec_def, finRotate_apply],
    h.vsub_one_three, map_sub, stdPlaneOrientation.areaForm_apply_self, zero_sub,
    stdPlaneOrientation.areaForm_swap, abs_neg, abs_neg,
    h.measureReal_enclosedRegion_eq_abs_areaForm]

/-- Opposite sides `0` and `2` of a planar parallelogram have equal side height. -/
theorem IsParallelogram.sideHeight_two {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) : sideHeight poly 2 = sideHeight poly 0 := by
  have hr2 : sideHeight poly.rotate.rotate 0 = sideHeight poly 2 := by
    simp only [sideHeight_def, rotate_apply, finRotate_apply, Fin.reduceAdd]
  have h2 := (isParallelogram_rotate_iff _).mpr ((isParallelogram_rotate_iff _).mpr h)
  rw [← hr2, h2.sideHeight_zero, h.sideHeight_zero, enclosedRegion_rotate, enclosedRegion_rotate,
    show poly.rotate.rotate.edgeLength 0 = poly.edgeLength 2 by
      simp only [edgeLength_rotate, finRotate_apply, Fin.reduceAdd], ← h.edgeLength_zero_eq_two]

/-- Opposite sides `1` and `3` of a planar parallelogram have equal side height. -/
theorem IsParallelogram.sideHeight_three {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) : sideHeight poly 3 = sideHeight poly 1 := by
  have hr3 : sideHeight poly.rotate.rotate 1 = sideHeight poly 3 := by
    simp only [sideHeight_def, rotate_apply, finRotate_apply, Fin.reduceAdd]
  have h2 := (isParallelogram_rotate_iff _).mpr ((isParallelogram_rotate_iff _).mpr h)
  rw [← hr3, h2.sideHeight_one, h.sideHeight_one, enclosedRegion_rotate, enclosedRegion_rotate,
    show poly.rotate.rotate.edgeLength 1 = poly.edgeLength 3 by
      simp only [edgeLength_rotate, finRotate_apply, Fin.reduceAdd], ← h.edgeLength_one_eq_three]

/-- The diagonal altitude onto diagonal `(0, 2)` of a planar parallelogram equals
`volume.real poly.enclosedRegion / dist (poly 0) (poly 2)`. -/
theorem IsParallelogram.diagAltitude_zero {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    diagAltitude poly 0 =
      MeasureTheory.volume.real poly.enclosedRegion / dist (poly 0) (poly 2) := by
  rw [diagAltitude_def, show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
    infDist_affineSpan_pair_eq_abs_areaForm_div h.diag_zero_ne_two,
    show poly 1 -ᵥ poly 0 = poly.edgeVec 0 by simp [edgeVec_def, finRotate_apply],
    vsub_zero_two, map_add, LinearMap.add_apply,
    stdPlaneOrientation.areaForm_apply_self, zero_add, stdPlaneOrientation.areaForm_swap,
    abs_neg, h.measureReal_enclosedRegion_eq_abs_areaForm]

/-- The diagonal altitude onto diagonal `(1, 3)` of a planar parallelogram equals
`volume.real poly.enclosedRegion / dist (poly 1) (poly 3)`. -/
theorem IsParallelogram.diagAltitude_one {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    diagAltitude poly 1 =
      MeasureTheory.volume.real poly.enclosedRegion / dist (poly 1) (poly 3) := by
  rw [diagAltitude_def, show finRotate 4 1 = 2 by decide, show finRotate 4 2 = 3 by decide,
    infDist_affineSpan_pair_eq_abs_areaForm_div h.diag_one_ne_three,
    show poly 2 -ᵥ poly 1 = poly.edgeVec 1 by simp [edgeVec_def, finRotate_apply],
    h.vsub_one_three, map_sub, LinearMap.sub_apply, stdPlaneOrientation.areaForm_apply_self,
    zero_sub, abs_neg, h.measureReal_enclosedRegion_eq_abs_areaForm]

/-- Diagonal indices `0` and `2` of a planar parallelogram have equal diagonal altitude. -/
theorem IsParallelogram.diagAltitude_two {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) : diagAltitude poly 2 = diagAltitude poly 0 := by
  have hr2 : diagAltitude poly.rotate.rotate 0 = diagAltitude poly 2 := by
    simp only [diagAltitude_def, rotate_apply, finRotate_apply, Fin.reduceAdd]
  have h2 := (isParallelogram_rotate_iff _).mpr ((isParallelogram_rotate_iff _).mpr h)
  rw [← hr2, h2.diagAltitude_zero, h.diagAltitude_zero, enclosedRegion_rotate,
    enclosedRegion_rotate]
  simp only [rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]

/-- Diagonal indices `1` and `3` of a planar parallelogram have equal diagonal altitude. -/
theorem IsParallelogram.diagAltitude_three {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) : diagAltitude poly 3 = diagAltitude poly 1 := by
  have hr3 : diagAltitude poly.rotate.rotate 1 = diagAltitude poly 3 := by
    simp only [diagAltitude_def, rotate_apply, finRotate_apply, Fin.reduceAdd]
  have h2 := (isParallelogram_rotate_iff _).mpr ((isParallelogram_rotate_iff _).mpr h)
  rw [← hr3, h2.diagAltitude_one, h.diagAltitude_one, enclosedRegion_rotate,
    enclosedRegion_rotate]
  simp only [rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]

private lemma min_div_eq_div_max {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    min (a / x) (a / y) = a / max x y := by
  rcases le_total x y with hle | hle
  · rw [max_eq_right hle, min_eq_right (div_le_div_of_nonneg_left ha hx hle)]
  · rw [max_eq_left hle, min_eq_left (div_le_div_of_nonneg_left ha hy hle)]

private lemma max_div_eq_div_min {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    max (a / x) (a / y) = a / min x y := by
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_left (div_le_div_of_nonneg_left ha hx hle)]
  · rw [min_eq_right hle, max_eq_right (div_le_div_of_nonneg_left ha hy hle)]

/-- Shorter side height equals area divided by the maximum of the two adjacent edge lengths. -/
theorem IsParallelogram.shortHeight_eq_div_max {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    shortHeight poly =
      MeasureTheory.volume.real poly.enclosedRegion /
        max (poly.edgeLength 0) (poly.edgeLength 1) := by
  rw [shortHeight_def, h.sideHeight_zero, h.sideHeight_one,
    min_div_eq_div_max measureReal_nonneg (h.edgeLength_pos 0) (h.edgeLength_pos 1)]

/-- Longer side height equals area divided by the minimum of the two adjacent edge lengths. -/
theorem IsParallelogram.longHeight_eq_div_min {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    longHeight poly =
      MeasureTheory.volume.real poly.enclosedRegion /
        min (poly.edgeLength 0) (poly.edgeLength 1) := by
  rw [longHeight_def, h.sideHeight_zero, h.sideHeight_one,
    max_div_eq_div_min measureReal_nonneg (h.edgeLength_pos 0) (h.edgeLength_pos 1)]

/-- Shorter diagonal altitude equals area divided by `longDiagLength poly`. -/
theorem IsParallelogram.shortAltitude_eq_div_longDiag {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    shortAltitude poly = MeasureTheory.volume.real poly.enclosedRegion / longDiagLength poly := by
  rw [shortAltitude_def, h.diagAltitude_zero, h.diagAltitude_one,
    min_div_eq_div_max measureReal_nonneg (dist_pos.mpr h.diag_zero_ne_two)
      (dist_pos.mpr h.diag_one_ne_three),
    longDiagLength_def]

/-- Longer diagonal altitude equals area divided by `shortDiagLength poly`. -/
theorem IsParallelogram.longAltitude_eq_div_shortDiag {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsParallelogram poly) :
    longAltitude poly = MeasureTheory.volume.real poly.enclosedRegion / shortDiagLength poly := by
  rw [longAltitude_def, h.diagAltitude_zero, h.diagAltitude_one,
    max_div_eq_div_min measureReal_nonneg (dist_pos.mpr h.diag_zero_ne_two)
      (dist_pos.mpr h.diag_one_ne_three),
    shortDiagLength_def]

private lemma shortDiagLength_rotate (p : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    shortDiagLength p.rotate = shortDiagLength p := by
  simp only [shortDiagLength_def, rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]
  exact min_comm _ _

private lemma longDiagLength_rotate (p : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    longDiagLength p.rotate = longDiagLength p := by
  simp only [longDiagLength_def, rotate_apply, finRotate_apply, Fin.reduceAdd, dist_comm]
  exact max_comm _ _

/-- Congruent `4`-gons have equal shorter diagonal lengths. -/
theorem IsCongruent.shortDiagLength_eq {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) : shortDiagLength p = shortDiagLength q := by
  obtain ⟨f, ⟨k, rfl | rfl⟩⟩ := h
  · rw [iterate_rotate_eq shortDiagLength shortDiagLength_rotate]; simp [shortDiagLength_def]
  · rw [iterate_rotate_eq shortDiagLength shortDiagLength_rotate]
    simp [shortDiagLength_def, show (-0 : Fin 4) = 0 by decide, show (-1 : Fin 4) = 3 by decide,
      show (-2 : Fin 4) = 2 by decide, show (-3 : Fin 4) = 1 by decide, dist_comm]

/-- Congruent `4`-gons have equal longer diagonal lengths. -/
theorem IsCongruent.longDiagLength_eq {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) : longDiagLength p = longDiagLength q := by
  obtain ⟨f, ⟨k, rfl | rfl⟩⟩ := h
  · rw [iterate_rotate_eq longDiagLength longDiagLength_rotate]; simp [longDiagLength_def]
  · rw [iterate_rotate_eq longDiagLength longDiagLength_rotate]
    simp [longDiagLength_def, show (-0 : Fin 4) = 0 by decide, show (-1 : Fin 4) = 3 by decide,
      show (-2 : Fin 4) = 2 by decide, show (-3 : Fin 4) = 1 by decide, dist_comm]

private lemma IsCongruent.measureReal_enclosedRegion_eq
    {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsCongruent p q) :
    MeasureTheory.volume.real p.enclosedRegion = MeasureTheory.volume.real q.enclosedRegion := by
  obtain ⟨f, ⟨k, rfl | rfl⟩⟩ := h
  · rw [iterate_rotate_eq (fun r ↦ MeasureTheory.volume.real r.enclosedRegion)
      (fun r ↦ by rw [enclosedRegion_rotate]), measureReal_enclosedRegion_map_affineIsometryEquiv]
  · rw [iterate_rotate_eq (fun r ↦ MeasureTheory.volume.real r.enclosedRegion)
      (fun r ↦ by rw [enclosedRegion_rotate]), enclosedRegion_reverse,
      measureReal_enclosedRegion_map_affineIsometryEquiv]

/-- Congruent planar parallelograms have equal shorter heights. -/
theorem IsCongruent.shortHeight_eq {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) (hp : IsParallelogram p) :
    shortHeight p = shortHeight q := by
  have hq : IsParallelogram q := h.isParallelogram_iff.mp hp
  rw [hp.shortHeight_eq_div_max, hq.shortHeight_eq_div_max, h.measureReal_enclosedRegion_eq]
  rcases h.edgeLength_pair_eq hp with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, max_comm]

/-- Congruent planar parallelograms have equal longer heights. -/
theorem IsCongruent.longHeight_eq {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) (hp : IsParallelogram p) :
    longHeight p = longHeight q := by
  have hq : IsParallelogram q := h.isParallelogram_iff.mp hp
  rw [hp.longHeight_eq_div_min, hq.longHeight_eq_div_min, h.measureReal_enclosedRegion_eq]
  rcases h.edgeLength_pair_eq hp with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, min_comm]

/-- Congruent planar parallelograms have equal shorter diagonal altitudes. -/
theorem IsCongruent.shortAltitude_eq {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) (hp : IsParallelogram p) :
    shortAltitude p = shortAltitude q := by
  have hq : IsParallelogram q := h.isParallelogram_iff.mp hp
  rw [hp.shortAltitude_eq_div_longDiag, hq.shortAltitude_eq_div_longDiag,
    h.measureReal_enclosedRegion_eq, h.longDiagLength_eq]

/-- Congruent planar parallelograms have equal longer diagonal altitudes. -/
theorem IsCongruent.longAltitude_eq {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsCongruent p q) (hp : IsParallelogram p) :
    longAltitude p = longAltitude q := by
  have hq : IsParallelogram q := h.isParallelogram_iff.mp hp
  rw [hp.longAltitude_eq_div_shortDiag, hq.longAltitude_eq_div_shortDiag,
    h.measureReal_enclosedRegion_eq, h.shortDiagLength_eq]

end DiagonalsHeightsAltitudes

end Papers.arxiv_2401_08827
