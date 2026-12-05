module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Sentinelli, "Reflections and
   quotients in Coxeter groups", arXiv:2405.10985, https://arxiv.org/abs/2405.10985. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.BhzOrder

import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Simple Descent Sets, Maximal Parabolic Projections, and Reflection Inversions

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`. This module develops the parabolic Bruhat and reflection-inversion machinery for
`main.tex` without any finiteness or decidability hypotheses on `B`
or `W`:

1. **Simple descent sets**: `cs.rightDescents w` and `cs.leftDescents w`, their finiteness via
   parabolic support, minimality of `w` in its coset modulo `(cs.rightDescents w)ᶜ`, and the
   characterization `w * cs.simple s * w⁻¹ ∈ cs.leftInversions w ↔ s ∈ cs.rightDescents w`.
2. **Parabolic projection absorption and maximal parabolic projections**: Deodhar's absorption
   identity `cs.minimalCosetRep J (cs.minimalCosetRep I w) = cs.minimalCosetRep J w` for `I ⊆ J`,
   and the maximal parabolic projection `cs.maxParabolicProj s w := cs.minimalCosetRep {s}ᶜ w`.
3. **Deodhar's Bruhat-splitting theorem and maximal-quotient Bruhat criterion**: left-descent
   formulas for `cs.minimalCosetRep J (cs.simple i * w)`, splitting of Bruhat order across
   `cs.minimalCosetRep (I ∩ J)`, and the equivalence between `cs.BruhatLE u v` and
   `∀ s ∈ cs.rightDescents u, cs.BruhatLE (cs.maxParabolicProj s u) (cs.maxParabolicProj s v)`.
4. **Parabolic reflection-inversion formulas**: conjugation identity
   `cs.rightInversions v = (fun t ↦ v⁻¹ * t * v) '' cs.leftInversions v`, disjointness of
   `cs.rightInversions (cs.minimalCosetRep J v)` from `cs.parabolic J`, disjoint decomposition of
   `cs.leftInversions v` along `v = v^J * v_J`, set-difference formulas for
   `cs.leftInversions (cs.minimalCosetRep J v)`, and the membership criterion
   `w * cs.simple s * w⁻¹ ∈ cs.leftInversions (cs.minimalCosetRep J w) ↔ s ∉ J` for
   `s ∈ cs.rightDescents w`.

## Main declarations

* `CoxeterSystem.rightDescents`, `CoxeterSystem.leftDescents`: the finite sets of simple right and
  left descents of an element `w : W`.
* `CoxeterSystem.isMinimalCosetRep_compl_rightDescents`,
  `CoxeterSystem.minimalCosetRep_compl_rightDescents`,
  `CoxeterSystem.conj_simple_mem_leftInversions_iff`: coset minimality modulo
  `(cs.rightDescents w)ᶜ` and conjugation characterization of simple right descents.
* `CoxeterSystem.minimalCosetRep_minimalCosetRep_of_subset`, `CoxeterSystem.maxParabolicProj`:
  parabolic projection absorption and maximal parabolic projection modulo `{s}ᶜ`.
* `CoxeterSystem.minimalCosetRep_simple_mul_of_isLeftDescent`,
  `CoxeterSystem.minimalCosetRep_simple_mul_of_not_isLeftDescent`,
  `CoxeterSystem.bruhatLE_minimalCosetRep_inter_iff`,
  `CoxeterSystem.bruhatLE_iff_forall_maxParabolicProj`: Deodhar's left-descent and Bruhat-splitting
  theorems and the maximal-quotient characterization of Bruhat order.
* `CoxeterSystem.rightInversions_eq_conj_leftInversions`,
  `CoxeterSystem.disjoint_rightInversions_minimalCosetRep_parabolic`,
  `CoxeterSystem.leftInversions_eq_union_minimalCosetRep_rightParabolicPart`,
  `CoxeterSystem.leftInversions_minimalCosetRep`,
  `CoxeterSystem.conj_simple_mem_leftInversions_minimalCosetRep_iff_notMem`: parabolic
  reflection-inversion decompositions and simple-reflection conjugation criterion.

## Source correspondence

`main.tex`:

* Section 1 preliminaries (lines 155–174): `CoxeterSystem.rightDescents`,
  `CoxeterSystem.leftDescents`, `CoxeterSystem.minimalCosetRep_minimalCosetRep_of_subset`,
  `CoxeterSystem.maxParabolicProj`.
* `\label{deodhar}`: `CoxeterSystem.bruhatLE_minimalCosetRep_inter_iff`,
  `CoxeterSystem.bruhatLE_iff_forall_maxParabolicProj`.
* `\label{eq0}`–`\label{eq1}`: `CoxeterSystem.rightInversions_eq_conj_leftInversions`,
  `CoxeterSystem.disjoint_rightInversions_minimalCosetRep_parabolic`,
  `CoxeterSystem.conj_leftInversions_minimalCosetRep_inter_parabolic`.
* `\label{eq2}`: `CoxeterSystem.disjoint_leftInversions_minimalCosetRep_rightParabolicPart`,
  `CoxeterSystem.leftInversions_eq_union_minimalCosetRep_rightParabolicPart`.
* `\label{eq3}`: `CoxeterSystem.leftInversions_minimalCosetRep_eq_sdiff_rightParabolicPart`,
  `CoxeterSystem.leftInversions_minimalCosetRep_eq_sdiff_conj_minimalCosetRep`,
  `CoxeterSystem.leftInversions_minimalCosetRep`,
  `CoxeterSystem.conj_simple_mem_leftInversions_minimalCosetRep_iff_notMem`.

## Formalization Notes

None.
-/

public section

namespace CoxeterSystem

/-! ### Simple right and left descent sets -/

section Descents

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The set of simple right descents of `w`: generator indices `s : B` satisfying
`cs.IsRightDescent w s`, i.e. `cs.length (w * cs.simple s) < cs.length w`. -/
def rightDescents (w : W) : Set B := {s : B | cs.IsRightDescent w s}

/-- The set of simple left descents of `w`: generator indices `s : B` satisfying
`cs.IsLeftDescent w s`, i.e. `cs.length (cs.simple s * w) < cs.length w`. -/
def leftDescents (w : W) : Set B := {s : B | cs.IsLeftDescent w s}

/-- Definitional unfolding of `CoxeterSystem.rightDescents`. -/
theorem rightDescents_def (w : W) : cs.rightDescents w = {s : B | cs.IsRightDescent w s} := (rfl)

/-- Definitional unfolding of `CoxeterSystem.leftDescents`. -/
theorem leftDescents_def (w : W) : cs.leftDescents w = {s : B | cs.IsLeftDescent w s} := (rfl)

@[simp, grind =]
theorem mem_rightDescents {w : W} {s : B} :
    s ∈ cs.rightDescents w ↔ cs.IsRightDescent w s := Iff.rfl

@[simp, grind =]
theorem mem_leftDescents {w : W} {s : B} :
    s ∈ cs.leftDescents w ↔ cs.IsLeftDescent w s := Iff.rfl

/-- Every simple right descent of `w` belongs to the parabolic support `cs.support w`. -/
theorem rightDescents_subset_support (w : W) : cs.rightDescents w ⊆ cs.support w :=
  fun _ hs ↦ cs.mem_support_of_isRightDescent hs

/-- Every simple left descent of `w` belongs to the parabolic support `cs.support w`. -/
theorem leftDescents_subset_support (w : W) : cs.leftDescents w ⊆ cs.support w :=
  fun _ hs ↦ cs.mem_support_of_isLeftDescent hs

/-- Every element of a Coxeter group has finitely many simple right descents. -/
theorem finite_rightDescents (w : W) : (cs.rightDescents w).Finite :=
  (cs.finite_support w).subset (cs.rightDescents_subset_support w)

/-- Every element of a Coxeter group has finitely many simple left descents. -/
theorem finite_leftDescents (w : W) : (cs.leftDescents w).Finite :=
  (cs.finite_support w).subset (cs.leftDescents_subset_support w)

/-- The identity element `1` has no simple right descents. -/
@[simp]
theorem rightDescents_one : cs.rightDescents 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun s ↦ cs.not_isRightDescent_one s

/-- The identity element `1` has no simple left descents. -/
@[simp]
theorem leftDescents_one : cs.leftDescents 1 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun s ↦ cs.not_isLeftDescent_one s

/-- An element has empty simple right descent set if and only if it equals `1`. -/
theorem rightDescents_eq_empty_iff {w : W} : cs.rightDescents w = ∅ ↔ w = 1 := by
  refine ⟨fun h ↦ by_contra fun hw ↦ ?_, fun h ↦ h ▸ cs.rightDescents_one⟩
  obtain ⟨s, hs⟩ := cs.exists_rightDescent_of_ne_one hw
  exact Set.eq_empty_iff_forall_notMem.mp h s hs

/-- An element has empty simple left descent set if and only if it equals `1`. -/
theorem leftDescents_eq_empty_iff {w : W} : cs.leftDescents w = ∅ ↔ w = 1 := by
  refine ⟨fun h ↦ by_contra fun hw ↦ ?_, fun h ↦ h ▸ cs.leftDescents_one⟩
  obtain ⟨s, hs⟩ := cs.exists_leftDescent_of_ne_one hw
  exact Set.eq_empty_iff_forall_notMem.mp h s hs

/-- An element has a nonempty simple right descent set if and only if it is distinct from `1`. -/
theorem rightDescents_nonempty_iff {w : W} : (cs.rightDescents w).Nonempty ↔ w ≠ 1 := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, cs.rightDescents_eq_empty_iff]

/-- An element has a nonempty simple left descent set if and only if it is distinct from `1`. -/
theorem leftDescents_nonempty_iff {w : W} : (cs.leftDescents w).Nonempty ↔ w ≠ 1 := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, cs.leftDescents_eq_empty_iff]

/-- Group inversion exchanges simple right descents with simple left descents. -/
@[simp]
theorem rightDescents_inv (w : W) : cs.rightDescents w⁻¹ = cs.leftDescents w := by
  ext s
  exact cs.isRightDescent_inv_iff

/-- Group inversion exchanges simple left descents with simple right descents. -/
@[simp]
theorem leftDescents_inv (w : W) : cs.leftDescents w⁻¹ = cs.rightDescents w := by
  ext s
  exact cs.isLeftDescent_inv_iff

/-- The unique simple right descent of a simple reflection `cs.simple s` is `s`. -/
@[simp]
theorem rightDescents_simple (s : B) : cs.rightDescents (cs.simple s) = {s} := by
  ext i
  rw [cs.mem_rightDescents, Set.mem_singleton_iff, cs.isRightDescent_iff, cs.length_simple]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : cs.simple s * cs.simple i = 1 := cs.length_eq_zero_iff.mp (by omega)
    exact (cs.simple_injective ((mul_eq_one_iff_eq_inv.mp hmul).trans (cs.inv_simple i))).symm
  · subst h
    simp

/-- The unique simple left descent of a simple reflection `cs.simple s` is `s`. -/
@[simp]
theorem leftDescents_simple (s : B) : cs.leftDescents (cs.simple s) = {s} := by
  have h := cs.rightDescents_inv (cs.simple s)
  rwa [cs.inv_simple, cs.rightDescents_simple, eq_comm] at h

/-- An element `w` is a minimal left coset representative modulo `J` if and only if `J` is disjoint
from `cs.rightDescents w`. -/
theorem isMinimalCosetRep_iff_disjoint_rightDescents {J : Set B} {w : W} :
    cs.IsMinimalCosetRep J w ↔ Disjoint J (cs.rightDescents w) := by
  rw [cs.isMinimalCosetRep_iff, Set.disjoint_left]
  rfl

/-- An element `w` is a minimal left coset representative modulo `J` if and only if
`J ⊆ (cs.rightDescents w)ᶜ`. -/
theorem isMinimalCosetRep_iff_subset_compl_rightDescents {J : Set B} {w : W} :
    cs.IsMinimalCosetRep J w ↔ J ⊆ (cs.rightDescents w)ᶜ :=
  cs.isMinimalCosetRep_iff

/-- Every element `w` is a minimal left coset representative for `(cs.rightDescents w)ᶜ`. -/
theorem isMinimalCosetRep_compl_rightDescents (w : W) :
    cs.IsMinimalCosetRep (cs.rightDescents w)ᶜ w :=
  cs.isMinimalCosetRep_iff.mpr fun _ hs ↦ hs

/-- The minimal coset representative of `w` modulo `(cs.rightDescents w)ᶜ` is `w` itself. -/
@[simp]
theorem minimalCosetRep_compl_rightDescents (w : W) :
    cs.minimalCosetRep (cs.rightDescents w)ᶜ w = w :=
  (cs.isMinimalCosetRep_compl_rightDescents w).minimalCosetRep_eq cs

/-- Conjugating `cs.simple s` by `w` yields a left reflection inversion of `w` if and only if `s`
is a simple right descent of `w`. -/
@[simp]
theorem isLeftInversion_conj_simple_iff {w : W} {s : B} :
    cs.IsLeftInversion w (w * cs.simple s * w⁻¹) ↔ cs.IsRightDescent w s := by
  refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hs ↦ ⟨(cs.isReflection_simple s).conj w, ?_⟩⟩
  · rwa [mul_assoc, inv_mul_cancel, mul_one] at hlt
  · rw [mul_assoc, inv_mul_cancel, mul_one]
    exact hs

/-- For any `w : W` and `s : B`, the reflection `w * cs.simple s * w⁻¹` lies in
`cs.leftInversions w` if and only if `s ∈ cs.rightDescents w`. -/
theorem conj_simple_mem_leftInversions_iff {w : W} {s : B} :
    w * cs.simple s * w⁻¹ ∈ cs.leftInversions w ↔ s ∈ cs.rightDescents w := by
  rw [cs.mem_leftInversions, cs.isLeftInversion_conj_simple_iff, cs.mem_rightDescents]

/-- A simple reflection `cs.simple s` lies in `cs.leftInversions w` if and only if
`s ∈ cs.leftDescents w`. -/
theorem simple_mem_leftInversions_iff {w : W} {s : B} :
    cs.simple s ∈ cs.leftInversions w ↔ s ∈ cs.leftDescents w := by
  rw [cs.mem_leftInversions, cs.isLeftInversion_simple_iff_isLeftDescent, cs.mem_leftDescents]

/-- A simple reflection `cs.simple s` lies in `cs.rightInversions w` if and only if
`s ∈ cs.rightDescents w`. -/
theorem simple_mem_rightInversions_iff {w : W} {s : B} :
    cs.simple s ∈ cs.rightInversions w ↔ s ∈ cs.rightDescents w := by
  rw [cs.mem_rightInversions, cs.isRightInversion_simple_iff_isRightDescent, cs.mem_rightDescents]

/-- The simple right descent set of the right parabolic part `w_J` equals
`cs.rightDescents w ∩ J`. -/
theorem rightDescents_rightParabolicPart (J : Set B) (w : W) :
    cs.rightDescents (cs.rightParabolicPart J w) = cs.rightDescents w ∩ J := by
  ext j
  simp only [cs.mem_rightDescents, Set.mem_inter_iff]
  refine ⟨fun hj ↦ ?_, fun ⟨hjw, hjJ⟩ ↦ ?_⟩
  · have hjJ : j ∈ J :=
      ((cs.support_rightParabolicPart_subset J w) (cs.mem_support_of_isRightDescent hj)).2
    have hiff := cs.isRightDescent_minimalCosetRep_iff_of_subset (Set.empty_subset J) w hjJ
    rw [cs.minimalCosetRep_empty, cs.minimalCosetRep_empty] at hiff
    exact ⟨hiff.mpr hj, hjJ⟩
  · have hiff := cs.isRightDescent_minimalCosetRep_iff_of_subset (Set.empty_subset J) w hjJ
    rw [cs.minimalCosetRep_empty, cs.minimalCosetRep_empty] at hiff
    exact hiff.mp hjw

end Descents

/-! ### Parabolic projection absorption and maximal parabolic projections -/

section MaxParabolicProj

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- An element has trivial minimal coset representative modulo `J` if and only if it belongs to
`cs.parabolic J`. -/
theorem minimalCosetRep_eq_one_iff {J : Set B} {w : W} :
    cs.minimalCosetRep J w = 1 ↔ w ∈ cs.parabolic J := by
  refine ⟨fun h ↦ ?_, cs.minimalCosetRep_eq_one_of_mem⟩
  have hmul := cs.minimalCosetRep_mul_rightParabolicPart J w
  rw [h, one_mul] at hmul
  exact hmul ▸ cs.rightParabolicPart_mem J w

/-- Parabolic projection absorption: for `I ⊆ J`, projecting onto minimal coset representatives
modulo `I` and then modulo `J` coincides with projecting directly modulo `J`. -/
theorem minimalCosetRep_minimalCosetRep_of_subset {I J : Set B} (hIJ : I ⊆ J) (w : W) :
    cs.minimalCosetRep J (cs.minimalCosetRep I w) = cs.minimalCosetRep J w := by
  rw [cs.minimalCosetRep_eq_mul_of_subset hIJ w]
  exact cs.minimalCosetRep_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_minimalCosetRep J w)
    (cs.minimalCosetRep_mem_parabolic_of_subset hIJ (cs.rightParabolicPart_mem J w))

/-- When `I ⊆ J`, the minimal coset representative modulo `J` precedes the minimal coset
representative modulo `I` in the right weak order. -/
theorem minimalCosetRep_rightWeakLE_minimalCosetRep_of_subset {I J : Set B} (hIJ : I ⊆ J) (w : W) :
    cs.RightWeakLE (cs.minimalCosetRep J w) (cs.minimalCosetRep I w) := by
  rw [← cs.minimalCosetRep_minimalCosetRep_of_subset hIJ w]
  exact cs.minimalCosetRep_rightWeakLE J (cs.minimalCosetRep I w)

/-- The maximal parabolic projection `P^{(s)}(w) = w^{S \setminus \{s\}}`: the minimal left coset
representative of `w` modulo the maximal standard parabolic subgroup `cs.parabolic {s}ᶜ`. -/
noncomputable def maxParabolicProj (s : B) (w : W) : W :=
  cs.minimalCosetRep {s}ᶜ w

/-- Definitional unfolding of `CoxeterSystem.maxParabolicProj`. -/
theorem maxParabolicProj_def (s : B) (w : W) :
    cs.maxParabolicProj s w = cs.minimalCosetRep {s}ᶜ w := (rfl)

/-- The maximal parabolic projection fixes the identity element `1`. -/
@[simp]
theorem maxParabolicProj_one (s : B) : cs.maxParabolicProj s 1 = 1 :=
  cs.minimalCosetRep_one {s}ᶜ

/-- The maximal parabolic projection `cs.maxParabolicProj s` is idempotent. -/
@[simp]
theorem maxParabolicProj_idem (s : B) (w : W) :
    cs.maxParabolicProj s (cs.maxParabolicProj s w) = cs.maxParabolicProj s w :=
  cs.minimalCosetRep_minimalCosetRep {s}ᶜ w

/-- Every image `cs.maxParabolicProj s w` is a minimal left coset representative modulo `{s}ᶜ`. -/
theorem isMinimalCosetRep_maxParabolicProj (s : B) (w : W) :
    cs.IsMinimalCosetRep {s}ᶜ (cs.maxParabolicProj s w) :=
  cs.isMinimalCosetRep_minimalCosetRep {s}ᶜ w

/-- Every element lies above its maximal parabolic projection `cs.maxParabolicProj s w` in the
Bruhat order. -/
theorem maxParabolicProj_bruhatLE (s : B) (w : W) :
    cs.BruhatLE (cs.maxParabolicProj s w) w :=
  cs.minimalCosetRep_bruhatLE {s}ᶜ w

variable {cs} in
/-- The maximal parabolic projection `cs.maxParabolicProj s` is monotone with respect to the Bruhat
order. -/
theorem BruhatLE.maxParabolicProj (s : B) {u v : W} (h : cs.BruhatLE u v) :
    cs.BruhatLE (cs.maxParabolicProj s u) (cs.maxParabolicProj s v) :=
  h.minimalCosetRep {s}ᶜ

/-- Every element lies above its maximal parabolic projection `cs.maxParabolicProj s w` in the
right weak order. -/
theorem maxParabolicProj_rightWeakLE (s : B) (w : W) :
    cs.RightWeakLE (cs.maxParabolicProj s w) w :=
  cs.minimalCosetRep_rightWeakLE {s}ᶜ w

/-- The maximal parabolic projection `cs.maxParabolicProj s w` equals `1` if and only if `w` lies
in the maximal standard parabolic subgroup `cs.parabolic {s}ᶜ`. -/
theorem maxParabolicProj_eq_one_iff {s : B} {w : W} :
    cs.maxParabolicProj s w = 1 ↔ w ∈ cs.parabolic {s}ᶜ :=
  cs.minimalCosetRep_eq_one_iff

/-- Whenever `s ∉ J`, `cs.maxParabolicProj s` absorbs `cs.minimalCosetRep J`. -/
theorem maxParabolicProj_minimalCosetRep_of_notMem {J : Set B} {s : B} (hs : s ∉ J) (w : W) :
    cs.maxParabolicProj s (cs.minimalCosetRep J w) = cs.maxParabolicProj s w := by
  have hsub : J ⊆ {s}ᶜ := fun x hx hxs ↦ hs (by rwa [Set.mem_singleton_iff.mp hxs] at hx)
  exact cs.minimalCosetRep_minimalCosetRep_of_subset hsub w

/-- Any simple right descent of `cs.maxParabolicProj s w` must equal `s`. -/
theorem rightDescents_maxParabolicProj_subset (s : B) (w : W) :
    cs.rightDescents (cs.maxParabolicProj s w) ⊆ {s} := by
  intro r hr
  by_contra hrs
  exact cs.isMinimalCosetRep_iff.mp (cs.isMinimalCosetRep_maxParabolicProj s w) r hrs hr

end MaxParabolicProj

/-! ### Deodhar's Bruhat-splitting theorem and maximal-quotient Bruhat characterization -/

section DeodharSplitting

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every simple left descent of `cs.minimalCosetRep J w` is also a simple left descent of `w`. -/
theorem isLeftDescent_of_isLeftDescent_minimalCosetRep {J : Set B} {w : W} {i : B}
    (h : cs.IsLeftDescent (cs.minimalCosetRep J w) i) : cs.IsLeftDescent w i :=
  cs.simple_rightWeakLE_iff_isLeftDescent.mp <|
    (cs.simple_rightWeakLE_iff_isLeftDescent.mpr h).trans (cs.minimalCosetRep_rightWeakLE J w)

/-- Left multiplication by a simple reflection commutes with coset equivalence on the right:
`cs.minimalCosetRep J (cs.simple i * w)` depends on `w` only through `cs.minimalCosetRep J w`. -/
theorem minimalCosetRep_simple_mul_eq (J : Set B) (w : W) (i : B) :
    cs.minimalCosetRep J (cs.simple i * w) =
      cs.minimalCosetRep J (cs.simple i * cs.minimalCosetRep J w) := by
  refine cs.minimalCosetRep_eq_minimalCosetRep_iff.mpr ?_
  have hcancel : (cs.simple i * w)⁻¹ * (cs.simple i * cs.minimalCosetRep J w) =
      w⁻¹ * cs.minimalCosetRep J w := by
    rw [mul_inv_rev, cs.inv_simple, mul_assoc, cs.simple_mul_simple_cancel_left]
  rw [hcancel]
  exact cs.inv_mul_minimalCosetRep_mem J w

/-- Deodhar's left-descent formula (shortening case): if `i` is a simple left descent of
`cs.minimalCosetRep J w`, then
`cs.minimalCosetRep J (cs.simple i * w) = cs.simple i * cs.minimalCosetRep J w`. -/
theorem minimalCosetRep_simple_mul_of_isLeftDescent {J : Set B} {w : W} {i : B}
    (hi : cs.IsLeftDescent (cs.minimalCosetRep J w) i) :
    cs.minimalCosetRep J (cs.simple i * w) = cs.simple i * cs.minimalCosetRep J w := by
  rw [cs.minimalCosetRep_simple_mul_eq]
  exact ((cs.isMinimalCosetRep_minimalCosetRep J w).simple_mul_of_isLeftDescent cs
    hi).minimalCosetRep_eq cs

/-- Deodhar's left-descent formula (coset-stabilizing case): if `i` is a simple left descent of `w`
but not of `cs.minimalCosetRep J w`, then
`cs.minimalCosetRep J (cs.simple i * w) = cs.minimalCosetRep J w`. -/
theorem minimalCosetRep_simple_mul_of_not_isLeftDescent {J : Set B} {w : W} {i : B}
    (hw : cs.IsLeftDescent w i) (hi : ¬ cs.IsLeftDescent (cs.minimalCosetRep J w) i) :
    cs.minimalCosetRep J (cs.simple i * w) = cs.minimalCosetRep J w := by
  have hu : cs.IsMinimalCosetRep J (cs.minimalCosetRep J w) :=
    cs.isMinimalCosetRep_minimalCosetRep J w
  rw [cs.minimalCosetRep_simple_mul_eq]
  rcases hu.simple_mul_or_exists_eq_mul_simple cs i with hmin | ⟨j, hj, heq⟩
  · exfalso
    have hprod : cs.simple i * w =
        (cs.simple i * cs.minimalCosetRep J w) * cs.rightParabolicPart J w := by
      rw [mul_assoc, cs.minimalCosetRep_mul_rightParabolicPart]
    have hadd := cs.length_mul_of_isMinimalCosetRep hmin (cs.rightParabolicPart_mem J w)
    rw [← hprod, cs.not_isLeftDescent_iff.mp hi] at hadd
    have hwlen := cs.isLeftDescent_iff.mp hw
    have hdecomp := cs.length_minimalCosetRep_add_length_rightParabolicPart J w
    omega
  · rw [heq]
    exact cs.minimalCosetRep_mul_of_isMinimalCosetRep hu (cs.simple_mem_parabolic hj)

variable {cs} in
/-- When `i` is a simple left descent of both `u` and `v`, Bruhat comparison of their minimal coset
representatives modulo `J` is preserved upon left-multiplying both `u` and `v` by `cs.simple i`. -/
theorem BruhatLE.minimalCosetRep_simple_mul_of_isLeftDescent {J : Set B} {u v : W} {i : B}
    (h : cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J v))
    (hu : cs.IsLeftDescent u i) (hv : cs.IsLeftDescent v i) :
    cs.BruhatLE (cs.minimalCosetRep J (cs.simple i * u))
      (cs.minimalCosetRep J (cs.simple i * v)) := by
  by_cases huJ : cs.IsLeftDescent (cs.minimalCosetRep J u) i
  · rw [cs.minimalCosetRep_simple_mul_of_isLeftDescent huJ]
    by_cases hvJ : cs.IsLeftDescent (cs.minimalCosetRep J v) i
    · rw [cs.minimalCosetRep_simple_mul_of_isLeftDescent hvJ]
      exact h.simple_mul_simple_mul_of_isLeftDescent huJ
    · rw [cs.minimalCosetRep_simple_mul_of_not_isLeftDescent hv hvJ]
      exact ((cs.bruhatLE_refl (cs.minimalCosetRep J u)).simple_mul_of_isLeftDescent i huJ).trans h
  · rw [cs.minimalCosetRep_simple_mul_of_not_isLeftDescent hu huJ]
    by_cases hvJ : cs.IsLeftDescent (cs.minimalCosetRep J v) i
    · rw [cs.minimalCosetRep_simple_mul_of_isLeftDescent hvJ]
      exact h.bruhatLE_simple_mul huJ
    · rw [cs.minimalCosetRep_simple_mul_of_not_isLeftDescent hv hvJ]
      exact h

variable {cs} in
/-- When `i` is a simple left descent of `v` but not of `u`, Bruhat comparison of their minimal
coset representatives modulo `J` descends to `u` and `cs.simple i * v`. -/
theorem BruhatLE.minimalCosetRep_simple_mul_of_not_isLeftDescent {J : Set B} {u v : W} {i : B}
    (h : cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J v))
    (hu : ¬ cs.IsLeftDescent u i) (hv : cs.IsLeftDescent v i) :
    cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J (cs.simple i * v)) := by
  have huJ : ¬ cs.IsLeftDescent (cs.minimalCosetRep J u) i :=
    fun hdesc ↦ hu (cs.isLeftDescent_of_isLeftDescent_minimalCosetRep hdesc)
  by_cases hvJ : cs.IsLeftDescent (cs.minimalCosetRep J v) i
  · rw [cs.minimalCosetRep_simple_mul_of_isLeftDescent hvJ]
    exact h.bruhatLE_simple_mul huJ
  · rw [cs.minimalCosetRep_simple_mul_of_not_isLeftDescent hv hvJ]
    exact h

/-- Deodhar's Bruhat-splitting theorem on minimal coset representatives: for elements `u` and `v`
that are minimal modulo `I ∩ J`, `cs.BruhatLE u v` holds if and only if both
`cs.BruhatLE (cs.minimalCosetRep I u) (cs.minimalCosetRep I v)` and
`cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J v)` hold. -/
theorem IsMinimalCosetRep.bruhatLE_iff_minimalCosetRep_inter {I J : Set B} {u v : W}
    (hu : cs.IsMinimalCosetRep (I ∩ J) u) (hv : cs.IsMinimalCosetRep (I ∩ J) v) :
    cs.BruhatLE u v ↔
      cs.BruhatLE (cs.minimalCosetRep I u) (cs.minimalCosetRep I v) ∧
        cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J v) := by
  refine ⟨fun h ↦ ⟨h.minimalCosetRep I, h.minimalCosetRep J⟩, ?_⟩
  suffices ∀ n : ℕ, ∀ u v : W, cs.length v = n →
      cs.IsMinimalCosetRep (I ∩ J) u → cs.IsMinimalCosetRep (I ∩ J) v →
      cs.BruhatLE (cs.minimalCosetRep I u) (cs.minimalCosetRep I v) →
      cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J v) →
      cs.BruhatLE u v by
    exact fun ⟨hI, hJ⟩ ↦ this (cs.length v) u v rfl hu hv hI hJ
  intro n
  induction n with
  | zero =>
    intro u v hlen hu hv hI hJ
    obtain rfl : v = 1 := cs.length_eq_zero_iff.mp hlen
    rw [cs.minimalCosetRep_one, cs.bruhatLE_one_iff, cs.minimalCosetRep_eq_one_iff] at hI hJ
    have huIJ : u ∈ cs.parabolic (I ∩ J) := by
      rw [cs.parabolic_inf]
      exact ⟨hI, hJ⟩
    have hu1 : u = 1 := by
      rw [← hu.minimalCosetRep_eq cs]
      exact cs.minimalCosetRep_eq_one_of_mem huIJ
    exact hu1 ▸ cs.bruhatLE_refl 1
  | succ n ih =>
    intro u v hlen hu hv hI hJ
    have hv1 : v ≠ 1 := fun h1 ↦ by simp [h1] at hlen
    obtain ⟨i, hiv⟩ := cs.exists_leftDescent_of_ne_one hv1
    have hv'_len : cs.length (cs.simple i * v) = n := by
      have := cs.isLeftDescent_iff.mp hiv
      omega
    have hv'_min : cs.IsMinimalCosetRep (I ∩ J) (cs.simple i * v) :=
      hv.simple_mul_of_isLeftDescent cs hiv
    by_cases hiu : cs.IsLeftDescent u i
    · have hu'_min : cs.IsMinimalCosetRep (I ∩ J) (cs.simple i * u) :=
        hu.simple_mul_of_isLeftDescent cs hiu
      have hle := ih (cs.simple i * u) (cs.simple i * v) hv'_len hu'_min hv'_min
        (hI.minimalCosetRep_simple_mul_of_isLeftDescent hiu hiv)
        (hJ.minimalCosetRep_simple_mul_of_isLeftDescent hiu hiv)
      have hnot : ¬ cs.IsLeftDescent (cs.simple i * v) i :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hiv
      simpa [cs.simple_mul_simple_cancel_left] using hle.simple_mul_of_not_isLeftDescent i hnot
    · have hle := ih u (cs.simple i * v) hv'_len hu hv'_min
        (hI.minimalCosetRep_simple_mul_of_not_isLeftDescent hiu hiv)
        (hJ.minimalCosetRep_simple_mul_of_not_isLeftDescent hiu hiv)
      simpa [cs.simple_mul_simple_cancel_left] using hle.bruhatLE_simple_mul hiu

/-- Deodhar's Bruhat-splitting theorem: for arbitrary subsets `I, J : Set B` and elements
`u, v : W`, the minimal coset representatives modulo `I ∩ J` are related in the Bruhat order if and
only if the minimal coset representatives modulo `I` and modulo `J` are both related in the Bruhat
order. -/
theorem bruhatLE_minimalCosetRep_inter_iff (I J : Set B) (u v : W) :
    cs.BruhatLE (cs.minimalCosetRep (I ∩ J) u) (cs.minimalCosetRep (I ∩ J) v) ↔
      cs.BruhatLE (cs.minimalCosetRep I u) (cs.minimalCosetRep I v) ∧
        cs.BruhatLE (cs.minimalCosetRep J u) (cs.minimalCosetRep J v) := by
  rw [(cs.isMinimalCosetRep_minimalCosetRep (I ∩ J) u).bruhatLE_iff_minimalCosetRep_inter cs
    (cs.isMinimalCosetRep_minimalCosetRep (I ∩ J) v),
    cs.minimalCosetRep_minimalCosetRep_of_subset Set.inter_subset_left,
    cs.minimalCosetRep_minimalCosetRep_of_subset Set.inter_subset_left,
    cs.minimalCosetRep_minimalCosetRep_of_subset Set.inter_subset_right,
    cs.minimalCosetRep_minimalCosetRep_of_subset Set.inter_subset_right]

/-- Finite-family Deodhar Bruhat-splitting theorem: for any finite index set `A` and family
`f : α → Set B`, Bruhat order modulo `⋂ a ∈ A, f a` is equivalent to Bruhat order modulo `f a` for
every `a ∈ A`. -/
theorem bruhatLE_minimalCosetRep_biInter_iff {α : Type*} {A : Set α} (hA : A.Finite)
    (f : α → Set B) (u v : W) :
    cs.BruhatLE (cs.minimalCosetRep (⋂ a ∈ A, f a) u) (cs.minimalCosetRep (⋂ a ∈ A, f a) v) ↔
      ∀ a ∈ A, cs.BruhatLE (cs.minimalCosetRep (f a) u) (cs.minimalCosetRep (f a) v) := by
  induction A, hA using Set.Finite.induction_on with
  | empty =>
    simp [cs.minimalCosetRep_univ, cs.bruhatLE_refl]
  | @insert a₀ A ha₀ _ ih =>
    rw [Set.biInter_insert, cs.bruhatLE_minimalCosetRep_inter_iff, ih, Set.forall_mem_insert]

/-- An element `u` precedes `v` in the Bruhat order if and only if `u` precedes the minimal coset
representative of `v` modulo `(cs.rightDescents u)ᶜ`. -/
theorem bruhatLE_minimalCosetRep_compl_rightDescents_iff (u v : W) :
    cs.BruhatLE u (cs.minimalCosetRep (cs.rightDescents u)ᶜ v) ↔ cs.BruhatLE u v := by
  refine ⟨fun h ↦ h.trans (cs.minimalCosetRep_bruhatLE (cs.rightDescents u)ᶜ v), fun h ↦ ?_⟩
  have hmin := h.minimalCosetRep (cs.rightDescents u)ᶜ
  rwa [cs.minimalCosetRep_compl_rightDescents] at hmin

/-- Maximal-quotient characterization of Bruhat order: `u` precedes `v` in the Bruhat order if and
only if `cs.maxParabolicProj s u` precedes `cs.maxParabolicProj s v` for every simple right descent
`s ∈ cs.rightDescents u`. -/
theorem bruhatLE_iff_forall_maxParabolicProj (u v : W) :
    cs.BruhatLE u v ↔
      ∀ s ∈ cs.rightDescents u,
        cs.BruhatLE (cs.maxParabolicProj s u) (cs.maxParabolicProj s v) := by
  have hcompl : (⋂ s ∈ cs.rightDescents u, ({s}ᶜ : Set B)) = (cs.rightDescents u)ᶜ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, cs.mem_rightDescents]
    exact ⟨fun H hx ↦ H x hx rfl, fun hx s hs hxs ↦ hx (hxs ▸ hs)⟩
  have hsplit := cs.bruhatLE_minimalCosetRep_biInter_iff (cs.finite_rightDescents u)
    (fun s : B ↦ ({s}ᶜ : Set B)) u v
  rw [hcompl, cs.minimalCosetRep_compl_rightDescents,
    cs.bruhatLE_minimalCosetRep_compl_rightDescents_iff] at hsplit
  exact hsplit

end DeodharSplitting

/-! ### Parabolic reflection-inversion decompositions -/

section ParabolicInversions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma conj_injective (w : W) : Function.Injective (fun x : W ↦ w * x * w⁻¹) := by
  intro x y h
  simpa [mul_assoc] using congrArg (fun z ↦ w⁻¹ * z * w) h

/-- The right reflection inversions of `v` are obtained from the left reflection inversions of `v`
by conjugation `t ↦ v⁻¹ * t * v`. -/
theorem rightInversions_eq_conj_leftInversions (v : W) :
    cs.rightInversions v = (fun t ↦ v⁻¹ * t * v) '' cs.leftInversions v := by
  have h := cs.leftInversions_mul v⁻¹ v
  rw [inv_mul_cancel, cs.leftInversions_one, inv_inv, cs.leftInversions_inv] at h
  exact symmDiff_eq_bot.mp h.symm

/-- The left reflection inversions of `v` are obtained from the right reflection inversions of `v`
by conjugation `t ↦ v * t * v⁻¹`. -/
theorem leftInversions_eq_conj_rightInversions (v : W) :
    cs.leftInversions v = (fun t ↦ v * t * v⁻¹) '' cs.rightInversions v := by
  have h := cs.rightInversions_eq_conj_leftInversions v⁻¹
  rw [cs.rightInversions_eq_leftInversions_inv, inv_inv, cs.leftInversions_inv] at h
  exact h

/-- A minimal left coset representative modulo `J` has no right reflection inversions inside
`cs.parabolic J`. -/
theorem IsMinimalCosetRep.disjoint_rightInversions_parabolic {J : Set B} {u : W}
    (hu : cs.IsMinimalCosetRep J u) :
    Disjoint (cs.rightInversions u) (cs.parabolic J : Set W) := by
  rw [Set.disjoint_left]
  intro t htR htJ
  have hlt : cs.length (u * t) < cs.length u := (cs.mem_rightInversions.mp htR).2
  have hadd := cs.length_mul_of_isMinimalCosetRep hu htJ
  omega

/-- For any `J : Set B` and `v : W`, the right reflection inversions of `cs.minimalCosetRep J v` are
disjoint from `cs.parabolic J`. -/
theorem disjoint_rightInversions_minimalCosetRep_parabolic (J : Set B) (v : W) :
    Disjoint (cs.rightInversions (cs.minimalCosetRep J v)) (cs.parabolic J : Set W) :=
  (cs.isMinimalCosetRep_minimalCosetRep J v).disjoint_rightInversions_parabolic cs

/-- Set-intersection form of the disjointness between `cs.rightInversions (cs.minimalCosetRep J v)`
and `cs.parabolic J`. -/
theorem rightInversions_minimalCosetRep_inter_parabolic (J : Set B) (v : W) :
    cs.rightInversions (cs.minimalCosetRep J v) ∩ (cs.parabolic J : Set W) = ∅ :=
  (cs.disjoint_rightInversions_minimalCosetRep_parabolic J v).inter_eq

/-- Conjugating `cs.leftInversions (cs.minimalCosetRep J v)` by `(cs.minimalCosetRep J v)⁻¹` yields
a set disjoint from `cs.parabolic J`. -/
theorem disjoint_conj_leftInversions_minimalCosetRep_parabolic (J : Set B) (v : W) :
    Disjoint ((fun t ↦ (cs.minimalCosetRep J v)⁻¹ * t * cs.minimalCosetRep J v) ''
      cs.leftInversions (cs.minimalCosetRep J v)) (cs.parabolic J : Set W) := by
  rw [← cs.rightInversions_eq_conj_leftInversions]
  exact cs.disjoint_rightInversions_minimalCosetRep_parabolic J v

/-- Set-intersection form of the disjointness between `(v^J)⁻¹ T_L(v^J) v^J` and
`cs.parabolic J`. -/
theorem conj_leftInversions_minimalCosetRep_inter_parabolic (J : Set B) (v : W) :
    ((fun t ↦ (cs.minimalCosetRep J v)⁻¹ * t * cs.minimalCosetRep J v) ''
      cs.leftInversions (cs.minimalCosetRep J v)) ∩ (cs.parabolic J : Set W) = ∅ :=
  (cs.disjoint_conj_leftInversions_minimalCosetRep_parabolic J v).inter_eq

/-- Along the parabolic factorization `v = v^J * v_J`, `cs.leftInversions v^J` is disjoint from the
`v^J`-conjugate of `cs.leftInversions v_J`. -/
theorem disjoint_leftInversions_minimalCosetRep_rightParabolicPart (J : Set B) (v : W) :
    Disjoint (cs.leftInversions (cs.minimalCosetRep J v))
      ((fun t ↦ cs.minimalCosetRep J v * t * (cs.minimalCosetRep J v)⁻¹) ''
        cs.leftInversions (cs.rightParabolicPart J v)) := by
  rw [cs.rightParabolicPart_def]
  exact cs.disjoint_leftInversions_of_rightWeakLE (cs.minimalCosetRep_rightWeakLE J v)

/-- Parabolic decomposition of left reflection inversions: for every `J : Set B` and `v : W`,
`cs.leftInversions v` is the disjoint union of `cs.leftInversions (cs.minimalCosetRep J v)` and the
`cs.minimalCosetRep J v`-conjugate of `cs.leftInversions (cs.rightParabolicPart J v)`. -/
theorem leftInversions_eq_union_minimalCosetRep_rightParabolicPart (J : Set B) (v : W) :
    cs.leftInversions v =
      cs.leftInversions (cs.minimalCosetRep J v) ∪
        (fun t ↦ cs.minimalCosetRep J v * t * (cs.minimalCosetRep J v)⁻¹) ''
          cs.leftInversions (cs.rightParabolicPart J v) := by
  rw [cs.rightParabolicPart_def]
  exact cs.leftInversions_eq_union_of_rightWeakLE (cs.minimalCosetRep_rightWeakLE J v)

/-- First set-difference formula for `cs.leftInversions (cs.minimalCosetRep J v)` by removing the
`v^J`-conjugate of `cs.leftInversions (cs.rightParabolicPart J v)` from `cs.leftInversions v`. -/
theorem leftInversions_minimalCosetRep_eq_sdiff_rightParabolicPart (J : Set B) (v : W) :
    cs.leftInversions (cs.minimalCosetRep J v) =
      cs.leftInversions v \
        ((fun t ↦ cs.minimalCosetRep J v * t * (cs.minimalCosetRep J v)⁻¹) ''
          cs.leftInversions (cs.rightParabolicPart J v)) := by
  rw [cs.leftInversions_eq_union_minimalCosetRep_rightParabolicPart J v, Set.union_sdiff_right,
    (cs.disjoint_leftInversions_minimalCosetRep_rightParabolicPart J v).sdiff_eq_left]

/-- Second set-difference formula for `cs.leftInversions (cs.minimalCosetRep J v)` by removing the
`v^J`-conjugate of the standard parabolic subgroup `cs.parabolic J` from `cs.leftInversions v`. -/
theorem leftInversions_minimalCosetRep_eq_sdiff_conj_minimalCosetRep (J : Set B) (v : W) :
    cs.leftInversions (cs.minimalCosetRep J v) =
      cs.leftInversions v \
        ((fun x ↦ cs.minimalCosetRep J v * x * (cs.minimalCosetRep J v)⁻¹) ''
          (cs.parabolic J : Set W)) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro t ht
    refine ⟨cs.rightWeakLE_iff_leftInversions_subset.mp (cs.minimalCosetRep_rightWeakLE J v) ht, ?_⟩
    rintro ⟨x, hxJ, rfl⟩
    refine (cs.disjoint_conj_leftInversions_minimalCosetRep_parabolic J v).le_bot ⟨?_, hxJ⟩
    exact ⟨cs.minimalCosetRep J v * x * (cs.minimalCosetRep J v)⁻¹, ht, by group⟩
  · rw [cs.leftInversions_minimalCosetRep_eq_sdiff_rightParabolicPart J v]
    intro t ht
    exact ⟨ht.1, fun ⟨x, hx, htx⟩ ↦
      ht.2 ⟨x, cs.leftInversions_subset_parabolic (cs.rightParabolicPart_mem J v) hx, htx⟩⟩

/-- Conjugating `cs.parabolic J` by `cs.minimalCosetRep J v` produces the same subset of `W` as
conjugating `cs.parabolic J` by `v`. -/
theorem conj_minimalCosetRep_parabolic_eq (J : Set B) (v : W) :
    (fun x ↦ cs.minimalCosetRep J v * x * (cs.minimalCosetRep J v)⁻¹) '' (cs.parabolic J : Set W) =
      (fun x ↦ v * x * v⁻¹) '' (cs.parabolic J : Set W) := by
  set u := cs.minimalCosetRep J v
  set y := cs.rightParabolicPart J v
  have hy : y ∈ cs.parabolic J := cs.rightParabolicPart_mem J v
  have huv : u * y = v := cs.minimalCosetRep_mul_rightParabolicPart J v
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨y⁻¹ * x * y, mul_mem (mul_mem (inv_mem hy) hx) hy, ?_⟩
    rw [← huv]
    group
  · rintro ⟨x, hx, rfl⟩
    refine ⟨y * x * y⁻¹, mul_mem (mul_mem hy hx) (inv_mem hy), ?_⟩
    rw [← huv]
    group

/-- Parabolic quotient left-inversion formula: for any `J : Set B` and `v : W`, the left reflection
inversions of `cs.minimalCosetRep J v` are precisely the left reflection inversions of `v` outside
the `v`-conjugate `v W_J v⁻¹` of `cs.parabolic J`. -/
theorem leftInversions_minimalCosetRep (J : Set B) (v : W) :
    cs.leftInversions (cs.minimalCosetRep J v) =
      cs.leftInversions v \ ((fun x ↦ v * x * v⁻¹) '' (cs.parabolic J : Set W)) := by
  rw [cs.leftInversions_minimalCosetRep_eq_sdiff_conj_minimalCosetRep,
    cs.conj_minimalCosetRep_parabolic_eq]

/-- For arbitrary `J : Set B`, `w : W`, and `s : B`, the conjugated simple reflection
`w * cs.simple s * w⁻¹` lies in `cs.leftInversions (cs.minimalCosetRep J w)` if and only if
`s ∈ cs.rightDescents w` and `s ∉ J`. -/
theorem conj_simple_mem_leftInversions_minimalCosetRep_iff (J : Set B) (w : W) (s : B) :
    w * cs.simple s * w⁻¹ ∈ cs.leftInversions (cs.minimalCosetRep J w) ↔
      s ∈ cs.rightDescents w ∧ s ∉ J := by
  rw [cs.leftInversions_minimalCosetRep, Set.mem_sdiff, cs.conj_simple_mem_leftInversions_iff,
    (conj_injective w).mem_set_image, SetLike.mem_coe, cs.simple_mem_parabolic_iff]

/-- For any simple right descent `s ∈ cs.rightDescents w` and subset `J : Set B`, the reflection
`w * cs.simple s * w⁻¹` lies in `cs.leftInversions (cs.minimalCosetRep J w)` if and only if
`s ∉ J`. -/
theorem conj_simple_mem_leftInversions_minimalCosetRep_iff_notMem (J : Set B) {w : W} {s : B}
    (hs : s ∈ cs.rightDescents w) :
    w * cs.simple s * w⁻¹ ∈ cs.leftInversions (cs.minimalCosetRep J w) ↔ s ∉ J := by
  rw [cs.conj_simple_mem_leftInversions_minimalCosetRep_iff, and_iff_right hs]

/-- For any simple right descent `s ∈ cs.rightDescents w` and generator index `r : B`, the
reflection `w * cs.simple s * w⁻¹` lies in `cs.leftInversions (cs.maxParabolicProj r w)` if and
only if `s = r`. -/
theorem conj_simple_mem_leftInversions_maxParabolicProj_iff (r : B) {w : W} {s : B}
    (hs : s ∈ cs.rightDescents w) :
    w * cs.simple s * w⁻¹ ∈ cs.leftInversions (cs.maxParabolicProj r w) ↔ s = r := by
  rw [cs.maxParabolicProj_def, cs.conj_simple_mem_leftInversions_minimalCosetRep_iff_notMem _ hs,
    Set.mem_compl_iff, Set.mem_singleton_iff, not_not]

end ParabolicInversions

/-! ### Non-vacuity witness on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- Concrete non-vacuity witness on the non-abelian Coxeter group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`: for `u = s₁` and `v = s₀ s₁` of length `2`, `1` is a simple right
descent of `u` and `v` with nontrivial maximal parabolic projections `P^{(1)}(u) = s₁ ≤ P^{(1)}(v) =
s₀ s₁`, while `P^{(0)}(v) = s₀` and `v_{\{1\}} = s₁ ≠ 1` realize a nontrivial disjoint inversion
decomposition and separate `v s₁ v⁻¹ ∈ T_L(P^{(1)}(v)) \ T_L(P^{(0)}(v))`. -/
theorem exists_parabolicBruhat_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ u v : Equiv.Perm (Fin 3), ∃ r s : Fin 2,
      Nontrivial (Equiv.Perm (Fin 3)) ∧
      r ≠ s ∧
      s ∈ cs.rightDescents u ∧
      s ∈ cs.rightDescents v ∧
      cs.BruhatLE u v ∧
      u ≠ v ∧
      cs.maxParabolicProj r v ≠ 1 ∧
      cs.rightParabolicPart {r}ᶜ v ≠ 1 ∧
      v * cs.simple s * v⁻¹ ∈ cs.leftInversions (cs.maxParabolicProj s v) ∧
      v * cs.simple s * v⁻¹ ∉ cs.leftInversions (cs.maxParabolicProj r v) := by
  let cs := TauCeti.permCoxeterSystem 3
  let s0 : Equiv.Perm (Fin 3) := cs.simple 0
  let s1 : Equiv.Perm (Fin 3) := cs.simple 1
  let v : Equiv.Perm (Fin 3) := s0 * s1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hv_ne_one : v ≠ 1 := fun hv ↦ by
    have hs : s0 = s1 := (mul_eq_one_iff_eq_inv.mp hv).trans (cs.inv_simple 1)
    exact h01 (cs.simple_injective hs)
  have hv_len : cs.length v = 2 := by
    have hle : cs.length v ≤ 2 := by
      simpa [v, s0, s1, cs.wordProd_cons] using cs.length_wordProd_le [0, 1]
    have hmod : cs.length v % 2 = 0 := by simp [v, s0, s1, cs.length_mul_mod_two]
    have hne0 : cs.length v ≠ 0 := mt cs.length_eq_zero_iff.mp hv_ne_one
    omega
  have hred : cs.IsReduced ([0, 1] : List (Fin 2)) := by
    simpa [IsReduced, cs.wordProd_cons, v, s0, s1] using hv_len
  have hs_u : (1 : Fin 2) ∈ cs.rightDescents s1 := by simp [s1]
  have hs_v : (1 : Fin 2) ∈ cs.rightDescents v := by
    rw [cs.mem_rightDescents, cs.isRightDescent_iff]
    simpa [v, s0, s1, mul_assoc] using hv_len.symm
  have huv : cs.BruhatLE s1 v := by
    have hsub : ([1] : List (Fin 2)).Sublist [0, 1] := List.Sublist.cons 0 (List.Sublist.refl [1])
    simpa [cs.wordProd_cons, v, s0, s1] using cs.bruhatLE_wordProd_of_sublist hred hsub
  have hu_ne_v : s1 ≠ v := fun heq ↦ by
    have := congrArg cs.length heq
    simp [s1, hv_len] at this
  have hs0_min : cs.IsMinimalCosetRep ({(0 : Fin 2)}ᶜ : Set (Fin 2)) s0 := by
    rw [cs.isMinimalCosetRep_iff_subset_compl_rightDescents]
    simp [s0]
  have hs1_mem : s1 ∈ cs.parabolic ({(0 : Fin 2)}ᶜ : Set (Fin 2)) :=
    cs.simple_mem_parabolic (by simp [h01.symm])
  have hproj0 : cs.maxParabolicProj 0 v = s0 := by
    rw [cs.maxParabolicProj_def]
    exact cs.minimalCosetRep_mul_of_isMinimalCosetRep hs0_min hs1_mem
  have hpart0 : cs.rightParabolicPart ({(0 : Fin 2)}ᶜ : Set (Fin 2)) v = s1 :=
    cs.rightParabolicPart_mul_of_isMinimalCosetRep hs0_min hs1_mem
  have hs0_ne_one : s0 ≠ 1 := fun h ↦ by
    have := congrArg cs.length h
    simp [s0] at this
  have hs1_ne_one : s1 ≠ 1 := fun h ↦ by
    have := congrArg cs.length h
    simp [s1] at this
  refine ⟨s1, v, 0, 1, inferInstance, h01, hs_u, hs_v, huv, hu_ne_v,
    hproj0 ▸ hs0_ne_one, hpart0 ▸ hs1_ne_one,
    (cs.conj_simple_mem_leftInversions_maxParabolicProj_iff 1 hs_v).mpr rfl,
    mt (cs.conj_simple_mem_leftInversions_maxParabolicProj_iff 0 hs_v).mp h01.symm⟩

end NonVacuity

end CoxeterSystem
