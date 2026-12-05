module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu, "On
   the trajectories of a particle in a translation invariant involutive field",
   arXiv:2403.14894, https://arxiv.org/abs/2403.14894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2403_14894.Orbits

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Arithmetic Properties of $K$-Generated Trajectories

Formalization of Sections 3.1–3.3 and Theorem 1(1), partition part of (2), and (3) of Cristian
Cobeli and Alexandru Zaharescu, *On the trajectories of a particle in a translation invariant
involutive field* (`TrajectoriesArXiv.tex`, `arXiv:2403.14894`),
proved under standard Lean axioms.

## Source correspondence

* `\label{eqSeqab}`, `\label{TheoremK}` (1) and partition part of (2): `kCyclePoints`,
  `kAltIter_six`, `kAltIter_mod_six`, `kAltIter_rev_eq`, `orbitKFinset`, `orbitK_eq_finset`,
  `onKDegenerateLine`, `exists_onKDegenerateLine_iff`, `orbitKFinset_card_eq_one_iff`,
  `orbitKFinset_card_eq_three_iff`, `orbitKFinset_card_eq_six_iff`, `orbitKFinset_card_mem`,
  `theoremK_one`, `isPartition_range_orbitK`.
* Section 3.2, `\eqref{eqzexpy1}`, `\eqref{eqGSquare1}`, `\eqref{eqGSquare2}`, `\eqref{eqGCubes}`,
  `\eqref{eqThreeCubes}`: `repAbsFinsetK`, `repAbsFinsetK_of_two_le_lt`,
  `card_le_three_of_subset_repAbsFinsetK_pow`, `repAbsFinsetK_small_examples`,
  `repAbsFinsetK_power_examples`, `squareGen1`, `squareGen2Repaired`, `mahler_three_cubes`,
  `cubeGen`.
* Section 3.3, `\label{TheoremK}` (3): `repAbsFinsetK_prime_examples`,
  `prime_of_mem_repAbsFinsetK_initial_pairs`, `primeCyclePairs`,
  `primeCyclePairs_twin_prime_cond`, `infinite_orbitK_three_squares`,
  `infinite_orbitK_three_cubes`, `exists_orbitK_all_prime`, `theoremK_three`.

## Formalization notes

* In `\eqref{eqGSquare1}`, $t = 1$ gives $(9, 4)$ with only two squares; `squareGen1_three_squares`
  holds for $t \ge 2$.
* In `\eqref{eqGSquare2}` and Table 1's caption, the first coordinate is printed as $(2t)^2$ rather
  than $(2t^2)^2$ (as in Table 1's rows); the repaired family is `squareGen2Repaired`.
  Counterexamples appear in `Errata.lean` and `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2403_14894

private lemma fin6_cases {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (h4 : P 4) (h5 : P 5) (i : Fin 6) : P i := by
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; exact hbc
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩

section KCycles

/-- The six points along the $K$-cycle starting at `p`, indexed by `Fin 6`. -/
def kCyclePoints (p : ℤ × ℤ) : Fin 6 → ℤ × ℤ
  | 0 => (p.1, p.2)
  | 1 => (-p.1 + p.2 + 1, p.2)
  | 2 => (-p.1 + p.2 + 1, -p.1 + 2)
  | 3 => (-p.2 + 2, -p.1 + 2)
  | 4 => (-p.2 + 2, p.1 - p.2 + 1)
  | 5 => (p.1, p.1 - p.2 + 1)

/-- Index `0` of `kCyclePoints p` is `(p.1, p.2)`. -/
@[simp, grind =] theorem kCyclePoints_zero (p : ℤ × ℤ) : kCyclePoints p 0 = (p.1, p.2) := by rfl
/-- Index `1` of `kCyclePoints p` is `(-p.1 + p.2 + 1, p.2)`. -/
@[simp, grind =] theorem kCyclePoints_one (p : ℤ × ℤ) :
    kCyclePoints p 1 = (-p.1 + p.2 + 1, p.2) := by rfl
/-- Index `2` of `kCyclePoints p` is `(-p.1 + p.2 + 1, -p.1 + 2)`. -/
@[simp, grind =] theorem kCyclePoints_two (p : ℤ × ℤ) :
    kCyclePoints p 2 = (-p.1 + p.2 + 1, -p.1 + 2) := by rfl
/-- Index `3` of `kCyclePoints p` is `(-p.2 + 2, -p.1 + 2)`. -/
@[simp, grind =] theorem kCyclePoints_three (p : ℤ × ℤ) :
    kCyclePoints p 3 = (-p.2 + 2, -p.1 + 2) := by rfl
/-- Index `4` of `kCyclePoints p` is `(-p.2 + 2, p.1 - p.2 + 1)`. -/
@[simp, grind =] theorem kCyclePoints_four (p : ℤ × ℤ) :
    kCyclePoints p 4 = (-p.2 + 2, p.1 - p.2 + 1) := by rfl
/-- Index `5` of `kCyclePoints p` is `(p.1, p.1 - p.2 + 1)`. -/
@[simp, grind =] theorem kCyclePoints_five (p : ℤ × ℤ) :
    kCyclePoints p 5 = (p.1, p.1 - p.2 + 1) := by rfl

private def kStep1 : Fin 6 → Fin 6 | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
private def kStep2 : Fin 6 → Fin 6 | 0 => 5 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 0

private lemma kOp1_kCyclePoints (p : ℤ × ℤ) (i : Fin 6) :
    kOp1 (kCyclePoints p i) = kCyclePoints p (kStep1 i) := by
  induction i using fin6_cases <;> (ext <;> simp [kStep1]) <;> ring

private lemma kOp2_kCyclePoints (p : ℤ × ℤ) (i : Fin 6) :
    kOp2 (kCyclePoints p i) = kCyclePoints p (kStep2 i) := by
  induction i using fin6_cases <;> (ext <;> simp [kStep2]) <;> ring

private lemma kStep1_val (i : Fin 6) :
    (kStep1 i).val = if i.val % 2 = 0 then (i.val + 1) % 6 else (i.val + 5) % 6 := by
  fin_cases i <;> decide

private lemma kStep2_val (i : Fin 6) :
    (kStep2 i).val = if i.val % 2 = 0 then (i.val + 5) % 6 else (i.val + 1) % 6 := by
  fin_cases i <;> decide

/-- Alternating iteration of `kOp1` and `kOp2` follows `kCyclePoints` modulo `6`. -/
theorem kAltIter_eq_kCyclePoints (n : ℕ) (p : ℤ × ℤ) :
    altIter kOp1 kOp2 n p = kCyclePoints p ⟨n % 6, Nat.mod_lt n (by decide)⟩ := by
  induction n with
  | zero => exact Prod.ext rfl rfl
  | succ n ih =>
    rw [altIter_succ, ih]
    split_ifs with h
    · rw [kOp1_kCyclePoints]; congr 1; apply Fin.ext
      rw [kStep1_val]; dsimp only; split_ifs <;> omega
    · rw [kOp2_kCyclePoints]; congr 1; apply Fin.ext
      rw [kStep2_val]; dsimp only; split_ifs <;> omega

/-- Six alternating applications of `kOp1` and `kOp2` return every lattice point to itself. -/
theorem kAltIter_six (p : ℤ × ℤ) : altIter kOp1 kOp2 6 p = p := by
  rw [kAltIter_eq_kCyclePoints]; exact Prod.ext rfl rfl

/-- Alternating `K`-iteration depends only on the step count modulo `6`. -/
theorem kAltIter_mod_six (n : ℕ) (p : ℤ × ℤ) :
    altIter kOp1 kOp2 (n % 6) p = altIter kOp1 kOp2 n p := by
  rw [kAltIter_eq_kCyclePoints, kAltIter_eq_kCyclePoints]; congr 1; ext; simp

private lemma kAltIter_rev_eq_kCyclePoints (n : ℕ) (p : ℤ × ℤ) :
    altIter kOp2 kOp1 n p = kCyclePoints p ⟨(6 - n % 6) % 6, Nat.mod_lt _ (by decide)⟩ := by
  induction n with
  | zero => exact Prod.ext rfl rfl
  | succ n ih =>
    rw [altIter_succ, ih]
    split_ifs with h
    · rw [kOp2_kCyclePoints]; congr 1; apply Fin.ext
      rw [kStep2_val]; dsimp only; split_ifs <;> omega
    · rw [kOp1_kCyclePoints]; congr 1; apply Fin.ext
      rw [kStep1_val]; dsimp only; split_ifs <;> omega

/-- Starting the alternating iteration with `kOp2` traverses the same six-point cycle in reverse
order. -/
theorem kAltIter_rev_eq (n : ℕ) (p : ℤ × ℤ) :
    altIter kOp2 kOp1 n p = altIter kOp1 kOp2 (6 - n % 6) p := by
  rw [kAltIter_rev_eq_kCyclePoints, kAltIter_eq_kCyclePoints]

/-- The finite set of lattice points belonging to the $K$-orbit of `p`. -/
def orbitKFinset (p : ℤ × ℤ) : Finset (ℤ × ℤ) := Finset.univ.image (kCyclePoints p)

/-- Defining formula for `orbitKFinset`. -/
theorem orbitKFinset_def (p : ℤ × ℤ) :
    orbitKFinset p = Finset.univ.image (kCyclePoints p) := by rfl

/-- Membership characterization of `orbitKFinset`. -/
@[simp, grind =]
theorem mem_orbitKFinset_iff (p q : ℤ × ℤ) :
    q ∈ orbitKFinset p ↔ ∃ i : Fin 6, kCyclePoints p i = q := by simp [orbitKFinset_def]

/-- Explicit six-element enumeration of `orbitKFinset p`. -/
theorem orbitKFinset_eq_insert (p : ℤ × ℤ) :
    orbitKFinset p = {kCyclePoints p 0, kCyclePoints p 1, kCyclePoints p 2,
      kCyclePoints p 3, kCyclePoints p 4, kCyclePoints p 5} := by
  ext q; simp only [mem_orbitKFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨i, h⟩ ↦ h ▸ by induction i using fin6_cases <;> simp, fun h ↦ by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
        exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩⟩

private lemma evalWord_mem_orbitKFinset (w : List Bool) (p q : ℤ × ℤ)
    (hq : q ∈ orbitKFinset p) : evalWord kOp1 kOp2 w q ∈ orbitKFinset p := by
  induction w generalizing q with
  | nil => simpa using hq
  | cons b w ih =>
    rw [evalWord_cons]; apply ih
    rw [mem_orbitKFinset_iff] at hq ⊢; rcases hq with ⟨i, rfl⟩
    cases b <;> [exact ⟨_, (kOp2_kCyclePoints p i).symm⟩; exact ⟨_, (kOp1_kCyclePoints p i).symm⟩]

/-- The coercion of `orbitKFinset p` to a set equals `orbitK p`. -/
theorem coe_orbitKFinset (p : ℤ × ℤ) : (orbitKFinset p : Set (ℤ × ℤ)) = orbitK p := by
  ext q; simp only [Finset.mem_coe, mem_orbitKFinset_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have h := altIter_mem_orbitK i.val p
    rw [kAltIter_eq_kCyclePoints] at h
    rwa [show (⟨i.val % 6, Nat.mod_lt i.val (by decide)⟩ : Fin 6) = i from
      Fin.ext (Nat.mod_eq_of_lt i.isLt)] at h
  · intro hq
    rw [mem_orbitK_iff, mem_orbitSet_iff] at hq; rcases hq with ⟨w, rfl⟩
    exact (mem_orbitKFinset_iff p _).mp (evalWord_mem_orbitKFinset w p p
      ((mem_orbitKFinset_iff p p).mpr ⟨0, Prod.ext rfl rfl⟩))

/-- The $K$-orbit `orbitK p` coincides with the six-point finite set `orbitKFinset p`. -/
theorem orbitK_eq_finset (p : ℤ × ℤ) : orbitK p = (orbitKFinset p : Set (ℤ × ℤ)) :=
  (coe_orbitKFinset p).symm

/-- Predicate asserting that `p = (x, y)` lies on one of the three symmetry lines
$y = -x + 2$, $2y = x + 1$, or $y = 2x - 1$. -/
def onKDegenerateLine (p : ℤ × ℤ) : Prop :=
  p.2 = -p.1 + 2 ∨ 2 * p.2 = p.1 + 1 ∨ p.2 = 2 * p.1 - 1

/-- Unfolding characterization of `onKDegenerateLine`. -/
theorem onKDegenerateLine_iff (p : ℤ × ℤ) :
    onKDegenerateLine p ↔ p.2 = -p.1 + 2 ∨ 2 * p.2 = p.1 + 1 ∨ p.2 = 2 * p.1 - 1 := by rfl

/-- `onKDegenerateLine` is invariant under `kOp1`. -/
theorem onKDegenerateLine_kOp1 (p : ℤ × ℤ) :
    onKDegenerateLine (kOp1 p) ↔ onKDegenerateLine p := by
  simp only [onKDegenerateLine_iff, kOp1_fst, kOp1_snd]; omega

/-- `onKDegenerateLine` is invariant under `kOp2`. -/
theorem onKDegenerateLine_kOp2 (p : ℤ × ℤ) :
    onKDegenerateLine (kOp2 p) ↔ onKDegenerateLine p := by
  simp only [onKDegenerateLine_iff, kOp2_fst, kOp2_snd]; omega

private lemma onKDegenerateLine_evalWord (w : List Bool) (p : ℤ × ℤ) :
    onKDegenerateLine (evalWord kOp1 kOp2 w p) ↔ onKDegenerateLine p := by
  induction w generalizing p with
  | nil => simp
  | cons b w ih =>
    rw [evalWord_cons]
    cases b
    · simpa [onKDegenerateLine_kOp2] using ih (kOp2 p)
    · simpa [onKDegenerateLine_kOp1] using ih (kOp1 p)

/-- `onKDegenerateLine` is constant along each $K$-orbit. -/
theorem onKDegenerateLine_of_mem_orbitK {p q : ℤ × ℤ} (hq : q ∈ orbitK p) :
    onKDegenerateLine q ↔ onKDegenerateLine p := by
  rw [mem_orbitK_iff, mem_orbitSet_iff] at hq
  rcases hq with ⟨w, rfl⟩; exact onKDegenerateLine_evalWord w p

/-- Some point of `orbitK p` lies on one of the three symmetry lines if and only if `p` does. -/
theorem exists_onKDegenerateLine_iff (p : ℤ × ℤ) :
    (∃ q ∈ orbitK p, onKDegenerateLine q) ↔ onKDegenerateLine p :=
  ⟨fun ⟨_, hq, h⟩ ↦ (onKDegenerateLine_of_mem_orbitK hq).mp h,
   fun h ↦ ⟨p, self_mem_orbitK p, h⟩⟩

private lemma orbitKFinset_card_of_eq_one_one : (orbitKFinset (1, 1)).card = 1 := by
  rw [orbitKFinset_eq_insert]; decide

private lemma card_triple_prod {a b c : ℤ × ℤ} (h1 : a.1 ≠ b.1 ∨ a.2 ≠ b.2)
    (h2 : a.1 ≠ c.1 ∨ a.2 ≠ c.2) (h3 : b.1 ≠ c.1 ∨ b.2 ≠ c.2) :
    ({a, b, c} : Finset (ℤ × ℤ)).card = 3 :=
  card_triple_of_ne (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)

private lemma orbitKFinset_card_three_of_deg {p : ℤ × ℤ} (hd : onKDegenerateLine p)
    (hne : p ≠ (1, 1)) : (orbitKFinset p).card = 3 := by
  rcases p with ⟨x, y⟩
  have hne' : x ≠ 1 ∨ y ≠ 1 := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
  rw [orbitKFinset_eq_insert]
  simp only [kCyclePoints_zero, kCyclePoints_one, kCyclePoints_two,
    kCyclePoints_three, kCyclePoints_four, kCyclePoints_five]
  let S : Finset (ℤ × ℤ) := {(x, y), (-x + y + 1, y), (-x + y + 1, -x + 2),
    (-y + 2, -x + 2), (-y + 2, x - y + 1), (x, x - y + 1)}
  change S.card = 3; rw [onKDegenerateLine_iff] at hd
  rcases hd with h1 | h2 | h3
  · rw [show S = {(x, 2 - x), (-2 * x + 3, 2 - x), (x, 2 * x - 1)} by
      ext ⟨u, v⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega]
    exact card_triple_prod (by omega) (by omega) (by omega)
  · rw [show S = {(2 * y - 1, y), (2 - y, y), (2 - y, 3 - 2 * y)} by
      ext ⟨u, v⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega]
    exact card_triple_prod (by omega) (by omega) (by omega)
  · rw [show S = {(x, 2 * x - 1), (x, 2 - x), (3 - 2 * x, 2 - x)} by
      ext ⟨u, v⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega]
    exact card_triple_prod (by omega) (by omega) (by omega)

private lemma orbitKFinset_card_six_of_not_deg {p : ℤ × ℤ} (hnd : ¬ onKDegenerateLine p) :
    (orbitKFinset p).card = 6 := by
  have hinj : Function.Injective (kCyclePoints p) := by
    rw [onKDegenerateLine_iff] at hnd; push Not at hnd
    intro i j hij
    induction i using fin6_cases <;> induction j using fin6_cases <;>
      simp only [kCyclePoints_zero, kCyclePoints_one, kCyclePoints_two,
        kCyclePoints_three, kCyclePoints_four, kCyclePoints_five, Prod.mk.injEq] at hij <;>
      first | rfl | omega
  rw [orbitKFinset_def, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- A $K$-orbit has cardinality `1` if and only if its seed is `(1, 1)`. -/
theorem orbitKFinset_card_eq_one_iff (p : ℤ × ℤ) : (orbitKFinset p).card = 1 ↔ p = (1, 1) := by
  refine ⟨fun hcard ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ orbitKFinset_card_of_eq_one_one⟩
  by_cases hd : onKDegenerateLine p
  · have := orbitKFinset_card_three_of_deg hd hne; omega
  · have := orbitKFinset_card_six_of_not_deg hd; omega

/-- A $K$-orbit has cardinality `3` if and only if its seed lies on one of the three symmetry
lines and is distinct from `(1, 1)`. -/
theorem orbitKFinset_card_eq_three_iff (p : ℤ × ℤ) :
    (orbitKFinset p).card = 3 ↔ onKDegenerateLine p ∧ p ≠ (1, 1) :=
  ⟨fun hcard ↦ ⟨by by_contra hnd; have := orbitKFinset_card_six_of_not_deg hnd; omega,
      by rintro rfl; have := orbitKFinset_card_of_eq_one_one; omega⟩,
   fun ⟨hd, hne⟩ ↦ orbitKFinset_card_three_of_deg hd hne⟩

/-- A $K$-orbit has cardinality `6` if and only if its seed does not lie on any of the three
symmetry lines. -/
theorem orbitKFinset_card_eq_six_iff (p : ℤ × ℤ) :
    (orbitKFinset p).card = 6 ↔ ¬ onKDegenerateLine p := by
  refine ⟨fun hcard hd ↦ ?_, orbitKFinset_card_six_of_not_deg⟩
  by_cases h1 : p = (1, 1)
  · subst h1; have := orbitKFinset_card_of_eq_one_one; omega
  · have := orbitKFinset_card_three_of_deg hd h1; omega

/-- Every $K$-orbit has cardinality `1`, `3`, or `6`. -/
theorem orbitKFinset_card_mem (p : ℤ × ℤ) : (orbitKFinset p).card ∈ ({1, 3, 6} : Set ℕ) := by
  by_cases h1 : p = (1, 1)
  · exact Or.inl ((orbitKFinset_card_eq_one_iff p).mpr h1)
  · by_cases hd : onKDegenerateLine p
    · exact Or.inr (Or.inl ((orbitKFinset_card_eq_three_iff p).mpr ⟨hd, h1⟩))
    · exact Or.inr (Or.inr ((orbitKFinset_card_eq_six_iff p).mpr hd))

/-- Part (1) of the $K$-trajectory classification theorem: alternating iteration has period `6`,
and each $K$-orbit has cardinality `1`, `3`, or `6` according to whether it equals `{(1, 1)}` or
meets one of the three symmetry lines. -/
theorem theoremK_one (p : ℤ × ℤ) :
    altIter kOp1 kOp2 6 p = p ∧
      ((orbitKFinset p).card = 1 ↔ p = (1, 1)) ∧
      ((orbitKFinset p).card = 3 ↔ (∃ q ∈ orbitK p, onKDegenerateLine q) ∧ p ≠ (1, 1)) ∧
      ((orbitKFinset p).card = 6 ↔ ∀ q ∈ orbitK p, ¬ onKDegenerateLine q) := by
  refine ⟨kAltIter_six p, orbitKFinset_card_eq_one_iff p, ?_, ?_⟩
  · rw [exists_onKDegenerateLine_iff]; exact orbitKFinset_card_eq_three_iff p
  · rw [orbitKFinset_card_eq_six_iff, ← exists_onKDegenerateLine_iff]; push Not; rfl

/-- Partition part of the $K$-trajectory theorem: the distinct $K$-orbits form a partition of
$\mathbb{Z} \times \mathbb{Z}$. -/
theorem isPartition_range_orbitK : Setoid.IsPartition (Set.range orbitK) := by
  apply Set.PairwiseDisjoint.isPartition_of_exists_of_ne_empty
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne; exact (orbitK_disjoint_or_eq p q).resolve_right hne
  · intro p; exact ⟨orbitK p, ⟨p, rfl⟩, self_mem_orbitK p⟩
  · rintro ⟨p, hp⟩; have h := self_mem_orbitK p; rw [hp] at h; exact h

end KCycles

section RepAbsAndPowers

/-- The finite set of absolute values of the six coordinates represented along the $K$-orbit of
`p`. -/
def repAbsFinsetK (p : ℤ × ℤ) : Finset ℕ :=
  {p.1.natAbs, (2 - p.1).natAbs, p.2.natAbs, (2 - p.2).natAbs,
    (p.1 - p.2 + 1).natAbs, (p.2 - p.1 + 1).natAbs}

/-- Defining formula for `repAbsFinsetK`. -/
theorem repAbsFinsetK_def (p : ℤ × ℤ) :
    repAbsFinsetK p = {p.1.natAbs, (2 - p.1).natAbs, p.2.natAbs, (2 - p.2).natAbs,
      (p.1 - p.2 + 1).natAbs, (p.2 - p.1 + 1).natAbs} := by rfl

/-- The coercion of `repAbsFinsetK p` to `Set ℕ` coincides with `repAbsSetK p`. -/
theorem coe_repAbsFinsetK (p : ℤ × ℤ) : (repAbsFinsetK p : Set ℕ) = repAbsSetK p := by
  have h1 : (-p.1 + 2).natAbs = (2 - p.1).natAbs := by congr 1; ring
  have h2 : (-p.2 + 2).natAbs = (2 - p.2).natAbs := by congr 1; ring
  have h3 : (-p.1 + p.2 + 1).natAbs = (p.2 - p.1 + 1).natAbs := by congr 1; ring
  ext m
  simp only [Finset.mem_coe, repAbsFinsetK_def, Finset.mem_insert, Finset.mem_singleton,
    mem_repAbsSetK_iff, mem_repIntK_iff, orbitK_eq_finset, mem_orbitKFinset_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨p.1, ⟨(p.1, p.2), ⟨0, rfl⟩, Or.inl rfl⟩, rfl⟩
    · exact ⟨-p.1 + 2, ⟨(-p.1 + p.2 + 1, -p.1 + 2), ⟨2, rfl⟩, Or.inr rfl⟩, h1.symm⟩
    · exact ⟨p.2, ⟨(p.1, p.2), ⟨0, rfl⟩, Or.inr rfl⟩, rfl⟩
    · exact ⟨-p.2 + 2, ⟨(-p.2 + 2, -p.1 + 2), ⟨3, rfl⟩, Or.inl rfl⟩, h2.symm⟩
    · exact ⟨p.1 - p.2 + 1, ⟨(p.1, p.1 - p.2 + 1), ⟨5, rfl⟩, Or.inr rfl⟩, rfl⟩
    · exact ⟨-p.1 + p.2 + 1, ⟨(-p.1 + p.2 + 1, p.2), ⟨1, rfl⟩, Or.inl rfl⟩, h3.symm⟩
  · rintro ⟨r, ⟨_, ⟨i, rfl⟩, hr | hr⟩, rfl⟩ <;> induction i using fin6_cases <;>
      simp [hr, h1, h2, h3]

/-- Points in the same $K$-orbit have the same `repAbsFinsetK`. -/
theorem repAbsFinsetK_eq_of_mem {p q : ℤ × ℤ} (hq : q ∈ orbitK p) :
    repAbsFinsetK q = repAbsFinsetK p :=
  Finset.coe_injective (by rw [coe_repAbsFinsetK, coe_repAbsFinsetK]; exact repAbsSetK_eq_of_mem hq)

/-- Swapping the coordinates of a seed preserves `repAbsFinsetK`. -/
theorem repAbsFinsetK_swap (x y : ℤ) : repAbsFinsetK (y, x) = repAbsFinsetK (x, y) := by
  ext m; simp only [repAbsFinsetK_def, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Closed form of `repAbsFinsetK` for natural coordinates satisfying $2 \le y < x$. -/
theorem repAbsFinsetK_of_two_le_lt {x y : ℕ} (hy : 2 ≤ y) (hxy : y < x) :
    repAbsFinsetK ((x : ℤ), (y : ℤ)) = {x, x - 2, y, y - 2, x - y + 1, x - y - 1} := by
  have h2 : ∀ {a : ℕ}, 2 ≤ a → (2 - (a : ℤ)).natAbs = a - 2 := fun {a} h ↦ by
    rw [show (2 - (a : ℤ)) = -((a - 2 : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
  rw [repAbsFinsetK_def]
  simp only [Int.natAbs_natCast, h2 (by omega : 2 ≤ x), h2 hy,
    show ((x : ℤ) - (y : ℤ) + 1).natAbs = x - y + 1 by
      rw [show (x : ℤ) - (y : ℤ) + 1 = ((x - y + 1 : ℕ) : ℤ) by omega, Int.natAbs_natCast],
    show ((y : ℤ) - (x : ℤ) + 1).natAbs = x - y - 1 by
      rw [show (y : ℤ) - (x : ℤ) + 1 = -((x - y - 1 : ℕ) : ℤ) by omega,
        Int.natAbs_neg, Int.natAbs_natCast]]

/-- Set-level closed form of `repAbsSetK` for natural coordinates satisfying $2 \le y < x$. -/
theorem repAbsSetK_of_two_le_lt {x y : ℕ} (hy : 2 ≤ y) (hxy : y < x) :
    repAbsSetK ((x : ℤ), (y : ℤ)) = ({x, x - 2, y, y - 2, x - y + 1, x - y - 1} : Set ℕ) := by
  rw [← coe_repAbsFinsetK, repAbsFinsetK_of_two_le_lt hy hxy]; simp

/-- For $2 \le y < x$, the largest element of `repAbsFinsetK (x, y)` is `x`, so equal $K$-orbits
force equal first coordinates. -/
theorem fst_eq_of_orbitK_eq {x₁ y₁ x₂ y₂ : ℕ} (hy₁ : 2 ≤ y₁) (h₁ : y₁ < x₁)
    (hy₂ : 2 ≤ y₂) (h₂ : y₂ < x₂)
    (horb : orbitK ((x₁ : ℤ), (y₁ : ℤ)) = orbitK ((x₂ : ℤ), (y₂ : ℤ))) : x₁ = x₂ := by
  have hrep : repAbsFinsetK ((x₁ : ℤ), (y₁ : ℤ)) = repAbsFinsetK ((x₂ : ℤ), (y₂ : ℤ)) :=
    Finset.coe_injective (by
      rw [coe_repAbsFinsetK, coe_repAbsFinsetK, repAbsSetK_def, repAbsSetK_def,
        repIntK_def, repIntK_def, horb])
  have hle : ∀ {a b m : ℕ}, 2 ≤ b → b < a → m ∈ repAbsFinsetK ((a : ℤ), (b : ℤ)) → m ≤ a :=
    fun hb hab hm ↦ by
      rw [repAbsFinsetK_of_two_le_lt hb hab] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega
  exact le_antisymm
    (hle hy₂ h₂ (by rw [← hrep, repAbsFinsetK_of_two_le_lt hy₁ h₁]; simp))
    (hle hy₁ h₁ (by rw [hrep, repAbsFinsetK_of_two_le_lt hy₂ h₂]; simp))

private lemma pow_add_three_le_succ_pow {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    a ^ k + 3 ≤ (a + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    have := Nat.mul_le_mul_right (a + 1) ih
    have : (a ^ k + 3) * (a + 1) = a ^ k * a + a ^ k + 3 * a + 3 := by ring
    omega

private lemma pow_add_two_ne_pow {a b k : ℕ} (hk : 2 ≤ k) : a ^ k + 2 ≠ b ^ k := by
  intro heq
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [zero_pow (by omega : k ≠ 0), zero_add] at heq
    rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb2
    · rw [zero_pow (by omega : k ≠ 0)] at heq; omega
    · rw [one_pow] at heq; omega
    · have : 4 ≤ b ^ k := le_trans (by decide : 4 ≤ 2 ^ 2)
        ((Nat.pow_le_pow_right (by decide) hk).trans (Nat.pow_le_pow_left hb2 k))
      omega
  · have hlt : a < b := by
      by_contra hle; have := Nat.pow_le_pow_left (show b ≤ a by omega) k; omega
    have := (pow_add_three_le_succ_pow (by omega) hk).trans (Nat.pow_le_pow_left hlt k)
    omega

private lemma card_inter_pair_pow_le_one (u : ℤ) {k : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hpow : ∀ m ∈ S, ∃ a : ℕ, a ^ k = m) :
    (S ∩ ({u.natAbs, (2 - u).natAbs} : Finset ℕ)).card ≤ 1 := by
  by_contra hgt; rw [not_le] at hgt
  rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hpow x hx.1 with ⟨a, rfl⟩; rcases hpow y hy.1 with ⟨b, rfl⟩
  rcases (by rcases hx.2 with h1 | h1 <;> rcases hy.2 with h2 | h2 <;> omega :
      a ^ k + 2 = b ^ k ∨ b ^ k + 2 = a ^ k) with h | h <;> exact pow_add_two_ne_pow hk h

/-- For every seed `p` and exponent `k ≥ 2`, any subset of `repAbsFinsetK p` consisting of
`k`-th powers has cardinality at most `3`. -/
theorem card_le_three_of_subset_repAbsFinsetK_pow (p : ℤ × ℤ) {k : ℕ} (hk : 2 ≤ k)
    {S : Finset ℕ} (hS : S ⊆ repAbsFinsetK p) (hpow : ∀ m ∈ S, ∃ a : ℕ, a ^ k = m) :
    S.card ≤ 3 := by
  let P₁ : Finset ℕ := {p.1.natAbs, (2 - p.1).natAbs}
  let P₂ : Finset ℕ := {p.2.natAbs, (2 - p.2).natAbs}
  let P₃ : Finset ℕ := {(p.1 - p.2 + 1).natAbs, (2 - (p.1 - p.2 + 1)).natAbs}
  have hcover : S ⊆ (S ∩ P₁) ∪ ((S ∩ P₂) ∪ (S ∩ P₃)) := fun m hm ↦ by
    have hm' := hS hm
    have h3 : (p.2 - p.1 + 1).natAbs = (2 - (p.1 - p.2 + 1)).natAbs := by congr 1; ring
    rw [repAbsFinsetK_def] at hm'; simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
    rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [P₁, hm]
    · simp [P₁, hm]
    · simp [P₂, hm]
    · simp [P₂, hm]
    · simp [P₃, hm]
    · rw [h3] at hm ⊢; simp [P₃, hm]
  have hc1 : (S ∩ P₁).card ≤ 1 := card_inter_pair_pow_le_one p.1 hk hpow
  have hc2 : (S ∩ P₂).card ≤ 1 := card_inter_pair_pow_le_one p.2 hk hpow
  have hc3 : (S ∩ P₃).card ≤ 1 := card_inter_pair_pow_le_one (p.1 - p.2 + 1) hk hpow
  have := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

/-- Filtered version of the universal power upper bound: at most `3` elements of
`repAbsFinsetK p` are `k`-th powers for any `k ≥ 2`. -/
theorem card_filter_pow_repAbsFinsetK_le_three (p : ℤ × ℤ) {k : ℕ} (hk : 2 ≤ k) :
    ((repAbsFinsetK p).filter (fun m ↦ ∃ a ≤ m, a ^ k = m)).card ≤ 3 :=
  card_le_three_of_subset_repAbsFinsetK_pow p hk (Finset.filter_subset _ _)
    fun _ hm ↦ let ⟨a, _, ha⟩ := (Finset.mem_filter.mp hm).2; ⟨a, ha⟩

/-- Small concrete examples of `repAbsFinsetK` illustrating cardinalities `1` through `6`. -/
theorem repAbsFinsetK_small_examples :
    repAbsFinsetK (1, 1) = {1} ∧ repAbsFinsetK (3, 3) = {1, 3} ∧
      repAbsFinsetK (3, 5) = {1, 3, 5} ∧ repAbsFinsetK (3, 2) = {0, 1, 2, 3} ∧
      repAbsFinsetK (-2, 2) = {0, 2, 3, 4, 5} ∧ repAbsFinsetK (5, 6) = {0, 2, 3, 4, 5, 6} := by
  simp only [repAbsFinsetK_def]; decide

/-- Concrete square and cube examples of `repAbsFinsetK`. -/
theorem repAbsFinsetK_power_examples :
    repAbsFinsetK (51, 36) = {14, 4 ^ 2, 34, 6 ^ 2, 7 ^ 2, 51} ∧
      repAbsFinsetK (64, 144) = {62, 8 ^ 2, 79, 9 ^ 2, 142, 12 ^ 2} ∧
      repAbsFinsetK (512, 729) = {6 ^ 3, 218, 510, 8 ^ 3, 727, 9 ^ 3} ∧
      repAbsFinsetK (830584, 1092727) =
        {262142, 64 ^ 3, 830582, 94 ^ 3, 1092725, 103 ^ 3} := by
  refine ⟨by rw [repAbsFinsetK_def]; decide, by rw [repAbsFinsetK_def]; decide,
    by rw [repAbsFinsetK_def]; decide, ?_⟩
  rw [repAbsFinsetK_def]; ext m; simp only [Finset.mem_insert, Finset.mem_singleton]
  norm_num; tauto

/-- First parameterized generator family $((2t^2 + 1)^2, (2t^2)^2)$ producing three distinct
squares for `t ≥ 2`. -/
def squareGen1 (t : ℕ) : ℤ × ℤ :=
  ((((2 * t ^ 2 + 1 : ℕ) ^ 2 : ℕ) : ℤ), (((2 * t ^ 2 : ℕ) ^ 2 : ℕ) : ℤ))

/-- Defining formula for `squareGen1`. -/
theorem squareGen1_def (t : ℕ) :
    squareGen1 t = ((((2 * t ^ 2 + 1 : ℕ) ^ 2 : ℕ) : ℤ), (((2 * t ^ 2 : ℕ) ^ 2 : ℕ) : ℤ)) :=
  by rfl

private lemma squareGen1_bounds {t : ℕ} (ht : 2 ≤ t) :
    2 ≤ (2 * t ^ 2) ^ 2 ∧ (2 * t ^ 2) ^ 2 < (2 * t ^ 2 + 1) ^ 2 := by
  have : 8 ≤ 2 * t ^ 2 := by nlinarith
  exact ⟨by nlinarith, Nat.pow_lt_pow_left (by omega) (by decide)⟩

/-- For every `t ≥ 2`, `repAbsFinsetK (squareGen1 t)` contains the three distinct squares
`(2 * t) ^ 2 < (2 * t ^ 2) ^ 2 < (2 * t ^ 2 + 1) ^ 2`. -/
theorem squareGen1_three_squares {t : ℕ} (ht : 2 ≤ t) :
    (2 * t) ^ 2 < (2 * t ^ 2) ^ 2 ∧ (2 * t ^ 2) ^ 2 < (2 * t ^ 2 + 1) ^ 2 ∧
      (2 * t) ^ 2 ∈ repAbsFinsetK (squareGen1 t) ∧ (2 * t ^ 2) ^ 2 ∈ repAbsFinsetK (squareGen1 t) ∧
      (2 * t ^ 2 + 1) ^ 2 ∈ repAbsFinsetK (squareGen1 t) := by
  rcases squareGen1_bounds ht with ⟨hy2, hxy⟩
  have hdiff : (2 * t ^ 2 + 1) ^ 2 - (2 * t ^ 2) ^ 2 - 1 = (2 * t) ^ 2 := by
    have hge : 1 ≤ (2 * t ^ 2 + 1) ^ 2 - (2 * t ^ 2) ^ 2 := by omega
    zify [hge, le_of_lt hxy]; ring
  rw [squareGen1_def, repAbsFinsetK_of_two_le_lt hy2 hxy, hdiff]
  exact ⟨Nat.pow_lt_pow_left (by nlinarith) (by decide), hxy, by simp, by simp, by simp⟩

/-- Distinct parameters `t₁, t₂ ≥ 2` in `squareGen1` generate distinct $K$-orbits. -/
theorem orbitK_squareGen1_inj {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂)
    (h : orbitK (squareGen1 t₁) = orbitK (squareGen1 t₂)) : t₁ = t₂ := by
  rw [squareGen1_def, squareGen1_def] at h
  rcases squareGen1_bounds ht₁ with ⟨hy1, hxy1⟩; rcases squareGen1_bounds ht₂ with ⟨hy2, hxy2⟩
  have hb := Nat.pow_left_injective (by decide : 2 ≠ 0) (fst_eq_of_orbitK_eq hy1 hxy1 hy2 hxy2 h)
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : t₁ ^ 2 = t₂ ^ 2)

/-- Second parameterized generator family $((2t^2)^2, (2t^2 - 1)^2)$ producing three squares for
`t ≥ 2`. -/
def squareGen2Repaired (t : ℕ) : ℤ × ℤ :=
  ((((2 * t ^ 2 : ℕ) ^ 2 : ℕ) : ℤ), (((2 * t ^ 2 - 1 : ℕ) ^ 2 : ℕ) : ℤ))

/-- Defining formula for `squareGen2Repaired`. -/
theorem squareGen2Repaired_def (t : ℕ) :
    squareGen2Repaired t =
      ((((2 * t ^ 2 : ℕ) ^ 2 : ℕ) : ℤ), (((2 * t ^ 2 - 1 : ℕ) ^ 2 : ℕ) : ℤ)) := by rfl

private lemma squareGen2_bounds {t : ℕ} (ht : 2 ≤ t) :
    2 ≤ (2 * t ^ 2 - 1) ^ 2 ∧ (2 * t ^ 2 - 1) ^ 2 < (2 * t ^ 2) ^ 2 := by
  have : 8 ≤ 2 * t ^ 2 := by nlinarith
  have : 2 ≤ 2 * t ^ 2 - 1 := by omega
  exact ⟨by nlinarith, Nat.pow_lt_pow_left (by omega) (by decide)⟩

/-- For every `t ≥ 2`, `repAbsFinsetK (squareGen2Repaired t)` contains the three distinct squares
`(2 * t) ^ 2 < (2 * t ^ 2 - 1) ^ 2 < (2 * t ^ 2) ^ 2`. -/
theorem squareGen2Repaired_three_squares {t : ℕ} (ht : 2 ≤ t) :
    (2 * t) ^ 2 < (2 * t ^ 2 - 1) ^ 2 ∧ (2 * t ^ 2 - 1) ^ 2 < (2 * t ^ 2) ^ 2 ∧
      (2 * t) ^ 2 ∈ repAbsFinsetK (squareGen2Repaired t) ∧
      (2 * t ^ 2 - 1) ^ 2 ∈ repAbsFinsetK (squareGen2Repaired t) ∧
      (2 * t ^ 2) ^ 2 ∈ repAbsFinsetK (squareGen2Repaired t) := by
  rcases squareGen2_bounds ht with ⟨hy2, hxy⟩
  have h1 : 1 ≤ 2 * t ^ 2 := by nlinarith
  have hlt1 : 2 * t < 2 * t ^ 2 - 1 := by have : 2 * t + 1 < 2 * t ^ 2 := (by nlinarith); omega
  have hdiff : (2 * t ^ 2) ^ 2 - (2 * t ^ 2 - 1) ^ 2 + 1 = (2 * t) ^ 2 := by
    zify [le_of_lt hxy, h1]; ring
  rw [squareGen2Repaired_def, repAbsFinsetK_of_two_le_lt hy2 hxy, hdiff]
  exact ⟨Nat.pow_lt_pow_left hlt1 (by decide), hxy, by simp, by simp, by simp⟩

/-- Distinct parameters `t₁, t₂ ≥ 2` in `squareGen2Repaired` generate distinct $K$-orbits. -/
theorem orbitK_squareGen2Repaired_inj {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (ht₂ : 2 ≤ t₂)
    (h : orbitK (squareGen2Repaired t₁) = orbitK (squareGen2Repaired t₂)) : t₁ = t₂ := by
  rw [squareGen2Repaired_def, squareGen2Repaired_def] at h
  rcases squareGen2_bounds ht₁ with ⟨hy1, hxy1⟩; rcases squareGen2_bounds ht₂ with ⟨hy2, hxy2⟩
  have hb := Nat.pow_left_injective (by decide : 2 ≠ 0) (fst_eq_of_orbitK_eq hy1 hxy1 hy2 hxy2 h)
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : t₁ ^ 2 = t₂ ^ 2)

/-- Mahler's polynomial identity solving $x^3 + y^3 + z^3 = 1$. -/
theorem mahler_three_cubes (t : ℤ) :
    (9 * t ^ 3 + 1) ^ 3 + (9 * t ^ 4) ^ 3 + (-(9 * t ^ 4 + 3 * t)) ^ 3 = 1 := by ring

/-- Parameterized generator family $((9t^4 + 3t)^3, (9t^3 + 1)^3)$ producing three distinct cubes
for `t ≥ 1`. -/
def cubeGen (t : ℕ) : ℤ × ℤ :=
  ((((9 * t ^ 4 + 3 * t : ℕ) ^ 3 : ℕ) : ℤ), (((9 * t ^ 3 + 1 : ℕ) ^ 3 : ℕ) : ℤ))

/-- Defining formula for `cubeGen`. -/
theorem cubeGen_def (t : ℕ) :
    cubeGen t =
      ((((9 * t ^ 4 + 3 * t : ℕ) ^ 3 : ℕ) : ℤ), (((9 * t ^ 3 + 1 : ℕ) ^ 3 : ℕ) : ℤ)) := by rfl

private lemma cubeGen_bounds {t : ℕ} (ht : 1 ≤ t) :
    2 ≤ (9 * t ^ 3 + 1) ^ 3 ∧ (9 * t ^ 3 + 1) ^ 3 < (9 * t ^ 4 + 3 * t) ^ 3 := by
  have : t ^ 3 ≤ t ^ 4 := by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have : 1 ≤ t ^ 3 := Nat.one_le_pow 3 t (by omega)
  exact ⟨le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3),
    Nat.pow_lt_pow_left (by omega) (by decide)⟩

/-- For every `t ≥ 1`, `repAbsFinsetK (cubeGen t)` contains the three pairwise distinct cubes
`(9 * t ^ 3 + 1) ^ 3`, `(9 * t ^ 4) ^ 3`, and `(9 * t ^ 4 + 3 * t) ^ 3`. -/
theorem cubeGen_three_cubes {t : ℕ} (ht : 1 ≤ t) :
    (9 * t ^ 3 + 1) ^ 3 ≠ (9 * t ^ 4) ^ 3 ∧ (9 * t ^ 3 + 1) ^ 3 ≠ (9 * t ^ 4 + 3 * t) ^ 3 ∧
      (9 * t ^ 4) ^ 3 ≠ (9 * t ^ 4 + 3 * t) ^ 3 ∧ (9 * t ^ 3 + 1) ^ 3 ∈ repAbsFinsetK (cubeGen t) ∧
      (9 * t ^ 4) ^ 3 ∈ repAbsFinsetK (cubeGen t) ∧
      (9 * t ^ 4 + 3 * t) ^ 3 ∈ repAbsFinsetK (cubeGen t) := by
  rcases cubeGen_bounds ht with ⟨hy2, hxy⟩
  have hdiff : (9 * t ^ 4 + 3 * t) ^ 3 - (9 * t ^ 3 + 1) ^ 3 + 1 = (9 * t ^ 4) ^ 3 := by
    zify [le_of_lt hxy]; have := mahler_three_cubes (t : ℤ); linarith
  have hne1 : (9 * t ^ 3 + 1) ^ 3 ≠ (9 * t ^ 4) ^ 3 := fun heq ↦ by
    have := Nat.pow_left_injective (by decide : 3 ≠ 0) heq; omega
  rw [cubeGen_def, repAbsFinsetK_of_two_le_lt hy2 hxy, hdiff]
  exact ⟨hne1, ne_of_lt hxy, ne_of_lt (Nat.pow_lt_pow_left (by omega) (by decide)),
    by simp, by simp, by simp⟩

/-- Distinct parameters `t₁, t₂ ≥ 1` in `cubeGen` generate distinct $K$-orbits. -/
theorem orbitK_cubeGen_inj {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (h : orbitK (cubeGen t₁) = orbitK (cubeGen t₂)) : t₁ = t₂ := by
  rw [cubeGen_def, cubeGen_def] at h
  rcases cubeGen_bounds ht₁ with ⟨hy1, hxy1⟩; rcases cubeGen_bounds ht₂ with ⟨hy2, hxy2⟩
  have := Nat.pow_left_injective (by decide : 3 ≠ 0) (fst_eq_of_orbitK_eq hy1 hxy1 hy2 hxy2 h)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    [have := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0);
     have := Nat.pow_lt_pow_left hgt (by decide : 4 ≠ 0)] <;> omega

end RepAbsAndPowers

section PrimeCycles

private lemma all_prime_of_six {a b c d e f : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c)
    (hd : Nat.Prime d) (he : Nat.Prime e) (hf : Nat.Prime f) :
    ∀ m ∈ ({a, b, c, d, e, f} : Finset ℕ), Nat.Prime m := by
  intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma repAbsFinsetK_eq_and_prime {p : ℤ × ℤ} {a b c d e f : ℕ}
    (heq : repAbsFinsetK p = {a, b, c, d, e, f})
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c)
    (hd : Nat.Prime d) (he : Nat.Prime e) (hf : Nat.Prime f) :
    repAbsFinsetK p = {a, b, c, d, e, f} ∧ ∀ m ∈ repAbsFinsetK p, Nat.Prime m :=
  ⟨heq, heq ▸ all_prime_of_six ha hb hc hd he hf⟩

/-- Concrete prime-only cycle: $\mathcal{R}_K^{|\cdot|}(13, 31) = \{11, 13, 17, 19, 29, 31\}$. -/
theorem repAbsFinsetK_13_31 : repAbsFinsetK (13, 31) = {11, 13, 17, 19, 29, 31} := by
  rw [repAbsFinsetK_def]; decide

/-- Every natural number in `repAbsFinsetK (13, 31)` is prime. -/
theorem prime_of_mem_repAbsFinsetK_13_31 : ∀ m ∈ repAbsFinsetK (13, 31), Nat.Prime m :=
  repAbsFinsetK_13_31 ▸ all_prime_of_six (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Four concrete prime-only six-point cycles: `(13, 31)`, `(103, 109)`, `(601, 1033)`, and
`(8431, 9859)`. -/
theorem repAbsFinsetK_prime_examples :
    (repAbsFinsetK (13, 31) = {11, 13, 17, 19, 29, 31} ∧
      ∀ m ∈ repAbsFinsetK (13, 31), Nat.Prime m) ∧
    (repAbsFinsetK (103, 109) = {5, 7, 101, 103, 107, 109} ∧
      ∀ m ∈ repAbsFinsetK (103, 109), Nat.Prime m) ∧
    (repAbsFinsetK (601, 1033) = {431, 433, 599, 601, 1031, 1033} ∧
      ∀ m ∈ repAbsFinsetK (601, 1033), Nat.Prime m) ∧
    (repAbsFinsetK (8431, 9859) = {1427, 1429, 8429, 8431, 9857, 9859} ∧
      ∀ m ∈ repAbsFinsetK (8431, 9859), Nat.Prime m) :=
  ⟨⟨repAbsFinsetK_13_31, prime_of_mem_repAbsFinsetK_13_31⟩,
   repAbsFinsetK_eq_and_prime (by rw [repAbsFinsetK_def]; decide)
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   repAbsFinsetK_eq_and_prime (by rw [repAbsFinsetK_def]; decide)
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   repAbsFinsetK_eq_and_prime (by rw [repAbsFinsetK_def]; decide)
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Seven initial prime-only cycle pairs `(7, 13)`, `(13, 19)`, `(19, 31)`, `(31, 43)`,
`(43, 61)`, `(61, 73)`, and `(73, 103)` represent only prime numbers. -/
theorem prime_of_mem_repAbsFinsetK_initial_pairs :
    (∀ m ∈ repAbsFinsetK (7, 13), Nat.Prime m) ∧ (∀ m ∈ repAbsFinsetK (13, 19), Nat.Prime m) ∧
    (∀ m ∈ repAbsFinsetK (19, 31), Nat.Prime m) ∧ (∀ m ∈ repAbsFinsetK (31, 43), Nat.Prime m) ∧
    (∀ m ∈ repAbsFinsetK (43, 61), Nat.Prime m) ∧ (∀ m ∈ repAbsFinsetK (61, 73), Nat.Prime m) ∧
    (∀ m ∈ repAbsFinsetK (73, 103), Nat.Prime m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [repAbsFinsetK_def]
     exact all_prime_of_six (by norm_num) (by norm_num) (by norm_num)
       (by norm_num) (by norm_num) (by norm_num))

/-- The finite set $\mathcal{G}(T)$ of pairs $(p, q)$ with $2 \le p \le q \le T$ whose
represented absolute-value set consists exclusively of prime numbers. -/
def primeCyclePairs (T : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 T ×ˢ Finset.Icc 2 T).filter fun pq ↦
    pq.1 ≤ pq.2 ∧ ∀ m ∈ repAbsFinsetK ((pq.1 : ℤ), (pq.2 : ℤ)), Nat.Prime m

/-- Defining formula for `primeCyclePairs`. -/
theorem primeCyclePairs_def (T : ℕ) :
    primeCyclePairs T = (Finset.Icc 2 T ×ˢ Finset.Icc 2 T).filter fun pq ↦
      pq.1 ≤ pq.2 ∧ ∀ m ∈ repAbsFinsetK ((pq.1 : ℤ), (pq.2 : ℤ)), Nat.Prime m := by
  rfl

/-- Membership characterization of `primeCyclePairs T`. -/
@[simp]
theorem mem_primeCyclePairs_iff (T : ℕ) (pq : ℕ × ℕ) :
    pq ∈ primeCyclePairs T ↔
      2 ≤ pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.2 ≤ T ∧
        ∀ m ∈ repAbsFinsetK ((pq.1 : ℤ), (pq.2 : ℤ)), Nat.Prime m := by
  rw [primeCyclePairs_def]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun ⟨⟨⟨h1, _⟩, ⟨_, h4⟩⟩, h5, h6⟩ ↦ ⟨h1, h5, h4, h6⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, by omega⟩, ⟨by omega, h3⟩⟩, h2, h4⟩⟩

/-- Every pair `(p, q) ∈ primeCyclePairs T` satisfies `p ≥ 7`, `p < q`, and forms three twin-prime
pairs `(p - 2, p)`, `(q - 2, q)`, and `(q - p - 1, q - p + 1)`. -/
theorem primeCyclePairs_twin_prime_cond {T p q : ℕ} (h : (p, q) ∈ primeCyclePairs T) :
    7 ≤ p ∧ p < q ∧ Nat.Prime p ∧ Nat.Prime (p - 2) ∧ Nat.Prime q ∧ Nat.Prime (q - 2) ∧
      Nat.Prime (q - p - 1) ∧ Nat.Prime (q - p + 1) := by
  simp only [mem_primeCyclePairs_iff] at h; rcases h with ⟨hp2, hpq, _, hall⟩
  have hp_lt : p < q := hpq.lt_of_ne (by
    rintro rfl; exact absurd (hall 1 (by rw [repAbsFinsetK_def]; simp)) Nat.not_prime_one)
  rw [← repAbsFinsetK_swap, repAbsFinsetK_of_two_le_lt hp2 hp_lt] at hall
  have hp : Nat.Prime p := hall p (by simp); have hp_sub : Nat.Prime (p - 2) := hall _ (by simp)
  have hq : Nat.Prime q := hall q (by simp); have hq_sub : Nat.Prime (q - 2) := hall _ (by simp)
  have hd_sub : Nat.Prime (q - p - 1) := hall _ (by simp)
  have hd_add : Nat.Prime (q - p + 1) := hall _ (by simp)
  have : 4 ≤ p := by have := hp_sub.two_le; omega
  have : p ≠ 4 := by rintro rfl; norm_num at hp
  have : p ≠ 6 := by rintro rfl; norm_num at hp
  have : p ≠ 5 := by
    rintro rfl
    have : 7 ≤ q := by have : q ≠ 6 := (by rintro rfl; norm_num at hq); omega
    have hmod3 : ∀ n, Nat.Prime n → 3 < n → n % 3 ≠ 0 := fun n hn h3 h0 ↦ by
      rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have := hmod3 q hq (by omega); have := hmod3 (q - 2) hq_sub (by omega)
    rcases (Nat.dvd_prime hd_add).mp (show 3 ∣ q - 5 + 1 by omega) with h1 | h3
    · omega
    · have hq7 : q = 7 := by omega
      subst hq7; norm_num at hd_sub
  exact ⟨by omega, hp_lt, hp, hp_sub, hq, hq_sub, hd_sub, hd_add⟩

private lemma infinite_orbitK_three_powers {d : ℕ} {g : ℕ → ℤ × ℤ} {a b c : ℕ → ℕ}
    (hinj : Function.Injective (fun k ↦ orbitK (g k)))
    (hspec : ∀ k, (a k) ^ d ≠ (b k) ^ d ∧ (a k) ^ d ≠ (c k) ^ d ∧ (b k) ^ d ≠ (c k) ^ d ∧
      (a k) ^ d ∈ repAbsFinsetK (g k) ∧ (b k) ^ d ∈ repAbsFinsetK (g k) ∧
      (c k) ^ d ∈ repAbsFinsetK (g k)) :
    {O : Set (ℤ × ℤ) | ∃ p, O = orbitK p ∧ ∃ S : Finset ℕ, S.card = 3 ∧
      (S : Set ℕ) ⊆ repAbsSetK p ∧ ∀ m ∈ S, ∃ x : ℕ, x ^ d = m}.Infinite := by
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨k, rfl⟩; rcases hspec k with ⟨h1, h2, h3, m1, m2, m3⟩
  refine ⟨g k, rfl, {(a k) ^ d, (b k) ^ d, (c k) ^ d}, card_triple_of_ne h1 h2 h3, ?_, ?_⟩
  · intro m hm; rw [← coe_repAbsFinsetK, Finset.mem_coe]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> assumption
  · intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;>
      first | exact ⟨a k, rfl⟩ | exact ⟨b k, rfl⟩ | exact ⟨c k, rfl⟩

/-- There are infinitely many distinct $K$-orbits whose represented absolute values include three
distinct squares. -/
theorem infinite_orbitK_three_squares :
    {O : Set (ℤ × ℤ) | ∃ p, O = orbitK p ∧ ∃ S : Finset ℕ, S.card = 3 ∧
      (S : Set ℕ) ⊆ repAbsSetK p ∧ ∀ m ∈ S, ∃ a : ℕ, a ^ 2 = m}.Infinite :=
  infinite_orbitK_three_powers (g := fun k ↦ squareGen1 (k + 2))
    (a := fun k ↦ 2 * (k + 2)) (b := fun k ↦ 2 * (k + 2) ^ 2) (c := fun k ↦ 2 * (k + 2) ^ 2 + 1)
    (fun _ _ h ↦ by have := orbitK_squareGen1_inj (by omega) (by omega) h; omega)
    (fun k ↦ by
      have h := squareGen1_three_squares (by omega : 2 ≤ k + 2)
      exact ⟨ne_of_lt h.1, ne_of_lt (lt_trans h.1 h.2.1), ne_of_lt h.2.1,
        h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)

/-- There are infinitely many distinct $K$-orbits whose represented absolute values include three
distinct cubes. -/
theorem infinite_orbitK_three_cubes :
    {O : Set (ℤ × ℤ) | ∃ p, O = orbitK p ∧ ∃ S : Finset ℕ, S.card = 3 ∧
      (S : Set ℕ) ⊆ repAbsSetK p ∧ ∀ m ∈ S, ∃ a : ℕ, a ^ 3 = m}.Infinite :=
  infinite_orbitK_three_powers (g := fun k ↦ cubeGen (k + 1))
    (a := fun k ↦ 9 * (k + 1) ^ 3 + 1) (b := fun k ↦ 9 * (k + 1) ^ 4)
    (c := fun k ↦ 9 * (k + 1) ^ 4 + 3 * (k + 1))
    (fun _ _ h ↦ by have := orbitK_cubeGen_inj (by omega) (by omega) h; omega)
    (fun k ↦ cubeGen_three_cubes (by omega : 1 ≤ k + 1))

/-- There exists a six-point $K$-orbit whose six represented absolute values are all prime,
witnessed by `(13, 31)`. -/
theorem exists_orbitK_all_prime :
    ∃ p : ℤ × ℤ, (orbitKFinset p).card = 6 ∧ (repAbsFinsetK p).card = 6 ∧
      ∀ m ∈ repAbsSetK p, Nat.Prime m :=
  ⟨(13, 31), by rw [orbitKFinset_card_eq_six_iff, onKDegenerateLine_iff]; omega,
    by rw [repAbsFinsetK_13_31]; decide,
    fun m hm ↦ prime_of_mem_repAbsFinsetK_13_31 m (by rwa [← coe_repAbsFinsetK] at hm)⟩

/-- Part (3) of the $K$-trajectory theorem: there are infinitely many distinct $K$-orbits
representing three squares, infinitely many representing three cubes, and a six-point $K$-orbit
whose six represented absolute values are all prime. -/
theorem theoremK_three :
    {O : Set (ℤ × ℤ) | ∃ p, O = orbitK p ∧ ∃ S : Finset ℕ, S.card = 3 ∧
      (S : Set ℕ) ⊆ repAbsSetK p ∧ ∀ m ∈ S, ∃ a : ℕ, a ^ 2 = m}.Infinite ∧
    {O : Set (ℤ × ℤ) | ∃ p, O = orbitK p ∧ ∃ S : Finset ℕ, S.card = 3 ∧
      (S : Set ℕ) ⊆ repAbsSetK p ∧ ∀ m ∈ S, ∃ a : ℕ, a ^ 3 = m}.Infinite ∧
    ∃ p : ℤ × ℤ, (orbitKFinset p).card = 6 ∧ (repAbsFinsetK p).card = 6 ∧
      ∀ m ∈ repAbsSetK p, Nat.Prime m :=
  ⟨infinite_orbitK_three_squares, infinite_orbitK_three_cubes, exists_orbitK_all_prime⟩

end PrimeCycles

end Papers.arxiv_2403_14894
