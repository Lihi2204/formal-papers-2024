module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, W. Kyle Beatty, "On the
   Diameter of Undirected Cayley Graphs of Finite Abelian Groups", arXiv:2406.04045,
   https://arxiv.org/abs/2406.04045, DOI: https://doi.org/10.2140/cnt.2025.14.1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04045.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Units

/-!
# Delannoy Upper Bound and Perfect $s$-Spanning Sets

This module formalizes the Delannoy number enumeration of bounded signed coefficient vectors,
the general upper bound on the order of a finite abelian group admitting an $s$-spanning
$m$-subset (Proposition 1.1 of Béla Bajnok and W. Kyle Beatty, *On the Diameter of Undirected
Cayley Graphs of Finite Abelian Groups*, `arXiv:2406.04045`), and the characterization and cyclic
singleton family of perfect $s$-spanning sets:

1. **Cardinality of signed coefficient balls**: We equip `SignedCoeff s A` with a `Fintype`
   instance via the integer box `Finset.Icc (-s : ℤ) s` and prove by induction on `m = A.card`
   and `s` using `Nat.delannoyNumber_succ_succ` that
   `Fintype.card (SignedCoeff s A) = Nat.delannoyNumber A.card s`.
2. **Delannoy upper bound (Proposition 1.1)**: Since `evalSigned : SignedCoeff s A → G` is
   surjective whenever `IsSpanningSet s A`, any finite abelian group `G` with an $s$-spanning
   subset `A` (equivalently `(SimpleGraph.addCayley (A : Set G)).ediam ≤ s`, or `.diam = s` for
   `1 ≤ s`) satisfies `Fintype.card G ≤ Nat.delannoyNumber A.card s`. We also record the
   one-indexed Delannoy recurrence for `1 ≤ m` and `1 ≤ s`.
3. **Perfect $s$-spanning sets**: A finite subset `A : Finset G` is a perfect $s$-spanning set
   if and only if `IsSpanningSet s A` and `Fintype.card G = Nat.delannoyNumber A.card s`. In
   particular, for every `1 ≤ s` and every `a : ZMod (2 * s + 1)` coprime to `2 * s + 1`, the
   singleton `{a}` is a perfect $s$-spanning set of `ZMod (2 * s + 1)`.

## Main declarations

* `Papers.arxiv_2406_04045.instFintypeSignedCoeff`,
  `Papers.arxiv_2406_04045.card_signedCoeff`: `Fintype` structure and Delannoy cardinality
  formula for `SignedCoeff s A`.
* `Papers.arxiv_2406_04045.card_le_delannoyNumber_of_isSpanningSet`,
  `Papers.arxiv_2406_04045.card_le_delannoyNumber_of_ediam_le`,
  `Papers.arxiv_2406_04045.card_le_delannoyNumber_of_diam_eq`,
  `Papers.arxiv_2406_04045.delannoyNumber_recurrence`: Proposition 1.1 and the Delannoy
  recurrence.
* `Papers.arxiv_2406_04045.isPerfectSpanningSet_iff_isSpanningSet_and_card`,
  `Papers.arxiv_2406_04045.isPerfectSpanningSet_singleton_zmod`: cardinality equivalence for
  perfect $s$-spanning sets and the cyclic singleton base case.

## Source correspondence

* Proposition 1.1 (`\label{diameter a(m,s)}`, `main.tex:88-93`):
  `card_le_delannoyNumber_of_isSpanningSet`, `card_le_delannoyNumber_of_ediam_le`,
  `card_le_delannoyNumber_of_diam_eq`.
* Delannoy recurrence (`main.tex:95`): `delannoyNumber_recurrence`.
* Perfect $s$-spanning sets (`main.tex:140-142, 205`):
  `isPerfectSpanningSet_iff_isSpanningSet_and_card`, `isPerfectSpanningSet_singleton_zmod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_04045

open Finset PaperLib SimpleGraph

/-! ### Delannoy Enumeration of Signed Coefficient Vectors -/

section SignedCoeffCard

private abbrev FinDelannoyBall (m s : ℕ) : Type :=
  { c : Fin m → ℤ // (∑ i : Fin m, |c i|) ≤ (s : ℤ) }

private def finDelannoyBallEquivBox (m s : ℕ) :
    FinDelannoyBall m s ≃
      { c : Fin m → Finset.Icc (-(s : ℤ)) s // (∑ i : Fin m, |(c i : ℤ)|) ≤ (s : ℤ) } where
  toFun c :=
    ⟨fun i ↦ ⟨c.1 i, Finset.mem_Icc.mpr (abs_le.mp <| by
      have hi : |c.1 i| ≤ ∑ j : Fin m, |c.1 j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (c.1 j)) (Finset.mem_univ i)
      exact hi.trans c.2)⟩, c.2⟩
  invFun c := ⟨fun i ↦ (c.1 i : ℤ), c.2⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

private instance instFintypeFinDelannoyBall (m s : ℕ) : Fintype (FinDelannoyBall m s) :=
  Fintype.ofEquiv _ (finDelannoyBallEquivBox m s).symm

/-- Canonical `Fintype` instance on `SignedCoeff s A` via the bounded integer box
`Finset.Icc (-s : ℤ) s`. -/
instance instFintypeSignedCoeff {G : Type*} [DecidableEq G]
    (s : ℕ) (A : Finset G) : Fintype (SignedCoeff s A) :=
  Fintype.ofEquiv
    { c : A → Finset.Icc (-(s : ℤ)) s // (∑ a : A, |(c a : ℤ)|) ≤ (s : ℤ) }
    { toFun := fun c ↦ ⟨fun a ↦ (c.1 a : ℤ), c.2⟩
      invFun := fun c ↦
        ⟨fun a ↦ ⟨c.1 a, Finset.mem_Icc.mpr (abs_le.mp <| by
          have ha : |c.1 a| ≤ ∑ x : A, |c.1 x| :=
            Finset.single_le_sum (fun x _ ↦ abs_nonneg (c.1 x)) (Finset.mem_univ a)
          exact ha.trans c.2)⟩, c.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

private noncomputable def signedCoeffEquivFin {G : Type*} (s : ℕ) (A : Finset G) :
    SignedCoeff s A ≃ FinDelannoyBall A.card s :=
  let e : A ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  { toFun := fun c ↦ ⟨fun i ↦ c.1 (e.symm i), by
      have hcomp : ∑ i : Fin A.card, |c.1 (e.symm i)| = ∑ a : A, |c.1 a| :=
        Equiv.sum_comp e.symm (fun a : A ↦ |c.1 a|)
      rw [hcomp]
      exact c.2⟩
    invFun := fun c ↦ ⟨fun a ↦ c.1 (e a), by
      have hcomp : ∑ a : A, |c.1 (e a)| = ∑ i : Fin A.card, |c.1 i| :=
        Equiv.sum_comp e (fun i : Fin A.card ↦ |c.1 i|)
      rw [hcomp]
      exact c.2⟩
    left_inv := fun c ↦ Subtype.ext (funext fun a ↦ congrArg c.1 (e.symm_apply_apply a))
    right_inv := fun c ↦ Subtype.ext (funext fun i ↦ congrArg c.1 (e.apply_symm_apply i)) }

private lemma card_finDelannoyBall_zero_left (s : ℕ) :
    Fintype.card (FinDelannoyBall 0 s) = 1 := by
  have hunique : Unique (FinDelannoyBall 0 s) :=
    { default := ⟨fun i ↦ Fin.elim0 i, by simp⟩
      uniq := fun c ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
  exact Fintype.card_unique

private lemma card_finDelannoyBall_zero_right (m : ℕ) :
    Fintype.card (FinDelannoyBall m 0) = 1 := by
  have hunique : Unique (FinDelannoyBall m 0) :=
    { default := ⟨fun _ ↦ 0, by simp⟩
      uniq := fun c ↦ Subtype.ext (funext fun i ↦ by
        have hi : |c.1 i| ≤ ∑ j : Fin m, |c.1 j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (c.1 j)) (Finset.mem_univ i)
        have hle : |c.1 i| ≤ 0 := hi.trans (by simpa using c.2)
        exact abs_nonpos_iff.mp hle) }
  exact Fintype.card_unique

private def finDelannoyBallZeroHeadEquiv (m s : ℕ) :
    { x : FinDelannoyBall (m + 1) (s + 1) // x.1 0 = 0 } ≃ FinDelannoyBall m (s + 1) where
  toFun x := ⟨Fin.tail x.1.1, by
    have hsum := x.1.2
    rw [Fin.sum_univ_succ, x.2, abs_zero, zero_add] at hsum
    exact hsum⟩
  invFun y := ⟨⟨Fin.cons 0 y.1, by
    rw [Fin.sum_univ_succ, Fin.cons_zero, abs_zero, zero_add]
    exact y.2⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (funext fun i ↦ by
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact x.2.symm))
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

private def finDelannoyBallPosOneHeadEquiv (m s : ℕ) :
    { x : FinDelannoyBall (m + 1) (s + 1) // x.1 0 = 1 } ≃ FinDelannoyBall m s where
  toFun x := ⟨Fin.tail x.1.1, by
    have hsum := x.1.2
    rw [Fin.sum_univ_succ, x.2, abs_one] at hsum
    push_cast at hsum
    change 1 + ∑ i : Fin m, |x.1.1 i.succ| ≤ (s : ℤ) + 1 at hsum
    change ∑ i : Fin m, |x.1.1 i.succ| ≤ (s : ℤ)
    linarith⟩
  invFun y := ⟨⟨Fin.cons 1 y.1, by
    rw [Fin.sum_univ_succ, Fin.cons_zero, abs_one]
    push_cast
    change 1 + ∑ i : Fin m, |y.1 i| ≤ (s : ℤ) + 1
    linarith [y.2]⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (funext fun i ↦ by
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact x.2.symm))
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

private def finDelannoyBallNegOneHeadEquiv (m s : ℕ) :
    { x : FinDelannoyBall (m + 1) (s + 1) // x.1 0 = -1 } ≃ FinDelannoyBall m s where
  toFun x := ⟨Fin.tail x.1.1, by
    have hsum := x.1.2
    rw [Fin.sum_univ_succ, x.2] at hsum
    norm_num at hsum
    push_cast at hsum
    change 1 + ∑ i : Fin m, |x.1.1 i.succ| ≤ (s : ℤ) + 1 at hsum
    change ∑ i : Fin m, |x.1.1 i.succ| ≤ (s : ℤ)
    linarith⟩
  invFun y := ⟨⟨Fin.cons (-1) y.1, by
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    norm_num
    change 1 + ∑ i : Fin m, |y.1 i| ≤ (s : ℤ) + 1
    linarith [y.2]⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (funext fun i ↦ by
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact x.2.symm))
  right_inv _ := Subtype.ext (funext fun _ ↦ rfl)

private def shrinkHead (v : ℤ) : ℤ :=
  if 0 < v then v - 1 else v + 1

private def expandHead (v : ℤ) : ℤ :=
  if 0 < v then v + 1 else v - 1

private lemma shrinkHead_ne_zero {v : ℤ} (hv : 2 ≤ |v|) : shrinkHead v ≠ 0 := by
  dsimp [shrinkHead]
  rcases le_abs.mp hv with hpos | hneg
  · rw [ite_eq_left_iff.mpr (by omega)]
    omega
  · rw [ite_eq_right_iff.mpr (by omega)]
    omega

private lemma abs_shrinkHead {v : ℤ} (hv : 2 ≤ |v|) : |shrinkHead v| + 1 = |v| := by
  dsimp [shrinkHead]
  rcases le_abs.mp hv with hpos | hneg
  · rw [ite_eq_left_iff.mpr (by omega), abs_of_pos (by omega), abs_of_pos (by omega)]
    omega
  · rw [ite_eq_right_iff.mpr (by omega), abs_of_neg (by omega), abs_of_neg (by omega)]
    omega

private lemma two_le_abs_expandHead {v : ℤ} (hv : v ≠ 0) : 2 ≤ |expandHead v| := by
  dsimp [expandHead]
  rcases lt_trichotomy v 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr (by omega), abs_of_neg (by omega)]
    omega
  · exact absurd rfl hv
  · rw [ite_eq_left_iff.mpr (by omega), abs_of_pos (by omega)]
    omega

private lemma abs_expandHead {v : ℤ} (hv : v ≠ 0) : |expandHead v| = |v| + 1 := by
  dsimp [expandHead]
  rcases lt_trichotomy v 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr (by omega), abs_of_neg (by omega), abs_of_neg hneg]
    omega
  · exact absurd rfl hv
  · rw [ite_eq_left_iff.mpr (by omega), abs_of_pos (by omega), abs_of_pos hpos]

private lemma expandHead_shrinkHead {v : ℤ} (hv : 2 ≤ |v|) : expandHead (shrinkHead v) = v := by
  dsimp [expandHead, shrinkHead]
  rcases le_abs.mp hv with hpos | hneg
  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    omega
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    omega

private lemma shrinkHead_expandHead (v : ℤ) : shrinkHead (expandHead v) = v := by
  dsimp [expandHead, shrinkHead]
  rcases lt_trichotomy v 0 with hneg | rfl | hpos
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    omega
  · norm_num
  · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    omega

private def finDelannoyBallLargeHeadEquiv (m s : ℕ) :
    { x : FinDelannoyBall (m + 1) (s + 1) // 2 ≤ |x.1 0| } ≃
      { z : FinDelannoyBall (m + 1) s // z.1 0 ≠ 0 } where
  toFun x :=
    ⟨⟨Fin.cons (shrinkHead (x.1.1 0)) (Fin.tail x.1.1), by
      have hsum := x.1.2
      rw [Fin.sum_univ_succ] at hsum ⊢
      have habs := abs_shrinkHead x.2
      push_cast at hsum
      change |x.1.1 0| + ∑ i : Fin m, |x.1.1 i.succ| ≤ (s : ℤ) + 1 at hsum
      change |shrinkHead (x.1.1 0)| + ∑ i : Fin m, |x.1.1 i.succ| ≤ (s : ℤ)
      linarith⟩, shrinkHead_ne_zero x.2⟩
  invFun z :=
    ⟨⟨Fin.cons (expandHead (z.1.1 0)) (Fin.tail z.1.1), by
      have hsum := z.1.2
      rw [Fin.sum_univ_succ] at hsum ⊢
      have habs := abs_expandHead z.2
      push_cast
      change |z.1.1 0| + ∑ i : Fin m, |z.1.1 i.succ| ≤ (s : ℤ) at hsum
      change |expandHead (z.1.1 0)| + ∑ i : Fin m, |z.1.1 i.succ| ≤ (s : ℤ) + 1
      linarith⟩, two_le_abs_expandHead z.2⟩
  left_inv x := Subtype.ext (Subtype.ext (funext fun i ↦ by
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact expandHead_shrinkHead x.2))
  right_inv z := Subtype.ext (Subtype.ext (funext fun i ↦ by
    refine Fin.cases ?_ (fun _ ↦ rfl) i
    exact shrinkHead_expandHead (z.1.1 0)))

private lemma card_finDelannoyBall_succ_succ (m s : ℕ) :
    Fintype.card (FinDelannoyBall (m + 1) (s + 1)) =
      Fintype.card (FinDelannoyBall (m + 1) s) +
        Fintype.card (FinDelannoyBall m (s + 1)) +
        Fintype.card (FinDelannoyBall m s) := by
  classical
  have hsplit_s :
      Fintype.card { z : FinDelannoyBall (m + 1) s // z.1 0 = 0 } +
        Fintype.card { z : FinDelannoyBall (m + 1) s // z.1 0 ≠ 0 } =
          Fintype.card (FinDelannoyBall (m + 1) s) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun z : FinDelannoyBall (m + 1) s ↦ z.1 0 = 0))
  have hzero_s :
      Fintype.card { z : FinDelannoyBall (m + 1) s // z.1 0 = 0 } =
        Fintype.card (FinDelannoyBall m s) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun z ↦ ⟨Fin.tail z.1.1, by
          have hsum := z.1.2
          rw [Fin.sum_univ_succ, z.2, abs_zero, zero_add] at hsum
          exact hsum⟩
        invFun := fun y ↦ ⟨⟨Fin.cons 0 y.1, by
          rw [Fin.sum_univ_succ, Fin.cons_zero, abs_zero, zero_add]
          exact y.2⟩, rfl⟩
        left_inv := fun z ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
          refine Fin.cases ?_ (fun _ ↦ rfl) i
          exact z.2.symm))
        right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  have hsplit_zero :
      Fintype.card { x : FinDelannoyBall (m + 1) (s + 1) // x.1 0 = 0 } +
        Fintype.card { x : FinDelannoyBall (m + 1) (s + 1) // x.1 0 ≠ 0 } =
          Fintype.card (FinDelannoyBall (m + 1) (s + 1)) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr
      (Equiv.sumCompl (fun x : FinDelannoyBall (m + 1) (s + 1) ↦ x.1 0 = 0))
  let T1 := { x : FinDelannoyBall (m + 1) (s + 1) // x.1 0 ≠ 0 }
  have hsplit_one :
      Fintype.card { x : T1 // x.1.1 0 = 1 } + Fintype.card { x : T1 // x.1.1 0 ≠ 1 } =
        Fintype.card T1 := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun x : T1 ↦ x.1.1 0 = 1))
  let T2 := { x : T1 // x.1.1 0 ≠ 1 }
  have hsplit_neg_one :
      Fintype.card { x : T2 // x.1.1.1 0 = -1 } + Fintype.card { x : T2 // x.1.1.1 0 ≠ -1 } =
        Fintype.card T2 := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun x : T2 ↦ x.1.1.1 0 = -1))
  have hcard0 :
      Fintype.card { x : FinDelannoyBall (m + 1) (s + 1) // x.1 0 = 0 } =
        Fintype.card (FinDelannoyBall m (s + 1)) :=
    Fintype.card_congr (finDelannoyBallZeroHeadEquiv m s)
  have hcard1 :
      Fintype.card { x : T1 // x.1.1 0 = 1 } = Fintype.card (FinDelannoyBall m s) := by
    refine (Fintype.card_congr ?_).trans (Fintype.card_congr (finDelannoyBallPosOneHeadEquiv m s))
    exact
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, by omega⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcard_neg1 :
      Fintype.card { x : T2 // x.1.1.1 0 = -1 } = Fintype.card (FinDelannoyBall m s) := by
    refine (Fintype.card_congr ?_).trans (Fintype.card_congr (finDelannoyBallNegOneHeadEquiv m s))
    exact
      { toFun := fun x ↦ ⟨x.1.1.1, x.2⟩
        invFun := fun x ↦ ⟨⟨⟨x.1, by rw [x.2]; omega⟩, by rw [x.2]; omega⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hcard_large :
      Fintype.card { x : T2 // x.1.1.1 0 ≠ -1 } =
        Fintype.card { z : FinDelannoyBall (m + 1) s // z.1 0 ≠ 0 } := by
    refine (Fintype.card_congr ?_).trans (Fintype.card_congr (finDelannoyBallLargeHeadEquiv m s))
    exact
      { toFun := fun x ↦ ⟨x.1.1.1, by
          have h0 := x.1.1.2
          have h1 := x.1.2
          have hm1 := x.2
          rcases lt_trichotomy (x.1.1.1.1 0) 0 with hneg | hzero | hpos
          · rw [abs_of_neg hneg]
            omega
          · exact absurd hzero h0
          · rw [abs_of_pos hpos]
            omega⟩
        invFun := fun x ↦
          have h2 : 2 ≤ |x.1.1 0| := x.2
          ⟨⟨⟨x.1, by rcases le_abs.mp h2 with hpos | hneg <;> omega⟩, by
            dsimp only; rcases le_abs.mp h2 with hpos | hneg <;> omega⟩, by
            dsimp only; rcases le_abs.mp h2 with hpos | hneg <;> omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  dsimp only [T1, T2] at hsplit_one hsplit_neg_one hcard1 hcard_neg1 hcard_large
  omega

private lemma card_finDelannoyBall (m s : ℕ) :
    Fintype.card (FinDelannoyBall m s) = Nat.delannoyNumber m s := by
  induction m generalizing s with
  | zero =>
    rw [card_finDelannoyBall_zero_left, Nat.delannoyNumber_zero_left]
  | succ m ihm =>
    induction s with
    | zero =>
      rw [card_finDelannoyBall_zero_right, Nat.delannoyNumber_zero_right]
    | succ s ihs =>
      rw [card_finDelannoyBall_succ_succ, Nat.delannoyNumber_succ_succ, ihs, ihm (s + 1), ihm s]

/-- The number of signed coefficient vectors `c : A → ℤ` with `∑ a : A, |c a| ≤ s` equals the
Delannoy number `Nat.delannoyNumber A.card s`. -/
theorem card_signedCoeff {G : Type*} (s : ℕ) (A : Finset G)
    [Fintype (SignedCoeff s A)] :
    Fintype.card (SignedCoeff s A) = Nat.delannoyNumber A.card s := by
  rw [Fintype.card_congr (signedCoeffEquivFin s A), card_finDelannoyBall]

end SignedCoeffCard

/-! ### Proposition 1.1: Delannoy Upper Bound and Recurrence -/

section DelannoyUpperBound

/-- **Proposition 1.1 (`\label{diameter a(m,s)}`, `arXiv:2406.04045`)**:
If a finite abelian group `G` admits an $s$-spanning subset `A : Finset G`, then
`Fintype.card G ≤ Nat.delannoyNumber A.card s`. -/
theorem card_le_delannoyNumber_of_isSpanningSet {G : Type*} [AddCommGroup G] [Fintype G]
    {s : ℕ} {A : Finset G} (hA : IsSpanningSet s A) :
    Fintype.card G ≤ Nat.delannoyNumber A.card s := by
  classical
  have hsurj : Function.Surjective (evalSigned (s := s) (A := A)) := by
    intro g
    rcases hA g with ⟨c, hc, hsum⟩
    exact ⟨⟨c, hc⟩, hsum⟩
  calc
    Fintype.card G ≤ Fintype.card (SignedCoeff s A) := Fintype.card_le_of_surjective _ hsurj
    _ = Nat.delannoyNumber A.card s := card_signedCoeff s A

/-- **Proposition 1.1 (extended-diameter form)**:
If `(SimpleGraph.addCayley (A : Set G)).ediam ≤ s`, then
`Fintype.card G ≤ Nat.delannoyNumber A.card s`. -/
theorem card_le_delannoyNumber_of_ediam_le {G : Type*} [AddCommGroup G] [Fintype G]
    {s : ℕ} {A : Finset G} (h : (addCayley (A : Set G)).ediam ≤ s) :
    Fintype.card G ≤ Nat.delannoyNumber A.card s :=
  card_le_delannoyNumber_of_isSpanningSet (isSpanningSet_iff_ediam_addCayley_le.mpr h)

/-- **Proposition 1.1 (diameter-equality form, `main.tex:88-93`)**:
If `1 ≤ s`, `G` is nontrivial, and `(SimpleGraph.addCayley (A : Set G)).diam = s`, then
`Fintype.card G ≤ Nat.delannoyNumber A.card s`. -/
theorem card_le_delannoyNumber_of_diam_eq {G : Type*} [AddCommGroup G] [Fintype G] [Nontrivial G]
    {s : ℕ} {A : Finset G} (hs : 1 ≤ s) (h : (addCayley (A : Set G)).diam = s) :
    Fintype.card G ≤ Nat.delannoyNumber A.card s := by
  have hne_zero : (addCayley (A : Set G)).diam ≠ 0 := by omega
  have hne_top : (addCayley (A : Set G)).ediam ≠ ⊤ :=
    mt diam_eq_zero_iff_ediam_eq_top.mpr hne_zero
  have hed : (addCayley (A : Set G)).ediam ≤ s := by
    rw [← natCast_diam_eq_ediam_iff.mpr hne_top, h]
  exact card_le_delannoyNumber_of_ediam_le hed

/-- **Delannoy recurrence (`main.tex:95`)**:
For `1 ≤ m` and `1 ≤ s`, `a(m, s) = a(m, s - 1) + a(m - 1, s) + a(m - 1, s - 1)`. -/
theorem delannoyNumber_recurrence {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) :
    Nat.delannoyNumber m s =
      Nat.delannoyNumber m (s - 1) + Nat.delannoyNumber (m - 1) s +
        Nat.delannoyNumber (m - 1) (s - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_sub_one]
  exact Nat.delannoyNumber_succ_succ m' s'

end DelannoyUpperBound

/-! ### Perfect $s$-Spanning Sets -/

section PerfectSpanning

/-- A finite subset `A : Finset G` of a finite abelian group `G` is a perfect $s$-spanning set if
and only if `A` is an $s$-spanning set and `Fintype.card G = Nat.delannoyNumber A.card s`
(`main.tex:140, 205`). -/
theorem isPerfectSpanningSet_iff_isSpanningSet_and_card {G : Type*} [AddCommGroup G] [Fintype G]
    {s : ℕ} {A : Finset G} :
    IsPerfectSpanningSet s A ↔
      IsSpanningSet s A ∧ Fintype.card G = Nat.delannoyNumber A.card s := by
  classical
  constructor
  · intro h
    refine ⟨h.isSpanningSet, ?_⟩
    rw [← Fintype.card_of_bijective h, card_signedCoeff s A]
  · rintro ⟨hspan, hcard⟩
    have hsurj : Function.Surjective (evalSigned (s := s) (A := A)) := by
      intro g
      rcases hspan g with ⟨c, hc, hsum⟩
      exact ⟨⟨c, hc⟩, hsum⟩
    have hcard_eq : Fintype.card (SignedCoeff s A) = Fintype.card G := by
      rw [card_signedCoeff s A, hcard]
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩

/-- For every `1 ≤ s` and every `a : ZMod (2 * s + 1)` coprime to `2 * s + 1`, the singleton
`{a}` is a perfect $s$-spanning set of `ZMod (2 * s + 1)` (`main.tex:141`). -/
theorem isPerfectSpanningSet_singleton_zmod {s : ℕ} (hs : 1 ≤ s)
    {a : ZMod (2 * s + 1)} (ha : Nat.Coprime a.val (2 * s + 1)) :
    IsPerfectSpanningSet s ({a} : Finset (ZMod (2 * s + 1))) := by
  have hn_pos : 0 < 2 * s + 1 := by omega
  have hne_zero : NeZero (2 * s + 1) := ⟨Nat.ne_of_gt hn_pos⟩
  rw [isPerfectSpanningSet_iff_isSpanningSet_and_card]
  refine ⟨fun g ↦ ?_, ?_⟩
  · let u : (ZMod (2 * s + 1))ˣ := ZMod.unitOfCoprime a.val ha
    have hu : (u : ZMod (2 * s + 1)) = a := by
      change (a.val : ZMod (2 * s + 1)) = a
      exact ZMod.natCast_zmod_val a
    let q : ZMod (2 * s + 1) := ((u⁻¹ : (ZMod (2 * s + 1))ˣ) : ZMod (2 * s + 1)) * g
    have hqa : q * a = g := by
      dsimp [q]
      rw [← hu, mul_right_comm, Units.inv_mul, one_mul]
    have hq_lt : q.val < 2 * s + 1 := ZMod.val_lt q
    let l : ℤ := if q.val ≤ s then (q.val : ℤ) else (q.val : ℤ) - ((2 * s + 1 : ℕ) : ℤ)
    have hl_abs : |l| ≤ (s : ℤ) := by
      dsimp [l]
      split_ifs with hle
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr hle
      · rw [abs_of_nonpos (by omega)]
        omega
    have hl_cast : (l : ZMod (2 * s + 1)) = q := by
      dsimp [l]
      split_ifs with hle
      · exact ZMod.natCast_zmod_val q
      · have hzero : ((2 * (s : ℤ) + 1 : ℤ) : ZMod (2 * s + 1)) = 0 := by
          norm_cast
          exact ZMod.natCast_self (2 * s + 1)
        rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val q, hzero, sub_zero]
    refine ⟨fun _ ↦ l, ?_, ?_⟩
    · simp only [Finset.univ_unique, Finset.sum_singleton]
      exact hl_abs
    · simp only [Finset.univ_unique, Finset.sum_singleton, zsmul_eq_mul, hl_cast]
      exact hqa
  · rw [ZMod.card, Finset.card_singleton, Nat.delannoyNumber_one_left]

end PerfectSpanning

end Papers.arxiv_2406_04045
