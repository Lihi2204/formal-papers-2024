module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe, Aoi
   Murakami, Shoma Morimoto, "A Problem of Knot", arXiv:2409.02932 (v1),
   https://arxiv.org/abs/2409.02932. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.PDCode.LowCrossing
public import Papers.arxiv_2409_02932.Planarity
public import Papers.arxiv_2409_02932.ShadowIso

import Mathlib.Data.Fintype.Card
import TauCeti.KnotTheory.BraidWord.PDCode
import TauCeti.KnotTheory.PDCode.ClaspInsertion.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Basic
import TauCeti.KnotTheory.PDCode.Reidemeister.Three.Basic

/-!
# Classification of Canonical Trefoil and Figure-Eight Shadows (`arXiv:2409.02932v1`)

This module formalizes the complete crossing-assignment classifications for the two canonical
knot shadows of `arXiv:2409.02932v1`:

* The 3-crossing trefoil shadow `withTrefoilShadow` yields 2 trefoil knots (the two constant
  over/under assignments) and 6 trivial knots (via explicit Reidemeister II clasp reductions on
  `PDCode.kink`), together with generic shadow-isomorphism transfer
  (`classification_of_isShadowIso_trefoil`) and specialization to `A1E2` (`a1e2_classification`).
* The 4-crossing figure-eight shadow `withFigureEightShadow` yields 2 figure-eight knots (the two
  alternating assignments), 2 trefoil knots (via an explicit Reidemeister III + I reduction to
  `rightHandedTrefoilPDCode`), and 12 trivial knots (via an explicit Reidemeister II clasp
  reduction to the planar 2-crossing unknot diagram `fig8Base`), together with generic transfer
  (`classification_of_isShadowIso_figureEight`) and specialization to `D1D2`
  (`d1d2_classification`).

## Source correspondence

* `main.tex`:
  * Figures `\label{threecross}`, and Lemma `\label{lemmafortrefoil}`:
    `withTrefoilShadow`, `lemmafortrefoil_classification`, `a1e2_classification`.
  * Figures `\label{eightfigure}`, and Lemma `\label{lemmaforeightfig}`:
    `withFigureEightShadow`, `fig8Base`, `lemmaforeightfig_classification`, `d1d2_classification`.

## Formalization Notes

* Lemma `\label{lemmaforeightfig}` states `16` crossing choices decompose as `2` knots matching
  Figure `\label{trefoil}` and `"sixteen"` (meant `14`) trivial knots; in truth `2` are
  figure-eight knots (`withFigureEightShadow_isFigureEight_alt`,
  `withFigureEightShadow_isFigureEight_alt_mirror`), `2` are trefoil knots
  (`withFigureEightShadow_isTrefoil_true`, `withFigureEightShadow_isTrefoil_false`), and `12` are
  trivial knots (`lemmaforeightfig_classification`).

All declarations stay strictly inside `namespace Papers.arxiv_2409_02932`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_02932

open TauCeti Equiv Equiv.Perm

/-! ### Generic helpers for shadow-isomorphism, `insertClasp`, and `reidemeisterOne` -/

theorem isShadowIso_of_edgeFun {n m : ℕ} {D : PDCode n} {E : PDCode m}
    (hDhe : D.halfEdge = 1) (hEhe : E.halfEdge = 1)
    (hcc : D.crossinglessComponentCount = E.crossinglessComponentCount)
    (cross : Fin n ≃ Fin m) (r : Fin n → Fin 4)
    (fD : Fin (4 * n) → Fin (4 * n)) (fE : Fin (4 * m) → Fin (4 * m))
    (hfD : ∀ x, D.edgePair.val x = fD x) (hfE : ∀ y, E.edgePair.val y = fE y)
    (hmatch : ∀ (i : Fin n) (s : Fin 4),
      let j := (slotFin n).symm (fD (slotFin n (i, s)))
      fE (slotFin m (cross i, s + r i)) = slotFin m (cross j.1, j.2 + r j.1)) :
    IsShadowIso D E cross r := by
  rw [isShadowIso_iff]
  refine ⟨hDhe, hEhe, hcc, fun i s ↦ ?_⟩
  simpa only [hfD, hfE] using hmatch i s

private theorem insertClasp_halfEdge_eq_one {n : ℕ} {D : PDCode n} (hD : D.halfEdge = 1)
    (p q : Fin (4 * n)) (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) :
    (D.insertClasp p q b hqp hqe).halfEdge = 1 := by
  ext x
  obtain ⟨y, rfl⟩ := (PDCode.halfEdgeSuccEquiv (n + 1)).surjective x
  rcases y with z | s
  · obtain ⟨w, rfl⟩ := (PDCode.halfEdgeSuccEquiv n).surjective z
    rcases w with u | s
    · obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective u
      rw [PDCode.insertClasp_crossing_castSucc_castSucc, PDCode.crossing_apply, hD,
        Perm.one_apply, Perm.one_apply]
    · rw [PDCode.insertClasp_crossing_castSucc_last, Perm.one_apply]
  · rw [PDCode.insertClasp_crossing_last, Perm.one_apply]

private def insertClaspNat (f : ℕ → ℕ) (p q n x : ℕ) : ℕ :=
  if x < 4 * n then
    if x = p then 4 * n
    else if x = f p then 3 + 4 * (n + 1)
    else if x = q then 1 + 4 * n
    else if x = f q then 2 + 4 * (n + 1)
    else f x
  else if x < 4 * (n + 1) then
    match x - 4 * n with
    | 0 => p
    | 1 => q
    | 2 => 1 + 4 * (n + 1)
    | _ => 4 * (n + 1)
  else
    match x - 4 * (n + 1) with
    | 0 => 3 + 4 * n
    | 1 => 2 + 4 * n
    | 2 => f q
    | _ => f p

private theorem insertClasp_edgePair_val_eq {n : ℕ} (D : PDCode n) (p q : Fin (4 * n))
    (b : Bool) (hqp : q ≠ p) (hqe : q ≠ D.edgePair.val p) (f : ℕ → ℕ)
    (hf : ∀ x : Fin (4 * n), (D.edgePair.val x).1 = f x.1) (x : Fin (4 * (n + 2))) :
    ((D.insertClasp p q b hqp hqe).edgePair.val x).1 = insertClaspNat f p.1 q.1 n x.1 := by
  dsimp only [insertClaspNat]
  by_cases h1 : x.1 < 4 * n
  · have hx : x = PDCode.halfEdgeSuccEquiv (n + 1)
        (.inl (PDCode.halfEdgeSuccEquiv n (.inl ⟨x.1, h1⟩))) :=
      Fin.ext (by simp)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
    by_cases hxp : (⟨x.1, h1⟩ : Fin (4 * n)) = p
    · have hv : x.1 = p.1 := congrArg Fin.val hxp
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hv hn)]
      conv_lhs => rw [hx, hxp]
      simp
    · have hxpv : x.1 ≠ p.1 := fun h ↦ hxp (Fin.ext h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxpv)]
      by_cases hxep : (⟨x.1, h1⟩ : Fin (4 * n)) = D.edgePair.val p
      · have hv : x.1 = f p.1 := by rw [← hf p]; exact congrArg Fin.val hxep
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hv hn)]
        conv_lhs => rw [hx, hxep]
        rw [PDCode.insertClasp_edgePair_inl_inl_apply_self]
        simp
      · have hxepv : x.1 ≠ f p.1 := fun h ↦ hxep (Fin.ext (by rw [hf p]; exact h))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxepv)]
        by_cases hxq : (⟨x.1, h1⟩ : Fin (4 * n)) = q
        · have hv : x.1 = q.1 := congrArg Fin.val hxq
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hv hn)]
          conv_lhs => rw [hx, hxq]
          simp
        · have hxqv : x.1 ≠ q.1 := fun h ↦ hxq (Fin.ext h)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxqv)]
          by_cases hxeq : (⟨x.1, h1⟩ : Fin (4 * n)) = D.edgePair.val q
          · have hv : x.1 = f q.1 := by rw [← hf q]; exact congrArg Fin.val hxeq
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hv hn)]
            conv_lhs => rw [hx, hxeq]
            rw [PDCode.insertClasp_edgePair_inl_inl_apply_right]
            simp
          · have hxeqv : x.1 ≠ f q.1 := fun h ↦ hxeq (Fin.ext (by rw [hf q]; exact h))
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxeqv)]
            conv_lhs => rw [hx]
            rw [PDCode.insertClasp_edgePair_inl_inl_of_ne D p q b hqp hqe hxp hxep hxq hxeq]
            simp [hf]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : x.1 < 4 * (n + 1)
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn)]
      obtain ⟨s, hs⟩ : ∃ s : Fin 4, x.1 - 4 * n = s.1 := ⟨⟨x.1 - 4 * n, by omega⟩, rfl⟩
      conv_lhs =>
        rw [show x = PDCode.halfEdgeSuccEquiv (n + 1)
          (.inl (PDCode.halfEdgeSuccEquiv n (.inr s))) from Fin.ext (by simp; omega)]
      rw [hs]
      fin_cases s <;> dsimp only <;> simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      obtain ⟨s, hs⟩ : ∃ s : Fin 4, x.1 - 4 * (n + 1) = s.1 :=
        ⟨⟨x.1 - 4 * (n + 1), by omega⟩, rfl⟩
      conv_lhs =>
        rw [show x = PDCode.halfEdgeSuccEquiv (n + 1) (.inr s) from Fin.ext (by simp; omega)]
      rw [hs]
      fin_cases s <;> dsimp only <;> simp [hf]

theorem reidemeisterOne_halfEdge_eq_one {n : ℕ} {D : PDCode n} (hD : D.halfEdge = 1)
    (h : Fin (4 * n)) (b : Bool) : (D.reidemeisterOne h b).halfEdge = 1 := by
  rw [PDCode.reidemeisterOne_halfEdge, hD]
  ext x
  obtain ⟨y, rfl⟩ := (PDCode.halfEdgeSuccEquiv n).surjective x
  rcases y with u | s <;> simp

/-- Pure-`ℕ` edge-pairing function after performing a Reidemeister I kink insertion at `h`. -/
@[expose] def r1Nat (f : ℕ → ℕ) (h n x : ℕ) : ℕ :=
  if x < 4 * n then
    if x = h then 4 * n
    else if x = f h then 1 + 4 * n
    else f x
  else
    match x - 4 * n with
    | 0 => h
    | 1 => f h
    | 2 => 3 + 4 * n
    | _ => 2 + 4 * n

theorem reidemeisterOne_edgePair_val_eq {n : ℕ} (D : PDCode n) (h : Fin (4 * n))
    (b : Bool) (f : ℕ → ℕ) (hf : ∀ x : Fin (4 * n), (D.edgePair.val x).1 = f x.1)
    (x : Fin (4 * (n + 1))) :
    ((D.reidemeisterOne h b).edgePair.val x).1 = r1Nat f h.1 n x.1 := by
  dsimp only [r1Nat]
  by_cases h1 : x.1 < 4 * n
  · have hx : x = PDCode.halfEdgeSuccEquiv n (.inl ⟨x.1, h1⟩) := Fin.ext (by simp)
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h1 hn)]
    by_cases hxh : (⟨x.1, h1⟩ : Fin (4 * n)) = h
    · have hv : x.1 = h.1 := congrArg Fin.val hxh
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hv hn)]
      conv_lhs => rw [hx, hxh]
      simp
    · have hxhv : x.1 ≠ h.1 := fun he ↦ hxh (Fin.ext he)
      rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hxhv)]
      by_cases hxeh : (⟨x.1, h1⟩ : Fin (4 * n)) = D.edgePair.val h
      · have hv : x.1 = f h.1 := by rw [← hf h]; exact congrArg Fin.val hxeh
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hv hn)]
        conv_lhs => rw [hx, hxeh]
        rw [PDCode.reidemeisterOne_edgePair_inl_edgePair]
        simp
      · have hxehv : x.1 ≠ f h.1 := fun he ↦ hxeh (Fin.ext (by rw [hf h]; exact he))
        rw [ite_eq_right_iff.mpr (fun he ↦ absurd he hxehv)]
        conv_lhs => rw [hx]
        rw [PDCode.reidemeisterOne_edgePair_inl_of_ne D h b hxh hxeh]
        simp [hf]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h1)]
    obtain ⟨s, hs⟩ : ∃ s : Fin 4, x.1 - 4 * n = s.1 := ⟨⟨x.1 - 4 * n, by omega⟩, rfl⟩
    conv_lhs => rw [show x = PDCode.halfEdgeSuccEquiv n (.inr s) from Fin.ext (by simp; omega)]
    rw [hs]
    fin_cases s <;> dsimp only <;> simp [hf]

theorem gluedPDCode_edgePair_eq (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).edgePair = (gluedPDCode L R (fun _ ↦ false)).edgePair := by
  apply Subtype.ext; apply Equiv.ext; intro x; simp

theorem gluedPDCode_crossingless_eq (L R : EndType)
    (b : Fin (L.crossingCount + R.crossingCount) → Bool) :
    (gluedPDCode L R b).crossinglessComponentCount =
      (gluedPDCode L R (fun _ ↦ false)).crossinglessComponentCount := by
  simp

/-! ### Part A: The 3-crossing trefoil shadow and `A1E2` -/

/-- Explicit arc-pairing map `[11, 10, 5, 4, 3, 2, 9, 8, 7, 6, 1, 0]` for the 3-crossing
trefoil shadow. -/
@[expose] def trefoilMatchFun (x : Fin 12) : Fin 12 :=
  ⟨match x.1 with
    | 0 => 11 | 1 => 10 | 2 => 5  | 3 => 4  | 4 => 3  | 5 => 2
    | 6 => 9  | 7 => 8  | 8 => 7  | 9 => 6  | 10 => 1 | _ => 0,
   by fin_cases x <;> decide⟩

private def trefoilEdgePerm : Perm (Fin 12) :=
  ⟨trefoilMatchFun, trefoilMatchFun, by decide, by decide⟩

/-- The canonical perfect matching on `Fin 12` of the 3-crossing trefoil shadow. -/
def trefoilEdgePair : PerfectMatching (Fin 12) :=
  PerfectMatching.mk trefoilEdgePerm (by decide) (by decide)

/-- Family of the 8 diagrams on the canonical 3-crossing trefoil shadow, indexed by
`b : Fin 3 → Bool`. -/
def withTrefoilShadow (b : Fin 3 → Bool) : PDCode 3 where
  halfEdge := 1
  edgePair := trefoilEdgePair
  crossinglessComponentCount := 0
  overPair := b

@[simp] theorem withTrefoilShadow_halfEdge (b : Fin 3 → Bool) :
    (withTrefoilShadow b).halfEdge = 1 := by
  rw [withTrefoilShadow]

@[simp] theorem withTrefoilShadow_crossinglessComponentCount (b : Fin 3 → Bool) :
    (withTrefoilShadow b).crossinglessComponentCount = 0 := by
  rw [withTrefoilShadow]

@[simp] theorem withTrefoilShadow_overPair (b : Fin 3 → Bool) (i : Fin 3) :
    (withTrefoilShadow b).overPair i = b i := by
  rw [withTrefoilShadow]

@[simp] theorem withTrefoilShadow_edgePair_apply (b : Fin 3 → Bool) (x : Fin 12) :
    (withTrefoilShadow b).edgePair.val x = trefoilMatchFun x := by
  dsimp only [withTrefoilShadow, trefoilEdgePair]
  rw [PerfectMatching.val_mk]
  rfl

theorem withTrefoilShadow_edgePair (b : Fin 3 → Bool) :
    (withTrefoilShadow b).edgePair = (withTrefoilShadow (fun _ ↦ false)).edgePair := by
  rw [withTrefoilShadow, withTrefoilShadow]

theorem withTrefoilShadow_false_eq :
    withTrefoilShadow (fun _ ↦ false) = rightHandedTrefoilPDCode.toPDCode := by
  apply PDCode.ext
  · rw [withTrefoilShadow_halfEdge, rightHandedTrefoilPDCode_halfEdge]
  · apply Subtype.ext; apply Equiv.ext; intro x
    obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 3).surjective x
    rw [withTrefoilShadow_edgePair_apply, rightHandedTrefoilPDCode_edgePair_apply]
    fin_cases i <;> fin_cases s <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rightHandedTrefoilArcPair_pairs] <;>
      rw [← slotFin_eq_crossingSlotEquiv] <;> decide
  · rw [withTrefoilShadow_crossinglessComponentCount,
      rightHandedTrefoilPDCode_crossinglessComponentCount]
  · funext i; rw [withTrefoilShadow_overPair, rightHandedTrefoilPDCode_overPair]

theorem withTrefoilShadow_vec_false_eq :
    withTrefoilShadow ![false, false, false] = rightHandedTrefoilPDCode.toPDCode := by
  rw [show (![false, false, false] : Fin 3 → Bool) = fun _ ↦ false by
    funext i; fin_cases i <;> rfl]
  exact withTrefoilShadow_false_eq

theorem withTrefoilShadow_vec_true_eq :
    withTrefoilShadow ![true, true, true] = rightHandedTrefoilPDCode.toPDCode.mirror := by
  rw [← withTrefoilShadow_false_eq]
  apply PDCode.ext
  · simp
  · rw [PDCode.mirror_edgePair, withTrefoilShadow_edgePair]
  · simp
  · funext i; fin_cases i <;> simp

theorem withTrefoilShadow_isTrefoil_false :
    IsTrefoilKnot (withTrefoilShadow ![false, false, false]) := by
  rw [isTrefoilKnot_def, withTrefoilShadow_vec_false_eq]
  exact Or.inl (.refl _)

theorem withTrefoilShadow_isTrefoil_true :
    IsTrefoilKnot (withTrefoilShadow ![true, true, true]) := by
  rw [isTrefoilKnot_def, withTrefoilShadow_vec_true_eq]
  exact Or.inr (.refl _)

private def kinkNat (x : ℕ) : ℕ :=
  match x with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2

private theorem kink_edgePair_val_eq (x : Fin 4) :
    (PDCode.kink.edgePair.val x).1 = kinkNat x.1 := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 1).surjective x
  rw [PDCode.kink_edgePair_apply, ← slotFin_eq_crossingSlotEquiv, PDCode.slotSmoothing_true]
  fin_cases i; fin_cases s <;> decide

/-- Half-edge `3` is distinct from the partner of half-edge `0` in `PDCode.kink`. -/
theorem kink_three_ne_edgePair_zero : (3 : Fin 4) ≠ PDCode.kink.edgePair.val 0 := by
  rw [Fin.ne_iff_vne, kink_edgePair_val_eq 0]; decide

private def kinkClaspEdgeFun (x : Fin 12) : Fin 12 :=
  ⟨insertClaspNat kinkNat 0 3 1 x.1, by fin_cases x <;> decide⟩

private theorem kink_insertClasp_edgePair_apply (b : Bool) (x : Fin 12) :
    (PDCode.kink.insertClasp 0 3 b (by decide) kink_three_ne_edgePair_zero).edgePair.val x =
      kinkClaspEdgeFun x := by
  apply Fin.ext
  exact insertClasp_edgePair_val_eq PDCode.kink 0 3 b _ _ kinkNat kink_edgePair_val_eq x

private theorem kink_insertClasp_isShadowIso (b : Bool) :
    IsShadowIso (PDCode.kink.insertClasp 0 3 b (by decide) kink_three_ne_edgePair_zero)
      (withTrefoilShadow (fun _ ↦ false)) (Equiv.refl (Fin 3)) ![3, 0, 0] :=
  isShadowIso_of_edgeFun (insertClasp_halfEdge_eq_one PDCode.kink_halfEdge 0 3 b _ _)
    (withTrefoilShadow_halfEdge _) (by simp) _ _ kinkClaspEdgeFun trefoilMatchFun
    (kink_insertClasp_edgePair_apply b) (withTrefoilShadow_edgePair_apply _) (by decide)

private theorem kink_face_zero_three :
    PDCode.kink.face (PDCode.kink.edgePair.val 0) = PDCode.kink.face 3 := by
  have h0 : (0 : Fin 4) = PDCode.kink.halfEdge (PDCode.crossingSlotEquiv 1 (0, 0)) := by
    rw [PDCode.kink_halfEdge, Perm.one_apply, ← slotFin_eq_crossingSlotEquiv]; decide
  have h1 : (1 : Fin 4) = PDCode.kink.halfEdge (PDCode.crossingSlotEquiv 1 (0, 1)) := by
    rw [PDCode.kink_halfEdge, Perm.one_apply, ← slotFin_eq_crossingSlotEquiv]; decide
  have he0 : PDCode.kink.edgePair.val 0 = 1 := by
    rw [h0, PDCode.kink_halfEdge, Perm.one_apply, PDCode.kink_edgePair_apply,
      PDCode.slotSmoothing_true, ← slotFin_eq_crossingSlotEquiv]
    decide
  have he2 : PDCode.kink.edgePair.val (PDCode.kink.crossing 0 2) = 3 := by
    rw [PDCode.crossing_apply, PDCode.kink_halfEdge, Perm.one_apply, PDCode.kink_edgePair_apply,
      PDCode.slotSmoothing_true, ← slotFin_eq_crossingSlotEquiv]
    decide
  rw [he0, PDCode.face_eq_face_iff]
  refine ⟨1, ?_⟩
  rw [zpow_one, PDCode.facePerm_apply]
  conv_lhs => rw [h1, PDCode.crossingRotation_crossing]
  exact he2

theorem kink_insertClasp_isTrivial (b : Bool) :
    IsTrivialKnot (PDCode.kink.insertClasp 0 3 b (by decide) kink_three_ne_edgePair_zero) := by
  have heq := PDCode.reidemeisterEquiv_insertClasp PDCode.kink 0 3 b
    (by decide) kink_three_ne_edgePair_zero (Or.inl kink_face_zero_three)
  exact (isTrivialKnot_def _).mpr (heq.symm.trans PDCode.reidemeisterEquiv_kink_unknot)

theorem kink_mirror_insertClasp_isTrivial (b : Bool) :
    IsTrivialKnot (PDCode.kink.mirror.insertClasp 0 3 b (by decide)
      (by rw [PDCode.mirror_edgePair]; exact kink_three_ne_edgePair_zero)) := by
  rw [← isTrivialKnot_mirror_iff, PDCode.mirror_insertClasp]
  have hcongr : ∀ (D' : PDCode 1) (hqe' : (3 : Fin 4) ≠ D'.edgePair.val 0), D' = PDCode.kink →
      D'.insertClasp 0 3 (!b) (by decide) hqe' =
        PDCode.kink.insertClasp 0 3 (!b) (by decide) kink_three_ne_edgePair_zero := by
    rintro _ hqe' rfl; rfl
  rw [hcongr _ _ (PDCode.mirror_mirror PDCode.kink)]
  exact kink_insertClasp_isTrivial (!b)

private theorem kink_insertClasp_overPair_eval (ov : Bool) (k : Fin 3) :
    (PDCode.kink.insertClasp 0 3 ov (by decide) kink_three_ne_edgePair_zero).overPair k =
      ![true, ov, !ov] k := by
  fin_cases k <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [show (0 : Fin 3) = (0 : Fin 1).castSucc.castSucc from rfl,
      PDCode.insertClasp_overPair_castSucc_castSucc, PDCode.kink_overPair]; rfl
  · rw [show (1 : Fin 3) = (Fin.last 1).castSucc from rfl,
      PDCode.insertClasp_overPair_castSucc_last]; rfl
  · rw [show (2 : Fin 3) = Fin.last 2 from rfl, PDCode.insertClasp_overPair_last]; rfl

private theorem withTrefoilShadow_isTrivial_false_pat (ov : Bool) :
    IsTrivialKnot (withTrefoilShadow ![false, ov, !ov]) := by
  have hre : PDCode.ReidemeisterEquiv
      (PDCode.kink.insertClasp 0 3 ov (by decide) kink_three_ne_edgePair_zero)
      (withTrefoilShadow ![false, ov, !ov]) := by
    refine reidemeisterEquiv_of_isShadowIso (kink_insertClasp_isShadowIso ov) fun j ↦ ?_
    rw [withTrefoilShadow_overPair]
    fin_cases j <;> simp [kink_insertClasp_overPair_eval]
  exact IsTrivialKnot.of_reidemeisterEquiv hre.symm (kink_insertClasp_isTrivial ov)

private theorem withTrefoilShadow_isTrivial_pat (b0 ov : Bool) :
    IsTrivialKnot (withTrefoilShadow ![b0, ov, !ov]) := by
  cases b0
  · exact withTrefoilShadow_isTrivial_false_pat ov
  · have hmir : withTrefoilShadow ![true, ov, !ov] =
        (withTrefoilShadow ![false, !ov, !(!ov)]).mirror := by
      apply PDCode.ext
      · simp
      · rw [PDCode.mirror_edgePair, withTrefoilShadow_edgePair ![true, ov, !ov],
          withTrefoilShadow_edgePair ![false, !ov, !(!ov)]]
      · simp
      · funext i; fin_cases i <;> simp
    rw [hmir, isTrivialKnot_mirror_iff]
    exact withTrefoilShadow_isTrivial_false_pat (!ov)

private theorem withTrefoilShadow_cyclic_isShadowIso :
    IsShadowIso (withTrefoilShadow (fun _ ↦ false)) (withTrefoilShadow (fun _ ↦ false))
      (Equiv.addRight (1 : Fin 3)) 0 :=
  isShadowIso_of_edgeFun (withTrefoilShadow_halfEdge _) (withTrefoilShadow_halfEdge _)
    rfl _ _ trefoilMatchFun trefoilMatchFun
    (withTrefoilShadow_edgePair_apply _) (withTrefoilShadow_edgePair_apply _) (by decide)

private theorem withTrefoilShadow_shift {b0 b1 b2 : Bool}
    (h : IsTrivialKnot (withTrefoilShadow ![b0, b1, b2])) :
    IsTrivialKnot (withTrefoilShadow ![b2, b0, b1]) := by
  have hre : PDCode.ReidemeisterEquiv (withTrefoilShadow ![b0, b1, b2])
      (withTrefoilShadow ![b2, b0, b1]) := by
    refine reidemeisterEquiv_of_isShadowIso withTrefoilShadow_cyclic_isShadowIso fun j ↦ ?_
    rw [withTrefoilShadow_overPair, withTrefoilShadow_overPair]
    fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp only [show ((Equiv.addRight (1 : Fin 3)).symm 0) = 2 by decide]; simp
    · simp only [show ((Equiv.addRight (1 : Fin 3)).symm 1) = 0 by decide]; simp
    · simp only [show ((Equiv.addRight (1 : Fin 3)).symm 2) = 1 by decide]; simp
  exact IsTrivialKnot.of_reidemeisterEquiv hre.symm h

theorem withTrefoilShadow_isTrivial_of_ne (b : Fin 3 → Bool)
    (h : ¬ (b 0 = b 1 ∧ b 1 = b 2)) :
    IsTrivialKnot (withTrefoilShadow b) := by
  have h012 : b = ![b 0, b 1, b 2] := by funext i; fin_cases i <;> rfl
  rw [h012]
  by_cases h12 : b 1 = b 2
  · by_cases h01 : b 0 = b 1
    · exact absurd ⟨h01, h12⟩ h
    · have hb0 : b 0 = !b 1 := Bool.eq_not_of_ne h01
      have hpat := withTrefoilShadow_isTrivial_pat (b 2) (b 0)
      have hsh1 := withTrefoilShadow_shift hpat
      have hsh2 := withTrefoilShadow_shift hsh1
      rw [hb0, Bool.not_not] at hsh2
      rwa [hb0]
  · have hb2 : b 2 = !b 1 := Bool.eq_not_of_ne (Ne.symm h12)
    rw [hb2]
    exact withTrefoilShadow_isTrivial_pat (b 0) (b 1)

theorem withTrefoilShadow_isTrefoilKnot_iff (b : Fin 3 → Bool) :
    IsTrefoilKnot (withTrefoilShadow b) ↔ b 0 = b 1 ∧ b 1 = b 2 := by
  constructor
  · intro ht
    by_contra hne
    exact not_trefoil_of_trivial (withTrefoilShadow_isTrivial_of_ne b hne) ht
  · rintro ⟨h01, h12⟩
    cases hb : b 0
    · have heq : b = ![false, false, false] := by
        funext i; fin_cases i <;> simp [hb, ← h01, ← h12]
      rw [heq]; exact withTrefoilShadow_isTrefoil_false
    · have heq : b = ![true, true, true] := by
        funext i; fin_cases i <;> simp [hb, ← h01, ← h12]
      rw [heq]; exact withTrefoilShadow_isTrefoil_true

theorem withTrefoilShadow_isTrivialKnot_iff (b : Fin 3 → Bool) :
    IsTrivialKnot (withTrefoilShadow b) ↔ ¬ (b 0 = b 1 ∧ b 1 = b 2) := by
  constructor
  · intro htr hcon
    exact not_trefoil_of_trivial htr ((withTrefoilShadow_isTrefoilKnot_iff b).mpr hcon)
  · exact withTrefoilShadow_isTrivial_of_ne b

/-- Among the 8 crossing assignments on `withTrefoilShadow`, `2` yield trefoil knots (the
constant assignments) and `6` yield trivial knots. -/
theorem lemmafortrefoil_classification :
    Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (withTrefoilShadow b)} = 2 ∧
    Nat.card {b : Fin 3 → Bool // IsTrivialKnot (withTrefoilShadow b)} = 6 ∧
    (∀ b : Fin 3 → Bool,
      IsTrefoilKnot (withTrefoilShadow b) ∨ IsTrivialKnot (withTrefoilShadow b)) := by
  classical
  have eConst : Bool ≃ {b : Fin 3 → Bool // b 0 = b 1 ∧ b 1 = b 2} :=
    { toFun := fun x ↦ ⟨fun _ ↦ x, rfl, rfl⟩
      invFun := fun b ↦ b.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun b ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i
        · rfl
        · exact b.2.1
        · exact b.2.1.trans b.2.2 }
  have eTref : {b : Fin 3 → Bool // IsTrefoilKnot (withTrefoilShadow b)} ≃
      {b : Fin 3 → Bool // b 0 = b 1 ∧ b 1 = b 2} :=
    Equiv.subtypeEquivRight withTrefoilShadow_isTrefoilKnot_iff
  have hCardTref : Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (withTrefoilShadow b)} = 2 := by
    rw [Nat.card_congr eTref, ← Nat.card_congr eConst, Nat.card_eq_fintype_card, Fintype.card_bool]
  have eTriv : {b : Fin 3 → Bool // IsTrivialKnot (withTrefoilShadow b)} ≃
      {b : Fin 3 → Bool // ¬ IsTrefoilKnot (withTrefoilShadow b)} :=
    Equiv.subtypeEquivRight fun b ↦ by
      rw [withTrefoilShadow_isTrivialKnot_iff, withTrefoilShadow_isTrefoilKnot_iff]
  have hCardTriv : Nat.card {b : Fin 3 → Bool // IsTrivialKnot (withTrefoilShadow b)} = 6 := by
    rw [Nat.card_congr eTriv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [Nat.card_eq_fintype_card] at hCardTref
    rw [hCardTref]
    simp
  refine ⟨hCardTref, hCardTriv, fun b ↦ ?_⟩
  by_cases h : b 0 = b 1 ∧ b 1 = b 2
  · exact Or.inl ((withTrefoilShadow_isTrefoilKnot_iff b).mpr h)
  · exact Or.inr (withTrefoilShadow_isTrivial_of_ne b h)

/-- Generic classification transfer from `withTrefoilShadow` along any shadow isomorphism. -/
theorem classification_of_isShadowIso_trefoil
    (mkD : (Fin 3 → Bool) → PDCode 3)
    (hhe : ∀ b, (mkD b).halfEdge = 1)
    (hep : ∀ b, (mkD b).edgePair = (mkD (fun _ ↦ false)).edgePair)
    (hcc : ∀ b, (mkD b).crossinglessComponentCount =
      (mkD (fun _ ↦ false)).crossinglessComponentCount)
    (hov : ∀ b i, (mkD b).overPair i = b i)
    {cross : Fin 3 ≃ Fin 3} {r : Fin 3 → Fin 4}
    (hsh : IsShadowIso (mkD (fun _ ↦ false)) (withTrefoilShadow (fun _ ↦ false)) cross r) :
    Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (mkD b)} = 2 ∧
    Nat.card {b : Fin 3 → Bool // IsTrivialKnot (mkD b)} = 6 ∧
    (∀ b : Fin 3 → Bool, IsTrefoilKnot (mkD b) ∨ IsTrivialKnot (mkD b)) := by
  obtain ⟨e, he⟩ := reidemeisterEquiv_transport_overPair mkD withTrefoilShadow
    hhe hep hcc hov withTrefoilShadow_halfEdge withTrefoilShadow_edgePair
    (fun b ↦ by simp) withTrefoilShadow_overPair hsh
  obtain ⟨hCT, hCU, hDisj⟩ := lemmafortrefoil_classification
  have eTref : {b : Fin 3 → Bool // IsTrefoilKnot (mkD b)} ≃
      {b' : Fin 3 → Bool // IsTrefoilKnot (withTrefoilShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  have eTriv : {b : Fin 3 → Bool // IsTrivialKnot (mkD b)} ≃
      {b' : Fin 3 → Bool // IsTrivialKnot (withTrefoilShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  refine ⟨?_, ?_, fun b ↦ ?_⟩
  · rw [Nat.card_congr eTref]; exact hCT
  · rw [Nat.card_congr eTriv]; exact hCU
  · rcases hDisj (e b) with ht | hu
    · exact Or.inl (ht.of_reidemeisterEquiv (he b))
    · exact Or.inr (hu.of_reidemeisterEquiv (he b))

theorem a1e2_isShadowIso_trefoil :
    IsShadowIso (gluedPDCode .A1 .E2 (fun _ ↦ false)) (withTrefoilShadow (fun _ ↦ false))
      (Equiv.refl (Fin 3)) ![0, 1, 3] :=
  isShadowIso_of_edgeFun (gluedPDCode_halfEdge .A1 .E2 _) (withTrefoilShadow_halfEdge _)
    (by
      simp only [gluedPDCode_crossinglessComponentCount,
        withTrefoilShadow_crossinglessComponentCount]
      decide)
    _ _ (gluedEdgeFun .A1 .E2) trefoilMatchFun
    (gluedPDCode_edgePair_apply .A1 .E2 _) (withTrefoilShadow_edgePair_apply _) (by decide)

/-- Classification of the 8 crossing assignments of `A1E2`: 2 trefoils and 6 trivial knots. -/
theorem a1e2_classification :
    Nat.card {b : Fin 3 → Bool // IsTrefoilKnot (gluedPDCode .A1 .E2 b)} = 2 ∧
    Nat.card {b : Fin 3 → Bool // IsTrivialKnot (gluedPDCode .A1 .E2 b)} = 6 ∧
    (∀ b : Fin 3 → Bool,
      IsTrefoilKnot (gluedPDCode .A1 .E2 b) ∨ IsTrivialKnot (gluedPDCode .A1 .E2 b)) :=
  classification_of_isShadowIso_trefoil (gluedPDCode .A1 .E2)
    (gluedPDCode_halfEdge .A1 .E2) (gluedPDCode_edgePair_eq .A1 .E2)
    (gluedPDCode_crossingless_eq .A1 .E2) (gluedPDCode_overPair .A1 .E2)
    a1e2_isShadowIso_trefoil

/-! ### Part B: The 4-crossing figure-eight shadow and `D1D2` -/

/-- Explicit arc-pairing map for the 4-crossing figure-eight shadow. -/
@[expose] def fig8EdgeVal (x : Fin 16) : Fin 16 :=
  ⟨match x.1 with
    | 0 => 14 | 1 => 7  | 2 => 11 | 3 => 10 | 4 => 13 | 5 => 12 | 6 => 8  | 7 => 1
    | 8 => 6  | 9 => 15 | 10 => 3 | 11 => 2 | 12 => 5 | 13 => 4 | 14 => 0 | _ => 9,
   by fin_cases x <;> decide⟩

private def fig8EdgePerm : Perm (Fin 16) :=
  ⟨fig8EdgeVal, fig8EdgeVal, by decide, by decide⟩

/-- The canonical perfect matching on `Fin 16` of the 4-crossing figure-eight shadow. -/
def fig8EdgePair : PerfectMatching (Fin 16) :=
  PerfectMatching.mk fig8EdgePerm (by decide) (by decide)

/-- Family of the 16 diagrams on the canonical 4-crossing figure-eight shadow, indexed by
`b : Fin 4 → Bool`. -/
def withFigureEightShadow (b : Fin 4 → Bool) : PDCode 4 where
  halfEdge := 1
  edgePair := fig8EdgePair
  crossinglessComponentCount := 0
  overPair := b

@[simp] theorem withFigureEightShadow_halfEdge (b : Fin 4 → Bool) :
    (withFigureEightShadow b).halfEdge = 1 := by
  rw [withFigureEightShadow]

@[simp] theorem withFigureEightShadow_crossinglessComponentCount (b : Fin 4 → Bool) :
    (withFigureEightShadow b).crossinglessComponentCount = 0 := by
  rw [withFigureEightShadow]

@[simp] theorem withFigureEightShadow_overPair (b : Fin 4 → Bool) (i : Fin 4) :
    (withFigureEightShadow b).overPair i = b i := by
  rw [withFigureEightShadow]

@[simp] theorem withFigureEightShadow_edgePair_apply (b : Fin 4 → Bool) (x : Fin 16) :
    (withFigureEightShadow b).edgePair.val x = fig8EdgeVal x := by
  dsimp only [withFigureEightShadow, fig8EdgePair]
  rw [PerfectMatching.val_mk]
  rfl

theorem withFigureEightShadow_edgePair (b : Fin 4 → Bool) :
    (withFigureEightShadow b).edgePair = (withFigureEightShadow (fun _ ↦ false)).edgePair := by
  rw [withFigureEightShadow, withFigureEightShadow]

private abbrev fig8BraidWord : BraidWord 3 := [(0, 1), (1, -1), (0, 1), (1, -1)]

theorem withFigureEightShadow_alt_eq :
    withFigureEightShadow ![true, false, true, false] =
      OrientedPDCode.figureEightPDCode.toPDCode := by
  have hcr0 : fig8BraidWord.crossingsAt 0 = [0, 2] := by
    rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons,
      BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]
    simp [Fin.ext_iff]
  have hcr1 : fig8BraidWord.crossingsAt 1 = [0, 1, 2, 3] := by
    rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons,
      BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]
    simp [Fin.ext_iff]
  have hcr2 : fig8BraidWord.crossingsAt 2 = [1, 3] := by
    rw [BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons, BraidWord.crossingsAt_cons,
      BraidWord.crossingsAt_cons, BraidWord.crossingsAt_nil]
    simp [Fin.ext_iff]
  have hst0 : BraidGroup.strand (n := 3) 0 = 0 := Fin.ext (by simp)
  have hst1 : BraidGroup.strand (n := 3) 1 = 1 := Fin.ext (by simp)
  have hsts0 : BraidGroup.strandSucc (n := 3) 0 = 1 := Fin.ext (by simp)
  have hsts1 : BraidGroup.strandSucc (n := 3) 1 = 2 := Fin.ext (by simp)
  have hn0 (j : Fin fig8BraidWord.length) :
      fig8BraidWord.nextCrossing 0 j = [0, 2].formPerm j := by
    rw [BraidWord.nextCrossing_def, hcr0]
  have hn1 (j : Fin fig8BraidWord.length) :
      fig8BraidWord.nextCrossing 1 j = [0, 1, 2, 3].formPerm j := by
    rw [BraidWord.nextCrossing_def, hcr1]
  have hn2 (j : Fin fig8BraidWord.length) :
      fig8BraidWord.nextCrossing 2 j = [1, 3].formPerm j := by
    rw [BraidWord.nextCrossing_def, hcr2]
  have hn0s (j : Fin fig8BraidWord.length) :
      (fig8BraidWord.nextCrossing 0).symm j = [0, 2].formPerm.symm j := by
    rw [BraidWord.nextCrossing_def, hcr0]
  have hn1s (j : Fin fig8BraidWord.length) :
      (fig8BraidWord.nextCrossing 1).symm j = [0, 1, 2, 3].formPerm.symm j := by
    rw [BraidWord.nextCrossing_def, hcr1]
  have hn2s (j : Fin fig8BraidWord.length) :
      (fig8BraidWord.nextCrossing 2).symm j = [1, 3].formPerm.symm j := by
    rw [BraidWord.nextCrossing_def, hcr2]
  have hf0 : fig8BraidWord[(0 : Fin fig8BraidWord.length).1].1 = 0 := rfl
  have hf1 : fig8BraidWord[(1 : Fin fig8BraidWord.length).1].1 = 1 := rfl
  have hf2 : fig8BraidWord[(2 : Fin fig8BraidWord.length).1].1 = 0 := rfl
  have hf3 : fig8BraidWord[(3 : Fin fig8BraidWord.length).1].1 = 1 := rfl
  have hi_even (k : Fin fig8BraidWord.length) (hk : fig8BraidWord[k.1].1 = 0) :
      fig8BraidWord.incomingSlot k 0 = 3 ∧ fig8BraidWord.incomingSlot k 1 = 0 ∧
      fig8BraidWord.outgoingSlot k 0 = 2 ∧ fig8BraidWord.outgoingSlot k 1 = 1 :=
    ⟨by simpa [hk, hst0] using fig8BraidWord.incomingSlot_strand k,
     by simpa [hk, hsts0] using fig8BraidWord.incomingSlot_strandSucc k,
     by simpa [hk, hst0] using fig8BraidWord.outgoingSlot_strand k,
     by simpa [hk, hsts0] using fig8BraidWord.outgoingSlot_strandSucc k⟩
  have hi_odd (k : Fin fig8BraidWord.length) (hk : fig8BraidWord[k.1].1 = 1) :
      fig8BraidWord.incomingSlot k 1 = 3 ∧ fig8BraidWord.incomingSlot k 2 = 0 ∧
      fig8BraidWord.outgoingSlot k 1 = 2 ∧ fig8BraidWord.outgoingSlot k 2 = 1 :=
    ⟨by simpa [hk, hst1] using fig8BraidWord.incomingSlot_strand k,
     by simpa [hk, hsts1] using fig8BraidWord.incomingSlot_strandSucc k,
     by simpa [hk, hst1] using fig8BraidWord.outgoingSlot_strand k,
     by simpa [hk, hsts1] using fig8BraidWord.outgoingSlot_strandSucc k⟩
  have hedge (c : Fin fig8BraidWord.length) (s : Fin 4) :
      fig8BraidWord.closure.edgePair.val
          (PDCode.crossingSlotEquiv fig8BraidWord.length (c, s)) =
        fig8EdgeVal (PDCode.crossingSlotEquiv 4 (c, s)) := by
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp [Fin.ext_iff]
    conv_rhs => rw [← slotFin_eq_crossingSlotEquiv]
    fin_cases s <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [BraidWord.edgePair_closure_crossingSlotEquiv_zero]
      rcases hc_cases with rfl | rfl | rfl | rfl <;>
        (first
          | rw [hf0, hsts0, show (fig8BraidWord.nextCrossing 1).symm 0 = 3 by rw [hn1s]; decide,
              (hi_odd 3 hf3).2.2.1]
          | rw [hf1, hsts1, show (fig8BraidWord.nextCrossing 2).symm 1 = 3 by rw [hn2s]; decide,
              (hi_odd 3 hf3).2.2.2]
          | rw [hf2, hsts0, show (fig8BraidWord.nextCrossing 1).symm 2 = 1 by rw [hn1s]; decide,
              (hi_odd 1 hf1).2.2.1]
          | rw [hf3, hsts1, show (fig8BraidWord.nextCrossing 2).symm 3 = 1 by rw [hn2s]; decide,
              (hi_odd 1 hf1).2.2.2]) <;>
        (rw [← slotFin_eq_crossingSlotEquiv]; apply Fin.ext; rw [slotFin_val]; decide)
    · rw [BraidWord.edgePair_closure_crossingSlotEquiv_one]
      rcases hc_cases with rfl | rfl | rfl | rfl <;>
        (first
          | rw [hf0, hsts0, show fig8BraidWord.nextCrossing 1 0 = 1 by rw [hn1]; decide,
              (hi_odd 1 hf1).1]
          | rw [hf1, hsts1, show fig8BraidWord.nextCrossing 2 1 = 3 by rw [hn2]; decide,
              (hi_odd 3 hf3).2.1]
          | rw [hf2, hsts0, show fig8BraidWord.nextCrossing 1 2 = 3 by rw [hn1]; decide,
              (hi_odd 3 hf3).1]
          | rw [hf3, hsts1, show fig8BraidWord.nextCrossing 2 3 = 1 by rw [hn2]; decide,
              (hi_odd 1 hf1).2.1]) <;>
        (rw [← slotFin_eq_crossingSlotEquiv]; apply Fin.ext; rw [slotFin_val]; decide)
    · rw [BraidWord.edgePair_closure_crossingSlotEquiv_two]
      rcases hc_cases with rfl | rfl | rfl | rfl <;>
        (first
          | rw [hf0, hst0, show fig8BraidWord.nextCrossing 0 0 = 2 by rw [hn0]; decide,
              (hi_even 2 hf2).1]
          | rw [hf1, hst1, show fig8BraidWord.nextCrossing 1 1 = 2 by rw [hn1]; decide,
              (hi_even 2 hf2).2.1]
          | rw [hf2, hst0, show fig8BraidWord.nextCrossing 0 2 = 0 by rw [hn0]; decide,
              (hi_even 0 hf0).1]
          | rw [hf3, hst1, show fig8BraidWord.nextCrossing 1 3 = 0 by rw [hn1]; decide,
              (hi_even 0 hf0).2.1]) <;>
        (rw [← slotFin_eq_crossingSlotEquiv]; apply Fin.ext; rw [slotFin_val]; decide)
    · rw [BraidWord.edgePair_closure_crossingSlotEquiv_three]
      rcases hc_cases with rfl | rfl | rfl | rfl <;>
        (first
          | rw [hf0, hst0, show (fig8BraidWord.nextCrossing 0).symm 0 = 2 by rw [hn0s]; decide,
              (hi_even 2 hf2).2.2.1]
          | rw [hf1, hst1, show (fig8BraidWord.nextCrossing 1).symm 1 = 0 by rw [hn1s]; decide,
              (hi_even 0 hf0).2.2.2]
          | rw [hf2, hst0, show (fig8BraidWord.nextCrossing 0).symm 2 = 0 by rw [hn0s]; decide,
              (hi_even 0 hf0).2.2.1]
          | rw [hf3, hst1, show (fig8BraidWord.nextCrossing 1).symm 3 = 2 by rw [hn1s]; decide,
              (hi_even 2 hf2).2.2.2]) <;>
        (rw [← slotFin_eq_crossingSlotEquiv]; apply Fin.ext; rw [slotFin_val]; decide)
  apply PDCode.ext
  · rw [withFigureEightShadow_halfEdge, OrientedPDCode.figureEightPDCode_def,
      BraidWord.halfEdge_closure]
  · apply Subtype.ext; apply Equiv.ext; intro x
    obtain ⟨⟨c, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective x
    rw [OrientedPDCode.figureEightPDCode_def, withFigureEightShadow_edgePair_apply]
    exact (hedge c s).symm
  · rw [withFigureEightShadow_crossinglessComponentCount,
      OrientedPDCode.crossinglessComponentCount_figureEightPDCode]
  · funext i
    rw [withFigureEightShadow_overPair, OrientedPDCode.figureEightPDCode_def,
      BraidWord.overPair_closure]
    fin_cases i <;> decide

theorem withFigureEightShadow_alt_mirror_eq :
    withFigureEightShadow ![false, true, false, true] =
      OrientedPDCode.figureEightPDCode.toPDCode.mirror := by
  rw [← withFigureEightShadow_alt_eq]
  apply PDCode.ext
  · simp
  · rw [PDCode.mirror_edgePair, withFigureEightShadow_edgePair ![false, true, false, true],
      withFigureEightShadow_edgePair ![true, false, true, false]]
  · simp
  · funext i; fin_cases i <;> simp

theorem withFigureEightShadow_isFigureEight_alt :
    IsFigureEightKnot (withFigureEightShadow ![true, false, true, false]) := by
  rw [isFigureEightKnot_def, withFigureEightShadow_alt_eq]

theorem withFigureEightShadow_isFigureEight_alt_mirror :
    IsFigureEightKnot (withFigureEightShadow ![false, true, false, true]) := by
  rw [withFigureEightShadow_alt_mirror_eq, isFigureEightKnot_mirror_iff, isFigureEightKnot_def]

/-! #### Reidemeister III + I reduction for the two trefoil cases -/

private def cR3 : Fin 3 ↪ Fin 4 := ⟨![1, 2, 3], by decide⟩

private theorem withFigureEightShadow_hasR3 :
    (withFigureEightShadow ![true, true, true, true]).HasReidemeisterThreeTriangle cR3 := by
  rw [PDCode.hasReidemeisterThreeTriangle_iff]
  have hcr (i : Fin 4) (s : Fin 4) :
      (withFigureEightShadow ![true, true, true, true]).crossing i s = slotFin 4 (i, s) := by
    rw [PDCode.crossing_apply, withFigureEightShadow_halfEdge, Perm.one_apply,
      slotFin_eq_crossingSlotEquiv]
  refine ⟨?_, ?_, ?_, fun _ ↦ rfl⟩ <;>
    simp only [hcr, withFigureEightShadow_edgePair_apply] <;> decide

private def fig8R3PermFun (x : Fin 16) : Fin 16 :=
  ⟨match x.1 with
    | 0 => 0  | 1 => 1  | 2 => 2  | 3 => 3
    | 4 => 8  | 5 => 6  | 6 => 10 | 7 => 4
    | 8 => 12 | 9 => 5  | 10 => 14 | 11 => 7
    | 12 => 15 | 13 => 9 | 14 => 13 | _ => 11,
   by fin_cases x <;> decide⟩

private def fig8R3PermInvFun (x : Fin 16) : Fin 16 :=
  ⟨match x.1 with
    | 0 => 0  | 1 => 1  | 2 => 2  | 3 => 3
    | 4 => 7  | 5 => 9  | 6 => 5  | 7 => 11
    | 8 => 4  | 9 => 13 | 10 => 6 | 11 => 15
    | 12 => 8 | 13 => 14 | 14 => 10 | _ => 12,
   by fin_cases x <;> decide⟩

private theorem fig8R3PermFun_inv (y : Fin 16) :
    fig8R3PermFun (fig8R3PermInvFun y) = y := by
  revert y; decide

private theorem fig8R3Perm_eq (x : Fin 16) :
    (withFigureEightShadow ![true, true, true, true]).reidemeisterThreePerm cR3 x =
      fig8R3PermFun x := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (PDCode.crossingSlotEquiv 4).surjective x
  have hcr (k : Fin 4) (t : Fin 4) :
      (withFigureEightShadow ![true, true, true, true]).crossing k t =
        PDCode.crossingSlotEquiv 4 (k, t) := by
    rw [PDCode.crossing_apply, withFigureEightShadow_halfEdge, Perm.one_apply]
  have h0_notMem : (0 : Fin 4) ∉ Set.range cR3 := by
    rintro ⟨j, hj⟩; fin_cases j <;> simp [cR3] at hj
  have hc0 : (1 : Fin 4) = cR3 0 := by decide
  have hc1 : (2 : Fin 4) = cR3 1 := by decide
  have hc2 : (3 : Fin 4) = cR3 2 := by decide
  fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [← hcr 0 s, PDCode.reidemeisterThreePerm_crossing_of_notMem _ cR3 h0_notMem s, hcr,
      ← slotFin_eq_crossingSlotEquiv]
    fin_cases s <;> decide
  · rw [hc0, ← hcr (cR3 0) s, PDCode.reidemeisterThreePerm_apply_crossing]
    fin_cases s <;>
      simp only [hcr, PDCode.reidemeisterThreeSlots_apply, ← slotFin_eq_crossingSlotEquiv,
        cR3, Function.Embedding.coeFn_mk] <;> decide
  · rw [hc1, ← hcr (cR3 1) s, PDCode.reidemeisterThreePerm_apply_crossing]
    fin_cases s <;>
      simp only [hcr, PDCode.reidemeisterThreeSlots_apply, ← slotFin_eq_crossingSlotEquiv,
        cR3, Function.Embedding.coeFn_mk] <;> decide
  · rw [hc2, ← hcr (cR3 2) s, PDCode.reidemeisterThreePerm_apply_crossing]
    fin_cases s <;>
      simp only [hcr, PDCode.reidemeisterThreeSlots_apply, ← slotFin_eq_crossingSlotEquiv,
        cR3, Function.Embedding.coeFn_mk] <;> decide

private theorem fig8R3_edgePair_apply (y : Fin 16) :
    ((withFigureEightShadow ![true, true, true, true]).reidemeisterThree cR3).edgePair.val y =
      fig8R3PermFun (fig8EdgeVal (fig8R3PermInvFun y)) := by
  let D := withFigureEightShadow ![true, true, true, true]
  have hy : D.reidemeisterThreePerm cR3 (fig8R3PermInvFun y) = y := by
    rw [fig8R3Perm_eq, fig8R3PermFun_inv]
  conv_lhs => rw [← hy]
  rw [PDCode.reidemeisterThree_edgePair_transport, fig8R3Perm_eq,
    withFigureEightShadow_edgePair_apply]

private def trefoilR1EdgeFun (x : Fin 16) : Fin 16 :=
  ⟨r1Nat (fun k ↦ if hk : k < 12 then (trefoilMatchFun ⟨k, hk⟩).1 else 0) 1 3 x.1,
   by fin_cases x <;> decide⟩

private theorem trefoilR1_edgePair_apply (x : Fin 16) :
    (rightHandedTrefoilPDCode.toPDCode.reidemeisterOne 1 true).edgePair.val x =
      trefoilR1EdgeFun x := by
  apply Fin.ext
  refine reidemeisterOne_edgePair_val_eq rightHandedTrefoilPDCode.toPDCode 1 true
    (fun k ↦ if hk : k < 12 then (trefoilMatchFun ⟨k, hk⟩).1 else 0) ?_ x
  intro z
  have hz : z.1 < 12 := z.isLt
  rw [← withTrefoilShadow_false_eq, withTrefoilShadow_edgePair_apply]
  simp [hz]

private theorem trefoilR1_isShadowIso_fig8R3 :
    IsShadowIso (rightHandedTrefoilPDCode.toPDCode.reidemeisterOne 1 true)
      ((withFigureEightShadow ![true, true, true, true]).reidemeisterThree cR3)
      (Equiv.addRight (3 : Fin 4)) (fun i ↦ match i.1 with | 3 => 2 | _ => 3) :=
  isShadowIso_of_edgeFun (reidemeisterOne_halfEdge_eq_one rightHandedTrefoilPDCode_halfEdge 1 true)
    (PDCode.reidemeisterThree_halfEdge _ cR3) (by simp) _ _ trefoilR1EdgeFun
    (fun y ↦ fig8R3PermFun (fig8EdgeVal (fig8R3PermInvFun y)))
    trefoilR1_edgePair_apply fig8R3_edgePair_apply (by decide)

theorem withFigureEightShadow_isTrefoil_true :
    IsTrefoilKnot (withFigureEightShadow ![true, true, true, true]) := by
  have h1 : PDCode.ReidemeisterEquiv rightHandedTrefoilPDCode.toPDCode
      (rightHandedTrefoilPDCode.toPDCode.reidemeisterOne 1 true) :=
    PDCode.reidemeisterEquiv_reidemeisterOne _ 1 true
  have hov (k : Fin 4) :
      (rightHandedTrefoilPDCode.toPDCode.reidemeisterOne 1 true).overPair k = decide (k = 3) := by
    fin_cases k <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · conv_lhs =>
        rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl,
          PDCode.reidemeisterOne_overPair_castSucc, rightHandedTrefoilPDCode_overPair]
      decide
    · conv_lhs =>
        rw [show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl,
          PDCode.reidemeisterOne_overPair_castSucc, rightHandedTrefoilPDCode_overPair]
      decide
    · conv_lhs =>
        rw [show (2 : Fin 4) = (2 : Fin 3).castSucc from rfl,
          PDCode.reidemeisterOne_overPair_castSucc, rightHandedTrefoilPDCode_overPair]
      decide
    · rw [show (3 : Fin 4) = Fin.last 3 from rfl, PDCode.reidemeisterOne_overPair_last]; rfl
  have h2 : PDCode.ReidemeisterEquiv (rightHandedTrefoilPDCode.toPDCode.reidemeisterOne 1 true)
      ((withFigureEightShadow ![true, true, true, true]).reidemeisterThree cR3) := by
    refine reidemeisterEquiv_of_isShadowIso trefoilR1_isShadowIso_fig8R3 fun j ↦ ?_
    rw [PDCode.reidemeisterThree_overPair, withFigureEightShadow_overPair]
    fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp only [show ((Equiv.addRight (3 : Fin 4)).symm 0) = 1 by decide, hov, cR3]; decide
    · simp only [show ((Equiv.addRight (3 : Fin 4)).symm 1) = 2 by decide, hov, cR3]; decide
    · simp only [show ((Equiv.addRight (3 : Fin 4)).symm 2) = 3 by decide, hov, cR3]; decide
    · simp only [show ((Equiv.addRight (3 : Fin 4)).symm 3) = 0 by decide, hov, cR3]; decide
  have h3 : PDCode.ReidemeisterEquiv (withFigureEightShadow ![true, true, true, true])
      ((withFigureEightShadow ![true, true, true, true]).reidemeisterThree cR3) :=
    PDCode.reidemeisterEquiv_reidemeisterThree _ cR3 withFigureEightShadow_hasR3
  exact IsTrefoilKnot.of_reidemeisterEquiv (h3.trans (h1.trans h2).symm)
    ((isTrefoilKnot_def _).mpr (Or.inl (.refl _)))

theorem withFigureEightShadow_isTrefoil_false :
    IsTrefoilKnot (withFigureEightShadow ![false, false, false, false]) := by
  have hmir : withFigureEightShadow ![false, false, false, false] =
      (withFigureEightShadow ![true, true, true, true]).mirror := by
    apply PDCode.ext
    · simp
    · rw [PDCode.mirror_edgePair, withFigureEightShadow_edgePair ![false, false, false, false],
        withFigureEightShadow_edgePair ![true, true, true, true]]
    · simp
    · funext i; fin_cases i <;> simp
  rw [hmir, isTrefoilKnot_mirror_iff]
  exact withFigureEightShadow_isTrefoil_true

/-! #### Reidemeister II reduction for the 12 trivial cases via `fig8Base` -/

/-- Explicit arc-pairing map for the 2-crossing unknot base diagram `fig8Base`. -/
@[expose] def fig8BaseEdgeVal (x : Fin 8) : Fin 8 :=
  ⟨match x.1 with
    | 0 => 1 | 1 => 0 | 2 => 7 | 3 => 6 | 4 => 5 | 5 => 4 | 6 => 3 | _ => 2,
   by fin_cases x <;> decide⟩

private def fig8BaseEdgePerm : Perm (Fin 8) :=
  ⟨fig8BaseEdgeVal, fig8BaseEdgeVal, by decide, by decide⟩

/-- The planar 2-crossing unknot base diagram obtained from `withFigureEightShadow` by removing
a bigon clasp. -/
def fig8Base (ov0 ov1 : Bool) : PDCode 2 where
  halfEdge := 1
  edgePair := PerfectMatching.mk fig8BaseEdgePerm (by decide) (by decide)
  crossinglessComponentCount := 0
  overPair := ![ov0, ov1]

@[simp] theorem fig8Base_halfEdge (ov0 ov1 : Bool) :
    (fig8Base ov0 ov1).halfEdge = 1 := by
  rw [fig8Base]

@[simp] theorem fig8Base_crossinglessComponentCount (ov0 ov1 : Bool) :
    (fig8Base ov0 ov1).crossinglessComponentCount = 0 := by
  rw [fig8Base]

@[simp] theorem fig8Base_overPair (ov0 ov1 : Bool) (i : Fin 2) :
    (fig8Base ov0 ov1).overPair i = ![ov0, ov1] i := by
  rw [fig8Base]

@[simp] theorem fig8Base_edgePair_apply (ov0 ov1 : Bool) (x : Fin 8) :
    (fig8Base ov0 ov1).edgePair.val x = fig8BaseEdgeVal x := by
  dsimp only [fig8Base]
  rw [PerfectMatching.val_mk]
  rfl

private theorem fig8Base_one_ne_edgePair_four (ov0 ov1 : Bool) :
    (1 : Fin 8) ≠ (fig8Base ov0 ov1).edgePair.val 4 := by
  rw [Fin.ne_iff_vne, fig8Base_edgePair_apply]; decide

private theorem fig8Base_isShadowIso_a1d1 (ov0 ov1 : Bool) :
    IsShadowIso (gluedPDCode .A1 .D1 (fun _ ↦ false)) (fig8Base ov0 ov1)
      (Equiv.refl (Fin 2)) ![0, 3] :=
  isShadowIso_of_edgeFun (gluedPDCode_halfEdge .A1 .D1 _) (fig8Base_halfEdge ov0 ov1)
    (by
      simp only [gluedPDCode_crossinglessComponentCount, fig8Base_crossinglessComponentCount]
      decide)
    _ _ (gluedEdgeFun .A1 .D1) fig8BaseEdgeVal
    (gluedPDCode_edgePair_apply .A1 .D1 _) (fig8Base_edgePair_apply ov0 ov1) (by decide)

private theorem fig8Base_reidemeisterEquiv_a1d1 (ov0 ov1 : Bool) :
    PDCode.ReidemeisterEquiv (gluedPDCode .A1 .D1 (fun i ↦ if i.1 = 0 then ov0 else !ov1))
      (fig8Base ov0 ov1) := by
  have hsh : IsShadowIso (gluedPDCode .A1 .D1 (fun i ↦ if i.1 = 0 then ov0 else !ov1))
      (fig8Base ov0 ov1) (Equiv.refl (Fin 2)) ![0, 3] := by
    refine isShadowIso_of_edgeFun (gluedPDCode_halfEdge .A1 .D1 _) (fig8Base_halfEdge ov0 ov1)
      ?_ _ _ (gluedEdgeFun .A1 .D1) fig8BaseEdgeVal (gluedPDCode_edgePair_apply .A1 .D1 _)
      (fig8Base_edgePair_apply ov0 ov1) (by decide)
    simpa [gluedPDCode_crossinglessComponentCount, fig8Base_crossinglessComponentCount] using
      (fig8Base_isShadowIso_a1d1 ov0 ov1).2.2.1
  refine reidemeisterEquiv_of_isShadowIso hsh fun j ↦ ?_
  rw [fig8Base_overPair, gluedPDCode_overPair]
  fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
  · cases ov0 <;> cases ov1 <;> decide
  · cases ov0 <;> cases ov1 <;> decide

theorem isPlanar_fig8Base (ov0 ov1 : Bool) : (fig8Base ov0 ov1).IsPlanar :=
  (fig8Base_reidemeisterEquiv_a1d1 ov0 ov1).isPlanar_iff.mp (isPlanar_gluedPDCode .A1 .D1 _)

theorem componentCount_fig8Base (ov0 ov1 : Bool) : (fig8Base ov0 ov1).componentCount = 1 := by
  rw [← (fig8Base_reidemeisterEquiv_a1d1 ov0 ov1).componentCount_eq, gluedPDCode_componentCount_eq]
  decide

theorem isTrivialKnot_fig8Base (ov0 ov1 : Bool) : IsTrivialKnot (fig8Base ov0 ov1) :=
  (isTrivialKnot_def _).mpr <| PDCode.reidemeisterEquiv_unknot_of_le_two (fig8Base ov0 ov1)
    (by omega) (isPlanar_fig8Base ov0 ov1) (componentCount_fig8Base ov0 ov1)

private theorem fig8Base_face_four_one (ov0 ov1 : Bool) :
    (fig8Base ov0 ov1).face ((fig8Base ov0 ov1).edgePair.val 4) = (fig8Base ov0 ov1).face 1 := by
  have h5 : (5 : Fin 8) = (fig8Base ov0 ov1).halfEdge (PDCode.crossingSlotEquiv 2 (1, 1)) := by
    rw [fig8Base_halfEdge, Perm.one_apply, ← slotFin_eq_crossingSlotEquiv]; decide
  have h3 : (3 : Fin 8) = (fig8Base ov0 ov1).halfEdge (PDCode.crossingSlotEquiv 2 (0, 3)) := by
    rw [fig8Base_halfEdge, Perm.one_apply, ← slotFin_eq_crossingSlotEquiv]; decide
  have hc2 : (fig8Base ov0 ov1).crossing 1 (1 + 1) = 6 := by
    rw [show (1 + 1 : Fin 4) = 2 by decide, PDCode.crossing_apply, fig8Base_halfEdge,
      Perm.one_apply, ← slotFin_eq_crossingSlotEquiv]
    decide
  have hc0 : (fig8Base ov0 ov1).crossing 0 (3 + 1) = 0 := by
    rw [show (3 + 1 : Fin 4) = 0 by decide, PDCode.crossing_apply, fig8Base_halfEdge,
      Perm.one_apply, ← slotFin_eq_crossingSlotEquiv]
    decide
  have he4 : (fig8Base ov0 ov1).edgePair.val 4 = 5 := by
    rw [fig8Base_edgePair_apply]; decide
  have hf5 : (fig8Base ov0 ov1).facePerm 5 = 3 := by
    rw [PDCode.facePerm_apply]
    conv_lhs => rw [h5, PDCode.crossingRotation_crossing, hc2]
    rw [fig8Base_edgePair_apply]; decide
  have hf3 : (fig8Base ov0 ov1).facePerm 3 = 1 := by
    rw [PDCode.facePerm_apply]
    conv_lhs => rw [h3, PDCode.crossingRotation_crossing, hc0]
    rw [fig8Base_edgePair_apply]; decide
  rw [he4, PDCode.face_eq_face_iff]
  refine ⟨2, ?_⟩
  rw [zpow_two, Perm.mul_apply, hf5, hf3]

private def fig8BaseClaspEdgeFun (x : Fin 16) : Fin 16 :=
  ⟨insertClaspNat (fun k ↦ if hk : k < 8 then (fig8BaseEdgeVal ⟨k, hk⟩).1 else 0) 4 1 2 x.1,
   by fin_cases x <;> decide⟩

private theorem fig8Base_insertClasp_edgePair_apply (ov0 ov1 b : Bool) (x : Fin 16) :
    ((fig8Base ov0 ov1).insertClasp 4 1 b (by decide)
      (fig8Base_one_ne_edgePair_four ov0 ov1)).edgePair.val x = fig8BaseClaspEdgeFun x := by
  apply Fin.ext
  refine insertClasp_edgePair_val_eq (fig8Base ov0 ov1) 4 1 b _ _
    (fun k ↦ if hk : k < 8 then (fig8BaseEdgeVal ⟨k, hk⟩).1 else 0) ?_ x
  intro z
  have hz : z.1 < 8 := z.isLt
  rw [fig8Base_edgePair_apply]
  simp [hz]

private def crossFig8B : Fin 4 ≃ Fin 4 where
  toFun i := match i.1 with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2
  invFun i := match i.1 with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1
  left_inv := by decide
  right_inv := by decide

private theorem fig8Base_insertClasp_isShadowIso_A (ov0 ov1 b : Bool) :
    IsShadowIso
      ((fig8Base ov0 ov1).insertClasp 4 1 b (by decide) (fig8Base_one_ne_edgePair_four ov0 ov1))
      (withFigureEightShadow (fun _ ↦ false)) (Equiv.swap (1 : Fin 4) 2)
      (fun i ↦ if i = 2 then 2 else 0) :=
  isShadowIso_of_edgeFun (insertClasp_halfEdge_eq_one (fig8Base_halfEdge ov0 ov1) 4 1 b _ _)
    (withFigureEightShadow_halfEdge _) (by simp) _ _ fig8BaseClaspEdgeFun fig8EdgeVal
    (fig8Base_insertClasp_edgePair_apply ov0 ov1 b) (withFigureEightShadow_edgePair_apply _)
    (by decide)

private theorem fig8Base_insertClasp_isShadowIso_B (ov0 ov1 b : Bool) :
    IsShadowIso
      ((fig8Base ov0 ov1).insertClasp 4 1 b (by decide) (fig8Base_one_ne_edgePair_four ov0 ov1))
      (withFigureEightShadow (fun _ ↦ false)) crossFig8B (fun i ↦ if i = 2 then 0 else 2) :=
  isShadowIso_of_edgeFun (insertClasp_halfEdge_eq_one (fig8Base_halfEdge ov0 ov1) 4 1 b _ _)
    (withFigureEightShadow_halfEdge _) (by simp) _ _ fig8BaseClaspEdgeFun fig8EdgeVal
    (fig8Base_insertClasp_edgePair_apply ov0 ov1 b) (withFigureEightShadow_edgePair_apply _)
    (by decide)

private theorem fig8Base_insertClasp_overPair_eval (ov0 ov1 b : Bool) (k : Fin 4) :
    ((fig8Base ov0 ov1).insertClasp 4 1 b (by decide)
      (fig8Base_one_ne_edgePair_four ov0 ov1)).overPair k = ![ov0, ov1, b, !b] k := by
  fin_cases k <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [show (0 : Fin 4) = (0 : Fin 2).castSucc.castSucc from rfl,
      PDCode.insertClasp_overPair_castSucc_castSucc, fig8Base_overPair]; rfl
  · rw [show (1 : Fin 4) = (1 : Fin 2).castSucc.castSucc from rfl,
      PDCode.insertClasp_overPair_castSucc_castSucc, fig8Base_overPair]; rfl
  · rw [show (2 : Fin 4) = (Fin.last 2).castSucc from rfl,
      PDCode.insertClasp_overPair_castSucc_last]; rfl
  · rw [show (3 : Fin 4) = Fin.last 3 from rfl, PDCode.insertClasp_overPair_last]; rfl

private theorem fig8Base_insertClasp_isTrivial (ov0 ov1 b : Bool) :
    IsTrivialKnot
      ((fig8Base ov0 ov1).insertClasp 4 1 b (by decide)
        (fig8Base_one_ne_edgePair_four ov0 ov1)) := by
  have heq := PDCode.reidemeisterEquiv_insertClasp (fig8Base ov0 ov1) 4 1 b
    (by decide) (fig8Base_one_ne_edgePair_four ov0 ov1) (Or.inl (fig8Base_face_four_one ov0 ov1))
  exact IsTrivialKnot.of_reidemeisterEquiv heq.symm (isTrivialKnot_fig8Base ov0 ov1)

theorem withFigureEightShadow_isTrivial_of_ne (b : Fin 4 → Bool)
    (h : b 0 ≠ b 2 ∨ b 1 ≠ b 3) :
    IsTrivialKnot (withFigureEightShadow b) := by
  rcases h with h02 | h13
  · have h3 : b 2 = !b 0 := Bool.eq_not_of_ne h02.symm
    have hre : PDCode.ReidemeisterEquiv
        ((fig8Base (b 1) (b 3)).insertClasp 4 1 (b 0) (by decide)
          (fig8Base_one_ne_edgePair_four (b 1) (b 3)))
        (withFigureEightShadow b) := by
      refine reidemeisterEquiv_of_isShadowIso
        (fig8Base_insertClasp_isShadowIso_B (b 1) (b 3) (b 0)) fun j ↦ ?_
      rw [withFigureEightShadow_overPair]
      fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp [crossFig8B, fig8Base_insertClasp_overPair_eval, h3]
    exact IsTrivialKnot.of_reidemeisterEquiv hre.symm
      (fig8Base_insertClasp_isTrivial (b 1) (b 3) (b 0))
  · have h3 : b 3 = !b 1 := Bool.eq_not_of_ne h13.symm
    have hre : PDCode.ReidemeisterEquiv
        ((fig8Base (b 0) (b 2)).insertClasp 4 1 (b 1) (by decide)
          (fig8Base_one_ne_edgePair_four (b 0) (b 2)))
        (withFigureEightShadow b) := by
      refine reidemeisterEquiv_of_isShadowIso
        (fig8Base_insertClasp_isShadowIso_A (b 0) (b 2) (b 1)) fun j ↦ ?_
      rw [withFigureEightShadow_overPair]
      fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp [Equiv.swap_apply_def, fig8Base_insertClasp_overPair_eval, h3]
    exact IsTrivialKnot.of_reidemeisterEquiv hre.symm
      (fig8Base_insertClasp_isTrivial (b 0) (b 2) (b 1))

private theorem withFigureEightShadow_exhaustive (b : Fin 4 → Bool) :
    IsFigureEightKnot (withFigureEightShadow b) ∨
      IsTrefoilKnot (withFigureEightShadow b) ∨
      IsTrivialKnot (withFigureEightShadow b) := by
  by_cases h : b 0 ≠ b 2 ∨ b 1 ≠ b 3
  · exact Or.inr (Or.inr (withFigureEightShadow_isTrivial_of_ne b h))
  · have h02 : b 0 = b 2 := by by_contra hne; exact h (Or.inl hne)
    have h13 : b 1 = b 3 := by by_contra hne; exact h (Or.inr hne)
    cases hb0 : b 0 <;> cases hb1 : b 1
    · have hb : b = ![false, false, false, false] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb]; exact Or.inr (Or.inl withFigureEightShadow_isTrefoil_false)
    · have hb : b = ![false, true, false, true] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb]; exact Or.inl withFigureEightShadow_isFigureEight_alt_mirror
    · have hb : b = ![true, false, true, false] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb]; exact Or.inl withFigureEightShadow_isFigureEight_alt
    · have hb : b = ![true, true, true, true] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb]; exact Or.inr (Or.inl withFigureEightShadow_isTrefoil_true)

theorem withFigureEightShadow_isFigureEightKnot_iff (b : Fin 4 → Bool) :
    IsFigureEightKnot (withFigureEightShadow b) ↔
      b = ![true, false, true, false] ∨ b = ![false, true, false, true] := by
  constructor
  · intro hf
    by_contra hne
    have hcases : b 0 ≠ b 2 ∨ b 1 ≠ b 3 ∨
        b = ![true, true, true, true] ∨ b = ![false, false, false, false] := by
      by_cases h : b 0 ≠ b 2 ∨ b 1 ≠ b 3
      · rcases h with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
      · have h02 : b 0 = b 2 := by by_contra h0; exact h (Or.inl h0)
        have h13 : b 1 = b 3 := by by_contra h1; exact h (Or.inr h1)
        cases hb0 : b 0 <;> cases hb1 : b 1
        · exact Or.inr (Or.inr (Or.inr (funext fun i ↦ by
            fin_cases i <;> simp [hb0, hb1, ← h02, ← h13])))
        · exact absurd (Or.inr (funext fun i ↦ by
            fin_cases i <;> simp [hb0, hb1, ← h02, ← h13])) hne
        · exact absurd (Or.inl (funext fun i ↦ by
            fin_cases i <;> simp [hb0, hb1, ← h02, ← h13])) hne
        · exact Or.inr (Or.inr (Or.inl (funext fun i ↦ by
            fin_cases i <;> simp [hb0, hb1, ← h02, ← h13])))
    rcases hcases with h02 | h13 | ht | ht
    · exact not_figureEight_of_trivial (withFigureEightShadow_isTrivial_of_ne b (Or.inl h02)) hf
    · exact not_figureEight_of_trivial (withFigureEightShadow_isTrivial_of_ne b (Or.inr h13)) hf
    · rw [ht] at hf; exact not_figureEight_of_trefoil withFigureEightShadow_isTrefoil_true hf
    · rw [ht] at hf; exact not_figureEight_of_trefoil withFigureEightShadow_isTrefoil_false hf
  · rintro (rfl | rfl)
    · exact withFigureEightShadow_isFigureEight_alt
    · exact withFigureEightShadow_isFigureEight_alt_mirror

theorem withFigureEightShadow_isTrefoilKnot_iff (b : Fin 4 → Bool) :
    IsTrefoilKnot (withFigureEightShadow b) ↔
      b = ![true, true, true, true] ∨ b = ![false, false, false, false] := by
  constructor
  · intro ht
    rcases withFigureEightShadow_exhaustive b with hf | _ | hu
    · exact absurd hf (not_figureEight_of_trefoil ht)
    · by_contra hne
      by_cases h : b 0 ≠ b 2 ∨ b 1 ≠ b 3
      · exact not_trefoil_of_trivial (withFigureEightShadow_isTrivial_of_ne b h) ht
      · have h02 : b 0 = b 2 := by by_contra h0; exact h (Or.inl h0)
        have h13 : b 1 = b 3 := by by_contra h1; exact h (Or.inr h1)
        cases hb0 : b 0 <;> cases hb1 : b 1
        · exact absurd (Or.inr (funext fun i ↦ by
            fin_cases i <;> simp [hb0, hb1, ← h02, ← h13])) hne
        · have hb : b = ![false, true, false, true] := by
            funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
          rw [hb] at ht
          exact not_figureEight_of_trefoil ht withFigureEightShadow_isFigureEight_alt_mirror
        · have hb : b = ![true, false, true, false] := by
            funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
          rw [hb] at ht
          exact not_figureEight_of_trefoil ht withFigureEightShadow_isFigureEight_alt
        · exact absurd (Or.inl (funext fun i ↦ by
            fin_cases i <;> simp [hb0, hb1, ← h02, ← h13])) hne
    · exact absurd ht (not_trefoil_of_trivial hu)
  · rintro (rfl | rfl)
    · exact withFigureEightShadow_isTrefoil_true
    · exact withFigureEightShadow_isTrefoil_false

theorem withFigureEightShadow_isTrivialKnot_iff (b : Fin 4 → Bool) :
    IsTrivialKnot (withFigureEightShadow b) ↔ b 0 ≠ b 2 ∨ b 1 ≠ b 3 := by
  constructor
  · intro hu
    by_contra h
    have h02 : b 0 = b 2 := by by_contra h0; exact h (Or.inl h0)
    have h13 : b 1 = b 3 := by by_contra h1; exact h (Or.inr h1)
    cases hb0 : b 0 <;> cases hb1 : b 1
    · have hb : b = ![false, false, false, false] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb] at hu; exact not_trefoil_of_trivial hu withFigureEightShadow_isTrefoil_false
    · have hb : b = ![false, true, false, true] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb] at hu
      exact not_figureEight_of_trivial hu withFigureEightShadow_isFigureEight_alt_mirror
    · have hb : b = ![true, false, true, false] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb] at hu; exact not_figureEight_of_trivial hu withFigureEightShadow_isFigureEight_alt
    · have hb : b = ![true, true, true, true] := by
        funext i; fin_cases i <;> simp [hb0, hb1, ← h02, ← h13]
      rw [hb] at hu; exact not_trefoil_of_trivial hu withFigureEightShadow_isTrefoil_true
  · exact withFigureEightShadow_isTrivial_of_ne b

/-- Among the 16 crossing assignments on `withFigureEightShadow`, `2` yield figure-eight knots
(the alternating assignments), `2` yield trefoil knots (the constant assignments), and `12`
yield trivial knots. -/
theorem lemmaforeightfig_classification :
    Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (withFigureEightShadow b)} = 2 ∧
    Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (withFigureEightShadow b)} = 2 ∧
    Nat.card {b : Fin 4 → Bool // IsTrivialKnot (withFigureEightShadow b)} = 12 ∧
    (∀ b : Fin 4 → Bool, IsFigureEightKnot (withFigureEightShadow b) ∨
      IsTrefoilKnot (withFigureEightShadow b) ∨ IsTrivialKnot (withFigureEightShadow b)) := by
  classical
  have eAlt : Bool ≃
      {b : Fin 4 → Bool // b = ![true, false, true, false] ∨ b = ![false, true, false, true]} :=
    { toFun := fun x ↦ ⟨![x, !x, x, !x], by cases x <;> simp⟩
      invFun := fun b ↦ b.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun b ↦ Subtype.ext <| funext fun i ↦ by
        rcases b.2 with h | h <;> simp [h] }
  have eConst : Bool ≃
      {b : Fin 4 → Bool // b = ![true, true, true, true] ∨ b = ![false, false, false, false]} :=
    { toFun := fun x ↦ ⟨![x, x, x, x], by cases x <;> simp⟩
      invFun := fun b ↦ b.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun b ↦ Subtype.ext <| funext fun i ↦ by
        rcases b.2 with h | h <;> simp [h] }
  have ePair : Bool × Bool ≃ {b : Fin 4 → Bool // b 0 = b 2 ∧ b 1 = b 3} :=
    { toFun := fun p ↦ ⟨![p.1, p.2, p.1, p.2], rfl, rfl⟩
      invFun := fun b ↦ (b.1 0, b.1 1)
      left_inv := fun _ ↦ Prod.ext rfl rfl
      right_inv := fun b ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i <;> simp [b.2.1, b.2.2] }
  have eFig8 : {b : Fin 4 → Bool // IsFigureEightKnot (withFigureEightShadow b)} ≃
      {b : Fin 4 → Bool // b = ![true, false, true, false] ∨ b = ![false, true, false, true]} :=
    Equiv.subtypeEquivRight withFigureEightShadow_isFigureEightKnot_iff
  have eTref : {b : Fin 4 → Bool // IsTrefoilKnot (withFigureEightShadow b)} ≃
      {b : Fin 4 → Bool // b = ![true, true, true, true] ∨ b = ![false, false, false, false]} :=
    Equiv.subtypeEquivRight withFigureEightShadow_isTrefoilKnot_iff
  have eTriv : {b : Fin 4 → Bool // IsTrivialKnot (withFigureEightShadow b)} ≃
      {b : Fin 4 → Bool // ¬ (b 0 = b 2 ∧ b 1 = b 3)} :=
    Equiv.subtypeEquivRight fun b ↦ by
      rw [withFigureEightShadow_isTrivialKnot_iff]; tauto
  have hCardFig8 : Nat.card
      {b : Fin 4 → Bool // IsFigureEightKnot (withFigureEightShadow b)} = 2 := by
    rw [Nat.card_congr eFig8, ← Nat.card_congr eAlt, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hCardTref : Nat.card
      {b : Fin 4 → Bool // IsTrefoilKnot (withFigureEightShadow b)} = 2 := by
    rw [Nat.card_congr eTref, ← Nat.card_congr eConst, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hCardPair : Nat.card {b : Fin 4 → Bool // b 0 = b 2 ∧ b 1 = b 3} = 4 := by
    rw [← Nat.card_congr ePair, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  have hCardTriv : Nat.card
      {b : Fin 4 → Bool // IsTrivialKnot (withFigureEightShadow b)} = 12 := by
    rw [Nat.card_congr eTriv, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
    rw [Nat.card_eq_fintype_card] at hCardPair
    rw [hCardPair]
    simp
  exact ⟨hCardFig8, hCardTref, hCardTriv, withFigureEightShadow_exhaustive⟩

/-- Generic classification transfer from `withFigureEightShadow` along any shadow isomorphism. -/
theorem classification_of_isShadowIso_figureEight
    (mkD : (Fin 4 → Bool) → PDCode 4)
    (hhe : ∀ b, (mkD b).halfEdge = 1)
    (hep : ∀ b, (mkD b).edgePair = (mkD (fun _ ↦ false)).edgePair)
    (hcc : ∀ b, (mkD b).crossinglessComponentCount =
      (mkD (fun _ ↦ false)).crossinglessComponentCount)
    (hov : ∀ b i, (mkD b).overPair i = b i)
    {cross : Fin 4 ≃ Fin 4} {r : Fin 4 → Fin 4}
    (hsh : IsShadowIso (mkD (fun _ ↦ false)) (withFigureEightShadow (fun _ ↦ false)) cross r) :
    Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (mkD b)} = 2 ∧
    Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (mkD b)} = 2 ∧
    Nat.card {b : Fin 4 → Bool // IsTrivialKnot (mkD b)} = 12 ∧
    (∀ b : Fin 4 → Bool,
      IsFigureEightKnot (mkD b) ∨ IsTrefoilKnot (mkD b) ∨ IsTrivialKnot (mkD b)) := by
  obtain ⟨e, he⟩ := reidemeisterEquiv_transport_overPair mkD withFigureEightShadow
    hhe hep hcc hov withFigureEightShadow_halfEdge withFigureEightShadow_edgePair
    (fun b ↦ by simp) withFigureEightShadow_overPair hsh
  obtain ⟨hCF, hCT, hCU, hDisj⟩ := lemmaforeightfig_classification
  have eFig8 : {b : Fin 4 → Bool // IsFigureEightKnot (mkD b)} ≃
      {b' : Fin 4 → Bool // IsFigureEightKnot (withFigureEightShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  have eTref : {b : Fin 4 → Bool // IsTrefoilKnot (mkD b)} ≃
      {b' : Fin 4 → Bool // IsTrefoilKnot (withFigureEightShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  have eTriv : {b : Fin 4 → Bool // IsTrivialKnot (mkD b)} ≃
      {b' : Fin 4 → Bool // IsTrivialKnot (withFigureEightShadow b')} :=
    Equiv.subtypeEquiv e fun b ↦
      ⟨fun h ↦ h.of_reidemeisterEquiv (he b).symm, fun h ↦ h.of_reidemeisterEquiv (he b)⟩
  refine ⟨?_, ?_, ?_, fun b ↦ ?_⟩
  · rw [Nat.card_congr eFig8]; exact hCF
  · rw [Nat.card_congr eTref]; exact hCT
  · rw [Nat.card_congr eTriv]; exact hCU
  · rcases hDisj (e b) with hf | ht | hu
    · exact Or.inl (hf.of_reidemeisterEquiv (he b))
    · exact Or.inr (Or.inl (ht.of_reidemeisterEquiv (he b)))
    · exact Or.inr (Or.inr (hu.of_reidemeisterEquiv (he b)))

theorem d1d2_isShadowIso_figureEight :
    IsShadowIso (gluedPDCode .D1 .D2 (fun _ ↦ false)) (withFigureEightShadow (fun _ ↦ false))
      (Equiv.refl (Fin 4)) ![3, 3, 2, 3] :=
  isShadowIso_of_edgeFun (gluedPDCode_halfEdge .D1 .D2 _) (withFigureEightShadow_halfEdge _)
    (by
      simp only [gluedPDCode_crossinglessComponentCount,
        withFigureEightShadow_crossinglessComponentCount]
      decide)
    _ _ (gluedEdgeFun .D1 .D2) fig8EdgeVal
    (gluedPDCode_edgePair_apply .D1 .D2 _) (withFigureEightShadow_edgePair_apply _) (by decide)

/-- Classification of the 16 crossing assignments of `D1D2`: 2 figure-eight knots, 2 trefoil
knots, and 12 trivial knots. -/
theorem d1d2_classification :
    Nat.card {b : Fin 4 → Bool // IsFigureEightKnot (gluedPDCode .D1 .D2 b)} = 2 ∧
    Nat.card {b : Fin 4 → Bool // IsTrefoilKnot (gluedPDCode .D1 .D2 b)} = 2 ∧
    Nat.card {b : Fin 4 → Bool // IsTrivialKnot (gluedPDCode .D1 .D2 b)} = 12 ∧
    (∀ b : Fin 4 → Bool, IsFigureEightKnot (gluedPDCode .D1 .D2 b) ∨
      IsTrefoilKnot (gluedPDCode .D1 .D2 b) ∨ IsTrivialKnot (gluedPDCode .D1 .D2 b)) :=
  classification_of_isShadowIso_figureEight (gluedPDCode .D1 .D2)
    (gluedPDCode_halfEdge .D1 .D2) (gluedPDCode_edgePair_eq .D1 .D2)
    (gluedPDCode_crossingless_eq .D1 .D2) (gluedPDCode_overPair .D1 .D2)
    d1d2_isShadowIso_figureEight

end Papers.arxiv_2409_02932
