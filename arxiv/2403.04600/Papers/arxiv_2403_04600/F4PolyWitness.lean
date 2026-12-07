module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04600.Defs
public import PaperLib.InformationTheory.Coding.HermitianDual
public import Mathlib.FieldTheory.Finite.GaloisField

import Papers.arxiv_2403_04600.DefiningSets
import Papers.arxiv_2403_04600.SmallFields

/-!
# $\mathbb{F}_4$ Polynomial Witness Machinery for Example 5.6(1)

Private executable GF(4) polynomial arithmetic and explicit weight-28 codeword certificates in
`C^{⊥_H}` for each of the 6 degree-18 irreducible factors of `X ^ 111 + ω` over
`GaloisField 2 2`, discharging the upper bound `d(C^{⊥_H}) ≤ 28` in
`Papers.arxiv_2403_04600.ExamplesB`.
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Polynomial TauCeti CodingTheory
open scoped Papers.arxiv_2403_04600

private local instance instFactPrimeTwoF4PolyWitness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma card_galoisField_two_two_w : Nat.card (GaloisField 2 2) = 4 :=
  GaloisField.card 2 2 (by decide)

private inductive F4Witness : Type
  | z | o | w | w2
  deriving DecidableEq

private def add4W : F4Witness → F4Witness → F4Witness
  | .z, b => b | a, .z => a | .o, .o => .z | .o, .w => .w2 | .o, .w2 => .w
  | .w, .o => .w2 | .w, .w => .z | .w, .w2 => .o | .w2, .o => .w | .w2, .w => .o
  | .w2, .w2 => .z

private def mul4W : F4Witness → F4Witness → F4Witness
  | .z, _ => .z | _, .z => .z | .o, b => b | a, .o => a
  | .w, .w => .w2 | .w, .w2 => .o | .w2, .w => .o | .w2, .w2 => .w

private noncomputable def F4Witness.toField (ω : GaloisField 2 2) :
    F4Witness → GaloisField 2 2
  | .z => 0
  | .o => 1
  | .w => ω
  | .w2 => ω + 1

private lemma gf4_add_self_w (x : GaloisField 2 2) : x + x = 0 := by
  have : CharP (GaloisField 2 2) 2 := inferInstance
  exact CharTwo.add_self_eq_zero x

private lemma toField_add4W {ω : GaloisField 2 2} (a b : F4Witness) :
    (add4W a b).toField ω = a.toField ω + b.toField ω := by
  have h2 : (2 : GaloisField 2 2) = 0 :=
    one_add_one_eq_two.symm.trans (gf4_add_self_w 1)
  cases a <;> cases b
  all_goals simp only [add4W, F4Witness.toField]
  all_goals ring_nf
  all_goals simp only [h2, mul_zero, add_zero, zero_add]

private lemma toField_mul4W {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    (a b : F4Witness) :
    (mul4W a b).toField ω = a.toField ω * b.toField ω := by
  have hsq : ω ^ 2 = ω + 1 := by
    have h1 : (ω ^ 2 + ω + 1) + (ω + 1) = 0 + (ω + 1) := congrArg (· + (ω + 1)) hω
    calc ω ^ 2 = ω ^ 2 + ((ω + 1) + (ω + 1)) := by rw [gf4_add_self_w, add_zero]
      _ = (ω ^ 2 + ω + 1) + (ω + 1) := by ring
      _ = ω + 1 := by rw [h1, zero_add]
  cases a <;> cases b <;>
    simp only [mul4W, F4Witness.toField, zero_mul, mul_zero, one_mul, mul_one]
  · simpa [sq] using hsq.symm
  · calc (1 : GaloisField 2 2) = ω ^ 2 + ω := by
          rw [hsq, add_comm ω 1, add_assoc, gf4_add_self_w, add_zero]
      _ = ω * (ω + 1) := by ring
  · calc (1 : GaloisField 2 2) = ω ^ 2 + ω := by
          rw [hsq, add_comm ω 1, add_assoc, gf4_add_self_w, add_zero]
      _ = (ω + 1) * ω := by ring
  · calc ω = (ω + 1) + 1 := by rw [add_assoc, gf4_add_self_w, add_zero]
      _ = ω ^ 2 + 1 := by rw [hsq]
      _ = (ω + 1) * (ω + 1) := by
          have : ω ^ 2 + 1 = ω ^ 2 + (ω + ω) + 1 := by rw [gf4_add_self_w, add_zero]
          rw [this]; ring

private lemma toField_eq_zero_iff_w {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    (a : F4Witness) : a.toField ω = 0 ↔ a = .z := by
  cases a
  · simp [F4Witness.toField]
  · simp [F4Witness.toField]
  · simp only [F4Witness.toField, reduceCtorEq, iff_false]
    intro h; simp [h] at hω
  · simp only [F4Witness.toField, reduceCtorEq, iff_false]
    intro h
    have h1 : ω = 1 := by
      calc ω = ω + (1 + 1) := by rw [gf4_add_self_w, add_zero]
        _ = (ω + 1) + 1 := by ring
        _ = 1 := by rw [h, zero_add]
    rw [h1, one_pow, gf4_add_self_w, zero_add] at hω
    exact one_ne_zero hω

private noncomputable def toPoly4W (ω : GaloisField 2 2) :
    List F4Witness → (GaloisField 2 2)[X]
  | [] => 0
  | a :: p => C (a.toField ω) + X * toPoly4W ω p

private def padd4W : List F4Witness → List F4Witness → List F4Witness
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => add4W a b :: padd4W p q

private def scaleMul4W (c : F4Witness) (p : List F4Witness) : List F4Witness :=
  match c with | .z => [] | _ => p.map (mul4W c)

private def pmul4W : List F4Witness → List F4Witness → List F4Witness
  | [], _ => []
  | a :: p, q =>
    padd4W (scaleMul4W a q) (match pmul4W p q with | [] => [] | r => .z :: r)

private def trim4W : List F4Witness → List F4Witness
  | [] => []
  | a :: p => match trim4W p with | [] => if a == .z then [] else [a] | r => a :: r

private lemma toPoly4W_padd4W (ω : GaloisField 2 2) (p q : List F4Witness) :
    toPoly4W ω (padd4W p q) = toPoly4W ω p + toPoly4W ω q := by
  induction p generalizing q with
  | nil => cases q <;> simp [padd4W, toPoly4W]
  | cons a p ih =>
    cases q with
    | nil => simp [padd4W, toPoly4W]
    | cons b q => simp only [padd4W, toPoly4W, toField_add4W, map_add, ih]; ring

private lemma toPoly4W_scaleMul4W {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    (c : F4Witness) (p : List F4Witness) :
    toPoly4W ω (scaleMul4W c p) = C (c.toField ω) * toPoly4W ω p := by
  cases c
  · simp [scaleMul4W, toPoly4W, F4Witness.toField]
  all_goals
    simp only [scaleMul4W]
    induction p with
    | nil => simp [toPoly4W]
    | cons a p ih =>
      simp only [List.map_cons, toPoly4W, toField_mul4W hω, ih, map_mul, mul_add]
      simp only [F4Witness.toField, map_add, map_one]; ring

private lemma toPoly4W_pmul4W {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    (p q : List F4Witness) :
    toPoly4W ω (pmul4W p q) = toPoly4W ω p * toPoly4W ω q := by
  induction p with
  | nil => simp [pmul4W, toPoly4W]
  | cons a p ih =>
    simp only [pmul4W, toPoly4W_padd4W, toPoly4W_scaleMul4W hω]
    have hX : toPoly4W ω (match pmul4W p q with | [] => [] | r => .z :: r) =
        X * (toPoly4W ω p * toPoly4W ω q) := by
      cases h : pmul4W p q with
      | nil => simp [toPoly4W, ← ih, h]
      | cons r rs =>
        have h1 : toPoly4W ω (.z :: (r :: rs)) = X * toPoly4W ω (r :: rs) := by
          simp [toPoly4W, F4Witness.toField]
        rw [h1, ← h, ih]
    rw [hX]; simp only [toPoly4W]; ring

private lemma toPoly4W_trim4W (ω : GaloisField 2 2) (p : List F4Witness) :
    toPoly4W ω (trim4W p) = toPoly4W ω p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim4W]
    split
    next h =>
      by_cases ha : a = .z
      · subst ha; simp [toPoly4W, F4Witness.toField, ← ih, h]
      · simp [ha, toPoly4W, ← ih, h]
    next _ _ =>
      simp [toPoly4W, ← ih]

private lemma toPoly4W_append (ω : GaloisField 2 2) (p q : List F4Witness) :
    toPoly4W ω (p ++ q) = toPoly4W ω p + X ^ p.length * toPoly4W ω q := by
  induction p with
  | nil => simp [toPoly4W]
  | cons a p ih =>
    simp only [List.cons_append, toPoly4W, ih, List.length_cons, pow_succ']; ring

private lemma toPoly4W_replicate_z (ω : GaloisField 2 2) (k : ℕ) :
    toPoly4W ω (List.replicate k F4Witness.z) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, toPoly4W, F4Witness.toField, ih]

private def shiftMulMod18RevW (fTailRev : List F4Witness) :
    List F4Witness → List F4Witness
  | [] => []
  | c :: rest =>
    let shifted := rest ++ [F4Witness.z]
    match c with
    | .z => shifted
    | _ => padd4W shifted (scaleMul4W c fTailRev)

private def mulMod18RevW (fTailRev rRev accRev : List F4Witness) : List F4Witness :=
  accRev.foldl
    (fun res a ↦ padd4W (shiftMulMod18RevW fTailRev res) (scaleMul4W a rRev))
    (List.replicate 18 F4Witness.z)

private def pad18RevW (p : List F4Witness) : List F4Witness :=
  (p ++ List.replicate (18 - p.length) F4Witness.z).reverse

private def pEvalMod18W (p r f : List F4Witness) : List F4Witness :=
  let fTailRev := (f.take 18).reverse
  let rRev := pad18RevW r
  p.foldr
    (fun c accRev ↦
      padd4W (mulMod18RevW fTailRev rRev accRev) (List.replicate 17 F4Witness.z ++ [c]))
    (List.replicate 18 F4Witness.z)

private noncomputable def eval4W {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (ω : GaloisField 2 2) (α : K) (p : List F4Witness) : K :=
  (toPoly4W ω p).eval₂ (algebraMap (GaloisField 2 2) K) α

private lemma padd4W_length_eq {p q : List F4Witness} (h : p.length = q.length) :
    (padd4W p q).length = p.length := by
  induction p generalizing q with
  | nil => cases q <;> simp at h ⊢; rfl
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [padd4W, List.length_cons]
      exact congrArg (· + 1) (ih (by simpa using h))

private lemma padd4W_nil_right (p : List F4Witness) : padd4W p [] = p := by
  cases p <;> rfl

private lemma scaleMul4W_eq_length {c : F4Witness} (hc : c ≠ .z) (p : List F4Witness) :
    (scaleMul4W c p).length = p.length := by
  cases c with
  | z => exact absurd rfl hc
  | o | w | w2 => simp [scaleMul4W]

private lemma shiftMulMod18RevW_length {fTailRev accRev : List F4Witness}
    (hf : fTailRev.length = 18) (ha : accRev.length = 18) :
    (shiftMulMod18RevW fTailRev accRev).length = 18 := by
  cases accRev with
  | nil => simp at ha
  | cons c rest =>
    have hrest : (rest ++ [F4Witness.z]).length = 18 := by simpa using ha
    cases c <;> simp only [shiftMulMod18RevW]
    · exact hrest
    all_goals rw [padd4W_length_eq (by rw [hrest, scaleMul4W_eq_length (by decide), hf]), hrest]

private lemma eval4W_padd4W_rev {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (ω : GaloisField 2 2) (α : K) {p q : List F4Witness} (h : p.length = q.length) :
    eval4W ω α (padd4W p q).reverse = eval4W ω α p.reverse + eval4W ω α q.reverse := by
  induction p generalizing q with
  | nil => cases q <;> simp at h; simp [padd4W, eval4W, toPoly4W]
  | cons x xs ih =>
    cases q with
    | nil => simp at h
    | cons y ys =>
      have hxy : xs.length = ys.length := by simpa using h
      have hlen : (padd4W xs ys).reverse.length = xs.length := by
        rw [List.length_reverse, padd4W_length_eq hxy]
      simp only [padd4W, List.reverse_cons, eval4W, toPoly4W_append, toPoly4W, map_add,
        eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, toField_add4W, hlen,
        List.length_reverse, hxy]
      have ih' := ih hxy
      simp only [eval4W] at ih'
      rw [ih']; simp only [eval₂_X, eval₂_zero, mul_zero, add_zero]; ring

private lemma eval4W_shiftMulMod18RevW {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0) {α : K}
    {f : List F4Witness} (hf19 : f.length = 19) (hflast : f.getLastD .z = .o)
    (hm : eval4W ω α f = 0) {accRev : List F4Witness} (ha : accRev.length = 18) :
    eval4W ω α (shiftMulMod18RevW (f.take 18).reverse accRev).reverse =
      α * eval4W ω α accRev.reverse := by
  have hchar : ∀ y : K, y + y = 0 := fun y ↦ by
    have : y + y = algebraMap (GaloisField 2 2) K (1 + 1) * y := by simp [add_mul]
    rw [this, gf4_add_self_w, map_zero, zero_mul]
  have hf_eq : f = f.take 18 ++ [.o] := by
    rcases List.eq_nil_or_concat f with rfl | ⟨l, x, rfl⟩
    · simp only [List.length_nil] at hf19; omega
    · have hl : l.length = 18 := by simpa using hf19
      have hx : x = .o := by simpa using hflast
      rw [hx, List.concat_eq_append, List.take_left' hl]
  have hα18 : α ^ 18 = eval4W ω α (f.take 18) := by
    have h1 : eval4W ω α f = eval4W ω α (f.take 18) + α ^ 18 := by
      conv_lhs => rw [hf_eq]
      simp [eval4W, toPoly4W_append, toPoly4W, F4Witness.toField, hf19]
    rw [h1] at hm
    calc α ^ 18 = (eval4W ω α (f.take 18) + α ^ 18) + eval4W ω α (f.take 18) := by
          rw [add_comm (eval4W ω α (f.take 18)), add_assoc, hchar, add_zero]
      _ = eval4W ω α (f.take 18) := by rw [hm, zero_add]
  cases accRev with
  | nil => simp at ha
  | cons c rest =>
    have hrest_len : rest.length = 17 := by simpa using ha
    have hsh : (rest ++ [F4Witness.z]).reverse = F4Witness.z :: rest.reverse := by simp
    have hlhs : eval4W ω α (c :: rest).reverse =
        eval4W ω α rest.reverse + algebraMap _ K (c.toField ω) * α ^ 17 := by
      simp [eval4W, toPoly4W_append, toPoly4W, hrest_len]
    have hshift_val :
        eval4W ω α (rest ++ [F4Witness.z]).reverse = α * eval4W ω α rest.reverse := by
      rw [hsh]
      simp only [eval4W, toPoly4W, F4Witness.toField, map_zero, eval₂_mul, eval₂_X, zero_add]
    have hftail_len : (f.take 18).reverse.length = 18 := by simp [hf19]
    have hscale_rev : ∀ d : F4Witness, d ≠ .z →
        eval4W ω α (scaleMul4W d (f.take 18).reverse).reverse =
          algebraMap _ K (d.toField ω) * eval4W ω α (f.take 18) := by
      intro d hd
      have hmap : (scaleMul4W d (f.take 18).reverse).reverse = scaleMul4W d (f.take 18) := by
        cases d with
        | z => exact absurd rfl hd
        | o | w | w2 => simp only [scaleMul4W, List.map_reverse, List.reverse_reverse]
      rw [hmap, eval4W, toPoly4W_scaleMul4W hω]; simp [eval4W]
    cases c with
    | z =>
      simp only [shiftMulMod18RevW, hshift_val, hlhs, F4Witness.toField, map_zero,
        zero_mul, add_zero]
    | o | w | w2 =>
      simp only [shiftMulMod18RevW]
      rw [eval4W_padd4W_rev ω α (by rw [List.length_append, List.length_singleton, hrest_len,
          scaleMul4W_eq_length (by decide), hftail_len]),
        hshift_val, hscale_rev _ (by decide), hlhs, mul_add, ← hα18]
      ring

private lemma eval4W_mulMod18RevW {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0) {α : K}
    {f : List F4Witness} (hf19 : f.length = 19) (hflast : f.getLastD .z = .o)
    (hm : eval4W ω α f = 0) {rRev accRev : List F4Witness} (hr : rRev.length = 18) :
    (mulMod18RevW (f.take 18).reverse rRev accRev).length = 18 ∧
      eval4W ω α (mulMod18RevW (f.take 18).reverse rRev accRev).reverse =
        eval4W ω α accRev.reverse * eval4W ω α rRev.reverse := by
  have hftail : (f.take 18).reverse.length = 18 := by simp [hf19]
  have hgen : ∀ l init : List F4Witness, init.length = 18 →
      (l.foldl (fun res a ↦ padd4W (shiftMulMod18RevW (f.take 18).reverse res)
        (scaleMul4W a rRev)) init).length = 18 ∧
      eval4W ω α (l.foldl (fun res a ↦ padd4W (shiftMulMod18RevW (f.take 18).reverse res)
        (scaleMul4W a rRev)) init).reverse =
        α ^ l.length * eval4W ω α init.reverse +
          eval4W ω α l.reverse * eval4W ω α rRev.reverse := by
    intro l
    induction l with
    | nil => intro init hinit; simp [hinit, eval4W, toPoly4W]
    | cons a l ih =>
      intro init hinit
      have hsh_len : (shiftMulMod18RevW (f.take 18).reverse init).length = 18 :=
        shiftMulMod18RevW_length hftail hinit
      have hsh_val := eval4W_shiftMulMod18RevW hω hf19 hflast hm hinit
      have hstep_len : (padd4W (shiftMulMod18RevW (f.take 18).reverse init)
          (scaleMul4W a rRev)).length = 18 := by
        cases a with
        | z => rw [scaleMul4W, padd4W_nil_right, hsh_len]
        | o | w | w2 =>
          rw [padd4W_length_eq (by rw [hsh_len, scaleMul4W_eq_length (by decide), hr]), hsh_len]
      have hstep_val : eval4W ω α (padd4W (shiftMulMod18RevW (f.take 18).reverse init)
          (scaleMul4W a rRev)).reverse =
          α * eval4W ω α init.reverse +
            algebraMap _ K (a.toField ω) * eval4W ω α rRev.reverse := by
        have hsc : (scaleMul4W a rRev).reverse = scaleMul4W a rRev.reverse := by
          cases a <;> simp [scaleMul4W, List.map_reverse]
        cases a with
        | z => rw [scaleMul4W, padd4W_nil_right, hsh_val]; simp [F4Witness.toField]
        | o | w | w2 =>
          rw [eval4W_padd4W_rev ω α (by rw [hsh_len, scaleMul4W_eq_length (by decide), hr]),
            hsh_val, hsc]
          simp only [eval4W, toPoly4W_scaleMul4W hω, eval₂_mul, eval₂_C]
      obtain ⟨hl1, hl2⟩ := ih _ hstep_len
      refine ⟨hl1, ?_⟩
      simp only [List.foldl_cons]
      rw [hl2, hstep_val]
      simp only [List.length_cons, List.reverse_cons, eval4W, toPoly4W_append, toPoly4W,
        List.length_reverse, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, mul_zero, add_zero]
      simp only [eval4W] at hl2 hstep_val ⊢
      rw [pow_succ']; ring
  obtain ⟨h1, h2⟩ := hgen accRev (List.replicate 18 F4Witness.z) (by simp)
  refine ⟨h1, ?_⟩
  have hrep : eval4W ω α (List.replicate 18 F4Witness.z).reverse = 0 := by
    rw [List.reverse_replicate, eval4W, toPoly4W_replicate_z, eval₂_zero]
  change (mulMod18RevW (f.take 18).reverse rRev accRev).length = 18 at h1
  change eval4W ω α (mulMod18RevW (f.take 18).reverse rRev accRev).reverse = _ at h2
  rw [h2, hrep, mul_zero, zero_add]

private lemma eval4W_pEvalMod18W {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0) {α : K}
    {f : List F4Witness} (hf19 : f.length = 19) (hflast : f.getLastD .z = .o)
    (hm : eval4W ω α f = 0) (p r : List F4Witness) (hr : r.length ≤ 18) :
    (pEvalMod18W p r f).length = 18 ∧
      eval4W ω α (pEvalMod18W p r f).reverse =
        (toPoly4W ω p).eval₂ (algebraMap (GaloisField 2 2) K) (eval4W ω α r) := by
  have hrRev_len : (pad18RevW r).length = 18 := by
    simp only [pad18RevW, List.length_reverse, List.length_append, List.length_replicate]; omega
  have hrRev_val : eval4W ω α (pad18RevW r).reverse = eval4W ω α r := by
    simp [pad18RevW, eval4W, toPoly4W_append, toPoly4W_replicate_z]
  induction p with
  | nil =>
    simp only [pEvalMod18W, List.foldr_nil, List.length_replicate, true_and]
    rw [List.reverse_replicate, eval4W, toPoly4W_replicate_z, eval₂_zero, toPoly4W, eval₂_zero]
  | cons c p ih =>
    obtain ⟨ih_len, ih_val⟩ := ih
    obtain ⟨hm_len, hm_val⟩ :=
      eval4W_mulMod18RevW hω hf19 hflast hm hrRev_len (accRev := pEvalMod18W p r f)
    have hconst_len : (List.replicate 17 F4Witness.z ++ [c]).length = 18 := by simp
    have hconst_val : eval4W ω α (List.replicate 17 F4Witness.z ++ [c]).reverse =
        algebraMap _ K (c.toField ω) := by
      have : (List.replicate 17 F4Witness.z ++ [c]).reverse = c :: List.replicate 17 F4Witness.z :=
        by simp
      rw [this, eval4W, toPoly4W, toPoly4W_replicate_z]; simp
    refine ⟨?_, ?_⟩
    · change (padd4W (mulMod18RevW (f.take 18).reverse (pad18RevW r) (pEvalMod18W p r f))
          (List.replicate 17 F4Witness.z ++ [c])).length = 18
      rw [padd4W_length_eq (by rw [hm_len, hconst_len]), hm_len]
    · change eval4W ω α
        (padd4W (mulMod18RevW (f.take 18).reverse (pad18RevW r) (pEvalMod18W p r f))
          (List.replicate 17 F4Witness.z ++ [c])).reverse = _
      rw [eval4W_padd4W_rev ω α (by rw [hm_len, hconst_len]), hm_val, hconst_val, ih_val,
        hrRev_val]
      simp [toPoly4W]; ring

private lemma eval4W_pow_four_pow {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (ω : GaloisField 2 2) {x : K} (p : List F4Witness) (hp : eval4W ω x p = 0) (m : ℕ) :
    eval4W ω (x ^ (4 ^ m)) p = 0 := by
  have htwo : (2 : K) = 0 := by
    calc (2 : K) = 1 + 1 := one_add_one_eq_two.symm
      _ = algebraMap (GaloisField 2 2) K (1 + 1) := by simp
      _ = 0 := by rw [gf4_add_self_w, map_zero]
  have hadd2 : ∀ u v : K, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v ↦ by
    calc (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
      _ = u ^ 2 + v ^ 2 := by rw [htwo, zero_mul, zero_mul, add_zero]
  have hc4 : ∀ c : GaloisField 2 2, c ^ 4 = c := fun c ↦ by
    let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField 2 2) = 4 := by
      rw [← Nat.card_eq_fintype_card, card_galoisField_two_two_w]
    have hpow := FiniteField.pow_card c
    rwa [hcard] at hpow
  have hev : ∀ (y : K) (q : List F4Witness),
      eval4W ω (y ^ 4) q = (eval4W ω y q) ^ 4 := by
    intro y q
    induction q with
    | nil => simp [eval4W, toPoly4W]
    | cons a q ihq =>
      have hadd4 : ∀ u v : K, (u + v) ^ 4 = u ^ 4 + v ^ 4 := fun u v ↦ by
        calc (u + v) ^ 4 = ((u + v) ^ 2) ^ 2 := by ring
          _ = (u ^ 2 + v ^ 2) ^ 2 := by rw [hadd2]
          _ = (u ^ 2) ^ 2 + (v ^ 2) ^ 2 := by rw [hadd2]
          _ = u ^ 4 + v ^ 4 := by ring
      simp only [eval4W, toPoly4W, eval₂_add, eval₂_C, eval₂_mul, eval₂_X] at ihq ⊢
      rw [hadd4, mul_pow, ← map_pow, hc4, ihq]
  have hstep : ∀ y : K, eval4W ω y p = 0 → eval4W ω (y ^ 4) p = 0 := fun y hy ↦ by
    rw [hev, hy, zero_pow (by decide)]
  induction m with
  | zero => simpa using hp
  | succ m ihm =>
    rw [pow_succ, pow_mul]; exact hstep _ ihm

private noncomputable def toCodeword111 (ω : GaloisField 2 2)
    (v : List F4Witness) : Fin 111 → GaloisField 2 2 :=
  fun i ↦ (v.getD i.1 .z).toField ω

private lemma coeff_toPoly4W (ω : GaloisField 2 2) (v : List F4Witness) (k : ℕ) :
    (toPoly4W ω v).coeff k = (v.getD k .z).toField ω := by
  induction v generalizing k with
  | nil => simp [toPoly4W, F4Witness.toField]
  | cons a p ih =>
    cases k with
    | zero => simp [toPoly4W]
    | succ k => simp [toPoly4W, ih]

private lemma codewordToPoly_toCodeword111 (ω : GaloisField 2 2)
    {v : List F4Witness} (hv : v.length ≤ 111) :
    codewordToPoly (toCodeword111 ω v) = toPoly4W ω v := by
  ext k
  by_cases hk : k < 111
  · have := coeff_codewordToPoly (toCodeword111 ω v) ⟨k, hk⟩
    simpa [toCodeword111, coeff_toPoly4W] using this
  · rw [coeff_codewordToPoly_of_ge _ (Nat.le_of_not_lt hk), coeff_toPoly4W]
    have hdef : v.getD k .z = .z := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : v.length ≤ k)]
    rw [hdef]; rfl

private lemma hammingNorm_toCodeword111 {ω : GaloisField 2 2} (hω : ω ^ 2 + ω + 1 = 0)
    {v : List F4Witness} (hv : v.length ≤ 111) :
    let _ := Classical.decEq (GaloisField 2 2)
    hammingNorm (toCodeword111 ω v) = v.countP (· != .z) := by
  have h1 :
      (let _ := Classical.decEq (GaloisField 2 2); hammingNorm (toCodeword111 ω v)) =
      ((Finset.univ : Finset (Fin 111)).filter fun i ↦ v.getD i.1 .z ≠ .z).card := by
    let _ := Classical.decEq (GaloisField 2 2)
    rw [hammingNorm]
    refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
    simp [toCodeword111, ne_eq, toField_eq_zero_iff_w hω]
  have h2 : ((Finset.univ : Finset (Fin 111)).filter fun i ↦ v.getD i.1 .z ≠ .z).card =
      ((Finset.range 111).filter fun k ↦ v.getD k .z ≠ .z).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
      (fun i j _ _ hij ↦ Fin.ext hij) (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
      exact ⟨i.2, hi⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
  have h3 : ∀ (l : List F4Witness) (n : ℕ), l.length ≤ n →
      ((Finset.range n).filter fun k ↦ l.getD k .z ≠ .z).card = l.countP (· != .z) := by
    intro l
    induction l with
    | nil => intro n _; simp
    | cons a l ih =>
      intro n hn
      cases n with
      | zero => simp at hn
      | succ n =>
        have hln : l.length ≤ n := by simpa using hn
        have hsplit : ((Finset.range (n + 1)).filter fun k ↦ (a :: l).getD k .z ≠ .z).card =
            (if a ≠ .z then 1 else 0) +
              ((Finset.range n).filter fun k ↦ l.getD k .z ≠ .z).card := by
          have hbij : ((Finset.range (n + 1)).filter fun k ↦
                (a :: l).getD k .z ≠ .z) =
              (if a ≠ .z then {0} else ∅) ∪
                (((Finset.range n).filter fun k ↦ l.getD k .z ≠ .z).image (· + 1)) := by
            ext k
            cases k with
            | zero =>
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range,
                Nat.zero_lt_succ, true_and, List.getD_cons_zero, Finset.mem_image,
                Nat.add_eq_zero_iff, one_ne_zero, and_false, exists_false, or_false]
              split_ifs with ha <;> simp [ha]
            | succ k =>
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range,
                Nat.succ_lt_succ_iff, List.getD_cons_succ, Finset.mem_image,
                Nat.succ_inj, exists_eq_right]
              split_ifs <;> simp
          rw [hbij, Finset.card_union_of_disjoint,
            Finset.card_image_of_injective _ Nat.succ_injective]
          · split_ifs <;> simp
          · rw [Finset.disjoint_left]
            intro x hx
            split_ifs at hx <;> simp_all
        rw [hsplit, ih n hln, List.countP_cons]
        cases a <;> simp [add_comm]
  exact (h1.trans h2).trans (h3 v 111 hv)

private def f3_4W : List F4Witness := [.w, .z, .z, .o]
private def f111_4W : List F4Witness := [.w] ++ List.replicate 110 F4Witness.z ++ [.o]
private def x7_4W : List F4Witness := [.z, .z, .z, .z, .z, .z, .z, .o]
private def x19_4W : List F4Witness := List.replicate 19 F4Witness.z ++ [.o]

private def f461_0 : List F4Witness :=
  [.o, .w2, .o, .w2, .o, .w2, .w, .z, .w2, .w, .o, .w2, .z, .w2, .w2, .w2, .o, .o, .o]
private def f461_1 : List F4Witness :=
  [.o, .w2, .w, .w, .o, .w2, .z, .o, .w, .w2, .o, .z, .w2, .o, .w, .w, .w2, .w2, .o]
private def f461_2 : List F4Witness :=
  [.o, .w, .w2, .w, .w2, .o, .z, .w2, .w2, .w2, .w2, .z, .w2, .w2, .w2, .w, .w, .o, .o]
private def f461_3 : List F4Witness :=
  [.o, .w, .w, .w2, .w2, .o, .w, .z, .o, .w, .w2, .o, .z, .w, .o, .w2, .w2, .w, .o]
private def f461_4 : List F4Witness :=
  [.o, .o, .w2, .w2, .w, .w, .w, .z, .w, .w, .w, .w, .z, .o, .w, .w2, .w, .w2, .o]
private def f461_5 : List F4Witness :=
  [.o, .o, .o, .w, .w, .w, .z, .w, .o, .w2, .w, .z, .w2, .w, .o, .w, .o, .w, .o]

private def q19_0 : List F4Witness := [.o, .o]
private def r19_0 : List F4Witness :=
  [.o, .w, .w, .w, .w, .w, .o, .w, .w2, .o, .w2, .w, .w2, .w2, .z, .z, .w]
private def q461_0 : List F4Witness :=
  [.w2, .w2, .z, .w2, .w2, .z, .z, .w2, .w2, .o, .w2, .o, .z, .w2, .w, .w2, .w, .z, .w, .o,
   .z, .w, .w2, .o, .o, .z, .z, .w2, .o, .w, .w2, .w2, .o, .w, .w2, .z, .w2, .z, .w, .o,
   .z, .z, .w, .w2, .o, .w, .w2, .w2, .o, .o, .o, .z, .o, .w2]

private def q19_1 : List F4Witness := [.w2, .o]
private def r19_1 : List F4Witness :=
  [.w2, .w2, .w, .w2, .o, .w2, .w2, .w2, .z, .z, .z, .o, .w, .z, .z, .w2, .z, .o]
private def q461_1 : List F4Witness :=
  [.w2, .w2, .z, .o, .w, .o, .w2, .o, .w, .z, .w2, .z, .w, .w, .w2, .z, .z, .o, .w, .w,
   .o, .z, .w2, .w, .z, .w2, .w, .w, .w2, .o, .w2, .z, .z, .w2, .w2, .o, .z, .w2, .w2, .z,
   .o, .o, .w2, .w, .w2, .w2, .z, .w2, .z, .w2, .z, .w2, .z, .w2]

private def q19_2 : List F4Witness := [.o, .o]
private def r19_2 : List F4Witness :=
  [.o, .w2, .o, .o, .o, .w, .o, .w2, .z, .z, .z, .w2, .w2, .z, .z, .o, .z, .w2]
private def q461_2 : List F4Witness :=
  [.w2, .w2, .o, .w2, .w, .w2, .o, .w2, .z, .z, .o, .o, .o, .w2, .w2, .w2, .z, .w, .z, .w,
   .o, .w2, .w2, .z, .o, .o, .o, .w, .o, .w2, .w2, .z, .w2, .w, .w, .w2, .o, .w, .w, .w,
   .o, .w, .w, .z, .w2, .z, .w, .z, .z, .o, .o, .w2, .w2]

private def q19_3 : List F4Witness := [.w, .o]
private def r19_3 : List F4Witness :=
  [.w, .w, .o, .w2, .w, .o, .w, .w, .w, .w, .w2, .o, .o, .w2, .z, .z, .w]
private def q461_3 : List F4Witness :=
  [.w2, .w2, .w, .o, .z, .w, .w, .o, .o, .z, .w2, .w2, .o, .o, .o, .o, .o, .w2, .z, .w,
   .z, .w, .o, .o, .w, .z, .z, .w2, .w, .w, .w, .z, .w2, .w2, .o, .w2, .z, .w2, .w2, .w2,
   .w2, .w2, .w, .w2]

private def q19_4 : List F4Witness := [.w2, .o]
private def r19_4 : List F4Witness :=
  [.w2, .w, .w2, .o, .w, .w2, .w2, .w, .o, .w2, .w2, .w2, .w, .w2, .z, .z, .w]
private def q461_4 : List F4Witness :=
  [.w2, .w2, .w, .w, .z, .o, .o, .w2, .w, .w2, .w, .w, .w, .z, .w, .w2, .o, .z, .z, .o,
   .w2, .z, .o, .z, .w, .z, .w2, .w2, .w, .o, .z, .w, .o, .w2, .w, .w, .z, .w2, .w, .o,
   .w, .o, .w, .z, .w2, .w, .w2, .w2]

private def q19_5 : List F4Witness := [.w, .o]
private def r19_5 : List F4Witness :=
  [.w, .w2, .w2, .w, .o, .o, .w, .w2, .z, .z, .z, .w, .o, .z, .z, .w, .z, .w]
private def q461_5 : List F4Witness :=
  [.w2, .w, .w, .w2, .o, .w2, .z, .w2, .w2, .z, .w2, .o, .o, .o, .w2, .o, .o, .o, .w2, .w,
   .z, .o, .o, .z, .z, .w, .w, .z, .z, .o, .o, .w, .o, .w, .o, .o, .o, .w, .z, .z, .z,
   .z, .z, .w, .w2, .w2, .w2, .w2, .z, .o, .w2, .o, .w2]

private lemma e461_factors_prod :
    trim4W (pmul4W f3_4W (pmul4W f461_0 (pmul4W f461_1
      (pmul4W f461_2 (pmul4W f461_3 (pmul4W f461_4 f461_5)))))) = f111_4W := by
  decide

private lemma e461_case0 :
    trim4W (padd4W (pmul4W q19_0 f461_0) r19_0) = x19_4W ∧
    pEvalMod18W f461_3 x7_4W f461_0 = List.replicate 18 .z ∧
    pEvalMod18W f461_2 r19_0 f461_0 = List.replicate 18 .z ∧
    (let v := trim4W (pmul4W q461_0 (pmul4W f3_4W (pmul4W f461_0 (pmul4W f461_3 f461_2))))
     v.length ≤ 111 ∧ v.countP (· != .z) = 28) := by
  decide

private lemma e461_case1 :
    trim4W (padd4W (pmul4W q19_1 f461_1) r19_1) = x19_4W ∧
    pEvalMod18W f461_2 x7_4W f461_1 = List.replicate 18 .z ∧
    pEvalMod18W f461_0 r19_1 f461_1 = List.replicate 18 .z ∧
    (let v := trim4W (pmul4W q461_1 (pmul4W f3_4W (pmul4W f461_1 (pmul4W f461_2 f461_0))))
     v.length ≤ 111 ∧ v.countP (· != .z) = 28) := by
  decide

private lemma e461_case2 :
    trim4W (padd4W (pmul4W q19_2 f461_2) r19_2) = x19_4W ∧
    pEvalMod18W f461_5 x7_4W f461_2 = List.replicate 18 .z ∧
    pEvalMod18W f461_3 r19_2 f461_2 = List.replicate 18 .z ∧
    (let v := trim4W (pmul4W q461_2 (pmul4W f3_4W (pmul4W f461_2 (pmul4W f461_5 f461_3))))
     v.length ≤ 111 ∧ v.countP (· != .z) = 28) := by
  decide

private lemma e461_case3 :
    trim4W (padd4W (pmul4W q19_3 f461_3) r19_3) = x19_4W ∧
    pEvalMod18W f461_4 x7_4W f461_3 = List.replicate 18 .z ∧
    pEvalMod18W f461_5 r19_3 f461_3 = List.replicate 18 .z ∧
    (let v := trim4W (pmul4W q461_3 (pmul4W f3_4W (pmul4W f461_3 (pmul4W f461_4 f461_5))))
     v.length ≤ 111 ∧ v.countP (· != .z) = 28) := by
  decide

private lemma e461_case4 :
    trim4W (padd4W (pmul4W q19_4 f461_4) r19_4) = x19_4W ∧
    pEvalMod18W f461_0 x7_4W f461_4 = List.replicate 18 .z ∧
    pEvalMod18W f461_1 r19_4 f461_4 = List.replicate 18 .z ∧
    (let v := trim4W (pmul4W q461_4 (pmul4W f3_4W (pmul4W f461_4 (pmul4W f461_0 f461_1))))
     v.length ≤ 111 ∧ v.countP (· != .z) = 28) := by
  decide

private lemma e461_case5 :
    trim4W (padd4W (pmul4W q19_5 f461_5) r19_5) = x19_4W ∧
    pEvalMod18W f461_1 x7_4W f461_5 = List.replicate 18 .z ∧
    pEvalMod18W f461_4 r19_5 f461_5 = List.replicate 18 .z ∧
    (let v := trim4W (pmul4W q461_5 (pmul4W f3_4W (pmul4W f461_5 (pmul4W f461_1 f461_4))))
     v.length ≤ 111 ∧ v.countP (· != .z) = 28) := by
  decide

private lemma e461_minDist_le_of_case {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0) {α : K}
    (hα : IsPrimitiveRoot α 333)
    (hαn : α ^ 111 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2))
    (hdual_eq :
      let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
        cyclotomicCosetMod 4 333 19
      let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A
      Submodule.hermitianDual 2 hq4 C =
        constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α
          (A ∪ cyclotomicCosetMod 4 333 37))
    {fi fj fk q19 r19 q461 : List F4Witness}
    (hfi19 : fi.length = 19) (hfilast : fi.getLastD .z = .o) (hr19 : r19.length ≤ 18)
    (hx19 : trim4W (padd4W (pmul4W q19 fi) r19) = x19_4W)
    (he7 : pEvalMod18W fj x7_4W fi = List.replicate 18 .z)
    (he19 : pEvalMod18W fk r19 fi = List.replicate 18 .z)
    (hv_len : (trim4W (pmul4W q461 (pmul4W f3_4W (pmul4W fi (pmul4W fj fk))))).length ≤ 111)
    (hv_wt : (trim4W (pmul4W q461 (pmul4W f3_4W (pmul4W fi (pmul4W fj fk))))).countP
      (· != .z) = 28)
    (hfi_zero : eval4W (ω : GaloisField 2 2) α fi = 0) : (
    let _ := Classical.decEq (GaloisField 2 2)
    let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
      cyclotomicCosetMod 4 333 19
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A
    (Submodule.hermitianDual 2 hq4 C :
      Set (Fin 111 → GaloisField 2 2)).hammingMinDist ≤ 28) := by
  let _ := Classical.decEq (GaloisField 2 2)
  set v := trim4W (pmul4W q461 (pmul4W f3_4W (pmul4W fi (pmul4W fj fk))))
  have h7 : eval4W (ω : GaloisField 2 2) (α ^ 7) fj = 0 := by
    have hpe := (eval4W_pEvalMod18W hω hfi19 hfilast hfi_zero fj x7_4W (by decide)).2
    rw [he7, List.reverse_replicate, eval4W, toPoly4W_replicate_z, eval₂_zero] at hpe
    have hx7 : eval4W (ω : GaloisField 2 2) α x7_4W = α ^ 7 := by
      simp [eval4W, x7_4W, toPoly4W, F4Witness.toField]; ring
    rw [hx7] at hpe
    exact hpe.symm
  have hr19_val : eval4W (ω : GaloisField 2 2) α r19 = α ^ 19 := by
    have hx19p := congrArg (toPoly4W (ω : GaloisField 2 2)) hx19
    rw [toPoly4W_trim4W, toPoly4W_padd4W, toPoly4W_pmul4W hω] at hx19p
    have hx19r : toPoly4W (ω : GaloisField 2 2) x19_4W = X ^ 19 := by
      rw [x19_4W, toPoly4W_append, toPoly4W_replicate_z, List.length_replicate]
      simp [toPoly4W, F4Witness.toField]
    rw [hx19r] at hx19p
    have he := congrArg (eval₂ (algebraMap (GaloisField 2 2) K) α) hx19p
    simp only [eval₂_add, eval₂_mul, eval₂_X_pow] at he
    change eval4W _ α q19 * eval4W _ α fi + eval4W _ α r19 = α ^ 19 at he
    rw [hfi_zero, mul_zero, zero_add] at he
    exact he
  have h19 : eval4W (ω : GaloisField 2 2) (α ^ 19) fk = 0 := by
    have hpe := (eval4W_pEvalMod18W hω hfi19 hfilast hfi_zero fk r19 hr19).2
    rw [he19, List.reverse_replicate, eval4W, toPoly4W_replicate_z, eval₂_zero] at hpe
    rw [hr19_val] at hpe
    exact hpe.symm
  have h37 : eval4W (ω : GaloisField 2 2) (α ^ 37) f3_4W = 0 := by
    have hchar : ∀ y : K, y + y = 0 := fun y ↦ by
      have : y + y = algebraMap (GaloisField 2 2) K (1 + 1) * y := by simp [add_mul]
      rw [this, gf4_add_self_w, map_zero, zero_mul]
    simp only [eval4W, f3_4W, toPoly4W, F4Witness.toField, eval₂_add, eval₂_C, eval₂_mul,
      eval₂_X, eval₂_one, map_zero, map_one, mul_zero, add_zero, zero_add]
    calc algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) + α ^ 37 * (α ^ 37 * (α ^ 37 * 1))
        = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) + α ^ 111 := by ring
      _ = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) +
          algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) := by rw [hαn]
      _ = 0 := hchar _
  have hcoset : ∀ (s₀ : ℕ) (p : List F4Witness),
      eval4W (ω : GaloisField 2 2) (α ^ s₀) p = 0 →
      ∀ s ∈ cyclotomicCosetMod 4 333 s₀, eval4W (ω : GaloisField 2 2) (α ^ s) p = 0 := by
    intro s₀ p hp s hs
    obtain ⟨_, m, hm⟩ := (mem_cyclotomicCosetMod (q := 4) (N := 333) (s := s₀)).mp hs
    have ha1 : α ^ 333 = 1 := hα.pow_eq_one
    have hsame : ∀ a b : ℕ, a ≡ b [MOD 333] → α ^ a = α ^ b := fun a b hab ↦ by
      rw [← Nat.div_add_mod a 333, ← Nat.div_add_mod b 333, hab]
      simp only [pow_add, pow_mul, ha1, one_pow, one_mul]
    have hpow : α ^ s = (α ^ s₀) ^ (4 ^ m) := by
      rw [hsame s (s₀ * 4 ^ m) hm, pow_mul]
    rw [hpow]
    exact eval4W_pow_four_pow (ω : GaloisField 2 2) p hp m
  let w := toCodeword111 (ω : GaloisField 2 2) v
  have hw_mem : w ∈ Submodule.hermitianDual 2 hq4
      (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α
        (cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
          cyclotomicCosetMod 4 333 19)) := by
    rw [hdual_eq, mem_constacyclicCodeOfDefiningSet]
    intro s hs
    change Polynomial.eval₂ (algebraMap (GaloisField 2 2) K) (α ^ s) (codewordToPoly w) = 0
    rw [codewordToPoly_toCodeword111 _ hv_len]
    have hv_poly : toPoly4W (ω : GaloisField 2 2) v =
        toPoly4W (ω : GaloisField 2 2) q461 * (toPoly4W (ω : GaloisField 2 2) f3_4W *
          (toPoly4W (ω : GaloisField 2 2) fi * (toPoly4W (ω : GaloisField 2 2) fj *
            toPoly4W (ω : GaloisField 2 2) fk))) := by
      simp only [v, toPoly4W_trim4W, toPoly4W_pmul4W hω]
    rw [hv_poly, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_mul]
    simp only [Finset.mem_union] at hs
    rcases hs with ((h | h) | h) | h
    · rw [show (toPoly4W (ω : GaloisField 2 2) fi).eval₂ (algebraMap _ K) (α ^ s) = 0 from
        hcoset 1 fi (by simpa using hfi_zero) s h]
      simp
    · rw [show (toPoly4W (ω : GaloisField 2 2) fj).eval₂ (algebraMap _ K) (α ^ s) = 0 from
        hcoset 7 fj h7 s h]
      simp
    · rw [show (toPoly4W (ω : GaloisField 2 2) fk).eval₂ (algebraMap _ K) (α ^ s) = 0 from
        hcoset 19 fk h19 s h]
      simp
    · rw [show (toPoly4W (ω : GaloisField 2 2) f3_4W).eval₂ (algebraMap _ K) (α ^ s) = 0 from
        hcoset 37 f3_4W h37 s h]
      simp
  have hw_norm : hammingNorm w = 28 :=
    (hammingNorm_toCodeword111 hω hv_len).trans hv_wt
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    rw [h0, hammingNorm_zero] at hw_norm
    omega
  exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hw_mem hw_ne).trans
    (le_of_eq hw_norm)

/-- Auxiliary certification of `d(C^{⊥_H}) ≤ 28` for Example 5.6(1) given the defining-set
characterization `hdual_eq` of `C^{⊥_H}`. -/
theorem e461_dual_minDist_le_28_of_dual_eq
    (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {ω : (GaloisField 2 2)ˣ}
    (hω : (ω : GaloisField 2 2) ^ 2 + ω + 1 = 0)
    {K : Type*} [Field K] [Algebra (GaloisField 2 2) K] {α : K}
    (hα : IsPrimitiveRoot α 333)
    (hαn : α ^ 111 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2))
    (hdual_eq :
      let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
        cyclotomicCosetMod 4 333 19
      let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A
      Submodule.hermitianDual 2 hq4 C =
        constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α
          (A ∪ cyclotomicCosetMod 4 333 37)) : (
    let _ := Classical.decEq (GaloisField 2 2)
    let A := cyclotomicCosetMod 4 333 1 ∪ cyclotomicCosetMod 4 333 7 ∪
      cyclotomicCosetMod 4 333 19
    let C := constacyclicCodeOfDefiningSet (F := GaloisField 2 2) 111 α A
    (Submodule.hermitianDual 2 hq4 C :
      Set (Fin 111 → GaloisField 2 2)).hammingMinDist ≤ 28) := by
  let _ := Classical.decEq (GaloisField 2 2)
  have hprod := congrArg (toPoly4W (ω : GaloisField 2 2)) e461_factors_prod
  rw [toPoly4W_trim4W, toPoly4W_pmul4W hω, toPoly4W_pmul4W hω, toPoly4W_pmul4W hω,
    toPoly4W_pmul4W hω, toPoly4W_pmul4W hω, toPoly4W_pmul4W hω] at hprod
  have hf111 : toPoly4W (ω : GaloisField 2 2) f111_4W =
      X ^ 111 + C (ω : GaloisField 2 2) := by
    rw [f111_4W, toPoly4W_append, toPoly4W_append, toPoly4W_replicate_z]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
      toPoly4W, F4Witness.toField, map_one, mul_zero, add_zero, zero_add, mul_one]
    ring
  rw [hf111] at hprod
  have hev111 : (X ^ 111 + C (ω : GaloisField 2 2)).eval₂
      (algebraMap (GaloisField 2 2) K) α = 0 := by
    have hchar : ∀ y : K, y + y = 0 := fun y ↦ by
      have : y + y = algebraMap (GaloisField 2 2) K (1 + 1) * y := by simp [add_mul]
      rw [this, gf4_add_self_w, map_zero, zero_mul]
    simp only [eval₂_add, eval₂_X_pow, eval₂_C, hαn]
    exact hchar _
  rw [← hprod] at hev111
  simp only [eval₂_mul] at hev111
  have hf3_ne : eval4W (ω : GaloisField 2 2) α f3_4W ≠ 0 := by
    intro hf3
    have hchar : ∀ y : K, y + y = 0 := fun y ↦ by
      have : y + y = algebraMap (GaloisField 2 2) K (1 + 1) * y := by simp [add_mul]
      rw [this, gf4_add_self_w, map_zero, zero_mul]
    simp only [eval4W, f3_4W, toPoly4W, F4Witness.toField, eval₂_add, eval₂_C, eval₂_mul,
      eval₂_X, eval₂_one, map_zero, map_one, mul_zero, add_zero, zero_add] at hf3
    have hα3 : α ^ 3 = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) := by
      calc α ^ 3 = α ^ 3 * 1 := (mul_one _).symm
        _ = (algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) +
              algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2)) +
              α ^ 3 * 1 := by rw [hchar, zero_add]
        _ = (algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) + α * (α * (α * 1))) +
              algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) := by ring
        _ = algebraMap (GaloisField 2 2) K (ω : GaloisField 2 2) := by
          rw [hf3, zero_add]
    have hα9 : α ^ 9 = 1 := by
      have hord := orderOf_eq_three_of_sq_add_self_add_one_eq_zero hω
      calc α ^ 9 = (α ^ 3) ^ 3 := by ring
        _ = algebraMap (GaloisField 2 2) K ((ω : GaloisField 2 2) ^ 3) := by
          rw [hα3, map_pow]
        _ = 1 := by
          have hw3 : (ω : GaloisField 2 2) ^ 3 = 1 := by
            have := pow_orderOf_eq_one ω
            rw [hord] at this
            exact congrArg Units.val this
          rw [hw3, map_one]
    have hdvd : 333 ∣ 9 := (hα.pow_eq_one_iff_dvd 9).mp hα9
    omega
  rcases mul_eq_zero.mp hev111 with hf3 | hrest
  · exact absurd hf3 hf3_ne
  rcases mul_eq_zero.mp hrest with h0 | hrest
  · exact e461_minDist_le_of_case hq4 hω hα hαn hdual_eq (by decide) (by decide) (by decide)
      e461_case0.1 e461_case0.2.1 e461_case0.2.2.1 e461_case0.2.2.2.1 e461_case0.2.2.2.2 h0
  rcases mul_eq_zero.mp hrest with h1 | hrest
  · exact e461_minDist_le_of_case hq4 hω hα hαn hdual_eq (by decide) (by decide) (by decide)
      e461_case1.1 e461_case1.2.1 e461_case1.2.2.1 e461_case1.2.2.2.1 e461_case1.2.2.2.2 h1
  rcases mul_eq_zero.mp hrest with h2 | hrest
  · exact e461_minDist_le_of_case hq4 hω hα hαn hdual_eq (by decide) (by decide) (by decide)
      e461_case2.1 e461_case2.2.1 e461_case2.2.2.1 e461_case2.2.2.2.1 e461_case2.2.2.2.2 h2
  rcases mul_eq_zero.mp hrest with h3 | hrest
  · exact e461_minDist_le_of_case hq4 hω hα hαn hdual_eq (by decide) (by decide) (by decide)
      e461_case3.1 e461_case3.2.1 e461_case3.2.2.1 e461_case3.2.2.2.1 e461_case3.2.2.2.2 h3
  rcases mul_eq_zero.mp hrest with h4 | h5
  · exact e461_minDist_le_of_case hq4 hω hα hαn hdual_eq (by decide) (by decide) (by decide)
      e461_case4.1 e461_case4.2.1 e461_case4.2.2.1 e461_case4.2.2.2.1 e461_case4.2.2.2.2 h4
  · exact e461_minDist_le_of_case hq4 hω hα hαn hdual_eq (by decide) (by decide) (by decide)
      e461_case5.1 e461_case5.2.1 e461_case5.2.2.1 e461_case5.2.2.2.1 e461_case5.2.2.2.2 h5

end Papers.arxiv_2403_04600
