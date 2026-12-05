module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15053.RatBitSize
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Polynomial-Time Complexity of Contiguous Boundary Guarding (Theorem 3)

This module proves that the exact rational Contiguous Boundary Guarding algorithm from
`RatPolygon.lean`, `RatVisibility.lean`, and `RatGreedy.lean` runs in deterministic polynomial time
in the Turing-machine model of `CslibFrontier` (`Turing.MultiTapeTM.ComputableInPolyTime` and
`Cslib.Complexity.P`), establishing **Theorem 3** of *Contiguous Boundary Guarding*
(`arXiv:2412.15053`, `main.tex:434-436`):

* `ratFarthestCCW_polyTime` / `ratFarthestCW_polyTime`: polynomial-time companions of Lemma 3.
* `ratGreedyGuardCount_polyTime`: polynomial-time companion of Theorem 2 and Corollary 1, using
  the projective degree-1 denominator bit-size bound `ratFarthestCCW_den_size_le`.
* `ratOptGuardNumber_polyTime`: polynomial-time computation of the exact optimal guard count.
* `cbg_mem_P`: **Theorem 3** (`cbgDecisionLanguage ∈ Cslib.Complexity.P encCBGInput`).

## Main definitions

* `encRatPt`, `encRatPoly`, `encCBGInput`: canonical binary Turing-machine encodings.
* `cbgDecisionLanguage`: the Contiguous Boundary Guarding decision language on simple CCW rational
  polygons `(verts, k)` with `optGuardNumber (ratPolyToPolygon verts) ≤ k`.

## Main results

* `ratIsSimpleCCW_polyTime`, `ratPointInPoly_polyTime`, `ratSees_polyTime`,
  `ratCoversArc_polyTime`: polynomial-time exact rational geometric predicates.
* `ratFarthestCCW_polyTime`, `ratFarthestCW_polyTime`: polynomial-time farthest-point steps.
* `ratGreedyGuardCount_polyTime`: polynomial-time greedy algorithm.
* `ratOptGuardNumber_polyTime`: polynomial-time optimal guard-number computation.
* `ratCBGDecide_polyTime`: polynomial-time decision procedure.
* `cbg_mem_P`: Theorem 3 (`cbgDecisionLanguage ∈ Cslib.Complexity.P encCBGInput`).
-/

public section

namespace Papers.arxiv_2412_15053

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Canonical Binary Encodings and Decision Language -/

/-- Canonical binary encoding of a rational planar point `ℚ × ℚ`. -/
abbrev encRatPt : RatPt ↪ List Bool := encPair encRat encRat

/-- Canonical binary encoding of a rational polygon vertex list `List (ℚ × ℚ)`. -/
abbrev encRatPoly : List RatPt ↪ List Bool := encList encRatPt

/-- Canonical binary encoding of a Contiguous Boundary Guarding instance `(verts, k)`. -/
abbrev encCBGInput : (List RatPt × ℕ) ↪ List Bool := encPair encRatPoly encNat

/-- Decision language for Contiguous Boundary Guarding (`main.tex:434-436`): pairs `(verts, k)`
where `verts` has at least `3` vertices, defines a simple CCW polygon `P`, and `P` admits a
contiguous boundary guarding of size at most `k` (`optGuardNumber P ≤ k`). -/
def cbgDecisionLanguage : Set (List RatPt × ℕ) :=
  {inst | ∃ (h3 : 3 ≤ inst.1.length),
    have : NeZero inst.1.length := ⟨by omega⟩
    (ratPolyToPolygon inst.1).IsSimple ℝ ∧
    IsCCW (ratPolyToPolygon inst.1) ∧
    optGuardNumber (ratPolyToPolygon inst.1) ≤ inst.2}

/-- Semantic membership characterization for `cbgDecisionLanguage`. -/
theorem mem_cbgDecisionLanguage_iff {inst : List RatPt × ℕ} :
    inst ∈ cbgDecisionLanguage ↔
      ∃ (h3 : 3 ≤ inst.1.length),
        have : NeZero inst.1.length := ⟨by omega⟩
        (ratPolyToPolygon inst.1).IsSimple ℝ ∧
        IsCCW (ratPolyToPolygon inst.1) ∧
        optGuardNumber (ratPolyToPolygon inst.1) ≤ inst.2 :=
  Iff.rfl

/-! ### Reusable Polynomial-Time Combinators -/

private theorem comp_pair {α β₁ β₂ γ : Type}
    {encIn : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool}
    {encOut : γ ↪ List Bool}
    {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInPolyTime (fun p : β₁ × β₂ => f p.1 p.2) (encPair enc₁ enc₂) encOut)
    (hg₁ : ComputableInPolyTime g₁ encIn enc₁)
    (hg₂ : ComputableInPolyTime g₂ encIn enc₂) :
    ComputableInPolyTime (fun a => f (g₁ a) (g₂ a)) encIn encOut :=
  hf.comp' (hg₁.prod hg₂)

private theorem comp_pair3 {α β₁ β₂ β₃ γ : Type}
    {encIn : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool}
    {enc₃ : β₃ ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : β₁ → β₂ → β₃ → γ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (hf : ComputableInPolyTime (fun p : (β₁ × β₂) × β₃ => f p.1.1 p.1.2 p.2)
      (encPair (encPair enc₁ enc₂) enc₃) encOut)
    (hg₁ : ComputableInPolyTime g₁ encIn enc₁)
    (hg₂ : ComputableInPolyTime g₂ encIn enc₂)
    (hg₃ : ComputableInPolyTime g₃ encIn enc₃) :
    ComputableInPolyTime (fun a => f (g₁ a) (g₂ a) (g₃ a)) encIn encOut :=
  hf.comp' ((hg₁.prod hg₂).prod hg₃)

private theorem comp_pair4 {α β₁ β₂ β₃ β₄ γ : Type}
    {encIn : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool}
    {enc₃ : β₃ ↪ List Bool} {enc₄ : β₄ ↪ List Bool} {encOut : γ ↪ List Bool}
    {f : β₁ → β₂ → β₃ → β₄ → γ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃} {g₄ : α → β₄}
    (hf : ComputableInPolyTime (fun p : ((β₁ × β₂) × β₃) × β₄ => f p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair enc₁ enc₂) enc₃) enc₄) encOut)
    (hg₁ : ComputableInPolyTime g₁ encIn enc₁)
    (hg₂ : ComputableInPolyTime g₂ encIn enc₂)
    (hg₃ : ComputableInPolyTime g₃ encIn enc₃)
    (hg₄ : ComputableInPolyTime g₄ encIn enc₄) :
    ComputableInPolyTime (fun a => f (g₁ a) (g₂ a) (g₃ a) (g₄ a)) encIn encOut :=
  hf.comp' (((hg₁.prod hg₂).prod hg₃).prod hg₄)

private theorem poly_cons {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {head : γ → α} {tail : γ → List α}
    (hh : ComputableInPolyTime head encIn encA)
    (ht : ComputableInPolyTime tail encIn (encList encA)) :
    ComputableInPolyTime (fun x => head x :: tail x) encIn (encList encA) :=
  (cons encA).comp (hh.prod ht)

private theorem poly_singleton {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f : γ → α} (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x => [f x]) encIn (encList encA) :=
  poly_cons hf (const ([] : List α))

private theorem poly_option_to_list {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {opt : γ → Option α}
    (hopt : ComputableInPolyTime opt encIn (encOption encA)) :
    ComputableInPolyTime (fun x => Option.elim (opt x) [] fun a => [a]) encIn (encList encA) :=
  optionElimWithInput hopt (const ([] : List α)) (poly_singleton (snd encIn encA))

private theorem poly_rat_natCast_unary {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => (f x : ℚ)) encIn encRat :=
  rat_natCast.comp (unary_to_binary.comp hf)

private theorem poly_rat_intCast {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableInPolyTime f encIn encIntBin) :
    ComputableInPolyTime (fun x => (f x : ℚ)) encIn encRat :=
  rat_intCast.comp hf

private theorem poly_map {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f encA encB) :
    ComputableInPolyTime (fun x => (list x).map f) encIn (encList encB) :=
  mapWith (encP := encBool) (f := fun p : Bool × α => f p.2)
    (hf.comp (snd encBool encA)) (const false) hlist

private theorem poly_mapWithInput {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {list : γ → List α} {f : γ → α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime (fun p : γ × α => f p.1 p.2) (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map (f x)) encIn (encList encB) :=
  mapWith (f := fun p : γ × α => f p.1 p.2) hf id' hlist

private theorem poly_allWithInput {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {list : γ → List α} {test : γ → α → Bool}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (htest : ComputableInPolyTime (fun p : γ × α => test p.1 p.2) (encPair encIn encA) encBool) :
    ComputableInPolyTime (fun x => (list x).all (test x)) encIn encBool :=
  allWith (test := fun p : γ × α => test p.1 p.2) htest id' hlist

/-- Any `foldl` whose step always selects one of its two arguments (`min`, `max`, etc.) runs in
polynomial time with zero accumulator size growth. -/
private theorem foldl_select_polyTime {γ α : Type}
    {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {init : γ → α} {step : α → α → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hinit : ComputableInPolyTime init encIn encA)
    (hstep : ComputableInPolyTime (fun p : α × α => step p.1 p.2) (encPair encA encA) encA)
    (hchoice : ∀ a b : α, step a b = a ∨ step a b = b) :
    ComputableInPolyTime (fun x => (list x).foldl step (init x)) encIn encA := by
  refine (foldl_spec hlist hinit hstep
    (fun x consumed state => state = init x ∨ state ∈ consumed)
    (fun _ => Or.inl rfl)
    (fun _ consumed state value _ hinv => by
      rcases hchoice state value with h | h
      · rw [h]; rcases hinv with h0 | hmem
        · exact Or.inl h0
        · exact Or.inr (List.mem_append_left _ hmem)
      · rw [h]; exact Or.inr (List.mem_append_right _ List.mem_cons_self))
    (size := fun x => (encA (init x)).length + (encList encA (list x)).length)
    (hinit.polyBounded_length.add hlist.polyBounded_length)
    (fun x consumed state hpre hinv => by
      rcases hinv with rfl | hmem
      · exact Nat.le_add_right _ _
      · exact (SizedListEncoding.length_elem_le (encA := encA) (encL := encList encA)
          (list x) state (hpre.subset hmem)).trans (Nat.le_add_left _ _))).1

/-- Summing a list of rationals via `foldl (· + ·) 0` runs in polynomial time because
`ratCoordSize (a + b) ≤ ratCoordSize a + ratCoordSize b + 1`. -/
private theorem foldl_rat_sum_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {list : γ → List ℚ} (hlist : ComputableInPolyTime list encIn (encList encRat)) :
    ComputableInPolyTime (fun x => (list x).foldl (· + ·) 0) encIn encRat := by
  have hcoord_le_enc : ∀ q : ℚ, ratCoordSize q ≤ (encRat q).length := fun q => by
    rw [length_encRat]; simp only [ratCoordSize_eq]; omega
  have henc_le_coord : ∀ q : ℚ, (encRat q).length ≤ 3 * ratCoordSize q + 3 := fun q => by
    rw [length_encRat]; simp only [ratCoordSize_eq]; omega
  refine (foldl_spec hlist (const (0 : ℚ)) rat_add
    (fun _ consumed acc => ratCoordSize acc ≤ (consumed.map fun q => ratCoordSize q + 1).sum + 1)
    (fun _ => by change ratCoordSize 0 ≤ 0 + 1; decide)
    (fun _ consumed state value _ hinv => by
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hadd := ratCoordSize_add_le state value
      omega)
    (size := fun x => 3 * ((encList encRat (list x)).length *
      ((encList encRat (list x)).length + 1) + 1) + 3)
    (by
      have hL := hlist.polyBounded_length
      exact ((PolyBounded.const 3).mul ((hL.mul (hL.add (PolyBounded.const 1))).add
        (PolyBounded.const 1))).add (PolyBounded.const 3))
    (fun x consumed state hpre hinv => by
      have hsum_le : (consumed.map fun q => ratCoordSize q + 1).sum ≤
          consumed.length * ((encList encRat (list x)).length + 1) := by
        have hall : ∀ n ∈ consumed.map (fun q => ratCoordSize q + 1),
            n ≤ (encList encRat (list x)).length + 1 := by
          intro n hn
          rw [List.mem_map] at hn; obtain ⟨q, hq, rfl⟩ := hn
          have hqL : (encRat q).length ≤ (encList encRat (list x)).length :=
            SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
              (list x) q (hpre.subset hq)
          have := hcoord_le_enc q
          omega
        simpa [List.length_map] using List.sum_le_length_nsmul _ _ hall
      have hlen_le : consumed.length ≤ (encList encRat (list x)).length :=
        hpre.length_le.trans
          (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) (list x))
      have hmul_le : consumed.length * ((encList encRat (list x)).length + 1) ≤
          (encList encRat (list x)).length * ((encList encRat (list x)).length + 1) :=
        Nat.mul_le_mul_right _ hlen_le
      have h1 := henc_le_coord state
      omega)).1

/-! ### Part 1: Primitive Rational Vector & Segment Operations -/

private theorem ratSub_poly' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → RatPt}
    (hf : ComputableInPolyTime f encIn encRatPt)
    (hg : ComputableInPolyTime g encIn encRatPt) :
    ComputableInPolyTime (fun x => ratSub (f x) (g x)) encIn encRatPt := by
  simp only [ratSub_apply]
  exact (rat_sub' hf.fst' hg.fst').prod (rat_sub' hf.snd' hg.snd')

private theorem ratAdd_poly' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → RatPt}
    (hf : ComputableInPolyTime f encIn encRatPt)
    (hg : ComputableInPolyTime g encIn encRatPt) :
    ComputableInPolyTime (fun x => ratAdd (f x) (g x)) encIn encRatPt := by
  simp only [ratAdd_apply]
  exact (rat_add' hf.fst' hg.fst').prod (rat_add' hf.snd' hg.snd')

private theorem ratSmul_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {t : γ → ℚ} {p : γ → RatPt}
    (ht : ComputableInPolyTime t encIn encRat)
    (hp : ComputableInPolyTime p encIn encRatPt) :
    ComputableInPolyTime (fun x => ratSmul (t x) (p x)) encIn encRatPt := by
  simp only [ratSmul_apply]
  exact (rat_mul' ht hp.fst').prod (rat_mul' ht hp.snd')

private theorem ratLerp_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → RatPt} {t : γ → ℚ}
    (ha : ComputableInPolyTime a encIn encRatPt)
    (hb : ComputableInPolyTime b encIn encRatPt)
    (ht : ComputableInPolyTime t encIn encRat) :
    ComputableInPolyTime (fun x => ratLerp (a x) (b x) (t x)) encIn encRatPt := by
  simp only [ratLerp_apply]
  exact ratAdd_poly' ha (ratSmul_poly' ht (ratSub_poly' hb ha))

private theorem ratCross_poly' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → RatPt}
    (hf : ComputableInPolyTime f encIn encRatPt)
    (hg : ComputableInPolyTime g encIn encRatPt) :
    ComputableInPolyTime (fun x => ratCross (f x) (g x)) encIn encRat := by
  simp only [ratCross_apply]
  exact rat_sub' (rat_mul' hf.fst' hg.snd') (rat_mul' hf.snd' hg.fst')

private theorem ratDot_poly' {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → RatPt}
    (hf : ComputableInPolyTime f encIn encRatPt)
    (hg : ComputableInPolyTime g encIn encRatPt) :
    ComputableInPolyTime (fun x => ratDot (f x) (g x)) encIn encRat := by
  simp only [ratDot_apply]
  exact rat_add' (rat_mul' hf.fst' hg.fst') (rat_mul' hf.snd' hg.snd')

private theorem ratOnSeg_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {a b z : γ → RatPt}
    (ha : ComputableInPolyTime a encIn encRatPt)
    (hb : ComputableInPolyTime b encIn encRatPt)
    (hz : ComputableInPolyTime z encIn encRatPt) :
    ComputableInPolyTime (fun x => ratOnSeg (a x) (b x) (z x)) encIn encBool := by
  simp only [ratOnSeg_apply]
  have hu := ratSub_poly' hb ha
  have hw := ratSub_poly' hz ha
  have hd := ratDot_poly' hw hu
  have hbody := bool_and' (bool_and' (rat_eq' (ratCross_poly' hu hw) (const (0 : ℚ)))
    (rat_le' (const (0 : ℚ)) hd)) (rat_le' hd (ratDot_poly' hu hu))
  exact ite' (decide_eq' ha hb) (decide_eq' hz ha) hbody

private theorem ratSegIntersects_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {a b c d : γ → RatPt}
    (ha : ComputableInPolyTime a encIn encRatPt)
    (hb : ComputableInPolyTime b encIn encRatPt)
    (hc : ComputableInPolyTime c encIn encRatPt)
    (hd : ComputableInPolyTime d encIn encRatPt) :
    ComputableInPolyTime (fun x => ratSegIntersects (a x) (b x) (c x) (d x)) encIn encBool := by
  simp only [ratSegIntersects_apply]
  have hu := ratSub_poly' hb ha
  have hv := ratSub_poly' hd hc
  have hden := ratCross_poly' hu hv
  have hzero := rat_eq' hden (const (0 : ℚ))
  have hcol := bool_or' (bool_or' (bool_or' (ratOnSeg_poly' ha hb hc) (ratOnSeg_poly' ha hb hd))
    (ratOnSeg_poly' hc hd ha)) (ratOnSeg_poly' hc hd hb)
  have hw := ratSub_poly' hc ha
  have ht := rat_div' (ratCross_poly' hw hv) hden
  have hs := rat_div' (ratCross_poly' hw hu) hden
  have htrans := bool_and' (bool_and' (bool_and'
    (rat_le' (const (0 : ℚ)) ht) (rat_le' ht (const (1 : ℚ))))
    (rat_le' (const (0 : ℚ)) hs)) (rat_le' hs (const (1 : ℚ)))
  exact ite' hzero hcol htrans

private theorem ratAdjEdgesSimple_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {a b c : γ → RatPt}
    (ha : ComputableInPolyTime a encIn encRatPt)
    (hb : ComputableInPolyTime b encIn encRatPt)
    (hc : ComputableInPolyTime c encIn encRatPt) :
    ComputableInPolyTime (fun x => ratAdjEdgesSimple (a x) (b x) (c x)) encIn encBool := by
  simp only [ratAdjEdgesSimple_apply]
  have hu := ratSub_poly' ha hb
  have hv := ratSub_poly' hc hb
  exact bool_not.comp (bool_and' (rat_eq' (ratCross_poly' hu hv) (const (0 : ℚ)))
    (rat_lt' (const (0 : ℚ)) (ratDot_poly' hu hv)))

/-! ### Part 2: `ratEdgeList`, `ratSignedArea2`, `ratIsSimpleCCW`, `ratPointInPoly` -/

private theorem ratEdgeList_poly :
    ComputableInPolyTime ratEdgeList encRatPoly (encList (encPair encRatPt encRatPt)) := by
  change ComputableInPolyTime (fun v => ratEdgeList v) _ _; simp only [ratEdgeList_apply]
  have hlen : ComputableInPolyTime (fun v : List RatPt => v.length) encRatPoly encUnary :=
    length_list encRatPt
  have hrng : ComputableInPolyTime (fun v : List RatPt => List.range v.length)
      encRatPoly (encList encUnary) := unary_range' hlen
  refine poly_mapWithInput hrng ?_
  have hv : ComputableInPolyTime (fun p : List RatPt × ℕ => p.1)
      (encPair encRatPoly encUnary) encRatPoly := fst encRatPoly encUnary
  have hi : ComputableInPolyTime (fun p : List RatPt × ℕ => p.2)
      (encPair encRatPoly encUnary) encUnary := snd encRatPoly encUnary
  have hn : ComputableInPolyTime (fun p : List RatPt × ℕ => p.1.length)
      (encPair encRatPoly encUnary) encUnary := (length_list encRatPt).comp hv
  have hj : ComputableInPolyTime (fun p : List RatPt × ℕ =>
      if decide (p.2 + 1 < p.1.length) then p.2 + 1 else 0)
      (encPair encRatPoly encUnary) encUnary :=
    ite' (unary_lt' (unary_add' hi (const 1)) hn) (unary_add' hi (const 1)) (const 0)
  exact (listGetDWithInput hv hi (0, 0)).prod (listGetDWithInput hv hj (0, 0))

private theorem ratSignedArea2_poly :
    ComputableInPolyTime ratSignedArea2 encRatPoly encRat := by
  change ComputableInPolyTime (fun v => ratSignedArea2 v) _ _; simp only [ratSignedArea2_apply]
  refine foldl_rat_sum_polyTime (poly_map ratEdgeList_poly ?_)
  exact ratCross_poly' (fst encRatPt encRatPt) (snd encRatPt encRatPt)

/-- `ratIsSimpleCCW` is polynomial-time computable in the binary vertex-list encoding. -/
theorem ratIsSimpleCCW_polyTime :
    ComputableInPolyTime ratIsSimpleCCW encRatPoly encBool := by
  change ComputableInPolyTime (fun v => ratIsSimpleCCW v) _ _; simp only [ratIsSimpleCCW_apply]
  have hlen : ComputableInPolyTime (fun v : List RatPt => v.length) encRatPoly encUnary :=
    length_list encRatPt
  have hrng : ComputableInPolyTime (fun v : List RatPt => List.range v.length)
      encRatPoly (encList encUnary) := unary_range' hlen
  have hnext : ComputableInPolyTime (fun p : List RatPt × ℕ =>
      if decide (p.2 + 1 < p.1.length) then p.2 + 1 else 0)
      (encPair encRatPoly encUnary) encUnary :=
    ite' (unary_lt' (unary_add' (snd encRatPoly encUnary) (const 1))
      ((length_list encRatPt).comp (fst encRatPoly encUnary)))
      (unary_add' (snd encRatPoly encUnary) (const 1)) (const 0)
  have hpt : ComputableInPolyTime (fun p : List RatPt × ℕ => p.1.getD p.2 (0, 0))
      (encPair encRatPoly encUnary) encRatPt :=
    listGetDWithInput (fst encRatPoly encUnary) (snd encRatPoly encUnary) (0, 0)
  have hpt_next : ComputableInPolyTime (fun p : List RatPt × ℕ =>
      p.1.getD (if decide (p.2 + 1 < p.1.length) then p.2 + 1 else 0) (0, 0))
      (encPair encRatPoly encUnary) encRatPt :=
    listGetDWithInput (fst encRatPoly encUnary) hnext (0, 0)
  have hnext2 : ComputableInPolyTime (fun p : List RatPt × ℕ =>
      let j := if decide (p.2 + 1 < p.1.length) then p.2 + 1 else 0
      if decide (j + 1 < p.1.length) then j + 1 else 0)
      (encPair encRatPoly encUnary) encUnary :=
    hnext.comp ((fst encRatPoly encUnary).prod hnext)
  have hpt_next2 : ComputableInPolyTime (fun p : List RatPt × ℕ =>
      let j := if decide (p.2 + 1 < p.1.length) then p.2 + 1 else 0
      p.1.getD (if decide (j + 1 < p.1.length) then j + 1 else 0) (0, 0))
      (encPair encRatPoly encUnary) encRatPt :=
    listGetDWithInput (fst encRatPoly encUnary) hnext2 (0, 0)
  have hc1 := unary_le' (const 3) hlen
  have hc2 : ComputableInPolyTime (fun v : List RatPt =>
      (List.range v.length).all fun i =>
        decide (v.getD i (0, 0) ≠ v.getD (if decide (i + 1 < v.length) then i + 1 else 0) (0, 0)))
      encRatPoly encBool :=
    poly_allWithInput hrng (decide_ne hpt hpt_next)
  have hc3 : ComputableInPolyTime (fun v : List RatPt =>
      (List.range v.length).all fun i =>
        let ni := if decide (i + 1 < v.length) then i + 1 else 0
        let nni := if decide (ni + 1 < v.length) then ni + 1 else 0
        ratAdjEdgesSimple (v.getD i (0, 0)) (v.getD ni (0, 0)) (v.getD nni (0, 0)))
      encRatPoly encBool :=
    poly_allWithInput hrng (ratAdjEdgesSimple_poly' hpt hpt_next hpt_next2)
  have hc4 : ComputableInPolyTime (fun v : List RatPt =>
      (List.range v.length).all fun i => (List.range v.length).all fun j =>
        let ni := if decide (i + 1 < v.length) then i + 1 else 0
        let nj := if decide (j + 1 < v.length) then j + 1 else 0
        if decide (i = j) || decide (j = ni) || decide (i = nj) then true
        else !ratSegIntersects (v.getD i (0, 0)) (v.getD ni (0, 0))
          (v.getD j (0, 0)) (v.getD nj (0, 0))) encRatPoly encBool := by
    refine poly_allWithInput hrng ?_
    refine poly_allWithInput (hrng.comp (fst encRatPoly encUnary)) ?_
    have hv : ComputableInPolyTime (fun q : (List RatPt × ℕ) × ℕ => q.1.1)
        (encPair (encPair encRatPoly encUnary) encUnary) encRatPoly :=
      (fst (encPair encRatPoly encUnary) encUnary).fst'
    have hi : ComputableInPolyTime (fun q : (List RatPt × ℕ) × ℕ => q.1.2)
        (encPair (encPair encRatPoly encUnary) encUnary) encUnary :=
      (fst (encPair encRatPoly encUnary) encUnary).snd'
    have hj : ComputableInPolyTime (fun q : (List RatPt × ℕ) × ℕ => q.2)
        (encPair (encPair encRatPoly encUnary) encUnary) encUnary :=
      snd (encPair encRatPoly encUnary) encUnary
    have hni := hnext.comp (hv.prod hi)
    have hnj := hnext.comp (hv.prod hj)
    have hcond := bool_or' (bool_or' (decide_eq' hi hj) (decide_eq' hj hni)) (decide_eq' hi hnj)
    have hneg := bool_not.comp (ratSegIntersects_poly'
      (listGetDWithInput hv hi (0, 0)) (listGetDWithInput hv hni (0, 0))
      (listGetDWithInput hv hj (0, 0)) (listGetDWithInput hv hnj (0, 0)))
    exact ite' hcond (const true) hneg
  have hc5 := rat_lt' (const (0 : ℚ)) ratSignedArea2_poly
  exact bool_and' (bool_and' (bool_and' (bool_and' hc1 hc2) hc3) hc4) hc5

private theorem ratOnBoundary_poly :
    ComputableInPolyTime (fun p : List RatPt × RatPt => ratOnBoundary p.1 p.2)
      (encPair encRatPoly encRatPt) encBool := by
  simp only [ratOnBoundary_apply]
  refine anyWithInput (ratEdgeList_poly.comp (fst encRatPoly encRatPt)) ?_
  have he : ComputableInPolyTime (fun q : (List RatPt × RatPt) × (RatPt × RatPt) => q.2)
      (encPair (encPair encRatPoly encRatPt) (encPair encRatPt encRatPt))
      (encPair encRatPt encRatPt) :=
    snd (encPair encRatPoly encRatPt) (encPair encRatPt encRatPt)
  have hz : ComputableInPolyTime (fun q : (List RatPt × RatPt) × (RatPt × RatPt) => q.1.2)
      (encPair (encPair encRatPoly encRatPt) (encPair encRatPt encRatPt)) encRatPt :=
    (fst (encPair encRatPoly encRatPt) (encPair encRatPt encRatPt)).snd'
  exact ratOnSeg_poly' he.fst' he.snd' hz

private theorem ratRaySlope_poly :
    ComputableInPolyTime (fun p : List RatPt × RatPt => ratRaySlope p.1 p.2)
      (encPair encRatPoly encRatPt) encUnary := by
  simp only [ratRaySlope_apply]
  have hrng : ComputableInPolyTime (fun p : List RatPt × RatPt => List.range (p.1.length + 1))
      (encPair encRatPoly encRatPt) (encList encUnary) :=
    unary_range' (unary_add' ((length_list encRatPt).comp (fst encRatPoly encRatPt)) (const 1))
  refine optionGetDWithInput (findWithInput hrng ?_) (const 0)
  refine poly_allWithInput (fst (encPair encRatPoly encRatPt) encUnary).fst' ?_
  let E := encPair (encPair (encPair encRatPoly encRatPt) encUnary) encRatPt
  have hz : ComputableInPolyTime (fun q : ((List RatPt × RatPt) × ℕ) × RatPt => q.1.1.2)
      E encRatPt := (fst (encPair (encPair encRatPoly encRatPt) encUnary) encRatPt).fst'.snd'
  have hm : ComputableInPolyTime (fun q : ((List RatPt × RatPt) × ℕ) × RatPt => (q.1.2 : ℚ))
      E encRat := poly_rat_natCast_unary
        (fst (encPair (encPair encRatPoly encRatPt) encUnary) encRatPt).snd'
  have hv : ComputableInPolyTime (fun q : ((List RatPt × RatPt) × ℕ) × RatPt => q.2)
      E encRatPt := snd (encPair (encPair encRatPoly encRatPt) encUnary) encRatPt
  have hdir : ComputableInPolyTime (fun q : ((List RatPt × RatPt) × ℕ) × RatPt =>
      ((1 : ℚ), (q.1.2 : ℚ))) E encRatPt :=
    (const (1 : ℚ)).prod hm
  exact bool_not.comp (bool_and'
    (rat_eq' (ratCross_poly' hdir (ratSub_poly' hv hz)) (const (0 : ℚ)))
    (rat_lt' hz.fst' hv.fst'))

private theorem ratRayHitEdge_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {z d a b : γ → RatPt}
    (hz : ComputableInPolyTime z encIn encRatPt)
    (hd : ComputableInPolyTime d encIn encRatPt)
    (ha : ComputableInPolyTime a encIn encRatPt)
    (hb : ComputableInPolyTime b encIn encRatPt) :
    ComputableInPolyTime (fun x => ratRayHitEdge (z x) (d x) (a x) (b x))
      encIn (encOption (encPair encRat encBool)) := by
  simp only [ratRayHitEdge_apply]
  have hu := ratSub_poly' hb ha
  have hden := ratCross_poly' hu hd
  have hw := ratSub_poly' ha hz
  have ht := rat_div' (ratCross_poly' hu hw) hden
  have hs := rat_div' (ratCross_poly' hd hw) hden
  have hcond := bool_and' (bool_and' (rat_lt' (const (0 : ℚ)) ht) (rat_le' (const (0 : ℚ)) hs))
    (rat_le' hs (const (1 : ℚ)))
  have hsome := (optionSome (encPair encRat encBool)).comp
    (ht.prod (rat_lt' hden (const (0 : ℚ))))
  exact ite' (rat_eq' hden (const (0 : ℚ))) (const none) (ite' hcond hsome (const none))

/-- `ratPointInPoly` is polynomial-time computable. -/
theorem ratPointInPoly_polyTime :
    ComputableInPolyTime (fun p : List RatPt × RatPt => ratPointInPoly p.1 p.2)
      (encPair encRatPoly encRatPt) encBool := by
  simp only [ratPointInPoly_apply]
  have hdir : ComputableInPolyTime (fun p : List RatPt × RatPt =>
      ((1 : ℚ), (ratRaySlope p.1 p.2 : ℚ)))
      (encPair encRatPoly encRatPt) encRatPt :=
    (const (1 : ℚ)).prod (poly_rat_natCast_unary ratRaySlope_poly)
  have hhits : ComputableInPolyTime (fun p : List RatPt × RatPt =>
      (ratEdgeList p.1).flatMap fun e =>
        Option.elim (ratRayHitEdge p.2 ((1 : ℚ), (ratRaySlope p.1 p.2 : ℚ)) e.1 e.2)
          [] fun h => [h])
      (encPair encRatPoly encRatPt) (encList (encPair encRat encBool)) := by
    refine flatMapWithInput (ratEdgeList_poly.comp (fst encRatPoly encRatPt)) ?_
    have h1 := fst (encPair encRatPoly encRatPt) (encPair encRatPt encRatPt)
    have h2 := snd (encPair encRatPoly encRatPt) (encPair encRatPt encRatPt)
    exact poly_option_to_list (ratRayHitEdge_poly' h1.snd' (hdir.comp h1) h2.fst' h2.snd')
  have hfold : ComputableInPolyTime (fun p : List RatPt × RatPt =>
      let hits := (ratEdgeList p.1).flatMap fun e =>
        Option.elim (ratRayHitEdge p.2 ((1 : ℚ), (ratRaySlope p.1 p.2 : ℚ)) e.1 e.2)
          [] fun h => [h]
      hits.tail.foldl (fun acc h => if decide (h.1 < acc.1) then h else acc)
        (hits.headD (0, false)))
      (encPair encRatPoly encRatPt) (encPair encRat encBool) := by
    refine foldl_select_polyTime
      ((listTail (encPair encRat encBool)).comp hhits)
      ((headD (0, false)).comp hhits)
      (ite' (rat_lt' (snd (encPair encRat encBool) (encPair encRat encBool)).fst'
          (fst (encPair encRat encBool) (encPair encRat encBool)).fst')
        (snd (encPair encRat encBool) (encPair encRat encBool))
        (fst (encPair encRat encBool) (encPair encRat encBool)))
      (fun a b => by split_ifs <;> simp)
  exact ite' ratOnBoundary_poly (const true)
    (ite' ((listIsEmpty' (encPair encRat encBool)).comp hhits) (const false) hfold.snd')

private theorem ratPointInPoly_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → List RatPt} {z : γ → RatPt}
    (hv : ComputableInPolyTime v encIn encRatPoly)
    (hz : ComputableInPolyTime z encIn encRatPt) :
    ComputableInPolyTime (fun x => ratPointInPoly (v x) (z x)) encIn encBool :=
  comp_pair ratPointInPoly_polyTime hv hz

/-! ### Part 3: `ratSees`, `ratIntMod`, `ratBoundaryParam`, `ratCoversArc` -/

private theorem ratSegCriticalParams_poly :
    ComputableInPolyTime (fun t : (List RatPt × RatPt) × RatPt =>
      ratSegCriticalParams t.1.1 t.1.2 t.2)
      (encPair (encPair encRatPoly encRatPt) encRatPt) (encList encRat) := by
  simp only [ratSegCriticalParams_apply]
  let E0 := encPair (encPair encRatPoly encRatPt) encRatPt
  refine poly_cons (const (0 : ℚ)) (poly_cons (const (1 : ℚ)) ?_)
  refine flatMapWithInput (ratEdgeList_poly.comp (fst (encPair encRatPoly encRatPt) encRatPt).fst')
    ?_
  let E1 := encPair E0 (encPair encRatPt encRatPt)
  have hp : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × (RatPt × RatPt) =>
      x.1.1.2) E1 encRatPt := (fst E0 (encPair encRatPt encRatPt)).fst'.snd'
  have hq : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × (RatPt × RatPt) =>
      x.1.2) E1 encRatPt := (fst E0 (encPair encRatPt encRatPt)).snd'
  have he1 : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × (RatPt × RatPt) =>
      x.2.1) E1 encRatPt := (snd E0 (encPair encRatPt encRatPt)).fst'
  have he2 : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × (RatPt × RatPt) =>
      x.2.2) E1 encRatPt := (snd E0 (encPair encRatPt encRatPt)).snd'
  have hv := ratSub_poly' hq hp
  have hn2 := ratDot_poly' hv hv
  have hu := ratSub_poly' he2 he1
  have hden := ratCross_poly' hu hv
  have hp1 := ite' (ratOnSeg_poly' hp hq he1)
    (poly_singleton (rat_div' (ratDot_poly' (ratSub_poly' he1 hp) hv) hn2)) (const ([] : List ℚ))
  have hp2 := ite' (ratOnSeg_poly' hp hq he2)
    (poly_singleton (rat_div' (ratDot_poly' (ratSub_poly' he2 hp) hv) hn2)) (const ([] : List ℚ))
  have hw := ratSub_poly' he1 hp
  have ht := rat_div' (ratCross_poly' hu hw) hden
  have hs := rat_div' (ratCross_poly' hv hw) hden
  have hcond := bool_and' (bool_and' (bool_and'
    (rat_le' (const (0 : ℚ)) ht) (rat_le' ht (const (1 : ℚ))))
    (rat_le' (const (0 : ℚ)) hs)) (rat_le' hs (const (1 : ℚ)))
  exact ite' (rat_eq' hden (const (0 : ℚ))) (listAppend' hp1 hp2)
    (ite' hcond (poly_singleton ht) (const ([] : List ℚ)))

/-- `ratSees` is polynomial-time computable. -/
theorem ratSees_polyTime :
    ComputableInPolyTime (fun t : (List RatPt × RatPt) × RatPt => ratSees t.1.1 t.1.2 t.2)
      (encPair (encPair encRatPoly encRatPt) encRatPt) encBool := by
  simp only [ratSees_apply]
  let E0 := encPair (encPair encRatPoly encRatPt) encRatPt
  have hv : ComputableInPolyTime (fun t : (List RatPt × RatPt) × RatPt => t.1.1)
      E0 encRatPoly := (fst (encPair encRatPoly encRatPt) encRatPt).fst'
  have hp : ComputableInPolyTime (fun t : (List RatPt × RatPt) × RatPt => t.1.2)
      E0 encRatPt := (fst (encPair encRatPoly encRatPt) encRatPt).snd'
  have hq : ComputableInPolyTime (fun t : (List RatPt × RatPt) × RatPt => t.2)
      E0 encRatPt := snd (encPair encRatPoly encRatPt) encRatPt
  have hboth := bool_or' (bool_not.comp (ratPointInPoly_poly' hv hp))
    (bool_not.comp (ratPointInPoly_poly' hv hq))
  have hall : ComputableInPolyTime (fun t : (List RatPt × RatPt) × RatPt =>
      let us := ratSegCriticalParams t.1.1 t.1.2 t.2
      us.all fun u =>
        if decide (1 ≤ u) then true
        else
          let greater := us.filter fun w => decide (u < w)
          let v := greater.foldl (fun acc w => if decide (w < acc) then w else acc) 1
          ratPointInPoly t.1.1 (ratLerp t.1.2 t.2 ((u + v) / 2))) E0 encBool := by
    refine poly_allWithInput ratSegCriticalParams_poly ?_
    let E1 := encPair E0 encRat
    have hfst1 : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × ℚ => x.1)
        E1 E0 := fst E0 encRat
    have hu : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × ℚ => x.2)
        E1 encRat := snd E0 encRat
    have hus : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × ℚ =>
        ratSegCriticalParams x.1.1.1 x.1.1.2 x.1.2) E1 (encList encRat) :=
      comp_pair3 ratSegCriticalParams_poly hfst1.fst'.fst' hfst1.fst'.snd' hfst1.snd'
    have hgreater : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × ℚ =>
        (ratSegCriticalParams x.1.1.1 x.1.1.2 x.1.2).filter fun w => decide (x.2 < w))
        E1 (encList encRat) := by
      refine filterWithInput hus ?_
      exact rat_lt' (fst E1 encRat).snd' (snd E1 encRat)
    have hmin_v : ComputableInPolyTime (fun x : ((List RatPt × RatPt) × RatPt) × ℚ =>
        ((ratSegCriticalParams x.1.1.1 x.1.1.2 x.1.2).filter fun w => decide (x.2 < w)).foldl
          (fun acc w => if decide (w < acc) then w else acc) 1) E1 encRat :=
      foldl_select_polyTime hgreater (const (1 : ℚ))
        (ite' (rat_lt' (snd encRat encRat) (fst encRat encRat))
          (snd encRat encRat) (fst encRat encRat))
        (fun a b => by split_ifs <;> simp)
    have hmid := rat_div' (rat_add' hu hmin_v) (const (2 : ℚ))
    have hpt := ratLerp_poly' hfst1.fst'.snd' hfst1.snd' hmid
    exact ite' (rat_le' (const (1 : ℚ)) hu) (const true)
      (ratPointInPoly_poly' hfst1.fst'.fst' hpt)
  exact ite' hboth (const false) (ite' (decide_eq' hp hq) (const true) hall)

private theorem ratSees_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → List RatPt} {p q : γ → RatPt}
    (hv : ComputableInPolyTime v encIn encRatPoly)
    (hp : ComputableInPolyTime p encIn encRatPt)
    (hq : ComputableInPolyTime q encIn encRatPt) :
    ComputableInPolyTime (fun x => ratSees (v x) (p x) (q x)) encIn encBool :=
  comp_pair3 ratSees_polyTime hv hp hq

private theorem ratIntMod_poly :
    ComputableInPolyTime (fun p : ℤ × ℕ => ratIntMod p.1 p.2)
      (encPair encIntBin encUnary) encUnary := by
  simp only [ratIntMod_apply]
  have hz : ComputableInPolyTime (fun p : ℤ × ℕ => p.1)
      (encPair encIntBin encUnary) encIntBin := fst encIntBin encUnary
  have hn : ComputableInPolyTime (fun p : ℤ × ℕ => p.2)
      (encPair encIntBin encUnary) encUnary := snd encIntBin encUnary
  have hr : ComputableInPolyTime (fun p : ℤ × ℕ => min p.2 (p.1.natAbs % p.2))
      (encPair encIntBin encUnary) encUnary :=
    binary_min_unary' hn (binary_mod' (intBin_natAbs.comp' hz) (unary_to_binary.comp' hn))
  exact ite' (intBin_isNeg.comp' hz)
    (ite' (decide_eq' hr (const 0)) (const 0) (unary_sub' hn hr)) hr

private theorem ratIntMod_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {z : γ → ℤ} {n : γ → ℕ}
    (hz : ComputableInPolyTime z encIn encIntBin)
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => ratIntMod (z x) (n x)) encIn encUnary :=
  comp_pair ratIntMod_poly hz hn

private theorem ratBoundaryParam_poly :
    ComputableInPolyTime (fun p : List RatPt × ℚ => ratBoundaryParam p.1 p.2)
      (encPair encRatPoly encRat) encRatPt := by
  simp only [ratBoundaryParam_apply]
  have hv : ComputableInPolyTime (fun p : List RatPt × ℚ => p.1)
      (encPair encRatPoly encRat) encRatPoly := fst encRatPoly encRat
  have ht : ComputableInPolyTime (fun p : List RatPt × ℚ => p.2)
      (encPair encRatPoly encRat) encRat := snd encRatPoly encRat
  have hn := (length_list encRatPt).comp' hv
  have hk := rat_floor' ht
  have hidx := ratIntMod_poly' hk hn
  have hnxt := ite' (unary_lt' (unary_add' hidx (const 1)) hn)
    (unary_add' hidx (const 1)) (const 0)
  exact ratLerp_poly' (listGetDWithInput hv hidx (0, 0)) (listGetDWithInput hv hnxt (0, 0))
    (rat_sub' ht (poly_rat_intCast hk))

private theorem ratBoundaryParam_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → List RatPt} {t : γ → ℚ}
    (hv : ComputableInPolyTime v encIn encRatPoly)
    (ht : ComputableInPolyTime t encIn encRat) :
    ComputableInPolyTime (fun x => ratBoundaryParam (v x) (t x)) encIn encRatPt :=
  comp_pair ratBoundaryParam_poly hv ht

private theorem ratArcCheckpoints_poly :
    ComputableInPolyTime (fun p : (List RatPt × ℚ) × ℚ => ratArcCheckpoints p.1.1 p.1.2 p.2)
      (encPair (encPair encRatPoly encRat) encRat) (encList encRat) := by
  simp only [ratArcCheckpoints_apply]
  let E0 := encPair (encPair encRatPoly encRat) encRat
  have hv : ComputableInPolyTime (fun p : (List RatPt × ℚ) × ℚ => p.1.1) E0 encRatPoly :=
    (fst (encPair encRatPoly encRat) encRat).fst'
  have ha : ComputableInPolyTime (fun p : (List RatPt × ℚ) × ℚ => p.1.2) E0 encRat :=
    (fst (encPair encRatPoly encRat) encRat).snd'
  have hb : ComputableInPolyTime (fun p : (List RatPt × ℚ) × ℚ => p.2) E0 encRat :=
    snd (encPair encRatPoly encRat) encRat
  have hrng : ComputableInPolyTime
      (fun p : (List RatPt × ℚ) × ℚ => List.range (p.1.1.length + 2))
      E0 (encList encUnary) :=
    unary_range' (unary_add' ((length_list encRatPt).comp' hv) (const 2))
  have hmap : ComputableInPolyTime (fun p : (List RatPt × ℚ) × ℚ =>
      (List.range (p.1.1.length + 2)).map fun k : ℕ => ((p.1.2.floor + (k : ℤ) : ℤ) : ℚ))
      E0 (encList encRat) := by
    refine poly_mapWithInput hrng ?_
    exact poly_rat_intCast (intBin_add' (rat_floor' (fst E0 encUnary).fst'.snd')
      (intBin_natCast_unary.comp' (snd E0 encUnary)))
  have hfilt : ComputableInPolyTime (fun p : (List RatPt × ℚ) × ℚ =>
      ((List.range (p.1.1.length + 2)).map
        fun k : ℕ => ((p.1.2.floor + (k : ℤ) : ℤ) : ℚ)).filter
        fun q => decide (p.1.2 ≤ q) && decide (q ≤ p.2)) E0 (encList encRat) := by
    refine filterWithInput hmap ?_
    exact bool_and' (rat_le' (fst E0 encRat).fst'.snd' (snd E0 encRat))
      (rat_le' (snd E0 encRat) (fst E0 encRat).snd')
  exact poly_cons ha (poly_cons hb hfilt)

/-- `ratCoversArc` is polynomial-time computable. -/
theorem ratCoversArc_polyTime :
    ComputableInPolyTime (fun p : ((List RatPt × RatPt) × ℚ) × ℚ =>
      ratCoversArc p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRatPoly encRatPt) encRat) encRat) encBool := by
  simp only [ratCoversArc_apply]
  let E0 := encPair (encPair (encPair encRatPoly encRatPt) encRat) encRat
  have hv : ComputableInPolyTime (fun p : ((List RatPt × RatPt) × ℚ) × ℚ => p.1.1.1)
      E0 encRatPoly := (fst (encPair (encPair encRatPoly encRatPt) encRat) encRat).fst'.fst'
  have hg : ComputableInPolyTime (fun p : ((List RatPt × RatPt) × ℚ) × ℚ => p.1.1.2)
      E0 encRatPt := (fst (encPair (encPair encRatPoly encRatPt) encRat) encRat).fst'.snd'
  have ha : ComputableInPolyTime (fun p : ((List RatPt × RatPt) × ℚ) × ℚ => p.1.2)
      E0 encRat := (fst (encPair (encPair encRatPoly encRatPt) encRat) encRat).snd'
  have hb : ComputableInPolyTime (fun p : ((List RatPt × RatPt) × ℚ) × ℚ => p.2)
      E0 encRat := snd (encPair (encPair encRatPoly encRatPt) encRat) encRat
  have hchk := comp_pair3 ratArcCheckpoints_poly hv ha hb
  refine bool_and' (ratPointInPoly_poly' hv hg) (poly_allWithInput hchk ?_)
  have h1 := fst E0 encRat
  exact ratSees_poly' h1.fst'.fst'.fst' h1.fst'.fst'.snd'
    (ratBoundaryParam_poly' h1.fst'.fst'.fst' (snd E0 encRat))

private theorem ratCoversArc_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {v : γ → List RatPt} {g : γ → RatPt} {a b : γ → ℚ}
    (hv : ComputableInPolyTime v encIn encRatPoly)
    (hg : ComputableInPolyTime g encIn encRatPt)
    (ha : ComputableInPolyTime a encIn encRat)
    (hb : ComputableInPolyTime b encIn encRat) :
    ComputableInPolyTime (fun x => ratCoversArc (v x) (g x) (a x) (b x)) encIn encBool :=
  comp_pair4 ratCoversArc_polyTime hv hg ha hb

/-! ### Part 4: `ratFarthestCCW`, `ratFarthestCW`, `ratGreedyGuardCount`, `ratOptGuardNumber` -/

private theorem ratLineInter_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {a b c d : γ → RatPt}
    (ha : ComputableInPolyTime a encIn encRatPt)
    (hb : ComputableInPolyTime b encIn encRatPt)
    (hc : ComputableInPolyTime c encIn encRatPt)
    (hd : ComputableInPolyTime d encIn encRatPt) :
    ComputableInPolyTime (fun x => ratLineInter (a x) (b x) (c x) (d x))
      encIn (encOption encRatPt) := by
  simp only [ratLineInter_apply]
  have hu := ratSub_poly' hb ha
  have hv := ratSub_poly' hd hc
  have hden := ratCross_poly' hu hv
  have hlam := rat_div' (ratCross_poly' (ratSub_poly' hc ha) hv) hden
  exact ite' (rat_eq' hden (const (0 : ℚ))) (const none)
    ((optionSome encRatPt).comp (ratLerp_poly' ha hb hlam))

private theorem ratVertexLineInters_poly :
    ComputableInPolyTime ratVertexLineInters encRatPoly (encList encRatPt) := by
  change ComputableInPolyTime (fun v => ratVertexLineInters v) _ _
  simp only [ratVertexLineInters_apply]
  refine flatMapWithInput id' ?_
  refine flatMapWithInput (fst encRatPoly encRatPt) ?_
  refine flatMapWithInput (fst (encPair encRatPoly encRatPt) encRatPt).fst' ?_
  refine flatMapWithInput (fst (encPair (encPair encRatPoly encRatPt) encRatPt) encRatPt).fst'.fst'
    ?_
  let E3 := encPair (encPair (encPair encRatPoly encRatPt) encRatPt) encRatPt
  have h1 := fst E3 encRatPt
  exact poly_option_to_list (ratLineInter_poly'
    h1.fst'.fst'.snd' h1.fst'.snd' h1.snd' (snd E3 encRatPt))

private theorem ratCandGuards_poly :
    ComputableInPolyTime (fun p : List RatPt × ℚ => ratCandGuards p.1 p.2)
      (encPair encRatPoly encRat) (encList encRatPt) := by
  simp only [ratCandGuards_apply]
  let E0 := encPair encRatPoly encRat
  have hv : ComputableInPolyTime (fun p : List RatPt × ℚ => p.1) E0 encRatPoly :=
    fst encRatPoly encRat
  have hp := ratBoundaryParam_poly
  have hlp : ComputableInPolyTime (fun p : List RatPt × ℚ =>
      p.1.flatMap fun r => p.1.flatMap fun v1 => p.1.flatMap fun v2 =>
        Option.elim (ratLineInter (ratBoundaryParam p.1 p.2) r v1 v2) [] fun g => [g])
      E0 (encList encRatPt) := by
    refine flatMapWithInput hv ?_
    refine flatMapWithInput (fst E0 encRatPt).fst' ?_
    refine flatMapWithInput (fst (encPair E0 encRatPt) encRatPt).fst'.fst' ?_
    let E2 := encPair (encPair E0 encRatPt) encRatPt
    have h1 := fst E2 encRatPt
    exact poly_option_to_list (ratLineInter_poly'
      (hp.comp h1.fst'.fst') h1.fst'.snd' h1.snd' (snd E2 encRatPt))
  exact poly_cons hp (listAppend' hv (listAppend' (ratVertexLineInters_poly.comp hv) hlp))

private theorem ratRayEdgeParam_poly' {γ : Type} {encIn : γ ↪ List Bool}
    {g r a b : γ → RatPt} {k : γ → ℤ}
    (hg : ComputableInPolyTime g encIn encRatPt)
    (hr : ComputableInPolyTime r encIn encRatPt)
    (hk : ComputableInPolyTime k encIn encIntBin)
    (ha : ComputableInPolyTime a encIn encRatPt)
    (hb : ComputableInPolyTime b encIn encRatPt) :
    ComputableInPolyTime (fun x => ratRayEdgeParam (g x) (r x) (k x) (a x) (b x))
      encIn (encOption encRat) := by
  simp only [ratRayEdgeParam_apply]
  have hd := ratSub_poly' hr hg
  have he := ratSub_poly' hb ha
  have hden := ratCross_poly' hd he
  have hs := rat_div' (ratCross_poly' hd (ratSub_poly' hg ha)) hden
  have hcond := bool_and' (rat_lt' (const (0 : ℚ)) hs) (rat_lt' hs (const (1 : ℚ)))
  exact ite' (rat_eq' hden (const (0 : ℚ))) (const none)
    (ite' hcond ((optionSome encRat).comp (rat_add' (poly_rat_intCast hk) hs)) (const none))

private theorem ratFarthestCCWCandsForGuard_poly :
    ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      ratFarthestCCWCandsForGuard x.1.1 x.1.2 x.2)
      (encPair (encPair encRatPoly encRat) encRatPt) (encList encRat) := by
  simp only [ratFarthestCCWCandsForGuard_apply]
  let E0 := encPair (encPair encRatPoly encRat) encRatPt
  have hv : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt => x.1.1) E0 encRatPoly :=
    (fst (encPair encRatPoly encRat) encRatPt).fst'
  have ht : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt => x.1.2) E0 encRat :=
    (fst (encPair encRatPoly encRat) encRatPt).snd'
  have hn : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt => x.1.1.length)
      E0 encUnary := (length_list encRatPt).comp' hv
  have hrng : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      List.range (x.1.1.length + 2)) E0 (encList encUnary) :=
    unary_range' (unary_add' hn (const 2))
  have hks : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      (List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor + (j : ℤ))
      E0 (encList encIntBin) := by
    refine poly_mapWithInput hrng ?_
    exact intBin_add' (rat_floor' (fst E0 encUnary).fst'.snd')
      (intBin_natCast_unary.comp' (snd E0 encUnary))
  have hint : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      ((List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor + (j : ℤ)).map
        fun k : ℤ => (k : ℚ)) E0 (encList encRat) :=
    poly_map hks rat_intCast
  have hray : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      x.1.1.flatMap fun r =>
        ((List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor + (j : ℤ)).flatMap
          fun k =>
            let idx := ratIntMod k x.1.1.length
            let nxt := if decide (idx + 1 < x.1.1.length) then idx + 1 else 0
            Option.elim (ratRayEdgeParam x.2 r k (x.1.1.getD idx (0, 0)) (x.1.1.getD nxt (0, 0)))
              [] fun q => [q]) E0 (encList encRat) := by
    refine flatMapWithInput hv ?_
    refine flatMapWithInput (hks.comp' (fst E0 encRatPt)) ?_
    let E1 := encPair E0 encRatPt
    let E2 := encPair E1 encIntBin
    have h1 := fst E1 encIntBin
    have hv' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.1.1.1.1) E2 encRatPoly :=
      h1.fst'.fst'.fst'
    have hg' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.1.1.2) E2 encRatPt :=
      h1.fst'.snd'
    have hr' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.1.2) E2 encRatPt := h1.snd'
    have hk' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.2) E2 encIntBin :=
      snd E1 encIntBin
    have hn' := (length_list encRatPt).comp' hv'
    have hidx := ratIntMod_poly' hk' hn'
    have hnxt := ite' (unary_lt' (unary_add' hidx (const 1)) hn')
      (unary_add' hidx (const 1)) (const 0)
    exact poly_option_to_list (ratRayEdgeParam_poly' hg' hr' hk'
      (listGetDWithInput hv' hidx (0, 0)) (listGetDWithInput hv' hnxt (0, 0)))
  have hfull : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      x.1.2 + (x.1.1.length : ℚ)) E0 encRat :=
    rat_add' ht (poly_rat_natCast_unary hn)
  have hfilt : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      let ks := (List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor + (j : ℤ)
      let intParams := ks.map fun k : ℤ => (k : ℚ)
      let rayParams := x.1.1.flatMap fun r => ks.flatMap fun k =>
        let idx := ratIntMod k x.1.1.length
        let nxt := if decide (idx + 1 < x.1.1.length) then idx + 1 else 0
        Option.elim (ratRayEdgeParam x.2 r k (x.1.1.getD idx (0, 0)) (x.1.1.getD nxt (0, 0)))
          [] fun q => [q]
      (intParams ++ rayParams).filter fun q =>
        decide (x.1.2 ≤ q) && decide (q ≤ x.1.2 + (x.1.1.length : ℚ)))
      E0 (encList encRat) := by
    refine filterWithInput (listAppend' hint hray) ?_
    exact bool_and' (rat_le' (fst E0 encRat).fst'.snd' (snd E0 encRat))
      (rat_le' (snd E0 encRat) (hfull.comp' (fst E0 encRat)))
  exact poly_cons hfull hfilt

private theorem ratGuardMaxCCW_poly :
    ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      ratGuardMaxCCW x.1.1 x.1.2 x.2)
      (encPair (encPair encRatPoly encRat) encRatPt) encRat := by
  simp only [ratGuardMaxCCW_apply]
  let E0 := encPair (encPair encRatPoly encRat) encRatPt
  have hvalid : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      (ratFarthestCCWCandsForGuard x.1.1 x.1.2 x.2).filter fun q =>
        ratCoversArc x.1.1 x.2 x.1.2 q) E0 (encList encRat) := by
    refine filterWithInput ratFarthestCCWCandsForGuard_poly ?_
    have h1 := fst E0 encRat
    exact ratCoversArc_poly' h1.fst'.fst' h1.snd' h1.fst'.snd' (snd E0 encRat)
  exact foldl_select_polyTime hvalid (fst (encPair encRatPoly encRat) encRatPt).snd'
    (ite' (rat_lt' (fst encRat encRat) (snd encRat encRat))
      (snd encRat encRat) (fst encRat encRat))
    (fun a b => by split_ifs <;> simp)

/-- **Lemma 3 polynomial-time companion (CCW)**: `ratFarthestCCW` runs in polynomial time. -/
theorem ratFarthestCCW_polyTime :
    ComputableInPolyTime (fun p : List RatPt × ℚ => ratFarthestCCW p.1 p.2)
      (encPair encRatPoly encRat) encRat := by
  simp only [ratFarthestCCW_apply]
  have hvals : ComputableInPolyTime (fun p : List RatPt × ℚ =>
      (ratCandGuards p.1 p.2).map fun g => ratGuardMaxCCW p.1 p.2 g)
      (encPair encRatPoly encRat) (encList encRat) :=
    poly_mapWithInput ratCandGuards_poly ratGuardMaxCCW_poly
  exact foldl_select_polyTime hvals (snd encRatPoly encRat)
    (ite' (rat_lt' (fst encRat encRat) (snd encRat encRat))
      (snd encRat encRat) (fst encRat encRat))
    (fun a b => by split_ifs <;> simp)

private theorem ratFarthestCWCandsForGuard_poly :
    ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      ratFarthestCWCandsForGuard x.1.1 x.1.2 x.2)
      (encPair (encPair encRatPoly encRat) encRatPt) (encList encRat) := by
  simp only [ratFarthestCWCandsForGuard_apply]
  let E0 := encPair (encPair encRatPoly encRat) encRatPt
  have hv : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt => x.1.1) E0 encRatPoly :=
    (fst (encPair encRatPoly encRat) encRatPt).fst'
  have ht : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt => x.1.2) E0 encRat :=
    (fst (encPair encRatPoly encRat) encRatPt).snd'
  have hn : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt => x.1.1.length)
      E0 encUnary := (length_list encRatPt).comp' hv
  have hrng : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      List.range (x.1.1.length + 2)) E0 (encList encUnary) :=
    unary_range' (unary_add' hn (const 2))
  have hks : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      (List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor - (j : ℤ))
      E0 (encList encIntBin) := by
    refine poly_mapWithInput hrng ?_
    exact intBin_sub' (rat_floor' (fst E0 encUnary).fst'.snd')
      (intBin_natCast_unary.comp' (snd E0 encUnary))
  have hint : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      ((List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor - (j : ℤ)).map
        fun k : ℤ => (k : ℚ)) E0 (encList encRat) :=
    poly_map hks rat_intCast
  have hray : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      x.1.1.flatMap fun r =>
        ((List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor - (j : ℤ)).flatMap
          fun k =>
            let idx := ratIntMod k x.1.1.length
            let nxt := if decide (idx + 1 < x.1.1.length) then idx + 1 else 0
            Option.elim (ratRayEdgeParam x.2 r k (x.1.1.getD idx (0, 0)) (x.1.1.getD nxt (0, 0)))
              [] fun q => [q]) E0 (encList encRat) := by
    refine flatMapWithInput hv ?_
    refine flatMapWithInput (hks.comp' (fst E0 encRatPt)) ?_
    let E1 := encPair E0 encRatPt
    let E2 := encPair E1 encIntBin
    have h1 := fst E1 encIntBin
    have hv' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.1.1.1.1) E2 encRatPoly :=
      h1.fst'.fst'.fst'
    have hg' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.1.1.2) E2 encRatPt :=
      h1.fst'.snd'
    have hr' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.1.2) E2 encRatPt := h1.snd'
    have hk' : ComputableInPolyTime
        (fun y : (((List RatPt × ℚ) × RatPt) × RatPt) × ℤ => y.2) E2 encIntBin :=
      snd E1 encIntBin
    have hn' := (length_list encRatPt).comp' hv'
    have hidx := ratIntMod_poly' hk' hn'
    have hnxt := ite' (unary_lt' (unary_add' hidx (const 1)) hn')
      (unary_add' hidx (const 1)) (const 0)
    exact poly_option_to_list (ratRayEdgeParam_poly' hg' hr' hk'
      (listGetDWithInput hv' hidx (0, 0)) (listGetDWithInput hv' hnxt (0, 0)))
  have hfull : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      x.1.2 - (x.1.1.length : ℚ)) E0 encRat :=
    rat_sub' ht (poly_rat_natCast_unary hn)
  have hfilt : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      let ks := (List.range (x.1.1.length + 2)).map fun j : ℕ => x.1.2.floor - (j : ℤ)
      let intParams := ks.map fun k : ℤ => (k : ℚ)
      let rayParams := x.1.1.flatMap fun r => ks.flatMap fun k =>
        let idx := ratIntMod k x.1.1.length
        let nxt := if decide (idx + 1 < x.1.1.length) then idx + 1 else 0
        Option.elim (ratRayEdgeParam x.2 r k (x.1.1.getD idx (0, 0)) (x.1.1.getD nxt (0, 0)))
          [] fun q => [q]
      (intParams ++ rayParams).filter fun q =>
        decide (x.1.2 - (x.1.1.length : ℚ) ≤ q) && decide (q ≤ x.1.2))
      E0 (encList encRat) := by
    refine filterWithInput (listAppend' hint hray) ?_
    exact bool_and' (rat_le' (hfull.comp' (fst E0 encRat)) (snd E0 encRat))
      (rat_le' (snd E0 encRat) (fst E0 encRat).fst'.snd')
  exact poly_cons hfull hfilt

private theorem ratGuardMinCW_poly :
    ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      ratGuardMinCW x.1.1 x.1.2 x.2)
      (encPair (encPair encRatPoly encRat) encRatPt) encRat := by
  simp only [ratGuardMinCW_apply]
  let E0 := encPair (encPair encRatPoly encRat) encRatPt
  have hvalid : ComputableInPolyTime (fun x : (List RatPt × ℚ) × RatPt =>
      (ratFarthestCWCandsForGuard x.1.1 x.1.2 x.2).filter fun q =>
        ratCoversArc x.1.1 x.2 q x.1.2) E0 (encList encRat) := by
    refine filterWithInput ratFarthestCWCandsForGuard_poly ?_
    have h1 := fst E0 encRat
    exact ratCoversArc_poly' h1.fst'.fst' h1.snd' (snd E0 encRat) h1.fst'.snd'
  exact foldl_select_polyTime hvalid (fst (encPair encRatPoly encRat) encRatPt).snd'
    (ite' (rat_lt' (snd encRat encRat) (fst encRat encRat))
      (snd encRat encRat) (fst encRat encRat))
    (fun a b => by split_ifs <;> simp)

/-- **Lemma 3 polynomial-time companion (CW)**: `ratFarthestCW` runs in polynomial time. -/
theorem ratFarthestCW_polyTime :
    ComputableInPolyTime (fun p : List RatPt × ℚ => ratFarthestCW p.1 p.2)
      (encPair encRatPoly encRat) encRat := by
  simp only [ratFarthestCW_apply]
  have hvals : ComputableInPolyTime (fun p : List RatPt × ℚ =>
      (ratCandGuards p.1 p.2).map fun g => ratGuardMinCW p.1 p.2 g)
      (encPair encRatPoly encRat) (encList encRat) :=
    poly_mapWithInput ratCandGuards_poly ratGuardMinCW_poly
  exact foldl_select_polyTime hvals (snd encRatPoly encRat)
    (ite' (rat_lt' (snd encRat encRat) (fst encRat encRat))
      (snd encRat encRat) (fst encRat encRat))
    (fun a b => by split_ifs <;> simp)

private theorem ratGreedyStep_poly :
    ComputableInPolyTime (fun p : (List RatPt × ℚ) × (ℚ × ℕ) =>
      ratGreedyStep p.1.1 p.1.2 p.2)
      (encPair (encPair encRatPoly encRat) (encPair encRat encUnary))
      (encPair encRat encUnary) := by
  simp only [ratGreedyStep_apply]
  let Epar := encPair encRatPoly encRat
  let Est := encPair encRat encUnary
  have h1 := fst Epar Est
  have h2 := snd Epar Est
  have hnext_q := comp_pair ratFarthestCCW_polyTime h1.fst' h2.fst'
  have hnext_c := unary_add' h2.snd' (const 1)
  exact ite' (rat_le' h1.snd' h2.fst') h2 (hnext_q.prod hnext_c)

private theorem nat_size_mul_le' (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Nat.size_le]
  calc a * b < 2 ^ a.size * 2 ^ b.size :=
        Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (a.size + b.size) := (pow_add 2 a.size b.size).symm

private theorem nat_size_add_le' (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ max a.size b.size :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ]; omega

private theorem greedy_state_enc_length_le (p : List RatPt × ℚ) (i : ℕ) (st : ℚ × ℕ)
    (hi : i ≤ p.1.length + 1)
    (h1 : p.2 ≤ st.1)
    (h2 : st.1 ≤ p.2 + ((i + 1 : ℕ) : ℚ) * (p.1.length : ℚ))
    (h3 : st.1.den.size ≤ (ratFarthestCCW p.1 p.2).den.size +
      i * (350 * ratMaxCoordSize p.1 + 250))
    (h4 : st.2 ≤ i + 1) :
    (encPair encRat encUnary st).length ≤
      2 * (2 * ((encPair encRatPoly encRat p).length +
          ((encPair encRatPoly encRat p).length + 2) * (encPair encRatPoly encRat p).length + 1 +
          ((encRat (ratFarthestCCW p.1 p.2)).length +
            ((encPair encRatPoly encRat p).length + 1) *
              (350 * ((encPair encRatPoly encRat p).length + 1) + 250))) +
        ((encRat (ratFarthestCCW p.1 p.2)).length +
          ((encPair encRatPoly encRat p).length + 1) *
            (350 * ((encPair encRatPoly encRat p).length + 1) + 250)) + 3) +
        1 + ((encPair encRatPoly encRat p).length + 2) := by
  set L := (encPair encRatPoly encRat p).length
  set D := (encRat (ratFarthestCCW p.1 p.2)).length + (L + 1) * (350 * (L + 1) + 250)
  have hnL : p.1.length ≤ L :=
    (SizedListEncoding.length_le (encA := encRatPt) (encL := encRatPoly) p.1).trans
      (length_le_encPair_left encRatPoly encRat p)
  have htL : (encRat p.2).length ≤ L := length_le_encPair_right encRatPoly encRat p
  have htnum : p.2.num.natAbs.size ≤ L := by
    have := length_encRat p.2; omega
  have hML : ratMaxCoordSize p.1 ≤ L + 1 := by
    refine ratMaxCoordSize_le_of_forall (by omega) fun q hq => ?_
    have hqL : (encRatPt q).length ≤ L :=
      (SizedListEncoding.length_elem_le (encA := encRatPt) (encL := encRatPoly) p.1 q hq).trans
        (length_le_encPair_left encRatPoly encRat p)
    have hq1 : (encRat q.1).length ≤ L := (length_le_encPair_left encRat encRat q).trans hqL
    have hq2 : (encRat q.2).length ≤ L := (length_le_encPair_right encRat encRat q).trans hqL
    have he1 := length_encRat q.1
    have he2 := length_encRat q.2
    simp only [ratCoordSize_eq]; constructor <;> omega
  have hp2_den : (ratFarthestCCW p.1 p.2).den.size ≤
      (encRat (ratFarthestCCW p.1 p.2)).length := by
    have := length_encRat (ratFarthestCCW p.1 p.2); omega
  have hst_den : st.1.den.size ≤ D := by
    have hmul : i * (350 * ratMaxCoordSize p.1 + 250) ≤ (L + 1) * (350 * (L + 1) + 250) :=
      Nat.mul_le_mul (by omega) (by omega)
    dsimp only [D]; omega
  have habs_st : |st.1| ≤ (p.2.num.natAbs : ℚ) + ((i + 1) * p.1.length : ℚ) := by
    have hbp2 : |p.2| ≤ (p.2.num.natAbs : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den p.2]
      rw [abs_div, abs_of_pos (show (0 : ℚ) < (p.2.den : ℚ) by exact_mod_cast p.2.den_pos)]
      have h1d : (1 : ℚ) ≤ (p.2.den : ℚ) := by exact_mod_cast p.2.den_pos
      have habs_num : |(p.2.num : ℚ)| = (p.2.num.natAbs : ℚ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [habs_num]
      exact div_le_self (Nat.cast_nonneg _) h1d
    have hp2_lo : -(p.2.num.natAbs : ℚ) ≤ p.2 := (abs_le.mp hbp2).1
    have hp2_hi : p.2 ≤ (p.2.num.natAbs : ℚ) := (abs_le.mp hbp2).2
    have hcast : ((i + 1 : ℕ) : ℚ) * (p.1.length : ℚ) = ((i + 1) * p.1.length : ℚ) := by
      push_cast; rfl
    have hnn : (0 : ℚ) ≤ ((i : ℚ) + 1) * (p.1.length : ℚ) := by positivity
    rw [abs_le]
    refine ⟨by linarith [h1, hp2_lo, hnn], by linarith [h2, hp2_hi, hcast]⟩
  have hnum_le : st.1.num.natAbs ≤ (p.2.num.natAbs + (i + 1) * p.1.length) * st.1.den := by
    have hmul := mul_le_mul_of_nonneg_right habs_st
      (show (0 : ℚ) ≤ (st.1.den : ℚ) by positivity)
    have hEq : |st.1| * (st.1.den : ℚ) = (st.1.num.natAbs : ℚ) := by
      conv_lhs => lhs; rw [← Rat.num_div_den st.1]
      rw [abs_div, abs_of_pos (show (0 : ℚ) < (st.1.den : ℚ) by exact_mod_cast st.1.den_pos),
        div_mul_cancel₀ _ (show (st.1.den : ℚ) ≠ 0 by exact_mod_cast st.1.den_nz)]
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hEq] at hmul
    exact_mod_cast hmul
  have hst_num : st.1.num.natAbs.size ≤ L + (L + 2) * L + 1 + D := by
    have ha := (Nat.size_le_size hnum_le).trans (nat_size_mul_le' _ _)
    have hb := nat_size_add_le' p.2.num.natAbs ((i + 1) * p.1.length)
    have hc : ((i + 1) * p.1.length).size ≤ (L + 2) * L :=
      (Nat.size_le_self _).trans (Nat.mul_le_mul (by omega) hnL)
    omega
  have hst_enc : (encRat st.1).length ≤ 2 * (L + (L + 2) * L + 1 + D) + D + 3 := by
    rw [length_encRat]; omega
  have hst2_enc : (encUnary st.2).length ≤ L + 2 := by
    rw [encUnary_apply, List.length_replicate]; omega
  rw [length_encPair]
  omega

/-- **Theorem 2 / Corollary 1 polynomial-time companion**: the exact rational greedy algorithm
`ratGreedyGuardCount` runs in polynomial time (output in unary) for every `(verts, t)`. -/
theorem ratGreedyGuardCount_polyTime :
    ComputableInPolyTime (fun p : List RatPt × ℚ => ratGreedyGuardCount p.1 p.2)
      (encPair encRatPoly encRat) encUnary := by
  simp only [ratGreedyGuardCount_apply]
  have hp2 : ComputableInPolyTime (fun p : List RatPt × ℚ => ratFarthestCCW p.1 p.2)
      (encPair encRatPoly encRat) encRat := ratFarthestCCW_polyTime
  have hp1' : ComputableInPolyTime (fun p : List RatPt × ℚ =>
      ratFarthestCW p.1 (ratFarthestCCW p.1 p.2))
      (encPair encRatPoly encRat) encRat :=
    comp_pair ratFarthestCW_polyTime (fst encRatPoly encRat) hp2
  have hn : ComputableInPolyTime (fun p : List RatPt × ℚ => p.1.length)
      (encPair encRatPoly encRat) encUnary :=
    (length_list encRatPt).comp' (fst encRatPoly encRat)
  have htarg : ComputableInPolyTime (fun p : List RatPt × ℚ =>
      ratFarthestCW p.1 (ratFarthestCCW p.1 p.2) + (p.1.length : ℚ))
      (encPair encRatPoly encRat) encRat :=
    rat_add' hp1' (poly_rat_natCast_unary hn)
  have hpar : ComputableInPolyTime (fun p : List RatPt × ℚ =>
      (p.1, ratFarthestCW p.1 (ratFarthestCCW p.1 p.2) + (p.1.length : ℚ)))
      (encPair encRatPoly encRat) (encPair encRatPoly encRat) :=
    (fst encRatPoly encRat).prod htarg
  have hcount : ComputableInPolyTime (fun p : List RatPt × ℚ => p.1.length + 1)
      (encPair encRatPoly encRat) encUnary :=
    unary_add' hn (const 1)
  have hinit : ComputableInPolyTime (fun p : List RatPt × ℚ => (ratFarthestCCW p.1 p.2, 1))
      (encPair encRatPoly encRat) (encPair encRat encUnary) := hp2.prod (const 1)
  have hiter := (iterateWith_spec
      (step := fun (q : List RatPt × ℚ) (st : ℚ × ℕ) => ratGreedyStep q.1 q.2 st)
      hpar hcount hinit ratGreedyStep_poly
      (fun p i st =>
        p.2 ≤ st.1 ∧
        st.1 ≤ p.2 + ((i + 1 : ℕ) : ℚ) * (p.1.length : ℚ) ∧
        st.1.den.size ≤ (ratFarthestCCW p.1 p.2).den.size +
          i * (350 * ratMaxCoordSize p.1 + 250) ∧
        st.2 ≤ i + 1)
      (fun p => by
        obtain ⟨h1, h2⟩ := ratFarthestCCW_bounds p.1 p.2
        refine ⟨h1, ?_, by simp, le_rfl⟩
        simpa using h2)
      (fun p i st _ hinv => by
        simp only [ratGreedyStep_apply]
        split_ifs with hstop
        · refine ⟨hinv.1, ?_, ?_, by omega⟩
          · have : ((i + 1 : ℕ) : ℚ) * (p.1.length : ℚ) ≤
                ((i + 1 + 1 : ℕ) : ℚ) * (p.1.length : ℚ) := by
              have hle : ((i + 1 : ℕ) : ℚ) ≤ ((i + 1 + 1 : ℕ) : ℚ) := by
                exact_mod_cast Nat.le_succ _
              exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
            linarith [hinv.2.1]
          · have : i * (350 * ratMaxCoordSize p.1 + 250) ≤
                (i + 1) * (350 * ratMaxCoordSize p.1 + 250) :=
              Nat.mul_le_mul_right _ (Nat.le_succ i)
            omega
        · obtain ⟨hb1, hb2⟩ := ratFarthestCCW_bounds p.1 st.1
          have hden := ratFarthestCCW_den_size_le p.1 st.1
          refine ⟨le_trans hinv.1 hb1, ?_, ?_, by omega⟩
          · have hmul : ((i + 1 + 1 : ℕ) : ℚ) * (p.1.length : ℚ) =
                ((i + 1 : ℕ) : ℚ) * (p.1.length : ℚ) + (p.1.length : ℚ) := by
              push_cast; ring
            linarith [hinv.2.1]
          · dsimp only
            have : (i + 1) * (350 * ratMaxCoordSize p.1 + 250) =
                i * (350 * ratMaxCoordSize p.1 + 250) +
                  (350 * ratMaxCoordSize p.1 + 250) := by ring
            omega)
      (size := fun p =>
        let L := (encPair encRatPoly encRat p).length
        let D := (encRat (ratFarthestCCW p.1 p.2)).length + (L + 1) * (350 * (L + 1) + 250)
        2 * (2 * (L + (L + 2) * L + 1 + D) + D + 3) + 1 + (L + 2))
      (by
        have hL : PolyBounded (fun p : List RatPt × ℚ => (encPair encRatPoly encRat p).length)
            (fun p => (encPair encRatPoly encRat p).length) := PolyBounded.self
        have hP2 := hp2.polyBounded_length
        have hD := hP2.add ((hL.add (PolyBounded.const 1)).mul
          (((PolyBounded.const 350).mul (hL.add (PolyBounded.const 1))).add
            (PolyBounded.const 250)))
        have hN := ((hL.add ((hL.add (PolyBounded.const 2)).mul hL)).add
          (PolyBounded.const 1)).add hD
        exact ((((PolyBounded.const 2).mul ((((PolyBounded.const 2).mul hN).add hD).add
          (PolyBounded.const 3))).add (PolyBounded.const 1)).add
          (hL.add (PolyBounded.const 2))))
      (fun p i st hi hinv =>
        greedy_state_enc_length_le p i st hi hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2)).1
  exact hiter.snd'

private theorem ratStartingSet_poly :
    ComputableInPolyTime ratStartingSet encRatPoly (encList encRat) := by
  change ComputableInPolyTime (fun v => ratStartingSet v) _ _; simp only [ratStartingSet_apply]
  have hn := length_list encRatPt
  have hqCands := listAppend' id' ratVertexLineInters_poly
  have hvParams : ComputableInPolyTime (fun v : List RatPt =>
      (List.range v.length).map fun i : ℕ => (i : ℚ)) encRatPoly (encList encRat) :=
    poly_map (unary_range' hn) (poly_rat_natCast_unary id')
  have hrayParams : ComputableInPolyTime (fun v : List RatPt =>
      (v ++ ratVertexLineInters v).flatMap fun g =>
        v.flatMap fun r =>
          (List.range v.length).flatMap fun e =>
            let nxt := if decide (e + 1 < v.length) then e + 1 else 0
            Option.elim (ratRayEdgeParam g r (e : ℤ) (v.getD e (0, 0)) (v.getD nxt (0, 0)))
              [] fun q => [q]) encRatPoly (encList encRat) := by
    refine flatMapWithInput hqCands ?_
    refine flatMapWithInput (fst encRatPoly encRatPt) ?_
    refine flatMapWithInput
      (unary_range' ((length_list encRatPt).comp (fst (encPair encRatPoly encRatPt) encRatPt).fst'))
      ?_
    let E2 := encPair (encPair encRatPoly encRatPt) encRatPt
    let E3 := encPair E2 encUnary
    have h1 := fst E2 encUnary
    have hv' : ComputableInPolyTime (fun y : ((List RatPt × RatPt) × RatPt) × ℕ => y.1.1.1)
        E3 encRatPoly := h1.fst'.fst'
    have hg' : ComputableInPolyTime (fun y : ((List RatPt × RatPt) × RatPt) × ℕ => y.1.1.2)
        E3 encRatPt := h1.fst'.snd'
    have hr' : ComputableInPolyTime (fun y : ((List RatPt × RatPt) × RatPt) × ℕ => y.1.2)
        E3 encRatPt := h1.snd'
    have he' : ComputableInPolyTime (fun y : ((List RatPt × RatPt) × RatPt) × ℕ => y.2)
        E3 encUnary := snd E2 encUnary
    have hn' := (length_list encRatPt).comp hv'
    have hnxt := ite' (unary_lt' (unary_add' he' (const 1)) hn')
      (unary_add' he' (const 1)) (const 0)
    exact poly_option_to_list (ratRayEdgeParam_poly' hg' hr' (intBin_natCast_unary.comp he')
      (listGetDWithInput hv' he' (0, 0)) (listGetDWithInput hv' hnxt (0, 0)))
  exact listAppend' hvParams hrayParams

private theorem ratOptGuardNumber_unary_poly :
    ComputableInPolyTime ratOptGuardNumber encRatPoly encUnary := by
  change ComputableInPolyTime (fun v => ratOptGuardNumber v) _ _
  simp only [ratOptGuardNumber_apply]
  have hvals : ComputableInPolyTime (fun v : List RatPt =>
      (ratStartingSet v).map fun t => ratGreedyGuardCount v t) encRatPoly (encList encUnary) :=
    poly_mapWithInput ratStartingSet_poly ratGreedyGuardCount_polyTime
  exact foldl_select_polyTime hvals (unary_add' (length_list encRatPt) (const 1))
    unary_min (fun a b => min_choice a b)

/-- **Theorem 3 optimization companion**: the exact optimal contiguous boundary guard number
`ratOptGuardNumber` is polynomial-time computable in binary (`encRatPoly → encNat`). -/
theorem ratOptGuardNumber_polyTime :
    ComputableInPolyTime ratOptGuardNumber encRatPoly encNat :=
  unary_to_binary.comp ratOptGuardNumber_unary_poly

/-- The exact Contiguous Boundary Guarding decision procedure `ratCBGDecide` runs in
polynomial time (`encCBGInput → encBool`). -/
theorem ratCBGDecide_polyTime :
    ComputableInPolyTime ratCBGDecide encCBGInput encBool := by
  change ComputableInPolyTime (fun v => ratCBGDecide v) _ _; simp only [ratCBGDecide_apply]
  exact bool_and' (ratIsSimpleCCW_polyTime.comp' (fst encRatPoly encNat))
    (binary_le' (ratOptGuardNumber_polyTime.comp' (fst encRatPoly encNat))
      (snd encRatPoly encNat))

/-! ### Theorem 3 (`main.tex:434-436`): Contiguous Boundary Guarding Is in `P` -/

/-- **Theorem 3 (`main.tex:434-436`)**: The Contiguous Boundary Guarding problem for simple CCW
polygons with rational vertices lies in the deterministic polynomial-time complexity class `P`
(`Cslib.Complexity.P encCBGInput`). Together with `ratOptGuardNumber_polyTime` and
`ratOptGuardNumber_eq`, the exact minimum number of contiguous boundary guards is computable in
polynomial time. -/
theorem cbg_mem_P : cbgDecisionLanguage ∈ Cslib.Complexity.P encCBGInput := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨ratCBGDecide, ratCBGDecide_polyTime, fun inst => ?_⟩
  exact (ratCBGDecide_eq_true_iff inst).symm

end Papers.arxiv_2412_15053
