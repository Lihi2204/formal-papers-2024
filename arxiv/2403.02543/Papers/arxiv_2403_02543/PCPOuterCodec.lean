module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.RowMajor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Modular Arithmetic and Address Packing for the Outer PCP

This module provides the polynomial-time bit-packing, injective oracle-address encoding,
Horner-rule modular polynomial evaluation, and Boolean-vanishing sum evaluation used by the
seven-query outer PCP verifier for `NEXP`.

## Main definitions

* `Papers.arxiv_2403_02543.packNatList`: fixed-width binary packing of a list of residues.
* `Papers.arxiv_2403_02543.unpackNatList`: unpacks fixed-width bit chunks modulo `p`.
* `Papers.arxiv_2403_02543.encTableAddr`: injective tagged oracle-address encoding.
* `Papers.arxiv_2403_02543.hornerMod`: Horner evaluation of a polynomial modulo `p`.
* `Papers.arxiv_2403_02543.vanishingSumMod`: evaluates `∑ (z_i^2 - z_i) * b_i (mod p)`.
* `Papers.arxiv_2403_02543.vecAddSmulMod`: affine combination `u + t • v (mod p)`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Turing.MultiTapeTM
open scoped BigOperators

/-! ### Fixed-width packing and unpacking of residues modulo `p` -/

/-- Pack a list of natural numbers (reduced modulo `p`) into contiguous `b`-bit MSB-first words. -/
@[expose] def packNatList (p b : ℕ) (xs : List ℕ) : List Bool :=
  xs.flatMap fun x => binaryWord b (if p = 0 then 0 else x % p)

theorem packNatList_eq (p b : ℕ) (xs : List ℕ) :
    packNatList p b xs = xs.flatMap fun x => binaryWord b (if p = 0 then 0 else x % p) := rfl

/-- Unpack `count` contiguous `b`-bit MSB-first chunks from `bits` and reduce each modulo `p`. -/
@[expose] def unpackNatList (p b count : ℕ) (bits : List Bool) : List ℕ :=
  (List.range count).map fun i =>
    if p = 0 then 0 else binaryValue ((bits.drop (i * b)).take b) % p

theorem unpackNatList_eq (p b count : ℕ) (bits : List Bool) :
    unpackNatList p b count bits =
      (List.range count).map fun i =>
        if p = 0 then 0 else binaryValue ((bits.drop (i * b)).take b) % p := rfl

/-- Injective oracle-address encoding with 2-bit table tag `tag ∈ {0, 1, 2, 3}` and leading
sentinel bit `true` (eliminating leading-zero collisions across distinct lengths). -/
@[expose] def encTableAddr (tag p b : ℕ) (xs : List ℕ) : ℕ :=
  binaryValue (true :: tag.testBit 0 :: tag.testBit 1 :: packNatList p b xs)

theorem binaryValue_cons_true_ge (w : List Bool) : 2 ^ w.length ≤ binaryValue (true :: w) := by
  induction w using List.reverseRecOn with
  | nil => simp [binaryValue]
  | append_singleton w b ih =>
    rw [show (true :: (w ++ [b])) = (true :: w) ++ [b] from rfl, binaryValue_snoc,
      List.length_append, List.length_singleton, Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem binaryValue_cons_true_injective {u v : List Bool}
    (h : binaryValue (true :: u) = binaryValue (true :: v)) : u = v := by
  have hu_ge := binaryValue_cons_true_ge u
  have hv_ge := binaryValue_cons_true_ge v
  have hu_lt : binaryValue (true :: u) < 2 ^ (u.length + 1) := by
    simpa [List.length_cons] using binaryValue_lt_two_pow (true :: u)
  have hv_lt : binaryValue (true :: v) < 2 ^ (v.length + 1) := by
    simpa [List.length_cons] using binaryValue_lt_two_pow (true :: v)
  have hlen : u.length = v.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hcons := binaryValue_injective_of_length_eq (by simp [hlen]) h
  exact List.cons.inj hcons |>.2

theorem length_packNatList {p b : ℕ} (hp : 0 < p) (hb : p < 2 ^ b) (xs : List ℕ) :
    (packNatList p b xs).length = xs.length * b := by
  induction xs with
  | nil => simp [packNatList]
  | cons x xs ih =>
    have hcons : packNatList p b (x :: xs) =
        binaryWord b (x % p) ++ packNatList p b xs := by
      simp [packNatList, hp.ne']
    rw [hcons, List.length_append, List.length_cons, Nat.add_mul, one_mul,
      length_binaryWord ((Nat.mod_lt x hp).trans hb), ih, add_comm]

theorem packNatList_injective {p b : ℕ} (hp : 0 < p) (hb : p < 2 ^ b)
    {xs ys : List ℕ} (hxs : ∀ x ∈ xs, x < p) (hys : ∀ y ∈ ys, y < p)
    (heq : packNatList p b xs = packNatList p b ys) : xs = ys := by
  have hb0 : 0 < b := by
    by_contra h0
    have : b = 0 := by omega
    subst this
    simp at hb
    omega
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hlen := congrArg List.length heq
      rw [length_packNatList hp hb, length_packNatList hp hb] at hlen
      simp only [List.length_nil, zero_mul, List.length_cons] at hlen
      have : 0 < (ys.length + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb0
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hlen := congrArg List.length heq
      rw [length_packNatList hp hb, length_packNatList hp hb] at hlen
      simp only [List.length_nil, zero_mul, List.length_cons] at hlen
      have : 0 < (xs.length + 1) * b := Nat.mul_pos (Nat.succ_pos _) hb0
      omega
    | cons y ys =>
      have hcx : packNatList p b (x :: xs) = binaryWord b (x % p) ++ packNatList p b xs := by
        simp [packNatList, hp.ne']
      have hcy : packNatList p b (y :: ys) = binaryWord b (y % p) ++ packNatList p b ys := by
        simp [packNatList, hp.ne']
      rw [hcx, hcy] at heq
      have hx_lt : x < p := hxs x (by simp)
      have hy_lt : y < p := hys y (by simp)
      have hwl_x : (binaryWord b (x % p)).length = b :=
        length_binaryWord ((Nat.mod_lt x hp).trans hb)
      have hwl_y : (binaryWord b (y % p)).length = b :=
        length_binaryWord ((Nat.mod_lt y hp).trans hb)
      obtain ⟨hw_eq, hrest⟩ := List.append_inj heq (hwl_x.trans hwl_y.symm)
      have hxy : x = y := by
        have hval := congrArg binaryValue hw_eq
        simp only [binaryValue_binaryWord, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt] at hval
        exact hval
      subst hxy
      congr 1
      exact ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
        (fun a ha => hys a (List.mem_cons_of_mem _ ha)) hrest

theorem encTableAddr_injective {tag₁ tag₂ p b : ℕ} (hp : 0 < p) (hb : p < 2 ^ b)
    (ht₁ : tag₁ < 4) (ht₂ : tag₂ < 4)
    {xs₁ xs₂ : List ℕ} (h₁ : ∀ x ∈ xs₁, x < p) (h₂ : ∀ x ∈ xs₂, x < p)
    (heq : encTableAddr tag₁ p b xs₁ = encTableAddr tag₂ p b xs₂) :
    tag₁ = tag₂ ∧ xs₁ = xs₂ := by
  have hcons := binaryValue_cons_true_injective heq
  have hb0 : tag₁.testBit 0 = tag₂.testBit 0 := (List.cons.inj hcons).1
  have htail1 := (List.cons.inj hcons).2
  have hb1 : tag₁.testBit 1 = tag₂.testBit 1 := (List.cons.inj htail1).1
  have hpack : packNatList p b xs₁ = packNatList p b xs₂ := (List.cons.inj htail1).2
  refine ⟨?_, packNatList_injective hp hb h₁ h₂ hpack⟩
  have hrec : ∀ t < 4, t = (t.testBit 0).toNat + 2 * (t.testBit 1).toNat := by
    intro t ht; interval_cases t <;> decide
  rw [hrec tag₁ ht₁, hrec tag₂ ht₂, hb0, hb1]

theorem unpackNatList_packNatList_append {p b : ℕ} (hp : 0 < p) (hb : p < 2 ^ b)
    (xs : List ℕ) (hxs : ∀ x ∈ xs, x < p) (pad : List Bool) :
    unpackNatList p b xs.length (packNatList p b xs ++ pad) = xs := by
  refine List.ext_getElem (by simp [unpackNatList]) fun i hi₁ hi₂ => ?_
  have hi : i < xs.length := by simpa [unpackNatList] using hi₁
  simp only [unpackNatList, List.getElem_map, List.getElem_range, hp.ne', ↓reduceIte]
  have hsplit : packNatList p b xs =
      packNatList p b (xs.take i) ++
        (binaryWord b (xs[i] % p) ++ packNatList p b (xs.drop (i + 1))) := by
    have hxs_eq : xs = xs.take i ++ (xs[i] :: xs.drop (i + 1)) := by
      simp [List.take_append_drop]
    have hfl := congrArg (List.flatMap fun x => binaryWord b (x % p)) hxs_eq
    simpa only [packNatList, hp.ne', ↓reduceIte, List.flatMap_append, List.flatMap_cons] using hfl
  have hlen_pre : (packNatList p b (xs.take i)).length = i * b := by
    rw [length_packNatList hp hb, List.length_take, Nat.min_eq_left hi.le]
  have hlen_mid : (binaryWord b (xs[i] % p)).length = b :=
    length_binaryWord ((Nat.mod_lt _ hp).trans hb)
  rw [hsplit, List.append_assoc, List.append_assoc, List.drop_left' hlen_pre,
    List.take_left' hlen_mid, binaryValue_binaryWord,
    Nat.mod_eq_of_lt (hxs _ (List.getElem_mem hi)),
    Nat.mod_eq_of_lt (hxs _ (List.getElem_mem hi))]

theorem length_unpackNatList (p b count : ℕ) (bits : List Bool) :
    (unpackNatList p b count bits).length = count := by
  simp [unpackNatList]

theorem mem_unpackNatList_lt {p b count : ℕ} (hp : 0 < p) (bits : List Bool)
    {x : ℕ} (hx : x ∈ unpackNatList p b count bits) : x < p := by
  simp only [unpackNatList, List.mem_map, List.mem_range, hp.ne', ↓reduceIte] at hx
  obtain ⟨_, -, rfl⟩ := hx
  exact Nat.mod_lt _ hp

/-! ### Horner modular polynomial evaluation and vanishing-ideal sum -/

/-- Evaluate `∑_{i < coeffs.length} coeffs[i] * t ^ i` modulo `p` via Horner's rule. -/
@[expose] def hornerMod (p t : ℕ) (coeffs : List ℕ) : ℕ :=
  coeffs.reverse.foldl (fun acc c => if p = 0 then 0 else (acc * t + c) % p) 0

theorem hornerMod_lt {p t : ℕ} (hp : 0 < p) (coeffs : List ℕ) : hornerMod p t coeffs < p := by
  unfold hornerMod
  have hinv : ∀ (l : List ℕ) (acc : ℕ), acc < p →
      l.foldl (fun acc c => if p = 0 then 0 else (acc * t + c) % p) acc < p := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons c cs ih =>
      intro acc _
      refine ih _ ?_
      simp [hp.ne', Nat.mod_lt _ hp]
  exact hinv coeffs.reverse 0 hp

theorem natCast_hornerMod {p t : ℕ} (hp : 0 < p) (coeffs : List ℕ) :
    ((hornerMod p t coeffs : ℕ) : ZMod p) =
      ∑ i : Fin coeffs.length, (coeffs[i] : ZMod p) * (t : ZMod p) ^ i.val := by
  induction coeffs with
  | nil => simp [hornerMod]
  | cons c cs ih =>
    have hfold : hornerMod p t (c :: cs) = (hornerMod p t cs * t + c) % p := by
      simp [hornerMod, List.reverse_cons, List.foldl_append, hp.ne']
    rw [hfold, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih]
    conv_rhs => simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.sum_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change (cs[i.val] : ZMod p) * (t : ZMod p) ^ i.val * (t : ZMod p) =
      (cs[i.val] : ZMod p) * ((t : ZMod p) ^ i.val * (t : ZMod p))
    ring

/-- Evaluate `∑_{i} (z_i ^ 2 - z_i) * b_i` modulo `p`. -/
@[expose] def vanishingSumMod (p : ℕ) (z bVec : List ℕ) : ℕ :=
  (z.zip bVec).foldl
    (fun acc zb => if p = 0 then 0 else (acc + zb.1 * ((zb.1 + p - 1) % p) * zb.2) % p) 0

theorem vanishingSumMod_lt {p : ℕ} (hp : 0 < p) (z bVec : List ℕ) :
    vanishingSumMod p z bVec < p := by
  unfold vanishingSumMod
  have hinv : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc < p →
      l.foldl (fun acc zb =>
        if p = 0 then 0 else (acc + zb.1 * ((zb.1 + p - 1) % p) * zb.2) % p) acc < p := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons zb rest ih =>
      intro acc _
      refine ih _ ?_
      simp [hp.ne', Nat.mod_lt _ hp]
  exact hinv (z.zip bVec) 0 hp

theorem natCast_vanishingSumMod {p N : ℕ} (hp : 0 < p) (z bVec : Fin N → ℕ) :
    ((vanishingSumMod p (List.ofFn z) (List.ofFn bVec) : ℕ) : ZMod p) =
      ∑ i : Fin N, ((z i : ZMod p) ^ 2 - (z i : ZMod p)) * (bVec i : ZMod p) := by
  have hfold : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
      ((l.foldl (fun acc zb =>
          if p = 0 then 0 else (acc + zb.1 * ((zb.1 + p - 1) % p) * zb.2) % p) acc : ℕ) :
        ZMod p) =
      (acc : ZMod p) +
        (l.map fun zb => ((zb.1 : ZMod p) ^ 2 - (zb.1 : ZMod p)) * (zb.2 : ZMod p)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons zb rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp only [hp.ne', ↓reduceIte, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add,
        Nat.cast_mul]
      have hsub : (((zb.1 + p - 1 : ℕ) : ZMod p)) = (zb.1 : ZMod p) - 1 := by
        have h1 : zb.1 + p - 1 + 1 = zb.1 + p := by omega
        have h2 : (((zb.1 + p - 1 + 1 : ℕ) : ZMod p)) = ((zb.1 + p : ℕ) : ZMod p) := by
          rw [h1]
        push_cast at h2
        simp only [ZMod.natCast_self, add_zero] at h2
        linear_combination h2
      rw [hsub]
      ring
  have hzip : (List.ofFn z).zip (List.ofFn bVec) = List.ofFn fun i : Fin N => (z i, bVec i) := by
    refine List.ext_getElem (by simp) fun i hi _ => by simp
  rw [vanishingSumMod, hzip, hfold, Nat.cast_zero, zero_add, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Compute the affine combination `u + t • v` modulo `p` coordinatewise. -/
@[expose] def vecAddSmulMod (p t : ℕ) (u v : List ℕ) : List ℕ :=
  (u.zip v).map fun uv => if p = 0 then 0 else (uv.1 + t * uv.2) % p

theorem vecAddSmulMod_eq (p t : ℕ) (u v : List ℕ) :
    vecAddSmulMod p t u v =
      (u.zip v).map fun uv => if p = 0 then 0 else (uv.1 + t * uv.2) % p := rfl

theorem length_vecAddSmulMod (p t : ℕ) (u v : List ℕ) :
    (vecAddSmulMod p t u v).length = min u.length v.length := by
  simp [vecAddSmulMod]

theorem mem_vecAddSmulMod_lt {p t : ℕ} (hp : 0 < p) (u v : List ℕ) {x : ℕ}
    (hx : x ∈ vecAddSmulMod p t u v) : x < p := by
  simp only [vecAddSmulMod, List.mem_map, hp.ne', ↓reduceIte] at hx
  obtain ⟨_, -, rfl⟩ := hx
  exact Nat.mod_lt _ hp

theorem vecAddSmulMod_ofFn {p t N : ℕ} (hp : 0 < p) (u v : Fin N → ℕ) :
    vecAddSmulMod p t (List.ofFn u) (List.ofFn v) =
      List.ofFn fun i : Fin N => (u i + t * v i) % p := by
  refine List.ext_getElem (by simp [vecAddSmulMod]) fun i hi _ => ?_
  simp [vecAddSmulMod, hp.ne']

/-! ### Polynomial-time computability certificates -/

open ComputableInPolyTime

theorem computableInPolyTime_binaryWord {α : Type} {enc : α ↪ List Bool}
    {b x : α → ℕ} (hb : ComputableInPolyTime b enc encUnary)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => binaryWord (b a) (x a)) enc encBits := by
  have hbits : ComputableInPolyTime (fun a => (x a).bits) enc encBits := natBits.comp hx
  have hblen : ComputableInPolyTime (fun a => (x a).bits.length) enc encUnary :=
    (encoding_length encBits).comp hbits
  have hpad : ComputableInPolyTime (fun a => List.replicate (b a - (x a).bits.length) false)
      enc encBits :=
    (bitsReplicate false).comp (unary_sub' hb hblen)
  have hrev : ComputableInPolyTime (fun a => (x a).bits.reverse) enc encBits :=
    bitsReverse.comp hbits
  exact bitsAppend hpad hrev

theorem computableInPolyTime_modSafe {α : Type} {enc : α ↪ List Bool}
    {p x : α → ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => if p a = 0 then 0 else x a % p a) enc encNat := by
  have hp0 : ComputableInPolyTime (fun a => decide (p a = 0)) enc encBool :=
    ComputableInPolyTime.beq hp (const 0) |>.of_enc_eq fun a => by
      by_cases h : p a = 0 <;> simp [h]
  exact (hp0.ite' (const 0) (binary_mod' hx hp)).of_enc_eq fun a => by
    by_cases h : p a = 0 <;> simp [h]

theorem computableInPolyTime_packNatList {α : Type} {enc : α ↪ List Bool}
    {p b : α → ℕ} {xs : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hb : ComputableInPolyTime b enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => packNatList (p a) (b a) (xs a)) enc encBits := by
  unfold packNatList
  refine flatMapToBitsWithInput hxs ?_
  have hb' := hb.comp (fst enc encNat)
  have hp' := hp.comp (fst enc encNat)
  have hx' := snd enc encNat
  exact computableInPolyTime_binaryWord hb' (computableInPolyTime_modSafe hp' hx')

theorem computableInPolyTime_encTableAddr (tag : ℕ) {α : Type} {enc : α ↪ List Bool}
    {p b : α → ℕ} {xs : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hb : ComputableInPolyTime b enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun a => encTableAddr tag (p a) (b a) (xs a)) enc encNat := by
  unfold encTableAddr
  have hpre : ComputableInPolyTime
      (fun _ : α => [true, tag.testBit 0, tag.testBit 1]) enc encBits := const _
  have hpack := computableInPolyTime_packNatList hp hb hxs
  exact (bitsBinaryValue.comp (bitsAppend hpre hpack)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_unpackNatList {α : Type} {enc : α ↪ List Bool}
    {p b count : α → ℕ} {bits : α → List Bool}
    (hp : ComputableInPolyTime p enc encNat)
    (hb : ComputableInPolyTime b enc encUnary)
    (hcount : ComputableInPolyTime count enc encUnary)
    (hbits : ComputableInPolyTime bits enc encBits) :
    ComputableInPolyTime (fun a => unpackNatList (p a) (b a) (count a) (bits a))
      enc (encList encNat) := by
  unfold unpackNatList
  have hrange : ComputableInPolyTime (fun a => List.range (count a)) enc (encList encUnary) := by
    have hr : ComputableInPolyTime List.range encUnary (encList encUnary) := by fun_prop
    exact hr.comp hcount
  refine mapWith (par := id) (f := fun q : α × ℕ =>
    if p q.1 = 0 then 0 else binaryValue (((bits q.1).drop (q.2 * b q.1)).take (b q.1)) % p q.1)
    ?_ id' hrange
  have ha := fst enc encUnary
  have hi := snd enc encUnary
  have hb' := hb.comp ha
  have hp' := hp.comp ha
  have hbits' := hbits.comp ha
  have hchunk : ComputableInPolyTime
      (fun q : α × ℕ => ((bits q.1).drop (q.2 * b q.1)).take (b q.1))
      (encPair enc encUnary) encBits :=
    bitsTakeWithInput (bitsDropWithInput hbits' (unary_mul' hi hb')) hb'
  exact computableInPolyTime_modSafe hp' (bitsBinaryValue.comp hchunk)

theorem computableInPolyTime_hornerMod {α : Type} {enc : α ↪ List Bool}
    {p t : α → ℕ} {coeffs : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (ht : ComputableInPolyTime t enc encNat)
    (hcoeffs : ComputableInPolyTime coeffs enc (encList encNat)) :
    ComputableInPolyTime (fun a => hornerMod (p a) (t a) (coeffs a)) enc encNat := by
  unfold hornerMod
  let encP := encPair encNat encNat
  have hpar : ComputableInPolyTime (fun a => (p a, t a)) enc encP := hp.prod ht
  have hlist : ComputableInPolyTime (fun a => (coeffs a).reverse) enc (encList encNat) :=
    (listReverse encNat).comp hcoeffs
  let stepFn (pt : ℕ × ℕ) (acc c : ℕ) : ℕ :=
    if pt.1 = 0 then 0 else (acc * pt.2 + c) % pt.1
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encP encNat) encNat) encNat := by
    have h1 := fst (encPair encP encNat) encNat
    have hp' := (fst encNat encNat).comp ((fst encP encNat).comp h1)
    have ht' := (snd encNat encNat).comp ((fst encP encNat).comp h1)
    have hacc' := (snd encP encNat).comp h1
    have hc' := snd (encPair encP encNat) encNat
    exact computableInPolyTime_modSafe hp' (binary_add' (binary_mul' hacc' ht') hc')
  have hbound : PolyBounded (fun a => (enc a).length) (fun a => (encNat (p a)).length) :=
    hp.polyBounded_length
  refine (foldlWith_spec (step := stepFn) hpar hlist (const 0) hstep
    (fun a _ acc => acc ≤ p a)
    (fun _ => Nat.zero_le _)
    (fun a _ acc c _ _ => by
      dsimp only [stepFn]
      by_cases hp0 : p a = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte]
        exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le)
    hbound
    (fun a _ acc _ hle => by
      simp only [encNat_apply]
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hle)).1

theorem computableInPolyTime_vanishingSumMod {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ} {z bVec : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hz : ComputableInPolyTime z enc (encList encNat))
    (hb : ComputableInPolyTime bVec enc (encList encNat)) :
    ComputableInPolyTime (fun a => vanishingSumMod (p a) (z a) (bVec a)) enc encNat := by
  unfold vanishingSumMod
  let encZB := encPair encNat encNat
  have hlist : ComputableInPolyTime (fun a => (z a).zip (bVec a)) enc (encList encZB) :=
    (ComputableInPolyTime.zip encNat encNat).comp (hz.prod hb)
  let stepFn (p acc : ℕ) (zb : ℕ × ℕ) : ℕ :=
    if p = 0 then 0 else (acc + zb.1 * ((zb.1 + p - 1) % p) * zb.2) % p
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => stepFn q.1.1 q.1.2 q.2)
      (encPair (encPair encNat encNat) encZB) encNat := by
    have h1 := fst (encPair encNat encNat) encZB
    have h2 := snd (encPair encNat encNat) encZB
    have hp' := (fst encNat encNat).comp h1
    have hacc' := (snd encNat encNat).comp h1
    have hz' := (fst encNat encNat).comp h2
    have hb' := (snd encNat encNat).comp h2
    have hsub := binary_sub' (binary_add' hz' hp') (const 1)
    have hprod := binary_mul' (binary_mul' hz' (binary_mod' hsub hp')) hb'
    exact computableInPolyTime_modSafe hp' (binary_add' hacc' hprod)
  have hbound : PolyBounded (fun a => (enc a).length) (fun a => (encNat (p a)).length) :=
    hp.polyBounded_length
  refine (foldlWith_spec (step := stepFn) hp hlist (const 0) hstep
    (fun a _ acc => acc ≤ p a)
    (fun _ => Nat.zero_le _)
    (fun a _ acc zb _ _ => by
      dsimp only [stepFn]
      by_cases hp0 : p a = 0
      · simp [hp0]
      · simp only [hp0, ↓reduceIte]
        exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le)
    hbound
    (fun a _ acc _ hle => by
      simp only [encNat_apply]
      rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hle)).1

theorem computableInPolyTime_vecAddSmulMod {α : Type} {enc : α ↪ List Bool}
    {p t : α → ℕ} {u v : α → List ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (ht : ComputableInPolyTime t enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encNat)) :
    ComputableInPolyTime (fun a => vecAddSmulMod (p a) (t a) (u a) (v a))
      enc (encList encNat) := by
  unfold vecAddSmulMod
  let encP := encPair encNat encNat
  let encUV := encPair encNat encNat
  have hpar : ComputableInPolyTime (fun a => (p a, t a)) enc encP := hp.prod ht
  have hlist : ComputableInPolyTime (fun a => (u a).zip (v a)) enc (encList encUV) :=
    (ComputableInPolyTime.zip encNat encNat).comp (hu.prod hv)
  refine mapWith (par := fun a => (p a, t a))
    (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
      if q.1.1 = 0 then 0 else (q.2.1 + q.1.2 * q.2.2) % q.1.1)
    ?_ hpar hlist
  have hp' := (fst encNat encNat).comp (fst encP encUV)
  have ht' := (snd encNat encNat).comp (fst encP encUV)
  have hu' := (fst encNat encNat).comp (snd encP encUV)
  have hv' := (snd encNat encNat).comp (snd encP encUV)
  exact computableInPolyTime_modSafe hp' (binary_add' hu' (binary_mul' ht' hv'))

end Papers.arxiv_2403_02543
