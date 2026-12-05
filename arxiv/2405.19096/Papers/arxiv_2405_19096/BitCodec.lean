module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Filippo De Bortoli,
   Patrick Koopmann, "The Precise Complexity of Reasoning in $\mathcal{ALC}$ with
   $\omega$-Admissible Concrete Domains (Extended Version)", arXiv:2405.19096,
   https://arxiv.org/abs/2405.19096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19096.ExtractPolyTime
public import Papers.arxiv_2405_19096.TypeElimDefs

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Bit-Vector Codecs for Constraint Systems, Ontology Tables, and Augmented Types

This module defines the fixed-arity base-`V` tuple codec, bit-vector representations of finite
constraint systems, the integer-indexed ontology summary table `OntTable`, and the exact
bit-vector codecs for types and augmented types used by the `EXP` upper bound for
`arXiv:2405.19096`.

## Main definitions

* `decodeTuple`, `encodeTuple`, `predOffset`, `csBitLen`, `csListOfBits`, `varInCSBits`,
  `checkCSComplete`: fixed-arity base-`V` tuple codec and bit-vector representation of finite
  constraint systems over `Fin V`.
* `OntTable`, `mkOntTable`: integer-indexed summary table of an ontology's closure, signature,
  TBox, and ABox.
* `decodeType`, `encodeType`, `checkTypeBits`, `decodeLocalVar`, `encodeLocalVar`,
  `decodeAug`, `encodeAug`: exact bit-vector codecs for types and augmented types.

## Main results

* `checkCSComplete_eq_true_iff`, `checkTypeBits_eq_true_iff`, `decodeAug_encodeAug`,
  `decodeAug_injective_on_len`: round-trip, injectivity, and semantic-equivalence theorems for
  the bit-vector codecs.
-/

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM

public section

namespace Papers.arxiv_2405_19096

/-! ### Fixed-Arity Base-`V` Tuple Codec and Constraint System Bit-Vectors -/

/-- Decode an index `idx < V ^ k` into a length-`k` list of digits in `{0, ..., V - 1}`. -/
@[expose]
def decodeTuple (V : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, idx => (idx % V) :: decodeTuple V k (idx / V)

@[simp]
theorem decodeTuple_zero (V idx : ℕ) : decodeTuple V 0 idx = [] := by rfl

@[simp]
theorem decodeTuple_succ (V k idx : ℕ) :
    decodeTuple V (k + 1) idx = (idx % V) :: decodeTuple V k (idx / V) := by rfl

/-- Encode a list of digits in `{0, ..., V - 1}` in base `V` (least-significant digit first). -/
@[expose]
def encodeTuple (V : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + V * encodeTuple V xs

@[simp]
theorem encodeTuple_nil (V : ℕ) : encodeTuple V [] = 0 := by rfl

@[simp]
theorem encodeTuple_cons (V x : ℕ) (xs : List ℕ) :
    encodeTuple V (x :: xs) = x + V * encodeTuple V xs := by rfl

theorem length_decodeTuple (V k idx : ℕ) : (decodeTuple V k idx).length = k := by
  induction k generalizing idx with
  | zero => rfl
  | succ k ih => simp [ih]

theorem mem_decodeTuple_lt {V k idx x : ℕ} (hV : 0 < V) (hx : x ∈ decodeTuple V k idx) :
    x < V := by
  induction k generalizing idx with
  | zero => simp at hx
  | succ k ih =>
    simp only [decodeTuple_succ, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Nat.mod_lt _ hV
    · exact ih hx'

theorem decodeTuple_encodeTuple {V : ℕ} (xs : List ℕ) (hlt : ∀ x ∈ xs, x < V) :
    decodeTuple V xs.length (encodeTuple V xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : x < V := hlt x List.mem_cons_self
    have hV : 0 < V := Nat.zero_lt_of_lt hx
    have hxs : ∀ y ∈ xs, y < V := fun y hy => hlt y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, encodeTuple_cons, decodeTuple_succ]
    have hmod : (x + V * encodeTuple V xs) % V = x := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have hdiv : (x + V * encodeTuple V xs) / V = encodeTuple V xs := by
      rw [Nat.add_mul_div_left _ _ hV, Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [hmod, hdiv, ih hxs]

theorem encodeTuple_decodeTuple {V k idx : ℕ} (hidx : idx < V ^ k) :
    encodeTuple V (decodeTuple V k idx) = idx := by
  induction k generalizing idx with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hidx
    simp [hidx]
  | succ k ih =>
    have hV : 0 < V := by
      by_contra h0
      have hv0 : V = 0 := by omega
      subst hv0
      simp at hidx
    have hdiv : idx / V < V ^ k := by
      rw [Nat.div_lt_iff_lt_mul hV]
      simpa [pow_succ, Nat.mul_comm] using hidx
    simp only [decodeTuple_succ, encodeTuple_cons, ih hdiv]
    have hdm := Nat.div_add_mod idx V
    nlinarith

theorem encodeTuple_lt {V : ℕ} (xs : List ℕ) (hlt : ∀ x ∈ xs, x < V) :
    encodeTuple V xs < V ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x < V := hlt x List.mem_cons_self
    have hxs := ih fun y hy => hlt y (List.mem_cons_of_mem x hy)
    simp only [encodeTuple_cons, List.length_cons, pow_succ]
    have h1 : V * encodeTuple V xs + V ≤ V * V ^ xs.length := by
      have : encodeTuple V xs + 1 ≤ V ^ xs.length := hxs
      calc V * encodeTuple V xs + V = V * (encodeTuple V xs + 1) := by ring
        _ ≤ V * V ^ xs.length := Nat.mul_le_mul_left V this
    have h2 : V * V ^ xs.length = V ^ xs.length * V := Nat.mul_comm _ _
    omega

theorem ofFn_getD_decodeTuple {V k idx : ℕ} :
    List.ofFn (fun j : Fin k => (decodeTuple V k idx).getD j.val 0) = decodeTuple V k idx := by
  apply List.ext_getElem
  · simp [length_decodeTuple]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂, Option.getD_some]

/-- Bit offset for predicate symbol `p` inside a constraint-system bit vector over `V` variables. -/
@[expose]
def predOffset {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (p : Fin v.count) : ℕ :=
  ((List.finRange v.count).take p.val).foldl (fun acc q => acc + V ^ v.arity q) 0

/-- Total number of bits representing a constraint system over `V` variables. -/
@[expose]
def csBitLen {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) : ℕ :=
  (List.finRange v.count).foldl (fun acc q => acc + V ^ v.arity q) 0

private theorem foldl_add_eq_sum {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

theorem predOffset_eq_sum {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (p : Fin v.count) :
    predOffset v V p = (((List.finRange v.count).take p.val).map fun q => V ^ v.arity q).sum := by
  simp [predOffset, foldl_add_eq_sum]

theorem csBitLen_eq_sum {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) :
    csBitLen v V = ((List.finRange v.count).map fun q => V ^ v.arity q).sum := by
  simp [csBitLen, foldl_add_eq_sum]

theorem predOffset_add_pow_le {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (p : Fin v.count) :
    predOffset v V p + V ^ v.arity p ≤ csBitLen v V := by
  rw [predOffset_eq_sum, csBitLen_eq_sum]
  have hsplit : List.finRange v.count =
      (List.finRange v.count).take p.val ++ p :: (List.finRange v.count).drop (p.val + 1) := by
    have hlen : p.val < (List.finRange v.count).length := by simp
    have hget : (List.finRange v.count)[p.val] = p := by simp
    conv_lhs => rw [← List.take_append_drop p.val (List.finRange v.count)]
    congr 1
    rw [List.drop_eq_getElem_cons hlen, hget]
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem predOffset_add_lt {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (p : Fin v.count)
    {idx : ℕ} (h : idx < V ^ v.arity p) :
    predOffset v V p + idx < csBitLen v V := by
  have := predOffset_add_pow_le v V p
  omega

theorem csBitLen_zero_of_noNullary {L : Language.{0, 0}} (v : Vocabulary L)
    (hno : IsEmpty (L.Relations 0)) : csBitLen v 0 = 0 := by
  rw [csBitLen_eq_sum]
  apply List.sum_eq_zero
  intro x hx
  rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
  have har : v.arity q ≠ 0 := by
    intro h0
    have hr : L.Relations 0 := h0 ▸ (v.symbol q).2
    exact hno.false hr
  exact Nat.zero_pow (Nat.pos_of_ne_zero har)

theorem arity_pos_of_noNullary {L : Language.{0, 0}} (v : Vocabulary L)
    (hno : IsEmpty (L.Relations 0)) (p : Fin v.count) : 0 < v.arity p := by
  by_contra h0
  have hp0 : v.arity p = 0 := by omega
  exact hno.false (hp0 ▸ (v.symbol p).2)

theorem pos_of_lt_pow_arity {L : Language.{0, 0}} (v : Vocabulary L)
    (hno : IsEmpty (L.Relations 0)) (p : Fin v.count) {V idx : ℕ}
    (hidx : idx < V ^ v.arity p) : 0 < V := by
  by_contra h0
  have hv0 : V = 0 := by omega
  subst hv0
  have hpow : (0 : ℕ) ^ v.arity p = 0 := Nat.zero_pow (arity_pos_of_noNullary v hno p)
  omega

theorem exists_predOffset_of_lt_csBitLen {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    {d : ℕ} (hd : d < csBitLen v V) :
    ∃ (p : Fin v.count) (idx : ℕ), idx < V ^ v.arity p ∧ d = predOffset v V p + idx := by
  have haux : ∀ (k : ℕ) (hk : k ≤ v.count),
      d < (((List.finRange v.count).take k).map fun q => V ^ v.arity q).sum →
      ∃ (p : Fin v.count) (idx : ℕ),
        p.val < k ∧ idx < V ^ v.arity p ∧ d = predOffset v V p + idx := by
    intro k
    induction k with
    | zero => intro _ h; simp at h
    | succ k ih =>
      intro hk hlt
      have htake : (List.finRange v.count).take (k + 1) =
          (List.finRange v.count).take k ++ [⟨k, hk⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hlt
      by_cases hprev : d < (((List.finRange v.count).take k).map fun q => V ^ v.arity q).sum
      · obtain ⟨p, idx, hpk, hidx, rfl⟩ := ih (Nat.le_of_succ_le hk) hprev
        exact ⟨p, idx, Nat.lt_succ_of_lt hpk, hidx, rfl⟩
      · refine ⟨⟨k, hk⟩, d - (((List.finRange v.count).take k).map fun q => V ^ v.arity q).sum,
          Nat.lt_succ_self k, by omega, ?_⟩
        simp only [predOffset_eq_sum]
        omega
  rw [csBitLen_eq_sum] at hd
  have htakeAll : (List.finRange v.count).take v.count = List.finRange v.count := by simp
  obtain ⟨p, idx, _, hidx, hEq⟩ := haux v.count le_rfl (by simpa [htakeAll] using hd)
  exact ⟨p, idx, hidx, hEq⟩

/-- Decode a bit vector `bs` into a finite constraint system over `{0, ..., V - 1}`. -/
@[expose]
def csListOfBits {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool) :
    FinConstraintSystem L :=
  (List.finRange v.count).flatMap fun p =>
    let off := predOffset v V p
    let k := v.arity p
    (List.range (V ^ k)).flatMap fun idx =>
      if bs.getD (off + idx) false then
        let xs := decodeTuple V k idx
        [⟨k, (v.symbol p).2, fun j => xs.getD j.val 0⟩]
      else []

theorem csListOfBits_eq {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool) :
    csListOfBits v V bs =
      (List.finRange v.count).flatMap fun p =>
        (List.range (V ^ v.arity p)).flatMap fun idx =>
          if bs.getD (predOffset v V p + idx) false then
            [⟨v.arity p, (v.symbol p).2,
              fun j => (decodeTuple V (v.arity p) idx).getD j.val 0⟩]
          else [] :=
  rfl

private theorem list_sum_map_le_bitCodec {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem length_csListOfBits_le {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool) :
    (csListOfBits v V bs).length ≤ csBitLen v V := by
  unfold csListOfBits
  rw [csBitLen_eq_sum, List.length_flatMap]
  apply list_sum_map_le_bitCodec
  intro p _
  rw [List.length_flatMap]
  have h1 := list_sum_map_le_bitCodec (List.range (V ^ v.arity p))
    (fun idx => (if bs.getD (predOffset v V p + idx) false = true then
      [(⟨v.arity p, (v.symbol p).2,
        fun j => (decodeTuple V (v.arity p) idx).getD j.val 0⟩ : Constraint L ℕ)] else []).length)
    (fun _ => 1) (fun _ _ => by split_ifs <;> simp)
  simpa [List.map_const', List.sum_replicate] using h1

theorem mem_csListOfBits_iff {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool)
    {c : Constraint L ℕ} :
    c ∈ csListOfBits v V bs ↔
      ∃ (p : Fin v.count) (idx : ℕ), idx < V ^ v.arity p ∧
        bs.getD (predOffset v V p + idx) false = true ∧
        c = ⟨v.arity p, (v.symbol p).2,
          fun j => (decodeTuple V (v.arity p) idx).getD j.val 0⟩ := by
  unfold csListOfBits
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_range]
  constructor
  · rintro ⟨p, idx, hidx, hmem⟩
    split_ifs at hmem with hbit
    · simp only [List.mem_singleton] at hmem
      exact ⟨p, idx, hidx, hbit, hmem⟩
    · simp at hmem
  · rintro ⟨p, idx, hidx, hbit, rfl⟩
    exact ⟨p, idx, hidx, by simp only [hbit, ↓reduceIte, List.mem_singleton]⟩

theorem mem_csListOfBits_of_lt {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool)
    (p : Fin v.count) (args : Fin (v.arity p) → ℕ) (hlt : ∀ j, args j < V) :
    ⟨v.arity p, (v.symbol p).2, args⟩ ∈ csListOfBits v V bs ↔
      bs.getD (predOffset v V p + encodeTuple V (List.ofFn args)) false = true := by
  rw [mem_csListOfBits_iff]
  have hltL : ∀ x ∈ List.ofFn args, x < V := by
    intro x hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨j, rfl⟩
    exact hlt j
  have hcode_lt : encodeTuple V (List.ofFn args) < V ^ v.arity p := by
    simpa only [List.length_ofFn] using encodeTuple_lt (List.ofFn args) hltL
  have hdec : decodeTuple V (v.arity p) (encodeTuple V (List.ofFn args)) = List.ofFn args := by
    simpa only [List.length_ofFn] using decodeTuple_encodeTuple (List.ofFn args) hltL
  constructor
  · rintro ⟨q, idx, hidx, hbit, hEq⟩
    rcases Constraint.mk.inj hEq with ⟨h1, h2, h3⟩
    have hsym : v.symbol p = v.symbol q := Sigma.ext h1 h2
    have hpq : p = q := v.symbol.injective hsym
    subst hpq
    have hargs : args = fun j => (decodeTuple V (v.arity p) idx).getD j.val 0 := eq_of_heq h3
    have hlist : List.ofFn args = decodeTuple V (v.arity p) idx := by
      rw [hargs, ofFn_getD_decodeTuple]
    have hidxEq : encodeTuple V (List.ofFn args) = idx := by
      rw [hlist, encodeTuple_decodeTuple hidx]
    rwa [hidxEq]
  · intro hbit
    refine ⟨p, encodeTuple V (List.ofFn args), hcode_lt, hbit, ?_⟩
    congr 1
    funext j
    rw [hdec, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp

theorem var_lt_of_mem_csListOfBits {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (bs : List Bool) {u : ℕ} (hu : u ∈ (csListOfBits v V bs).toSet.vars) : u < V := by
  rw [ConstraintSystem.mem_vars_iff] at hu
  rcases hu with ⟨c, hc, j, rfl⟩
  rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff] at hc
  rcases hc with ⟨p, idx, hidx, _, rfl⟩
  have hV : 0 < V := by
    by_contra h0
    have hv0 : V = 0 := by omega
    subst hv0
    cases hne : v.arity p with
    | zero => have hj : j.val < v.arity p := j.isLt; omega
    | succ k => simp [hne] at hidx
  have hmem : (decodeTuple V (v.arity p) idx).getD j.val 0 ∈ decodeTuple V (v.arity p) idx := by
    have hj : j.val < (decodeTuple V (v.arity p) idx).length := by simp [length_decodeTuple]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  exact mem_decodeTuple_lt hV hmem

/-- Noncomputable canonical bit-vector encoding of a constraint system over `{0, ..., V - 1}`. -/
noncomputable def csBitsOfSet {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (cs : ConstraintSystem L ℕ) : List Bool :=
  (List.finRange v.count).flatMap fun p =>
    (List.range (V ^ v.arity p)).map fun idx =>
      @decide (⟨v.arity p, (v.symbol p).2,
        fun j => (decodeTuple V (v.arity p) idx).getD j.val 0⟩ ∈ cs) (Classical.propDecidable _)

theorem length_csBitsOfSet {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (cs : ConstraintSystem L ℕ) :
    (csBitsOfSet v V cs).length = csBitLen v V := by
  rw [csBitsOfSet, csBitLen_eq_sum, List.length_flatMap]
  congr 1
  simp

theorem getD_csBitsOfSet {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (cs : ConstraintSystem L ℕ) (p : Fin v.count) {idx : ℕ} (hidx : idx < V ^ v.arity p) :
    (csBitsOfSet v V cs).getD (predOffset v V p + idx) false =
      @decide (⟨v.arity p, (v.symbol p).2,
        fun j => (decodeTuple V (v.arity p) idx).getD j.val 0⟩ ∈ cs)
        (Classical.propDecidable _) := by
  let f : Fin v.count → List Bool := fun q =>
    (List.range (V ^ v.arity q)).map fun i =>
      @decide (⟨v.arity q, (v.symbol q).2,
        fun j => (decodeTuple V (v.arity q) i).getD j.val 0⟩ ∈ cs) (Classical.propDecidable _)
  have hsplit : List.finRange v.count =
      (List.finRange v.count).take p.val ++ p :: (List.finRange v.count).drop (p.val + 1) := by
    have hlen : p.val < (List.finRange v.count).length := by simp
    have hget : (List.finRange v.count)[p.val] = p := by simp
    conv_lhs => rw [← List.take_append_drop p.val (List.finRange v.count)]
    congr 1
    rw [List.drop_eq_getElem_cons hlen, hget]
  have hpref : (((List.finRange v.count).take p.val).flatMap f).length = predOffset v V p := by
    rw [predOffset_eq_sum, List.length_flatMap]
    congr 1
    simp [f]
  have hflat : csBitsOfSet v V cs =
      ((List.finRange v.count).take p.val).flatMap f ++
        (f p ++ ((List.finRange v.count).drop (p.val + 1)).flatMap f) := by
    unfold csBitsOfSet
    conv_lhs => rw [hsplit]
    simp [f]
  rw [hflat, List.getD_eq_getElem?_getD, ← hpref, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  have hfp : idx < (f p).length := by simp [f, hidx]
  rw [List.getElem?_append_left hfp, List.getElem?_eq_getElem hfp]
  simp [f]

private theorem cast_rel_heq {L : Language.{0, 0}} {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (P : L.Relations k₁) : HEq (h ▸ P : L.Relations k₂) P := by
  subst h
  rfl

private theorem constraint_mk_eq {L : Language.{0, 0}} {V : Type*}
    {k₁ k₂ : ℕ} {P₁ : L.Relations k₁} {P₂ : L.Relations k₂}
    {a₁ : Fin k₁ → V} {a₂ : Fin k₂ → V}
    (hk : k₁ = k₂) (hP : HEq P₁ P₂) (hA : ∀ j : Fin k₁, a₁ j = a₂ (Fin.cast hk j)) :
    (⟨k₁, P₁, a₁⟩ : Constraint L V) = ⟨k₂, P₂, a₂⟩ := by
  subst hk
  simp only [heq_eq_eq] at hP
  subst hP
  congr 1
  funext j
  exact hA j

theorem csListOfBits_csBitsOfSet {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (cs : ConstraintSystem L ℕ) (hbound : ∀ c ∈ cs, ∀ j, c.args j < V) :
    (csListOfBits v V (csBitsOfSet v V cs)).toSet = cs := by
  classical
  ext c
  rw [FinConstraintSystem.mem_toSet]
  constructor
  · intro hc
    rw [mem_csListOfBits_iff] at hc
    rcases hc with ⟨p, idx, hidx, hbit, rfl⟩
    rw [getD_csBitsOfSet v V cs p hidx] at hbit
    exact of_decide_eq_true hbit
  · intro hc
    rcases c with ⟨k, P, args⟩
    let p : Fin v.count := v.symbol.symm ⟨k, P⟩
    have hsym : v.symbol p = ⟨k, P⟩ := v.symbol.apply_symm_apply ⟨k, P⟩
    have hargs : ∀ j, args j < V := hbound ⟨k, P, args⟩ hc
    have hltL : ∀ x ∈ List.ofFn args, x < V := by
      intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨j, rfl⟩
      exact hargs j
    have hk : v.arity p = k := congrArg Sigma.fst hsym
    have hidx : encodeTuple V (List.ofFn args) < V ^ v.arity p := by
      rw [hk]
      simpa only [List.length_ofFn] using encodeTuple_lt (List.ofFn args) hltL
    have hcEq : (⟨v.arity p, (v.symbol p).2,
        fun j => (decodeTuple V (v.arity p) (encodeTuple V (List.ofFn args))).getD j.val 0⟩ :
        Constraint L ℕ) = ⟨k, P, args⟩ := by
      refine constraint_mk_eq hk (Sigma.ext_iff.mp hsym).2 fun j => ?_
      have hdec : decodeTuple V (v.arity p) (encodeTuple V (List.ofFn args)) = List.ofFn args := by
        rw [hk]
        simpa only [List.length_ofFn] using decodeTuple_encodeTuple (List.ofFn args) hltL
      rw [hdec, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have hj : j.val < k := by rw [← hk]; exact j.isLt
      simp [hj]
      rfl
    rw [mem_csListOfBits_iff]
    refine ⟨p, encodeTuple V (List.ofFn args), hidx, ?_, hcEq.symm⟩
    rw [getD_csBitsOfSet v V cs p hidx, hcEq]
    exact decide_eq_true hc

/-- Check whether variable `u` occurs in the constraint system encoded by `bs`. -/
@[expose]
def varInCSBits {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool) (u : ℕ) : Bool :=
  (List.finRange v.count).any fun p =>
    let off := predOffset v V p
    let k := v.arity p
    (List.range (V ^ k)).any fun idx =>
      bs.getD (off + idx) false && (decodeTuple V k idx).any (· == u)

theorem varInCSBits_eq {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool) (u : ℕ) :
    varInCSBits v V bs u =
      (List.finRange v.count).any fun p =>
        (List.range (V ^ v.arity p)).any fun idx =>
          bs.getD (predOffset v V p + idx) false && (decodeTuple V (v.arity p) idx).any (· == u) :=
  rfl

theorem varInCSBits_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool)
    (u : ℕ) :
    varInCSBits v V bs u = true ↔ u ∈ (csListOfBits v V bs).toSet.vars := by
  unfold varInCSBits
  simp only [List.any_eq_true, List.mem_finRange, true_and, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, ConstraintSystem.mem_vars_iff, FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
  constructor
  · rintro ⟨p, idx, hidx, hbit, x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hj' : j < v.arity p := by rwa [length_decodeTuple] at hj
    refine ⟨_, ⟨p, idx, hidx, hbit, rfl⟩, ⟨j, hj'⟩, ?_⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  · rintro ⟨c, ⟨p, idx, hidx, hbit, rfl⟩, j, rfl⟩
    have hj : j.val < (decodeTuple V (v.arity p) idx).length := by simp [length_decodeTuple]
    refine ⟨p, idx, hidx, hbit, (decodeTuple V (v.arity p) idx).getD j.val 0, ?_, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj

/-- Check completeness (`ConstraintSystem.IsComplete`) of the constraint system encoded by `bs`. -/
@[expose]
def checkCSComplete {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool) : Bool :=
  (List.finRange v.count).all fun p₀ =>
    let k := v.arity p₀
    let sameK := (List.finRange v.count).filter fun q => v.arity q == k
    (List.range (V ^ k)).all fun idx =>
      if (decodeTuple V k idx).all (varInCSBits v V bs) then
        sameK.countP (fun q => bs.getD (predOffset v V q + idx) false) == 1
      else true

theorem checkCSComplete_eq {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ) (bs : List Bool) :
    checkCSComplete v V bs =
      (List.finRange v.count).all fun p₀ =>
        let k := v.arity p₀
        let sameK := (List.finRange v.count).filter fun q => v.arity q == k
        (List.range (V ^ k)).all fun idx =>
          if (decodeTuple V k idx).all (varInCSBits v V bs) then
            sameK.countP (fun q => bs.getD (predOffset v V q + idx) false) == 1
          else true :=
  rfl

private theorem countP_eq_one_iff_existsUnique {α : Type*} {l : List α} (hnd : l.Nodup)
    (p : α → Bool) :
    l.countP p = 1 ↔ ∃! x, x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨ha, hnd'⟩
    simp only [List.countP_cons]
    cases hpa : p a with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih hnd']
      constructor
      · rintro ⟨x, ⟨hx, hpx⟩, huniq⟩
        refine ⟨x, ⟨List.mem_cons_of_mem a hx, hpx⟩, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy.1 with rfl | hyl
        · simp [hpa] at hy
        · exact huniq y ⟨hyl, hy.2⟩
      · rintro ⟨x, ⟨hx, hpx⟩, huniq⟩
        rcases List.mem_cons.mp hx with rfl | hxl
        · simp [hpa] at hpx
        · exact ⟨x, ⟨hxl, hpx⟩, fun y hy => huniq y ⟨List.mem_cons_of_mem a hy.1, hy.2⟩⟩
    | true =>
      simp only [↓reduceIte, Nat.add_eq_right, List.countP_eq_zero]
      constructor
      · intro h0
        refine ⟨a, ⟨List.mem_cons_self, hpa⟩, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy.1 with rfl | hyl
        · rfl
        · exact False.elim (h0 y hyl hy.2)
      · rintro ⟨x, ⟨hx, hpx⟩, huniq⟩ y hyl hpy
        have hxa : a = x := huniq a ⟨List.mem_cons_self, hpa⟩
        have hya : y = x := huniq y ⟨List.mem_cons_of_mem a hyl, hpy⟩
        exact ha (hya.trans hxa.symm ▸ hyl)

theorem checkCSComplete_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L) (V : ℕ)
    (bs : List Bool) :
    checkCSComplete v V bs = true ↔ (csListOfBits v V bs).toSet.IsComplete := by
  unfold checkCSComplete
  rw [ConstraintSystem.isComplete_iff]
  simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, List.mem_range]
  constructor
  · intro h k
    by_cases hne : Nonempty (L.Relations k)
    · right
      obtain ⟨P₀⟩ := hne
      let p₀ : Fin v.count := v.symbol.symm ⟨k, P₀⟩
      have hp₀ : v.arity p₀ = k := congrArg Sigma.fst (v.symbol.apply_symm_apply ⟨k, P₀⟩)
      intro args hvars
      have hlt : ∀ j, args j < V := fun j => var_lt_of_mem_csListOfBits v V bs (hvars j)
      have hltL : ∀ x ∈ List.ofFn args, x < V := by
        intro x hx
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨j, rfl⟩
        exact hlt j
      let idx := encodeTuple V (List.ofFn args)
      have hidx : idx < V ^ v.arity p₀ := by
        rw [hp₀]
        simpa only [List.length_ofFn] using encodeTuple_lt (List.ofFn args) hltL
      have hdec : decodeTuple V (v.arity p₀) idx = List.ofFn args := by
        rw [hp₀]
        simpa only [List.length_ofFn] using decodeTuple_encodeTuple (List.ofFn args) hltL
      have hall : ∀ u ∈ decodeTuple V (v.arity p₀) idx, varInCSBits v V bs u = true := by
        rw [hdec]
        intro u hu
        rw [List.mem_ofFn] at hu
        rcases hu with ⟨j, rfl⟩
        exact (varInCSBits_eq_true_iff v V bs (args j)).mpr (hvars j)
      have hcnt : ((List.finRange v.count).filter fun q => v.arity q == v.arity p₀).countP
          (fun q => bs.getD (predOffset v V q + idx) false) = 1 := by
        have h0 := h p₀ idx hidx
        split_ifs at h0
        exact beq_iff_eq.mp h0
      have hnd : ((List.finRange v.count).filter fun q => v.arity q == v.arity p₀).Nodup :=
        (List.nodup_finRange v.count).filter _
      obtain ⟨q, ⟨hqmem, hqbit⟩, hquniq⟩ := (countP_eq_one_iff_existsUnique hnd _).mp hcnt
      simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hqmem
      have hqk : v.arity q = k := hqmem.trans hp₀
      let P : L.Relations k := hqk ▸ (v.symbol q).2
      have hPmem : ⟨k, P, args⟩ ∈ (csListOfBits v V bs).toSet := by
        rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
        refine ⟨q, idx, by rwa [hqmem], hqbit, ?_⟩
        refine constraint_mk_eq hqk.symm (cast_rel_heq hqk (v.symbol q).2) fun j => ?_
        have hdec_q : decodeTuple V (v.arity q) idx = List.ofFn args := by
          rw [hqmem, hdec]
        rw [hdec_q, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        have hj : j.val < k := j.isLt
        simp [hj]
      refine ⟨P, hPmem, fun P' hP' => ?_⟩
      dsimp only at hP'
      let q' : Fin v.count := v.symbol.symm ⟨k, P'⟩
      have hq'sym : v.symbol q' = ⟨k, P'⟩ := v.symbol.apply_symm_apply ⟨k, P'⟩
      have hq'k : v.arity q' = k := congrArg Sigma.fst hq'sym
      have hq'bit : bs.getD (predOffset v V q' + idx) false = true := by
        rw [FinConstraintSystem.mem_toSet] at hP'
        have hcast : ⟨v.arity q', (v.symbol q').2, fun j => args (Fin.cast hq'k j)⟩ ∈
            csListOfBits v V bs := by
          have hcEq : (⟨v.arity q', (v.symbol q').2, fun j => args (Fin.cast hq'k j)⟩ :
              Constraint L ℕ) = ⟨k, P', args⟩ :=
            constraint_mk_eq hq'k (Sigma.ext_iff.mp hq'sym).2 (fun _ => rfl)
          rwa [hcEq]
        have hiff := (mem_csListOfBits_of_lt v V bs q' (fun j => args (Fin.cast hq'k j))
          (fun j => hlt _)).mp hcast
        have hfn : List.ofFn (fun j => args (Fin.cast hq'k j)) = List.ofFn args := by
          apply List.ext_getElem (by simp [hq'k])
          intro i hi1 hi2
          simp
        simpa only [hfn] using hiff
      have hqq' : q' = q := hquniq q' ⟨by simp [hq'k, hp₀], hq'bit⟩
      subst hqq'
      have hheq1 : HEq P' (v.symbol q').2 := (Sigma.ext_iff.mp hq'sym.symm).2
      have hheq2 : HEq (v.symbol q').2 P := (cast_rel_heq hqk (v.symbol q').2).symm
      exact eq_of_heq (hheq1.trans hheq2)
    · exact Or.inl ⟨fun P => hne ⟨P⟩⟩
  · intro hcomp p₀ idx hidx
    split_ifs with hall
    · rw [beq_iff_eq]
      have hnd : ((List.finRange v.count).filter fun q => v.arity q == v.arity p₀).Nodup :=
        (List.nodup_finRange v.count).filter _
      rw [countP_eq_one_iff_existsUnique hnd]
      set k := v.arity p₀ with hk_def
      let args : Fin k → ℕ := fun j => (decodeTuple V k idx).getD j.val 0
      have hvars : ∀ j : Fin k, args j ∈ (csListOfBits v V bs).toSet.vars := by
        intro j
        rw [← varInCSBits_eq_true_iff]
        have hj : j.val < (decodeTuple V k idx).length := by simp [length_decodeTuple]
        apply hall
        simp only [args, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      rcases hcomp k with hemp | huniq
      · exact False.elim (hemp.false (hk_def ▸ (v.symbol p₀).2))
      · obtain ⟨P, hP, hPuniq⟩ := huniq args hvars
        let q : Fin v.count := v.symbol.symm ⟨k, P⟩
        have hqsym : v.symbol q = ⟨k, P⟩ := v.symbol.apply_symm_apply ⟨k, P⟩
        have hqk : v.arity q = k := by
          dsimp only [Vocabulary.arity]
          rw [hqsym]
        have hlt : ∀ j, args j < V := fun j => var_lt_of_mem_csListOfBits v V bs (hvars j)
        have hcode : encodeTuple V (List.ofFn args) = idx := by
          simp only [args, ofFn_getD_decodeTuple]
          exact encodeTuple_decodeTuple hidx
        have hqbit : bs.getD (predOffset v V q + idx) false = true := by
          rw [FinConstraintSystem.mem_toSet] at hP
          have hcast : ⟨v.arity q, (v.symbol q).2, fun j => args (Fin.cast hqk j)⟩ ∈
              csListOfBits v V bs := by
            have hcEq : (⟨v.arity q, (v.symbol q).2, fun j => args (Fin.cast hqk j)⟩ :
                Constraint L ℕ) = ⟨k, P, args⟩ :=
              constraint_mk_eq hqk (Sigma.ext_iff.mp hqsym).2 (fun _ => rfl)
            rwa [hcEq]
          have hiff := (mem_csListOfBits_of_lt v V bs q (fun j => args (Fin.cast hqk j))
            (fun j => hlt _)).mp hcast
          have hfn : List.ofFn (fun j => args (Fin.cast hqk j)) = List.ofFn args := by
            apply List.ext_getElem (by simp [hqk])
            intro i hi1 hi2
            simp
          simpa only [hfn, hcode] using hiff
        refine ⟨q, ⟨by simp [hqk], hqbit⟩, fun q' ⟨hq'm, hq'b⟩ => ?_⟩
        simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq] at hq'm
        have hq'k : v.arity q' = k := hq'm.trans hk_def.symm
        let P' : L.Relations k := hq'k ▸ (v.symbol q').2
        have hP' : ⟨k, P', args⟩ ∈ (csListOfBits v V bs).toSet := by
          rw [FinConstraintSystem.mem_toSet, mem_csListOfBits_iff]
          refine ⟨q', idx, by rwa [hq'm], hq'b, ?_⟩
          refine constraint_mk_eq hq'k.symm (cast_rel_heq hq'k (v.symbol q').2) fun j => ?_
          simp only [args, hq'k, Fin.val_cast]
        have hPP' : P' = P := hPuniq P' hP'
        apply v.symbol.injective
        rw [hqsym]
        exact Sigma.ext hq'k ((cast_rel_heq hq'k (v.symbol q').2).symm.trans (heq_of_eq hPP'))
    · rfl

/-! ### Ontology Integer-Indexed Summary Table (`OntTable`) -/

/-- Integer-indexed summary table of a normalized ontology `O`, storing all lengths and index
relations needed by the bit-vector type elimination algorithm. -/
@[ext]
structure OntTable : Type where
  /-- Size $|\mathcal{M}|$ of the deduplicated closure. -/
  m : ℕ
  /-- Size $|\mathsf{N_R}(\mathcal{O})|$ of the deduplicated role list. -/
  nR : ℕ
  /-- Size $|\mathsf{N_F}(\mathcal{O})|$ of the deduplicated feature list. -/
  nF : ℕ
  /-- Size $|\mathsf{N_I}(\mathcal{A})|$ of the deduplicated individual list. -/
  nI : ℕ
  /-- Successor bound $n_{\mathcal{O}}$. -/
  n : ℕ
  /-- Index of $\top$ in `ontClosureRPN` (or `m` if absent). -/
  topIdx : ℕ
  /-- Pairs `(idxD, idxNegD)` for every $\neg D \in \mathcal{M}$. -/
  negPairs : List (ℕ × ℕ)
  /-- Triples `(idxAnd, idxC₁, idxC₂)` for every $C_1 \sqcap C_2 \in \mathcal{M}$. -/
  andIdxs : List (ℕ × ℕ × ℕ)
  /-- Pairs `(idxLhs, idxRhs)` for every GCI $C \sqsubseteq D \in \mathcal{T}$. -/
  gciIdxs : List (ℕ × ℕ)
  /-- Triples `(idxEx, idxR, idxC)` for every $\exists r.C \in \mathcal{M}$. -/
  exIdxs : List (ℕ × ℕ × ℕ)
  /-- Entries `(idxCD, pIdx, pathSpecs)` for every $\exists p_1,\dots,p_k.P \in \mathcal{M}$,
  where each path spec is `(false, 0, fIdx)` for $f$ or `(true, rIdx, fIdx)` for $rf$. -/
  cdIdxs : List (ℕ × ℕ × List (Bool × ℕ × ℕ))
  /-- Pairs `(idxC, idxA)` for every concept assertion $C(a) \in \mathcal{A}$. -/
  aboxConceptIdxs : List (ℕ × ℕ)
  /-- Triples `(idxR, idxA, idxB)` for every role assertion $r(a, b) \in \mathcal{A}$. -/
  aboxRoleIdxs : List (ℕ × ℕ × ℕ)

/-- Build the integer-indexed `OntTable` of an ontology `O` with respect to vocabulary `v`. -/
@[expose]
def mkOntTable {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) : OntTable :=
  let cl := ontClosureRPN v O
  let roles := ontRoles v O
  let feats := ontFeats v O
  let inds := ontInds O
  let predVals := (List.finRange v.count).map Fin.val
  { m := cl.length
    nR := roles.length
    nF := feats.length
    nI := inds.length
    n := ontNO v O
    topIdx := idxOfByEq cl [.top]
    negPairs := cl.zipIdx.flatMap fun p =>
      let idxNeg := idxOfByEq cl (p.1 ++ [.neg])
      if idxNeg < cl.length then [(p.2, idxNeg)] else []
    andIdxs := (ontAndTriples v O).map fun t =>
      (idxOfByEq cl t.1, idxOfByEq cl t.2.1, idxOfByEq cl t.2.2)
    gciIdxs := O.tbox.map fun g =>
      (idxOfByEq cl (g.lhs.toRPN v), idxOfByEq cl (g.rhs.toRPN v))
    exIdxs := (ontExTriples v O).map fun t =>
      (idxOfByEq cl t.1, idxOfByEq roles t.2.1, idxOfByEq cl t.2.2)
    cdIdxs := (ontCDEntries v O).map fun e =>
      (idxOfByEq cl e.1, idxOfByEq predVals e.2.1,
        e.2.2.map fun fp => match fp with
          | .feat f => (false, 0, idxOfByEq feats f)
          | .roleFeat r f => (true, idxOfByEq roles r, idxOfByEq feats f))
    aboxConceptIdxs := O.abox.flatMap fun α => match α with
      | .concept C a => [(idxOfByEq cl (C.toRPN v), idxOfByEq inds a)]
      | .role _ _ _ => []
    aboxRoleIdxs := O.abox.flatMap fun α => match α with
      | .concept _ _ => []
      | .role r a b => [(idxOfByEq roles r, idxOfByEq inds a, idxOfByEq inds b)] }

theorem mkOntTable_m {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).m = (ontClosureRPN v O).length := by rfl

theorem mkOntTable_nR {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).nR = (ontRoles v O).length := by rfl

theorem mkOntTable_nF {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).nF = (ontFeats v O).length := by rfl

theorem mkOntTable_nI {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).nI = (ontInds O).length := by rfl

theorem mkOntTable_n {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).n = O.nO v :=
  ontNO_eq v O

theorem mkOntTable_cdIdxs {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).cdIdxs =
      (ontCDEntries v O).map fun e =>
        (idxOfByEq (ontClosureRPN v O) e.1,
          idxOfByEq ((List.finRange v.count).map Fin.val) e.2.1,
          e.2.2.map fun fp => match fp with
            | .feat f => (false, 0, idxOfByEq (ontFeats v O) f)
            | .roleFeat r f =>
                (true, idxOfByEq (ontRoles v O) r, idxOfByEq (ontFeats v O) f)) :=
  rfl

theorem mkOntTable_aboxConceptIdxs {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).aboxConceptIdxs =
      O.abox.flatMap fun α => match α with
        | .concept C a => [(idxOfByEq (ontClosureRPN v O) (C.toRPN v), idxOfByEq (ontInds O) a)]
        | .role _ _ _ => [] :=
  rfl

theorem mkOntTable_aboxRoleIdxs {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) :
    (mkOntTable v O).aboxRoleIdxs =
      O.abox.flatMap fun α => match α with
        | .concept _ _ => []
        | .role r a b =>
            [(idxOfByEq (ontRoles v O) r, idxOfByEq (ontInds O) a, idxOfByEq (ontInds O) b)] :=
  rfl

theorem idxOfByEq_predVals {L : Language.{0, 0}} (v : Vocabulary L) {k : ℕ} (hk : k < v.count) :
    idxOfByEq ((List.finRange v.count).map Fin.val) k = k := by
  have hmem : k ∈ (List.finRange v.count).map Fin.val :=
    List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩
  have hget := (idxOfByEq_spec hmem).2
  simp only [List.getElem_map, List.getElem_finRange] at hget
  exact hget

theorem idxOfByEq_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup)
    {i : ℕ} (hi : i < l.length) : idxOfByEq l l[i] = i :=
  idxOfByEq_of_nodup_getElem hnd hi

/-- Number of local concrete variables $V_\ell = |\mathsf{N_F}(\mathcal{O})| \cdot (n + 1)$. -/
@[expose]
def localVarCount (T : OntTable) : ℕ :=
  T.nF * (T.n + 1)

/-- Number of ABox concrete variables $V_{\mathcal{A}} = |\mathsf{N_I}(\mathcal{A})| \cdot
V_\ell$. -/
@[expose]
def aboxVarCount (T : OntTable) : ℕ :=
  T.nI * localVarCount T

/-- Total bit length of an augmented type bit vector. -/
@[expose]
def augBitLen {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) : ℕ :=
  (T.n + 1) * T.m + T.nR * T.n + csBitLen v (localVarCount T)

/-- Total bit length of an ABox type bit vector. -/
@[expose]
def aboxBitLen {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) : ℕ :=
  T.nI * augBitLen v T + T.nR * (T.nI * T.nI) + csBitLen v (aboxVarCount T)

theorem localVarCount_eq (T : OntTable) : localVarCount T = T.nF * (T.n + 1) := rfl

theorem aboxVarCount_eq (T : OntTable) : aboxVarCount T = T.nI * localVarCount T := rfl

theorem augBitLen_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) :
    augBitLen v T = (T.n + 1) * T.m + T.nR * T.n + csBitLen v (localVarCount T) := rfl

theorem aboxBitLen_eq {L : Language.{0, 0}} (v : Vocabulary L) (T : OntTable) :
    aboxBitLen v T =
      T.nI * augBitLen v T + T.nR * (T.nI * T.nI) + csBitLen v (aboxVarCount T) := rfl

/-! ### Bit-Vector Decoding and Encoding of Types, Augmented Types, and ABox Types -/

/-- Decode a type $t \subseteq \mathcal{M}$ from slice `[off, off + m)` of bit vector `bs`. -/
@[expose]
def decodeType {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (bs : List Bool) (off : ℕ) : Set (Concept L) :=
  {C | C ∈ O.closureM ∧ bs.getD (off + idxOfByEq (ontClosureRPN v O) (C.toRPN v)) false = true}

theorem mem_decodeType_iff {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (bs : List Bool) (off : ℕ) {C : Concept L} :
    C ∈ decodeType v O bs off ↔
      C ∈ O.closureM ∧ bs.getD (off + idxOfByEq (ontClosureRPN v O) (C.toRPN v)) false = true :=
  Iff.rfl

/-- Encode a type `t` as a length-`m` bit vector over `ontClosureRPN v O`. -/
noncomputable def encodeType {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (t : Set (Concept L)) : List Bool :=
  (ontClosureRPN v O).map fun r =>
    @decide (∃ C ∈ t, C.toRPN v = r) (Classical.propDecidable _)

theorem length_encodeType {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (t : Set (Concept L)) :
    (encodeType v O t).length = (ontClosureRPN v O).length := by
  simp [encodeType]

theorem getD_encodeType {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {t : Set (Concept L)} (_hsub : t ⊆ O.closureM) {C : Concept L} (hC : C ∈ O.closureM) :
    (encodeType v O t).getD (idxOfByEq (ontClosureRPN v O) (C.toRPN v)) false =
      @decide (C ∈ t) (Classical.propDecidable _) := by
  classical
  have hmem : C.toRPN v ∈ ontClosureRPN v O := (mem_ontClosureRPN_iff v).mpr ⟨C, hC, rfl⟩
  obtain ⟨hlt, hget⟩ := idxOfByEq_spec hmem
  have hlen : idxOfByEq (ontClosureRPN v O) (C.toRPN v) < (encodeType v O t).length := by
    simpa [length_encodeType] using hlt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [encodeType, List.getElem_map, hget]
  by_cases hCt : C ∈ t
  · have hex : ∃ D ∈ t, D.toRPN v = C.toRPN v := ⟨C, hCt, rfl⟩
    simp [hCt, hex]
  · have hno : ¬∃ D ∈ t, D.toRPN v = C.toRPN v := by
      rintro ⟨D, hDt, hEq⟩
      exact hCt (Concept.toRPN_injective v hEq ▸ hDt)
    simp [hCt, hno]

/-- Check `IsType` on slice `[off, off + T.m)` of bit vector `bs`. -/
@[expose]
def checkTypeBits (T : OntTable) (bs : List Bool) (off : ℕ) : Bool :=
  (if T.topIdx < T.m then bs.getD (off + T.topIdx) false else true) &&
  T.negPairs.all (fun p => bs.getD (off + p.1) false != bs.getD (off + p.2) false) &&
  T.andIdxs.all (fun t =>
    bs.getD (off + t.1) false == (bs.getD (off + t.2.1) false && bs.getD (off + t.2.2) false)) &&
  T.gciIdxs.all (fun g => !bs.getD (off + g.1) false || bs.getD (off + g.2) false)

theorem checkTypeBits_eq (T : OntTable) (bs : List Bool) (off : ℕ) :
    checkTypeBits T bs off =
      ((if T.topIdx < T.m then bs.getD (off + T.topIdx) false else true) &&
        T.negPairs.all (fun p => bs.getD (off + p.1) false != bs.getD (off + p.2) false) &&
        T.andIdxs.all (fun t =>
          bs.getD (off + t.1) false ==
            (bs.getD (off + t.2.1) false && bs.getD (off + t.2.2) false)) &&
        T.gciIdxs.all (fun g => !bs.getD (off + g.1) false || bs.getD (off + g.2) false)) :=
  rfl

theorem checkTypeBits_eq_true_iff {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (bs : List Bool) (off : ℕ) :
    checkTypeBits (mkOntTable v O) bs off = true ↔ IsType O (decodeType v O bs off) := by
  let cl := ontClosureRPN v O
  have hnd : cl.Nodup := nodup_ontClosureRPN v O
  unfold checkTypeBits
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨htop, hneg⟩, hand⟩, hgci⟩
    refine ⟨fun _ h => h.1, fun g hg hlhs => ?_, fun htopM => ?_, fun D hnegM => ?_,
      fun D₁ D₂ handM => ?_⟩
    · have hrhsM : g.rhs ∈ O.closureM :=
        Ontology.mem_closureM_iff.mpr (Or.inl (O.rhs_mem_subconcepts_of_tbox hg))
      have hmem : (idxOfByEq cl (g.lhs.toRPN v), idxOfByEq cl (g.rhs.toRPN v)) ∈
          (mkOntTable v O).gciIdxs :=
        List.mem_map.mpr ⟨g, hg, rfl⟩
      rcases hgci _ hmem with hf | ht
      · exact False.elim (by
          have h1 : bs.getD (off + idxOfByEq cl (g.lhs.toRPN v)) false = true := hlhs.2
          rw [hf] at h1
          exact Bool.false_ne_true h1)
      · exact ⟨hrhsM, ht⟩
    · have hmem : [ConceptToken.top] ∈ cl :=
        (mem_ontClosureRPN_iff v).mpr ⟨.top, htopM, Concept.toRPN_top v⟩
      have hlt : idxOfByEq cl [.top] < cl.length := idxOfByEq_lt_of_mem hmem
      have htop' : bs.getD (off + idxOfByEq cl [.top]) false = true := by
        simpa [mkOntTable, cl, hlt] using htop
      exact ⟨htopM, by simpa [Concept.toRPN_top] using htop'⟩
    · have hDM : D ∈ O.closureM := O.mem_closureM_of_neg hnegM
      have hDmem : D.toRPN v ∈ cl := (mem_ontClosureRPN_iff v).mpr ⟨D, hDM, rfl⟩
      have hNmem : (Concept.neg D).toRPN v ∈ cl :=
        (mem_ontClosureRPN_iff v).mpr ⟨.neg D, hnegM, rfl⟩
      obtain ⟨hDlt, hDget⟩ := idxOfByEq_spec hDmem
      have hNlt := idxOfByEq_lt_of_mem hNmem
      have hpair : (idxOfByEq cl (D.toRPN v), idxOfByEq cl ((Concept.neg D).toRPN v)) ∈
          (mkOntTable v O).negPairs := by
        simp only [mkOntTable, List.mem_flatMap]
        refine ⟨(D.toRPN v, idxOfByEq cl (D.toRPN v)), ?_, ?_⟩
        · rw [List.mem_zipIdx_iff_getElem?]
          rw [List.getElem?_eq_getElem hDlt, hDget]
        · simp only [← Concept.toRPN_neg, cl, hNlt, ↓reduceIte]
          exact List.mem_singleton_self _
      have hne : bs.getD (off + idxOfByEq (ontClosureRPN v O) (D.toRPN v)) false ≠
          bs.getD (off + idxOfByEq (ontClosureRPN v O) ((Concept.neg D).toRPN v)) false :=
        hneg _ hpair
      simp only [mem_decodeType_iff, hDM, hnegM, true_and]
      cases h1 : bs.getD (off + idxOfByEq (ontClosureRPN v O) (D.toRPN v)) false <;>
        cases h2 : bs.getD (off + idxOfByEq (ontClosureRPN v O) ((Concept.neg D).toRPN v)) false <;>
        simp_all
    · have h1M : D₁ ∈ O.closureM := O.mem_closureM_of_and_left handM
      have h2M : D₂ ∈ O.closureM := O.mem_closureM_of_and_right handM
      have htr : ((D₁.and D₂).toRPN v, D₁.toRPN v, D₂.toRPN v) ∈ ontAndTriples v O :=
        (mem_ontAndTriples_iff v).mpr ⟨D₁, D₂, handM, rfl⟩
      have hmem : (idxOfByEq cl ((D₁.and D₂).toRPN v), idxOfByEq cl (D₁.toRPN v),
          idxOfByEq cl (D₂.toRPN v)) ∈ (mkOntTable v O).andIdxs :=
        List.mem_map.mpr ⟨_, htr, rfl⟩
      have heq := hand _ hmem
      simp only [mem_decodeType_iff, handM, h1M, h2M, true_and]
      rw [heq, Bool.and_eq_true]
  · intro hT
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp only [mkOntTable]
      by_cases hlt : idxOfByEq (ontClosureRPN v O) [.top] < (ontClosureRPN v O).length
      · simp only [hlt, ↓reduceIte]
        have hmem : [ConceptToken.top] ∈ ontClosureRPN v O := by
          by_contra hnot
          have hlen := idxOfByEq_eq_length_of_not_mem hnot
          omega
        obtain ⟨C, hCM, hCRPN⟩ := (mem_ontClosureRPN_iff v).mp hmem
        have hCtop : C = .top := Concept.toRPN_injective v (hCRPN.trans (Concept.toRPN_top v).symm)
        subst hCtop
        have ht := (hT.top_mem hCM).2
        simpa [Concept.toRPN_top] using ht
      · simp only [hlt, ↓reduceIte]
    · intro p hp
      simp only [mkOntTable, List.mem_flatMap] at hp
      rcases hp with ⟨⟨c, idxC⟩, hzip, hmem⟩
      split_ifs at hmem with hlt
      · simp only [List.mem_singleton] at hmem
        subst hmem
        rw [List.mem_zipIdx_iff_getElem?] at hzip
        have hi : idxC < (ontClosureRPN v O).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hzip
          cases hzip
        have hcMem : c ∈ ontClosureRPN v O := List.mem_of_getElem? hzip
        obtain ⟨D, hDM, hDRPN⟩ := (mem_ontClosureRPN_iff v).mp hcMem
        dsimp only at hzip hlt
        have hidxC : idxC = idxOfByEq (ontClosureRPN v O) (D.toRPN v) := by
          rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hzip
          rw [hDRPN, ← hzip]
          exact (idxOfByEq_getElem_of_nodup hnd hi).symm
        have hnegMem : D.toRPN v ++ [.neg] ∈ ontClosureRPN v O := by
          rw [hDRPN]
          by_contra hnot
          have hlen := idxOfByEq_eq_length_of_not_mem hnot
          omega
        obtain ⟨E, hEM, hERPN⟩ := (mem_ontClosureRPN_iff v).mp hnegMem
        have hE : E = .neg D :=
          Concept.toRPN_injective v (hERPN.trans (Concept.toRPN_neg v D).symm)
        subst hE
        have hiff := hT.neg_iff D hEM
        simp only [mem_decodeType_iff, hDM, hEM, true_and] at hiff
        change bs.getD (off + idxC) false ≠
          bs.getD (off + idxOfByEq (ontClosureRPN v O) (c ++ [.neg])) false
        rw [hidxC, ← hDRPN, ← Concept.toRPN_neg]
        cases h1 : bs.getD (off + idxOfByEq (ontClosureRPN v O) (D.toRPN v)) false <;>
          cases h2 :
            bs.getD (off + idxOfByEq (ontClosureRPN v O) ((Concept.neg D).toRPN v)) false <;>
          simp_all
      · simp at hmem
    · intro t ht
      rcases List.mem_map.mp ht with ⟨tr, htr, rfl⟩
      obtain ⟨C₁, C₂, handM, rfl⟩ := (mem_ontAndTriples_iff v).mp htr
      have h1M := O.mem_closureM_of_and_left handM
      have h2M := O.mem_closureM_of_and_right handM
      have hiff := hT.and_iff C₁ C₂ handM
      simp only [mem_decodeType_iff, handM, h1M, h2M, true_and] at hiff
      change bs.getD (off + idxOfByEq (ontClosureRPN v O) ((C₁.and C₂).toRPN v)) false =
        (bs.getD (off + idxOfByEq (ontClosureRPN v O) (C₁.toRPN v)) false &&
          bs.getD (off + idxOfByEq (ontClosureRPN v O) (C₂.toRPN v)) false)
      cases h0 : bs.getD (off + idxOfByEq (ontClosureRPN v O) ((C₁.and C₂).toRPN v)) false <;>
        cases h1 : bs.getD (off + idxOfByEq (ontClosureRPN v O) (C₁.toRPN v)) false <;>
        cases h2 : bs.getD (off + idxOfByEq (ontClosureRPN v O) (C₂.toRPN v)) false <;>
        simp_all
    · intro g hg
      rcases List.mem_map.mp hg with ⟨gci, hgci, rfl⟩
      by_cases h1 : bs.getD (off + idxOfByEq cl (gci.lhs.toRPN v)) false = true
      · right
        have hlhsM : gci.lhs ∈ O.closureM :=
          Ontology.mem_closureM_iff.mpr (Or.inl (O.lhs_mem_subconcepts_of_tbox hgci))
        exact (hT.gci_closed gci hgci ⟨hlhsM, h1⟩).2
      · left
        cases h0 : bs.getD (off + idxOfByEq cl (gci.lhs.toRPN v)) false <;> simp_all

/-- Extract the constraint-system bit slice of an augmented type bit vector. -/
@[expose]
def augCSBits (T : OntTable) (bs : List Bool) : List Bool :=
  bs.drop ((T.n + 1) * T.m + T.nR * T.n)

theorem augCSBits_eq (T : OntTable) (bs : List Bool) :
    augCSBits T bs = bs.drop ((T.n + 1) * T.m + T.nR * T.n) := rfl

/-- Decode the local variable `u < T.nF * (T.n + 1)` to `LocalVar (O.nO v)`. -/
@[expose]
def decodeLocalVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) (u : ℕ) :
    LocalVar (O.nO v) :=
  ((ontFeats v O).getD (u / (O.nO v + 1)) 0, ⟨u % (O.nO v + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

theorem decodeLocalVar_eq {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) (u : ℕ) :
    decodeLocalVar v O u =
      ((ontFeats v O).getD (u / (O.nO v + 1)) 0,
        ⟨u % (O.nO v + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := rfl

/-- Encode a `LocalVar (O.nO v)` to an index `< T.nF * (T.n + 1)`. -/
@[expose]
def encodeLocalVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (lv : LocalVar (O.nO v)) : ℕ :=
  idxOfByEq (ontFeats v O) lv.1 * (O.nO v + 1) + lv.2.val

theorem encodeLocalVar_eq {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (lv : LocalVar (O.nO v)) :
    encodeLocalVar v O lv = idxOfByEq (ontFeats v O) lv.1 * (O.nO v + 1) + lv.2.val := rfl

theorem encodeLocalVar_lt {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {lv : LocalVar (O.nO v)} (hf : lv.1 ∈ O.feats) :
    encodeLocalVar v O lv < localVarCount (mkOntTable v O) := by
  have hmem : lv.1 ∈ ontFeats v O := (mem_ontFeats_iff v).mpr hf
  have hflt : idxOfByEq (ontFeats v O) lv.1 < (ontFeats v O).length := idxOfByEq_lt_of_mem hmem
  simp only [encodeLocalVar, localVarCount, mkOntTable_nF, mkOntTable_n]
  have h1 : idxOfByEq (ontFeats v O) lv.1 + 1 ≤ (ontFeats v O).length := hflt
  have h2 := Nat.mul_le_mul_right (O.nO v + 1) h1
  have h3 : lv.2.val < O.nO v + 1 := lv.2.isLt
  nlinarith

theorem decodeLocalVar_encodeLocalVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {lv : LocalVar (O.nO v)} (hf : lv.1 ∈ O.feats) :
    decodeLocalVar v O (encodeLocalVar v O lv) = lv := by
  have hmem : lv.1 ∈ ontFeats v O := (mem_ontFeats_iff v).mpr hf
  obtain ⟨hflt, hget⟩ := idxOfByEq_spec hmem
  have hpos : 0 < O.nO v + 1 := Nat.succ_pos _
  rcases lv with ⟨f, j⟩
  ext
  · simp only [decodeLocalVar, encodeLocalVar]
    rw [Nat.mul_comm _ (O.nO v + 1), Nat.mul_add_div hpos, Nat.div_eq_of_lt j.isLt, Nat.add_zero,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hflt, Option.getD_some, hget]
  · simp only [decodeLocalVar, encodeLocalVar]
    rw [Nat.mul_comm _ (O.nO v + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem encodeLocalVar_decodeLocalVar {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {u : ℕ} (hu : u < localVarCount (mkOntTable v O)) :
    encodeLocalVar v O (decodeLocalVar v O u) = u := by
  have hnd : (ontFeats v O).Nodup := nodup_ontFeats v O
  simp only [localVarCount, mkOntTable_nF, mkOntTable_n] at hu
  have hpos : 0 < O.nO v + 1 := Nat.succ_pos _
  have hdiv : u / (O.nO v + 1) < (ontFeats v O).length := (Nat.div_lt_iff_lt_mul hpos).mpr hu
  simp only [encodeLocalVar, decodeLocalVar, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hdiv, Option.getD_some, idxOfByEq_getElem_of_nodup hnd hdiv]
  have hdm := Nat.div_add_mod u (O.nO v + 1)
  nlinarith

theorem decodeLocalVar_injOn {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {u₁ u₂ : ℕ} (h₁ : u₁ < localVarCount (mkOntTable v O))
    (h₂ : u₂ < localVarCount (mkOntTable v O))
    (hEq : decodeLocalVar v O u₁ = decodeLocalVar v O u₂) : u₁ = u₂ := by
  rw [← encodeLocalVar_decodeLocalVar v O h₁, ← encodeLocalVar_decodeLocalVar v O h₂, hEq]

/-- Decode an augmented type bit vector `bs` to an `AugmentedType L (O.nO v)`. -/
@[expose]
def decodeAug {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) (bs : List Bool) :
    AugmentedType L (O.nO v) :=
  let T := mkOntTable v O
  { root := decodeType v O bs 0
    succTypes := fun i => decodeType v O bs ((i.val + 1) * T.m)
    cs := (csListOfBits v (localVarCount T) (augCSBits T bs)).toSet.mapVars (decodeLocalVar v O)
    succ := fun r =>
      {i : Fin (O.nO v) | r ∈ O.roles ∧
        bs.getD ((T.n + 1) * T.m + idxOfByEq (ontRoles v O) r * T.n + i.val) false = true} }

theorem decodeAug_root {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) (bs : List Bool) :
    (decodeAug v O bs).root = decodeType v O bs 0 := rfl

theorem decodeAug_succTypes {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (bs : List Bool) (i : Fin (O.nO v)) :
    (decodeAug v O bs).succTypes i = decodeType v O bs ((i.val + 1) * (mkOntTable v O).m) := rfl

theorem decodeAug_cs {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L) (bs : List Bool) :
    (decodeAug v O bs).cs =
      (csListOfBits v (localVarCount (mkOntTable v O))
        (augCSBits (mkOntTable v O) bs)).toSet.mapVars (decodeLocalVar v O) := rfl

theorem decodeAug_succ {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (bs : List Bool) (r : ℕ) :
    (decodeAug v O bs).succ r =
      {i : Fin (O.nO v) | r ∈ O.roles ∧
        bs.getD (((mkOntTable v O).n + 1) * (mkOntTable v O).m +
          idxOfByEq (ontRoles v O) r * (mkOntTable v O).n + i.val) false = true} := rfl

/-- Canonical bit-vector encoding of an `AugmentedType L (O.nO v)`. -/
noncomputable def encodeAug {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (t : AugmentedType L (O.nO v)) : List Bool :=
  let T := mkOntTable v O
  let typeBits := encodeType v O t.root ++
    ((List.finRange (O.nO v)).flatMap fun i => encodeType v O (t.succTypes i))
  let succBits := (ontRoles v O).flatMap fun r =>
    (List.finRange (O.nO v)).map fun i => @decide (i ∈ t.succ r) (Classical.propDecidable _)
  let csBits := csBitsOfSet v (localVarCount T) (t.cs.mapVars (encodeLocalVar v O))
  typeBits ++ succBits ++ csBits

theorem length_encodeAug {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (t : AugmentedType L (O.nO v)) :
    (encodeAug v O t).length = augBitLen v (mkOntTable v O) := by
  simp only [encodeAug, augBitLen, List.length_append, length_encodeType, List.length_flatMap,
    length_csBitsOfSet, mkOntTable_m, mkOntTable_n, mkOntTable_nR]
  have h1 : ((List.finRange (O.nO v)).map
      (fun _ : Fin (O.nO v) => (ontClosureRPN v O).length)).sum =
      O.nO v * (ontClosureRPN v O).length := by
    simp
  have h2 : ((ontRoles v O).map fun _ => (List.finRange (O.nO v)).length).sum =
      (ontRoles v O).length * O.nO v := by
    simp
  simp only [List.length_map]
  rw [h1, h2]
  ring

theorem decodeAug_encodeAug {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    {t : AugmentedType L (O.nO v)} (ht : IsAugmentedType O (O.nO v) t) :
    decodeAug v O (encodeAug v O t) = t := by
  classical
  let T := mkOntTable v O
  let typeBits := encodeType v O t.root ++
    ((List.finRange (O.nO v)).flatMap fun i => encodeType v O (t.succTypes i))
  let succBits := (ontRoles v O).flatMap fun r =>
    (List.finRange (O.nO v)).map fun i => @decide (i ∈ t.succ r) (Classical.propDecidable _)
  let csBits := csBitsOfSet v (localVarCount T) (t.cs.mapVars (encodeLocalVar v O))
  have hlenType : typeBits.length = (T.n + 1) * T.m := by
    simp [typeBits, List.length_flatMap, length_encodeType, T, mkOntTable_m, mkOntTable_n]
    ring
  have hlenSucc : succBits.length = T.nR * T.n := by
    have h1 : ((ontRoles v O).map fun _ => (List.finRange (O.nO v)).length).sum =
        (ontRoles v O).length * O.nO v := by
      simp
    simp only [succBits, List.length_flatMap, List.length_map, h1, T, mkOntTable_nR, mkOntTable_n]
  have hgetType : ∀ (j : Fin (O.nO v + 1)) (k : ℕ), k < T.m →
      (encodeAug v O t).getD (j.val * T.m + k) false =
        (encodeType v O (Fin.cases t.root t.succTypes j)).getD k false := by
    intro j k hk
    have hlt_type : j.val * T.m + k < typeBits.length := by
      rw [hlenType]
      have hj : j.val + 1 ≤ T.n + 1 := by
        simpa [T, mkOntTable_n] using j.isLt
      have := Nat.mul_le_mul_right T.m hj
      nlinarith
    have heq : (encodeAug v O t).getD (j.val * T.m + k) false =
        typeBits.getD (j.val * T.m + k) false := by
      change (typeBits ++ succBits ++ csBits).getD (j.val * T.m + k) false = _
      simp only [List.getD_eq_getElem?_getD, List.append_assoc]
      rw [List.getElem?_append_left hlt_type]
    rw [heq]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, Fin.cases_zero, typeBits,
        List.getD_eq_getElem?_getD]
      have hkl : k < (encodeType v O t.root).length := by
        simpa [length_encodeType, T, mkOntTable_m] using hk
      rw [List.getElem?_append_left hkl]
    | succ i =>
      simp only [Fin.val_succ, Fin.cases_succ, typeBits, List.getD_eq_getElem?_getD]
      have hroot : (encodeType v O t.root).length = T.m := length_encodeType v O t.root
      have hge : (encodeType v O t.root).length ≤ (i.val + 1) * T.m + k := by
        rw [hroot]; nlinarith
      rw [List.getElem?_append_right hge]
      have hsub : (i.val + 1) * T.m + k - (encodeType v O t.root).length = i.val * T.m + k := by
        rw [hroot, Nat.add_mul, Nat.one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
      rw [hsub]
      let g : Fin (O.nO v) → List Bool := fun q => encodeType v O (t.succTypes q)
      have hsplit : List.finRange (O.nO v) =
          (List.finRange (O.nO v)).take i.val ++
            i :: (List.finRange (O.nO v)).drop (i.val + 1) := by
        have hlen : i.val < (List.finRange (O.nO v)).length := by simp
        have hget : (List.finRange (O.nO v))[i.val] = i := by simp
        conv_lhs => rw [← List.take_append_drop i.val (List.finRange (O.nO v))]
        congr 1
        rw [List.drop_eq_getElem_cons hlen, hget]
      have hpref : (((List.finRange (O.nO v)).take i.val).flatMap g).length = i.val * T.m := by
        simp [g, List.length_flatMap, length_encodeType, T, mkOntTable_m]
      change ((List.finRange (O.nO v)).flatMap g)[i.val * T.m + k]?.getD false = _
      conv_lhs => rw [hsplit]
      simp only [List.flatMap_append, List.flatMap_cons]
      rw [← hpref, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      have hkl : k < (g i).length := by
        simpa [g, length_encodeType, T, mkOntTable_m] using hk
      rw [List.getElem?_append_left hkl]
  apply AugmentedType.ext
  · ext C
    simp only [decodeAug, mem_decodeType_iff]
    constructor
    · rintro ⟨hCM, hbit⟩
      have hlt := idxOfByEq_lt_of_mem ((mem_ontClosureRPN_iff v).mpr ⟨C, hCM, rfl⟩)
      have h0 := hgetType 0 _ hlt
      simp only [Fin.val_zero, Nat.zero_mul, Fin.cases_zero] at h0
      rw [h0, getD_encodeType v O ht.root_isType.subset_closure hCM] at hbit
      exact of_decide_eq_true hbit
    · intro hCt
      have hCM := ht.root_isType.subset_closure hCt
      have hlt := idxOfByEq_lt_of_mem ((mem_ontClosureRPN_iff v).mpr ⟨C, hCM, rfl⟩)
      have h0 := hgetType 0 _ hlt
      simp only [Fin.val_zero, Nat.zero_mul, Fin.cases_zero] at h0
      refine ⟨hCM, ?_⟩
      rw [h0, getD_encodeType v O ht.root_isType.subset_closure hCM]
      exact decide_eq_true hCt
  · funext i
    ext C
    simp only [decodeAug, mem_decodeType_iff]
    constructor
    · rintro ⟨hCM, hbit⟩
      have hlt := idxOfByEq_lt_of_mem ((mem_ontClosureRPN_iff v).mpr ⟨C, hCM, rfl⟩)
      have hi := hgetType i.succ _ hlt
      simp only [Fin.val_succ, Fin.cases_succ] at hi
      rw [hi, getD_encodeType v O (ht.succ_isType i).subset_closure hCM] at hbit
      exact of_decide_eq_true hbit
    · intro hCt
      have hCM := (ht.succ_isType i).subset_closure hCt
      have hlt := idxOfByEq_lt_of_mem ((mem_ontClosureRPN_iff v).mpr ⟨C, hCM, rfl⟩)
      have hi := hgetType i.succ _ hlt
      simp only [Fin.val_succ, Fin.cases_succ] at hi
      refine ⟨hCM, ?_⟩
      rw [hi, getD_encodeType v O (ht.succ_isType i).subset_closure hCM]
      exact decide_eq_true hCt
  · ext C
    simp only [decodeAug]
    have hdrop : augCSBits T (encodeAug v O t) = csBits := by
      change (typeBits ++ succBits ++ csBits).drop ((T.n + 1) * T.m + T.nR * T.n) = csBits
      rw [← hlenType, ← hlenSucc, ← List.length_append, List.drop_left]
    rw [hdrop]
    have hbound : ∀ c ∈ t.cs.mapVars (encodeLocalVar v O), ∀ j, c.args j < localVarCount T := by
      intro c hc j
      rw [ConstraintSystem.mem_mapVars_iff] at hc
      rcases hc with ⟨c', hc', rfl⟩
      exact encodeLocalVar_lt v O
        (ht.localSystem.feats_subset _ (ConstraintSystem.mem_vars_iff.mpr ⟨c', hc', j, rfl⟩))
    rw [csListOfBits_csBitsOfSet v (localVarCount T) _ hbound]
    simp only [ConstraintSystem.mem_mapVars_iff]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      convert hc using 1
      cases c with | mk k P args =>
      simp only [Constraint.mk.injEq, heq_eq_eq, true_and]
      funext j
      exact decodeLocalVar_encodeLocalVar v O
        (ht.localSystem.feats_subset _ (ConstraintSystem.mem_vars_iff.mpr ⟨_, hc, j, rfl⟩))
    · intro hC
      refine ⟨⟨C.arity, C.pred, encodeLocalVar v O ∘ C.args⟩, ⟨C, hC, rfl⟩, ?_⟩
      cases C with | mk k P args =>
      simp only [Constraint.mk.injEq, heq_eq_eq, true_and]
      funext j
      exact decodeLocalVar_encodeLocalVar v O
        (ht.localSystem.feats_subset _ (ConstraintSystem.mem_vars_iff.mpr ⟨_, hC, j, rfl⟩))
  · funext r
    ext i
    simp only [decodeAug, Set.mem_ofPred_eq]
    by_cases hr : r ∈ O.roles
    · have hrmem : r ∈ ontRoles v O := (mem_ontRoles_iff v).mpr hr
      obtain ⟨hrlt, hrget⟩ := idxOfByEq_spec hrmem
      set rIdx := idxOfByEq (ontRoles v O) r
      have hidx_lt : rIdx * T.n + i.val < succBits.length := by
        rw [hlenSucc]
        have h1 : rIdx + 1 ≤ T.nR := hrlt
        have := Nat.mul_le_mul_right T.n h1
        have hi : i.val < T.n := by simp [T, mkOntTable_n]
        nlinarith
      have hbit : (encodeAug v O t).getD
          ((T.n + 1) * T.m + rIdx * T.n + i.val) false =
          succBits.getD (rIdx * T.n + i.val) false := by
        change (typeBits ++ succBits ++ csBits).getD _ false = _
        simp only [List.getD_eq_getElem?_getD, List.append_assoc]
        rw [Nat.add_assoc, ← hlenType, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left, List.getElem?_append_left hidx_lt]
      let g : ℕ → List Bool := fun r' =>
        (List.finRange (O.nO v)).map fun j => @decide (j ∈ t.succ r') (Classical.propDecidable _)
      have hsplit : ontRoles v O =
          (ontRoles v O).take rIdx ++ r :: (ontRoles v O).drop (rIdx + 1) := by
        conv_lhs => rw [← List.take_append_drop rIdx (ontRoles v O)]
        congr 1
        rw [List.drop_eq_getElem_cons hrlt, hrget]
      have hpref : (((ontRoles v O).take rIdx).flatMap g).length = rIdx * T.n := by
        simp [g, List.length_flatMap, T, mkOntTable_n, Nat.min_eq_left hrlt.le]
      have hsucc_get : succBits.getD (rIdx * T.n + i.val) false =
          @decide (i ∈ t.succ r) (Classical.propDecidable _) := by
        change ((ontRoles v O).flatMap g).getD (rIdx * T.n + i.val) false = _
        rw [List.getD_eq_getElem?_getD]
        conv_lhs => rw [hsplit]
        simp only [List.flatMap_append, List.flatMap_cons]
        rw [← hpref, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        have hi : i.val < (g r).length := by simp [g]
        rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
        simp [g]
      rw [hbit, hsucc_get]
      simp [hr]
    · have hemp := ht.localSystem.roles_subset r hr
      simp [hr, hemp]

theorem decodeAug_injective_on_len {L : Language.{0, 0}} (v : Vocabulary L) (O : Ontology L)
    (hno : IsEmpty (L.Relations 0)) {bs₁ bs₂ : List Bool}
    (hlen₁ : bs₁.length = augBitLen v (mkOntTable v O))
    (hlen₂ : bs₂.length = augBitLen v (mkOntTable v O))
    (hEq : decodeAug v O bs₁ = decodeAug v O bs₂) : bs₁ = bs₂ := by
  let T := mkOntTable v O
  let V := localVarCount T
  have hcl_nd : (ontClosureRPN v O).Nodup := nodup_ontClosureRPN v O
  have hrl_nd : (ontRoles v O).Nodup := nodup_ontRoles v O
  apply List.ext_getElem (hlen₁.trans hlen₂.symm)
  intro k hk₁ hk₂
  have hget1 : bs₁[k] = bs₁.getD k false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁, Option.getD_some]
  have hget2 : bs₂[k] = bs₂.getD k false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂, Option.getD_some]
  rw [hget1, hget2]
  have hkB : k < (T.n + 1) * T.m + T.nR * T.n + csBitLen v V := by
    rw [← augBitLen, ← hlen₁]
    exact hk₁
  by_cases h1 : k < (T.n + 1) * T.m
  · have hmPos : 0 < T.m := by
      by_contra h0; have hm0 : T.m = 0 := by omega
      simp [hm0] at h1
    have hj : k / T.m < T.n + 1 := (Nat.div_lt_iff_lt_mul hmPos).mpr (by nlinarith)
    have hc : k % T.m < (ontClosureRPN v O).length := by
      simpa [T, mkOntTable_m] using Nat.mod_lt k hmPos
    have hsplit : k = (k / T.m) * T.m + k % T.m := by
      have hdm := Nat.div_add_mod k T.m
      nlinarith
    obtain ⟨C, hCM, hCRPN⟩ := (mem_ontClosureRPN_iff v).mp (List.getElem_mem hc)
    have hcIdx : idxOfByEq (ontClosureRPN v O) (C.toRPN v) = k % T.m := by
      rw [hCRPN]
      exact idxOfByEq_getElem_of_nodup hcl_nd hc
    rw [hsplit]
    cases hdiv : k / T.m with
    | zero =>
      have hroot := Set.ext_iff.mp (congrArg AugmentedType.root hEq) C
      simp only [decodeAug, mem_decodeType_iff, hCM, true_and, Nat.zero_add, hcIdx,
        Nat.zero_mul] at hroot ⊢
      exact Bool.eq_iff_iff.mpr hroot
    | succ j' =>
      have hj' : j' < O.nO v := by
        rw [hdiv] at hj; simp only [T, mkOntTable_n] at hj; omega
      have hsucc := Set.ext_iff.mp (congrFun (congrArg AugmentedType.succTypes hEq) ⟨j', hj'⟩) C
      simp only [decodeAug, mem_decodeType_iff, hCM, true_and, hcIdx] at hsucc ⊢
      exact Bool.eq_iff_iff.mpr hsucc
  · by_cases h2 : k < (T.n + 1) * T.m + T.nR * T.n
    · set d := k - (T.n + 1) * T.m
      have hd : d < T.nR * T.n := by omega
      have hnPos : 0 < T.n := by
        by_contra h0; have hn0 : T.n = 0 := by omega
        simp [hn0] at hd
      have hr : d / T.n < (ontRoles v O).length := by
        have hd' : d < (ontRoles v O).length * T.n := by simpa [T, mkOntTable_nR] using hd
        exact (Nat.div_lt_iff_lt_mul hnPos).mpr (by nlinarith)
      have hi : d % T.n < T.n := Nat.mod_lt _ hnPos
      have hsplit : k = (T.n + 1) * T.m + (d / T.n) * T.n + d % T.n := by
        have hd_def : d + (T.n + 1) * T.m = k := Nat.sub_add_cancel (Nat.le_of_not_lt h1)
        have hdm := Nat.div_add_mod d T.n
        nlinarith
      let r := (ontRoles v O)[d / T.n]'hr
      have hrM : r ∈ O.roles := (mem_ontRoles_iff v).mp (List.getElem_mem hr)
      have hrIdx : idxOfByEq (ontRoles v O) r = d / T.n := idxOfByEq_getElem_of_nodup hrl_nd hr
      have hi' : d % T.n < O.nO v := by simpa [T, mkOntTable_n] using hi
      have hsucc := Set.ext_iff.mp (congrFun (congrArg AugmentedType.succ hEq) r) ⟨d % T.n, hi'⟩
      simp only [decodeAug, Set.mem_ofPred_eq, hrM, true_and, hrIdx] at hsucc
      rw [hsplit]
      exact Bool.eq_iff_iff.mpr hsucc
    · set d := k - ((T.n + 1) * T.m + T.nR * T.n)
      have hd : d < csBitLen v V := by omega
      obtain ⟨p, idx, hidx, hdEq⟩ := exists_predOffset_of_lt_csBitLen v V hd
      have hVpos := pos_of_lt_pow_arity v hno p hidx
      let c : Constraint L (LocalVar (O.nO v)) :=
        ⟨v.arity p, (v.symbol p).2,
          fun j => decodeLocalVar v O ((decodeTuple V (v.arity p) idx).getD j.val 0)⟩
      have hcsEq := Set.ext_iff.mp (congrArg AugmentedType.cs hEq) c
      have hmem_iff : ∀ bs : List Bool,
          c ∈ (decodeAug v O bs).cs ↔
            (augCSBits T bs).getD (predOffset v V p + idx) false = true := by
        intro bs
        simp only [decodeAug, ConstraintSystem.mem_mapVars_iff, FinConstraintSystem.mem_toSet,
          mem_csListOfBits_iff]
        constructor
        · rintro ⟨_, ⟨q, idx', hidx', hbit, rfl⟩, hcEq⟩
          rcases Constraint.mk.inj hcEq with ⟨hqk, hPe, hAe⟩
          have hpq : q = p := v.symbol.injective (Sigma.ext hqk hPe)
          subst hpq
          have hlist : decodeTuple V (v.arity q) idx' = decodeTuple V (v.arity q) idx := by
            apply List.ext_getElem (by simp [length_decodeTuple])
            intro m hm1 hm2
            have hm : m < v.arity q := by rwa [length_decodeTuple] at hm1
            have h1 := mem_decodeTuple_lt hVpos (List.getElem_mem hm1)
            have h2 := mem_decodeTuple_lt hVpos (List.getElem_mem hm2)
            apply decodeLocalVar_injOn v O h1 h2
            have hget1' : (decodeTuple V (v.arity q) idx').getD m 0 =
                (decodeTuple V (v.arity q) idx')[m] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1, Option.getD_some]
            have hget2' : (decodeTuple V (v.arity q) idx).getD m 0 =
                (decodeTuple V (v.arity q) idx)[m] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm2, Option.getD_some]
            have hfun := congrFun (eq_of_heq hAe) ⟨m, hm⟩
            change decodeLocalVar v O ((decodeTuple V (v.arity q) idx').getD m 0) =
              decodeLocalVar v O ((decodeTuple V (v.arity q) idx).getD m 0) at hfun
            rwa [hget1', hget2'] at hfun
          have hidxEq : idx' = idx := by
            rw [← encodeTuple_decodeTuple hidx', ← encodeTuple_decodeTuple hidx, hlist]
          rwa [← hidxEq]
        · intro hbit
          exact ⟨_, ⟨p, idx, hidx, hbit, rfl⟩, rfl⟩
      rw [hmem_iff bs₁, hmem_iff bs₂] at hcsEq
      have hdropGet : ∀ bs : List Bool,
          (augCSBits T bs).getD (predOffset v V p + idx) false = bs.getD k false := by
        intro bs
        simp only [augCSBits, List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2
        omega
      rw [hdropGet bs₁, hdropGet bs₂] at hcsEq
      exact Bool.eq_iff_iff.mpr hcsEq


end Papers.arxiv_2405_19096
