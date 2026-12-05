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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2403_02543.FiniteFieldInterp

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Finite-Field Modular Arithmetic and RREF

Concrete `List ℕ` implementations and `ComputableInPolyTime` certificates (with unary prime `p`)
bridging directly to the algebraic specifications in `FiniteFieldInterp`:

1. **Unary modular arithmetic**: `modUnary`, `powCap6`, `computableInPolyTime_isPrimeNat`,
   `computableInPolyTime_nextPrime`, `invModNat`, and `powModNat`.
2. **Vector arithmetic, RREF, and `canonRepNat`**: `vecAddMod`, `vecSubMod`, `vecSmulMod`,
   `firstNonzeroNat`, `reduceByBasisNat`, `insertRREFNat`, `rrefBasis5Nat`, `canonRepNat`,
   and `pointOfCoordsNat` with exact `listToVec` bridges to `FiniteFieldInterp`.

## Main results

* `Papers.arxiv_2403_02543.computableInPolyTime_nextPrime`: deterministic prime selection.
* `Papers.arxiv_2403_02543.canonRepNat_eq_canonRep`: exact canonical fiber representative bridge.
* `Papers.arxiv_2403_02543.computableInPolyTime_canonRepNat`: polynomial-time `canonRepNat`.
* `Papers.arxiv_2403_02543.listToVec_pointOfCoordsNat`: exact coordinate-to-point bridge.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open scoped BigOperators

/-! ### Part 1: Unary Modular Arithmetic and Prime Selection -/

/-- Unary-bounded modular reduction: equals `a % p` whenever `0 < p` (and `0` when `p = 0`). -/
@[expose] def modUnary (a p : ℕ) : ℕ :=
  if p = 0 then 0 else a % p

theorem modUnary_eq (a p : ℕ) : modUnary a p = if p = 0 then 0 else a % p := rfl

theorem modUnary_eq_mod {a p : ℕ} (hp : 0 < p) : modUnary a p = a % p := by
  simp [modUnary, Nat.ne_of_gt hp]

theorem modUnary_le (a p : ℕ) : modUnary a p ≤ p := by
  unfold modUnary
  split_ifs with h
  · exact Nat.zero_le _
  · exact (Nat.mod_lt a (Nat.pos_of_ne_zero h)).le

theorem modUnary_lt {a p : ℕ} (hp : 0 < p) : modUnary a p < p := by
  rw [modUnary_eq_mod hp]; exact Nat.mod_lt a hp

/-- Polynomial-time helper: `modUnary (f a) (g a)` in unary when `g` is unary and `f` is binary. -/
theorem computableInPolyTime_modUnary_of_binary {γ : Type} {enc : γ ↪ List Bool}
    {fa fp : γ → ℕ} (ha : ComputableInPolyTime fa enc encNat)
    (hp : ComputableInPolyTime fp enc encUnary) :
    ComputableInPolyTime (fun x => modUnary (fa x) (fp x)) enc encUnary := by
  have hp0 := unary_beq hp (const 0)
  have hmodB := binary_mod' ha (unary_to_binary.comp hp)
  have hminU := binary_min_unary' hp hmodB
  exact (hp0.ite' (const 0) hminU).of_enc_eq fun x => congrArg encUnary <| by
    unfold modUnary
    by_cases h0 : fp x = 0
    · simp [h0]
    · simp only [h0, beq_iff_eq, ↓reduceIte]
      exact (Nat.min_eq_right (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le).symm

/-- Polynomial-time helper: `(fa x) % (fp x)` in unary when both are unary (via `modUnary`). -/
theorem computableInPolyTime_modUnary {γ : Type} {enc : γ ↪ List Bool}
    {fa fp : γ → ℕ} (ha : ComputableInPolyTime fa enc encUnary)
    (hp : ComputableInPolyTime fp enc encUnary) :
    ComputableInPolyTime (fun x => modUnary (fa x) (fp x)) enc encUnary :=
  computableInPolyTime_modUnary_of_binary (unary_to_binary.comp ha) hp

/-- Exact `p ^ k` for `k ≤ 6`, capped at `p ^ 6` for `k ≥ 6` (polynomial in unary `p`). -/
@[expose] def powCap6 (p k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => p
  | 2 => p * p
  | 3 => p * p * p
  | 4 => p * p * p * p
  | 5 => p * p * p * p * p
  | _ => p * p * p * p * p * p

theorem powCap6_eq_pow {p k : ℕ} (hk : k ≤ 6) : powCap6 p k = p ^ k := by
  interval_cases k <;> simp [powCap6] <;> ring

theorem powCap6_of_ge_six {p k : ℕ} (hk : 6 ≤ k) : powCap6 p k = p ^ 6 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [powCap6]; ring

theorem computableInPolyTime_powCap6 :
    ComputableInPolyTime (fun q : ℕ × ℕ => powCap6 q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
  have hp : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) (encPair encUnary encUnary) encUnary :=
    fst _ _
  have hk : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) (encPair encUnary encUnary) encUnary :=
    snd _ _
  have hp2 := unary_mul' hp hp
  have hp3 := unary_mul' hp2 hp
  have hp4 := unary_mul' hp3 hp
  have hp5 := unary_mul' hp4 hp
  have hp6 := unary_mul' hp5 hp
  have hcomb :=
    (unary_beq hk (const 0)).ite' (const 1)
    ((unary_beq hk (const 1)).ite' hp
    ((unary_beq hk (const 2)).ite' hp2
    ((unary_beq hk (const 3)).ite' hp3
    ((unary_beq hk (const 4)).ite' hp4
    ((unary_beq hk (const 5)).ite' hp5 hp6)))))
  refine hcomb.of_enc_eq fun ⟨p, k⟩ => congrArg encUnary ?_
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => simp [powCap6]

theorem computableInPolyTime_isPrimeNat :
    ComputableInPolyTime isPrimeNat encUnary encBool := by
  have hge2 : ComputableInPolyTime (fun n : ℕ => decide (2 ≤ n)) encUnary encBool :=
    binary_le' (const 2) (unary_to_binary.comp id')
  have htest : ComputableInPolyTime
      (fun q : ℕ × ℕ => decide (q.2 < 2) || decide (q.1 % q.2 ≠ 0))
      (encPair encUnary encUnary) encBool := by
    have hlt2 := binary_lt' (unary_to_binary.comp (snd encUnary encUnary)) (const 2)
    have hmod := binary_mod' (unary_to_binary.comp (fst encUnary encUnary))
      (unary_to_binary.comp (snd encUnary encUnary))
    have hne := bool_not.comp (decide_eq' hmod (const 0))
    exact (bool_or' hlt2 hne).of_enc_eq fun q => congrArg encBool (by simp)
  have hall := allWith htest id' range
  exact (bool_and' hge2 hall).of_enc_eq fun n => congrArg encBool (by rfl)

theorem computableInPolyTime_nextPrime :
    ComputableInPolyTime nextPrime encUnary encUnary := by
  have hrange : ComputableInPolyTime (fun M : ℕ => List.range (M +
    1)) encUnary (encList encUnary) :=
    range.comp (unary_add' id' (const 1))
  have htest : ComputableInPolyTime (fun q : ℕ × ℕ => isPrimeNat (q.1 + q.2))
      (encPair encUnary encUnary) encBool :=
    computableInPolyTime_isPrimeNat.comp
      (unary_add' (fst encUnary encUnary) (snd encUnary encUnary))
  have hfind := findWithInput (test := fun M k => isPrimeNat (M + k)) hrange htest
  have hget := optionGetDWithInput hfind (const 0)
  exact unary_add' id' hget

/-- Multiplicative inverse modulo `p` found by unary search over `0 .. p - 1`. -/
@[expose] def invModNat (p a : ℕ) : ℕ :=
  ((List.range p).find? fun b => decide ((a * b) % p = 1)).getD 0

theorem invModNat_lt {p a : ℕ} (hp : 0 < p) : invModNat p a < p := by
  unfold invModNat
  cases hf : (List.range p).find? fun b => decide ((a * b) % p = 1) with
  | none => simpa using hp
  | some b =>
    simpa [List.mem_range] using List.mem_of_find?_eq_some hf

theorem natCast_invModNat {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    (invModNat p a : ZMod p) = (a : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  let b₀ : ZMod p := (a : ZMod p)⁻¹
  have hb₀_lt : b₀.val < p := b₀.val_lt
  have hprod : (a * b₀.val) % p = 1 := by
    have h1 : ((a * b₀.val : ℕ) : ZMod p) = 1 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact mul_inv_cancel₀ ha
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at h2
    exact h2
  have hex : ∃ b ∈ List.range p, decide ((a * b) % p = 1) = true :=
    ⟨b₀.val, List.mem_range.mpr hb₀_lt, by simp [hprod]⟩
  obtain ⟨b, hb_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hb_eq : (a * b) % p = 1 := by simpa using List.find?_some hb_find
  simp only [invModNat, hb_find, Option.getD_some]
  have hmul : (a : ZMod p) * (b : ZMod p) = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hb_eq, Nat.cast_one]
  exact inv_eq_of_mul_eq_one_right hmul |>.symm

theorem computableInPolyTime_invModNat :
    ComputableInPolyTime (fun q : ℕ × ℕ => invModNat q.1 q.2)
      (encPair encUnary encUnary) encUnary := by
  let encP := encPair encUnary encUnary
  have hp : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) encP encUnary := fst _ _
  have hrange := range.comp hp
  have htest : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => decide ((r.1.2 * r.2) % r.1.1 = 1))
      (encPair encP encUnary) encBool := by
    have haB := unary_to_binary.comp ((snd encUnary encUnary).comp (fst encP encUnary))
    have hbB := unary_to_binary.comp (snd encP encUnary)
    have hpB := unary_to_binary.comp (hp.comp (fst encP encUnary))
    exact decide_eq' (binary_mod' (binary_mul.comp (haB.prod hbB)) hpB) (const 1)
  exact optionGetDWithInput (findWithInput hrange htest) (const 0)

/-- Modular exponentiation `a ^ k mod p` via unary `foldl`. -/
@[expose] def powModNat (p a k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc _ => modUnary (acc * a) p) (modUnary 1 p)

theorem powModNat_le (p a k : ℕ) : powModNat p a k ≤ p := by
  unfold powModNat
  have haux : ∀ (l : List ℕ) (acc : ℕ), acc ≤ p →
      (l.foldl (fun acc _ => modUnary (acc * a) p) acc) ≤ p := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons _ ls ih => intro acc _; exact ih _ (modUnary_le _ _)
  exact haux _ _ (modUnary_le _ _)

theorem natCast_powModNat {p : ℕ} (hp : 0 < p) (a k : ℕ) :
    (powModNat p a k : ZMod p) = (a : ZMod p) ^ k := by
  unfold powModNat
  induction k with
  | zero => simp [modUnary_eq_mod hp]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, modUnary_eq_mod hp,
      ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ]

theorem computableInPolyTime_powModNat :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => powModNat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
  let encIn := encPair (encPair encUnary encUnary) encUnary
  let encPar := encPair encUnary encUnary
  have hpar : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1) encIn encPar := fst _ _
  have hlist : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => List.range q.2) encIn
      (encList encUnary) := range.comp (snd _ _)
  have hinit : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => modUnary 1 q.1.1) encIn encUnary :=
    computableInPolyTime_modUnary (const 1) ((fst encUnary encUnary).comp hpar)
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ => modUnary (r.1.2 * r.1.1.2) r.1.1.1)
      (encPair (encPair encPar encUnary) encUnary) encUnary := by
    have hacc := (snd encPar encUnary).comp (fst (encPair encPar encUnary) encUnary)
    have ha := (snd encUnary encUnary).comp
      ((fst encPar encUnary).comp (fst (encPair encPar encUnary) encUnary))
    have hp := (fst encUnary encUnary).comp
      ((fst encPar encUnary).comp (fst (encPair encPar encUnary) encUnary))
    exact computableInPolyTime_modUnary_of_binary
      (binary_mul.comp ((unary_to_binary.comp hacc).prod (unary_to_binary.comp ha))) hp
  let inv : ((ℕ × ℕ) × ℕ) → List ℕ → ℕ → Prop := fun q _ acc => acc ≤ q.1.1
  have hbase : ∀ q, inv q [] (modUnary 1 q.1.1) := fun q => modUnary_le 1 q.1.1
  have hpres : ∀ q consumed acc a, consumed ++ [a] <+: List.range q.2 → inv q consumed acc →
      inv q (consumed ++ [a]) (modUnary (acc * q.1.2) q.1.1) :=
    fun q _ _ _ _ _ => modUnary_le _ _
  have hsize : PolyBounded (fun q : (ℕ × ℕ) × ℕ => (encIn q).length) (fun q => (encIn q).length) :=
    .self
  have hbound : ∀ q consumed acc, consumed <+: List.range q.2 → inv q consumed acc →
      (encUnary acc).length ≤ (encIn q).length := by
    intro q _ acc _ hacc
    have h1 := length_le_encPair_left encPar encUnary q
    have h2 := length_le_encPair_left encUnary encUnary q.1
    simp only [encUnary_apply, List.length_replicate] at h2 ⊢
    exact le_trans hacc (le_trans h2 h1)
  exact (foldlWith_spec (encA := encUnary)
    (step := fun (par : ℕ × ℕ) (acc _ : ℕ) => modUnary (acc * par.2) par.1)
    hpar hlist hinit hstep inv hbase hpres hsize hbound).1

/-! ### Part 2: Vector Arithmetic, RREF, and Canonical Representatives on `List ℕ` -/

/-- Interpret a `List ℕ` as a vector in `Fin N → ZMod p` via `.getD i.val 0`. -/
@[expose] def listToVec {N : ℕ} (p : ℕ) (v : List ℕ) : Fin N → ZMod p :=
  fun i => (v.getD i.val 0 : ZMod p)

theorem listToVec_apply {N : ℕ} (p : ℕ) (v : List ℕ) (i : Fin N) :
    listToVec (N := N) p v i = (v.getD i.val 0 : ZMod p) := rfl

/-- Interpret a `List (ℕ × List ℕ)` RREF basis as a `List (Fin N × (Fin N → ZMod p))`. -/
@[expose] def basisToZMod {N : ℕ} (p : ℕ) (U : List (ℕ × List ℕ)) :
    List (Fin N × (Fin N → ZMod p)) :=
  U.filterMap fun row =>
    if h : row.1 < N then some (⟨row.1, h⟩, listToVec p row.2) else none

theorem basisToZMod_eq {N : ℕ} (p : ℕ) (U : List (ℕ × List ℕ)) :
    basisToZMod (N := N) p U =
      U.filterMap fun row =>
        if h : row.1 < N then some (⟨row.1, h⟩, listToVec p row.2) else none := rfl

/-- Coordinatewise addition modulo `p` on natural-number vector lists. -/
@[expose] def vecAddMod (p : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range u.length).map fun i => modUnary (u.getD i 0 + v.getD i 0) p

theorem vecAddMod_eq (p : ℕ) (u v : List ℕ) :
    vecAddMod p u v =
      (List.range u.length).map fun i => modUnary (u.getD i 0 + v.getD i 0) p := rfl

/-- Coordinatewise subtraction modulo `p` on natural-number vector lists. -/
@[expose] def vecSubMod (p : ℕ) (u v : List ℕ) : List ℕ :=
  (List.range u.length).map fun i => modUnary (u.getD i 0 + (p - modUnary (v.getD i 0) p)) p

/-- Scalar multiplication modulo `p` on natural-number vector lists. -/
@[expose] def vecSmulMod (p c : ℕ) (v : List ℕ) : List ℕ :=
  v.map fun x => modUnary (c * x) p

/-- Index of the first coordinate of `v` that is nonzero modulo `p`, if any. -/
@[expose] def firstNonzeroNat (p : ℕ) (v : List ℕ) : Option ℕ :=
  (List.range v.length).find? fun j => decide (modUnary (v.getD j 0) p ≠ 0)

theorem vecAddMod_length (p : ℕ) (u v : List ℕ) : (vecAddMod p u v).length = u.length := by
  simp [vecAddMod]

theorem vecSubMod_length (p : ℕ) (u v : List ℕ) : (vecSubMod p u v).length = u.length := by
  simp [vecSubMod]

theorem vecSmulMod_length (p c : ℕ) (v : List ℕ) : (vecSmulMod p c v).length = v.length := by
  simp [vecSmulMod]

theorem vecAddMod_mem_le (p : ℕ) (u v : List ℕ) : ∀ x ∈ vecAddMod p u v, x ≤ p := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact modUnary_le _ _

theorem vecSubMod_mem_le (p : ℕ) (u v : List ℕ) : ∀ x ∈ vecSubMod p u v, x ≤ p := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact modUnary_le _ _

theorem vecSmulMod_mem_le (p c : ℕ) (v : List ℕ) : ∀ x ∈ vecSmulMod p c v, x ≤ p := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact modUnary_le _ _

theorem listToVec_vecAddMod {N p : ℕ} (hp : 0 < p) {u v : List ℕ} (hu : u.length = N) :
    listToVec (N := N) p (vecAddMod p u v) = listToVec p u + listToVec p v := by
  funext i
  simp only [listToVec, Pi.add_apply, vecAddMod]
  have hilt : i.val < u.length := hu ▸ i.isLt
  rw [List.getD_eq_getElem _ _ (by simp [hilt])]
  simp only [List.getElem_map, List.getElem_range, modUnary_eq_mod hp, ZMod.natCast_mod,
    Nat.cast_add]

theorem listToVec_vecSubMod {N p : ℕ} (hp : 0 < p) {u v : List ℕ} (hu : u.length = N) :
    listToVec (N := N) p (vecSubMod p u v) = listToVec p u - listToVec p v := by
  funext i
  simp only [listToVec, Pi.sub_apply, vecSubMod]
  have hilt : i.val < u.length := hu ▸ i.isLt
  rw [List.getD_eq_getElem _ _ (by simp [hilt])]
  simp only [List.getElem_map, List.getElem_range, modUnary_eq_mod hp, ZMod.natCast_mod]
  have hle : v.getD i.val 0 % p ≤ p := (Nat.mod_lt _ hp).le
  rw [Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]
  ring

theorem listToVec_vecSmulMod {N p c : ℕ} (hp : 0 < p) {v : List ℕ} (hv : v.length = N) :
    listToVec (N := N) p (vecSmulMod p c v) = (c : ZMod p) • listToVec p v := by
  funext i
  simp only [listToVec, Pi.smul_apply, smul_eq_mul, vecSmulMod]
  have hilt : i.val < v.length := hv ▸ i.isLt
  rw [List.getD_eq_getElem _ _ (by simp [hilt]), List.getD_eq_getElem _ _ hilt]
  simp only [List.getElem_map, modUnary_eq_mod hp, ZMod.natCast_mod, Nat.cast_mul]

theorem firstNonzeroNat_eq {N p : ℕ} (hp : 0 < p) {v : List ℕ} (hv : v.length = N) :
    firstNonzeroNat p v = (firstNonzero (listToVec (N := N) p v)).map Fin.val := by
  unfold firstNonzeroNat
  rw [firstNonzero_eq, hv]
  have hrange : List.range N = (List.finRange N).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [hrange, List.find?_map]
  have hpred : (fun j : Fin N => decide (modUnary (v.getD j.val 0) p ≠ 0)) =
      fun j : Fin N => decide (listToVec (N := N) p v j ≠ 0) := by
    funext j
    simp only [modUnary_eq_mod hp, listToVec, ne_eq, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
  change (Option.map Fin.val ((List.finRange N).find?
    (fun j : Fin N => decide (modUnary (v.getD j.val 0) p ≠ 0)))) = _
  rw [hpred]

theorem computableInPolyTime_vecAddMod :
    ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => vecAddMod q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  let encIn := encPair encUnary (encPair (encList encUnary) (encList encUnary))
  have hp : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => q.1) encIn encUnary := fst _ _
  have hu : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => q.2.1) encIn (encList encUnary) :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => q.2.2) encIn (encList encUnary) :=
    (snd _ _).comp (snd _ _)
  unfold vecAddMod
  refine mapWithInput (range.comp ((length_list encUnary).comp hu)) ?_
  have hgi := listGetDWithInput (hu.comp (fst encIn encUnary)) (snd encIn encUnary) 0
  have hgj := listGetDWithInput (hv.comp (fst encIn encUnary)) (snd encIn encUnary) 0
  exact computableInPolyTime_modUnary_of_binary
    (binary_add' (unary_to_binary.comp hgi) (unary_to_binary.comp hgj))
    (hp.comp (fst encIn encUnary))

theorem computableInPolyTime_vecSubMod :
    ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => vecSubMod q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  let encIn := encPair encUnary (encPair (encList encUnary) (encList encUnary))
  have hp : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => q.1) encIn encUnary := fst _ _
  have hu : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => q.2.1) encIn (encList encUnary) :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun q : ℕ × List ℕ × List ℕ => q.2.2) encIn (encList encUnary) :=
    (snd _ _).comp (snd _ _)
  unfold vecSubMod
  refine mapWithInput (range.comp ((length_list encUnary).comp hu)) ?_
  have hgi := listGetDWithInput (hu.comp (fst encIn encUnary)) (snd encIn encUnary) 0
  have hgj := listGetDWithInput (hv.comp (fst encIn encUnary)) (snd encIn encUnary) 0
  have hp' := hp.comp (fst encIn encUnary)
  have hvmod := computableInPolyTime_modUnary hgj hp'
  have hsub := binary_sub' (unary_to_binary.comp hp') (unary_to_binary.comp hvmod)
  exact computableInPolyTime_modUnary_of_binary (binary_add' (unary_to_binary.comp hgi) hsub) hp'

theorem computableInPolyTime_vecSmulMod :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => vecSmulMod q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encUnary) (encList encUnary)
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.1) encIn encUnary :=
    (fst _ _).comp (fst _ _)
  have hc : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.2) encIn encUnary :=
    (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.2) encIn (encList encUnary) :=
    snd _ _
  unfold vecSmulMod
  refine mapWithInput hv ?_
  have hcB := unary_to_binary.comp (hc.comp (fst encIn encUnary))
  have hxB := unary_to_binary.comp (snd encIn encUnary)
  exact computableInPolyTime_modUnary_of_binary (binary_mul.comp (hcB.prod hxB))
    (hp.comp (fst encIn encUnary))

theorem computableInPolyTime_firstNonzeroNat :
    ComputableInPolyTime (fun q : ℕ × List ℕ => firstNonzeroNat q.1 q.2)
      (encPair encUnary (encList encUnary)) (encOption encUnary) := by
  let encIn := encPair encUnary (encList encUnary)
  have hp : ComputableInPolyTime (fun q : ℕ × List ℕ => q.1) encIn encUnary := fst _ _
  have hv : ComputableInPolyTime (fun q : ℕ × List ℕ => q.2) encIn (encList encUnary) := snd _ _
  unfold firstNonzeroNat
  refine findWithInput (range.comp ((length_list encUnary).comp hv)) ?_
  have hval := listGetDWithInput (hv.comp (fst encIn encUnary)) (snd encIn encUnary) 0
  have hmod := computableInPolyTime_modUnary hval (hp.comp (fst encIn encUnary))
  exact (bool_not.comp (unary_beq hmod (const 0))).of_enc_eq fun _ =>
    congrArg encBool (by rw [Bool.eq_iff_iff]; simp)

/-- Reduce `v` modulo a `List (ℕ × List ℕ)` RREF basis `U` over `ZMod p`. -/
@[expose] def reduceByBasisNat (p : ℕ) (U : List (ℕ × List ℕ)) (v : List ℕ) : List ℕ :=
  U.foldl (fun acc row => vecSubMod p acc (vecSmulMod p (acc.getD row.1 0) row.2))
    (v.map fun x => modUnary x p)

theorem reduceByBasisNat_length (p : ℕ) (U : List (ℕ × List ℕ)) (v : List ℕ) :
    (reduceByBasisNat p U v).length = v.length := by
  unfold reduceByBasisNat
  have haux : ∀ (U : List (ℕ × List ℕ)) (acc : List ℕ),
      (U.foldl (fun acc row =>
        vecSubMod p acc (vecSmulMod p (acc.getD row.1 0) row.2)) acc).length =
        acc.length := by
    intro U
    induction U with
    | nil => intro _; rfl
    | cons r Us ih => intro acc; rw [List.foldl_cons, ih, vecSubMod_length]
  simpa using haux U (v.map fun x => modUnary x p)

theorem reduceByBasisNat_mem_le (p : ℕ) (U : List (ℕ × List ℕ)) (v : List ℕ) :
    ∀ x ∈ reduceByBasisNat p U v, x ≤ p := by
  unfold reduceByBasisNat
  have haux : ∀ (U : List (ℕ × List ℕ)) (acc : List ℕ), (∀ x ∈ acc, x ≤ p) →
      ∀ x ∈ U.foldl (fun acc row => vecSubMod p acc (vecSmulMod p (acc.getD row.1 0) row.2)) acc,
        x ≤ p := by
    intro U
    induction U with
    | nil => intro acc h; exact h
    | cons r Us ih => intro acc _; exact ih _ (vecSubMod_mem_le _ _ _)
  exact haux U _ fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact modUnary_le y p

theorem listToVec_reduceByBasisNat {N p : ℕ} [Fact p.Prime]
    (U : List (ℕ × List ℕ)) (hU : ∀ row ∈ U, row.1 < N ∧ row.2.length = N)
    {v : List ℕ} (hv : v.length = N) :
    listToVec (N := N) p (reduceByBasisNat p U v) =
      reduceByBasis (basisToZMod (N := N) p U) (listToVec p v) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have haux : ∀ (U : List (ℕ × List ℕ)), (∀ row ∈ U, row.1 < N ∧ row.2.length = N) →
      ∀ (acc : List ℕ), acc.length = N →
        listToVec (N := N) p (U.foldl
            (fun acc row => vecSubMod p acc (vecSmulMod p (acc.getD row.1 0) row.2)) acc) =
          reduceByBasis (basisToZMod (N := N) p U) (listToVec p acc) := by
    intro U
    induction U with
    | nil => intro _ acc _; rfl
    | cons r Us ih =>
      intro hUr acc hacc
      have hr := hUr r List.mem_cons_self
      have hUs : ∀ row ∈ Us, row.1 < N ∧ row.2.length = N :=
        fun row hrow => hUr row (List.mem_cons_of_mem _ hrow)
      simp only [List.foldl_cons, basisToZMod, List.filterMap_cons, hr.1, ↓reduceDIte,
        reduceByBasis_eq]
      rw [ih hUs _ (by rw [vecSubMod_length, hacc])]
      congr 1
      rw [listToVec_vecSubMod hp hacc, listToVec_vecSmulMod hp hr.2]
      rfl
  unfold reduceByBasisNat
  rw [haux U hU _ (by simp [hv])]
  congr 1
  funext i
  simp only [listToVec]
  have hilt : i.val < v.length := hv ▸ i.isLt
  rw [List.getD_eq_getElem _ _ (by simp [hilt]), List.getD_eq_getElem _ _ hilt]
  simp [modUnary_eq_mod hp]

/-- Encoding for a `List (ℕ × List ℕ)` RREF basis. -/
@[expose] def encBasisNat : List (ℕ × List ℕ) ↪ List Bool :=
  encList (encPair encUnary (encList encUnary))

theorem computableInPolyTime_reduceByBasisNat :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => reduceByBasisNat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBasisNat) (encList encUnary)) (encList encUnary) := by
  let encIn := encPair (encPair encUnary encBasisNat) (encList encUnary)
  let encRow := encPair encUnary (encList encUnary)
  have hp : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.1)
      encIn encUnary := (fst _ _).comp (fst _ _)
  have hU : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.2)
      encIn (encList encRow) := ((snd _ _).comp (fst _ _)).of_enc_eq fun _ => rfl
  have hv : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.2)
      encIn (encList encUnary) := snd _ _
  have hinit : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.2.map fun x => modUnary x q.1.1)
      encIn (encList encUnary) :=
    mapWithInput hv
      (computableInPolyTime_modUnary (snd encIn encUnary) (hp.comp (fst encIn encUnary)))
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × List ℕ) × (ℕ × List ℕ) =>
        vecSubMod r.1.1 r.1.2 (vecSmulMod r.1.1 (r.1.2.getD r.2.1 0) r.2.2))
      (encPair (encPair encUnary (encList encUnary)) encRow) (encList encUnary) := by
    let encS := encPair (encPair encUnary (encList encUnary)) encRow
    have hpS : ComputableInPolyTime (fun r : (ℕ × List ℕ) × (ℕ × List ℕ) => r.1.1)
        encS encUnary := (fst _ _).comp (fst _ _)
    have haccS : ComputableInPolyTime (fun r : (ℕ × List ℕ) × (ℕ × List ℕ) => r.1.2)
        encS (encList encUnary) := (snd _ _).comp (fst _ _)
    have hpivS : ComputableInPolyTime (fun r : (ℕ × List ℕ) × (ℕ × List ℕ) => r.2.1)
        encS encUnary := (fst _ _).comp (snd _ _)
    have hrowS : ComputableInPolyTime (fun r : (ℕ × List ℕ) × (ℕ × List ℕ) => r.2.2)
        encS (encList encUnary) := (snd _ _).comp (snd _ _)
    have hc := listGetDWithInput haccS hpivS 0
    have hsmul := computableInPolyTime_vecSmulMod.comp ((hpS.prod hc).prod hrowS)
    exact computableInPolyTime_vecSubMod.comp (hpS.prod (haccS.prod hsmul))
  let inv : ((ℕ × List (ℕ × List ℕ)) × List ℕ) → List (ℕ × List ℕ) → List ℕ → Prop :=
    fun q _ acc => acc.length = q.2.length ∧ ∀ x ∈ acc, x ≤ q.1.1
  have hbase : ∀ q, inv q [] (q.2.map fun x => modUnary x q.1.1) := fun q =>
    ⟨by simp, fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact modUnary_le y q.1.1⟩
  have hpres : ∀ q consumed acc row, consumed ++ [row] <+: q.1.2 → inv q consumed acc →
      inv q (consumed ++ [row]) (vecSubMod q.1.1 acc (vecSmulMod q.1.1 (acc.getD row.1 0) row.2)) :=
    fun q _ acc row _ ⟨hlen, _⟩ => ⟨by rw [vecSubMod_length, hlen], vecSubMod_mem_le _ _ _⟩
  let sz : ((ℕ × List (ℕ × List ℕ)) × List ℕ) → ℕ := fun q =>
    let L := (encIn q).length
    L * (2 * L + 1)
  have hsz : PolyBounded (fun q => (encIn q).length) sz :=
    PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))
  have hbound : ∀ q consumed acc, consumed <+: q.1.2 → inv q consumed acc →
      (encList encUnary acc).length ≤ sz q := by
    intro q _ acc _ ⟨hlen, hmem⟩
    have hpL : q.1.1 ≤ (encIn q).length := by
      have h1 := length_le_encPair_left (encPair encUnary encBasisNat) (encList encUnary) q
      have h2 := length_le_encPair_left encUnary encBasisNat q.1
      simp only [encUnary_apply, List.length_replicate] at h2
      exact le_trans h2 h1
    have hvL : q.2.length ≤ (encIn q).length := by
      have h1 := length_le_encPair_right (encPair encUnary encBasisNat) (encList encUnary) q
      have h2 := length_le_length_encList encUnary q.2
      exact le_trans h2 h1
    have hle := length_encList_le encUnary acc (b := (encIn q).length) (fun x hx => by
      simp only [encUnary_apply, List.length_replicate]
      exact (hmem x hx).trans hpL)
    rw [hlen] at hle
    exact hle.trans (Nat.mul_le_mul_right _ hvL)
  exact (foldlWith_spec (encA := encRow)
    (step := fun (p : ℕ) (acc : List ℕ) (row : ℕ × List ℕ) =>
      vecSubMod p acc (vecSmulMod p (acc.getD row.1 0) row.2))
    hp hU hinit hstep inv hbase hpres hsz hbound).1

/-- Insert one vector `v` into an RREF basis `U` over `ZMod p`. -/
@[expose] def insertRREFNat (p : ℕ) (U : List (ℕ × List ℕ)) (v : List ℕ) : List (ℕ × List ℕ) :=
  let y := reduceByBasisNat p U v
  match firstNonzeroNat p y with
  | none => U
  | some j =>
      let u := vecSmulMod p (invModNat p (y.getD j 0)) y
      (U.map fun row => (row.1, vecSubMod p row.2 (vecSmulMod p (row.2.getD j 0) u))) ++ [(j, u)]

theorem insertRREFNat_wf {N p : ℕ} (U : List (ℕ × List ℕ))
    (hU : ∀ row ∈ U, row.1 < N ∧ row.2.length = N) {v : List ℕ} (hv : v.length = N) :
    ∀ row ∈ insertRREFNat p U v, row.1 < N ∧ row.2.length = N := by
  unfold insertRREFNat
  dsimp only
  set y := reduceByBasisNat p U v
  have hylen : y.length = N := by rw [reduceByBasisNat_length, hv]
  cases hfn : firstNonzeroNat p y with
  | none => exact hU
  | some j =>
    have hjlt : j < N := by
      have := List.mem_of_find?_eq_some hfn
      rw [List.mem_range, hylen] at this
      exact this
    intro row hrow
    rcases List.mem_append.mp hrow with hleft | hright
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hleft
      exact ⟨(hU r hr).1, by rw [vecSubMod_length, (hU r hr).2]⟩
    · obtain rfl := List.mem_singleton.mp hright
      exact ⟨hjlt, by rw [vecSmulMod_length, hylen]⟩

theorem basisToZMod_insertRREFNat {N p : ℕ} [Fact p.Prime] (U : List (ℕ × List ℕ))
    (hU : ∀ row ∈ U, row.1 < N ∧ row.2.length = N) {v : List ℕ} (hv : v.length = N) :
    basisToZMod (N := N) p (insertRREFNat p U v) =
      insertRREF (basisToZMod (N := N) p U) (listToVec p v) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold insertRREFNat
  rw [insertRREF_eq]
  dsimp only
  set y := reduceByBasisNat p U v
  have hylen : y.length = N := by rw [reduceByBasisNat_length, hv]
  have hyvec : listToVec (N := N) p y = reduceByBasis (basisToZMod p U) (listToVec p v) :=
    listToVec_reduceByBasisNat U hU hv
  have hfn_eq : firstNonzeroNat p y =
      (firstNonzero (reduceByBasis (basisToZMod (N := N) p U) (listToVec p v))).map Fin.val := by
    rw [← hyvec]; exact firstNonzeroNat_eq hp hylen
  cases hfn : firstNonzero (reduceByBasis (basisToZMod (N := N) p U) (listToVec p v)) with
  | none =>
    simp [hfn_eq, hfn]
  | some j =>
    rw [hfn_eq, hfn]
    simp only [Option.map_some]
    have hyj_ne : (y.getD j.val 0 : ZMod p) ≠ 0 := by
      have h1 := (firstNonzero_spec hfn).1
      rwa [← hyvec] at h1
    have hu_vec : listToVec (N := N) p (vecSmulMod p (invModNat p (y.getD j.val 0)) y) =
        (reduceByBasis (basisToZMod (N := N) p U) (listToVec p v) j)⁻¹ •
          reduceByBasis (basisToZMod (N := N) p U) (listToVec p v) := by
      rw [listToVec_vecSmulMod hp hylen, natCast_invModNat hyj_ne,
        ← show listToVec (N := N) p y j = (y.getD j.val 0 : ZMod p) from rfl, hyvec]
    have hmap_gen : ∀ (L : List (ℕ × List ℕ)) (u : List ℕ),
        (∀ row ∈ L, row.1 < N ∧ row.2.length = N) → u.length = N →
        basisToZMod (N := N) p
          (L.map fun row => (row.1, vecSubMod p row.2 (vecSmulMod p (row.2.getD j.val 0) u))) =
        (basisToZMod (N := N) p L).map fun row => (row.1, row.2 - row.2 j • listToVec p u) := by
      intro L u
      induction L with
      | nil => intro _ _; rfl
      | cons r Ls ih =>
        intro hLr hu
        have hr := hLr r List.mem_cons_self
        have hLs : ∀ row ∈ Ls, row.1 < N ∧ row.2.length = N :=
          fun row hrow => hLr row (List.mem_cons_of_mem _ hrow)
        simp only [List.map_cons, basisToZMod, List.filterMap_cons, hr.1, ↓reduceDIte]
        refine congrArg₂ List.cons ?_ (ih hLs hu)
        refine Prod.ext rfl ?_
        rw [listToVec_vecSubMod hp hr.2, listToVec_vecSmulMod hp hu]
        rfl
    have hmap := hmap_gen U (vecSmulMod p (invModNat p (y.getD j.val 0)) y) hU
      (by rw [vecSmulMod_length, hylen])
    rw [hu_vec] at hmap
    simp only [basisToZMod, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      j.isLt, ↓reduceDIte]
    rw [show List.filterMap _ (U.map _) = _ from hmap, hu_vec]
    rfl

theorem basisToZMod_length {N p : ℕ} (U : List (ℕ × List ℕ))
    (hU : ∀ row ∈ U, row.1 < N ∧ row.2.length = N) :
    (basisToZMod (N := N) p U).length = U.length := by
  induction U with
  | nil => rfl
  | cons r Us ih =>
    have hr := hU r List.mem_cons_self
    have hUs : ∀ row ∈ Us, row.1 < N ∧ row.2.length = N :=
      fun row hrow => hU row (List.mem_cons_of_mem _ hrow)
    simp only [basisToZMod, List.filterMap_cons, hr.1, ↓reduceDIte, List.length_cons]
    exact congrArg (· + 1) (ih hUs)

private def insertRREFStep (p : ℕ) (U : List (ℕ × List ℕ)) (y : List ℕ) (j : ℕ) :
    List (ℕ × List ℕ) :=
  let u := vecSmulMod p (invModNat p (y.getD j 0)) y
  (U.map fun row => (row.1, vecSubMod p row.2 (vecSmulMod p (row.2.getD j 0) u))) ++ [(j, u)]

private theorem computableInPolyTime_insertRREFStep :
    ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ =>
        insertRREFStep r.1.1.1 r.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair encUnary encBasisNat) (encList encUnary)) encUnary)
      encBasisNat := by
  let encRow := encPair encUnary (encList encUnary)
  let encIn := encPair (encPair encUnary encBasisNat) (encList encUnary)
  let encJ := encPair encIn encUnary
  have hpJ : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ => r.1.1.1)
      encJ encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hUJ : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ => r.1.1.2)
      encJ (encList encRow) := ((snd _ _).comp ((fst _ _).comp (fst _ _))).of_enc_eq fun _ => rfl
  have hyJ : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ => r.1.2)
      encJ (encList encUnary) := (snd _ _).comp (fst _ _)
  have hjJ : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ => r.2)
      encJ encUnary := snd _ _
  have hyj := listGetDWithInput hyJ hjJ 0
  have hinv := computableInPolyTime_invModNat.comp (hpJ.prod hyj)
  have hu := computableInPolyTime_vecSmulMod.comp ((hpJ.prod hinv).prod hyJ)
  have hmap : ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ =>
        let p := r.1.1.1; let U := r.1.1.2; let y := r.1.2; let j := r.2
        let u := vecSmulMod p (invModNat p (y.getD j 0)) y
        U.map fun row => (row.1, vecSubMod p row.2 (vecSmulMod p (row.2.getD j 0) u)))
      encJ (encList encRow) := by
    refine mapWithInput hUJ ?_
    let encJR := encPair encJ encRow
    have h1 := fst encJ encRow
    have h2 := snd encJ encRow
    have hpR := hpJ.comp h1
    have hjR := hjJ.comp h1
    have huR := hu.comp h1
    have hr1 : ComputableInPolyTime
        (fun s : (((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ) × (ℕ × List ℕ) => s.2.1)
        encJR encUnary := (fst encUnary (encList encUnary)).comp h2
    have hr2 : ComputableInPolyTime
        (fun s : (((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ) × (ℕ × List ℕ) => s.2.2)
        encJR (encList encUnary) := (snd encUnary (encList encUnary)).comp h2
    have hcoeff := listGetDWithInput hr2 hjR 0
    have hsmul := computableInPolyTime_vecSmulMod.comp ((hpR.prod hcoeff).prod huR)
    have hsub := computableInPolyTime_vecSubMod.comp (hpR.prod (hr2.prod hsmul))
    exact hr1.prod hsub
  have hsing : ComputableInPolyTime
      (fun r : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × ℕ =>
        let p := r.1.1.1; let y := r.1.2; let j := r.2
        [(j, vecSmulMod p (invModNat p (y.getD j 0)) y)]) encJ (encList encRow) :=
    (ComputableInPolyTime.cons encRow).comp ((hjJ.prod hu).prod (const []))
  exact ((listAppend encRow).comp (hmap.prod hsing)).of_enc_eq fun _ => rfl

private def insertRREFByY (p : ℕ) (U : List (ℕ × List ℕ)) (y : List ℕ) : List (ℕ × List ℕ) :=
  match firstNonzeroNat p y with
  | none => U
  | some j => insertRREFStep p U y j

private theorem computableInPolyTime_insertRREFByY :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => insertRREFByY q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBasisNat) (encList encUnary)) encBasisNat := by
  let encIn := encPair (encPair encUnary encBasisNat) (encList encUnary)
  have hp : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.1)
      encIn encUnary := (fst _ _).comp (fst _ _)
  have hU : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.2)
      encIn encBasisNat := (snd _ _).comp (fst _ _)
  have hy : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.2)
      encIn (encList encUnary) := snd _ _
  have hfn := computableInPolyTime_firstNonzeroNat.comp (hp.prod hy)
  exact (optionElimWithInput (body := fun q j => insertRREFStep q.1.1 q.1.2 q.2 j)
    hfn hU computableInPolyTime_insertRREFStep).of_enc_eq fun q => congrArg encBasisNat <| by
      simp only [Function.comp_apply]
      unfold insertRREFByY
      cases firstNonzeroNat q.1.1 q.2 <;> rfl

theorem computableInPolyTime_insertRREFNat :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => insertRREFNat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBasisNat) (encList encUnary)) encBasisNat := by
  let encIn := encPair (encPair encUnary encBasisNat) (encList encUnary)
  have hp : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.1)
      encIn encUnary := (fst _ _).comp (fst _ _)
  have hU : ComputableInPolyTime (fun q : (ℕ × List (ℕ × List ℕ)) × List ℕ => q.1.2)
      encIn encBasisNat := (snd _ _).comp (fst _ _)
  have hy := computableInPolyTime_reduceByBasisNat
  exact (computableInPolyTime_insertRREFByY.comp ((hp.prod hU).prod hy)).of_enc_eq fun q =>
    congrArg encBasisNat <| by
      unfold insertRREFNat insertRREFByY insertRREFStep
      rfl

/-- Five-vector RREF basis `rrefBasis [v₁, v₂, v₃, v₄, v₅]` on `List ℕ`. -/
@[expose] def rrefBasis5Nat (p : ℕ) (v₁ v₂ v₃ v₄ v₅ : List ℕ) : List (ℕ × List ℕ) :=
  let U₁ := insertRREFNat p [] v₁
  let U₂ := insertRREFNat p U₁ v₂
  let U₃ := insertRREFNat p U₂ v₃
  let U₄ := insertRREFNat p U₃ v₄
  insertRREFNat p U₄ v₅

theorem rrefBasis5Nat_wf {N p : ℕ} {v₁ v₂ v₃ v₄ v₅ : List ℕ}
    (h1 : v₁.length = N) (h2 : v₂.length = N) (h3 : v₃.length = N)
    (h4 : v₄.length = N) (h5 : v₅.length = N) :
    ∀ row ∈ rrefBasis5Nat p v₁ v₂ v₃ v₄ v₅, row.1 < N ∧ row.2.length = N := by
  unfold rrefBasis5Nat
  have hw1 := insertRREFNat_wf (p := p) [] (by simp) h1
  have hw2 := insertRREFNat_wf (p := p) _ hw1 h2
  have hw3 := insertRREFNat_wf (p := p) _ hw2 h3
  have hw4 := insertRREFNat_wf (p := p) _ hw3 h4
  exact insertRREFNat_wf (p := p) _ hw4 h5

theorem basisToZMod_rrefBasis5Nat {N p : ℕ} [Fact p.Prime] {v₁ v₂ v₃ v₄ v₅ : List ℕ}
    (h1 : v₁.length = N) (h2 : v₂.length = N) (h3 : v₃.length = N)
    (h4 : v₄.length = N) (h5 : v₅.length = N) :
    basisToZMod (N := N) p (rrefBasis5Nat p v₁ v₂ v₃ v₄ v₅) =
      rrefBasis [listToVec p v₁, listToVec p v₂, listToVec p v₃,
        listToVec p v₄, listToVec p v₅] := by
  have hw1 := insertRREFNat_wf (p := p) [] (by simp) h1
  have hw2 := insertRREFNat_wf (p := p) _ hw1 h2
  have hw3 := insertRREFNat_wf (p := p) _ hw2 h3
  have hw4 := insertRREFNat_wf (p := p) _ hw3 h4
  unfold rrefBasis5Nat
  rw [rrefBasis_eq]
  dsimp only
  simp only [List.foldl_cons, List.foldl_nil]
  rw [basisToZMod_insertRREFNat _ hw4 h5, basisToZMod_insertRREFNat _ hw3 h4,
    basisToZMod_insertRREFNat _ hw2 h3, basisToZMod_insertRREFNat _ hw1 h2,
    basisToZMod_insertRREFNat [] (by simp) h1]
  rfl

private abbrev RREF5In : Type := ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ

private theorem computableInPolyTime_insertRREFNat_comp {γ : Type} {enc : γ ↪ List Bool}
    {fp : γ → ℕ} {fU : γ → List (ℕ × List ℕ)} {fv : γ → List ℕ}
    (hp : ComputableInPolyTime fp enc encUnary)
    (hU : ComputableInPolyTime fU enc encBasisNat)
    (hv : ComputableInPolyTime fv enc (encList encUnary)) :
    ComputableInPolyTime (fun a => insertRREFNat (fp a) (fU a) (fv a)) enc encBasisNat :=
  (computableInPolyTime_insertRREFNat.comp ((hp.prod hU).prod hv)).of_enc_eq fun _ =>
    congrArg encBasisNat rfl

theorem computableInPolyTime_rrefBasis5Nat :
    ComputableInPolyTime
      (fun q : ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ =>
        rrefBasis5Nat q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
      (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
        (encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))))))
      encBasisNat := by
  let encL := encList encUnary
  let encIn := encPair encUnary (encPair encL (encPair encL (encPair encL (encPair encL encL))))
  have hp : ComputableInPolyTime (fun q : RREF5In => q.1) encIn encUnary := fst _ _
  have hv1 : ComputableInPolyTime (fun q : RREF5In => q.2.1) encIn encL := (fst _ _).comp (snd _ _)
  have hv2 : ComputableInPolyTime (fun q : RREF5In => q.2.2.1) encIn encL :=
    (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hv3 : ComputableInPolyTime (fun q : RREF5In => q.2.2.2.1) encIn encL :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))
  have hv4 : ComputableInPolyTime (fun q : RREF5In => q.2.2.2.2.1) encIn encL :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hv5 : ComputableInPolyTime (fun q : RREF5In => q.2.2.2.2.2) encIn encL :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))
  have hU1 := computableInPolyTime_insertRREFNat_comp hp (const []) hv1
  have hU2 := computableInPolyTime_insertRREFNat_comp hp hU1 hv2
  have hU3 := computableInPolyTime_insertRREFNat_comp hp hU2 hv3
  have hU4 := computableInPolyTime_insertRREFNat_comp hp hU3 hv4
  exact (computableInPolyTime_insertRREFNat_comp hp hU4 hv5).of_enc_eq fun _ =>
    congrArg encBasisNat rfl

/-- Canonical representative `canonRepNat p U w z : Bool × List ℕ`. -/
@[expose] def canonRepNat (p : ℕ) (U : List (ℕ × List ℕ)) (w z : List ℕ) : Bool × List ℕ :=
  let y := reduceByBasisNat p U (vecSubMod p z w)
  match firstNonzeroNat p y with
  | none => (false, List.replicate z.length 0)
  | some j => (true, vecSmulMod p (invModNat p (y.getD j 0)) y)

theorem canonRepNat_length (p : ℕ) (U : List (ℕ × List ℕ)) (w z : List ℕ) :
    (canonRepNat p U w z).2.length = z.length := by
  unfold canonRepNat
  dsimp only
  cases firstNonzeroNat p (reduceByBasisNat p U (vecSubMod p z w))
  · simp
  · simp [vecSmulMod_length, reduceByBasisNat_length, vecSubMod_length]

theorem canonRepNat_mem_lt {p : ℕ} (hp : 0 < p) (U : List (ℕ × List ℕ)) (w z : List ℕ) :
    ∀ x ∈ (canonRepNat p U w z).2, x < p := by
  unfold canonRepNat
  dsimp only
  cases firstNonzeroNat p (reduceByBasisNat p U (vecSubMod p z w))
  · intro x hx; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx; exact hp
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact modUnary_lt hp

theorem canonRepNat_eq_canonRep {N p : ℕ} [Fact p.Prime] (U : List (ℕ × List ℕ))
    (hU : ∀ row ∈ U, row.1 < N ∧ row.2.length = N) {w z : List ℕ}
    (_hw : w.length = N) (hz : z.length = N) :
    (canonRepNat p U w z).1 =
        (canonRep (basisToZMod (N := N) p U) (listToVec p w) (listToVec p z)).1 ∧
      listToVec (N := N) p (canonRepNat p U w z).2 =
        (canonRep (basisToZMod (N := N) p U) (listToVec p w) (listToVec p z)).2 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold canonRepNat
  rw [canonRep_eq]
  dsimp only
  set y := reduceByBasisNat p U (vecSubMod p z w)
  have hylen : y.length = N := by rw [reduceByBasisNat_length, vecSubMod_length, hz]
  have hyvec : listToVec (N := N) p y =
      reduceByBasis (basisToZMod p U) (listToVec p z - listToVec p w) := by
    rw [listToVec_reduceByBasisNat U hU (by rw [vecSubMod_length, hz]),
      listToVec_vecSubMod hp hz]
  have hfn_eq : firstNonzeroNat p y =
      (firstNonzero (reduceByBasis (basisToZMod (N := N) p U)
        (listToVec p z - listToVec p w))).map Fin.val := by
    rw [← hyvec]; exact firstNonzeroNat_eq hp hylen
  cases hfn : firstNonzero (reduceByBasis (basisToZMod (N := N) p U)
      (listToVec p z - listToVec p w)) with
  | none =>
    rw [hfn_eq, hfn]
    refine ⟨rfl, ?_⟩
    funext i
    simp [listToVec, hz]
  | some j =>
    rw [hfn_eq, hfn]
    simp only [Option.map_some]
    refine ⟨trivial, ?_⟩
    have hyj_ne : (y.getD j.val 0 : ZMod p) ≠ 0 := by
      have h1 := (firstNonzero_spec hfn).1
      rwa [← hyvec] at h1
    rw [listToVec_vecSmulMod hp hylen, natCast_invModNat hyj_ne,
      ← show listToVec (N := N) p y j = (y.getD j.val 0 : ZMod p) from rfl, hyvec]

private def canonRepStep (p : ℕ) (y : List ℕ) (j : ℕ) : Bool × List ℕ :=
  (true, vecSmulMod p (invModNat p (y.getD j 0)) y)

private def canonRepByY (p : ℕ) (y : List ℕ) : Bool × List ℕ :=
  match firstNonzeroNat p y with
  | none => (false, List.replicate y.length 0)
  | some j => canonRepStep p y j

private theorem computableInPolyTime_canonRepNone :
    ComputableInPolyTime (fun q : ℕ × List ℕ => (false, List.replicate q.2.length 0))
      (encPair encUnary (encList encUnary)) (encPair encBool (encList encUnary)) := by
  let encIn := encPair encUnary (encList encUnary)
  have hy : ComputableInPolyTime (fun q : ℕ × List ℕ => q.2) encIn (encList encUnary) := snd _ _
  have hrep : ComputableInPolyTime
      (fun q : ℕ × List ℕ => List.replicate q.2.length 0) encIn (encList encUnary) := by
    have h := mapWithInput (f := fun _ _ => (0 : ℕ))
      (range.comp ((length_list encUnary).comp hy)) (const (encOut := encUnary) 0)
    exact h.of_enc_eq fun q => congrArg (encList encUnary) (by simp [List.map_const'])
  exact ((const false).prod hrep).of_enc_eq fun _ =>
    congrArg (encPair encBool (encList encUnary)) rfl

private theorem computableInPolyTime_canonRepStep :
    ComputableInPolyTime (fun r : (ℕ × List ℕ) × ℕ => canonRepStep r.1.1 r.1.2 r.2)
      (encPair (encPair encUnary (encList encUnary)) encUnary)
      (encPair encBool (encList encUnary)) := by
  let encIn := encPair encUnary (encList encUnary)
  have hp' : ComputableInPolyTime (fun r : (ℕ × List ℕ) × ℕ => r.1.1)
      (encPair encIn encUnary) encUnary := (fst _ _).comp (fst encIn encUnary)
  have hy' : ComputableInPolyTime (fun r : (ℕ × List ℕ) × ℕ => r.1.2)
      (encPair encIn encUnary) (encList encUnary) := (snd _ _).comp (fst encIn encUnary)
  have hj' : ComputableInPolyTime (fun r : (ℕ × List ℕ) × ℕ => r.2)
      (encPair encIn encUnary) encUnary := snd encIn encUnary
  have hyj := listGetDWithInput hy' hj' 0
  have hinv := computableInPolyTime_invModNat.comp (hp'.prod hyj)
  have hvec := computableInPolyTime_vecSmulMod.comp ((hp'.prod hinv).prod hy')
  exact ((const true).prod hvec).of_enc_eq fun _ =>
    congrArg (encPair encBool (encList encUnary)) rfl

private theorem computableInPolyTime_canonRepByY :
    ComputableInPolyTime (fun q : ℕ × List ℕ => canonRepByY q.1 q.2)
      (encPair encUnary (encList encUnary)) (encPair encBool (encList encUnary)) := by
  have hfn := computableInPolyTime_firstNonzeroNat
  have hcond := optionIsSome hfn
  have hj := optionGetDWithInput hfn (const 0)
  have hthen := computableInPolyTime_canonRepStep.comp (id'.prod hj)
  exact (hcond.ite' hthen computableInPolyTime_canonRepNone).of_enc_eq fun q =>
    congrArg (encPair encBool (encList encUnary)) <| by
      simp only [Function.comp_apply]
      unfold canonRepByY
      cases firstNonzeroNat q.1 q.2 <;> rfl

theorem computableInPolyTime_canonRepNat :
    ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × List ℕ =>
        canonRepNat q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encBasisNat) (encList encUnary)) (encList encUnary))
      (encPair encBool (encList encUnary)) := by
  let encIn := encPair (encPair (encPair encUnary encBasisNat) (encList encUnary))
    (encList encUnary)
  have hp : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × List ℕ => q.1.1.1)
      encIn encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hU : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × List ℕ => q.1.1.2)
      encIn encBasisNat := (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hw : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × List ℕ => q.1.2)
      encIn (encList encUnary) := (snd _ _).comp (fst _ _)
  have hz : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × List ℕ)) × List ℕ) × List ℕ => q.2)
      encIn (encList encUnary) := snd _ _
  have hsub := computableInPolyTime_vecSubMod.comp (hp.prod (hz.prod hw))
  have hy := computableInPolyTime_reduceByBasisNat.comp ((hp.prod hU).prod hsub)
  exact (computableInPolyTime_canonRepByY.comp (hp.prod hy)).of_enc_eq fun q =>
    congrArg (encPair encBool (encList encUnary)) <| by
      simp only [Function.comp_apply]
      unfold canonRepNat canonRepByY canonRepStep
      dsimp only
      have hlen : (reduceByBasisNat q.1.1.1 q.1.1.2 (vecSubMod q.1.1.1 q.2 q.1.2)).length =
          q.2.length := by rw [reduceByBasisNat_length, vecSubMod_length]
      rw [hlen]

/-- Point in `B(e)` at coordinate list `t` (`length = U.length + 1`): `w + ∑ t_i U_i + t_r e`. -/
@[expose] def pointOfCoordsNat (p : ℕ) (U : List (ℕ × List ℕ)) (w e t : List ℕ) : List ℕ :=
  let base := U.zipIdx.foldl
    (fun acc row => vecAddMod p acc (vecSmulMod p (t.getD row.2 0) row.1.2))
    (w.map fun x => modUnary x p)
  vecAddMod p base (vecSmulMod p (t.getD U.length 0) e)

theorem pointOfCoordsNat_eq (p : ℕ) (U : List (ℕ × List ℕ)) (w e t : List ℕ) :
    pointOfCoordsNat p U w e t =
      let base := U.zipIdx.foldl
        (fun acc row => vecAddMod p acc (vecSmulMod p (t.getD row.2 0) row.1.2))
        (w.map fun x => modUnary x p)
      vecAddMod p base (vecSmulMod p (t.getD U.length 0) e) := rfl

theorem pointOfCoordsNat_length (p : ℕ) (U : List (ℕ × List ℕ)) (w e t : List ℕ) :
    (pointOfCoordsNat p U w e t).length = w.length := by
  unfold pointOfCoordsNat
  have haux : ∀ (L : List ((ℕ × List ℕ) × ℕ)) (acc : List ℕ),
      (L.foldl (fun acc row =>
        vecAddMod p acc (vecSmulMod p (t.getD row.2 0) row.1.2)) acc).length =
        acc.length := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons _ Ls ih => intro acc; rw [List.foldl_cons, ih, vecAddMod_length]
  rw [vecAddMod_length, haux, List.length_map]

theorem listToVec_pointOfCoordsNat {N p : ℕ} [Fact p.Prime] (U : List (ℕ × List ℕ))
    (hU : ∀ row ∈ U, row.1 < N ∧ row.2.length = N) {w e t : List ℕ}
    (hw : w.length = N) (he : e.length = N) :
    listToVec (N := N) p (pointOfCoordsNat p U w e t) =
      pointOfCoords (basisToZMod (N := N) p U) (listToVec p w) (listToVec p e)
        (fun i => (t.getD i.val 0 : ZMod p)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlenU : (basisToZMod (N := N) p U).length = U.length := basisToZMod_length U hU
  have hfold : ∀ (L : List (ℕ × List ℕ)), (∀ row ∈ L, row.1 < N ∧ row.2.length = N) →
      ∀ (acc : List ℕ), acc.length = N →
        listToVec (N := N) p (L.zipIdx.foldl
            (fun acc row => vecAddMod p acc (vecSmulMod p (t.getD row.2 0) row.1.2)) acc) =
          listToVec p acc +
            ∑ i : Fin L.length, (t.getD i.val 0 : ZMod p) • listToVec p (L[i]).2 := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro _ acc _; simp
    | append_singleton L r ih =>
      intro hLr acc hacc
      have hL : ∀ row ∈ L, row.1 < N ∧ row.2.length = N :=
        fun row hrow => hLr row (List.mem_append_left _ hrow)
      have hr : r.1 < N ∧ r.2.length = N := hLr r (by simp)
      have hlen_acc : (L.zipIdx.foldl
          (fun acc row => vecAddMod p acc (vecSmulMod p (t.getD row.2 0) row.1.2)) acc).length =
            N := by
        have hlen_f : ∀ (M : List ((ℕ × List ℕ) × ℕ)) (a : List ℕ),
            (M.foldl (fun a row =>
              vecAddMod p a (vecSmulMod p (t.getD row.2 0) row.1.2)) a).length =
              a.length := by
          intro M; induction M with
          | nil => intro _; rfl
          | cons _ Ms ihM => intro a; rw [List.foldl_cons, ihM, vecAddMod_length]
        rw [hlen_f, hacc]
      rw [List.zipIdx_append, List.foldl_append, List.zipIdx_singleton, List.foldl_cons,
        List.foldl_nil, listToVec_vecAddMod hp hlen_acc, listToVec_vecSmulMod hp hr.2,
        ih hL acc hacc]
      have hlen_eq : (L ++ [r]).length = L.length + 1 := by simp
      let eqv : Fin (L ++ [r]).length ≃ Fin (L.length + 1) := finCongr hlen_eq
      have hsum : (∑ i : Fin (L ++ [r]).length,
          (t.getD i.val 0 : ZMod p) • listToVec (N := N) p ((L ++ [r])[i]).2) =
          ∑ i : Fin (L.length + 1),
            (t.getD i.val 0 : ZMod p) • listToVec (N := N) p ((L ++ [r])[i.val]'(by omega)).2 :=
        Fintype.sum_equiv eqv _ _ (fun _ => rfl)
      rw [hsum, Fin.sum_univ_castSucc, add_assoc]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hgi : (L ++ [r])[i.val]'(by omega) = L[i.val]'i.isLt := List.getElem_append_left i.isLt
        simp only [Fin.val_castSucc, hgi]; rfl
      · have hgr : (L ++ [r])[L.length]'(by omega) = r := by
          simp [List.getElem_append_right le_rfl]
        simp only [Fin.val_last, hgr, Nat.zero_add]
  unfold pointOfCoordsNat
  rw [pointOfCoords_eq]
  have hinit_len : (w.map fun x => modUnary x p).length = N := by simp [hw]
  have hbase_len : (U.zipIdx.foldl
      (fun acc row => vecAddMod p acc (vecSmulMod p (t.getD row.2 0) row.1.2))
      (w.map fun x => modUnary x p)).length = N := by
    have haux : ∀ (M : List ((ℕ × List ℕ) × ℕ)) (a : List ℕ),
        (M.foldl (fun a row => vecAddMod p a (vecSmulMod p (t.getD row.2 0) row.1.2)) a).length =
          a.length := by
      intro M; induction M with
      | nil => intro _; rfl
      | cons _ Ms ihM => intro a; rw [List.foldl_cons, ihM, vecAddMod_length]
    rw [haux, hinit_len]
  rw [listToVec_vecAddMod hp hbase_len, listToVec_vecSmulMod hp he, hfold U hU _ hinit_len]
  have hwmod : listToVec (N := N) p (w.map fun x => modUnary x p) = listToVec p w := by
    funext i; simp only [listToVec]
    have hilt : i.val < w.length := hw ▸ i.isLt
    rw [List.getD_eq_getElem _ _ (by simp [hilt]), List.getD_eq_getElem _ _ hilt]
    simp [modUnary_eq_mod hp]
  rw [hwmod]
  congr 1
  · congr 1
    let eqv : Fin U.length ≃ Fin (basisToZMod (N := N) p U).length := finCongr hlenU.symm
    refine Fintype.sum_equiv eqv _ _ fun i => ?_
    have hget : ((basisToZMod (N := N) p U)[eqv i]).2 = listToVec (N := N) p (U[i]).2 := by
      have haux : ∀ (L : List (ℕ × List ℕ)) (hL : ∀ row ∈ L, row.1 < N ∧ row.2.length = N),
          ∀ (idx : ℕ) (hidx : idx < L.length),
            ((basisToZMod (N := N) p L)[idx]'(by rw [basisToZMod_length L hL]; exact hidx)).2 =
              listToVec (N := N) p (L[idx]'hidx).2 := by
        intro L
        induction L with
        | nil => intro _ idx hidx; simp at hidx
        | cons r Ls ih =>
          intro hLr idx hidx
          have hr := hLr r List.mem_cons_self
          have hLs : ∀ row ∈ Ls, row.1 < N ∧ row.2.length = N :=
            fun row hrow => hLr row (List.mem_cons_of_mem _ hrow)
          cases idx with
          | zero => simp [basisToZMod, hr.1]
          | succ idx' =>
            simp only [basisToZMod, List.filterMap_cons, hr.1, ↓reduceDIte, List.getElem_cons_succ]
            exact ih hLs idx' (Nat.lt_of_succ_lt_succ hidx)
      exact haux U hU i.val i.isLt
    rw [hget]; rfl
  · simp [Fin.val_last, hlenU]

theorem computableInPolyTime_pointOfCoordsNat :
    ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ =>
        pointOfCoordsNat q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair encUnary encBasisNat)
        (encPair (encList encUnary) (encList encUnary))) (encList encUnary))
      (encList encUnary) := by
  let encL := encList encUnary
  let encIn := encPair (encPair (encPair encUnary encBasisNat) (encPair encL encL)) encL
  let encRow := encPair encUnary encL
  let encPar := encPair encUnary encL
  have hp : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ => q.1.1.1) encIn encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hU : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ => q.1.1.2)
      encIn (encList encRow) :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hw : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ => q.1.2.1) encIn encL :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have he : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ => q.1.2.2) encIn encL :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have ht : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ => q.2) encIn encL :=
    snd _ _
  have hlist : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ => q.1.1.2.zipIdx)
      encIn (encList (encPair encRow encUnary)) := by
    have hU' : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ => q.1.1.2)
        encIn (encList encRow) := hU.of_enc_eq fun _ => rfl
    have hlenU := (length_list encRow).comp hU'
    have hmap := mapWithInput (f := fun q i => (q.1.1.2.getD i (0, []), i)) (range.comp hlenU)
      ((listGetDWithInput (hU'.comp (fst encIn encUnary)) (snd encIn encUnary) (0, [])).prod
        (snd encIn encUnary))
    refine hmap.of_enc_eq fun q => congrArg (encList (encPair encRow encUnary)) ?_
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zipIdx] at hi
    simp only [Function.comp_apply]
    rw [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add,
      List.getD_eq_getElem _ _ hi]
  have hinit := mapWithInput (f := fun q x => modUnary x q.1.1.1) hw
    (computableInPolyTime_modUnary (snd encIn encUnary) (hp.comp (fst encIn encUnary)))
  have hstep : ComputableInPolyTime
      (fun r : ((ℕ × List ℕ) × List ℕ) × ((ℕ × List ℕ) × ℕ) =>
        vecAddMod r.1.1.1 r.1.2 (vecSmulMod r.1.1.1 (r.1.1.2.getD r.2.2 0) r.2.1.2))
      (encPair (encPair encPar encL) (encPair encRow encUnary)) encL := by
    let encS := encPair (encPair encPar encL) (encPair encRow encUnary)
    have hpS := (fst encUnary encL).comp
      ((fst encPar encL).comp (fst (encPair encPar encL) (encPair encRow encUnary)))
    have htS := (snd encUnary encL).comp
      ((fst encPar encL).comp (fst (encPair encPar encL) (encPair encRow encUnary)))
    have haccS := (snd encPar encL).comp (fst (encPair encPar encL) (encPair encRow encUnary))
    have hidxS := (snd encRow encUnary).comp (snd (encPair encPar encL) (encPair encRow encUnary))
    have hrowS := (snd encUnary encL).comp
      ((fst encRow encUnary).comp (snd (encPair encPar encL) (encPair encRow encUnary)))
    have hti := listGetDWithInput htS hidxS 0
    have hsmul := computableInPolyTime_vecSmulMod.comp ((hpS.prod hti).prod hrowS)
    exact computableInPolyTime_vecAddMod.comp (hpS.prod (haccS.prod hsmul))
  let inv : (((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ) →
      List ((ℕ × List ℕ) × ℕ) → List ℕ → Prop :=
    fun q _ acc => acc.length = q.1.2.1.length ∧ ∀ x ∈ acc, x ≤ q.1.1.1
  have hbase : ∀ q, inv q [] (q.1.2.1.map fun x => modUnary x q.1.1.1) := fun q =>
    ⟨by simp, fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact modUnary_le y q.1.1.1⟩
  have hpres : ∀ q consumed acc row, consumed ++ [row] <+: q.1.1.2.zipIdx → inv q consumed acc →
      inv q (consumed ++ [row])
        (vecAddMod q.1.1.1 acc (vecSmulMod q.1.1.1 (q.2.getD row.2 0) row.1.2)) :=
    fun q _ acc row _ ⟨hlen, _⟩ => ⟨by rw [vecAddMod_length, hlen], vecAddMod_mem_le _ _ _⟩
  let sz : (((ℕ × List (ℕ × List ℕ)) × (List ℕ × List ℕ)) × List ℕ) → ℕ := fun q =>
    let L := (encIn q).length; L * (2 * L + 1)
  have hsz : PolyBounded (fun q => (encIn q).length) sz :=
    PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))
  have hbound : ∀ q consumed acc, consumed <+: q.1.1.2.zipIdx → inv q consumed acc →
      (encList encUnary acc).length ≤ sz q := by
    intro q _ acc _ ⟨hlen, hmem⟩
    have hpL : q.1.1.1 ≤ (encIn q).length := by
      have h1 := length_le_encPair_left (encPair (encPair encUnary encBasisNat) (encPair encL encL))
        encL q
      have h2 := length_le_encPair_left (encPair encUnary encBasisNat) (encPair encL encL) q.1
      have h3 := length_le_encPair_left encUnary encBasisNat q.1.1
      simp only [encUnary_apply, List.length_replicate] at h3
      exact le_trans h3 (le_trans h2 h1)
    have hwL : q.1.2.1.length ≤ (encIn q).length := by
      have h1 := length_le_encPair_left (encPair (encPair encUnary encBasisNat) (encPair encL encL))
        encL q
      have h2 := length_le_encPair_right (encPair encUnary encBasisNat) (encPair encL encL) q.1
      have h3 := length_le_encPair_left encL encL q.1.2
      have h4 := length_le_length_encList encUnary q.1.2.1
      exact le_trans h4 (le_trans h3 (le_trans h2 h1))
    have hle := length_encList_le encUnary acc (b := (encIn q).length) (fun x hx => by
      simp only [encUnary_apply, List.length_replicate]
      exact (hmem x hx).trans hpL)
    rw [hlen] at hle
    exact hle.trans (Nat.mul_le_mul_right _ hwL)
  have hbaseFold := (foldlWith_spec (encA := encPair encRow encUnary)
    (step := fun (par : ℕ × List ℕ) (acc : List ℕ) (row : (ℕ × List ℕ) × ℕ) =>
      vecAddMod par.1 acc (vecSmulMod par.1 (par.2.getD row.2 0) row.1.2))
    (hp.prod ht) hlist hinit hstep inv hbase hpres hsz hbound).1
  have htr := listGetDWithInput ht ((length_list encRow).comp hU) 0
  have hlast := computableInPolyTime_vecSmulMod.comp ((hp.prod htr).prod he)
  exact computableInPolyTime_vecAddMod.comp (hp.prod (hbaseFold.prod hlast))


end Papers.arxiv_2403_02543
