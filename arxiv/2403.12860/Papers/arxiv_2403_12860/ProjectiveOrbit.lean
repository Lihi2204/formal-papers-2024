module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Saaltink, "Mutually orthogoval
   projective and affine spaces", arXiv:2403.12860 (v1), https://arxiv.org/abs/2403.12860. Original
   paper copyright (c) 2024 Mark Saaltink, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2403_12860.KroneckerField
public import Papers.arxiv_2403_12860.ProjectiveSymmetry

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Orbit-Closure Certificates for Projective Power Maps

`InOrbitClosure` linear-independence preservation and binary-search-tree (`PackTree`) diameter-1
orbit-covering certificates on `AdjoinRoot (kroneckerModPoly p base d R)` (combined with symmetry
reductions from `ProjectiveSymmetry`) for Mark Saaltink, *Mutually orthogoval projective and affine
spaces* (`arXiv:2403.12860v1`), formalized under standard Lean axioms.

## Main declarations

- Orbit-certificate evaluators: `PackTree`, `PackTree.mem`, `PackTree.all`, `powCharFast`,
  `powSubfieldFast`, `checkMooreElem`, `checkMooreTree`, `checkRepNode`, `checkRepTree`,
  `checkCovNode`, `checkCovTree`, `anyFrobStep`, `anyFrobMem`, `checkOrbSlice`,
  `checkExpStep`, `checkExpPowers`, `checkExpReduction`.
- Split-tree assembly and master theorems: `checkOrbSlice_succ`, `checkMooreTree_node`,
  `exists_pg_and_orths_of_packed`, `exists_pg_and_orths_of_packed_f4`.

## Source correspondence

- `higher-dimensions.tex`, Section 3 (`\label{thm:big-sets-pg}`,
  lines 365–395).

-/

namespace Papers.arxiv_2403_12860

@[expose] public section

/-! ### 1. Exposed Binary-Search Tree and Orbit-Certificate Kernel Evaluators -/

/-- Binary-search tree used to index normalized packed finite-field certificates. -/
inductive PackTree (α : Type*) where
  | leaf : PackTree α
  | node : α → PackTree α → PackTree α → PackTree α

/-- Keyed binary-search lookup on a `PackTree`. -/
def PackTree.mem {α : Type*} (key : α → ℕ) (x : ℕ) : PackTree α → Option α
  | .leaf => none
  | .node v l r =>
    if x == key v then some v
    else if x < key v then PackTree.mem key x l
    else PackTree.mem key x r

/-- Boolean conjunction of `P` over all nodes of a `PackTree`. -/
def PackTree.all {α : Type*} (P : α → Bool) : PackTree α → Bool
  | .leaf => true
  | .node v l r => P v && PackTree.all P l && PackTree.all P r

/-- Fast Frobenius `x ↦ x ^ p` in Kronecker-packed representation. -/
def powCharFast (p base d R topShift topLoShift x : ℕ) : ℕ :=
  if p == 2 then
    mulPackedFast 2 base d R topShift topLoShift x x
  else if p == 3 then
    forceNat (mulPackedFast 3 base d R topShift topLoShift x x) fun x2 =>
      mulPackedFast 3 base d R topShift topLoShift x x2
  else if p == 5 then
    forceNat (mulPackedFast 5 base d R topShift topLoShift x x) fun x2 =>
      forceNat (mulPackedFast 5 base d R topShift topLoShift x2 x2) fun x4 =>
        mulPackedFast 5 base d R topShift topLoShift x x4
  else
    powPackedFast p base d R topShift topLoShift (p + 1) x p

/-- Fast subfield Frobenius `x ↦ x ^ q` for `q = p ^ e` (`e = 1` or `e = 2`). -/
def powSubfieldFast (p base d R topShift topLoShift e x : ℕ) : ℕ :=
  forceNat (powCharFast p base d R topShift topLoShift x) fun xp =>
    if e == 2 then powCharFast p base d R topShift topLoShift xp else xp

/-- Checks the Moore-determinant condition on a single packed seed `u` across all exponents in
`exps` using `pow2Arr` + `powFromList`. -/
def checkMooreElem (p base d R e len : ℕ) (exps : List ℕ) (u : ℕ) : Bool :=
  if !isNormPacked p base d u then false
  else
    let topShift := base ^ (2 * d - 2)
    let topLoShift := base ^ (d - 2)
    let u1 := addPacked p base d u 1
    let psU := pow2Arr p base d R topShift topLoShift len u
    let psU1 := pow2Arr p base d R topShift topLoShift len u1
    exps.all fun exp =>
      forceNat (powFromList p base d R topShift topLoShift psU exp 1) fun y =>
      forceNat (powFromList p base d R topShift topLoShift psU1 exp 1) fun z =>
      forceNat (powSubfieldFast p base d R topShift topLoShift e y) fun yq =>
      forceNat (powSubfieldFast p base d R topShift topLoShift e z) fun zq =>
      forceNat (subPacked p base d yq y) fun dy =>
      forceNat (subPacked p base d zq z) fun dz =>
      forceNat (powSubfieldFast p base d R topShift topLoShift e dy) fun dyq =>
      forceNat (powSubfieldFast p base d R topShift topLoShift e dz) fun dzq =>
      forceNat (mulPackedFast p base d R topShift topLoShift dzq dy) fun lhs =>
      forceNat (mulPackedFast p base d R topShift topLoShift dyq dz) fun rhs =>
        lhs != rhs

/-- Checks every seed in `seedTree` across `exps`. -/
def checkMooreTree (p base d R e len : ℕ) (exps : List ℕ) (seedTree : PackTree ℕ) : Bool :=
  seedTree.all (checkMooreElem p base d R e len exps)

/-- Checks a single node `(r, s, mode)` of `repTree` against `seedTree`:
`mode = 0` (`r == s`), `mode = 1` (`-1 - r == s`), `mode = 2` (`(-1 - r) * s == 1`). -/
def checkRepNode (p base d R : ℕ) (seedTree : PackTree ℕ) (v : ℕ × ℕ × ℕ) : Bool :=
  let r := v.1
  let s := v.2.1
  let mode := v.2.2
  if !isNormPacked p base d r then false
  else match seedTree.mem id s with
    | none => false
    | some _ =>
      if mode == 0 then r == s
      else
        forceNat (neg1SubPacked p base d r) fun nr =>
          if mode == 1 then nr == s
          else if mode == 2 then
            mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) nr s == 1
          else false

/-- Checks all nodes of `repTree` against `seedTree`. -/
def checkRepTree (p base d R : ℕ) (seedTree : PackTree ℕ)
    (repTree : PackTree (ℕ × ℕ × ℕ)) : Bool :=
  repTree.all (checkRepNode p base d R seedTree)

/-- Checks a single node `(c, r, useInv)` of `covTree` against `repTree`. -/
def checkCovNode (p base d R : ℕ) (repTree : PackTree (ℕ × ℕ × ℕ))
    (v : ℕ × ℕ × Bool) : Bool :=
  let c := v.1
  let r := v.2.1
  let useInv := v.2.2
  if !isNormPacked p base d c then false
  else match repTree.mem Prod.fst r with
    | none => false
    | some _ =>
      if !useInv then c == r
      else mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) r c == 1

/-- Checks all nodes of `covTree` against `repTree`. -/
def checkCovTree (p base d R : ℕ) (repTree : PackTree (ℕ × ℕ × ℕ))
    (covTree : PackTree (ℕ × ℕ × Bool)) : Bool :=
  covTree.all (checkCovNode p base d R repTree)

/-- Iterates Frobenius `cur ↦ cur ^ p` up to `rem` steps checking membership in `covTree`. -/
def anyFrobStep (p base d R topShift topLoShift : ℕ) (covTree : PackTree (ℕ × ℕ × Bool)) :
    ℕ → ℕ → Bool
  | 0, _ => false
  | rem + 1, cur =>
    match covTree.mem Prod.fst cur with
    | some _ => true
    | none =>
      forceNat (powCharFast p base d R topShift topLoShift cur) fun nxt =>
        anyFrobStep p base d R topShift topLoShift covTree rem nxt

/-- Checks whether a dense index `idx < p ^ d` lies in the subfield `F_{p^e}` (`u^(p^e) = u`) or
has some Frobenius conjugate `u^(p^j)` (`j < d`) present in `covTree`. -/
def anyFrobMem (p base d R e : ℕ) (covTree : PackTree (ℕ × ℕ × Bool)) (idx : ℕ) : Bool :=
  forceNat (packFromIndex p base d idx) fun pk =>
    let topShift := base ^ (2 * d - 2)
    let topLoShift := base ^ (d - 2)
    forceNat (powCharFast p base d R topShift topLoShift pk) fun c1 =>
      if e == 2 then
        forceNat (powCharFast p base d R topShift topLoShift c1) fun c2 =>
          if c2 == pk then true
          else match covTree.mem Prod.fst pk with
            | some _ => true
            | none => match covTree.mem Prod.fst c1 with
              | some _ => true
              | none => anyFrobStep p base d R topShift topLoShift covTree (d - 2) c2
      else
        if c1 == pk then true
        else match covTree.mem Prod.fst pk with
          | some _ => true
          | none => anyFrobStep p base d R topShift topLoShift covTree (d - 1) c1

/-- Checks `anyFrobMem` over `[start, min (p ^ d) (start + 2 ^ k))`. -/
def checkOrbSlice (p base d R e : ℕ) (covTree : PackTree (ℕ × ℕ × Bool))
    (k start : ℕ) : Bool :=
  allPow2 (p ^ d) (anyFrobMem p base d R e covTree) k start

/-- Checks whether `u < N` reduces to `e ∈ exps` via `p^k * u ≡ e` or `p^k * u * e ≡ 1` mod `N`. -/
def checkExpStep (N p e u : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | rem + 1, pk =>
    if (u * pk) % N == e || (u * e * pk) % N == 1 then true
    else checkExpStep N p e u rem ((pk * p) % N)

/-- Iterates `i = 1..n` maintaining `w ^ i % N` and checking each against `exps`. -/
def checkExpPowers (N p d w : ℕ) (exps : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, cur =>
    (exps.any fun e => checkExpStep N p e cur d 1) &&
      checkExpPowers N p d w exps rem ((cur * w) % N)

/-- Checks `Nat.Coprime w N`, validity of all `e ∈ exps`, and reduction of `w^1..w^n` to `exps`. -/
def checkExpReduction (N p d n w : ℕ) (exps : List ℕ) : Bool :=
  (1 < N) && (Nat.gcd w N == 1) &&
    (exps.all fun e => (0 < e) && (e < N) && (Nat.gcd e N == 1)) &&
    checkExpPowers N p d w exps n (w % N)

end

public section

open scoped LinearAlgebra.Projectivization Polynomial

/-! ### 2. Orbit-Closure Inductive Bridge -/

private inductive InOrbitClosure (L : Type*) [Field L] (p : ℕ) (S : Set L) : L → Prop
  | base {u : L} : u ∈ S → InOrbitClosure L p S u
  | pow_char {u : L} : InOrbitClosure L p S u → InOrbitClosure L p S (u ^ p)
  | inv {u : L} : u ≠ 0 → InOrbitClosure L p S u → InOrbitClosure L p S u⁻¹
  | neg_one_sub {u : L} : InOrbitClosure L p S u → InOrbitClosure L p S (-1 - u)

private lemma linearIndependent_one_pair_of_inOrbitClosure {K L : Type*} [Field K] [Finite K]
    [Field L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] (i : ℤ)
    {S : Set L} (hS : ∀ u ∈ S, LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i])
    {u : L} (hu : InOrbitClosure L p S u) :
    LinearIndependent K ![(1 : L), u ^ i, (u + 1) ^ i] := by
  induction hu with
  | base h => exact hS _ h
  | pow_char _ ih => exact (linearIndependent_one_pair_pow_char_iff p i _).mpr ih
  | inv h0 _ ih => exact (linearIndependent_one_pair_inv_iff i h0).mpr ih
  | neg_one_sub _ ih => exact (linearIndependent_one_pair_neg_one_sub_iff i _).mpr ih

/-! ### 3. Soundness Proofs for `PackTree`, Moore Certificates, and Orbit Coverings -/

private lemma PackTree.all_mem_eq_some {α : Type*} {key : α → ℕ} {P : α → Bool}
    {t : PackTree α} (ht : t.all P = true) :
    ∀ {x : ℕ} {v : α}, t.mem key x = some v → key v = x ∧ P v = true := by
  induction t with
  | leaf => intro x v hv; simp [PackTree.mem] at hv
  | node w l r ihl ihr =>
    simp only [PackTree.all, Bool.and_eq_true] at ht
    rcases ht with ⟨⟨hw, hl⟩, hr⟩
    intro x v hv
    simp only [PackTree.mem] at hv
    split_ifs at hv with h1 h2
    · cases hv; exact ⟨(beq_iff_eq.mp h1).symm, hw⟩
    · exact ihl hl hv
    · exact ihr hr hv

private lemma checkPow2Arr_pow2Arr {p base d R topShift topLoShift : ℕ} :
    ∀ k cur, checkPow2Arr p base d R topShift topLoShift cur
      (pow2Arr p base d R topShift topLoShift k cur) = true
  | 0, _ => rfl
  | k + 1, cur => by
    simp [pow2Arr, checkPow2Arr, checkPow2Arr_pow2Arr k _]

private lemma pow2Arr_length {p base d R topShift topLoShift : ℕ} :
    ∀ k cur, (pow2Arr p base d R topShift topLoShift k cur).length = k
  | 0, _ => rfl
  | k + 1, cur => by simp [pow2Arr, pow2Arr_length k _]

private lemma two_mul_pred_lt_of_mul_bound {p d base : ℕ} (hp : 1 < p) (hd : 2 ≤ d)
    (hbound_mul : d * (p - 1) ^ 2 < base) : 2 * (p - 1) < base := by
  rcases eq_or_ne p 2 with rfl | hp3
  · have : 2 * (2 - 1) ≤ d * (2 - 1) ^ 2 := by omega
    omega
  · have hp_ge : 3 ≤ p := by omega
    have h1 : 2 ≤ p - 1 := by omega
    have h2 : 2 * (p - 1) ≤ (p - 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_right _ h1
    have h3 : (p - 1) ^ 2 ≤ d * (p - 1) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma powCharFast_spec {p base d R : ℕ} (hp : 1 < p) (hpb : p ≤ base) (hd : 1 ≤ d)
    (hR : isNormPacked p base d R = true) (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {x : ℕ} (hx : isNormPacked p base d x = true) :
    isNormPacked p base d (powCharFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x) =
        true ∧
      (Polynomial.X ^ d - polyOfPacked p base d R) ∣
        (polyOfPacked p base d x ^ p -
          polyOfPacked p base d
            (powCharFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x)) := by
  set ts := base ^ (2 * d - 2)
  set tl := base ^ (d - 2)
  set M := Polynomial.X ^ d - polyOfPacked p base d R
  by_cases hp2 : p = 2
  · subst hp2
    simp only [powCharFast, beq_self_eq_true, ↓reduceIte]
    have hm := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hx hx
    exact ⟨hm.1, by rw [sq]; exact hm.2⟩
  · have hp2b : (p == 2) = false := beq_false_of_ne hp2
    by_cases hp3 : p = 3
    · subst hp3
      simp only [powCharFast, hp2b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, forceNat_eq]
      have hx2 := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hx hx
      have hx3 := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hx hx2.1
      refine ⟨hx3.1, ?_⟩
      set X1 := polyOfPacked 3 base d x
      set X2 := polyOfPacked 3 base d (mulPackedFast 3 base d R ts tl x x)
      have h1 : M ∣ (X1 ^ 3 - X1 * X2) := by
        have hm2 : M ∣ (X1 ^ 2 - X2) := by rw [sq]; exact hx2.2
        have hmul := dvd_mul_of_dvd_right hm2 X1
        rw [mul_sub, ← pow_succ'] at hmul
        exact hmul
      have h2 := dvd_add h1 hx3.2
      rwa [sub_add_sub_cancel] at h2
    · have hp3b : (p == 3) = false := beq_false_of_ne hp3
      by_cases hp5 : p = 5
      · subst hp5
        simp only [powCharFast, hp2b, hp3b, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          forceNat_eq]
        have hx2 := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hx hx
        have hx4 := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hx2.1 hx2.1
        have hx5 := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hx hx4.1
        refine ⟨hx5.1, ?_⟩
        set X1 := polyOfPacked 5 base d x
        set X2 := polyOfPacked 5 base d (mulPackedFast 5 base d R ts tl x x)
        set X4 := polyOfPacked 5 base d
          (mulPackedFast 5 base d R ts tl (mulPackedFast 5 base d R ts tl x x)
            (mulPackedFast 5 base d R ts tl x x))
        have h2d : M ∣ (X1 ^ 2 - X2) := by rw [sq]; exact hx2.2
        have h2sq : M ∣ ((X1 ^ 2) ^ 2 - X2 ^ 2) :=
          dvd_trans h2d (sub_dvd_pow_sub_pow (X1 ^ 2) X2 2)
        have hx4' : M ∣ (X2 ^ 2 - X4) := by rw [sq]; exact hx4.2
        have h4d : M ∣ (X1 ^ 4 - X4) := by
          have := dvd_add h2sq hx4'
          rwa [sub_add_sub_cancel, ← pow_mul] at this
        have h14d : M ∣ (X1 ^ 5 - X1 * X4) := by
          have := dvd_mul_of_dvd_right h4d X1
          rw [mul_sub, ← pow_succ'] at this
          exact this
        have h5d := dvd_add h14d hx5.2
        rwa [sub_add_sub_cancel] at h5d
      · have hp5b : (p == 5) = false := beq_false_of_ne hp5
        simp only [powCharFast, hp2b, hp3b, hp5b, Bool.false_eq_true, ↓reduceIte]
        have hp_lt : p < 2 ^ (p + 1) := lt_trans (Nat.lt_succ_self p) Nat.lt_two_pow_self
        exact powPackedFast_spec hp hpb hd hR hbound_mul hbound_red (p + 1) x p hx hp_lt

private lemma adjoinRoot_finite {p base d R : ℕ} [Fact p.Prime] :
    Finite (AdjoinRoot (kroneckerModPoly p base d R)) := by
  let L := AdjoinRoot (kroneckerModPoly p base d R)
  have _ : FiniteDimensional (ZMod p) L :=
    Module.Finite.of_basis
      (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := p)).ne_zero).basis
  exact Module.finite_of_finite (ZMod p)

private lemma adjoinRoot_aeval_mulPackedFast {p base d R : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd : 1 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {x y : ℕ} (hx : isNormPacked p base d x = true) (hy : isNormPacked p base d y = true) :
    isNormPacked p base d
        (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x y) = true ∧
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d
            (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x y)) =
        Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
            (polyOfPacked p base d x) *
          Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
            (polyOfPacked p base d y) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hm := mulPackedFast_spec hp1 hpb hd hR hbound_mul hbound_red hx hy
  refine ⟨hm.1, ?_⟩
  have hdvd : kroneckerModPoly p base d R ∣
      polyOfPacked p base d x * polyOfPacked p base d y -
        polyOfPacked p base d
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x y) := by
    rw [kroneckerModPoly_def]; exact hm.2
  have ha := adjoinRoot_aeval_polyOfPacked_eq (p := p) (base := base) (d := d) (R := R) _ _ hdvd
  simpa [map_mul] using ha.symm

private lemma adjoinRoot_aeval_powCharFast {p base d R : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd : 1 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {x : ℕ} (hx : isNormPacked p base d x = true) :
    isNormPacked p base d
        (powCharFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x) = true ∧
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d
            (powCharFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x)) =
        (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d x)) ^ p := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hspec := powCharFast_spec hp1 hpb hd hR hbound_mul hbound_red hx
  refine ⟨hspec.1, ?_⟩
  have hdvd : kroneckerModPoly p base d R ∣
      polyOfPacked p base d x ^ p -
        polyOfPacked p base d
          (powCharFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x) := by
    rw [kroneckerModPoly_def]; exact hspec.2
  have ha := adjoinRoot_aeval_polyOfPacked_eq (p := p) (base := base) (d := d) (R := R) _ _ hdvd
  simpa [map_pow] using ha.symm

private lemma adjoinRoot_aeval_powSubfieldFast {p base d R e : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd : 1 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    (he : e = 1 ∨ e = 2) {x : ℕ} (hx : isNormPacked p base d x = true) :
    isNormPacked p base d
        (powSubfieldFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) e x) = true ∧
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d
            (powSubfieldFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) e x)) =
        (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d x)) ^ (p ^ e) := by
  have h1 := adjoinRoot_aeval_powCharFast hpb hd hR hbound_mul hbound_red hx
  rcases he with rfl | rfl
  · simp only [powSubfieldFast, forceNat_eq, pow_one]
    exact h1
  · have h2 := adjoinRoot_aeval_powCharFast hpb hd hR hbound_mul hbound_red h1.1
    simp only [powSubfieldFast, forceNat_eq, beq_self_eq_true, ↓reduceIte]
    refine ⟨h2.1, ?_⟩
    rw [h2.2, h1.2, ← pow_mul, ← sq]

private lemma adjoinRoot_aeval_powFromList_of_pow2Arr {p base d R len b e : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd : 1 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    (hb : isNormPacked p base d b = true) (he : e < 2 ^ len) :
    let ps := pow2Arr p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) len b
    isNormPacked p base d
        (powFromList p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) ps e 1) = true ∧
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d
            (powFromList p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) ps e 1)) =
        (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d b)) ^ e := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hbase1 : 1 < base := lt_of_lt_of_le hp1 hpb
  let ps := pow2Arr p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) len b
  have hps_chk := checkPow2Arr_pow2Arr (p := p) (base := base) (d := d) (R := R)
    (topShift := base ^ (2 * d - 2)) (topLoShift := base ^ (d - 2)) len b
  have hps_len : ps.length = len := pow2Arr_length len b
  have hspec := powFromList_spec hp1 hpb hd hR hbound_mul hbound_red ps b e 1
    hb (isNormPacked_one hp1 hbase1 hd)
    (checkPow2Arr_spec hp1 hpb hd hR hbound_mul hbound_red ps b hb hps_chk) (hps_len ▸ he)
  refine ⟨hspec.1, ?_⟩
  have hdvd : kroneckerModPoly p base d R ∣
      polyOfPacked p base d 1 * polyOfPacked p base d b ^ e -
        polyOfPacked p base d
          (powFromList p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) ps e 1) := by
    rw [kroneckerModPoly_def]; exact hspec.2
  have ha := adjoinRoot_aeval_polyOfPacked_eq (p := p) (base := base) (d := d) (R := R) _ _ hdvd
  rw [polyOfPacked_one hbase1 hd, one_mul, map_pow] at ha
  exact ha.symm

private lemma checkMoore_eval_ne_of_eq {p base d R : ℕ} [Fact p.Prime]
    [Fact (Irreducible (kroneckerModPoly p base d R))] (hpb : p ≤ base) (hd1 : 1 ≤ d)
    {lhs rhs : ℕ} (hlhs : isNormPacked p base d lhs = true)
    (hrhs : isNormPacked p base d rhs = true) (hne : lhs ≠ rhs)
    {a b : AdjoinRoot (kroneckerModPoly p base d R)}
    (ha : Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
      (polyOfPacked p base d lhs) = a)
    (hb : Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
      (polyOfPacked p base d rhs) = b) : a ≠ b := fun heq ↦ hne <|
  (adjoinRoot_aeval_polyOfPacked_eq_iff (p := p) (base := base) (d := d) (R := R)
    hpb hd1 hlhs hrhs).mp (ha.trans (heq.trans hb.symm))

private lemma checkMooreElem_spec {K : Type*} [Field K] [Finite K]
    {p base d R e len : ℕ} [Fact p.Prime] [Fact (Irreducible (kroneckerModPoly p base d R))]
    [Algebra K (AdjoinRoot (kroneckerModPoly p base d R))]
    (hKcard : Nat.card K = p ^ e) (he : e = 1 ∨ e = 2)
    (hpb : p ≤ base) (hd2 : 2 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {exps : List ℕ} (hexps : ∀ exp ∈ exps, exp < 2 ^ len)
    {u : ℕ} (hchk : checkMooreElem p base d R e len exps u = true) :
    isNormPacked p base d u = true ∧
      ∀ exp ∈ exps,
        LinearIndependent K
          ![(1 : AdjoinRoot (kroneckerModPoly p base d R)),
            (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
              (polyOfPacked p base d u)) ^ (exp : ℤ),
            (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
              (polyOfPacked p base d u) + 1) ^ (exp : ℤ)] := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hb1 : 1 < base := lt_of_lt_of_le hp1 hpb
  have hd1 : 1 ≤ d := by omega
  have h2p : 2 * (p - 1) < base := two_mul_pred_lt_of_mul_bound hp1 hd2 hbound_mul
  simp only [checkMooreElem] at hchk
  by_cases hu : isNormPacked p base d u = true
  · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      forceNat_eq, bne_iff_ne, ne_eq] at hchk
    refine ⟨hu, fun exp hexp ↦ ?_⟩
    let L := AdjoinRoot (kroneckerModPoly p base d R)
    let α := AdjoinRoot.root (kroneckerModPoly p base d R)
    let evalU : L := Polynomial.aeval α (polyOfPacked p base d u)
    let ts := base ^ (2 * d - 2)
    let tl := base ^ (d - 2)
    let u1 := addPacked p base d u 1
    let psU := pow2Arr p base d R ts tl len u
    let psU1 := pow2Arr p base d R ts tl len u1
    let y := powFromList p base d R ts tl psU exp 1
    let z := powFromList p base d R ts tl psU1 exp 1
    let yq := powSubfieldFast p base d R ts tl e y
    let zq := powSubfieldFast p base d R ts tl e z
    let dy := subPacked p base d yq y
    let dz := subPacked p base d zq z
    let dyq := powSubfieldFast p base d R ts tl e dy
    let dzq := powSubfieldFast p base d R ts tl e dz
    have hu1 := addPacked_spec hp0 hpb h2p hu (isNormPacked_one hp1 hb1 hd1)
    have hevalU1 : Polynomial.aeval α (polyOfPacked p base d u1) = evalU + 1 := by
      rw [hu1.2, map_add, polyOfPacked_one hb1 hd1, map_one]
    have hpy := adjoinRoot_aeval_powFromList_of_pow2Arr (len := len) (e := exp)
      hpb hd1 hR hbound_mul hbound_red hu (hexps exp hexp)
    have hpz := adjoinRoot_aeval_powFromList_of_pow2Arr (len := len) (e := exp)
      hpb hd1 hR hbound_mul hbound_red hu1.1 (hexps exp hexp)
    change isNormPacked p base d z = true ∧ Polynomial.aeval α (polyOfPacked p base d z) =
      (Polynomial.aeval α (polyOfPacked p base d u1)) ^ exp at hpz
    rw [hevalU1] at hpz
    have hyq := adjoinRoot_aeval_powSubfieldFast hpb hd1 hR hbound_mul hbound_red he hpy.1
    have hzq := adjoinRoot_aeval_powSubfieldFast hpb hd1 hR hbound_mul hbound_red he hpz.1
    have hdy := subPacked_spec hp0 hpb h2p hyq.1 hpy.1
    have hdz := subPacked_spec hp0 hpb h2p hzq.1 hpz.1
    have hdy_ev : Polynomial.aeval α (polyOfPacked p base d dy) =
        (evalU ^ exp) ^ Nat.card K - evalU ^ exp := by
      rw [hdy.2, map_sub, hyq.2, hpy.2, hKcard]
    have hdz_ev : Polynomial.aeval α (polyOfPacked p base d dz) =
        ((evalU + 1) ^ exp) ^ Nat.card K - (evalU + 1) ^ exp := by
      rw [hdz.2, map_sub, hzq.2, hpz.2, hKcard]
    have hdyq := adjoinRoot_aeval_powSubfieldFast hpb hd1 hR hbound_mul hbound_red he hdy.1
    have hdzq := adjoinRoot_aeval_powSubfieldFast hpb hd1 hR hbound_mul hbound_red he hdz.1
    have hlhs := adjoinRoot_aeval_mulPackedFast hpb hd1 hR hbound_mul hbound_red hdzq.1 hdy.1
    have hrhs := adjoinRoot_aeval_mulPackedFast hpb hd1 hR hbound_mul hbound_red hdyq.1 hdz.1
    have hlhs_ev :
        Polynomial.aeval α (polyOfPacked p base d (mulPackedFast p base d R ts tl dzq dy)) =
          (((evalU + 1) ^ exp) ^ Nat.card K - (evalU + 1) ^ exp) ^ Nat.card K *
            ((evalU ^ exp) ^ Nat.card K - evalU ^ exp) := by
      rw [hlhs.2, hdzq.2, hdz_ev, hdy_ev, hKcard]
    have hrhs_ev :
        Polynomial.aeval α (polyOfPacked p base d (mulPackedFast p base d R ts tl dyq dz)) =
          ((evalU ^ exp) ^ Nat.card K - evalU ^ exp) ^ Nat.card K *
            (((evalU + 1) ^ exp) ^ Nat.card K - (evalU + 1) ^ exp) := by
      rw [hrhs.2, hdyq.2, hdy_ev, hdz_ev, hKcard]
    have hne_eval :
        (((evalU + 1) ^ exp) ^ Nat.card K - (evalU + 1) ^ exp) ^ Nat.card K *
            ((evalU ^ exp) ^ Nat.card K - evalU ^ exp) ≠
          ((evalU ^ exp) ^ Nat.card K - evalU ^ exp) ^ Nat.card K *
            (((evalU + 1) ^ exp) ^ Nat.card K - (evalU + 1) ^ exp) :=
      checkMoore_eval_ne_of_eq hpb hd1 hlhs.1 hrhs.1 (hchk exp hexp) hlhs_ev hrhs_ev
    have hy_notMem : evalU ^ exp ∉ Set.range (algebraMap K L) := by
      intro hmem
      have hfix : (evalU ^ exp) ^ Nat.card K = evalU ^ exp :=
        (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr hmem
      have hq_ne : Nat.card K ≠ 0 := Finite.card_pos.ne'
      exact hne_eval (by rw [hfix, sub_self, zero_pow hq_ne, mul_zero, zero_mul])
    have hli := (linearIndependent_one_pair_iff_pow_card (K := K) (L := L) hy_notMem).mpr
      hne_eval
    simpa only [zpow_natCast] using hli
  · simp [hu] at hchk

private lemma checkRepTree_spec {p base d R : ℕ} [Fact p.Prime]
    [Fact (Irreducible (kroneckerModPoly p base d R))]
    (hpb : p ≤ base) (hd2 : 2 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {seedTree : PackTree ℕ} {repTree : PackTree (ℕ × ℕ × ℕ)}
    (hrep : checkRepTree p base d R seedTree repTree = true)
    {S₀ : Set (AdjoinRoot (kroneckerModPoly p base d R))}
    (hS₀ : ∀ s, (∃ v, seedTree.mem id s = some v) →
      Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
        (polyOfPacked p base d s) ∈ S₀)
    (hseed_norm : ∀ s v, seedTree.mem id s = some v → isNormPacked p base d s = true) :
    ∀ r vr, repTree.mem Prod.fst r = some vr →
      isNormPacked p base d r = true ∧
        InOrbitClosure (AdjoinRoot (kroneckerModPoly p base d R)) p S₀
          (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
            (polyOfPacked p base d r)) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hb1 : 1 < base := lt_of_lt_of_le hp1 hpb
  have hd1 : 1 ≤ d := by omega
  have h2p : 2 * (p - 1) < base := two_mul_pred_lt_of_mul_bound hp1 hd2 hbound_mul
  intro r vr hvr
  obtain ⟨hr_eq, hnode⟩ := PackTree.all_mem_eq_some hrep hvr
  subst hr_eq
  rcases vr with ⟨r, s, mode⟩
  simp only [checkRepNode] at hnode
  by_cases hr_norm : isNormPacked p base d r = true
  · simp only [hr_norm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnode
    cases hsmem : seedTree.mem id s with
    | none => simp [hsmem] at hnode
    | some vs =>
      simp only [hsmem] at hnode
      have hs_norm : isNormPacked p base d s = true := hseed_norm s vs hsmem
      have hs_mem : Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d s) ∈ S₀ := hS₀ s ⟨vs, hsmem⟩
      refine ⟨hr_norm, ?_⟩
      by_cases hm0 : mode = 0
      · subst hm0
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hnode
        subst hnode
        exact InOrbitClosure.base hs_mem
      · have hm0b : (mode == 0) = false := beq_false_of_ne hm0
        simp only [hm0b, Bool.false_eq_true, ↓reduceIte, forceNat_eq] at hnode
        have hnr := neg1SubPacked_spec hp0 hpb h2p hd1 hr_norm
        by_cases hm1 : mode = 1
        · subst hm1
          simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hnode
          have heq_eval := congrArg
            (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R)))
            (congrArg (polyOfPacked p base d) hnode)
          rw [hnr.2, map_sub, map_neg, map_one] at heq_eval
          have hr_eval : Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
              (polyOfPacked p base d r) =
              -1 - Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
                (polyOfPacked p base d s) := by
            linear_combination -heq_eval
          rw [hr_eval]
          exact InOrbitClosure.neg_one_sub (InOrbitClosure.base hs_mem)
        · have hm1b : (mode == 1) = false := beq_false_of_ne hm1
          simp only [hm1b, Bool.false_eq_true, ↓reduceIte] at hnode
          by_cases hm2 : mode = 2
          · subst hm2
            simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hnode
            have hmul := adjoinRoot_aeval_mulPackedFast hpb hd1 hR hbound_mul hbound_red
              hnr.1 hs_norm
            have ha := hmul.2.symm
            rw [hnode, polyOfPacked_one hb1 hd1, map_one, hnr.2, map_sub, map_neg,
              map_one] at ha
            let L := AdjoinRoot (kroneckerModPoly p base d R)
            let evR : L := Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
              (polyOfPacked p base d r)
            let evS : L := Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
              (polyOfPacked p base d s)
            have hs0 : evS ≠ 0 := fun h0 ↦ by
              change (-1 - evR) * evS = 1 at ha
              rw [h0, mul_zero] at ha; exact zero_ne_one ha
            have hinv : -1 - evR = evS⁻¹ := eq_inv_of_mul_eq_one_left ha
            have hr_eval : evR = -1 - evS⁻¹ := by linear_combination -hinv
            change InOrbitClosure L p S₀ evR
            rw [hr_eval]
            exact InOrbitClosure.neg_one_sub (InOrbitClosure.inv hs0 (InOrbitClosure.base hs_mem))
          · have hm2b : (mode == 2) = false := beq_false_of_ne hm2
            simp [hm2b] at hnode
  · simp [hr_norm] at hnode

private lemma checkCovTree_spec {p base d R : ℕ} [Fact p.Prime]
    [Fact (Irreducible (kroneckerModPoly p base d R))]
    (hpb : p ≤ base) (hd2 : 2 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {repTree : PackTree (ℕ × ℕ × ℕ)} {covTree : PackTree (ℕ × ℕ × Bool)}
    (hcov : checkCovTree p base d R repTree covTree = true)
    {S₀ : Set (AdjoinRoot (kroneckerModPoly p base d R))}
    (hrep : ∀ r vr, repTree.mem Prod.fst r = some vr →
      isNormPacked p base d r = true ∧
        InOrbitClosure (AdjoinRoot (kroneckerModPoly p base d R)) p S₀
          (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
            (polyOfPacked p base d r))) :
    ∀ c vc, covTree.mem Prod.fst c = some vc →
      InOrbitClosure (AdjoinRoot (kroneckerModPoly p base d R)) p S₀
        (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d c)) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hb1 : 1 < base := lt_of_lt_of_le hp1 hpb
  have hd1 : 1 ≤ d := by omega
  intro c vc hvc
  obtain ⟨hc_eq, hnode⟩ := PackTree.all_mem_eq_some hcov hvc
  subst hc_eq
  rcases vc with ⟨c, r, useInv⟩
  simp only [checkCovNode] at hnode
  by_cases hc_norm : isNormPacked p base d c = true
  · simp only [hc_norm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnode
    cases hrmem : repTree.mem Prod.fst r with
    | none => simp [hrmem] at hnode
    | some vr =>
      simp only [hrmem] at hnode
      obtain ⟨hr_norm, hr_orb⟩ := hrep r vr hrmem
      cases useInv with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, beq_iff_eq] at hnode
        subst hnode; exact hr_orb
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hnode
        have hmul := adjoinRoot_aeval_mulPackedFast hpb hd1 hR hbound_mul hbound_red
          hr_norm hc_norm
        have ha := hmul.2.symm
        rw [hnode, polyOfPacked_one hb1 hd1, map_one] at ha
        let evR := Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d r)
        let evC := Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d c)
        have hr0 : evR ≠ 0 := fun h0 ↦ by
          change evR * evC = 1 at ha; rw [h0, zero_mul] at ha; exact zero_ne_one ha
        have hc_eq : evC = evR⁻¹ := eq_inv_of_mul_eq_one_right ha
        change InOrbitClosure _ p S₀ evC
        rw [hc_eq]
        exact InOrbitClosure.inv hr0 hr_orb
  · simp [hc_norm] at hnode

private lemma inOrbitClosure_pow_char_iter {L : Type*} [Field L] (p : ℕ) (S : Set L) :
    ∀ k {u : L}, InOrbitClosure L p S u → InOrbitClosure L p S (u ^ (p ^ k))
  | 0, u, hu => by simpa using hu
  | k + 1, u, hu => by
    rw [pow_succ, pow_mul]
    exact InOrbitClosure.pow_char (inOrbitClosure_pow_char_iter p S k hu)

private lemma anyFrobStep_spec {p base d R : ℕ} [Fact p.Prime]
    [Fact (Irreducible (kroneckerModPoly p base d R))]
    (hpb : p ≤ base) (hd1 : 1 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {covTree : PackTree (ℕ × ℕ × Bool)} {S₀ : Set (AdjoinRoot (kroneckerModPoly p base d R))}
    (hcov : ∀ c vc, covTree.mem Prod.fst c = some vc →
      InOrbitClosure (AdjoinRoot (kroneckerModPoly p base d R)) p S₀
        (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d c))) :
    ∀ rem cur, isNormPacked p base d cur = true →
      anyFrobStep p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) covTree rem cur = true →
      ∃ j < rem, InOrbitClosure (AdjoinRoot (kroneckerModPoly p base d R)) p S₀
        ((Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d cur)) ^ (p ^ j))
  | 0, cur, _, h => by simp [anyFrobStep] at h
  | rem + 1, cur, hcur, h => by
    simp only [anyFrobStep] at h
    cases hc : covTree.mem Prod.fst cur with
    | some vc =>
      exact ⟨0, Nat.zero_lt_succ rem, by simpa using hcov cur vc hc⟩
    | none =>
      simp only [hc, forceNat_eq] at h
      have hnxt := adjoinRoot_aeval_powCharFast hpb hd1 hR hbound_mul hbound_red hcur
      obtain ⟨j, hj, horb⟩ := anyFrobStep_spec hpb hd1 hR hbound_mul hbound_red hcov rem _
        hnxt.1 h
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rwa [pow_succ', pow_mul, ← hnxt.2]

private lemma anyFrobMem_spec {K : Type*} [Field K] [Finite K]
    {p base d R e : ℕ} [Fact p.Prime] [Fact (Irreducible (kroneckerModPoly p base d R))]
    [Algebra K (AdjoinRoot (kroneckerModPoly p base d R))]
    (hKcard : Nat.card K = p ^ e) (he : e = 1 ∨ e = 2)
    (hpb : p ≤ base) (hd2 : 2 ≤ d) (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    {covTree : PackTree (ℕ × ℕ × Bool)} {S₀ : Set (AdjoinRoot (kroneckerModPoly p base d R))}
    (hcov : ∀ c vc, covTree.mem Prod.fst c = some vc →
      InOrbitClosure (AdjoinRoot (kroneckerModPoly p base d R)) p S₀
        (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d c)))
    {idx : ℕ} (hidx : idx < p ^ d) (hchk : anyFrobMem p base d R e covTree idx = true) :
    Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
        (polyOfPacked p base d (packFromIndex p base d idx)) ∉ Set.range (algebraMap K _) →
      InOrbitClosure (AdjoinRoot (kroneckerModPoly p base d R)) p S₀
        (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d (packFromIndex p base d idx))) := by
  have _ : Finite (AdjoinRoot (kroneckerModPoly p base d R)) := adjoinRoot_finite
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hd1 : 1 ≤ d := by omega
  have hpk := packFromIndex_spec hp0 hpb d idx hidx
  let pk := packFromIndex p base d idx
  let L := AdjoinRoot (kroneckerModPoly p base d R)
  let u : L := Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
    (polyOfPacked p base d pk)
  intro hu_notMem
  have hcardL : Nat.card L = p ^ d := adjoinRoot_natCard hd1
  have hu_pow_d : u ^ (p ^ d) = u := by
    by_cases hu0 : u = 0
    · rw [hu0, zero_pow (pow_ne_zero d hp0.ne')]
    · calc u ^ (p ^ d) = u ^ ((p ^ d - 1) + 1) := by
            rw [Nat.sub_add_cancel (Nat.one_le_pow d p hp0)]
        _ = u ^ (p ^ d - 1) * u := pow_succ u _
        _ = 1 * u := by
            congr 1
            let _ : Fintype L := Fintype.ofFinite L
            have hcardF : Fintype.card L = p ^ d := by
              rw [← Nat.card_eq_fintype_card, hcardL]
            rw [← hcardF]
            exact FiniteField.pow_card_sub_one_eq_one u hu0
        _ = u := one_mul u
  have hfinish : ∀ j < d, InOrbitClosure L p S₀ (u ^ (p ^ j)) → InOrbitClosure L p S₀ u := by
    intro j hj horb
    have hpow_eq : (u ^ (p ^ j)) ^ (p ^ (d - j)) = u := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hj.le, hu_pow_d]
    rw [← hpow_eq]
    exact inOrbitClosure_pow_char_iter p S₀ (d - j) horb
  have hc1 := adjoinRoot_aeval_powCharFast hpb hd1 hR hbound_mul hbound_red hpk.1
  let c1 := powCharFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) pk
  have hup : u ^ p = Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
      (polyOfPacked p base d c1) := hc1.2.symm
  simp only [anyFrobMem, forceNat_eq] at hchk
  rcases he with rfl | rfl
  · rw [ite_eq_right (by decide : ¬ ((1 == 2) = true))] at hchk
    by_cases hc1_eq : c1 = pk
    · exfalso; apply hu_notMem
      refine (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap u).mp ?_
      rw [hKcard, pow_one, hup, hc1_eq]
    · rw [ite_eq_right (mt beq_iff_eq.mp hc1_eq)] at hchk
      cases hpk_mem : covTree.mem Prod.fst pk with
      | some vc =>
        exact hfinish 0 (by omega) (by simpa only [pow_zero, pow_one] using hcov pk vc hpk_mem)
      | none =>
        rw [hpk_mem] at hchk
        obtain ⟨j, hj, horb⟩ := anyFrobStep_spec hpb hd1 hR hbound_mul hbound_red hcov (d - 1)
          c1 hc1.1 hchk
        have hpow_eq : (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
            (polyOfPacked p base d c1)) ^ (p ^ j) = u ^ (p ^ (j + 1)) := by
          rw [← hup, ← pow_mul, ← pow_succ']
        rw [hpow_eq] at horb
        exact hfinish (j + 1) (by omega) horb
  · simp only [beq_self_eq_true, ↓reduceIte] at hchk
    have hc2 := adjoinRoot_aeval_powCharFast hpb hd1 hR hbound_mul hbound_red hc1.1
    let c2 := powCharFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) c1
    have hup2 : (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
        (polyOfPacked p base d c1)) ^ p =
        Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d c2) := hc2.2.symm
    by_cases hc2_eq : c2 = pk
    · exfalso; apply hu_notMem
      refine (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap u).mp ?_
      rw [hKcard, sq, pow_mul, hup, hup2, hc2_eq]
    · rw [ite_eq_right (mt beq_iff_eq.mp hc2_eq)] at hchk
      cases hpk_mem : covTree.mem Prod.fst pk with
      | some vc =>
        exact hfinish 0 (by omega) (by simpa only [pow_zero, pow_one] using hcov pk vc hpk_mem)
      | none =>
        rw [hpk_mem] at hchk
        cases hc1_mem : covTree.mem Prod.fst c1 with
        | some vc =>
          exact hfinish 1 (by omega) (by rw [pow_one, hup]; exact hcov c1 vc hc1_mem)
        | none =>
          rw [hc1_mem] at hchk
          obtain ⟨j, hj, horb⟩ := anyFrobStep_spec hpb hd1 hR hbound_mul hbound_red hcov
            (d - 2) c2 hc2.1 hchk
          have hpow_eq : (Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
              (polyOfPacked p base d c2)) ^ (p ^ j) = u ^ (p ^ (j + 2)) := by
            rw [← hup2, ← hup, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_succ']
          rw [hpow_eq] at horb
          exact hfinish (j + 2) (by omega) horb

private lemma isOrthomorphism_phiPerm_pow_char_mul {K L : Type*} [Field K] [Finite K]
    [Field L] [Finite L] [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] {d : ℕ}
    (eV : (Fin (d + 1) → K) ≃ₗ[K] L) :
    ∀ (k : ℕ) {a : ℤ} (ha : IsCoprime a (Nat.card L - 1 : ℤ))
      (hpka : IsCoprime ((p : ℤ) ^ k * a) (Nat.card L - 1 : ℤ)),
      (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
          (phiPerm ((p : ℤ) ^ k * a) hpka) →
        (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism (phiPerm a ha)
  | 0, a, ha, hpka, h => by simpa [phiPerm_congr (one_mul a)] using h
  | k + 1, a, ha, hpka, h => by
    have hp_cop : IsCoprime (p : ℤ) (Nat.card L - 1 : ℤ) := by
      have h := hpka.of_mul_left_left
      rw [pow_succ] at h
      exact h.of_mul_left_right
    have hpka' : IsCoprime ((p : ℤ) ^ k * a) (Nat.card L - 1 : ℤ) :=
      hp_cop.pow_left.mul_left ha
    have hmul_eq : (p : ℤ) ^ (k + 1) * a = (p : ℤ) * ((p : ℤ) ^ k * a) := by ring
    rw [phiPerm_congr hmul_eq hpka (hp_cop.mul_left hpka')] at h
    exact isOrthomorphism_phiPerm_pow_char_mul p eV k ha hpka'
      ((isOrthomorphism_phiPerm_mul_char_iff p eV hpka' (hp_cop.mul_left hpka')).mp h)

private lemma checkExpStep_spec (N p e u : ℕ) :
    ∀ rem pk, checkExpStep N p e u rem pk = true →
      ∃ k : ℕ, (u * (pk * p ^ k)) % N = e % N ∨ (u * e * (pk * p ^ k)) % N = 1 % N
  | 0, _, h => by simp [checkExpStep] at h
  | rem + 1, pk, h => by
    simp only [checkExpStep] at h
    by_cases hhit : ((u * pk) % N == e || (u * e * pk) % N == 1) = true
    · refine ⟨0, ?_⟩
      simp only [pow_zero, mul_one]
      simp only [Bool.or_eq_true, beq_iff_eq] at hhit
      rcases hhit with h1 | h1
      · exact Or.inl (by rw [← h1, Nat.mod_mod])
      · exact Or.inr (by rw [← h1, Nat.mod_mod])
    · have hhitf : ((u * pk) % N == e || (u * e * pk) % N == 1) = false :=
        Bool.eq_false_iff.mpr hhit
      simp only [hhitf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k, hk⟩ := checkExpStep_spec N p e u rem ((pk * p) % N) h
      refine ⟨k + 1, ?_⟩
      rcases hk with h1 | h1
      · left
        change (u * ((pk * p % N) * p ^ k)) ≡ e [MOD N] at h1
        change (u * (pk * p ^ (k + 1))) ≡ e [MOD N]
        rw [← ZMod.natCast_eq_natCast_iff] at h1 ⊢
        push_cast [ZMod.natCast_mod] at h1 ⊢
        rw [pow_succ']
        linear_combination h1
      · right
        change (u * e * ((pk * p % N) * p ^ k)) ≡ 1 [MOD N] at h1
        change (u * e * (pk * p ^ (k + 1))) ≡ 1 [MOD N]
        rw [← ZMod.natCast_eq_natCast_iff] at h1 ⊢
        push_cast [ZMod.natCast_mod] at h1 ⊢
        rw [pow_succ']
        linear_combination h1

private lemma checkExpPowers_spec (N p d w : ℕ) (exps : List ℕ) :
    ∀ rem cur, checkExpPowers N p d w exps rem cur = true →
      ∀ j, 1 ≤ j → j ≤ rem →
        ∃ e ∈ exps, ∃ k : ℕ,
          ((cur * w ^ (j - 1)) * p ^ k) % N = e % N ∨
            ((cur * w ^ (j - 1)) * e * p ^ k) % N = 1 % N
  | 0, _, _, j, hj1, hj0 => by omega
  | rem + 1, cur, h, j, hj1, hjrem => by
    simp only [checkExpPowers, Bool.and_eq_true, List.any_eq_true] at h
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · obtain ⟨e, he, hstep⟩ := h.1
      obtain ⟨k, hk⟩ := checkExpStep_spec N p e cur d 1 hstep
      rw [one_mul] at hk
      simpa using ⟨e, he, k, hk⟩
    · obtain ⟨e, he, k, hk⟩ := checkExpPowers_spec N p d w exps rem ((cur * w) % N) h.2
        (j - 1) (by omega) (by omega)
      refine ⟨e, he, k, ?_⟩
      have hpow : w * w ^ (j - 1 - 1) = w ^ (j - 1) := by
        rw [← pow_succ', show (j - 1 - 1) + 1 = j - 1 by omega]
      have hpowZ : (w : ZMod N) * (w : ZMod N) ^ (j - 1 - 1) = (w : ZMod N) ^ (j - 1) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast (R := ZMod N)) hpow
      rcases hk with h1 | h1
      · left
        change (((cur * w % N) * w ^ (j - 1 - 1)) * p ^ k) ≡ e [MOD N] at h1
        change ((cur * w ^ (j - 1)) * p ^ k) ≡ e [MOD N]
        rw [← ZMod.natCast_eq_natCast_iff] at h1 ⊢
        push_cast [ZMod.natCast_mod] at h1 ⊢
        rw [mul_assoc (cur : ZMod N) (w : ZMod N), hpowZ] at h1
        exact h1
      · right
        change (((cur * w % N) * w ^ (j - 1 - 1)) * e * p ^ k) ≡ 1 [MOD N] at h1
        change ((cur * w ^ (j - 1)) * e * p ^ k) ≡ 1 [MOD N]
        rw [← ZMod.natCast_eq_natCast_iff] at h1 ⊢
        push_cast [ZMod.natCast_mod] at h1 ⊢
        rw [mul_assoc (cur : ZMod N) (w : ZMod N), hpowZ] at h1
        exact h1

private lemma checkExpReduction_spec {K L : Type*} [Field K] [Finite K] [Field L] [Finite L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [CharP L p] {d_sub : ℕ}
    (eV : (Fin (d_sub + 1) → K) ≃ₗ[K] L) {d n w : ℕ} {exps : List ℕ}
    (hN : Nat.card L - 1 = p ^ d - 1)
    (hchk : checkExpReduction (p ^ d - 1) p d n w exps = true)
    (hexps_orth : ∀ e ∈ exps, (he : IsCoprime (e : ℤ) (Nat.card L - 1 : ℤ)) →
      (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism (phiPerm e he)) :
    ∃ hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ),
      ∀ i : ℕ, 1 ≤ i → i ≤ n →
        (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
          ((phiPerm (w : ℤ) hw) ^ i) := by
  set N := p ^ d - 1
  have hN_int : (Nat.card L : ℤ) - 1 = (N : ℤ) := by
    have : 1 ≤ Nat.card L := Finite.card_pos
    omega
  simp only [checkExpReduction, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hN1, hw_gcd⟩, hexps_ok⟩, hpow_ok⟩
  have hw_cop : Nat.Coprime w N := Nat.coprime_iff_gcd_eq_one.mpr hw_gcd
  have hw_icop : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ) := by
    rw [hN_int]; exact Nat.isCoprime_iff_coprime.mpr hw_cop
  refine ⟨hw_icop, fun i hi1 hin ↦ ?_⟩
  have hwi_icop : IsCoprime ((w : ℤ) ^ i) (Nat.card L - 1 : ℤ) := hw_icop.pow_left
  rw [phiPerm_pow (w : ℤ) hw_icop i hwi_icop]
  obtain ⟨e, he_mem, k, hk⟩ := checkExpPowers_spec N p d w exps n (w % N) hpow_ok i hi1 hin
  have he_cop : Nat.Coprime e N :=
    Nat.coprime_iff_gcd_eq_one.mpr (hexps_ok e he_mem).2
  have he_icop : IsCoprime (e : ℤ) (Nat.card L - 1 : ℤ) := by
    rw [hN_int]; exact Nat.isCoprime_iff_coprime.mpr he_cop
  have horth_e := hexps_orth e he_mem he_icop
  have hp_cop : IsCoprime (p : ℤ) (Nat.card L - 1 : ℤ) := by
    rw [hN_int]
    refine Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.symm ?_)
    have hpos : 1 ≤ p ^ d := Nat.one_le_pow d p (Fact.out : p.Prime).pos
    exact Nat.coprime_of_dvd' fun q hq hq1 hq2 ↦ by
      have hd0 : d ≠ 0 := fun h0 ↦ by subst h0; dsimp [N] at hN1; simp at hN1
      have hq3 : q ∣ p ^ d := dvd_trans hq2 (dvd_pow_self p hd0)
      have hsub := Nat.dvd_sub hq3 hq1
      rwa [Nat.sub_sub_self hpos] at hsub
  have hpkwi_icop : IsCoprime ((p : ℤ) ^ k * ((w : ℤ) ^ i)) (Nat.card L - 1 : ℤ) :=
    hp_cop.pow_left.mul_left hwi_icop
  have hpow_w : w * w ^ (i - 1) = w ^ i := by
    rw [← pow_succ', Nat.sub_add_cancel hi1]
  have hpowZ_w : (w : ZMod N) * (w : ZMod N) ^ (i - 1) = (w : ZMod N) ^ i := by
    simpa [Nat.cast_mul, Nat.cast_pow] using congrArg (Nat.cast (R := ZMod N)) hpow_w
  have hmod_w : ((w % N * w ^ (i - 1)) * p ^ k) % N = (p ^ k * w ^ i) % N := by
    change ((w % N * w ^ (i - 1)) * p ^ k) ≡ (p ^ k * w ^ i) [MOD N]
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [ZMod.natCast_mod]
    rw [hpowZ_w, mul_comm]
  have hmod_we : ((w % N * w ^ (i - 1)) * e * p ^ k) % N = ((p ^ k * w ^ i) * e) % N := by
    change ((w % N * w ^ (i - 1)) * e * p ^ k) ≡ ((p ^ k * w ^ i) * e) [MOD N]
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [ZMod.natCast_mod]
    rw [hpowZ_w]
    ring
  have horth_pkwi : (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
      (phiPerm ((p : ℤ) ^ k * ((w : ℤ) ^ i)) hpkwi_icop) := by
    rcases hk with hk1 | hk2
    · rw [hmod_w] at hk1
      have hdvd : (Nat.card L - 1 : ℤ) ∣ (e : ℤ) - ((p : ℤ) ^ k * (w : ℤ) ^ i) := by
        rw [hN_int, ← Int.modEq_iff_dvd]
        exact Int.natCast_modEq_iff.mpr hk1
      exact isOrthomorphism_phiPerm_of_congr he_icop hpkwi_icop hdvd horth_e
    · rw [hmod_we] at hk2
      have hdvd : (Nat.card L - 1 : ℤ) ∣ (e : ℤ) * ((p : ℤ) ^ k * (w : ℤ) ^ i) - 1 := by
        rw [hN_int, ← Int.modEq_iff_dvd,
          show (e : ℤ) * ((p : ℤ) ^ k * (w : ℤ) ^ i) = ((p ^ k * w ^ i * e : ℕ) : ℤ) by
            push_cast; ring]
        exact Int.natCast_modEq_iff.mpr hk2.symm
      exact isOrthomorphism_phiPerm_of_inv he_icop hpkwi_icop hdvd horth_e
  exact isOrthomorphism_phiPerm_pow_char_mul p eV k hwi_icop hpkwi_icop horth_pkwi

private lemma mem_adjoinRoot_eq_aeval_packFromIndex {p base d R : ℕ} [Fact p.Prime]
    [Fact (Irreducible (kroneckerModPoly p base d R))] (hpb : p ≤ base) (hd1 : 1 ≤ d) :
    ∀ u : AdjoinRoot (kroneckerModPoly p base d R),
      ∃ idx < p ^ d,
        u = Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
          (polyOfPacked p base d (packFromIndex p base d idx)) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  let L := AdjoinRoot (kroneckerModPoly p base d R)
  have _ : FiniteDimensional (ZMod p) L :=
    Module.Finite.of_basis
      (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := p)).ne_zero).basis
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  let _ : Fintype L := Fintype.ofFinite L
  have hcard : Fintype.card L = Fintype.card (Fin (p ^ d)) := by
    rw [← Nat.card_eq_fintype_card, adjoinRoot_natCard hd1, Fintype.card_fin]
  let g : Fin (p ^ d) → L := fun i ↦
    Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
      (polyOfPacked p base d (packFromIndex p base d i.1))
  have hginj : Function.Injective g := fun i j hij ↦ by
    have hi := packFromIndex_spec hp0 hpb d i.1 i.2
    have hj := packFromIndex_spec hp0 hpb d j.1 j.2
    have hpk := (adjoinRoot_aeval_polyOfPacked_eq_iff (p := p) (base := base) (d := d) (R := R)
      hpb hd1 hi.1 hj.1).mp hij
    have hidx := congrArg (indexFromPack p base d) hpk
    rw [hi.2, hj.2] at hidx
    exact Fin.ext hidx
  have hgsurj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard.symm⟩ |>.2
  intro u
  obtain ⟨⟨idx, hidx⟩, rfl⟩ := hgsurj u
  exact ⟨idx, hidx, rfl⟩

/-! ### 4. Split-Tree Assembly Helpers and Master Theorems -/

/-- Combines two adjacent `checkOrbSlice` halves of width `2 ^ k` into one slice of width
`2 ^ (k + 1)`. -/
theorem checkOrbSlice_succ (p base d R e : ℕ) (covTree : PackTree (ℕ × ℕ × Bool))
    (k start : ℕ) (h1 : checkOrbSlice p base d R e covTree k start = true)
    (h2 : checkOrbSlice p base d R e covTree k (start + (1 <<< k)) = true) :
    checkOrbSlice p base d R e covTree (k + 1) start = true := by
  change (if p ^ d ≤ start then true else
    checkOrbSlice p base d R e covTree k start &&
      checkOrbSlice p base d R e covTree k (start + (1 <<< k))) = true
  split_ifs
  · rfl
  · simp only [Bool.and_eq_true]; exact ⟨h1, h2⟩

/-- Combines pre-verified left/right subtrees in `checkMooreTree`. -/
theorem checkMooreTree_node (p base d R e len : ℕ) (exps : List ℕ) (v : ℕ)
    (l r : PackTree ℕ) (hv : checkMooreElem p base d R e len exps v = true)
    (hl : checkMooreTree p base d R e len exps l = true)
    (hr : checkMooreTree p base d R e len exps r = true) :
    checkMooreTree p base d R e len exps (.node v l r) = true := by
  simp only [checkMooreTree, PackTree.all, Bool.and_eq_true]
  exact ⟨⟨hv, hl⟩, hr⟩

private theorem exists_pg_and_orths_of_packed_aux
    {K : Type*} [Field K] [Finite K]
    {p base d R e r len powPowOrb n : ℕ} [Fact p.Prime]
    (hpb : p ≤ base) (hd2 : 2 ≤ d) (hr2 : 2 ≤ r)
    (he : e = 1 ∨ e = 2) (hKcard : Nat.card K = p ^ e)
    (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    [Fact (Irreducible (kroneckerModPoly p base d R))]
    [Finite (AdjoinRoot (kroneckerModPoly p base d R))]
    [Algebra K (AdjoinRoot (kroneckerModPoly p base d R))]
    (hfin : Module.finrank K (AdjoinRoot (kroneckerModPoly p base d R)) = r)
    {exps : List ℕ} (hexps : ∀ exp ∈ exps, exp < 2 ^ len)
    (seedTree : PackTree ℕ) (repTree : PackTree (ℕ × ℕ × ℕ))
    (covTree : PackTree (ℕ × ℕ × Bool))
    (hmoore : checkMooreTree p base d R e len exps seedTree = true)
    (hrep : checkRepTree p base d R seedTree repTree = true)
    (hcov : checkCovTree p base d R repTree covTree = true)
    (hpowOrb : p ^ d ≤ 2 ^ powPowOrb)
    (horb : checkOrbSlice p base d R e covTree powPowOrb 0 = true)
    {ws : List ℕ} (hne_ws : ws ≠ [])
    (hws : ws.all (fun w => checkExpReduction (p ^ d - 1) p d n w exps) = true) :
    (∃ calS : Finset (ProjectiveSpaceOn K (r - 1) (ℙ K (Fin r → K))),
        calS.card = n + 1 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn K (r - 1) (ℙ K (Fin r → K))))) ∧
      (∀ w ∈ ws,
        ∃ (eV : (Fin ((r - 1) + 1) → K) ≃ₗ[K] AdjoinRoot (kroneckerModPoly p base d R))
          (hw : IsCoprime (w : ℤ) (Nat.card (AdjoinRoot (kroneckerModPoly p base d R)) - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ n →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl _)).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i)) := by
  let L := AdjoinRoot (kroneckerModPoly p base d R)
  have hd1 : 1 ≤ d := by omega
  have _ : FiniteDimensional (ZMod p) L :=
    Module.Finite.of_basis
      (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := p)).ne_zero).basis
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  have _ : CharP L p := (Algebra.charP_iff (ZMod p) L p).mp (ZMod.charP p)
  set S₀ : Set L := { x | ∃ s, (∃ v, seedTree.mem id s = some v) ∧
    x = Polynomial.aeval (AdjoinRoot.root (kroneckerModPoly p base d R))
      (polyOfPacked p base d s) }
  have hS₀_spec :
      ∀ exp ∈ exps, ∀ u ∈ S₀,
        LinearIndependent K ![(1 : L), u ^ (exp : ℤ), (u + 1) ^ (exp : ℤ)] := by
    intro exp hexp_mem u hu
    rcases hu with ⟨s, ⟨v, hv⟩, rfl⟩
    obtain ⟨hs_eq, hnode⟩ := PackTree.all_mem_eq_some hmoore hv
    subst hs_eq
    exact (checkMooreElem_spec hKcard he hpb hd2 hR hbound_mul hbound_red hexps hnode).2 exp
      hexp_mem
  have hseed_norm : ∀ s v, seedTree.mem id s = some v → isNormPacked p base d s = true := by
    intro s v hv
    obtain ⟨hs_eq, hnode⟩ := PackTree.all_mem_eq_some hmoore hv
    subst hs_eq
    exact (checkMooreElem_spec hKcard he hpb hd2 hR hbound_mul hbound_red hexps hnode).1
  have hrep_spec := checkRepTree_spec hpb hd2 hR hbound_mul hbound_red hrep
    (S₀ := S₀) (fun s hs ↦ ⟨s, hs, rfl⟩) hseed_norm
  have hcov_spec := checkCovTree_spec hpb hd2 hR hbound_mul hbound_red hcov
    (S₀ := S₀) hrep_spec
  have horb_all : ∀ idx < p ^ d, anyFrobMem p base d R e covTree idx = true :=
    allPow2_iff_forall hpowOrb horb
  have hmem_orb : ∀ u : L, u ∉ Set.range (algebraMap K L) → InOrbitClosure L p S₀ u := by
    intro u hu
    obtain ⟨idx, hidx, rfl⟩ := mem_adjoinRoot_eq_aeval_packFromIndex (p := p) (base := base)
      (d := d) (R := R) hpb hd1 u
    exact anyFrobMem_spec hKcard he hpb hd2 hR hbound_mul hbound_red hcov_spec hidx
      (horb_all idx hidx) hu
  let eV : (Fin ((r - 1) + 1) → K) ≃ₗ[K] L :=
    LinearEquiv.ofFinrankEq _ _
      (by rw [Module.finrank_fin_fun, Nat.sub_add_cancel (by omega), hfin])
  let eVr : (Fin r → K) ≃ₗ[K] L :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hfin])
  have hcardL : Nat.card L - 1 = p ^ d - 1 := by rw [adjoinRoot_natCard hd1]
  have horth_all : ∀ w ∈ ws,
      ∃ hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ), ∀ i : ℕ, 1 ≤ i → i ≤ n →
        (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))).IsOrthomorphism
          ((phiPerm (w : ℤ) hw) ^ i) := by
    intro w hw_mem
    have hchk_w := (List.all_eq_true.mp hws) w hw_mem
    refine checkExpReduction_spec p eV hcardL hchk_w fun exp hexp_mem hexp_cop ↦ ?_
    rw [isOrthomorphism_phiPerm_iff]
    intro u hu
    exact linearIndependent_one_pair_of_inOrbitClosure p (exp : ℤ) (hS₀_spec exp hexp_mem)
      (hmem_orb u hu)
  obtain ⟨w₀, hw₀_mem⟩ := List.exists_mem_of_ne_nil ws hne_ws
  obtain ⟨hw₀, hpow₀⟩ := horth_all w₀ hw₀_mem
  let Sp := ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ K L))
  obtain ⟨calS₀, hcard₀, -, hmut₀⟩ := Sp.exists_finset_isMutuallyOrthogoval_pow_smul_of_one_le
    (f := phiPerm (w₀ : ℤ) hw₀) (n := n) (by omega) hpow₀
  obtain ⟨calS, hcardS, hmutS⟩ := ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
    (Projectivization.mapEquiv eVr).symm hcard₀ hmut₀
  exact ⟨⟨calS, hcardS, hmutS⟩, fun w hw_mem ↦ ⟨eV, horth_all w hw_mem⟩⟩

/-- Certifies `n + 1` mutually orthogoval `PG(d - 1, F)` spaces over any field `F` with
`Nat.card F = p` (`p` prime) together with all tabulated `Φ_{w^i}` orthomorphisms in `ws`. -/
theorem exists_pg_and_orths_of_packed
    {F : Type*} [Field F] [Finite F]
    {p base d R len powPowIrr powPowOrb n : ℕ} [Fact p.Prime]
    (hF : Nat.card F = p) (hpb : p ≤ base) (hd2 : 2 ≤ d)
    (hR : isNormPacked p base d R = true)
    (hpowIrr : p ^ (d / 2) ≤ 2 ^ powPowIrr)
    (hirred_bound : (p - 1) + (d / 2) * (p - 1) ^ 2 < base)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    (hirr : checkIrredPacked p base d R powPowIrr = true)
    {exps : List ℕ} (hexps : ∀ exp ∈ exps, exp < 2 ^ len)
    (seedTree : PackTree ℕ) (repTree : PackTree (ℕ × ℕ × ℕ))
    (covTree : PackTree (ℕ × ℕ × Bool))
    (hmoore : checkMooreTree p base d R 1 len exps seedTree = true)
    (hrep : checkRepTree p base d R seedTree repTree = true)
    (hcov : checkCovTree p base d R repTree covTree = true)
    (hpowOrb : p ^ d ≤ 2 ^ powPowOrb)
    (horb : checkOrbSlice p base d R 1 covTree powPowOrb 0 = true)
    {ws : List ℕ} (hne_ws : ws ≠ [])
    (hws : ws.all (fun w => checkExpReduction (p ^ d - 1) p d n w exps) = true) :
    (∃ calS : Finset (ProjectiveSpaceOn F (d - 1) (ℙ F (Fin d → F))),
        calS.card = n + 1 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F (d - 1) (ℙ F (Fin d → F))))) ∧
      (∀ w ∈ ws,
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L)
          (eV : (Fin ((d - 1) + 1) → F) ≃ₗ[F] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ n →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i)) := by
  have _ : Fact (Irreducible (kroneckerModPoly p base d R)) :=
    adjoinRoot_fact_irred hpb hd2 hpowIrr hirred_bound hirr
  let L := AdjoinRoot (kroneckerModPoly p base d R)
  have hd1 : 1 ≤ d := by omega
  have _ : FiniteDimensional (ZMod p) L :=
    Module.Finite.of_basis
      (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := p)).ne_zero).basis
  have _ : Finite L := Module.finite_of_finite (ZMod p)
  have hfin : Module.finrank (ZMod p) L = d := adjoinRoot_finrank hd1
  have hcardZ : Nat.card (ZMod p) = p ^ 1 := by simp
  obtain ⟨hpgZ, horthZ⟩ := exists_pg_and_orths_of_packed_aux (K := ZMod p) (p := p) (base := base)
    (d := d) (R := R) (e := 1) (r := d) (len := len) (powPowOrb := powPowOrb) (n := n)
    hpb hd2 hd2 (Or.inl rfl) hcardZ hR hbound_mul hbound_red hfin hexps seedTree repTree covTree
    hmoore hrep hcov hpowOrb horb hne_ws hws
  have hpgZ' : ∃ calS : Finset (ProjectiveSpaceOn (ZMod p) (d - 1)
      (ℙ (ZMod p) (Fin ((d - 1) + 1) → ZMod p))),
      calS.card = n + 1 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (ZMod p) (d - 1)
          (ℙ (ZMod p) (Fin ((d - 1) + 1) → ZMod p)))) := by
    let eCast : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin ((d - 1) + 1) → ZMod p) :=
      LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr (by omega))
    obtain ⟨calS₀, hcard₀, hmut₀⟩ := hpgZ
    exact ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
      (Projectivization.mapEquiv eCast) hcard₀ hmut₀
  obtain ⟨calS₁, hcard₁, hmut₁⟩ := exists_finset_isMutuallyOrthogoval_pg_of_card_eq
    (K₀ := ZMod p) (K := F) (by simp [hF]) hpgZ'
  let eCastF : (Fin ((d - 1) + 1) → F) ≃ₗ[F] (Fin d → F) :=
    LinearEquiv.funCongrLeft F F (finCongr (by omega))
  have hpgF := ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
    (Projectivization.mapEquiv eCastF) hcard₁ hmut₁
  refine ⟨hpgF, fun w hw_mem ↦ ?_⟩
  obtain ⟨eVZ, hwZ, hpowZ⟩ := horthZ w hw_mem
  let σ : F ≃+* ZMod p := ringEquivOfFiniteFieldCardEq (by simp [hF])
  let instAlg : Algebra F L := (RingHom.comp (algebraMap (ZMod p) L) σ.toRingHom).toAlgebra
  have hfinL : Module.finrank F L = d := by
    have hcard_eq := Module.natCard_eq_pow_finrank (K := F) (V := L)
    rw [adjoinRoot_natCard hd1, hF] at hcard_eq
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hcard_eq.symm
  let eVF : (Fin ((d - 1) + 1) → F) ≃ₗ[F] L :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, Nat.sub_add_cancel (by omega),
      hfinL])
  refine ⟨L, inferInstance, inferInstance, instAlg, eVF, hwZ, fun i hi1 hin ↦ ?_⟩
  have hZ := hpowZ i hi1 hin
  rw [phiPerm_pow (w : ℤ) hwZ i, isOrthomorphism_phiPerm_iff] at hZ ⊢
  intro u hu
  have huZ : u ∉ Set.range (algebraMap (ZMod p) L) := fun ⟨c, hc⟩ ↦
    hu ⟨σ.symm c, by
      change (algebraMap (ZMod p) L) (σ (σ.symm c)) = u
      simp [hc]⟩
  have hliZ := hZ u huZ
  rw [Fintype.linearIndependent_iff] at hliZ ⊢
  intro g hsum k
  have hsumZ : ∑ j : Fin 3, σ (g j) • ![(1 : L), u ^ ((w : ℤ) ^ i), (u + 1) ^ ((w : ℤ) ^ i)] j =
      0 := by
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  exact σ.injective (by simpa using hliZ (fun j ↦ σ (g j)) hsumZ k)

/-- Certifies `n + 1` mutually orthogoval `PG(r - 1, F)` spaces over any field `F` of cardinality
`4` (`p = 2, e = 2, d = 2 * r`), together with all tabulated `Φ_{w^i}` orthomorphisms in `ws`. -/
theorem exists_pg_and_orths_of_packed_f4
    {F : Type*} [Field F] [Finite F]
    {base r R len powPowIrr powPowOrb n : ℕ}
    (hF : Nat.card F = 4) (hpb : 2 ≤ base) (hr2 : 2 ≤ r)
    (hR : isNormPacked 2 base (2 * r) R = true)
    (hpowIrr : 2 ^ ((2 * r) / 2) ≤ 2 ^ powPowIrr)
    (hirred_bound : 1 + ((2 * r) / 2) * 1 ^ 2 < base)
    (hbound_mul : (2 * r) * 1 ^ 2 < base)
    (hbound_red : 2 * (2 * r) - 1 < base)
    (hirr : checkIrredPacked 2 base (2 * r) R powPowIrr = true)
    {exps : List ℕ} (hexps : ∀ exp ∈ exps, exp < 2 ^ len)
    (seedTree : PackTree ℕ) (repTree : PackTree (ℕ × ℕ × ℕ))
    (covTree : PackTree (ℕ × ℕ × Bool))
    (hmoore : checkMooreTree 2 base (2 * r) R 2 len exps seedTree = true)
    (hrep : checkRepTree 2 base (2 * r) R seedTree repTree = true)
    (hcov : checkCovTree 2 base (2 * r) R repTree covTree = true)
    (hpowOrb : 2 ^ (2 * r) ≤ 2 ^ powPowOrb)
    (horb : checkOrbSlice 2 base (2 * r) R 2 covTree powPowOrb 0 = true)
    {ws : List ℕ} (hne_ws : ws ≠ [])
    (hws : ws.all (fun w => checkExpReduction (2 ^ (2 * r) - 1) 2 (2 * r) n w exps) = true) :
    (∃ calS : Finset (ProjectiveSpaceOn F (r - 1) (ℙ F (Fin r → F))),
        calS.card = n + 1 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
          (calS : Set (ProjectiveSpaceOn F (r - 1) (ℙ F (Fin r → F))))) ∧
      (∀ w ∈ ws,
        ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L)
          (eV : (Fin ((r - 1) + 1) → F) ≃ₗ[F] L)
          (hw : IsCoprime (w : ℤ) (Nat.card L - 1 : ℤ)),
          ∀ i : ℕ, 1 ≤ i → i ≤ n →
            (ProjectiveSpaceOn.ofLinearEquiv eV (Equiv.refl (ℙ F L))).IsOrthomorphism
              ((phiPerm (w : ℤ) hw) ^ i)) := by
  have hirr_fact : Fact (Irreducible (kroneckerModPoly 2 base (2 * r) R)) :=
    adjoinRoot_fact_irred hpb (by omega) hpowIrr hirred_bound hirr
  let L := AdjoinRoot (kroneckerModPoly 2 base (2 * r) R)
  have _ : FiniteDimensional (ZMod 2) L :=
    Module.Finite.of_basis
      (AdjoinRoot.powerBasis (kroneckerModPoly_monic (p := 2)).ne_zero).basis
  have _ : Finite L := Module.finite_of_finite (ZMod 2)
  obtain ⟨φ⟩ := adjoinRoot_exists_algHom_galoisField22 (base := base) (d := 2 * r) (R := R)
    hirr_fact (by omega) ⟨r, rfl⟩
  let instAlgG : Algebra (GaloisField 2 2) L := φ.toRingHom.toAlgebra
  have _ : IsScalarTower (ZMod 2) (GaloisField 2 2) L :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have hfinL : Module.finrank (GaloisField 2 2) L = r := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) (GaloisField 2 2) L
    rw [GaloisField.finrank 2 (by omega), adjoinRoot_finrank (by omega)] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hcardG : Nat.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [GaloisField.card 2 2 (by omega)]
  obtain ⟨hpgG, horthG⟩ := exists_pg_and_orths_of_packed_aux (K := GaloisField 2 2) (p := 2)
    (base := base) (d := 2 * r) (R := R) (e := 2) (r := r) (len := len)
    (powPowOrb := powPowOrb) (n := n) hpb (by omega) hr2 (Or.inr rfl) hcardG hR hbound_mul
    (by simpa using hbound_red) hfinL hexps seedTree repTree covTree hmoore hrep hcov hpowOrb
    horb hne_ws hws
  have hpgG' : ∃ calS : Finset (ProjectiveSpaceOn (GaloisField 2 2) (r - 1)
      (ℙ (GaloisField 2 2) (Fin ((r - 1) + 1) → GaloisField 2 2))),
      calS.card = n + 1 ∧ ProjectiveSpaceOn.IsMutuallyOrthogoval
        (calS : Set (ProjectiveSpaceOn (GaloisField 2 2) (r - 1)
          (ℙ (GaloisField 2 2) (Fin ((r - 1) + 1) → GaloisField 2 2)))) := by
    let eCast : (Fin r → GaloisField 2 2) ≃ₗ[GaloisField 2 2]
        (Fin ((r - 1) + 1) → GaloisField 2 2) :=
      LinearEquiv.funCongrLeft (GaloisField 2 2) (GaloisField 2 2) (finCongr (by omega))
    obtain ⟨calS₀, hcard₀, hmut₀⟩ := hpgG
    exact ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
      (Projectivization.mapEquiv eCast) hcard₀ hmut₀
  obtain ⟨calS₁, hcard₁, hmut₁⟩ := exists_finset_isMutuallyOrthogoval_pg_of_card_eq
    (K₀ := GaloisField 2 2) (K := F) (by rw [hcardG, hF]; norm_num) hpgG'
  let eCastF : (Fin ((r - 1) + 1) → F) ≃ₗ[F] (Fin r → F) :=
    LinearEquiv.funCongrLeft F F (finCongr (by omega))
  have hpgF := ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_of_equiv
    (Projectivization.mapEquiv eCastF) hcard₁ hmut₁
  refine ⟨hpgF, fun w hw_mem ↦ ?_⟩
  obtain ⟨eVG, hwG, hpowG⟩ := horthG w hw_mem
  let σ : F ≃+* GaloisField 2 2 := ringEquivOfFiniteFieldCardEq (by rw [hcardG, hF]; norm_num)
  let instAlgF : Algebra F L :=
    (RingHom.comp (algebraMap (GaloisField 2 2) L) σ.toRingHom).toAlgebra
  have hfinLF : Module.finrank F L = r := by
    have hcard_eq := Module.natCard_eq_pow_finrank (K := F) (V := L)
    rw [adjoinRoot_natCard (by omega), hF, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul] at hcard_eq
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
      (Nat.pow_right_injective (by decide : 1 < 2) hcard_eq.symm)
  let eVF : (Fin ((r - 1) + 1) → F) ≃ₗ[F] L :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, Nat.sub_add_cancel (by omega),
      hfinLF])
  refine ⟨L, inferInstance, inferInstance, instAlgF, eVF, hwG, fun i hi1 hin ↦ ?_⟩
  have hG := hpowG i hi1 hin
  rw [phiPerm_pow (w : ℤ) hwG i, isOrthomorphism_phiPerm_iff] at hG ⊢
  intro u hu
  have huG : u ∉ Set.range (algebraMap (GaloisField 2 2) L) := fun ⟨c, hc⟩ ↦
    hu ⟨σ.symm c, by
      change (algebraMap (GaloisField 2 2) L) (σ (σ.symm c)) = u
      simp [hc]⟩
  have hliG := hG u huG
  rw [Fintype.linearIndependent_iff] at hliG ⊢
  intro g hsum k
  have hsumG : ∑ j : Fin 3, σ (g j) • ![(1 : L), u ^ ((w : ℤ) ^ i), (u + 1) ^ ((w : ℤ) ^ i)] j =
      0 := by
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  exact σ.injective (by simpa using hliG (fun j ↦ σ (g j)) hsumG k)

end

end Papers.arxiv_2403_12860

