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

public import Papers.arxiv_2403_12860.ProjectivePhi

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

/-!
# Structural-Recursion Kronecker Polynomial Arithmetic

Kernel-reducible Kronecker-packed arithmetic in `(ZMod p)[X] / (X ^ d - R)`, irreducibility
certification via `checkIrredPacked`, primitive-element `orderOf` verification, and `AdjoinRoot`
finite-field bridges for Mark Saaltink, *Mutually orthogoval projective and affine spaces*
(`arXiv:2403.12860v1`), formalized under standard Lean axioms.

## Main declarations

- Packed polynomial operations and evaluation: `forceNat`, `limb`, `isNormPacked`, `normLimbsAux`,
  `addPacked`, `negPackedAux`, `subPacked`, `neg1SubPacked`, `redDown`, `mulPackedFast`,
  `powPackedFast`, `pow2Arr`, `powFromList`, `packFromIndex`, `indexFromPack`, `polyOfPacked`.
- Specification and irreducibility theorems: `polyOfPacked_inj`, `addPacked_spec`,
  `subPacked_spec`, `neg1SubPacked_spec`, `mulPackedFast_spec`, `powPackedFast_spec`,
  `pow2Arr_spec`, `powFromList_spec`.

## Source correspondence

- Infrastructure supporting `higher-dimensions.tex`, Section 3
  (`\label{thm:big-sets-pg}`, lines 365–395; Lemma at lines 398–405; `\label{thm:lo-pg3-f3}`,
  lines 407–416).

## Formalization notes

None in this engine module; source discrepancies appear in the example modules.
-/

namespace Papers.arxiv_2403_12860

@[expose] public section

open scoped Polynomial

/-! ### 1. Structural-Recursion Kronecker Arithmetic -/

/-- Strict evaluation helper forcing `n : ℕ` to WHNF in kernel reductions (`rfl`). -/
def forceNat {α : Type*} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

@[simp] theorem forceNat_eq {α : Type*} (n : ℕ) (k : ℕ → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- `j`-th `base`-ary limb of `x`. -/
def limb (base j x : ℕ) : ℕ := (x / base ^ j) % base

/-- Checks that `x < base ^ k` and every limb `j < k` satisfies `limb base j x < p`. -/
def isNormPacked (p base : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == 0
  | k + 1, x => (x % base < p) && isNormPacked p base k (x / base)

/-- Normalizes the lowest `k` limbs of `x` modulo `p` and zeroes all higher limbs. -/
def normLimbsAux (p base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x =>
    forceNat (normLimbsAux p base k (x / base)) fun hi =>
      (x % base) % p + hi * base

/-- Addition of two normalized Kronecker-packed polynomials over `ZMod p`. -/
def addPacked (p base d x y : ℕ) : ℕ :=
  normLimbsAux p base d (x + y)

/-- Negation of a Kronecker-packed polynomial over `ZMod p`. -/
def negPackedAux (p base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x =>
    forceNat (negPackedAux p base k (x / base)) fun hi =>
      (p - (x % base) % p) % p + hi * base

/-- Subtraction `x - y` of two normalized Kronecker-packed polynomials over `ZMod p`. -/
def subPacked (p base d x y : ℕ) : ℕ :=
  addPacked p base d x (negPackedAux p base d y)

/-- Evaluation of `-1 - x` on a normalized Kronecker-packed polynomial over `ZMod p`. -/
def neg1SubPacked (p base d x : ℕ) : ℕ :=
  subPacked p base d (p - 1) x

/-- Structural-recursion top-down polynomial remainder reducing `s` limbs down to degree `< deg`
modulo `X ^ deg - R`. -/
def redDown (p base deg R : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => normLimbsAux p base deg acc
  | s + 1, shiftPow, loShift, acc =>
    forceNat (((acc / shiftPow) % base) % p) fun c =>
      if c == 0 then
        forceNat (acc % shiftPow) fun lo =>
          redDown p base deg R s (shiftPow / base) (loShift / base) lo
      else
        forceNat ((acc % shiftPow) + (c * R) * loShift) fun acc' =>
          redDown p base deg R s (shiftPow / base) (loShift / base) acc'

/-- Fast Kronecker multiplication modulo `(p, X ^ d - R)`. For `p = 2`, skips pre-normalization. -/
def mulPackedFast (p base d R topShift topLoShift x y : ℕ) : ℕ :=
  if p == 2 then
    redDown 2 base d R (d - 1) topShift topLoShift (x * y)
  else
    forceNat (normLimbsAux p base (2 * d - 1) (x * y)) fun prod =>
      redDown p base d R (d - 1) topShift topLoShift prod

/-- Fast structural-recursion binary exponentiation modulo `(p, X ^ d - R)`. -/
def powPackedFast (p base d R topShift topLoShift : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, e =>
    if e == 0 then 1
    else if e == 1 then b
    else
      forceNat (mulPackedFast p base d R topShift topLoShift b b) fun b2 =>
      forceNat (powPackedFast p base d R topShift topLoShift fuel b2 (e / 2)) fun res =>
        if e % 2 == 1 then mulPackedFast p base d R topShift topLoShift b res else res

/-- Precomputes `[b, b^2, b^4, ...]` of length `k` modulo `(p, X ^ d - R)`. -/
def pow2Arr (p base d R topShift topLoShift : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur =>
    cur :: forceNat (mulPackedFast p base d R topShift topLoShift cur cur) fun sq =>
      pow2Arr p base d R topShift topLoShift k sq

/-- Checks that `ps` is a valid `pow2Arr` list starting at `b` modulo `(p, X ^ d - R)`. -/
def checkPow2Arr (p base d R topShift topLoShift : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, p0 :: ps =>
    (p0 == cur) &&
      forceNat (mulPackedFast p base d R topShift topLoShift cur cur) fun sq =>
        checkPow2Arr p base d R topShift topLoShift sq ps

/-- Evaluates `∏_{i} ps[i]^(bit_i e)` for a precomputed `pow2Arr` list `ps`. -/
def powFromList (p base d R topShift topLoShift : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | pm :: rest, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then mulPackedFast p base d R topShift topLoShift acc pm else acc
      forceNat acc' fun acc'' => powFromList p base d R topShift topLoShift rest (e / 2) acc''

/-- Converts a dense base-`p` index `idx < p ^ k` into a `base`-packed `ℕ`. -/
def packFromIndex (p base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, idx =>
    forceNat (packFromIndex p base k (idx / p)) fun hi =>
      idx % p + hi * base

/-- Converts a `base`-packed `ℕ` with limbs `< p` back into its dense base-`p` index. -/
def indexFromPack (p base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x =>
    forceNat (indexFromPack p base k (x / base)) fun hi =>
      x % base + p * hi

/-- Horner decoding of a `base`-packed `ℕ` as a polynomial in `(ZMod p)[X]`. -/
noncomputable def polyOfPacked (p base : ℕ) : ℕ → ℕ → (ZMod p)[X]
  | 0, _ => 0
  | k + 1, x =>
    Polynomial.C ((x % base : ℕ) : ZMod p) + Polynomial.X * polyOfPacked p base k (x / base)

/-- Divide-and-conquer bounded universal check over `[start, min n (start + 2^k))`. -/
def allPow2 (n : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, start => if start < n then f start else true
  | k + 1, start =>
    if n ≤ start then true
    else allPow2 n f k start && allPow2 n f k (start + (1 <<< k))

/-- Checks irreducibility of `X ^ d - R` for candidate divisors of degree `m`. -/
def checkIrredForDeg (p base d pf m powPow : ℕ) : Bool :=
  let topShift := base ^ d
  let topLoShift := base ^ (d - m)
  allPow2 (p ^ m) (fun idx =>
    forceNat (packFromIndex p base m idx) fun G =>
      redDown p base m G (d - m + 1) topShift topLoShift pf != 0) powPow 0

/-- Checks irreducibility of `X ^ d - R` over `ZMod p` by testing all monic divisors of degree
`1 ≤ m ≤ d / 2`. -/
def checkIrredPacked (p base d R powPow : ℕ) : Bool :=
  let pf := negPackedAux p base d R + base ^ d
  (List.range (d / 2)).all fun m0 =>
    checkIrredForDeg p base d pf (m0 + 1) powPow

end

public section

open scoped Polynomial

theorem limb_def (base j x : ℕ) : limb base j x = (x / base ^ j) % base := rfl

theorem isNormPacked_zero_eq (p base x : ℕ) : isNormPacked p base 0 x = (x == 0) := rfl

theorem isNormPacked_succ_eq (p base k x : ℕ) :
    isNormPacked p base (k + 1) x = ((x % base < p) && isNormPacked p base k (x / base)) := rfl

theorem packFromIndex_zero_eq (p base idx : ℕ) : packFromIndex p base 0 idx = 0 := rfl

theorem packFromIndex_succ_eq (p base k idx : ℕ) :
    packFromIndex p base (k + 1) idx =
      forceNat (packFromIndex p base k (idx / p)) fun hi => idx % p + hi * base := rfl

theorem indexFromPack_zero_eq (p base x : ℕ) : indexFromPack p base 0 x = 0 := rfl

theorem indexFromPack_succ_eq (p base k x : ℕ) :
    indexFromPack p base (k + 1) x =
      forceNat (indexFromPack p base k (x / base)) fun hi => x % base + p * hi := rfl

theorem polyOfPacked_zero_eq (p base x : ℕ) : polyOfPacked p base 0 x = 0 := rfl

theorem polyOfPacked_succ_eq (p base k x : ℕ) :
    polyOfPacked p base (k + 1) x =
      Polynomial.C ((x % base : ℕ) : ZMod p) + Polynomial.X * polyOfPacked p base k (x / base) :=
  rfl

theorem checkIrredPacked_def (p base d R powPow : ℕ) :
    checkIrredPacked p base d R powPow =
      (List.range (d / 2)).all fun m0 =>
        checkIrredForDeg p base d (negPackedAux p base d R + base ^ d) (m0 + 1) powPow := rfl

/-! ### 2. Limb and `polyOfPacked` Lemmas -/

private lemma limb_zero (base x : ℕ) : limb base 0 x = x % base := by simp [limb]

private lemma limb_succ (base j x : ℕ) : limb base (j + 1) x = limb base j (x / base) := by
  simp [limb, pow_succ', Nat.div_div_eq_div_mul]

theorem allPow2_true_of {n : ℕ} {f : ℕ → Bool} :
    ∀ k start, allPow2 n f k start = true → ∀ j, start ≤ j → j < min n (start + 2 ^ k) →
      f j = true
  | 0, start, h, j, hj1, hj2 => by
    have hlt : start < n := by omega
    have hjeq : j = start := by omega
    subst hjeq; simpa [allPow2, hlt] using h
  | k + 1, start, h, j, hj1, hj2 => by
    by_cases hns : n ≤ start
    · omega
    · simp only [allPow2, hns, ↓reduceIte, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
      by_cases hjmid : j < start + 2 ^ k
      · exact allPow2_true_of k start h.1 j hj1 (by omega)
      · exact allPow2_true_of k (start + 2 ^ k) h.2 j (by omega)
          (by rw [pow_succ'] at hj2; omega)

theorem allPow2_iff_forall {n k : ℕ} {f : ℕ → Bool} (hk : n ≤ 2 ^ k) :
    allPow2 n f k 0 = true → ∀ j < n, f j = true := fun h j hj ↦
  allPow2_true_of k 0 h j (Nat.zero_le j) (by omega)

theorem isNormPacked_iff {p base : ℕ} (hb : 0 < base) :
    ∀ k x, isNormPacked p base k x = true ↔ x < base ^ k ∧ ∀ j < k, limb base j x < p
  | 0, x => by simp [isNormPacked]
  | k + 1, x => by
    simp only [isNormPacked, Bool.and_eq_true, decide_eq_true_eq, isNormPacked_iff hb k (x / base)]
    constructor
    · rintro ⟨hx0, hdiv, hlimbs⟩
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [pow_succ', mul_comm]; exact (Nat.div_lt_iff_lt_mul hb).mp hdiv
      · cases j with
        | zero => simpa [limb_zero] using hx0
        | succ j => rw [limb_succ]; exact hlimbs j (by omega)
    · rintro ⟨hx, hlimbs⟩
      refine ⟨by simpa [limb_zero] using hlimbs 0 (Nat.zero_lt_succ k), ?_, fun j hj ↦ ?_⟩
      · rw [pow_succ', mul_comm] at hx; exact (Nat.div_lt_iff_lt_mul hb).mpr hx
      · rw [← limb_succ]; exact hlimbs (j + 1) (by omega)

private lemma eq_of_limb_eq {base : ℕ} (hb : 0 < base) :
    ∀ k x y, x < base ^ k → y < base ^ k → (∀ j < k, limb base j x = limb base j y) → x = y
  | 0, x, y, hx, hy, _ => by simp only [pow_zero] at hx hy; omega
  | k + 1, x, y, hx, hy, h => by
    have hx' : x / base < base ^ k := by
      rw [pow_succ', mul_comm] at hx; exact (Nat.div_lt_iff_lt_mul hb).mpr hx
    have hy' : y / base < base ^ k := by
      rw [pow_succ', mul_comm] at hy; exact (Nat.div_lt_iff_lt_mul hb).mpr hy
    have hdiv : x / base = y / base := eq_of_limb_eq hb k (x / base) (y / base) hx' hy'
      fun j hj ↦ by rw [← limb_succ, ← limb_succ]; exact h (j + 1) (by omega)
    have hmod : x % base = y % base := by
      simpa [limb_zero] using h 0 (Nat.zero_lt_succ k)
    rw [← Nat.div_add_mod x base, ← Nat.div_add_mod y base, hdiv, hmod]

theorem eq_sum_limb_mul_pow {base : ℕ} (hb : 0 < base) :
    ∀ k x, x < base ^ k → x = ∑ j ∈ Finset.range k, limb base j x * base ^ j
  | 0, x, hx => by simp only [pow_zero] at hx; simp [show x = 0 by omega]
  | k + 1, x, hx => by
    have hx' : x / base < base ^ k := by
      rw [pow_succ', mul_comm] at hx; exact (Nat.div_lt_iff_lt_mul hb).mpr hx
    have ih := eq_sum_limb_mul_pow hb k (x / base) hx'
    rw [Finset.sum_range_succ', pow_zero, mul_one, limb_zero]
    have hsum : ∑ i ∈ Finset.range k, limb base (i + 1) x * base ^ (i + 1) =
        base * (x / base) := by
      calc ∑ i ∈ Finset.range k, limb base (i + 1) x * base ^ (i + 1)
          = ∑ i ∈ Finset.range k, (limb base i (x / base) * base ^ i) * base := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [limb_succ, pow_succ]; ring
        _ = (∑ i ∈ Finset.range k, limb base i (x / base) * base ^ i) * base :=
            (Finset.sum_mul _ _ _).symm
        _ = (x / base) * base := by rw [← ih]
        _ = base * (x / base) := mul_comm _ _
    rw [hsum, Nat.div_add_mod]

theorem polyOfPacked_coeff (p base : ℕ) :
    ∀ k x j, (polyOfPacked p base k x).coeff j =
      if j < k then ((limb base j x : ℕ) : ZMod p) else 0
  | 0, x, j => by simp [polyOfPacked]
  | k + 1, x, j => by
    cases j with
    | zero => simp [polyOfPacked, limb_zero]
    | succ j => simp [polyOfPacked, polyOfPacked_coeff p base k (x / base) j, limb_succ]

theorem polyOfPacked_eq_sum (p base k x : ℕ) :
    polyOfPacked p base k x =
      ∑ j ∈ Finset.range k, Polynomial.C ((limb base j x : ℕ) : ZMod p) * Polynomial.X ^ j := by
  ext j
  rw [polyOfPacked_coeff]
  change _ = (Polynomial.lcoeff (ZMod p) j) _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j < k
  · rw [ite_eq_left hj, Finset.sum_eq_single j (fun m _ hm ↦ ite_eq_right hm.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h), ite_eq_left rfl]
  · rw [ite_eq_right hj, Finset.sum_eq_zero]
    intro m hm; exact ite_eq_right (by rw [Finset.mem_range] at hm; omega)

theorem polyOfPacked_degree_lt (p base k x : ℕ) :
    (polyOfPacked p base k x).degree < k := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm; rw [polyOfPacked_coeff, ite_eq_right (not_lt.mpr hm)]

theorem polyOfPacked_natDegree_lt {p base k x : ℕ} (hk : 0 < k) :
    (polyOfPacked p base k x).natDegree < k := by
  by_cases h0 : polyOfPacked p base k x = 0
  · simp [h0, hk]
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (polyOfPacked_degree_lt p base k x)

theorem polyOfPacked_inj {p base k x y : ℕ} (hp : 0 < p) (hpb : p ≤ base)
    (hx : isNormPacked p base k x = true) (hy : isNormPacked p base k y = true)
    (heq : polyOfPacked p base k x = polyOfPacked p base k y) : x = y := by
  have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
  obtain ⟨hx1, hx2⟩ := (isNormPacked_iff hb k x).mp hx
  obtain ⟨hy1, hy2⟩ := (isNormPacked_iff hb k y).mp hy
  refine eq_of_limb_eq hb k x y hx1 hy1 fun j hj ↦ ?_
  have hc := congrArg (fun q : (ZMod p)[X] ↦ q.coeff j) heq
  rw [polyOfPacked_coeff, polyOfPacked_coeff, ite_eq_left hj, ite_eq_left hj] at hc
  have hval := congrArg ZMod.val hc
  rwa [ZMod.val_natCast_of_lt (hx2 j hj), ZMod.val_natCast_of_lt (hy2 j hj)] at hval

theorem polyOfPacked_zero (p base k : ℕ) : polyOfPacked p base k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyOfPacked, ih]

theorem polyOfPacked_one {p base k : ℕ} (hb : 1 < base) (hk : 1 ≤ k) :
    polyOfPacked p base k 1 = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    have h0 : 1 % base = 1 := Nat.mod_eq_of_lt hb
    have h1 : 1 / base = 0 := Nat.div_eq_of_lt hb
    simp [polyOfPacked, h0, h1, polyOfPacked_zero]

theorem isNormPacked_zero {p : ℕ} (hp : 0 < p) (base k : ℕ) : isNormPacked p base k 0 = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [isNormPacked, hp, ih]

theorem isNormPacked_one {p base k : ℕ} (hp : 1 < p) (hb : 1 < base) (hk : 1 ≤ k) :
    isNormPacked p base k 1 = true := by
  cases k with
  | zero => omega
  | succ k =>
    have h0 : 1 % base = 1 := Nat.mod_eq_of_lt hb
    have h1 : 1 / base = 0 := Nat.div_eq_of_lt hb
    simp [isNormPacked, h0, h1, hp, isNormPacked_zero (Nat.zero_lt_of_lt hp)]

private lemma sum_limbs_spec (base : ℕ) (hb : 0 < base) :
    ∀ k (c : ℕ → ℕ), (∀ j < k, c j < base) →
      (∑ j ∈ Finset.range k, c j * base ^ j) < base ^ k ∧
        ∀ j < k, limb base j (∑ m ∈ Finset.range k, c m * base ^ m) = c j
  | 0, c, _ => by simp
  | k + 1, c, hc => by
    let rest := ∑ j ∈ Finset.range k, c (j + 1) * base ^ j
    have ih := sum_limbs_spec base hb k (fun j ↦ c (j + 1)) fun j hj ↦ hc (j + 1) (by omega)
    have hsplit : ∑ j ∈ Finset.range (k + 1), c j * base ^ j = c 0 + rest * base := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm (c 0), Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_succ]; ring
    have hc0 : c 0 < base := hc 0 (Nat.zero_lt_succ k)
    rw [hsplit]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · calc c 0 + rest * base < base + rest * base := Nat.add_lt_add_right hc0 _
        _ = (rest + 1) * base := by ring
        _ ≤ base ^ k * base := Nat.mul_le_mul_right base ih.1
        _ = base ^ (k + 1) := (pow_succ base k).symm
    · cases j with
      | zero =>
        rw [limb_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
      | succ j =>
        rw [limb_succ, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hc0, zero_add]
        exact ih.2 j (by omega)

private lemma polyOfPacked_sum_limbs (p base k : ℕ) (hb : 0 < base) (c : ℕ → ℕ)
    (hc : ∀ j < k, c j < base) :
    polyOfPacked p base k (∑ j ∈ Finset.range k, c j * base ^ j) =
      ∑ j ∈ Finset.range k, Polynomial.C ((c j : ℕ) : ZMod p) * Polynomial.X ^ j := by
  have hspec := (sum_limbs_spec base hb k c hc).2
  rw [polyOfPacked_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hspec j (Finset.mem_range.mp hj)]

/-! ### 3. Soundness of `normLimbsAux`, `addPacked`, `subPacked`, `mulPackedFast`, `pow` -/

theorem normLimbsAux_spec {p base : ℕ} (hp : 0 < p) (hpb : p ≤ base) :
    ∀ k x, isNormPacked p base k (normLimbsAux p base k x) = true ∧
      polyOfPacked p base k (normLimbsAux p base k x) = polyOfPacked p base k x
  | 0, x => by simp [normLimbsAux, isNormPacked, polyOfPacked]
  | k + 1, x => by
    have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
    have ih := normLimbsAux_spec hp hpb k (x / base)
    have hlt : (x % base) % p < base := Nat.lt_of_lt_of_le (Nat.mod_lt _ hp) hpb
    simp only [normLimbsAux, forceNat_eq, isNormPacked, Bool.and_eq_true, decide_eq_true_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hlt, zero_add]
    refine ⟨⟨Nat.mod_lt _ hp, ih.1⟩, ?_⟩
    simp only [polyOfPacked]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hlt, zero_add, ih.2]
    congr 1; simp [ZMod.natCast_mod]

theorem negPackedAux_spec {p base : ℕ} (hp : 0 < p) (hpb : p ≤ base) :
    ∀ k x, isNormPacked p base k (negPackedAux p base k x) = true ∧
      polyOfPacked p base k (negPackedAux p base k x) = -polyOfPacked p base k x
  | 0, x => by simp [negPackedAux, isNormPacked, polyOfPacked]
  | k + 1, x => by
    have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
    have ih := negPackedAux_spec hp hpb k (x / base)
    have hc_lt : (p - (x % base) % p) % p < p := Nat.mod_lt _ hp
    have hlt : (p - (x % base) % p) % p < base := Nat.lt_of_lt_of_le hc_lt hpb
    simp only [negPackedAux, forceNat_eq, isNormPacked, Bool.and_eq_true, decide_eq_true_eq]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hlt, zero_add]
    refine ⟨⟨hc_lt, ih.1⟩, ?_⟩
    simp only [polyOfPacked]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
      Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hlt, zero_add, ih.2]
    have hneg_cast : (((p - (x % base) % p) % p : ℕ) : ZMod p) = -((x % base : ℕ) : ZMod p) := by
      have h1 : (p - (x % base) % p) + (x % base) % p = p :=
        Nat.sub_add_cancel (Nat.mod_lt _ hp).le
      have h2 := congrArg (Nat.cast (R := ZMod p)) h1
      push_cast at h2
      rw [ZMod.natCast_self, ZMod.natCast_mod] at h2
      rw [ZMod.natCast_mod]; exact eq_neg_of_add_eq_zero_left h2
    rw [hneg_cast, map_neg]; ring

theorem polyOfPacked_add_of_lt {p base k x y : ℕ} (hb : 0 < base)
    (hx : x < base ^ k) (hy : y < base ^ k) (hxy : ∀ j < k, limb base j x + limb base j y < base) :
    x + y < base ^ k ∧ (∀ j < k, limb base j (x + y) = limb base j x + limb base j y) ∧
      polyOfPacked p base k (x + y) = polyOfPacked p base k x + polyOfPacked p base k y := by
  have heq : x + y = ∑ j ∈ Finset.range k, (limb base j x + limb base j y) * base ^ j := by
    simp_rw [Nat.add_mul]
    rw [Finset.sum_add_distrib, ← eq_sum_limb_mul_pow hb k x hx, ← eq_sum_limb_mul_pow hb k y hy]
  have hspec := sum_limbs_spec base hb k (fun j ↦ limb base j x + limb base j y) hxy
  rw [← heq] at hspec
  refine ⟨hspec.1, hspec.2, ?_⟩
  rw [heq, polyOfPacked_sum_limbs p base k hb _ hxy, polyOfPacked_eq_sum, polyOfPacked_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_add, map_add, add_mul]

theorem addPacked_spec {p base d x y : ℕ} (hp : 0 < p) (hpb : p ≤ base)
    (h2p : 2 * (p - 1) < base) (hx : isNormPacked p base d x = true)
    (hy : isNormPacked p base d y = true) :
    isNormPacked p base d (addPacked p base d x y) = true ∧
      polyOfPacked p base d (addPacked p base d x y) =
        polyOfPacked p base d x + polyOfPacked p base d y := by
  have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
  obtain ⟨hx1, hx2⟩ := (isNormPacked_iff hb d x).mp hx
  obtain ⟨hy1, hy2⟩ := (isNormPacked_iff hb d y).mp hy
  have hxy := polyOfPacked_add_of_lt (p := p) hb hx1 hy1 fun j hj ↦ by
    have := hx2 j hj; have := hy2 j hj; omega
  have hn := normLimbsAux_spec hp hpb d (x + y)
  exact ⟨hn.1, hn.2.trans hxy.2.2⟩

theorem subPacked_spec {p base d x y : ℕ} (hp : 0 < p) (hpb : p ≤ base)
    (h2p : 2 * (p - 1) < base) (hx : isNormPacked p base d x = true)
    (_hy : isNormPacked p base d y = true) :
    isNormPacked p base d (subPacked p base d x y) = true ∧
      polyOfPacked p base d (subPacked p base d x y) =
        polyOfPacked p base d x - polyOfPacked p base d y := by
  have hneg := negPackedAux_spec hp hpb d y
  have hadd := addPacked_spec hp hpb h2p hx hneg.1
  refine ⟨hadd.1, ?_⟩
  rw [subPacked, hadd.2, hneg.2, sub_eq_add_neg]

theorem neg1SubPacked_spec {p base d x : ℕ} (hp : 0 < p) (hpb : p ≤ base)
    (h2p : 2 * (p - 1) < base) (hd : 1 ≤ d) (hx : isNormPacked p base d x = true) :
    isNormPacked p base d (neg1SubPacked p base d x) = true ∧
      polyOfPacked p base d (neg1SubPacked p base d x) = -1 - polyOfPacked p base d x := by
  have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
  have hp1_norm : isNormPacked p base d (p - 1) = true := by
    rw [isNormPacked_iff hb]
    have hlt1 : p - 1 < base := by omega
    have hlt_pow : p - 1 < base ^ d := lt_of_lt_of_le hlt1 (Nat.le_self_pow (by omega) base)
    refine ⟨hlt_pow, fun j hj ↦ ?_⟩
    cases j with
    | zero => simp [limb_zero, Nat.mod_eq_of_lt hlt1]; omega
    | succ j =>
      have hdiv0 : (p - 1) / base ^ (j + 1) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le hlt1 (Nat.le_self_pow (Nat.succ_ne_zero j) base))
      simp only [limb, hdiv0, Nat.zero_mod, hp]
  have hsub := subPacked_spec hp hpb h2p hp1_norm hx
  refine ⟨hsub.1, ?_⟩
  rw [neg1SubPacked, hsub.2]
  have hpoly_p1 : polyOfPacked p base d (p - 1) = (-1 : (ZMod p)[X]) := by
    cases d with
    | zero => omega
    | succ d' =>
      have hlt1 : p - 1 < base := by omega
      simp only [polyOfPacked, Nat.mod_eq_of_lt hlt1, Nat.div_eq_of_lt hlt1, polyOfPacked_zero,
        mul_zero, add_zero]
      have hcast : (((p - 1 : ℕ) : ZMod p)) = -1 := by
        have h1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp
        have h2 := congrArg (Nat.cast (R := ZMod p)) h1
        push_cast at h2; rw [ZMod.natCast_self] at h2
        exact eq_neg_of_add_eq_zero_left h2
      rw [hcast, map_neg, map_one]
  rw [hpoly_p1]

private lemma polyOfPacked_mul_of_lt {p base d x y : ℕ} (hb : 0 < base) (hd : 1 ≤ d)
    (hx : x < base ^ d) (hy : y < base ^ d)
    (hmul : ∀ m < 2 * d - 1,
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        if i + j = m then limb base i x * limb base j y else 0) < base) :
    x * y < base ^ (2 * d - 1) ∧
      (∀ m < 2 * d - 1, limb base m (x * y) =
        ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          if i + j = m then limb base i x * limb base j y else 0) ∧
      polyOfPacked p base (2 * d - 1) (x * y) =
        polyOfPacked p base d x * polyOfPacked p base d y := by
  let c : ℕ → ℕ := fun m ↦ ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
    if i + j = m then limb base i x * limb base j y else 0
  have heq : x * y = ∑ m ∈ Finset.range (2 * d - 1), c m * base ^ m := by
    calc x * y
        = (∑ i ∈ Finset.range d, limb base i x * base ^ i) *
            (∑ j ∈ Finset.range d, limb base j y * base ^ j) := by
          rw [← eq_sum_limb_mul_pow hb d x hx, ← eq_sum_limb_mul_pow hb d y hy]
      _ = ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            (limb base i x * limb base j y) * base ^ (i + j) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]; ring
      _ = ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            ∑ m ∈ Finset.range (2 * d - 1),
              (if i + j = m then limb base i x * limb base j y else 0) * base ^ m := by
          refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
          have hij : i + j ∈ Finset.range (2 * d - 1) := by
            rw [Finset.mem_range] at hi hj ⊢; omega
          rw [Finset.sum_eq_single (i + j)
            (fun m _ hm ↦ by simp [hm.symm]) (fun h ↦ absurd hij h), ite_eq_left rfl]
      _ = ∑ m ∈ Finset.range (2 * d - 1), c m * base ^ m := by
          have hswap : ∀ x_1 ∈ Finset.range d,
              (∑ j ∈ Finset.range d, ∑ m ∈ Finset.range (2 * d - 1),
                (if x_1 + j = m then limb base x_1 x * limb base j y else 0) * base ^ m) =
              ∑ m ∈ Finset.range (2 * d - 1), ∑ j ∈ Finset.range d,
                (if x_1 + j = m then limb base x_1 x * limb base j y else 0) * base ^ m :=
            fun x_1 _ ↦ Finset.sum_comm
          calc ∑ x_1 ∈ Finset.range d, ∑ x_2 ∈ Finset.range d, ∑ m ∈ Finset.range (2 * d - 1),
                (if x_1 + x_2 = m then limb base x_1 x * limb base x_2 y else 0) * base ^ m
              = ∑ x_1 ∈ Finset.range d, ∑ m ∈ Finset.range (2 * d - 1), ∑ x_2 ∈ Finset.range d,
                  (if x_1 + x_2 = m then limb base x_1 x * limb base x_2 y else 0) * base ^ m :=
                Finset.sum_congr rfl hswap
            _ = ∑ m ∈ Finset.range (2 * d - 1), ∑ x_1 ∈ Finset.range d, ∑ x_2 ∈ Finset.range d,
                  (if x_1 + x_2 = m then limb base x_1 x * limb base x_2 y else 0) * base ^ m :=
                Finset.sum_comm
            _ = ∑ m ∈ Finset.range (2 * d - 1), c m * base ^ m := by
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                simp only [c, Finset.sum_mul]
  have hspec := sum_limbs_spec base hb (2 * d - 1) c hmul
  rw [← heq] at hspec
  refine ⟨hspec.1, hspec.2, ?_⟩
  rw [heq, polyOfPacked_sum_limbs p base (2 * d - 1) hb c hmul, polyOfPacked_eq_sum,
    polyOfPacked_eq_sum, Finset.sum_mul_sum]
  calc ∑ m ∈ Finset.range (2 * d - 1), Polynomial.C ((c m : ℕ) : ZMod p) * Polynomial.X ^ m
      = ∑ m ∈ Finset.range (2 * d - 1),
          ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
            Polynomial.C (((if i + j = m then limb base i x * limb base j y else 0 : ℕ) :
              ZMod p)) * Polynomial.X ^ m := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [c, Nat.cast_sum, map_sum, Finset.sum_mul]
    _ = ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          ∑ m ∈ Finset.range (2 * d - 1),
            Polynomial.C (((if i + j = m then limb base i x * limb base j y else 0 : ℕ) :
              ZMod p)) * Polynomial.X ^ m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          (Polynomial.C ((limb base i x : ℕ) : ZMod p) * Polynomial.X ^ i) *
            (Polynomial.C ((limb base j y : ℕ) : ZMod p) * Polynomial.X ^ j) := by
        refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i + j ∈ Finset.range (2 * d - 1) := by
          rw [Finset.mem_range] at hi hj ⊢; omega
        rw [Finset.sum_eq_single (i + j)
          (fun m _ hm ↦ by simp [hm.symm]) (fun h ↦ absurd hij h), ite_eq_left rfl]
        rw [Nat.cast_mul, map_mul, pow_add]; ring

private lemma polyOfPacked_const_mul_shift {p base deg c R s : ℕ} (hb : 0 < base)
    (hR : R < base ^ deg) (hcR : ∀ j < deg, c * limb base j R < base) :
    c * R * base ^ s < base ^ (deg + s) ∧
      (∀ j < deg + s, limb base j (c * R * base ^ s) =
        if j < s then 0 else c * limb base (j - s) R) ∧
      polyOfPacked p base (deg + s) (c * R * base ^ s) =
        Polynomial.C (c : ZMod p) * polyOfPacked p base deg R * Polynomial.X ^ s := by
  let f : ℕ → ℕ := fun j ↦ if j < s then 0 else c * limb base (j - s) R
  have hf : ∀ j < deg + s, f j < base := fun j hj ↦ by
    dsimp [f]; split_ifs with hjs
    · exact hb
    · exact hcR (j - s) (by omega)
  have heq : c * R * base ^ s = ∑ j ∈ Finset.range (deg + s), f j * base ^ j := by
    calc c * R * base ^ s
        = c * (∑ i ∈ Finset.range deg, limb base i R * base ^ i) * base ^ s := by
          rw [← eq_sum_limb_mul_pow hb deg R hR]
      _ = ∑ i ∈ Finset.range deg, (c * limb base i R) * base ^ (s + i) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_add]; ring
      _ = ∑ i ∈ Finset.Ico 0 deg, f (s + i) * base ^ (s + i) := by
          rw [← Finset.range_eq_Ico]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hns : ¬ (s + i < s) := by omega
          simp [f, hns]
      _ = ∑ j ∈ Finset.Ico s (deg + s), f j * base ^ j := by
          rw [Finset.sum_Ico_add (fun j ↦ f j * base ^ j) 0 deg s, zero_add]
      _ = ∑ j ∈ Finset.range (deg + s), f j * base ^ j := by
          rw [Finset.range_eq_Ico, add_comm deg s]
          refine Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le s)) fun j hj1 hj2 ↦ ?_
          rw [Finset.mem_Ico] at hj1 hj2
          have hjs : j < s := by omega
          simp [f, hjs]
  have hspec := sum_limbs_spec base hb (deg + s) f hf
  rw [← heq] at hspec
  refine ⟨hspec.1, hspec.2, ?_⟩
  rw [heq, polyOfPacked_sum_limbs p base (deg + s) hb f hf, polyOfPacked_eq_sum]
  rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ j ∈ Finset.range (deg + s),
        Polynomial.C ((f j : ℕ) : ZMod p) * Polynomial.X ^ j
      = ∑ j ∈ Finset.Ico s (deg + s),
          Polynomial.C ((f j : ℕ) : ZMod p) * Polynomial.X ^ j := by
        rw [Finset.range_eq_Ico]
        exact (Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le s))
          fun j hj1 hj2 ↦ by
            rw [Finset.mem_Ico] at hj1 hj2
            simp [f, (by omega : j < s)]).symm
    _ = ∑ i ∈ Finset.range deg,
          Polynomial.C ((f (s + i) : ℕ) : ZMod p) * Polynomial.X ^ (s + i) := by
        rw [show Finset.Ico s (deg + s) = Finset.Ico (0 + s) (deg + s) by rw [zero_add],
          ← Finset.sum_Ico_add (fun j ↦ Polynomial.C ((f j : ℕ) : ZMod p) * Polynomial.X ^ j)
            0 deg s, ← Finset.range_eq_Ico]
    _ = ∑ i ∈ Finset.range deg,
          Polynomial.C (c : ZMod p) *
            (Polynomial.C ((limb base i R : ℕ) : ZMod p) * Polynomial.X ^ i) *
            Polynomial.X ^ s := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hns : ¬ (s + i < s) := by omega
        simp only [f, hns, ↓reduceIte, Nat.add_sub_cancel_left, Nat.cast_mul, map_mul, pow_add]
        ring

private lemma redDown_spec_aux {p base deg R : ℕ} (hp : 0 < p) (hpb : p ≤ base) (hdeg : 1 ≤ deg)
    (hR : isNormPacked p base deg R = true) (hp2 : (p - 1) ^ 2 < base) :
    ∀ s shiftPow loShift acc,
      (0 < s → shiftPow = base ^ (deg + s - 1) ∧ loShift = base ^ (s - 1)) →
      acc < base ^ (deg + s) →
      (∀ j < deg + s, limb base j acc + (min s (j + 1) - (j + 1 - deg)) * (p - 1) ^ 2 < base) →
      isNormPacked p base deg (redDown p base deg R s shiftPow loShift acc) = true ∧
        (Polynomial.X ^ deg - polyOfPacked p base deg R) ∣
          (polyOfPacked p base (deg + s) acc -
            polyOfPacked p base deg (redDown p base deg R s shiftPow loShift acc))
  | 0, _, _, acc, _, _, _ => by
    have hn := normLimbsAux_spec hp hpb deg acc
    refine ⟨hn.1, ?_⟩
    simp only [redDown, add_zero, hn.2, sub_self, dvd_zero]
  | s + 1, shiftPow, loShift, acc, hpow, hacc, hbound => by
    have hb : 0 < base := Nat.lt_of_lt_of_le hp hpb
    have hRspec := (isNormPacked_iff hb deg R).mp hR
    obtain ⟨rfl, rfl⟩ := hpow (Nat.zero_lt_succ s)
    have hshift_eq : base ^ (deg + (s + 1) - 1) = base ^ (deg + s) := rfl
    have hlo_eq : base ^ (s + 1 - 1) = base ^ s := rfl
    have hdiv_shift : base ^ (deg + s) / base = base ^ (deg + s - 1) := by
      have hpos : 0 < deg + s := by omega
      rw [← Nat.pow_pred_mul hpos, Nat.mul_div_cancel _ hb]
    have hdiv_lt : acc / base ^ (deg + s) < base := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hb _), mul_comm, ← pow_succ]; exact hacc
    have htop_limb : (acc / base ^ (deg + s)) % base = limb base (deg + s) acc := by
      simp [limb, Nat.mod_eq_of_lt hdiv_lt]
    have hlo_lt : acc % base ^ (deg + s) < base ^ (deg + s) := Nat.mod_lt _ (pow_pos hb _)
    have hlo_limb : ∀ j < deg + s, limb base j (acc % base ^ (deg + s)) = limb base j acc := by
      intro j hj
      have hsub : ∃ t, deg + s = j + 1 + t := ⟨deg + s - (j + 1), by omega⟩
      obtain ⟨t, ht⟩ := hsub
      simp only [limb]
      have hm1 : (acc % base ^ (deg + s)) / base ^ j = (acc / base ^ j) % base ^ (t + 1) := by
        rw [ht, (by omega : j + 1 + t = (t + 1) + j), pow_add, Nat.mod_mul_left_div_self]
      rw [hm1, Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact dvd_mul_left _ _)]
    have hpoly_split :
        polyOfPacked p base (deg + (s + 1)) acc =
          polyOfPacked p base (deg + s) (acc % base ^ (deg + s)) +
            Polynomial.C ((limb base (deg + s) acc : ℕ) : ZMod p) * Polynomial.X ^ (deg + s) := by
      rw [polyOfPacked_eq_sum, ← add_assoc, Finset.sum_range_succ, polyOfPacked_eq_sum]
      congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hlo_limb j (Finset.mem_range.mp hj)]
    set c := ((acc / base ^ (deg + s)) % base) % p
    have hc_lt : c < p := Nat.mod_lt _ hp
    have hc_cast : (c : ZMod p) = ((limb base (deg + s) acc : ℕ) : ZMod p) := by
      simp [c, htop_limb, ZMod.natCast_mod]
    have hpow_ih : 0 < s →
        base ^ (deg + s) / base = base ^ (deg + s - 1) ∧
          base ^ s / base = base ^ (s - 1) := fun hs ↦ by
      refine ⟨hdiv_shift, ?_⟩
      rw [← Nat.pow_pred_mul hs, Nat.mul_div_cancel _ hb]
    simp only [redDown, forceNat_eq, hshift_eq, hlo_eq]
    by_cases hc0 : c = 0
    · have hcb : ((((acc / base ^ (deg + s)) % base) % p) == 0) = true := beq_iff_eq.mpr hc0
      simp only [hcb, ↓reduceIte]
      have hlo_bound : ∀ j < deg + s,
          limb base j (acc % base ^ (deg + s)) +
            (min s (j + 1) - (j + 1 - deg)) * (p - 1) ^ 2 < base := fun j hj ↦ by
        rw [hlo_limb j hj]
        have hmin_le : min s (j + 1) - (j + 1 - deg) ≤ min (s + 1) (j + 1) - (j + 1 - deg) :=
          Nat.sub_le_sub_right (min_le_min (Nat.le_succ s) le_rfl) _
        exact lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmin_le) _) (hbound j (by omega))
      have ih := redDown_spec_aux hp hpb hdeg hR hp2 s (base ^ (deg + s) / base) (base ^ s / base)
        (acc % base ^ (deg + s)) hpow_ih hlo_lt hlo_bound
      refine ⟨ih.1, ?_⟩
      have hzero : ((limb base (deg + s) acc : ℕ) : ZMod p) = 0 := by
        rw [← hc_cast, hc0, Nat.cast_zero]
      rw [hpoly_split, hzero, map_zero, zero_mul, add_zero]
      exact ih.2
    · have hcb : ((((acc / base ^ (deg + s)) % base) % p) == 0) = false :=
        beq_false_of_ne hc0
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      have hcR_lt : ∀ j < deg, c * limb base j R < base := fun j hj ↦ by
        have h1 : c ≤ p - 1 := Nat.le_pred_of_lt hc_lt
        have h2 : limb base j R ≤ p - 1 := Nat.le_pred_of_lt (hRspec.2 j hj)
        have hm : c * limb base j R ≤ (p - 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul h1 h2
        omega
      have hcmul := polyOfPacked_const_mul_shift (p := p) hb hRspec.1 hcR_lt (s := s)
      have hadd_lt : ∀ j < deg + s,
          limb base j (acc % base ^ (deg + s)) + limb base j (c * R * base ^ s) < base := by
        intro j hj
        rw [hlo_limb j hj, hcmul.2.1 j hj]
        split_ifs with hjs
        · rw [add_zero]; have := hbound j (by omega); omega
        · have h1 : c * limb base (j - s) R ≤ (p - 1) ^ 2 := by
            have := hRspec.2 (j - s) (by omega)
            rw [sq]; exact Nat.mul_le_mul (Nat.le_pred_of_lt hc_lt) (Nat.le_pred_of_lt this)
          have h2 := hbound j (by omega)
          have hmin : min (s + 1) (j + 1) = s + 1 := min_eq_left (by omega)
          have hsub1 : s + 1 - (j + 1 - deg) = (s - (j + 1 - deg)) + 1 := by omega
          rw [hmin, hsub1, Nat.add_mul, one_mul] at h2
          calc limb base j acc + c * limb base (j - s) R
              ≤ limb base j acc + (p - 1) ^ 2 := Nat.add_le_add_left h1 _
            _ ≤ limb base j acc + ((s - (j + 1 - deg)) * (p - 1) ^ 2 + (p - 1) ^ 2) :=
                Nat.add_le_add_left (Nat.le_add_left _ _) _
            _ < base := h2
      have hadd := polyOfPacked_add_of_lt (p := p) hb hlo_lt hcmul.1 hadd_lt
      have hacc'_bound : ∀ j < deg + s,
          limb base j (acc % base ^ (deg + s) + c * R * base ^ s) +
            (min s (j + 1) - (j + 1 - deg)) * (p - 1) ^ 2 < base := by
        intro j hj
        rw [hadd.2.1 j hj, hlo_limb j hj, hcmul.2.1 j hj]
        split_ifs with hjs
        · rw [add_zero]; have h2 := hbound j (by omega)
          have hmin : min s (j + 1) - (j + 1 - deg) ≤ min (s + 1) (j + 1) - (j + 1 - deg) :=
            Nat.sub_le_sub_right (min_le_min (Nat.le_succ s) le_rfl) _
          exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmin) _) h2
        · have h1 : c * limb base (j - s) R ≤ (p - 1) ^ 2 := by
            have := hRspec.2 (j - s) (by omega)
            rw [sq]; exact Nat.mul_le_mul (Nat.le_pred_of_lt hc_lt) (Nat.le_pred_of_lt this)
          have h2 := hbound j (by omega)
          have hmin1 : min (s + 1) (j + 1) = s + 1 := min_eq_left (by omega)
          have hmin2 : min s (j + 1) = s := min_eq_left (by omega)
          have hsub1 : s + 1 - (j + 1 - deg) = (s - (j + 1 - deg)) + 1 := by omega
          rw [hmin1, hsub1, Nat.add_mul, one_mul] at h2
          rw [hmin2]
          calc limb base j acc + c * limb base (j - s) R + (s - (j + 1 - deg)) * (p - 1) ^ 2
              ≤ limb base j acc + (p - 1) ^ 2 + (s - (j + 1 - deg)) * (p - 1) ^ 2 :=
                Nat.add_le_add_right (Nat.add_le_add_left h1 _) _
            _ = limb base j acc + ((s - (j + 1 - deg)) * (p - 1) ^ 2 + (p - 1) ^ 2) := by ring
            _ < base := h2
      have ih := redDown_spec_aux hp hpb hdeg hR hp2 s (base ^ (deg + s) / base) (base ^ s / base)
        _ hpow_ih hadd.1 hacc'_bound
      refine ⟨ih.1, ?_⟩
      have hstep_dvd :
          (Polynomial.X ^ deg - polyOfPacked p base deg R) ∣
            (polyOfPacked p base (deg + (s + 1)) acc -
              polyOfPacked p base (deg + s) (acc % base ^ (deg + s) + c * R * base ^ s)) := by
        rw [hpoly_split, hadd.2.2, hcmul.2.2, ← hc_cast]
        refine ⟨Polynomial.C (c : ZMod p) * Polynomial.X ^ s, ?_⟩
        rw [pow_add]; ring
      have hsum := dvd_add hstep_dvd ih.2
      rwa [sub_add_sub_cancel] at hsum

theorem redDown_spec {p base deg R : ℕ} (hp : 0 < p) (hpb : p ≤ base) (hdeg : 1 ≤ deg)
    (hR : isNormPacked p base deg R = true) (hp2 : (p - 1) ^ 2 < base)
    (s acc : ℕ) (hacc : acc < base ^ (deg + s))
    (hbound : ∀ j < deg + s,
      limb base j acc + (min s (j + 1) - (j + 1 - deg)) * (p - 1) ^ 2 < base) :
    isNormPacked p base deg
        (redDown p base deg R s (base ^ (deg + s - 1)) (base ^ (s - 1)) acc) = true ∧
      (Polynomial.X ^ deg - polyOfPacked p base deg R) ∣
        (polyOfPacked p base (deg + s) acc -
          polyOfPacked p base deg
            (redDown p base deg R s (base ^ (deg + s - 1)) (base ^ (s - 1)) acc)) :=
  redDown_spec_aux hp hpb hdeg hR hp2 s (base ^ (deg + s - 1)) (base ^ (s - 1)) acc
    (fun _ ↦ ⟨rfl, rfl⟩) hacc hbound

theorem mulPackedFast_spec {p base d R x y : ℕ} (hp : 1 < p) (hpb : p ≤ base) (hd : 1 ≤ d)
    (hR : isNormPacked p base d R = true)
    (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base)
    (hx : isNormPacked p base d x = true) (hy : isNormPacked p base d y = true) :
    isNormPacked p base d (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x y) =
        true ∧
      (Polynomial.X ^ d - polyOfPacked p base d R) ∣
        (polyOfPacked p base d x * polyOfPacked p base d y -
          polyOfPacked p base d
            (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) x y)) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hb : 0 < base := Nat.lt_of_lt_of_le hp0 hpb
  obtain ⟨hx1, hx2⟩ := (isNormPacked_iff hb d x).mp hx
  obtain ⟨hy1, hy2⟩ := (isNormPacked_iff hb d y).mp hy
  have hconv : ∀ m < 2 * d - 1,
      (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
        if i + j = m then limb base i x * limb base j y else 0) < base := by
    intro m _
    calc ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          (if i + j = m then limb base i x * limb base j y else 0)
        ≤ ∑ i ∈ Finset.range d, (p - 1) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          by_cases hm : i ≤ m ∧ m - i < d
          · rw [Finset.sum_eq_single (m - i) (fun j _ hj ↦ by simp [show i + j ≠ m by omega])
              (fun h ↦ absurd (Finset.mem_range.mpr hm.2) h), ite_eq_left (by omega)]
            rw [sq]; exact Nat.mul_le_mul (Nat.le_pred_of_lt (hx2 i (Finset.mem_range.mp hi)))
              (Nat.le_pred_of_lt (hy2 (m - i) hm.2))
          · rw [Finset.sum_eq_zero]
            · exact Nat.zero_le _
            · intro j hj; exact ite_eq_right (by rw [Finset.mem_range] at hj; omega)
      _ = d * (p - 1) ^ 2 := by simp
      _ < base := hbound_mul
  have hmul := polyOfPacked_mul_of_lt (p := p) hb hd hx1 hy1 hconv
  have hp2 : (p - 1) ^ 2 < base := by
    calc (p - 1) ^ 2 = 1 * (p - 1) ^ 2 := (one_mul _).symm
      _ ≤ d * (p - 1) ^ 2 := Nat.mul_le_mul_right _ hd
      _ < base := hbound_mul
  have hds_eq : d + (d - 1) = 2 * d - 1 := by omega
  have hshift_eq : d + (d - 1) - 1 = 2 * d - 2 := by omega
  have hs_eq : d - 1 - 1 = d - 2 := by omega
  by_cases hp2_eq : p = 2
  · subst hp2_eq
    simp only [mulPackedFast, beq_self_eq_true, ↓reduceIte]
    have hbound_red2 : 2 * d - 1 < base := by simpa using hbound_red
    have hacc_lt : x * y < base ^ (d + (d - 1)) := by rw [hds_eq]; exact hmul.1
    have hred := redDown_spec hp0 hpb hd hR hp2 (d - 1) (x * y) hacc_lt fun j hj ↦ by
      have hj_lt : j < 2 * d - 1 := by omega
      have hlj : limb base j (x * y) ≤ d := by
        rw [hmul.2.1 j hj_lt]
        calc ∑ i ∈ Finset.range d, ∑ j' ∈ Finset.range d,
              (if i + j' = j then limb base i x * limb base j' y else 0)
            ≤ ∑ i ∈ Finset.range d, 1 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              by_cases hm : i ≤ j ∧ j - i < d
              · rw [Finset.sum_eq_single (j - i)
                  (fun j' _ hj' ↦ by simp [show i + j' ≠ j by omega])
                  (fun h ↦ absurd (Finset.mem_range.mpr hm.2) h), ite_eq_left (by omega)]
                have hxi : limb base i x ≤ 1 := Nat.le_of_lt_succ (hx2 i (Finset.mem_range.mp hi))
                have hyj : limb base (j - i) y ≤ 1 := Nat.le_of_lt_succ (hy2 (j - i) hm.2)
                simpa using Nat.mul_le_mul hxi hyj
              · rw [Finset.sum_eq_zero]
                · exact Nat.zero_le _
                · intro j' hj'; exact ite_eq_right (by rw [Finset.mem_range] at hj'; omega)
          _ = d := by simp
      have hmin : min (d - 1) (j + 1) - (j + 1 - d) ≤ d - 1 := by omega
      simp only [Nat.add_one_sub_one, one_pow, mul_one]; omega
    rw [hshift_eq, hs_eq] at hred
    refine ⟨hred.1, ?_⟩
    rw [← hmul.2.2, ← hds_eq]; exact hred.2
  · have hcb : (p == 2) = false := beq_false_of_ne hp2_eq
    simp only [mulPackedFast, hcb, Bool.false_eq_true, ↓reduceIte, forceNat_eq]
    have hnorm := normLimbsAux_spec hp0 hpb (2 * d - 1) (x * y)
    have hnorm_spec := (isNormPacked_iff hb (2 * d - 1)
      (normLimbsAux p base (2 * d - 1) (x * y))).mp hnorm.1
    have hbound_redp : (p - 1) + (d - 1) * (p - 1) ^ 2 < base := by
      simpa [hcb] using hbound_red
    have hacc_lt : normLimbsAux p base (2 * d - 1) (x * y) < base ^ (d + (d - 1)) := by
      rw [hds_eq]; exact hnorm_spec.1
    have hred := redDown_spec hp0 hpb hd hR hp2 (d - 1) (normLimbsAux p base (2 * d - 1) (x * y))
      hacc_lt fun j hj ↦ by
        have hj_lt : j < 2 * d - 1 := by omega
        have hlj : limb base j (normLimbsAux p base (2 * d - 1) (x * y)) ≤ p - 1 :=
          Nat.le_pred_of_lt (hnorm_spec.2 j hj_lt)
        have hmin : min (d - 1) (j + 1) - (j + 1 - d) ≤ d - 1 := by omega
        calc limb base j (normLimbsAux p base (2 * d - 1) (x * y)) +
              (min (d - 1) (j + 1) - (j + 1 - d)) * (p - 1) ^ 2
            ≤ (p - 1) + (d - 1) * (p - 1) ^ 2 :=
              Nat.add_le_add hlj (Nat.mul_le_mul_right _ hmin)
          _ < base := hbound_redp
    rw [hshift_eq, hs_eq] at hred
    refine ⟨hred.1, ?_⟩
    rw [← hmul.2.2, ← hnorm.2]
    simpa only [← hds_eq] using hred.2

theorem powPackedFast_spec {p base d R : ℕ} (hp : 1 < p) (hpb : p ≤ base) (hd : 1 ≤ d)
    (hR : isNormPacked p base d R = true) (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base) :
    ∀ fuel b e, isNormPacked p base d b = true → e < 2 ^ fuel →
      isNormPacked p base d
          (powPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) fuel b e) = true ∧
        (Polynomial.X ^ d - polyOfPacked p base d R) ∣
          (polyOfPacked p base d b ^ e -
            polyOfPacked p base d
              (powPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) fuel b e))
  | 0, b, e, hb, he => by
    have he0 : e = 0 := by simp only [pow_zero] at he; omega
    subst he0
    have hbase : 1 < base := lt_of_lt_of_le hp hpb
    simp only [powPackedFast, pow_zero]
    exact ⟨isNormPacked_one hp hbase hd,
      by rw [polyOfPacked_one hbase hd, sub_self]; exact dvd_zero _⟩
  | fuel + 1, b, e, hb, he => by
    have hbase : 1 < base := lt_of_lt_of_le hp hpb
    simp only [powPackedFast]
    by_cases he0 : e = 0
    · subst he0; simp only [beq_self_eq_true, ↓reduceIte, pow_zero]
      exact ⟨isNormPacked_one hp hbase hd,
        by rw [polyOfPacked_one hbase hd, sub_self]; exact dvd_zero _⟩
    · have he0b : (e == 0) = false := beq_false_of_ne he0
      simp only [he0b, Bool.false_eq_true, ↓reduceIte]
      by_cases he1 : e = 1
      · subst he1; simp only [beq_self_eq_true, ↓reduceIte, pow_one, sub_self, dvd_zero]
        exact ⟨hb, trivial⟩
      · have he1b : (e == 1) = false := beq_false_of_ne he1
        simp only [he1b, Bool.false_eq_true, ↓reduceIte, forceNat_eq]
        have hb2 := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hb hb
        have he2_lt : e / 2 < 2 ^ fuel := by
          rw [pow_succ', mul_comm] at he; exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr he
        have ih := powPackedFast_spec hp hpb hd hR hbound_mul hbound_red fuel
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b) (e / 2) hb2.1 he2_lt
        set B := polyOfPacked p base d b
        set B2 := polyOfPacked p base d
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b)
        set RES := polyOfPacked p base d
          (powPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) fuel
            (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b) (e / 2))
        set M := Polynomial.X ^ d - polyOfPacked p base d R
        have hdvd_b2 : M ∣ (B ^ 2 - B2) := by rw [sq]; exact hb2.2
        have hdvd_pow : M ∣ ((B ^ 2) ^ (e / 2) - B2 ^ (e / 2)) :=
          dvd_trans hdvd_b2 (sub_dvd_pow_sub_pow (B ^ 2) B2 (e / 2))
        have hdvd_res : M ∣ ((B ^ 2) ^ (e / 2) - RES) := by
          have := dvd_add hdvd_pow ih.2; rwa [sub_add_sub_cancel] at this
        by_cases hmod : e % 2 = 1
        · simp only [hmod, beq_self_eq_true, ↓reduceIte]
          have hm := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hb ih.1
          refine ⟨hm.1, ?_⟩
          have he_eq : 2 * (e / 2) + 1 = e := by omega
          have hdvd_mul : M ∣ (B * (B ^ 2) ^ (e / 2) - B * RES) := by
            rw [← mul_sub]; exact dvd_mul_of_dvd_right hdvd_res B
          have hsum := dvd_add hdvd_mul hm.2
          rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ', he_eq] at hsum
          exact hsum
        · have hmodb : (e % 2 == 1) = false := beq_false_of_ne hmod
          simp only [hmodb, Bool.false_eq_true, ↓reduceIte]
          have he_eq : 2 * (e / 2) = e := by omega
          refine ⟨ih.1, ?_⟩
          rw [← pow_mul, he_eq] at hdvd_res
          exact hdvd_res

theorem checkPow2Arr_spec {p base d R : ℕ} (hp : 1 < p) (hpb : p ≤ base) (hd : 1 ≤ d)
    (hR : isNormPacked p base d R = true) (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base) :
    ∀ ps cur, isNormPacked p base d cur = true →
      checkPow2Arr p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) cur ps = true →
      ∀ j, (hj : j < ps.length) →
        isNormPacked p base d ps[j] = true ∧
          (Polynomial.X ^ d - polyOfPacked p base d R) ∣
            (polyOfPacked p base d cur ^ (2 ^ j) - polyOfPacked p base d ps[j])
  | [], _, _, _, j, hj => by simp at hj
  | p0 :: ps, cur, hcur, hchk, j, hj => by
    simp only [checkPow2Arr, forceNat_eq, Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨rfl, hrest⟩ := hchk
    have hsq := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hcur hcur
    have ih := checkPow2Arr_spec hp hpb hd hR hbound_mul hbound_red ps
      (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) p0 p0) hsq.1 hrest
    cases j with
    | zero => exact ⟨hcur, by simp⟩
    | succ j =>
      obtain ⟨hnorm, hdvd⟩ := ih j (by simpa using hj)
      refine ⟨hnorm, ?_⟩
      set M := Polynomial.X ^ d - polyOfPacked p base d R
      have hdvd_p : M ∣ (polyOfPacked p base d p0 ^ 2 -
          polyOfPacked p base d
            (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) p0 p0)) := by
        rw [sq]; exact hsq.2
      have hdvd_pow := dvd_trans hdvd_p (sub_dvd_pow_sub_pow _ _ (2 ^ j))
      have hcomb := dvd_add hdvd_pow hdvd
      rw [sub_add_sub_cancel, ← pow_mul, ← pow_succ'] at hcomb
      simpa using hcomb

theorem powFromList_spec {p base d R : ℕ} (hp : 1 < p) (hpb : p ≤ base) (hd : 1 ≤ d)
    (hR : isNormPacked p base d R = true) (hbound_mul : d * (p - 1) ^ 2 < base)
    (hbound_red : (if p == 2 then 2 * d - 1 else (p - 1) + (d - 1) * (p - 1) ^ 2) < base) :
    ∀ ps b e acc, isNormPacked p base d b = true → isNormPacked p base d acc = true →
      (∀ j, (hj : j < ps.length) →
        isNormPacked p base d ps[j] = true ∧
          (Polynomial.X ^ d - polyOfPacked p base d R) ∣
            (polyOfPacked p base d b ^ (2 ^ j) - polyOfPacked p base d ps[j])) →
      e < 2 ^ ps.length →
      isNormPacked p base d
          (powFromList p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) ps e acc) = true ∧
        (Polynomial.X ^ d - polyOfPacked p base d R) ∣
          (polyOfPacked p base d acc * polyOfPacked p base d b ^ e -
            polyOfPacked p base d
              (powFromList p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) ps e acc))
  | [], b, e, acc, _, hacc, _, he => by
    have he0 : e = 0 := by simp only [List.length_nil, pow_zero] at he; omega
    subst he0; simp [powFromList, hacc]
  | pm :: rest, b, e, acc, hb, hacc, hps, he => by
    simp only [powFromList, forceNat_eq]
    by_cases he0 : e = 0
    · subst he0; simp [hacc]
    · have he0b : (e == 0) = false := beq_false_of_ne he0
      simp only [he0b, Bool.false_eq_true, ↓reduceIte]
      have hps0 := hps 0 (by simp)
      simp only [List.getElem_cons_zero, pow_zero, pow_one] at hps0
      have hps_rest : ∀ j, (hj : j < rest.length) →
          isNormPacked p base d rest[j] = true ∧
            (Polynomial.X ^ d - polyOfPacked p base d R) ∣
              (polyOfPacked p base d (mulPackedFast p base d R (base ^ (2 * d - 2))
                  (base ^ (d - 2)) b b) ^ (2 ^ j) -
                polyOfPacked p base d rest[j]) := by
        intro j hj
        have hpsj := hps (j + 1) (by simpa using hj)
        refine ⟨hpsj.1, ?_⟩
        set M := Polynomial.X ^ d - polyOfPacked p base d R
        have hsq := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hb hb
        have hdvd_sq : M ∣ (polyOfPacked p base d
            (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b) -
            polyOfPacked p base d b ^ 2) := by
          rw [sq, ← dvd_neg, neg_sub]; exact hsq.2
        have hdvd_pow := dvd_trans hdvd_sq (sub_dvd_pow_sub_pow _ _ (2 ^ j))
        rw [← pow_mul, ← pow_succ'] at hdvd_pow
        have hcomb := dvd_add hdvd_pow hpsj.2
        rwa [sub_add_sub_cancel] at hcomb
      have hsq := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hb hb
      have he2 : e / 2 < 2 ^ rest.length := by
        simp only [List.length_cons, pow_succ] at he
        exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr he
      by_cases hmod : e % 2 = 1
      · simp only [hmod, beq_self_eq_true, ↓reduceIte]
        have hm := mulPackedFast_spec hp hpb hd hR hbound_mul hbound_red hacc hps0.1
        have ih := powFromList_spec hp hpb hd hR hbound_mul hbound_red rest
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b) (e / 2)
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) acc pm)
          hsq.1 hm.1 hps_rest he2
        refine ⟨ih.1, ?_⟩
        set M := Polynomial.X ^ d - polyOfPacked p base d R
        set ACC := polyOfPacked p base d acc
        set B := polyOfPacked p base d b
        set B2 := polyOfPacked p base d
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b)
        set ACC' := polyOfPacked p base d
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) acc pm)
        have h1 : M ∣ (ACC * B - ACC * polyOfPacked p base d pm) := by
          rw [← mul_sub]; exact dvd_mul_of_dvd_right hps0.2 ACC
        have h2 : M ∣ (ACC * B - ACC') := by
          have := dvd_add h1 hm.2; rwa [sub_add_sub_cancel] at this
        have h3 : M ∣ (ACC * B * (B ^ 2) ^ (e / 2) - ACC' * (B ^ 2) ^ (e / 2)) := by
          rw [← sub_mul]; exact dvd_mul_of_dvd_left h2 _
        have h4 : M ∣ (ACC' * (B ^ 2) ^ (e / 2) - ACC' * B2 ^ (e / 2)) := by
          rw [← mul_sub]
          have hdvd_b2 : M ∣ (B ^ 2 - B2) := by rw [sq]; exact hsq.2
          exact dvd_mul_of_dvd_right (dvd_trans hdvd_b2 (sub_dvd_pow_sub_pow _ _ _)) ACC'
        have h5 := dvd_add (dvd_add h3 h4) ih.2
        rw [sub_add_sub_cancel, sub_add_sub_cancel] at h5
        have he_eq : 2 * (e / 2) + 1 = e := by omega
        rwa [mul_assoc, ← pow_mul, ← pow_succ', he_eq] at h5
      · have hmodb : (e % 2 == 1) = false := beq_false_of_ne hmod
        simp only [hmodb, Bool.false_eq_true, ↓reduceIte]
        have ih := powFromList_spec hp hpb hd hR hbound_mul hbound_red rest
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b) (e / 2) acc
          hsq.1 hacc hps_rest he2
        refine ⟨ih.1, ?_⟩
        set M := Polynomial.X ^ d - polyOfPacked p base d R
        set ACC := polyOfPacked p base d acc
        set B := polyOfPacked p base d b
        set B2 := polyOfPacked p base d
          (mulPackedFast p base d R (base ^ (2 * d - 2)) (base ^ (d - 2)) b b)
        have h4 : M ∣ (ACC * (B ^ 2) ^ (e / 2) - ACC * B2 ^ (e / 2)) := by
          rw [← mul_sub]
          have hdvd_b2 : M ∣ (B ^ 2 - B2) := by rw [sq]; exact hsq.2
          exact dvd_mul_of_dvd_right (dvd_trans hdvd_b2 (sub_dvd_pow_sub_pow _ _ _)) ACC
        have h5 := dvd_add h4 ih.2
        rw [sub_add_sub_cancel] at h5
        have he_eq : 2 * (e / 2) = e := by omega
        rwa [← pow_mul, he_eq] at h5

end

end Papers.arxiv_2403_12860
