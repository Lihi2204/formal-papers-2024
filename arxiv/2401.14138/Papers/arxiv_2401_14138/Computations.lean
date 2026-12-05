module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Primes
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import TauCeti.RingTheory.Polynomial.Subresultant.Euclidean

/-!
# Certified Computational Toolkit for Euclidean Polynomial Resultants

This module provides a kernel-checked computational toolkit for Euclidean polynomial resultants
and computable `List K` polynomial arithmetic over arbitrary fields under standard Lean axioms,
building on the modular arithmetic and primality toolkit in
`Papers.«arxiv-2401.14138».Primes`.

## Main declarations

- **Euclidean resultant over fields**:
  `Papers.«arxiv-2401.14138».resultant_of_natDegree_eq_zero_right`,
  `Papers.«arxiv-2401.14138».resultant_eq_zero_of_mod_eq_zero`,
  `Papers.«arxiv-2401.14138».resultant_mod_step`,
  `Papers.«arxiv-2401.14138».discr_eq_of_resultant_deriv`.
- **Computable `List K` polynomial arithmetic, resultants, and discriminants**:
  `Papers.«arxiv-2401.14138».ofList`, `Papers.«arxiv-2401.14138».ofRev`,
  `Papers.«arxiv-2401.14138».trimRev`, `Papers.«arxiv-2401.14138».trimRev_cons_of_ne_zero`,
  `Papers.«arxiv-2401.14138».trimList`, `Papers.«arxiv-2401.14138».trimList_eq_nil_iff`,
  `Papers.«arxiv-2401.14138».natDegree_ofList_of_trimList_ne_nil`,
  `Papers.«arxiv-2401.14138».leadingCoeff_ofList_of_trimList_ne_nil`,
  `Papers.«arxiv-2401.14138».revPrepend`, `Papers.«arxiv-2401.14138».subScaledTR`,
  `Papers.«arxiv-2401.14138».modRevSteps`, `Papers.«arxiv-2401.14138».modRevBy`,
  `Papers.«arxiv-2401.14138».listMod`, `Papers.«arxiv-2401.14138».ofList_listMod`,
  `Papers.«arxiv-2401.14138».resStepBy`,
  `Papers.«arxiv-2401.14138».resStepBy_iterate_split`,
  `Papers.«arxiv-2401.14138».listResBy`, `Papers.«arxiv-2401.14138».listRes`,
  `Papers.«arxiv-2401.14138».listRes_eq_resultant`,
  `Papers.«arxiv-2401.14138».listResBy_eq_resultant`,
  `Papers.«arxiv-2401.14138».listDerivAux`, `Papers.«arxiv-2401.14138».listDeriv`,
  `Papers.«arxiv-2401.14138».listDerivAux_nil`, `Papers.«arxiv-2401.14138».listDerivAux_cons`,
  `Papers.«arxiv-2401.14138».listDeriv_cons`, `Papers.«arxiv-2401.14138».listDiscrBy`,
  `Papers.«arxiv-2401.14138».listDiscrBy_cons_cons`, `Papers.«arxiv-2401.14138».listDiscr`,
  `Papers.«arxiv-2401.14138».listDiscr_eq_discr`,
  `Papers.«arxiv-2401.14138».listDiscrBy_eq_discr`,
  `Papers.«arxiv-2401.14138».discr_map_eq_listDiscrBy`.

## Source correspondence

- Supports resultant and discriminant evaluations in `main.tex`
  (Example `\label{n=9}`, Propositions `\label{easyprop}` and `\label{pqprop}`, and Section 5
  items 1–3).
-/

public section

namespace Papers.arxiv_2401_14138

/-! ### Euclidean Polynomial Resultants -/

section EuclideanResultant

open Polynomial

variable {K : Type*} [Field K]

/-- Base case for the resultant when the right polynomial has `natDegree = 0`. -/
theorem resultant_of_natDegree_eq_zero_right {p q : K[X]} (hq : q.natDegree = 0) :
    p.resultant q = q.coeff 0 ^ p.natDegree := by
  change Polynomial.resultant p q p.natDegree q.natDegree = q.coeff 0 ^ p.natDegree
  rw [hq, Polynomial.resultant_zero_right_deg]

/-- When `0 < q.natDegree` and `q ∣ p` (i.e., `p % q = 0`), the resultant `p.resultant q`
vanishes. -/
theorem resultant_eq_zero_of_mod_eq_zero {p q : K[X]} (hq : 0 < q.natDegree)
    (hmod : p % q = 0) : p.resultant q = 0 := by
  have hstep := Polynomial.psc_eq_sign_mul_leadingCoeff_pow_mul_psc_mod (p := p) (q := q)
    (m := p.natDegree) (r := 0) (j := 0) le_rfl (by simp [hmod]) (Nat.zero_le _)
    (Nat.zero_le _) (Nat.zero_le _)
  simp only [Polynomial.psc_zero, Nat.sub_zero, hmod] at hstep
  change Polynomial.resultant p q p.natDegree q.natDegree = 0
  rw [hstep, Polynomial.resultant_zero_right, zero_pow hq.ne', zero_mul, mul_zero]

/-- One Euclidean reduction step for the resultant of two polynomials over a field. -/
theorem resultant_mod_step {p q : K[X]} (hq0 : q ≠ 0) (hq : 0 < q.natDegree)
    (hmod : p % q ≠ 0) :
    p.resultant q =
      (-1) ^ (p.natDegree * q.natDegree) * q.leadingCoeff ^ (p.natDegree - (p % q).natDegree) *
        q.resultant (p % q) := by
  have hrm : (p % q).natDegree ≤ p.natDegree := by
    rcases lt_or_ge p.degree q.degree with hlt | hle
    · by_cases hp0 : p = 0
      · simp [hp0] at hmod
      · rw [(Polynomial.mod_eq_self_iff hq0).mpr hlt]
    · have hmod_lt : (p % q).natDegree < q.natDegree := Polynomial.natDegree_mod_lt p hq.ne'
      have hqp : q.natDegree ≤ p.natDegree := Polynomial.natDegree_le_natDegree hle
      omega
  simpa only [Polynomial.psc_zero, Nat.sub_zero] using
    Polynomial.psc_eq_sign_mul_leadingCoeff_pow_mul_psc_mod (p := p) (q := q)
      (m := p.natDegree) (r := (p % q).natDegree) (j := 0) le_rfl le_rfl hrm
      (Nat.zero_le _) (Nat.zero_le _)

/-- Expressing the discriminant of a positive-degree polynomial over a field in terms of
`p.resultant p.derivative` at the actual degrees. -/
theorem discr_eq_of_resultant_deriv {p : K[X]} (hp : 0 < p.natDegree) :
    p.discr = (-1) ^ (p.natDegree * (p.natDegree - 1) / 2) *
        p.leadingCoeff ^ (p.natDegree - 1 - p.derivative.natDegree) *
        p.leadingCoeff⁻¹ * p.resultant p.derivative := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hres := Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hp)
  have hgap : p.natDegree - 1 = p.derivative.natDegree +
      (p.natDegree - 1 - p.derivative.natDegree) :=
    (Nat.add_sub_cancel' (Polynomial.natDegree_derivative_le p)).symm
  conv_lhs at hres => rw [hgap]
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl, Polynomial.coeff_natDegree] at hres
  have hsq : ((-1 : K) ^ (p.natDegree * (p.natDegree - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  calc p.discr
      = p.leadingCoeff⁻¹ * ((-1 : K) ^ (p.natDegree * (p.natDegree - 1) / 2)) ^ 2 *
          (p.leadingCoeff * p.discr) := by
          rw [hsq, mul_one, ← mul_assoc, inv_mul_cancel₀ hlc, one_mul]
    _ = (-1) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.leadingCoeff⁻¹ *
          ((-1) ^ (p.natDegree * (p.natDegree - 1) / 2) * p.leadingCoeff * p.discr) := by ring
    _ = _ := by rw [← hres]; ring

end EuclideanResultant

section ListPoly

open Polynomial

/-- Low-degree-first conversion from `[a₀, a₁, ..., aₙ]` to `a₀ + a₁ X + ... + aₙ X ^ n`. -/
noncomputable def ofList {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: as => C a + X * ofList as

@[simp] theorem ofList_nil {R : Type*} [Semiring R] : ofList ([] : List R) = 0 := by simp [ofList]
@[simp] theorem ofList_cons {R : Type*} [Semiring R] (a : R) (as : List R) :
    ofList (a :: as) = C a + X * ofList as := by simp [ofList]

@[simp]
theorem coeff_ofList {R : Type*} [Semiring R] :
    ∀ (l : List R) (i : ℕ), (ofList l).coeff i = l.getD i 0
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: as, i + 1 => by simp [coeff_ofList as i]

/-- Concatenating coefficient lists corresponds to adding `X ^ f.length * ofList g`. -/
theorem ofList_append {R : Type*} [Semiring R] :
    ∀ (f g : List R), ofList (f ++ g) = ofList f + X ^ f.length * ofList g
  | [], g => by simp
  | _ :: fs, g => by
    simp only [List.cons_append, ofList_cons, List.length_cons, ofList_append fs g]
    rw [mul_add, ← add_assoc, ← mul_assoc, ← pow_succ']

@[simp]
theorem ofList_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    ∀ l : List R, (ofList l).map φ = ofList (l.map φ)
  | [] => by simp
  | _ :: as => by simp [ofList_map φ as]

/-- High-degree-first conversion `[aₙ, ..., a₀] ↦ aₙ X ^ n + ... + a₀`. -/
noncomputable def ofRev {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: as => C a * X ^ as.length + ofRev as

private theorem ofList_reverse {R : Type*} [Semiring R] :
    ∀ l : List R, ofList l.reverse = ofRev l
  | [] => rfl
  | _ :: as => by
    simp only [List.reverse_cons, ofList_append, ofList_cons, ofList_nil, mul_zero,
      List.length_reverse, ofRev, ofList_reverse as, add_zero]
    rw [Polynomial.X_pow_mul_C, add_comm]

private theorem ofRev_reverse {R : Type*} [Semiring R] (l : List R) :
    ofRev l.reverse = ofList l := by rw [← ofList_reverse, List.reverse_reverse]

/-- Strip leading zeros from a high-degree-first coefficient list. -/
@[expose] def trimRev {R : Type*} [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | a :: as => if a = 0 then trimRev as else a :: as

/-- For nonzero `a`, `trimRev (a :: as)` leaves the list unchanged. -/
theorem trimRev_cons_of_ne_zero {R : Type*} [Zero R] [DecidableEq R] {a : R} {as : List R}
    (ha : a ≠ 0) : trimRev (a :: as) = a :: as := by
  simp [trimRev, ha]

/-- Strip trailing zeros from a low-degree-first coefficient list. -/
@[expose] def trimList {R : Type*} [Zero R] [DecidableEq R] (l : List R) : List R :=
  (trimRev l.reverse).reverse

private def IsTrimRev {R : Type*} [Zero R] : List R → Prop
  | [] => True
  | a :: _ => a ≠ 0

private theorem isTrimRev_trimRev {R : Type*} [Zero R] [DecidableEq R] :
    ∀ l : List R, IsTrimRev (trimRev l)
  | [] => trivial
  | a :: as => by
    by_cases ha : a = 0
    · simp only [trimRev, ha, ↓reduceIte]; exact isTrimRev_trimRev as
    · simp only [trimRev, ha, ↓reduceIte, IsTrimRev]; exact ha

private theorem ofRev_trimRev {R : Type*} [Semiring R] [DecidableEq R] :
    ∀ l : List R, ofRev (trimRev l) = ofRev l
  | [] => rfl
  | a :: as => by
    by_cases ha : a = 0
    · simp [trimRev, ha, ofRev, ofRev_trimRev as]
    · simp [trimRev, ha]

/-- Trimming trailing zeros preserves the polynomial denoted by `ofList`. -/
@[simp]
theorem ofList_trimList {R : Type*} [Semiring R] [DecidableEq R] (l : List R) :
    ofList (trimList l) = ofList l := by
  rw [trimList, ofList_reverse, ofRev_trimRev, ofRev_reverse]

private theorem coeff_ofRev_eq_zero_of_le {R : Type*} [Semiring R] :
    ∀ (l : List R) {i : ℕ}, l.length ≤ i → (ofRev l).coeff i = 0
  | [], _, _ => by simp [ofRev]
  | _ :: as, i, hi => by
    simp only [List.length_cons] at hi
    have hne : i ≠ as.length := by omega
    have hle : as.length ≤ i := by omega
    simp [ofRev, hne, coeff_ofRev_eq_zero_of_le as hle]

private theorem ofRev_ne_zero_of_head_ne_zero {R : Type*} [Semiring R]
    {a : R} {as : List R} (ha : a ≠ 0) : ofRev (a :: as) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : R[X] ↦ p.coeff as.length) h0
  simp only [ofRev, coeff_add, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one, coeff_zero,
    coeff_ofRev_eq_zero_of_le as le_rfl, add_zero] at hc
  exact ha hc

private theorem natDegree_ofRev_of_head_ne_zero {R : Type*} [Semiring R]
    {a : R} {as : List R} (ha : a ≠ 0) : (ofRev (a :: as)).natDegree = as.length :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦
      coeff_ofRev_eq_zero_of_le (a :: as) (by simpa using hi))
    (by simp [ofRev, coeff_ofRev_eq_zero_of_le as le_rfl, ha])

private theorem leadingCoeff_ofRev_of_head_ne_zero {R : Type*} [Semiring R]
    {a : R} {as : List R} (ha : a ≠ 0) : (ofRev (a :: as)).leadingCoeff = a := by
  rw [Polynomial.leadingCoeff, natDegree_ofRev_of_head_ne_zero ha]
  simp [ofRev, coeff_ofRev_eq_zero_of_le as le_rfl]

private theorem trimRev_reverse_cons_of_ne_nil {R : Type*} [Semiring R] [DecidableEq R]
    {l : List R} (hl : trimList l ≠ []) :
    ∃ a as, a ≠ 0 ∧ trimRev l.reverse = a :: as ∧ ofList l = ofRev (a :: as) := by
  have htr : trimRev l.reverse ≠ [] := fun h0 ↦ hl (by simp [trimList, h0])
  have htrim := isTrimRev_trimRev l.reverse
  cases h : trimRev l.reverse with
  | nil => exact absurd h htr
  | cons a as =>
    rw [h] at htrim
    exact ⟨a, as, htrim, rfl, by rw [← ofRev_reverse, ← ofRev_trimRev l.reverse, h]⟩

/-- `trimList l = []` if and only if `ofList l = 0`. -/
theorem trimList_eq_nil_iff {R : Type*} [Semiring R] [DecidableEq R] (l : List R) :
    trimList l = [] ↔ ofList l = 0 := by
  refine ⟨fun h ↦ by rw [← ofList_trimList l, h]; rfl, fun h ↦ by_contra fun hl ↦ ?_⟩
  obtain ⟨_, _, ha, _, hof⟩ := trimRev_reverse_cons_of_ne_nil hl
  exact ofRev_ne_zero_of_head_ne_zero ha (hof ▸ h)

/-- When `trimList l` is nonempty, `(ofList l).natDegree` equals `(trimList l).length - 1`. -/
theorem natDegree_ofList_of_trimList_ne_nil {R : Type*} [Semiring R] [DecidableEq R]
    {l : List R} (hl : trimList l ≠ []) : (ofList l).natDegree = (trimList l).length - 1 := by
  obtain ⟨_, _, ha, htr, hof⟩ := trimRev_reverse_cons_of_ne_nil hl
  rw [hof, natDegree_ofRev_of_head_ne_zero ha]; simp [trimList, htr]

/-- When `trimList l` is nonempty, `(ofList l).leadingCoeff` equals `(trimList l).getLast hl`. -/
theorem leadingCoeff_ofList_of_trimList_ne_nil {R : Type*} [Semiring R] [DecidableEq R]
    {l : List R} (hl : trimList l ≠ []) : (ofList l).leadingCoeff = (trimList l).getLast hl := by
  obtain ⟨a, as, ha, htr, hof⟩ := trimRev_reverse_cons_of_ne_nil hl
  rw [hof, leadingCoeff_ofRev_of_head_ne_zero ha]
  calc a = (a :: as).head (by simp) := rfl
    _ = ((a :: as).reverse).getLast (by simp) := (List.getLast_reverse _).symm
    _ = (trimList l).getLast hl := by congr 1; simp [trimList, htr]

private theorem trimRev_length_le {R : Type*} [Zero R] [DecidableEq R] :
    ∀ l : List R, (trimRev l).length ≤ l.length
  | [] => le_rfl
  | a :: as => by
    by_cases ha : a = 0
    · simp only [trimRev, ha, ↓reduceIte, List.length_cons]
      exact (trimRev_length_le as).trans (Nat.le_succ _)
    · simp [trimRev, ha]

/-- Tail-recursive list reversal followed by append: `revPrepend xs ys = xs.reverse ++ ys`. -/
@[expose] def revPrepend {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => revPrepend xs (x :: ys)

private theorem revPrepend_eq {α : Type*} : ∀ (xs ys : List α), revPrepend xs ys = xs.reverse ++ ys
  | [], ys => by simp [revPrepend]
  | x :: xs, ys => by
    simp only [revPrepend, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact revPrepend_eq xs (x :: ys)

private def subScaled {K : Type*} [Ring K] : K → List K → List K → List K
  | _, [], ys => ys
  | c, x :: xs, y :: ys => (y - c * x) :: subScaled c xs ys
  | _, _ :: _, [] => []

/-- Tail-recursive subtraction of `c • xs` from the prefix of `ys` in high-degree-first order. -/
@[expose] def subScaledTR {K : Type*} [Ring K] (c : K) : List K → List K → List K → List K
  | [], ys, acc => revPrepend acc ys
  | x :: xs, y :: ys, acc => subScaledTR c xs ys ((y - c * x) :: acc)
  | _ :: _, [], acc => revPrepend acc []

private theorem subScaledTR_eq {K : Type*} [Ring K] (c : K) :
    ∀ (xs ys acc : List K), subScaledTR c xs ys acc = acc.reverse ++ subScaled c xs ys
  | [], ys, acc => by simp [subScaledTR, subScaled, revPrepend_eq]
  | x :: xs, y :: ys, acc => by
    simp only [subScaledTR, subScaled, subScaledTR_eq c xs ys ((y - c * x) :: acc),
      List.reverse_cons, List.append_assoc, List.singleton_append]
  | _ :: _, [], acc => by simp [subScaledTR, subScaled, revPrepend_eq]

private theorem subScaled_length {K : Type*} [Ring K] (c : K) :
    ∀ {xs ys : List K}, xs.length ≤ ys.length → (subScaled c xs ys).length = ys.length
  | [], _, _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [List.length_cons, Nat.succ_le_succ_iff] at h; simp [subScaled, subScaled_length c h]
  | _ :: _, [], h => by simp at h

private theorem ofRev_subScaled {K : Type*} [CommRing K] (c : K) :
    ∀ {xs ys : List K}, xs.length ≤ ys.length →
      ofRev (subScaled c xs ys) = ofRev ys - C c * X ^ (ys.length - xs.length) * ofRev xs
  | [], ys, _ => by simp [subScaled, ofRev]
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ_le_succ_iff] at h
    simp only [subScaled, ofRev, subScaled_length c h, List.length_cons, Nat.succ_sub_succ_eq_sub,
      ofRev_subScaled c h, map_sub, map_mul, sub_mul]
    have hpow : (X : K[X]) ^ (ys.length - xs.length) * X ^ xs.length = X ^ ys.length := by
      rw [← pow_add, Nat.sub_add_cancel h]
    calc C y * X ^ ys.length - C c * C x * X ^ ys.length +
          (ofRev ys - C c * X ^ (ys.length - xs.length) * ofRev xs)
        = C y * X ^ ys.length - C c * C x * (X ^ (ys.length - xs.length) * X ^ xs.length) +
          (ofRev ys - C c * X ^ (ys.length - xs.length) * ofRev xs) := by rw [hpow]
      _ = _ := by ring
  | _ :: _, [], h => by simp at h

/-- Structural loop performing `k` steps of polynomial remainder in high-degree-first order. -/
@[expose] def modRevSteps {K : Type*} [Ring K] [DecidableEq K]
    (invG : K) (gRest : List K) : ℕ → List K → List K
  | 0, fRev => fRev
  | _ + 1, [] => []
  | k + 1, fTop :: fRest =>
    if fTop = 0 then modRevSteps invG gRest k fRest
    else modRevSteps invG gRest k (subScaledTR (fTop * invG) gRest fRest [])

/-- High-degree-first polynomial remainder parameterized by an inverse function `invFn`. -/
@[expose] def modRevBy {K : Type*} [Ring K] [DecidableEq K]
    (invFn : K → K) (fRev gRev : List K) : List K :=
  match gRev with
  | [] => fRev
  | gTop :: gRest => modRevSteps (invFn gTop) gRest (fRev.length - gRest.length) fRev

private theorem modRevSteps_spec {K : Type*} [Field K] [DecidableEq K]
    {gTop : K} (hgTop : gTop ≠ 0) (gRest : List K) :
    ∀ (k : ℕ) (fRev : List K), k = fRev.length - gRest.length →
      (modRevSteps gTop⁻¹ gRest k fRev).length ≤ gRest.length ∧
        ofRev (modRevSteps gTop⁻¹ gRest k fRev) % ofRev (gTop :: gRest) =
          ofRev fRev % ofRev (gTop :: gRest)
  | 0, _, hk => ⟨by simp only [modRevSteps]; omega, rfl⟩
  | _ + 1, [], hk => by simp at hk
  | k + 1, fTop :: fRest, hk => by
    simp only [List.length_cons] at hk
    have hle : gRest.length ≤ fRest.length := by omega
    have hk' : k = fRest.length - gRest.length := by omega
    by_cases hf0 : fTop = 0
    · simp only [modRevSteps, hf0, ↓reduceIte]
      have hrec := modRevSteps_spec hgTop gRest k fRest hk'
      exact ⟨hrec.1, by rw [hrec.2]; simp [ofRev]⟩
    · simp only [modRevSteps, hf0, ↓reduceIte, subScaledTR_eq, List.reverse_nil, List.nil_append]
      set r := subScaled (fTop * gTop⁻¹) gRest fRest
      have hrec := modRevSteps_spec hgTop gRest k r (by rw [subScaled_length _ hle]; exact hk')
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2]
      have hpow : (X : K[X]) ^ (fRest.length - gRest.length) * X ^ gRest.length =
          X ^ fRest.length := by rw [← pow_add, Nat.sub_add_cancel hle]
      have hcancel : C (fTop * gTop⁻¹) * C gTop = C fTop := by
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hgTop, mul_one]
      have hof : ofRev (fTop :: fRest) =
          ofRev (gTop :: gRest) * (C (fTop * gTop⁻¹) * X ^ (fRest.length - gRest.length)) +
            ofRev r := by
        dsimp [r]; rw [ofRev_subScaled _ hle]; simp only [ofRev]
        calc C fTop * X ^ fRest.length + ofRev fRest
            = C (fTop * gTop⁻¹) * C gTop * (X ^ (fRest.length - gRest.length) * X ^ gRest.length)
                + ofRev fRest := by rw [hcancel, hpow]
          _ = _ := by ring
      rw [hof]
      exact (Polynomial.mod_eq_of_dvd_sub
        ⟨C (fTop * gTop⁻¹) * X ^ (fRest.length - gRest.length), by ring⟩).symm

private theorem ofRev_modRevBy {K : Type*} [Field K] [DecidableEq K]
    (invFn : K → K) (fRev : List K) {gTop : K} (hgTop : gTop ≠ 0) (gRest : List K)
    (hinv : invFn gTop = gTop⁻¹) :
    (modRevBy invFn fRev (gTop :: gRest)).length ≤ gRest.length ∧
      ofRev (modRevBy invFn fRev (gTop :: gRest)) = ofRev fRev % ofRev (gTop :: gRest) := by
  simp only [modRevBy, hinv]
  have hspec := modRevSteps_spec hgTop gRest (fRev.length - gRest.length) fRev rfl
  refine ⟨hspec.1, ?_⟩
  rw [← hspec.2]
  have hgne : ofRev (gTop :: gRest) ≠ 0 := ofRev_ne_zero_of_head_ne_zero hgTop
  have hdeg_g : (ofRev (gTop :: gRest)).degree = (gRest.length : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hgne, natDegree_ofRev_of_head_ne_zero hgTop]
  have hdeg_lt : (ofRev (modRevSteps gTop⁻¹ gRest (fRev.length - gRest.length) fRev)).degree <
      (ofRev (gTop :: gRest)).degree := by
    set rem := modRevSteps gTop⁻¹ gRest (fRev.length - gRest.length) fRev
    by_cases hrem : ofRev rem = 0
    · rw [hrem, Polynomial.degree_zero, hdeg_g]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hrem, hdeg_g]
      have hrem_pos : 0 < rem.length := List.length_pos_of_ne_nil fun h0 ↦ hrem (by rw [h0]; rfl)
      have hle : (ofRev rem).natDegree ≤ rem.length - 1 :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦
          coeff_ofRev_eq_zero_of_le rem (by omega)
      have hlen : rem.length ≤ gRest.length := hspec.1
      exact Nat.cast_lt.mpr (by omega)
  exact ((Polynomial.mod_eq_self_iff hgne).mpr hdeg_lt).symm

/-- Remainder of polynomial division on low-degree-first `List K` representations. -/
@[expose] def listMod {K : Type*} [Field K] [DecidableEq K] (f g : List K) : List K :=
  match trimRev g.reverse with
  | [] => trimList f
  | gTop :: gRest =>
    (trimRev (modRevBy Inv.inv f.reverse (gTop :: gRest))).reverse

/-- `ofList (listMod f g)` agrees with `(ofList f) % (ofList g)`. -/
theorem ofList_listMod {K : Type*} [Field K] [DecidableEq K] (f g : List K) :
    ofList (listMod f g) = ofList f % ofList g := by
  simp only [listMod]
  have htrim_g := isTrimRev_trimRev g.reverse
  cases h : trimRev g.reverse with
  | nil =>
    have hg0 : ofList g = 0 := by rw [← ofRev_reverse, ← ofRev_trimRev g.reverse, h]; rfl
    rw [hg0, EuclideanDomain.mod_zero, ofList_trimList]
  | cons gTop gRest =>
    rw [h] at htrim_g
    have hof_g : ofList g = ofRev (gTop :: gRest) := by
      rw [← ofRev_reverse, ← ofRev_trimRev g.reverse, h]
    rw [ofList_reverse, ofRev_trimRev,
      (ofRev_modRevBy Inv.inv f.reverse htrim_g gRest rfl).2, ofRev_reverse, hof_g]

/-- One Euclidean resultant step on `(fRev, gRev, acc)`, terminating at `([], [], result)`. -/
@[expose] def resStepBy {K : Type*} [Ring K] [DecidableEq K] (invFn : K → K) :
    List K × List K × K → List K × List K × K
  | (fRev, [], acc) => ([], [], if fRev.length ≤ 1 then acc else 0)
  | (fRev, [b], acc) => ([], [], acc * b ^ (fRev.length - 1))
  | (fRev, b :: b₁ :: gRest, acc) =>
    match trimRev (modRevBy invFn fRev (b :: b₁ :: gRest)) with
    | [] => ([], [], 0)
    | r₀ :: rs =>
      let m := fRev.length - 1
      let n := gRest.length + 1
      let d := rs.length
      let acc1 := acc * b ^ (m - d)
      let acc2 := if (m * n) % 2 = 0 then acc1 else -acc1
      (b :: b₁ :: gRest, r₀ :: rs, acc2)

/-- Chunked evaluation helper for `resStepBy` iteration, enabling bounded-depth kernel reduction
via `decide` on intermediate states. -/
theorem resStepBy_iterate_split {K : Type*} [Ring K] [DecidableEq K] (invFn : K → K)
    (a b : ℕ) (s₁ s₂ : List K × List K × K)
    (h1 : (resStepBy invFn)^[a] s₁ = s₂) :
    (resStepBy invFn)^[a + b] s₁ = (resStepBy invFn)^[b] s₂ := by
  rw [add_comm, Function.iterate_add_apply, h1]

/-- Computable resultant on low-degree-first `List K` polynomials using a custom inverse `invFn`. -/
@[expose] def listResBy {K : Type*} [Ring K] [DecidableEq K] (invFn : K → K) (f g : List K) : K :=
  let fRev := trimRev f.reverse
  let gRev := trimRev g.reverse
  ((resStepBy invFn)^[gRev.length + 1] (fRev, gRev, 1)).2.2

/-- Computable resultant on low-degree-first `List K` polynomials over any field `K`. -/
@[expose] def listRes {K : Type*} [Field K] [DecidableEq K] (f g : List K) : K :=
  listResBy Inv.inv f g

private theorem neg_one_pow_eq_ite {K : Type*} [Ring K] (m : ℕ) :
    ((-1 : K) ^ m) = if m % 2 = 0 then 1 else -1 := by
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero he
    simp [ht, pow_mul]
  · have hdiv : m = 2 * (m / 2) + 1 := by omega
    simp only [ho, Nat.one_ne_zero, ↓reduceIte]
    rw [hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

private theorem resStepBy_iter_nil_nil {K : Type*} [Ring K] [DecidableEq K]
    (invFn : K → K) (acc : K) : ∀ k : ℕ, (resStepBy invFn)^[k] ([], [], acc) = ([], [], acc)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    simp only [resStepBy, List.length_nil, Nat.zero_le, ↓reduceIte]
    exact resStepBy_iter_nil_nil invFn acc k

private theorem resStepBy_iter_eq {K : Type*} [Field K] [DecidableEq K]
    (invFn : K → K) (hinv : ∀ x : K, x ≠ 0 → invFn x = x⁻¹) :
    ∀ (k : ℕ) (fRev gRev : List K) (acc : K),
      IsTrimRev fRev → IsTrimRev gRev → gRev.length + 1 ≤ k →
      ((resStepBy invFn)^[k] (fRev, gRev, acc)).2.2 = acc * (ofRev fRev).resultant (ofRev gRev)
  | 0, _, _, _, _, _, hlen => by omega
  | _ + 1, fRev, [], acc, hf, _, _ => by
    rw [Function.iterate_succ_apply]; simp only [resStepBy]; rw [resStepBy_iter_nil_nil]
    cases fRev with
    | nil => simp [ofRev]
    | cons a as => cases as with
      | nil => simp [ofRev]
      | cons a₁ as' =>
        simp only [List.length_cons, Nat.reduceLeDiff, ↓reduceIte]
        rw [show ofRev ([] : List K) = 0 from rfl, Polynomial.resultant_zero_right]
        change 0 = acc * (0 ^ (ofRev (a :: a₁ :: as')).natDegree * _)
        rw [natDegree_ofRev_of_head_ne_zero hf]; simp
  | _ + 1, fRev, [b], acc, hf, hg, _ => by
    rw [Function.iterate_succ_apply]; simp only [resStepBy]; rw [resStepBy_iter_nil_nil]
    rw [resultant_of_natDegree_eq_zero_right (natDegree_ofRev_of_head_ne_zero hg),
      show (ofRev [b]).coeff 0 = b by simp [ofRev]]
    cases fRev with
    | nil => simp [ofRev]
    | cons _ _ => rw [natDegree_ofRev_of_head_ne_zero hf]; simp
  | k + 1, fRev, b :: b₁ :: gRest, acc, hf, hg, hlen => by
    have hb : b ≠ 0 := hg
    have hmod_spec := ofRev_modRevBy invFn fRev hb (b₁ :: gRest) (hinv b hb)
    set rem := modRevBy invFn fRev (b :: b₁ :: gRest)
    have htrim_rem := isTrimRev_trimRev rem
    have hrem_eq : ofRev (trimRev rem) = ofRev fRev % ofRev (b :: b₁ :: gRest) := by
      rw [ofRev_trimRev, hmod_spec.2]
    have hq_ne : ofRev (b :: b₁ :: gRest) ≠ 0 := ofRev_ne_zero_of_head_ne_zero hb
    have hq_deg : (ofRev (b :: b₁ :: gRest)).natDegree = gRest.length + 1 :=
      natDegree_ofRev_of_head_ne_zero hb
    have hq_pos : 0 < (ofRev (b :: b₁ :: gRest)).natDegree := by rw [hq_deg]; omega
    rw [Function.iterate_succ_apply]; simp only [resStepBy]
    cases hr : trimRev rem with
    | nil =>
      rw [resStepBy_iter_nil_nil,
        resultant_eq_zero_of_mod_eq_zero hq_pos (by rw [← hrem_eq, hr]; rfl), mul_zero]
    | cons r₀ rs =>
      rw [hr] at htrim_rem hrem_eq
      have hmod_ne : ofRev fRev % ofRev (b :: b₁ :: gRest) ≠ 0 :=
        hrem_eq ▸ ofRev_ne_zero_of_head_ne_zero htrim_rem
      cases fRev with
      | nil => simp [ofRev] at hmod_ne
      | cons a as =>
        have hlen_rem : (r₀ :: rs).length + 1 ≤ k := by
          rw [← hr]; have := (trimRev_length_le rem).trans hmod_spec.1
          simp only [List.length_cons] at hlen this; omega
        have hrec := resStepBy_iter_eq invFn hinv k (b :: b₁ :: gRest) (r₀ :: rs)
          (if (as.length * (gRest.length + 1)) % 2 = 0 then acc * b ^ (as.length - rs.length)
            else -(acc * b ^ (as.length - rs.length))) hg htrim_rem hlen_rem
        simp only [List.length_cons, Nat.add_one_sub_one]
        rw [hrec, resultant_mod_step hq_ne hq_pos hmod_ne, ← hrem_eq,
          natDegree_ofRev_of_head_ne_zero hf, hq_deg, leadingCoeff_ofRev_of_head_ne_zero hb,
          natDegree_ofRev_of_head_ne_zero htrim_rem, neg_one_pow_eq_ite]
        split_ifs <;> ring

/-- `listResBy invFn f g` computes `(ofList f).resultant (ofList g)` whenever `invFn` agrees
with `Inv.inv` on nonzero elements. -/
theorem listResBy_eq_resultant {K : Type*} [Field K] [DecidableEq K]
    (invFn : K → K) (hinv : ∀ x : K, x ≠ 0 → invFn x = x⁻¹) (f g : List K) :
    listResBy invFn f g = (ofList f).resultant (ofList g) := by
  simp only [listResBy]
  rw [resStepBy_iter_eq invFn hinv _ _ _ 1 (isTrimRev_trimRev _) (isTrimRev_trimRev _) le_rfl,
    one_mul, ofRev_trimRev, ofRev_trimRev, ofRev_reverse, ofRev_reverse]

/-- `listRes f g` computes `(ofList f).resultant (ofList g)` over any field `K`. -/
theorem listRes_eq_resultant {K : Type*} [Field K] [DecidableEq K] (f g : List K) :
    listRes f g = (ofList f).resultant (ofList g) :=
  listResBy_eq_resultant Inv.inv (fun _ _ ↦ rfl) f g

/-- Auxiliary index-shifted formal derivative on low-degree-first coefficient lists. -/
@[expose] def listDerivAux {R : Type*} [Semiring R] : ℕ → List R → List R
  | _, [] => []
  | i, a :: as => ((i : R) * a) :: listDerivAux (i + 1) as

/-- Formal derivative on low-degree-first `List R` polynomials. -/
@[expose] def listDeriv {R : Type*} [Semiring R] : List R → List R
  | [] => []
  | _ :: as => listDerivAux 1 as

@[simp] theorem listDerivAux_nil {R : Type*} [Semiring R] (i : ℕ) :
    listDerivAux i ([] : List R) = [] := rfl
@[simp] theorem listDerivAux_cons {R : Type*} [Semiring R] (i : ℕ) (a : R) (as : List R) :
    listDerivAux i (a :: as) = ((i : R) * a) :: listDerivAux (i + 1) as := rfl
@[simp] theorem listDeriv_cons {R : Type*} [Semiring R] (a : R) (as : List R) :
    listDeriv (a :: as) = listDerivAux 1 as := rfl

private theorem coeff_listDerivAux {R : Type*} [CommSemiring R] :
    ∀ (i : ℕ) (l : List R) (k : ℕ),
      (ofList (listDerivAux i l)).coeff k = ((k + i : ℕ) : R) * l.getD k 0
  | _, [], _ => by simp [listDerivAux]
  | _, _ :: _, 0 => by simp [listDerivAux]
  | i, _ :: as, k + 1 => by
    simp only [listDerivAux, ofList_cons, coeff_add, coeff_C_succ, coeff_X_mul, zero_add,
      List.getD_cons_succ]
    rw [coeff_listDerivAux (i + 1) as k]; push_cast; ring

/-- `ofList (listDeriv f)` equals `(ofList f).derivative`. -/
@[simp] theorem ofList_listDeriv {R : Type*} [CommSemiring R] :
    ∀ f : List R, ofList (listDeriv f) = (ofList f).derivative
  | [] => by simp [listDeriv]
  | _ :: as => by
    ext k; simp only [listDeriv, Polynomial.coeff_derivative]
    rw [coeff_listDerivAux, coeff_ofList, List.getD_cons_succ]; push_cast; ring

/-- Computable discriminant on low-degree-first `List K` polynomials using a custom inverse
`invFn`. Returns `1` for constant or zero polynomials. -/
@[expose] def listDiscrBy {K : Type*} [Ring K] [DecidableEq K]
    (invFn : K → K) (f : List K) : K :=
  match trimRev f.reverse with
  | [] => 1
  | [_] => 1
  | b :: b₁ :: fs =>
    let n := fs.length + 1
    let dfRev := trimRev (listDeriv f).reverse
    let d := dfRev.length - 1
    let res := ((resStepBy invFn)^[dfRev.length + 1] (b :: b₁ :: fs, dfRev, 1)).2.2
    let sgn : K := if (n * (n - 1) / 2) % 2 = 0 then 1 else -1
    sgn * b ^ (n - 1 - d) * invFn b * res

/-- Evaluation formula for `listDiscrBy` when `trimRev f.reverse = b :: b₁ :: fs`. -/
theorem listDiscrBy_cons_cons {K : Type*} [Ring K] [DecidableEq K] (invFn : K → K) (f : List K)
    {b b₁ : K} {fs : List K} (hf : trimRev f.reverse = b :: b₁ :: fs) :
    listDiscrBy invFn f =
      (if ((fs.length + 1) * fs.length / 2) % 2 = 0 then (1 : K) else -1) *
        b ^ (fs.length - ((trimRev (listDeriv f).reverse).length - 1)) * invFn b *
        ((resStepBy invFn)^[(trimRev (listDeriv f).reverse).length + 1]
          (b :: b₁ :: fs, trimRev (listDeriv f).reverse, 1)).2.2 := by
  simp [listDiscrBy, hf]

/-- Computable discriminant on low-degree-first `List K` polynomials over any field `K`. -/
@[expose] def listDiscr {K : Type*} [Field K] [DecidableEq K] (f : List K) : K :=
  listDiscrBy Inv.inv f

/-- `listDiscrBy invFn f` computes `(ofList f).discr` whenever `invFn` agrees with `Inv.inv`
on nonzero elements. -/
theorem listDiscrBy_eq_discr {K : Type*} [Field K] [DecidableEq K]
    (invFn : K → K) (hinv : ∀ x : K, x ≠ 0 → invFn x = x⁻¹) (f : List K) :
    listDiscrBy invFn f = (ofList f).discr := by
  have hof : ofList f = ofRev (trimRev f.reverse) := by rw [ofRev_trimRev, ofRev_reverse]
  have htrim_f := isTrimRev_trimRev f.reverse
  simp only [listDiscrBy]
  cases hf : trimRev f.reverse with
  | nil => rw [show ofList f = 0 from by rw [hof, hf]; rfl, ← Polynomial.C_0, Polynomial.discr_C]
  | cons b fs =>
    rw [hf] at htrim_f
    cases fs with
    | nil => rw [show ofList f = C b from by rw [hof, hf]; simp [ofRev], Polynomial.discr_C]
    | cons b₁ fs' =>
      have hof_eq : ofList f = ofRev (b :: b₁ :: fs') := by rw [hof, hf]
      have hdeg : (ofList f).natDegree = fs'.length + 1 :=
        hof_eq ▸ natDegree_ofRev_of_head_ne_zero htrim_f
      have hpos : 0 < (ofList f).natDegree := by rw [hdeg]; omega
      set dfRev := trimRev (listDeriv f).reverse
      have htrim_df : IsTrimRev dfRev := isTrimRev_trimRev _
      have hdf_eq : (ofList f).derivative = ofRev dfRev := by
        rw [← ofList_listDeriv, ← ofRev_reverse, ← ofRev_trimRev (listDeriv f).reverse]
      have hdf_deg : (ofList f).derivative.natDegree = dfRev.length - 1 := by
        rw [hdf_eq]; cases hdl : dfRev with
        | nil => simp [ofRev]
        | cons _ _ => rw [hdl] at htrim_df; exact natDegree_ofRev_of_head_ne_zero htrim_df
      have hres := resStepBy_iter_eq invFn hinv (dfRev.length + 1) (b :: b₁ :: fs') dfRev 1
        htrim_f htrim_df le_rfl
      have hlc : (ofList f).leadingCoeff = b := hof_eq ▸ leadingCoeff_ofRev_of_head_ne_zero htrim_f
      rw [one_mul, ← hof_eq, ← hdf_eq] at hres
      dsimp only
      rw [hres, hinv b htrim_f, discr_eq_of_resultant_deriv hpos, hdeg, hlc, hdf_deg,
        neg_one_pow_eq_ite]

/-- `listDiscr f` computes `(ofList f).discr` over any field `K`. -/
theorem listDiscr_eq_discr {K : Type*} [Field K] [DecidableEq K] (f : List K) :
    listDiscr f = (ofList f).discr := listDiscrBy_eq_discr Inv.inv (fun _ _ ↦ rfl) f

/-- Computing the specialization of `(ofList f).discr` along a ring homomorphism `φ : R →+* K`
that preserves the degree via `listDiscrBy`. -/
theorem discr_map_eq_listDiscrBy {R K : Type*} [CommRing R] [Field K] [DecidableEq K]
    (φ : R →+* K) (invFn : K → K) (hinv : ∀ x : K, x ≠ 0 → invFn x = x⁻¹)
    (f : List R) (hdeg : ((ofList f).map φ).natDegree = (ofList f).natDegree) :
    φ (ofList f).discr = listDiscrBy invFn (f.map φ) := by
  rw [← Polynomial.discr_map_of_natDegree_eq φ hdeg, ofList_map, listDiscrBy_eq_discr invFn hinv]

end ListPoly

end Papers.arxiv_2401_14138
