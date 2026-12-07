module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2401_14076.Scheme
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Modular Ring Inversion in `ℤ_p[X] / (X^n + 1)` via Polynomial EEA

Implements `invModPList p n a` via polynomial long division and the Extended Euclidean Algorithm
in `(ZMod p)[X]`, proving `invModPList_eq_polyResidues`: exact agreement with
`polyResidues (invModP (p := p) a).coeffs` for any primes `2 < p < q` and `0 < n` (including
returning `0` on non-units). Its `ComputableInPolyTime` certificate is proved in
`Papers.arxiv_2401_14076.NativeInvPolyTime`.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Polynomial Turing.MultiTapeTM

/-! ### List-Based Polynomial Arithmetic Modulo `p` -/

/-- Drop trailing zeros from a coefficient list. -/
@[expose] def trimZeros (l : List ℕ) : List ℕ :=
  l.reverse.foldl (fun acc x => if acc.isEmpty && x == 0 then [] else x :: acc) []

/-- Normalize a coefficient list modulo `p` and drop trailing zeros. -/
@[expose] def polyNormalize (p : ℕ) (f : List ℕ) : List ℕ :=
  trimZeros (f.map (· % p))

/-- Coefficientwise sum modulo `p` of two polynomials, trimmed of trailing zeros. -/
@[expose] def polyAddMod (p : ℕ) (a b : List ℕ) : List ℕ :=
  trimZeros ((List.range (max a.length b.length)).map fun i => (a.getD i 0 + b.getD i 0) % p)

/-- Coefficientwise difference modulo `p` of two polynomials, trimmed of trailing zeros. -/
@[expose] def polySubMod (p : ℕ) (a b : List ℕ) : List ℕ :=
  trimZeros ((List.range (max a.length b.length)).map fun i =>
    (a.getD i 0 % p + p - b.getD i 0 % p) % p)

/-- Scalar multiple modulo `p` of a polynomial, trimmed of trailing zeros. -/
@[expose] def polyScaleMod (p c : ℕ) (a : List ℕ) : List ℕ :=
  trimZeros (a.map fun x => (c * x) % p)

/-- Cauchy product modulo `p` of two polynomials, trimmed of trailing zeros. -/
@[expose] def polyMulMod (p : ℕ) (a b : List ℕ) : List ℕ :=
  trimZeros ((List.range (a.length + b.length)).map fun k =>
    ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum % p)

/-- Zero-pad or truncate a coefficient list to exact length `n`. -/
@[expose] def padCoeffs (n : ℕ) (a : List ℕ) : List ℕ :=
  (List.range n).map fun i => a.getD i 0

/-- Polynomial `X^n + 1` in coefficient-list form (`n ≥ 1`). -/
@[expose] def cyclotomicList (n : ℕ) : List ℕ :=
  if n = 0 then [] else 1 :: List.replicate (n - 1) 0 ++ [1]

/-- One step of polynomial long division of `r` by `b'` modulo `p`, capped at length `n + 1`. -/
@[expose] def polyDivStep (p n : ℕ) (b' : List ℕ) (invLc : ℕ) (state : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  let q := state.1
  let r := trimZeros state.2
  if p ≤ 1 || b'.isEmpty || r.length < b'.length || n + 1 < r.length then
    (q, r)
  else
    let shift := r.length - b'.length
    let lcR := r.getD (r.length - 1) 0
    let c := (lcR * invLc) % p
    let termQ := List.replicate shift 0 ++ [c]
    let termB := List.replicate shift 0 ++ b'.map (fun x => (c * x) % p)
    ((polyAddMod p q termQ).take (n + 1), (polySubMod p r termB).take (n + 1))

/-- Initial `(q, r)` state for polynomial division modulo `p`. -/
@[expose] def polyDivInit (p n : ℕ) (a : List ℕ) : List ℕ × List ℕ :=
  if p ≤ 1 then ([], []) else ([], (polyNormalize p a).take (n + 1))

/-- Polynomial division with remainder `(q, r)` of `a` by `b` modulo `p` (degree bound `n`). -/
@[expose] def polyDivRem (p n : ℕ) (a b : List ℕ) : List ℕ × List ℕ :=
  let b' := polyNormalize p b
  let lcB := b'.getD (b'.length - 1) 0
  let invLc := BinaryGcd.modInv lcB p
  (polyDivStep p n b' invLc)^[n + 1] (polyDivInit p n a)

/-- One step of the polynomial Extended Euclidean Algorithm on `((r₀, r₁), (t₀, t₁))`. -/
@[expose] def polyEeaStep (p n : ℕ) (state : (List ℕ × List ℕ) × (List ℕ × List ℕ)) :
    (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  let r₀ := state.1.1
  let r₁ := state.1.2
  let t₀ := state.2.1
  let t₁ := state.2.2
  if p ≤ 1 || r₁.isEmpty || n + 1 < r₀.length || n + 1 < r₁.length ||
      n + 1 < t₀.length || n + 1 < t₁.length then
    state
  else
    let qr := polyDivRem p n r₀ r₁
    let tNext := (polySubMod p t₀ (polyMulMod p qr.1 t₁)).take (n + 1)
    ((r₁, qr.2), (t₁, tNext))

/-- Initial state `((r₀, r₁), (t₀, t₁))` for polynomial EEA of `a` against `X^n + 1` mod `p`. -/
@[expose] def eeaInit (p n : ℕ) (a : List ℕ) : (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  if p ≤ 1 || n = 0 then (([], []), ([], []))
  else
    let r₀ := (polyNormalize p (cyclotomicList n)).take (n + 1)
    let r₁ := polyNormalize p (a.take n)
    ((r₀, r₁), ([], [1 % p]))

/-- Total polynomial-time computation of `[a]_p⁻¹` in `ℤ_p[X] / (X^n + 1)` on residue lists.
Returns `List.replicate n 0` when `p ≤ 1`, `n = 0`, or `a` is not a unit modulo `(X^n + 1, p)`. -/
@[expose] def invModPList (p n : ℕ) (a : List ℕ) : List ℕ :=
  if p ≤ 1 || n = 0 then
    List.replicate n 0
  else
    let res := (polyEeaStep p n)^[n + 1] (eeaInit p n a)
    let g := trimZeros res.1.1
    if g.length = 1 then
      let c₀ := g.getD 0 0
      let invC := BinaryGcd.modInv c₀ p
      padCoeffs n (polyScaleMod p invC res.2.1)
    else
      List.replicate n 0

/-- Equation lemma for `trimZeros`. -/
theorem trimZeros_eq (l : List ℕ) :
    trimZeros l =
      l.reverse.foldl (fun acc x => if acc.isEmpty && x == 0 then [] else x :: acc) [] := rfl

/-- Equation lemma for `polyNormalize`. -/
theorem polyNormalize_eq (p : ℕ) (f : List ℕ) :
    polyNormalize p f = trimZeros (f.map (· % p)) := rfl

/-- Equation lemma for `polyAddMod`. -/
theorem polyAddMod_eq (p : ℕ) (a b : List ℕ) :
    polyAddMod p a b =
      trimZeros ((List.range (max a.length b.length)).map fun i =>
        (a.getD i 0 + b.getD i 0) % p) := rfl

/-- Equation lemma for `polySubMod`. -/
theorem polySubMod_eq (p : ℕ) (a b : List ℕ) :
    polySubMod p a b =
      trimZeros ((List.range (max a.length b.length)).map fun i =>
        (a.getD i 0 % p + p - b.getD i 0 % p) % p) := rfl

/-- Equation lemma for `polyScaleMod`. -/
theorem polyScaleMod_eq (p c : ℕ) (a : List ℕ) :
    polyScaleMod p c a = trimZeros (a.map fun x => (c * x) % p) := rfl

/-- Equation lemma for `cyclotomicList`. -/
theorem cyclotomicList_eq (n : ℕ) :
    cyclotomicList n = if n = 0 then [] else 1 :: List.replicate (n - 1) 0 ++ [1] := rfl

/-- Equation lemma for `polyDivStep`. -/
theorem polyDivStep_eq (p n : ℕ) (b' : List ℕ) (invLc : ℕ) (state : List ℕ × List ℕ) :
    polyDivStep p n b' invLc state =
      let q := state.1
      let r := trimZeros state.2
      if p ≤ 1 || b'.isEmpty || r.length < b'.length || n + 1 < r.length then
        (q, r)
      else
        let shift := r.length - b'.length
        let lcR := r.getD (r.length - 1) 0
        let c := (lcR * invLc) % p
        let termQ := List.replicate shift 0 ++ [c]
        let termB := List.replicate shift 0 ++ b'.map (fun x => (c * x) % p)
        ((polyAddMod p q termQ).take (n + 1), (polySubMod p r termB).take (n + 1)) := rfl

/-- Equation lemma for `polyDivInit`. -/
theorem polyDivInit_eq (p n : ℕ) (a : List ℕ) :
    polyDivInit p n a = if p ≤ 1 then ([], []) else ([], (polyNormalize p a).take (n + 1)) := rfl

/-- Equation lemma for `polyDivRem`. -/
theorem polyDivRem_eq (p n : ℕ) (a b : List ℕ) :
    polyDivRem p n a b =
      let b' := polyNormalize p b
      let lcB := b'.getD (b'.length - 1) 0
      let invLc := BinaryGcd.modInv lcB p
      (polyDivStep p n b' invLc)^[n + 1] (polyDivInit p n a) := rfl

/-- Equation lemma for `polyEeaStep`. -/
theorem polyEeaStep_eq (p n : ℕ) (state : (List ℕ × List ℕ) × (List ℕ × List ℕ)) :
    polyEeaStep p n state =
      let r₀ := state.1.1
      let r₁ := state.1.2
      let t₀ := state.2.1
      let t₁ := state.2.2
      if p ≤ 1 || r₁.isEmpty || n + 1 < r₀.length || n + 1 < r₁.length ||
          n + 1 < t₀.length || n + 1 < t₁.length then
        state
      else
        let qr := polyDivRem p n r₀ r₁
        let tNext := (polySubMod p t₀ (polyMulMod p qr.1 t₁)).take (n + 1)
        ((r₁, qr.2), (t₁, tNext)) := rfl

/-- Equation lemma for `eeaInit`. -/
theorem eeaInit_eq (p n : ℕ) (a : List ℕ) :
    eeaInit p n a =
      if p ≤ 1 || n = 0 then (([], []), ([], []))
      else
        let r₀ := (polyNormalize p (cyclotomicList n)).take (n + 1)
        let r₁ := polyNormalize p (a.take n)
        ((r₀, r₁), ([], [1 % p])) := rfl

/-- Equation lemma for `invModPList`. -/
theorem invModPList_eq (p n : ℕ) (a : List ℕ) :
    invModPList p n a =
      if p ≤ 1 || n = 0 then
        List.replicate n 0
      else
        let res := (polyEeaStep p n)^[n + 1] (eeaInit p n a)
        let g := trimZeros res.1.1
        if g.length = 1 then
          let c₀ := g.getD 0 0
          let invC := BinaryGcd.modInv c₀ p
          padCoeffs n (polyScaleMod p invC res.2.1)
        else
          List.replicate n 0 := rfl

/-! ### Correctness of `trimZeros` and List Polynomial Operations -/

private theorem trimZeros_step_eq (l : List ℕ) :
    l.reverse.foldl (fun acc x => if acc.isEmpty && x == 0 then [] else x :: acc) [] =
      (l.reverse.dropWhile (· == 0)).reverse := by
  suffices h : ∀ m : List ℕ,
      m.foldl (fun acc x => if acc.isEmpty && x == 0 then [] else x :: acc) [] =
        (m.dropWhile (· == 0)).reverse from h l.reverse
  intro m
  induction m with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x == 0
    · simp only [List.foldl_cons, List.isEmpty_nil, hx, Bool.and_self, ite_true,
        List.dropWhile_cons, ih]
    · simp only [List.foldl_cons, List.isEmpty_nil, hx, Bool.and_false, Bool.false_eq_true,
        ite_false, List.dropWhile_cons]
      have hfold : ∀ (acc : List ℕ) (ys : List ℕ), acc ≠ [] →
          ys.foldl (fun acc y => if acc.isEmpty && y == 0 then [] else y :: acc) acc =
            ys.reverse ++ acc := by
        intro acc ys hne
        induction ys generalizing acc with
        | nil => simp
        | cons y ys' ihy =>
          have hemp : acc.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
          simp only [List.foldl_cons, hemp, Bool.false_and, Bool.false_eq_true, ite_false]
          rw [ihy (y :: acc) (by simp), List.reverse_cons, List.append_assoc,
            List.singleton_append]
      rw [hfold [x] xs (by simp), List.reverse_cons]

private theorem trimZeros_length_le (l : List ℕ) : (trimZeros l).length ≤ l.length := by
  rw [trimZeros, trimZeros_step_eq, List.length_reverse]
  exact (List.IsSuffix.length_le (List.dropWhile_suffix _)).trans (by simp)

private theorem mem_trimZeros {l : List ℕ} {x : ℕ} (hx : x ∈ trimZeros l) : x ∈ l := by
  rw [trimZeros, trimZeros_step_eq, List.mem_reverse] at hx
  exact List.mem_reverse.mp (List.IsSuffix.subset (List.dropWhile_suffix _) hx)

private theorem trimZeros_getLast_ne_zero {l : List ℕ} (hne : trimZeros l ≠ []) :
    (trimZeros l).getD ((trimZeros l).length - 1) 0 ≠ 0 := by
  rw [trimZeros, trimZeros_step_eq] at hne ⊢
  have hne' : l.reverse.dropWhile (· == 0) ≠ [] := by
    intro h
    apply hne
    simp [h]
  obtain ⟨h, t, hcons⟩ := List.exists_cons_of_ne_nil hne'
  have hh : h ≠ 0 := by
    have hfalse : (h == 0) = false := by
      have := List.head?_dropWhile_not (l := l.reverse) (p := (· == 0))
      rw [hcons] at this
      simpa using this
    simpa [beq_iff_eq] using hfalse
  rw [hcons, List.reverse_cons, List.length_append, List.length_singleton,
    Nat.add_sub_cancel]
  simpa [List.getD_eq_getElem?_getD] using hh

private theorem trimZeros_length_lt_of_last_zero {l : List ℕ} (hne : l ≠ [])
    (hlast : l.getD (l.length - 1) 0 = 0) :
    (trimZeros l).length < l.length := by
  rw [trimZeros, trimZeros_step_eq, List.length_reverse]
  obtain ⟨init, last, hrev⟩ : ∃ init last, l.reverse = last :: init := by
    cases h : l.reverse with
    | nil => simp_all
    | cons a as => exact ⟨as, a, rfl⟩
  have hlast_eq : last = 0 := by
    have hl : l = init.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simpa using this
    rw [hl] at hlast
    simpa [List.getD_eq_getElem?_getD] using hlast
  rw [hrev, List.dropWhile_cons]
  simp only [hlast_eq, beq_self_eq_true, ite_true]
  have hlen : (init.dropWhile (· == 0)).length ≤ init.length :=
    List.IsSuffix.length_le (List.dropWhile_suffix _)
  have hrev_len : l.length = init.length + 1 := by
    have := congrArg List.length hrev
    simpa using this
  omega

/-- Convert a coefficient list into a polynomial over `ZMod p`. -/
noncomputable def listToPoly (p : ℕ) (l : List ℕ) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range l.length, C ((l.getD i 0 : ℕ) : ZMod p) * X ^ i

private theorem listToPoly_cons (p a : ℕ) (l : List ℕ) :
    listToPoly p (a :: l) = C (a : ZMod p) + X * listToPoly p l := by
  unfold listToPoly
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']
  ring

private theorem listToPoly_append_singleton_zero (p : ℕ) (l : List ℕ) :
    listToPoly p (l ++ [0]) = listToPoly p l := by
  unfold listToPoly
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  have hlast : (l ++ [0]).getD l.length 0 = 0 := by
    simp [List.getD_eq_getElem?_getD]
  rw [hlast]
  simp only [Nat.cast_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < l.length := Finset.mem_range.mp hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

private theorem listToPoly_trimZeros (p : ℕ) (l : List ℕ) :
    listToPoly p (trimZeros l) = listToPoly p l := by
  rw [trimZeros, trimZeros_step_eq]
  suffices h : ∀ m : List ℕ,
      listToPoly p (m.dropWhile (· == 0)).reverse = listToPoly p m.reverse by
    simpa using h l.reverse
  intro m
  induction m with
  | nil => simp
  | cons x xs ih =>
    cases hx : (x == 0)
    · simp [hx]
    · have hx0 : x = 0 := beq_iff_eq.mp hx
      subst hx0
      simp only [beq_self_eq_true, List.dropWhile_cons, ite_true, List.reverse_cons]
      rw [listToPoly_append_singleton_zero, ih]

private theorem listToPoly_eq_sum_range {p n : ℕ} (l : List ℕ) (hlen : l.length ≤ n) :
    listToPoly p l = ∑ i ∈ Finset.range n, C ((l.getD i 0 : ℕ) : ZMod p) * X ^ i := by
  unfold listToPoly
  refine Finset.sum_subset (Finset.range_mono hlen) fun i _ hi2 => ?_
  have hge : l.length ≤ i := by
    simp only [Finset.mem_range, not_lt] at hi2
    exact hi2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hge]

private theorem coeff_listToPoly (p : ℕ) (l : List ℕ) (i : ℕ) :
    (listToPoly p l).coeff i = ((l.getD i 0 : ℕ) : ZMod p) := by
  unfold listToPoly
  change (Polynomial.lcoeff (ZMod p) i)
    (∑ i ∈ Finset.range l.length, C ((l.getD i 0 : ℕ) : ZMod p) * X ^ i) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i < l.length
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji.symm]
    · intro hni
      exact (hni (Finset.mem_range.mpr hi)).elim
  · rw [Finset.sum_eq_zero]
    · have hle : l.length ≤ i := Nat.le_of_not_lt hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hle]
    · intro j hj
      have hne : j ≠ i := by
        have := Finset.mem_range.mp hj
        omega
      simp [hne.symm]

private theorem listToPoly_normalize (p : ℕ) (l : List ℕ) :
    listToPoly p (polyNormalize p l) = listToPoly p l := by
  rw [polyNormalize, listToPoly_trimZeros]
  unfold listToPoly
  simp only [List.length_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < l.length := Finset.mem_range.mp hi
  simp [List.getD_eq_getElem?_getD, hi', ZMod.natCast_mod]

private theorem listToPoly_addMod (p : ℕ) (a b : List ℕ) :
    listToPoly p (polyAddMod p a b) = listToPoly p a + listToPoly p b := by
  rw [polyAddMod, listToPoly_trimZeros]
  set m := max a.length b.length
  rw [listToPoly_eq_sum_range a (le_max_left _ _),
    listToPoly_eq_sum_range b (le_max_right _ _)]
  rw [← Finset.sum_add_distrib]
  unfold listToPoly
  rw [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m := Finset.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
    Option.map_some, Option.getD_some, ZMod.natCast_mod, Nat.cast_add, map_add]
  ring

private theorem listToPoly_subMod (p : ℕ) (hp0 : p ≠ 0) (a b : List ℕ) :
    listToPoly p (polySubMod p a b) = listToPoly p a - listToPoly p b := by
  rw [polySubMod, listToPoly_trimZeros]
  set m := max a.length b.length
  rw [listToPoly_eq_sum_range a (le_max_left _ _),
    listToPoly_eq_sum_range b (le_max_right _ _)]
  rw [← Finset.sum_sub_distrib]
  unfold listToPoly
  rw [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < m := Finset.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
    Option.map_some, Option.getD_some, ZMod.natCast_mod]
  have hle : (b[i]?.getD 0) % p ≤ (a[i]?.getD 0) % p + p :=
    (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le.trans (Nat.le_add_left _ _)
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod]
  simp only [ZMod.natCast_self, add_zero, map_sub]
  ring

private theorem listToPoly_scaleMod (p c : ℕ) (a : List ℕ) :
    listToPoly p (polyScaleMod p c a) = C (c : ZMod p) * listToPoly p a := by
  rw [polyScaleMod, listToPoly_trimZeros]
  unfold listToPoly
  rw [List.length_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < a.length := Finset.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
    Option.map_some, Option.getD_some, ZMod.natCast_mod, Nat.cast_mul, map_mul]
  ring

private theorem listToPoly_mulMod (p : ℕ) (a b : List ℕ) :
    listToPoly p (polyMulMod p a b) = listToPoly p a * listToPoly p b := by
  rw [polyMulMod, listToPoly_trimZeros]
  ext k
  rw [coeff_listToPoly, coeff_mul]
  by_cases hk : k < a.length + b.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some, ZMod.natCast_mod]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∀ n : ℕ, ∀ f : ℕ → ℕ,
        (List.map f (List.range n)).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [List.range_succ, List.map_append, List.sum_append, ihn, Finset.sum_range_succ,
          List.map_singleton, List.sum_singleton]
    rw [hsum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [coeff_listToPoly, Nat.cast_mul]
  · have hge : a.length + b.length ≤ k := Nat.le_of_not_lt hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (by simp [hge])]
    simp only [Option.getD_none, Nat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases le_or_gt a.length x.1 with h1 | h1
    · have hc : (listToPoly p a).coeff x.1 = 0 := by
        rw [coeff_listToPoly]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h1]
      simp [hc]
    · have h2 : b.length ≤ x.2 := by omega
      have hc : (listToPoly p b).coeff x.2 = 0 := by
        rw [coeff_listToPoly]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr h2]
      simp [hc]

private theorem listToPoly_cyclotomicList (p n : ℕ) (hn : 0 < n) :
    listToPoly p (cyclotomicList n) = (X : (ZMod p)[X]) ^ n + 1 := by
  have hn0 : n ≠ 0 := hn.ne'
  simp only [cyclotomicList, hn0, ite_false]
  ext k
  rw [coeff_listToPoly, coeff_add, coeff_X_pow, coeff_one]
  have hlen : (1 :: (List.replicate (n - 1) 0 ++ [1])).length = n + 1 := by
    simp [Nat.sub_add_cancel hn]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [List.getD_eq_getElem?_getD, hn0.symm]
  · rcases eq_or_ne k n with hkn_eq | hkn
    · rw [hkn_eq]
      have hget : (1 :: (List.replicate (n - 1) 0 ++ [1]))[n]? = some 1 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hm1 : m = n - 1 := by omega
        conv_lhs => rhs; rw [hm]
        rw [List.getElem?_cons_succ, hm1]
        have hlen1 : (List.replicate (n - 1) 0).length = n - 1 := List.length_replicate
        rw [List.getElem?_append_right hlen1.le, hlen1, Nat.sub_self]
        rfl
      simp [List.getD_eq_getElem?_getD, hget, hn0]
    · rcases lt_or_gt_of_ne hkn with hlt | hgt
      · have hget : (1 :: (List.replicate (n - 1) 0 ++ [1]))[k]? = some 0 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          rw [List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
          simp [(by omega : m < n - 1)]
        simp [List.getD_eq_getElem?_getD, hget, hkn, hk0]
      · have hle : (1 :: (List.replicate (n - 1) 0 ++ [1])).length ≤ k := by omega
        have hnone : (1 :: (List.replicate (n - 1) 0 ++ [1]))[k]? = none :=
          List.getElem?_eq_none_iff.mpr hle
        simp [List.getD_eq_getElem?_getD, hnone, hkn, hk0]

private theorem natDegree_listToPoly_le {p : ℕ} (l : List ℕ) :
    (listToPoly p l).natDegree ≤ l.length - 1 := by
  by_cases hl : l = []
  · subst hl; simp [listToPoly]
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    have hge : l.length ≤ k := by omega
    rw [coeff_listToPoly]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr hge]

private theorem natDegree_listToPoly_eq {p : ℕ} {l : List ℕ} (hne : l ≠ [])
    (hlt : ∀ x ∈ l, x < p) (hlast : l.getD (l.length - 1) 0 ≠ 0) :
    (listToPoly p l).natDegree = l.length - 1 := by
  refine le_antisymm (natDegree_listToPoly_le l) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_listToPoly]
  have hmem : l.getD (l.length - 1) 0 ∈ l := by
    have hpos : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]
  have hltp : l.getD (l.length - 1) 0 < p := hlt _ hmem
  intro h0
  have hdvd : p ∣ l.getD (l.length - 1) 0 := (ZMod.natCast_eq_zero_iff _ _).mp h0
  exact hlast (Nat.eq_zero_of_dvd_of_lt hdvd hltp)

private theorem dropWhile_idem {α : Type*} (pred : α → Bool) (xs : List α) :
    (xs.dropWhile pred).dropWhile pred = xs.dropWhile pred := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : pred x
    · simp [hx]
    · simp only [List.dropWhile_cons, hx, ite_true, ih]

private theorem trimZeros_idem (l : List ℕ) : trimZeros (trimZeros l) = trimZeros l := by
  have hstep : ∀ m : List ℕ, trimZeros m = (m.reverse.dropWhile (· == 0)).reverse := by
    intro m; rw [trimZeros, trimZeros_step_eq]
  rw [hstep, hstep, List.reverse_reverse, dropWhile_idem]

private theorem polyDivStep_invariant {p n : ℕ} [Fact p.Prime] {b' : List ℕ}
    (hb_ne : b' ≠ []) (hb_lt : ∀ x ∈ b', x < p)
    (hb_last : b'.getD (b'.length - 1) 0 ≠ 0) (_hb_len : b'.length ≤ n + 1)
    (aP : (ZMod p)[X]) (q r : List ℕ)
    (hq_len : q.length ≤ n + 1) (hr_len : r.length ≤ n + 1)
    (hq_lt : ∀ x ∈ q, x < p) (hr_lt : ∀ x ∈ r, x < p)
    (hq_trim : trimZeros q = q)
    (hinv : listToPoly p q * listToPoly p b' + listToPoly p r = aP) :
    let nxt := polyDivStep p n b' (BinaryGcd.modInv (b'.getD (b'.length - 1) 0) p) (q, r)
    nxt.1.length ≤ n + 1 ∧ nxt.2.length ≤ n + 1 ∧
      (∀ x ∈ nxt.1, x < p) ∧ (∀ x ∈ nxt.2, x < p) ∧
      trimZeros nxt.1 = nxt.1 ∧ trimZeros nxt.2 = nxt.2 ∧
      listToPoly p nxt.1 * listToPoly p b' + listToPoly p nxt.2 = aP ∧
      (b'.length ≤ (trimZeros r).length → nxt.2.length < (trimZeros r).length) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp0 : p ≠ 0 := hp_pos.ne'
  have hp_not_le : ¬ p ≤ 1 := Nat.not_le.mpr (Fact.out : p.Prime).one_lt
  dsimp only [polyDivStep]
  set r' := trimZeros r
  have hr'_len : r'.length ≤ n + 1 := (trimZeros_length_le r).trans hr_len
  have hr'_lt : ∀ x ∈ r', x < p := fun x hx => hr_lt x (mem_trimZeros hx)
  have hb_empty : b'.isEmpty = false := List.isEmpty_eq_false_iff.mpr hb_ne
  have hnot_n : ¬ n + 1 < r'.length := Nat.not_lt.mpr hr'_len
  have hcond : (p ≤ 1 || b'.isEmpty || r'.length < b'.length || n + 1 < r'.length) =
      decide (r'.length < b'.length) := by
    simp [hp_not_le, hb_empty, hnot_n]
  rw [hcond]
  by_cases hlt : r'.length < b'.length
  · simp only [hlt, decide_true, ite_true]
    refine ⟨hq_len, hr'_len, hq_lt, hr'_lt, hq_trim, trimZeros_idem r, ?_, fun hle => by omega⟩
    rwa [listToPoly_trimZeros]
  · simp only [hlt, decide_false, Bool.false_eq_true, ite_false]
    have hle_len : b'.length ≤ r'.length := Nat.le_of_not_lt hlt
    have hr'_ne : r' ≠ [] := by
      intro h
      rw [h, List.length_nil] at hle_len
      have hb_pos := List.length_pos_of_ne_nil hb_ne
      omega
    set shift := r'.length - b'.length
    set lcB := b'.getD (b'.length - 1) 0
    set lcR := r'.getD (r'.length - 1) 0
    set invLc := BinaryGcd.modInv lcB p
    set c := (lcR * invLc) % p
    set termQ := List.replicate shift 0 ++ [c]
    set termB := List.replicate shift 0 ++ b'.map (fun x => (c * x) % p)
    set q' := (polyAddMod p q termQ).take (n + 1)
    set r'' := (polySubMod p r' termB).take (n + 1)
    have hq_add_len : (polyAddMod p q termQ).length ≤ n + 1 := by
      refine (trimZeros_length_le _).trans ?_
      simp only [List.length_map, List.length_range, termQ, List.length_append,
        List.length_replicate, List.length_singleton]
      have hb_pos := List.length_pos_of_ne_nil hb_ne
      exact max_le hq_len (by omega)
    have hr_sub_raw_len : ((List.range (max r'.length termB.length)).map fun i =>
        (r'.getD i 0 % p + p - termB.getD i 0 % p) % p).length = r'.length := by
      simp only [List.length_map, List.length_range, termB, List.length_append,
        List.length_replicate]
      have : shift + b'.length = r'.length := by omega
      rw [this, max_self]
    have hr_sub_len : (polySubMod p r' termB).length ≤ r'.length := by
      rw [polySubMod]
      exact (trimZeros_length_le _).trans (by rw [hr_sub_raw_len])
    have htake_q : q' = polyAddMod p q termQ := List.take_of_length_le hq_add_len
    have htake_r : r'' = polySubMod p r' termB :=
      List.take_of_length_le (hr_sub_len.trans hr'_len)
    have hq'_trim : trimZeros q' = q' := by
      rw [htake_q, polyAddMod, trimZeros_idem]
    have hr''_trim : trimZeros r'' = r'' := by
      rw [htake_r, polySubMod, trimZeros_idem]
    have hq'_lt : ∀ x ∈ q', x < p := by
      rw [htake_q, polyAddMod]
      intro x hx
      have hx' := mem_trimZeros hx
      simp only [List.mem_map, List.mem_range] at hx'
      rcases hx' with ⟨i, _, rfl⟩
      exact Nat.mod_lt _ hp_pos
    have hr''_lt : ∀ x ∈ r'', x < p := by
      rw [htake_r, polySubMod]
      intro x hx
      have hx' := mem_trimZeros hx
      simp only [List.mem_map, List.mem_range] at hx'
      rcases hx' with ⟨i, _, rfl⟩
      exact Nat.mod_lt _ hp_pos
    have htermB_eq : listToPoly p termB = listToPoly p termQ * listToPoly p b' := by
      have hrep : ∀ (k : ℕ) (ys : List ℕ),
          listToPoly p (List.replicate k 0 ++ ys) = X ^ k * listToPoly p ys := by
        intro k ys
        induction k with
        | zero => simp
        | succ k' ihk =>
          rw [List.replicate_succ, List.cons_append, listToPoly_cons, ihk, pow_succ']
          simp [mul_assoc]
      rw [show termQ = List.replicate shift 0 ++ [c] from rfl,
        show termB = List.replicate shift 0 ++ b'.map (fun x => (c * x) % p) from rfl,
        hrep, hrep]
      have h1 : listToPoly p [c] = C (c : ZMod p) := by
        rw [listToPoly_cons]; simp [listToPoly]
      have h2 : listToPoly p (b'.map fun x => (c * x) % p) = C (c : ZMod p) * listToPoly p b' := by
        simpa [polyScaleMod, listToPoly_trimZeros] using listToPoly_scaleMod p c b'
      rw [h1, h2]
      ring
    have hinv' : listToPoly p q' * listToPoly p b' + listToPoly p r'' = aP := by
      rw [htake_q, htake_r, listToPoly_addMod, listToPoly_subMod p hp0, htermB_eq,
        listToPoly_trimZeros p r]
      linear_combination hinv
    have hr''_lt_len : r''.length < r'.length := by
      rw [htake_r, polySubMod]
      set raw := (List.range (max r'.length termB.length)).map fun i =>
        (r'.getD i 0 % p + p - termB.getD i 0 % p) % p
      have hraw_len : raw.length = r'.length := hr_sub_raw_len
      have hraw_ne : raw ≠ [] := by
        intro h; rw [h] at hraw_len; exact hr'_ne (List.eq_nil_of_length_eq_zero hraw_len.symm)
      have hlast_zero : raw.getD (raw.length - 1) 0 = 0 := by
        have hpos_r : r'.length - 1 < max r'.length termB.length := by
          have := List.length_pos_of_ne_nil hr'_ne
          exact Nat.lt_of_lt_of_le (Nat.sub_lt this one_pos) (le_max_left _ _)
        rw [hraw_len]
        have hget_raw : raw.getD (r'.length - 1) 0 =
            (r'.getD (r'.length - 1) 0 % p + p - termB.getD (r'.length - 1) 0 % p) % p := by
          simp [raw, List.getD_eq_getElem?_getD, hpos_r]
        rw [hget_raw]
        have hlcB_lt : lcB < p := by
          have hb_pos : b'.length - 1 < b'.length :=
            Nat.sub_lt (List.length_pos_of_ne_nil hb_ne) one_pos
          exact hb_lt _
            (by simp [lcB, List.getD_eq_getElem?_getD, hb_pos])
        have hcop : Nat.Coprime lcB p :=
          ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd =>
            hb_last (Nat.eq_zero_of_dvd_of_lt hdvd hlcB_lt)).symm
        have hinv_eq : ((lcB : ZMod p) * (invLc : ZMod p)) = 1 := by
          have hm := BinaryGcd.mul_modInv_modEq_one hp_pos hcop
          simpa [Nat.cast_mul, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
        have hget_termB : termB.getD (r'.length - 1) 0 = (c * lcB) % p := by
          have hb_pos : 0 < b'.length := List.length_pos_of_ne_nil hb_ne
          have idx_eq : r'.length - 1 = shift + (b'.length - 1) := by omega
          rw [idx_eq]
          simp only [termB, List.getD_eq_getElem?_getD, List.getElem?_append_right
            (by simp : (List.replicate shift 0).length ≤ shift + (b'.length - 1)),
            List.length_replicate, Nat.add_sub_cancel_left, List.getElem?_map,
            List.getElem?_eq_getElem (Nat.sub_lt hb_pos one_pos), Option.map_some, Option.getD_some]
          simp [lcB, List.getD_eq_getElem?_getD, Nat.sub_lt hb_pos one_pos]
        have hcast0 : (((r'.getD (r'.length - 1) 0 % p + p -
            termB.getD (r'.length - 1) 0 % p) % p : ℕ) : ZMod p) = 0 := by
          have hle_sub : termB.getD (r'.length - 1) 0 % p ≤ r'.getD (r'.length - 1) 0 % p + p :=
            (Nat.mod_lt _ hp_pos).le.trans (Nat.le_add_left _ _)
          rw [ZMod.natCast_mod, Nat.cast_sub hle_sub, Nat.cast_add, ZMod.natCast_mod,
            ZMod.natCast_mod, ZMod.natCast_self, add_zero, hget_termB, ZMod.natCast_mod,
            Nat.cast_mul, show c = (lcR * invLc) % p from rfl, ZMod.natCast_mod, Nat.cast_mul]
          calc (lcR : ZMod p) - (lcR : ZMod p) * (invLc : ZMod p) * (lcB : ZMod p)
              = (lcR : ZMod p) * (1 - ((lcB : ZMod p) * (invLc : ZMod p))) := by ring
            _ = (lcR : ZMod p) * (1 - 1) := by rw [hinv_eq]
            _ = 0 := by ring
        exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hcast0)
          (Nat.mod_lt _ hp_pos)
      exact (trimZeros_length_lt_of_last_zero hraw_ne hlast_zero).trans_eq hraw_len
    exact ⟨htake_q.symm ▸ hq_add_len, htake_r.symm ▸ (hr_sub_len.trans hr'_len), hq'_lt, hr''_lt,
      hq'_trim, hr''_trim, hinv', fun _ => hr''_lt_len⟩

private theorem polyDivRem_spec {p n : ℕ} [Fact p.Prime] {a b : List ℕ}
    (ha_len : a.length ≤ n + 1) (hb_ne : (polyNormalize p b) ≠ [])
    (hb_len : (polyNormalize p b).length ≤ n + 1) :
    let qr := polyDivRem p n a b
    qr.1.length ≤ n + 1 ∧ qr.2.length ≤ n + 1 ∧
      (∀ x ∈ qr.1, x < p) ∧ (∀ x ∈ qr.2, x < p) ∧
      trimZeros qr.1 = qr.1 ∧ trimZeros qr.2 = qr.2 ∧
      listToPoly p qr.1 * listToPoly p b + listToPoly p qr.2 = listToPoly p a ∧
      (qr.2 = [] ∨ (listToPoly p qr.2).natDegree < (listToPoly p b).natDegree) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_not_le : ¬ p ≤ 1 := Nat.not_le.mpr (Fact.out : p.Prime).one_lt
  set b' := polyNormalize p b
  have hb'_lt : ∀ x ∈ b', x < p := by
    intro x hx
    have hx' := mem_trimZeros hx
    simp only [List.mem_map] at hx'
    rcases hx' with ⟨y, _, rfl⟩
    exact Nat.mod_lt _ hp_pos
  have hb'_last : b'.getD (b'.length - 1) 0 ≠ 0 := trimZeros_getLast_ne_zero hb_ne
  set a0 := (polyNormalize p a).take (n + 1)
  have ha0_len : a0.length ≤ n + 1 := (List.length_take_le _ _).trans (by simp)
  have ha0_eq : a0 = polyNormalize p a :=
    List.take_of_length_le ((trimZeros_length_le _).trans (by simp [ha_len]))
  have ha0_lt : ∀ x ∈ a0, x < p := by
    rw [ha0_eq, polyNormalize]
    intro x hx
    have hx' := mem_trimZeros hx
    simp only [List.mem_map] at hx'
    rcases hx' with ⟨y, _, rfl⟩
    exact Nat.mod_lt _ hp_pos
  have ha0_trim : trimZeros a0 = a0 := by rw [ha0_eq, polyNormalize, trimZeros_idem]
  have hinv0 : listToPoly p [] * listToPoly p b' + listToPoly p a0 = listToPoly p a := by
    have h0 : listToPoly p [] = 0 := by simp [listToPoly]
    rw [h0, zero_mul, zero_add, ha0_eq, listToPoly_normalize]
  set f := polyDivStep p n b' (BinaryGcd.modInv (b'.getD (b'.length - 1) 0) p)
  have hinit_eq : polyDivInit p n a = ([], a0) := by simp [polyDivInit, hp_not_le, a0]
  have hloop : ∀ k : ℕ,
      (f^[k] ([], a0)).1.length ≤ n + 1 ∧
      (f^[k] ([], a0)).2.length ≤ n + 1 ∧
      (∀ x ∈ (f^[k] ([], a0)).1, x < p) ∧
      (∀ x ∈ (f^[k] ([], a0)).2, x < p) ∧
      trimZeros (f^[k] ([], a0)).1 = (f^[k] ([], a0)).1 ∧
      trimZeros (f^[k] ([], a0)).2 = (f^[k] ([], a0)).2 ∧
      listToPoly p (f^[k] ([], a0)).1 * listToPoly p b' +
        listToPoly p (f^[k] ([], a0)).2 = listToPoly p a ∧
      (b'.length ≤ (trimZeros (f^[k] ([], a0)).2).length →
        (f^[k] ([], a0)).2.length + k ≤ n + 1) := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simp, ha0_len, by simp, ha0_lt, by simp [trimZeros], ha0_trim, hinv0,
        fun _ => by simpa using ha0_len⟩
    | succ k ih =>
      rcases ih with ⟨hqk, hrk, hqlt, hrlt, hqt, _, hinvk, hdrop⟩
      have hstep_eq : f^[k + 1] ([], a0) = f (f^[k] ([], a0)) :=
        Function.iterate_succ_apply' f k ([], a0)
      have hstep := polyDivStep_invariant hb_ne hb'_lt hb'_last hb_len (listToPoly p a)
        (f^[k] ([], a0)).1 (f^[k] ([], a0)).2 hqk hrk hqlt hrlt hqt hinvk
      rcases hstep with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hstep_eq]
      refine ⟨h1, h2, h3, h4, h5, h6, h7, fun hlen => ?_⟩
      have hge_k : b'.length ≤ (trimZeros (f^[k] ([], a0)).2).length := by
        have hlen1 := trimZeros_length_le (f (f^[k] ([], a0))).2
        have hdrop_k : (f (f^[k] ([], a0))).2.length ≤ (trimZeros (f^[k] ([], a0)).2).length := by
          by_cases hlt : (trimZeros (f^[k] ([], a0)).2).length < b'.length
          · have hstay : (f (f^[k] ([], a0))).2 = trimZeros (f^[k] ([], a0)).2 := by
              dsimp only [f, polyDivStep]
              have hnot_n : ¬ n + 1 < (trimZeros (f^[k] ([], a0)).2).length :=
                Nat.not_lt.mpr ((trimZeros_length_le _).trans hrk)
              have hbe : b'.isEmpty = false := List.isEmpty_eq_false_iff.mpr hb_ne
              have hcond : (p ≤ 1 || b'.isEmpty ||
                  (trimZeros (f^[k] ([], a0)).2).length < b'.length ||
                  n + 1 < (trimZeros (f^[k] ([], a0)).2).length) = true := by
                simp [hp_not_le, hbe, hnot_n, hlt]
              rw [hcond]
              simp
            rw [hstay]
          · exact (h8 (Nat.le_of_not_lt hlt)).le
        exact hlen.trans (hlen1.trans hdrop_k)
      have hlt_step : (f (f^[k] ([], a0))).2.length < (trimZeros (f^[k] ([], a0)).2).length :=
        h8 hge_k
      have hle_k := hdrop hge_k
      have htrim := trimZeros_length_le (f^[k] ([], a0)).2
      omega
  rcases hloop (n + 1) with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hdiv_eq : polyDivRem p n a b = f^[n + 1] ([], a0) := by
    simp only [polyDivRem, hinit_eq]
    rfl
  rw [hdiv_eq]
  have hlt_r : (f^[n + 1] ([], a0)).2.length < b'.length := by
    by_contra hge
    have hge' : b'.length ≤ (trimZeros (f^[n + 1] ([], a0)).2).length := by
      rw [h6]; exact Nat.le_of_not_lt hge
    have hle := h8 hge'
    have hpos : 0 < b'.length := List.length_pos_of_ne_nil hb_ne
    omega
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · simpa [b', listToPoly_normalize] using h7
  · by_cases hr0 : (f^[n + 1] ([], a0)).2 = []
    · exact Or.inl hr0
    · right
      have hr_pos : 0 < (f^[n + 1] ([], a0)).2.length := List.length_pos_of_ne_nil hr0
      have hdeg_r : (listToPoly p (f^[n + 1] ([], a0)).2).natDegree ≤
          (f^[n + 1] ([], a0)).2.length - 1 := natDegree_listToPoly_le _
      have hdeg_b : (listToPoly p b).natDegree = b'.length - 1 := by
        rw [← listToPoly_normalize p b]
        exact natDegree_listToPoly_eq hb_ne hb'_lt hb'_last
      omega

private theorem listToPoly_ne_zero_of_trimmed {p : ℕ} [Fact p.Prime] {l : List ℕ}
    (hlt : ∀ x ∈ l, x < p) (htrim : trimZeros l = l) :
    l ≠ [] → listToPoly p l ≠ 0 ∧ (listToPoly p l).natDegree = l.length - 1 := by
  intro hne
  have hne' : trimZeros l ≠ [] := by rw [htrim]; exact hne
  have hlast : l.getD (l.length - 1) 0 ≠ 0 := by
    simpa [htrim] using trimZeros_getLast_ne_zero hne'
  have hdeg : (listToPoly p l).natDegree = l.length - 1 :=
    natDegree_listToPoly_eq hne hlt hlast
  have hne0 : listToPoly p l ≠ 0 := by
    intro hz
    have hpos : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) one_pos
    have hmem : l.getD (l.length - 1) 0 ∈ l := by
      simp [List.getD_eq_getElem?_getD, hpos]
    have hc := congrArg (fun f : (ZMod p)[X] => f.coeff (l.length - 1)) hz
    rw [coeff_listToPoly, coeff_zero, ZMod.natCast_eq_zero_iff] at hc
    exact hlast (Nat.eq_zero_of_dvd_of_lt hc (hlt _ hmem))
  exact ⟨hne0, hdeg⟩

private structure EeaStateInv (p n k : ℕ) (P₀ P₁ : (ZMod p)[X])
    (st : (List ℕ × List ℕ) × (List ℕ × List ℕ)) : Prop where
  len_r0 : st.1.1.length ≤ n + 1
  len_r1 : st.1.2.length ≤ n + 1
  len_t0 : st.2.1.length ≤ n + 1
  len_t1 : st.2.2.length ≤ n + 1
  trim_r0 : trimZeros st.1.1 = st.1.1
  trim_r1 : trimZeros st.1.2 = st.1.2
  trim_t0 : trimZeros st.2.1 = st.2.1
  trim_t1 : trimZeros st.2.2 = st.2.2
  lt_r0 : ∀ x ∈ st.1.1, x < p
  lt_r1 : ∀ x ∈ st.1.2, x < p
  lt_t0 : ∀ x ∈ st.2.1, x < p
  lt_t1 : ∀ x ∈ st.2.2, x < p
  r0_ne : st.1.1 ≠ []
  t1_ne : st.2.2 ≠ []
  deg_t0_le : (listToPoly p st.2.1).natDegree ≤ (listToPoly p st.2.2).natDegree
  deg_t1_r0_le : (listToPoly p st.2.2).natDegree + (listToPoly p st.1.1).natDegree ≤ n
  deg_r1_lt : st.1.2 ≠ [] → (listToPoly p st.1.2).natDegree < (listToPoly p st.1.1).natDegree
  deg_r0_step_le : st.1.2 ≠ [] → (listToPoly p st.1.1).natDegree + k ≤ n
  len_t0_of_r0_one : st.1.1.length = 1 → st.2.1.length ≤ n
  bezout0 : ∃ s₀ : (ZMod p)[X],
    s₀ * P₀ + listToPoly p st.2.1 * P₁ = listToPoly p st.1.1
  bezout1 : ∃ s₁ : (ZMod p)[X],
    s₁ * P₀ + listToPoly p st.2.2 * P₁ = listToPoly p st.1.2
  span0 : ∃ a' b' : (ZMod p)[X],
    listToPoly p st.1.1 * a' + listToPoly p st.1.2 * b' = P₀
  span1 : ∃ c' d' : (ZMod p)[X],
    listToPoly p st.1.1 * c' + listToPoly p st.1.2 * d' = P₁

private theorem polyEeaStep_invariant {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (a : List ℕ) :
    let P₀ : (ZMod p)[X] := X ^ n + 1
    let P₁ := listToPoly p (a.take n)
    ∀ k : ℕ, EeaStateInv p n k P₀ P₁ ((polyEeaStep p n)^[k] (eeaInit p n a)) := by
  intro P₀ P₁ k
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp_not_le : ¬ p ≤ 1 := Nat.not_le.mpr hp_gt1
  have hn0 : n ≠ 0 := hn.ne'
  have hP0_deg : P₀.natDegree = n := by
    have h1 : (1 : (ZMod p)[X]).natDegree < (X ^ n : (ZMod p)[X]).natDegree := by
      simpa using hn
    rw [show P₀ = X ^ n + 1 from rfl, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hP0_ne : P₀ ≠ 0 := by
    intro h
    have := congrArg natDegree h
    rw [hP0_deg, natDegree_zero] at this
    omega
  induction k with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq, eeaInit]
    have hcond0 : (p ≤ 1 || n = 0) = false := by simp [hp_not_le, hn0]
    simp only [hcond0, Bool.false_eq_true, ite_false]
    set r₀ := (polyNormalize p (cyclotomicList n)).take (n + 1)
    set r₁ := polyNormalize p (a.take n)
    have hcyc_len : (cyclotomicList n).length = n + 1 := by
      simp only [cyclotomicList, hn0, ite_false]
      simp [Nat.sub_add_cancel hn]
    have hr0_eq : r₀ = polyNormalize p (cyclotomicList n) :=
      List.take_of_length_le ((trimZeros_length_le _).trans (by simp [hcyc_len]))
    have hr0_len : r₀.length ≤ n + 1 := (List.length_take_le _ _).trans (by simp)
    have hr1_len : r₁.length ≤ n + 1 := by
      dsimp only [r₁, polyNormalize]
      exact (trimZeros_length_le _).trans (by simp)
    have hr0_lt : ∀ x ∈ r₀, x < p := by
      rw [hr0_eq, polyNormalize]
      intro x hx
      rcases List.mem_map.mp (mem_trimZeros hx) with ⟨y, _, rfl⟩
      exact Nat.mod_lt _ hp_pos
    have hr1_lt : ∀ x ∈ r₁, x < p := by
      intro x hx
      rcases List.mem_map.mp (mem_trimZeros hx) with ⟨y, _, rfl⟩
      exact Nat.mod_lt _ hp_pos
    have hr0_trim : trimZeros r₀ = r₀ := by rw [hr0_eq, polyNormalize, trimZeros_idem]
    have hr1_trim : trimZeros r₁ = r₁ := by dsimp only [r₁, polyNormalize]; exact trimZeros_idem _
    have hR0_eq : listToPoly p r₀ = P₀ := by
      rw [hr0_eq, listToPoly_normalize, listToPoly_cyclotomicList p n hn]
    have hR1_eq : listToPoly p r₁ = P₁ := by rw [listToPoly_normalize]
    have hr0_ne : r₀ ≠ [] := by
      intro h; rw [h, listToPoly] at hR0_eq; exact hP0_ne hR0_eq.symm
    have hR0_deg : (listToPoly p r₀).natDegree = n := by rw [hR0_eq, hP0_deg]
    have hr0_len_eq : r₀.length = n + 1 := by
      have hne_deg := (listToPoly_ne_zero_of_trimmed hr0_lt hr0_trim hr0_ne).2
      have hlen_pos : 0 < r₀.length := List.length_pos_of_ne_nil hr0_ne
      omega
    have ht1_eq : ([1 % p] : List ℕ) = [1] := by simp [Nat.mod_eq_of_lt hp_gt1]
    have ht1_trim : trimZeros [1 % p] = [1 % p] := by
      rw [ht1_eq]; simp [trimZeros]
    have ht1_poly : listToPoly p [1 % p] = 1 := by
      rw [ht1_eq, listToPoly_cons]; simp [listToPoly]
    have hp1_lt : 1 % p < p := Nat.mod_lt _ hp_pos
    refine ⟨hr0_len, hr1_len, by simp, by simp, hr0_trim, hr1_trim,
      by simp [trimZeros], ht1_trim, hr0_lt, hr1_lt, by simp, by simp [hp1_lt],
      hr0_ne, by simp, by simp [listToPoly], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht1_poly, natDegree_one, zero_add, hR0_deg]
    · intro hr1_ne
      rw [hR0_deg, hR1_eq]
      have h1 : P₁.natDegree ≤ (a.take n).length - 1 := natDegree_listToPoly_le _
      have h2 : (a.take n).length ≤ n := List.length_take_le _ _
      omega
    · intro _; rw [hR0_deg, add_zero]
    · intro _; simp
    · refine ⟨1, ?_⟩; rw [hR0_eq]; simp [listToPoly]
    · refine ⟨0, ?_⟩; simp [ht1_poly, hR1_eq]
    · refine ⟨1, 0, ?_⟩; simp [hR0_eq]
    · refine ⟨0, 1, ?_⟩; simp [hR1_eq]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set st := (polyEeaStep p n)^[k] (eeaInit p n a)
    set r₀ := st.1.1
    set r₁ := st.1.2
    set t₀ := st.2.1
    set t₁ := st.2.2
    dsimp only [polyEeaStep]
    have hnot_len : ¬ n + 1 < r₀.length ∧ ¬ n + 1 < r₁.length ∧
        ¬ n + 1 < t₀.length ∧ ¬ n + 1 < t₁.length :=
      ⟨Nat.not_lt.mpr ih.len_r0, Nat.not_lt.mpr ih.len_r1,
        Nat.not_lt.mpr ih.len_t0, Nat.not_lt.mpr ih.len_t1⟩
    by_cases hr1_emp : r₁ = []
    · have hcond : (p ≤ 1 || r₁.isEmpty || n + 1 < r₀.length || n + 1 < r₁.length ||
          n + 1 < t₀.length || n + 1 < t₁.length) = true := by
        simp [hr1_emp]
      dsimp only [r₀, r₁, t₀, t₁] at hcond
      rw [hcond]
      simp only [ite_true]
      refine ⟨ih.len_r0, ih.len_r1, ih.len_t0, ih.len_t1, ih.trim_r0, ih.trim_r1,
        ih.trim_t0, ih.trim_t1, ih.lt_r0, ih.lt_r1, ih.lt_t0, ih.lt_t1, ih.r0_ne,
        ih.t1_ne, ih.deg_t0_le, ih.deg_t1_r0_le, fun h => absurd hr1_emp h,
        fun h => absurd hr1_emp h, ih.len_t0_of_r0_one, ih.bezout0, ih.bezout1,
        ih.span0, ih.span1⟩
    · have hr1_isEmpty : r₁.isEmpty = false := List.isEmpty_eq_false_iff.mpr hr1_emp
      have hcond : (p ≤ 1 || r₁.isEmpty || n + 1 < r₀.length || n + 1 < r₁.length ||
          n + 1 < t₀.length || n + 1 < t₁.length) = false := by
        simp [hp_not_le, hr1_isEmpty, hnot_len.1, hnot_len.2.1, hnot_len.2.2.1, hnot_len.2.2.2]
      dsimp only [r₀, r₁, t₀, t₁] at hcond
      rw [hcond]
      simp only [Bool.false_eq_true, ite_false]
      have hr1_norm : polyNormalize p r₁ = r₁ := by
        have hmap : r₁.map (· % p) = r₁ :=
          (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (ih.lt_r1 x hx)).trans (List.map_id _)
        rw [polyNormalize, hmap, ih.trim_r1]
      have hdiv := polyDivRem_spec ih.len_r0 (by rwa [hr1_norm]) (by rw [hr1_norm]; exact ih.len_r1)
      rcases hdiv with ⟨hq_len, hr2_len, hq_lt, hr2_lt, hq_trim, hr2_trim, hdiv_eq, hrem_deg⟩
      set qr := polyDivRem p n r₀ r₁
      set Q := listToPoly p qr.1
      set R₀ := listToPoly p r₀
      set R₁ := listToPoly p r₁
      set R₂ := listToPoly p qr.2
      set T₀ := listToPoly p t₀
      set T₁ := listToPoly p t₁
      obtain ⟨hR0_ne, hR0_natdeg⟩ := listToPoly_ne_zero_of_trimmed ih.lt_r0 ih.trim_r0 ih.r0_ne
      obtain ⟨hR1_ne, hR1_natdeg⟩ := listToPoly_ne_zero_of_trimmed ih.lt_r1 ih.trim_r1 hr1_emp
      obtain ⟨hT1_ne, hT1_natdeg⟩ := listToPoly_ne_zero_of_trimmed ih.lt_t1 ih.trim_t1 ih.t1_ne
      change R₀.natDegree = r₀.length - 1 at hR0_natdeg
      change R₁.natDegree = r₁.length - 1 at hR1_natdeg
      change T₁.natDegree = t₁.length - 1 at hT1_natdeg
      have hdeg1_lt : R₁.natDegree < R₀.natDegree := ih.deg_r1_lt hr1_emp
      have hdeg0_step_le : R₀.natDegree + k ≤ n := ih.deg_r0_step_le hr1_emp
      have hdeg_t0_le : T₀.natDegree ≤ T₁.natDegree := ih.deg_t0_le
      have hdeg_t1_r0_le : T₁.natDegree + R₀.natDegree ≤ n := ih.deg_t1_r0_le
      have hQ_ne : Q ≠ 0 := by
        intro hq0
        have hdiv' : Q * R₁ + R₂ = R₀ := hdiv_eq
        rw [hq0, zero_mul, zero_add] at hdiv'
        rcases hrem_deg with hr2_nil | hr2_deg
        · dsimp only [R₂, R₀] at hdiv'
          rw [hr2_nil] at hdiv'
          simp only [listToPoly] at hdiv'
          exact hR0_ne hdiv'.symm
        · change R₂.natDegree < R₁.natDegree at hr2_deg
          rw [hdiv'] at hr2_deg
          omega
      have hR0_deg : R₀.natDegree = Q.natDegree + R₁.natDegree := by
        have hdiv' : Q * R₁ + R₂ = R₀ := hdiv_eq
        rw [← hdiv']
        rcases hrem_deg with hr2_nil | hr2_deg
        · have hR2_zero : R₂ = 0 := by
            dsimp only [R₂]; rw [hr2_nil]; simp [listToPoly]
          rw [hR2_zero, add_zero, natDegree_mul hQ_ne hR1_ne]
        · have hlt : R₂.natDegree < (Q * R₁).natDegree := by
            rw [natDegree_mul hQ_ne hR1_ne]
            change R₂.natDegree < R₁.natDegree at hr2_deg
            exact lt_of_lt_of_le hr2_deg (Nat.le_add_left _ _)
          rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_mul hQ_ne hR1_ne]
      have hQ_deg_pos : 1 ≤ Q.natDegree := by omega
      have hQT1_ne : Q * T₁ ≠ 0 := mul_ne_zero hQ_ne hT1_ne
      have hdeg_T0_lt : T₀.natDegree < (Q * T₁).natDegree := by
        rw [natDegree_mul hQ_ne hT1_ne]
        exact lt_of_le_of_lt hdeg_t0_le (Nat.lt_add_of_pos_left hQ_deg_pos)
      have hT_sub_ne : T₀ - Q * T₁ ≠ 0 := by
        intro h
        have h0 : (Q * T₁).natDegree = T₀.natDegree := by
          have := sub_eq_zero.mp h
          rw [← this]
        omega
      have hT_sub_deg : (T₀ - Q * T₁).natDegree = Q.natDegree + T₁.natDegree := by
        rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by simpa using hdeg_T0_lt),
          natDegree_neg, natDegree_mul hQ_ne hT1_ne]
      set tNextRaw := polySubMod p t₀ (polyMulMod p qr.1 t₁)
      have htNextRaw_lt : ∀ x ∈ tNextRaw, x < p := by
        intro x hx
        rcases List.mem_map.mp (mem_trimZeros hx) with ⟨i, _, rfl⟩
        exact Nat.mod_lt _ hp_pos
      have htNextRaw_trim : trimZeros tNextRaw = tNextRaw := by
        dsimp only [tNextRaw]; rw [polySubMod, trimZeros_idem]
      have htNextRaw_poly : listToPoly p tNextRaw = T₀ - Q * T₁ := by
        dsimp only [tNextRaw, T₀, Q, T₁]
        rw [listToPoly_subMod p hp_pos.ne', listToPoly_mulMod]
      have htNextRaw_ne : tNextRaw ≠ [] := by
        intro h
        rw [h, listToPoly] at htNextRaw_poly
        exact hT_sub_ne htNextRaw_poly.symm
      have htNextRaw_deg : tNextRaw.length - 1 = (T₀ - Q * T₁).natDegree := by
        rw [← htNextRaw_poly]
        exact (listToPoly_ne_zero_of_trimmed htNextRaw_lt htNextRaw_trim htNextRaw_ne).2.symm
      have htNext_len : tNextRaw.length ≤ n + 1 := by
        have htNext_pos : 0 < tNextRaw.length := List.length_pos_of_ne_nil htNextRaw_ne
        omega
      have htNext_eq : tNextRaw.take (n + 1) = tNextRaw := List.take_of_length_le htNext_len
      have hlen_t0' : r₁.length = 1 → t₁.length ≤ n := by
        intro hr1_one
        have ht1_pos : 0 < t₁.length := List.length_pos_of_ne_nil ih.t1_ne
        omega
      obtain ⟨s₀, hs₀⟩ := ih.bezout0
      obtain ⟨s₁, hs₁⟩ := ih.bezout1
      obtain ⟨a', b', hab'⟩ := ih.span0
      obtain ⟨c', d', hcd'⟩ := ih.span1
      change s₀ * P₀ + T₀ * P₁ = R₀ at hs₀
      change s₁ * P₀ + T₁ * P₁ = R₁ at hs₁
      change R₀ * a' + R₁ * b' = P₀ at hab'
      change R₀ * c' + R₁ * d' = P₁ at hcd'
      refine ⟨ih.len_r1, hr2_len, ih.len_t1, by rw [htNext_eq]; exact htNext_len,
        ih.trim_r1, hr2_trim, ih.trim_t1, by rw [htNext_eq]; exact htNextRaw_trim,
        ih.lt_r1, hr2_lt, ih.lt_t1, by rw [htNext_eq]; exact htNextRaw_lt,
        hr1_emp, by rw [htNext_eq]; exact htNextRaw_ne, ?_, ?_, ?_, ?_, hlen_t0', ?_, ?_, ?_, ?_⟩
      · change T₁.natDegree ≤ (listToPoly p (tNextRaw.take (n + 1))).natDegree
        rw [htNext_eq, htNextRaw_poly, hT_sub_deg]
        omega
      · change (listToPoly p (tNextRaw.take (n + 1))).natDegree + R₁.natDegree ≤ n
        rw [htNext_eq, htNextRaw_poly, hT_sub_deg]
        omega
      · intro hr2_ne
        rcases hrem_deg with hnil | hlt
        · exact absurd hnil hr2_ne
        · exact hlt
      · intro _
        change R₁.natDegree + (k + 1) ≤ n
        omega
      · exact ⟨s₁, hs₁⟩
      · refine ⟨s₀ - Q * s₁, ?_⟩
        change (s₀ - Q * s₁) * P₀ + listToPoly p (tNextRaw.take (n + 1)) * P₁ = R₂
        rw [htNext_eq, htNextRaw_poly]
        have hlin : (s₀ - Q * s₁) * P₀ + (T₀ - Q * T₁) * P₁ =
            (s₀ * P₀ + T₀ * P₁) - Q * (s₁ * P₀ + T₁ * P₁) := by ring
        rw [hlin, hs₀, hs₁]
        have hdiv' : Q * R₁ + R₂ = R₀ := hdiv_eq
        linear_combination -hdiv'
      · refine ⟨Q * a' + b', a', ?_⟩
        change R₁ * (Q * a' + b') + R₂ * a' = P₀
        calc R₁ * (Q * a' + b') + R₂ * a'
            = (Q * R₁ + R₂) * a' + R₁ * b' := by ring
          _ = R₀ * a' + R₁ * b' := by rw [hdiv_eq]
          _ = P₀ := hab'
      · refine ⟨Q * c' + d', c', ?_⟩
        change R₁ * (Q * c' + d') + R₂ * c' = P₁
        calc R₁ * (Q * c' + d') + R₂ * c'
            = (Q * R₁ + R₂) * c' + R₁ * d' := by ring
          _ = R₀ * c' + R₁ * d' := by rw [hdiv_eq]
          _ = P₁ := hcd'

private def evalX (p n : ℕ) : Negacyclic (ZMod p) n :=
  if n = 1 then -1 else Negacyclic.ofCoeffs fun i => if (i : ℕ) = 1 then 1 else 0

private theorem evalX_pow_coeffs {p n k : ℕ} (hk : k < n) :
    ((evalX p n ^ k).coeffs) = fun i : Fin n => if (i : ℕ) = k then 1 else 0 := by
  induction k with
  | zero =>
    ext i
    simp [Negacyclic.coeffs_one]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    have hn1 : n ≠ 1 := by omega
    have hX : evalX p n = Negacyclic.ofCoeffs fun i => if (i : ℕ) = 1 then 1 else 0 := by
      simp [evalX, hn1]
    rw [pow_succ']
    ext i
    rw [Negacyclic.coeffs_mul, ih hk_lt, hX]
    simp only [negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
    · simp only [ite_true, mul_one]
      by_cases h1 : k ≤ i.val
      · by_cases h2 : i.val - k = 1
        · have h3 : i.val = k + 1 := by omega
          simp [h3]
        · have h3 : i.val ≠ k + 1 := by omega
          simp [h1, h2, h3]
      · have h2 : n + i.val - k ≠ 1 := by omega
        have h3 : i.val ≠ k + 1 := by omega
        simp [h1, h2, h3]
    · intro j _ hj
      have hjv : j.val ≠ k := fun h => hj (Fin.ext h)
      simp [hjv]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

private theorem evalX_pow_n {p n : ℕ} (hn : 0 < n) : evalX p n ^ n = -1 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [evalX]
  · have hn_ge : 2 ≤ n := by omega
    have hn1_lt : n - 1 < n := by omega
    have hX : evalX p n = Negacyclic.ofCoeffs fun i => if (i : ℕ) = 1 then 1 else 0 := by
      simp [evalX, hn1]
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => arg 2; rw [heq]
    rw [pow_succ']
    ext i
    rw [Negacyclic.coeffs_mul, evalX_pow_coeffs hn1_lt, hX]
    simp only [Negacyclic.coeffs_neg, Negacyclic.coeffs_one,
      Pi.neg_apply, negacyclicMul, Matrix.mulVec, dotProduct, rotMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨n - 1, hn1_lt⟩]
    · simp only [ite_true, mul_one]
      by_cases h1 : n - 1 ≤ i.val
      · have hi_eq : i.val = n - 1 := by omega
        have h2 : i.val - (n - 1) ≠ 1 := by omega
        have h3 : i.val ≠ 0 := by omega
        simp [h1, h2, h3]
      · have hidx : n + i.val - (n - 1) = i.val + 1 := by omega
        by_cases h0 : i.val = 0
        · have hsub0 : n - 1 ≠ 0 := by omega
          have hsub1 : n - (n - 1) = 1 := by omega
          simp [h0, hsub0, hsub1]
        · simp [h1, hidx, h0]
    · intro j _ hj
      have hjv : j.val ≠ n - 1 := fun h => hj (Fin.ext h)
      simp [hjv]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

private noncomputable def toNeg (p n : ℕ) : (ZMod p)[X] →+* Negacyclic (ZMod p) n :=
  Polynomial.eval₂RingHom (algebraMap (ZMod p) (Negacyclic (ZMod p) n)) (evalX p n)

private theorem toNeg_X_pow_add_one {p n : ℕ} (hn : 0 < n) :
    toNeg p n (X ^ n + 1) = 0 := by
  simp only [toNeg, map_add, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
    map_one, evalX_pow_n hn, neg_add_cancel]

private theorem toNeg_listToPoly {p n : ℕ} (l : List ℕ) (hlen : l.length ≤ n) :
    (toNeg p n (listToPoly p l)).coeffs = fun i : Fin n => ((l.getD i.val 0 : ℕ) : ZMod p) := by
  rw [listToPoly_eq_sum_range l hlen]
  simp only [toNeg, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Negacyclic.coeffs_sum]
  ext j
  rw [Finset.sum_apply]
  have hterm : ∀ i ∈ Finset.range n,
      (algebraMap (ZMod p) (Negacyclic (ZMod p) n) ((l.getD i 0 : ℕ) : ZMod p) *
        evalX p n ^ i).coeffs j =
      if i = j.val then ((l.getD j.val 0 : ℕ) : ZMod p) else 0 := by
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hsmul : algebraMap (ZMod p) (Negacyclic (ZMod p) n) ((l.getD i 0 : ℕ) : ZMod p) *
        evalX p n ^ i = ((l.getD i 0 : ℕ) : ZMod p) • evalX p n ^ i :=
      (Algebra.smul_def _ _).symm
    rw [hsmul, Negacyclic.coeffs_smul, Pi.smul_apply, evalX_pow_coeffs hi_lt, smul_eq_mul]
    by_cases h1 : i = j.val
    · subst h1; simp
    · simp [h1, Ne.symm h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [j.isLt]

private theorem toNeg_polyResidues {p n : ℕ} [NeZero p] (x : Rp n p) :
    toNeg p n (listToPoly p (polyResidues x.coeffs)) = x := by
  ext j
  rw [toNeg_listToPoly _ (by simp [polyResidues])]
  simp [polyResidues, List.getD_eq_getElem?_getD]

private theorem dvd_of_toNeg_eq_zero {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {f : (ZMod p)[X]}
    (hf : toNeg p n f = 0) : (X ^ n + 1 : (ZMod p)[X]) ∣ f := by
  set P₀ : (ZMod p)[X] := X ^ n + 1
  have hmonic : P₀.Monic := by
    simpa [P₀] using Polynomial.monic_X_pow_add_C (1 : ZMod p) hn.ne'
  have hP0_deg : P₀.natDegree = n := by
    have h1 : (1 : (ZMod p)[X]).natDegree < (X ^ n : (ZMod p)[X]).natDegree := by simpa using hn
    rw [show P₀ = X ^ n + 1 from rfl, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hP0_ne_one : P₀ ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hP0_deg
    omega
  have hdiv := Polynomial.modByMonic_add_div f P₀
  set r := f %ₘ P₀
  have hr_deg : r.natDegree < n := by
    have hlt := Polynomial.natDegree_modByMonic_lt f hmonic hP0_ne_one
    rwa [hP0_deg] at hlt
  have hr_toNeg : toNeg p n r = 0 := by
    have hmapped := congrArg (toNeg p n) hdiv
    rw [map_add, map_mul, hf] at hmapped
    have hP0_toNeg : toNeg p n P₀ = 0 := toNeg_X_pow_add_one hn
    rw [hP0_toNeg, zero_mul, add_zero] at hmapped
    exact hmapped
  have hr_eq : r = ∑ i ∈ Finset.range n, C (r.coeff i) * X ^ i := by
    ext k
    change _ = (Polynomial.lcoeff (ZMod p) k) (∑ i ∈ Finset.range n, C (r.coeff i) * X ^ i)
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [coeff_C_mul, coeff_X_pow, hjk.symm]
      · intro hk'; exact (hk' (Finset.mem_range.mpr hk)).elim
    · rw [Finset.sum_eq_zero]
      · refine coeff_eq_zero_of_natDegree_lt (by omega)
      · intro j hj
        have hne : j ≠ k := by have := Finset.mem_range.mp hj; omega
        simp [coeff_C_mul, coeff_X_pow, hne.symm]
  have hr_coeffs : ∀ k < n, r.coeff k = 0 := by
    intro k hk
    have hsum : toNeg p n r = ∑ i ∈ Finset.range n, (r.coeff i) • evalX p n ^ i := by
      conv_lhs => rw [hr_eq]
      simp only [toNeg, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      refine Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).symm
    have hck := congrArg (fun g : Negacyclic (ZMod p) n => g.coeffs ⟨k, hk⟩) hsum
    rw [hr_toNeg, Negacyclic.coeffs_zero, Pi.zero_apply, Negacyclic.coeffs_sum,
      Finset.sum_apply] at hck
    have hterm : ∀ i ∈ Finset.range n,
        ((r.coeff i) • evalX p n ^ i).coeffs ⟨k, hk⟩ = if i = k then r.coeff k else 0 := by
      intro i hi
      rw [Negacyclic.coeffs_smul, Pi.smul_apply, evalX_pow_coeffs (Finset.mem_range.mp hi),
        smul_eq_mul]
      by_cases h1 : i = k
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hck
    simp [hk] at hck
    exact hck.symm
  have hr_zero : r = 0 := by
    ext k
    by_cases hk : k < n
    · exact hr_coeffs k hk
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hr_zero, zero_add] at hdiv
  exact ⟨f /ₘ P₀, hdiv.symm⟩

/-- Exact equivalence between polynomial-time EEA inversion `invModPList` and `invModP`
for any primes `2 < p < q` and `0 < n` (including returning `0` on non-units). -/
theorem invModPList_eq_polyResidues {p q n : ℕ} [Fact p.Prime] [NeZero q]
    (hp2 : 2 < p) (hpq : p < q) (hn : 0 < n) (a : Rq n q) :
    invModPList p n (polyResidues a.coeffs) =
      polyResidues (invModP (p := p) a).coeffs := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_not_le : ¬ p ≤ 1 := Nat.not_le.mpr (by omega)
  have hn0 : n ≠ 0 := hn.ne'
  set res := (polyEeaStep p n)^[n + 1] (eeaInit p n (polyResidues a.coeffs))
  have hinv := polyEeaStep_invariant (p := p) hn (polyResidues a.coeffs) (n + 1)
  have hr1_nil : res.1.2 = [] := by
    by_contra hne
    have := hinv.deg_r0_step_le hne
    omega
  have hr1_zero : listToPoly p res.1.2 = 0 := by rw [hr1_nil]; simp [listToPoly]
  have htake_a : (polyResidues a.coeffs).take n = polyResidues a.coeffs :=
    List.take_of_length_le (by simp [polyResidues])
  set x : Rp n p := reduceModP (p := p) a
  have hP1_eq : listToPoly p ((polyResidues a.coeffs).take n) =
      listToPoly p (polyResidues x.coeffs) := by
    rw [htake_a]
    unfold listToPoly
    simp only [polyResidues, List.length_ofFn]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    simp [x, reduceModP_coeffs, List.getD_eq_getElem?_getD, hi']
  have hinvModP_eq : polyResidues (invModP (p := p) a).coeffs =
      polyResidues (Ring.inverse x).coeffs := by
    apply List.ext_getElem
    · simp [polyResidues]
    · intro i hi1 _
      have hi : i < n := by simpa [polyResidues] using hi1
      simp only [polyResidues, List.getElem_ofFn, invModP_eq, embedMsg_coeffs]
      have hval : ((Ring.inverse x).coeffs ⟨i, hi⟩).val < q :=
        lt_trans (ZMod.val_lt _) hpq
      rw [ZMod.val_natCast_of_lt hval]
  rw [hinvModP_eq]
  unfold invModPList
  have hcond_top : (p ≤ 1 || n = 0) = false := by simp [hp_not_le, hn0]
  simp only [hcond_top, Bool.false_eq_true, ite_false]
  change (let g := trimZeros res.1.1; if g.length = 1 then
      padCoeffs n (polyScaleMod p (BinaryGcd.modInv (g.getD 0 0) p) res.2.1)
    else List.replicate n 0) = polyResidues (Ring.inverse x).coeffs
  rw [hinv.trim_r0]
  set g := res.1.1
  by_cases hg1 : g.length = 1
  · simp only [hg1, ite_true]
    set c₀ := g.getD 0 0
    have hc₀_mem : c₀ ∈ g := by
      have hg_pos : 0 < g.length := by omega
      simp [c₀, List.getD_eq_getElem?_getD, hg_pos]
    have hc₀_lt : c₀ < p := hinv.lt_r0 _ hc₀_mem
    have hc₀_ne : c₀ ≠ 0 := by
      have hlast := trimZeros_getLast_ne_zero (by rw [hinv.trim_r0]; exact hinv.r0_ne)
      rw [hinv.trim_r0] at hlast
      change g.getD (g.length - 1) 0 ≠ 0 at hlast
      rw [hg1] at hlast
      exact hlast
    have hcop : Nat.Coprime c₀ p :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hd =>
        hc₀_ne (Nat.eq_zero_of_dvd_of_lt hd hc₀_lt)).symm
    set invC := BinaryGcd.modInv c₀ p
    have hinv_eq : ((c₀ : ZMod p) * (invC : ZMod p)) = 1 := by
      simpa [Nat.cast_mul, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (BinaryGcd.mul_modInv_modEq_one hp_pos hcop)
    have hg_poly : listToPoly p g = C (c₀ : ZMod p) := by
      unfold listToPoly
      rw [hg1, Finset.sum_range_one]
      simp [c₀]
    obtain ⟨s₀, hs₀⟩ := hinv.bezout0
    rw [hg_poly, hP1_eq] at hs₀
    set y : Rp n p := toNeg p n (C (invC : ZMod p) * listToPoly p res.2.1)
    have hxy : x * y = 1 := by
      have hC_alg : ∀ z : ZMod p,
          toNeg p n (C z) = algebraMap (ZMod p) (Negacyclic (ZMod p) n) z := by
        intro z; simp [toNeg, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      have hs' := congrArg (fun f => toNeg p n (C (invC : ZMod p) * f)) hs₀
      rw [map_mul, map_add, map_mul, map_mul, toNeg_X_pow_add_one hn, mul_zero, zero_add,
        toNeg_polyResidues, map_mul, hC_alg, hC_alg] at hs'
      have hc1 : algebraMap (ZMod p) (Negacyclic (ZMod p) n) (invC : ZMod p) *
          algebraMap (ZMod p) (Negacyclic (ZMod p) n) (c₀ : ZMod p) = 1 := by
        rw [← map_mul, mul_comm (invC : ZMod p), hinv_eq, map_one]
      rw [hc1] at hs'
      have hy_eq : y = algebraMap (ZMod p) (Negacyclic (ZMod p) n) (invC : ZMod p) *
          toNeg p n (listToPoly p res.2.1) := by
        dsimp only [y]; rw [map_mul, hC_alg]
      calc x * y = y * x := mul_comm _ _
        _ = (algebraMap (ZMod p) (Negacyclic (ZMod p) n) (invC : ZMod p) *
            toNeg p n (listToPoly p res.2.1)) * x := by rw [hy_eq]
        _ = algebraMap (ZMod p) (Negacyclic (ZMod p) n) (invC : ZMod p) *
            (toNeg p n (listToPoly p res.2.1) * x) := by rw [mul_assoc]
        _ = 1 := hs'
    have hrinv : Ring.inverse x = y := by
      have hu : IsUnit x := IsUnit.of_mul_eq_one y hxy
      rcases hu with ⟨u, hu⟩
      rw [← hu, Ring.inverse_unit]
      have hxyu : (u : Rp n p) * y = 1 := hu.symm ▸ hxy
      have : (u⁻¹ : (Rp n p)ˣ) = ⟨y, u, mul_comm (u : Rp n p) y ▸ hxyu, hxyu⟩ := by
        ext1
        calc ((u⁻¹ : (Rp n p)ˣ) : Rp n p)
            = ((u⁻¹ : (Rp n p)ˣ) : Rp n p) * ((u : Rp n p) * y) := by rw [hxyu, mul_one]
          _ = (((u⁻¹ : (Rp n p)ˣ) : Rp n p) * (u : Rp n p)) * y := by rw [mul_assoc]
          _ = 1 * y := by simp
          _ = y := one_mul y
      exact congrArg Units.val this
    have ht0_len : res.2.1.length ≤ n := hinv.len_t0_of_r0_one hg1
    set scaled := polyScaleMod p invC res.2.1
    have hsc_len : scaled.length ≤ n :=
      (trimZeros_length_le _).trans (by simp [ht0_len])
    have hsc_lt : ∀ z ∈ scaled, z < p := by
      intro z hz
      rcases List.mem_map.mp (mem_trimZeros hz) with ⟨w, _, rfl⟩
      exact Nat.mod_lt _ hp_pos
    have hy_coeffs : y.coeffs = fun i : Fin n => ((scaled.getD i.val 0 : ℕ) : ZMod p) := by
      have hsc_poly : listToPoly p scaled = C (invC : ZMod p) * listToPoly p res.2.1 :=
        listToPoly_scaleMod p invC res.2.1
      dsimp only [y]
      rw [← hsc_poly, toNeg_listToPoly scaled hsc_len]
    rw [hrinv]
    apply List.ext_getElem
    · simp [padCoeffs, polyResidues]
    · intro i hi1 _
      have hi : i < n := by simpa [padCoeffs] using hi1
      simp only [padCoeffs, polyResidues, List.getElem_map, List.getElem_range, List.getElem_ofFn,
        hy_coeffs]
      have hlt_sc : scaled.getD i 0 < p := by
        by_cases his : i < scaled.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem his, Option.getD_some]
          exact hsc_lt _ (List.getElem_mem his)
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt his),
            Option.getD_none]
          exact hp_pos
      exact (ZMod.val_natCast_of_lt hlt_sc).symm
  · simp only [hg1, ite_false]
    have hg_len_ge : 2 ≤ g.length := by
      have hpos : 0 < g.length := List.length_pos_of_ne_nil hinv.r0_ne
      omega
    have hg_deg_pos : 1 ≤ (listToPoly p g).natDegree := by
      have hg_deg_eq := (listToPoly_ne_zero_of_trimmed hinv.lt_r0 hinv.trim_r0 hinv.r0_ne).2
      change (listToPoly p g).natDegree = g.length - 1 at hg_deg_eq
      omega
    obtain ⟨a', b', hab'⟩ := hinv.span0
    obtain ⟨c', d', hcd'⟩ := hinv.span1
    rw [hr1_zero, zero_mul, add_zero] at hab' hcd'
    have hdvd0 : listToPoly p g ∣ (X ^ n + 1 : (ZMod p)[X]) := ⟨a', hab'.symm⟩
    have hdvd1 : listToPoly p g ∣ listToPoly p (polyResidues x.coeffs) := by
      rw [← hP1_eq]; exact ⟨c', hcd'.symm⟩
    have hnot_unit : ¬ IsUnit x := by
      rintro ⟨u, hu⟩
      set y := ((u⁻¹ : (Rp n p)ˣ) : Rp n p)
      have hxy : x * y = 1 := by rw [← hu]; simp [y]
      have hker : toNeg p n (listToPoly p (polyResidues x.coeffs) *
          listToPoly p (polyResidues y.coeffs) - 1) = 0 := by
        simp [toNeg_polyResidues, hxy]
      have hdvd_ker := dvd_of_toNeg_eq_zero hn hker
      obtain ⟨kpoly, hkpoly⟩ := hdvd_ker
      have hdvd_one : listToPoly p g ∣ 1 := by
        have hmul : listToPoly p g ∣
            listToPoly p (polyResidues x.coeffs) * listToPoly p (polyResidues y.coeffs) :=
          dvd_mul_of_dvd_left hdvd1 _
        have hk : listToPoly p g ∣ kpoly * (X ^ n + 1) := dvd_mul_of_dvd_right hdvd0 _
        have h1 : (1 : (ZMod p)[X]) = listToPoly p (polyResidues x.coeffs) *
            listToPoly p (polyResidues y.coeffs) - kpoly * (X ^ n + 1) := by
          linear_combination -hkpoly
        rw [h1]
        exact dvd_sub hmul hk
      have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd_one one_ne_zero
      rw [natDegree_one] at hdeg_le
      omega
    rw [Ring.inverse_non_unit _ hnot_unit]
    apply List.ext_getElem
    · simp [polyResidues]
    · intro i _ _
      simp [polyResidues]

end Papers.arxiv_2401_14076

