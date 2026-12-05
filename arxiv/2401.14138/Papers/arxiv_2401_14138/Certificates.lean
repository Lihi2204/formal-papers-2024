module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2401_14138.Computations
public import Papers.arxiv_2401_14138.Valuations
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Certified Resultant Chains and Modular Discriminant Verifiers

This module provides certified `ℤ[X]` pseudo-remainder sequence (PRS) resultant chain
verification and certified modular discriminant computation in `ZMod p` for truncated logarithmic
polynomials under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.14138».zb`, `Papers.«arxiv-2401.14138».zScale`,
  `Papers.«arxiv-2401.14138».zAdd`, `Papers.«arxiv-2401.14138».zMul`,
  `Papers.«arxiv-2401.14138».checkResChain`,
  `Papers.«arxiv-2401.14138».resultant_ofList_of_checkResChain`,
  `Papers.«arxiv-2401.14138».P_eq_of_checkResChain`,
  `Papers.«arxiv-2401.14138».X_eq_of_checkResChain`: certified `ℤ[X]` PRS resultant verifier.
* `Papers.«arxiv-2401.14138».zmodTruncList`,
  `Papers.«arxiv-2401.14138».zmod_discr_truncLogPoly_eq_listDiscrBy`,
  `Papers.«arxiv-2401.14138».listDiscrBy_zmodTruncList_eq`,
  `Papers.«arxiv-2401.14138».not_isSquare_discr_of_zmodTruncList`,
  `Papers.«arxiv-2401.14138».resStepBy_chain`: computable modular discriminant reduction and
  iteration-chaining certificates.

## Source correspondence

* Supports certified calculations for Example `\label{n=9}`, the Section 5 table, and
  Proposition `\label{pqprop}` of `arXiv:2401.14138v1`.
-/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Part 1: Certified `ℤ[X]` PRS Resultant Verifier -/

/-- Decodes a base-`10 ^ 60` digit list (most-significant chunk first) into an integer. -/
@[expose] def zb (chunks : List ℤ) : ℤ := chunks.foldl (fun acc c ↦ acc * 10 ^ 60 + c) 0

/-- Scales a low-degree-first integer coefficient list by `c : ℤ`. -/
@[expose] def zScale (c : ℤ) (xs : List ℤ) : List ℤ := xs.map (c * ·)

/-- Adds two low-degree-first integer coefficient lists. -/
@[expose] def zAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: zAdd xs ys

/-- Multiplies two low-degree-first integer coefficient lists. -/
@[expose] def zMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => zAdd (zScale x ys) (0 :: zMul xs ys)

private theorem ofList_zScale (c : ℤ) : ∀ xs : List ℤ, ofList (zScale c xs) = C c * ofList xs
  | [] => by simp [zScale]
  | x :: xs => by
    have ih := ofList_zScale c xs
    simp only [zScale] at ih ⊢
    simp only [List.map_cons, ofList_cons, map_mul, ih]
    ring

private theorem ofList_zAdd : ∀ xs ys : List ℤ, ofList (zAdd xs ys) = ofList xs + ofList ys
  | [], ys => by simp [zAdd]
  | _ :: _, [] => by simp [zAdd]
  | _ :: xs, _ :: ys => by
    simp only [zAdd, ofList_cons, map_add, ofList_zAdd xs ys]
    ring

private theorem ofList_zMul : ∀ xs ys : List ℤ, ofList (zMul xs ys) = ofList xs * ofList ys
  | [], _ => by simp [zMul]
  | x :: xs, ys => by
    simp only [zMul, ofList_zAdd, ofList_zScale, ofList_cons, C_0, zero_add, ofList_zMul xs ys]
    ring

private theorem list_getD_lt {α : Type*} (d : α) :
    ∀ (l : List α) (k : ℕ) (hk : k < l.length), l.getD k d = l[k]'hk
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | _ :: as, k + 1, hk => by
    simpa [List.getD_cons_succ] using list_getD_lt d as k (by simp at hk; omega)

private theorem list_getD_ge {α : Type*} (d : α) :
    ∀ (l : List α) (k : ℕ), l.length ≤ k → l.getD k d = d
  | [], _, _ => rfl
  | _ :: _, 0, hk => by simp at hk
  | _ :: as, k + 1, hk => by
    simpa [List.getD_cons_succ] using list_getD_ge d as k (by simp at hk; omega)

/-- Verifies a primitive pseudo-remainder sequence certificate for
`(ofList ft).resultant (ofList gt)`. -/
@[expose] def checkResChain : List ℤ → List ℤ → List (ℤ × List ℤ × ℤ × List ℤ × ℤ) → ℤ → Bool
  | ft, [b], [], expected =>
    !ft.isEmpty && decide (trimList ft = ft) && decide (b ≠ 0) &&
      decide (expected = b ^ (ft.length - 1))
  | ft, gt, (c, q, k, r, nextRes) :: rest, expected =>
    let m := ft.length - 1
    let n := gt.length - 1
    let d := r.length - 1
    let b := gt.getLastD 0
    let sgn : ℤ := if (m * n) % 2 = 0 then 1 else -1
    !ft.isEmpty && decide (trimList ft = ft) &&
    decide (2 ≤ gt.length) && decide (trimList gt = gt) &&
    !r.isEmpty && decide (trimList r = r) && decide (r.length < gt.length) &&
    decide (c ≠ 0) && decide (k ≠ 0) && decide (gt.length ≤ ft.length) &&
    (q.isEmpty || (decide (trimList q = q) && decide (q.length - 1 + n ≤ m))) &&
    decide (trimList (zScale c ft) = trimList (zAdd (zMul q gt) (zScale k r))) &&
    decide (c ^ n * expected = sgn * b ^ (m - d) * k ^ n * nextRes) &&
    checkResChain gt r rest nextRes
  | _, _, _, _ => false

private theorem neg_one_pow_int_eq_ite (m : ℕ) :
    ((-1 : ℤ) ^ m) = if m % 2 = 0 then 1 else -1 := by
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero he
    simp [ht, pow_mul]
  · have hdiv : m = 2 * (m / 2) + 1 := by omega
    rw [ite_eq_right (by omega), hdiv, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

private theorem list_getLast_eq_getLastD :
    ∀ {α : Type*} (l : List α) (hl : l ≠ []) (d : α), l.getLast hl = l.getLastD d
  | _, [], hl, _ => absurd rfl hl
  | _, [_], _, _ => rfl
  | _, _ :: y :: ys, _, d => by
    rw [List.getLast_cons (by simp), list_getLast_eq_getLastD (y :: ys) (by simp) d]; rfl

/-- Soundness of `checkResChain`: a passing certificate proves
`(ofList ft).resultant (ofList gt) = expected`. -/
theorem resultant_ofList_of_checkResChain :
    ∀ (chain : List (ℤ × List ℤ × ℤ × List ℤ × ℤ)) (ft gt : List ℤ) (expected : ℤ),
      checkResChain ft gt chain expected = true →
      (ofList ft).resultant (ofList gt) = expected
  | [], ft, gt, expected, h => by
    cases gt with
    | nil => simp [checkResChain] at h
    | cons b bs => cases bs with
      | cons _ _ => simp [checkResChain] at h
      | nil =>
        simp only [checkResChain, Bool.and_eq_true, Bool.not_eq_true',
          List.isEmpty_eq_false_iff_exists_mem, decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨x, hx⟩, hft_trim⟩, hb0⟩, rfl⟩
        have hft_tne : trimList ft ≠ [] := by rw [hft_trim]; exact List.ne_nil_of_mem hx
        have hdeg_ft : (ofList ft).natDegree = ft.length - 1 := by
          have := natDegree_ofList_of_trimList_ne_nil hft_tne; rwa [hft_trim] at this
        have hof_b : ofList ([b] : List ℤ) = C b := by simp
        have hdeg_b : (C b).natDegree = 0 := natDegree_C b
        change (ofList ft).resultant (ofList [b]) (ofList ft).natDegree (ofList [b]).natDegree = _
        rw [hof_b, hdeg_ft, hdeg_b, resultant_C_right]
        simp
  | (c, q, k, r, nextRes) :: rest, ft, gt, expected, h => by
    simp only [checkResChain, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff_exists_mem, List.isEmpty_iff, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨x, hfx⟩, hft_trim⟩, hgt_len⟩, hgt_trim⟩, y, hry⟩, hr_trim⟩, hr_lt⟩,
      hc0⟩, hk0⟩, hgt_le⟩, hq_cond⟩, hpoly_eq⟩, hres_eq⟩, hchain⟩
    have hft_ne : ft ≠ [] := List.ne_nil_of_mem hfx
    have hr_ne : r ≠ [] := List.ne_nil_of_mem hry
    have hgt_ne : gt ≠ [] := by intro h0; simp [h0] at hgt_len
    have hdeg_ft : (ofList ft).natDegree = ft.length - 1 := by
      have := natDegree_ofList_of_trimList_ne_nil (by rwa [hft_trim]); rwa [hft_trim] at this
    have hdeg_gt : (ofList gt).natDegree = gt.length - 1 := by
      have := natDegree_ofList_of_trimList_ne_nil (by rwa [hgt_trim]); rwa [hgt_trim] at this
    have hdeg_r : (ofList r).natDegree = r.length - 1 := by
      have := natDegree_ofList_of_trimList_ne_nil (by rwa [hr_trim]); rwa [hr_trim] at this
    have hlc_gt : (ofList gt).leadingCoeff = gt.getLastD 0 := by
      rw [leadingCoeff_ofList_of_trimList_ne_nil (by rwa [hgt_trim])]
      have hl : trimList gt = gt := hgt_trim
      simp_rw [hl]
      exact list_getLast_eq_getLastD gt hgt_ne 0
    have hq_deg : (ofList q).natDegree + (gt.length - 1) ≤ ft.length - 1 := by
      rcases hq_cond with rfl | ⟨hq_trim, hq_le⟩
      · simp; omega
      · by_cases hq_nil : q = []
        · subst hq_nil; simp; omega
        · have hq := natDegree_ofList_of_trimList_ne_nil (by rwa [hq_trim])
          rw [hq_trim] at hq; omega
    have hpoly : C c * ofList ft = C k * ofList r + ofList gt * ofList q := by
      have he := congrArg (ofList (R := ℤ)) hpoly_eq
      rw [ofList_trimList, ofList_trimList, ofList_zScale, ofList_zAdd, ofList_zMul,
        ofList_zScale] at he
      rw [he, mul_comm (ofList q) (ofList gt), add_comm]
    have hIH : (ofList gt).resultant (ofList r) = nextRes :=
      resultant_ofList_of_checkResChain rest gt r nextRes hchain
    set m := ft.length - 1
    set n := gt.length - 1
    set d := r.length - 1
    set b := gt.getLastD 0
    set sgn : ℤ := if (m * n) % 2 = 0 then 1 else -1
    have hcomm : (ofList ft).resultant (ofList gt) =
        sgn * (ofList gt).resultant (ofList ft) n m := by
      change (ofList ft).resultant (ofList gt) (ofList ft).natDegree (ofList gt).natDegree = _
      rw [hdeg_ft, hdeg_gt, resultant_comm, neg_one_pow_int_eq_ite]
    have hstep : c ^ n * (ofList gt).resultant (ofList ft) n m =
        b ^ (m - d) * k ^ n * nextRes := by
      rw [← resultant_C_mul_right, hpoly,
        resultant_add_mul_right (ofList gt) (C k * ofList r) (ofList q) n m hq_deg hdeg_gt.le]
      have hadd : d + (m - d) = m := Nat.add_sub_cancel' (by omega)
      conv_lhs => rw [← hadd]
      rw [resultant_add_right_deg _ _ _ _ _ (natDegree_C_mul_le k (ofList r) |>.trans hdeg_r.le),
        show (ofList gt).coeff n = b by rw [← hdeg_gt, ← leadingCoeff, hlc_gt],
        resultant_C_mul_right]
      change b ^ (m - d) * (k ^ n * ((ofList gt).resultant (ofList r) n d)) = _
      rw [show (ofList gt).resultant (ofList r) n d = (ofList gt).resultant (ofList r) by
        rw [← hdeg_gt, ← hdeg_r], hIH]
      ring
    have hmul : c ^ n * (ofList ft).resultant (ofList gt) = c ^ n * expected := by
      calc c ^ n * (ofList ft).resultant (ofList gt)
          = sgn * (c ^ n * (ofList gt).resultant (ofList ft) n m) := by rw [hcomm]; ring
        _ = sgn * (b ^ (m - d) * k ^ n * nextRes) := by rw [hstep]
        _ = sgn * b ^ (m - d) * k ^ n * nextRes := by ring
        _ = c ^ n * expected := hres_eq.symm
    exact mul_left_cancel₀ (pow_ne_zero n hc0) hmul

private theorem ofList_replicate_one_int (n : ℕ) :
    ofList (List.replicate n (1 : ℤ)) = truncLogDerivPoly n := by
  ext k
  rw [coeff_ofList, coeff_truncLogDerivPoly]
  by_cases hk : k < n
  · have hlen : k < (List.replicate n (1 : ℤ)).length := by simpa
    rw [ite_eq_left hk, list_getD_lt _ _ _ hlen, List.getElem_replicate]
  · rw [ite_eq_right hk, list_getD_ge _ _ _ (by simp; omega)]

private theorem ofList_reducedIntPoly (n : ℕ) :
    ofList ((List.range (n - 1)).map (reducedCoeff n)) = reducedIntPoly n := by
  ext k
  rw [coeff_ofList, coeff_reducedIntPoly]
  by_cases hk : k < n - 1
  · have hlen : k < ((List.range (n - 1)).map (reducedCoeff n)).length := by simp; omega
    rw [ite_eq_left hk, list_getD_lt _ _ _ hlen, List.getElem_map, List.getElem_range]
  · rw [ite_eq_right hk, list_getD_ge _ _ _ (by simp; omega)]

private theorem map_ofList_intX_rat {m : ℕ} (hm : 2 ≤ m) :
    (ofList ((List.range m).map fun k : ℕ ↦
        if k = 0 then ((Nat.lcmUpto m / m : ℕ) : ℤ) else ((Nat.lcmUpto m / k : ℕ) : ℤ))).map
        (Int.castRingHom ℚ) =
      C (Nat.lcmUpto m : ℚ) *
        (C ((1 : ℚ) / m) + ∑ j ∈ Finset.Ico 1 m, C ((1 : ℚ) / j) * Polynomial.X ^ j) := by
  let l := (List.range m).map fun j : ℕ ↦
    if j = 0 then ((Nat.lcmUpto m / m : ℕ) : ℤ) else ((Nat.lcmUpto m / j : ℕ) : ℤ)
  ext k
  change ((ofList l).map (Int.castRingHom ℚ)).coeff k = _
  rw [coeff_map, coeff_ofList, coeff_C_mul, coeff_add, coeff_C, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k < m
  · have hlen : k < l.length := by simpa [l] using hk
    rw [list_getD_lt _ _ _ hlen]
    simp only [l, List.getElem_map, List.getElem_range]
    rcases eq_or_ne k 0 with rfl | hk0
    · have hdvd : m ∣ Nat.lcmUpto m := Nat.dvd_lcmUpto (by omega) le_rfl
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [ite_eq_left rfl, ite_eq_left rfl,
        Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (fun h : 0 = j ↦ by
          rw [Finset.mem_Ico] at hj; omega)),
        add_zero]
      simp only [Int.coe_castRingHom, Int.cast_natCast, Nat.cast_div hdvd hm0, mul_one_div]
    · have hkmem : k ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, hk⟩
      have hdvd : k ∣ Nat.lcmUpto m := Nat.dvd_lcmUpto (by omega) hk.le
      have hk0q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      rw [ite_eq_right hk0, ite_eq_right hk0, zero_add,
        Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right (Ne.symm hj)) (fun h ↦ absurd hkmem h)]
      simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_natCast, Nat.cast_div hdvd hk0q,
        mul_one_div]
  · have hk0 : k ≠ 0 := by omega
    have hkmem : k ∉ Finset.Ico 1 m := by simp [Finset.mem_Ico]; omega
    rw [list_getD_ge _ _ _ (by simp [l]; omega), map_zero, ite_eq_right hk0, zero_add,
      Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (fun hjk : k = j ↦ hkmem (hjk ▸ hj))),
      mul_zero]

/-- Certifies `P n = expected` from a passing `checkResChain` on
`(truncLogDerivPoly n, reducedIntPoly n)`. -/
theorem P_eq_of_checkResChain {n : ℕ} (hn : 2 ≤ n) (gt : List ℤ)
    (chain : List (ℤ × List ℤ × ℤ × List ℤ × ℤ)) (expected : ℤ)
    (hgt : (List.range (n - 1)).map (reducedCoeff n) = gt)
    (hchk : checkResChain (List.replicate n 1) gt chain expected = true) :
    P n = expected := by
  have hres := resultant_ofList_of_checkResChain chain (List.replicate n 1) gt expected hchk
  rw [ofList_replicate_one_int, ← hgt, ofList_reducedIntPoly] at hres
  have hcomm : P n = (truncLogDerivPoly n).resultant (reducedIntPoly n) := by
    rw [P_eq_resultant_reducedIntPoly_natDegree hn]
    change (reducedIntPoly n).resultant (truncLogDerivPoly n)
        (reducedIntPoly n).natDegree (truncLogDerivPoly n).natDegree =
      (truncLogDerivPoly n).resultant (reducedIntPoly n)
        (truncLogDerivPoly n).natDegree (reducedIntPoly n).natDegree
    rw [resultant_comm, natDegree_reducedIntPoly hn, natDegree_truncLogDerivPoly,
      show (n - 2) * (n - 1) = (n - 1) * (n - 1 - 1) by rw [mul_comm]; rfl,
      (Nat.even_mul_pred_self (n - 1)).neg_one_pow, one_mul]
  exact hcomm.trans hres

/-- Certifies `X m` from a passing `checkResChain` on `(truncLogDerivPoly m, intXPoly m)`. -/
theorem X_eq_of_checkResChain {m : ℕ} (hm : 2 ≤ m) (gt : List ℤ)
    (chain : List (ℤ × List ℤ × ℤ × List ℤ × ℤ)) (expected : ℤ)
    (hgt : ((List.range m).map fun k : ℕ ↦
        if k = 0 then ((Nat.lcmUpto m / m : ℕ) : ℤ) else ((Nat.lcmUpto m / k : ℕ) : ℤ)) = gt)
    (hchk : checkResChain (List.replicate m 1) gt chain expected = true) :
    X m = (expected : ℚ) / (Nat.lcmUpto m : ℚ) ^ (m - 1) := by
  have hres := resultant_ofList_of_checkResChain chain (List.replicate m 1) gt expected hchk
  rw [ofList_replicate_one_int] at hres
  let l := (List.range m).map fun k : ℕ ↦
    if k = 0 then ((Nat.lcmUpto m / m : ℕ) : ℤ) else ((Nat.lcmUpto m / k : ℕ) : ℤ)
  have hgt_eq : ofList gt = ofList l := by rw [← hgt]
  have hdeg_x : (ofList gt).natDegree = m - 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [hgt_eq, coeff_ofList, list_getD_ge _ _ _ (by simp [l]; omega)]
    · rw [hgt_eq, coeff_ofList, list_getD_lt _ _ _ (by simp [l]; omega)]
      simp only [l, List.getElem_map, List.getElem_range, ite_eq_right (by omega : m - 1 ≠ 0)]
      exact Int.natCast_ne_zero.mpr fun hq ↦ by
        have hdvd : m - 1 ∣ Nat.lcmUpto m := Nat.dvd_lcmUpto (by omega) (by omega)
        have hmul := Nat.mul_div_cancel' hdvd
        rw [hq, mul_zero] at hmul
        exact Nat.lcmUpto_ne_zero m hmul.symm
  let g : ℚ[X] := C ((1 : ℚ) / m) + ∑ j ∈ Finset.Ico 1 m, C ((1 : ℚ) / j) * Polynomial.X ^ j
  have hdeg_g : g.natDegree = m - 1 := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_add_le _ _).trans (max_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        (natDegree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_Ico] at hj; omega)))) ?_
    simp only [g, coeff_add, coeff_C, show m - 1 ≠ 0 by omega, ↓reduceIte, zero_add,
      finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (m - 1) (fun j _ hjne ↦ ite_eq_right (Ne.symm hjne))
      (fun hmem ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hmem)]
    simp [show m - 1 ≠ 0 by omega]
  have hx : (Nat.lcmUpto m : ℚ) ^ (m - 1) * X m =
      ((truncLogDerivPoly m).resultant (ofList gt) (m - 1) (m - 1) : ℚ) := by
    have hX' : X m =
        ((truncLogDerivPoly m).map (Int.castRingHom ℚ)).resultant g (m - 1) (m - 1) := by
      have hdeg_f : ((truncLogDerivPoly m).map (Int.castRingHom ℚ)).natDegree = m - 1 := by
        rw [(monic_truncLogDerivPoly (by omega)).natDegree_map, natDegree_truncLogDerivPoly]
      nth_rw 1 [← hdeg_f]; nth_rw 1 [← hdeg_g]; exact X_def m
    change _ = (Int.castRingHom ℚ) ((truncLogDerivPoly m).resultant (ofList gt) (m - 1) (m - 1))
    rw [← resultant_map_map, hgt_eq, map_ofList_intX_rat hm, resultant_C_mul_right, hX']
  have hL : (Nat.lcmUpto m : ℚ) ^ (m - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero m))
  change (truncLogDerivPoly m).resultant (ofList gt) (truncLogDerivPoly m).natDegree
    (ofList gt).natDegree = expected at hres
  rw [natDegree_truncLogDerivPoly m, hdeg_x] at hres
  rw [hres] at hx
  exact (eq_div_iff hL).mpr (by rw [mul_comm]; exact hx)

/-! ### Part 2: Modular `ZMod p` Discriminant Evaluator -/

/-- Low-degree-first coefficient list of `F_n(x)` reduced modulo `p` (`p > n`). -/
@[expose] def zmodTruncList (p n : ℕ) : List (ZMod p) :=
  (List.range (n + 1)).map fun k : ℕ ↦ if k = 0 then (1 : ZMod p) else zmodInv p (k : ZMod p)

/-- Relates the rational discriminant `(truncLogPoly n).discr` reduced modulo `p` to
`listDiscrBy (zmodInv p) (zmodTruncList p n)` whenever `p` is a prime with `n < p`. -/
theorem zmod_discr_truncLogPoly_eq_listDiscrBy {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hnp : n < p) :
    ¬ p ∣ (truncLogPoly n).discr.den ∧
      (((truncLogPoly n).discr.num : ZMod p) * ((truncLogPoly n).discr.den : ZMod p)⁻¹) =
        listDiscrBy (zmodInv p) (zmodTruncList p n) := by
  have : Fact p.Prime := ⟨hp⟩
  set d := (truncLogPoly n).discr
  have hL_ndvd : ¬ p ∣ Nat.lcmUpto n := by rwa [hp.dvd_lcmUpto_iff, not_le]
  have hn_ndvd : ¬ p ∣ n := Nat.not_dvd_of_pos_of_lt hn hnp
  have hden_ndvd : ¬ p ∣ d.den := by
    intro hpd
    have hd_num : ¬ (p : ℤ) ∣ d.num := fun hpn ↦
      hp.not_dvd_one (d.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hpn) hpd)
    have hrel : (Nat.lcmUpto n : ℤ) ^ (n - 1) * d.num =
        ((-1 : ℤ) ^ (n * (n - 1) / 2) * (n : ℤ) * P n) * (d.den : ℤ) := by
      have hq := discr_truncLogPoly hn
      change d = _ at hq
      have hden0 : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_nz
      have hL0 : (Nat.lcmUpto n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
      have hq' : (Nat.lcmUpto n : ℚ) ^ (n - 1) * (d.num : ℚ) =
          ((-1 : ℚ) ^ (n * (n - 1) / 2) * (n : ℚ) * (P n : ℚ)) * (d.den : ℚ) := by
        nth_rw 1 [← Rat.num_div_den d] at hq
        field_simp [hden0, pow_ne_zero (n - 1) hL0] at hq ⊢
        linarith
      exact_mod_cast hq'
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hdvd_lhs : (p : ℤ) ∣ (Nat.lcmUpto n : ℤ) ^ (n - 1) * d.num :=
      hrel ▸ dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) _
    rcases hpZ.dvd_or_dvd hdvd_lhs with hpow | hnum
    · exact hL_ndvd (Int.natCast_dvd_natCast.mp (hpZ.dvd_of_dvd_pow hpow))
    · exact hd_num hnum
  refine ⟨hden_ndvd, ?_⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hLz : (Nat.lcmUpto n : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hL_ndvd
  have hnz : (n : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hn_ndvd
  have hdenz : (d.den : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hden_ndvd
  have hmap_int :
      (intTruncLogPoly n).map φ = C (Nat.lcmUpto n : ZMod p) * ofList (zmodTruncList p n) := by
    ext k
    rw [coeff_map, coeff_intTruncLogPoly, coeff_C_mul, coeff_ofList]
    by_cases hkn : k ≤ n
    · have hklen : k < (zmodTruncList p n).length := by simp [zmodTruncList]; omega
      rw [list_getD_lt _ _ _ hklen]
      simp only [zmodTruncList, List.getElem_map, List.getElem_range]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [φ]
      · rw [ite_eq_right hk0, ite_eq_left hkn, ite_eq_right hk0]
        have hk_dvd : k ∣ Nat.lcmUpto n := Nat.dvd_lcmUpto (by omega) hkn
        have hkz : (k : ZMod p) ≠ 0 := by
          simpa [ZMod.natCast_eq_zero_iff] using
            Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt hkn hnp)
        rw [zmodInv_eq_inv]
        apply mul_right_cancel₀ hkz
        have hmul : (Nat.lcmUpto n / k : ℕ) * k = Nat.lcmUpto n := Nat.div_mul_cancel hk_dvd
        calc φ ((Nat.lcmUpto n / k : ℕ) : ℤ) * (k : ZMod p)
            = ((Nat.lcmUpto n / k * k : ℕ) : ZMod p) := by
                simp only [φ, Int.coe_castRingHom, Int.cast_natCast, Nat.cast_mul]
          _ = (Nat.lcmUpto n : ZMod p) := by rw [hmul]
          _ = (Nat.lcmUpto n : ZMod p) * ((k : ZMod p)⁻¹ * (k : ZMod p)) := by
              rw [inv_mul_cancel₀ hkz, mul_one]
          _ = (Nat.lcmUpto n : ZMod p) * (k : ZMod p)⁻¹ * (k : ZMod p) := by ring
    · have hk0 : k ≠ 0 := by omega
      rw [ite_eq_right hk0, ite_eq_right hkn, map_zero,
        list_getD_ge _ _ _ (by simp [zmodTruncList]; omega), mul_zero]
  have hdeg_zmodTrunc : (ofList (zmodTruncList p n)).natDegree = n := by
    refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [coeff_ofList, list_getD_ge _ _ _ (by simp [zmodTruncList]; omega)]
    · rw [coeff_ofList]
      have hklen : n < (zmodTruncList p n).length := by simp [zmodTruncList]
      rw [list_getD_lt _ _ _ hklen]
      simp only [zmodTruncList, List.getElem_map, List.getElem_range,
        ite_eq_right (by omega : n ≠ 0), zmodInv_eq_inv]
      exact inv_ne_zero hnz
  have hdeg_map : ((intTruncLogPoly n).map φ).natDegree = n := by
    rw [hmap_int, natDegree_C_mul hLz, hdeg_zmodTrunc]
  have hdiscr_rat : ((intTruncLogPoly n).discr : ℚ) = (Nat.lcmUpto n : ℚ) ^ (2 * n - 2) * d := by
    have hL0q : (Nat.lcmUpto n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)
    have hdeg_q : ((intTruncLogPoly n).map (Int.castRingHom ℚ)).natDegree =
        (intTruncLogPoly n).natDegree := by
      rw [map_intTruncLogPoly_rat, natDegree_C_mul hL0q, natDegree_truncLogPoly,
        natDegree_intTruncLogPoly]
    have h1 := discr_map_of_natDegree_eq (Int.castRingHom ℚ) hdeg_q
    rw [map_intTruncLogPoly_rat, TauCeti.discr_C_mul _ hL0q, natDegree_truncLogPoly] at h1
    simpa [d] using h1.symm
  have hdiscr_int : (intTruncLogPoly n).discr * (d.den : ℤ) =
      (Nat.lcmUpto n : ℤ) ^ (2 * n - 2) * d.num := by
    have hden0 : (d.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_nz
    have hq' : ((intTruncLogPoly n).discr : ℚ) * (d.den : ℚ) =
        (Nat.lcmUpto n : ℚ) ^ (2 * n - 2) * (d.num : ℚ) := by
      rw [hdiscr_rat]; nth_rw 1 [← Rat.num_div_den d]; field_simp [hden0]
    exact_mod_cast hq'
  have hmod := congrArg φ hdiscr_int
  have hmap_discr : φ (intTruncLogPoly n).discr =
      (Nat.lcmUpto n : ZMod p) ^ (2 * n - 2) * (ofList (zmodTruncList p n)).discr := by
    rw [← discr_map_of_natDegree_eq φ (by rw [hdeg_map, natDegree_intTruncLogPoly]), hmap_int,
      TauCeti.discr_C_mul _ hLz, hdeg_zmodTrunc]
  rw [map_mul, map_mul, map_pow, hmap_discr] at hmod
  simp only [φ, Int.coe_castRingHom, Int.cast_natCast] at hmod
  have hpow_ne : (Nat.lcmUpto n : ZMod p) ^ (2 * n - 2) ≠ 0 := pow_ne_zero _ hLz
  have heq_zmod : (ofList (zmodTruncList p n)).discr * (d.den : ZMod p) = (d.num : ZMod p) :=
    mul_left_cancel₀ hpow_ne (by linear_combination hmod)
  rw [listDiscrBy_eq_discr (zmodInv p) (fun x _ ↦ by simp)]
  field_simp [hdenz]
  rw [mul_comm] at heq_zmod
  exact heq_zmod.symm

private theorem trimRev_zmodTruncList_reverse {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hnp : n < p) :
    trimRev (zmodTruncList p n).reverse = (zmodTruncList p n).reverse := by
  have : Fact p.Prime := ⟨hp⟩
  have hne : zmodTruncList p n ≠ [] := by simp [zmodTruncList]
  have hlast : (zmodTruncList p n).getLast hne = (n : ZMod p)⁻¹ := by
    rw [List.getLast_eq_getElem]
    simp only [zmodTruncList, List.length_map, List.length_range, Nat.add_one_sub_one,
      List.getElem_map, List.getElem_range, ite_eq_right (by omega : n ≠ 0), zmodInv_eq_inv]
  have hhead : (zmodTruncList p n).reverse =
      (n : ZMod p)⁻¹ :: (zmodTruncList p n).dropLast.reverse := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hlast]
  have hnz : ((n : ZMod p)⁻¹) ≠ 0 := inv_ne_zero <| by
    simpa [ZMod.natCast_eq_zero_iff] using Nat.not_dvd_of_pos_of_lt hn hnp
  rw [hhead, trimRev_cons_of_ne_zero hnz]

private theorem listDeriv_zmodTruncList {p n : ℕ} (hp : p.Prime) (hnp : n < p) :
    listDeriv (zmodTruncList p n) = List.replicate n (1 : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have haux : ∀ m k : ℕ, 1 ≤ k → k + m ≤ n + 1 →
      listDerivAux k ((List.range' k m).map fun j : ℕ ↦
        if j = 0 then (1 : ZMod p) else zmodInv p (j : ZMod p)) =
        List.replicate m (1 : ZMod p) := by
    intro m
    induction m with
    | zero => intro k _ _; simp
    | succ m ih =>
      intro k hk hkm
      rw [List.range'_succ, List.map_cons, listDerivAux_cons, ite_eq_right (by omega),
        zmodInv_eq_inv]
      have hkz : (k : ZMod p) ≠ 0 := by
        simpa [ZMod.natCast_eq_zero_iff] using
          Nat.not_dvd_of_pos_of_lt hk (by omega : k < p)
      rw [mul_inv_cancel₀ hkz, List.replicate_succ, ih (k + 1) (by omega) (by omega)]
  have hz : zmodTruncList p n =
      (1 : ZMod p) :: ((List.range' 1 n).map fun j : ℕ ↦
        if j = 0 then (1 : ZMod p) else zmodInv p (j : ZMod p)) := by
    simp only [zmodTruncList, List.range_eq_range', List.range'_succ, List.map_cons,
      zero_add, ↓reduceIte]
  rw [hz, listDeriv_cons]
  exact haux n 1 le_rfl (by omega)

/-- Computes `listDiscrBy (zmodInv p) (zmodTruncList p n)` directly from `(n + 1)` steps of
`resStepBy (zmodInv p)` on `((zmodTruncList p n).reverse, List.replicate n 1, 1)`. -/
theorem listDiscrBy_zmodTruncList_eq {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) (hnp : n < p)
    {fRev : List (ZMod p)} (hf : (zmodTruncList p n).reverse = fRev) (res : ZMod p)
    (hsteps : (resStepBy (zmodInv p))^[n + 1] (fRev, List.replicate n 1, 1) = ([], [], res)) :
    listDiscrBy (zmodInv p) (zmodTruncList p n) =
      (if (n * (n - 1) / 2) % 2 = 0 then (1 : ZMod p) else -1) * (n : ZMod p) * res := by
  have : Fact p.Prime := ⟨hp⟩
  have hn1 : 1 ≤ n := by omega
  have htr : trimRev (zmodTruncList p n).reverse = (zmodTruncList p n).reverse :=
    trimRev_zmodTruncList_reverse hp hn1 hnp
  have hlen_fRev : fRev.length = n + 1 := by simp [← hf, zmodTruncList]
  have hhead : ∃ b b₁ fs, fRev = b :: b₁ :: fs ∧ b = (n : ZMod p)⁻¹ := by
    have hne : zmodTruncList p n ≠ [] := by simp [zmodTruncList]
    have hlast : (zmodTruncList p n).getLast hne = (n : ZMod p)⁻¹ := by
      rw [List.getLast_eq_getElem]
      simp only [zmodTruncList, List.length_map, List.length_range, Nat.add_one_sub_one,
        List.getElem_map, List.getElem_range, ite_eq_right (by omega : n ≠ 0), zmodInv_eq_inv]
    have hrev : (zmodTruncList p n).reverse =
        (n : ZMod p)⁻¹ :: (zmodTruncList p n).dropLast.reverse := by
      conv_lhs => rw [← List.dropLast_append_getLast hne]
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hlast]
    rw [hf] at hrev
    have htail_ne : (zmodTruncList p n).dropLast.reverse ≠ [] := by
      intro h0
      have hlen0 := congrArg List.length hrev
      rw [h0, hlen_fRev] at hlen0
      simp at hlen0
      omega
    cases htl : (zmodTruncList p n).dropLast.reverse with
    | nil => exact absurd htl htail_ne
    | cons b₁ fs =>
      rw [htl] at hrev
      exact ⟨(n : ZMod p)⁻¹, b₁, fs, hrev, rfl⟩
  obtain ⟨b, b₁, fs, hfRev_eq, hb⟩ := hhead
  have hfs_eq : fs.length = n - 1 := by
    have h := congrArg List.length hfRev_eq
    rw [hlen_fRev] at h
    simp at h
    omega
  have hdf : trimRev (listDeriv (zmodTruncList p n)).reverse = List.replicate n (1 : ZMod p) := by
    rw [listDeriv_zmodTruncList hp hnp, List.reverse_replicate]
    have hn_succ : n = (n - 1) + 1 := by omega
    rw [hn_succ, List.replicate_succ, trimRev_cons_of_ne_zero (one_ne_zero : (1 : ZMod p) ≠ 0)]
  rw [listDiscrBy_cons_cons (zmodInv p) (zmodTruncList p n) (htr.trans (hf.trans hfRev_eq)),
    hdf, List.length_replicate, show fs.length + 1 = n by omega, hfs_eq, Nat.sub_self, pow_zero,
    mul_one]
  have hres' : ((resStepBy (zmodInv p))^[n + 1] (b :: b₁ :: fs, List.replicate n 1, 1)).2.2 =
      res := by
    rw [← hfRev_eq, hsteps]
  rw [hres', hb, zmodInv_eq_inv, inv_inv]

/-- Concludes `¬ IsSquare (truncLogPoly n).discr` from a non-square residue of
`listDiscrBy (zmodInv p) (zmodTruncList p n)`. -/
theorem not_isSquare_discr_of_zmodTruncList {p n expected : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) (hnp : n < p)
    (hres : listDiscrBy (zmodInv p) (zmodTruncList p n) = (expected : ZMod p))
    (hpow : modPow16 expected (p / 2) p = p - 1) :
    ¬ IsSquare (truncLogPoly n).discr := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hden, hmod⟩ := zmod_discr_truncLogPoly_eq_listDiscrBy hp hn hnp
  have hden_int : ¬ (p : ℤ) ∣ ((truncLogPoly n).discr.den : ℤ) := by
    rwa [Int.natCast_dvd_natCast]
  have hns_zmod : ¬ IsSquare ((expected : ℕ) : ZMod p) :=
    not_isSquare_zmod_of_modPow16 hp hp2 hpow
  rw [← hres, ← hmod] at hns_zmod
  have hdiscr := not_isSquare_rat_of_not_isSquare_zmod hp hden_int (by simpa using hns_zmod)
  simpa [Rat.num_div_den] using hdiscr

/-- Chains two `resStepBy` iteration certificates `a` steps then `b` steps. -/
theorem resStepBy_chain {K : Type*} [Ring K] [DecidableEq K] (invFn : K → K)
    {a b c : ℕ} (hc : a + b = c) {s₀ s₁ s₂ : List K × List K × K}
    (h1 : (resStepBy invFn)^[a] s₀ = s₁) (h2 : (resStepBy invFn)^[b] s₁ = s₂) :
    (resStepBy invFn)^[c] s₀ = s₂ := by
  subst hc
  rw [resStepBy_iterate_split invFn a b s₀ s₁ h1, h2]

end Papers.arxiv_2401_14138
