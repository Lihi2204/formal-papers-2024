module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.DenseUCEDPolyTime
public import CslibFrontier.Computability.Complexity.FineGrained
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential Deterministic Algorithm for Dense `UCED` (`arXiv:2404.10023`, §5.4)

This module proves **Theorem `\ref{UCED on dense graphs}`** of `arXiv:2404.10023`:
for every fixed `α > 0`, `UCED` on everywhere-`α`-dense graphs is solvable by a deterministic
multi-tape Turing machine in subexponential time
`O((|x| + 1)^e * 2^(C * √(k + 1) * log₂(k + 2)))`, where `C` depends only on `α`.

For any rational density `α = p / q` (`0 < p`, `0 < q`), the restricted decision problem
`DenseUCED (p / q)` is decidable in that explicit time bound (`denseUCED_rat_decidableInTimeO`)
and satisfies `DecidableInSubexpTime (DenseUCED (p / q)) encGraphParam Prod.snd`
(`denseUCED_rat_decidableInSubexpTime`).
-/

public section

namespace Papers.arxiv_2404_10023

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity SimpleGraph

/-! ### Section 1: Problem Definition & Exactness -/

/-- The `UCED` decision problem restricted to everywhere-`α`-dense graphs
(`arXiv:2404.10023`, §5.4). -/
@[expose] def DenseUCED (α : ℝ) : Set (Graph × ℕ) :=
  {x | IsEverywhereAlphaDense x.1.induced α ∧ HasUCEDSolution x.1.induced x.2}

private theorem denseStep_preserve_cfg (q : ℕ) (st : DenseState) :
    (denseStep q st).1 = st.1 := by
  simp_rw [denseStep_def]
  by_cases h : st.2.2 = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]

private theorem denseStep_iterate_cfg (q : ℕ) (st : DenseState) (m : ℕ) :
    ((denseStep q)^[m] st).1 = st.1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', denseStep_preserve_cfg, ih]

private theorem denseStep_found_mono (q : ℕ) (st : DenseState) (h : st.2.2 = true) :
    (denseStep q st).2.2 = true := by
  simp_rw [denseStep_def]
  rw [ite_eq_left h]
  exact h

private theorem denseStep_iterate_found_mono (q : ℕ) (st : DenseState) (m : ℕ)
    (h : st.2.2 = true) : ((denseStep q)^[m] st).2.2 = true := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact denseStep_found_mono q _ ih

private theorem denseStep_of_true {q : ℕ} {st : DenseState} (h : st.2.2 = true) :
    denseStep q st = st := by
  simp_rw [denseStep_def]; rw [ite_eq_left h]

private theorem denseStep_of_false {q : ℕ} {st : DenseState} (h : st.2.2 = false) :
    denseStep q st = (st.1, (st.2.1 + 1, denseTest q st)) := by
  simp_rw [denseStep_def]; rw [ite_eq_right (by simp [h])]

private theorem denseStep_iterate_counter_le (q : ℕ) (st : DenseState) (m : ℕ) :
    ((denseStep q)^[m] st).2.1 ≤ st.2.1 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases h : ((denseStep q)^[m] st).2.2 with
    | true => rw [denseStep_of_true h]; omega
    | false => rw [denseStep_of_false h]; dsimp only; omega

private theorem denseStep_iterate_counter_eq (q : ℕ) (st : DenseState) (m : ℕ)
    (hfalse : ((denseStep q)^[m] st).2.2 = false) :
    ((denseStep q)^[m] st).2.1 = st.2.1 + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hfalse ⊢
    have hm_false : ((denseStep q)^[m] st).2.2 = false := by
      cases hc : ((denseStep q)^[m] st).2.2 with
      | false => rfl
      | true =>
        have htr := denseStep_found_mono q _ hc
        rw [htr] at hfalse
        cases hfalse
    rw [denseStep_of_false hm_false]
    dsimp only
    rw [ih hm_false]
    omega

private theorem denseStep_iterate_sound (q : ℕ) {st : DenseState} {n : ℕ}
    (hV : st.1.1.1.vertices = List.range n)
    (m : ℕ) (h0 : st.2.2 = false)
    (hend : ((denseStep q)^[m] st).2.2 = true) :
    HasUCEDSolution st.1.1.1.induced st.1.1.2 := by
  induction m with
  | zero => simp [h0] at hend
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hend
    cases hm : ((denseStep q)^[m] st).2.2 with
    | true => exact ih hm
    | false =>
      rw [denseStep_of_false hm] at hend
      dsimp only at hend
      have hcfg := denseStep_iterate_cfg q st m
      simp_rw [denseTest_def] at hend
      rw [hcfg] at hend
      by_cases hsmall : st.1.1.1.vertices.length < 7 * q * st.1.2.1
      · rw [ite_eq_left hsmall] at hend
        exact checkColoringList_sound hV hend
      · rw [ite_eq_right hsmall] at hend
        exact checkLargeCandidate_sound hV hend

private theorem denseStep_iterate_complete (q : ℕ) (st : DenseState) (M t : ℕ)
    (htM : t < M) (h0 : st.2.1 = 0)
    (hok : denseTest q (st.1, (t, false)) = true) :
    ((denseStep q)^[M] st).2.2 = true := by
  have hsucc : ((denseStep q)^[t + 1] st).2.2 = true := by
    rw [Function.iterate_succ_apply']
    cases ht : ((denseStep q)^[t] st).2.2 with
    | true => exact denseStep_found_mono q _ ht
    | false =>
      have hcfg := denseStep_iterate_cfg q st t
      have hcnt := denseStep_iterate_counter_eq q st t ht
      rw [h0, zero_add] at hcnt
      have hst_eq : (denseStep q)^[t] st = (st.1, (t, false)) :=
        Prod.ext hcfg (Prod.ext hcnt ht)
      rw [denseStep_of_false ht]
      dsimp only
      rw [hst_eq]
      exact hok
  have hsplit : M = (M - (t + 1)) + (t + 1) := by omega
  rw [hsplit, Function.iterate_add_apply]
  exact denseStep_iterate_found_mono q _ (M - (t + 1)) hsucc

/-- Soundness of `denseDecider q` on ALL graphs (even non-dense ones). -/
theorem denseDecider_sound (q : ℕ) (x : Graph × ℕ) (h : denseDecider q x = true) :
    HasUCEDSolution x.1.induced x.2 := by
  let G₀ := normalizeGraph x.1
  have hV : G₀.vertices = List.range x.1.distinctVertices.length := normalizeGraph_vertices x.1
  have hnd : G₀.vertices.Nodup := by rw [hV]; exact List.nodup_range
  have hiso : HasUCEDSolution G₀.induced x.2 → HasUCEDSolution x.1.induced x.2 :=
    hasUCEDSolution_of_iso (normalizeGraphIso x.1)
  apply hiso
  rw [denseDecider_def, denseSteps_def, denseInit_def] at h
  dsimp only at h
  by_cases hm : edgeCountNat (normalizeGraph x.1) ≤ x.2
  · exact hasUCEDSolution_of_edgeCountNat_le hnd hm
  · rw [ite_eq_right hm, ite_eq_right hm] at h
    have hcb : clampedBudget G₀ x.2 = x.2 := by
      rw [clampedBudget_eq_min]; dsimp only [G₀]; omega
    have hsol := denseStep_iterate_sound q (st := (((G₀, clampedBudget G₀ x.2),
      (sqrtPlusOne (clampedBudget G₀ x.2),
       (2 * q) ^ (2 * sqrtPlusOne (clampedBudget G₀ x.2)))), (0, false))) hV _ rfl h
    simpa [hcb] using hsol

/-- Completeness of `denseDecider q` on every everywhere-`(1/q)`-dense graph. -/
theorem denseDecider_complete {q : ℕ} (hq : 1 ≤ q) {x : Graph × ℕ}
    (hdense : IsEverywhereAlphaDense x.1.induced (1 / (q : ℝ)))
    (hsol : HasUCEDSolution x.1.induced x.2) :
    denseDecider q x = true := by
  set G₀ := normalizeGraph x.1
  set n := x.1.distinctVertices.length
  have hV : G₀.vertices = List.range n := normalizeGraph_vertices x.1
  have hlenV : G₀.vertices.length = n := by rw [hV, List.length_range]
  have hnd : G₀.vertices.Nodup := by rw [hV]; exact List.nodup_range
  have hcardV : Fintype.card {w // w ∈ G₀.vertices} = n := by
    rw [card_vertices_eq_length hnd, hlenV]
  have hsol₀ : HasUCEDSolution G₀.induced x.2 :=
    hasUCEDSolution_of_iso (normalizeGraphIso x.1).symm hsol
  have hdense₀ : IsEverywhereAlphaDense G₀.induced (1 / (q : ℝ)) :=
    isEverywhereAlphaDense_of_iso (normalizeGraphIso x.1).symm hdense
  rw [denseDecider_def, denseSteps_def, denseInit_def]
  dsimp only
  change ((denseStep q)^[if edgeCountNat G₀ ≤ x.2 then 0
      else if G₀.vertices.length < 7 * q * sqrtPlusOne (clampedBudget G₀ x.2) then
        if G₀.vertices.length == 0 then 1 else G₀.vertices.length ^ G₀.vertices.length
      else G₀.vertices.length * (2 * q) ^ (2 * sqrtPlusOne (clampedBudget G₀ x.2))]
    (if edgeCountNat G₀ ≤ x.2 then (((G₀, 0), (1, 1)), (0, true))
     else (((G₀, clampedBudget G₀ x.2),
       (sqrtPlusOne (clampedBudget G₀ x.2),
        (2 * q) ^ (2 * sqrtPlusOne (clampedBudget G₀ x.2)))), (0, false)))).2.2 = true
  by_cases hm : edgeCountNat G₀ ≤ x.2
  · rw [ite_eq_left hm, ite_eq_left hm, Function.iterate_zero_apply]
  · rw [ite_eq_right hm, ite_eq_right hm]
    set kU := clampedBudget G₀ x.2
    have hcb : kU = x.2 := by
      dsimp only [kU]; rw [clampedBudget_eq_min]; omega
    set s := sqrtPlusOne kU
    have hs_eq : s = Nat.sqrt x.2 + 1 := by
      dsimp only [s]; rw [hcb, sqrtPlusOne_eq]
    set block := (2 * q) ^ (2 * s)
    set st₀ : DenseState := (((G₀, kU), (s, block)), (0, false))
    by_cases hsmall : G₀.vertices.length < 7 * q * s
    · rw [ite_eq_left hsmall]
      by_cases hn0 : n = 0
      · have hbeq : (G₀.vertices.length == 0) = true := by rw [hlenV, hn0]; rfl
        rw [ite_eq_left hbeq]
        refine denseStep_iterate_complete q st₀ 1 0 (by omega) rfl ?_
        simp_rw [denseTest_def]
        dsimp only [st₀]
        rw [ite_eq_left hsmall]
        simp [checkColoringList_def, hlenV, hn0]
      · have hbeq : ¬ ((G₀.vertices.length == 0) = true) := by simp [hlenV, hn0]
        rw [ite_eq_right hbeq]
        obtain ⟨cols, hclen, hclt, hcol_ok⟩ := hasUCEDSolution_exists_coloring hV hsol₀
        let t := encodeDigits n cols
        have ht_lt : t < G₀.vertices.length ^ G₀.vertices.length := by
          rw [hlenV]
          simpa [hclen] using encodeDigits_lt_pow hclt
        refine denseStep_iterate_complete q st₀ _ t ht_lt rfl ?_
        simp_rw [denseTest_def]
        dsimp only [st₀]
        rw [ite_eq_left hsmall, hlenV, hcb]
        have hdec : decodeDigits n n t = cols := by
          have h1 : decodeDigits n n t = decodeDigits n cols.length t := by rw [hclen]
          rw [h1]
          exact decodeDigits_encodeDigits (by omega) hclt
        rw [hdec]
        exact hcol_ok
    · rw [ite_eq_right hsmall]
      have hdense_nat : ∀ v : {w // w ∈ G₀.vertices}, n ≤ q * G₀.induced.degree v := by
        intro v
        have hv := hdense₀ v
        have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [hcardV, one_div, inv_mul_eq_div, div_le_iff₀ hqpos] at hv
        exact_mod_cast (show (n : ℝ) ≤ (q : ℝ) * (G₀.induced.degree v : ℝ) by linarith)
      have hlarge : 7 * q * (Nat.sqrt x.2 + 1) ≤ n := by
        rw [← hs_eq, ← hlenV]; omega
      obtain ⟨c, idx, hc1, hcle, hidx_lt, hcand_ok⟩ :=
        dense_large_regime_complete hV hq hdense_nat hlarge hsol₀
      have hblock_pos : 0 < block := Nat.pow_pos (by omega)
      have hidx_block : idx < block := by simpa [block, hs_eq] using hidx_lt
      let t := (c - 1) * block + idx
      have ht_lt : t < G₀.vertices.length * block := by
        rw [hlenV]
        have hmul : (c - 1) * block + block ≤ n * block := by
          have : c - 1 + 1 ≤ n := by omega
          calc (c - 1) * block + block = (c - 1 + 1) * block := by ring
            _ ≤ n * block := Nat.mul_le_mul_right block this
        omega
      refine denseStep_iterate_complete q st₀ (G₀.vertices.length * block) t ht_lt rfl ?_
      simp_rw [denseTest_def]
      dsimp only [st₀]
      rw [ite_eq_right hsmall, hlenV, hcb]
      have hdiv : t / block = c - 1 := by
        dsimp only [t]
        rw [Nat.mul_comm, Nat.mul_add_div hblock_pos, Nat.div_eq_of_lt hidx_block, add_zero]
      have hmod : t % block = idx := by
        dsimp only [t]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx_block]
      rw [hdiv, hmod, clampUnary_eq_min]
      have hmin : min n (c - 1 + 1) = c := by omega
      rw [hmin, hs_eq]
      exact hcand_ok

/-- Exact equivalence of `denseDecider q` on any everywhere-`(1/q)`-dense graph. -/
theorem denseDecider_eq_true_iff_of_dense {q : ℕ} (hq : 1 ≤ q) {x : Graph × ℕ}
    (hdense : IsEverywhereAlphaDense x.1.induced (1 / (q : ℝ))) :
    HasUCEDSolution x.1.induced x.2 ↔ denseDecider q x = true :=
  ⟨denseDecider_complete hq hdense, denseDecider_sound q x⟩

/-! ### Section 2: Subexponential & State-Size Bounds and Headline Theorems -/

private theorem nat_le_two_pow (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
    omega

private theorem edgeCountNat_le_sq_dense (G : Graph) :
    edgeCountNat G ≤ G.vertices.length * G.vertices.length := by
  simp_rw [edgeCountNat_def]
  rw [List.length_flatMap]
  have haux : ∀ (L V : List ℕ),
      (L.map fun u => (V.filter fun v => decide (u < v) && G.adjBool u v).length).sum ≤
      L.length * V.length := by
    intro L V
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hle := List.length_filter_le (fun v => decide (a < v) && G.adjBool a v) V
      omega
  exact haux G.vertices G.vertices

private theorem denseSteps_bitlength_le (q : ℕ) (x : Graph × ℕ)
    {L : ℕ} (hL : (normalizeGraph x.1).vertices.length ≤ L)
    (hm : edgeCountNat (normalizeGraph x.1) ≤ L * L) :
    (encNat (denseSteps q x)).length ≤ L * L + 4 * q * (L + 1) + 2 := by
  have hlt_pow : denseSteps q x < 2 ^ (L * L + 4 * q * (L + 1) + 2) := by
    rw [denseSteps_def]
    dsimp only
    by_cases h1 : edgeCountNat (normalizeGraph x.1) ≤ x.2
    · rw [ite_eq_left h1]; exact Nat.pow_pos (by omega)
    · rw [ite_eq_right h1]
      set n := (normalizeGraph x.1).vertices.length
      set kU := clampedBudget (normalizeGraph x.1) x.2
      set s := sqrtPlusOne kU
      have hs_le : s ≤ L + 1 := by
        have hkU_le : kU ≤ L * L := by
          dsimp only [kU]; rw [clampedBudget_eq_min]; omega
        have hsq : Nat.sqrt kU ≤ L := (Nat.sqrt_le_sqrt hkU_le).trans_eq (Nat.sqrt_eq L)
        dsimp only [s]; rw [sqrtPlusOne_eq]; omega
      by_cases h2 : n < 7 * q * s
      · rw [ite_eq_left h2]
        by_cases h3 : (n == 0) = true
        · rw [ite_eq_left h3]
          have : 2 ^ 1 ≤ 2 ^ (L * L + 4 * q * (L + 1) + 2) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · rw [ite_eq_right h3]
          have hLpos : 0 < L := by
            have hn0 : n ≠ 0 := fun h => h3 (beq_iff_eq.mpr h)
            omega
          have hnn : n ^ n ≤ (2 ^ L) ^ L := by
            calc n ^ n ≤ L ^ L := (Nat.pow_le_pow_left hL n).trans
                  (Nat.pow_le_pow_right hLpos hL)
              _ ≤ (2 ^ L) ^ L := Nat.pow_le_pow_left (nat_le_two_pow L) L
          rw [← pow_mul] at hnn
          have hpow : 2 ^ (L * L) < 2 ^ (L * L + 4 * q * (L + 1) + 2) :=
            Nat.pow_lt_pow_right (by omega) (by omega)
          exact lt_of_le_of_lt hnn hpow
      · rw [ite_eq_right h2]
        have h2q : (2 * q) ^ (2 * s) ≤ 2 ^ (4 * q * (L + 1)) := by
          calc (2 * q) ^ (2 * s) ≤ (2 ^ (2 * q)) ^ (2 * s) :=
                Nat.pow_le_pow_left (nat_le_two_pow (2 * q)) (2 * s)
            _ = 2 ^ (2 * q * (2 * s)) := (pow_mul 2 (2 * q) (2 * s)).symm
            _ ≤ 2 ^ (4 * q * (L + 1)) := by
                apply Nat.pow_le_pow_right (by omega)
                have : 2 * q * (2 * s) = 4 * q * s := by ring
                rw [this]
                exact Nat.mul_le_mul_left (4 * q) hs_le
        have hn_le : n ≤ 2 ^ (L * L) := by
          calc n ≤ L := hL
            _ ≤ L * L := Nat.le_mul_self L
            _ ≤ 2 ^ (L * L) := nat_le_two_pow (L * L)
        have hprod : n * (2 * q) ^ (2 * s) ≤ 2 ^ (L * L + 4 * q * (L + 1)) := by
          rw [pow_add]
          exact Nat.mul_le_mul hn_le h2q
        have hpow : 2 ^ (L * L + 4 * q * (L + 1)) < 2 ^ (L * L + 4 * q * (L + 1) + 2) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        exact lt_of_le_of_lt hprod hpow
  rw [length_encNat_eq_size]
  exact Nat.size_le.mpr hlt_pow

private theorem denseSteps_subexp_bound {q : ℕ} (hq : 1 ≤ q) (x : Graph × ℕ) :
    ((denseSteps q x : ℝ) + 1) ≤
      (((encGraphParam x).length : ℝ) + 1) *
        (2 : ℝ) ^ (((14 * q * (14 * q + 1) + 1 : ℕ) : ℝ) *
          Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)) := by
  set C : ℕ := 14 * q * (14 * q + 1) + 1
  set E : ℝ := (C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((x.2 : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) x.2]
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((x.2 : ℝ) + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt ((x.2 : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) x.2])
  have hE_nonneg : 0 ≤ E := by positivity
  have h2E_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) hE_nonneg
  have hlen_ge : (normalizeGraph x.1).vertices.length ≤ (encGraphParam x).length := by
    have h1 : (normalizeGraph x.1).vertices.length = x.1.distinctVertices.length := by
      rw [normalizeGraph_vertices, List.length_range]
    have h2 : x.1.distinctVertices.length ≤ x.1.vertices.length := by
      rw [Graph.length_distinctVertices]; exact List.toFinset_card_le x.1.vertices
    have h3 : x.1.vertices.length ≤ (encGraph x.1).length := by
      have ha := length_le_length_encList encNat x.1.vertices
      change x.1.vertices.length ≤ (encPair (encList encNat) (encList (encPair encNat encNat))
        (x.1.vertices, x.1.edges)).length
      rw [length_encPair]; dsimp only; omega
    have h4 : (encGraph x.1).length ≤ (encGraphParam x).length := by
      simp_rw [encGraphParam_def]; rw [length_encPair]; omega
    omega
  rw [denseSteps_def]
  dsimp only
  by_cases h1 : edgeCountNat (normalizeGraph x.1) ≤ x.2
  · rw [ite_eq_left h1]
    have hL1 : (1 : ℝ) ≤ ((encGraphParam x).length : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (encGraphParam x).length]
    push_cast
    nlinarith
  · rw [ite_eq_right h1]
    set n := (normalizeGraph x.1).vertices.length
    have hcb : clampedBudget (normalizeGraph x.1) x.2 = x.2 := by
      rw [clampedBudget_eq_min]; omega
    rw [hcb, sqrtPlusOne_eq]
    set s := Nat.sqrt x.2 + 1
    have hs_real : (s : ℝ) ≤ 2 * Real.sqrt ((x.2 : ℝ) + 1) := by
      have hsq : (Nat.sqrt x.2 : ℝ) ≤ Real.sqrt ((x.2 : ℝ) + 1) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
        have hnat : Nat.sqrt x.2 * Nat.sqrt x.2 ≤ x.2 := Nat.sqrt_le x.2
        have hr : (Nat.sqrt x.2 : ℝ) * (Nat.sqrt x.2 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hnat
        nlinarith
      dsimp only [s]; push_cast; linarith
    by_cases h2 : n < 7 * q * s
    · rw [ite_eq_left h2]
      by_cases h3 : (n == 0) = true
      · rw [ite_eq_left h3]
        have hL1 : (1 : ℝ) ≤ ((encGraphParam x).length : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (encGraphParam x).length]
        have h2E_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ E := by
          have hE1 : (1 : ℝ) ≤ E := by
            have hC1 : (1 : ℝ) ≤ (C : ℝ) := by dsimp only [C]; norm_cast; omega
            calc (1 : ℝ) = 1 * 1 * 1 := by ring
              _ ≤ (C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2) :=
                mul_le_mul (mul_le_mul hC1 hsqrt1 (by norm_num) (by positivity))
                  hlog1 (by norm_num) (by positivity)
          calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
            _ ≤ (2 : ℝ) ^ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE1
        push_cast
        nlinarith
      · rw [ite_eq_right h3]
        have hbase_nat : 7 * q * s ≤ (x.2 + 2) ^ (14 * q + 1) := by
          have hs_le_k : s ≤ x.2 + 2 := by
            have := Nat.sqrt_le_self x.2
            dsimp only [s]; omega
          have h14 : 7 * q ≤ (x.2 + 2) ^ (14 * q) := by
            calc 7 * q ≤ 14 * q := by omega
              _ ≤ 2 ^ (14 * q) := nat_le_two_pow (14 * q)
              _ ≤ (x.2 + 2) ^ (14 * q) := Nat.pow_le_pow_left (by omega) _
          calc 7 * q * s ≤ (x.2 + 2) ^ (14 * q) * (x.2 + 2) := Nat.mul_le_mul h14 hs_le_k
            _ = (x.2 + 2) ^ (14 * q + 1) := by rw [pow_succ]
        have hnn_nat : n ^ n ≤ (x.2 + 2) ^ ((14 * q + 1) * (7 * q * s)) := by
          calc n ^ n ≤ (7 * q * s) ^ n := Nat.pow_le_pow_left (by omega) n
            _ ≤ (7 * q * s) ^ (7 * q * s) := Nat.pow_le_pow_right (by nlinarith) (by omega)
            _ ≤ ((x.2 + 2) ^ (14 * q + 1)) ^ (7 * q * s) := Nat.pow_le_pow_left hbase_nat _
            _ = (x.2 + 2) ^ ((14 * q + 1) * (7 * q * s)) := (pow_mul _ _ _).symm
        have hnn_r : ((n ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (E - 1) := by
          have hcast : ((n ^ n : ℕ) : ℝ) ≤
              ((x.2 : ℝ) + 2) ^ (((14 * q + 1) * (7 * q * s) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            exact_mod_cast hnn_nat
          have hlogeq : ((x.2 : ℝ) + 2) ^ (((14 * q + 1) * (7 * q * s) : ℕ) : ℝ) =
              (2 : ℝ) ^ (Real.logb 2 ((x.2 : ℝ) + 2) *
                (((14 * q + 1) * (7 * q * s) : ℕ) : ℝ)) := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          have hexp : Real.logb 2 ((x.2 : ℝ) + 2) *
              (((14 * q + 1) * (7 * q * s) : ℕ) : ℝ) ≤ E - 1 := by
            have hcoef : (((14 * q + 1) * (7 * q * s) : ℕ) : ℝ) ≤
                ((14 * q * (14 * q + 1) : ℕ) : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) := by
              push_cast
              have hnonneg : (0 : ℝ) ≤ ((14 * q + 1 : ℕ) : ℝ) * (7 * (q : ℝ)) := by positivity
              have := mul_le_mul_of_nonneg_left hs_real hnonneg
              push_cast at this
              linarith
            have hEsub : ((14 * q * (14 * q + 1) : ℕ) : ℝ) *
                Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2) ≤ E - 1 := by
              have hCeq : (C : ℝ) = ((14 * q * (14 * q + 1) : ℕ) : ℝ) + 1 := by
                dsimp only [C]; push_cast; ring
              dsimp only [E]
              rw [hCeq]
              nlinarith
            have := mul_le_mul_of_nonneg_left hcoef
              (by linarith : (0 : ℝ) ≤ Real.logb 2 ((x.2 : ℝ) + 2))
            linarith
          calc ((n ^ n : ℕ) : ℝ)
              ≤ (2 : ℝ) ^ (Real.logb 2 ((x.2 : ℝ) + 2) *
                  (((14 * q + 1) * (7 * q * s) : ℕ) : ℝ)) := hlogeq ▸ hcast
            _ ≤ (2 : ℝ) ^ (E - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        have h2E_half : (2 : ℝ) ^ (E - 1) + 1 ≤ (2 : ℝ) ^ E := by
          have hE1 : (1 : ℝ) ≤ E := by
            have hC1 : (1 : ℝ) ≤ (C : ℝ) := by dsimp only [C]; norm_cast; omega
            calc (1 : ℝ) = 1 * 1 * 1 := by ring
              _ ≤ (C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2) :=
                mul_le_mul (mul_le_mul hC1 hsqrt1 (by norm_num) (by positivity))
                  hlog1 (by norm_num) (by positivity)
          have hhalf : (2 : ℝ) ^ E = 2 * (2 : ℝ) ^ (E - 1) := by
            calc (2 : ℝ) ^ E = (2 : ℝ) ^ (1 + (E - 1)) := by ring_nf
              _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (E - 1) := Real.rpow_add (by norm_num) 1 (E - 1)
              _ = 2 * (2 : ℝ) ^ (E - 1) := by rw [Real.rpow_one]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (E - 1) := Real.one_le_rpow (by norm_num) (by linarith)
          linarith
        have hL1 : (1 : ℝ) ≤ ((encGraphParam x).length : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (encGraphParam x).length]
        have hsum : ((n ^ n : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ E := by linarith
        nlinarith
    · rw [ite_eq_right h2]
      have hpow_nat : (2 * q) ^ (2 * s) ≤ 2 ^ (4 * q * s) := by
        calc (2 * q) ^ (2 * s) ≤ (2 ^ (2 * q)) ^ (2 * s) :=
              Nat.pow_le_pow_left (nat_le_two_pow (2 * q)) (2 * s)
          _ = 2 ^ (2 * q * (2 * s)) := (pow_mul 2 (2 * q) (2 * s)).symm
          _ = 2 ^ (4 * q * s) := by congr 1; ring
      have hpow_r : (((2 * q) ^ (2 * s) : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by
        have h1 : (((2 * q) ^ (2 * s) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 * q * s : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hpow_nat
        have hexp : ((4 * q * s : ℕ) : ℝ) ≤ E := by
          have h8 : ((4 * q * s : ℕ) : ℝ) ≤ (8 * (q : ℝ)) * Real.sqrt ((x.2 : ℝ) + 1) := by
            push_cast
            have := mul_le_mul_of_nonneg_left hs_real (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))
            linarith
          have h8C : (8 * (q : ℝ)) ≤ (C : ℝ) := by
            dsimp only [C]; norm_cast; nlinarith
          calc ((4 * q * s : ℕ) : ℝ)
              ≤ (8 * (q : ℝ)) * Real.sqrt ((x.2 : ℝ) + 1) := h8
            _ ≤ (C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right h8C (Real.sqrt_nonneg _)
            _ = (C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * 1 := by ring
            _ ≤ E := mul_le_mul_of_nonneg_left hlog1 (by positivity)
        exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
      have hn_r : (n : ℝ) ≤ ((encGraphParam x).length : ℝ) := by exact_mod_cast hlen_ge
      have hprod : ((n * (2 * q) ^ (2 * s) : ℕ) : ℝ) ≤
          ((encGraphParam x).length : ℝ) * (2 : ℝ) ^ E := by
        rw [Nat.cast_mul]
        exact mul_le_mul hn_r hpow_r (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      nlinarith

/-- Core subexponential multi-tape TM theorem for the `q`-parameterized dense `UCED` decider. -/
theorem denseDecider_subexp_computableInO {q : ℕ} (hq : 1 ≤ q) :
    ∃ (C e : ℕ) (t S : Graph × ℕ → ℕ),
      ComputableInO (denseDecider q) encGraphParam encBool t S ∧
      ∀ x : Graph × ℕ,
        (t x : ℝ) ≤ (C : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)) := by
  obtain ⟨dn, _, hn⟩ := (computableInPolyTime_denseSteps q).exists_degree
  obtain ⟨di, _, hi⟩ := (computableInPolyTime_denseInit q).exists_degree
  obtain ⟨ds, _, hs⟩ := (computableInPolyTime_denseStep q).exists_degree
  have hreadPT : ComputableInPolyTime (fun st : DenseState => st.2.2) encDenseState encBool :=
    (snd encNat encBool).comp (snd _ _)
  obtain ⟨da, _, ha⟩ := hreadPT.exists_degree
  let L : Graph × ℕ → ℕ := fun x => 16 * ((encGraphParam x).length + 1) ^ 3
  have hL_ge : ∀ x : Graph × ℕ, (encGraph (normalizeGraph x.1)).length ≤ L x := by
    intro x
    have h1 := length_encGraph_normalizeGraph_le x.1
    have h2 : x.1.distinctVertices.length ≤ x.1.vertices.length := by
      rw [Graph.length_distinctVertices]; exact List.toFinset_card_le x.1.vertices
    have h3 : x.1.vertices.length ≤ (encGraph x.1).length := by
      have ha' := length_le_length_encList encNat x.1.vertices
      change x.1.vertices.length ≤ (encPair (encList encNat) (encList (encPair encNat encNat))
        (x.1.vertices, x.1.edges)).length
      rw [length_encPair]; dsimp only; omega
    have h4 : (encGraph x.1).length ≤ (encGraphParam x).length := by
      simp_rw [encGraphParam_def]; rw [length_encPair]; omega
    exact le_trans h1 (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3))
  have hV_le : ∀ x : Graph × ℕ, (normalizeGraph x.1).vertices.length ≤ L x := by
    intro x
    have h1 : (normalizeGraph x.1).vertices.length ≤ (encGraph (normalizeGraph x.1)).length := by
      have ha' := length_le_length_encList encNat (normalizeGraph x.1).vertices
      change (normalizeGraph x.1).vertices.length ≤
        (encPair (encList encNat) (encList (encPair encNat encNat))
          ((normalizeGraph x.1).vertices, (normalizeGraph x.1).edges)).length
      rw [length_encPair]; dsimp only; omega
    exact le_trans h1 (hL_ge x)
  have hm_le : ∀ x : Graph × ℕ, edgeCountNat (normalizeGraph x.1) ≤ L x * L x := by
    intro x
    exact le_trans (edgeCountNat_le_sq_dense (normalizeGraph x.1))
      (Nat.mul_le_mul (hV_le x) (hV_le x))
  let D : Graph × ℕ → ℕ := fun x => L x * L x + 4 * q * (L x + 1) + 2
  have hsteps_len : ∀ x : Graph × ℕ, (encNat (denseSteps q x)).length ≤ D x := fun x =>
    denseSteps_bitlength_le q x (hV_le x) (hm_le x)
  let B : Graph × ℕ → ℕ := fun x => 16 * (L x + L x * L x + D x + 4)
  have hstate : ∀ x t, t ≤ denseSteps q x →
      (encDenseState ((denseStep q)^[t] (denseInit q x))).length ≤ B x := by
    intro x t ht
    have hcfg := denseStep_iterate_cfg q (denseInit q x) t
    have hcnt := denseStep_iterate_counter_le q (denseInit q x) t
    have hcnt0 : (denseInit q x).2.1 = 0 := by
      simp_rw [denseInit_def]; by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2 <;> simp [h]
    rw [hcnt0, zero_add] at hcnt
    have ht_len : (encNat ((denseStep q)^[t] (denseInit q x)).2.1).length ≤ D x :=
      le_trans (length_encNat_le_of_le (le_trans hcnt ht)) (hsteps_len x)
    have hG_len : (encGraph ((denseStep q)^[t] (denseInit q x)).1.1.1).length ≤ L x := by
      rw [hcfg]
      have hG0 : (denseInit q x).1.1.1 = normalizeGraph x.1 := by
        simp_rw [denseInit_def]; by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2 <;> simp [h]
      rw [hG0]; exact hL_ge x
    have hkU_len : (encUnary ((denseStep q)^[t] (denseInit q x)).1.1.2).length ≤ L x * L x := by
      rw [hcfg, show (encUnary (denseInit q x).1.1.2).length = (denseInit q x).1.1.2 from
        List.length_replicate]
      rw [denseInit_def]; dsimp only
      by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2
      · rw [ite_eq_left h]; simp
      · rw [ite_eq_right h]; dsimp only
        rw [clampedBudget_eq_min]; exact le_trans (min_le_left _ _) (hm_le x)
    have hs_len : (encUnary ((denseStep q)^[t] (denseInit q x)).1.2.1).length ≤ L x + 1 := by
      rw [hcfg, show (encUnary (denseInit q x).1.2.1).length = (denseInit q x).1.2.1 from
        List.length_replicate]
      rw [denseInit_def]; dsimp only
      by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2
      · rw [ite_eq_left h]; dsimp only; omega
      · rw [ite_eq_right h]; dsimp only
        rw [sqrtPlusOne_eq]
        have hkU_le : clampedBudget (normalizeGraph x.1) x.2 ≤ L x * L x := by
          rw [clampedBudget_eq_min]; exact le_trans (min_le_left _ _) (hm_le x)
        have hsq : Nat.sqrt (clampedBudget (normalizeGraph x.1) x.2) ≤ L x :=
          (Nat.sqrt_le_sqrt hkU_le).trans_eq (Nat.sqrt_eq (L x))
        omega
    have hblk_len : (encNat ((denseStep q)^[t] (denseInit q x)).1.2.2).length ≤ D x := by
      rw [hcfg]
      rw [denseInit_def]; dsimp only
      by_cases h : edgeCountNat (normalizeGraph x.1) ≤ x.2
      · rw [ite_eq_left h]; dsimp only [D]; rw [length_encNat_eq_size]; simp
      · rw [ite_eq_right h]; dsimp only
        have hs_le : sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2) ≤ L x + 1 := by
          rw [sqrtPlusOne_eq]
          have hkU_le : clampedBudget (normalizeGraph x.1) x.2 ≤ L x * L x := by
            rw [clampedBudget_eq_min]; exact le_trans (min_le_left _ _) (hm_le x)
          have hsq : Nat.sqrt (clampedBudget (normalizeGraph x.1) x.2) ≤ L x :=
            (Nat.sqrt_le_sqrt hkU_le).trans_eq (Nat.sqrt_eq (L x))
          omega
        have hpow : (2 * q) ^ (2 * sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2)) <
            2 ^ D x := by
          calc (2 * q) ^ (2 * sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2))
              ≤ (2 ^ (2 * q)) ^ (2 * sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2)) :=
                Nat.pow_le_pow_left (nat_le_two_pow (2 * q)) _
            _ = 2 ^ (4 * q * sqrtPlusOne (clampedBudget (normalizeGraph x.1) x.2)) := by
                rw [← pow_mul]; congr 1; ring
            _ ≤ 2 ^ (4 * q * (L x + 1)) := Nat.pow_le_pow_right (by omega)
                (Nat.mul_le_mul_left (4 * q) hs_le)
            _ < 2 ^ D x := Nat.pow_lt_pow_right (by omega) (by dsimp only [D]; omega)
        rw [length_encNat_eq_size]
        exact Nat.size_le.mpr hpow
    have hbool_len : (encBool ((denseStep q)^[t] (denseInit q x)).2.2).length = 1 := by
      cases ((denseStep q)^[t] (denseInit q x)).2.2 <;> rfl
    simp only [encDenseState_def, length_encPair, hbool_len]
    dsimp only [B]
    omega
  let R : Graph × ℕ → ℕ := fun x => (B x + 1) ^ ds
  have hround : ∀ x t, t ≤ denseSteps q x →
      ((encDenseState ((denseStep q)^[t] (denseInit q x))).length + 1) ^ ds ≤ R x :=
    fun x t ht => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate x t ht) 1) ds
  have hiter := ha.inO.comp (ComputableInO.iterate hn.inO hi.inO hs.inO hround hround hstate)
  have hpoly : PolyBounded (fun x => (encGraphParam x).length)
      (fun x =>
        ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (B x + 1) ^ da +
        ((encGraphParam x).length + 1) * (R x + B x + (D x + 1) ^ 2)) := by
    dsimp only [R, B, D, L]
    growth_poly
  obtain ⟨Cp, Ep, hCp⟩ := hpoly.exists_le
  let C0 : ℕ := 14 * q * (14 * q + 1) + 1
  let C : ℕ := max Cp C0
  refine ⟨C, Ep, _, _, hiter, fun x => ?_⟩
  set E0 : ℝ := (C0 : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)
  set E : ℝ := (C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)
  have hlog_nn : 0 ≤ Real.logb 2 ((x.2 : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) x.2])
  have hE0_le_E : E0 ≤ E := by
    have hC0 : (C0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_right Cp C0
    dsimp only [E0, E]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC0 (Real.sqrt_nonneg _)) hlog_nn
  have h2E_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) (by positivity)
  have hsteps_r : ((denseSteps q x : ℝ) + 1) ≤
      (((encGraphParam x).length : ℝ) + 1) * (2 : ℝ) ^ E := by
    calc ((denseSteps q x : ℝ) + 1)
        ≤ (((encGraphParam x).length : ℝ) + 1) * (2 : ℝ) ^ E0 := denseSteps_subexp_bound hq x
      _ ≤ (((encGraphParam x).length : ℝ) + 1) * (2 : ℝ) ^ E :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE0_le_E)
            (by positivity)
  have hst := hstate x (denseSteps q x) le_rfl
  have hda : ((encDenseState ((denseStep q)^[denseSteps q x] (denseInit q x))).length + 1) ^ da ≤
      (B x + 1) ^ da :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hst 1) da
  have hsl : ((encNat (denseSteps q x)).length + 1) ^ 2 ≤ (D x + 1) ^ 2 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (hsteps_len x) 1) 2
  set A1 : ℕ := ((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
    (B x + 1) ^ da
  set A2 : ℕ := R x + B x + (D x + 1) ^ 2
  have hstep_le :
      (((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (denseSteps q x + 1) * (R x + B x + ((encNat (denseSteps q x)).length + 1) ^ 2)) +
        ((encDenseState ((denseStep q)^[denseSteps q x] (denseInit q x))).length + 1) ^ da ≤
      A1 + (denseSteps q x + 1) * A2 := by
    have hmul := Nat.mul_le_mul_left (denseSteps q x + 1) (Nat.add_le_add_left hsl (R x + B x))
    dsimp only [A1, A2]; omega
  have hstep_r :
      (((((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
        (denseSteps q x + 1) * (R x + B x + ((encNat (denseSteps q x)).length + 1) ^ 2)) +
        ((encDenseState ((denseStep q)^[denseSteps q x] (denseInit q x))).length + 1) ^ da : ℕ) :
        ℝ) ≤
      (A1 : ℝ) + ((denseSteps q x : ℝ) + 1) * (A2 : ℝ) := by
    have h := Nat.cast_le (α := ℝ).mpr hstep_le
    push_cast at h ⊢
    exact h
  have h1 : (A1 : ℝ) ≤ (A1 : ℝ) * (2 : ℝ) ^ E :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) h2E_ge1
  have h2 : ((denseSteps q x : ℝ) + 1) * (A2 : ℝ) ≤
      ((((encGraphParam x).length : ℝ) + 1) * (A2 : ℝ)) * (2 : ℝ) ^ E := by
    have h := mul_le_mul_of_nonneg_right hsteps_r (Nat.cast_nonneg A2)
    linarith
  have h3 : (A1 : ℝ) + (((encGraphParam x).length : ℝ) + 1) * (A2 : ℝ) ≤
      (C : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ Ep := by
    have h := Nat.cast_le (α := ℝ).mpr (hCp x)
    have hCpC : (Cp : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_left Cp C0
    dsimp only [A1, A2] at ⊢
    push_cast at h ⊢
    exact le_trans h (mul_le_mul_of_nonneg_right hCpC (by positivity))
  calc
    (((((encGraphParam x).length + 1) ^ dn + ((encGraphParam x).length + 1) ^ di +
      (denseSteps q x + 1) * (R x + B x + ((encNat (denseSteps q x)).length + 1) ^ 2)) +
      ((encDenseState ((denseStep q)^[denseSteps q x] (denseInit q x))).length + 1) ^ da : ℕ) : ℝ)
      ≤ (A1 : ℝ) + ((denseSteps q x : ℝ) + 1) * (A2 : ℝ) := hstep_r
    _ ≤ (A1 : ℝ) * (2 : ℝ) ^ E +
        ((((encGraphParam x).length : ℝ) + 1) * (A2 : ℝ)) * (2 : ℝ) ^ E := add_le_add h1 h2
    _ = ((A1 : ℝ) + (((encGraphParam x).length : ℝ) + 1) * (A2 : ℝ)) * (2 : ℝ) ^ E := by ring
    _ ≤ ((C : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ Ep) * (2 : ℝ) ^ E :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (C : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ Ep * (2 : ℝ) ^ E := by ring

/-- **Theorem `\ref{UCED on dense graphs}` (arbitrary real density `α > 0`)**:
For every fixed real `α > 0`, there is a deterministic multi-tape Turing machine deciding `UCED`
on all everywhere-`α`-dense graphs in subexponential time
`O((|x| + 1)^e * 2^(C * √(k + 1) * log₂(k + 2)))`. -/
theorem uced_dense_subexp_algorithm {α : ℝ} (hα : 0 < α) :
    ∃ (g : Graph × ℕ → Bool) (C e : ℕ) (t S : Graph × ℕ → ℕ),
      ComputableInO g encGraphParam encBool t S ∧
      (∀ x : Graph × ℕ, IsEverywhereAlphaDense x.1.induced α →
        (HasUCEDSolution x.1.induced x.2 ↔ g x = true)) ∧
      (∀ x : Graph × ℕ,
        (t x : ℝ) ≤ (C : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2))) := by
  let q : ℕ := max 1 ⌈1 / α⌉₊
  have hq : 1 ≤ q := le_max_left 1 _
  have h1q_le : (1 : ℝ) / (q : ℝ) ≤ α := by
    have hq_ge : (1 / α) ≤ (q : ℝ) :=
      le_trans (Nat.le_ceil (1 / α)) (by exact_mod_cast le_max_right 1 ⌈1 / α⌉₊)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hq_pos]
    have h1 : 1 ≤ α * (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq_ge (le_of_lt hα)
      rwa [mul_one_div_cancel (ne_of_gt hα)] at this
    linarith
  obtain ⟨C, e, t, S, hcomp, htime⟩ := denseDecider_subexp_computableInO hq
  refine ⟨denseDecider q, C, e, t, S, hcomp, ?_, htime⟩
  intro x hdense
  have hdense_q : IsEverywhereAlphaDense x.1.induced (1 / (q : ℝ)) := fun v =>
    le_trans (mul_le_mul_of_nonneg_right h1q_le (Nat.cast_nonneg _)) (hdense v)
  exact denseDecider_eq_true_iff_of_dense hq hdense_q

private theorem sqrt_mul_logb_le_linear {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ,
      C * Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2) ≤ δ * (k : ℝ) + (K : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := C * (4 / Real.log 2)
  have hA_nn : 0 ≤ A := by positivity
  let M : ℝ := max 1 ((A / δ) ^ 4)
  have hM1 : 1 ≤ M := le_max_left 1 _
  let K : ℕ := ⌈A * M + 2 * δ⌉₊
  refine ⟨K, fun k => ?_⟩
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog_bound : Real.logb 2 ((k : ℝ) + 2) ≤ (4 / Real.log 2) * ((k : ℝ) + 2) ^ (1 / 4 : ℝ) := by
    have hpow_pos : (0 : ℝ) < ((k : ℝ) + 2) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hk2_pos _
    have h1 := Real.log_le_sub_one_of_pos hpow_pos
    rw [Real.log_rpow hk2_pos] at h1
    have h2 : Real.log ((k : ℝ) + 2) ≤ 4 * ((k : ℝ) + 2) ^ (1 / 4 : ℝ) := by linarith
    rw [Real.logb, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2_pos]
    linarith
  have hsqrt_bound : Real.sqrt ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have hprod : C * Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2) ≤
      A * ((k : ℝ) + 2) ^ (3 / 4 : ℝ) := by
    have hmul : Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2) ≤
        ((k : ℝ) + 2) ^ (1 / 2 : ℝ) * ((4 / Real.log 2) * ((k : ℝ) + 2) ^ (1 / 4 : ℝ)) :=
      mul_le_mul hsqrt_bound hlog_bound
        (Real.logb_nonneg (by norm_num) (by linarith)) (by positivity)
    have hcomb : ((k : ℝ) + 2) ^ (1 / 2 : ℝ) * ((k : ℝ) + 2) ^ (1 / 4 : ℝ) =
        ((k : ℝ) + 2) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hk2_pos]; norm_num
    have hmul' := mul_le_mul_of_nonneg_left hmul hC
    calc C * Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2)
        = C * (Real.sqrt ((k : ℝ) + 1) * Real.logb 2 ((k : ℝ) + 2)) := by ring
      _ ≤ C * (((k : ℝ) + 2) ^ (1 / 2 : ℝ) *
            ((4 / Real.log 2) * ((k : ℝ) + 2) ^ (1 / 4 : ℝ))) := hmul'
      _ = A * (((k : ℝ) + 2) ^ (1 / 2 : ℝ) * ((k : ℝ) + 2) ^ (1 / 4 : ℝ)) := by
            dsimp only [A]; ring
      _ = A * ((k : ℝ) + 2) ^ (3 / 4 : ℝ) := by rw [hcomb]
  have hK_ge : A * M + 2 * δ ≤ (K : ℝ) := Nat.le_ceil _
  by_cases hsmall : (k : ℝ) + 2 ≤ M
  · have h34 : ((k : ℝ) + 2) ^ (3 / 4 : ℝ) ≤ M := by
      calc ((k : ℝ) + 2) ^ (3 / 4 : ℝ) ≤ ((k : ℝ) + 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk2_ge1 (by norm_num)
        _ = (k : ℝ) + 2 := Real.rpow_one _
        _ ≤ M := hsmall
    have hAM : A * ((k : ℝ) + 2) ^ (3 / 4 : ℝ) ≤ A * M :=
      mul_le_mul_of_nonneg_left h34 hA_nn
    have hdk : 0 ≤ δ * (k : ℝ) := by positivity
    linarith
  · push Not at hsmall
    have h4 : (A / δ) ^ 4 ≤ (k : ℝ) + 2 := le_trans (le_max_right 1 _) (le_of_lt hsmall)
    have hAd : A / δ ≤ ((k : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : ((A / δ) ^ 4) ^ (1 / 4 : ℝ) = A / δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    have hA_le : A ≤ δ * ((k : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      rwa [div_le_iff₀ hδ, mul_comm] at hAd
    have h34_mul : A * ((k : ℝ) + 2) ^ (3 / 4 : ℝ) ≤ δ * ((k : ℝ) + 2) := by
      calc A * ((k : ℝ) + 2) ^ (3 / 4 : ℝ)
          ≤ (δ * ((k : ℝ) + 2) ^ (1 / 4 : ℝ)) * ((k : ℝ) + 2) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right hA_le (by positivity)
        _ = δ * (((k : ℝ) + 2) ^ (1 / 4 : ℝ) * ((k : ℝ) + 2) ^ (3 / 4 : ℝ)) := by ring
        _ = δ * ((k : ℝ) + 2) := by rw [← Real.rpow_add hk2_pos]; norm_num
    have hAM_nn : 0 ≤ A * M := by positivity
    linarith

/-- **Theorem `\ref{UCED on dense graphs}` (rational density `p / q`, explicit subexponential
`DecidableInTimeO` bound)**: for any positive integers `p, q`, `DenseUCED (p / q)` is decidable
on a multi-tape Turing machine in time `O((|x| + 1)^e * 2^(C * √(k + 1) * log₂(k + 2)))`. -/
theorem denseUCED_rat_decidableInTimeO {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ (C e : ℕ), DecidableInTimeO (DenseUCED ((p : ℝ) / q)) encGraphParam fun x =>
      (((encGraphParam x).length : ℝ) + 1) ^ e *
        (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)) := by
  have hq1 : 1 ≤ q := hq
  obtain ⟨C, e, t, S, hcomp, htime⟩ := denseDecider_subexp_computableInO hq1
  have hrec0 : DecidableInTimeO {x : Graph × ℕ | denseDecider q x = true} encGraphParam fun x =>
      (C : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ e *
        (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)) :=
    DecidableInTimeO.of_computableInO hcomp (fun _ => Iff.rfl) htime
  have hrec : DecidableInTimeO {x : Graph × ℕ | denseDecider q x = true} encGraphParam fun x =>
      (((encGraphParam x).length : ℝ) + 1) ^ e *
        (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)) :=
    hrec0.mono C (fun x => by
      have hCnn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
      linarith [show (C : ℝ) * (((encGraphParam x).length : ℝ) + 1) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)) =
          (C : ℝ) * ((((encGraphParam x).length : ℝ) + 1) ^ e *
          (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2))) by ring])
      (fun _ => by positivity)
  have hset : DenseUCED ((p : ℝ) / q) =
      {x : Graph × ℕ | isEverywhereDenseRatBool p q x.1 = true} ∩
      {x : Graph × ℕ | denseDecider q x = true} := by
    ext x
    simp only [DenseUCED, Set.mem_inter_iff, Set.mem_ofPred_eq,
      isEverywhereDenseRatBool_eq_true_iff hq]
    constructor
    · intro ⟨hd, hs⟩
      have hd1 : IsEverywhereAlphaDense x.1.induced (1 / (q : ℝ)) := fun v => by
        have h1p : (1 : ℝ) / (q : ℝ) ≤ (p : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hp) (Nat.cast_nonneg q)
        exact le_trans (mul_le_mul_of_nonneg_right h1p (Nat.cast_nonneg _)) (hd v)
      exact ⟨hd, denseDecider_complete hq1 hd1 hs⟩
    · intro ⟨hd, hdec⟩
      exact ⟨hd, denseDecider_sound q x hdec⟩
  rw [hset]
  obtain ⟨e', hinter⟩ :=
    hrec.inter (computableInPolyTime_isEverywhereDenseRatBool p q) (fun _ => by positivity)
  refine ⟨C, e + e', hinter.mono 2 (fun x => ?_) (fun _ => by positivity)⟩
  set L : ℝ := ((encGraphParam x).length : ℝ) + 1
  set E : ℝ := (C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)
  have hL1 : 1 ≤ L := by
    dsimp only [L]; linarith [Nat.cast_nonneg (α := ℝ) (encGraphParam x).length]
  have hE_nn : 0 ≤ E :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg C) (Real.sqrt_nonneg _))
      (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) x.2]))
  have h2E1 : (1 : ℝ) ≤ (2 : ℝ) ^ E := Real.one_le_rpow (by norm_num) hE_nn
  have he1 : L ^ e ≤ L ^ (e + e') := pow_le_pow_right₀ hL1 (Nat.le_add_right e e')
  have he2 : L ^ e' ≤ L ^ (e + e') := pow_le_pow_right₀ hL1 (Nat.le_add_left e' e)
  have hterm1 : L ^ e * (2 : ℝ) ^ E ≤ L ^ (e + e') * (2 : ℝ) ^ E :=
    mul_le_mul_of_nonneg_right he1 (by positivity)
  have hterm2 : L ^ e' ≤ L ^ (e + e') * (2 : ℝ) ^ E :=
    le_trans he2 (le_mul_of_one_le_right (by positivity) h2E1)
  have hprod_nn : (0 : ℝ) ≤ L ^ (e + e') * (2 : ℝ) ^ E := by positivity
  by_cases hcond : isEverywhereDenseRatBool p q x.1 = true
  · rw [ite_eq_left hcond]
    change L ^ e * (2 : ℝ) ^ E + L ^ e' ≤ ((2 : ℕ) : ℝ) * (L ^ (e + e') * (2 : ℝ) ^ E) + (2 : ℕ)
    push_cast
    linarith
  · rw [ite_eq_right hcond]
    change 0 + L ^ e' ≤ ((2 : ℕ) : ℝ) * (L ^ (e + e') * (2 : ℝ) ^ E) + (2 : ℕ)
    push_cast
    linarith

/-- **Theorem `\ref{UCED on dense graphs}` (`DecidableInSubexpTime` form)**:
for any positive integers `p, q`, `DenseUCED (p / q)` is decidable in subexponential time
parameterized by the edge-deletion budget `k`. -/
theorem denseUCED_rat_decidableInSubexpTime {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    DecidableInSubexpTime (DenseUCED ((p : ℝ) / q)) encGraphParam Prod.snd := by
  obtain ⟨C, e, htime⟩ := denseUCED_rat_decidableInTimeO hp hq
  intro δ hδ
  obtain ⟨K, hK⟩ := sqrt_mul_logb_le_linear (Nat.cast_nonneg C) hδ
  refine ⟨e, htime.mono (2 ^ K) (fun x => ?_) (fun _ => by positivity)⟩
  have hexp : (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2)) ≤
      (2 : ℝ) ^ (K : ℝ) * (2 : ℝ) ^ (δ * (x.2 : ℝ)) := by
    calc (2 : ℝ) ^ ((C : ℝ) * Real.sqrt ((x.2 : ℝ) + 1) * Real.logb 2 ((x.2 : ℝ) + 2))
        ≤ (2 : ℝ) ^ (δ * (x.2 : ℝ) + (K : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (hK x.2)
      _ = (2 : ℝ) ^ (δ * (x.2 : ℝ)) * (2 : ℝ) ^ (K : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = (2 : ℝ) ^ (K : ℝ) * (2 : ℝ) ^ (δ * (x.2 : ℝ)) := by ring
  have h2K : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_natCast]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hexp
    (by positivity : (0 : ℝ) ≤ (((encGraphParam x).length : ℝ) + 1) ^ e)
  have hnonneg : (0 : ℝ) ≤ ((2 ^ K : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [h2K] at hnonneg ⊢
  linarith [show (((encGraphParam x).length : ℝ) + 1) ^ e *
      ((2 : ℝ) ^ (K : ℝ) * (2 : ℝ) ^ (δ * (x.2 : ℝ))) =
      (2 : ℝ) ^ (K : ℝ) * ((2 : ℝ) ^ (δ * (x.2 : ℝ)) *
      (((encGraphParam x).length : ℝ) + 1) ^ e) by ring]

end Papers.arxiv_2404_10023
