module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Yirka, "Even quantum advice is
   unlikely to solve PP", arXiv:2403.09994 (v2), https://arxiv.org/abs/2403.09994, DOI:
   https://doi.org/10.4086/toc.2025.v021a007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09994.TestOneTrace

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic `TestOne` Soundness Bridge and Honest LFKN Transcript Completeness

Bridges the concrete deterministic trace in `Papers.arxiv_2403_09994.TestOneTrace` to the
abstract quantum LFKN soundness theorem `testOneAcceptSq_soundness` via
`sum_testOneFinalOk_eq_testOneAcceptSq`, and proves deterministic completeness of the honest
transcript (`honestRecFn`, `testOneFinalOk_honest`), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

/-! ### 4. Flattened recorded answers and exact algebraic bridge to `testOneAcceptSq` -/

/-- Flatten a tuple `ys : Fin M → (Fin bP → Bool)` of `M` `bP`-bit query answers into a single
`M * bP`-bit list. -/
@[expose] def flattenRec {M bP : ℕ} (ys : Fin M → (Fin bP → Bool)) : List Bool :=
  (List.range M).flatMap fun q ↦ if h : q < M then List.ofFn (ys ⟨q, h⟩) else []

theorem length_flattenRec {M bP : ℕ} (ys : Fin M → (Fin bP → Bool)) :
    (flattenRec ys).length = M * bP := by
  have hgen : ∀ k ≤ M,
      ((List.range k).flatMap fun q ↦ if h : q < M then List.ofFn (ys ⟨q, h⟩) else []).length =
        k * bP := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (by omega), dite_eq_left (by omega), List.length_ofFn]; ring
  exact hgen M le_rfl

theorem getD_flattenRec {M bP : ℕ} (ys : Fin M → (Fin bP → Bool)) {q j : ℕ}
    (hq : q < M) (hj : j < bP) :
    (flattenRec ys).getD (q * bP + j) false = ys ⟨q, hq⟩ ⟨j, hj⟩ := by
  have hpref (k : ℕ) (hk : k ≤ M) :
      ((List.range k).flatMap fun i ↦ if h : i < M then List.ofFn (ys ⟨i, h⟩) else []).length =
        k * bP := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        ih (by omega), dite_eq_left (by omega), List.length_ofFn]; ring
  have hsplit : List.range M = List.range q ++ [q] ++
      (List.range (M - (q + 1))).map (q + 1 + ·) := by
    apply List.ext_getElem (by simp; omega)
    intro u hu1 hu2; rw [List.getElem_range]
    by_cases h1 : u < q
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_range]
    · by_cases h2 : u = q
      · subst h2; rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton,
          List.getElem_map, List.getElem_range]; omega
  unfold flattenRec
  rw [hsplit, List.flatMap_append, List.flatMap_append, List.flatMap_singleton, dite_eq_left hq]
  simp only [List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [hpref q hq.le]; omega), hpref q hq.le,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hj]),
    List.getElem?_eq_getElem (by simp [hj]), List.getElem_ofFn, Option.getD_some]

theorem flattenRec_finOne {bP : ℕ} (y : Fin bP → Bool) :
    flattenRec (fun _ : Fin 1 ↦ y) = List.ofFn y := by
  simp [flattenRec]

private lemma flattenRec_eq_of_getElem {M bP : ℕ} (ys : Fin M → (Fin bP → Bool))
    {l : List Bool} (hlen : l.length = M * bP)
    (hget : ∀ (q : ℕ) (hq : q < M) (j : ℕ) (hj : j < bP) (hu : q * bP + j < l.length),
      l[q * bP + j]'hu = ys ⟨q, hq⟩ ⟨j, hj⟩) :
    flattenRec ys = l := by
  apply List.ext_getElem (by rw [length_flattenRec, hlen])
  intro u hu1 hu2
  have hbP_pos : 0 < bP := by
    rw [length_flattenRec] at hu1
    by_contra h0; have hb0 : bP = 0 := by omega
    rw [hb0, mul_zero] at hu1; omega
  set q := u / bP; set j := u % bP
  have hu_eq : q * bP + j = u := by rw [mul_comm]; exact Nat.div_add_mod u bP
  have hj : j < bP := Nat.mod_lt u hbP_pos
  have hq : q < M := (Nat.div_lt_iff_lt_mul hbP_pos).mpr (by rwa [length_flattenRec] at hu1)
  have hL := getD_flattenRec ys hq hj
  rw [hu_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu1, Option.getD_some] at hL
  have hR := hget q hq j hj (hu_eq.symm ▸ hu2)
  have hR' : l[u]'hu2 = ys ⟨q, hq⟩ ⟨j, hj⟩ := by
    simpa [hu_eq] using hR
  exact hL.trans hR'.symm

theorem flattenRec_eq_append {M₁ M₂ bP : ℕ}
    (y₁ : Fin M₁ → (Fin bP → Bool)) (y₂ : Fin M₂ → (Fin bP → Bool)) :
    flattenRec (fun i : Fin (M₁ + M₂) ↦
        if h : i.val < M₁ then y₁ ⟨i.val, h⟩ else y₂ ⟨i.val - M₁, by omega⟩) =
      flattenRec y₁ ++ flattenRec y₂ := by
  refine flattenRec_eq_of_getElem _
    (by rw [List.length_append, length_flattenRec, length_flattenRec]; ring)
    fun q hq j hj hu ↦ ?_
  by_cases hq1 : q < M₁
  · have hu_lt : q * bP + j < (flattenRec y₁).length := by
      rw [length_flattenRec]
      have h1 : (q + 1) * bP ≤ M₁ * bP := Nat.mul_le_mul_right bP hq1
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [dite_eq_left hq1, List.getElem_append_left hu_lt]
    have hg := getD_flattenRec y₁ hq1 hj
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, Option.getD_some] at hg
  · have hu_ge : (flattenRec y₁).length ≤ q * bP + j := by
      rw [length_flattenRec]
      have h1 : M₁ * bP ≤ q * bP := Nat.mul_le_mul_right bP (by omega)
      omega
    rw [dite_eq_right hq1, List.getElem_append_right hu_ge]
    have hsub_eq : (q - M₁) * bP + j = q * bP + j - (flattenRec y₁).length := by
      rw [length_flattenRec, Nat.sub_mul]
      have h1 : M₁ * bP ≤ q * bP := Nat.mul_le_mul_right bP (by omega)
      omega
    have hg := getD_flattenRec y₂ (show q - M₁ < M₂ by omega) hj
    rwa [hsub_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_append] at hu; omega), Option.getD_some] at hg

private lemma getD_append_left_of_lt {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma getD_append_right_of_le {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

private lemma decRecVal_append_flattenRec {bP M : ℕ} {r_pref : List Bool} {k : ℕ}
    (hlen : r_pref.length = k * bP) (ys : Fin M → (Fin bP → Bool)) {a : ℕ} (ha : a < M) :
    decRecVal bP (k + a) (r_pref ++ flattenRec ys) = ofBits (List.ofFn (ys ⟨a, ha⟩)) := by
  refine decRecVal_of_getD fun j hj ↦ ?_
  rw [getD_append_right_of_le (by rw [hlen, Nat.add_mul]; omega), hlen,
    show (k + a) * bP + j - k * bP = a * bP + j by rw [Nat.add_mul]; omega,
    getD_flattenRec ys ha hj]

private def ofFn_split_equiv (a b : ℕ) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun f := (fun i ↦ f ⟨i.val, by omega⟩, fun j ↦ f ⟨a + j.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv f := funext fun i ↦ by
    by_cases h : i.val < a
    · simp [h]
    · simp only [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp only [show ¬ (a + j.val < a) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left])

private lemma list_ofFn_split {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    List.ofFn ((ofFn_split_equiv a b).symm (u, v)) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  rw [List.getElem_ofFn]
  dsimp only [ofFn_split_equiv, Equiv.coe_fn_symm_mk]
  by_cases h : i < a
  · rw [dite_eq_left h, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
  · rw [dite_eq_right h, List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]

private def finTuple_split_equiv {α : Type*} (a b : ℕ) :
    (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun f := (fun i ↦ f ⟨i.val, by omega⟩, fun j ↦ f ⟨a + j.val, by omega⟩)
  invFun p i := if h : i.val < a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv f := funext fun i ↦ by
    by_cases h : i.val < a
    · simp [h]
    · simp only [dite_eq_right h]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := Prod.ext
    (funext fun i ↦ by simp [i.2])
    (funext fun j ↦ by simp only [show ¬ (a + j.val < a) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left])

/-- **Exact algebraic bridge** equating the uniform challenge average of `testOneFinalOk`-filtered
sequential query norms with `testOneAcceptSq`. -/
theorem sum_testOneFinalOk_eq_testOneAcceptSq {W N bP p s_p s_mat s_r : ℕ}
    (hN : 1 ≤ N) (hp : 0 < p)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (c_pm : Fin (s_p + N * N * s_mat) → Bool) (v : Qubits W) :
    ((2 : ℝ) ^ ((N - 1) * s_r))⁻¹ *
      ∑ c_R : Fin ((N - 1) * s_r) → Bool,
        ∑ ys : Fin (testOneNumQueries N) → (Fin bP → Bool),
          (if testOneFinalOk N bP p s_p s_mat s_r
              (List.ofFn c_pm ++ List.ofFn c_R) (flattenRec ys) = true then
            ‖applySeq (List.ofFn fun q : Fin (testOneNumQueries N) ↦
              Q (testOneQueryMatrix N bP p s_p s_mat s_r
                  (List.ofFn c_pm ++ List.ofFn c_R) (flattenRec ys) q.val) (ys q)) v‖ ^ 2
          else 0) =
      testOneAcceptSq p N bP s_r Q (decCoinMat N p s_p s_mat (List.ofFn c_pm)) v := by
  -- Reverse induction on `d` with `m + d = N - 1`.
  have hrev : ∀ d m, m + d = N - 1 →
      ∀ (c_pref r_pref : List Bool),
        c_pref.length = s_p + N * N * s_mat + m * s_r →
        r_pref.length = lfknRoundStart N m * bP →
        ∀ (w : Qubits W),
          ((2 : ℝ) ^ (d * s_r))⁻¹ *
            ∑ c_tail : Fin (d * s_r) → Bool,
              ∑ ys_tail : Fin (testOneNumQueries N - lfknRoundStart N m) → (Fin bP → Bool),
                (if testOneFinalOk N bP p s_p s_mat s_r
                    (c_pref ++ List.ofFn c_tail) (r_pref ++ flattenRec ys_tail) = true then
                  ‖applySeq (List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N m) ↦
                    Q (testOneQueryMatrix N bP p s_p s_mat s_r
                        (c_pref ++ List.ofFn c_tail) (r_pref ++ flattenRec ys_tail)
                        (lfknRoundStart N m + j.val)) (ys_tail j)) w‖ ^ 2
                else 0) =
            let st := lfknState N bP p s_p s_mat s_r c_pref r_pref m
            if st.2.2 = true then lfknAcceptSq p N bP s_r Q (d + 1) st.1 st.2.1 w else 0 := by
    intro d; induction d with
    | zero =>
      intro m hmd c_pref r_pref hc_len hr_len w
      have hm_eq : m = N - 1 := by omega
      subst hm_eq
      have hsub0 := testOneNumQueries_sub_last N
      have : IsEmpty (Fin (0 * s_r)) := ⟨fun i ↦ Nat.not_lt_zero i.val (by simpa using i.2)⟩
      have : IsEmpty (Fin (testOneNumQueries N - lfknRoundStart N (N - 1))) :=
        ⟨fun i ↦ Nat.not_lt_zero i.val (hsub0 ▸ i.2)⟩
      rw [zero_mul, pow_zero, inv_one, one_mul, Fintype.sum_unique, Fintype.sum_unique]
      have hr0 : ∀ f : Fin (testOneNumQueries N - lfknRoundStart N (N - 1)) → (Fin bP → Bool),
          flattenRec f = [] := fun _ ↦
        List.eq_nil_of_length_eq_zero (by rw [length_flattenRec, hsub0, zero_mul])
      have hops0 : ∀ g : Fin (testOneNumQueries N - lfknRoundStart N (N - 1)) →
          (Qubits W →ₗ[ℂ] Qubits W), List.ofFn g = [] := fun _ ↦
        List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hsub0])
      rw [hops0, List.ofFn_zero, hr0, List.append_nil, List.append_nil, applySeq_nil]
      exact ite_testOneFinalOk_eq_lfknAcceptSq_one N bP p s_p s_mat s_r Q c_pref r_pref w
    | succ d ih =>
      intro m hmd c_pref r_pref hc_len hr_len w
      have hm_lt : m < N - 1 := by omega
      have hNm : N - m = d + 2 := by omega
      have hlen_m : lfknRoundLen N m = (d + 1) ^ 2 + 1 :=
        lfknRoundLen_eq_sq_add_one (by omega)
      have hstart_succ : lfknRoundStart N (m + 1) = lfknRoundStart N m + lfknRoundLen N m :=
        lfknRoundStart_succ N m
      have hstart_le : lfknRoundStart N (m + 1) ≤ testOneNumQueries N :=
        lfknRoundStart_mono (by omega)
      have hrem_eq : testOneNumQueries N - lfknRoundStart N m =
          lfknRoundLen N m + (testOneNumQueries N - lfknRoundStart N (m + 1)) := by omega
      have hctail_eq : (d + 1) * s_r = s_r + d * s_r := by ring
      let eC : (Fin ((d + 1) * s_r) → Bool) ≃ (Fin s_r → Bool) × (Fin (d * s_r) → Bool) :=
        (Equiv.arrowCongr (finCongr hctail_eq)
          (Equiv.refl Bool)).trans (ofFn_split_equiv s_r (d * s_r))
      let eY : (Fin (testOneNumQueries N - lfknRoundStart N m) → (Fin bP → Bool)) ≃
          (Fin ((d + 1) ^ 2 + 1) → (Fin bP → Bool)) ×
            (Fin (testOneNumQueries N - lfknRoundStart N (m + 1)) → (Fin bP → Bool)) :=
        (Equiv.arrowCongr (finCongr (by rw [hrem_eq, hlen_m])) (Equiv.refl _)).trans
          (finTuple_split_equiv ((d + 1) ^ 2 + 1) (testOneNumQueries N - lfknRoundStart N (m + 1)))
      have heC_ofFn (c₀ : Fin s_r → Bool) (ct : Fin (d * s_r) → Bool) :
          List.ofFn (eC.symm (c₀, ct)) = List.ofFn c₀ ++ List.ofFn ct := by
        rw [← list_ofFn_split c₀ ct]
        apply List.ext_getElem (by simp [hctail_eq])
        intro i hi1 hi2
        rw [List.getElem_ofFn, List.getElem_ofFn]
        simp only [eC, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
          Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply,
          ofFn_split_equiv, Equiv.coe_fn_symm_mk, Fin.cast_mk]
      have heY_flat (y₀ : Fin ((d + 1) ^ 2 + 1) → (Fin bP → Bool))
          (yt : Fin (testOneNumQueries N - lfknRoundStart N (m + 1)) → (Fin bP → Bool)) :
          flattenRec (eY.symm (y₀, yt)) = flattenRec y₀ ++ flattenRec yt := by
        rw [← flattenRec_eq_append y₀ yt]
        apply List.ext_getElem (by rw [length_flattenRec, length_flattenRec]; rw [hrem_eq, hlen_m])
        intro u hu1 hu2
        have hbP_pos : 0 < bP := by
          rw [length_flattenRec] at hu1
          by_contra h0; have hb0 : bP = 0 := by omega
          rw [hb0, mul_zero] at hu1; omega
        set q := u / bP; set j := u % bP
        have hu_eq : q * bP + j = u := by rw [mul_comm]; exact Nat.div_add_mod u bP
        have hj : j < bP := Nat.mod_lt u hbP_pos
        have hq : q < testOneNumQueries N - lfknRoundStart N m :=
          (Nat.div_lt_iff_lt_mul hbP_pos).mpr (by rwa [length_flattenRec] at hu1)
        have hq2 : q < ((d + 1) ^ 2 + 1) + (testOneNumQueries N - lfknRoundStart N (m + 1)) := by
          rw [← hlen_m, ← hrem_eq]; exact hq
        have h1 := getD_flattenRec (eY.symm (y₀, yt)) hq hj
        have h2 := getD_flattenRec (fun i : Fin (((d + 1) ^ 2 + 1) +
            (testOneNumQueries N - lfknRoundStart N (m + 1))) ↦
            if h : i.val < (d + 1) ^ 2 + 1 then y₀ ⟨i.val, h⟩
            else yt ⟨i.val - ((d + 1) ^ 2 + 1), by have := i.2; omega⟩) hq2 hj
        rw [hu_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu1, Option.getD_some] at h1
        rw [hu_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu2, Option.getD_some] at h2
        rw [h1, h2]
        simp only [eY, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
          Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply,
          finTuple_split_equiv, Equiv.coe_fn_symm_mk, Fin.cast_mk]
      set st := lfknState N bP p s_p s_mat s_r c_pref r_pref m
      -- Rewrite the outer sums via `eC` and `eY` and split `applySeq`.
      rw [← Equiv.sum_comp eC.symm, Fintype.sum_prod_type]
      have hinner_rew (c₀ : Fin s_r → Bool) (ct : Fin (d * s_r) → Bool) :
          ∑ ys_tail : Fin (testOneNumQueries N - lfknRoundStart N m) → (Fin bP → Bool),
              (if testOneFinalOk N bP p s_p s_mat s_r
                  (c_pref ++ List.ofFn (eC.symm (c₀, ct))) (r_pref ++ flattenRec ys_tail) =
                    true then
                ‖applySeq (List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N m) ↦
                  Q (testOneQueryMatrix N bP p s_p s_mat s_r
                      (c_pref ++ List.ofFn (eC.symm (c₀, ct))) (r_pref ++ flattenRec ys_tail)
                      (lfknRoundStart N m + j.val)) (ys_tail j)) w‖ ^ 2
              else 0) =
            ∑ y₀ : Fin ((d + 1) ^ 2 + 1) → (Fin bP → Bool),
              ∑ yt : Fin (testOneNumQueries N - lfknRoundStart N (m + 1)) → (Fin bP → Bool),
                (if testOneFinalOk N bP p s_p s_mat s_r
                    ((c_pref ++ List.ofFn c₀) ++ List.ofFn ct)
                    ((r_pref ++ flattenRec y₀) ++ flattenRec yt) = true then
                  ‖applySeq (List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N (m +
                    1)) ↦
                    Q (testOneQueryMatrix N bP p s_p s_mat s_r
                        ((c_pref ++ List.ofFn c₀) ++ List.ofFn ct)
                        ((r_pref ++ flattenRec y₀) ++ flattenRec yt)
                        (lfknRoundStart N (m + 1) + j.val)) (yt j))
                    (applySeq (List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦
                      Q (padNatTable N (curveMatrixNat (d + 2) p st.1 (a.val + 1))) (y₀ a)) w)‖ ^ 2
                else 0) := by
        rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₀ _ ↦ Finset.sum_congr rfl fun yt _ ↦ ?_
        rw [heC_ofFn, heY_flat, ← List.append_assoc c_pref, ← List.append_assoc r_pref]
        congr 2
        have hlist_split :
            (List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N m) ↦
              Q (testOneQueryMatrix N bP p s_p s_mat s_r
                  ((c_pref ++ List.ofFn c₀) ++ List.ofFn ct)
                  ((r_pref ++ flattenRec y₀) ++ flattenRec yt)
                  (lfknRoundStart N m + j.val)) (eY.symm (y₀, yt) j)) =
            (List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦
              Q (padNatTable N (curveMatrixNat (d + 2) p st.1 (a.val + 1))) (y₀ a)) ++
            (List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N (m + 1)) ↦
              Q (testOneQueryMatrix N bP p s_p s_mat s_r
                  ((c_pref ++ List.ofFn c₀) ++ List.ofFn ct)
                  ((r_pref ++ flattenRec y₀) ++ flattenRec yt)
                  (lfknRoundStart N (m + 1) + j.val)) (yt j)) := by
          apply List.ext_getElem (by simp [hrem_eq, hlen_m]; omega)
          intro idx h1 h2
          rw [List.getElem_ofFn]
          by_cases hidx : idx < (d + 1) ^ 2 + 1
          · rw [List.getElem_append_left (by simp [hidx]), List.getElem_ofFn]
            have hy_eq : eY.symm (y₀, yt) ⟨idx, by simpa using h1⟩ = y₀ ⟨idx, hidx⟩ := by
              simp only [eY, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
                Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, finCongr_symm,
                finCongr_apply, finTuple_split_equiv, Equiv.coe_fn_symm_mk, Fin.cast_mk, hidx,
                ↓reduceDIte]
            rw [hy_eq]
            congr 1
            rw [testOneQueryMatrix_round hm_lt (by rw [hlen_m]; exact hidx)]
            have hst_c : lfknState N bP p s_p s_mat s_r
                ((c_pref ++ List.ofFn c₀) ++ List.ofFn ct)
                ((r_pref ++ flattenRec y₀) ++ flattenRec yt) m = st := by
              have h1' := lfknState_congr_coins (N := N) (bP := bP) (p := p) (s_p := s_p)
                (s_mat := s_mat) (s_r := s_r)
                (c₁ := (c_pref ++ List.ofFn c₀) ++ List.ofFn ct) (c₂ := c_pref)
                (recBits := (r_pref ++ flattenRec y₀) ++ flattenRec yt) m fun j hj ↦ by
                rw [List.append_assoc, getD_append_left_of_lt (by rw [hc_len]; exact hj)]
              have h2' := lfknState_congr_rec (N := N) (bP := bP) (p := p) (s_p := s_p)
                (s_mat := s_mat) (s_r := s_r) (coins := c_pref)
                (r₁ := (r_pref ++ flattenRec y₀) ++ flattenRec yt) (r₂ := r_pref) m fun j hj ↦ by
                rw [List.append_assoc, getD_append_left_of_lt (by rw [hr_len]; exact hj)]
              exact h1'.trans h2'
            rw [hst_c, hNm]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, List.getElem_ofFn]
            have hy_eq : eY.symm (y₀, yt) ⟨idx, by simpa using h1⟩ =
                yt ⟨idx - ((d + 1) ^ 2 + 1), by simp at h1; omega⟩ := by
              simp only [eY, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
                Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, finCongr_symm,
                finCongr_apply, finTuple_split_equiv, Equiv.coe_fn_symm_mk, Fin.cast_mk, hidx,
                ↓reduceDIte]
            rw [hy_eq, show lfknRoundStart N (m + 1) + (idx - ((d + 1) ^ 2 + 1)) =
              lfknRoundStart N m + idx by omega]
        rw [hlist_split, applySeq_append]
      simp_rw [hinner_rew]
      -- Swap `∑ ct` and `∑ y₀`, then swap `∑ c₀` and `∑ y₀`!
      have hswap1 (c₀ : Fin s_r → Bool) :
          ∑ ct : Fin (d * s_r) → Bool,
            ∑ y₀ : Fin ((d + 1) ^ 2 + 1) → (Fin bP → Bool),
              ∑ yt : Fin (testOneNumQueries N - lfknRoundStart N (m + 1)) → (Fin bP → Bool),
                (if testOneFinalOk N bP p s_p s_mat s_r
                    ((c_pref ++ List.ofFn c₀) ++ List.ofFn ct)
                    ((r_pref ++ flattenRec y₀) ++ flattenRec yt) = true then
                  ‖applySeq (List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N (m +
                    1)) ↦
                    Q (testOneQueryMatrix N bP p s_p s_mat s_r
                        ((c_pref ++ List.ofFn c₀) ++ List.ofFn ct)
                        ((r_pref ++ flattenRec y₀) ++ flattenRec yt)
                        (lfknRoundStart N (m + 1) + j.val)) (yt j))
                    (applySeq (List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦
                      Q (padNatTable N (curveMatrixNat (d + 2) p st.1 (a.val + 1))) (y₀ a)) w)‖ ^ 2
                else 0) =
          ∑ y₀ : Fin ((d + 1) ^ 2 + 1) → (Fin bP → Bool),
            ((2 : ℝ) ^ (d * s_r)) *
              (let st1 := lfknState N bP p s_p s_mat s_r
                (c_pref ++ List.ofFn c₀) (r_pref ++ flattenRec y₀) (m + 1)
               if st1.2.2 = true then
                 lfknAcceptSq p N bP s_r Q (d + 1) st1.1 st1.2.1
                   (applySeq (List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦
                     Q (padNatTable N (curveMatrixNat (d + 2) p st.1 (a.val + 1))) (y₀ a)) w)
               else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
        have hih := ih (m + 1) (by omega) (c_pref ++ List.ofFn c₀) (r_pref ++ flattenRec y₀)
          (by rw [List.length_append, hc_len, List.length_ofFn]; ring)
          (by rw [List.length_append, hr_len, length_flattenRec, hstart_succ, hlen_m]; ring)
          (applySeq (List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦
            Q (padNatTable N (curveMatrixNat (d + 2) p st.1 (a.val + 1))) (y₀ a)) w)
        have hpos : (2 : ℝ) ^ (d * s_r) ≠ 0 := by positivity
        rw [← hih, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      have hpow_split : ((2 : ℝ) ^ ((d + 1) * s_r))⁻¹ * ((2 : ℝ) ^ (d * s_r)) =
          ((2 : ℝ) ^ s_r)⁻¹ := by
        rw [hctail_eq, pow_add]; field_simp
      rw [Finset.mul_sum]
      rw [show d + 1 + 1 = d + 2 from rfl, lfknAcceptSq_add_two]
      have hst_step (c₀ : Fin s_r → Bool) (y₀ : Fin ((d + 1) ^ 2 + 1) → (Fin bP → Bool)) :
          lfknState N bP p s_p s_mat s_r (c_pref ++ List.ofFn c₀) (r_pref ++ flattenRec y₀) (m +
            1) =
            let msg := List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (y₀ a))
            let next := lfknRoundNext (d + 2) p st.1 msg (ofBits (List.ofFn c₀) % p)
            (next.1, next.2, st.2.2 && lfknRoundCheck (d + 2) p st.2.1 st.1 msg) := by
        rw [lfknState_succ hp]
        have hst_m : lfknState N bP p s_p s_mat s_r
            (c_pref ++ List.ofFn c₀) (r_pref ++ flattenRec y₀) m = st := by
          have h1' := lfknState_congr_coins (N := N) (bP := bP) (p := p) (s_p := s_p)
            (s_mat := s_mat) (s_r := s_r) (c₁ := c_pref ++ List.ofFn c₀) (c₂ := c_pref)
            (recBits := r_pref ++ flattenRec y₀) m fun j hj ↦
            getD_append_left_of_lt (by rw [hc_len]; exact hj)
          have h2' := lfknState_congr_rec (N := N) (bP := bP) (p := p) (s_p := s_p)
            (s_mat := s_mat) (s_r := s_r) (coins := c_pref)
            (r₁ := r_pref ++ flattenRec y₀) (r₂ := r_pref) m fun j hj ↦
            getD_append_left_of_lt (by rw [hr_len]; exact hj)
          exact h1'.trans h2'
        have hmsg_eq :
            ((List.range (lfknRoundLen N m)).map fun a ↦
              decRecVal bP (lfknRoundStart N m + a) (r_pref ++ flattenRec y₀)) =
            List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (y₀ a)) := by
          apply List.ext_getElem (by simp [hlen_m])
          intro a ha1 ha2
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
          exact decRecVal_append_flattenRec hr_len y₀
            (by simp only [List.length_ofFn] at ha2; exact ha2)
        have hchal_eq : decCoinChal N p s_p s_mat s_r m (c_pref ++ List.ofFn c₀) =
            ofBits (List.ofFn c₀) % p :=
          decCoinChal_append_ofFn hc_len c₀
        rw [hst_m, hmsg_eq, hchal_eq, hNm]
      cases hok_m : st.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_eq_zero fun y₀ _ ↦ ?_
        have hz : ∀ c₀ : Fin s_r → Bool,
            ((2 : ℝ) ^ (d * s_r)) *
              (let st1 := lfknState N bP p s_p s_mat s_r
                (c_pref ++ List.ofFn c₀) (r_pref ++ flattenRec y₀) (m + 1)
               if st1.2.2 = true then
                 lfknAcceptSq p N bP s_r Q (d + 1) st1.1 st1.2.1
                   (applySeq (List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦
                     Q (padNatTable N (curveMatrixNat (d + 2) p st.1 (a.val + 1))) (y₀ a)) w)
               else 0) = 0 := fun c₀ ↦ by
          dsimp only
          rw [hst_step c₀ y₀, hok_m]; simp
        rw [Finset.sum_eq_zero fun c₀ _ ↦ hz c₀, mul_zero]
      · simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, hpow_split]
        set msg := List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦ ofBits (List.ofFn (y₀ a))
        set w_next := applySeq (List.ofFn fun a : Fin ((d + 1) ^ 2 + 1) ↦
          Q (padNatTable N (curveMatrixNat (d + 2) p st.1 (a.val + 1))) (y₀ a)) w
        by_cases hchk : lfknRoundCheck (d + 2) p st.2.1 st.1 msg = true
        · rw [ite_eq_left hchk]
          congr 1
          refine Fintype.sum_equiv (BitString.equivFin s_r) _ _ fun c₀ ↦ ?_
          rw [hst_step c₀ y₀]
          change (if (st.2.2 && lfknRoundCheck (d + 2) p st.2.1 st.1 msg) = true then
              lfknAcceptSq p N bP s_r Q (d + 1)
                (lfknRoundNext (d + 2) p st.1 msg (ofBits (List.ofFn c₀) % p)).1
                (lfknRoundNext (d + 2) p st.1 msg (ofBits (List.ofFn c₀) % p)).2 w_next
            else 0) = _
          simp only [hok_m, hchk, Bool.true_and, ↓reduceIte, Turing.MultiTapeTM.ofBits_ofFn]
        · rw [ite_eq_right hchk]
          have hz : ∀ c₀ : Fin s_r → Bool,
              (let st1 := lfknState N bP p s_p s_mat s_r
                (c_pref ++ List.ofFn c₀) (r_pref ++ flattenRec y₀) (m + 1)
               if st1.2.2 = true then
                 lfknAcceptSq p N bP s_r Q (d + 1) st1.1 st1.2.1 w_next
               else 0) = 0 := fun c₀ ↦ by
            rw [hst_step c₀ y₀]
            change (if (st.2.2 && lfknRoundCheck (d + 2) p st.2.1 st.1 msg) = true then
                lfknAcceptSq p N bP s_r Q (d + 1)
                  (lfknRoundNext (d + 2) p st.1 msg (ofBits (List.ofFn c₀) % p)).1
                  (lfknRoundNext (d + 2) p st.1 msg (ofBits (List.ofFn c₀) % p)).2 w_next
              else 0) = 0
            simp only [hok_m, Bool.true_and]
            rw [ite_eq_right hchk]
          rw [Finset.sum_eq_zero fun c₀ _ ↦ hz c₀, mul_zero]
  -- Peel off `q = 0` (`y₀ : Fin bP → Bool`) from `ys : Fin (testOneNumQueries N) → (Fin bP →
  -- Bool)`.
  have hM_pos : 1 ≤ testOneNumQueries N := testOneNumQueries_pos N
  have hM_eq : testOneNumQueries N = 1 + (testOneNumQueries N - 1) := by omega
  let eTop : (Fin (testOneNumQueries N) → (Fin bP → Bool)) ≃
      (Fin 1 → (Fin bP → Bool)) × (Fin (testOneNumQueries N - 1) → (Fin bP → Bool)) :=
    (Equiv.arrowCongr (finCongr hM_eq) (Equiv.refl _)).trans
      (finTuple_split_equiv 1 (testOneNumQueries N - 1))
  let e0 : (Fin 1 → (Fin bP → Bool)) ≃ (Fin bP → Bool) :=
    { toFun := fun f ↦ f 0
      invFun := fun y _ ↦ y
      left_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  have htop_flat (y₀ : Fin bP → Bool) (yt : Fin (testOneNumQueries N - 1) → (Fin bP → Bool)) :
      flattenRec (eTop.symm (e0.symm y₀, yt)) = List.ofFn y₀ ++ flattenRec yt := by
    have hf1 : flattenRec (e0.symm y₀) = List.ofFn y₀ := flattenRec_finOne y₀
    rw [← hf1, ← flattenRec_eq_append (e0.symm y₀) yt]
    refine flattenRec_eq_of_getElem _ (by rw [length_flattenRec, ← hM_eq]) fun q hq j hj hu ↦ ?_
    have hg := getD_flattenRec (fun i : Fin (1 + (testOneNumQueries N - 1)) ↦
      if h : i.val < 1 then e0.symm y₀ ⟨i.val, h⟩
      else yt ⟨i.val - 1, by have := i.2; omega⟩) (by rw [← hM_eq]; exact hq) hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some] at hg
    rw [hg]
    simp only [eTop, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply,
      finTuple_split_equiv, Equiv.coe_fn_symm_mk, Fin.cast_mk]
  have hinner_top (c_R : Fin ((N - 1) * s_r) → Bool) :
      ∑ ys : Fin (testOneNumQueries N) → (Fin bP → Bool),
          (if testOneFinalOk N bP p s_p s_mat s_r
              (List.ofFn c_pm ++ List.ofFn c_R) (flattenRec ys) = true then
            ‖applySeq (List.ofFn fun q : Fin (testOneNumQueries N) ↦
              Q (testOneQueryMatrix N bP p s_p s_mat s_r
                  (List.ofFn c_pm ++ List.ofFn c_R) (flattenRec ys) q.val) (ys q)) v‖ ^ 2
          else 0) =
        ∑ y₀ : Fin bP → Bool,
          ∑ yt : Fin (testOneNumQueries N - lfknRoundStart N 0) → (Fin bP → Bool),
            (if testOneFinalOk N bP p s_p s_mat s_r
                (List.ofFn c_pm ++ List.ofFn c_R) (List.ofFn y₀ ++ flattenRec yt) = true then
              ‖applySeq (List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N 0) ↦
                Q (testOneQueryMatrix N bP p s_p s_mat s_r
                    (List.ofFn c_pm ++ List.ofFn c_R) (List.ofFn y₀ ++ flattenRec yt)
                    (lfknRoundStart N 0 + j.val)) (yt j))
                (Q (decCoinMat N p s_p s_mat (List.ofFn c_pm)) y₀ v)‖ ^ 2
            else 0) := by
    rw [← Equiv.sum_comp eTop.symm, Fintype.sum_prod_type, ← Equiv.sum_comp e0.symm]
    refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
    have hstart0 : lfknRoundStart N 0 = 1 := lfknRoundStart_zero N
    let eStart : (Fin (testOneNumQueries N - 1) → (Fin bP → Bool)) ≃
        (Fin (testOneNumQueries N - lfknRoundStart N 0) → (Fin bP → Bool)) :=
      Equiv.arrowCongr (finCongr (by rw [hstart0])) (Equiv.refl _)
    refine Fintype.sum_equiv eStart _ _ fun yt ↦ ?_
    have hyt_eq : flattenRec yt = flattenRec (eStart yt) := by
      refine flattenRec_eq_of_getElem _ (by rw [length_flattenRec, hstart0]) fun q hq j hj hu ↦ ?_
      have hg := getD_flattenRec (eStart yt) (by rw [hstart0]; exact hq) hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some] at hg
      exact hg
    rw [htop_flat, hyt_eq]
    congr 2
    have hops :
        (List.ofFn fun q : Fin (testOneNumQueries N) ↦
          Q (testOneQueryMatrix N bP p s_p s_mat s_r
              (List.ofFn c_pm ++ List.ofFn c_R)
              (List.ofFn y₀ ++ flattenRec (eStart yt)) q.val)
            (eTop.symm (e0.symm y₀, yt) q)) =
        Q (decCoinMat N p s_p s_mat (List.ofFn c_pm)) y₀ ::
          List.ofFn fun j : Fin (testOneNumQueries N - lfknRoundStart N 0) ↦
            Q (testOneQueryMatrix N bP p s_p s_mat s_r
                (List.ofFn c_pm ++ List.ofFn c_R)
                (List.ofFn y₀ ++ flattenRec (eStart yt)) (lfknRoundStart N 0 + j.val))
              (eStart yt j) := by
      apply List.ext_getElem (by simp [hstart0]; omega)
      intro idx h1 h2
      rw [List.getElem_ofFn]
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hmat0 : testOneQueryMatrix N bP p s_p s_mat s_r (List.ofFn c_pm ++ List.ofFn c_R)
            (List.ofFn y₀ ++ flattenRec (eStart yt)) 0 =
              decCoinMat N p s_p s_mat (List.ofFn c_pm) := by
          rw [testOneQueryMatrix_zero]
          exact decCoinMat_congr fun j hj ↦ getD_append_left_of_lt (by simp [hj])
        have hy0 : eTop.symm (e0.symm y₀, yt) ⟨0, by simpa using h1⟩ = y₀ := by
          simp only [eTop, e0, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
            Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply,
            finCongr_symm, finCongr_apply, finTuple_split_equiv, Equiv.coe_fn_symm_mk,
            Fin.cast_mk, Nat.zero_lt_one, ↓reduceDIte]
        rw [hmat0, hy0]
      | succ k =>
        simp only [List.getElem_cons_succ, List.getElem_ofFn]
        have hyk : eTop.symm (e0.symm y₀, yt) ⟨k + 1, by simpa using h1⟩ =
            eStart yt ⟨k, by simp at h1; omega⟩ := by
          simp only [eTop, eStart, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
            Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply,
            finCongr_symm, finCongr_apply, finTuple_split_equiv, Equiv.coe_fn_symm_mk, Fin.cast_mk,
            show ¬ (k + 1 < 1) by omega, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hyk]; congr 2; rw [hstart0]; omega
    rw [hops, applySeq_cons]
  simp_rw [hinner_top]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine eq_testOneAcceptSq_of_forall fun y₀ ↦ ?_
  have hmain := hrev (N - 1) 0 (by omega) (List.ofFn c_pm) (List.ofFn y₀)
    (by simp) (by rw [lfknRoundStart_zero, one_mul, List.length_ofFn])
    (Q (decCoinMat N p s_p s_mat (List.ofFn c_pm)) y₀ v)
  rw [show N - 1 + 1 = N by omega] at hmain
  rw [hmain]
  dsimp only
  rw [lfknState_zero hp, decRecVal_zero_ofFn]
  simp

/-! ### 5. Honest LFKN transcript and completeness -/

/-- Recursive honest `TestOne` recorded-answer prefix of length `k * bP` for coin string `coins`. -/
def honestRecPrefix (N bP p s_p s_mat s_r : ℕ) (coins : List Bool) : ℕ → List Bool
  | 0 => []
  | q + 1 =>
    let prev := honestRecPrefix N bP p s_p s_mat s_r coins q
    let A := testOneQueryMatrix N bP p s_p s_mat s_r coins prev q
    prev ++ BitString.lowBits bP (NatPermanent A % p)

theorem length_honestRecPrefix (N bP p s_p s_mat s_r : ℕ) (coins : List Bool) :
    ∀ k, (honestRecPrefix N bP p s_p s_mat s_r coins k).length = k * bP
  | 0 => by simp [honestRecPrefix]
  | q + 1 => by
    simp only [honestRecPrefix, List.length_append, length_honestRecPrefix N bP p s_p s_mat s_r
      coins q, BitString.length_lowBits]; ring

private lemma getD_honestRecPrefix_mono {N bP p s_p s_mat s_r : ℕ} {coins : List Bool}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {j : ℕ} (hj : j < k₁ * bP) :
    (honestRecPrefix N bP p s_p s_mat s_r coins k₂).getD j false =
      (honestRecPrefix N bP p s_p s_mat s_r coins k₁).getD j false := by
  induction hk with
  | refl => rfl
  | step hle ih =>
    rw [honestRecPrefix, getD_append_left_of_lt (by
      rw [length_honestRecPrefix]
      exact lt_of_lt_of_le hj (Nat.mul_le_mul_right bP hle))]
    exact ih

/-- Honest recorded answer tuple `Fin (testOneNumQueries N) → (Fin bP → Bool)` for `coins`. -/
def honestRecFn (N bP p s_p s_mat s_r : ℕ) (coins : List Bool) :
    Fin (testOneNumQueries N) → (Fin bP → Bool) :=
  fun q j ↦
    (BitString.lowBits bP
      (NatPermanent (testOneQueryMatrix N bP p s_p s_mat s_r coins
        (honestRecPrefix N bP p s_p s_mat s_r coins q.val) q.val) % p)).getD j.val false

theorem flattenRec_honestRecFn (N bP p s_p s_mat s_r : ℕ) (coins : List Bool) :
    flattenRec (honestRecFn N bP p s_p s_mat s_r coins) =
      honestRecPrefix N bP p s_p s_mat s_r coins (testOneNumQueries N) := by
  refine flattenRec_eq_of_getElem _ (length_honestRecPrefix ..) fun q hq j hj hu ↦ ?_
  have h2 := getD_honestRecPrefix_mono (N := N) (bP := bP) (p := p) (s_p := s_p) (s_mat := s_mat)
    (s_r := s_r) (coins := coins) (show q + 1 ≤ testOneNumQueries N by omega)
    (show q * bP + j < (q + 1) * bP by rw [Nat.add_mul, Nat.one_mul]; omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some] at h2
  rw [h2, honestRecPrefix, getD_append_right_of_le (by rw [length_honestRecPrefix]; omega),
    length_honestRecPrefix, Nat.add_sub_cancel_left]
  rfl

theorem honestRecFn_eq_yTrue {N bP p s_p s_mat s_r : ℕ} (coins : List Bool)
    (q : Fin (testOneNumQueries N)) :
    honestRecFn N bP p s_p s_mat s_r coins q =
      fun j : Fin bP ↦
        (BitString.lowBits bP
          (NatPermanent (testOneQueryMatrix N bP p s_p s_mat s_r coins
            (flattenRec (honestRecFn N bP p s_p s_mat s_r coins)) q.val) % p)).getD j.val
            false := by
  funext j
  dsimp only [honestRecFn]
  rw [flattenRec_honestRecFn]
  have hmat := testOneQueryMatrix_congr_rec (N := N) (bP := bP) (p := p) (s_p := s_p)
    (s_mat := s_mat) (s_r := s_r) (coins := coins) q.2 fun u hu ↦
    (getD_honestRecPrefix_mono (N := N) (bP := bP) (p := p) (s_p := s_p) (s_mat := s_mat)
      (s_r := s_r) (coins := coins) q.2.le hu).symm
  rw [hmat]

/-- **Completeness of the honest `TestOne` transcript**: for prime `p` with `4 * N ^ 3 ≤ p < 2 ^ bP`
and `1 ≤ N`, `testOneFinalOk` accepts `(coins, flattenRec (honestRecFn ... coins))` with certainty.
-/
theorem testOneFinalOk_honest {N bP p s_p s_mat s_r : ℕ} (hN : 1 ≤ N) (hp : p.Prime)
    (h4N : 4 * N ^ 3 ≤ p) (hpbP : p < 2 ^ bP) (coins : List Bool) :
    testOneFinalOk N bP p s_p s_mat s_r coins
      (flattenRec (honestRecFn N bP p s_p s_mat s_r coins)) = true := by
  have : Fact p.Prime := ⟨hp⟩
  set recBits := flattenRec (honestRecFn N bP p s_p s_mat s_r coins)
  have hdec (q : Fin (testOneNumQueries N)) :
      decRecVal bP q.val recBits =
        NatPermanent (testOneQueryMatrix N bP p s_p s_mat s_r coins recBits q.val) % p := by
    have h1 : decRecVal bP q.val recBits =
        ofBits (List.ofFn (honestRecFn N bP p s_p s_mat s_r coins q)) := by
      have h := decRecVal_append_flattenRec (r_pref := []) (k := 0) (by simp)
        (honestRecFn N bP p s_p s_mat s_r coins) q.2
      simpa [recBits] using h
    rw [h1, honestRecFn_eq_yTrue]
    have hof : (List.ofFn fun j : Fin bP ↦
        (BitString.lowBits bP (NatPermanent (testOneQueryMatrix N bP p s_p s_mat s_r coins
          recBits q.val) % p)).getD j.val false) =
        BitString.lowBits bP (NatPermanent (testOneQueryMatrix N bP p s_p s_mat s_r coins
          recBits q.val) % p) := by
      apply List.ext_getElem (by simp [BitString.length_lowBits])
      intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
        Option.getD_some]
    rw [hof, ofBits_lowBits (lt_trans (Nat.mod_lt _ hp.pos) hpbP)]
  have hperm_cast {k : ℕ} {A : List (List ℕ)} (hA : A.length = k) :
      ((NatPermanent A % p : ℕ) : ZMod p) = (tableMatrixMod p k A).permanent := by
    rw [ZMod.natCast_mod, NatPermanent, Matrix.permanent, Matrix.permanent, Nat.cast_sum]
    refine Fintype.sum_equiv (Equiv.permCongr (finCongr hA)) _ _ fun σ ↦ ?_
    rw [Nat.cast_prod]
    refine Fintype.prod_equiv (finCongr hA) _ _ fun i ↦ ?_
    have h1 : (Equiv.permCongr (finCongr hA) σ (finCongr hA i)).val = (σ i).val := by
      simp [Equiv.permCongr_apply]
    rw [tableMatrix_apply, tableMatrixMod_apply, h1]
    simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (σ i).2, Option.getD_some]
    rfl
  have hinv : ∀ m ≤ N - 1,
      let st := lfknState N bP p s_p s_mat s_r coins recBits m
      st.2.2 = true ∧ (st.2.1 : ZMod p) = (tableMatrixMod p (N - m) st.1).permanent := by
    intro m hm; induction m with
    | zero =>
      rw [lfknState_zero hp.pos]; dsimp only
      have h0 : decRecVal bP 0 recBits =
          NatPermanent (decCoinMat N p s_p s_mat coins) % p := by
        simpa only [testOneQueryMatrix_zero] using hdec ⟨0, testOneNumQueries_pos N⟩
      rw [h0]
      exact ⟨decide_eq_true (Nat.mod_lt _ hp.pos),
        hperm_cast (by simpa using length_decCoinMat N p s_p s_mat coins)⟩
    | succ m ih =>
      obtain ⟨ih_ok, ih_val⟩ := ih (by omega)
      rw [lfknState_succ hp.pos]; dsimp only
      set st := lfknState N bP p s_p s_mat s_r coins recBits m
      set k := N - m - 1
      have hNm : N - m = k + 1 := by omega
      have hNm1 : N - (m + 1) = k := by omega
      have hk1 : 1 ≤ k := by omega
      have hkp : k ^ 2 + 1 < p := by
        have hk_le : k ≤ N := by omega
        have hsq : k ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hk_le 2
        have hcube : N ^ 2 ≤ N ^ 3 := by nlinarith
        have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN
        omega
      have hlen_m : lfknRoundLen N m = k ^ 2 + 1 :=
        lfknRoundLen_eq_sq_add_one hNm
      set msg := (List.range (lfknRoundLen N m)).map fun a ↦
        decRecVal bP (lfknRoundStart N m + a) recBits
      have hmsg : ∀ a : Fin (k ^ 2 + 1),
          (msg.getD a.val 0 : ZMod p) =
            (tableMatrixMod p k (curveMatrixNat (k + 1) p st.1 (a.val + 1))).permanent := by
        intro a
        have ha_lt : a.val < lfknRoundLen N m := by rw [hlen_m]; exact a.2
        have hq_lt : lfknRoundStart N m + a.val < testOneNumQueries N :=
          lfknRoundStart_add_lt_testOneNumQueries (by omega) ha_lt
        have hget : msg.getD a.val 0 = decRecVal bP (lfknRoundStart N m + a.val) recBits := by
          simp [msg, List.getD_eq_getElem?_getD, ha_lt]
        rw [hget, hdec ⟨lfknRoundStart N m + a.val, hq_lt⟩]
        have hmat : testOneQueryMatrix N bP p s_p s_mat s_r coins recBits
            (lfknRoundStart N m + a.val) =
              padNatTable N (curveMatrixNat (k + 1) p st.1 (a.val + 1)) := by
          rw [testOneQueryMatrix_round (by omega) ha_lt, hNm]
        rw [hmat, natPermanent_padNatTable (by rw [length_curveMatrixNat]; omega)]
        exact hperm_cast (by rw [length_curveMatrixNat]; omega)
      rw [hNm] at ih_val ⊢
      have hr := lfknRound_honest hp hk1 hkp st.1 msg ih_val hmsg
        (decCoinChal N p s_p s_mat s_r m coins)
      rw [ih_ok, hr.1, Bool.true_and, hNm1]
      exact ⟨rfl, hr.2⟩
  obtain ⟨hok, hval⟩ := hinv (N - 1) le_rfl
  refine testOneFinalOk_eq_true_of_last hok ?_
  set st := lfknState N bP p s_p s_mat s_r coins recBits (N - 1)
  rw [show N - (N - 1) = 1 by omega] at hval
  have hperm1 : (tableMatrixMod p 1 st.1).permanent =
    (((st.1.getD 0 []).getD 0 0 : ℕ) : ZMod p) := by
    simp [Matrix.permanent, tableMatrixMod_apply]
  rw [hperm1] at hval
  have hv := congrArg ZMod.val hval
  rwa [ZMod.val_natCast, ZMod.val_natCast] at hv

end Papers.arxiv_2403_09994
