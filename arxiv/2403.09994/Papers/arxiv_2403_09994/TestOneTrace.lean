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

public import Papers.arxiv_2403_09994.Stage1Test

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic `TestOne` LFKN Trace, Polytime Certificates, and Algebraic Soundness Bridge

Develops the deterministic LFKN verifier trace, causality properties, polynomial-time certificates,
honest transcript completeness, and exact algebraic bridge (`sum_testOneFinalOk_eq_testOneAcceptSq`)
connecting the concrete uniform circuit `TestOne` in `Papers.arxiv_2403_09994.TestOneCircuit` to
the abstract quantum LFKN soundness theorem `testOneAcceptSq_soundness`, proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2403_09994

open Cslib Cslib.Complexity Cslib.Quantum Finset
open PaperLib PaperLib.Computability PaperLib.Computability.Complexity
  PaperLib.Computability.Quantum
open _root_.Turing.MultiTapeTM
  (ComputableInPolyTime encBits encBool encList encNat encPair encUnary ofBits ofBits_lowBits)

/-! ### 1. Deterministic LFKN schedule, coin decoding, and trace -/

/-- Number of prover queries in LFKN round `m` (dimension `N - m`, curve degree `(N - 1 - m)^2`). -/
@[expose] def lfknRoundLen (N m : ℕ) : ℕ :=
  (N - 1 - m) ^ 2 + 1

/-- Starting query slot index of LFKN round `m` (slot `0` is the initial query on `A`). -/
@[expose] def lfknRoundStart (N m : ℕ) : ℕ :=
  1 + ((List.range m).map fun i ↦ lfknRoundLen N i).sum

/-- Total number of `EvalPerm` queries performed by a single `TestOne` run at dimension `N`. -/
@[expose] def testOneNumQueries (N : ℕ) : ℕ :=
  lfknRoundStart N (N - 1)

theorem lfknRoundStart_zero (N : ℕ) : lfknRoundStart N 0 = 1 := by
  simp [lfknRoundStart]

theorem lfknRoundStart_pos (N m : ℕ) : 1 ≤ lfknRoundStart N m := by
  dsimp [lfknRoundStart]; omega

theorem lfknRoundLen_eq_sq_add_one {N m d : ℕ} (h : N - m = d + 1) :
    lfknRoundLen N m = d ^ 2 + 1 := by
  dsimp [lfknRoundLen]; congr 2; omega

theorem lfknRoundStart_succ (N m : ℕ) :
    lfknRoundStart N (m + 1) = lfknRoundStart N m + lfknRoundLen N m := by
  simp [lfknRoundStart, List.range_succ, List.map_append, List.sum_append]; omega

theorem lfknRoundStart_mono {N m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    lfknRoundStart N m₁ ≤ lfknRoundStart N m₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [lfknRoundStart_succ]; omega

theorem testOneNumQueries_pos (N : ℕ) : 1 ≤ testOneNumQueries N := by
  dsimp [testOneNumQueries, lfknRoundStart]; omega

theorem testOneNumQueries_sub_last (N : ℕ) :
    testOneNumQueries N - lfknRoundStart N (N - 1) = 0 := by
  simp [testOneNumQueries]

theorem lfknRoundStart_add_lt_testOneNumQueries {N m a : ℕ} (hm : m < N - 1)
    (ha : a < lfknRoundLen N m) :
    lfknRoundStart N m + a < testOneNumQueries N := by
  have hle := lfknRoundStart_mono (N := N) (show m + 1 ≤ N - 1 by omega)
  rw [lfknRoundStart_succ] at hle; dsimp [testOneNumQueries]; omega

theorem testOneNumQueries_le_cube {N : ℕ} (hN : 1 ≤ N) : testOneNumQueries N ≤ N ^ 3 := by
  have hsum : ∀ m ≤ N - 1,
      ((List.range m).map fun i ↦ lfknRoundLen N i).sum ≤ m * N ^ 2 := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      have h1 := ih (by omega)
      have h2 : lfknRoundLen N m ≤ N ^ 2 := by
        dsimp [lfknRoundLen]
        have hlt : N - 1 - m ≤ N - 1 := by omega
        have hsq : (N - 1 - m) ^ 2 ≤ (N - 1) ^ 2 := Nat.pow_le_pow_left hlt 2
        have hN2 : (N - 1) ^ 2 + 1 ≤ N ^ 2 := by
          cases N with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel]; nlinarith
        omega
      calc
        _ ≤ m * N ^ 2 + N ^ 2 := Nat.add_le_add h1 h2
        _ = (m + 1) * N ^ 2 := by ring
  have h1 := hsum (N - 1) le_rfl
  have h2 : 1 + (N - 1) * N ^ 2 ≤ N ^ 3 := by
    cases N with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; nlinarith
  dsimp only [testOneNumQueries, lfknRoundStart]; omega

/-- Decode the selected prime `p` from the first `s_p` coin bits. -/
@[expose] def decCoinPrime (ps : List ℕ) (s_p : ℕ) (coins : List Bool) : ℕ :=
  ps.getD (ofBits (coins.take s_p) % ps.length) 2

/-- Decode an `N × N` matrix modulo `p` from `N * N * s_mat` coin bits starting at offset `s_p`. -/
@[expose] def decCoinMat (N p s_p s_mat : ℕ) (coins : List Bool) : List (List ℕ) :=
  let matBits := coins.drop s_p
  (List.range N).map fun i ↦
    (List.range N).map fun j ↦
      ofBits ((matBits.drop ((i * N + j) * s_mat)).take s_mat) % p

/-- Decode the `m`-th LFKN challenge `r_m ∈ [0, p)` from `s_r` coin bits. -/
@[expose] def decCoinChal (N p s_p s_mat s_r m : ℕ) (coins : List Bool) : ℕ :=
  ofBits ((coins.drop (s_p + N * N * s_mat + m * s_r)).take s_r) % p

/-- Decode the `q`-th `bP`-bit recorded query answer. -/
@[expose] def decRecVal (bP q : ℕ) (recBits : List Bool) : ℕ :=
  ofBits ((recBits.drop (q * bP)).take bP)

theorem length_decCoinMat (N p s_p s_mat : ℕ) (coins : List Bool) :
    (decCoinMat N p s_p s_mat coins).length = N := by
  simp [decCoinMat]

theorem row_length_decCoinMat (N p s_p s_mat : ℕ) (coins : List Bool) {i : ℕ} (hi : i < N) :
    ((decCoinMat N p s_p s_mat coins).getD i []).length = N := by
  simp [decCoinMat, List.getD_eq_getElem?_getD, hi]

theorem entry_lt_decCoinMat {N p s_p s_mat : ℕ} (hp : 0 < p) (coins : List Bool)
    {i j : ℕ} (hi : i < N) (hj : j < N) :
    ((decCoinMat N p s_p s_mat coins).getD i []).getD j 0 < p := by
  simp only [decCoinMat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]
  exact Nat.mod_lt _ hp

theorem decCoinPrime_mem {ps : List ℕ} (hps : 0 < ps.length) (s_p : ℕ) (coins : List Bool) :
    decCoinPrime ps s_p coins ∈ ps := by
  unfold decCoinPrime
  have hlt : ofBits (coins.take s_p) % ps.length < ps.length := Nat.mod_lt _ hps
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

theorem decCoinPrime_append_left {ps : List ℕ} {s_p : ℕ} {u₁ u₂ : List Bool}
    (hu : u₁.length = s_p) :
    decCoinPrime ps s_p (u₁ ++ u₂) = ps.getD (ofBits u₁ % ps.length) 2 := by
  unfold decCoinPrime; rw [List.take_left' hu]

theorem decCoinMat_append_left (N p s_p s_mat : ℕ) {u_p u_mat : List Bool}
    (hu : u_p.length = s_p) :
    decCoinMat N p s_p s_mat (u_p ++ u_mat) =
      (List.range N).map fun i ↦
        (List.range N).map fun j ↦
          ofBits ((u_mat.drop ((i * N + j) * s_mat)).take s_mat) % p := by
  unfold decCoinMat; rw [List.drop_left' hu]

theorem decCoinChal_append_ofFn {N p s_p s_mat s_r m : ℕ} {c_pref : List Bool}
    (hc : c_pref.length = s_p + N * N * s_mat + m * s_r) (c₀ : Fin s_r → Bool) :
    decCoinChal N p s_p s_mat s_r m (c_pref ++ List.ofFn c₀) = ofBits (List.ofFn c₀) % p := by
  unfold decCoinChal; rw [← hc, List.drop_left, List.take_of_length_le (by simp)]

theorem decRecVal_zero_ofFn {bP : ℕ} (y₀ : Fin bP → Bool) :
    decRecVal bP 0 (List.ofFn y₀) = ofBits (List.ofFn y₀) := by
  simp [decRecVal, List.take_of_length_le]

theorem decRecVal_eq_ofBits_take {bP q : ℕ} {recBits bits : List Bool}
    (h : (recBits.drop (q * bP)).take bP = bits) :
    decRecVal bP q recBits = ofBits bits := by
  unfold decRecVal; rw [h]

/-- Deterministic LFKN verifier state `(A_m, v_m, ok_m)` after `m` rounds (`m ≤ N - 1`), clamped
to `([], 0, false)` when `p = 0` so fold step sizes remain unconditionally polynomially bounded. -/
def lfknState (N bP p s_p s_mat s_r : ℕ) (coins recBits : List Bool) :
    ℕ → List (List ℕ) × ℕ × Bool
  | 0 =>
    if p = 0 then ([], 0, false)
    else
      let A₀ := decCoinMat N p s_p s_mat coins
      let v₀ := decRecVal bP 0 recBits
      (A₀, v₀, decide (v₀ < p))
  | m + 1 =>
    if p = 0 then ([], 0, false)
    else
      let st := lfknState N bP p s_p s_mat s_r coins recBits m
      let k := N - m
      let start := lfknRoundStart N m
      let msg := (List.range (lfknRoundLen N m)).map fun a ↦ decRecVal bP (start + a) recBits
      let ok' := st.2.2 && lfknRoundCheck k p st.2.1 st.1 msg
      let next := lfknRoundNext k p st.1 msg (decCoinChal N p s_p s_mat s_r m coins)
      (next.1, next.2, ok')

theorem lfknState_zero {N bP p s_p s_mat s_r : ℕ} (hp : 0 < p) (coins recBits : List Bool) :
    lfknState N bP p s_p s_mat s_r coins recBits 0 =
      (decCoinMat N p s_p s_mat coins, decRecVal bP 0 recBits,
        decide (decRecVal bP 0 recBits < p)) := by
  simp [lfknState, hp.ne']

theorem lfknState_succ {N bP p s_p s_mat s_r : ℕ} (hp : 0 < p) (coins recBits : List Bool) (m : ℕ) :
    lfknState N bP p s_p s_mat s_r coins recBits (m + 1) =
      let st := lfknState N bP p s_p s_mat s_r coins recBits m
      let msg := (List.range (lfknRoundLen N m)).map fun a ↦
        decRecVal bP (lfknRoundStart N m + a) recBits
      let next := lfknRoundNext (N - m) p st.1 msg (decCoinChal N p s_p s_mat s_r m coins)
      (next.1, next.2, st.2.2 && lfknRoundCheck (N - m) p st.2.1 st.1 msg) := by
  simp [lfknState, hp.ne']

theorem lfknState_fst_shape {N bP p s_p s_mat s_r : ℕ} (hp : 0 < p)
    (coins recBits : List Bool) {m : ℕ} (hm : m ≤ N - 1) :
    let A := (lfknState N bP p s_p s_mat s_r coins recBits m).1
    A.length = N - m ∧
      (∀ i < N - m, (A.getD i []).length = N - m) ∧
      (∀ i < N - m, ∀ j < N - m, (A.getD i []).getD j 0 < p) := by
  cases m with
  | zero =>
    rw [lfknState_zero hp]; dsimp only
    exact ⟨by simpa using length_decCoinMat N p s_p s_mat coins,
      fun i hi ↦ row_length_decCoinMat N p s_p s_mat coins hi,
      fun i hi j hj ↦ entry_lt_decCoinMat hp coins hi hj⟩
  | succ m =>
    rw [lfknState_succ hp]; dsimp only
    rw [lfknRoundNext_fst]
    have hsub : N - m - 1 = N - (m + 1) := by omega
    refine ⟨by rw [length_curveMatrixNat, hsub],
      fun i hi ↦ by rw [row_length_curveMatrixNat _ _ _ _ _ (by omega), hsub],
      fun i hi j hj ↦ entry_lt_curveMatrixNat hp _ _ _ _ (by omega) (by omega)⟩

/-- Unique round index `m < N - 1` containing query slot `q` (`1 ≤ q < testOneNumQueries N`). -/
def lfknQueryRound (N q : ℕ) : ℕ :=
  ((List.range (N - 1)).find? fun m ↦
    decide (lfknRoundStart N m ≤ q ∧ q < lfknRoundStart N (m + 1))).getD 0

theorem lfknQueryRound_spec {N q : ℕ} (hq1 : 1 ≤ q) (hq2 : q < testOneNumQueries N) :
    lfknQueryRound N q < N - 1 ∧
      lfknRoundStart N (lfknQueryRound N q) ≤ q ∧
      q < lfknRoundStart N (lfknQueryRound N q + 1) := by
  have hex : ∃ m < N - 1, lfknRoundStart N m ≤ q ∧ q < lfknRoundStart N (m + 1) := by
    have hgen : ∀ k, lfknRoundStart N 0 ≤ q → q < lfknRoundStart N k →
        ∃ m < k, lfknRoundStart N m ≤ q ∧ q < lfknRoundStart N (m + 1) := by
      intro k; induction k with
      | zero => intro h1 h2; omega
      | succ k ih =>
        intro h1 h2
        by_cases hlt : q < lfknRoundStart N k
        · obtain ⟨m, hm, hlo, hhi⟩ := ih h1 hlt
          exact ⟨m, by omega, hlo, hhi⟩
        · exact ⟨k, Nat.lt_succ_self k, by omega, h2⟩
    exact hgen (N - 1) (by rw [lfknRoundStart_zero]; exact hq1) hq2
  obtain ⟨m₀, hm₀, hlo₀, hhi₀⟩ := hex
  unfold lfknQueryRound
  cases hf : (List.range (N - 1)).find? fun m ↦
      decide (lfknRoundStart N m ≤ q ∧ q < lfknRoundStart N (m + 1)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf m₀ (List.mem_range.mpr hm₀)
    simp [hlo₀, hhi₀] at hnone
  | some m =>
    have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hsat := List.find?_some hf
    simp only [decide_eq_true_eq] at hsat
    exact ⟨hmem, hsat.1, hsat.2⟩

theorem lfknQueryRound_eq {N m a : ℕ} (hm : m < N - 1) (ha : a < lfknRoundLen N m) :
    lfknQueryRound N (lfknRoundStart N m + a) = m := by
  have h1 : 1 ≤ lfknRoundStart N m + a := by dsimp [lfknRoundStart]; omega
  have h2 : lfknRoundStart N m + a < testOneNumQueries N := by
    have hle := lfknRoundStart_mono (N := N) (show m + 1 ≤ N - 1 by omega)
    rw [lfknRoundStart_succ] at hle; dsimp [testOneNumQueries]; omega
  obtain ⟨hm', hlo', hhi'⟩ := lfknQueryRound_spec h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := lfknRoundStart_mono (N := N)
      (show lfknQueryRound N (lfknRoundStart N m + a) + 1 ≤ m by omega)
    omega
  · have := lfknRoundStart_mono (N := N)
      (show m + 1 ≤ lfknQueryRound N (lfknRoundStart N m + a) by omega)
    rw [lfknRoundStart_succ] at this; omega

/-- Concrete `N × N` matrix queried at step `q < testOneNumQueries N` of `TestOne`. -/
@[expose] def testOneQueryMatrix (N bP p s_p s_mat s_r : ℕ) (coins recBits : List Bool) (q : ℕ) :
    List (List ℕ) :=
  if q = 0 then decCoinMat N p s_p s_mat coins
  else
    let m := lfknQueryRound N q
    let a := q - lfknRoundStart N m
    let st := lfknState N bP p s_p s_mat s_r coins recBits m
    padNatTable N (curveMatrixNat (N - m) p st.1 (a + 1))

theorem testOneQueryMatrix_shape {N bP p s_p s_mat s_r : ℕ} (hp : 2 ≤ p)
    (coins recBits : List Bool) (q : ℕ) :
    let A := testOneQueryMatrix N bP p s_p s_mat s_r coins recBits q
    A.length = N ∧ (∀ i < N, (A.getD i []).length = N) ∧
      (∀ i < N, ∀ j < N, (A.getD i []).getD j 0 < p) := by
  unfold testOneQueryMatrix
  split_ifs with hq0
  · exact ⟨length_decCoinMat N p s_p s_mat coins,
      fun i hi ↦ row_length_decCoinMat N p s_p s_mat coins hi,
      fun i hi j hj ↦ entry_lt_decCoinMat (by omega) coins hi hj⟩
  · refine ⟨length_padNatTable N _, fun i hi ↦ row_length_padNatTable N _ i hi,
      fun i hi j hj ↦ entry_lt_padNatTable hp (fun r hr c hc ↦ ?_) i j hi hj⟩
    rw [length_curveMatrixNat] at hr hc
    exact entry_lt_curveMatrixNat (by omega) _ _ _ _ hr hc

/-- Final `TestOne` Boolean acceptance predicate on `(coins, recBits)`. -/
@[expose] def testOneFinalOk (N bP p s_p s_mat s_r : ℕ) (coins recBits : List Bool) : Bool :=
  let st := lfknState N bP p s_p s_mat s_r coins recBits (N - 1)
  st.2.2 && decide (st.2.1 % p = (st.1.getD 0 []).getD 0 0 % p)

theorem testOneQueryMatrix_zero (N bP p s_p s_mat s_r : ℕ) (coins recBits : List Bool) :
    testOneQueryMatrix N bP p s_p s_mat s_r coins recBits 0 =
      decCoinMat N p s_p s_mat coins := by
  simp [testOneQueryMatrix]

theorem testOneQueryMatrix_round {N bP p s_p s_mat s_r m a : ℕ}
    (hm : m < N - 1) (ha : a < lfknRoundLen N m) (coins recBits : List Bool) :
    testOneQueryMatrix N bP p s_p s_mat s_r coins recBits (lfknRoundStart N m + a) =
      padNatTable N
        (curveMatrixNat (N - m) p (lfknState N bP p s_p s_mat s_r coins recBits m).1 (a + 1)) := by
  unfold testOneQueryMatrix
  have hne : lfknRoundStart N m + a ≠ 0 := by have := lfknRoundStart_pos N m; omega
  rw [ite_eq_right hne, lfknQueryRound_eq hm ha]
  dsimp only
  rw [Nat.add_sub_cancel_left]

theorem testOneFinalOk_eq_true_of_last {N bP p s_p s_mat s_r : ℕ} {coins recBits : List Bool}
    (hok : (lfknState N bP p s_p s_mat s_r coins recBits (N - 1)).2.2 = true)
    (heq : (lfknState N bP p s_p s_mat s_r coins recBits (N - 1)).2.1 % p =
      ((lfknState N bP p s_p s_mat s_r coins recBits (N - 1)).1.getD 0 []).getD 0 0 % p) :
    testOneFinalOk N bP p s_p s_mat s_r coins recBits = true := by
  unfold testOneFinalOk; simp [hok, heq]

theorem ite_testOneFinalOk_eq_lfknAcceptSq_one {W : ℕ} (N bP p s_p s_mat s_r : ℕ)
    (Q : List (List ℕ) → (Fin bP → Bool) → Qubits W →ₗ[ℂ] Qubits W)
    (coins recBits : List Bool) (w : Qubits W) :
    let st := lfknState N bP p s_p s_mat s_r coins recBits (N - 1)
    (if testOneFinalOk N bP p s_p s_mat s_r coins recBits = true then ‖w‖ ^ 2 else 0) =
      if st.2.2 = true then lfknAcceptSq p N bP s_r Q 1 st.1 st.2.1 w else 0 := by
  dsimp only [testOneFinalOk]
  rw [lfknAcceptSq_one]
  set st := lfknState N bP p s_p s_mat s_r coins recBits (N - 1)
  by_cases hok : st.2.2 = true <;> simp [st, hok]

/-! ### 2. Causality and prefix congruence lemmas -/

private lemma ofBits_cons (b : Bool) (l : List Bool) :
    ofBits (b :: l) = (if b then 1 else 0) + 2 * ofBits l := by
  have h := Turing.MultiTapeTM.ofBits_append [b] l
  cases b <;> simpa [show ofBits [false] = 0 by decide, show ofBits [true] = 1 by decide] using h

private lemma ofBits_nil : ofBits [] = 0 := by decide

/-- Two bitstrings agreeing on indices `< k` (with out-of-bounds padded by `false`) have the exact
same `ofBits (·.take k)` value, regardless of their lengths. -/
theorem ofBits_take_eq_of_getD :
    ∀ (k : ℕ) (l₁ l₂ : List Bool),
      (∀ i < k, l₁.getD i false = l₂.getD i false) →
      ofBits (l₁.take k) = ofBits (l₂.take k)
  | 0, _, _, _ => rfl
  | k + 1, [], [], _ => rfl
  | k + 1, b :: t₁, [], h => by
    have hb : b = false := by simpa using h 0 (Nat.zero_lt_succ k)
    have ht : ∀ i < k, t₁.getD i false = ([] : List Bool).getD i false :=
      fun i hi ↦ by simpa using h (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.take_succ_cons, List.take_nil, hb, ofBits_cons, Bool.false_eq_true, ↓reduceIte,
      zero_add, ofBits_nil]
    rw [ofBits_take_eq_of_getD k t₁ [] ht, List.take_nil, ofBits_nil]
  | k + 1, [], b :: t₂, h => by
    have hb : b = false := by simpa using (h 0 (Nat.zero_lt_succ k)).symm
    have ht : ∀ i < k, ([] : List Bool).getD i false = t₂.getD i false :=
      fun i hi ↦ by simpa using h (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.take_succ_cons, List.take_nil, hb, ofBits_cons, Bool.false_eq_true, ↓reduceIte,
      zero_add, ofBits_nil]
    rw [← ofBits_take_eq_of_getD k [] t₂ ht, List.take_nil, ofBits_nil]
  | k + 1, b₁ :: t₁, b₂ :: t₂, h => by
    have hb : b₁ = b₂ := by simpa using h 0 (Nat.zero_lt_succ k)
    have ht : ∀ i < k, t₁.getD i false = t₂.getD i false :=
      fun i hi ↦ by simpa using h (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.take_succ_cons, hb, ofBits_cons]
    rw [ofBits_take_eq_of_getD k t₁ t₂ ht]

private lemma getD_drop (l : List Bool) (d i : ℕ) :
    (l.drop d).getD i false = l.getD (d + i) false := by
  simp [List.getD_eq_getElem?_getD]

theorem decRecVal_congr {bP q : ℕ} {r₁ r₂ : List Bool}
    (h : ∀ j < bP, r₁.getD (q * bP + j) false = r₂.getD (q * bP + j) false) :
    decRecVal bP q r₁ = decRecVal bP q r₂ := by
  unfold decRecVal
  exact ofBits_take_eq_of_getD bP (r₁.drop (q * bP)) (r₂.drop (q * bP)) fun i hi ↦ by
    rw [getD_drop, getD_drop]; exact h i hi

theorem decRecVal_of_getD {bP q : ℕ} {recBits : List Bool} {y : Fin bP → Bool}
    (h : ∀ j, (hj : j < bP) → recBits.getD (q * bP + j) false = y ⟨j, hj⟩) :
    decRecVal bP q recBits = ofBits (List.ofFn y) := by
  have htake : (List.ofFn y).take bP = List.ofFn y := List.take_of_length_le (by simp)
  unfold decRecVal
  rw [← htake]
  refine ofBits_take_eq_of_getD bP (recBits.drop (q * bP)) (List.ofFn y) fun j hj ↦ ?_
  rw [getD_drop, h j hj]
  simp [List.getD_eq_getElem?_getD, hj]

theorem decCoinPrime_congr {ps : List ℕ} {s_p : ℕ} {c₁ c₂ : List Bool}
    (h : ∀ j < s_p, c₁.getD j false = c₂.getD j false) :
    decCoinPrime ps s_p c₁ = decCoinPrime ps s_p c₂ := by
  unfold decCoinPrime; rw [ofBits_take_eq_of_getD s_p c₁ c₂ h]

theorem decCoinMat_congr {N p s_p s_mat : ℕ} {c₁ c₂ : List Bool}
    (h : ∀ j < s_p + N * N * s_mat, c₁.getD j false = c₂.getD j false) :
    decCoinMat N p s_p s_mat c₁ = decCoinMat N p s_p s_mat c₂ := by
  unfold decCoinMat
  refine List.map_congr_left fun i hi ↦ List.map_congr_left fun j hj ↦ ?_
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  have hij : i * N + j + 1 ≤ N * N := by
    have h1 : (i + 1) * N ≤ N * N := Nat.mul_le_mul_right N hi'
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hmul : (i * N + j) * s_mat + s_mat ≤ N * N * s_mat := by
    have h1 := Nat.mul_le_mul_right s_mat hij
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  congr 1
  exact ofBits_take_eq_of_getD s_mat _ _ fun u hu ↦ by
    rw [getD_drop, getD_drop, getD_drop, getD_drop]
    exact h _ (by omega)

theorem decCoinChal_congr {N p s_p s_mat s_r m : ℕ} {c₁ c₂ : List Bool}
    (h : ∀ j < s_p + N * N * s_mat + (m + 1) * s_r, c₁.getD j false = c₂.getD j false) :
    decCoinChal N p s_p s_mat s_r m c₁ = decCoinChal N p s_p s_mat s_r m c₂ := by
  unfold decCoinChal
  congr 1
  exact ofBits_take_eq_of_getD s_r _ _ fun u hu ↦ by
    rw [getD_drop, getD_drop]
    have hm : (m + 1) * s_r = m * s_r + s_r := by ring
    exact h _ (by omega)

/-- Causality of `lfknState`: state at round `m` depends only on `recBits` indices `<
lfknRoundStart N m * bP`. -/
theorem lfknState_congr_rec {N bP p s_p s_mat s_r : ℕ} {coins r₁ r₂ : List Bool} :
    ∀ m, (∀ j < lfknRoundStart N m * bP, r₁.getD j false = r₂.getD j false) →
      lfknState N bP p s_p s_mat s_r coins r₁ m = lfknState N bP p s_p s_mat s_r coins r₂ m
  | 0, h => by
    unfold lfknState
    split_ifs
    · rfl
    · have hv : decRecVal bP 0 r₁ = decRecVal bP 0 r₂ :=
        decRecVal_congr fun j hj ↦ by
          simpa using h j (by rw [lfknRoundStart_zero, one_mul]; exact hj)
      simp only [hv]
  | m + 1, h => by
    unfold lfknState
    split_ifs
    · rfl
    · have hle : lfknRoundStart N m ≤ lfknRoundStart N (m + 1) :=
        lfknRoundStart_mono (Nat.le_succ m)
      have hst := lfknState_congr_rec (p := p) (s_p := s_p) (s_mat := s_mat) (s_r := s_r)
        (coins := coins) m fun j hj ↦
        h j (lt_of_lt_of_le hj (Nat.mul_le_mul_right bP hle))
      have hmsg :
          ((List.range (lfknRoundLen N m)).map fun a ↦ decRecVal bP (lfknRoundStart N m + a) r₁) =
          ((List.range (lfknRoundLen N m)).map fun a ↦ decRecVal bP (lfknRoundStart N m +
            a) r₂) := by
        refine List.map_congr_left fun a ha ↦ decRecVal_congr fun j hj ↦ ?_
        have ha' := List.mem_range.mp ha
        have hlt : (lfknRoundStart N m + a) * bP + j < lfknRoundStart N (m + 1) * bP := by
          rw [lfknRoundStart_succ]
          have h1 : (lfknRoundStart N m + a + 1) * bP ≤
              (lfknRoundStart N m + lfknRoundLen N m) * bP :=
            Nat.mul_le_mul_right bP (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact h _ hlt
      simp only [hst, hmsg]

/-- Coin-prefix causality of `lfknState`: state at round `m` depends only on `coins` indices `<
s_p + N * N * s_mat + m * s_r`. -/
theorem lfknState_congr_coins {N bP p s_p s_mat s_r : ℕ} {c₁ c₂ recBits : List Bool} :
    ∀ m, (∀ j < s_p + N * N * s_mat + m * s_r, c₁.getD j false = c₂.getD j false) →
      lfknState N bP p s_p s_mat s_r c₁ recBits m = lfknState N bP p s_p s_mat s_r c₂ recBits m
  | 0, h => by
    unfold lfknState
    split_ifs
    · rfl
    · have hA : decCoinMat N p s_p s_mat c₁ = decCoinMat N p s_p s_mat c₂ :=
        decCoinMat_congr fun j hj ↦ h j (by omega)
      simp only [hA]
  | m + 1, h => by
    unfold lfknState
    split_ifs
    · rfl
    · have hst := lfknState_congr_coins (bP := bP) (p := p) (recBits := recBits) m fun j hj ↦
        h j (lt_of_lt_of_le hj (Nat.add_le_add_left (Nat.mul_le_mul_right s_r (Nat.le_succ m))
          (s_p + N * N * s_mat)))
      have hchal := decCoinChal_congr (N := N) (p := p) (s_p := s_p) (s_mat := s_mat)
        (s_r := s_r) (m := m) h
      simp only [hst, hchal]

/-- **Strict causality of `testOneQueryMatrix`**: the `q`-th query matrix (`q < testOneNumQueries
N`) depends only on recorded answers at slots `< q` (i.e., `recBits` indices `< q * bP`). -/
theorem testOneQueryMatrix_congr_rec {N bP p s_p s_mat s_r : ℕ} {coins r₁ r₂ : List Bool}
    {q : ℕ} (hq : q < testOneNumQueries N)
    (h : ∀ j < q * bP, r₁.getD j false = r₂.getD j false) :
    testOneQueryMatrix N bP p s_p s_mat s_r coins r₁ q =
      testOneQueryMatrix N bP p s_p s_mat s_r coins r₂ q := by
  unfold testOneQueryMatrix
  split_ifs with hq0
  · rfl
  · have hspec := lfknQueryRound_spec (show 1 ≤ q by omega) hq
    have hst := lfknState_congr_rec (N := N) (bP := bP) (p := p) (s_p := s_p) (s_mat := s_mat)
      (s_r := s_r) (coins := coins) (lfknQueryRound N q) fun j hj ↦
      h j (lt_of_lt_of_le hj (Nat.mul_le_mul_right bP hspec.2.1))
    simp only [hst]

/-! ### 3. Polynomial-time certificates for `TestOne` functions -/

theorem computableInPolyTime_lfknRoundStart {γ : Type} {enc : γ ↪ List Bool}
    {N m : γ → ℕ}
    (hN : ComputableInPolyTime N enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun c ↦ lfknRoundStart (N c) (m c)) enc encUnary := by
  have hterm : ComputableInPolyTime (fun q : γ × ℕ ↦ lfknRoundLen (N q.1) q.2)
      (encPair enc encUnary) encUnary := by
    have : ∀ q : γ × ℕ, lfknRoundLen (N q.1) q.2 =
        (N q.1 - 1 - q.2) * (N q.1 - 1 - q.2) + 1 := fun q ↦ by simp [lfknRoundLen, sq]
    simp_rw [this]; fun_prop
  have hflat : ComputableInPolyTime
      (fun c ↦ (List.range (m c)).flatMap fun i ↦ encUnary (lfknRoundLen (N c) i))
      enc encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hm)
      ((ComputableInPolyTime.of_eq (f := encUnary) (encOut := encBits) fun _ ↦ rfl).comp hterm)
  have hsum : ComputableInPolyTime
      (fun c ↦ ((List.range (m c)).map fun i ↦ lfknRoundLen (N c) i).sum) enc encUnary := by
    convert ComputableInPolyTime.length_bits.comp hflat using 1
    funext c; simp [List.length_flatMap, Turing.MultiTapeTM.encUnary_apply]
  unfold lfknRoundStart; fun_prop

theorem computableInPolyTime_testOneNumQueries {γ : Type} {enc : γ ↪ List Bool}
    {N : γ → ℕ} (hN : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun c ↦ testOneNumQueries (N c)) enc encUnary :=
  computableInPolyTime_lfknRoundStart hN (by fun_prop)

theorem computableInPolyTime_lfknQueryRound {γ : Type} {enc : γ ↪ List Bool}
    {N q : γ → ℕ}
    (hN : ComputableInPolyTime N enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun c ↦ lfknQueryRound (N c) (q c)) enc encUnary := by
  have hpred : ComputableInPolyTime
      (fun r : γ × ℕ ↦
        decide (lfknRoundStart (N r.1) r.2 ≤ q r.1 ∧ q r.1 < lfknRoundStart (N r.1) (r.2 + 1)))
      (encPair enc encUnary) encBool := by
    have hs1 := computableInPolyTime_lfknRoundStart (hN.comp (.fst enc encUnary))
      (.snd enc encUnary)
    have hr1 : ComputableInPolyTime (fun r : γ × ℕ ↦ r.2 + 1) (encPair enc encUnary) encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.snd enc encUnary).prod (.const 1))
    have hs2 := computableInPolyTime_lfknRoundStart (hN.comp (.fst enc encUnary)) hr1
    have hq' := hq.comp (.fst enc encUnary)
    have h1 := ComputableInPolyTime.unary_le.comp (hs1.prod hq')
    have h2 := ComputableInPolyTime.unary_lt.comp (hq'.prod hs2)
    convert ComputableInPolyTime.bool_and' h1 h2 using 1
    funext r; rw [Bool.eq_iff_iff]; simp
  have hfilt : ComputableInPolyTime
      (fun c ↦ (List.range (N c - 1)).filter fun m ↦
        decide (lfknRoundStart (N c) m ≤ q c ∧ q c < lfknRoundStart (N c) (m + 1)))
      enc (encList encUnary) :=
    ComputableInPolyTime.filterWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (by fun_prop : ComputableInPolyTime (fun c ↦ N c - 1) enc encUnary)) hpred
  have hhead : ComputableInPolyTime
      (fun c ↦ ((List.range (N c - 1)).filter fun m ↦
        decide (lfknRoundStart (N c) m ≤ q c ∧ q c < lfknRoundStart (N c) (m + 1))).headD 0)
      enc encUnary :=
    (ComputableInPolyTime.headD 0).comp hfilt
  convert hhead using 1
  funext c
  simp only [lfknQueryRound]
  generalize List.range (N c - 1) = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, List.filter_cons]
    cases decide (lfknRoundStart (N c) x ≤ q c ∧ q c < lfknRoundStart (N c) (x + 1))
    · exact ih
    · rfl

theorem computableInPolyTime_decCoinPrime {γ : Type} {enc : γ ↪ List Bool}
    {ps : γ → List ℕ} {s_p : γ → ℕ} {coins : γ → List Bool}
    (hps : ComputableInPolyTime ps enc (encList encUnary))
    (hsp : ComputableInPolyTime s_p enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encBits) :
    ComputableInPolyTime (fun c ↦ decCoinPrime (ps c) (s_p c) (coins c)) enc encUnary := by
  have hidx_bin : ComputableInPolyTime
      (fun c ↦ ofBits ((coins c).take (s_p c)) % (ps c).length) enc encNat := by
    have hval := ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.bitsTakeWithInput hcoins hsp)
    have hlen : ComputableInPolyTime (fun c ↦ (ps c).length) enc encUnary := by fun_prop
    exact ComputableInPolyTime.binary_mod.comp
      (hval.prod (ComputableInPolyTime.unary_to_binary.comp hlen))
  have hpred : ComputableInPolyTime
      (fun q : γ × ℕ ↦ decide (q.2 = ofBits ((coins q.1).take (s_p q.1)) % (ps q.1).length))
      (encPair enc encUnary) encBool := by
    have hj := ComputableInPolyTime.unary_to_binary.comp (.snd enc encUnary)
    have hr := hidx_bin.comp (.fst enc encUnary)
    have h1 := ComputableInPolyTime.binary_le.comp (hj.prod hr)
    have h2 := ComputableInPolyTime.binary_le.comp (hr.prod hj)
    convert ComputableInPolyTime.bool_and' h1 h2 using 1
    funext q; rw [Bool.eq_iff_iff]; simp; omega
  have hidx_un : ComputableInPolyTime
      (fun c ↦ ((List.range (ps c).length).filter fun j ↦
        decide (j = ofBits ((coins c).take (s_p c)) % (ps c).length)).headD 0) enc encUnary :=
    (ComputableInPolyTime.headD 0).comp
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp (by fun_prop)) hpred)
  have hget : ComputableInPolyTime
      (fun c ↦ (ps c).getD (((List.range (ps c).length).filter fun j ↦
        decide (j = ofBits ((coins c).take (s_p c)) % (ps c).length)).headD 0) 2) enc encUnary := by
    fun_prop
  convert hget using 1
  funext c
  dsimp only [decCoinPrime]
  by_cases hlen : (ps c).length = 0
  · have hnil : ps c = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil]; simp
  · have hlt : ofBits ((coins c).take (s_p c)) % (ps c).length < (ps c).length :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero hlen)
    have hfilt_eq : ∀ (M k : ℕ), k < M →
        ((List.range M).filter fun j ↦ decide (j = k)).headD 0 = k := by
      intro M k hk
      have hsub : (List.range M).filter (fun j ↦ decide (j = k)) = [k] := by
        induction M with
        | zero => omega
        | succ M ih =>
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt' | heq
          · simp [ih hlt', show M ≠ k by omega]
          · subst heq
            have hnil : (List.range k).filter (fun j ↦ decide (j = k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro j hj; simp [show j ≠ k by have := List.mem_range.mp hj; omega]
            simp [hnil]
      rw [hsub]; rfl
    rw [hfilt_eq (ps c).length _ hlt]

theorem computableInPolyTime_decCoinMat {γ : Type} {enc : γ ↪ List Bool}
    {N p s_p s_mat : γ → ℕ} {coins : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hsp : ComputableInPolyTime s_p enc encUnary)
    (hsmat : ComputableInPolyTime s_mat enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encBits) :
    ComputableInPolyTime (fun c ↦ decCoinMat (N c) (p c) (s_p c) (s_mat c) (coins c))
      enc encNatTable := by
  have hmatBits := ComputableInPolyTime.bitsDropWithInput hcoins hsp
  unfold decCoinMat
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN) ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (hN.comp (.fst enc encUnary))) ?_
  let encS := encPair (encPair enc encUnary) encUnary
  have hc : ComputableInPolyTime (fun s : (γ × ℕ) × ℕ ↦ s.1.1) encS enc :=
    (ComputableInPolyTime.fst (encPair enc encUnary) encUnary).fst'
  have hmb' := hmatBits.comp hc
  have hN' := hN.comp hc
  have hsmat' := hsmat.comp hc
  have hp' := ComputableInPolyTime.unary_to_binary.comp (hp.comp hc)
  have hslice : ComputableInPolyTime
      (fun s : (γ × ℕ) × ℕ ↦
        (((coins s.1.1).drop (s_p s.1.1)).drop ((s.1.2 * N s.1.1 + s.2) * s_mat s.1.1)).take
          (s_mat s.1.1)) encS encBits := by fun_prop
  exact ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.bitsToNat.comp hslice).prod hp')

theorem computableInPolyTime_decCoinChal {γ : Type} {enc : γ ↪ List Bool}
    {N p s_p s_mat s_r m : γ → ℕ} {coins : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hsp : ComputableInPolyTime s_p enc encUnary)
    (hsmat : ComputableInPolyTime s_mat enc encUnary)
    (hsr : ComputableInPolyTime s_r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encBits) :
    ComputableInPolyTime (fun c ↦ decCoinChal (N c) (p c) (s_p c) (s_mat c) (s_r c) (m c) (coins c))
      enc encNat := by
  have hslice : ComputableInPolyTime
      (fun c ↦ ((coins c).drop (s_p c + N c * N c * s_mat c + m c * s_r c)).take (s_r c))
      enc encBits := by fun_prop
  exact ComputableInPolyTime.binary_mod.comp
    ((ComputableInPolyTime.bitsToNat.comp hslice).prod
      (ComputableInPolyTime.unary_to_binary.comp hp))

theorem computableInPolyTime_decRecVal {γ : Type} {enc : γ ↪ List Bool}
    {bP q : γ → ℕ} {recBits : γ → List Bool}
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hrec : ComputableInPolyTime recBits enc encBits) :
    ComputableInPolyTime (fun c ↦ decRecVal (bP c) (q c) (recBits c)) enc encNat := by
  have hslice : ComputableInPolyTime
      (fun c ↦ ((recBits c).drop (q c * bP c)).take (bP c)) enc encBits := by fun_prop
  exact ComputableInPolyTime.bitsToNat.comp hslice

private lemma length_encNatTable_of_bound {M : List (List ℕ)} {N p : ℕ}
    (hM : M.length ≤ N) (hrows : ∀ row ∈ M, row.length ≤ N ∧ ∀ a ∈ row, a < p) :
    (encNatTable M).length ≤ N * (2 * (N * (2 * p + 1)) + 1) := by
  have hrow_len : ∀ row ∈ M, (encList encNat row).length ≤ N * (2 * p + 1) := by
    intro row hrow
    obtain ⟨hrlen, hralt⟩ := hrows row hrow
    have h1 := Turing.MultiTapeTM.length_encList_le encNat row (b := p) fun a ha ↦ by
      have ha_lt := hralt a ha
      rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_self a).trans ha_lt.le
    exact h1.trans (Nat.mul_le_mul_right _ hrlen)
  exact (Turing.MultiTapeTM.length_encList_le (encList encNat) M hrow_len).trans
    (Nat.mul_le_mul_right _ hM)

theorem computableInPolyTime_lfknState {γ : Type} {enc : γ ↪ List Bool}
    {N bP p s_p s_mat s_r m : γ → ℕ} {coins recBits : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hsp : ComputableInPolyTime s_p enc encUnary)
    (hsmat : ComputableInPolyTime s_mat enc encUnary)
    (hsr : ComputableInPolyTime s_r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encBits)
    (hrec : ComputableInPolyTime recBits enc encBits) :
    ComputableInPolyTime
      (fun c ↦ lfknState (N c) (bP c) (p c) (s_p c) (s_mat c) (s_r c) (coins c) (recBits c) (m c))
      enc (encPair encNatTable (encPair encNat encBool)) := by
  let encB := encPair encNatTable (encPair encNat encBool)
  let initFn (c : γ) : List (List ℕ) × ℕ × Bool :=
    if p c = 0 then ([], 0, false)
    else
      let A₀ := decCoinMat (N c) (p c) (s_p c) (s_mat c) (coins c)
      let v₀ := decRecVal (bP c) 0 (recBits c)
      (A₀, v₀, decide (v₀ < p c))
  let stepFn (c : γ) (st : List (List ℕ) × ℕ × Bool) (i : ℕ) : List (List ℕ) × ℕ × Bool :=
    if p c = 0 then ([], 0, false)
    else
      let k := N c - i
      let start := lfknRoundStart (N c) i
      let msg := (List.range (lfknRoundLen (N c) i)).map fun a ↦
        decRecVal (bP c) (start + a) (recBits c)
      let ok' := st.2.2 && lfknRoundCheck k (p c) st.2.1 st.1 msg
      let next := lfknRoundNext k (p c) st.1 msg
        (decCoinChal (N c) (p c) (s_p c) (s_mat c) (s_r c) i (coins c))
      (next.1, next.2, ok')
  have hinit : ComputableInPolyTime initFn enc encB := by
    have hA₀ := computableInPolyTime_decCoinMat hN hp hsp hsmat hcoins
    have hv₀ := computableInPolyTime_decRecVal hbP (.const 0) hrec
    have hlt := ComputableInPolyTime.binary_lt' hv₀ (ComputableInPolyTime.unary_to_binary.comp hp)
    have hnz : ComputableInPolyTime (fun c ↦ decide (p c = 0)) enc encBool := by fun_prop
    have hconst : ComputableInPolyTime (fun _ : γ ↦ (([] : List (List ℕ)), (0, false))) enc encB :=
      ComputableInPolyTime.const _
    convert hnz.ite' hconst (hA₀.prod (hv₀.prod hlt)) using 1
    funext c; simp [initFn]
  have hstep : ComputableInPolyTime
      (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦ stepFn r.1.1 r.1.2 r.2)
      (encPair (encPair enc encB) encUnary) encB := by
    let encR := encPair (encPair enc encB) encUnary
    have hc : ComputableInPolyTime (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦ r.1.1)
        encR enc := (ComputableInPolyTime.fst (encPair enc encB) encUnary).fst'
    have hst : ComputableInPolyTime (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦ r.1.2)
        encR encB := (ComputableInPolyTime.fst (encPair enc encB) encUnary).snd'
    have hi : ComputableInPolyTime (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦ r.2)
        encR encUnary := ComputableInPolyTime.snd (encPair enc encB) encUnary
    have hN' := hN.comp hc; have hbP' := hbP.comp hc; have hp' := hp.comp hc
    have hsp' := hsp.comp hc; have hsmat' := hsmat.comp hc; have hsr' := hsr.comp hc
    have hcoins' := hcoins.comp hc; have hrec' := hrec.comp hc
    have hk : ComputableInPolyTime (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦ N r.1.1 - r.2)
        encR encUnary := by fun_prop
    have hstart := computableInPolyTime_lfknRoundStart hN' hi
    have hlen : ComputableInPolyTime
        (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦ lfknRoundLen (N r.1.1) r.2)
        encR encUnary := by
      have : ∀ r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ, lfknRoundLen (N r.1.1) r.2 =
          (N r.1.1 - 1 - r.2) * (N r.1.1 - 1 - r.2) + 1 := fun _ ↦ by simp [lfknRoundLen, sq]
      simp_rw [this]; fun_prop
    have hmsg : ComputableInPolyTime
        (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦
          (List.range (lfknRoundLen (N r.1.1) r.2)).map fun a ↦
            decRecVal (bP r.1.1) (lfknRoundStart (N r.1.1) r.2 + a) (recBits r.1.1))
        encR (encList encNat) :=
      ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hlen)
        (computableInPolyTime_decRecVal (hbP'.comp (.fst encR encUnary))
          (ComputableInPolyTime.unary_add.comp
            ((hstart.comp (.fst encR encUnary)).prod (.snd encR encUnary)))
          (hrec'.comp (.fst encR encUnary)))
    have hchk := computableInPolyTime_lfknRoundCheck hk hp' hst.snd'.fst' hst.fst' hmsg
    have hok' := ComputableInPolyTime.bool_and' hst.snd'.snd' hchk
    have hchal := computableInPolyTime_decCoinChal hN' hp' hsp' hsmat' hsr' hi hcoins'
    have hnext := computableInPolyTime_lfknRoundNext hk hp' hst.fst' hmsg hchal
    have hnz : ComputableInPolyTime (fun r : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦
        decide (p r.1.1 = 0)) encR encBool := by fun_prop
    have hconst : ComputableInPolyTime
        (fun _ : (γ × (List (List ℕ) × ℕ × Bool)) × ℕ ↦ (([] : List (List ℕ)), (0, false)))
        encR encB := ComputableInPolyTime.const _
    convert hnz.ite' hconst (hnext.fst'.prod (hnext.snd'.prod hok')) using 1
    funext r; simp [stepFn]
  have hpoly_g : _root_.Turing.MultiTapeTM.PolyBounded (fun c ↦ (enc c).length)
      (fun c ↦ 2 * (N c * (2 * (N c * (2 * p c + 1)) + 1)) + 2 * p c + 16) := by
    have h1 := hN.polyBounded
    have h2 := hp.polyBounded
    have hc2 : _root_.Turing.MultiTapeTM.PolyBounded (fun c ↦ (enc c).length) (fun _ ↦ 2) :=
      _root_.Turing.MultiTapeTM.PolyBounded.const 2
    have hc1 : _root_.Turing.MultiTapeTM.PolyBounded (fun c ↦ (enc c).length) (fun _ ↦ 1) :=
      _root_.Turing.MultiTapeTM.PolyBounded.const 1
    have hc16 : _root_.Turing.MultiTapeTM.PolyBounded (fun c ↦ (enc c).length) (fun _ ↦ 16) :=
      _root_.Turing.MultiTapeTM.PolyBounded.const 16
    exact ((hc2.mul (h1.mul ((hc2.mul (h1.mul ((hc2.mul h2).add hc1))).add hc1))).add
      (hc2.mul h2)).add hc16
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := enc) (encA := encUnary) (encL := encList encUnary) (encB := encB)
    (par := id) (list := fun c ↦ List.range (m c)) (init := initFn) (step := stepFn)
    .id' (ComputableInPolyTime.range.comp hm) hinit hstep hpoly_g (fun c st i _ ↦ by
      dsimp only [stepFn, id_eq]
      split_ifs with hp0
      · have hconst_le : (encB ([], 0, false)).length ≤ 16 := by
          have hnil : (encNatTable []).length ≤ 0 := by
            have h := Turing.MultiTapeTM.length_encList_le (encList encNat) [] (b := 0) (by simp)
            simp at h ⊢
          have h0 : (encNat 0).length = 0 := by
            rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]; simp
          simp only [encB, Turing.MultiTapeTM.length_encPair, Turing.MultiTapeTM.encBool_apply,
            List.length_singleton, h0]
          omega
        omega
      · have hp_pos : 0 < p c := Nat.pos_of_ne_zero hp0
        simp only [encB, Turing.MultiTapeTM.length_encPair, Turing.MultiTapeTM.encBool_apply,
          List.length_singleton]
        rw [lfknRoundNext_fst]
        have hmat_le :
            (encNatTable (curveMatrixNat (N c - i) (p c) st.1
              (decCoinChal (N c) (p c) (s_p c) (s_mat c) (s_r c) i (coins c)))).length ≤
              N c * (2 * (N c * (2 * p c + 1)) + 1) := by
          set M := curveMatrixNat (N c - i) (p c) st.1
            (decCoinChal (N c) (p c) (s_p c) (s_mat c) (s_r c) i (coins c))
          refine length_encNatTable_of_bound (by rw [length_curveMatrixNat]; omega) ?_
          intro row hrow
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
          have hr_lt : r < N c - i - 1 := by rwa [length_curveMatrixNat] at hr
          have hget_row : M.getD r [] = M[r]'hr := by simp [List.getD_eq_getElem?_getD, hr]
          have hrlen : (M[r]'hr).length = N c - i - 1 := by
            rw [← hget_row]; exact row_length_curveMatrixNat _ _ _ _ _ hr_lt
          refine ⟨by omega, fun a ha ↦ ?_⟩
          obtain ⟨col, hcol, rfl⟩ := List.mem_iff_getElem.mp ha
          have hcol_lt : col < N c - i - 1 := by omega
          have hget_a : (M.getD r []).getD col 0 = (M[r]'hr)[col]'hcol := by
            rw [hget_row]; simp [List.getD_eq_getElem?_getD, hcol]
          rw [← hget_a]
          exact entry_lt_curveMatrixNat hp_pos _ _ _ _ hr_lt hcol_lt
        have hv_le : (encNat (lfknRoundNext (N c - i) (p c) st.1
            ((List.range (lfknRoundLen (N c) i)).map fun a ↦
              decRecVal (bP c) (lfknRoundStart (N c) i + a) (recBits c))
            (decCoinChal (N c) (p c) (s_p c) (s_mat c) (s_r c) i (coins c))).2).length ≤ p c := by
          rw [Turing.MultiTapeTM.encNat_apply, Nat.size_eq_bits_len]
          exact (Nat.size_le_self _).trans (lfknRoundNext_snd_lt hp_pos _ _ _).le
        omega)
  convert hfold using 1
  funext c
  have hgen : ∀ k, lfknState (N c) (bP c) (p c) (s_p c) (s_mat c) (s_r c) (coins c) (recBits c) k =
      (List.range k).foldl (stepFn c) (initFn c) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
      rfl
  exact hgen (m c)

theorem computableInPolyTime_testOneQueryMatrix {γ : Type} {enc : γ ↪ List Bool}
    {N bP p s_p s_mat s_r q : γ → ℕ} {coins recBits : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hsp : ComputableInPolyTime s_p enc encUnary)
    (hsmat : ComputableInPolyTime s_mat enc encUnary)
    (hsr : ComputableInPolyTime s_r enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encBits)
    (hrec : ComputableInPolyTime recBits enc encBits)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime
      (fun c ↦ testOneQueryMatrix (N c) (bP c) (p c) (s_p c) (s_mat c) (s_r c)
        (coins c) (recBits c) (q c))
      enc encNatTable := by
  have hm := computableInPolyTime_lfknQueryRound hN hq
  have hst := computableInPolyTime_lfknState hN hbP hp hsp hsmat hsr hm hcoins hrec
  have hstart := computableInPolyTime_lfknRoundStart hN hm
  have ha1 : ComputableInPolyTime (fun c ↦ q c - lfknRoundStart (N c) (lfknQueryRound (N c) (q c)) +
      1) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hk_poly : ComputableInPolyTime (fun c ↦ N c - lfknQueryRound (N c) (q c)) enc encUnary := by
    fun_prop
  have hcur := computableInPolyTime_curveMatrixNat hk_poly hp hst.fst' ha1
  have hpad := computableInPolyTime_padNatTable hN hcur
  have hmat0 := computableInPolyTime_decCoinMat hN hp hsp hsmat hcoins
  have hcond : ComputableInPolyTime (fun c ↦ decide (q c = 0)) enc encBool := by fun_prop
  convert hcond.ite' hmat0 hpad using 1
  funext c; simp [testOneQueryMatrix]

theorem computableInPolyTime_testOneFinalOk {γ : Type} {enc : γ ↪ List Bool}
    {N bP p s_p s_mat s_r : γ → ℕ} {coins recBits : γ → List Bool}
    (hN : ComputableInPolyTime N enc encUnary)
    (hbP : ComputableInPolyTime bP enc encUnary)
    (hp : ComputableInPolyTime p enc encUnary)
    (hsp : ComputableInPolyTime s_p enc encUnary)
    (hsmat : ComputableInPolyTime s_mat enc encUnary)
    (hsr : ComputableInPolyTime s_r enc encUnary)
    (hcoins : ComputableInPolyTime coins enc encBits)
    (hrec : ComputableInPolyTime recBits enc encBits) :
    ComputableInPolyTime
      (fun c ↦ testOneFinalOk (N c) (bP c) (p c) (s_p c) (s_mat c) (s_r c) (coins c) (recBits c))
      enc encBool := by
  have hm_poly : ComputableInPolyTime (fun c ↦ N c - 1) enc encUnary := by fun_prop
  have hst := computableInPolyTime_lfknState hN hbP hp hsp hsmat hsr hm_poly hcoins hrec
  have hp_b := ComputableInPolyTime.unary_to_binary.comp hp
  have hv_mod := ComputableInPolyTime.binary_mod.comp (hst.snd'.fst'.prod hp_b)
  have hA00 : ComputableInPolyTime
      (fun c ↦ (((lfknState (N c) (bP c) (p c) (s_p c) (s_mat c) (s_r c)
        (coins c) (recBits c) (N c - 1)).1.getD 0 []).getD 0 0)) enc encNat := by
    have hst1 := hst.fst'; fun_prop
  have hA_mod := ComputableInPolyTime.binary_mod.comp (hA00.prod hp_b)
  have heq : ComputableInPolyTime
      (fun c ↦ decide ((lfknState (N c) (bP c) (p c) (s_p c) (s_mat c) (s_r c)
          (coins c) (recBits c) (N c - 1)).2.1 % p c =
        (((lfknState (N c) (bP c) (p c) (s_p c) (s_mat c) (s_r c)
          (coins c) (recBits c) (N c - 1)).1.getD 0 []).getD 0 0) % p c)) enc encBool := by
    have h1 := ComputableInPolyTime.binary_le.comp (hv_mod.prod hA_mod)
    have h2 := ComputableInPolyTime.binary_le.comp (hA_mod.prod hv_mod)
    convert ComputableInPolyTime.bool_and' h1 h2 using 1
    funext c; rw [Bool.eq_iff_iff]; simp; omega
  exact ComputableInPolyTime.bool_and' hst.snd'.snd' heq

end Papers.arxiv_2403_09994
