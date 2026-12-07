module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19773.WordRAMDefs
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Word-RAM Setup and Subgraph Buffering Primitives

This module implements and verifies the `Cslib.WordRAM` setup and workspace-copying primitives
used by the Case 3(a)/3(b) and top-level Algorithm 2.1, Lemma 3.1, and Algorithm 4.1 modules
(`WordRAMCases.lean`, `WordRAMAlgos.lean`):

* `Papers.arxiv_2409_19773.targetCount`, `targetCountPrefix`, `targetPrefixList`: cardinality and
  ordered prefix lists for the target vertex set `T : Fin n → Bool`.
* `Papers.arxiv_2409_19773.setupAlgoCode`, `setupAlgoCode_spec`: initializes registers and memory
  offsets from `Data.init (encodeInstance n T es)`, counts `|T|`, and finds a witness `w₀ ∉ T`.
* `Papers.arxiv_2409_19773.copyInputToWbCode`, `copyInputToWbCode_spec`: copies the input edge list
  (optionally reversed) into the subroutine workspace buffer (`O(m)` instructions).
* `Papers.arxiv_2409_19773.copyComplToWbCode`, `copyComplToWbCode_spec`: filters and re-indexes
  edges of `G \ {y₀}` (or `G^R \ {y₀}`) into the subroutine workspace buffer (`O(m)` instructions).
-/

open Cslib.WordRAM Relation Set TauCeti
open scoped Finset

namespace Papers.arxiv_2409_19773

public section

/-! ### Prefix cardinality and ordered vertex-list helpers for target set `T` -/

/-- Number of vertices `v < k` belonging to `T`. -/
@[expose] def targetCountPrefix {n : ℕ} (T : Fin n → Bool) (k : ℕ) : ℕ :=
  #(Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ T v = true)

/-- Total number of vertices in `T`. -/
@[expose] def targetCount {n : ℕ} (T : Fin n → Bool) : ℕ :=
  #(Finset.univ.filter fun v : Fin n ↦ T v = true)

theorem targetCountPrefix_def {n : ℕ} (T : Fin n → Bool) (k : ℕ) :
    targetCountPrefix T k = #(Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ T v = true) := rfl

theorem targetCount_def {n : ℕ} (T : Fin n → Bool) :
    targetCount T = #(Finset.univ.filter fun v : Fin n ↦ T v = true) := rfl

theorem targetCountPrefix_zero {n : ℕ} (T : Fin n → Bool) : targetCountPrefix T 0 = 0 := by
  simp [targetCountPrefix]

theorem targetCountPrefix_full {n : ℕ} (T : Fin n → Bool) :
    targetCountPrefix T n = targetCount T := by
  unfold targetCountPrefix targetCount
  congr 1
  ext v
  simp

theorem targetCountPrefix_mono {n : ℕ} (T : Fin n → Bool) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    targetCountPrefix T k₁ ≤ targetCountPrefix T k₂ := by
  unfold targetCountPrefix
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact ⟨hv.1.trans_le h, hv.2⟩

theorem targetCountPrefix_succ {n : ℕ} (T : Fin n → Bool) {k : ℕ} (hk : k < n) :
    targetCountPrefix T (k + 1) = targetCountPrefix T k + (T ⟨k, hk⟩).toNat := by
  unfold targetCountPrefix
  by_cases hTk : T ⟨k, hk⟩ = true
  · have hins : (Finset.univ.filter fun v : Fin n ↦ v.val < k + 1 ∧ T v = true) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ T v = true) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hvlt, hvT⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hvlt with hlt | heq
        · exact Or.inr ⟨hlt, hvT⟩
        · exact Or.inl heq
      · rintro (rfl | ⟨hlt, hvT⟩)
        · exact ⟨Nat.lt_succ_self _, hTk⟩
        · exact ⟨hlt.trans (Nat.lt_succ_self _), hvT⟩
    have hnot : (⟨k, hk⟩ : Fin n) ∉
        Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ T v = true := by
      simp
    rw [hins, Finset.card_insert_of_notMem hnot, hTk]
    rfl
  · have hfalse : T ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hTk
    have heq : (Finset.univ.filter fun v : Fin n ↦ v.val < k + 1 ∧ T v = true) =
        Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ T v = true := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvlt, hvT⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hvlt with hlt | hveq
        · exact ⟨hlt, hvT⟩
        · exfalso
          have hvfin : v = ⟨k, hk⟩ := Fin.ext hveq
          rw [hvfin, hfalse] at hvT
          exact Bool.false_ne_true hvT
      · rintro ⟨hlt, hvT⟩
        exact ⟨hlt.trans (Nat.lt_succ_self _), hvT⟩
    rw [heq, hfalse]
    simp

theorem targetCountPrefix_le {n : ℕ} (T : Fin n → Bool) (k : ℕ) :
    targetCountPrefix T k ≤ k := by
  induction k with
  | zero => simp [targetCountPrefix_zero]
  | succ k ih =>
    by_cases hk : k < n
    · rw [targetCountPrefix_succ T hk]
      have hb : (T ⟨k, hk⟩).toNat ≤ 1 := by cases T ⟨k, hk⟩ <;> simp
      omega
    · have heq : targetCountPrefix T (k + 1) = targetCountPrefix T k := by
        unfold targetCountPrefix
        congr 1
        ext v
        have hvn : v.val < n := v.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hv, hT⟩ <;> exact ⟨by omega, hT⟩
      omega

theorem targetCount_le_card {n : ℕ} (T : Fin n → Bool) : targetCount T ≤ n := by
  simpa [targetCountPrefix_full] using targetCountPrefix_le T n

theorem targetCount_eq_zero_iff {n : ℕ} (T : Fin n → Bool) :
    targetCount T = 0 ↔ targetSet T = ∅ := by
  simp only [targetCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Set.eq_empty_iff_forall_notMem, mem_targetSet_iff]

theorem targetCount_eq_card_iff {n : ℕ} (T : Fin n → Bool) :
    targetCount T = n ↔ targetSet T = Set.univ := by
  unfold targetCount
  conv_lhs => rhs; rw [← Finset.card_fin n]
  rw [Finset.card_filter_eq_iff]
  simp [Set.eq_univ_iff_forall, mem_targetSet_iff]

/-- Ordered list of target vertices `v : Fin n` with `v.val < k` and `T v = true`. -/
@[expose] def targetPrefixList {n : ℕ} (T : Fin n → Bool) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 =>
    if hk : k < n then
      if T ⟨k, hk⟩ = true then targetPrefixList T k ++ [⟨k, hk⟩] else targetPrefixList T k
    else targetPrefixList T k

theorem targetPrefixList_zero {n : ℕ} (T : Fin n → Bool) : targetPrefixList T 0 = [] := rfl

theorem targetPrefixList_succ_true {n : ℕ} (T : Fin n → Bool) {k : ℕ} (hk : k < n)
    (hTk : T ⟨k, hk⟩ = true) :
    targetPrefixList T (k + 1) = targetPrefixList T k ++ [⟨k, hk⟩] := by
  simp [targetPrefixList, hk, hTk]

theorem targetPrefixList_succ_false {n : ℕ} (T : Fin n → Bool) {k : ℕ} (hk : k < n)
    (hTk : T ⟨k, hk⟩ = false) :
    targetPrefixList T (k + 1) = targetPrefixList T k := by
  simp [targetPrefixList, hk, hTk]

theorem length_targetPrefixList {n : ℕ} (T : Fin n → Bool) (k : ℕ) :
    (targetPrefixList T k).length = targetCountPrefix T k := by
  induction k with
  | zero => simp [targetPrefixList, targetCountPrefix_zero]
  | succ k ih =>
    by_cases hk : k < n
    · rw [targetCountPrefix_succ T hk]
      simp only [targetPrefixList, hk, ↓reduceDIte]
      by_cases hTk : T ⟨k, hk⟩ = true
      · simp [hTk, ih]
      · have hfalse : T ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hTk
        simp [hfalse, ih]
    · simp only [targetPrefixList, hk, ↓reduceDIte]
      have heq : targetCountPrefix T (k + 1) = targetCountPrefix T k := by
        unfold targetCountPrefix
        congr 1
        ext v
        have hvn : v.val < n := v.isLt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨hv, hT⟩ <;> exact ⟨by omega, hT⟩
      rw [heq, ih]

theorem mem_targetPrefixList_iff {n : ℕ} (T : Fin n → Bool) (k : ℕ) (v : Fin n) :
    v ∈ targetPrefixList T k ↔ v.val < k ∧ T v = true := by
  induction k with
  | zero => simp [targetPrefixList]
  | succ k ih =>
    by_cases hk : k < n
    · simp only [targetPrefixList, hk, ↓reduceDIte]
      by_cases hTk : T ⟨k, hk⟩ = true
      · simp only [hTk, ↓reduceIte, List.mem_append, List.mem_singleton, ih, Fin.ext_iff]
        constructor
        · rintro (⟨hlt, hTv⟩ | heq)
          · exact ⟨hlt.trans (Nat.lt_succ_self _), hTv⟩
          · have hvfin : v = ⟨k, hk⟩ := Fin.ext heq
            exact ⟨by omega, hvfin ▸ hTk⟩
        · rintro ⟨hvlt, hTv⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hvlt with hlt | heq
          · exact Or.inl ⟨hlt, hTv⟩
          · exact Or.inr heq
      · have hfalse : T ⟨k, hk⟩ = false := Bool.eq_false_iff.mpr hTk
        simp only [hTk, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨hlt, hTv⟩; exact ⟨hlt.trans (Nat.lt_succ_self _), hTv⟩
        · rintro ⟨hvlt, hTv⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hvlt with hlt | heq
          · exact ⟨hlt, hTv⟩
          · exfalso
            have hvfin : v = ⟨k, hk⟩ := Fin.ext heq
            rw [hvfin, hfalse] at hTv
            exact Bool.false_ne_true hTv
    · simp only [targetPrefixList, hk, ↓reduceDIte, ih]
      have hvn : v.val < n := v.isLt
      constructor <;> rintro ⟨hv, hT⟩ <;> exact ⟨by omega, hT⟩

/-! ### `setupAlgoCode`: register and layout initialization -/

section HelperCode

open MainReg

/-- Initialize constant, layout, target-count, and witness `w₀ ∉ T` registers from
`Data.init (encodeInstance n T es)`. Takes `8 * n + 24` instructions. -/
@[expose] def setupAlgoCode : Code .standard 40 :=
  ram[
    cZero ← #0;
    cOne ← #1;
    cTwo ← #2;
    cThree ← #3;
    rN ← *cOne;
    rM ← *cTwo;
    rTmp1 ← rM + rM;
    rTmp2 ← cThree + rN;
    rActBase ← rTmp2 + rTmp1;
    rResBase ← rActBase + rM;
    rTmp1 ← rN + rN;
    rTmp1 ← rTmp1 + rTmp1;
    rTmp1 ← rTmp1 + rTmp1;
    rTmp2 ← rTmp1 + rTmp1;
    rAct2Base ← rResBase + cOne;
    rAct2Base ← rAct2Base + rTmp2;
    rOutBase ← rAct2Base + rTmp1;
    rWb ← rOutBase + cTwo;
    rWb ← rWb + rTmp2;
    rCntT ← #0;
    rW0 ← #0;
    rI ← #0;
    while rI < rN do [
      rPtr ← cThree + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        rCntT ← rCntT + cOne
      ] else [
        rW0 ← rI
      ];
      rI ← rI + cOne
    ]
  ]

theorem setupAlgoCode_spec {w n : ℕ} {T : Fin n → Bool} {es : List (ℕ × ℕ)}
    (hfit : Fits w (workBaseAddr n es.length)) :
    let x₀ : Data 40 := Data.init (encodeInstance n T es)
    ∃ y, ExecWithin w setupAlgoCode x₀ y (8 * n + 24) ∧
      y.mem = x₀.mem ∧
      y.regs cZero = 0 ∧ y.regs cOne = 1 ∧ y.regs cTwo = 2 ∧ y.regs cThree = 3 ∧
      y.regs rN = n ∧ y.regs rM = es.length ∧
      y.regs rActBase = actBaseAddr n es.length ∧
      y.regs rResBase = resBaseAddr n es.length ∧
      y.regs rAct2Base = act2BaseAddr n es.length ∧
      y.regs rOutBase = outBaseAddr n es.length ∧
      y.regs rWb = workBaseAddr n es.length ∧
      y.regs rCntT = targetCount T ∧
      (targetCount T < n → ∃ w0 : Fin n, y.regs rW0 = w0.val ∧ T w0 = false) := by
  intro x₀
  have hb := Block.holdsList_init (r := 40) (encodeInstance n T es)
  have hlen_enc : (encodeInstance n T es).length = 2 + n + 2 * es.length :=
    length_encodeInstance n T es
  have hx0_1 : x₀.mem 1 = n := by
    have h := hb.get 0 (by omega)
    simp only [encodeInstance_def] at h
    exact h
  have hx0_2 : x₀.mem 2 = es.length := by
    have h := hb.get 1 (by omega)
    simp only [encodeInstance_def] at h
    exact h
  have hT_init : HoldsBoolVec 3 T x₀.mem := holdsBoolVec_init n T es
  have hfit_0 : Fits w 0 := hfit.of_le (by simp [workBaseAddr_eq])
  have hfit_1 : Fits w 1 := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_2 : Fits w 2 := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_3 : Fits w 3 := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_2m : Fits w (es.length + es.length) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_3n : Fits w (3 + n) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_3n2m : Fits w (3 + n + (es.length + es.length)) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_3n3m : Fits w (3 + n + (es.length + es.length) + es.length) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_3n3m1 : Fits w (3 + n + (es.length + es.length) + es.length + 1) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_2n : Fits w (n + n) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_4n : Fits w (n + n + (n + n)) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_8n : Fits w (n + n + (n + n) + (n + n + (n + n))) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_16n : Fits w ((n + n + (n + n) + (n + n + (n + n))) +
      (n + n + (n + n) + (n + n + (n + n)))) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_a2 : Fits w (3 + n + (es.length + es.length) + es.length + 1 +
      ((n + n + (n + n) + (n + n + (n + n))) +
        (n + n + (n + n) + (n + n + (n + n))))) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_out' : Fits w (3 + n + (es.length + es.length) + es.length + 1 +
      ((n + n + (n + n) + (n + n + (n + n))) +
        (n + n + (n + n) + (n + n + (n + n)))) +
      (n + n + (n + n) + (n + n + (n + n)))) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_o2' : Fits w (3 + n + (es.length + es.length) + es.length + 1 +
      ((n + n + (n + n) + (n + n + (n + n))) +
        (n + n + (n + n) + (n + n + (n + n)))) +
      (n + n + (n + n) + (n + n + (n + n))) + 2) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  have hfit_wb' : Fits w (3 + n + (es.length + es.length) + es.length + 1 +
      ((n + n + (n + n) + (n + n + (n + n))) +
        (n + n + (n + n) + (n + n + (n + n)))) +
      (n + n + (n + n) + (n + n + (n + n))) + 2 +
      ((n + n + (n + n) + (n + n + (n + n))) +
        (n + n + (n + n) + (n + n + (n + n))))) :=
    hfit.of_le (by simp [workBaseAddr_eq]; omega)
  refine WP.exists_execWithin (w := w) (c := setupAlgoCode) ?_
  unfold setupAlgoCode
  wram_exec [hx0_1, hx0_2]
  let P (i : ℕ) (z : Data 40) : Prop :=
    z.mem = x₀.mem ∧
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cTwo = 2 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rM = es.length ∧
    z.regs rActBase = actBaseAddr n es.length ∧
    z.regs rResBase = resBaseAddr n es.length ∧
    z.regs rAct2Base = act2BaseAddr n es.length ∧
    z.regs rOutBase = outBaseAddr n es.length ∧
    z.regs rWb = workBaseAddr n es.length ∧
    z.regs rCntT = targetCountPrefix T i ∧
    (targetCountPrefix T i < i → ∃ w0 : Fin n, w0.val < i ∧ z.regs rW0 = w0.val ∧ T w0 = false)
  let body : Code .standard 40 :=
    ram[
      rPtr ← cThree + rI;
      rTmp1 ← *rPtr;
      if rTmp1 = cOne then [
        rCntT ← rCntT + cOne
      ] else [
        rW0 ← rI
      ];
      rI ← rI + cOne
    ]
  refine WP.of_spec (ExecWithin.loop_count (B := .standard) (w := w) (N := n) (T := 6)
    (index := rI) (limit := rN) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hzmem, hz0, hz1, hz2, hz3, hzn, hzm, hzab, hzrb, hza2b, hzob, hzwb,
        hzcnt, hzw0⟩
      set i := z.regs rI
      have hi_eq : z.regs rI = i := rfl
      have hi_lt : i < n := hlt
      have hfit_3i : Fits w (3 + i) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
      have hfit_i1 : Fits w (i + 1) := hfit.of_le (by simp [workBaseAddr_eq]; omega)
      have hcnt_le : targetCountPrefix T i ≤ i := targetCountPrefix_le T i
      have hfit_c1 : Fits w (targetCountPrefix T i + 1) :=
        hfit.of_le (by simp [workBaseAddr_eq]; omega)
      have hz_Ti : z.mem (3 + i) = (T ⟨i, hi_lt⟩).toNat := by
        rw [hzmem]
        exact hT_init ⟨i, hi_lt⟩
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body]
      by_cases hTi : T ⟨i, hi_lt⟩ = true
      · have hm1 : z.mem (3 + i) = 1 := by simp [hz_Ti, hTi]
        wram_exec [hz3, hz1, hzcnt, hi_eq, hm1]
        refine ⟨⟨hzmem, by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hz3], by wram_simp [hzn], by wram_simp [hzm], by wram_simp [hzab],
          by wram_simp [hzrb], by wram_simp [hza2b], by wram_simp [hzob], by wram_simp [hzwb],
          ?_, ?_⟩, by wram_simp⟩
        · rw [targetCountPrefix_succ T hi_lt, hTi]
          wram_simp
          simp
        · intro hlt'
          rw [targetCountPrefix_succ T hi_lt, hTi] at hlt'
          obtain ⟨w0, hw0_lt, hw0_reg, hw0_T⟩ :=
            hzw0 (by simp only [Bool.toNat_true] at hlt'; omega)
          exact ⟨w0, hw0_lt.trans (Nat.lt_succ_self _), by wram_simp [hw0_reg], hw0_T⟩
      · have hfalse : T ⟨i, hi_lt⟩ = false := Bool.eq_false_iff.mpr hTi
        have hm0 : z.mem (3 + i) = 0 := by simp [hz_Ti, hfalse]
        wram_exec [hz3, hz1, hi_eq, hm0]
        refine ⟨⟨hzmem, by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2],
          by wram_simp [hz3], by wram_simp [hzn], by wram_simp [hzm], by wram_simp [hzab],
          by wram_simp [hzrb], by wram_simp [hza2b], by wram_simp [hzob], by wram_simp [hzwb],
          ?_, ?_⟩, by wram_simp⟩
        · rw [targetCountPrefix_succ T hi_lt, hfalse]
          wram_simp
          simp [hzcnt]
        · intro _
          exact ⟨⟨i, hi_lt⟩, Nat.lt_succ_self _, by wram_simp, hfalse⟩)
    (by wram_simp; omega)
    ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp [actBaseAddr_eq]; omega, by wram_simp [resBaseAddr_eq, actBaseAddr_eq]; omega,
      by wram_simp [act2BaseAddr_eq, resBaseAddr_eq, actBaseAddr_eq]; omega,
      by wram_simp [outBaseAddr_eq, act2BaseAddr_eq, resBaseAddr_eq, actBaseAddr_eq]; omega,
      by wram_simp [workBaseAddr_eq, outBaseAddr_eq, act2BaseAddr_eq, resBaseAddr_eq,
        actBaseAddr_eq]; omega,
      by wram_simp [targetCountPrefix_zero], fun h ↦ absurd h (Nat.not_lt_zero _)⟩) ?_
  rintro y ⟨⟨hymem, hy0, hy1, hy2, hy3, hyn, hym, hyab, hyrb, hya2b, hyob, hywb,
    hycnt, hyw0⟩, _⟩
  rw [targetCountPrefix_full] at hycnt hyw0
  refine ⟨by wram_simp; omega, hymem, hy0, hy1, hy2, hy3, hyn, hym, hyab, hyrb, hya2b,
    hyob, hywb, hycnt, ?_⟩
  intro hlt
  obtain ⟨w0, _, hw0_reg, hw0_T⟩ := hyw0 hlt
  exact ⟨w0, hw0_reg, hw0_T⟩

/-! ### `copyInputToWbCode`: copying `G` or `G^R` to subroutine workspace -/

/-- Copy the `m` input edges from `3 + n` into `rWb + 3` (`mem[rWb] = n`, `mem[rWb + 1] = m`,
`mem[rWb + 2] = rW0`), reversing edge orientation when `rev = true`. Uses `rI, rPtr, rTmp1..4`. -/
@[expose] def copyInputToWbCode (rev : Bool) : Code .standard 40 :=
  let writePair :=
    if rev then
      ram[
        *rTmp4 ← rTmp2;
        rTmp4 ← rTmp4 + cOne;
        *rTmp4 ← rTmp1
      ]
    else
      ram[
        *rTmp4 ← rTmp1;
        rTmp4 ← rTmp4 + cOne;
        *rTmp4 ← rTmp2
      ]
  ram[
    *rWb ← rN;
    rPtr ← rWb + cOne;
    *rPtr ← rM;
    rPtr ← rWb + cTwo;
    *rPtr ← rW0;
    rI ← cZero;
    while rI < rM do [
      rPtr ← rI + rI;
      rTmp3 ← rPtr + cThree;
      rTmp3 ← rTmp3 + rN;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rPtr + cThree;
      rTmp4 ← rWb + rTmp4;
      ⟪writePair⟫;
      rI ← rI + cOne
    ]
  ]

theorem copyInputToWbCode_spec {w n w₀ wb : ℕ} (rev : Bool) {es : List (ℕ × ℕ)} {x : Data 40}
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length)
    (hwb : x.regs rWb = wb) (hw0 : x.regs rW0 = w₀)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hdisj : 3 + n + 2 * es.length ≤ wb)
    (hfit : Fits w (wb + 3 + 2 * es.length)) :
    let es' := if rev then es.map (fun e ↦ (e.2, e.1)) else es
    ∃ y, ExecWithin w (copyInputToWbCode rev) x y (14 * es.length + 8) ∧
      y.mem wb = n ∧ y.mem (wb + 1) = es'.length ∧ y.mem (wb + 2) = w₀ ∧
      HoldsEdges (wb + 3) es' y.mem ∧
      (∀ a, ¬(wb ≤ a ∧ a < wb + 3 + 2 * es.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 →
        y.regs r = x.regs r) := by
  intro es'
  have hfit_wb1 : Fits w (wb + 1) := hfit.of_le (by omega)
  have hfit_wb2 : Fits w (wb + 2) := hfit.of_le (by omega)
  refine WP.exists_execWithin (w := w) (c := copyInputToWbCode rev) ?_
  unfold copyInputToWbCode
  wram_exec [h0, h1, h2, hn, hm, hwb, hw0]
  let writePair :=
    if rev then
      ram[
        *rTmp4 ← rTmp2;
        rTmp4 ← rTmp4 + cOne;
        *rTmp4 ← rTmp1
      ]
    else
      ram[
        *rTmp4 ← rTmp1;
        rTmp4 ← rTmp4 + cOne;
        *rTmp4 ← rTmp2
      ]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rI + rI;
      rTmp3 ← rPtr + cThree;
      rTmp3 ← rTmp3 + rN;
      rTmp1 ← *rTmp3;
      rTmp3 ← rTmp3 + cOne;
      rTmp2 ← *rTmp3;
      rTmp4 ← rPtr + cThree;
      rTmp4 ← rWb + rTmp4;
      ⟪writePair⟫;
      rI ← rI + cOne
    ]
  let P (j : ℕ) (z : Data 40) : Prop :=
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rM = es.length ∧ z.regs rWb = wb ∧
    z.mem wb = n ∧ z.mem (wb + 1) = es.length ∧ z.mem (wb + 2) = w₀ ∧
    HoldsEdges (wb + 3) (es'.take j) z.mem ∧
    (∀ a, ¬(wb ≤ a ∧ a < wb + 3 + 2 * j) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rI → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 → r ≠ rTmp4 →
      z.regs r = x.regs r)
  have hne01 : wb ≠ wb + 1 := by omega
  have hne02 : wb ≠ wb + 2 := by omega
  have hne12 : wb + 1 ≠ wb + 2 := by omega
  refine WP.of_spec (ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 12)
    (index := rI) (limit := rM) (body := body) P
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz3, hzn, hzm, hzwb, hzm0, hzm1, hzm2, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < es.length := hlt
      have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
      have hfit_jj3 : Fits w (j + j + 3) := hfit.of_le (by omega)
      have hfit_s1 : Fits w (j + j + 3 + n) := hfit.of_le (by omega)
      have hfit_s2 : Fits w (j + j + 3 + n + 1) := hfit.of_le (by omega)
      have hfit_d1 : Fits w (wb + (j + j + 3)) := hfit.of_le (by omega)
      have hfit_d2 : Fits w (wb + (j + j + 3) + 1) := hfit.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      obtain ⟨hs1, hs2⟩ := hed j hj_lt
      have hnots1 : ¬(wb ≤ j + j + 3 + n ∧ j + j + 3 + n < wb + 3 + 2 * j) := by omega
      have hnots2 : ¬(wb ≤ j + j + 3 + n + 1 ∧ j + j + 3 + n + 1 < wb + 3 + 2 * j) := by omega
      have heqs1 : j + j + 3 + n = 3 + n + 2 * j := by omega
      have heqs2 : j + j + 3 + n + 1 = 3 + n + 2 * j + 1 := by omega
      have hs1' : z.mem (j + j + 3 + n) = es[j].1 := by
        rw [hframe _ hnots1, heqs1]; exact hs1
      have hs2' : z.mem (j + j + 3 + n + 1) = es[j].2 := by
        rw [hframe _ hnots2, heqs2]; exact hs2
      have hlen_es' : es'.length = es.length := by cases rev <;> simp [es']
      have hed_step : ∀ (a b : ℕ), (a, b) = es'[j]'(by omega) →
          HoldsEdges (wb + 3) (es'.take (j + 1))
            (Function.update (Function.update z.mem (wb + (j + j + 3)) a)
              (wb + (j + j + 3) + 1) b) := by
        intro a b hab k hk
        have htake_len1 : (es'.take (j + 1)).length = j + 1 := List.length_take_of_le (by omega)
        have htake_len : (es'.take j).length = j := List.length_take_of_le (by omega)
        rw [htake_len1] at hk
        simp only [List.getElem_take]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | rfl
        · obtain ⟨hk1, hk2⟩ := hzed k (by simpa [htake_len] using hklt)
          simp only [List.getElem_take] at hk1 hk2
          have hne1 : wb + 3 + 2 * k ≠ wb + (j + j + 3) := by omega
          have hne2 : wb + 3 + 2 * k ≠ wb + (j + j + 3) + 1 := by omega
          have hne3 : wb + 3 + 2 * k + 1 ≠ wb + (j + j + 3) := by omega
          have hne4 : wb + 3 + 2 * k + 1 ≠ wb + (j + j + 3) + 1 := by omega
          rw [Function.update_of_ne hne2, Function.update_of_ne hne1,
            Function.update_of_ne hne4, Function.update_of_ne hne3]
          exact ⟨hk1, hk2⟩
        · simp only [← hab]
          have heq1 : wb + 3 + 2 * j = wb + (j + j + 3) := by omega
          have heq2 : wb + 3 + 2 * j + 1 = wb + (j + j + 3) + 1 := by omega
          have hne1 : wb + (j + j + 3) ≠ wb + (j + j + 3) + 1 := by omega
          rw [heq2, heq1, Function.update_of_ne hne1, Function.update_self, Function.update_self]
          exact ⟨rfl, rfl⟩
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body, writePair]
      cases rev
      · simp only [Bool.false_eq_true, ↓reduceIte]
        wram_exec [hz1, hz3, hzn, hzwb, hj_eq, hs1', hs2']
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
          by wram_simp [hzn], by wram_simp [hzm], by wram_simp [hzwb],
          by wram_simp [hzm0], by wram_simp [hzm1], by wram_simp [hzm2], ?_, ?_, ?_⟩,
          by wram_simp⟩
        · wram_simp
          exact hed_step es[j].1 es[j].2 (by simp [es'])
        · intro a ha
          have ha1 : a ≠ wb + (j + j + 3) := by omega
          have ha2 : a ≠ wb + (j + j + 3) + 1 := by omega
          wram_simp
          exact hframe a (by omega)
        · intro r hrI hrP hr1 hr2 hr3 hr4
          wram_simp [hregs r hrI hrP hr1 hr2 hr3 hr4]
      · simp only [↓reduceIte]
        wram_exec [hz1, hz3, hzn, hzwb, hj_eq, hs1', hs2']
        refine ⟨⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz3],
          by wram_simp [hzn], by wram_simp [hzm], by wram_simp [hzwb],
          by wram_simp [hzm0], by wram_simp [hzm1], by wram_simp [hzm2], ?_, ?_, ?_⟩,
          by wram_simp⟩
        · wram_simp
          exact hed_step es[j].2 es[j].1 (by simp [es'])
        · intro a ha
          have ha1 : a ≠ wb + (j + j + 3) := by omega
          have ha2 : a ≠ wb + (j + j + 3) + 1 := by omega
          wram_simp
          exact hframe a (by omega)
        · intro r hrI hrP hr1 hr2 hr3 hr4
          wram_simp [hregs r hrI hrP hr1 hr2 hr3 hr4])
    (by wram_simp; omega)
    ⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [h3], by wram_simp [hn],
      by wram_simp [hm], by wram_simp [hwb],
      by wram_simp, by wram_simp, by wram_simp,
      fun k hk ↦ by simp at hk,
      fun a ha ↦ by
        have ha0 : a ≠ wb := by omega
        have ha1 : a ≠ wb + 1 := by omega
        have ha2 : a ≠ wb + 2 := by omega
        wram_simp,
      fun r hrI hrP _ _ _ _ ↦ by wram_simp⟩) ?_
  rintro y ⟨⟨-, -, -, -, -, -, hym0, hym1, hym2, hyed, hframe, hregs⟩, _⟩
  have hlen_es' : es'.length = es.length := by cases rev <;> simp [es']
  rw [← hlen_es', List.take_length] at hyed
  refine ⟨by wram_simp; omega, hym0, by rw [hym1, hlen_es'], hym2, hyed, hframe,
    fun r hrI hrP hr1 hr2 hr3 hr4 ↦ ?_⟩
  rw [hregs r hrI hrP hr1 hr2 hr3 hr4]

/-! ### `copyComplToWbCode`: building `G \ {y₀}` or `G^R \ {y₀}` in `rWb` -/

/-- Copy all edges of `G \ {rY0}` (or `G^R \ {rY0}` when `rev = true`) into `rWb` as a digraph
on `Fin (n - 1)` with root `unskipIdx rY0 rW0` stored at `rWb + 2`.
Takes `26 * m + 13` instructions. -/
@[expose] def copyComplToWbCode (rev : Bool) : Code .standard 40 :=
  let readPair :=
    if rev then
      ram[
        rTmp2 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp1 ← *rPtr
      ]
    else
      ram[
        rTmp1 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp2 ← *rPtr
      ]
  ram[
    rTmp1 ← rN - cOne;
    *rWb ← rTmp1;
    if rW0 < rY0 then [ rTmp1 ← rW0 ] else [ rTmp1 ← rW0 - cOne ];
    rPtr ← rWb + cTwo;
    *rPtr ← rTmp1;
    rK ← cZero;
    rI ← cZero;
    while rI < rM do [
      rPtr ← rI + rI;
      rPtr ← rPtr + cThree;
      rPtr ← rPtr + rN;
      ⟪readPair⟫;
      if rTmp1 = rY0 then [
        rTmp3 ← cZero
      ] else [
        if rTmp2 = rY0 then [
          rTmp3 ← cZero
        ] else [
          if rTmp1 < rY0 then [ rTmp3 ← cZero ] else [ rTmp1 ← rTmp1 - cOne ];
          if rTmp2 < rY0 then [ rTmp3 ← cZero ] else [ rTmp2 ← rTmp2 - cOne ];
          rPtr ← rK + rK;
          rPtr ← rPtr + cThree;
          rPtr ← rWb + rPtr;
          *rPtr ← rTmp1;
          rPtr ← rPtr + cOne;
          *rPtr ← rTmp2;
          rK ← rK + cOne
        ]
      ];
      rI ← rI + cOne
    ];
    rPtr ← rWb + cOne;
    *rPtr ← rK
  ]

theorem copyComplToWbCode_spec {w n y₀ w₀ wb : ℕ} (rev : Bool) {es : List (ℕ × ℕ)} {x : Data 40}
    (hn1 : 1 ≤ n) (hw0_lt : w₀ < n)
    (h0 : x.regs cZero = 0) (h1 : x.regs cOne = 1) (h2 : x.regs cTwo = 2) (h3 : x.regs cThree = 3)
    (hn : x.regs rN = n) (hm : x.regs rM = es.length) (hwb : x.regs rWb = wb)
    (hw0 : x.regs rW0 = w₀) (hy0 : x.regs rY0 = y₀)
    (hed_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hed : HoldsEdges (3 + n) es x.mem)
    (hdisj : 3 + n + 2 * es.length ≤ wb)
    (hfit : Fits w (wb + 3 + 2 * es.length)) :
    let src := if rev then es.map (fun e ↦ (e.2, e.1)) else es
    let es' := filterUnskipEdges y₀ src
    ∃ y, ExecWithin w (copyComplToWbCode rev) x y (26 * es.length + 13) ∧
      y.mem wb = n - 1 ∧ y.mem (wb + 1) = es'.length ∧ y.mem (wb + 2) = unskipIdx y₀ w₀ ∧
      HoldsEdges (wb + 3) es' y.mem ∧
      (∀ a, ¬(wb ≤ a ∧ a < wb + 3 + 2 * es.length) → y.mem a = x.mem a) ∧
      (∀ r, r ≠ rI → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
        y.regs r = x.regs r) := by
  intro src es'
  have hfit_wb2 : Fits w (wb + 2) := hfit.of_le (by omega)
  have hfit_wb1 : Fits w (wb + 1) := hfit.of_le (by omega)
  have hfit_n1 : Fits w (n - 1) := hfit.of_le (by omega)
  have hfit_w0_sub : Fits w (w₀ - 1) := hfit.of_le (by omega)
  have hfit_w0 : Fits w (unskipIdx y₀ w₀) := by
    by_cases hlt : w₀ < y₀
    · simp only [unskipIdx_eq, hlt, ↓reduceIte]
      exact hfit.of_le (by omega)
    · simp only [unskipIdx_eq, hlt, ↓reduceIte]
      exact hfit.of_le (by omega)
  have hlen_src : src.length = es.length := by cases rev <;> simp [src]
  refine WP.exists_execWithin (w := w) (c := copyComplToWbCode rev) ?_
  unfold copyComplToWbCode
  dsimp only
  let readPair :=
    if rev then
      ram[
        rTmp2 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp1 ← *rPtr
      ]
    else
      ram[
        rTmp1 ← *rPtr;
        rPtr ← rPtr + cOne;
        rTmp2 ← *rPtr
      ]
  let body : Code .standard 40 :=
    ram[
      rPtr ← rI + rI;
      rPtr ← rPtr + cThree;
      rPtr ← rPtr + rN;
      ⟪readPair⟫;
      if rTmp1 = rY0 then [
        rTmp3 ← cZero
      ] else [
        if rTmp2 = rY0 then [
          rTmp3 ← cZero
        ] else [
          if rTmp1 < rY0 then [ rTmp3 ← cZero ] else [ rTmp1 ← rTmp1 - cOne ];
          if rTmp2 < rY0 then [ rTmp3 ← cZero ] else [ rTmp2 ← rTmp2 - cOne ];
          rPtr ← rK + rK;
          rPtr ← rPtr + cThree;
          rPtr ← rWb + rPtr;
          *rPtr ← rTmp1;
          rPtr ← rPtr + cOne;
          *rPtr ← rTmp2;
          rK ← rK + cOne
        ]
      ];
      rI ← rI + cOne
    ]
  wram_exec -split [h0, h1, hn, hwb]
  have hbranch : ∃ x₁, ExecWithin (B := .standard) w
      ram[ if rW0 < rY0 then [ rTmp1 ← rW0 ] else [ rTmp1 ← rW0 - cOne ] ]
      ((x.set rTmp1 (n - 1)).write wb (n - 1)) x₁ 3 ∧
      x₁.mem = Function.update x.mem wb (n - 1) ∧
      x₁.regs rTmp1 = unskipIdx y₀ w₀ ∧
      (∀ r, r ≠ rTmp1 → x₁.regs r = x.regs r) := by
    refine WP.exists_execWithin (w := w) ?_
    by_cases hlt : w₀ < y₀
    · wram_exec [hw0, hy0, hlt]
      exact ⟨rfl, by wram_simp [unskipIdx_eq, hlt, hw0], fun r hr1 ↦ by wram_simp⟩
    · wram_exec [h1, hw0, hy0, hlt]
      exact ⟨rfl, by wram_simp [unskipIdx_eq, hlt], fun r hr1 ↦ by wram_simp⟩
  wram_call hbranch with x₁ ⟨hx1_mem, hx1_t1, hx1_regs⟩
  have hx1_0 : x₁.regs cZero = 0 := by rw [hx1_regs _ (by decide), h0]
  have hx1_1 : x₁.regs cOne = 1 := by rw [hx1_regs _ (by decide), h1]
  have hx1_2 : x₁.regs cTwo = 2 := by rw [hx1_regs _ (by decide), h2]
  have hx1_3 : x₁.regs cThree = 3 := by rw [hx1_regs _ (by decide), h3]
  have hx1_n : x₁.regs rN = n := by rw [hx1_regs _ (by decide), hn]
  have hx1_m : x₁.regs rM = es.length := by rw [hx1_regs _ (by decide), hm]
  have hx1_wb : x₁.regs rWb = wb := by rw [hx1_regs _ (by decide), hwb]
  have hx1_y0 : x₁.regs rY0 = y₀ := by rw [hx1_regs _ (by decide), hy0]
  wram_exec [hx1_0, hx1_2, hx1_wb, hx1_t1]
  let P (j : ℕ) (z : Data 40) : Prop :=
    let cur := filterUnskipEdges y₀ (src.take j)
    z.regs cZero = 0 ∧ z.regs cOne = 1 ∧ z.regs cThree = 3 ∧
    z.regs rN = n ∧ z.regs rM = es.length ∧ z.regs rWb = wb ∧ z.regs rY0 = y₀ ∧
    z.regs rK = cur.length ∧
    z.mem wb = n - 1 ∧ z.mem (wb + 2) = unskipIdx y₀ w₀ ∧
    HoldsEdges (wb + 3) cur z.mem ∧
    (∀ a, ¬(wb ≤ a ∧ a < wb + 3 + 2 * j) → z.mem a = x.mem a) ∧
    (∀ r, r ≠ rI → r ≠ rK → r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → r ≠ rTmp3 →
      z.regs r = x.regs r)
  let x₂ := ((((x₁.set rPtr (wb + 2)).write (wb + 2) (unskipIdx y₀ w₀)).set rK 0).set rI 0)
  have hloop := ExecWithin.loop_count (B := .standard) (w := w) (N := es.length) (T := 24)
    (index := rI) (limit := rM) (body := body) P (x := x₂)
    (fun z hz ↦ hz.2.2.2.2.1)
    (fun z hz hlt ↦ by
      rcases hz with ⟨hz0, hz1, hz3, hzn, hzm, hzwb, hzy0, hzk, hzm0, hzm2, hzed, hframe, hregs⟩
      set j := z.regs rI
      have hj_eq : z.regs rI = j := rfl
      have hj_lt : j < es.length := hlt
      let cur := filterUnskipEdges y₀ (src.take j)
      have hcur_len : cur.length ≤ j := by
        calc cur.length ≤ (src.take j).length := filterUnskipEdges_length_le y₀ (src.take j)
          _ ≤ j := List.length_take_le j src
      set k := cur.length
      have hfit_jj : Fits w (j + j) := hfit.of_le (by omega)
      have hfit_jj3 : Fits w (j + j + 3) := hfit.of_le (by omega)
      have hfit_s1 : Fits w (j + j + 3 + n) := hfit.of_le (by omega)
      have hfit_s2 : Fits w (j + j + 3 + n + 1) := hfit.of_le (by omega)
      have hfit_kk : Fits w (k + k) := hfit.of_le (by omega)
      have hfit_kk3 : Fits w (k + k + 3) := hfit.of_le (by omega)
      have hfit_d1 : Fits w (wb + (k + k + 3)) := hfit.of_le (by omega)
      have hfit_d2 : Fits w (wb + (k + k + 3) + 1) := hfit.of_le (by omega)
      have hfit_k1 : Fits w (k + 1) := hfit.of_le (by omega)
      have hfit_j1 : Fits w (j + 1) := hfit.of_le (by omega)
      obtain ⟨hs1, hs2⟩ := hed j hj_lt
      have hnots1 : ¬(wb ≤ j + j + 3 + n ∧ j + j + 3 + n < wb + 3 + 2 * j) := by omega
      have hnots2 : ¬(wb ≤ j + j + 3 + n + 1 ∧ j + j + 3 + n + 1 < wb + 3 + 2 * j) := by omega
      have hs1' : z.mem (j + j + 3 + n) = es[j].1 := by
        rw [hframe _ hnots1, show j + j + 3 + n = 3 + n + 2 * j by omega]; exact hs1
      have hs2' : z.mem (j + j + 3 + n + 1) = es[j].2 := by
        rw [hframe _ hnots2, show j + j + 3 + n + 1 = 3 + n + 2 * j + 1 by omega]; exact hs2
      let p₁ := if rev then es[j].2 else es[j].1
      let p₂ := if rev then es[j].1 else es[j].2
      have htake : src.take (j + 1) = src.take j ++ [src[j]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      have hsrcj : src[j]'(by omega) = (p₁, p₂) := by
        cases rev <;> simp [src, p₁, p₂]
      refine WP.exists_execWithin (w := w) (c := body) ?_
      dsimp only [body, readPair]
      wram_exec [hz1, hz3, hzn, hj_eq]
      let z₀ := (((z.set rPtr (j + j)).set rPtr (j + j + 3)).set rPtr (j + j + 3 + n))
      have hread : ∃ z₁, ExecWithin (B := .standard) w readPair z₀ z₁ 3 ∧
          z₁.mem = z.mem ∧ z₁.regs rTmp1 = p₁ ∧ z₁.regs rTmp2 = p₂ ∧
          (∀ r, r ≠ rPtr → r ≠ rTmp1 → r ≠ rTmp2 → z₁.regs r = z.regs r) := by
        dsimp only [readPair]
        have hz0_mem : z₀.mem = z.mem := rfl
        have hz0_ptr : z₀.regs rPtr = j + j + 3 + n := rfl
        have hz0_1 : z₀.regs cOne = 1 := by simp [z₀, Data.set_regs_of_ne, hz1]
        have hz0_s1 : z₀.mem (j + j + 3 + n) = es[j].1 := hs1'
        have hz0_s2 : z₀.mem (j + j + 3 + n + 1) = es[j].2 := hs2'
        cases rev
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine WP.exists_execWithin (w := w) ?_
          wram_exec [hz0_1, hz0_ptr, hz0_s1, hz0_s2]
          refine ⟨rfl, by simp [p₁], by simp [p₂], fun r hrP hr1 hr2 ↦ by wram_simp [z₀]⟩
        · simp only [↓reduceIte]
          refine WP.exists_execWithin (w := w) ?_
          wram_exec [hz0_1, hz0_ptr, hz0_s1, hz0_s2]
          refine ⟨rfl, by simp [p₁], by simp [p₂], fun r hrP hr1 hr2 ↦ by wram_simp [z₀]⟩
      wram_call hread with z₁ ⟨hz1_mem, hz1_t1, hz1_t2, hz1_regs⟩
      have hz1_0 : z₁.regs cZero = 0 := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hz0]
      have hz1_1 : z₁.regs cOne = 1 := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hz1]
      have hz1_3 : z₁.regs cThree = 3 := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hz3]
      have hz1_n : z₁.regs rN = n := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hzn]
      have hz1_m : z₁.regs rM = es.length := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hzm]
      have hz1_wb : z₁.regs rWb = wb := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hzwb]
      have hz1_y0 : z₁.regs rY0 = y₀ := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hzy0]
      have hz1_k : z₁.regs rK = k := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hzk]
      have hz1_i : z₁.regs rI = j := by
        rw [hz1_regs _ (by decide) (by decide) (by decide), hj_eq]
      by_cases hp1 : p₁ = y₀
      · have hfilt : filterUnskipEdges y₀ (src.take (j + 1)) = cur := by
          rw [htake, filterUnskipEdges_append, hsrcj]
          simp [cur, filterUnskipEdges_cons_fst, filterUnskipEdges_nil, hp1]
        wram_exec [hz1_0, hz1_1, hz1_t1, hz1_y0, hz1_i, hp1]
        refine ⟨⟨by wram_simp [hz1_0], by wram_simp [hz1_1], by wram_simp [hz1_3],
          by wram_simp [hz1_n], by wram_simp [hz1_m], by wram_simp [hz1_wb],
          by wram_simp [hz1_y0], by wram_simp [hfilt, hz1_k]; rfl,
          by wram_simp [hz1_mem, hzm0], by wram_simp [hz1_mem, hzm2],
          by wram_simp [hz1_mem, hfilt]; exact hzed, ?_, ?_⟩, by wram_simp⟩
        · intro a ha
          wram_simp [hz1_mem]
          exact hframe a (by omega)
        · intro r hrI hrK hrP hr1 hr2 hr3
          wram_simp [hz1_regs r hrP hr1 hr2, hregs r hrI hrK hrP hr1 hr2 hr3]
      · by_cases hp2 : p₂ = y₀
        · have hfilt : filterUnskipEdges y₀ (src.take (j + 1)) = cur := by
            rw [htake, filterUnskipEdges_append, hsrcj]
            simp [cur, filterUnskipEdges_cons_snd, filterUnskipEdges_nil, hp2]
          wram_exec [hz1_0, hz1_1, hz1_t1, hz1_t2, hz1_y0, hz1_i, hp1, hp2]
          refine ⟨⟨by wram_simp [hz1_0], by wram_simp [hz1_1], by wram_simp [hz1_3],
            by wram_simp [hz1_n], by wram_simp [hz1_m], by wram_simp [hz1_wb],
            by wram_simp [hz1_y0], by wram_simp [hfilt, hz1_k]; rfl,
            by wram_simp [hz1_mem, hzm0], by wram_simp [hz1_mem, hzm2],
            by wram_simp [hz1_mem, hfilt]; exact hzed, ?_, ?_⟩, by wram_simp⟩
          · intro a ha
            wram_simp [hz1_mem]
            exact hframe a (by omega)
          · intro r hrI hrK hrP hr1 hr2 hr3
            wram_simp [hz1_regs r hrP hr1 hr2, hregs r hrI hrK hrP hr1 hr2 hr3]
        · have hfilt : filterUnskipEdges y₀ (src.take (j + 1)) =
              cur ++ [(unskipIdx y₀ p₁, unskipIdx y₀ p₂)] := by
            rw [htake, filterUnskipEdges_append, hsrcj]
            simp [cur, filterUnskipEdges_cons_ne, filterUnskipEdges_nil, hp1, hp2]
          have hlt_esj := hed_lt es[j] (List.getElem_mem hj_lt)
          have hp1_lt : p₁ < n := by cases rev <;> simp [p₁, hlt_esj.1, hlt_esj.2]
          have hp2_lt : p₂ < n := by cases rev <;> simp [p₂, hlt_esj.1, hlt_esj.2]
          have hfit_p1_sub : Fits w (p₁ - 1) := hfit.of_le (by omega)
          have hfit_p2_sub : Fits w (p₂ - 1) := hfit.of_le (by omega)
          have hskip1 : ∃ z₂, ExecWithin (B := .standard) w
              ram[ if rTmp1 < rY0 then [ rTmp3 ← cZero ] else [ rTmp1 ← rTmp1 - cOne ] ]
              z₁ z₂ 3 ∧
              z₂.mem = z₁.mem ∧ z₂.regs rTmp1 = unskipIdx y₀ p₁ ∧
              (∀ r, r ≠ rTmp1 → r ≠ rTmp3 → z₂.regs r = z₁.regs r) := by
            refine WP.exists_execWithin (w := w) ?_
            by_cases hlt1 : p₁ < y₀
            · wram_exec [hz1_0, hz1_t1, hz1_y0, hlt1]
              exact ⟨rfl, by wram_simp [unskipIdx_eq, hlt1, hz1_t1], fun r hr1 hr3 ↦ by wram_simp⟩
            · wram_exec [hz1_1, hz1_t1, hz1_y0, hlt1]
              exact ⟨rfl, by wram_simp [unskipIdx_eq, hlt1], fun r hr1 hr3 ↦ by wram_simp⟩
          have hskip1' : ∃ z₂, ExecWithin (B := .standard) w
              ram[ if rTmp1 < rY0 then [ rTmp3 ← cZero ] else [ rTmp1 ← rTmp1 - cOne ] ]
              z₁ z₂ 3 ∧
              z₂.mem = z₁.mem ∧ z₂.regs rTmp1 = unskipIdx y₀ p₁ ∧
              (∀ r, r ≠ rTmp1 → r ≠ rTmp3 → z₂.regs r = z₁.regs r) := hskip1
          have hz1_0' := hz1_0
          wram_exec -split [hz1_t1, hz1_t2, hz1_y0, hp1, hp2]
          wram_call hskip1' with z₂ ⟨hz2_mem, hz2_t1, hz2_regs⟩
          have hskip2 : ∃ z₃, ExecWithin (B := .standard) w
              ram[ if rTmp2 < rY0 then [ rTmp3 ← cZero ] else [ rTmp2 ← rTmp2 - cOne ] ]
              z₂ z₃ 3 ∧
              z₃.mem = z₂.mem ∧ z₃.regs rTmp2 = unskipIdx y₀ p₂ ∧
              (∀ r, r ≠ rTmp2 → r ≠ rTmp3 → z₃.regs r = z₂.regs r) := by
            refine WP.exists_execWithin (w := w) ?_
            have hz2_0 : z₂.regs cZero = 0 := by rw [hz2_regs _ (by decide) (by decide), hz1_0']
            have hz2_1 : z₂.regs cOne = 1 := by rw [hz2_regs _ (by decide) (by decide), hz1_1]
            have hz2_t2 : z₂.regs rTmp2 = p₂ := by rw [hz2_regs _ (by decide) (by decide), hz1_t2]
            have hz2_y0 : z₂.regs rY0 = y₀ := by rw [hz2_regs _ (by decide) (by decide), hz1_y0]
            by_cases hlt2 : p₂ < y₀
            · wram_exec [hz2_0, hz2_t2, hz2_y0, hlt2]
              exact ⟨rfl, by wram_simp [unskipIdx_eq, hlt2, hz2_t2], fun r hr2 hr3 ↦ by wram_simp⟩
            · wram_exec [hz2_1, hz2_t2, hz2_y0, hlt2]
              exact ⟨rfl, by wram_simp [unskipIdx_eq, hlt2], fun r hr2 hr3 ↦ by wram_simp⟩
          wram_call hskip2 with z₃ ⟨hz3_mem, hz3_t2, hz3_regs⟩
          have hz3_0 : z₃.regs cZero = 0 := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_0']
          have hz3_1 : z₃.regs cOne = 1 := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_1]
          have hz3_3 : z₃.regs cThree = 3 := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_3]
          have hz3_n : z₃.regs rN = n := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_n]
          have hz3_m : z₃.regs rM = es.length := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_m]
          have hz3_wb : z₃.regs rWb = wb := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_wb]
          have hz3_y0 : z₃.regs rY0 = y₀ := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_y0]
          have hz3_k : z₃.regs rK = k := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_k]
          have hz3_i : z₃.regs rI = j := by
            rw [hz3_regs _ (by decide) (by decide), hz2_regs _ (by decide) (by decide), hz1_i]
          have hz3_t1 : z₃.regs rTmp1 = unskipIdx y₀ p₁ := by
            rw [hz3_regs _ (by decide) (by decide), hz2_t1]
          wram_exec [hz3_1, hz3_3, hz3_wb, hz3_k, hz3_i, hz3_t1, hz3_t2]
          refine ⟨⟨by wram_simp [hz3_0], by wram_simp [hz3_1], by wram_simp [hz3_3],
            by wram_simp [hz3_n], by wram_simp [hz3_m], by wram_simp [hz3_wb],
            by wram_simp [hz3_y0], by wram_simp [hfilt, k]; simp, ?_, ?_, ?_, ?_, ?_⟩,
            by wram_simp⟩
          · have hne1 : wb ≠ wb + (k + k + 3) := by omega
            have hne2 : wb ≠ wb + (k + k + 3) + 1 := by omega
            wram_simp [hz3_mem, hz2_mem, hz1_mem, hzm0]
          · have hne1 : wb + 2 ≠ wb + (k + k + 3) := by omega
            have hne2 : wb + 2 ≠ wb + (k + k + 3) + 1 := by omega
            wram_simp [hz3_mem, hz2_mem, hz1_mem, hzm2]
          · rw [hfilt]
            intro idx hidx
            rw [List.length_append, List.length_singleton] at hidx
            rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt_idx | rfl
            · obtain ⟨ha1, ha2⟩ := hzed idx hlt_idx
              rw [List.getElem_append_left hlt_idx]
              have hne1 : wb + 3 + 2 * idx ≠ wb + (k + k + 3) := by omega
              have hne2 : wb + 3 + 2 * idx ≠ wb + (k + k + 3) + 1 := by omega
              have hne3 : wb + 3 + 2 * idx + 1 ≠ wb + (k + k + 3) := by omega
              have hne4 : wb + 3 + 2 * idx + 1 ≠ wb + (k + k + 3) + 1 := by omega
              wram_simp [hz3_mem, hz2_mem, hz1_mem]
              exact ⟨ha1, ha2⟩
            · rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_cons_zero]
              have heq1 : wb + 3 + 2 * k = wb + (k + k + 3) := by omega
              have heq2 : wb + 3 + 2 * k + 1 = wb + (k + k + 3) + 1 := by omega
              have hne1 : wb + (k + k + 3) ≠ wb + (k + k + 3) + 1 := by omega
              wram_simp [heq1, heq2]
          · intro a ha
            have ha1 : a ≠ wb + (k + k + 3) := by omega
            have ha2 : a ≠ wb + (k + k + 3) + 1 := by omega
            wram_simp [hz3_mem, hz2_mem, hz1_mem]
            exact hframe a (by omega)
          · intro r hrI hrK hrP hr1 hr2 hr3
            wram_simp
            rw [hz3_regs r hr2 hr3, hz2_regs r hr1 hr3, hz1_regs r hrP hr1 hr2,
              hregs r hrI hrK hrP hr1 hr2 hr3])
    (by wram_simp [x₂]; omega)
    ⟨by wram_simp [x₂, hx1_0], by wram_simp [x₂, hx1_1], by wram_simp [x₂, hx1_3],
      by wram_simp [x₂, hx1_n], by wram_simp [x₂, hx1_m], by wram_simp [x₂, hx1_wb],
      by wram_simp [x₂, hx1_y0],
      by
        wram_simp [x₂]
        simp [filterUnskipEdges_nil],
      by
        have hne02 : wb ≠ wb + 2 := by omega
        wram_simp [x₂, hx1_mem]
        simp [Function.update_self],
      by wram_simp [x₂],
      fun idx hidx ↦ False.elim (by wram_simp [x₂] at hidx; simp [filterUnskipEdges_nil] at hidx),
      fun a ha ↦ by
        have ha0 : a ≠ wb := by omega
        have ha2 : a ≠ wb + 2 := by omega
        wram_simp [x₂, hx1_mem]
        exact Function.update_of_ne ha0 _ _,
      fun r hrI hrK hrP hr1 _ _ ↦ by
        wram_simp [x₂, hx1_regs r hr1]⟩
  wram_call hloop with z ⟨⟨hz_0, hz_1, hz_3, hz_n, hz_m, hz_wb, hz_y0, hz_k, hz_m0, hz_m2,
    hz_ed, hz_frame, hz_regs⟩, -⟩
  have htake_full : src.take es.length = src := List.take_of_length_le (by omega)
  rw [htake_full] at hz_k hz_ed
  have hlen_es' : es'.length ≤ es.length := by
    calc es'.length ≤ src.length := filterUnskipEdges_length_le y₀ src
      _ = es.length := hlen_src
  have hfit_k : Fits w es'.length := hfit.of_le (by omega)
  wram_exec [hz_1, hz_wb, hz_k]
  have hne0 : wb ≠ wb + 1 := by omega
  have hne2 : wb + 2 ≠ wb + 1 := by omega
  refine ⟨by wram_simp [hz_m0], by wram_simp [es'], by wram_simp [hz_m2], ?_, ?_,
    fun r hrI hrK hrP hr1 hr2 hr3 ↦ by wram_simp [hz_regs r hrI hrK hrP hr1 hr2 hr3]⟩
  · intro idx hidx
    obtain ⟨ha1, ha2⟩ := hz_ed idx hidx
    have hne_a : wb + 3 + 2 * idx ≠ wb + 1 := by omega
    have hne_b : wb + 3 + 2 * idx + 1 ≠ wb + 1 := by omega
    wram_simp
    exact ⟨ha1, ha2⟩
  · intro a ha
    have hne_a : a ≠ wb + 1 := by omega
    wram_simp
    exact hz_frame a ha

end HelperCode

end

end Papers.arxiv_2409_19773
