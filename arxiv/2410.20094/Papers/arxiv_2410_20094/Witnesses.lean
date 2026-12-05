module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2410_20094.DeterminantProblem
public import Papers.arxiv_2410_20094.RankDetAndApps
public import Papers.arxiv_2410_20094.RankProblem
public import Papers.arxiv_2410_20094.RankUpper
public import Papers.arxiv_2410_20094.SubspaceMain

import CslibFrontier.Computability.Streaming.Basic
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Degenerate Joint-Hypothesis Witnesses

Unconditional concrete finite-field witnesses over `ZMod 2` and `ZMod 3` inhabiting all
hypotheses of the headline matrix-rank, streaming, determinant, rank-versus-determinant,
multiparty number-in-hand, bilinear query, and subspace communication theorems of
Alexander A. Sherstov and Andrey A. Storozhenko, *The Communication Complexity of Approximating
Matrix Rank* (`arXiv:2410.20094`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_20094

open Matrix Cslib.Streaming

section Witnesses

/-- Non-degenerate witness for `qcc_rankProblem_ge` and `rcc_rankTotal_upperbound` over `ZMod 2`
with `n = m = 3`, `r = 1`, `R = 2`, including concrete rank-1 and rank-2 input matrices. -/
theorem witness_rank_two_party :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      rankProblem (ZMod 2) 3 3 1 2 (rankNormalForm (ZMod 2) 3 3 1) 0 = some false ∧
      rankProblem (ZMod 2) 3 3 1 2 (rankNormalForm (ZMod 2) 3 3 2) 0 = some true ∧
      (Nat.ceil (c₁ * (1 + (1 : ℝ) ^ 2 * Real.logb 2 (Fintype.card (ZMod 2)))) : ℕ∞) ≤
        qcc (1 / 4) (rankProblem (ZMod 2) 3 3 1 2) ∧
      rcc (1 / 3) (rankTotal (ZMod 2) 3 3 1) ≤
        Nat.ceil (c₂ * (1 + (1 : ℝ) ^ 2 * Real.logb 2 (Fintype.card (ZMod 2)))) := by
  obtain ⟨c₁, hc₁, hlb⟩ := qcc_rankProblem_ge
  obtain ⟨c₂, hc₂, hub⟩ := rcc_rankTotal_upperbound
  refine ⟨c₁, c₂, hc₁, hc₂, ?_, ?_,
    by simpa using (hlb (ZMod 2) (n := 3) (m := 3) (r := 1) (R := 2) (by omega) (by omega)).2,
    by simpa using (hub (ZMod 2) (n := 3) (m := 3) (r := 1) (by omega)).1⟩
  · have h1 : (rankNormalForm (ZMod 2) 3 3 1).rank = 1 :=
      rank_rankNormalForm (ZMod 2) (by omega)
    simp [rankProblem_apply, rankFn_apply, h1]
  · have h2 : (rankNormalForm (ZMod 2) 3 3 2).rank = 2 :=
      rank_rankNormalForm (ZMod 2) (by omega)
    simp [rankProblem_apply, rankFn_apply, h2]

/-- Exact 1-pass finite-state streaming algorithm that buffers all `n * n` entries of a row-major
matrix stream over `ZMod 2` and outputs its exact rank. -/
private noncomputable def exactRankMultiPass (n : ℕ) :
    MultiPass (Fin (n * n + 1) × (Fin (n * n) → ZMod 2)) (ZMod 2) ℝ :=
  Algorithm.toMultiPass
    { init := (⟨0, Nat.zero_lt_succ _⟩, fun _ ↦ 0)
      update := fun st x ↦
        if h : st.1.1 < n * n then
          (⟨st.1.1 + 1, by omega⟩, Function.update st.2 ⟨st.1.1, h⟩ x)
        else st
      output := fun st ↦
        ((Matrix.of fun i j : Fin n ↦
          st.2 ⟨i.1 * n + j.1, by nlinarith [i.2, j.2]⟩).rank : ℝ) }

private theorem exactRankMultiPass_run (n : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (exactRankMultiPass n).run 1 (matrixRowMajor M) = (M.rank : ℝ) := by
  have hfold : ∀ (l : List (ZMod 2)) (k : ℕ) (hk : k + l.length ≤ n * n)
      (f : Fin (n * n) → ZMod 2),
      let st := (exactRankMultiPass n).toAlgorithm.stateFrom (⟨k, by omega⟩, f) l
      st.1.1 = k + l.length ∧
      ∀ (p : Fin (n * n)),
        st.2 p = if h : k ≤ p.1 ∧ p.1 < k + l.length then l[p.1 - k]'(by omega) else f p := by
    intro l
    induction l with
    | nil =>
      intro k hk f
      refine ⟨by simp [Algorithm.stateFrom], fun p ↦ ?_⟩
      simp [Algorithm.stateFrom]
    | cons a t ih =>
      intro k hk f
      have hkl : k < n * n := by simp at hk; omega
      have hstep : (exactRankMultiPass n).toAlgorithm.update (⟨k, by omega⟩, f) a =
          (⟨k + 1, by omega⟩, Function.update f ⟨k, hkl⟩ a) := by
        simp [exactRankMultiPass, Algorithm.toMultiPass, hkl]
      simp only [Algorithm.stateFrom_cons, hstep]
      have ⟨h1, h2⟩ := ih (k + 1) (by simp at hk; omega) (Function.update f ⟨k, hkl⟩ a)
      refine ⟨by simp at hk ⊢; omega, fun p ↦ ?_⟩
      rw [h2 p]
      by_cases hp1 : k + 1 ≤ p.1 ∧ p.1 < k + 1 + t.length
      · have hp2 : k ≤ p.1 ∧ p.1 < k + (a :: t).length := by simp; omega
        rw [dite_eq_left hp1, dite_eq_left hp2]
        have hsub : p.1 - k = (p.1 - (k + 1)) + 1 := by omega
        simp only [hsub, List.getElem_cons_succ]
      · rw [dite_eq_right hp1]
        by_cases hpk : p.1 = k
        · have hp2 : k ≤ p.1 ∧ p.1 < k + (a :: t).length := by simp; omega
          rw [dite_eq_left hp2]
          have hpeq : p = ⟨k, hkl⟩ := Fin.ext hpk
          simp only [hpeq, Function.update_self, Nat.sub_self, List.getElem_cons_zero]
        · have hp2 : ¬(k ≤ p.1 ∧ p.1 < k + (a :: t).length) := by simp; omega
          rw [dite_eq_right hp2]
          have hpne : p ≠ ⟨k, hkl⟩ := fun h ↦ hpk (congrArg Fin.val h)
          exact Function.update_of_ne hpne a f
  have hlen : (matrixRowMajor M).length = n * n := length_matrixRowMajor M
  have ⟨_, hst⟩ := hfold (matrixRowMajor M) 0 (by omega) (fun _ ↦ 0)
  have hmat : Matrix.of (fun i j : Fin n ↦
      ((exactRankMultiPass n).toAlgorithm.stateFrom
          (⟨0, Nat.zero_lt_succ _⟩, fun _ ↦ 0) (matrixRowMajor M)).2
        ⟨i.1 * n + j.1, by nlinarith [i.2, j.2]⟩) = M := by
    ext i j
    simp only [Matrix.of_apply]
    have hidx : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
    have h2 := hst ⟨i.1 * n + j.1, hidx⟩
    have hcond : 0 ≤ i.1 * n + j.1 ∧ i.1 * n + j.1 < 0 + (matrixRowMajor M).length := by omega
    rw [h2, dite_eq_left hcond]
    simpa only [Nat.sub_zero] using getElem_matrixRowMajor M i j (by omega)
  change ((Matrix.of fun i j : Fin n ↦
      ((exactRankMultiPass n).toAlgorithm.stateFrom
          (⟨0, Nat.zero_lt_succ _⟩, fun _ ↦ 0) (matrixRowMajor M)).2
        ⟨i.1 * n + j.1, by nlinarith [i.2, j.2]⟩).rank : ℝ) = (M.rank : ℝ)
  rw [hmat]

private theorem exactRankMultiPass_spaceLE (n : ℕ) :
    MultiPass.Randomized.SpaceLE (PMF.pure (exactRankMultiPass n)) 1 (n * n)
      (Nat.clog 2 (Fintype.card (Fin (n * n + 1) × (Fin (n * n) → ZMod 2)))) := by
  intro A hA
  rw [PMF.mem_support_pure_iff] at hA
  subst hA
  set σ := Fin (n * n + 1) × (Fin (n * n) → ZMod 2)
  set s := Nat.clog 2 (Fintype.card σ)
  let e := Fintype.equivFin σ
  let enc : σ → Fin s → Bool := fun x i ↦ (e x).1.testBit i.1
  refine ⟨enc, fun x _ y _ hxy ↦ ?_⟩
  apply e.injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < s
  · exact congrFun hxy ⟨i, hi⟩
  · have hx : (e x).1 < 2 ^ s := lt_of_lt_of_le (e x).2 (Nat.le_pow_clog one_lt_two _)
    have hy : (e y).1 < 2 ^ s := lt_of_lt_of_le (e y).2 (Nat.le_pow_clog one_lt_two _)
    have h2 : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx h2),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy h2)]

/-- Non-degenerate joint-hypothesis witnesses for `streaming_rank_space_passes_ge`,
`streaming_rank_delta_ge`, and `streaming_rank_approx_factor_ge` over `ZMod 2` using the exact
1-pass streaming algorithm `exactRankMultiPass`. -/
theorem witness_streaming_rank_bounds :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∃ s₁ s₂ : ℕ,
        c₁ * (1 + ((2 - (4 + 1) / 2 : ℕ) : ℝ) ^ 2 * Real.logb 2 2) ≤ (s₁ : ℝ) * 1 + 1 ∧
        c₂ * (((3 / 4 : ℝ) - 1 / 2) ^ 2 * (40 : ℝ) ^ 2 * Real.logb 2 2) ≤ (s₂ : ℝ) * 1 + 1 ∧
        c₃ * ((2 - (1 : ℝ) ^ 2) ^ 2 * (40 : ℝ) ^ 2 * Real.logb 2 2) ≤ (s₂ : ℝ) * 1 + 1 := by
  obtain ⟨c₁, hc₁, h1⟩ := streaming_rank_space_passes_ge
  obtain ⟨c₂, hc₂, h2⟩ := streaming_rank_delta_ge
  obtain ⟨c₃, hc₃, h3⟩ := streaming_rank_approx_factor_ge
  set s₁ := Nat.clog 2 (Fintype.card (Fin (4 * 4 + 1) × (Fin (4 * 4) → ZMod 2)))
  set s₂ := Nat.clog 2 (Fintype.card (Fin (40 * 40 + 1) × (Fin (40 * 40) → ZMod 2)))
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  have hb1 := h1 (ZMod 2) (n := 4) (r := 2) (R := 4) (by omega) (by omega) (by omega)
    (PMF.pure (exactRankMultiPass 4)) (k := 1) (s := s₁) one_pos
    (exactRankMultiPass_spaceLE 4) (fun x ↦ decide (2 < x)) (fun M b hb ↦ by
      have herr0 : ((PMF.pure (exactRankMultiPass 4)).toOuterMeasure
          {A | decide (2 < A.run 1 (matrixRowMajor M)) ≠ b}).toReal = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]
        have hnot : exactRankMultiPass 4 ∉ {A | decide (2 < A.run 1 (matrixRowMajor M)) ≠ b} := by
          simp only [Set.mem_ofPred_eq, exactRankMultiPass_run, not_not]
          simp only [rankFn_apply] at hb
          split_ifs at hb with hM1 hM2
          · cases hb; simp [hM1]
          · cases hb; simp [hM2]; norm_num
        simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
      rw [herr0, hcard2]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((2 - (4 + 1) / 2 : ℕ) : ℝ) / 3) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have : 1 / (4 * (2 : ℝ) ^ (((2 - (4 + 1) / 2 : ℕ) : ℝ) / 3)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith)
  have hb2 := h2 (ZMod 2) (δ := 3 / 4) (n := 40) (by norm_num) (by norm_num) (by norm_num)
    (PMF.pure (exactRankMultiPass 40)) (k := 1) (s := s₂) one_pos
    (exactRankMultiPass_spaceLE 40) (fun x ↦ decide ((Nat.floor ((3 / 4 : ℝ) * (40 : ℕ)) : ℝ) < x))
    (fun M b hb ↦ by
      have hfl : Nat.floor ((3 / 4 : ℝ) * ((40 : ℕ) : ℝ)) = 30 := by
        rw [show (3 / 4 : ℝ) * ((40 : ℕ) : ℝ) = (30 : ℕ) by norm_num, Nat.floor_natCast]
      have herr0 : ((PMF.pure (exactRankMultiPass 40)).toOuterMeasure
          {A | decide ((Nat.floor ((3 / 4 : ℝ) * (40 : ℕ)) : ℝ) <
            A.run 1 (matrixRowMajor M)) ≠ b}).toReal = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]
        have hnot : exactRankMultiPass 40 ∉
            {A | decide ((Nat.floor ((3 / 4 : ℝ) * (40 : ℕ)) : ℝ) <
              A.run 1 (matrixRowMajor M)) ≠ b} := by
          simp only [Set.mem_ofPred_eq, exactRankMultiPass_run, not_not, hfl]
          rw [hfl] at hb
          simp only [rankFn_apply] at hb
          split_ifs at hb with hM1 hM2
          · cases hb; simp [hM1]
          · cases hb; simp [hM2]; norm_num
        simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
      rw [herr0, hcard2]
      have hle : (2 : ℝ) ^ (-(((3 / 4 : ℝ) - 1 / 2) * (40 : ℕ) / 5)) ≤ 1 / 2 := by
        rw [show -(((3 / 4 : ℝ) - 1 / 2) * ((40 : ℕ) : ℝ) / 5) = -(2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num)]
        norm_num
      linarith)
  have hb3 := h3 (ZMod 2) (c_apx := 1) (n := 40) le_rfl (by norm_num) (by norm_num)
    (PMF.pure (exactRankMultiPass 40)) (k := 1) (s := s₂) one_pos
    (exactRankMultiPass_spaceLE 40) (fun M ↦ by
      have herr0 : ((PMF.pure (exactRankMultiPass 40)).toOuterMeasure
          {A | ¬((M.rank : ℝ) / 1 ≤ A.run 1 (matrixRowMajor M) ∧
            A.run 1 (matrixRowMajor M) ≤ 1 * (M.rank : ℝ))}).toReal = 0 := by
        rw [PMF.toOuterMeasure_pure_apply]
        have hnot : exactRankMultiPass 40 ∉
            {A | ¬((M.rank : ℝ) / 1 ≤ A.run 1 (matrixRowMajor M) ∧
              A.run 1 (matrixRowMajor M) ≤ 1 * (M.rank : ℝ))} := by
          simp only [Set.mem_ofPred_eq, exactRankMultiPass_run, div_one, one_mul, le_refl, and_self,
            not_true_eq_false, not_false_eq_true]
        simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
      rw [herr0, hcard2]
      have hle : (2 : ℝ) ^ (-((2 - (1 : ℝ) ^ 2) * (40 : ℕ) / 40)) ≤ 1 / 2 := by
        rw [show -((2 - (1 : ℝ) ^ 2) * ((40 : ℕ) : ℝ) / 40) = -(1 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num)]
        norm_num
      linarith)
  simp only [hcard2, Nat.cast_one, Nat.cast_ofNat] at hb1 hb2 hb3
  exact ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, s₁, s₂, hb1, hb2, hb3⟩

private theorem zmod3_one_ne_two : (1 : ZMod 3) ≠ 2 := by decide

private theorem zmod3_one_ne_zero : (1 : ZMod 3) ≠ 0 := by decide

/-- Non-degenerate witness for `qcc_detProblem_ge` and `qcc_rankDetProblem_ge` over `ZMod 3`. -/
theorem witness_det_and_rankDet :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      detProblem (ZMod 3) 2 1 2 (scaleFirstDiag (by omega : 1 ≤ 2) 1) 0 = some false ∧
      detProblem (ZMod 3) 2 1 2 (scaleFirstDiag (by omega : 1 ≤ 2) 2) 0 = some true ∧
      (Nat.ceil (c₁ * (2 : ℝ) ^ 2 * Real.logb 2 (Fintype.card (ZMod 3))) : ℕ∞) ≤
        qcc (1 / 2 - 1 / (4 * (Fintype.card (ZMod 3) : ℝ) ^ (((2 - 1 : ℕ) : ℝ) / 3)))
          (detProblem (ZMod 3) 2 1 2) ∧
      (Nat.ceil (c₂ * (1 + (1 : ℝ) ^ 2 * Real.logb 2 (Fintype.card (ZMod 3)))) : ℕ∞) ≤
        qcc (1 / 2 - 1 / (4 * (Fintype.card (ZMod 3) : ℝ) ^ ((1 : ℝ) / 3)))
          (rankDetProblem (ZMod 3) 3 1 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨c₁, hc₁, hdet⟩ := qcc_detProblem_ge
  obtain ⟨c₂, hc₂, hrd⟩ := qcc_rankDetProblem_ge
  refine ⟨c₁, c₂, hc₁, hc₂, ?_, ?_, hdet (ZMod 3) (n := 2) le_rfl zmod3_one_ne_two,
    by simpa using hrd (ZMod 3) (n := 3) (k := 1) (by omega) zmod3_one_ne_zero⟩
  · simp [detProblem_apply, detFn_apply, det_scaleFirstDiag]
  · simp [detProblem_apply, detFn_apply, det_scaleFirstDiag, zmod3_one_ne_two.symm]

/-- Non-degenerate witnesses for the 3-party NIH communication bounds and bilinear query bounds
over `ZMod 3`. -/
theorem witness_multiparty_and_blq :
    ∃ c₁ c₂ c₃ c₄ c₅ c₆ C₇ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧ 0 < c₅ ∧ 0 < c₆ ∧ 0 < C₇ ∧
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      (Nat.ceil (c₁ * ((3 : ℝ) + (3 : ℝ) * (1 : ℝ) ^ 2 * Real.logb 2 3)) : ℕ∞) ≤
        nihRcc (1 / 3) (rankProblemMulti (ZMod 3) 3 3 1 2 3) ∧
      (Nat.ceil (c₂ * (3 : ℝ) * (2 : ℝ) ^ 2 * Real.logb 2 3) : ℕ∞) ≤
        nihRcc (1 / 3) (detProblemMulti (ZMod 3) 2 1 2 3) ∧
      (Nat.ceil (c₃ * ((3 : ℝ) + (3 : ℝ) * (1 : ℝ) ^ 2 * Real.logb 2 3)) : ℕ∞) ≤
        nihRcc (1 / 3) (rankDetProblemMulti (ZMod 3) 3 1 1 3) ∧
      (Nat.ceil (c₄ * ((1 : ℝ) ^ 2 + 1)) : ℕ∞) ≤
        blq (1 / 2 - 1 / (4 * (3 : ℝ) ^ ((1 : ℝ) / 3))) (rankFn (ZMod 3) 3 3 1 2) ∧
      (Nat.ceil (c₅ * (2 : ℝ) ^ 2) : ℕ∞) ≤
        blq (1 / 2 - 1 / (4 * (3 : ℝ) ^ (((2 - 1 : ℕ) : ℝ) / 3))) (detFn (ZMod 3) 2 1 2) ∧
      (Nat.ceil (c₆ * ((1 : ℝ) ^ 2 + 1)) : ℕ∞) ≤
        blq (1 / 2 - 1 / (4 * (3 : ℝ) ^ ((1 : ℝ) / 3))) (rankDetFn (ZMod 3) 3 1 1) ∧
      blq (1 / 3) (fun A : Matrix (Fin 3) (Fin 3) (ZMod 3) ↦ some (decide (1 < A.rank))) ≤
        Nat.ceil (C₇ * ((1 + Nat.ceil (Real.logb 3 (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) ^ 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨c₁, hc₁, h1⟩ := nihRcc_rankProblemMulti_ge
  obtain ⟨c₂, hc₂, h2⟩ := nihRcc_detProblemMulti_ge
  obtain ⟨c₃, hc₃, h3⟩ := nihRcc_rankDetProblemMulti_ge
  obtain ⟨c₄, hc₄, h4⟩ := blq_rankFn_ge
  obtain ⟨c₅, hc₅, h5⟩ := blq_detFn_ge
  obtain ⟨c₆, hc₆, h6⟩ := blq_rankDetFn_ge
  obtain ⟨C₇, hC₇, h7⟩ := blq_rankTotal_le
  have hcard3 : (Fintype.card (ZMod 3) : ℝ) = 3 := by simp
  refine ⟨c₁, c₂, c₃, c₄, c₅, c₆, C₇, hc₁, hc₂, hc₃, hc₄, hc₅, hc₆, hC₇, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hcard3] using h1 (ZMod 3) (n := 3) (m := 3) (r := 1) (R := 2) (t := 3)
      (by omega) (by omega) (by omega)
  · simpa [hcard3] using h2 (ZMod 3) (n := 2) (t := 3) le_rfl (by omega) zmod3_one_ne_two
  · simpa [hcard3] using h3 (ZMod 3) (n := 3) (r := 1) (t := 3) (by omega) (by omega)
      zmod3_one_ne_zero
  · simpa [hcard3] using h4 (ZMod 3) (n := 3) (m := 3) (r := 1) (R := 2) (by omega) (by omega)
  · simpa [hcard3] using h5 (ZMod 3) (n := 2) (by omega) zmod3_one_ne_two
  · simpa [hcard3] using h6 (ZMod 3) (n := 3) (r := 1) (by omega) zmod3_one_ne_zero
  · simpa [hcard3] using h7 (ZMod 3) (n := 3) (m := 3) (r := 1) (ε := 1 / 3)
      (by omega) (by norm_num) (by norm_num)

/-- Non-degenerate joint-hypothesis witnesses for `subspace_intersection_main`, `subspace_sum_main`,
and `subspace_sum_constant_error_main` over `ZMod 2` with `n = 5, m = 3, ℓ = 2, r = 0, R = 1,
d = 4, D = 5, γ = 1 / 3`. -/
theorem witness_subspace_main :
    ∃ c₁ C₁ c₂ C₂ c₃ C₃ : ℝ,
      0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < c₃ ∧ 0 < C₃ ∧
      rcc (1 / 3) (intersectTotal (ZMod 2) 5 3 2 1) ≤
        Nat.ceil (C₁ * ((Real.logb 2 (Nat.ceil ((2 : ℝ) ^ (3 - 1) * (1 / 3 : ℝ)) : ℝ) + 1) *
          (Real.logb 2 (Nat.ceil ((2 : ℝ) ^ (2 - 1) * (1 / 3 : ℝ)) : ℝ) + 1) * Real.logb 2 2)) ∧
      rcc (1 / 3) (sumTotal (ZMod 2) 5 3 2 4) ≤
        Nat.ceil (C₂ * ((Real.logb 2 (Nat.ceil ((2 : ℝ) ^ (4 - 3) * (1 / 3 : ℝ)) : ℝ) + 1) *
          (Real.logb 2 (Nat.ceil ((2 : ℝ) ^ (4 - 2) * (1 / 3 : ℝ)) : ℝ) + 1) * Real.logb 2 2)) ∧
      rcc (1 / 3) (sumTotal (ZMod 2) 5 3 2 4) ≤
        Nat.ceil (C₃ * (((4 - 3 + 1 : ℕ) : ℝ) * ((4 - 2 + 1 : ℕ) : ℝ) * Real.logb 2 2)) ∧
      (∀ P : QuantumProtocol (SubspaceOfDim (ZMod 2) 5 3) (SubspaceOfDim (ZMod 2) 5 2),
        P.Solves (1 / 3) (sumProblem (ZMod 2) 5 3 2 4 5) →
        c₃ * (((4 - 3 + 1 : ℕ) : ℝ) * ((4 - 2 + 1 : ℕ) : ℝ) * Real.logb 2 2) ≤ (P.cost : ℝ)) := by
  obtain ⟨c₁, C₁, _, hc₁, hC₁, _, h1⟩ := subspace_intersection_main
  obtain ⟨c₂, C₂, _, hc₂, hC₂, _, h2⟩ := subspace_sum_main
  obtain ⟨c₃, C₃, _, hc₃, hC₃, _, h3⟩ := subspace_sum_constant_error_main
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by simp
  have hγ_lo : (1 / 3 : ℝ) * (2 : ℝ) ^ (-(((3 + 2 - 2 * 1 : ℕ) : ℝ) / 5)) ≤ 1 / 3 := by
    have : (2 : ℝ) ^ (-(((3 + 2 - 2 * 1 : ℕ) : ℝ) / 5)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    linarith
  have hγ_lo2 : (1 / 3 : ℝ) * (2 : ℝ) ^ (-(((2 * 4 - 3 - 2 : ℕ) : ℝ) / 5)) ≤ 1 / 3 := by
    have : (2 : ℝ) ^ (-(((2 * 4 - 3 - 2 : ℕ) : ℝ) / 5)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
    linarith
  have h13 : (1 - (1 / 3 : ℝ)) / 2 = 1 / 3 := by norm_num
  have ha := (h1 (ZMod 2) (n := 5) (m := 3) (ℓ := 2) (r := 0) (R := 1)
    (by omega) (by omega) (by omega)).2.1 (by omega) (γ := 1 / 3) (by simpa [hcard2] using hγ_lo)
    le_rfl
  have hb := (h2 (ZMod 2) (n := 5) (m := 3) (ℓ := 2) (d := 4) (D := 5)
    (by omega) (by omega) (by omega)).2.1 (by omega) (γ := 1 / 3) (by simpa [hcard2] using hγ_lo2)
    le_rfl
  have hc := (h3 (ZMod 2) (n := 5) (m := 3) (ℓ := 2) (d := 4) (D := 5)
    (by omega) (by omega) (by omega)).2 (by omega)
  dsimp only at ha hb hc
  rw [hcard2, h13] at ha hb
  rw [hcard2] at hc
  exact ⟨c₁, C₁, c₂, C₂, c₃, C₃, hc₁, hC₁, hc₂, hC₂, hc₃, hC₃, ha.2.2.2, hb.2.2.2, hc.2.2.2, hc.1⟩

end Witnesses

end Papers.arxiv_2410_20094
