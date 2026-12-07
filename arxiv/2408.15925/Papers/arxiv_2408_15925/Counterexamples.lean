module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon
public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.MultiplicityCode
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Prod
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Unqualified Statements in the Source Preprint

This module provides compiling counterexamples on canonical `PaperLib` carriers demonstrating
the necessity of the missing side conditions repaired in our formalization (documented in
`Papers/arxiv_2408_15925/README.md` under `## Formalization Notes`):

1. `counterexample_appendixA_mult_without_k_le_p`: the Appendix A restatement of
   `thm:main_mul` (`main.tex:1285-1287`) omits the bound `k ≤ p` (present via `k ∈ [n]` in Section
   1.1, `main.tex:610-612`). With `p = 3`, `n = 3`, `s = 9`, `k = 10 ≤ s * n = 27`, and `L = 2 ≤ s`,
   the polynomials `X^9`, `2 * X^9`, and `1` have all Hasse derivatives of order `1 ≤ j < 9` equal
   to zero over `ZMod 3`, yielding three distinct codewords at distance `1 / 3 < 7 / 18` from
   `((0,0,…), (1,0,…), (1,0,…))`.
2. `counterexample_listrec_fractional_radius`: `thm:listrec` (`main.tex:996-1000`, proof line 1131)
   deduces `ρ ≤ ((L + 1 - ℓ)/(L + 1)) * (1 - p/n)` from failure at
   `⌈(L + 1 - ℓ)(n - p)/(L + 1)⌉ / n`.
   When `ρ * n` is non-integer (`q = 5`, `γ = 2`, `s = 1`, `n = 3`, `k = 2`, `α = ![1, 2, 3]`,
   `ℓ = 2`, `L = 3`, `ρ = 1 / 4`), the code is `(1 / 4, 2, 3)`-list-recoverable, yet
   `1 / 4 > 1 / 6`.
-/

namespace Papers.arxiv_2408_15925

public section

open InformationTheory Polynomial

local instance instFactPrimeThreeCE : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFiveCE : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Counterexample 1: Appendix A multiplicity restatement omitting `k ≤ p` -/

private theorem hasseDeriv_X_pow_nine_eq_zero {j : ℕ} (hj1 : 1 ≤ j) (hj9 : j < 9) :
    hasseDeriv j (X ^ 9 : (ZMod 3)[X]) = 0 := by
  have hpow : (X ^ 9 : (ZMod 3)[X]) = monomial 9 1 := by
    rw [← one_mul (X ^ 9 : (ZMod 3)[X]), ← C_1, C_mul_X_pow_eq_monomial]
  rw [hpow, hasseDeriv_monomial]
  have hchoose : (Nat.choose 9 j : ZMod 3) = 0 := by
    interval_cases j <;> decide
  simp [hchoose]

private theorem multEval_X_pow_nine (i : Fin 3) (j : Fin 9)
    (hmem : (X ^ 9 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 10) :
    multEvalLinearMap 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 ⟨X ^ 9, hmem⟩ i j =
      if j = 0 then ((i : ℕ) : ZMod 3) else 0 := by
  simp only [multEvalLinearMap_apply]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, hasseDeriv_zero, LinearMap.id_apply,
      eval_pow, eval_X, ↓reduceIte]
    fin_cases i <;> decide
  · have hj1 : 1 ≤ (j'.succ : ℕ) := Nat.succ_pos _
    have hj9 : (j'.succ : ℕ) < 9 := j'.succ.isLt
    rw [hasseDeriv_X_pow_nine_eq_zero hj1 hj9, eval_zero]
    simp [Fin.succ_ne_zero]

private theorem multEval_two_X_pow_nine (i : Fin 3) (j : Fin 9)
    (hmem : (2 * X ^ 9 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 10) :
    multEvalLinearMap 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 ⟨2 * X ^ 9, hmem⟩ i j =
      if j = 0 then (2 : ZMod 3) * ((i : ℕ) : ZMod 3) else 0 := by
  have h9 : (X ^ 9 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 10 := by
    rw [Polynomial.mem_degreeLT]
    exact (degree_X_pow_le 9).trans_lt (by decide)
  have hsmul : (⟨2 * X ^ 9, hmem⟩ : Polynomial.degreeLT (ZMod 3) 10) =
      (2 : ZMod 3) • ⟨X ^ 9, h9⟩ := by
    ext1
    rw [Submodule.coe_smul, smul_eq_C_mul]
    norm_cast
  rw [hsmul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    multEval_X_pow_nine i j h9]
  split_ifs <;> simp

private theorem multEval_one_nine (i : Fin 3) (j : Fin 9)
    (hmem : (1 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 10) :
    multEvalLinearMap 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 ⟨1, hmem⟩ i j =
      if j = 0 then (1 : ZMod 3) else 0 := by
  simp only [multEvalLinearMap_apply]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · simp
  · rw [show (1 : (ZMod 3)[X]) = C 1 from rfl, hasseDeriv_C (j'.succ : ℕ) 1 (Nat.succ_pos _)]
    simp [Fin.succ_ne_zero]

/-- Counterexample to the Appendix A restatement of `thm:main_mul` (`main.tex:1285-1287`)
when `k ≤ p` is omitted: over `ZMod 3` with `s = 9`, `n = 3`, `α = ![0, 1, 2]` injective,
`k = 10 ≤ s * n = 27`, and `L = 2 ≤ s`, the rate is `R = 10 / 27` and the formula radius is
`(L / (L + 1)) * (1 - s * R / (s - L + 1)) = 7 / 18`, yet `multiplicityCode 9 α 10` is not
`(7 / 18, 2)`-list-decodable. -/
theorem counterexample_appendixA_mult_without_k_le_p :
    let p : ℕ := 3
    let s : ℕ := 9
    let n : ℕ := 3
    let k : ℕ := 10
    let L : ℕ := 2
    let α : Fin 3 → ZMod 3 := ![0, 1, 2]
    let R : ℝ := (k : ℝ) / ((s * n : ℕ) : ℝ)
    let ρ : ℝ := (L : ℝ) / (L + 1 : ℝ) * (1 - (s : ℝ) * R / ((s - L + 1 : ℕ) : ℝ))
    Nat.Prime p ∧ 1 ≤ L ∧ L ≤ s ∧ 1 ≤ k ∧ k ≤ s * n ∧ Function.Injective α ∧ ρ = 7 / 18 ∧
      ¬ IsListDecodable (multiplicityCode s α k : Set (Fin 3 → Fin 9 → ZMod 3)) ρ L := by
  dsimp only
  simp only [Nat.cast_ofNat]
  have hα : Function.Injective (![0, 1, 2] : Fin 3 → ZMod 3) := by
    intro i j h
    revert h
    fin_cases i <;> fin_cases j <;> decide
  have hρ : (2 : ℝ) / (2 + 1 : ℝ) * (1 - (9 : ℝ) * ((10 : ℝ) / ((9 * 3 : ℕ) : ℝ)) /
      ((9 - 2 + 1 : ℕ) : ℝ)) = 7 / 18 := by
    norm_num
  refine ⟨Nat.prime_three, by decide, by decide, by decide, by decide, hα, hρ, ?_⟩
  rw [hρ]
  intro hld
  let y : Fin 3 → Fin 9 → ZMod 3 := fun i j ↦ if i ≠ 0 ∧ j = 0 then 1 else 0
  have h9 : (X ^ 9 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 10 := by
    rw [Polynomial.mem_degreeLT]
    exact (degree_X_pow_le 9).trans_lt (by decide)
  have h29 : (2 * X ^ 9 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 10 := by
    rw [Polynomial.mem_degreeLT]
    exact ((degree_mul_le _ _).trans (add_le_add (degree_C_le (a := (2 : ZMod 3)))
      (degree_X_pow_le 9))).trans_lt (by decide)
  have h1 : (1 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) 10 := by
    rw [Polynomial.mem_degreeLT]
    exact degree_one_le.trans_lt (by decide)
  let c₁ : Fin 3 → Fin 9 → ZMod 3 :=
    multEvalLinearMap 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 ⟨X ^ 9, h9⟩
  let c₂ : Fin 3 → Fin 9 → ZMod 3 :=
    multEvalLinearMap 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 ⟨2 * X ^ 9, h29⟩
  let c₃ : Fin 3 → Fin 9 → ZMod 3 :=
    multEvalLinearMap 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 ⟨1, h1⟩
  have hc1_mem : c₁ ∈ (multiplicityCode 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 : Set _) := by
    rw [SetLike.mem_coe, multiplicityCode_def]
    exact ⟨⟨X ^ 9, h9⟩, rfl⟩
  have hc2_mem : c₂ ∈ (multiplicityCode 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 : Set _) := by
    rw [SetLike.mem_coe, multiplicityCode_def]
    exact ⟨⟨2 * X ^ 9, h29⟩, rfl⟩
  have hc3_mem : c₃ ∈ (multiplicityCode 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 : Set _) := by
    rw [SetLike.mem_coe, multiplicityCode_def]
    exact ⟨⟨1, h1⟩, rfl⟩
  have hc12 : c₁ ≠ c₂ := by
    intro h
    have h01 := congrFun (congrFun h 1) 0
    dsimp only [c₁, c₂] at h01
    rw [multEval_X_pow_nine 1 0 h9, multEval_two_X_pow_nine 1 0 h29] at h01
    exact absurd h01 (by decide)
  have hc13 : c₁ ≠ c₃ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    dsimp only [c₁, c₃] at h00
    rw [multEval_X_pow_nine 0 0 h9, multEval_one_nine 0 0 h1] at h00
    exact absurd h00 (by decide)
  have hc23 : c₂ ≠ c₃ := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    dsimp only [c₂, c₃] at h00
    rw [multEval_two_X_pow_nine 0 0 h29, multEval_one_nine 0 0 h1] at h00
    exact absurd h00 (by decide)
  have hc1_ball : c₁ ∈ listRecoveryBall (7 / 18 : ℝ) (fun i ↦ {y i}) := by
    rw [mem_listRecoveryBall]
    have hsub : ({0, 1} : Finset (Fin 3)) ⊆ agreementFinset c₁ (fun i ↦ {y i}) := by
      intro i hi
      rw [mem_agreementFinset, Finset.mem_singleton]
      ext j
      dsimp only [c₁, y]
      rw [multEval_X_pow_nine i j h9]
      rcases Finset.mem_insert.mp hi with rfl | hi1
      · simp
      · obtain rfl : i = 1 := Finset.mem_singleton.mp hi1
        simp
    have hcard : 2 ≤ (agreementFinset c₁ (fun i ↦ {y i})).card := by
      simpa using Finset.card_le_card hsub
    have hcardR : (2 : ℝ) ≤ ((agreementFinset c₁ (fun i ↦ {y i})).card : ℝ) := by
      exact_mod_cast hcard
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hc2_ball : c₂ ∈ listRecoveryBall (7 / 18 : ℝ) (fun i ↦ {y i}) := by
    rw [mem_listRecoveryBall]
    have hsub : ({0, 2} : Finset (Fin 3)) ⊆ agreementFinset c₂ (fun i ↦ {y i}) := by
      intro i hi
      rw [mem_agreementFinset, Finset.mem_singleton]
      ext j
      dsimp only [c₂, y]
      rw [multEval_two_X_pow_nine i j h29]
      rcases Finset.mem_insert.mp hi with rfl | hi2
      · simp
      · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
        by_cases hj : j = 0
        · subst hj; decide
        · simp [hj]
    have hcard : 2 ≤ (agreementFinset c₂ (fun i ↦ {y i})).card := by
      simpa using Finset.card_le_card hsub
    have hcardR : (2 : ℝ) ≤ ((agreementFinset c₂ (fun i ↦ {y i})).card : ℝ) := by
      exact_mod_cast hcard
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hc3_ball : c₃ ∈ listRecoveryBall (7 / 18 : ℝ) (fun i ↦ {y i}) := by
    rw [mem_listRecoveryBall]
    have hsub : ({1, 2} : Finset (Fin 3)) ⊆ agreementFinset c₃ (fun i ↦ {y i}) := by
      intro i hi
      rw [mem_agreementFinset, Finset.mem_singleton]
      ext j
      dsimp only [c₃, y]
      rw [multEval_one_nine i j h1]
      rcases Finset.mem_insert.mp hi with rfl | hi2
      · simp
      · obtain rfl : i = 2 := Finset.mem_singleton.mp hi2
        simp
    have hcard : 2 ≤ (agreementFinset c₃ (fun i ↦ {y i})).card := by
      simpa using Finset.card_le_card hsub
    have hcardR : (2 : ℝ) ≤ ((agreementFinset c₃ (fun i ↦ {y i})).card : ℝ) := by
      exact_mod_cast hcard
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hS_sub : ({c₁, c₂, c₃} : Set (Fin 3 → Fin 9 → ZMod 3)) ⊆
      (multiplicityCode 9 (![0, 1, 2] : Fin 3 → ZMod 3) 10 : Set _) ∩
        listRecoveryBall (7 / 18 : ℝ) (fun i ↦ {y i}) := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨hc1_mem, hc1_ball⟩
    · exact ⟨hc2_mem, hc2_ball⟩
    · exact ⟨hc3_mem, hc3_ball⟩
  have hncard := Set.ncard_le_ncard hS_sub (Set.toFinite _)
  have h3 : ({c₁, c₂, c₃} : Set (Fin 3 → Fin 9 → ZMod 3)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hc12, hc13]), Set.ncard_pair hc23]
  have hball := (isListRecoverable_iff_ncard.mp (isListDecodable_iff.mp hld))
    (fun i ↦ {y i}) (fun _ ↦ by simp)
  omega

/-! ### Counterexample 2: `thm:listrec` when `ρ * n` is non-integer -/

private theorem zmodFive_frs_isListRecoverable :
    IsListRecoverable
      (foldedReedSolomonCode 1 (2 : ZMod 5) ![1, 2, 3] 2 : Set (Fin 3 → Fin 1 → ZMod 5))
      (1 / 4) 2 3 := by
  rw [isListRecoverable_iff_ncard]
  intro S hScard
  by_contra hgt
  push Not at hgt
  let B : Set (Fin 3 → Fin 1 → ZMod 5) :=
    (foldedReedSolomonCode 1 (2 : ZMod 5) ![1, 2, 3] 2 : Set _) ∩ listRecoveryBall (1 / 4) S
  have h4 : 4 ≤ B.ncard := by
    dsimp only [B]
    omega
  obtain ⟨T, hTB, hTcard⟩ := Set.exists_subset_card_eq (s := B) h4
  have hfull : ∀ x ∈ T, ∀ i : Fin 3, x i ∈ S i := by
    intro x hx
    have hxB : x ∈ listRecoveryBall (1 / 4) S := (hTB hx).2
    rw [mem_listRecoveryBall] at hxB
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hxB
    have hge3 : 3 ≤ (agreementFinset x S).card := by
      by_contra hlt
      have hle2 : ((agreementFinset x S).card : ℝ) ≤ 2 := by
        exact_mod_cast (show (agreementFinset x S).card ≤ 2 by omega)
      linarith
    have huniv : agreementFinset x S = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hge3))
    intro i
    exact (mem_agreementFinset.mp (huniv ▸ Finset.mem_univ i))
  let proj : (Fin 3 → Fin 1 → ZMod 5) → (Fin 1 → ZMod 5) × (Fin 1 → ZMod 5) :=
    fun x ↦ (x 0, x 1)
  have hproj_inj : Set.InjOn proj T := by
    intro x₁ hx₁ x₂ hx₂ hpeq
    have hx1C := (hTB hx₁).1
    have hx2C := (hTB hx₂).1
    rw [SetLike.mem_coe, mem_foldedReedSolomonCode] at hx1C hx2C
    obtain ⟨f₁, hf1deg, hf1⟩ := hx1C
    obtain ⟨f₂, hf2deg, hf2⟩ := hx2C
    have hdiff_deg : (f₁ - f₂).degree < (2 : ℕ) :=
      (degree_sub_le f₁ f₂).trans_lt (max_lt (mem_degreeLT.mp hf1deg) (mem_degreeLT.mp hf2deg))
    have h0 : (f₁ - f₂).eval (1 : ZMod 5) = 0 := by
      rw [eval_sub, sub_eq_zero]
      have h1a := hf1 0 0
      have h2a := hf2 0 0
      rw [show (2 : ZMod 5) ^ ((0 : Fin 1) : ℕ) * (![1, 2, 3] : Fin 3 → ZMod 5) 0 = 1 by
        decide] at h1a h2a
      rw [h1a, h2a]
      exact congrFun (congrArg Prod.fst hpeq) 0
    have h1 : (f₁ - f₂).eval (2 : ZMod 5) = 0 := by
      rw [eval_sub, sub_eq_zero]
      have h1b := hf1 1 0
      have h2b := hf2 1 0
      rw [show (2 : ZMod 5) ^ ((0 : Fin 1) : ℕ) * (![1, 2, 3] : Fin 3 → ZMod 5) 1 = 2 by
        decide] at h1b h2b
      rw [h1b, h2b]
      exact congrFun (congrArg Prod.snd hpeq) 0
    have hsub : ({(1 : ZMod 5), 2} : Finset (ZMod 5)) ⊆ (f₁ - f₂).roots.toFinset →
        (f₁ - f₂) = 0 := by
      intro hs
      by_contra hne
      have hc := (Finset.card_le_card hs).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (f₁ - f₂)))
      have hcard2 : ({(1 : ZMod 5), 2} : Finset (ZMod 5)).card = 2 := by decide
      have hnat := (natDegree_lt_iff_degree_lt hne).mpr hdiff_deg
      omega
    have hf12 : f₁ = f₂ := by
      by_cases hz : f₁ - f₂ = 0
      · exact sub_eq_zero.mp hz
      · refine sub_eq_zero.mp (hsub fun a ha ↦ ?_)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hz, Polynomial.IsRoot.def]
        rcases Finset.mem_insert.mp ha with rfl | ha1
        · exact h0
        · rw [Finset.mem_singleton.mp ha1]; exact h1
    subst hf12
    ext i j
    rw [← hf1 i j, ← hf2 i j]
  let hTfin : T.Finite := Set.toFinite T
  let Tf : Finset (Fin 3 → Fin 1 → ZMod 5) := hTfin.toFinset
  have himg_sub : (Tf.image proj) ⊆ S 0 ×ˢ S 1 := by
    rintro ⟨a, b⟩ hmem
    obtain ⟨x, hxT, hxeq⟩ := Finset.mem_image.mp hmem
    rw [Set.Finite.mem_toFinset] at hxT
    rw [← hxeq]
    exact Finset.mem_product.mpr ⟨hfull x hxT 0, hfull x hxT 1⟩
  have hTfcard : Tf.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card _ hTfin]
    exact hTcard
  have hprod_card : (S 0 ×ˢ S 1).card = 4 := by
    rw [Finset.card_product, hScard 0, hScard 1]
  have himg_card : (Tf.image proj).card = 4 := by
    rw [Finset.card_image_of_injOn (fun x hx y hy ↦
      hproj_inj ((Set.Finite.mem_toFinset hTfin).mp hx)
        ((Set.Finite.mem_toFinset hTfin).mp hy)), hTfcard]
  have himg_eq : Tf.image proj = S 0 ×ˢ S 1 :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hstep : ∀ a ∈ S 0, ∀ b ∈ S 1, (fun _ : Fin 1 ↦ 2 * b 0 - a 0) ∈ S 2 := by
    intro a ha b hb
    have hab : (a, b) ∈ Tf.image proj := himg_eq ▸ Finset.mem_product.mpr ⟨ha, hb⟩
    obtain ⟨x, hxT, hxab⟩ := Finset.mem_image.mp hab
    rw [Set.Finite.mem_toFinset] at hxT
    have hxC := (hTB hxT).1
    rw [SetLike.mem_coe, mem_foldedReedSolomonCode] at hxC
    obtain ⟨f, hfdeg, hf⟩ := hxC
    have hlin : ∃ c₀ c₁ : ZMod 5, f = C c₀ + C c₁ * X := by
      have hle : f.natDegree ≤ 1 := by
        rcases eq_or_ne f 0 with rfl | hf0
        · simp
        · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hf0).mpr (mem_degreeLT.mp hfdeg))
      refine ⟨f.coeff 0, f.coeff 1, ?_⟩
      ext n
      rcases le_or_gt n 1 with hn | hn
      · interval_cases n <;> simp [coeff_C, coeff_X]
      · have hn0 : n ≠ 0 := by omega
        have hn1 : 1 ≠ n := by omega
        simp [coeff_eq_zero_of_natDegree_lt (hle.trans_lt hn), coeff_C, coeff_X, hn0, hn1]
    obtain ⟨c₀, c₁, rfl⟩ := hlin
    have ha0 : c₀ + c₁ = a 0 := by
      have := congrFun (congrArg Prod.fst hxab) 0
      simpa [proj, ← hf 0 0] using this
    have hb0 : c₀ + c₁ * 2 = b 0 := by
      have := congrFun (congrArg Prod.snd hxab) 0
      simpa [proj, ← hf 1 0] using this
    have hx20 : x 2 0 = 2 * b 0 - a 0 := by
      rw [← hf 2 0]
      simp [← ha0, ← hb0]
      ring
    have hx2 : x 2 = fun _ ↦ 2 * b 0 - a 0 := by
      ext j
      fin_cases j
      exact hx20
    exact hx2 ▸ hfull x hxT 2
  obtain ⟨a₀, a₁, ha01, hS0eq⟩ := Finset.card_eq_two.mp (hScard 0)
  obtain ⟨b₀, b₁, hb01, hS1eq⟩ := Finset.card_eq_two.mp (hScard 1)
  have ha0 : a₀ ∈ S 0 := hS0eq ▸ Finset.mem_insert_self _ _
  have ha1 : a₁ ∈ S 0 := hS0eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb0 : b₀ ∈ S 1 := hS1eq ▸ Finset.mem_insert_self _ _
  have hb1 : b₁ ∈ S 1 := hS1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let u₀ : Fin 1 → ZMod 5 := fun _ ↦ 2 * b₀ 0 - a₀ 0
  let u₁ : Fin 1 → ZMod 5 := fun _ ↦ 2 * b₁ 0 - a₀ 0
  let v₀ : Fin 1 → ZMod 5 := fun _ ↦ 2 * b₀ 0 - a₁ 0
  let v₁ : Fin 1 → ZMod 5 := fun _ ↦ 2 * b₁ 0 - a₁ 0
  have hu01 : u₀ ≠ u₁ := by
    intro h
    have heq := congrFun h 0
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    have hb01' : b₀ 0 = b₁ 0 :=
      mul_left_cancel₀ h2 (sub_left_inj.mp heq)
    exact hb01 (funext fun j ↦ by fin_cases j; exact hb01')
  have hv01 : v₀ ≠ v₁ := by
    intro h
    have heq := congrFun h 0
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    have hb01' : b₀ 0 = b₁ 0 :=
      mul_left_cancel₀ h2 (sub_left_inj.mp heq)
    exact hb01 (funext fun j ↦ by fin_cases j; exact hb01')
  have hS2u : ({u₀, u₁} : Finset (Fin 1 → ZMod 5)) = S 2 :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hstep a₀ ha0 b₀ hb0,
        Finset.singleton_subset_iff.mpr (hstep a₀ ha0 b₁ hb1)⟩)
      (by rw [Finset.card_pair hu01, hScard 2])
  have hS2v : ({v₀, v₁} : Finset (Fin 1 → ZMod 5)) = S 2 :=
    Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hstep a₁ ha1 b₀ hb0,
        Finset.singleton_subset_iff.mpr (hstep a₁ ha1 b₁ hb1)⟩)
      (by rw [Finset.card_pair hv01, hScard 2])
  have hsum : (∑ x ∈ ({u₀, u₁} : Finset (Fin 1 → ZMod 5)), x 0) =
      ∑ x ∈ ({v₀, v₁} : Finset (Fin 1 → ZMod 5)), x 0 := by
    rw [hS2u, hS2v]
  rw [Finset.sum_pair hu01, Finset.sum_pair hv01] at hsum
  have ha01' : a₀ 0 ≠ a₁ 0 := fun h ↦ ha01 (funext fun j ↦ by fin_cases j; exact h)
  have hdiff : (2 : ZMod 5) * a₀ 0 = (2 : ZMod 5) * a₁ 0 := by
    calc
      (2 : ZMod 5) * a₀ 0 = 2 * b₀ 0 + 2 * b₁ 0 - (u₀ 0 + u₁ 0) := by
        simp only [u₀, u₁]; ring
      _ = 2 * b₀ 0 + 2 * b₁ 0 - (v₀ 0 + v₁ 0) := by rw [hsum]
      _ = (2 : ZMod 5) * a₁ 0 := by simp only [v₀, v₁]; ring
  exact ha01' (mul_left_cancel₀ (by decide : (2 : ZMod 5) ≠ 0) hdiff)

/-- Counterexample to the literal inequality in `thm:listrec` (`main.tex:996-1000`) when
`ρ * n` is not an integer: for `q = 5`, `γ = 2`, `s = 1`, `n = 3`, `k = 2`, `α = ![1, 2, 3]`,
`ℓ = 2`, `L = 3`, and `ρ = 1 / 4`, all hypotheses of `thm:listrec` hold and the code is
`(1 / 4, 2, 3)`-list-recoverable, yet `1 / 4 > 1 / 6`. -/
theorem counterexample_listrec_fractional_radius :
    let γ : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 rfl
    let s : ℕ := 1
    let n : ℕ := 3
    let k : ℕ := 2
    let ℓ : ℕ := 2
    let L : ℕ := 3
    let m : ℕ := Nat.ceil (Real.logb (ℓ : ℝ) (L + 1 : ℝ))
    let p : ℕ := Nat.floor (((m : ℝ) / (m - 1 : ℝ)) * (Nat.floor ((k - 1 : ℝ) / (s : ℝ)) : ℝ))
    let ρ : ℝ := 1 / 4
    let rhs : ℝ := ((L + 1 - ℓ : ℝ) / (L + 1 : ℝ)) * (1 - (p : ℝ) / (n : ℝ))
    Subgroup.zpowers γ = ⊤ ∧
      IsAppropriateEvalPoints s (γ : ZMod 5) (![1, 2, 3] : Fin 3 → ZMod 5) ∧
      m = 2 ∧ p = 2 ∧
      ((k - 1 : ℝ) / ((s * n : ℕ) : ℝ) ≤ (m - 1 : ℝ) / (m : ℝ)) ∧
      ((1 : ℝ) ≤ (k - 1 : ℝ) / (((m - 1 : ℕ) * s : ℕ) : ℝ)) ∧
      IsListRecoverable
        (foldedReedSolomonCode s (γ : ZMod 5) (![1, 2, 3] : Fin 3 → ZMod 5) k :
          Set (Fin 3 → Fin 1 → ZMod 5)) ρ ℓ L ∧
      ¬ (ρ ≤ rhs) := by
  dsimp only
  let γ : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 rfl
  have hγ : Subgroup.zpowers γ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    have hpow : u ∈ ({1, γ, γ ^ 2, γ ^ 3} : Finset (ZMod 5)ˣ) := by
      have h4 : (Finset.univ : Finset (ZMod 5)ˣ).card = 4 := by decide
      have hc : ({1, γ, γ ^ 2, γ ^ 3} : Finset (ZMod 5)ˣ).card = 4 := by decide
      exact Finset.eq_univ_of_card _ (hc.trans h4.symm) ▸ Finset.mem_univ u
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
    rcases hpow with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers γ
    · exact pow_mem (Subgroup.mem_zpowers γ) 2
    · exact pow_mem (Subgroup.mem_zpowers γ) 3
  have hα : IsAppropriateEvalPoints 1 (γ : ZMod 5) (![1, 2, 3] : Fin 3 → ZMod 5) := by
    rw [isAppropriateEvalPoints_iff]
    intro i₁ i₂ j₁ j₂ h
    revert h
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
  have hm : Nat.ceil (Real.logb (2 : ℝ) (3 + 1 : ℝ)) = 2 := by
    have hlog : Real.logb (2 : ℝ) (3 + 1 : ℝ) = 2 := by
      rw [show (3 + 1 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog]
    norm_num
  have hp : Nat.floor (((Nat.ceil (Real.logb (2 : ℝ) (3 + 1 : ℝ)) : ℝ) /
      (Nat.ceil (Real.logb (2 : ℝ) (3 + 1 : ℝ)) - 1 : ℝ)) *
      (Nat.floor ((2 - 1 : ℝ) / (1 : ℝ)) : ℝ)) = 2 := by
    rw [hm]
    norm_num
  simp only [Nat.cast_one, Nat.cast_ofNat]
  refine ⟨hγ, hα, hm, hp, ?_, ?_, zmodFive_frs_isListRecoverable, ?_⟩
  · rw [hm]; norm_num
  · rw [hm]; norm_num
  · rw [hp]; norm_num

end

end Papers.arxiv_2408_15925
