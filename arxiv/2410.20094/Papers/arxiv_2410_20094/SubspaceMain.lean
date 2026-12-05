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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.Communication
public import Papers.arxiv_2410_20094.LinearAlgebra
public import Papers.arxiv_2410_20094.Problems
public import Papers.arxiv_2410_20094.SubspaceLower
public import Papers.arxiv_2410_20094.SubspaceUpper

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_20094.RandomProjections
import Papers.arxiv_2410_20094.SubspaceMatrices

/-!
# Subspace Large-Error Upper Bounds and Main Theorems

Formalization of Sections 5.9 and 1.4 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main results

* `finrank_inf_sub_le` (`prop:relative-dimensions`).
* `expect_pow_inter_small`, `expect_pow_inter_large` (`lem:low-bias-expectation`).
* `rcc_intersectTotal_two_bit`, `rcc_intersectTotal_large_error`
  (`thm:subspace-upper-bound-large-error`).
* `subspace_intersection_main` (`thm:MAIN-subspace-intersection-general`),
  `subspace_sum_main` (`thm:MAIN-subspace-sum-general`), and
  `subspace_sum_constant_error_main` (`thm:MAIN-subspace-sum-constant-error`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix Cslib.Communication Cslib.Probability

/-! ### Section 5.9 (continued): Large-error communication upper bounds -/

section SubspaceLargeError

private theorem sep_delta_seven {q : ℝ} (hq : 2 ≤ q) :
    (1 / 2 : ℝ) ≤ q * (1 - 16 * q ^ (-(8 : ℤ))) - (1 + 8 * q ^ (-(7 : ℤ))) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq7 : (128 : ℝ) ≤ q ^ (7 : ℕ) := by
    have : (2 : ℝ) ^ (7 : ℕ) ≤ q ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) hq 7
    norm_num at this; exact this
  have hinv7 : q ^ (-(7 : ℤ)) ≤ 1 / 128 := by
    rw [show (-(7 : ℤ)) = -((7 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) hq7
  have hinv7_nn : 0 ≤ q ^ (-(7 : ℤ)) := by positivity
  have hq8 : q * q ^ (-(8 : ℤ)) = q ^ (-(7 : ℤ)) := by
    rw [← zpow_one_add₀ hq0.ne']; norm_num
  have hmul : q * (1 - 16 * q ^ (-(8 : ℤ))) = q - 16 * q ^ (-(7 : ℤ)) := by
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm q 16, mul_assoc, hq8]
  rw [hmul]
  nlinarith

/-- **2-bit large-error upper bound for subspace intersection**
(`thm:subspace-upper-bound-large-error`, `eq:large-error-subspace-upper-4bit`,
`ff-rank.tex:5719`): for `max 0 (m + ℓ - n) < R ≤ min m ℓ`,
`R_{1/2 - 1/(16 q^{m + ℓ - 2R + 16})}(INTERSECT_R^{F, n, m, ℓ}) ≤ 2`. -/
theorem rcc_intersectTotal_two_bit (F : Type*) [Field F] [Fintype F]
    {n m ℓ R : ℕ} (hR0 : 0 < R) (hRlo : m + ℓ < n + R) (hRmin : R ≤ min m ℓ) :
    rcc (1 / 2 - 1 / (16 * (Fintype.card F : ℝ) ^ (m + ℓ - 2 * R + 16)))
      (intersectTotal F n m ℓ R) ≤ 2 := by
  classical
  have hm : m ≤ n := by omega
  have hℓ : ℓ ≤ n := by omega
  set r := R - 1
  set Δ := 7
  set d₁ := m + ℓ - r + Δ
  set d₂ := m + ℓ - 2 * r + 3 * Δ
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  let Ω := Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F × (Fin d₂ → F)
  let condA (ω : Ω) (S : SubspaceOfDim F n m) : Bool :=
    decide (finrank F (S.1.map ω.1.mulVecLin) = m ∧
      finrank F ((orthComp (S.1.map ω.1.mulVecLin)).map ω.2.1.mulVecLin) =
        finrank F (orthComp (S.1.map ω.1.mulVecLin)) ∧
      ω.2.2 ∈ (orthComp (S.1.map ω.1.mulVecLin)).map ω.2.1.mulVecLin)
  let condB (ω : Ω) (T : SubspaceOfDim F n ℓ) : Bool :=
    decide (finrank F (T.1.map ω.1.mulVecLin) = ℓ ∧
      finrank F ((orthComp (T.1.map ω.1.mulVecLin)).map ω.2.1.mulVecLin) =
        finrank F (orthComp (T.1.map ω.1.mulVecLin)) ∧
      ω.2.2 ∈ (orthComp (T.1.map ω.1.mulVecLin)).map ω.2.1.mulVecLin)
  let protOf (ωb : Ω × Bool) :
      Protocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) Bool :=
    Protocol.alice (condA ωb.1)
      (Protocol.output ωb.2)
      (Protocol.bob (condB ωb.1) (Protocol.output ωb.2) (Protocol.output true))
  have hrun (ω : Ω) (b : Bool) (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
      (protOf (ω, b)).run S T = if (condA ω S && condB ω T) then true else b := by
    simp only [protOf, Protocol.run_alice, Protocol.run_bob, Protocol.run_output]
    cases condA ω S <;> cases condB ω T <;> rfl
  let μ : PublicCoin (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) Bool :=
    (PMF.uniformOfFintype (Ω × Bool)).map protOf
  have hdepth : μ.depth ≤ 2 := by
    refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨⟨ω, b⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    simp [protOf, Protocol.depth]
  have hexp (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
      expectedSign μ S T =
        q ^ (-(d₂ : ℤ)) *
        ((∑ XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F,
            if subspacePreservesGood F S T XY.1 XY.2 then
              q ^ finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
                (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
                Submodule F (Fin d₂ → F))
            else 0) /
          (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ)) := by
    rw [expectedSign_if_else_coin (fun ω S T ↦ condA ω S && condB ω T) protOf hrun S T]
    have hcard_num :
        (#{ω : Ω | (condA ω S && condB ω T) = true} : ℝ) =
        ∑ XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F,
          if subspacePreservesGood F S T XY.1 XY.2 then
            q ^ finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
              (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
              Submodule F (Fin d₂ → F))
          else 0 := by
      have hnat :
          #{ω : Ω | (condA ω S && condB ω T) = true} =
          ∑ XY : Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F,
            if subspacePreservesGood F S T XY.1 XY.2 then
              Fintype.card F ^ finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
                (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
                Submodule F (Fin d₂ → F))
            else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_
        by_cases hgood : subspacePreservesGood F S T X Y
        · simp only [hgood, ↓reduceIte, ← card_mem_subspace, Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hiff : (condA (X, Y, v) S && condB (X, Y, v) T) = true ↔
              v ∈ ((orthComp (S.1.map X.mulVecLin)).map Y.mulVecLin ⊓
                (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin : Submodule F (Fin d₂ → F)) := by
            simp only [condA, condB, Bool.and_eq_true, decide_eq_true_eq, Submodule.mem_inf]
            rcases hgood with ⟨h1, h2, h3, h4⟩; tauto
          exact ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)
        · simp only [hgood, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hfalse : ¬((condA (X, Y, v) S && condB (X, Y, v) T) = true) := by
            simp only [condA, condB, Bool.and_eq_true, decide_eq_true_eq]
            intro ⟨⟨h1, h3, _⟩, ⟨h2, h4, _⟩⟩
            exact hgood ⟨h1, h2, h3, h4⟩
          simp [hfalse]
      have hR := congrArg (Nat.cast (R := ℝ)) hnat
      rw [hR]
      push_cast
      refine Finset.sum_congr rfl fun XY _ ↦ ?_
      split_ifs <;> simp [q]
    have hcard_Ω :
        (Fintype.card Ω : ℝ) =
        (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) * q ^ d₂ := by
      simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_pow, q]
      ring
    rw [hcard_num, hcard_Ω, _root_.zpow_neg, zpow_natCast]
    have hq_ne : q ^ d₂ ≠ 0 := (pow_pos hq0 _).ne'
    have hN_ne :
        (Fintype.card (Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    field_simp [hq_ne, hN_ne]
  let α' : ℝ := q ^ (-(d₂ : ℤ)) * (q ^ Δ * (1 + 8 * q ^ (-(Δ : ℤ))) ^ 2)
  let β' : ℝ := q ^ (-(d₂ : ℤ)) * (q ^ (Δ + 1) * (1 - 16 * q ^ (-((Δ + 1 : ℕ) : ℤ))))
  have hsep : (1 / 2 : ℝ) * q ^ (-((m + ℓ - 2 * r + 14 : ℕ) : ℤ)) ≤ β' - α' := by
    have hfactor : β' - α' = q ^ (-((m + ℓ - 2 * r + 14 : ℕ) : ℤ)) *
        (q * (1 - 16 * q ^ (-(8 : ℤ))) - (1 + 8 * q ^ (-(7 : ℤ))) ^ 2) := by
      have hexp1 : q ^ (-(d₂ : ℤ)) * q ^ Δ = q ^ (-((m + ℓ - 2 * r + 14 : ℕ) : ℤ)) := by
        rw [← zpow_natCast q Δ, ← zpow_add₀ hq0.ne']
        exact congrArg (q ^ ·) (by dsimp only [d₂, Δ]; omega)
      have hexp2 : q ^ (-(d₂ : ℤ)) * q ^ (Δ + 1) =
          q ^ (-((m + ℓ - 2 * r + 14 : ℕ) : ℤ)) * q := by
        rw [pow_succ, ← mul_assoc, hexp1]
      dsimp only [α', β']
      rw [← mul_assoc, hexp2, ← mul_assoc, hexp1]
      simp only [Δ, Nat.reduceAdd, Nat.cast_ofNat]; ring
    rw [hfactor]
    have h1 := sep_delta_seven hq2
    nlinarith [zpow_pos hq0 (-((m + ℓ - 2 * r + 14 : ℕ) : ℤ))]
  have hα_nn : 0 ≤ α' := by dsimp only [α']; positivity
  have hβ_le1 : β' ≤ 1 := by
    dsimp only [β']
    have hsub1 : 1 - 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) ≤ 1 := by
      linarith [show 0 ≤ 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) by positivity]
    have hpow : q ^ (-(d₂ : ℤ)) * q ^ (Δ + 1) ≤ 1 := by
      rw [← zpow_natCast q (Δ + 1), ← zpow_add₀ hq0.ne']
      exact zpow_le_one_of_nonpos₀ hq1.le (by dsimp only [d₂, Δ]; omega)
    nlinarith [show 0 ≤ q ^ (-(d₂ : ℤ)) * q ^ (Δ + 1) by positivity]
  have hdist := rcc_le_of_distinguisher
    (F := fun S T ↦ (intersectTotal F n m ℓ R S T).map (! ·)) hdepth (α := α') (β := β')
    (by linarith) (by linarith [zpow_pos hq0 (-((m + ℓ - 2 * r + 14 : ℕ) : ℤ))]) hβ_le1
    (fun S T hF ↦ by
      simp only [intersectTotal_apply, Option.map_some, Option.some.injEq, Bool.not_eq_false',
        decide_eq_true_eq] at hF
      rw [hexp S T]
      exact mul_le_mul_of_nonneg_left
        (expect_pow_inter_small F (r := r) (Δ := Δ) (by omega) hm hℓ S T (by omega))
        (by positivity))
    (fun S T hF ↦ by
      simp only [intersectTotal_apply, Option.map_some, Option.some.injEq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt] at hF
      rw [hexp S T]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (expect_pow_inter_large F (r := r) (Δ := Δ) (by omega) hm hℓ S T (by omega)).trans ?_
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun XY _ ↦ ?_) (by positivity)
      split_ifs
      · exact pow_le_pow_right₀ hq1.le (min_le_left _ _)
      · exact le_rfl)
  rw [rcc_neg (by linarith)] at hdist
  refine (rcc_anti ?_).trans hdist
  have hexp_eq : m + ℓ - 2 * r + 14 = m + ℓ - 2 * R + 16 := by dsimp only [r]; omega
  rw [hexp_eq, _root_.zpow_neg, zpow_natCast] at hsep
  have h1 : 1 / (16 * q ^ (m + ℓ - 2 * R + 16)) =
      (1 / 2 * (q ^ (m + ℓ - 2 * R + 16))⁻¹) / 8 := by ring
  linarith

/-- Parametric small-bias upper bound (`eq:small-bias-bound-subspace-k`, `ff-rank.tex:5856`) via
protocol `Π''` with `Δ = 7`: for `ℓ ≤ m ≤ n`, `0 < R ≤ ℓ`, `r = R - 1`, and `1 ≤ k ≤ ℓ - r`,
`R_{1/2 - 1/(16 q^k)}(INTERSECT_R^{F, n, m, ℓ}) ≤
  4 + (ℓ - r + 15 - k) * (m + ℓ - 2r + 21) * ⌈log₂ q⌉₊`. -/
private theorem rcc_intersectTotal_k_bias_le (F : Type*) [Field F] [Fintype F]
    {n m ℓ R k : ℕ} (hR : 0 < R) (hRℓ : R ≤ ℓ) (hℓm : ℓ ≤ m) (hm : m ≤ n)
    (hk1 : 1 ≤ k) (hkℓ : k ≤ ℓ - (R - 1)) :
    let r := R - 1
    rcc (1 / 2 - 1 / (16 * (Fintype.card F : ℝ) ^ k)) (intersectTotal F n m ℓ R) ≤
      4 + (ℓ - r + 15 - k) * (m + ℓ - 2 * r + 21) * Nat.clog 2 (Fintype.card F) := by
  classical
  set r := R - 1
  set Δ := 7
  set d₁ := m + ℓ - r + Δ
  set d₂ := m + ℓ - 2 * r + 3 * Δ
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hq_nat_pos : 0 < Fintype.card F ^ (k - 1) := pow_pos (Fintype.card_pos (α := F)) _
  -- Deterministic subspace choices for Bob (`U`) and Alice (`S''`).
  let chooseU (X : Matrix (Fin d₁) (Fin n) F) (Y : Matrix (Fin d₂) (Fin d₁) F)
      (T : SubspaceOfDim F n ℓ) : Submodule F (Fin d₂ → F) :=
    let T' := (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin
    if h : finrank F T' = m - r + Δ then
      (exists_subspace_between (le_top (a := T')) (d := m - r + Δ + k)
        (by omega) (by rw [finrank_top, finrank_fin_fun]; dsimp only [d₂]; omega)).choose
    else ⊥
  have hchooseU_spec (X : Matrix (Fin d₁) (Fin n) F) (Y : Matrix (Fin d₂) (Fin d₁) F)
      (T : SubspaceOfDim F n ℓ)
      (h : finrank F ((orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin) = m - r + Δ) :
      (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin ≤ chooseU X Y T ∧
      finrank F (chooseU X Y T) = m - r + Δ + k := by
    have heq : chooseU X Y T = (exists_subspace_between
        (le_top (a := (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin))
        (d := m - r + Δ + k) (by omega)
        (by rw [finrank_top, finrank_fin_fun]; dsimp only [d₂]; omega)).choose := by
      simp only [chooseU, dite_eq_left h]
    rw [heq]
    have hs := (exists_subspace_between
      (le_top (a := (orthComp (T.1.map X.mulVecLin)).map Y.mulVecLin))
      (d := m - r + Δ + k) (by omega)
      (by rw [finrank_top, finrank_fin_fun]; dsimp only [d₂]; omega)).choose_spec
    exact ⟨hs.1, hs.2.2⟩
  let chooseS'' (S' U : Submodule F (Fin d₂ → F)) : Submodule F (Fin d₂ → F) :=
    if h : finrank F S' = ℓ - r + Δ ∧ finrank F (S' ⊓ U : Submodule F (Fin d₂ → F)) ≤ k + Δ then
      (exists_subspace_between (inf_le_left (a := S') (b := U)) (d := k + Δ)
        h.2 (by omega)).choose
    else ⊥
  have hchooseS''_spec (S' U : Submodule F (Fin d₂ → F))
      (h1 : finrank F S' = ℓ - r + Δ)
      (h2 : finrank F (S' ⊓ U : Submodule F (Fin d₂ → F)) ≤ k + Δ) :
      S' ⊓ U ≤ chooseS'' S' U ∧ chooseS'' S' U ≤ S' ∧ finrank F (chooseS'' S' U) = k + Δ := by
    have h : finrank F S' = ℓ - r + Δ ∧ finrank F (S' ⊓ U : Submodule F (Fin d₂ → F)) ≤ k + Δ :=
      ⟨h1, h2⟩
    have heq : chooseS'' S' U = (exists_subspace_between (inf_le_left (a := S') (b := U))
        (d := k + Δ) h.2 (by omega)).choose := by
      simp only [chooseS'', dite_eq_left h]
    rw [heq]
    exact (exists_subspace_between (inf_le_left (a := S') (b := U)) (d := k + Δ)
      h.2 (by omega)).choose_spec
  let codimU := ℓ - r + 2 * Δ - k
  let XYType := Matrix (Fin d₁) (Fin n) F × Matrix (Fin d₂) (Fin d₁) F
  let AuxRand := Fin (Fintype.card F ^ (k - 1)) × (Fin (k + Δ) → F)
  let Ω := XYType × AuxRand
  let goodA (XY : XYType) (S : SubspaceOfDim F n m) : Bool :=
    decide (finrank F (S.1.map XY.1.mulVecLin) = m ∧
      finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin) =
        finrank F (orthComp (S.1.map XY.1.mulVecLin)))
  let goodB (XY : XYType) (T : SubspaceOfDim F n ℓ) : Bool :=
    decide (finrank F (T.1.map XY.1.mulVecLin) = ℓ ∧
      finrank F ((orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin) =
        finrank F (orthComp (T.1.map XY.1.mulVecLin)))
  -- Core Boolean predicate `P ω S T` such that outputting `if P ω S T then true else b`
  -- implements `Π''`!
  let aliceVec (XY : XYType) (c : Fin (k + Δ) → F) (U : Submodule F (Fin d₂ → F))
      (S : SubspaceOfDim F n m) : Fin d₂ → F :=
    let S' := (orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin
    let bS := subspaceToBasis (k := k + Δ) (chooseS'' S' U)
    ∑ i : Fin (k + Δ), c i • bS i
  let protOf (ωb : Ω × Bool) :
      Protocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) Bool :=
    let XY := ωb.1.1
    let idx := ωb.1.2.1
    let c := ωb.1.2.2
    let b := ωb.2
    Protocol.alice (goodA XY) (Protocol.output b)
      (Protocol.bob (goodB XY) (Protocol.output b)
        (bobSendVal
          (fun T : SubspaceOfDim F n ℓ ↦
            subspaceToBasis (k := codimU) (orthComp (chooseU XY.1 XY.2 T)))
          (fun basisUperp ↦
            let U := orthComp (Submodule.span F (Set.range basisUperp))
            Protocol.alice
              (fun S : SubspaceOfDim F n m ↦
                decide (k + Δ + 1 ≤
                  finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓ U :
                    Submodule F (Fin d₂ → F))))
              (aliceSendVal (aliceVec XY c U) fun v ↦
                Protocol.bob
                  (fun T : SubspaceOfDim F n ℓ ↦
                    decide (v ∈ (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin))
                  (Protocol.output b) (Protocol.output true))
              (Protocol.output (if idx.1 = 0 then true else b)))))
  -- Depth of `protOf ωb` is at most `4 + (codimU + 1) * d₂ * clog q`.
  have hdepth_p (ωb : Ω × Bool) :
      (protOf ωb).depth ≤ 4 + (ℓ - r + 15 - k) * d₂ * Nat.clog 2 (Fintype.card F) := by
    have hcardU : Fintype.card (Fin codimU → Fin d₂ → F) = Fintype.card F ^ (codimU * d₂) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, mul_comm]
    have hcardV : Fintype.card (Fin d₂ → F) = Fintype.card F ^ d₂ := by
      simp only [Fintype.card_fun, Fintype.card_fin]
    have hclogU := clog_pow_le (q := Fintype.card F) (k := codimU * d₂)
    have hclogV := clog_pow_le (q := Fintype.card F) (k := d₂)
    have hinner (basisUperp : Fin codimU → Fin d₂ → F) :
        (Protocol.alice
          (fun S : SubspaceOfDim F n m ↦
            decide (k + Δ + 1 ≤
              finrank F ((orthComp (S.1.map ωb.1.1.1.mulVecLin)).map ωb.1.1.2.mulVecLin ⊓
                orthComp (Submodule.span F (Set.range basisUperp)) :
                Submodule F (Fin d₂ → F))))
          (aliceSendVal (aliceVec ωb.1.1 ωb.1.2.2
              (orthComp (Submodule.span F (Set.range basisUperp)))) fun v ↦
            Protocol.bob
              (fun T : SubspaceOfDim F n ℓ ↦
                decide (v ∈ (orthComp (T.1.map ωb.1.1.1.mulVecLin)).map ωb.1.1.2.mulVecLin))
              (Protocol.output ωb.2) (Protocol.output true))
          (Protocol.output (if ωb.1.2.1.1 = 0 then true else ωb.2))).depth ≤
        2 + d₂ * Nat.clog 2 (Fintype.card F) := by
      have hv := depth_aliceSendVal_le
        (aliceVec ωb.1.1 ωb.1.2.2 (orthComp (Submodule.span F (Set.range basisUperp))))
        (fun v ↦ Protocol.bob (fun T : SubspaceOfDim F n ℓ ↦
          decide (v ∈ (orthComp (T.1.map ωb.1.1.1.mulVecLin)).map ωb.1.1.2.mulVecLin))
          (Protocol.output ωb.2) (Protocol.output true))
        (d := 1) (fun _ ↦ by simp [Protocol.depth])
      rw [hcardV] at hv
      simp only [Protocol.depth]
      omega
    have hbob := depth_bobSendVal_le
      (fun T : SubspaceOfDim F n ℓ ↦
        subspaceToBasis (k := codimU) (orthComp (chooseU ωb.1.1.1 ωb.1.1.2 T)))
      _ (d := 2 + d₂ * Nat.clog 2 (Fintype.card F)) hinner
    rw [hcardU] at hbob
    have hcod : codimU * d₂ * Nat.clog 2 (Fintype.card F) + d₂ * Nat.clog 2 (Fintype.card F) =
        (ℓ - r + 15 - k) * d₂ * Nat.clog 2 (Fintype.card F) := by
      have hsum : codimU + 1 = ℓ - r + 15 - k := by dsimp only [codimU, Δ]; omega
      calc codimU * d₂ * Nat.clog 2 (Fintype.card F) + d₂ * Nat.clog 2 (Fintype.card F)
          = (codimU + 1) * d₂ * Nat.clog 2 (Fintype.card F) := by ring
        _ = (ℓ - r + 15 - k) * d₂ * Nat.clog 2 (Fintype.card F) := by rw [hsum]
    simp only [protOf, Protocol.depth]
    omega
  -- Express `protOf (ω, b)` as `if P ω S T then true else b`.
  let P (ω : Ω) (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) : Bool :=
    let XY := ω.1
    let idx := ω.2.1
    let c := ω.2.2
    let S' := (orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin
    let T' := (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin
    let U := orthComp (Submodule.span F (Set.range
      (subspaceToBasis (k := codimU) (orthComp (chooseU XY.1 XY.2 T)))))
    if goodA XY S && goodB XY T then
      if k + Δ + 1 ≤ finrank F (S' ⊓ U : Submodule F (Fin d₂ → F)) then
        decide (idx.1 = 0)
      else
        decide (aliceVec XY c U S ∈ T')
    else false
  have hrun (ω : Ω) (b : Bool) (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
      (protOf (ω, b)).run S T = if P ω S T then true else b := by
    dsimp only [protOf, P]
    rw [Protocol.run_alice]
    by_cases hA : goodA ω.1 S = true
    · simp only [hA, Bool.cond_true, Bool.true_and, Protocol.run_bob]
      by_cases hB : goodB ω.1 T = true
      · simp only [hB, Bool.cond_true, ↓reduceIte, run_bobSendVal, Protocol.run_alice]
        by_cases hbig :
            k + Δ + 1 ≤
              finrank F ((orthComp (S.1.map ω.1.1.mulVecLin)).map ω.1.2.mulVecLin ⊓
                orthComp (Submodule.span F (Set.range
                  (subspaceToBasis (k := codimU) (orthComp (chooseU ω.1.1 ω.1.2 T))))) :
                Submodule F (Fin d₂ → F))
        · simp only [hbig, decide_true, Bool.cond_true, ↓reduceIte, Protocol.run_output]
          by_cases h0 : ω.2.1.1 = 0 <;> simp [h0]
        · simp only [hbig, decide_false, Bool.cond_false, ↓reduceIte, run_aliceSendVal,
            Protocol.run_bob, Protocol.run_output]
          by_cases hv :
              aliceVec ω.1 ω.2.2
                (orthComp (Submodule.span F (Set.range
                  (subspaceToBasis (k := codimU) (orthComp (chooseU ω.1.1 ω.1.2 T)))))) S ∈
                (orthComp (T.1.map ω.1.1.mulVecLin)).map ω.1.2.mulVecLin <;> simp [hv]
      · have hBf : goodB ω.1 T = false := Bool.eq_false_iff.mpr hB
        simp only [hBf, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Protocol.run_output]
    · have hAf : goodA ω.1 S = false := Bool.eq_false_iff.mpr hA
      simp only [hAf, Bool.cond_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Protocol.run_output]
  -- Pointwise bounds on `Pr_{AuxRand}[P (XY, aux) S T = true]` for each fixed `XY`
  -- (`eq:ZPi-lower` and `eq:ZPi-upper`, `ff-rank.tex:5786-5787`).
  have hper_XY (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) (XY : XYType) :
      (if subspacePreservesGood F S T XY.1 XY.2 then
        q ^ (-((k + Δ : ℕ) : ℤ)) *
          q ^ min (finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
            (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
            Submodule F (Fin d₂ → F))) (Δ + 1)
      else 0) ≤
        (#{a : AuxRand | P (XY, a) S T = true} : ℝ) / (Fintype.card AuxRand : ℝ) ∧
      (#{a : AuxRand | P (XY, a) S T = true} : ℝ) / (Fintype.card AuxRand : ℝ) ≤
        (if subspacePreservesGood F S T XY.1 XY.2 then
          q ^ (-((k + Δ : ℕ) : ℤ)) *
            q ^ finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
              (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
              Submodule F (Fin d₂ → F))
        else 0) := by
    have hcardA : (Fintype.card AuxRand : ℝ) = q ^ (k - 1) * q ^ (k + Δ) := by
      simp only [AuxRand, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Nat.cast_mul,
        Nat.cast_pow, q]
    by_cases hgood : subspacePreservesGood F S T XY.1 XY.2
    · simp only [hgood, ↓reduceIte]
      have hgA : goodA XY S = true := decide_eq_true ⟨hgood.1, hgood.2.2.1⟩
      have hgB : goodB XY T = true := decide_eq_true ⟨hgood.2.1, hgood.2.2.2⟩
      set S' := (orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin
      set T' := (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin
      have ⟨hS'dim, hT'dim, _⟩ := subspacePreservesGood_dims F (by omega) S T hgood
      have ⟨hTU, hUdim⟩ := hchooseU_spec XY.1 XY.2 T hT'dim
      have hUperp_dim : finrank F (orthComp (chooseU XY.1 XY.2 T)) = codimU := by
        rw [finrank_orthComp, hUdim]; dsimp only [d₂, codimU, Δ]; omega
      have hU_eq : orthComp (Submodule.span F (Set.range
          (subspaceToBasis (k := codimU) (orthComp (chooseU XY.1 XY.2 T))))) =
          chooseU XY.1 XY.2 T := by
        rw [span_subspaceToBasis hUperp_dim, orthComp_orthComp]
      set U := chooseU XY.1 XY.2 T
      have hmask : finrank F (S' ⊓ U : Submodule F (Fin d₂ → F)) -
          finrank F (S' ⊓ T' : Submodule F (Fin d₂ → F)) ≤ k := by
        have hrel := finrank_inf_sub_le (B := S') hTU
        rw [inf_comm U S', inf_comm T' S', hUdim, hT'dim] at hrel
        omega
      by_cases hbig : k + Δ + 1 ≤ finrank F (S' ⊓ U : Submodule F (Fin d₂ → F))
      · -- Case 1: `dim(S' ∩ U) ≥ k + Δ + 1`, so `dim(S' ∩ T') ≥ Δ + 1`,
        -- output has prob `q^{-(k-1)}`.
        have hST_ge : Δ + 1 ≤ finrank F (S' ⊓ T' : Submodule F (Fin d₂ → F)) := by omega
        have hcount : (#{a : AuxRand | P (XY, a) S T = true} : ℝ) / (Fintype.card AuxRand : ℝ) =
            q ^ (-((k - 1 : ℕ) : ℤ)) := by
          have hnat : #{a : AuxRand | P (XY, a) S T = true} = Fintype.card F ^ (k + Δ) := by
            have heq : Finset.univ.filter (fun a : AuxRand ↦ P (XY, a) S T = true) =
                ({⟨0, hq_nat_pos⟩} : Finset (Fin (Fintype.card F ^ (k - 1)))) ×ˢ Finset.univ := by
              ext ⟨idx, c⟩
              have hPval : P (XY, (idx, c)) S T = decide (idx.1 = 0) := by
                dsimp only [P]
                rw [hgA, hgB, Bool.and_self]
                change (if true = true then
                  if k + Δ + 1 ≤ finrank F (S' ⊓ orthComp (Submodule.span F (Set.range
                      (subspaceToBasis (k := codimU) (orthComp U)))) :
                      Submodule F (Fin d₂ → F)) then
                    decide (idx.1 = 0)
                  else decide (aliceVec XY c (orthComp (Submodule.span F (Set.range
                      (subspaceToBasis (k := codimU) (orthComp U))))) S ∈ T')
                else false) = _
                rw [hU_eq]
                simp only [↓reduceIte, hbig]
              rw [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
              simp only [hPval, decide_eq_true_eq, Fin.ext_iff, Finset.mem_univ, true_and, and_true]
            rw [heq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
              Fintype.card_fun, Fintype.card_fin]
          rw [hnat, hcardA, Nat.cast_pow, _root_.zpow_neg, zpow_natCast]
          have h1 : q ^ (k + Δ) ≠ 0 := (pow_pos hq0 _).ne'
          have h2 : q ^ (k - 1) ≠ 0 := (pow_pos hq0 _).ne'
          dsimp only [q] at h1 h2 ⊢
          field_simp [h1, h2]
        rw [hcount, min_eq_right hST_ge]
        have heq_lo : q ^ (-((k + Δ : ℕ) : ℤ)) * q ^ (Δ + 1) = q ^ (-((k - 1 : ℕ) : ℤ)) := by
          rw [← zpow_natCast q (Δ + 1), ← zpow_add₀ hq0.ne']
          congr 1; omega
        refine ⟨heq_lo.le, ?_⟩
        rw [← heq_lo]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le hST_ge) (by positivity)
      · -- Case 2: `dim(S' ∩ U) ≤ k + Δ`, random `v ∈ S''` hits `T'`
        -- with prob `q^{dim(S' ∩ T') - (k + Δ)}`.
        push Not at hbig
        have hle_kΔ : finrank F (S' ⊓ U : Submodule F (Fin d₂ → F)) ≤ k + Δ := by omega
        have ⟨hS''_lo, hS''_hi, hS''_dim⟩ := hchooseS''_spec S' U hS'dim hle_kΔ
        have hS''_inter : chooseS'' S' U ⊓ T' = S' ⊓ T' := by
          apply le_antisymm (inf_le_inf_right T' hS''_hi)
          exact le_inf ((inf_le_inf_left S' hTU).trans hS''_lo) inf_le_right
        have hcount : (#{a : AuxRand | P (XY, a) S T = true} : ℝ) / (Fintype.card AuxRand : ℝ) =
            q ^ (-((k + Δ : ℕ) : ℤ)) *
              q ^ finrank F (S' ⊓ T' : Submodule F (Fin d₂ → F)) := by
          let b := Module.finBasisOfFinrankEq F (chooseS'' S' U) hS''_dim
          have hlin (c : Fin (k + Δ) → F) :
              aliceVec XY c U S = (b.equivFun.symm c).1 := by
            change ∑ i : Fin (k + Δ), c i • subspaceToBasis (k := k + Δ) (chooseS'' S' U) i =
              (b.equivFun.symm c).1
            simp_rw [subspaceToBasis_apply_of_finrank_eq hS''_dim]
            change ∑ i : Fin (k + Δ), c i • (b i).1 = (b.equivFun.symm c).1
            rw [Basis.equivFun_symm_apply]
            have hcoe := map_sum (chooseS'' S' U).subtype (fun i : Fin (k + Δ) ↦ c i • b i)
              Finset.univ
            exact hcoe.symm
          have hcard_c :
              #{c : Fin (k + Δ) → F | aliceVec XY c U S ∈ T'} =
              Fintype.card F ^ finrank F (S' ⊓ T' : Submodule F (Fin d₂ → F)) := by
            let e_sub : {c : Fin (k + Δ) → F // aliceVec XY c U S ∈ T'} ≃
                ↥(chooseS'' S' U ⊓ T') :=
              { toFun := fun c ↦ ⟨(b.equivFun.symm c.1).1, (b.equivFun.symm c.1).2,
                  by rw [← hlin]; exact c.2⟩
                invFun := fun v ↦ ⟨b.equivFun ⟨v.1, v.2.1⟩, by
                  rw [hlin, b.equivFun.symm_apply_apply]; exact v.2.2⟩
                left_inv := fun c ↦ Subtype.ext (by exact b.equivFun.apply_symm_apply c.1)
                right_inv := fun v ↦ Subtype.ext (by
                  change (b.equivFun.symm (b.equivFun ⟨v.1, v.2.1⟩)).1 = v.1
                  rw [b.equivFun.symm_apply_apply]) }
            have h1 : #{c : Fin (k + Δ) → F | aliceVec XY c U S ∈ T'} =
                Fintype.card ↥(chooseS'' S' U ⊓ T') := by
              rw [← Fintype.card_subtype, Fintype.card_congr e_sub]
            rw [h1, hS''_inter]
            let e2 : ↥(S' ⊓ T') ≃ₗ[F]
                (Fin (finrank F (S' ⊓ T' : Submodule F (Fin d₂ → F))) → F) :=
              (Module.finBasis F ↥(S' ⊓ T')).equivFun
            rw [Fintype.card_congr e2.toEquiv, Fintype.card_fun, Fintype.card_fin]
          have hnat : #{a : AuxRand | P (XY, a) S T = true} =
              Fintype.card F ^ (k - 1) *
                Fintype.card F ^ finrank F (S' ⊓ T' : Submodule F (Fin d₂ → F)) := by
            have heq : Finset.univ.filter (fun a : AuxRand ↦ P (XY, a) S T = true) =
                (Finset.univ : Finset (Fin (Fintype.card F ^ (k - 1)))) ×ˢ
                (Finset.univ.filter fun c : Fin (k + Δ) → F ↦ aliceVec XY c U S ∈ T') := by
              ext ⟨idx, c⟩
              have hPval : P (XY, (idx, c)) S T = decide (aliceVec XY c U S ∈ T') := by
                dsimp only [P]
                rw [hgA, hgB, Bool.and_self]
                change (if true = true then
                  if k + Δ + 1 ≤ finrank F (S' ⊓ orthComp (Submodule.span F (Set.range
                      (subspaceToBasis (k := codimU) (orthComp U)))) :
                      Submodule F (Fin d₂ → F)) then
                    decide (idx.1 = 0)
                  else decide (aliceVec XY c (orthComp (Submodule.span F (Set.range
                      (subspaceToBasis (k := codimU) (orthComp U))))) S ∈ T')
                else false) = _
                rw [hU_eq]
                have hnot : ¬(k + Δ + 1 ≤ finrank F (S' ⊓ U : Submodule F (Fin d₂ → F))) := by omega
                simp only [↓reduceIte, hnot]
              rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
              simp only [hPval, decide_eq_true_eq, Finset.mem_univ, true_and]
            rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin, hcard_c]
          rw [hnat, hcardA, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, _root_.zpow_neg, zpow_natCast]
          have h1 : q ^ (k - 1) ≠ 0 := (pow_pos hq0 _).ne'
          have h2 : q ^ (k + Δ) ≠ 0 := (pow_pos hq0 _).ne'
          dsimp only [q] at h1 h2 ⊢
          field_simp [h1, h2]
        rw [hcount]
        exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1.le (min_le_left _ _))
          (by positivity), le_rfl⟩
    · simp only [hgood, ↓reduceIte]
      have h0 : #{a : AuxRand | P (XY, a) S T = true} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _
        have hgb : (goodA XY S && goodB XY T) = false := by
          cases h1 : goodA XY S <;> cases h2 : goodB XY T
          · rfl
          · rfl
          · rfl
          · exfalso
            have ⟨ha1, ha3⟩ := of_decide_eq_true h1
            have ⟨hb2, hb4⟩ := of_decide_eq_true h2
            exact hgood ⟨ha1, hb2, ha3, hb4⟩
        simp [P, hgb]
      simp [h0]
  -- Average over `XY` and apply `lem:low-bias-expectation` and `prop:shift-probab`.
  let μ : PublicCoin (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) Bool :=
    (PMF.uniformOfFintype (Ω × Bool)).map protOf
  have hdepth : μ.depth ≤ 4 + (ℓ - r + 15 - k) * d₂ * Nat.clog 2 (Fintype.card F) := by
    refine PublicCoin.depth_le_iff.mpr fun p hp ↦ ?_
    obtain ⟨ωb, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact_mod_cast hdepth_p ωb
  have hexp_eq (S : SubspaceOfDim F n m) (T : SubspaceOfDim F n ℓ) :
      expectedSign μ S T =
      (∑ XY : XYType, (#{a : AuxRand | P (XY, a) S T = true} : ℝ) / (Fintype.card AuxRand : ℝ)) /
        (Fintype.card XYType : ℝ) := by
    rw [expectedSign_if_else_coin P protOf hrun S T]
    have hnum : (#{ω : Ω | P ω S T = true} : ℝ) =
        ∑ XY : XYType, (#{a : AuxRand | P (XY, a) S T = true} : ℝ) := by
      have hnat : #{ω : Ω | P ω S T = true} =
          ∑ XY : XYType, #{a : AuxRand | P (XY, a) S T = true} := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun XY _ ↦ (Finset.card_filter _ _).symm
      exact_mod_cast hnat
    rw [hnum, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]
  let α'' : ℝ := q ^ (-(k : ℤ)) * (1 + 8 * q ^ (-(Δ : ℤ))) ^ 2
  let β'' : ℝ := q ^ (-(k : ℤ)) * (q * (1 - 16 * q ^ (-((Δ + 1 : ℕ) : ℤ))))
  have hsep : (1 / 2 : ℝ) * q ^ (-(k : ℤ)) ≤ β'' - α'' := by
    have hfac : β'' - α'' = q ^ (-(k : ℤ)) *
        (q * (1 - 16 * q ^ (-(8 : ℤ))) - (1 + 8 * q ^ (-(7 : ℤ))) ^ 2) := by
      simp only [α'', β'', Δ, Nat.reduceAdd, Nat.cast_ofNat]; ring
    rw [hfac]
    have h1 := sep_delta_seven hq2
    nlinarith [zpow_pos hq0 (-(k : ℤ))]
  have hα''_nn : 0 ≤ α'' := by dsimp only [α'']; positivity
  have hβ_le1 : β'' ≤ 1 := by
    dsimp only [β'']
    have hsub1 : 1 - 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) ≤ 1 := by
      linarith [show 0 ≤ 16 * q ^ (-((Δ + 1 : ℕ) : ℤ)) by positivity]
    have hpow : q ^ (-(k : ℤ)) * q ≤ 1 := by
      rw [← zpow_add_one₀ hq0.ne']
      exact zpow_le_one_of_nonpos₀ hq1.le (by omega)
    rw [← mul_assoc]
    nlinarith [show 0 ≤ q ^ (-(k : ℤ)) * q by positivity]
  have hdist := rcc_le_of_distinguisher
    (F := fun S T ↦ (intersectTotal F n m ℓ R S T).map (! ·)) hdepth (α := α'') (β := β'')
    (by linarith) (by linarith [zpow_pos hq0 (-(k : ℤ))]) hβ_le1
    (fun S T hF ↦ by
      simp only [intersectTotal_apply, Option.map_some, Option.some.injEq, Bool.not_eq_false',
        decide_eq_true_eq] at hF
      rw [hexp_eq S T]
      have h1 :
          (∑ XY : XYType, (#{a : AuxRand | P (XY, a) S T = true} : ℝ) /
            (Fintype.card AuxRand : ℝ)) / (Fintype.card XYType : ℝ) ≤
          q ^ (-((k + Δ : ℕ) : ℤ)) *
          ((∑ XY : XYType, if subspacePreservesGood F S T XY.1 XY.2 then
              q ^ finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
                (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
                Submodule F (Fin d₂ → F))
            else 0) / (Fintype.card XYType : ℝ)) := by
        rw [← mul_div_assoc, Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun XY _ ↦ ?_) (by positivity)
        have := (hper_XY S T XY).2
        split_ifs at this ⊢ <;> linarith
      refine h1.trans ?_
      have h2 := mul_le_mul_of_nonneg_left
        (expect_pow_inter_small F (r := r) (Δ := Δ) (by omega) hm (by omega) S T (by omega))
        (a := q ^ (-((k + Δ : ℕ) : ℤ))) (by positivity)
      refine h2.trans_eq ?_
      dsimp only [α'']
      rw [← mul_assoc, ← zpow_natCast q Δ, ← zpow_add₀ hq0.ne']
      congr 2; omega)
    (fun S T hF ↦ by
      simp only [intersectTotal_apply, Option.map_some, Option.some.injEq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt] at hF
      rw [hexp_eq S T]
      have h1 :
          q ^ (-((k + Δ : ℕ) : ℤ)) *
          ((∑ XY : XYType, if subspacePreservesGood F S T XY.1 XY.2 then
              q ^ min (finrank F ((orthComp (S.1.map XY.1.mulVecLin)).map XY.2.mulVecLin ⊓
                (orthComp (T.1.map XY.1.mulVecLin)).map XY.2.mulVecLin :
                Submodule F (Fin d₂ → F))) (Δ + 1)
            else 0) / (Fintype.card XYType : ℝ)) ≤
          (∑ XY : XYType, (#{a : AuxRand | P (XY, a) S T = true} : ℝ) /
            (Fintype.card AuxRand : ℝ)) / (Fintype.card XYType : ℝ) := by
        rw [← mul_div_assoc, Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun XY _ ↦ ?_) (by positivity)
        have := (hper_XY S T XY).1
        split_ifs at this ⊢ <;> linarith
      refine le_trans ?_ h1
      have h2 := mul_le_mul_of_nonneg_left
        (expect_pow_inter_large F (r := r) (Δ := Δ) (by omega) hm (by omega) S T (by omega))
        (a := q ^ (-((k + Δ : ℕ) : ℤ))) (by positivity)
      refine le_trans (le_of_eq ?_) h2
      dsimp only [β'']
      rw [← mul_assoc (q ^ (-((k + Δ : ℕ) : ℤ))), ← zpow_natCast q (Δ + 1),
        ← zpow_add₀ hq0.ne', ← mul_assoc (q ^ (-(k : ℤ))), ← zpow_add_one₀ hq0.ne']
      dsimp only [q]
      congr 2; omega)
  rw [rcc_neg (by linarith)] at hdist
  refine (rcc_anti ?_).trans hdist
  rw [_root_.zpow_neg, zpow_natCast] at hsep
  have h1 : 1 / (16 * q ^ k) = (1 / 2 * (q ^ k)⁻¹) / 8 := by ring
  linarith

/-- Case 1 of `rcc_intersectTotal_large_error`: `γ ≥ q^{-5}`. -/
private theorem rcc_intersectTotal_large_error_case1 (F : Type*) [Field F] [Fintype F]
    {n m' ℓ' R : ℕ} {γ Cs : ℝ} (hCs : 0 < Cs)
    (hγ_hi : γ ≤ 1 / 3) (hγ_big : (Fintype.card F : ℝ) ^ (-(5 : ℤ)) ≤ γ)
    (h13 : rcc (1 / 3) (intersectTotal F n m' ℓ' R) ≤
      Nat.ceil (Cs *
        ((m' - R + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) *
        ((ℓ' - R + Nat.ceil (Real.logb (Fintype.card F : ℝ) (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) *
        Real.logb 2 (Fintype.card F))) :
    let q : ℝ := (Fintype.card F : ℝ)
    rcc ((1 - γ) / 2) (intersectTotal F n m' ℓ' R) ≤
      Nat.ceil (max (400 * Cs) 50000 *
        (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) *
        Real.logb 2 q) := by
  intro q
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq2R : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_big
  have hL_ge1 (d : ℕ) : (1 : ℝ) ≤ Real.logb q (Nat.ceil (γ * q ^ d) : ℝ) + 1 := by
    have hc : (1 : ℝ) ≤ (Nat.ceil (γ * q ^ d) : ℝ) := by
      exact_mod_cast Nat.ceil_pos.mpr (mul_pos hγ_pos (pow_pos hq0 d))
    linarith [Real.logb_nonneg hq1 hc]
  have hε_le : (1 / 3 : ℝ) ≤ (1 - γ) / 2 := by linarith
  refine ((rcc_anti hε_le).trans h13).trans ?_
  have hL3 : Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) ≤ 2 := by
    have h3 : (3 : ℝ) ≤ q ^ (2 : ℕ) := by nlinarith
    have hlog : Real.logb q (1 / (1 / 3 : ℝ)) ≤ 2 := by
      rw [show (1 : ℝ) / (1 / 3) = 3 by norm_num]
      calc Real.logb q 3 ≤ Real.logb q (q ^ (2 : ℕ)) :=
            Real.logb_le_logb_of_le hq1 (by norm_num) h3
        _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one hq1]; norm_num
    exact Nat.ceil_le.mpr (by push_cast; linarith)
  have hfac (d : ℕ) :
      ((d + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) ≤
      8 * (Real.logb q (Nat.ceil (γ * q ^ d) : ℝ) + 1) := by
    by_cases hd : d ≤ 6
    · have h1 : ((d + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) ≤ 8 := by
        exact_mod_cast (show d + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) ≤ 8 by omega)
      linarith [hL_ge1 d]
    · have h5 : (1 : ℝ) ≤ γ * q ^ (5 : ℕ) := by
        have h1 : q ^ (-(5 : ℤ)) * q ^ (5 : ℕ) ≤ γ * q ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right hγ_big (pow_pos hq0 5).le
        have hinv : q ^ (-(5 : ℤ)) * q ^ (5 : ℕ) = 1 := by
          rw [show (-(5 : ℤ)) = -((5 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast,
            inv_mul_cancel₀ (pow_pos hq0 5).ne']
        linarith
      have hpow : q ^ ((d - 5 : ℕ) : ℝ) ≤ (Nat.ceil (γ * q ^ d) : ℝ) := by
        refine le_trans ?_ (Nat.le_ceil _)
        rw [Real.rpow_natCast]
        calc q ^ (d - 5) = q ^ (d - 5) * 1 := (mul_one _).symm
          _ ≤ q ^ (d - 5) * (γ * q ^ (5 : ℕ)) := mul_le_mul_of_nonneg_left h5 (pow_pos hq0 _).le
          _ = γ * (q ^ (d - 5) * q ^ (5 : ℕ)) := by ring
          _ = γ * q ^ d := by rw [← pow_add, show d - 5 + 5 = d by omega]
      have hlog_ge : ((d - 5 : ℕ) : ℝ) ≤ Real.logb q (Nat.ceil (γ * q ^ d) : ℝ) := by
        calc ((d - 5 : ℕ) : ℝ) = Real.logb q (q ^ ((d - 5 : ℕ) : ℝ)) :=
              (Real.logb_rpow hq0 hq1.ne').symm
          _ ≤ Real.logb q (Nat.ceil (γ * q ^ d) : ℝ) :=
              Real.logb_le_logb_of_le hq1 (by positivity) hpow
      have hd_cast : ((d - 5 : ℕ) : ℝ) = (d : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
      have hsum_le : ((d + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) ≤ (d : ℝ) + 2 := by
        have : d + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) ≤ d + 2 := by omega
        exact_mod_cast this
      have hd7 : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 7 ≤ d by omega)
      linarith
  have hprod := mul_le_mul (hfac (m' - R)) (hfac (ℓ' - R))
    (Nat.cast_nonneg _) (by linarith [hL_ge1 (m' - R)])
  have hlog2_nn : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1.le
  have hC_ge : 64 * Cs ≤ max (400 * Cs) 50000 := by linarith [le_max_left (400 * Cs) 50000]
  have hLprod_nn : 0 ≤ (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
      (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) * Real.logb 2 q :=
    mul_nonneg (mul_nonneg (by linarith [hL_ge1 (m' - R)]) (by linarith [hL_ge1 (ℓ' - R)]))
      hlog2_nn
  refine Nat.cast_le.mpr (Nat.ceil_mono ?_)
  calc Cs * ((m' - R + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) *
        ((ℓ' - R + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) * Real.logb 2 q
      = Cs * (((m' - R + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ) *
          ((ℓ' - R + Nat.ceil (Real.logb q (1 / (1 / 3 : ℝ))) : ℕ) : ℝ)) * Real.logb 2 q := by
        ring
    _ ≤ Cs * (8 * (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
          (8 * (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1))) * Real.logb 2 q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hCs.le) hlog2_nn
    _ = (64 * Cs) * ((Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) * Real.logb 2 q) := by ring
    _ ≤ max (400 * Cs) 50000 * ((Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) * Real.logb 2 q) :=
        mul_le_mul_of_nonneg_right hC_ge hLprod_nn
    _ = _ := by ring

/-- Case 2 of `rcc_intersectTotal_large_error`: `γ < q^{-5}`. -/
private theorem rcc_intersectTotal_large_error_case2 (F : Type*) [Field F] [Fintype F]
    {n m' ℓ' R : ℕ} {γ Cs : ℝ} (hR : 0 < R) (hRℓ : R ≤ ℓ') (hℓm : ℓ' ≤ m') (hm' : m' ≤ n)
    (hγ_lo' : (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m' + ℓ' - 2 * R : ℕ) : ℝ) / 3)) ≤ γ)
    (hγ_small : γ < (Fintype.card F : ℝ) ^ (-(5 : ℤ))) :
    let q : ℝ := (Fintype.card F : ℝ)
    rcc ((1 - γ) / 2) (intersectTotal F n m' ℓ' R) ≤
      Nat.ceil (max (400 * Cs) 50000 *
        (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) *
        Real.logb 2 q) := by
  intro q
  have hq2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq2R : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq2
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo'
  have hlog2 : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq2R
  have hL_ge1 (d : ℕ) : (1 : ℝ) ≤ Real.logb q (Nat.ceil (γ * q ^ d) : ℝ) + 1 := by
    have hc : (1 : ℝ) ≤ (Nat.ceil (γ * q ^ d) : ℝ) := by
      exact_mod_cast Nat.ceil_pos.mpr (mul_pos hγ_pos (pow_pos hq0 d))
    linarith [Real.logb_nonneg hq1 hc]
  set r := R - 1
  have hlog_gt5 : 5 < Real.logb q (1 / γ) := by
    have h1 : q ^ (5 : ℕ) < 1 / γ := by
      rw [lt_div_iff₀ hγ_pos]
      have hlt : γ * q ^ (5 : ℕ) < q ^ (-(5 : ℤ)) * q ^ (5 : ℕ) :=
        mul_lt_mul_of_pos_right hγ_small (pow_pos hq0 5)
      have hinv : q ^ (-(5 : ℤ)) * q ^ (5 : ℕ) = 1 := by
        rw [show (-(5 : ℤ)) = -((5 : ℕ) : ℤ) by rfl, _root_.zpow_neg, zpow_natCast,
          inv_mul_cancel₀ (pow_pos hq0 5).ne']
      linarith
    calc (5 : ℝ) = Real.logb q (q ^ (5 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one hq1]; norm_num
      _ < Real.logb q (1 / γ) := Real.logb_lt_logb hq1 (by positivity) h1
  set k := min (Nat.floor (Real.logb q (1 / γ)) - 4) (ℓ' - r)
  have hfl_ge5 : 5 ≤ Nat.floor (Real.logb q (1 / γ)) :=
    Nat.le_floor (by exact_mod_cast (by linarith : (5 : ℝ) ≤ Real.logb q (1 / γ)))
  have hk1 : 1 ≤ k := by dsimp only [k, r]; omega
  have hkℓ : k ≤ ℓ' - r := min_le_right _ _
  have h16_le : γ ≤ 1 / (8 * q ^ k) := by
    have hk4 : k + 4 ≤ Nat.floor (Real.logb q (1 / γ)) := by dsimp only [k]; omega
    have hq4 : (8 : ℝ) ≤ q ^ (4 : ℕ) := by
      have : (2 : ℝ) ^ (4 : ℕ) ≤ q ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hq2R 4
      norm_num at this; linarith
    have hpow : q ^ (k + 4) ≤ 1 / γ := by
      have hle : ((k + 4 : ℕ) : ℝ) ≤ Real.logb q (1 / γ) :=
        (Nat.cast_le.mpr hk4).trans (Nat.floor_le (by linarith))
      calc q ^ (k + 4) = q ^ ((k + 4 : ℕ) : ℝ) := (Real.rpow_natCast q _).symm
        _ ≤ q ^ Real.logb q (1 / γ) := Real.rpow_le_rpow_of_exponent_le hq1.le hle
        _ = 1 / γ := Real.rpow_logb hq0 hq1.ne' (by positivity)
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hγ_pos, pow_add] at hpow
    nlinarith [pow_pos hq0 k]
  have hε_le : 1 / 2 - 1 / (16 * q ^ k) ≤ (1 - γ) / 2 := by
    have h816 : 1 / (8 * q ^ k) = 2 * (1 / (16 * q ^ k)) := by ring
    linarith
  have hk_bd := (rcc_anti hε_le).trans
    (rcc_intersectTotal_k_bias_le F hR hRℓ hℓm hm' hk1 hkℓ)
  refine hk_bd.trans ?_
  have hclog := clog_two_le_two_mul_logb hq2
  have hm_fac : ((m' - R + 1 : ℕ) : ℝ) ≤
      9 * (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) := by
    by_cases hm8 : m' - R ≤ 8
    · have h1 : ((m' - R + 1 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast (show m' - R + 1 ≤ 9 by omega)
      linarith [hL_ge1 (m' - R)]
    · have hγ_m : (1 / 3 : ℝ) * q ^ (-(((2 * (m' - R) : ℕ) : ℝ) / 3)) ≤ γ := by
        refine le_trans ?_ hγ_lo'
        refine mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by norm_num)
        have hle : m' + ℓ' - 2 * R ≤ 2 * (m' - R) := by omega
        have hleR : ((m' + ℓ' - 2 * R : ℕ) : ℝ) ≤ ((2 * (m' - R) : ℕ) : ℝ) := by exact_mod_cast hle
        linarith
      have hpow_ge : q ^ (((m' - R : ℕ) : ℝ) / 3 - 2) ≤ (Nat.ceil (γ * q ^ (m' - R)) : ℝ) := by
        refine le_trans ?_ (Nat.le_ceil _)
        have h3 : (3 : ℝ) ≤ q ^ (2 : ℕ) := by nlinarith
        have h3inv : q ^ (-(2 : ℝ)) ≤ 1 / 3 := by
          rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq0.le,
            Real.rpow_natCast, one_div]
          exact inv_anti₀ (by norm_num) h3
        calc q ^ (((m' - R : ℕ) : ℝ) / 3 - 2)
            = q ^ (-(2 : ℝ)) * q ^ (-(((2 * (m' - R) : ℕ) : ℝ) / 3)) *
                q ^ ((m' - R : ℕ) : ℝ) := by
              rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; congr 1; push_cast; ring
          _ ≤ ((1 / 3 : ℝ) * q ^ (-(((2 * (m' - R) : ℕ) : ℝ) / 3))) *
                q ^ ((m' - R : ℕ) : ℝ) := by gcongr
          _ ≤ γ * q ^ ((m' - R : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hγ_m (Real.rpow_pos_of_pos hq0 _).le
          _ = γ * q ^ (m' - R) := by rw [Real.rpow_natCast]
      have hlog_ge : ((m' - R : ℕ) : ℝ) / 3 - 2 ≤
          Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) := by
        calc ((m' - R : ℕ) : ℝ) / 3 - 2 = Real.logb q (q ^ (((m' - R : ℕ) : ℝ) / 3 - 2)) :=
              (Real.logb_rpow hq0 hq1.ne').symm
          _ ≤ Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) :=
              Real.logb_le_logb_of_le hq1 (by positivity) hpow_ge
      have hm9 : (9 : ℝ) ≤ ((m' - R : ℕ) : ℝ) := by exact_mod_cast (show 9 ≤ m' - R by omega)
      push_cast; linarith
  have hℓ_fac : ((ℓ' - r + 15 - k : ℕ) : ℝ) ≤
      22 * (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) := by
    by_cases hkeq : k = ℓ' - r
    · have h1 : ℓ' - r + 15 - k = 15 := by omega
      rw [h1]; norm_num; linarith [hL_ge1 (ℓ' - R)]
    · have hk_val : k = Nat.floor (Real.logb q (1 / γ)) - 4 := by dsimp only [k] at hkeq ⊢; omega
      have hlt_fl : Real.logb q (1 / γ) < (Nat.floor (Real.logb q (1 / γ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hlog_ceil :
          ((ℓ' - R : ℕ) : ℝ) - Real.logb q (1 / γ) ≤
            Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) := by
        have h1 : Real.logb q (γ * q ^ (ℓ' - R)) = ((ℓ' - R : ℕ) : ℝ) - Real.logb q (1 / γ) := by
          rw [Real.logb_mul hγ_pos.ne' (pow_pos hq0 _).ne', Real.logb_pow,
            Real.logb_self_eq_one hq1, mul_one, one_div, Real.logb_inv]; ring
        rw [← h1]
        exact Real.logb_le_logb_of_le hq1 (mul_pos hγ_pos (pow_pos hq0 _)) (Nat.le_ceil _)
      have hnat_le : ℓ' - r + 15 - k ≤ (ℓ' - R) + 21 - Nat.floor (Real.logb q (1 / γ)) := by
        dsimp only [r] at *; omega
      have hfl_le : Nat.floor (Real.logb q (1 / γ)) ≤ (ℓ' - R) + 21 := by
        have : k ≤ ℓ' - r := hkℓ; dsimp only [r] at *; omega
      have hR' : ((ℓ' - r + 15 - k : ℕ) : ℝ) ≤
          ((ℓ' - R : ℕ) : ℝ) + 21 - (Nat.floor (Real.logb q (1 / γ)) : ℝ) := by
        have h1 : ((ℓ' - r + 15 - k : ℕ) : ℝ) ≤
            (((ℓ' - R) + 21 - Nat.floor (Real.logb q (1 / γ)) : ℕ) : ℝ) := by
          exact_mod_cast hnat_le
        rw [Nat.cast_sub hfl_le, Nat.cast_add] at h1
        simpa using h1
      have hLnn : 0 ≤ Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) := by linarith [hL_ge1 (ℓ' - R)]
      linarith
  have hd2_le : ((m' + ℓ' - 2 * r + 21 : ℕ) : ℝ) ≤ 25 * ((m' - R + 1 : ℕ) : ℝ) := by
    have : m' + ℓ' - 2 * r + 21 ≤ 25 * (m' - R + 1) := by dsimp only [r]; omega
    exact_mod_cast this
  have hprod1 : ((ℓ' - r + 15 - k : ℕ) : ℝ) * ((m' + ℓ' - 2 * r + 21 : ℕ) : ℝ) ≤
      (22 * (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1)) *
      (225 * (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1)) :=
    mul_le_mul hℓ_fac (hd2_le.trans (by linarith)) (Nat.cast_nonneg _)
      (by linarith [hL_ge1 (ℓ' - R)])
  have hprod2 := mul_le_mul hprod1 hclog (Nat.cast_nonneg _)
    (mul_nonneg (by linarith [hL_ge1 (ℓ' - R)]) (by linarith [hL_ge1 (m' - R)]))
  have hLprod : (1 : ℝ) ≤ (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
      (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) * Real.logb 2 q := by
    have h12 : (1 : ℝ) ≤ (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (hL_ge1 (m' - R)) (hL_ge1 (ℓ' - R))
    exact one_le_mul_of_one_le_of_one_le h12 hlog2
  have htotal :
      ((4 + (ℓ' - r + 15 - k) * (m' + ℓ' - 2 * r + 21) * Nat.clog 2 (Fintype.card F) : ℕ) : ℝ) ≤
      50000 * ((Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) * Real.logb 2 q) := by
    have hprod2' : ((ℓ' - r + 15 - k : ℕ) : ℝ) * ((m' + ℓ' - 2 * r + 21 : ℕ) : ℝ) *
        (Nat.clog 2 (Fintype.card F) : ℝ) ≤
        9900 * ((Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) * Real.logb 2 q) :=
      hprod2.trans_eq (by ring)
    rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_mul]
    linarith
  have hC_ge : (50000 : ℝ) ≤ max (400 * Cs) 50000 := le_max_right _ _
  have hfinal :
      ((4 + (ℓ' - r + 15 - k) * (m' + ℓ' - 2 * r + 21) * Nat.clog 2 (Fintype.card F) : ℕ) : ℝ) ≤
      max (400 * Cs) 50000 * (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) * Real.logb 2 q := by
    have hstep := htotal.trans (mul_le_mul_of_nonneg_right hC_ge (by linarith))
    linarith
  exact Nat.cast_le.mpr (Nat.le_ceil _ |>.trans' hfinal |> fun h ↦ by exact_mod_cast h)

/-- **Large-error upper bound for subspace intersection**
(`thm:subspace-upper-bound-large-error`, `eq:large-error-subspace-upper-gamma`,
`ff-rank.tex:5723`): there is an absolute constant `C > 0` such that for
`max 0 (m + ℓ - n) < R ≤ min m ℓ` and `γ ∈ [(1/3) q^{-(m + ℓ - 2R)/3}, 1/3]`,
`R_{(1-γ)/2}(INTERSECT_R^{F, n, m, ℓ}) ≤
  C (log_q ⌈γ q^{m - R}⌉₊ + 1)(log_q ⌈γ q^{ℓ - R}⌉₊ + 1) log₂ q`. -/
theorem rcc_intersectTotal_large_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m ℓ R : ℕ} {γ : ℝ},
      0 < R → m + ℓ < n + R → R ≤ min m ℓ →
      (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 3)) ≤ γ →
      γ ≤ 1 / 3 →
      let q : ℝ := (Fintype.card F : ℝ)
      rcc ((1 - γ) / 2) (intersectTotal F n m ℓ R) ≤
        Nat.ceil (C *
          (Real.logb q (Nat.ceil (γ * q ^ (m - R)) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (γ * q ^ (ℓ - R)) : ℝ) + 1) *
          Real.logb 2 q) := by
  obtain ⟨Cs, hCs, hsmall⟩ := rcc_intersectTotal_small_error
  refine ⟨max (400 * Cs) 50000, by positivity, fun F _ _ n m ℓ R γ hR hRlo hRmin hγ_lo hγ_hi ↦ ?_⟩
  suffices hsym : ∀ (m' ℓ' : ℕ), m' + ℓ' < n + R → R ≤ ℓ' → ℓ' ≤ m' →
      (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m' + ℓ' - 2 * R : ℕ) : ℝ) / 3)) ≤ γ →
      let q : ℝ := (Fintype.card F : ℝ)
      rcc ((1 - γ) / 2) (intersectTotal F n m' ℓ' R) ≤
        Nat.ceil (max (400 * Cs) 50000 *
          (Real.logb q (Nat.ceil (γ * q ^ (m' - R)) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (γ * q ^ (ℓ' - R)) : ℝ) + 1) *
          Real.logb 2 q) by
    rcases le_total ℓ m with hℓm | hmℓ
    · exact hsym m ℓ hRlo (by omega) hℓm hγ_lo
    · have hsw : intersectTotal F n m ℓ R = fun S T ↦ intersectTotal F n ℓ m R T S := by
        funext S T; simp only [intersectTotal_apply]; rw [inf_comm S.1 T.1]
      rw [hsw, rcc_swap (by linarith)]
      have hres := hsym ℓ m (by omega) (by omega) hmℓ
        (by simpa only [Nat.add_comm ℓ m] using hγ_lo)
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hres
  intro m' ℓ' hRlo' hRℓ hℓm hγ_lo'
  have hm' : m' ≤ n := by omega
  have hℓ' : ℓ' ≤ n := by omega
  by_cases hγ_big : (Fintype.card F : ℝ) ^ (-(5 : ℤ)) ≤ γ
  · exact rcc_intersectTotal_large_error_case1 F hCs hγ_hi hγ_big
      (hsmall F hR (by omega) hm' hℓ' (ε := 1 / 3) (by norm_num) le_rfl)
  · push Not at hγ_big
    exact rcc_intersectTotal_large_error_case2 F hR hRℓ hℓm hm' hγ_lo' hγ_big

end SubspaceLargeError

/-! ### Section 1.4: Headline theorems for subspace intersection and subspace sum -/

section MainSubspaceTheorems

/-- `INTERSECT_{r, R}` reduces to `¬ INTERSECT_R` when `r < R`. -/
theorem commReduces_intersectProblem_neg_intersectTotal (F : Type*) [Field F]
    {n m ℓ r R : ℕ} (hrR : r < R) :
    CommReduces (intersectProblem F n m ℓ r R)
      (fun S T ↦ (intersectTotal F n m ℓ R S T).map (! ·)) := by
  refine ⟨id, id, fun S T b h ↦ ?_⟩
  simp only [intersectProblem_apply, intersectTotal_apply, id_eq, Option.map_some] at h ⊢
  split_ifs at h with h1 h2
  · cases h; simp [h1, hrR]
  · cases h; simp [h2]

/-- **Main Theorem: Subspace Intersection** (`thm:MAIN-subspace-intersection-general`,
`ff-rank.tex:852`): tight quantum and classical randomized communication bounds for
`INTERSECT_{r, R}` and `INTERSECT_R`, plus the 2-bit bound at exponentially small advantage. -/
theorem subspace_intersection_main :
    ∃ c C Ceq : ℝ, 0 < c ∧ 0 < C ∧ 0 < Ceq ∧
      ∀ (F : Type*) [Field F] [Fintype F] {n m ℓ r R : ℕ},
        m + ℓ ≤ n + r → r < R → R ≤ min m ℓ →
        (m = R ∧ ℓ = R → rcc (1 / 3) (intersectTotal F n m ℓ R) ≤ Nat.ceil Ceq) ∧
        (¬(m = R ∧ ℓ = R) → ∀ {γ : ℝ},
          (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 5)) ≤ γ →
          γ ≤ 1 / 3 →
          let q : ℝ := (Fintype.card F : ℝ)
          let Φ : ℝ := (Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
            (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) * Real.logb 2 q
          (∀ P : QuantumProtocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ),
              P.Solves ((1 - γ) / 2) (intersectProblem F n m ℓ r R) → c * Φ ≤ (P.cost : ℝ)) ∧
          (∀ μ : PublicCoin (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) Bool,
              μ.Solves ((1 - γ) / 2) (partialRel (intersectTotal F n m ℓ R)) Set.univ Set.univ →
              (c / 2) * Φ ≤ (μ.depth.toNat : ℝ) ∨ μ.depth = ⊤) ∧
          qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤ 2 * Nat.ceil (C * Φ) ∧
          rcc ((1 - γ) / 2) (intersectTotal F n m ℓ R) ≤ Nat.ceil (C * Φ)) ∧
        rcc (1 / 2 - 1 / (16 * (Fintype.card F : ℝ) ^ (m + ℓ - 2 * R + 16)))
          (intersectTotal F n m ℓ R) ≤ 2 := by
  obtain ⟨C, hC, hlarge⟩ := rcc_intersectTotal_large_error
  refine ⟨1 / 8640, C, 4, by norm_num, hC, by norm_num,
    fun F _ _ n m ℓ r R hr_lo hrR hRmin ↦ ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨rfl, rfl⟩
    have h1 := rcc_intersectTotal_eq_case F (n := n) (R := ℓ) (ε := 1 / 3) (by norm_num)
    have hceil : 2 * Nat.ceil (Real.logb 2 (1 / (1 / 3 : ℝ))) ≤ Nat.ceil (4 : ℝ) := by
      have hlog : Real.logb 2 (1 / (1 / 3 : ℝ)) ≤ 2 := by
        rw [show (1 : ℝ) / (1 / 3) = 3 by norm_num]
        calc Real.logb 2 3 ≤ Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
          _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
      have hc : Nat.ceil (Real.logb 2 (1 / (1 / 3 : ℝ))) ≤ 2 :=
        Nat.ceil_le.mpr (by simpa using hlog)
      have h4 : Nat.ceil (4 : ℝ) = 4 := by norm_num
      omega
    exact h1.trans (Nat.cast_le.mpr hceil)
  · intro hneq γ hγ_lo hγ_hi
    set q : ℝ := (Fintype.card F : ℝ)
    have hq1 : 1 < q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card (α := F)
    have hR0 : 0 < R := by omega
    have hRlo : m + ℓ < n + R := by omega
    have hγ_lo3 : (1 / 3 : ℝ) * q ^ (-(((m + ℓ - 2 * R : ℕ) : ℝ) / 3)) ≤ γ := by
      refine le_trans ?_ hγ_lo
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le ?_) (by norm_num)
      have hnn : (0 : ℝ) ≤ ((m + ℓ - 2 * R : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hub_rcc : rcc ((1 - γ) / 2) (intersectTotal F n m ℓ R) ≤
        Nat.ceil (C *
          ((Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
            (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) * Real.logb 2 q)) := by
      have h := hlarge F hR0 hRlo hRmin hγ_lo3 hγ_hi
      simpa only [mul_comm γ, mul_assoc] using h
    have hub_qcc : qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤
        2 * Nat.ceil (C *
          ((Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
            (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) * Real.logb 2 q)) := by
      have : Finite (SubspaceOfDim F n m) := finite_subspaceOfDim F n m
      have : Finite (SubspaceOfDim F n ℓ) := finite_subspaceOfDim F n ℓ
      have h1 := qcc_le_two_mul_rcc (F := intersectProblem F n m ℓ r R)
        (ε := (1 - γ) / 2) (by linarith)
      have h2 : rcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤
          rcc ((1 - γ) / 2) (intersectTotal F n m ℓ R) :=
        (rcc_le_of_reduction (ε := (1 - γ) / 2) (by linarith)
          (commReduces_intersectProblem_neg_intersectTotal F (n := n) (m := m) (ℓ := ℓ) hrR)).trans
          (le_of_eq (rcc_neg (ε := (1 - γ) / 2) (by linarith)))
      exact h1.trans (mul_le_mul_right (h2.trans hub_rcc) 2)
    have hlb_qcc : ∀ P : QuantumProtocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ),
        P.Solves ((1 - γ) / 2) (intersectProblem F n m ℓ r R) →
        (1 / 8640 : ℝ) *
          ((Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
            (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) * Real.logb 2 q) ≤
          (P.cost : ℝ) := fun P hP ↦ by
      have h := qcc_intersectProblem_ge F hr_lo hrR hRmin hγ_lo (by linarith) P hP
      have hne' : ¬(R = m ∧ R = ℓ) := fun ⟨h1, h2⟩ ↦ hneq ⟨h1.symm, h2.symm⟩
      simp only [hne', ↓reduceIte] at h
      simpa only [mul_assoc] using h
    refine ⟨hlb_qcc, ?_, hub_qcc, hub_rcc⟩
    intro μ hμ
    cases htop : μ.depth using ENat.recTopCoe with
    | top => exact Or.inr rfl
    | coe c =>
      left
      have : Finite (SubspaceOfDim F n m) := finite_subspaceOfDim F n m
      have : Finite (SubspaceOfDim F n ℓ) := finite_subspaceOfDim F n ℓ
      have hrcc_le : rcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤ c := by
        have h1 : rcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤
            rcc ((1 - γ) / 2) (intersectTotal F n m ℓ R) :=
          (rcc_le_of_reduction (ε := (1 - γ) / 2) (by linarith)
            (commReduces_intersectProblem_neg_intersectTotal F (n := n) (m := m) (ℓ := ℓ)
              hrR)).trans
            (le_of_eq (rcc_neg (ε := (1 - γ) / 2) (by linarith)))
        exact h1.trans ((rcc_le_depth hμ).trans htop.le)
      have hqcc_le : qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤ (2 * c : ℕ) := by
        have h1 := qcc_le_two_mul_rcc (F := intersectProblem F n m ℓ r R)
          (ε := (1 - γ) / 2) (by linarith)
        calc qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R)
            ≤ 2 * rcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) := h1
          _ ≤ 2 * (c : ℕ∞) := mul_le_mul_right hrcc_le 2
          _ = ((2 * c : ℕ) : ℕ∞) := by norm_cast
      set L : ℝ := (1 / 8640 : ℝ) *
        ((Real.logb q (Nat.ceil (q ^ (m - R) * γ) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (q ^ (ℓ - R) * γ) : ℝ) + 1) * Real.logb 2 q)
      have hceil_le : (Nat.ceil L : ℕ∞) ≤ qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) :=
        le_qcc_of_forall fun P hP ↦ by exact_mod_cast Nat.ceil_le.mpr (hlb_qcc P hP)
      have hnat : Nat.ceil L ≤ 2 * c := by exact_mod_cast hceil_le.trans hqcc_le
      have hR_le : L ≤ (2 * c : ℕ) := (Nat.le_ceil L).trans (by exact_mod_cast hnat)
      simp only [ENat.toNat_natCast]
      push_cast at hR_le
      dsimp only [L] at hR_le
      linarith
  · exact rcc_intersectTotal_two_bit F (by omega) (by omega) hRmin

/-- **Main Theorem: Subspace Sum (general error)** (`thm:MAIN-subspace-sum-general`,
`ff-rank.tex:789`): obtained directly from `subspace_intersection_main` via
`sumProblem_eq_intersectProblem` and `sumTotal_eq_intersectTotal`. -/
theorem subspace_sum_main :
    ∃ c C Ceq : ℝ, 0 < c ∧ 0 < C ∧ 0 < Ceq ∧
      ∀ (F : Type*) [Field F] [Fintype F] {n m ℓ d D : ℕ},
        max m ℓ ≤ d → d < D → D ≤ min (m + ℓ) n →
        (m = d ∧ ℓ = d → rcc (1 / 3) (sumTotal F n m ℓ d) ≤ Nat.ceil Ceq) ∧
        (¬(m = d ∧ ℓ = d) → ∀ {γ : ℝ},
          (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (-(((2 * d - m - ℓ : ℕ) : ℝ) / 5)) ≤ γ →
          γ ≤ 1 / 3 →
          let q : ℝ := (Fintype.card F : ℝ)
          let Φ : ℝ := (Real.logb q (Nat.ceil (q ^ (d - m) * γ) : ℝ) + 1) *
            (Real.logb q (Nat.ceil (q ^ (d - ℓ) * γ) : ℝ) + 1) * Real.logb 2 q
          (∀ P : QuantumProtocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ),
              P.Solves ((1 - γ) / 2) (sumProblem F n m ℓ d D) → c * Φ ≤ (P.cost : ℝ)) ∧
          (∀ μ : PublicCoin (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) Bool,
              μ.Solves ((1 - γ) / 2) (partialRel (sumTotal F n m ℓ d)) Set.univ Set.univ →
              (c / 2) * Φ ≤ (μ.depth.toNat : ℝ) ∨ μ.depth = ⊤) ∧
          qcc ((1 - γ) / 2) (sumProblem F n m ℓ d D) ≤ 2 * Nat.ceil (C * Φ) ∧
          rcc ((1 - γ) / 2) (sumTotal F n m ℓ d) ≤ Nat.ceil (C * Φ)) ∧
        rcc (1 / 2 - 1 / (16 * (Fintype.card F : ℝ) ^ (2 * d - m - ℓ + 16)))
          (sumTotal F n m ℓ d) ≤ 2 := by
  obtain ⟨c, C, Ceq, hc, hC, hCeq, hinter⟩ := subspace_intersection_main
  refine ⟨c, C, Ceq, hc, hC, hCeq, fun F _ _ n m ℓ d D hd_lo hdD hD_hi ↦ ?_⟩
  have hd_le : d ≤ m + ℓ := by omega
  have hD_le : D ≤ m + ℓ := by omega
  rw [sumProblem_eq_intersectProblem F hd_le hD_le, sumTotal_eq_intersectTotal F hd_le]
  set r := m + ℓ - D
  set R := m + ℓ - d
  have hmR : m - R = d - ℓ := by dsimp only [R]; omega
  have hℓR : ℓ - R = d - m := by dsimp only [R]; omega
  have hmℓR : m + ℓ - 2 * R = 2 * d - m - ℓ := by dsimp only [R]; omega
  have heq_iff : (m = d ∧ ℓ = d) ↔ (m = R ∧ ℓ = R) := by dsimp only [R]; omega
  have hmain := hinter F (n := n) (m := m) (ℓ := ℓ) (r := r) (R := R)
    (by dsimp only [r]; omega) (by dsimp only [r, R]; omega) (by dsimp only [R]; omega)
  refine ⟨fun h ↦ hmain.1 (heq_iff.mp h), fun hneq γ hγ_lo hγ_hi ↦ ?_, ?_⟩
  · have h2 := hmain.2.1 (fun h ↦ hneq (heq_iff.mpr h)) (γ := γ)
      (by simpa only [hmℓR] using hγ_lo) hγ_hi
    -- Swap the two commutative log factors between `(m - R, ℓ - R) = (d - ℓ, d - m)`.
    have hΦ_eq :
        (Real.logb (Fintype.card F : ℝ) (Nat.ceil ((Fintype.card F : ℝ) ^ (m - R) * γ) : ℝ) + 1) *
          (Real.logb (Fintype.card F : ℝ) (Nat.ceil ((Fintype.card F : ℝ) ^ (ℓ - R) * γ) : ℝ) + 1) *
          Real.logb 2 (Fintype.card F) =
        (Real.logb (Fintype.card F : ℝ) (Nat.ceil ((Fintype.card F : ℝ) ^ (d - m) * γ) : ℝ) + 1) *
          (Real.logb (Fintype.card F : ℝ) (Nat.ceil ((Fintype.card F : ℝ) ^ (d - ℓ) * γ) : ℝ) + 1) *
          Real.logb 2 (Fintype.card F) := by
      rw [hmR, hℓR]; ring
    -- Note `sumProblem d D = intersectProblem R r`, the negation of `intersectProblem r R`.
    have hflip_prob : intersectProblem F n m ℓ R r =
        fun S T ↦ (intersectProblem F n m ℓ r R S T).map (! ·) := by
      funext S T
      have hne : r ≠ R := by dsimp only [r, R]; omega
      simp only [intersectProblem_apply]
      by_cases h1 : finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = r
      · simp only [h1, ↓reduceIte, hne, Option.map_some, Bool.not_false]
      · by_cases h2' : finrank F (S.1 ⊓ T.1 : Submodule F (Fin n → F)) = R
        · simp only [h2', hne.symm, ↓reduceIte, Option.map_some, Bool.not_true]
        · simp only [h1, h2', ↓reduceIte, Option.map_none]
    dsimp only at h2
    rw [hΦ_eq] at h2
    refine ⟨fun P hP ↦ ?_, h2.2.1, ?_, h2.2.2.2⟩
    · have hqle : qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ≤ P.cost := by
        rw [← qcc_neg ((1 - γ) / 2) (intersectProblem F n m ℓ r R), ← hflip_prob]
        exact qcc_le_cost hP
      have hex : ∃ P' : QuantumProtocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ),
          P'.Solves ((1 - γ) / 2) (intersectProblem F n m ℓ r R) ∧ P'.cost ≤ P.cost := by
        by_contra hnone
        push Not at hnone
        have hgt : ((P.cost + 1 : ℕ) : ℕ∞) ≤ qcc ((1 - γ) / 2) (intersectProblem F n m ℓ r R) :=
          le_qcc_of_forall fun P' hP' ↦ by exact_mod_cast Nat.succ_le_of_lt (hnone P' hP')
        have hbad : P.cost + 1 ≤ P.cost := by exact_mod_cast hgt.trans hqle
        omega
      obtain ⟨P', hP', hcost⟩ := hex
      exact (h2.1 P' hP').trans (by exact_mod_cast hcost)
    · rw [hflip_prob, qcc_neg]
      exact h2.2.2.1
  · simpa only [hmℓR] using hmain.2.2

/-- **Main Theorem: Subspace Sum (constant error `1 / 3`)**
(`thm:MAIN-subspace-sum-constant-error`, `ff-rank.tex:756`):
for `max m ℓ ≤ d < D ≤ min (m + ℓ) n`:
- if `m = ℓ = d`, `R_{1/3}(SUM_d) = O(1)`;
- otherwise, `Q*_{1/3}(SUM_{d, D})` and `R_{1/3}(SUM_d)` are both
  `Θ((d - m + 1)(d - ℓ + 1) log₂ q)`. -/
theorem subspace_sum_constant_error_main :
    ∃ c C Ceq : ℝ, 0 < c ∧ 0 < C ∧ 0 < Ceq ∧
      ∀ (F : Type*) [Field F] [Fintype F] {n m ℓ d D : ℕ},
        max m ℓ ≤ d → d < D → D ≤ min (m + ℓ) n →
        (m = d ∧ ℓ = d → rcc (1 / 3) (sumTotal F n m ℓ d) ≤ Nat.ceil Ceq) ∧
        (¬(m = d ∧ ℓ = d) →
          let q : ℝ := (Fintype.card F : ℝ)
          let Φ : ℝ := ((d - m + 1 : ℕ) : ℝ) * ((d - ℓ + 1 : ℕ) : ℝ) * Real.logb 2 q
          (∀ P : QuantumProtocol (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ),
              P.Solves (1 / 3) (sumProblem F n m ℓ d D) → c * Φ ≤ (P.cost : ℝ)) ∧
          (∀ μ : PublicCoin (SubspaceOfDim F n m) (SubspaceOfDim F n ℓ) Bool,
              μ.Solves (1 / 3) (partialRel (sumTotal F n m ℓ d)) Set.univ Set.univ →
              (c / 2) * Φ ≤ (μ.depth.toNat : ℝ) ∨ μ.depth = ⊤) ∧
          qcc (1 / 3) (sumProblem F n m ℓ d D) ≤ 2 * Nat.ceil (C * Φ) ∧
          rcc (1 / 3) (sumTotal F n m ℓ d) ≤ Nat.ceil (C * Φ)) := by
  obtain ⟨c, C, Ceq, hc, hC, hCeq, hsum⟩ := subspace_sum_main
  refine ⟨c / 16, 4 * C, Ceq, by positivity, by positivity, hCeq,
    fun F _ _ n m ℓ d D hd_lo hdD hD_hi ↦ ?_⟩
  have hmain := hsum F hd_lo hdD hD_hi
  refine ⟨hmain.1, fun hneq ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : (2 : ℝ) ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hγ_lo : (1 / 3 : ℝ) * q ^ (-(((2 * d - m - ℓ : ℕ) : ℝ) / 5)) ≤ 1 / 3 := by
    have : q ^ (-(((2 * d - m - ℓ : ℕ) : ℝ) / 5)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hq1.le (neg_nonpos.mpr (by positivity))
    linarith
  have h13 : (1 - (1 / 3 : ℝ)) / 2 = 1 / 3 := by norm_num
  have hγ := hmain.2.1 hneq (γ := 1 / 3) hγ_lo le_rfl
  rw [h13] at hγ
  -- Compare `log_q ⌈q^k / 3⌉ + 1` with `k + 1`: `(k + 1) / 4 ≤ log_q ⌈q^k / 3⌉ + 1 ≤ 2 (k + 1)`.
  have hcomp (k : ℕ) :
      ((k + 1 : ℕ) : ℝ) / 4 ≤ Real.logb q (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) + 1 ∧
      Real.logb q (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    have hc_ge1 : (1 : ℝ) ≤ (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) := by
      exact_mod_cast Nat.ceil_pos.mpr (by positivity)
    have hlog_nn : 0 ≤ Real.logb q (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) :=
      Real.logb_nonneg hq1 hc_ge1
    constructor
    · by_cases hk3 : k ≤ 3
      · have : ((k + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show k + 1 ≤ 4 by omega)
        linarith
      · have hq2' : (3 : ℝ) ≤ q ^ (2 : ℕ) := by nlinarith
        have hpow : q ^ (k - 2) ≤ (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) := by
          refine le_trans ?_ (Nat.le_ceil _)
          conv_rhs => rw [show k = (k - 2) + 2 by omega, pow_add]
          nlinarith [pow_pos hq0 (k - 2)]
        have hlog : ((k - 2 : ℕ) : ℝ) ≤ Real.logb q (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) := by
          calc ((k - 2 : ℕ) : ℝ) = Real.logb q (q ^ (k - 2)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]
            _ ≤ Real.logb q (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) :=
                Real.logb_le_logb_of_le hq1 (pow_pos hq0 _) hpow
        have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 4 ≤ k by omega)
        have hsub : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        push_cast; linarith
    · have hc_le : (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) ≤ q ^ (k + 1) := by
        have hlt : (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) < q ^ k * (1 / 3 : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have h1 : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq1.le
        rw [pow_succ]; nlinarith
      have hlog : Real.logb q (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        calc Real.logb q (Nat.ceil (q ^ k * (1 / 3 : ℝ)) : ℝ)
            ≤ Real.logb q (q ^ (k + 1)) :=
              Real.logb_le_logb_of_le hq1 (by linarith) hc_le
          _ = ((k + 1 : ℕ) : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
      linarith
  have hlog2 : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1.le
  have ⟨hm_lo, hm_hi⟩ := hcomp (d - m)
  have ⟨hℓ_lo, hℓ_hi⟩ := hcomp (d - ℓ)
  have hΦ_lo :
      (((d - m + 1 : ℕ) : ℝ) * ((d - ℓ + 1 : ℕ) : ℝ) * Real.logb 2 q) / 16 ≤
      (Real.logb q (Nat.ceil (q ^ (d - m) * (1 / 3 : ℝ)) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (q ^ (d - ℓ) * (1 / 3 : ℝ)) : ℝ) + 1) * Real.logb 2 q := by
    have hprod := mul_le_mul hm_lo hℓ_lo (by positivity) (by linarith [hm_lo])
    have hmul := mul_le_mul_of_nonneg_right hprod hlog2
    linarith
  have hΦ_hi :
      (Real.logb q (Nat.ceil (q ^ (d - m) * (1 / 3 : ℝ)) : ℝ) + 1) *
        (Real.logb q (Nat.ceil (q ^ (d - ℓ) * (1 / 3 : ℝ)) : ℝ) + 1) * Real.logb 2 q ≤
      4 * (((d - m + 1 : ℕ) : ℝ) * ((d - ℓ + 1 : ℕ) : ℝ) * Real.logb 2 q) := by
    have hprod := mul_le_mul hm_hi hℓ_hi (by linarith [hℓ_lo]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hprod hlog2
    linarith
  have hceil_mono :
      Nat.ceil (C *
        ((Real.logb q (Nat.ceil (q ^ (d - m) * (1 / 3 : ℝ)) : ℝ) + 1) *
          (Real.logb q (Nat.ceil (q ^ (d - ℓ) * (1 / 3 : ℝ)) : ℝ) + 1) * Real.logb 2 q)) ≤
      Nat.ceil (4 * C * (((d - m + 1 : ℕ) : ℝ) * ((d - ℓ + 1 : ℕ) : ℝ) * Real.logb 2 q)) := by
    refine Nat.ceil_mono ?_
    have := mul_le_mul_of_nonneg_left hΦ_hi hC.le
    linarith
  refine ⟨fun P hP ↦ ?_, fun μ hμ ↦ ?_, ?_, ?_⟩
  · have h := hγ.1 P hP
    have := mul_le_mul_of_nonneg_left hΦ_lo hc.le
    linarith
  · rcases hγ.2.1 μ hμ with h | h
    · left
      have := mul_le_mul_of_nonneg_left hΦ_lo (show 0 ≤ c / 2 by positivity)
      linarith
    · exact Or.inr h
  · exact hγ.2.2.1.trans (mul_le_mul_right (by exact_mod_cast hceil_mono) 2)
  · exact hγ.2.2.2.trans (by exact_mod_cast hceil_mono)

end MainSubspaceTheorems

end Papers.arxiv_2410_20094
