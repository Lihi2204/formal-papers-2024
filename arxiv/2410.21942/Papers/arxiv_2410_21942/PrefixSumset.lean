module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Papers.arxiv_2410_21942.PrefixSumsetCore
public import Papers.arxiv_2410_21942.PrefixSumsetTimed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Dimensional Prefix-Restricted Sumsets (`thm:prefix-sumset-high-dim`)

Public interface and proofs for Theorem 4.1 (`thm:prefix-sumset-high-dim`, `main.tex:498-551`),
delivering both the deterministic (`prefixSumset_det_theorem`) and Las Vegas
(`prefixSumset_lv_theorem`) high-dimensional prefix-restricted sumset algorithms without reading
`|C|` a priori.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Theorem 4.1 (`thm:prefix-sumset-high-dim`): Deterministic and Las Vegas Algorithms -/

/-- Explicit constant for the deterministic Theorem 4.1 bound. -/
@[expose]
noncomputable def detPrefixConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  prefixConst d * max C_conv 1 * (2 * (d : ℝ) + 6) ^ (2 * d)

/-- Explicit constant for the Las Vegas Theorem 4.1 bound. -/
@[expose]
noncomputable def lvPrefixConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  prefixConst d * max C_conv 1 * (4 : ℝ) ^ (2 * d)

/-- Lower bound `1 ≤ detPrefixConst d C_conv`. -/
theorem detPrefixConst_ge_one (d : ℕ) (C_conv : ℝ) : 1 ≤ detPrefixConst d C_conv := by
  unfold detPrefixConst
  have h1 := one_le_mul_of_one_le_of_one_le (prefixConst_ge_one d) (le_max_right C_conv 1)
  have h2 : (1 : ℝ) ≤ (2 * (d : ℝ) + 6) ^ (2 * d) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- Lower bound `1 ≤ lvPrefixConst d C_conv`. -/
theorem lvPrefixConst_ge_one (d : ℕ) (C_conv : ℝ) : 1 ≤ lvPrefixConst d C_conv := by
  unfold lvPrefixConst
  have h1 := one_le_mul_of_one_le_of_one_le (prefixConst_ge_one d) (le_max_right C_conv 1)
  exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4))

/-- Deterministic high-dimensional prefix-restricted sumset algorithm (`thm:prefix-sumset-high-dim`
item 1, `main.tex:501`), instantiated on `detConvCost C_conv p` without reading `|C|` a priori. -/
noncomputable def prefixSumsetDetExec (d : ℕ) (C_conv : ℝ) (p : ℕ)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) : Option (Finset (Fin d → ℕ)) × ℝ :=
  let M := max C_conv 1 * (Real.log ((t : ℝ) + 2) + 1) ^ p
  let L := (2 * (d : ℝ) + 6) * (Real.log ((t : ℝ) + 2) + 1)
  let topBudget := prefixConst d * M * L ^ (2 * d) * prefixPhi d A.card B.card (A.card * B.card) + 1
  prefixSumsetTimed d (sumsetWeightOf (detConvCost C_conv p)) M L d le_rfl A B t topBudget

/-- Las Vegas high-dimensional prefix-restricted sumset algorithm (`thm:prefix-sumset-high-dim`
item 2, `main.tex:502`), instantiated on `lvConvCost C_conv` without reading `|C|` a priori. -/
noncomputable def prefixSumsetLvExec (d : ℕ) (C_conv : ℝ)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) : Option (Finset (Fin d → ℕ)) × ℝ :=
  let M := max C_conv 1 * (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1)
  let L := 4 * (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1)
  let topBudget := prefixConst d * M * L ^ (2 * d) * prefixPhi d A.card B.card (A.card * B.card) + 1
  prefixSumsetTimed d (sumsetWeightOf (lvConvCost C_conv)) M L d le_rfl A B t topBudget

/-- **Theorem 4.1 (`thm:prefix-sumset-high-dim`, Deterministic, `main.tex:498-501`)**:
Given `A, B ⊆ [0 .. t]^d`, `prefixSumsetDetExec` computes `C = (A + B) ∩ [0 .. t]^d` exactly in
time `O((|A| + |B| + 1 + (|A||B|)^(1 - 1/(d+1)) |C|^(1/(d+1))) * (log(t + 2))^(p + 2d))` under
`detConvCost C_conv p`. -/
theorem prefixSumset_det_theorem (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv) (p : ℕ)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) (hA : A ⊆ box d t) (hB : B ⊆ box d t) :
    let res := prefixSumsetDetExec d C_conv p A B t
    let C := (A + B) ∩ box d t
    res.1 = some C ∧
    res.2 ≤ detPrefixConst d C_conv *
      prefixPhi d A.card B.card C.card * (Real.log ((t : ℝ) + 2) + 1) ^ (p + 2 * d) := by
  dsimp only
  set M := max C_conv 1 * (Real.log ((t : ℝ) + 2) + 1) ^ p
  set L := (2 * (d : ℝ) + 6) * (Real.log ((t : ℝ) + 2) + 1)
  have hlogt_nn : 0 ≤ Real.log ((t : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hlogt1 : 1 ≤ Real.log ((t : ℝ) + 2) + 1 := by linarith
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ max C_conv 1 := le_max_right _ _
    have h2 : 1 ≤ (Real.log ((t : ℝ) + 2) + 1) ^ p := one_le_pow₀ hlogt1
    nlinarith
  have hL2 : 2 ≤ L := by
    have : (6 : ℝ) ≤ 2 * (d : ℝ) + 6 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith
  have hA_card : A.card ≤ (t + 1) ^ d := (Finset.card_le_card hA).trans_eq (card_box d t)
  have hB_card : B.card ≤ (t + 1) ^ d := (Finset.card_le_card hB).trans_eq (card_box d t)
  have hL_log : ((Nat.log 2 (A.card + B.card + 2) + 2 : ℕ) : ℝ) ≤ L := by
    have hsum_le : ((A.card + B.card : ℕ) : ℝ) + 2 ≤ 4 * ((t : ℝ) + 2) ^ d := by
      have h1 : A.card + B.card + 2 ≤ 4 * (t + 2) ^ d := by
        have hpow : (t + 1) ^ d ≤ (t + 2) ^ d := Nat.pow_le_pow_left (by omega) d
        have hpos : 1 ≤ (t + 2) ^ d := Nat.one_le_pow d (t + 2) (by omega)
        nlinarith
      exact_mod_cast h1
    have h2 := natLog2_le_two_mul_realLog (A.card + B.card)
    have hlog_le : Real.log (((A.card + B.card : ℕ) : ℝ) + 2) ≤
        Real.log (4 * ((t : ℝ) + 2) ^ d) := Real.log_le_log (by positivity) hsum_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_le
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith [Real.add_one_le_exp (1 : ℝ)])
      rw [h4, Real.log_pow]
      push_cast
      linarith
    push_cast
    dsimp only [L]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hconv_le : ∀ X Y : Finset (Fin d → ℕ),
      (X ⊆ A ∧ Y ⊆ B ∨ X ⊆ B ∧ Y ⊆ A) →
      detConvCost C_conv p X Y t ≤ M * (((X + Y).card + 1 : ℕ) : ℝ) := by
    intro X Y _
    have h1 : C_conv ≤ max C_conv 1 := le_max_left _ _
    have h2 : (Real.log ((t : ℝ) + 2)) ^ p ≤ (Real.log ((t : ℝ) + 2) + 1) ^ p :=
      pow_le_pow_left₀ hlogt_nn (by linarith) p
    have h3 : C_conv * (Real.log ((t : ℝ) + 2)) ^ p ≤ M :=
      mul_le_mul h1 h2 (by positivity) (by linarith [le_max_right C_conv 1])
    exact detConvCost_le_mul h3 X Y
  have hC_le_prod : (prefixRestrict d d t (A + B)).card ≤ A.card * B.card :=
    (Finset.card_le_card (prefixRestrict_subset d d t _)).trans Finset.card_add_le
  have hbud : prefixConst d * M * L ^ (2 * d) *
      prefixPhi d A.card B.card (prefixRestrict d d t (A + B)).card ≤
      prefixConst d * M * L ^ (2 * d) * prefixPhi d A.card B.card (A.card * B.card) + 1 := by
    have h1 := prefixPhi_mono (k := d) (le_refl A.card) (le_refl B.card) hC_le_prod
    have hnn : 0 ≤ prefixConst d * M * L ^ (2 * d) := by
      have := prefixConst_ge_one d; positivity
    linarith [mul_le_mul_of_nonneg_left h1 hnn]
  have hres := prefixSumsetTimed_complete d (fun X Y u ↦ detConvCost_nonneg hC p X Y u)
    hM1 hL2 A B t hconv_le hL_log d le_rfl A B (Or.inl ⟨le_rfl, le_rfl⟩) hbud
  rw [prefixRestrict_full] at hres
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  unfold detPrefixConst
  dsimp only [M, L]
  rw [mul_pow, pow_add]
  ring

/-- **Theorem 4.1 (`thm:prefix-sumset-high-dim`, Las Vegas, `main.tex:498-502`)**:
Given `A, B : Finset (Fin d → ℕ)`, `prefixSumsetLvExec` computes `C = (A + B) ∩ [0 .. t]^d`
exactly in time
`O((|A| + |B| + 1 + (|A||B|)^(1 - 1/(d+1)) |C|^(1/(d+1))) * (log(|A||B| + 2))^(2d + 1))`
under `lvConvCost C_conv`. -/
theorem prefixSumset_lv_theorem (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv)
    (A B : Finset (Fin d → ℕ)) (t : ℕ) :
    let res := prefixSumsetLvExec d C_conv A B t
    let C := (A + B) ∩ box d t
    res.1 = some C ∧
    res.2 ≤ lvPrefixConst d C_conv *
      prefixPhi d A.card B.card C.card *
        (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1) ^ (2 * d + 1) := by
  dsimp only
  set M := max C_conv 1 * (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1)
  set L := 4 * (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1)
  have hlog_nn : 0 ≤ Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) := by
    refine Real.log_nonneg ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card]
  have hlog1 : 1 ≤ Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1 := by linarith
  have hM1 : 1 ≤ M := by
    have : 1 ≤ max C_conv 1 := le_max_right _ _
    nlinarith
  have hL2 : 2 ≤ L := by dsimp only [L]; linarith
  -- Handle `A = ∅ ∨ B = ∅` separately so `A.card + B.card ≤ 2 * A.card * B.card` holds in main case
  by_cases hemp : A.card = 0 ∨ B.card = 0
  · have hC0 : (A + B) ∩ box d t = ∅ := by
      rcases hemp with hA | hB
      · have : A = ∅ := Finset.card_eq_zero.1 hA; subst this; simp
      · have : B = ∅ := Finset.card_eq_zero.1 hB; subst this; simp
    have hhw : ∀ {ι : Type} (op : SumsetOp d ι), 0 ≤ sumsetWeightOf (lvConvCost C_conv) op :=
      fun op ↦ sumsetWeightOf_nonneg (fun X Y u ↦ lvConvCost_nonneg hC X Y u) op
    have htop_nn : 0 ≤ prefixConst d * M * L ^ (2 * d) *
        prefixPhi d A.card B.card (A.card * B.card) + 1 := by
      have := prefixConst_ge_one d; have := prefixPhi_nonneg d A.card B.card (A.card * B.card)
      positivity
    cases d with
    | zero =>
      unfold prefixSumsetLvExec; rw [prefixSumsetTimed_zero]
      have hAB0 : A + B = ∅ := by
        rcases hemp with hA | hB
        · have : A = ∅ := Finset.card_eq_zero.1 hA; subst this; simp
        · have : B = ∅ := Finset.card_eq_zero.1 hB; subst this; simp
      have hcost : costProg (sumsetWeightOf (lvConvCost C_conv)) (sumsetQuery A B t) ≤
          lvPrefixConst 0 C_conv * prefixPhi 0 A.card B.card ((A + B) ∩ box 0 t).card *
            (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1) ^ (2 * 0 + 1) := by
        rw [costProg_sumsetQuery, lvConvCost_of_add_eq_empty C_conv hAB0 t]
        simp only [hAB0, lvPrefixConst, prefixConst_zero, mul_zero, zero_add, pow_zero, pow_one,
          one_mul, mul_one]
        have h1 : C_conv ≤ max C_conv 1 := le_max_left _ _
        have h2 : Real.log 2 ≤ Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1 := by
          have : Real.log 2 ≤ Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) :=
            Real.log_le_log (by norm_num)
              (by nlinarith [Nat.cast_nonneg (α := ℝ) A.card, Nat.cast_nonneg (α := ℝ) B.card])
          linarith
        have h3 := prefixPhi_ge_one 0 A.card B.card (∅ ∩ box 0 t).card
        have h4 : C_conv * Real.log 2 ≤
            max C_conv 1 * (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1) :=
          mul_le_mul h1 h2 (Real.log_nonneg (by norm_num)) (by linarith [le_max_right C_conv 1])
        nlinarith
      have hle_top : costProg (sumsetWeightOf (lvConvCost C_conv)) (sumsetQuery A B t) ≤
          prefixConst 0 * M * L ^ (2 * 0) * prefixPhi 0 A.card B.card (A.card * B.card) + 1 := by
        refine hcost.trans ?_
        have hCeq : ((A + B) ∩ box 0 t).card = A.card * B.card := by
          rw [hC0]; rcases hemp with hA | hB
          · simp [hA]
          · simp [hB]
        rw [hCeq]
        unfold lvPrefixConst
        dsimp only [M, L]
        have heq : prefixConst 0 * max C_conv 1 * (4 : ℝ) ^ (2 * 0) *
            prefixPhi 0 A.card B.card (A.card * B.card) *
              (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1) ^ (2 * 0 + 1) =
            prefixConst 0 * (max C_conv 1 * (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1)) *
              (4 * (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1)) ^ (2 * 0) *
              prefixPhi 0 A.card B.card (A.card * B.card) := by ring
        linarith
      rw [runWithBudget_of_cost_le hhw _ hle_top]
      exact ⟨by simp [hAB0], hcost⟩
    | succ d' =>
      have hcost1 : costProg (sumsetWeightOf (lvConvCost C_conv)) (do
          let _ ← chargeSteps (d := d' + 1) 1
          pure (∅ : Finset (Fin (d' + 1) → ℕ))) ≤
          lvPrefixConst (d' + 1) C_conv *
            prefixPhi (d' + 1) A.card B.card ((A + B) ∩ box (d' + 1) t).card *
            (Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1) ^ (2 * (d' + 1) + 1) := by
        simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero, Nat.cast_one]
        unfold lvPrefixConst
        have h1 := one_le_mul_of_one_le_of_one_le (prefixConst_ge_one (d' + 1))
          (le_max_right C_conv 1)
        have h2 := one_le_mul_of_one_le_of_one_le h1
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := 2 * (d' + 1)))
        have h3 := one_le_mul_of_one_le_of_one_le h2
          (prefixPhi_ge_one (d' + 1) A.card B.card ((A + B) ∩ box (d' + 1) t).card)
        exact one_le_mul_of_one_le_of_one_le h3 (one_le_pow₀ hlog1)
      have hle_top : costProg (sumsetWeightOf (lvConvCost C_conv)) (do
          let _ ← chargeSteps (d := d' + 1) 1
          pure (∅ : Finset (Fin (d' + 1) → ℕ))) ≤
          prefixConst (d' + 1) * M * L ^ (2 * (d' + 1)) *
            prefixPhi (d' + 1) A.card B.card (A.card * B.card) + 1 := by
        simp only [costProg_bind, costProg_chargeSteps, costProg_pure, add_zero, Nat.cast_one]
        have := prefixConst_ge_one (d' + 1)
        have := prefixPhi_nonneg (d' + 1) A.card B.card (A.card * B.card)
        linarith [show (0 : ℝ) ≤ prefixConst (d' + 1) * M * L ^ (2 * (d' + 1)) *
          prefixPhi (d' + 1) A.card B.card (A.card * B.card) by positivity]
      unfold prefixSumsetLvExec
      rw [prefixSumsetTimed_empty _ _ _ _ d' le_rfl A B t _ hemp]
      rw [runWithBudget_of_cost_le hhw _ hle_top]
      exact ⟨by simp [hC0], hcost1⟩
  · push Not at hemp
    have hApos : 1 ≤ A.card := Nat.pos_of_ne_zero hemp.1
    have hBpos : 1 ≤ B.card := Nat.pos_of_ne_zero hemp.2
    have hL_log : ((Nat.log 2 (A.card + B.card + 2) + 2 : ℕ) : ℝ) ≤ L := by
      have hsum_le : ((A.card + B.card : ℕ) : ℝ) + 2 ≤ 2 * ((A.card : ℝ) * (B.card : ℝ) + 2) := by
        have h1 : A.card + B.card ≤ 2 * (A.card * B.card) := by nlinarith
        have h1r : ((A.card + B.card : ℕ) : ℝ) ≤ 2 * ((A.card : ℝ) * (B.card : ℝ)) := by
          exact_mod_cast h1
        linarith
      have h2 := natLog2_le_two_mul_realLog (A.card + B.card)
      have hlog_le : Real.log (((A.card + B.card : ℕ) : ℝ) + 2) ≤
          Real.log (2 * ((A.card : ℝ) * (B.card : ℝ) + 2)) :=
        Real.log_le_log (by positivity) hsum_le
      rw [Real.log_mul (by norm_num) (by positivity)] at hlog_le
      have hlog2 : Real.log 2 ≤ 1 :=
        (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith [Real.add_one_le_exp (1 : ℝ)])
      push_cast
      dsimp only [L]
      linarith
    have hconv_le : ∀ X Y : Finset (Fin d → ℕ),
        (X ⊆ A ∧ Y ⊆ B ∨ X ⊆ B ∧ Y ⊆ A) →
        lvConvCost C_conv X Y t ≤ M * (((X + Y).card + 1 : ℕ) : ℝ) := by
      intro X Y hsub
      have hcard_le : (X + Y).card ≤ A.card * B.card := by
        have h1 : (X + Y).card ≤ X.card * Y.card := Finset.card_add_le
        rcases hsub with ⟨hX, hY⟩ | ⟨hX, hY⟩
        · exact h1.trans (Nat.mul_le_mul (Finset.card_le_card hX) (Finset.card_le_card hY))
        · exact h1.trans ((Nat.mul_le_mul (Finset.card_le_card hX) (Finset.card_le_card hY)).trans
            (le_of_eq (mul_comm _ _)))
      have hlog_le : Real.log (((X + Y).card : ℝ) + 2) ≤
          Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) + 1 := by
        have h1 : Real.log (((X + Y).card : ℝ) + 2) ≤
            Real.log ((A.card : ℝ) * (B.card : ℝ) + 2) := by
          refine Real.log_le_log (by positivity) ?_
          have : ((X + Y).card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hcard_le
          linarith
        linarith
      have h1 : C_conv ≤ max C_conv 1 := le_max_left _ _
      have h2 : C_conv * Real.log (((X + Y).card : ℝ) + 2) ≤ M :=
        mul_le_mul h1 hlog_le
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (X + Y).card]))
          (by linarith [le_max_right C_conv 1])
      exact lvConvCost_le_mul h2 t
    have hC_le_prod : (prefixRestrict d d t (A + B)).card ≤ A.card * B.card :=
      (Finset.card_le_card (prefixRestrict_subset d d t _)).trans Finset.card_add_le
    have hbud : prefixConst d * M * L ^ (2 * d) *
        prefixPhi d A.card B.card (prefixRestrict d d t (A + B)).card ≤
        prefixConst d * M * L ^ (2 * d) * prefixPhi d A.card B.card (A.card * B.card) + 1 := by
      have h1 := prefixPhi_mono (k := d) (le_refl A.card) (le_refl B.card) hC_le_prod
      have hnn : 0 ≤ prefixConst d * M * L ^ (2 * d) := by
        have := prefixConst_ge_one d; positivity
      linarith [mul_le_mul_of_nonneg_left h1 hnn]
    have hres := prefixSumsetTimed_complete d (fun X Y u ↦ lvConvCost_nonneg hC X Y u)
      hM1 hL2 A B t hconv_le hL_log d le_rfl A B (Or.inl ⟨le_rfl, le_rfl⟩) hbud
    rw [prefixRestrict_full] at hres
    refine ⟨hres.1, hres.2.trans_eq ?_⟩
    unfold lvPrefixConst
    dsimp only [M, L]
    rw [mul_pow, pow_succ']
    ring

end Papers.arxiv_2410_21942
