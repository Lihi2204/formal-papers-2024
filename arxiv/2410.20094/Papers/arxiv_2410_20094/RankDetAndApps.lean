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
public import Papers.arxiv_2410_20094.DeterminantProblem
public import Papers.arxiv_2410_20094.MultipartyAndBLQ
public import Papers.arxiv_2410_20094.Problems
public import Papers.arxiv_2410_20094.RankDual
public import Papers.arxiv_2410_20094.RankProblem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-vs-Determinant, Unrestricted Determinant, Multiparty, and Bilinear Query Lower Bounds

Formalization of Sections 1.3, 1.5, 1.6, and 4.3 of Alexander A. Sherstov and Andrey A. Storozhenko,
*The Communication Complexity of Approximating Matrix Rank* (`arXiv:2410.20094`), under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.rankDetDualMat`: dual matrix `Φ` for `RANKDET_{k, a}`
  (`thm:RANK-vs-DET-trace-norm`).
* `Papers.arxiv_2410_20094.rankProblemMulti`, `detProblemMulti`, `rankDetProblemMulti`:
  `t`-party NIH generalizations (`ff-rank.tex:944-974`).

## Main results

* `rankDetDualMat_apply` (`claim:Phi-simplified`).
* `approxTraceNorm_rankDetProblem_ge`, `approxTraceNorm_rankDetProblem_ge_alt`
  (`thm:RANK-vs-DET-trace-norm`).
* `qcc_rankDetProblem_ge` (`thm:RANKDET-intro`) and `qcc_detProblem_ge` (`thm:DET-intro`).
* `nihRcc_rankProblemMulti_ge` (`thm:multiparty-rank`), `nihRcc_detProblemMulti_ge`
  (`thm:multiparty-det`), `nihRcc_rankDetProblemMulti_ge` (`thm:multiparty-rankdet`).
* `blq_rankFn_ge`, `blq_detFn_ge`, `blq_rankDetFn_ge` (`thm:BLQ-lower`).
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix Cslib.Communication

/-! ### Section 4.3: Rank versus determinant and unrestricted determinant -/

section RankDetAndDet

/-- Dual matrix `Φ` for `RANKDET_{k, a}^{F, n}` (`eq:Phi-defined`, `ff-rank.tex:3795`):
`Φ = E_φ + ∑_{b ∈ F \ {0, a}} (φ(n) / (q - 1)) • (G_a - G_b)`. -/
noncomputable def rankDetDualMat (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (a : F) (φ : ℕ → ℝ) :
    Matrix (Matrix (Fin n) (Fin n) F) (Matrix (Fin n) (Fin n) F) ℝ :=
  rankDualMat F n φ +
    ∑ b ∈ ((Finset.univ : Finset F).erase 0).erase a,
      (φ n / ((Fintype.card F : ℝ) - 1)) • (detBasisMat F n a - detBasisMat F n b)

/-- **`claim:Phi-simplified`** (`ff-rank.tex:3798`): entrywise simplification of
`Φ = rankDetDualMat`. -/
theorem rankDetDualMat_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (hn : 1 ≤ n) {a : F} (ha : a ≠ 0) (φ : ℕ → ℝ)
    (A B : Matrix (Fin n) (Fin n) F) :
    rankDetDualMat F n a φ A B =
      if (A + B).det = 0 then rankDualMat F n φ A B
      else if (A + B).det = a then
        φ n * ((Fintype.card F : ℝ) ^ (n ^ 2) *
          (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ))⁻¹
      else 0 := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hq_pos : (0 : ℝ) < q ^ (n ^ 2) := by positivity
  have hSL_pos : (0 : ℝ) < #{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} := by
    exact_mod_cast card_SL_pos F n
  set S : ℝ := (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ)
  set I : Finset F := ((Finset.univ : Finset F).erase 0).erase a
  have hI_card : (I.card : ℝ) = q - 2 := by
    have ha_mem : a ∈ (Finset.univ : Finset F).erase 0 :=
      Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
    have hc : I.card = Fintype.card F - 2 := by
      dsimp only [I]
      rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ]
      omega
    have hq_ge2 : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
    rw [hc, Nat.cast_sub hq_ge2]
    dsimp only [q]
    norm_num
  simp only [rankDetDualMat, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  by_cases hdet0 : (A + B).det = 0
  · simp only [hdet0, ↓reduceIte]
    have hsum0 :
        ∑ b ∈ I, (φ n / (q - 1)) * (detBasisMat F n a A B - detBasisMat F n b A B) = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      simp [detBasisMat_apply, hdet0, ha.symm, hb0.symm]
    rw [hsum0, add_zero]
  · simp only [hdet0, ↓reduceIte]
    have hrk_n : (A + B).rank = n := (rank_eq_iff_det_ne_zero (A + B)).mpr hdet0
    have hMn : ((Matrix.rankFinset (Fin n) (Fin n) F n).card : ℝ) = S * (q - 1) := by
      have hcard := (card_det_eq F hn one_ne_zero).2
      have hq_ge1 : 1 ≤ Fintype.card F := Fintype.card_pos
      have hR : ((#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} * (Fintype.card F - 1) : ℕ) : ℝ) =
          ((Matrix.rankFinset (Fin n) (Fin n) F n).card : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_mul, Nat.cast_sub hq_ge1, Nat.cast_one] at hR
      exact hR.symm
    have hEphi : rankDualMat F n φ A B = φ n * (q ^ (n ^ 2) * S * (q - 1))⁻¹ := by
      rw [rankDualMat_apply, hrk_n, hMn, mul_assoc]
    rw [hEphi]
    by_cases hdet_a : (A + B).det = a
    · simp only [hdet_a, ↓reduceIte]
      have hterm (b : F) (hb : b ∈ I) :
          (φ n / (q - 1)) * (detBasisMat F n a A B - detBasisMat F n b A B) =
          φ n * (q ^ (n ^ 2) * S * (q - 1))⁻¹ := by
        have hba : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        simp only [detBasisMat_apply, hdet_a, ↓reduceIte, hba, sub_zero]
        dsimp only [q, S] at hqm1 hq_pos hSL_pos ⊢
        field_simp [hqm1, hq_pos.ne', hSL_pos.ne']
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hI_card]
      dsimp only [q, S] at hqm1 hq_pos hSL_pos ⊢
      field_simp [hqm1, hq_pos.ne', hSL_pos.ne']
      ring
    · simp only [hdet_a, ↓reduceIte]
      set c := (A + B).det
      have hc_mem : c ∈ I :=
        Finset.mem_erase.mpr ⟨hdet_a, Finset.mem_erase.mpr ⟨hdet0, Finset.mem_univ c⟩⟩
      rw [Finset.sum_eq_single c]
      · simp only [detBasisMat_apply, hdet_a, ↓reduceIte, c, zero_sub]
        dsimp only [q, S] at hqm1 hq_pos hSL_pos ⊢
        field_simp [hqm1, hq_pos.ne', hSL_pos.ne']
        ring
      · intro b _ hbc
        have hba : (A + B).det ≠ a := hdet_a
        have hbb : (A + B).det ≠ b := Ne.symm hbc
        simp only [detBasisMat_apply, hba, hbb, ↓reduceIte, sub_self, mul_zero]
      · intro h; exact absurd hc_mem h

/-- Intermediate approximate trace norm bound for `RANKDET_{k, a}` (`eq:G-trace-norm`,
`ff-rank.tex:3905`). -/
private theorem approxTraceNorm_rankDetProblem_intermediate (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n k ℓ m : ℕ} (hk1 : 1 ≤ k) (hℓm : ℓ + m ≤ k) (hkn : k < n)
    {a : F} (ha : a ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := Fintype.card F
    let φ : ℕ → ℝ := phiDual q n k ℓ m
    (1 / 136 : ℝ) *
      (1 - δ - 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |φ r|) *
      q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤
      approxTraceNorm (rankDetProblem F n k a) δ := by
  intro q φ
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set tail := ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |φ r|
  by_cases hneg : 1 - δ - 2 * tail ≤ 0
  · have hle : (1 / 136 : ℝ) * (1 - δ - 2 * tail) *
        q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤ 0 := by
      have hpos : 0 ≤ q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) := by positivity
      nlinarith
    exact hle.trans (approxTraceNorm_nonneg _ _)
  push Not at hneg
  set Φ := rankDetDualMat F n a φ
  set N1 := ∑ r ∈ Finset.range (n + 1), |φ r|
  have hφn : φ n = 1 := phiDual_at_n hq1 hℓm hkn
  have hφk : φ k < 0 := phiDual_at_k_neg hq2 hℓm hkn
  have hN1_ge1 : 1 ≤ N1 := by
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have h1 := Finset.single_le_sum (f := fun r ↦ |φ r|) (fun _ _ ↦ abs_nonneg _) hmem
    rw [hφn, abs_one] at h1
    exact h1
  -- Spectral norm bound `eq:Phi-spectral`.
  have hspec_le : specNorm Φ ≤
      136 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹ := by
    set I : Finset F := ((Finset.univ : Finset F).erase 0).erase a
    have hsum_tri : ∀ (s : Finset F) (f : F → Matrix (Matrix (Fin n) (Fin n) F)
        (Matrix (Fin n) (Fin n) F) ℝ),
        specNorm (∑ b ∈ s, f b) ≤ ∑ b ∈ s, specNorm (f b) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [specNorm_zero]
      | insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb]
        exact (specNorm_add_le _ _).trans (add_le_add le_rfl ih)
    have hE_le := specNorm_rankDualMat_phiDual_le F hℓm hkn
    have hterm_le (b : F) (hb : b ∈ I) :
        specNorm ((φ n / (q - 1)) • (detBasisMat F n a - detBasisMat F n b)) ≤
        (N1 / (q - 1)) * (8 * q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2))) := by
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      rw [specNorm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < q - 1)]
      have hsp := (specNorm_detBasisMat_sub_le F hn1 hb0 ha).1.trans
        (specNorm_detBasisMat_sub_le F hn1 hb0 ha).2
      have hφn_le : |φ n| ≤ N1 := by rw [hφn, abs_one]; exact hN1_ge1
      have hdiv_le : |φ n| / (q - 1) ≤ N1 / (q - 1) :=
        div_le_div_of_nonneg_right hφn_le (by linarith)
      exact mul_le_mul hdiv_le hsp (specNorm_nonneg _) (by positivity)
    have hI_card : (I.card : ℝ) ≤ q - 1 := by
      have ha_mem : a ∈ (Finset.univ : Finset F).erase 0 :=
        Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      have hc : I.card ≤ Fintype.card F - 1 := by
        dsimp only [I]
        rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ]
        omega
      have hq_ge1 : 1 ≤ Fintype.card F := Fintype.card_pos
      have hR : (I.card : ℝ) ≤ ((Fintype.card F - 1 : ℕ) : ℝ) := by exact_mod_cast hc
      rwa [Nat.cast_sub hq_ge1, Nat.cast_one] at hR
    have hsum_le :
        specNorm (∑ b ∈ I, (φ n / (q - 1)) • (detBasisMat F n a - detBasisMat F n b)) ≤
        8 * N1 * q ^ (-((((n ^ 2 : ℕ) : ℝ) - 3) / 2)) * (q ^ (n ^ 2))⁻¹ := by
      have h1 : specNorm (∑ b ∈ I, (φ n / (q - 1)) • (detBasisMat F n a - detBasisMat F n b)) ≤
          (I.card : ℝ) * ((N1 / (q - 1)) * (8 * q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2)))) := by
        refine (hsum_tri I _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
      have h2 : (I.card : ℝ) * (N1 / (q - 1)) ≤ N1 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < q - 1)]
        have hN1_nn : 0 ≤ N1 := by linarith
        nlinarith
      have h3 : q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2)) =
          q ^ (-((((n ^ 2 : ℕ) : ℝ) - 3) / 2)) * (q ^ (n ^ 2))⁻¹ := by
        have hn2_ge1 : 1 ≤ n ^ 2 := by nlinarith
        have hsub : ((n ^ 2 - 1 : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub hn2_ge1, Nat.cast_one]
        rw [hsub, ← Real.rpow_natCast q (n ^ 2), ← Real.rpow_neg hq0.le, ← Real.rpow_add hq0]
        congr 1; ring
      calc specNorm (∑ b ∈ I, (φ n / (q - 1)) • (detBasisMat F n a - detBasisMat F n b))
          ≤ ((I.card : ℝ) * (N1 / (q - 1))) * (8 * q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2))) := by
            linarith
        _ ≤ N1 * (8 * q ^ (-(3 * ((n ^ 2 - 1 : ℕ) : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 8 * N1 * q ^ (-((((n ^ 2 : ℕ) : ℝ) - 3) / 2)) * (q ^ (n ^ 2))⁻¹ := by
            rw [h3]; ring
    have hexp_cmp :
        -((((n ^ 2 : ℕ) : ℝ) - 3) / 2) ≤ -(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) := by
      have hnat : 4 * (ℓ * (k - ℓ - m + 1)) ≤ (k + 1) ^ 2 := by
        have hle1 : k - ℓ - m + 1 ≤ k + 1 - ℓ := by omega
        have h1 : 4 * (ℓ * (k - ℓ - m + 1)) ≤ 4 * (ℓ * (k + 1 - ℓ)) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left ℓ hle1)
        have h2 : 4 * (ℓ * (k + 1 - ℓ)) ≤ (k + 1) ^ 2 := by
          have hsq : (2 * (ℓ : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 ≥ 0 := sq_nonneg _
          have hsub : ((k + 1 - ℓ : ℕ) : ℤ) = (k + 1 : ℤ) - ℓ := by omega
          have hz : 4 * ((ℓ : ℤ) * ((k + 1 - ℓ : ℕ) : ℤ)) ≤ ((k + 1 : ℕ) : ℤ) ^ 2 := by
            rw [hsub]; push_cast at hsq ⊢; nlinarith
          exact_mod_cast hz
        exact h1.trans h2
      have hkn_sq : (k + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h4le : 4 ≤ n ^ 2 := by nlinarith
      have hn_quad : n ^ 2 ≤ 4 * (n ^ 2 - 3) := by omega
      have htot : ℓ * (k - ℓ - m + 1) ≤ n ^ 2 - 3 := by omega
      have hR : ((ℓ * (k - ℓ - m + 1) : ℕ) : ℝ) ≤ ((n ^ 2 - 3 : ℕ) : ℝ) := by exact_mod_cast htot
      have hsub3 : ((n ^ 2 - 3 : ℕ) : ℝ) = ((n ^ 2 : ℕ) : ℝ) - 3 := by
        have : 3 ≤ n ^ 2 := by nlinarith
        rw [Nat.cast_sub this]; norm_num
      rw [Nat.cast_mul, hsub3] at hR
      linarith
    have hq_cmp : q ^ (-((((n ^ 2 : ℕ) : ℝ) - 3) / 2)) ≤
        q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le hexp_cmp
    have hsum_le2 :
        specNorm (∑ b ∈ I, (φ n / (q - 1)) • (detBasisMat F n a - detBasisMat F n b)) ≤
        8 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹ :=
      hsum_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hq_cmp (by linarith)) (by positivity))
    calc specNorm Φ
        ≤ specNorm (rankDualMat F n φ) +
          specNorm (∑ b ∈ I, (φ n / (q - 1)) • (detBasisMat F n a - detBasisMat F n b)) :=
          specNorm_add_le _ _
      _ ≤ 128 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹ +
          8 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹ :=
          add_le_add hE_le hsum_le2
      _ = 136 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹ := by
          ring
  -- Helper sums over `det(A + B) = a` and `rk(A + B) < n`.
  have hsum_det_a :
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if (A + B).det = a then Φ A B else 0) = φ n := by
    have hSL_pos : (0 : ℝ) < #{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} := by
      exact_mod_cast card_SL_pos F n
    rw [← Fintype.sum_prod_type']
    have hpt (p : Matrix (Fin n) (Fin n) F × Matrix (Fin n) (Fin n) F) :
        (if (p.1 + p.2).det = a then Φ p.1 p.2 else 0) =
        if (p.1 + p.2).det = a then
          φ n * (q ^ (n ^ 2) * (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ))⁻¹
        else 0 := by
      split_ifs with h
      · dsimp only [Φ]
        rw [rankDetDualMat_apply F hn1 ha φ]
        simp [h, ha, q]
      · rfl
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_pairs_det_eq F hn1 ha]
    push_cast
    have hne : q ^ (n ^ 2) * (#{Z : Matrix (Fin n) (Fin n) F | Z.det = 1} : ℝ) ≠ 0 :=
      (mul_pos (pow_pos hq0 _) hSL_pos).ne'
    dsimp only [q] at hne ⊢
    field_simp [hne]
  have hsum_abs_det_a :
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if (A + B).det = a then |Φ A B| else 0) = |φ n| := by
    have h1 : ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if (A + B).det = a then |Φ A B| else 0) =
        ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if (A + B).det = a then Φ A B else 0) := by
      refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
      split_ifs with h
      · dsimp only [Φ]
        rw [rankDetDualMat_apply F hn1 ha φ]
        simp only [h, ha, ↓reduceIte, hφn, one_mul]
        exact abs_of_nonneg (by positivity)
      · rfl
    rw [h1, hsum_det_a, hφn, abs_one]
  -- `‖Φ‖₁ = ‖φ‖₁` (`eq:Phi-ell1`).
  have hΦ_l1 : l1Norm Φ = N1 := by
    rw [l1Norm_eq_sum]
    have hsplit (A B : Matrix (Fin n) (Fin n) F) :
        ‖Φ A B‖ = (if (A + B).det = a then |Φ A B| else 0) +
          ∑ r ∈ Finset.range n, if (A + B).rank = r then |rankDualMat F n φ A B| else 0 := by
      dsimp only [Φ]
      rw [Real.norm_eq_abs, rankDetDualMat_apply F hn1 ha φ]
      by_cases h0 : (A + B).det = 0
      · have ha0 : (0 : F) ≠ a := ha.symm
        have hr_lt : (A + B).rank < n := by
          have hle : (A + B).rank ≤ n := by
            simpa [Matrix.rank, finrank_fin_fun] using
              Submodule.finrank_le (LinearMap.range (A + B).mulVecLin)
          have hne : (A + B).rank ≠ n := fun h ↦ (rank_eq_iff_det_ne_zero (A + B)).mp h h0
          omega
        simp only [h0, ha0, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (A + B).rank]
        · simp
        · intro r _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_range.mpr hr_lt) h
      · have hr_eq : (A + B).rank = n := (rank_eq_iff_det_ne_zero (A + B)).mpr h0
        have hsum0 : ∑ r ∈ Finset.range n,
            (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have : r < n := Finset.mem_range.mp hr
          simp [hr_eq, show n ≠ r by omega]
        rw [hsum0, add_zero]
        by_cases hda : (A + B).det = a
        · simp only [hda, ↓reduceIte]
        · simp [h0, hda]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hsum_abs_det_a]
    have hlt_sum :
        ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
          ∑ r ∈ Finset.range n, (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) =
        ∑ r ∈ Finset.range n, |φ r| := by
      calc ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
              ∑ r ∈ Finset.range n, (if (A + B).rank = r then |rankDualMat F n φ A B| else 0)
          = ∑ A : Matrix (Fin n) (Fin n) F, ∑ r ∈ Finset.range n, ∑ B : Matrix (Fin n) (Fin n) F,
              (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r ∈ Finset.range n, ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
              (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) := Finset.sum_comm
        _ = ∑ r ∈ Finset.range n, |φ r| :=
            Finset.sum_congr rfl fun r hr ↦
              sum_abs_rankDualMat_of_rank F (by have := Finset.mem_range.mp hr; omega) φ
    rw [hlt_sum, show N1 = ∑ r ∈ Finset.range (n + 1), |φ r| from rfl, Finset.sum_range_succ,
      add_comm]
  have hΦ_ne : Φ ≠ 0 := by
    intro h0; have : l1Norm Φ = 0 := by simp [h0, l1Norm_eq_sum]
    linarith
  have hspec_pos : 0 < specNorm Φ := specNorm_pos_of_ne_zero hΦ_ne
  -- Correlation over `dom F` (`eq:sum-over-domG`).
  have hdom :
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (match rankDetProblem F n k a A B with | some b => signVal b * Φ A B | none => 0) =
      φ n - φ k := by
    have hpt (A B : Matrix (Fin n) (Fin n) F) :
        (match rankDetProblem F n k a A B with | some b => signVal b * Φ A B | none => 0) =
        (if (A + B).det = a then Φ A B else 0) -
        (if (A + B).rank = k then rankDualMat F n φ A B else 0) := by
      simp only [rankDetProblem_apply, rankDetFn_apply]
      by_cases hk : (A + B).rank = k
      · have hdet0 : (A + B).det = 0 := by
          by_contra hne
          have := (rank_eq_iff_det_ne_zero (A + B)).mpr hne
          omega
        have hda : (A + B).det ≠ a := hdet0.symm ▸ ha.symm
        simp only [hk, ↓reduceIte, hda, signVal_false, neg_one_mul, zero_sub]
        dsimp only [Φ]
        rw [rankDetDualMat_apply F hn1 ha φ]
        simp [hdet0]
      · by_cases hda : (A + B).det = a
        · simp [hk, hda, signVal_true]
        · simp [hk, hda]
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [hsum_det_a, sum_rankDualMat_of_rank F hkn.le φ]
  -- Tail mass outside `dom F` (`eq:sum-over-complement-domG`).
  have hcomp :
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if rankDetProblem F n k a A B = none then |Φ A B| else 0) = tail := by
    have hpt (A B : Matrix (Fin n) (Fin n) F) :
        (if rankDetProblem F n k a A B = none then |Φ A B| else 0) =
        ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
          if (A + B).rank = r then |rankDualMat F n φ A B| else 0 := by
      have hle : (A + B).rank ≤ n := by
        simpa [Matrix.rank, finrank_fin_fun] using
          Submodule.finrank_le (LinearMap.range (A + B).mulVecLin)
      simp only [rankDetProblem_apply, rankDetFn_apply]
      by_cases hk : (A + B).rank = k
      · simp only [hk, ↓reduceIte, reduceCtorEq]
        symm; refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [Ne.symm hne]
      · by_cases hda : (A + B).det = a
        · have hrn : (A + B).rank = n := (rank_eq_iff_det_ne_zero (A + B)).mpr (hda.symm ▸ ha)
          simp only [hk, hda, ↓reduceIte, reduceCtorEq]
          symm; refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hne : r ≠ n := (Finset.mem_erase.mp hr).1
          simp [hrn, Ne.symm hne]
        · simp only [hk, hda, ↓reduceIte]
          by_cases h0 : (A + B).det = 0
          · have hr_lt : (A + B).rank < n := by
              have hne : (A + B).rank ≠ n := fun h ↦ (rank_eq_iff_det_ne_zero (A + B)).mp h h0
              omega
            dsimp only [Φ]
            rw [rankDetDualMat_apply F hn1 ha φ]
            simp only [h0, ↓reduceIte]
            have hmem : (A + B).rank ∈ ((Finset.range (n + 1)).erase k).erase n :=
              Finset.mem_erase.mpr ⟨by omega,
                Finset.mem_erase.mpr ⟨hk, Finset.mem_range.mpr (by omega)⟩⟩
            rw [Finset.sum_eq_single (A + B).rank]
            · simp
            · intro r _ hne; simp [Ne.symm hne]
            · intro h; exact absurd hmem h
          · have hrn : (A + B).rank = n := (rank_eq_iff_det_ne_zero (A + B)).mpr h0
            dsimp only [Φ]
            rw [rankDetDualMat_apply F hn1 ha φ]
            simp only [h0, hda, ↓reduceIte, abs_zero]
            symm; refine Finset.sum_eq_zero fun r hr ↦ ?_
            have hne : r ≠ n := (Finset.mem_erase.mp hr).1
            simp [hrn, Ne.symm hne]
    simp_rw [hpt]
    calc ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
            ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
              (if (A + B).rank = r then |rankDualMat F n φ A B| else 0)
        = ∑ A : Matrix (Fin n) (Fin n) F,
            ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
              ∑ B : Matrix (Fin n) (Fin n) F,
                (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
            ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
              (if (A + B).rank = r then |rankDualMat F n φ A B| else 0) := Finset.sum_comm
      _ = tail := Finset.sum_congr rfl fun r hr ↦ sum_abs_rankDualMat_of_rank F
          (by have := Finset.mem_range.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2
              omega) φ
  have hN1_split : N1 = |φ n| + |φ k| + tail := by
    have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
    have hk_mem : k ∈ (Finset.range (n + 1)).erase n :=
      Finset.mem_erase.mpr ⟨hkn.ne, Finset.mem_range.mpr (by omega)⟩
    have h1 := Finset.add_sum_erase (Finset.range (n + 1)) (fun r ↦ |φ r|) hn_mem
    have h2 := Finset.add_sum_erase ((Finset.range (n + 1)).erase n) (fun r ↦ |φ r|) hk_mem
    have heq : ((Finset.range (n + 1)).erase n).erase k =
        ((Finset.range (n + 1)).erase k).erase n := Finset.erase_right_comm
    rw [heq] at h2
    dsimp only [N1, tail]
    linarith
  have hnum_ge : (1 - δ - 2 * tail) * N1 ≤
      (∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (match rankDetProblem F n k a A B with | some b => signVal b * Φ A B | none => 0)) -
      δ * l1Norm Φ -
      ∑ A : Matrix (Fin n) (Fin n) F, ∑ B : Matrix (Fin n) (Fin n) F,
        (if rankDetProblem F n k a A B = none then |Φ A B| else 0) := by
    rw [hdom, hΦ_l1, hcomp]
    have habs_n : |φ n| = φ n := by rw [hφn, abs_one]
    have habs_k : |φ k| = -φ k := abs_of_neg hφk
    have htail_nn : 0 ≤ tail := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  have hwit := approxTraceNorm_ge_of_witness (rankDetProblem F n k a) hδ hΦ_ne
  refine le_trans ?_ hwit
  rw [approxTraceWitnessVal_eq_div]
  calc (1 / 136 : ℝ) * (1 - δ - 2 * tail) *
          q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)
      = ((1 - δ - 2 * tail) * N1) /
          (136 * N1 * q ^ (-(((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2)) * (q ^ (n ^ 2))⁻¹) := by
        have hN1_ne : N1 ≠ 0 := by linarith
        have hqpow_ne : q ^ (n ^ 2) ≠ 0 := (pow_pos hq0 _).ne'
        rw [Real.rpow_neg hq0.le]
        field_simp [hN1_ne, hqpow_ne, (Real.rpow_pos_of_pos hq0 _).ne']
    _ ≤ ((1 - δ - 2 * tail) * N1) / specNorm Φ :=
        div_le_div_of_nonneg_left (mul_nonneg hneg.le (by linarith)) hspec_pos hspec_le
    _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hspec_pos.le

/-- **Approximate trace norm lower bound for `RANKDET_{k, a}`** (`thm:RANK-vs-DET-trace-norm`,
`eq:G-m-l-trace-norm`, `ff-rank.tex:3774`). -/
theorem approxTraceNorm_rankDetProblem_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k ℓ m : ℕ} (hk1 : 1 ≤ k) (hℓm : ℓ + m ≤ k) (hkn : k < n) {a : F} (ha : a ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := Fintype.card F
    (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) *
      q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤
      approxTraceNorm (rankDetProblem F n k a) δ := by
  intro q
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  by_cases hneg : 1 - δ - 64 / q ^ (m + 1) ≤ 0
  · have hle : (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) *
        q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) ≤ 0 := by
      have hpos : 0 ≤ q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) := by positivity
      nlinarith
    exact hle.trans (approxTraceNorm_nonneg _ _)
  push Not at hneg
  have htail := sum_abs_phiDual_tail_le hq2 hℓm hkn
  have htail' : 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |phiDual q n k ℓ m r| ≤
      64 / q ^ (m + 1) := by
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv] at htail
    have h2 : 2 * (32 / q ^ (m + 1)) = 64 / q ^ (m + 1) := by ring
    linarith
  have hint := approxTraceNorm_rankDetProblem_intermediate F hk1 hℓm hkn ha hδ
  refine le_trans ?_ hint
  have hfac : (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) ≤
      (1 / 136 : ℝ) * (1 - δ - 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
        |phiDual q n k ℓ m r|) := by nlinarith
  have hpos : 0 ≤ q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2) := by positivity
  calc (1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1)) *
          q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)
      = ((1 / 150 : ℝ) * (1 - δ - 64 / q ^ (m + 1))) *
          (q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)) := by ring
    _ ≤ ((1 / 136 : ℝ) * (1 - δ - 2 * ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n,
          |phiDual q n k ℓ m r|)) *
          (q ^ (((ℓ : ℝ) * ((k - ℓ - m + 1 : ℕ) : ℝ)) / 2) * q ^ (n ^ 2)) :=
        mul_le_mul_of_nonneg_right hfac hpos
    _ = _ := by ring

/-- **Alternative approximate trace norm lower bound for `RANKDET_{k, a}`**
(`thm:RANK-vs-DET-trace-norm`, `eq:G-m-l-trace-norm-alt`, `ff-rank.tex:3775`). -/
theorem approxTraceNorm_rankDetProblem_ge_alt (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) {a : F} (ha : a ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : ℝ := Fintype.card F
    ((1 - δ) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) ≤
      approxTraceNorm (rankDetProblem F n k a) δ := by
  intro q
  have hq0 : 0 < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos (α := F)
  by_cases hneg : 1 - δ ≤ 0
  · have hle : ((1 - δ) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) ≤ 0 := by
      have hpos : 0 ≤ q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) := by positivity
      nlinarith
    exact hle.trans (approxTraceNorm_nonneg _ _)
  push Not at hneg
  have hint := approxTraceNorm_rankDetProblem_intermediate F hk1 (ℓ := k) (m := 0)
    (by omega) hkn ha hδ
  have htail0 : ∑ r ∈ ((Finset.range (n + 1)).erase k).erase n, |phiDual q n k k 0 r| = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    simp only [Finset.mem_erase, Finset.mem_range] at hr
    rw [phiDual_eq_zero (by omega) (by omega) hr.2.1 hr.1, abs_zero]
  have hexp : ((k : ℝ) * ((k - k - 0 + 1 : ℕ) : ℝ)) / 2 = (k : ℝ) / 2 := by simp
  dsimp only at hint
  rw [htail0, hexp] at hint
  refine le_trans ?_ hint
  have hpos : 0 ≤ q ^ ((k : ℝ) / 2) * q ^ (n ^ 2) := by positivity
  have hfac : (1 - δ) / 150 ≤ (1 / 136 : ℝ) * (1 - δ - 2 * 0) := by linarith
  calc ((1 - δ) / 150) * q ^ ((k : ℝ) / 2) * q ^ (n ^ 2)
      = ((1 - δ) / 150) * (q ^ ((k : ℝ) / 2) * q ^ (n ^ 2)) := by ring
    _ ≤ ((1 / 136 : ℝ) * (1 - δ - 2 * 0)) * (q ^ ((k : ℝ) / 2) * q ^ (n ^ 2)) :=
        mul_le_mul_of_nonneg_right hfac hpos
    _ = _ := by ring

/-- **Quantum lower bound for rank versus determinant** (`thm:RANKDET-intro`,
`ff-rank.tex:640, 3917`): there is an absolute constant `c > 0` such that for every finite field
`F`, every `a ∈ F \ {0}`, and `k < n`,
`Q^*_{1/2 - 1/(4 |F|^{k/3})}(RANKDET_{k, a}^{F, n}) ≥ c (1 + k^2 log₂ |F|)`. -/
theorem qcc_rankDetProblem_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n k : ℕ},
      k < n → ∀ {a : F}, a ≠ 0 →
      (Nat.ceil (c * (1 + (k : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
        qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3)))
          (rankDetProblem F n k a) := by
  refine ⟨1 / 5000, by norm_num, fun F _ _ _ n k hkn a ha ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hεlt : 1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3)) < 1 / 2 := by
    have : (0 : ℝ) < 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3)) := by positivity
    linarith
  have h1bit : (1 : ℕ∞) ≤
      qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((k : ℝ) / 3))) (rankDetProblem F n k a) := by
    have hD_rk : (scaleFirstDiag hn1 a).rank = n :=
      (rank_eq_iff_det_ne_zero _).mpr (by rw [det_scaleFirstDiag]; exact ha)
    refine one_le_qcc_of_flips hεlt
      (x₁ := rankNormalForm F n n k) (x₂ := scaleFirstDiag hn1 a) (y₀ := 0)
      (x₀ := 0) (y₁ := rankNormalForm F n n k) (y₂ := scaleFirstDiag hn1 a) ?_ ?_
    · simp [rankDetProblem_apply, rankDetFn_apply, rank_rankNormalForm F hkn.le, hD_rk, hkn.ne',
        det_scaleFirstDiag]
    · simp [rankDetProblem_apply, rankDetFn_apply, rank_rankNormalForm F hkn.le, hD_rk, hkn.ne',
        det_scaleFirstDiag]
  by_cases hk0 : k = 0
  · subst hk0
    have hceil :
        Nat.ceil ((1 / 5000 : ℝ) * (1 + ((0 : ℕ) : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) = 1 := by
      have : (1 / 5000 : ℝ) * (1 + ((0 : ℕ) : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) =
          1 / 5000 := by
        push_cast; ring
      rw [this]
      exact Nat.ceil_eq_iff (by norm_num) |>.mpr (by norm_num)
    rw [hceil]
    exact h1bit
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    exact qcc_ge_of_rank_approxTraceNorm_bounds F hkn (rankDetProblem F n k a) h1bit
      (fun {ℓ m} hℓm {δ} hδ ↦ approxTraceNorm_rankDetProblem_ge F hk1 hℓm hkn ha hδ)
      (fun {δ} hδ ↦ approxTraceNorm_rankDetProblem_ge_alt F hk1 hkn ha hδ)

/-- **Quantum lower bound for the unrestricted determinant problem** (`thm:DET-intro`,
`ff-rank.tex:612, 3939`): there is an absolute constant `c > 0` such that for every finite field
`F`, every pair of distinct elements `a, b ∈ F`, and every `n ≥ 2`,
`Q^*_{1/2 - 1/(4 |F|^{(n - 1)/3})}(DET_{a, b}^{F, n}) ≥ c n^2 log₂ |F|`. -/
theorem qcc_detProblem_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ},
      2 ≤ n → ∀ {a b : F}, a ≠ b →
      (Nat.ceil (c * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) : ℕ∞) ≤
        qcc (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3)))
          (detProblem F n a b) := by
  obtain ⟨c0, hc0, hrankdet⟩ := qcc_rankDetProblem_ge
  refine ⟨min (c0 / 4) (1 / 288), by positivity, fun F _ _ _ n hn2 a b hab ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hlog2_nn : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) hq1.le
  have hnm1 : n - 1 < n := by omega
  have hn_sq : (n : ℝ) ^ 2 ≤ 4 * ((n - 1 : ℕ) : ℝ) ^ 2 := by
    have : n ≤ 2 * (n - 1) := by omega
    have hR : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := hab.symm
    have hred : CommReduces (rankDetProblem F n (n - 1) b) (detProblem F n 0 b) := by
      refine ⟨id, id, fun A B c h ↦ ?_⟩
      simp only [rankDetProblem_apply, rankDetFn_apply, detProblem_apply, detFn_apply, id_eq] at h ⊢
      split_ifs at h with h1 h2
      · cases h
        have hdet0 : (A + B).det = 0 := by
          by_contra hne; have := (rank_eq_iff_det_ne_zero (A + B)).mpr hne; omega
        simp [hdet0]
      · cases h
        simp [h2, hb0]
    have hbd := (hrankdet F hnm1 hb0).trans (qcc_le_of_reduction hred)
    refine le_trans ?_ hbd
    exact_mod_cast Nat.ceil_mono (by
      have hc_le : min (c0 / 4) (1 / 288) ≤ c0 / 4 := min_le_left _ _
      have h1 : (c0 / 4) * (n : ℝ) ^ 2 * Real.logb 2 q ≤
          c0 * (1 + ((n - 1 : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := by
        have hmul := mul_le_mul_of_nonneg_right hn_sq hlog2_nn
        nlinarith
      have h2 : min (c0 / 4) (1 / 288) * (n : ℝ) ^ 2 * Real.logb 2 q ≤
          (c0 / 4) * (n : ℝ) ^ 2 * Real.logb 2 q := by
        have hfac : 0 ≤ (n : ℝ) ^ 2 * Real.logb 2 q := by positivity
        nlinarith
      dsimp only [q] at h1 h2 ⊢
      push_cast at h1 h2 ⊢
      linarith)
  · by_cases hb0 : b = 0
    · subst hb0
      have hred : CommReduces (rankDetProblem F n (n - 1) a)
          (fun A B ↦ (detProblem F n a 0 A B).map (! ·)) := by
        refine ⟨id, id, fun A B c h ↦ ?_⟩
        simp only [rankDetProblem_apply, rankDetFn_apply, detProblem_apply, detFn_apply,
          id_eq] at h ⊢
        split_ifs at h with h1 h2
        · cases h
          have hdet0 : (A + B).det = 0 := by
            by_contra hne; have := (rank_eq_iff_det_ne_zero (A + B)).mpr hne; omega
          simp [hdet0, Ne.symm ha0]
        · cases h
          simp [h2]
      have hbd := (hrankdet F hnm1 ha0).trans
        ((qcc_le_of_reduction hred).trans (le_of_eq (qcc_neg _ _)))
      refine le_trans ?_ hbd
      exact_mod_cast Nat.ceil_mono (by
        have hc_le : min (c0 / 4) (1 / 288) ≤ c0 / 4 := min_le_left _ _
        have h1 : (c0 / 4) * (n : ℝ) ^ 2 * Real.logb 2 q ≤
            c0 * (1 + ((n - 1 : ℕ) : ℝ) ^ 2 * Real.logb 2 q) := by
          have hmul := mul_le_mul_of_nonneg_right hn_sq hlog2_nn
          nlinarith
        have h2 : min (c0 / 4) (1 / 288) * (n : ℝ) ^ 2 * Real.logb 2 q ≤
            (c0 / 4) * (n : ℝ) ^ 2 * Real.logb 2 q := by
          have hfac : 0 ≤ (n : ℝ) ^ 2 * Real.logb 2 q := by positivity
          nlinarith
        dsimp only [q] at h1 h2 ⊢
        push_cast at h1 h2 ⊢
        linarith)
    · -- Both `a` and `b` nonzero: combine `qcc_detProblem_nonzero_ge` with `1 ≤ P.cost`.
      set γ : ℝ := 1 / (2 * q ^ (((n - 1 : ℕ) : ℝ) / 3))
      have hγ0 : 0 < γ := by dsimp only [γ]; positivity
      have hγ1 : γ < 1 := by
        dsimp only [γ]
        have hge : (1 : ℝ) ≤ q ^ (((n - 1 : ℕ) : ℝ) / 3) :=
          Real.one_le_rpow hq1.le (by positivity)
        rw [div_lt_one (by positivity)]; linarith
      have hε_eq : (1 - γ) / 2 = 1 / 2 - 1 / (4 * q ^ (((n - 1 : ℕ) : ℝ) / 3)) := by
        dsimp only [γ]; ring
      have hn1 : 1 ≤ n := by omega
      have h1bit : (1 : ℕ∞) ≤ qcc ((1 - γ) / 2) (detProblem F n a b) := by
        refine one_le_qcc_of_flips (by linarith)
          (x₁ := scaleFirstDiag hn1 a) (x₂ := scaleFirstDiag hn1 b) (y₀ := 0)
          (x₀ := 0) (y₁ := scaleFirstDiag hn1 a) (y₂ := scaleFirstDiag hn1 b) ?_ ?_
        · simp [detProblem_apply, detFn_apply, det_scaleFirstDiag, hab.symm]
        · simp [detProblem_apply, detFn_apply, det_scaleFirstDiag, hab.symm]
      rw [← hε_eq]
      refine le_qcc_of_forall fun P hP ↦ ?_
      have hP1 : (1 : ℝ) ≤ (P.cost : ℝ) := by
        exact_mod_cast h1bit.trans (qcc_le_cost hP)
      have hnz := qcc_detProblem_nonzero_ge F hn1 ha0 hb0 hab hγ0 hγ1 P hP
      have hlog12γ : Real.logb 2 (12 / γ) ≤ 5 + (((n - 1 : ℕ) : ℝ) / 3) * Real.logb 2 q := by
        have h12γ : 12 / γ = 24 * q ^ (((n - 1 : ℕ) : ℝ) / 3) := by
          dsimp only [γ]
          field_simp [(Real.rpow_pos_of_pos hq0 _).ne']
          ring
        rw [h12γ, Real.logb_mul (by norm_num) (by positivity),
          Real.logb_rpow_eq_mul_logb_of_pos hq0]
        have hlog24 : Real.logb 2 24 ≤ 5 := by
          calc Real.logb 2 24 ≤ Real.logb 2 ((2 : ℝ) ^ (5 : ℕ)) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
            _ = 5 := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        linarith
      have hquad : (1 / 48 : ℝ) * (n : ℝ) ^ 2 ≤
          (1 / 4 : ℝ) * (((n ^ 2 : ℕ) : ℝ) - 3) - (1 / 2 : ℝ) * (((n - 1 : ℕ) : ℝ) / 3) := by
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub hn1, Nat.cast_one]
        rw [hsub, Nat.cast_pow]
        nlinarith
      have hnz2 : (1 / 48 : ℝ) * (n : ℝ) ^ 2 * Real.logb 2 q - 5 / 2 ≤ (P.cost : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hquad hlog2_nn
        linarith
      have hcost_ge : (1 / 288 : ℝ) * (n : ℝ) ^ 2 * Real.logb 2 q ≤ (P.cost : ℝ) := by
        by_cases hsmall : (1 / 48 : ℝ) * (n : ℝ) ^ 2 * Real.logb 2 q ≤ 5
        · linarith
        · linarith
      have hfinal : min (c0 / 4) (1 / 288) * (n : ℝ) ^ 2 * Real.logb 2 q ≤ (P.cost : ℝ) := by
        have hc_le : min (c0 / 4) (1 / 288) ≤ 1 / 288 := min_le_right _ _
        have hfac : 0 ≤ (n : ℝ) ^ 2 * Real.logb 2 q := by positivity
        nlinarith
      exact_mod_cast Nat.ceil_le.mpr hfinal

end RankDetAndDet

/-! ### Sections 1.5 & 1.6: Multiparty NIH and bilinear query lower bounds -/

section MultipartyAndBLQLower

/-- `t`-party matrix rank problem `RANK_{r, R}^{F, n, m, t}(M_1, ..., M_t)` (`ff-rank.tex:944`). -/
noncomputable def rankProblemMulti (F : Type*) [Field F] (n m r R t : ℕ)
    (M : Fin t → Matrix (Fin n) (Fin m) F) : Option Bool :=
  rankFn F n m r R (∑ k : Fin t, M k)

/-- `t`-party determinant problem `DET_{a, b}^{F, n, t}(M_1, ..., M_t)` (`ff-rank.tex:958`). -/
def detProblemMulti (F : Type*) [Field F] [DecidableEq F] (n : ℕ) (a b : F) (t : ℕ)
    (M : Fin t → Matrix (Fin n) (Fin n) F) : Option Bool :=
  detFn F n a b (∑ k : Fin t, M k)

/-- `t`-party rank-vs-determinant problem `RANKDET_{r, a}^{F, n, t}` (`ff-rank.tex:973`). -/
noncomputable def rankDetProblemMulti (F : Type*) [Field F] [DecidableEq F] (n r : ℕ) (a : F)
    (t : ℕ) (M : Fin t → Matrix (Fin n) (Fin n) F) : Option Bool :=
  rankDetFn F n r a (∑ k : Fin t, M k)

/-- Amplification of two-party randomized communication complexity for partial Boolean functions
from error `1 / 3` to error `1 / 4`: `R_{1/4}(F) ≤ 24 * R_{1/3}(F)`. -/
private theorem rcc_quarter_le_mul_one_third {X Y : Type*} (F : X → Y → Option Bool) :
    rcc (1 / 4) F ≤ 24 * rcc (1 / 3) F := by
  cases htop : rcc (1 / 3) F using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by norm_num)]
    exact le_top
  | coe c =>
    obtain ⟨μ, hsol, hdepth⟩ := rcc_le_iff.mp htop.le
    have hamp_sol : (μ.amplify 12).Solves (1 / 4) (partialRel F) Set.univ Set.univ := by
      rw [publicCoin_solves_partialRel_iff (by norm_num)]
      intro x y b hF
      have hpt : μ.Solves (1 / 3) (fun _ _ b' ↦ b = b') ({x} : Set X) ({y} : Set Y) := by
        intro x' hx' y' hy'
        rw [Set.mem_singleton_iff] at hx' hy'
        rw [hx', hy']
        have hx := (publicCoin_solves_partialRel_iff (by norm_num)).mp hsol x y b hF
        have hset : {p : Protocol X Y Bool | ¬(b = p.run x y)} =
            {p : Protocol X Y Bool | p.run x y ≠ b} := by
          ext p; simp [eq_comm]
        simpa [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hset] using hx
      have hamp := PublicCoin.Solves.amplify (f := fun _ _ ↦ b) hpt (by norm_num) 12
      have hxy := hamp x (Set.mem_singleton x) y (Set.mem_singleton y)
      have hset : {p : Protocol X Y Bool | ¬(b = p.run x y)} =
          {p : Protocol X Y Bool | p.run x y ≠ b} := by
        ext p; simp [eq_comm]
      have hpow : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 12 ≤ 1 / 4 := by norm_num
      have hx' : ((μ.amplify 12).toOuterMeasure {p | p.run x y ≠ b}).toReal ≤
          (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 12 := by
        simpa [PublicCoin.errorProb, Cslib.Probability.PMF.errorProb, hset] using hxy
      exact hx'.trans hpow
    have hamp_depth : (μ.amplify 12).depth ≤ (24 * c : ℕ) := by
      have h1 := PublicCoin.depth_amplify_le hdepth 12
      have heq : (2 : ℕ∞) * (12 : ℕ) * (c : ℕ∞) = ((24 * c : ℕ) : ℕ∞) := by push_cast; ring
      exact h1.trans_eq heq
    calc rcc (1 / 4) F ≤ (μ.amplify 12).depth := rcc_le_depth hamp_sol
      _ ≤ (24 * c : ℕ) := hamp_depth
      _ = 24 * (c : ℕ∞) := by norm_cast

/-- Helper converting a two-party quantum lower bound at error `1 / 4` into a `t`-party NIH
lower bound at error `1 / 3` via `rcc_quarter_le_mul_one_third`, `qcc_le_two_mul_rcc`, and
`nihRcc_one_third_ge`. -/
private theorem nihRcc_one_third_ge_of_qcc {X : Type*} [AddCommGroup X] [Finite X]
    {f : X → Option Bool} {t : ℕ} (ht : 2 ≤ t) {L : ℝ}
    (hq : (Nat.ceil L : ℕ∞) ≤ qcc (1 / 4) (fun a b : X ↦ f (a + b))) :
    (Nat.ceil ((t : ℝ) * L / 18432) : ℕ∞) ≤
      nihRcc (1 / 3) (fun x : Fin t → X ↦ f (∑ k : Fin t, x k)) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have h1 : (Nat.ceil L : ℕ∞) ≤ 48 * rcc (1 / 3) (fun a b : X ↦ f (a + b)) := by
    calc (Nat.ceil L : ℕ∞)
        ≤ qcc (1 / 4) (fun a b : X ↦ f (a + b)) := hq
      _ ≤ 2 * rcc (1 / 4) (fun a b : X ↦ f (a + b)) :=
          qcc_le_two_mul_rcc (by norm_num : (0 : ℝ) ≤ 1 / 4)
      _ ≤ 2 * (24 * rcc (1 / 3) (fun a b : X ↦ f (a + b))) :=
          mul_le_mul_right (rcc_quarter_le_mul_one_third _) 2
      _ = 48 * rcc (1 / 3) (fun a b : X ↦ f (a + b)) := by rw [← mul_assoc]; norm_num
  have h2 := nihRcc_one_third_ge f ht
  cases htop : nihRcc (1 / 3) (fun x : Fin t → X ↦ f (∑ k : Fin t, x k)) using ENat.recTopCoe with
  | top => exact le_top
  | coe c =>
    rw [htop] at h2
    have hcomb : (t : ℕ∞) * (Nat.ceil L : ℕ∞) ≤ 18432 * (c : ℕ∞) := by
      calc (t : ℕ∞) * (Nat.ceil L : ℕ∞)
          ≤ (t : ℕ∞) * (48 * rcc (1 / 3) (fun a b : X ↦ f (a + b))) := mul_le_mul_right h1 _
        _ = 48 * ((t : ℕ∞) * rcc (1 / 3) (fun a b : X ↦ f (a + b))) := by ring
        _ ≤ 48 * (384 * (c : ℕ∞)) := mul_le_mul_right h2 48
        _ = 18432 * (c : ℕ∞) := by rw [← mul_assoc]; norm_num
    have hnat : t * Nat.ceil L ≤ 18432 * c := by exact_mod_cast hcomb
    have hreal : (t : ℝ) * L / 18432 ≤ (c : ℝ) := by
      have hR : (t : ℝ) * (Nat.ceil L : ℝ) ≤ 18432 * (c : ℝ) := by exact_mod_cast hnat
      have hLle : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
      have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    exact_mod_cast Nat.ceil_le.mpr hreal

/-- **Multiparty NIH lower bound for matrix rank** (`thm:multiparty-rank`, `ff-rank.tex:950`):
`R_{1/3}(RANK_{r, R}^{F, n, m, t}) ≥ c (t + t r^2 log₂ |F|)`. -/
theorem nihRcc_rankProblemMulti_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m r R t : ℕ},
      r < R → R ≤ min n m → 2 ≤ t →
      (Nat.ceil (c * ((t : ℝ) + (t : ℝ) * (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
        nihRcc (1 / 3) (rankProblemMulti F n m r R t) := by
  obtain ⟨c0, hc0, hq⟩ := qcc_rankProblem_ge
  refine ⟨c0 / 18432, by positivity, fun F _ _ n m r R t hrR hRmin ht ↦ ?_⟩
  have h1 := (hq F hrR hRmin).2
  have hres := nihRcc_one_third_ge_of_qcc (f := rankFn F n m r R) ht h1
  have heq : (c0 / 18432) * ((t : ℝ) + (t : ℝ) * (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) =
      (t : ℝ) * (c0 * (1 + (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) / 18432 := by ring
  rw [heq]
  exact hres

/-- **Multiparty NIH lower bound for determinant** (`thm:multiparty-det`, `ff-rank.tex:964`):
`R_{1/3}(DET_{a, b}^{F, n, t}) ≥ c t n^2 log₂ |F|`. -/
theorem nihRcc_detProblemMulti_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n t : ℕ},
      2 ≤ n → 2 ≤ t → ∀ {a b : F}, a ≠ b →
      (Nat.ceil (c * (t : ℝ) * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) : ℕ∞) ≤
        nihRcc (1 / 3) (detProblemMulti F n a b t) := by
  obtain ⟨c0, hc0, hq⟩ := qcc_detProblem_ge
  refine ⟨c0 / 18432, by positivity, fun F _ _ _ n t hn2 ht a b hab ↦ ?_⟩
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3) :=
    Real.one_le_rpow hq1.le (by positivity)
  have hquarter : (Nat.ceil (c0 * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) : ℕ∞) ≤
      qcc (1 / 4) (detProblem F n a b) := by
    refine (hq F hn2 hab).trans (qcc_anti ?_ _)
    have : 1 / (4 * (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hres := nihRcc_one_third_ge_of_qcc (f := detFn F n a b) ht hquarter
  have heq : (c0 / 18432) * (t : ℝ) * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F) =
      (t : ℝ) * (c0 * (n : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) / 18432 := by ring
  rw [heq]
  exact hres

/-- **Multiparty NIH lower bound for rank versus determinant** (`thm:multiparty-rankdet`,
`ff-rank.tex:980`): `R_{1/3}(RANKDET_{r, a}^{F, n, t}) ≥ c (t + t r^2 log₂ |F|)`. -/
theorem nihRcc_rankDetProblemMulti_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n r t : ℕ},
      r < n → 2 ≤ t → ∀ {a : F}, a ≠ 0 →
      (Nat.ceil (c * ((t : ℝ) + (t : ℝ) * (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
        nihRcc (1 / 3) (rankDetProblemMulti F n r a t) := by
  obtain ⟨c0, hc0, hq⟩ := qcc_rankDetProblem_ge
  refine ⟨c0 / 18432, by positivity, fun F _ _ _ n r t hrn ht a ha ↦ ?_⟩
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((r : ℝ) / 3) :=
    Real.one_le_rpow hq1.le (by positivity)
  have hquarter : (Nat.ceil (c0 * (1 + (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) : ℕ∞) ≤
      qcc (1 / 4) (rankDetProblem F n r a) := by
    refine (hq F hrn ha).trans (qcc_anti ?_ _)
    have : 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hres := nihRcc_one_third_ge_of_qcc (f := rankDetFn F n r a) ht hquarter
  have heq : (c0 / 18432) * ((t : ℝ) + (t : ℝ) * (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) =
      (t : ℝ) * (c0 * (1 + (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F))) / 18432 := by ring
  rw [heq]
  exact hres

/-- Helper: `Nat.clog 2 |F| ≤ 2 * log₂ |F|` for any finite field `F`. -/
private theorem clog_two_card_field_le (F : Type*) [Field F] [Fintype F] :
    (Nat.clog 2 (Fintype.card F) : ℝ) ≤ 2 * Real.logb 2 (Fintype.card F) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hq2
  have hle : Nat.clog 2 (Fintype.card F) ≤ Nat.ceil (Real.logb 2 q) := by
    refine (Nat.clog_le_iff_le_pow one_lt_two).mpr ?_
    have hR : q ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 q) : ℕ) := by
      calc q = (2 : ℝ) ^ Real.logb 2 q :=
            (Real.rpow_logb zero_lt_two (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 q) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ (Nat.ceil (Real.logb 2 q) : ℕ) := Real.rpow_natCast 2 _
    have hR' : ((Fintype.card F : ℕ) : ℝ) ≤ ((2 ^ Nat.ceil (Real.logb 2 q) : ℕ) : ℝ) := by
      simpa [q] using hR
    exact Nat.cast_le.mp hR'
  have h1 : (Nat.clog 2 (Fintype.card F) : ℝ) ≤ (Nat.ceil (Real.logb 2 q) : ℝ) := by
    exact_mod_cast hle
  have h2 := Nat.ceil_lt_add_one (a := Real.logb 2 q) (by linarith)
  linarith

/-- Helper deriving a BLQ lower bound from a quantum communication lower bound plus `1 ≤ blq`. -/
private theorem blq_ge_of_qcc {F : Type*} [Field F] [Fintype F] {n m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    {f : Matrix (Fin n) (Fin m) F → Option Bool} {c0 R : ℝ} (_hc0 : 0 < c0) (hR : 0 ≤ R)
    (h1 : (1 : ℕ∞) ≤ blq ε f)
    (hq : (Nat.ceil (c0 * R * Real.logb 2 (Fintype.card F)) : ℕ∞) ≤
      qcc ε (fun A B : Matrix (Fin n) (Fin m) F ↦ f (A + B))) :
    (Nat.ceil (min (c0 / 16) (1 / 2) * (R + 1)) : ℕ∞) ≤ blq ε f := by
  cases htop : blq ε f using ENat.recTopCoe with
  | top => exact le_top
  | coe k =>
    rw [htop] at h1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    have hcomb : (Nat.ceil (c0 * R * Real.logb 2 (Fintype.card F)) : ℕ∞) ≤
        (4 * Nat.clog 2 (Fintype.card F) * k : ℕ) := by
      have h2 := hq.trans ((qcc_le_two_mul_rcc hε0).trans
        (mul_le_mul_right (rcc_le_two_mul_clog_mul_blq hε0 f) 2))
      rw [htop] at h2
      have hmul : (2 : ℕ∞) * ((2 * Nat.clog 2 (Fintype.card F) : ℕ∞) * (k : ℕ∞)) =
          ((4 * Nat.clog 2 (Fintype.card F) * k : ℕ) : ℕ∞) := by
        push_cast; ring
      rwa [hmul] at h2
    have hnat : Nat.ceil (c0 * R * Real.logb 2 (Fintype.card F)) ≤
        4 * Nat.clog 2 (Fintype.card F) * k := by exact_mod_cast hcomb
    have hq2 : (2 : ℝ) ≤ Fintype.card F := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := F))
    have hlog_pos : 0 < Real.logb 2 (Fintype.card F : ℝ) :=
      Real.logb_pos (by norm_num) (by linarith)
    have hclog := clog_two_card_field_le F
    have hR1 : c0 * R * Real.logb 2 (Fintype.card F) ≤
        8 * (k : ℝ) * Real.logb 2 (Fintype.card F) := by
      have hreal : c0 * R * Real.logb 2 (Fintype.card F) ≤
          ((4 * Nat.clog 2 (Fintype.card F) * k : ℕ) : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hnat)
      push_cast at hreal
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hRk : (c0 / 8) * R ≤ (k : ℝ) := by
      have hmul : (c0 * R) * Real.logb 2 (Fintype.card F) ≤
          (8 * (k : ℝ)) * Real.logb 2 (Fintype.card F) := by linarith
      have hcancel := le_of_mul_le_mul_right hmul hlog_pos
      linarith
    have hfinal : min (c0 / 16) (1 / 2) * (R + 1) ≤ (k : ℝ) := by
      have hm1 : min (c0 / 16) (1 / 2) ≤ c0 / 16 := min_le_left _ _
      have hm2 : min (c0 / 16) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have ha : min (c0 / 16) (1 / 2) * R ≤ (c0 / 16) * R := mul_le_mul_of_nonneg_right hm1 hR
      linarith
    exact_mod_cast Nat.ceil_le.mpr hfinal

/-- **Bilinear query lower bound for matrix rank** (`thm:BLQ-lower` (i), `ff-rank.tex:1029`):
`BLQ_{1/2 - 1/(4 |F|^{r/3})}(rank_{r, R}^{F, n, m}) ≥ c (r^2 + 1)`. -/
theorem blq_rankFn_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] {n m r R : ℕ},
      r < R → R ≤ min n m →
      (Nat.ceil (c * ((r : ℝ) ^ 2 + 1)) : ℕ∞) ≤
        blq (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3))) (rankFn F n m r R) := by
  obtain ⟨c0, hc0, hq⟩ := qcc_rankProblem_ge
  refine ⟨min (c0 / 16) (1 / 2), by positivity, fun F _ _ n m r R hrR hRmin ↦ ?_⟩
  set ε : ℝ := 1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3))
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((r : ℝ) / 3) :=
    Real.one_le_rpow hq1.le (by positivity)
  have hε0 : 0 ≤ ε := by
    have : 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ε]; linarith
  have hεlt : ε < 1 / 2 := by
    have : (0 : ℝ) < 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3)) := by positivity
    dsimp only [ε]; linarith
  have h1 : (1 : ℕ∞) ≤ blq ε (rankFn F n m r R) := by
    classical
    have hex_rk : ∀ k ≤ min n m, ∃ A : Matrix (Fin n) (Fin m) F, A.rank = k := fun k hk ↦ by
      have hne : (Matrix.rankFinset (Fin n) (Fin m) F k).Nonempty :=
        (Matrix.rankFinset_nonempty_iff (m := Fin n) (n := Fin m) (F := F) k).mpr
          (by simpa [Fintype.card_fin] using hk)
      obtain ⟨A, hA⟩ := hne
      exact ⟨A, (Matrix.mem_rankFinset k A).mp hA⟩
    obtain ⟨A₀, hrk0⟩ := hex_rk r (by omega)
    obtain ⟨A₁, hrk1⟩ := hex_rk R hRmin
    refine one_le_blq_of_nonconst hε0 hεlt (A₀ := A₀) (A₁ := A₁) ?_ ?_
    · simp [rankFn_apply, hrk0]
    · simp [rankFn_apply, hrk1, hrR.ne']
  have hq' : (Nat.ceil (c0 * (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) : ℕ∞) ≤
      qcc ε (fun A B : Matrix (Fin n) (Fin m) F ↦ rankFn F n m r R (A + B)) := by
    refine le_trans ?_ (hq F hrR hRmin).1
    exact_mod_cast Nat.ceil_mono (by linarith)
  exact blq_ge_of_qcc hε0 hc0 (by positivity) h1 hq'

/-- **Bilinear query lower bound for determinant** (`thm:BLQ-lower` (ii), `ff-rank.tex:1033`):
for `n ≥ 1` and distinct `a, b ∈ F`,
`BLQ_{1/2 - 1/(4 |F|^{(n - 1)/3})}(det_{a, b}^{F, n}) ≥ c n^2`. -/
theorem blq_detFn_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n : ℕ},
      1 ≤ n → ∀ {a b : F}, a ≠ b →
      (Nat.ceil (c * (n : ℝ) ^ 2) : ℕ∞) ≤
        blq (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3)))
          (detFn F n a b) := by
  obtain ⟨c0, hc0, hq⟩ := qcc_detProblem_ge
  refine ⟨min (c0 / 16) (1 / 2), by positivity, fun F _ _ _ n hn1 a b hab ↦ ?_⟩
  set ε : ℝ := 1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3))
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3) :=
    Real.one_le_rpow hq1.le (by positivity)
  have hε0 : 0 ≤ ε := by
    have : 1 / (4 * (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ε]; linarith
  have hεlt : ε < 1 / 2 := by
    have : (0 : ℝ) < 1 / (4 * (Fintype.card F : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 3)) := by positivity
    dsimp only [ε]; linarith
  have h1 : (1 : ℕ∞) ≤ blq ε (detFn F n a b) := by
    refine one_le_blq_of_nonconst hε0 hεlt
      (A₀ := scaleFirstDiag hn1 a) (A₁ := scaleFirstDiag hn1 b) ?_ ?_
    · simp [detFn_apply, det_scaleFirstDiag]
    · simp [detFn_apply, det_scaleFirstDiag, hab.symm]
  by_cases hn2 : 2 ≤ n
  · have hres := blq_ge_of_qcc hε0 hc0 (by positivity) h1 (hq F hn2 hab)
    refine le_trans ?_ hres
    exact_mod_cast Nat.ceil_mono
      (mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity))
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    have hceil : Nat.ceil (min (c0 / 16) (1 / 2) * (1 : ℝ) ^ 2) ≤ 1 := by
      refine Nat.ceil_le.mpr ?_
      have : min (c0 / 16) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have : min (c0 / 16) (1 / 2) * (1 : ℝ) ^ 2 ≤ 1 := by nlinarith
      exact_mod_cast this
    have h1' : (Nat.ceil (min (c0 / 16) (1 / 2) * ((1 : ℕ) : ℝ) ^ 2) : ℕ∞) ≤ (1 : ℕ∞) := by
      simpa using (Nat.cast_le (α := ℕ∞)).mpr hceil
    exact h1'.trans h1

/-- **Bilinear query lower bound for rank versus determinant** (`thm:BLQ-lower` (iii),
`ff-rank.tex:1038`): for `r < n` and `a ∈ F \ {0}`,
`BLQ_{1/2 - 1/(4 |F|^{r/3})}(rankdet_{r, a}^{F, n}) ≥ c (r^2 + 1)`. -/
theorem blq_rankDetFn_ge :
    ∃ c : ℝ, 0 < c ∧ ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] {n r : ℕ},
      r < n → ∀ {a : F}, a ≠ 0 →
      (Nat.ceil (c * ((r : ℝ) ^ 2 + 1)) : ℕ∞) ≤
        blq (1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3))) (rankDetFn F n r a) := by
  obtain ⟨c0, hc0, hq⟩ := qcc_rankDetProblem_ge
  refine ⟨min (c0 / 16) (1 / 2), by positivity, fun F _ _ _ n r hrn a ha ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  set ε : ℝ := 1 / 2 - 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3))
  have hq1 : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hge1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ ((r : ℝ) / 3) :=
    Real.one_le_rpow hq1.le (by positivity)
  have hε0 : 0 ≤ ε := by
    have : 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ε]; linarith
  have hεlt : ε < 1 / 2 := by
    have : (0 : ℝ) < 1 / (4 * (Fintype.card F : ℝ) ^ ((r : ℝ) / 3)) := by positivity
    dsimp only [ε]; linarith
  have h1 : (1 : ℕ∞) ≤ blq ε (rankDetFn F n r a) := by
    have hD_rk : (scaleFirstDiag hn1 a).rank = n :=
      (rank_eq_iff_det_ne_zero _).mpr (by rw [det_scaleFirstDiag]; exact ha)
    refine one_le_blq_of_nonconst hε0 hεlt
      (A₀ := rankNormalForm F n n r) (A₁ := scaleFirstDiag hn1 a) ?_ ?_
    · simp [rankDetFn_apply, rank_rankNormalForm F hrn.le]
    · simp [rankDetFn_apply, hD_rk, hrn.ne', det_scaleFirstDiag]
  have hq' : (Nat.ceil (c0 * (r : ℝ) ^ 2 * Real.logb 2 (Fintype.card F)) : ℕ∞) ≤
      qcc ε (fun A B : Matrix (Fin n) (Fin n) F ↦ rankDetFn F n r a (A + B)) := by
    refine le_trans ?_ (hq F hrn ha)
    exact_mod_cast Nat.ceil_mono (by linarith)
  exact blq_ge_of_qcc hε0 hc0 (by positivity) h1 hq'

end MultipartyAndBLQLower

end Papers.arxiv_2410_20094
