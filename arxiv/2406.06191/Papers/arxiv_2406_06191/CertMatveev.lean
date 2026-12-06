module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.Procedure

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.Height.NumberField

/-!
# Quantitative Matveev and LMN Bounds for the Section 4 Fundamental Unit

This module establishes the explicit `2 ^ 64` upper bound on the exponent `m₂` in Section 4 of
Hilgart and Ziegler (`arXiv:2406.06191v1`) when solutions to `z^2 - b x^2 = 1` are parameterized
by powers of `quadFieldUnit b = Pell.quadraticFundamentalUnit b` over nonsquare `2 ≤ b ≤ 10000`
satisfying `minPellFourM b < 2 ^ 350` and `minPellFourN b < 2 ^ 350`.
-/

@[expose] public section

open Real IntermediateField

namespace Papers.arxiv_2406_06191

/-! ### Logarithmic and Height Estimates for `quadFieldUnit b` -/

private lemma log_two_lt_seven_tenths : Real.log 2 < (7 / 10 : ℝ) := by
  have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (2 : ℝ) ^ (10 : ℕ) < Real.exp 7 := by
    have h1 : (2 : ℝ) ^ (10 : ℕ) < (2.71 : ℝ) ^ (7 : ℕ) := by norm_num
    have h2 : (2.71 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ he1 (by norm_num) (by decide)
    have h3 : (Real.exp 1) ^ (7 : ℕ) = Real.exp 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  norm_num at hlog ⊢
  linarith

private lemma half_lt_log_two' : (1 / 2 : ℝ) < Real.log 2 := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith
  have hlt := Real.log_lt_log hpos hlt2
  rwa [Real.log_exp] at hlt

/-- For nonsquare `b ≥ 2`, `(2 / 5 : ℝ) < Real.log (quadFieldUnit b)`. -/
lemma two_fifths_lt_log_quadFieldUnit {b : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ)) :
    (2 / 5 : ℝ) < Real.log (quadFieldUnit b) := by
  have h32 : (3 / 2 : ℝ) < quadFieldUnit b := three_halves_lt_quadFieldUnit hb hsq
  have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 < (3 / 2 : ℝ) ^ (5 : ℕ) := by
    have hsq_e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have hnum : (2.72 : ℝ) * 2.72 < (3 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
    nlinarith
  have hpow : Real.exp 2 < (quadFieldUnit b) ^ (5 : ℕ) :=
    he2.trans (pow_lt_pow_left₀ h32 (by norm_num) (by decide))
  have hlog := Real.log_lt_log (Real.exp_pos 2) hpow
  rw [Real.log_exp, Real.log_pow] at hlog
  norm_num at hlog ⊢
  linarith

private lemma log_le_mul_of_le_pow {Y w : ℝ} (k : ℕ) (hY : 0 < Y) (hw : 0 < w)
    (hle : Y ≤ w ^ k) : Real.log Y ≤ (k : ℝ) * w := by
  have hlw : Real.log w ≤ w := (Real.log_le_sub_one_of_pos hw).trans (by linarith)
  calc Real.log Y ≤ Real.log (w ^ k) := Real.log_le_log hY hle
    _ = (k : ℝ) * Real.log w := Real.log_pow w k
    _ ≤ (k : ℝ) * w := mul_le_mul_of_nonneg_left hlw (Nat.cast_nonneg k)

/-! ### Matveev Bound for `quadFieldUnit b` -/

/-- Matveev's explicit lower bound constant `K_quad(b)` over `E = ℚ⟮pellOneUnit a, quadFieldUnit b⟯`
(`D ≤ 4`). -/
noncomputable def quadMatveevCoeffConst (b : ℕ) : ℝ :=
  1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) *
    (2 * (2 * Real.log (quadFieldUnit b)) * (4 * Real.log (Real.sqrt b)))

/-- Positivity of `quadMatveevCoeffConst b` for nonsquare `b ≥ 2`. -/
lemma quadMatveevCoeffConst_pos {b : ℕ} (hb : 2 ≤ b) (hsq_b : ¬ IsSquare (b : ℤ)) :
    0 < quadMatveevCoeffConst b := by
  rw [quadMatveevCoeffConst]
  have hbR : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlogε : 0 < Real.log (quadFieldUnit b) := Real.log_pos (one_lt_quadFieldUnit hb hsq_b)
  have hs1 : 1 < Real.sqrt b := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hlog_sb : 0 < Real.log (Real.sqrt b) := Real.log_pos hs1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hrpow : 0 < (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- Single-solution Matveev bound for `quadFieldUnit b`: over
`E = ℚ⟮pellOneUnit a, quadFieldUnit b⟯` (`D ≤ 4`), `m ≤ B` and `n ≤ B` imply
`2 * m < quadMatveevCoeffConst b * (1 + Real.log B) + 0.39`. -/
theorem quadFieldUnit_matveev_bound {a b m n : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hsq_a : ¬ IsSquare (a : ℤ)) (hsq_b : ¬ IsSquare (b : ℤ))
    (hm : 1 ≤ m)
    (hdiff : (pellOneUnit a) ^ m < (quadFieldUnit b) ^ n / Real.sqrt b)
    (hξ_ub : ((quadFieldUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 <
      (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m : ℤ)))
    {B : ℝ} (hmB : (m : ℝ) ≤ B) (hnB : (n : ℝ) ≤ B) :
    2 * (m : ℝ) < quadMatveevCoeffConst b * (1 + Real.log B) + 0.39 := by
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
  obtain ⟨_, hfin_a, _, hht_a⟩ := pellOneUnit_quadratic_props ha2 hsq_a
  obtain ⟨_, hfin_b, _, hht_b⟩ := quadFieldUnit_quadratic_props hb hsq_b
  let Ea := ℚ⟮pellOneUnit a⟯
  let Eb := ℚ⟮quadFieldUnit b⟯
  let E : IntermediateField ℚ ℝ := Ea ⊔ Eb
  have hfin_a_fin : FiniteDimensional ℚ Ea :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_a]; decide)
  have hfin_b_fin : FiniteDimensional ℚ Eb :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_b]; decide)
  have hfin_E : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup Ea Eb
  have hD_pos : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  have hD_le4 : Module.finrank ℚ E ≤ 4 := by
    calc Module.finrank ℚ E
        ≤ Module.finrank ℚ Ea * Module.finrank ℚ Eb := IntermediateField.finrank_sup_le Ea Eb
      _ = 2 * 2 := by rw [hfin_a, hfin_b]
      _ = 4 := by norm_num
  have hD_le4R : (Module.finrank ℚ E : ℝ) ≤ 4 := by exact_mod_cast hD_le4
  have hD_posR : (1 : ℝ) ≤ Module.finrank ℚ E := by exact_mod_cast hD_pos
  have hmem_a : pellOneUnit a ∈ E :=
    (le_sup_left : Ea ≤ E) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hmem_b : quadFieldUnit b ∈ E :=
    (le_sup_right : Eb ≤ E) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hmem_sb : Real.sqrt b ∈ E :=
    (le_sup_right : Eb ≤ E) (sqrt_mem_adjoin_quadFieldUnit hb hsq_b)
  let γ : Fin 3 → E :=
    ![⟨pellOneUnit a, hmem_a⟩, ⟨quadFieldUnit b, hmem_b⟩, ⟨Real.sqrt b, hmem_sb⟩]
  let bexp : Fin 3 → ℤ := ![-(m : ℤ), (n : ℤ), -1]
  let A : Fin 3 → ℝ :=
    ![2 * Real.log (pellOneUnit a), 2 * Real.log (quadFieldUnit b), 4 * Real.log (Real.sqrt b)]
  have hδ_gt : 2 * Real.sqrt b < pellOneUnit a := by
    have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hs_lt : Real.sqrt b < Real.sqrt a := Real.sqrt_lt_sqrt hbR (by exact_mod_cast hba)
    have hδa := two_mul_sqrt_lt_pellOneUnit ha2 hsq_a
    have hs_eq : Real.sqrt ((a : ℤ) : ℝ) = Real.sqrt a := by norm_cast
    linarith
  have hδ1 : 1 < pellOneUnit a := one_lt_pellOneUnit ha2 hsq_a
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
  have hδ_pos : 0 < pellOneUnit a := zero_lt_one.trans hδ1
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [half_lt_log_two']
  have hlogδ_pos : 0 < Real.log (pellOneUnit a) := Real.log_pos hδ1
  have hlogε_gt : (2 / 5 : ℝ) < Real.log (quadFieldUnit b) :=
    two_fifths_lt_log_quadFieldUnit hb hsq_b
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := by linarith
  have hlog_sb_pos : 0 < Real.log (Real.sqrt b) := by
    rw [Real.log_sqrt hb_pos.le]
    have : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    linarith
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; fin_cases i
    · exact hδ_pos
    · exact hε_pos
    · exact hs_pos
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ)) =
      ((quadFieldUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]
    simp only [γ, bexp, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_natCast]
    norm_num
    ring
  have hΛ_pos : 0 < PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ)) := by
    rw [hΛ_eq, ← div_eq_mul_inv, sub_pos, one_lt_div (pow_pos hδ_pos m)]
    exact hdiff
  have hΛ_ne : PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ)) ≠ 0 := hΛ_pos.ne'
  have hB_bound : ∀ i : Fin 3, |(bexp i : ℝ)| ≤ B := by
    intro i; fin_cases i
    · change |(bexp 0 : ℝ)| ≤ B
      simp only [bexp, Matrix.cons_val_zero, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      exact hmB
    · change |(bexp 1 : ℝ)| ≤ B
      simp only [bexp, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast, Nat.abs_cast]
      exact hnB
    · change |((-1 : ℤ) : ℝ)| ≤ B
      norm_num
      exact (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hmB
  have hA_bound : ∀ i : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    have hlog2_le_b : Real.log 2 ≤ Real.log b :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    have h2log_sb : 0.16 ≤ 2 * Real.log (Real.sqrt b) := by
      rw [Real.log_sqrt hb_pos.le]; linarith
    have hlogδ_ge : Real.log (Real.sqrt b) < Real.log (pellOneUnit a) :=
      Real.log_lt_log hs_pos (by linarith)
    intro i; fin_cases i
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (pellOneUnit a))
        (max |Real.log (pellOneUnit a)| 0.16) ≤ 2 * Real.log (pellOneUnit a)
      rw [hht_a, abs_of_pos hlogδ_pos]
      refine max_le (by nlinarith) (max_le (by linarith) (by linarith))
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (quadFieldUnit b))
        (max |Real.log (quadFieldUnit b)| 0.16) ≤ 2 * Real.log (quadFieldUnit b)
      rw [hht_b, abs_of_pos hlogε_pos]
      refine max_le (by nlinarith) (max_le (by linarith) (by linarith))
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (Real.sqrt b))
        (max |Real.log (Real.sqrt b)| 0.16) ≤ 4 * Real.log (Real.sqrt b)
      rw [absLogHeight₁_sqrt b, abs_of_pos hlog_sb_pos]
      refine max_le (by nlinarith) (max_le (by linarith) (by linarith))
  have hub_mat :
      |PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ))| ≤
        (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-(2 * (m : ℝ))) := by
    rw [abs_of_pos hΛ_pos, hΛ_eq]
    have hpow_eq : (pellOneUnit a) ^ (-2 * (m : ℤ)) = (pellOneUnit a) ^ (-(2 * (m : ℝ))) := by
      rw [show (-2 * (m : ℤ) : ℤ) = -((2 * m : ℕ) : ℤ) by push_cast; ring,
        ← Real.rpow_intCast (pellOneUnit a)]
      push_cast; ring_nf
    exact hξ_ub.le.trans_eq (by rw [hpow_eq])
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev E hγ_pos hΛ_ne hB_bound hA_bound
    (by positivity : 0 < 1 + 1 / (b : ℝ)) hδ_pos hub_mat
  have hrhs_le :
      PaperLib.Real.matveevLowerBoundRHS 3 (Module.finrank ℚ E) B A ≤
        quadMatveevCoeffConst b * (1 + Real.log B) * Real.log (pellOneUnit a) := by
    rw [PaperLib.Real.matveevLowerBoundRHS_def, quadMatveevCoeffConst, Fin.prod_univ_three]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hD_sq_le : (Module.finrank ℚ E : ℝ) ^ 2 ≤ 16 := by nlinarith
    have hprod_le :
        1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
          (1 + Real.log (Module.finrank ℚ E : ℝ)) ≤
        1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) := by
      have hconst_pos : (0 : ℝ) ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) := by positivity
      have hlogD_pos : 0 ≤ 1 + Real.log (Module.finrank ℚ E : ℝ) := by
        linarith [Real.log_nonneg hD_posR]
      calc 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
            (1 + Real.log (Module.finrank ℚ E : ℝ))
          ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 16 *
            (1 + Real.log (Module.finrank ℚ E : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD_sq_le hconst_pos) hlogD_pos
        _ ≤ 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) := by gcongr
    have hB1 : 1 ≤ B := (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hmB
    have hlogB_nn : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB1]
    have hmul_tail :
        0 ≤ (1 + Real.log B) *
          (2 * Real.log (pellOneUnit a) * (2 * Real.log (quadFieldUnit b)) *
            (4 * Real.log (Real.sqrt b))) := by positivity
    calc 1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
          (1 + Real.log (Module.finrank ℚ E : ℝ)) * (1 + Real.log B) *
          (2 * Real.log (pellOneUnit a) * (2 * Real.log (quadFieldUnit b)) *
            (4 * Real.log (Real.sqrt b)))
        ≤ (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4)) *
          ((1 + Real.log B) *
            (2 * Real.log (pellOneUnit a) * (2 * Real.log (quadFieldUnit b)) *
              (4 * Real.log (Real.sqrt b)))) := by
          rw [mul_assoc (1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) *
            (Module.finrank ℚ E : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ E : ℝ)))]
          push_cast
          exact mul_le_mul_of_nonneg_right hprod_le hmul_tail
      _ = (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) *
            (2 * (2 * Real.log (quadFieldUnit b)) * (4 * Real.log (Real.sqrt b)))) *
            (1 + Real.log B) * Real.log (pellOneUnit a) := by ring
  have hcomb :
      2 * (m : ℝ) * Real.log (pellOneUnit a) - Real.log (1 + 1 / (b : ℝ)) <
        quadMatveevCoeffConst b * (1 + Real.log B) * Real.log (pellOneUnit a) := by
    linarith
  have hdiv := (div_lt_div_iff_of_pos_right hlogδ_pos).mpr hcomb
  rw [sub_div, mul_div_cancel_right₀ _ hlogδ_pos.ne',
    mul_div_cancel_right₀ _ hlogδ_pos.ne'] at hdiv
  linarith [log_one_add_inv_div_lt_039 hb hδ_gt]

private lemma lt_add_mul_log_of_two_mul_lt {m K W : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hW : 1 ≤ W) (hlt : 2 * m < K * (1 + Real.log (m * W)) + 0.39) :
    m < K * Real.log (K * W) + 0.39 := by
  have hlog_sub : Real.log (m * W) ≤ m / K + Real.log (K * W) - 1 := by
    have hpos : 0 < (m * W) / (K * W) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by positivity),
      show (m * W) / (K * W) = m / K by field_simp [hK.ne', (zero_lt_one.trans_le hW).ne']] at h1
    linarith
  have hmul_le : K * (1 + Real.log (m * W)) ≤ m + K * Real.log (K * W) := by
    calc K * (1 + Real.log (m * W))
        ≤ K * (m / K + Real.log (K * W)) := mul_le_mul_of_nonneg_left (by linarith) hK.le
      _ = m + K * Real.log (K * W) := by rw [mul_add, mul_div_cancel₀ m hK.ne']
  linarith

/-- Explicit constant `c_m(b, n₁)` bounding `m` in terms of `b` and `n₁` for `quadFieldUnit b`. -/
lemma quadFieldUnit_m_bound_of_n1 {a b m n m₁ n₁ : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hsq_a : ¬ IsSquare (a : ℤ)) (hsq_b : ¬ IsSquare (b : ℤ))
    (hm : 1 ≤ m)
    (hdiff : (pellOneUnit a) ^ m < (quadFieldUnit b) ^ n / Real.sqrt b)
    (hub_c1 : (quadFieldUnit b) ^ n / Real.sqrt b < cOne b (quadFieldUnit b) * (pellOneUnit a) ^ m)
    (hξ_ub : ((quadFieldUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 <
      (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m : ℤ)))
    (h1_lt : (pellOneUnit a) ^ m₁ < (quadFieldUnit b) ^ n₁ / Real.sqrt b)
    (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) :
    (m : ℝ) < quadMatveevCoeffConst b *
      Real.log (quadMatveevCoeffConst b *
        ((n₁ : ℝ) +
          Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) / Real.log (quadFieldUnit b) + 2)) +
      0.39 := by
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hδ1 : 1 < pellOneUnit a := one_lt_pellOneUnit ha2 hsq_a
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
  have hδ_pos : 0 < pellOneUnit a := zero_lt_one.trans hδ1
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := Real.log_pos hε1
  have hc1_gt1 : 1 < cOne b (quadFieldUnit b) := one_lt_cOne (by omega) hε_pos
  have hs_ge1 : (1 : ℝ) < Real.sqrt b := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
  have hc1s_gt1 : 1 < cOne b (quadFieldUnit b) * Real.sqrt b := by nlinarith
  have hlog_c1s_pos : 0 < Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) := Real.log_pos hc1s_gt1
  have hratio_lt : Real.log (pellOneUnit a) / Real.log (quadFieldUnit b) < (n₁ : ℝ) := by
    have h1 : (pellOneUnit a) ^ (1 : ℕ) ≤ (pellOneUnit a) ^ m₁ := pow_le_pow_right₀ hδ1.le hm₁
    rw [pow_one] at h1
    have h3 : pellOneUnit a < (quadFieldUnit b) ^ n₁ :=
      (h1.trans_lt h1_lt).trans (div_lt_self (pow_pos hε_pos n₁) hs_ge1)
    have hlog := Real.log_lt_log hδ_pos h3
    rw [Real.log_pow] at hlog
    exact (div_lt_iff₀ hlogε_pos).mpr hlog
  have hn_le : (n : ℝ) ≤ (m : ℝ) * (Real.log (pellOneUnit a) / Real.log (quadFieldUnit b)) +
      Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) / Real.log (quadFieldUnit b) := by
    have hmul : (quadFieldUnit b) ^ n <
        cOne b (quadFieldUnit b) * Real.sqrt b * (pellOneUnit a) ^ m := by
      have h := mul_lt_mul_of_pos_right hub_c1 hs_pos
      rw [div_mul_cancel₀ _ hs_pos.ne'] at h
      linarith
    have hlog := Real.log_lt_log (pow_pos hε_pos n) hmul
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hδ_pos m).ne', Real.log_pow] at hlog
    have hdiv := (div_lt_div_iff_of_pos_right hlogε_pos).mpr hlog
    rw [mul_div_cancel_right₀ _ hlogε_pos.ne', add_div] at hdiv
    have heq : (m : ℝ) * Real.log (pellOneUnit a) / Real.log (quadFieldUnit b) =
        (m : ℝ) * (Real.log (pellOneUnit a) / Real.log (quadFieldUnit b)) := by ring
    linarith
  let W : ℝ := (n₁ : ℝ) + Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) /
      Real.log (quadFieldUnit b) + 2
  have h1 : (0 : ℝ) ≤ Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) /
      Real.log (quadFieldUnit b) := div_nonneg hlog_c1s_pos.le hlogε_pos.le
  have h2 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hW_ge2 : 2 ≤ W := by change 2 ≤ (n₁ : ℝ) + _ + 2; linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_le_mW : (n : ℝ) ≤ (m : ℝ) * W := by
    have hstep := mul_le_mul_of_nonneg_left hratio_lt.le hm_pos.le
    refine hn_le.trans ?_
    change _ ≤ (m : ℝ) * ((n₁ : ℝ) + _ + 2)
    nlinarith
  have hm_le_mW : (m : ℝ) ≤ (m : ℝ) * W := by nlinarith
  have hmat := quadFieldUnit_matveev_bound hb hba hsq_a hsq_b hm hdiff hξ_ub hm_le_mW hn_le_mW
  exact lt_add_mul_log_of_two_mul_lt hm_pos (quadMatveevCoeffConst_pos hb hsq_b)
    (by linarith) hmat

/-! ### Uniform `2 ^ 64` Upper Bound on `m₂` Over `2 ≤ b ≤ 10000` -/

private lemma one_le_quadMatveevCoeffConst {b : ℕ} (hb : 2 ≤ b) (hsq_b : ¬ IsSquare (b : ℤ)) :
    (1 : ℝ) ≤ quadMatveevCoeffConst b := by
  rw [quadMatveevCoeffConst]
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlogε : (2 / 5 : ℝ) < Real.log (quadFieldUnit b) := two_fifths_lt_log_quadFieldUnit hb hsq_b
  have hrp : (1 : ℝ) ≤ (3 : ℝ) ^ (4.5 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlsb : (1 / 4 : ℝ) < Real.log (Real.sqrt b) := by
    rw [Real.log_sqrt hb_pos.le]
    have : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    linarith [half_lt_log_two']
  have hc1 : (1 : ℝ) ≤ 1.4 * 30 ^ 6 * ((3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4)) := by
    nlinarith
  have hc2 : (1 : ℝ) ≤ 2 * (2 * Real.log (quadFieldUnit b)) * (4 * Real.log (Real.sqrt b)) := by
    nlinarith
  nlinarith

private lemma quadMatveevCoeffConst_lt_two_pow_57 {b : ℕ} (hb : 2 ≤ b) (hb_hi : b ≤ 10000)
    (hsq_b : ¬ IsSquare (b : ℤ))
    (hM_lt : Pell.minPellFourM b < 2 ^ 350) (hN_lt : Pell.minPellFourN b < 2 ^ 350) :
    quadMatveevCoeffConst b < (2 : ℝ) ^ (57 : ℕ) ∧
      Real.log (quadFieldUnit b) < 250 ∧
      Real.log (Real.sqrt b) < 5 := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hs_le100 : Real.sqrt b ≤ 100 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have : (b : ℝ) ≤ 10000 := by exact_mod_cast hb_hi
    norm_num; linarith
  have hlog2 : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_seven_tenths
  have hlog_sb : Real.log (Real.sqrt b) < 5 := by
    have hs_lt : Real.sqrt b < (2 : ℝ) ^ (7 : ℕ) := by norm_num; linarith
    have hl := Real.log_lt_log hs_pos hs_lt
    rw [Real.log_pow] at hl
    norm_num at hl ⊢
    linarith
  have hε_pos : 0 < quadFieldUnit b := quadFieldUnit_pos hb hsq_b
  have hε_lt : quadFieldUnit b < (2 : ℝ) ^ (356 : ℕ) := by
    have hMR : (Pell.minPellFourM b : ℝ) < (2 : ℝ) ^ (350 : ℕ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hM_lt
    have hNR : (Pell.minPellFourN b : ℝ) < (2 : ℝ) ^ (350 : ℕ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hN_lt
    have hp350 : (0 : ℝ) < (2 : ℝ) ^ (350 : ℕ) := pow_pos zero_lt_two 350
    have hpow : (2 : ℝ) ^ (356 : ℕ) = 64 * (2 : ℝ) ^ (350 : ℕ) := by
      calc (2 : ℝ) ^ (356 : ℕ) = (2 : ℝ) ^ (6 : ℕ) * (2 : ℝ) ^ (350 : ℕ) := by rw [← pow_add]
        _ = 64 * (2 : ℝ) ^ (350 : ℕ) := by rw [show (2 : ℝ) ^ (6 : ℕ) = 64 by norm_num]
    rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def, hpow]
    generalize (2 : ℝ) ^ (350 : ℕ) = P at hMR hNR hp350 ⊢
    have hmul : (Pell.minPellFourN b : ℝ) * Real.sqrt b ≤ 100 * P := by
      rw [mul_comm (100 : ℝ)]
      exact mul_le_mul hNR.le hs_le100 (Real.sqrt_nonneg _) hp350.le
    linarith only [hMR, hmul, hp350]
  have hlog_ε : Real.log (quadFieldUnit b) < 250 := by
    have hl := Real.log_lt_log hε_pos hε_lt
    rw [Real.log_pow] at hl
    norm_num at hl ⊢
    linarith
  have hrpow3 : (3 : ℝ) ^ (4.5 : ℝ) < 141 := by
    have hpos : 0 < (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hsq : ((3 : ℝ) ^ (4.5 : ℝ)) ^ (2 : ℕ) = (3 : ℝ) ^ (9 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hcmp : (3 : ℝ) ^ (9 : ℕ) < (141 : ℝ) ^ (2 : ℕ) := by norm_num
    nlinarith
  have hlog4 : 1 + Real.log 4 < 2.4 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  refine ⟨?_, hlog_ε, hlog_sb⟩
  rw [quadMatveevCoeffConst]
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := Real.log_pos (one_lt_quadFieldUnit hb hsq_b)
  have hs1 : (1 : ℝ) < Real.sqrt b := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
  have hlog_sb_pos : 0 < Real.log (Real.sqrt b) := Real.log_pos hs1
  have hrpow_pos : 0 < (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog4_pos : 0 < 1 + Real.log 4 := by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  have hprod1 : (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) < 141 * 16 * 2.4 := by nlinarith
  have hprod2 : 2 * (2 * Real.log (quadFieldUnit b)) * (4 * Real.log (Real.sqrt b)) <
      2 * (2 * 250) * (4 * 5) := by nlinarith
  have hmul12 :
      ((3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4)) *
        (2 * (2 * Real.log (quadFieldUnit b)) * (4 * Real.log (Real.sqrt b))) <
      (141 * 16 * 2.4) * (2 * (2 * 250) * (4 * 5)) :=
    mul_lt_mul'' hprod1 hprod2 (by positivity) (by positivity)
  have hnum : 1.4 * 30 ^ 6 * ((141 * 16 * 2.4) * (2 * (2 * 250) * (4 * 5))) <
      (2 : ℝ) ^ (57 : ℕ) := by norm_num
  calc 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) *
        (2 * (2 * Real.log (quadFieldUnit b)) * (4 * Real.log (Real.sqrt b)))
      = 1.4 * 30 ^ 6 * (((3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4)) *
        (2 * (2 * Real.log (quadFieldUnit b)) * (4 * Real.log (Real.sqrt b)))) := by ring
    _ < 1.4 * 30 ^ 6 * ((141 * 16 * 2.4) * (2 * (2 * 250) * (4 * 5))) :=
        mul_lt_mul_of_pos_left hmul12 (by norm_num)
    _ < (2 : ℝ) ^ (57 : ℕ) := hnum

private lemma half_pow_add_zpow_neg_strictMono' {δ : ℝ} (hδ : 1 < δ) {m₁ m₂ : ℕ}
    (hm : m₁ < m₂) :
    (δ ^ m₁ + δ ^ (-(m₁ : ℤ))) / 2 < (δ ^ m₂ + δ ^ (-(m₂ : ℤ))) / 2 := by
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have ha1 : 1 ≤ δ ^ m₁ := one_le_pow₀ hδ.le
  have hab_lt : δ ^ m₁ < δ ^ m₂ := pow_lt_pow_right₀ hδ hm
  have hb1 : 1 < δ ^ m₂ := ha1.trans_lt hab_lt
  have hprod : 1 < δ ^ m₁ * δ ^ m₂ := by nlinarith
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  have hdiff :
      (δ ^ m₂ + (δ ^ m₂)⁻¹) - (δ ^ m₁ + (δ ^ m₁)⁻¹) =
        (δ ^ m₂ - δ ^ m₁) * (1 - (δ ^ m₁ * δ ^ m₂)⁻¹) := by
    field_simp [(pow_pos hδ_pos m₁).ne', (pow_pos hδ_pos m₂).ne']
    ring
  have hinv_lt1 : (δ ^ m₁ * δ ^ m₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hprod
  have hpos : 0 < (δ ^ m₂ + (δ ^ m₂)⁻¹) - (δ ^ m₁ + (δ ^ m₁)⁻¹) := by
    rw [hdiff]; exact mul_pos (by linarith) (by linarith)
  linarith

private lemma half_pow_sub_zpow_neg_div_strictMono' {δ s : ℝ} (hδ : 1 < δ) (hs : 0 < s)
    {n₁ n₂ : ℕ} (hn : n₁ < n₂) :
    (δ ^ n₁ - δ ^ (-(n₁ : ℤ))) / (2 * s) < (δ ^ n₂ - δ ^ (-(n₂ : ℤ))) / (2 * s) := by
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hlt1 : δ ^ n₁ < δ ^ n₂ := pow_lt_pow_right₀ hδ hn
  have hlt2 : (δ ^ n₂)⁻¹ < (δ ^ n₁)⁻¹ := inv_strictAnti₀ (pow_pos hδ_pos n₁) hlt1
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Parameterization of a single positive simultaneous Pell solution `(x, y, z)` in terms of
`pellOneUnit a` and `quadFieldUnit b`. -/
theorem simultaneousSol_quadFieldUnit_params {a b x y z : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hsol : IsSimultaneousSol a b x y z) :
    ¬ IsSquare (a : ℤ) ∧ ¬ IsSquare (b : ℤ) ∧
      2 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      x ^ 2 - 1 = a * y ^ 2 ∧ z ^ 2 = b * x ^ 2 + 1 ∧ 1 + b < x ^ 2 ∧
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
        (x : ℝ) + (y : ℝ) * Real.sqrt a = (pellOneUnit a) ^ m ∧
        (x : ℝ) = ((pellOneUnit a) ^ m + (pellOneUnit a) ^ (-(m : ℤ))) / 2 ∧
        (z : ℝ) + (x : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n ∧
        (x : ℝ) = ((quadFieldUnit b) ^ n - (quadFieldUnit b) ^ (-(n : ℤ))) / (2 * Real.sqrt b) ∧
        (pellOneUnit a) ^ m < (quadFieldUnit b) ^ n / Real.sqrt b ∧
        (quadFieldUnit b) ^ n / Real.sqrt b < cOne b (quadFieldUnit b) * (pellOneUnit a) ^ m ∧
        ((quadFieldUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 <
          (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m : ℤ)) ∧
        0 < -(m : ℝ) * Real.log (pellOneUnit a) + (n : ℝ) * Real.log (quadFieldUnit b) -
          Real.log (Real.sqrt b) ∧
        -(m : ℝ) * Real.log (pellOneUnit a) + (n : ℝ) * Real.log (quadFieldUnit b) -
          Real.log (Real.sqrt b) <
          (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) *
            (quadFieldUnit b) ^ (-2 * (n : ℤ)) := by
  rcases isSimultaneousSol_iff.mp hsol with ⟨hx1, hy1, hz1, ha_eq, hb_eq⟩
  have hsq_a : ¬ IsSquare (a : ℤ) := not_isSquare_of_pell_one (by omega) hx1 hy1 ha_eq
  have hsq_b : ¬ IsSquare (b : ℤ) := not_isSquare_of_pell_one (by omega) hz1 hx1 hb_eq
  have hx_ge2 : 2 ≤ x := by
    have : (a : ℤ) * (y : ℤ) ^ 2 ≥ 3 := by nlinarith [show (3 : ℤ) ≤ a by omega]
    have : (x : ℤ) ^ 2 ≥ 4 := by omega
    nlinarith
  have ha_nat : x ^ 2 - 1 = a * y ^ 2 := by
    have : ((x ^ 2 : ℕ) : ℤ) = ((a * y ^ 2 + 1 : ℕ) : ℤ) := by push_cast; omega
    have h1 : x ^ 2 = a * y ^ 2 + 1 := Nat.cast_injective this
    omega
  have hb_nat : z ^ 2 = b * x ^ 2 + 1 := by
    have : ((z ^ 2 : ℕ) : ℤ) = ((b * x ^ 2 + 1 : ℕ) : ℤ) := by push_cast; omega
    exact Nat.cast_injective this
  have hx_sq_gt : 1 + b < x ^ 2 := by
    have hy_sq : 1 ≤ y ^ 2 := by nlinarith
    have ha_mul : a ≤ a * y ^ 2 := le_mul_of_one_le_right (Nat.zero_le a) hy_sq
    omega
  obtain ⟨m, hm1, hadd_a, hxm⟩ :=
    exists_pos_pellOne_power (d := (a : ℤ)) (u := (x : ℤ)) (v := (y : ℤ))
      (by exact_mod_cast (by omega : 2 ≤ a)) (by exact_mod_cast hx1) (by exact_mod_cast hy1) ha_eq
  obtain ⟨n, hn1, hadd_b, hxn⟩ := exists_quadFieldUnit_power_of_pell_one hb hz1 hx1 hb_eq
  have hadd_a' : (x : ℝ) + (y : ℝ) * Real.sqrt a = (pellOneUnit a) ^ m := by simpa using hadd_a
  have hxm' : (x : ℝ) = ((pellOneUnit a) ^ m + (pellOneUnit a) ^ (-(m : ℤ))) / 2 := by
    simpa using hxm
  have hδ_gt : 2 * Real.sqrt b < pellOneUnit a := by
    have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hs_lt : Real.sqrt b < Real.sqrt a := Real.sqrt_lt_sqrt hb_nn (by exact_mod_cast hba)
    have hδa := two_mul_sqrt_lt_pellOneUnit (d := (a : ℤ))
      (by exact_mod_cast (by omega : 2 ≤ a)) hsq_a
    have hs_eq : Real.sqrt ((a : ℤ) : ℝ) = Real.sqrt a := by norm_cast
    linarith
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
  have hbounds := pell_diff_bounds_of_power_eq hb hm1 hn1 hδ_gt hε1 (hxm'.symm.trans hxn)
  exact ⟨hsq_a, hsq_b, hx_ge2, hy1, hz1, ha_nat, hb_nat, hx_sq_gt,
    m, n, hm1, hn1, hadd_a', hxm', hadd_b, hxn,
    hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2.2⟩

private lemma pure_real_m2_lt_two_pow_64
    {m₁ n₁ m₂ n₂ : ℕ} {K_mat S_b C_m K_c logε β γ_b B₁ B₂ : ℝ} {b₁ b₂ : ℤ}
    (hm₁ : 1 ≤ m₁) (hm_lt : m₁ < m₂)
    (hK_ge1 : (1 : ℝ) ≤ K_mat) (hK_lt : K_mat < (2 : ℝ) ^ (57 : ℕ))
    (hSb_pos : 0 < S_b) (hSb_lt16 : S_b < 16)
    (hCm_eq : C_m = K_mat * Real.log (K_mat * ((n₁ : ℝ) + S_b)) + 0.39)
    (hm₁_lt : (m₁ : ℝ) < C_m) (hm₂_lt : (m₂ : ℝ) < C_m)
    (hKc_pos : 0 < K_c) (hKc_lt : K_c < (2 : ℝ) ^ (16 : ℕ))
    (hlogε_gt : (2 / 5 : ℝ) < logε)
    (hβ_pos : 0 < β) (hβ_lt13 : β < 13) (hγ_lt14 : γ_b < 14)
    (hb₁_eq : b₁ = (m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ))
    (hb₂_eq : b₂ = (m₁ : ℤ) - (m₂ : ℤ))
    (hlogB₁ : Real.log B₁ = (5 / 4 : ℝ) * logε)
    (hlogB₂ : Real.log B₂ = 5)
    (hn₂_ub : (2 : ℝ) ^ (60 : ℕ) ≤ (n₁ : ℝ) → (n₂ : ℝ) < C_m * ((n₁ : ℝ) + β) + γ_b)
    (hlmn : (2 : ℝ) ^ (60 : ℕ) ≤ (n₁ : ℝ) →
      2 * (n₁ : ℝ) * logε - Real.log (C_m * K_c) <
        24.34 * (2 : ℝ) ^ 4 *
          (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
            (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 *
          ((5 / 4 : ℝ) * logε) * 5) :
    m₂ < 2 ^ 64 := by
  have hK_pos : 0 < K_mat := zero_lt_one.trans_le hK_ge1
  have hlogε_pos : 0 < logε := by linarith only [hlogε_gt]
  have hCm_pos : 0 < C_m := (by exact_mod_cast hm₁ : (0 : ℝ) < m₁).trans hm₁_lt
  have h2_60_gt : (16 : ℝ) < (2 : ℝ) ^ (60 : ℕ) := by norm_num
  have h2_30_gt : (1048576 : ℝ) ≤ (2 : ℝ) ^ (30 : ℕ) := by norm_num
  have hn₁_lt60 : (n₁ : ℝ) < (2 : ℝ) ^ (60 : ℕ) := by
    by_contra! hn₁_ge
    have hn₂_lt := hn₂_ub hn₁_ge
    have hlmn_ineq := hlmn hn₁_ge
    let s : ℝ := Real.sqrt (n₁ : ℝ)
    have hn₁_pos : (0 : ℝ) < n₁ := by linarith only [h2_60_gt, hn₁_ge]
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hn₁_pos
    have hs_sq : s ^ 2 = (n₁ : ℝ) := Real.sq_sqrt hn₁_pos.le
    have hs_ge : (2 : ℝ) ^ (30 : ℕ) ≤ s := by
      have hsq30 : ((2 : ℝ) ^ (30 : ℕ)) ^ 2 ≤ s ^ 2 := by
        rw [hs_sq, ← pow_mul]
        exact hn₁_ge
      nlinarith only [hsq30, hs_pos]
    have hs_ge1 : (1 : ℝ) ≤ s := le_trans (by norm_num) (h2_30_gt.trans hs_ge)
    have hs2_ge : (2 : ℝ) ^ (60 : ℕ) ≤ s ^ 2 := by rw [hs_sq]; exact hn₁_ge
    have harg_pos : 0 < K_mat * ((n₁ : ℝ) + S_b) :=
      mul_pos hK_pos (by linarith only [hn₁_pos, hSb_pos])
    have harg_ge1 : (1 : ℝ) ≤ K_mat * ((n₁ : ℝ) + S_b) := by
      have : (1 : ℝ) ≤ (n₁ : ℝ) + S_b := by linarith only [h2_60_gt, hn₁_ge, hSb_pos]
      nlinarith only [hK_ge1, this]
    have harg_le_s4 : K_mat * ((n₁ : ℝ) + S_b) ≤ s ^ (4 : ℕ) := by
      have hsum2 : (n₁ : ℝ) + S_b ≤ 2 * s ^ 2 := by
        rw [hs_sq]; linarith only [h2_60_gt, hn₁_ge, hSb_lt16]
      have h1 : K_mat * ((n₁ : ℝ) + S_b) ≤ (2 : ℝ) ^ (57 : ℕ) * (2 * s ^ 2) :=
        mul_le_mul hK_lt.le hsum2 (by linarith only [hn₁_pos, hSb_pos])
          (pow_nonneg (by norm_num) 57)
      have h2 : (2 : ℝ) ^ (57 : ℕ) * (2 * s ^ 2) = (2 : ℝ) ^ (58 : ℕ) * s ^ 2 := by ring
      have h3 : (2 : ℝ) ^ (58 : ℕ) ≤ s ^ 2 :=
        (pow_le_pow_right₀ (by norm_num) (by decide : 58 ≤ 60)).trans hs2_ge
      calc K_mat * ((n₁ : ℝ) + S_b) ≤ (2 : ℝ) ^ (58 : ℕ) * s ^ 2 := by linarith only [h1, h2]
        _ ≤ s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg s)
        _ = s ^ (4 : ℕ) := by ring
    have hlog_arg : Real.log (K_mat * ((n₁ : ℝ) + S_b)) ≤ 4 * s := by
      simpa using log_le_mul_of_le_pow 4 harg_pos hs_pos harg_le_s4
    have hCm_le : C_m ≤ (2 : ℝ) ^ (60 : ℕ) * s := by
      have h1 : K_mat * Real.log (K_mat * ((n₁ : ℝ) + S_b)) ≤
          (2 : ℝ) ^ (57 : ℕ) * (4 * s) :=
        mul_le_mul hK_lt.le hlog_arg (Real.log_nonneg harg_ge1) (pow_nonneg (by norm_num) 57)
      have h2 : (2 : ℝ) ^ (57 : ℕ) * (4 * s) + s ≤ (2 : ℝ) ^ (60 : ℕ) * s := by
        have hc : (2 : ℝ) ^ (57 : ℕ) * 4 + 1 ≤ (2 : ℝ) ^ (60 : ℕ) := by norm_num
        have hm := mul_le_mul_of_nonneg_right hc hs_pos.le
        linarith only [hm, show ((2 : ℝ) ^ (57 : ℕ) * 4 + 1) * s =
          (2 : ℝ) ^ (57 : ℕ) * (4 * s) + s by ring]
      rw [hCm_eq]
      linarith only [h1, h2, hs_ge1]
    have hCmKc_le_s4 : C_m * K_c ≤ s ^ (4 : ℕ) := by
      have h1 : C_m * K_c ≤ ((2 : ℝ) ^ (60 : ℕ) * s) * (2 : ℝ) ^ (16 : ℕ) :=
        mul_le_mul hCm_le hKc_lt.le hKc_pos.le (mul_nonneg (pow_nonneg (by norm_num) 60) hs_pos.le)
      have h2 : ((2 : ℝ) ^ (60 : ℕ) * s) * (2 : ℝ) ^ (16 : ℕ) = (2 : ℝ) ^ (76 : ℕ) * s := by
        ring
      have hs3 : (2 : ℝ) ^ (90 : ℕ) ≤ s ^ (3 : ℕ) := by
        calc (2 : ℝ) ^ (90 : ℕ) = ((2 : ℝ) ^ (30 : ℕ)) ^ (3 : ℕ) := by rw [← pow_mul]
          _ ≤ s ^ (3 : ℕ) := pow_le_pow_left₀ (pow_nonneg (by norm_num) 30) hs_ge 3
      have h3 : (2 : ℝ) ^ (76 : ℕ) ≤ s ^ (3 : ℕ) :=
        (pow_le_pow_right₀ (by norm_num) (by decide : 76 ≤ 90)).trans hs3
      calc C_m * K_c ≤ (2 : ℝ) ^ (76 : ℕ) * s := by linarith only [h1, h2]
        _ ≤ s ^ (3 : ℕ) * s := mul_le_mul_of_nonneg_right h3 hs_pos.le
        _ = s ^ (4 : ℕ) := by ring
    have hlog_CmKc : Real.log (C_m * K_c) ≤ 0.01 * (n₁ : ℝ) := by
      have hl4 : Real.log (C_m * K_c) ≤ 4 * s := by
        simpa using log_le_mul_of_le_pow 4 (mul_pos hCm_pos hKc_pos) hs_pos hCmKc_le_s4
      have hmul : (1048576 : ℝ) * s ≤ (n₁ : ℝ) := by
        rw [← hs_sq, sq]
        exact mul_le_mul_of_nonneg_right (h2_30_gt.trans hs_ge) hs_pos.le
      linarith only [hl4, hmul, hs_pos]
    have hs3_pos : 0 < s ^ (3 : ℕ) := pow_pos hs_pos 3
    have hn₂_le : (n₂ : ℝ) ≤ (2 : ℝ) ^ (62 : ℕ) * s ^ (3 : ℕ) := by
      have h1 : (n₁ : ℝ) + β ≤ 2 * s ^ 2 := by
        rw [← hs_sq]; linarith only [h2_60_gt, hs2_ge, hβ_lt13]
      have h2 : C_m * ((n₁ : ℝ) + β) ≤ ((2 : ℝ) ^ (60 : ℕ) * s) * (2 * s ^ 2) :=
        mul_le_mul hCm_le h1 (by linarith only [hn₁_pos, hβ_pos])
          (mul_nonneg (pow_nonneg (by norm_num) 60) hs_pos.le)
      have hs3_ge14 : (14 : ℝ) ≤ s ^ (3 : ℕ) := by
        have h14 : (14 : ℝ) ≤ (1 : ℝ) ^ (3 : ℕ) * 14 := by norm_num
        have hs_14 : (14 : ℝ) ≤ s := le_trans (by norm_num) (h2_30_gt.trans hs_ge)
        calc (14 : ℝ) ≤ s * 1 := by linarith only [hs_14]
          _ ≤ s * s ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hs_ge1]) hs_pos.le
          _ = s ^ (3 : ℕ) := by ring
      have h3 : ((2 : ℝ) ^ (60 : ℕ) * s) * (2 * s ^ 2) + s ^ (3 : ℕ) ≤
          (2 : ℝ) ^ (62 : ℕ) * s ^ (3 : ℕ) := by
        have hc : ((2 : ℝ) ^ (60 : ℕ) * 2 + 1) ≤ (2 : ℝ) ^ (62 : ℕ) := by norm_num
        have hm := mul_le_mul_of_nonneg_right hc hs3_pos.le
        linarith only [hm, show ((2 : ℝ) ^ (60 : ℕ) * 2 + 1) * s ^ (3 : ℕ) =
          ((2 : ℝ) ^ (60 : ℕ) * s) * (2 * s ^ 2) + s ^ (3 : ℕ) by ring]
      linarith only [hn₂_lt, h2, hγ_lt14, hs3_ge14, h3]
    have hb'_le :
        PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤ (2 : ℝ) ^ (123 : ℕ) * s ^ (4 : ℕ) := by
      rw [PaperLib.Real.lmnCoeffBound_def, Nat.cast_ofNat, hlogB₁, hlogB₂]
      have h2B₁ : 1 ≤ 2 * ((5 / 4 : ℝ) * logε) := by linarith only [hlogε_gt]
      have hdiv1 : |(b₁ : ℝ)| / (2 * 5) ≤ |(b₁ : ℝ)| :=
        div_le_self (abs_nonneg _) (by norm_num)
      have hdiv2 : |(b₂ : ℝ)| / (2 * ((5 / 4 : ℝ) * logε)) ≤ |(b₂ : ℝ)| :=
        div_le_self (abs_nonneg _) h2B₁
      have hb₁_abs : |(b₁ : ℝ)| ≤ C_m * (n₁ : ℝ) + C_m * (n₂ : ℝ) := by
        have h : (b₁ : ℝ) = (m₂ : ℝ) * (n₁ : ℝ) - (m₁ : ℝ) * (n₂ : ℝ) := by
          rw [hb₁_eq]; push_cast; ring
        have hnn1 : 0 ≤ (m₂ : ℝ) * (n₁ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hnn2 : 0 ≤ (m₁ : ℝ) * (n₂ : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hsub : |(b₁ : ℝ)| ≤ (m₂ : ℝ) * (n₁ : ℝ) + (m₁ : ℝ) * (n₂ : ℝ) := by
          rw [h]
          calc |(m₂ : ℝ) * (n₁ : ℝ) - (m₁ : ℝ) * (n₂ : ℝ)|
              ≤ |(m₂ : ℝ) * (n₁ : ℝ)| + |(m₁ : ℝ) * (n₂ : ℝ)| := abs_sub _ _
            _ = (m₂ : ℝ) * (n₁ : ℝ) + (m₁ : ℝ) * (n₂ : ℝ) := by
                rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
        have hm1_le : (m₁ : ℝ) * (n₂ : ℝ) ≤ C_m * (n₂ : ℝ) :=
          mul_le_mul_of_nonneg_right hm₁_lt.le (Nat.cast_nonneg n₂)
        have hm2_le : (m₂ : ℝ) * (n₁ : ℝ) ≤ C_m * (n₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hm₂_lt.le (Nat.cast_nonneg n₁)
        linarith only [hsub, hm1_le, hm2_le]
      have hb₂_abs : |(b₂ : ℝ)| ≤ C_m := by
        have h : (b₂ : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by rw [hb₂_eq]; push_cast; ring
        rw [h, abs_of_neg (by exact_mod_cast (by omega : (m₁ : ℤ) - (m₂ : ℤ) < 0)), neg_sub]
        have hm1_nn : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
        linarith only [hm₂_lt, hm1_nn]
      have hsum_n : (n₁ : ℝ) + (n₂ : ℝ) + 1 ≤ (2 : ℝ) ^ (63 : ℕ) * s ^ (3 : ℕ) := by
        have hs2_le_s3 : s ^ 2 ≤ s ^ (3 : ℕ) := by
          calc s ^ 2 = s ^ 2 * 1 := (mul_one _).symm
            _ ≤ s ^ 2 * s := mul_le_mul_of_nonneg_left hs_ge1 (sq_nonneg s)
            _ = s ^ (3 : ℕ) := by ring
        have h1_le_s3 : (1 : ℝ) ≤ s ^ (3 : ℕ) := by
          calc (1 : ℝ) = 1 ^ 2 := by ring
            _ ≤ s ^ 2 := pow_le_pow_left₀ zero_le_one hs_ge1 2
            _ ≤ s ^ (3 : ℕ) := hs2_le_s3
        have hc : (1 + (2 : ℝ) ^ (62 : ℕ) + 1) ≤ (2 : ℝ) ^ (63 : ℕ) := by norm_num
        have hm := mul_le_mul_of_nonneg_right hc hs3_pos.le
        rw [← hs_sq]
        linarith only [hs2_le_s3, hn₂_le, h1_le_s3, hm,
          show (1 + (2 : ℝ) ^ (62 : ℕ) + 1) * s ^ (3 : ℕ) =
            s ^ (3 : ℕ) + (2 : ℝ) ^ (62 : ℕ) * s ^ (3 : ℕ) + s ^ (3 : ℕ) by ring]
      have hprod : C_m * ((n₁ : ℝ) + (n₂ : ℝ) + 1) ≤
          ((2 : ℝ) ^ (60 : ℕ) * s) * ((2 : ℝ) ^ (63 : ℕ) * s ^ (3 : ℕ)) :=
        mul_le_mul hCm_le hsum_n
          (add_nonneg (add_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg n₂)) zero_le_one)
          (mul_nonneg (pow_nonneg (by norm_num) 60) hs_pos.le)
      have hring : ((2 : ℝ) ^ (60 : ℕ) * s) * ((2 : ℝ) ^ (63 : ℕ) * s ^ (3 : ℕ)) =
          (2 : ℝ) ^ (123 : ℕ) * s ^ (4 : ℕ) := by ring
      have hcomb : C_m * (n₁ : ℝ) + C_m * (n₂ : ℝ) + C_m =
          C_m * ((n₁ : ℝ) + (n₂ : ℝ) + 1) := by ring
      linarith only [hdiv1, hdiv2, hb₁_abs, hb₂_abs, hcomb, hprod, hring]
    have hs_div_ge : (256 : ℝ) ≤ s / (2 : ℝ) ^ (12 : ℕ) := by
      rw [le_div_iff₀ (by norm_num)]
      have hc : (256 : ℝ) * (2 : ℝ) ^ (12 : ℕ) ≤ (1048576 : ℝ) := by norm_num
      linarith only [hc, h2_30_gt, hs_ge]
    have hmax_le :
        max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
          (max (21 / (2 : ℝ)) (1 / 2)) ≤ 14 * (s / (2 : ℝ) ^ (12 : ℕ)) := by
      have h105 : max (21 / (2 : ℝ)) (1 / 2) ≤ 14 * (s / (2 : ℝ) ^ (12 : ℕ)) := by
        have : max (21 / (2 : ℝ)) (1 / 2) = 10.5 := by norm_num
        rw [this]; linarith only [hs_div_ge]
      refine max_le ?_ h105
      by_cases hbc : PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤ 0
      · have h0 : PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ = 0 := by
          rw [PaperLib.Real.lmnCoeffBound_def, Nat.cast_ofNat, hlogB₁, hlogB₂] at hbc ⊢
          have hnn : 0 ≤ |(b₁ : ℝ)| / (2 * 5) +
              |(b₂ : ℝ)| / (2 * ((5 / 4 : ℝ) * logε)) :=
            add_nonneg (div_nonneg (abs_nonneg _) (by norm_num))
              (div_nonneg (abs_nonneg _) (by linarith only [hlogε_gt]))
          linarith only [hbc, hnn]
        rw [h0, Real.log_zero, zero_add]
        linarith only [hs_div_ge]
      · push Not at hbc
        have hlog_eq : Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14 =
            Real.log (Real.exp 0.14 * PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) := by
          rw [Real.log_mul (Real.exp_pos 0.14).ne' hbc.ne', Real.log_exp, add_comm]
        rw [hlog_eq]
        have he014 : Real.exp 0.14 ≤ 2 := by
          have h1 : Real.exp 0.14 ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
          have h2 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          nlinarith only [h1, h2, hsq, hp]
        have hprod_le : Real.exp 0.14 * PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤
            (s / (2 : ℝ) ^ (12 : ℕ)) ^ (14 : ℕ) := by
          have h1 : Real.exp 0.14 * PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤
              (2 : ℝ) ^ (124 : ℕ) * s ^ (4 : ℕ) := by
            calc Real.exp 0.14 * PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂
                ≤ 2 * ((2 : ℝ) ^ (123 : ℕ) * s ^ (4 : ℕ)) :=
                  mul_le_mul he014 hb'_le hbc.le zero_le_two
              _ = (2 : ℝ) ^ (124 : ℕ) * s ^ (4 : ℕ) := by ring
          have hs10 : (2 : ℝ) ^ (300 : ℕ) ≤ s ^ (10 : ℕ) := by
            calc (2 : ℝ) ^ (300 : ℕ) = ((2 : ℝ) ^ (30 : ℕ)) ^ (10 : ℕ) := by rw [← pow_mul]
              _ ≤ s ^ (10 : ℕ) := pow_le_pow_left₀ (pow_nonneg (by norm_num) 30) hs_ge 10
          have h292 : (2 : ℝ) ^ (292 : ℕ) ≤ s ^ (10 : ℕ) :=
            (pow_le_pow_right₀ (by norm_num) (by decide : 292 ≤ 300)).trans hs10
          have hdiv_eq :
              (s / (2 : ℝ) ^ (12 : ℕ)) ^ (14 : ℕ) = s ^ (14 : ℕ) / (2 : ℝ) ^ (168 : ℕ) := by
            rw [div_pow, ← pow_mul]
          rw [hdiv_eq, le_div_iff₀ (pow_pos (by norm_num) 168)]
          calc Real.exp 0.14 * PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ * (2 : ℝ) ^ (168 : ℕ)
              ≤ ((2 : ℝ) ^ (124 : ℕ) * s ^ (4 : ℕ)) * (2 : ℝ) ^ (168 : ℕ) :=
                mul_le_mul_of_nonneg_right h1 (pow_nonneg (by norm_num) 168)
            _ = ((2 : ℝ) ^ (124 : ℕ) * (2 : ℝ) ^ (168 : ℕ)) * s ^ (4 : ℕ) := by ring
            _ = (2 : ℝ) ^ (292 : ℕ) * s ^ (4 : ℕ) := by rw [← pow_add]
            _ ≤ s ^ (10 : ℕ) * s ^ (4 : ℕ) :=
                mul_le_mul_of_nonneg_right h292 (pow_nonneg hs_pos.le 4)
            _ = s ^ (14 : ℕ) := by ring
        have hws_pos : 0 < s / (2 : ℝ) ^ (12 : ℕ) := div_pos hs_pos (pow_pos (by norm_num) 12)
        simpa using log_le_mul_of_le_pow 14 (mul_pos (Real.exp_pos _) hbc) hws_pos hprod_le
    have hmax_nn : 0 ≤ max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
        (max (21 / (2 : ℝ)) (1 / 2)) :=
      le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
    have hsq_le :
        (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
          (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 ≤ (196 / (2 : ℝ) ^ (24 : ℕ)) * (n₁ : ℝ) := by
      calc (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
            (max (21 / (2 : ℝ)) (1 / 2))) ^ 2
          ≤ (14 * (s / (2 : ℝ) ^ (12 : ℕ))) ^ 2 := pow_le_pow_left₀ hmax_nn hmax_le 2
        _ = (196 / (2 : ℝ) ^ (24 : ℕ)) * s ^ 2 := by ring
        _ = (196 / (2 : ℝ) ^ (24 : ℕ)) * (n₁ : ℝ) := by rw [hs_sq]
    have hrhs_lt :
        24.34 * (2 : ℝ) ^ 4 *
          (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
            (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 *
          ((5 / 4 : ℝ) * logε) * 5 ≤ 0.03 * (n₁ : ℝ) * logε := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 24.34 * (2 : ℝ) ^ 4))
        (by linarith only [hlogε_pos] : (0 : ℝ) ≤ ((5 / 4 : ℝ) * logε) * 5)
      have hnum :
          (24.34 : ℝ) * (2 : ℝ) ^ 4 * (196 / (2 : ℝ) ^ (24 : ℕ)) * (5 / 4) * 5 ≤ 0.03 := by
        norm_num
      have hm := mul_le_mul_of_nonneg_right hnum
        (mul_nonneg (Nat.cast_nonneg n₁) hlogε_pos.le)
      linarith only [h1, hm, show 24.34 * (2 : ℝ) ^ 4 *
        ((196 / (2 : ℝ) ^ (24 : ℕ)) * (n₁ : ℝ)) * ((5 / 4 : ℝ) * logε) * 5 =
        ((24.34 : ℝ) * (2 : ℝ) ^ 4 * (196 / (2 : ℝ) ^ (24 : ℕ)) * (5 / 4) * 5) *
          ((n₁ : ℝ) * logε) by ring,
        show 0.03 * ((n₁ : ℝ) * logε) = 0.03 * (n₁ : ℝ) * logε by ring]
    have hlog_CmKc' : Real.log (C_m * K_c) ≤ 0.03 * (n₁ : ℝ) * logε := by
      have hc : (0.01 : ℝ) ≤ 0.03 * logε := by linarith only [hlogε_gt]
      have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n₁)
      linarith only [hlog_CmKc, hm, show (n₁ : ℝ) * (0.03 * logε) =
        0.03 * (n₁ : ℝ) * logε by ring]
    have hn1_log_pos : 0 < (n₁ : ℝ) * logε := mul_pos hn₁_pos hlogε_pos
    linarith only [hlmn_ineq, hrhs_lt, hlog_CmKc', hn1_log_pos]
  have harg_pos : 0 < K_mat * ((n₁ : ℝ) + S_b) :=
    mul_pos hK_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n₁) hSb_pos)
  have harg_lt : K_mat * ((n₁ : ℝ) + S_b) < (2 : ℝ) ^ (118 : ℕ) := by
    have hsum : (n₁ : ℝ) + S_b < (2 : ℝ) ^ (60 : ℕ) + 16 := by linarith only [hn₁_lt60, hSb_lt16]
    have hsum_pos : 0 < (n₁ : ℝ) + S_b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n₁) hSb_pos
    have h1 : K_mat * ((n₁ : ℝ) + S_b) <
        (2 : ℝ) ^ (57 : ℕ) * ((2 : ℝ) ^ (60 : ℕ) + 16) :=
      mul_lt_mul'' hK_lt hsum hK_pos.le hsum_pos.le
    have h2 : (2 : ℝ) ^ (57 : ℕ) * ((2 : ℝ) ^ (60 : ℕ) + 16) < (2 : ℝ) ^ (118 : ℕ) := by norm_num
    linarith only [h1, h2]
  have hl_lt : Real.log (K_mat * ((n₁ : ℝ) + S_b)) < 83 := by
    have hl := Real.log_lt_log harg_pos harg_lt
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have h7 := log_two_lt_seven_tenths
    linarith only [hl, h7]
  have hCm_lt64 : C_m < (2 : ℝ) ^ (64 : ℕ) := by
    rw [hCm_eq]
    by_cases hl_nn : 0 ≤ Real.log (K_mat * ((n₁ : ℝ) + S_b))
    · have h1 : K_mat * Real.log (K_mat * ((n₁ : ℝ) + S_b)) < (2 : ℝ) ^ (57 : ℕ) * 83 :=
        mul_lt_mul'' hK_lt hl_lt hK_pos.le hl_nn
      have h2 : (2 : ℝ) ^ (57 : ℕ) * 83 + (0.39 : ℝ) < (2 : ℝ) ^ (64 : ℕ) := by norm_num
      linarith only [h1, h2]
    · push Not at hl_nn
      have h1 : K_mat * Real.log (K_mat * ((n₁ : ℝ) + S_b)) < 0 :=
        mul_neg_of_pos_of_neg hK_pos hl_nn
      have h2 : (0.39 : ℝ) < (2 : ℝ) ^ (64 : ℕ) := by norm_num
      linarith only [h1, h2]
  have hm₂R : (m₂ : ℝ) < ((2 ^ 64 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact hm₂_lt.trans hCm_lt64
  exact Nat.cast_lt.mp hm₂R

/-- **Main quantitative two-solution elimination bound (`m₂ < 2 ^ 64`)**:
for any `2 ≤ b ≤ 10000` with `minPellFourM b < 2 ^ 350` and `minPellFourN b < 2 ^ 350`, any `a > b`,
and any two positive simultaneous Pell solutions with `x₁ < x₂`, their exponents `(m₁, n₁)` and
`(m₂, n₂)` satisfy `m₁ < m₂ < 2 ^ 64`, `n₁ < n₂`, and the Section 4 continued-fraction and
three-logarithm linear form inequalities with `Cm = 2 ^ 64`. -/
theorem two_simultaneousSol_quadFieldUnit_bounds {a b x₁ y₁ z₁ x₂ y₂ z₂ : ℕ}
    (hb : 2 ≤ b) (hb_hi : b ≤ 10000) (hba : b < a)
    (hM_lt : Pell.minPellFourM b < 2 ^ 350) (hN_lt : Pell.minPellFourN b < 2 ^ 350)
    (h₁ : IsSimultaneousSol a b x₁ y₁ z₁) (h₂ : IsSimultaneousSol a b x₂ y₂ z₂)
    (hx_lt : x₁ < x₂) :
    ∃ m₁ n₁ m₂ n₂ : ℕ,
      1 ≤ m₁ ∧ 1 ≤ n₁ ∧ m₁ < m₂ ∧ n₁ < n₂ ∧ m₂ < 2 ^ 64 ∧
      (x₁ : ℝ) + (y₁ : ℝ) * Real.sqrt a = (pellOneUnit a) ^ m₁ ∧
      (x₁ : ℝ) = ((pellOneUnit a) ^ m₁ + (pellOneUnit a) ^ (-(m₁ : ℤ))) / 2 ∧
      (z₁ : ℝ) + (x₁ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₁ ∧
      (z₂ : ℝ) + (x₂ : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ n₂ ∧
      |((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) -
          ((m₂ - m₁ : ℕ) : ℝ) * cfMu b| <
        cfConstC0 b (2 ^ 64 : ℝ) * (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) ∧
      0 < -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (quadFieldUnit b) -
        Real.log (Real.sqrt b) ∧
      -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (quadFieldUnit b) -
        Real.log (Real.sqrt b) <
        (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) *
          (quadFieldUnit b) ^ (-2 * (n₂ : ℤ)) ∧
      (quadFieldUnit b) ^ n₂ / Real.sqrt b <
        cOne b (quadFieldUnit b) * (pellOneUnit a) ^ m₂ := by
  obtain ⟨hsq_a, hsq_b, _, _, _, _, _, _,
    m₁, n₁, hm₁, hn₁, hadd_a1, hxm1, hadd_b1, hxn1,
    h1_diff, h1_c1, h1_ξ, h1_low, h1_eps⟩ := simultaneousSol_quadFieldUnit_params hb hba h₁
  obtain ⟨_, _, _, _, _, _, _, _,
    m₂, n₂, hm₂, hn₂, _, hxm2, hadd_b2, hxn2,
    h2_diff, h2_c1, h2_ξ, h2_low, h2_eps⟩ := simultaneousSol_quadFieldUnit_params hb hba h₂
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hδ1 : 1 < pellOneUnit a := one_lt_pellOneUnit ha2 hsq_a
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq_b
  have hε_pos : 0 < quadFieldUnit b := zero_lt_one.trans hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hx_ltR : (x₁ : ℝ) < x₂ := by exact_mod_cast hx_lt
  have hm_lt : m₁ < m₂ := by
    by_contra! hm_ge
    rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
    · linarith
    · linarith [half_pow_add_zpow_neg_strictMono' hδ1 hm_gt]
  have hn_lt : n₁ < n₂ := by
    by_contra! hn_ge
    rcases eq_or_lt_of_le hn_ge with rfl | hn_gt
    · linarith
    · linarith [half_pow_sub_zpow_neg_div_strictMono' hε1 hs_pos hn_gt]
  obtain ⟨hK_lt, hlogε_lt, hlog_sb_lt⟩ :=
    quadMatveevCoeffConst_lt_two_pow_57 hb hb_hi hsq_b hM_lt hN_lt
  have hK_ge1 : (1 : ℝ) ≤ quadMatveevCoeffConst b := one_le_quadMatveevCoeffConst hb hsq_b
  have hlogε_gt : (2 / 5 : ℝ) < Real.log (quadFieldUnit b) :=
    two_fifths_lt_log_quadFieldUnit hb hsq_b
  have hlogε_pos : 0 < Real.log (quadFieldUnit b) := by linarith only [hlogε_gt]
  have hc1_lt2 : cOne b (quadFieldUnit b) < 2 := cOne_lt_two hb hε1
  have hc1_gt1 : 1 < cOne b (quadFieldUnit b) := one_lt_cOne (by omega) hε_pos
  have hc1_pos : 0 < cOne b (quadFieldUnit b) := zero_lt_one.trans hc1_gt1
  have hs_le100 : Real.sqrt b ≤ 100 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num; exact_mod_cast hb_hi⟩
  have hs_gt1 : (1 : ℝ) < Real.sqrt b := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
  have hlog_c1s_pos : 0 < Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) :=
    Real.log_pos (by nlinarith only [hc1_gt1, hs_gt1])
  have hγ_b_lt14 :
      Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) / Real.log (quadFieldUnit b) < 14 := by
    have hc1s_lt : cOne b (quadFieldUnit b) * Real.sqrt b < (2 : ℝ) ^ (8 : ℕ) := by
      calc cOne b (quadFieldUnit b) * Real.sqrt b
          ≤ 2 * 100 := mul_le_mul hc1_lt2.le hs_le100 hs_pos.le zero_le_two
        _ < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hl := Real.log_lt_log (mul_pos hc1_pos hs_pos) hc1s_lt
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    have hl56 : Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) < 5.6 := by
      have h7 := log_two_lt_seven_tenths
      linarith only [hl, h7]
    rw [div_lt_iff₀ hlogε_pos]
    linarith only [hl56, hlogε_gt]
  have hβ_pos : 0 < Real.log (Real.sqrt b) / Real.log (quadFieldUnit b) :=
    div_pos (Real.log_pos hs_gt1) hlogε_pos
  have hβ_lt13 : Real.log (Real.sqrt b) / Real.log (quadFieldUnit b) < 13 := by
    rw [div_lt_iff₀ hlogε_pos]; linarith only [hlog_sb_lt, hlogε_gt]
  have hCm1 := quadFieldUnit_m_bound_of_n1 hb hba hsq_a hsq_b hm₁ h1_diff h1_c1 h1_ξ
    h1_diff hm₁ hn₁
  have hCm2 := quadFieldUnit_m_bound_of_n1 hb hba hsq_a hsq_b hm₂ h2_diff h2_c1 h2_ξ
    h1_diff hm₁ hn₁
  have hSb_pos :
      0 < Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) / Real.log (quadFieldUnit b) + 2 := by
    have hdiv := div_pos hlog_c1s_pos hlogε_pos
    linarith only [hdiv]
  have hSb_lt16 :
      Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) / Real.log (quadFieldUnit b) + 2 < 16 := by
    linarith only [hγ_b_lt14]
  have hKc_pos : 0 < cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b) :=
    add_pos (mul_pos (pow_pos hc1_pos 2) hb_pos) hc1_pos
  have hKc_lt :
      cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b) < (2 : ℝ) ^ (16 : ℕ) := by
    have hbR : (b : ℝ) ≤ 10000 := by exact_mod_cast hb_hi
    have hsq_c1 : cOne b (quadFieldUnit b) ^ 2 < 4 := by nlinarith only [hc1_pos, hc1_lt2]
    have hmul_b : cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) ≤ 4 * 10000 :=
      mul_le_mul hsq_c1.le hbR hb_pos.le (by norm_num)
    have hc16 : (4 : ℝ) * 10000 + 2 < (2 : ℝ) ^ (16 : ℕ) := by norm_num
    linarith only [hmul_b, hc1_lt2, hc16]
  generalize hSb_eq :
      Real.log (cOne b (quadFieldUnit b) * Real.sqrt b) / Real.log (quadFieldUnit b) + 2 = S_b at *
  generalize hCm_eq :
      quadMatveevCoeffConst b * Real.log (quadMatveevCoeffConst b * ((n₁ : ℝ) + S_b)) + 0.39 = C_m
  have hm₁_lt_C : (m₁ : ℝ) < C_m := by
    rw [← hCm_eq, ← hSb_eq, ← add_assoc]
    exact hCm1
  have hm₂_lt_C : (m₂ : ℝ) < C_m := by
    rw [← hCm_eq, ← hSb_eq, ← add_assoc]
    exact hCm2
  have hCm_pos : 0 < C_m := (by exact_mod_cast hm₁ : (0 : ℝ) < m₁).trans hm₁_lt_C
  have hnoΔ_C := two_solutions_linearForm_noDelta hb hm₁ hm_lt hn_lt
    hδ1 hε1 hm₂_lt_C.le h1_low h1_eps h2_low h2_eps h1_diff h2_c1
  have hm₂_lt64 : m₂ < 2 ^ 64 := by
    refine pure_real_m2_lt_two_pow_64 hm₁ hm_lt hK_ge1 hK_lt hSb_pos hSb_lt16 hCm_eq.symm
      hm₁_lt_C hm₂_lt_C hKc_pos hKc_lt hlogε_gt hβ_pos hβ_lt13 hγ_b_lt14 rfl rfl
      (Real.log_exp ((5 / 4 : ℝ) * Real.log (quadFieldUnit b))) (Real.log_exp 5)
      (fun _ ↦ hnoΔ_C.2.2) (fun _ ↦ ?_)
    obtain ⟨_, hfin_b, _, hht_b⟩ := quadFieldUnit_quadratic_props hb hsq_b
    let E : IntermediateField ℚ ℝ := ℚ⟮quadFieldUnit b⟯
    have hfin_E : FiniteDimensional ℚ E :=
      FiniteDimensional.of_finrank_pos (by rw [hfin_b]; decide)
    have hmem_ε : quadFieldUnit b ∈ E :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have hmem_sb : Real.sqrt b ∈ E := sqrt_mem_adjoin_quadFieldUnit hb hsq_b
    let γ₁ : E := ⟨quadFieldUnit b, hmem_ε⟩
    let γ₂ : E := ⟨Real.sqrt b, hmem_sb⟩
    have hlogB₁_ge : PaperLib.Real.lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤
        Real.log (Real.exp ((5 / 4 : ℝ) * Real.log (quadFieldUnit b))) := by
      rw [hfin_b, PaperLib.Real.lmnLogBound_def, Nat.cast_ofNat, hht_b, abs_of_pos hlogε_pos,
        Real.log_exp]
      exact max_le (by linarith only [hlogε_pos])
        (max_le (by linarith only [hlogε_pos]) (by linarith only [hlogε_gt]))
    have hlogB₂_ge :
        PaperLib.Real.lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log (Real.exp 5) := by
      have hlsb_pos : 0 < Real.log (Real.sqrt b) := Real.log_pos hs_gt1
      rw [hfin_b, PaperLib.Real.lmnLogBound_def, Nat.cast_ofNat, absLogHeight₁_sqrt b,
        abs_of_pos hlsb_pos, Real.log_exp]
      exact max_le hlog_sb_lt.le (max_le (by linarith only [hlog_sb_lt]) (by norm_num))
    have hub_rpow :
        |(((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℤ) : ℝ) * Real.log (γ₁ : ℝ) +
            (((m₁ : ℤ) - (m₂ : ℤ) : ℤ) : ℝ) * Real.log (γ₂ : ℝ)| ≤
          (C_m * (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b))) *
            (quadFieldUnit b) ^ (-(2 * (n₁ : ℝ))) := by
      have hpow_eq : (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) =
          (quadFieldUnit b) ^ (-(2 * (n₁ : ℝ))) := by
        rw [← Real.rpow_intCast (quadFieldUnit b)]; congr 1; push_cast; ring
      rw [← hpow_eq]
      dsimp [γ₁, γ₂]
      push_cast
      exact hnoΔ_C.2.1.le
    have hlmn := PaperLib.Real.mul_log_sub_log_lt_of_or_ne_zero E hε_pos hs_pos
      (isMulIndepPair_quadFieldUnit_sqrt hb hsq_b) hnoΔ_C.1
      (Real.one_lt_exp_iff.mpr (by linarith only [hlogε_gt]))
      (Real.one_lt_exp_iff.mpr (by norm_num))
      hlogB₁_ge hlogB₂_ge (mul_pos hCm_pos hKc_pos) hε_pos hub_rpow
    rw [PaperLib.Real.lmnLowerBoundRHS_def, hfin_b, Nat.cast_ofNat, Real.log_exp,
      Real.log_exp] at hlmn
    exact hlmn
  have hm₂_le64R : (m₂ : ℝ) ≤ (2 ^ 64 : ℝ) := by
    have : m₂ ≤ 2 ^ 64 := hm₂_lt64.le
    exact_mod_cast this
  obtain ⟨_, hlin64, _⟩ := two_solutions_linearForm_noDelta hb hm₁ hm_lt hn_lt
    hδ1 hε1 hm₂_le64R h1_low h1_eps h2_low h2_eps h1_diff h2_c1
  have hcf :
      |((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) -
          ((m₂ - m₁ : ℕ) : ℝ) * cfMu b| <
        cfConstC0 b (2 ^ 64 : ℝ) * (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) := by
    have hdiv := div_lt_div_of_pos_right hlin64 hlogε_pos
    have hlhs :
        |((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) -
            ((m₂ - m₁ : ℕ) : ℝ) * cfMu b| =
          |((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) * Real.log (quadFieldUnit b) +
            ((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * Real.log (Real.sqrt b)| / Real.log (quadFieldUnit b) := by
      have hin :
          ((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) -
              ((m₂ - m₁ : ℕ) : ℝ) * cfMu b =
            (((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) * Real.log (quadFieldUnit b) +
              ((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * Real.log (Real.sqrt b)) /
              Real.log (quadFieldUnit b) := by
        have hsub_m : ((m₁ : ℤ) - (m₂ : ℤ) : ℝ) = -((m₂ - m₁ : ℕ) : ℝ) := by
          rw [Nat.cast_sub hm_lt.le]; push_cast; ring
        rw [hsub_m, cfMu_def]
        field_simp [hlogε_pos.ne']
        ring
      rw [hin, abs_div, abs_of_pos hlogε_pos]
    have hrhs :
        (2 ^ 64 : ℝ) * (cOne b (quadFieldUnit b) ^ 2 * (b : ℝ) + cOne b (quadFieldUnit b)) *
            (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) / Real.log (quadFieldUnit b) =
          cfConstC0 b (2 ^ 64 : ℝ) * (quadFieldUnit b) ^ (-2 * (n₁ : ℤ)) := by
      rw [cfConstC0_def]; ring
    rwa [← hlhs, hrhs] at hdiv
  exact ⟨m₁, n₁, m₂, n₂, hm₁, hn₁, hm_lt, hn_lt, hm₂_lt64,
    hadd_a1, hxm1, hadd_b1, hadd_b2, hcf, h2_low, h2_eps, h2_c1⟩

end Papers.arxiv_2406_06191
