module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03633.LTDF

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.GilbertVarshamov

/-!
# Section 6 (Part 2): Unconditional AK19 + Justesen Parameter Instantiation for LTDF

Proves `exists_ltdfParams_ak19_justesen`, instantiating `LTDFParams` unconditionally for any
desired lossiness factor `Γ > 1` using Applebaum–Kachlon and Justesen codes.
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-! ### Unconditional Joint Non-Vacuity of `LTDFParams` (AK19 + Justesen) -/

/-- **Unconditional Joint Non-Vacuity of `LTDFParams` (`fig:LTDF` + Theorem 4.5 + Lemma 3.11)**:
for EVERY desired lossiness factor $\Gamma > 1$, instantiating $k = 6$ and $D = \Gamma + 1$ via
Applebaum–Kachlon (`ak19_exists_goodSparseDist`) and Justesen
(`exists_asymptoticallyGood_binary_linear_codes`) yields a concrete `LTDFParams` bundle `P` with
`P.Γ = Γ` and positive input length `∀ sec, 1 ≤ P.t sec * P.sBlock sec`, satisfying all hypotheses
of `aboltdfConstruction_isABOLTDF` and `ltdfConstruction_isLTDF` simultaneously. -/
theorem exists_ltdfParams_ak19_justesen (Γ : ℝ) (hΓ : 1 < Γ) :
    ∃ P : LTDFParams, P.Γ = Γ ∧ ∀ sec, 1 ≤ P.t sec * P.sBlock sec := by
  let D : ℝ := Γ + 1
  have hD_gt_Γ : Γ < D := by dsimp [D]; linarith
  have hD_gt_1 : 1 < D := by linarith
  have hk_even : Even 6 := by decide
  have hk6 : 6 ≤ 6 := le_rfl
  obtain ⟨c, δ, hc1, hck, hδ_lo, hδ_hi, hexp_lt_c⟩ :=
    ak19_compression_regime_overlap hk_even hk6 hD_gt_1
  obtain ⟨M_base, hM_base⟩ := ak19_exists_goodSparseDist 6 hk_even hk6 c hc1 hck
  obtain ⟨δ_C, ρ_C, p_C, hδC_pos, hδC_lt, hρC_pos, hρC_le1, hJustesen⟩ :=
    exists_asymptoticallyGood_binary_linear_codes
  -- Harmonic partner `D' = Γ * D / (D - Γ) = Γ * (Γ + 1) > 0` with `1 / D + 1 / D' = 1 / Γ`!
  let D' : ℝ := Γ * D / (D - Γ)
  obtain ⟨-, hD'_pos, hharm⟩ := ltdf_dPrime_sign_note hΓ hD_gt_Γ
  -- Choose `γ ∈ (0, δ_C]` small enough so `binEntropyBase2 γ ≤ ρ_C / D'`!
  -- By `lem:entropy-approx`, `binEntropyBase2 γ < γ * logb 2 (4 / γ) = (γ / log 2) * log (4 / γ)`.
  -- Using `log(4 / γ) < 2 / √γ` (`log x < x` on `√(4 / γ) = 2 / √γ`), for `x = √γ`,
  -- `γ * log(4 / γ) = x^2 * 2 * log(2 / x) ≤ x^2 * 2 * (2 / x) = 4 * x = 4 * √γ`!
  -- So picking `γ := min δ_C ((ρ_C * Real.log 2 / (8 * D')) ^ 2)` guarantees `binEntropyBase2 γ <
  -- ρ_C / D'`!
  let γ_cand : ℝ := (min (1 / 4) (ρ_C * Real.log 2 / (8 * D'))) ^ 2
  let γ : ℝ := min δ_C γ_cand
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_cand_pos : 0 < γ_cand := by
    dsimp [γ_cand]
    exact sq_pos_of_pos (lt_min (by norm_num) (by positivity))
  have hγ_pos : 0 < γ := lt_min hδC_pos hγ_cand_pos
  have hγ_le_δC : γ ≤ δ_C := min_le_left _ _
  have hγ_lt_quarter : γ ≤ 1 / 16 := by
    have h1 : γ ≤ γ_cand := min_le_right _ _
    have h2 : min (1 / 4) (ρ_C * Real.log 2 / (8 * D')) ≤ 1 / 4 := min_le_left _ _
    have h3 : γ_cand ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_min (by norm_num) (by positivity)) h2 2
    linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
  have hent_γ_le : binEntropyBase2 γ ≤ ρ_C / D' := by
    obtain ⟨-, hent_ub⟩ := binEntropyBase2_mem_Ioo hγ_pos (by linarith)
    rw [Real.logb] at hent_ub
    -- Bound `Real.log (4 / γ) = 2 * Real.log (2 / √γ) < 4 / √γ`
    have hsqrt_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    have hlog_bound : Real.log (4 / γ) ≤ 4 / Real.sqrt γ := by
      have hsq : (2 / Real.sqrt γ) ^ 2 = 4 / γ := by
        rw [div_pow, Real.sq_sqrt hγ_pos.le]
        norm_num
      rw [← hsq, Real.log_pow, Nat.cast_ofNat]
      have h1 : Real.log (2 / Real.sqrt γ) ≤ 2 / Real.sqrt γ - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      linarith [show 2 * (2 / Real.sqrt γ - 1) = 4 / Real.sqrt γ - 2 by ring]
    have hprod_le : γ * Real.log (4 / γ) ≤ 4 * Real.sqrt γ := by
      calc
        γ * Real.log (4 / γ) ≤ γ * (4 / Real.sqrt γ) :=
          mul_le_mul_of_nonneg_left hlog_bound hγ_pos.le
        _ = (Real.sqrt γ * Real.sqrt γ) * (4 / Real.sqrt γ) := by
          rw [Real.mul_self_sqrt hγ_pos.le]
        _ = 4 * Real.sqrt γ := by field_simp [hsqrt_pos.ne']
    have hsqrt_le : Real.sqrt γ ≤ ρ_C * Real.log 2 / (8 * D') := by
      have hle_cand : Real.sqrt γ ≤ Real.sqrt γ_cand := Real.sqrt_le_sqrt (min_le_right _ _)
      dsimp [γ_cand] at hle_cand
      rw [Real.sqrt_sq (le_min (by norm_num) (by positivity))] at hle_cand
      exact hle_cand.trans (min_le_right _ _)
    have hdiv_le : γ * Real.log (4 / γ) / Real.log 2 ≤ ρ_C / (2 * D') := by
      rw [div_le_iff₀ hlog2_pos]
      have h4 : 4 * Real.sqrt γ ≤ ρ_C * Real.log 2 / (2 * D') := by
        have hmul4 := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 4)
        have heq4 : 4 * (ρ_C * Real.log 2 / (8 * D')) = ρ_C * Real.log 2 / (2 * D') := by
          field_simp [hD'_pos.ne']; ring
        linarith
      exact hprod_le.trans (by rw [div_mul_eq_mul_div]; linarith)
    rw [← mul_div_assoc] at hent_ub
    have hpos_half : 0 < ρ_C / (2 * D') := by positivity
    have htwo_half : ρ_C / (2 * D') + ρ_C / (2 * D') = ρ_C / D' := by
      field_simp [hD'_pos.ne']; ring
    linarith
  -- Choose `α > 0` large enough so `log(1 + α) - 1 ≥ (2 * log 2) / γ`:
  let α : ℝ := Real.exp (1 + 2 * Real.log 2 / γ)
  have hα_pos : 0 < α := Real.exp_pos _
  have hlog_1α : 1 + 2 * Real.log 2 / γ < Real.log (1 + α) := by
    conv_lhs => rw [← Real.log_exp (1 + 2 * Real.log 2 / γ)]
    dsimp [α]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  -- Dimension sequences (reusing the exact polynomial growth design from `CRHF`)
  have hδ_pos : 0 < δ := by
    obtain ⟨hhalf, -⟩ := deltaCompress_mem_Ioo (by decide : 3 ≤ 6) hD_gt_1
    linarith
  let d_n : ℕ := ⌈(2 : ℝ) / δ⌉₊ + 1
  have hdn_δ_ge2 : 2 ≤ (d_n : ℝ) * δ := by
    have h1 : (2 : ℝ) / δ ≤ (⌈(2 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 ≤ (⌈(2 : ℝ) / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
    dsimp [d_n]; push_cast; nlinarith
  have hcd_pos : 0 < c - δ := by linarith
  let M_0 : ℕ := max 24 (⌈(3 : ℝ) ^ (1 / (c - δ))⌉₊ + 1)
  have hM0_24 : 24 ≤ M_0 := le_max_left _ _
  have hM0_pos : 0 < M_0 := lt_of_lt_of_le (by decide : 0 < 24) hM0_24
  let nDim (sec : ℕ) : ℕ := (M_0 * (sec + 2)) ^ d_n
  let m (sec : ℕ) : ℕ := ⌊(nDim sec : ℝ) ^ c⌋₊
  let t (sec : ℕ) : ℕ := ⌊(nDim sec : ℝ) ^ δ⌋₊
  let sBlock (sec : ℕ) : ℕ := Nat.log 2 (m sec / t sec)
  have hn_ge_M0 : ∀ sec, M_0 * (sec + 2) ≤ nDim sec := fun sec ↦ by
    dsimp [nDim]
    calc
      M_0 * (sec + 2) = (M_0 * (sec + 2)) ^ 1 := (pow_one _).symm
      _ ≤ (M_0 * (sec + 2)) ^ d_n :=
        Nat.pow_le_pow_right (Nat.mul_pos hM0_pos (Nat.succ_pos _)) (by dsimp [d_n]; omega)
  have hn_ge_24 : ∀ sec, 24 * (sec + 2) ≤ nDim sec := fun sec ↦
    (Nat.mul_le_mul_right (sec + 2) hM0_24).trans (hn_ge_M0 sec)
  have hn_pos_nat : ∀ sec, 1 ≤ nDim sec := fun sec ↦
    lt_of_lt_of_le (by omega : 0 < 24 * (sec + 2)) (hn_ge_24 sec)
  have ht_ge : ∀ sec, 2 * sec + 4 ≤ t sec := by
    intro sec
    dsimp [t]
    have hrpow_ge : (24 * ((sec : ℝ) + 2)) ^ (2 : ℝ) ≤ (nDim sec : ℝ) ^ δ := by
      have hn_cast : (nDim sec : ℝ) = ((M_0 : ℝ) * ((sec : ℝ) + 2)) ^ d_n := by
        dsimp [nDim]; push_cast; rfl
      rw [hn_cast, ← Real.rpow_natCast ((M_0 : ℝ) * ((sec : ℝ) + 2)) d_n,
        ← Real.rpow_mul (by positivity)]
      have h1 : (24 * ((sec : ℝ) + 2)) ^ (2 : ℝ) ≤ ((M_0 : ℝ) * ((sec : ℝ) + 2)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (by have := Nat.mul_le_mul_right (sec + 2) hM0_24; exact_mod_cast this) (by norm_num)
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith [hdn_δ_ge2]))
      have hm1 : 1 ≤ M_0 * (sec + 2) := Nat.mul_pos hM0_pos (Nat.succ_pos _)
      exact_mod_cast hm1
    rw [Real.rpow_two] at hrpow_ge
    refine Nat.le_floor ?_
    push_cast
    have hlin : 2 * (sec : ℝ) + 4 ≤ (24 * ((sec : ℝ) + 2)) ^ 2 := by
      calc
        2 * (sec : ℝ) + 4 ≤ (24 * ((sec : ℝ) + 2)) * 1 := by linarith
        _ ≤ (24 * ((sec : ℝ) + 2)) * (24 * ((sec : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (24 * ((sec : ℝ) + 2)) ^ 2 := (sq _).symm
    exact hlin.trans hrpow_ge
  have hsBlock_ge1 : ∀ sec, 1 ≤ sBlock sec := by
    intro sec
    dsimp [sBlock]
    have ht_pos : 0 < t sec := by have := ht_ge sec; omega
    have h2 : 2 ≤ m sec / t sec := by
      rw [Nat.le_div_iff_mul_le ht_pos]
      dsimp [m, t]
      have hn_ge : (3 : ℝ) ^ (1 / (c - δ)) ≤ (nDim sec : ℝ) := by
        have h1 : (3 : ℝ) ^ (1 / (c - δ)) ≤ (M_0 : ℝ) := by
          have := le_max_right 24 (⌈(3 : ℝ) ^ (1 / (c - δ))⌉₊ + 1)
          have hceil := Nat.le_ceil ((3 : ℝ) ^ (1 / (c - δ)))
          have hM0R : (⌈(3 : ℝ) ^ (1 / (c - δ))⌉₊ + 1 : ℝ) ≤ (M_0 : ℝ) := by exact_mod_cast this
          linarith
        have h2' : (M_0 : ℝ) ≤ (nDim sec : ℝ) := by
          have hmul : M_0 ≤ M_0 * (sec + 2) := Nat.le_mul_of_pos_right M_0 (by omega)
          exact_mod_cast hmul.trans (hn_ge_M0 sec)
        exact h1.trans h2'
      have hgap3 : (3 : ℝ) ≤ (nDim sec : ℝ) ^ (c - δ) := by
        have h := Real.rpow_le_rpow (by positivity) hn_ge hcd_pos.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hcd_pos.ne', Real.rpow_one] at h
      have ht_le : (⌊(nDim sec : ℝ) ^ δ⌋₊ : ℝ) ≤ (nDim sec : ℝ) ^ δ := Nat.floor_le (by positivity)
      have hnc : (nDim sec : ℝ) ^ c = (nDim sec : ℝ) ^ (c - δ) * (nDim sec : ℝ) ^ δ := by
        rw [← Real.rpow_add (by positivity)]; ring_nf
      refine Nat.le_floor ?_
      rw [hnc]; push_cast
      exact mul_le_mul ((by norm_num : (2 : ℝ) ≤ 3).trans hgap3) ht_le
        (by positivity) (by positivity)
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using h2)
  have htTilde_pos : ∀ sec, 1 ≤ t sec * sBlock sec := fun sec ↦
    Nat.mul_pos (by have := ht_ge sec; omega) (hsBlock_ge1 sec)
  have hhw : ∀ sec, t sec * 2 ^ (sBlock sec) ≤ m sec := by
    intro sec
    dsimp [sBlock]
    have ht_pos : 0 < t sec := by have := ht_ge sec; omega
    have hdiv_ne : m sec / t sec ≠ 0 := by
      have h1 := hsBlock_ge1 sec; intro hz; dsimp [sBlock] at h1; rw [hz] at h1; simp at h1
    exact (Nat.mul_comm _ _).trans_le
      ((Nat.le_div_iff_mul_le ht_pos).mp (Nat.pow_log_le_self 2 hdiv_ne))
  -- Choose Justesen code `(ell sec, C_gen sec, dec sec)` at message dimension `t sec * sBlock sec ≥
  -- 1`!
  choose ell C_gen dec hell_spec using fun sec ↦ hJustesen (t sec * sBlock sec) (htTilde_pos sec)
  let ε (sec : ℕ) : ℝ := γ / ((α + 1) * (t sec : ℝ))
  -- Polynomial bounds
  let q_n : Polynomial ℕ := (Polynomial.C M_0 * (Polynomial.X + Polynomial.C 2)) ^ d_n
  have hn_eval : ∀ sec, nDim sec ≤ q_n.eval sec := fun sec ↦ by simp [q_n, nDim]
  have hn_poly : Cslib.PolynomiallyBounded nDim :=
    (Cslib.PolynomiallyBounded.polynomial_eval q_n).mono_of_le hn_eval
  have hm_poly : Cslib.PolynomiallyBounded m := by
    refine (hn_poly.pow ⌈c⌉₊).mono_of_le fun sec ↦ ?_
    change ⌊(nDim sec : ℝ) ^ c⌋₊ ≤ nDim sec ^ ⌈c⌉₊
    refine Nat.floor_le_of_le ?_
    have h1 := Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (hn_pos_nat sec)) (Nat.le_ceil c)
    rwa [Real.rpow_natCast, ← Nat.cast_pow] at h1
  have hs_poly : Cslib.PolynomiallyBounded sBlock := (hm_poly.div t).log 2
  have ht_poly : Cslib.PolynomiallyBounded t :=
    hm_poly.mono_of_le fun sec ↦
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 2) _)).trans (hhw sec)
  have hell_poly : Cslib.PolynomiallyBounded ell := by
    let mult : ℕ := ⌈1 / ρ_C⌉₊
    refine ((Cslib.PolynomiallyBounded.const mult).mul (ht_poly.mul hs_poly)).mono_of_le
      fun sec ↦ ?_
    dsimp only
    have hρL := (hell_spec sec).2.1
    have hL_le : (ell sec : ℝ) ≤ (mult : ℝ) * ((t sec * sBlock sec : ℕ) : ℝ) := by
      have h1 : (ell sec : ℝ) ≤ (1 / ρ_C) * ((t sec * sBlock sec : ℕ) : ℝ) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hρC_pos, mul_comm]
        exact hρL
      exact h1.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    exact_mod_cast hL_le
  have hdec_poly : Cslib.PolynomiallyBounded (fun sec ↦ p_C.eval (ell sec)) :=
    (Cslib.PolynomiallyBounded.polynomial_eval p_C).comp hell_poly
  have hn_tendsto : Filter.Tendsto nDim Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun sec ↦ (Nat.le_add_right sec 2).trans
      ((Nat.le_mul_of_pos_left _ hM0_pos).trans (hn_ge_M0 sec)))
      Filter.tendsto_id
  have hGood : IsGoodSparseDist nDim m (fun _ ↦ 6) (fun sec ↦ M_base (nDim sec)) :=
    hM_base.comp_nDim ⟨q_n, hn_eval⟩ hn_tendsto
      ⟨id, Cslib.PolynomiallyBounded.id, Filter.Eventually.of_forall fun sec ↦
        (Nat.le_add_right sec 2).trans
          ((Nat.le_mul_of_pos_left _ hM0_pos).trans (hn_ge_M0 sec))⟩
  -- Check `hNoise_tail` (`∀ sec`)!
  have hNoise_tail : ∀ sec,
      Real.exp ((γ * (ell sec : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α))) ≤
        (2 : ℝ) ^ (-2 * ((t sec * sBlock sec : ℕ) : ℝ)) := by
    intro sec
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hk_le_L : ((t sec * sBlock sec : ℕ) : ℝ) ≤ (ell sec : ℝ) := by
      exact_mod_cast (hell_spec sec).1
    -- Since `log(1 + α) > 1 + 2 * log 2 / γ`, we have `α - (1 + α) * log(1 + α) < -1 - (1 + α) * (2
    -- * log 2 / γ)`!
    have hneg_factor :
        (α - (1 + α) * Real.log (1 + α)) / (α + 1) ≤ -(2 * Real.log 2 / γ) := by
      have hpos1 : 0 < 1 + α := by linarith
      rw [div_le_iff₀ (by linarith : 0 < α + 1)]
      have hmul := mul_lt_mul_of_pos_left hlog_1α hpos1
      nlinarith
    have h1 :
        (γ * (ell sec : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α)) ≤
          -2 * Real.log 2 * (ell sec : ℝ) := by
      have hrew :
          (γ * (ell sec : ℝ) / (α + 1)) * (α - (1 + α) * Real.log (1 + α)) =
            γ * (ell sec : ℝ) * ((α - (1 + α) * Real.log (1 + α)) / (α + 1)) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hneg_factor (by positivity : 0 ≤ γ * (ell sec : ℝ))
      have hrhs : γ * (ell sec : ℝ) * -(2 * Real.log 2 / γ) = -2 * Real.log 2 * (ell sec : ℝ) := by
        field_simp [hγ_pos.ne']
      linarith
    have h2 : -2 * Real.log 2 * (ell sec : ℝ) ≤
        Real.log 2 * (-2 * ((t sec * sBlock sec : ℕ) : ℝ)) := by
      have hmul2 := mul_le_mul_of_nonneg_left hk_le_L hlog2_pos.le
      linarith [show -2 * Real.log 2 * (ell sec : ℝ) = -2 * (Real.log 2 * (ell sec : ℝ)) by ring,
        show Real.log 2 * (-2 * ((t sec * sBlock sec : ℕ) : ℝ)) =
          -2 * (Real.log 2 * ((t sec * sBlock sec : ℕ) : ℝ)) by ring]
    exact h1.trans h2
  -- Check `hLossy_bound` eventually (`6-LTDF.tex:139-143`)!
  have hLossy_bound : ∀ᶠ sec in Filter.atTop,
      ((hammingBallLe (nDim sec) (6 * t sec)).card : ℝ) *
        ((hammingBallLe (ell sec) ⌊γ * (ell sec : ℝ)⌋₊).card : ℝ) ≤
        (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) / Γ) := by
    obtain ⟨N_comp, hcomp_ineq⟩ :=
      compression_regime_inequality (by decide : 3 ≤ 6) hD_gt_1 hδ_lo hδ_hi
    have htend_nR : Filter.Tendsto (fun sec : ℕ ↦ (nDim sec : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hn_tendsto
    have hexp_gap_pos : 0 < c - (1 + (D * (6 : ℝ) - 1) * (1 - δ)) := by
      norm_num at hexp_lt_c
      linarith
    have htend_mgap := (tendsto_rpow_atTop hexp_gap_pos).comp htend_nR
    filter_upwards [hn_tendsto.eventually_ge_atTop N_comp,
      htend_mgap.eventually_gt_atTop 4] with sec hn_N hmgap4
    obtain ⟨_, _, hb_ineq⟩ := hcomp_ineq (nDim sec) hn_N
    have hm_lt_2sp : m sec < 2 * (t sec * 2 ^ (sBlock sec)) := by
      have ht_pos : 0 < t sec := by have := ht_ge sec; omega
      have hdiv_lt : m sec / t sec < 2 ^ (sBlock sec + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have hmod := Nat.div_add_mod (m sec) (t sec)
      have hrem := Nat.mod_lt (m sec) ht_pos
      have hle_mul : t sec * (m sec / t sec + 1) ≤ t sec * (2 * 2 ^ (sBlock sec)) := by
        rw [pow_succ'] at hdiv_lt
        exact Nat.mul_le_mul_left _ hdiv_lt
      rw [Nat.mul_add, mul_one, Nat.mul_left_comm] at hle_mul
      omega
    have hmcomp_lt : mCompress (nDim sec) 6 D δ < ((t sec * 2 ^ (sBlock sec) : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < (nDim sec : ℝ) :=
        Nat.cast_pos.mpr (hn_pos_nat sec)
      have hprod :
          (nDim sec : ℝ) ^ c =
            (nDim sec : ℝ) ^ (c - (1 + (D * (6 : ℝ) - 1) * (1 - δ))) *
              mCompress (nDim sec) 6 D δ := by
        rw [mCompress_eq, ← Real.rpow_add hn_pos]; congr 1; ring
      have hm_pos : 0 < mCompress (nDim sec) 6 D δ := by
        rw [mCompress_eq]
        exact Real.rpow_pos_of_pos hn_pos _
      have hm1 : 1 ≤ mCompress (nDim sec) 6 D δ := by
        rw [mCompress_eq]
        refine Real.one_le_rpow (Nat.one_le_cast.mpr (hn_pos_nat sec)) ?_
        have hD6 : 0 ≤ D * (6 : ℝ) - 1 := by norm_num; linarith [hD_gt_1]
        exact add_nonneg zero_le_one (mul_nonneg hD6 (by linarith [hδ_hi]))
      have h4 : 4 * mCompress (nDim sec) 6 D δ < (nDim sec : ℝ) ^ c := by
        rw [hprod]; exact mul_lt_mul_of_pos_right hmgap4 hm_pos
      have hm_gt : (nDim sec : ℝ) ^ c - 1 < (m sec : ℝ) := by
        dsimp [m]; linarith [Nat.lt_floor_add_one ((nDim sec : ℝ) ^ c)]
      have hltR : (m sec : ℝ) < 2 * ((t sec * 2 ^ (sBlock sec) : ℕ) : ℝ) := by
        exact_mod_cast hm_lt_2sp
      linarith
    obtain ⟨hball_mid, hmid_reg⟩ := hb_ineq (2 ^ (sBlock sec)) hmcomp_lt
    have hball_lt_reg :
        ((hammingBallLe (nDim sec) (6 * t sec)).card : ℝ) ^ D <
          ((2 : ℝ) ^ (t sec * sBlock sec) : ℝ) := by
      have htr := hball_mid.trans hmid_reg
      change ((hammingBallLe (nDim sec) (6 * t sec)).card : ℝ) ^ D <
        ((regularHammingBall (t sec) (2 ^ (sBlock sec))).card : ℝ) at htr
      rw [card_regularHammingBall_eq_pow, ← pow_mul, Nat.mul_comm (sBlock sec)] at htr
      have hpow2 : (((2 ^ (t sec * sBlock sec) : ℕ) : ℝ)) = (2 : ℝ) ^ (t sec * sBlock sec) := by
        rw [Nat.cast_pow]; congr 1
      rwa [hpow2] at htr
    -- Raise both sides of `hball_lt_reg` to `1 / D > 0`!
    have hball1 :
        ((hammingBallLe (nDim sec) (6 * t sec)).card : ℝ) ≤
          (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) / D) := by
      have hposD : 0 < 1 / D := by positivity
      have hr := Real.rpow_le_rpow (by positivity) hball_lt_reg.le hposD.le
      rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel (by linarith : D ≠ 0),
        Real.rpow_one, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div] at hr
      exact hr
    -- Bound `|hammingBallLe (ell sec) ⌊γ * ell sec⌋₊| ≤ 2 ^ (ell sec * H(γ)) ≤ 2 ^ (tTilde / D')`!
    have hball2 :
        ((hammingBallLe (ell sec) ⌊γ * (ell sec : ℝ)⌋₊).card : ℝ) ≤
          (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) / D') := by
      rw [card_hammingBallLe_eq_volume]
      have hvol := Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le
        (M := 2) (m₀ := ell sec) (d := ⌊γ * (ell sec : ℝ)⌋₊) (p := γ)
        (by decide : 2 ≤ 2) hγ_pos.le (by linarith [hγ_lt_quarter] : γ ≤ 1 - (2 : ℝ)⁻¹)
        (Nat.floor_le (mul_nonneg hγ_pos.le (Nat.cast_nonneg _)))
      have hexp_le :
          (ell sec : ℝ) * Real.qaryEntropyBase 2 γ ≤ ((t sec * sBlock sec : ℕ) : ℝ) / D' := by
        have hρL : (ell sec : ℝ) ≤ ((t sec * sBlock sec : ℕ) : ℝ) / ρ_C := by
          rw [le_div_iff₀ hρC_pos, mul_comm]
          exact (hell_spec sec).2.1
        have hent_nonneg : 0 ≤ binEntropyBase2 γ := by
          obtain ⟨hlo, -⟩ := binEntropyBase2_mem_Ioo hγ_pos (by linarith [hγ_lt_quarter])
          have hlog_pos : 0 < Real.logb 2 (1 / γ) :=
            Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hγ_pos]; linarith [hγ_lt_quarter])
          exact (mul_pos hγ_pos hlog_pos).le.trans hlo.le
        calc
          (ell sec : ℝ) * Real.qaryEntropyBase 2 γ
              = (ell sec : ℝ) * binEntropyBase2 γ := rfl
          _ ≤ (((t sec * sBlock sec : ℕ) : ℝ) / ρ_C) * (ρ_C / D') :=
              mul_le_mul hρL hent_γ_le hent_nonneg (by positivity)
          _ = ((t sec * sBlock sec : ℕ) : ℝ) / D' := by
              field_simp [hρC_pos.ne', hD'_pos.ne']
      exact hvol.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
    calc
      ((hammingBallLe (nDim sec) (6 * t sec)).card : ℝ) *
          ((hammingBallLe (ell sec) ⌊γ * (ell sec : ℝ)⌋₊).card : ℝ)
          ≤ (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) / D) *
              (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) / D') :=
            mul_le_mul hball1 hball2 (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) * (1 / D + 1 / D')) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
      _ = (2 : ℝ) ^ (((t sec * sBlock sec : ℕ) : ℝ) / Γ) := by
            rw [hharm, mul_one_div]
  refine ⟨{
    k := 6
    Γ := Γ
    D := D
    δ := δ
    δ_C := δ_C
    γ := γ
    α := α
    nDim := nDim
    rDim := fun sec ↦ nDim sec / 2
    m := m
    t := t
    sBlock := sBlock
    ell := ell
    ε := ε
    M := fun sec ↦ M_base (nDim sec)
    C_gen := C_gen
    dec := dec
    decSize := fun sec ↦ p_C.eval (ell sec)
    hk := by decide
    hΓ := hΓ
    hD := hD_gt_Γ
    hδ_lo := hδ_lo
    hδ_hi := hδ_hi
    hγ_pos := hγ_pos
    hγ_le_δC := hγ_le_δC
    hα_pos := hα_pos
    hw := hhw
    hn_poly := hn_poly
    hr_poly := hn_poly.div (fun _ ↦ 2)
    hm_poly := hm_poly
    hs_poly := hs_poly
    hell_poly := hell_poly
    hdec_poly := hdec_poly
    hGood := hGood
    hDec := fun sec ↦ (hell_spec sec).2.2
    hε0 := fun sec ↦ by dsimp [ε]; positivity
    hε1 := fun sec ↦ by
      dsimp [ε]
      refine div_le_one_of_le₀ ?_ (by positivity)
      have ht1 : (1 : ℝ) ≤ (t sec : ℝ) := by
        have := ht_ge sec; exact_mod_cast (by omega : 1 ≤ t sec)
      have hα1 : (1 : ℝ) ≤ α + 1 := by linarith
      exact (hγ_lt_quarter.trans (by norm_num : (1 / 16 : ℝ) ≤ 1 * 1)).trans
        (mul_le_mul hα1 ht1 zero_le_one (by positivity))
    hε_rate := Filter.Eventually.of_forall fun sec ↦ by
      dsimp [ε]
      have ht_pos : (0 : ℝ) < (t sec : ℝ) := by
        have := ht_ge sec; exact_mod_cast (by omega : 0 < t sec)
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ ht_pos.ne']
    hNoise_tail := Filter.Eventually.of_forall hNoise_tail
    htTilde_ge_sec := Filter.Eventually.of_forall fun sec ↦
      (by have := ht_ge sec; omega : 2 * sec ≤ t sec).trans
        (Nat.le_mul_of_pos_right _ (hsBlock_ge1 sec))
    hLossy_bound := hLossy_bound
  }, rfl, htTilde_pos⟩

end Papers.arxiv_2402_03633

end
