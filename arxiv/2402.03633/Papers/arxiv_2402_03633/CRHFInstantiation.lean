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

public import Papers.arxiv_2402_03633.CRHF

import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.GilbertVarshamov

/-!
# Section 5 (Part 3): Unconditional AK19 Parameter Non-Vacuity for CRHF

Proves `exists_crhfParams_ak19`, instantiating `CRHFParams` unconditionally via Applebaum–Kachlon at
`k = 6, D = 3`.
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-! ### Unconditional Non-Vacuity / Concrete AK19 Parameter Instantiation (`fig:CRHF`) -/

/-- **Unconditional Joint Non-Vacuity of `CRHFParams` (`fig:CRHF` + AK19 Theorem 4.5)**: using
Applebaum–Kachlon at $k = 6$, compression factor $D = 3 > 2$, and sample exponent $c \in (1, 3 / 2)$
from `ak19_compression_regime_overlap`, there exists a concrete `CRHFParams` bundle satisfying all
hypotheses of `crhfConstruction_isCRHF` simultaneously. -/
theorem exists_crhfParams_ak19 : Nonempty CRHFParams := by
  have hk_even : Even 6 := by decide
  have hk6 : 6 ≤ 6 := le_rfl
  have hD : (1 : ℝ) < 3 := by norm_num
  obtain ⟨c, δ, hc1, hck, hδ_lo, hδ_hi, hexp_lt_c⟩ :=
    ak19_compression_regime_overlap hk_even hk6 hD
  obtain ⟨M_base, hM_base⟩ := ak19_exists_goodSparseDist 6 hk_even hk6 c hc1 hck
  -- Set `ρ = 1 / 2 - 1 / 3 = 1 / 6`!
  -- Choose `nDim sec = (16 * (sec + 2)) ^ d_n` where `d_n = ⌈2 / δ⌉₊ ≥ 3` so `(nDim sec) ^ δ ≥ 16 *
  -- (sec + 2)`!
  let d_n : ℕ := ⌈(2 : ℝ) / δ⌉₊ + 1
  have hδ_pos : 0 < δ := by
    obtain ⟨hhalf, -⟩ := deltaCompress_mem_Ioo (by decide : 3 ≤ 6) hD
    linarith
  have hdn_δ_ge2 : 2 ≤ (d_n : ℝ) * δ := by
    have h1 : (2 : ℝ) / δ ≤ (⌈(2 : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 ≤ (⌈(2 : ℝ) / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδ_pos).mp h1
    dsimp [d_n]
    push_cast
    nlinarith
  have hcd_pos : 0 < c - δ := by linarith
  let M_0 : ℕ := max 24 (⌈(3 : ℝ) ^ (1 / (c - δ))⌉₊ + 1)
  let nDim' (sec : ℕ) : ℕ := (M_0 * (sec + 2)) ^ d_n
  let m' (sec : ℕ) : ℕ := ⌊(nDim' sec : ℝ) ^ c⌋₊
  let t' (sec : ℕ) : ℕ := ⌊(nDim' sec : ℝ) ^ δ⌋₊
  let sBlock' (sec : ℕ) : ℕ := Nat.log 2 (m' sec / t' sec)
  let outLen' (sec : ℕ) : ℕ := ⌊(5 / 6 : ℝ) * ((t' sec * sBlock' sec : ℕ) : ℝ)⌋₊
  let ε' (sec : ℕ) : ℝ := 1 / (8 * (t' sec : ℝ) + 8)
  have hM0_24 : 24 ≤ M_0 := le_max_left _ _
  have hM0_pos : 0 < M_0 := lt_of_lt_of_le (by decide : 0 < 24) hM0_24
  have hn'_ge_M0 : ∀ sec, M_0 * (sec + 2) ≤ nDim' sec := fun sec ↦ by
    dsimp only [nDim']
    calc
      M_0 * (sec + 2) = (M_0 * (sec + 2)) ^ 1 := (pow_one _).symm
      _ ≤ (M_0 * (sec + 2)) ^ d_n :=
        Nat.pow_le_pow_right (Nat.mul_pos hM0_pos (Nat.succ_pos _)) (by dsimp [d_n]; omega)
  have hn'_ge_24 : ∀ sec, 24 * (sec + 2) ≤ nDim' sec := fun sec ↦
    (Nat.mul_le_mul_right (sec + 2) hM0_24).trans (hn'_ge_M0 sec)
  have hn'_pos_nat : ∀ sec, 1 ≤ nDim' sec := fun sec ↦
    lt_of_lt_of_le (by omega : 0 < 24 * (sec + 2)) (hn'_ge_24 sec)
  have ht'_ge : ∀ sec, 12 * sec + 18 < t' sec := by
    intro sec
    dsimp only [t']
    have hrpow_ge : (24 * ((sec : ℝ) + 2)) ^ (2 : ℝ) ≤ ((nDim' sec : ℝ) ^ δ) := by
      have hn_cast : (nDim' sec : ℝ) = ((M_0 : ℝ) * ((sec : ℝ) + 2)) ^ d_n := by
        dsimp only [nDim']; push_cast; rfl
      rw [hn_cast, ← Real.rpow_natCast ((M_0 : ℝ) * ((sec : ℝ) + 2)) d_n,
        ← Real.rpow_mul (by positivity)]
      have h1 : (24 * ((sec : ℝ) + 2)) ^ (2 : ℝ) ≤ ((M_0 : ℝ) * ((sec : ℝ) + 2)) ^ (2 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (by have := Nat.mul_le_mul_right (sec + 2) hM0_24; exact_mod_cast this) (by norm_num)
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le ?_ (by linarith [hdn_δ_ge2]))
      have hm1 : 1 ≤ M_0 * (sec + 2) := Nat.mul_pos hM0_pos (Nat.succ_pos _)
      exact_mod_cast hm1
    rw [Real.rpow_two] at hrpow_ge
    have hgt : ((12 * sec + 19 : ℕ) : ℝ) ≤ (nDim' sec : ℝ) ^ δ := by
      push_cast
      have hlin : (12 * (sec : ℝ) + 19) ≤ (24 * ((sec : ℝ) + 2)) ^ 2 := by
        calc
          12 * (sec : ℝ) + 19 ≤ (24 * ((sec : ℝ) + 2)) * 1 := by linarith
          _ ≤ (24 * ((sec : ℝ) + 2)) * (24 * ((sec : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (24 * ((sec : ℝ) + 2)) ^ 2 := (sq _).symm
      exact hlin.trans hrpow_ge
    exact Nat.lt_of_succ_le (Nat.le_floor hgt)
  have hsBlock'_ge1 : ∀ sec, 1 ≤ sBlock' sec := by
    intro sec
    dsimp only [sBlock']
    have h2 : 2 ≤ m' sec / t' sec := by
      have ht_pos : 0 < t' sec := by have := ht'_ge sec; omega
      rw [Nat.le_div_iff_mul_le ht_pos]
      dsimp only [m', t']
      have hn_ge : (3 : ℝ) ^ (1 / (c - δ)) ≤ (nDim' sec : ℝ) := by
        have h1 : (3 : ℝ) ^ (1 / (c - δ)) ≤ (M_0 : ℝ) := by
          have := le_max_right 24 (⌈(3 : ℝ) ^ (1 / (c - δ))⌉₊ + 1)
          have hceil := Nat.le_ceil ((3 : ℝ) ^ (1 / (c - δ)))
          have hM0R : (⌈(3 : ℝ) ^ (1 / (c - δ))⌉₊ + 1 : ℝ) ≤ (M_0 : ℝ) := by exact_mod_cast this
          linarith
        have h2' : (M_0 : ℝ) ≤ (nDim' sec : ℝ) := by
          have := hn'_ge_M0 sec
          have hmul : M_0 ≤ M_0 * (sec + 2) := Nat.le_mul_of_pos_right M_0 (by omega)
          exact_mod_cast hmul.trans this
        exact h1.trans h2'
      have hgap3 : (3 : ℝ) ≤ (nDim' sec : ℝ) ^ (c - δ) := by
        have h := Real.rpow_le_rpow (by positivity) hn_ge hcd_pos.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hcd_pos.ne', Real.rpow_one] at h
      have ht_le : (⌊(nDim' sec : ℝ) ^ δ⌋₊ : ℝ) ≤ (nDim' sec : ℝ) ^ δ :=
        Nat.floor_le (by positivity)
      have hnc : (nDim' sec : ℝ) ^ c = (nDim' sec : ℝ) ^ (c - δ) * (nDim' sec : ℝ) ^ δ := by
        rw [← Real.rpow_add (by positivity)]
        ring_nf
      refine Nat.le_floor ?_
      rw [hnc]; push_cast
      exact mul_le_mul ((by norm_num : (2 : ℝ) ≤ 3).trans hgap3) ht_le
        (by positivity) (by positivity)
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using h2)
  have hhw' : ∀ sec, t' sec * 2 ^ (sBlock' sec) ≤ m' sec := by
    intro sec
    dsimp only [sBlock']
    have ht_pos : 0 < t' sec := by have := ht'_ge sec; omega
    have hdiv_pos : m' sec / t' sec ≠ 0 := by
      have h1 := hsBlock'_ge1 sec
      intro hz
      dsimp only [sBlock'] at h1
      rw [hz, Nat.log_zero_right] at h1
      omega
    have hpow := Nat.pow_log_le_self 2 hdiv_pos
    exact (Nat.mul_comm _ _).trans_le ((Nat.le_div_iff_mul_le ht_pos).mp hpow)
  have hCompress' : ∀ sec, 1 ≤ sec → outLen' sec + 2 * sec < t' sec * sBlock' sec := by
    intro sec _
    have hprod_gt : 12 * sec + 18 < t' sec * sBlock' sec :=
      lt_of_lt_of_le (ht'_ge sec) (Nat.le_mul_of_pos_right _ (hsBlock'_ge1 sec))
    have hout_le : (outLen' sec : ℝ) ≤ (5 / 6 : ℝ) * ((t' sec * sBlock' sec : ℕ) : ℝ) :=
      Nat.floor_le (by positivity)
    have hlt_real : (outLen' sec : ℝ) + 2 * (sec : ℝ) < ((t' sec * sBlock' sec : ℕ) : ℝ) := by
      have hprodR : (12 * (sec : ℝ) + 18) < ((t' sec * sBlock' sec : ℕ) : ℝ) := by
        exact_mod_cast hprod_gt
      linarith
    exact_mod_cast hlt_real
  -- Polynomial bounds on `nDim'`, `m'`, `sBlock'`
  let q_n : Polynomial ℕ := (Polynomial.C M_0 * (Polynomial.X + Polynomial.C 2)) ^ d_n
  have hn_poly_eval : ∀ sec, nDim' sec ≤ q_n.eval sec := by
    intro sec
    simp [q_n, nDim']
  have hn'_poly : Cslib.PolynomiallyBounded nDim' :=
    (Cslib.PolynomiallyBounded.polynomial_eval q_n).mono_of_le hn_poly_eval
  have hm'_poly : Cslib.PolynomiallyBounded m' := by
    let d_c : ℕ := ⌈c⌉₊
    refine (hn'_poly.pow d_c).mono_of_le fun sec ↦ ?_
    change ⌊(nDim' sec : ℝ) ^ c⌋₊ ≤ nDim' sec ^ d_c
    refine Nat.floor_le_of_le ?_
    have h1 := Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr (hn'_pos_nat sec)) (Nat.le_ceil c)
    rwa [Real.rpow_natCast, ← Nat.cast_pow] at h1
  have hs'_poly : Cslib.PolynomiallyBounded sBlock' :=
    (hm'_poly.div t').log 2
  have hn'_tendsto : Filter.Tendsto nDim' Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun sec ↦ (Nat.le_add_right sec 2).trans
      ((Nat.le_mul_of_pos_left _ hM0_pos).trans (hn'_ge_M0 sec)))
      Filter.tendsto_id
  have hGood' : IsGoodSparseDist nDim' m' (fun _ ↦ 6) (fun sec ↦ M_base (nDim' sec)) :=
    hM_base.comp_nDim ⟨q_n, hn_poly_eval⟩ hn'_tendsto
      ⟨id, Cslib.PolynomiallyBounded.id, Filter.Eventually.of_forall fun sec ↦
        (Nat.le_add_right sec 2).trans
          ((Nat.le_mul_of_pos_left _ hM0_pos).trans (hn'_ge_M0 sec))⟩
  -- Check `hRank_gap`: `outLen' sec + 2 * sec ≤ nDim' sec / 2` eventually!
  have htend_nR : Filter.Tendsto (fun sec : ℕ ↦ (nDim' sec : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hn'_tendsto
  have hRank_gap' : ∀ᶠ sec in Filter.atTop, outLen' sec + 2 * sec ≤ nDim' sec / 2 := by
    have hhalf_gap : 0 < (1 - δ) / 2 := by linarith
    have htend_sub := (tendsto_rpow_atTop hhalf_gap).comp htend_nR
    have hlog_little := (isLittleO_log_rpow_atTop hhalf_gap).tendsto_div_nhds_zero.comp htend_nR
    have hev1 := htend_sub.eventually_ge_atTop 12
    have hev2 := hlog_little.eventually (gt_mem_nhds (show (0 : ℝ) < Real.log 2 / c by
      exact div_pos (Real.log_pos (by norm_num)) (by linarith)))
    filter_upwards [hev1, hev2] with sec hsub12 hlog_small
    dsimp only [Function.comp_apply] at hsub12 hlog_small
    -- Bound `sBlock' sec ≤ c * log(nDim') / log 2`
    have hn_ge2 : (2 : ℝ) ≤ (nDim' sec : ℝ) := by
      have h2 : 2 ≤ nDim' sec :=
        lt_of_lt_of_le (by omega : 1 < 24 * (sec + 2)) (hn'_ge_24 sec)
      exact_mod_cast h2
    have hs_le_log : (sBlock' sec : ℝ) ≤ c * Real.log (nDim' sec : ℝ) / Real.log 2 := by
      have hpow_le : (2 : ℝ) ^ (sBlock' sec) ≤ (nDim' sec : ℝ) ^ c := by
        have h1 : t' sec * 2 ^ (sBlock' sec) ≤ m' sec := hhw' sec
        have ht1 : (1 : ℝ) ≤ (t' sec : ℝ) := by
          have := ht'_ge sec; exact_mod_cast (by omega : 1 ≤ t' sec)
        have hm_le : (m' sec : ℝ) ≤ (nDim' sec : ℝ) ^ c := Nat.floor_le (by positivity)
        have h1R : (t' sec : ℝ) * (2 : ℝ) ^ (sBlock' sec) ≤ (m' sec : ℝ) := by exact_mod_cast h1
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (sBlock' sec) by positivity]
      have hlog := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow, Real.log_rpow (by linarith)] at hlog
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
    have hs_le_rpow : (sBlock' sec : ℝ) ≤ (nDim' sec : ℝ) ^ ((1 - δ) / 2) := by
      have hpos_rpow : 0 < (nDim' sec : ℝ) ^ ((1 - δ) / 2) := by positivity
      have hlt := (div_lt_iff₀ hpos_rpow).mp hlog_small
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hc_pos : 0 < c := by linarith
      have hmul : c * Real.log (nDim' sec : ℝ) ≤ Real.log 2 * (nDim' sec : ℝ) ^ ((1 - δ) / 2) := by
        have h2 := mul_lt_mul_of_pos_left hlt hc_pos
        have hrhs : c * (Real.log 2 / c * (nDim' sec : ℝ) ^ ((1 - δ) / 2)) =
            Real.log 2 * (nDim' sec : ℝ) ^ ((1 - δ) / 2) := by
          field_simp [hc_pos.ne']
        linarith
      exact hs_le_log.trans ((div_le_iff₀ hlog2_pos).mpr (by linarith))
    have ht_s_le : ((t' sec * sBlock' sec : ℕ) : ℝ) ≤ (nDim' sec : ℝ) / 12 := by
      rw [Nat.cast_mul]
      have ht_le : (t' sec : ℝ) ≤ (nDim' sec : ℝ) ^ δ := Nat.floor_le (by positivity)
      calc
        (t' sec : ℝ) * (sBlock' sec : ℝ)
            ≤ (nDim' sec : ℝ) ^ δ * (nDim' sec : ℝ) ^ ((1 - δ) / 2) :=
              mul_le_mul ht_le hs_le_rpow (by positivity) (by positivity)
        _ = (nDim' sec : ℝ) / (nDim' sec : ℝ) ^ ((1 - δ) / 2) := by
            rw [eq_div_iff (by positivity), mul_assoc, ← Real.rpow_add (by linarith),
              ← Real.rpow_add (by linarith)]
            ring_nf
            exact Real.rpow_one _
        _ ≤ (nDim' sec : ℝ) / 12 := by
            rw [div_le_div_iff_of_pos_left (by linarith) (by positivity) (by norm_num)]
            exact hsub12
    have hout_le : (outLen' sec : ℝ) ≤ (nDim' sec : ℝ) / 12 := by
      have h1 : (outLen' sec : ℝ) ≤ (5 / 6 : ℝ) * ((t' sec * sBlock' sec : ℕ) : ℝ) :=
        Nat.floor_le (by positivity)
      linarith
    have hsec_le : 2 * (sec : ℝ) + 1 ≤ (nDim' sec : ℝ) / 4 := by
      have h1 : 24 * (sec + 2) ≤ nDim' sec :=
        (Nat.mul_le_mul_right _ hM0_24).trans (hn'_ge_M0 sec)
      have h1R : (24 * ((sec : ℝ) + 2)) ≤ (nDim' sec : ℝ) := by exact_mod_cast h1
      linarith
    have hdiv2 : (nDim' sec : ℝ) / 2 - 1 ≤ ((nDim' sec / 2 : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod (nDim' sec) 2
      have hlt2 := Nat.mod_lt (nDim' sec) (by decide : 0 < 2)
      have h1 : nDim' sec ≤ 2 * (nDim' sec / 2) + 1 := by omega
      have h1R : (nDim' sec : ℝ) ≤ 2 * ((nDim' sec / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hcombR : ((outLen' sec + 2 * sec : ℕ) : ℝ) ≤ ((nDim' sec / 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hcombR
  -- Check `hGV_gap`: following `5-CRHF.tex:65-74`!
  -- By `compression_regime_inequality` (`D = 3`, `k = 6`):
  -- Define `D_mid := (5 / 2 : ℝ) ∈ (2, 3)`? Even simpler: use `compression_regime_inequality`
  -- directly at `D = 3`!
  -- Look: at `k = 6, D = 3`, for `b = 2 ^ sBlock'`:
  -- Note `m' / 2 < t' * 2 ^ sBlock'` (`Nat.lt_mul_pow_log`), and since `1 + 17 * (1 - δ) < c`,
  -- `mCompress (nDim' sec) 6 3 δ = n ^ (1 + 17(1 - δ)) < n ^ c / 4 < t' * 2 ^ sBlock'` eventually!
  -- Wait: in `CRHF`, we need `|hammingBallLe n (2 * 6 * t')|` (`12 * t'`, i.e. `k' = 12` or
  -- `5-CRHF.tex:66` using `lem:entropy-approx`!).
  -- Look at `5-CRHF.tex:65-73`! Let's follow `5-CRHF.tex:65-73` WORD FOR WORD:
  -- 1. `|hammingBallLe n (12 * t')| ≤ 2 ^ (n * binEntropyBase2 (12 * t' / n))` (from
  -- `Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le`!)
  -- 2. By `binEntropyBase2_mem_Ioo` (`lem:entropy-approx`),
  --    `binEntropyBase2 (12 * t' / n) * n < 12 * t' * logb 2 (4 * n / (12 * t')) = 12 * t' * logb 2
  -- (n / (3 * t')) < 12 * t' * logb 2 (e * n / (6 * t'))`!
  -- 3. By `compression_regime_inequality` (`k = 6, D = 3`), for `b = 2 ^ sBlock'`,
  --    `(2 ^ (6 * t' * logb 2 (e * n / (6 * t')) + 1)) ^ 3 < |regularHammingBall t' (2 ^ sBlock')|
  -- = 2 ^ (t' * sBlock')`,
  --    so taking `log_2` gives `3 * (6 * t' * logb 2 (e * n / (6 * t')) + 1) < t' * sBlock'`,
  --    hence `12 * t' * logb 2 (e * n / (6 * t')) = (2 / 3) * 18 * t' * logb 2 (...) < (2 / 3) *
  -- (t' * sBlock')`!
  -- 4. Since `outLen' = ⌊(5 / 6) * (t' * sBlock')⌋₊ > (5 / 6) * (t' * sBlock') - 1` and
  --    `(5 / 6 - 2 / 3) * (t' * sBlock') = (1 / 6) * (t' * sBlock') > (1 / 6) * (12 * sec + 18) = 2
  -- * sec + 3 > 2 * sec + 1`,
  --    `binEntropyBase2 (12 * t' / n) * n - outLen' < -2 * sec`!!
  -- THAT IS LITERALLY DAO & JAIN'S EXACT 4-LINE CALCULATION ON PAGE 14 (`5-CRHF.tex:65-73`)!!
  have hGV_gap' : ∀ᶠ sec in Filter.atTop,
      ((hammingBallLe (nDim' sec) (2 * 6 * t' sec)).card : ℝ) *
        (2 : ℝ) ^ (-(outLen' sec : ℝ)) ≤ (2 : ℝ) ^ (-2 * (sec : ℝ)) := by
    obtain ⟨N_comp, hcomp_ineq⟩ :=
      compression_regime_inequality (by decide : 3 ≤ 6) hD hδ_lo hδ_hi
    -- Show eventually `mCompress (nDim' sec) 6 3 δ < t' sec * 2 ^ (sBlock' sec)`
    have hexp_gap_pos : 0 < c - (1 + (3 * (6 : ℝ) - 1) * (1 - δ)) := by
      norm_num at hexp_lt_c
      linarith
    have htend_mgap := (tendsto_rpow_atTop hexp_gap_pos).comp htend_nR
    have h1mδ_pos : 0 < 1 - δ := by linarith
    have htend_1mδ := (tendsto_rpow_atTop h1mδ_pos).comp htend_nR
    filter_upwards [hn'_tendsto.eventually_ge_atTop N_comp,
      htend_mgap.eventually_gt_atTop 4,
      htend_1mδ.eventually_gt_atTop 24] with sec hn_N hmgap4 h24
    obtain ⟨ht1, -, hb_ineq⟩ := hcomp_ineq (nDim' sec) hn_N
    have hn_pos : (0 : ℝ) < (nDim' sec : ℝ) :=
      Nat.cast_pos.mpr (hn'_pos_nat sec)
    -- Check `mCompress (nDim' sec) 6 3 δ < ((t' sec * 2 ^ sBlock' sec : ℕ) : ℝ)`!
    have ht_pos : 0 < t' sec := lt_of_le_of_lt (Nat.zero_le _) (ht'_ge sec)
    have hm_lt_2sp : m' sec < 2 * (t' sec * 2 ^ (sBlock' sec)) := by
      have hdiv_lt : m' sec / t' sec < 2 ^ (sBlock' sec + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      have hmod := Nat.div_add_mod (m' sec) (t' sec)
      have hlt_rem := Nat.mod_lt (m' sec) ht_pos
      have hle_mul : t' sec * (m' sec / t' sec + 1) ≤ t' sec * (2 * 2 ^ (sBlock' sec)) := by
        rw [pow_succ'] at hdiv_lt
        exact Nat.mul_le_mul_left _ hdiv_lt
      rw [Nat.mul_add, mul_one, Nat.mul_left_comm] at hle_mul
      omega
    have hmcomp_lt : mCompress (nDim' sec) 6 3 δ < ((t' sec * 2 ^ (sBlock' sec) : ℕ) : ℝ) := by
      have hprod :
          (nDim' sec : ℝ) ^ c =
            (nDim' sec : ℝ) ^ (c - (1 + (3 * (6 : ℝ) - 1) * (1 - δ))) *
              mCompress (nDim' sec) 6 3 δ := by
        rw [mCompress_eq, ← Real.rpow_add hn_pos]
        congr 1; ring
      have hm_pos : 0 < mCompress (nDim' sec) 6 3 δ := by
        rw [mCompress_eq]
        exact Real.rpow_pos_of_pos hn_pos _
      have hm1 : 1 ≤ mCompress (nDim' sec) 6 3 δ := by
        rw [mCompress_eq]
        exact Real.one_le_rpow
          (Nat.one_le_cast.mpr (hn'_pos_nat sec))
          (add_nonneg zero_le_one (mul_nonneg (by norm_num) h1mδ_pos.le))
      have h4 : 4 * mCompress (nDim' sec) 6 3 δ < (nDim' sec : ℝ) ^ c := by
        rw [hprod]; exact mul_lt_mul_of_pos_right hmgap4 hm_pos
      have hm_gt : (nDim' sec : ℝ) ^ c - 1 < (m' sec : ℝ) := by
        dsimp only [m']
        linarith [Nat.lt_floor_add_one ((nDim' sec : ℝ) ^ c)]
      have hltR : (m' sec : ℝ) < 2 * ((t' sec * 2 ^ (sBlock' sec) : ℕ) : ℝ) := by
        exact_mod_cast hm_lt_2sp
      linarith
    obtain ⟨-, hreg_gt⟩ := hb_ineq (2 ^ (sBlock' sec)) hmcomp_lt
    change ((2 : ℝ) ^ (((6 : ℕ) : ℝ) * (t' sec : ℝ) *
        Real.logb 2 (Real.exp 1 * (nDim' sec : ℝ) / (((6 : ℕ) : ℝ) * (t' sec : ℝ))) + 1)) ^
          (3 : ℝ) <
      ((regularHammingBall (t' sec) (2 ^ (sBlock' sec))).card : ℝ) at hreg_gt
    rw [card_regularHammingBall_eq_pow, ← pow_mul, Nat.mul_comm (sBlock' sec)] at hreg_gt
    -- Take `log_2` of `hreg_gt`: `3 * (6 * t' * logb 2 (e * n / (6 * t')) + 1) < t' * sBlock'`!
    have hlog_comp :
        3 * ((6 * t' sec : ℝ) *
          Real.logb 2 (Real.exp 1 * (nDim' sec : ℝ) / (6 * t' sec : ℝ)) + 1) <
        ((t' sec * sBlock' sec : ℕ) : ℝ) := by
      by_contra hge
      push Not at hge
      have hpow_le :
          (((2 ^ (t' sec * sBlock' sec) : ℕ) : ℝ)) ≤
            ((2 : ℝ) ^ (((6 : ℕ) : ℝ) * (t' sec : ℝ) *
              Real.logb 2 (Real.exp 1 * (nDim' sec : ℝ) / (((6 : ℕ) : ℝ) * (t' sec : ℝ))) + 1)) ^
                (3 : ℝ) := by
        have h1 : (((2 ^ (t' sec * sBlock' sec) : ℕ) : ℝ)) =
            (2 : ℝ) ^ (((t' sec * sBlock' sec : ℕ) : ℝ)) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast]; congr 1
        have h2 : (((6 : ℕ) : ℝ)) = (6 : ℝ) := by norm_num
        rw [h1, h2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
      exact not_lt_of_ge hpow_le hreg_gt
    -- Bound `|hammingBallLe n (12 * t')| ≤ 2 ^ (n * binEntropyBase2 (12 * t' / n))`
    set p_gv : ℝ := ((12 * t' sec : ℕ) : ℝ) / (nDim' sec : ℝ)
    have hn_pos : (0 : ℝ) < (nDim' sec : ℝ) := by positivity
    have hp_gv_pos : 0 < p_gv := by
      dsimp [p_gv]
      exact div_pos (Nat.cast_pos.mpr (Nat.mul_pos (by decide) ht_pos)) hn_pos
    have h24t_lt : 24 * (t' sec : ℝ) < (nDim' sec : ℝ) := by
      have ht_le : (t' sec : ℝ) ≤ (nDim' sec : ℝ) ^ δ := Nat.floor_le (by positivity)
      calc
        24 * (t' sec : ℝ) ≤ 24 * (nDim' sec : ℝ) ^ δ := by linarith
        _ < (nDim' sec : ℝ) ^ (1 - δ) * (nDim' sec : ℝ) ^ δ :=
            mul_lt_mul_of_pos_right h24 (by positivity)
        _ = (nDim' sec : ℝ) := by
            rw [← Real.rpow_add hn_pos]; ring_nf; exact Real.rpow_one _
    have hp_gv_half : p_gv ≤ 1 - (2 : ℝ)⁻¹ := by
      dsimp [p_gv]
      rw [div_le_iff₀ hn_pos]
      push_cast
      linarith
    have hball_vol :
        ((hammingBallLe (nDim' sec) (2 * 6 * t' sec)).card : ℝ) ≤
          (2 : ℝ) ^ ((nDim' sec : ℝ) * binEntropyBase2 p_gv) := by
      rw [card_hammingBallLe_eq_volume]
      exact Coding.hammingBallVolume_le_rpow_qaryEntropyBase_of_le
        (by decide : 2 ≤ 2) hp_gv_pos.le hp_gv_half
        (by dsimp [p_gv]; rw [div_mul_cancel₀ _ hn_pos.ne'])
    -- Apply `lem:entropy-approx`: `n * H(p_gv) < 12 * t' * logb 2 (4 / p_gv)`!
    obtain ⟨-, hent_ub⟩ := binEntropyBase2_mem_Ioo hp_gv_pos (by linarith : p_gv < 1)
    have h4_div : 4 / p_gv < Real.exp 1 * (nDim' sec : ℝ) / (6 * (t' sec : ℝ)) := by
      dsimp [p_gv]
      have htR_pos : (0 : ℝ) < (t' sec : ℝ) := Nat.cast_pos.mpr ht1
      have hrew : 4 / (((12 * t' sec : ℕ) : ℝ) / (nDim' sec : ℝ)) =
          (1 / 3 : ℝ) * ((nDim' sec : ℝ) / (t' sec : ℝ)) := by
        push_cast; field_simp [hn_pos.ne', htR_pos.ne']; ring
      have hrhs_rew :
          Real.exp 1 * (nDim' sec : ℝ) / (6 * (t' sec : ℝ)) =
            (Real.exp 1 / 6) * ((nDim' sec : ℝ) / (t' sec : ℝ)) := by ring
      rw [hrew, hrhs_rew]
      refine mul_lt_mul_of_pos_right ?_ (div_pos hn_pos htR_pos)
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hlogb_lt :
        Real.logb 2 (4 / p_gv) <
          Real.logb 2 (Real.exp 1 * (nDim' sec : ℝ) / (6 * (t' sec : ℝ))) :=
      Real.logb_lt_logb (by norm_num) (by positivity) h4_div
    have hent_lt_ts :
        (nDim' sec : ℝ) * binEntropyBase2 p_gv < (2 / 3 : ℝ) * ((t' sec * sBlock' sec : ℕ) : ℝ)
          := by
      have h1 : (nDim' sec : ℝ) * binEntropyBase2 p_gv <
          (nDim' sec : ℝ) * (p_gv * Real.logb 2 (4 / p_gv)) :=
        mul_lt_mul_of_pos_left hent_ub hn_pos
      have hnp : (nDim' sec : ℝ) * p_gv = 12 * (t' sec : ℝ) := by
        dsimp [p_gv]; push_cast; field_simp [hn_pos.ne']
      have h2 : (nDim' sec : ℝ) * (p_gv * Real.logb 2 (4 / p_gv)) =
          12 * (t' sec : ℝ) * Real.logb 2 (4 / p_gv) := by
        rw [← mul_assoc, hnp]
      have h3 : 12 * (t' sec : ℝ) * Real.logb 2 (4 / p_gv) <
          12 * (t' sec : ℝ) * Real.logb 2 (Real.exp 1 * (nDim' sec : ℝ) / (6 * (t' sec : ℝ))) :=
        mul_lt_mul_of_pos_left hlogb_lt (by positivity)
      linarith
    have hout_gt : (5 / 6 : ℝ) * ((t' sec * sBlock' sec : ℕ) : ℝ) - 1 < (outLen' sec : ℝ) := by
      dsimp only [outLen']
      linarith [Nat.lt_floor_add_one ((5 / 6 : ℝ) * ((t' sec * sBlock' sec : ℕ) : ℝ))]
    have hts_gt : (12 * (sec : ℝ) + 18) < ((t' sec * sBlock' sec : ℕ) : ℝ) := by
      have : 12 * sec + 18 < t' sec * sBlock' sec :=
        lt_of_lt_of_le (ht'_ge sec) (Nat.le_mul_of_pos_right _ (hsBlock'_ge1 sec))
      exact_mod_cast this
    have hexp_le : (nDim' sec : ℝ) * binEntropyBase2 p_gv - (outLen' sec : ℝ) ≤ -2 * (sec : ℝ) := by
      linarith
    calc
      ((hammingBallLe (nDim' sec) (2 * 6 * t' sec)).card : ℝ) * (2 : ℝ) ^ (-(outLen' sec : ℝ))
          ≤ (2 : ℝ) ^ ((nDim' sec : ℝ) * binEntropyBase2 p_gv) * (2 : ℝ) ^ (-(outLen' sec : ℝ)) :=
            mul_le_mul_of_nonneg_right hball_vol (by positivity)
      _ = (2 : ℝ) ^ ((nDim' sec : ℝ) * binEntropyBase2 p_gv - (outLen' sec : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-2 * (sec : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  -- Check `hBias_poly` for `ε' sec = 1 / (8 * t' sec + 8)`:
  -- `8 * ε' sec * t' sec < 1`, so `-8 * ε' sec * t' sec - 1 > -2`, so `2 ^ (-8 * ε' * t' - 1) ≥ 1 /
  -- 4`,
  -- so constant `loss = 4` satisfies `4 * 2 ^ (...) ≥ 1`!
  refine ⟨{
    k := 6
    D := 3
    δ := δ
    nDim := nDim'
    rDim := fun sec ↦ nDim' sec / 2
    m := m'
    t := t'
    sBlock := sBlock'
    outLen := outLen'
    ε := ε'
    M := fun sec ↦ M_base (nDim' sec)
    hk := by decide
    hD := by norm_num
    hδ_lo := hδ_lo
    hδ_hi := hδ_hi
    hw := hhw'
    hn_poly := hn'_poly
    hr_poly := hn'_poly.div (fun _ ↦ 2)
    hm_poly := hm'_poly
    hs_poly := hs'_poly
    hGood := hGood'
    hCompress := hCompress'
    hε0 := fun sec ↦ by dsimp [ε']; positivity
    hε1 := fun sec ↦ by
      dsimp [ε']
      exact div_le_one_of_le₀
        (by have : (0 : ℝ) ≤ (t' sec : ℝ) := Nat.cast_nonneg _; linarith) (by positivity)
    hε_pos := Filter.Eventually.of_forall fun sec ↦ by
      dsimp [ε']
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ (t' sec : ℝ) := Nat.cast_nonneg _
      linarith
    hBias_poly := ⟨fun _ ↦ 4, Cslib.PolynomiallyBounded.const 4,
      Filter.Eventually.of_forall fun sec ↦ by
        refine ⟨show 1 ≤ 4 by decide, ?_⟩
        have hprod_lt1 : 8 * ε' sec * (t' sec : ℝ) ≤ 1 := by
          dsimp [ε']
          have hden : (0 : ℝ) < 8 * (t' sec : ℝ) + 8 := by positivity
          have hrew : 8 * (1 / (8 * (t' sec : ℝ) + 8)) * (t' sec : ℝ) =
              (8 * (t' sec : ℝ)) / (8 * (t' sec : ℝ) + 8) := by ring
          rw [hrew, div_le_one hden]
          linarith
        have hexp_ge : (-2 : ℝ) ≤ -8 * ε' sec * (t' sec : ℝ) - 1 := by linarith
        have hrpow_ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-8 * ε' sec * (t' sec : ℝ) - 1) := by
          rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
        push_cast
        linarith⟩
    hRank_gap := hRank_gap'
    hGV_gap := hGV_gap'
  }⟩

end Papers.arxiv_2402_03633

end
