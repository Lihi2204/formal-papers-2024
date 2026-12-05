module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2403_15540.CtqwEigenstates

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal CTQW Search Overlap and Eq. (3) Formalization Note (`arXiv:2403.15540`)

This module proves Section II.A Eq. (5) (`ctqwOverlap n (w n) (α*(n)) (t*(n)) = 1 + O(1/n)`
uniformly over all target bitstrings `w`), together with the sharp Section II.A Eq. (3) overlap
`1 + O(1/n)` and Euclidean norm error `O(1/√n)`, and the Formalization Note disproof
`eq3_norm_error_not_isBigO_inv_n`.

## Main results

- `one_sub_ctqwOverlap_opt_le`, `ctqwOverlap_opt_asymptotic`,
  `ctqwOverlap_opt_target_asymptotic`: Section II.A Eq. (5).
- `eq3_overlap_asymptotic`, `eq3_norm_error_asymptotic`, `eq3_norm_error_not_isBigO_inv_n`:
  Section II.A Eq. (3) sharp bounds and disproof of `O(1/n)` norm error.
-/

public section

namespace Papers.arxiv_2403_15540

open Finset Filter Asymptotics

/-! ### Optimal CTQW search overlap `|⟨w | U(α*, t*) | +^n⟩|^2 =
  1 + O(1/n)` (Section II.A, Eq. 5) -/

private lemma norm_ket_zero (n : ℕ) : ‖Cslib.Quantum.ket (zeroBitString n)‖ = 1 := by
  have hsq : ‖Cslib.Quantum.ket (zeroBitString n)‖ ^ 2 = 1 := by
    have hin : inner ℂ (Cslib.Quantum.ket (zeroBitString n))
        (Cslib.Quantum.ket (zeroBitString n)) = 1 := by
      rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString n)]
      · simp [Cslib.Quantum.ket_apply]
      · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hre := congrArg RCLike.re hin
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.one_re] at hre
    exact hre
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact hsq)

private lemma ctqwAmplitude_tail_le {n : ℕ} (hn : 600 ≤ n) :
    ‖∑ j ∈ (Finset.univ.erase (0 : Fin (n + 1))).erase ⟨min 1 n, by omega⟩,
      Complex.exp (-Complex.I *
        ((alphaStar n * secularRoot n (alphaStar n) j * tStar n : ℝ) : ℂ)) *
        (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j) *
          inner ℂ (ctqwEigenstate n (alphaStar n) j) (plusState n))‖ ≤ 100 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq2n := sq_le_sqrt_two_pow hn16
  have hα := alphaStar_pos hn1
  let j0 : Fin (n + 1) := 0
  let j1 : Fin (n + 1) := ⟨min 1 n, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [j0, j1, Fin.val_zero] at hv
    omega
  let rest : Finset (Fin (n + 1)) := (Finset.univ.erase j0).erase j1
  have hnorm_sum :
      ‖∑ j ∈ rest,
          Complex.exp (-Complex.I *
            ((alphaStar n * secularRoot n (alphaStar n) j * tStar n : ℝ) : ℂ)) *
            (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j) *
              inner ℂ (ctqwEigenstate n (alphaStar n) j) (plusState n))‖ ≤
        ∑ j ∈ rest,
          ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j)‖ *
          ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, norm_mul]
    have hphase :
        ‖Complex.exp
          (-Complex.I * ((alphaStar n * secularRoot n (alphaStar n) j * tStar n : ℝ) : ℂ))‖ =
            1 := by
      have harg :
          -Complex.I * ((alphaStar n * secularRoot n (alphaStar n) j * tStar n : ℝ) : ℂ) =
            ((-(alphaStar n * secularRoot n (alphaStar n) j * tStar n) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hphase, one_mul, ← inner_conj_symm (ctqwEigenstate n (alphaStar n) j) (plusState n),
      Complex.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq rest
    (fun j ↦ ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j)‖)
    (fun j ↦ ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖)
  have hpars0 :
      ∑ j ∈ rest,
        ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j)‖ ^ 2 ≤
          1 := by
    rw [← sum_norm_sq_inner_ket_zero_ctqwEigenstate n hα]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have hparsPlus :
      ∑ j ∈ rest, ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖ ^ 2 ≤
        normCorrMinus n / 4 := by
    have hfull := sum_norm_sq_inner_plusState_ctqwEigenstate n hα
    have h1 := Finset.add_sum_erase Finset.univ
      (fun j ↦ ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖ ^ 2)
      (Finset.mem_univ j0)
    have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
      Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase j0)
      (fun j ↦ ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖ ^ 2) hj1_mem
    have hsplit :
        ‖inner ℂ (plusState n) (ctqwEigenstatePlus n)‖ ^ 2 +
          ‖inner ℂ (plusState n) (ctqwEigenstateMinus n)‖ ^ 2 +
          ∑ j ∈ rest, ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖ ^ 2 = 1 := by
      rw [ctqwEigenstatePlus_eq, ctqwEigenstateMinus_eq]
      change ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j0)‖ ^ 2 +
        ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j1)‖ ^ 2 + _ = 1
      linarith
    have hCp := normCorrPlus_bounds hn
    have hCp_nn : 0 ≤ normCorrPlus n :=
      (by positivity : (0 : ℝ) ≤ (1 / 60) / Real.sqrt ((2 : ℝ) ^ n)).trans hCp.1
    have hCp1 : normCorrPlus n < 1 := by
      have h1' : 1600 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
      have h2' : 1600 / (n : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      linarith
    have hCm := normCorrMinus_bounds hn
    have hp0_ge : (1 / 2 : ℝ) ≤ ‖inner ℂ (plusState n) (ctqwEigenstatePlus n)‖ ^ 2 := by
      rw [inner_plusState_ctqwEigenstatePlus_eq hn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith))), div_pow, one_pow,
        Real.sq_sqrt (by linarith)]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    have hp1_eq : ‖inner ℂ (plusState n) (ctqwEigenstateMinus n)‖ ^ 2 =
        1 / (2 + normCorrMinus n) := by
      rw [inner_plusState_ctqwEigenstateMinus_eq hn, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by linarith [hCm.1]))), div_pow, one_pow,
        Real.sq_sqrt (by linarith [hCm.1])]
    have hsub : 1 / 2 - 1 / (2 + normCorrMinus n) ≤ normCorrMinus n / 4 := by
      have heq : 1 / 2 - 1 / (2 + normCorrMinus n) =
          normCorrMinus n / (2 * (2 + normCorrMinus n)) := by
        field_simp [show (2 : ℝ) + normCorrMinus n ≠ 0 by linarith [hCm.1]]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hCm.1 (by norm_num) (by linarith [hCm.1])
    linarith
  have hCm := normCorrMinus_bounds hn
  have htail_sq : (∑ j ∈ rest,
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j)‖ *
      ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖) ^ 2 ≤
      (100 / (n : ℝ)) ^ 2 := by
    have h1 : (∑ j ∈ rest,
        ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j)‖ *
        ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖) ^ 2 ≤
        1 * (normCorrMinus n / 4) :=
      hcs.trans (mul_le_mul hpars0 hparsPlus
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one)
    have h2 : normCorrMinus n / 4 ≤ 1050 / (n : ℝ) ^ 2 := by
      have : 4200 / Real.sqrt ((2 : ℝ) ^ n) ≤ 4200 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
      linarith [hCm.2, show (4200 / (n : ℝ) ^ 2) / 4 = 1050 / (n : ℝ) ^ 2 by ring]
    have h3 : 1050 / (n : ℝ) ^ 2 ≤ (100 / (n : ℝ)) ^ 2 := by
      have : (100 / (n : ℝ)) ^ 2 = 10000 / (n : ℝ) ^ 2 := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    linarith
  have hsum_le : ∑ j ∈ rest,
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j)‖ *
      ‖inner ℂ (plusState n) (ctqwEigenstate n (alphaStar n) j)‖ ≤ 100 / (n : ℝ) :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (by positivity)).mp htail_sq
  exact hnorm_sum.trans hsum_le

private lemma ctqw_invMoment_ratio_sub_le {n : ℕ} (hn : 600 ≤ n) :
    1 - invMoment n 1 / Real.sqrt (invMoment n 2) ≤ 100 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1lo : 2 / (n : ℝ) - 16 / (n : ℝ) ^ 2 ≤ invMoment n 1 := by
    have := abs_invMoment_one_sub_le hn1
    rw [abs_le] at this; linarith
  have h2hi : invMoment n 2 ≤ 4 / (n : ℝ) ^ 2 + 560 / (n : ℝ) ^ 3 := invMoment_two_le hn1
  have h2pos := invMoment_pos (p := 2) hn1
  have hsqrt_le : Real.sqrt (invMoment n 2) ≤ 2 / (n : ℝ) + 140 / (n : ℝ) ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hexp : (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) ^ 2 =
        4 / (n : ℝ) ^ 2 + 560 / (n : ℝ) ^ 3 + 19600 / (n : ℝ) ^ 4 := by ring
    linarith [h2hi, hexp, show (0 : ℝ) ≤ 19600 / (n : ℝ) ^ 4 by positivity]
  have hge : 1 - 100 / (n : ℝ) ≤ invMoment n 1 / Real.sqrt (invMoment n 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr h2pos)]
    have hmul : (1 - 100 / (n : ℝ)) * Real.sqrt (invMoment n 2) ≤
        (1 - 100 / (n : ℝ)) * (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by
        have : 100 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith)
    have hquad : (1 - 100 / (n : ℝ)) * (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) ≤
        2 / (n : ℝ) - 16 / (n : ℝ) ^ 2 := by
      have hdiff :
          (2 / (n : ℝ) - 16 / (n : ℝ) ^ 2) -
            (1 - 100 / (n : ℝ)) * (2 / (n : ℝ) + 140 / (n : ℝ) ^ 2) =
          (44 * (n : ℝ) + 14000) / (n : ℝ) ^ 3 := by
        field_simp [show (n : ℝ) ≠ 0 by linarith]; ring
      linarith [hdiff, show (0 : ℝ) ≤ (44 * (n : ℝ) + 14000) / (n : ℝ) ^ 3 by positivity]
    linarith
  linarith

private lemma ctqw_exp_gap_err_le {n : ℕ} (hn : 600 ≤ n) :
    ‖Complex.exp (Complex.I * ((spectralGap n * tStar n : ℝ) : ℂ)) - (-1)‖ ≤
      1800 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq2n := sq_le_sqrt_two_pow hn16
  have hratio_sub := ctqw_invMoment_ratio_sub_le hn
  have hdt_err : |spectralGap n * tStar n - Real.pi| ≤ 1800 / (n : ℝ) := by
    have h1 : |spectralGap n - 2 * alphaStar n * ctqwXi n| * tStar n ≤ 1400 / (n : ℝ) := by
      have habs := abs_spectralGap_sub_two_alpha_xi_le hn
      have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have ht : tStar n = (Real.pi / 2) * Real.sqrt ((2 : ℝ) ^ n) := tStar_eq n
      have hpi : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
      calc
        |spectralGap n - 2 * alphaStar n * ctqwXi n| * tStar n
            ≤ (400000 / (2 : ℝ) ^ n) * (2 * Real.sqrt ((2 : ℝ) ^ n)) :=
              mul_le_mul habs (by rw [ht]; nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ n)])
                (tStar_pos n).le (by positivity)
        _ = 800000 / Real.sqrt ((2 : ℝ) ^ n) := by
              have hsq : Real.sqrt ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt h2n.le
              field_simp [(Real.sqrt_pos.mpr h2n).ne', h2n.ne']
              nlinarith
        _ ≤ 800000 / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
        _ ≤ 1400 / (n : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h2 : |2 * alphaStar n * ctqwXi n * tStar n - Real.pi| ≤ 400 / (n : ℝ) := by
      have heq : 2 * alphaStar n * ctqwXi n * tStar n - Real.pi =
          Real.pi * (invMoment n 1 / Real.sqrt (invMoment n 2) - 1) := by
        rw [alphaStar_eq_half_invMoment_one, ctqwXi_eq, tStar_eq]
        have h2n : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := by positivity
        have hS2 : Real.sqrt (invMoment n 2) ≠ 0 :=
          (Real.sqrt_pos.mpr (invMoment_pos (p := 2) hn1)).ne'
        field_simp [h2n, hS2]
      rw [heq, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm,
        abs_of_nonneg (by linarith [invMoment_one_div_sqrt_invMoment_two_le_one hn1])]
      have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d2]
      have hmul := mul_le_mul hpi4 hratio_sub
        (by linarith [invMoment_one_div_sqrt_invMoment_two_le_one hn1]) (by norm_num)
      linarith [show (4 : ℝ) * (100 / (n : ℝ)) = 400 / (n : ℝ) by ring]
    have hsplit : spectralGap n * tStar n - Real.pi =
        (spectralGap n - 2 * alphaStar n * ctqwXi n) * tStar n +
          (2 * alphaStar n * ctqwXi n * tStar n - Real.pi) := by ring
    rw [hsplit]
    calc
      |(spectralGap n - 2 * alphaStar n * ctqwXi n) * tStar n +
          (2 * alphaStar n * ctqwXi n * tStar n - Real.pi)|
          ≤ |(spectralGap n - 2 * alphaStar n * ctqwXi n) * tStar n| +
            |2 * alphaStar n * ctqwXi n * tStar n - Real.pi| := abs_add_le _ _
      _ = |spectralGap n - 2 * alphaStar n * ctqwXi n| * tStar n +
            |2 * alphaStar n * ctqwXi n * tStar n - Real.pi| := by
            rw [abs_mul, abs_of_pos (tStar_pos n)]
      _ ≤ 1400 / (n : ℝ) + 400 / (n : ℝ) := add_le_add h1 h2
      _ = 1800 / (n : ℝ) := by ring
  have hfac : Complex.exp (Complex.I * ((spectralGap n * tStar n : ℝ) : ℂ)) - (-1) =
      -(Complex.exp (Complex.I * ((spectralGap n * tStar n - Real.pi : ℝ) : ℂ)) - 1) := by
    have hexp_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hadd : Complex.exp (Complex.I * ((spectralGap n * tStar n : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((spectralGap n * tStar n - Real.pi : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (Real.pi : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hadd, hexp_pi]; ring
  rw [hfac, norm_neg]
  exact (norm_exp_I_mul_sub_one_le _).trans hdt_err

private lemma ctqwAmplitude_main_le {n : ℕ} (hn : 600 ≤ n) :
    ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) *
        inner ℂ (ctqwEigenstatePlus n) (plusState n) +
      Complex.exp (Complex.I * ((spectralGap n * tStar n : ℝ) : ℂ)) *
        (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) *
          inner ℂ (ctqwEigenstateMinus n) (plusState n)) - 1‖ ≤ 2040 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq2n := sq_le_sqrt_two_pow hn16
  have hα := alphaStar_pos hn1
  have hratio_sub := ctqw_invMoment_ratio_sub_le hn
  have hexp_err := ctqw_exp_gap_err_le hn
  have hunit_bound : ∀ (ψ : Cslib.Quantum.Qubits n), ‖ψ‖ = 1 →
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) ψ‖ ≤ 1 ∧
      ‖inner ℂ ψ (plusState n)‖ ≤ 1 := by
    intro ψ hψ
    constructor
    · calc
        ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) ψ‖
            ≤ ‖Cslib.Quantum.ket (zeroBitString n)‖ * ‖ψ‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [norm_ket_zero, hψ, mul_one]
    · calc
        ‖inner ℂ ψ (plusState n)‖ ≤ ‖ψ‖ * ‖plusState n‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hψ, norm_plusState, mul_one]
  have hp_norm1 : ‖ctqwEigenstatePlus n‖ = 1 := by
    rw [ctqwEigenstatePlus_eq]; exact (orthonormal_ctqwEigenstate n hα).1 0
  have hm_norm1 : ‖ctqwEigenstateMinus n‖ = 1 := by
    rw [ctqwEigenstateMinus_eq]; exact (orthonormal_ctqwEigenstate n hα).1 _
  have hplus_h0_err :
      ‖inner ℂ (ctqwEigenstatePlus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤
        3 / (n : ℝ) := by
    rw [← inner_conj_symm (ctqwEigenstatePlus n) (plusState n)]
    have hconj : (starRingEnd ℂ) (inner ℂ (plusState n) (ctqwEigenstatePlus n)) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (starRingEnd ℂ) (inner ℂ (plusState n) (ctqwEigenstatePlus n) -
          ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by simp
    rw [hconj, Complex.norm_conj, inner_plusState_ctqwEigenstatePlus_eq hn, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hCp := normCorrPlus_bounds hn
    have hCp_nn : 0 ≤ normCorrPlus n :=
      (by positivity : (0 : ℝ) ≤ (1 / 60) / Real.sqrt ((2 : ℝ) ^ n)).trans hCp.1
    have hCp1 : normCorrPlus n ≤ 1 := by
      have h1 : 1600 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
      have h2 : 1600 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hdiff_nn : 0 ≤ 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 := by
      have hle : Real.sqrt (2 - normCorrPlus n) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
      linarith [div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hle]
    have hdiff_le : 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 ≤ normCorrPlus n := by
      have hprod : (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
          (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2) =
          normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
        calc
          (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
              (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2)
              = (1 / Real.sqrt (2 - normCorrPlus n)) ^ 2 - (1 / Real.sqrt 2) ^ 2 := by ring
          _ = 1 / (2 - normCorrPlus n) - 1 / 2 := by
                rw [div_pow, one_pow, Real.sq_sqrt (by linarith), div_pow, one_pow,
                  Real.sq_sqrt (by norm_num)]
          _ = normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
                field_simp [show (2 : ℝ) - normCorrPlus n ≠ 0 by linarith]; ring
      have hsum_ge : (1 : ℝ) ≤ 1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2 := by
        have h1 : Real.sqrt (2 - normCorrPlus n) ≤ 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        linarith [div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) h1,
          div_le_div_of_nonneg_left zero_le_one (by positivity) h2]
      have hrhs : normCorrPlus n / (2 * (2 - normCorrPlus n)) ≤ normCorrPlus n :=
        div_le_self hCp_nn (by linarith)
      nlinarith
    rw [abs_of_nonneg hdiff_nn]
    calc
      1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 ≤ normCorrPlus n := hdiff_le
      _ ≤ 1600 / Real.sqrt ((2 : ℝ) ^ n) := hCp.2
      _ ≤ 1600 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
      _ ≤ 3 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have hminus_h0_err :
      ‖inner ℂ (ctqwEigenstateMinus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤
        7 / (n : ℝ) := by
    rw [← inner_conj_symm (ctqwEigenstateMinus n) (plusState n)]
    have hconj : (starRingEnd ℂ) (inner ℂ (plusState n) (ctqwEigenstateMinus n)) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (starRingEnd ℂ) (inner ℂ (plusState n) (ctqwEigenstateMinus n) -
          ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by simp
    rw [hconj, Complex.norm_conj, inner_plusState_ctqwEigenstateMinus_eq hn, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have hCm := normCorrMinus_bounds hn
    have hdiff_nn : 0 ≤ 1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n) := by
      have hle : Real.sqrt 2 ≤ Real.sqrt (2 + normCorrMinus n) :=
        Real.sqrt_le_sqrt (by linarith [hCm.1])
      linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) hle]
    have hdiff_le : 1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n) ≤ normCorrMinus n := by
      have hprod : (1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n)) *
          (1 / Real.sqrt 2 + 1 / Real.sqrt (2 + normCorrMinus n)) =
          normCorrMinus n / (2 * (2 + normCorrMinus n)) := by
        calc
          (1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n)) *
              (1 / Real.sqrt 2 + 1 / Real.sqrt (2 + normCorrMinus n))
              = (1 / Real.sqrt 2) ^ 2 - (1 / Real.sqrt (2 + normCorrMinus n)) ^ 2 := by ring
          _ = 1 / 2 - 1 / (2 + normCorrMinus n) := by
                rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), div_pow, one_pow,
                  Real.sq_sqrt (by linarith [hCm.1])]
          _ = normCorrMinus n / (2 * (2 + normCorrMinus n)) := by
                field_simp [show (2 : ℝ) + normCorrMinus n ≠ 0 by linarith [hCm.1]]; ring
      have hsum_ge : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 + 1 / Real.sqrt (2 + normCorrMinus n) := by
        have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        have hnn : 0 ≤ 1 / Real.sqrt (2 + normCorrMinus n) := by positivity
        linarith [div_le_div_of_nonneg_left zero_le_one (by positivity) h2]
      have hrhs : normCorrMinus n / (2 * (2 + normCorrMinus n)) ≤ normCorrMinus n / 4 :=
        div_le_div_of_nonneg_left hCm.1 (by norm_num) (by linarith [hCm.1])
      nlinarith
    rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
    calc
      1 / Real.sqrt 2 - 1 / Real.sqrt (2 + normCorrMinus n) ≤ normCorrMinus n := hdiff_le
      _ ≤ 4200 / Real.sqrt ((2 : ℝ) ^ n) := hCm.2
      _ ≤ 4200 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
      _ ≤ 7 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have hplus_0_err :
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 110 / (n : ℝ) := by
    have h1 := inner_ket_zero_ctqwEigenstatePlus_bound hn
    have h2 : 4000 / Real.sqrt ((2 : ℝ) ^ n) ≤ 10 / (n : ℝ) := by
      calc
        4000 / Real.sqrt ((2 : ℝ) ^ n) ≤ 4000 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
        _ ≤ 10 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h3 : ‖(((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 100 / (n : ℝ) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hfac : (1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) -
        1 / Real.sqrt 2 =
          -(1 / Real.sqrt 2) * (1 - invMoment n 1 / Real.sqrt (invMoment n 2)) := by ring
      rw [hfac, abs_mul, abs_neg, abs_of_pos (by positivity),
        abs_of_nonneg (by linarith [invMoment_one_div_sqrt_invMoment_two_le_one hn1])]
      have hsq1 : 1 / Real.sqrt 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by norm_num)
      exact (mul_le_mul hsq1 hratio_sub
        (by linarith [invMoment_one_div_sqrt_invMoment_two_le_one hn1]) zero_le_one).trans
        (by linarith)
    calc
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
          ((1 / Real.sqrt 2 : ℝ) : ℂ)‖
          = ‖(inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
              (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) +
            ((((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ) -
              ((1 / Real.sqrt 2 : ℝ) : ℂ))‖ := by ring_nf
      _ ≤ ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
            (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)‖ +
          ‖(((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ) -
            ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ 10 / (n : ℝ) + 100 / (n : ℝ) := add_le_add (h1.trans h2) h3
      _ = 110 / (n : ℝ) := by ring
  have hminus_0_err :
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) -
        (-((1 / Real.sqrt 2 : ℝ) : ℂ))‖ ≤ 120 / (n : ℝ) := by
    have h1 := inner_ket_zero_ctqwEigenstateMinus_bound hn
    have h2 : 10000 / Real.sqrt ((2 : ℝ) ^ n) ≤ 20 / (n : ℝ) := by
      calc
        10000 / Real.sqrt ((2 : ℝ) ^ n) ≤ 10000 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
        _ ≤ 20 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h3 : ‖(-(((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) -
        (-((1 / Real.sqrt 2 : ℝ) : ℂ))‖ ≤ 100 / (n : ℝ) := by
      have hsub : -(((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ) -
          (-((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          (((1 / Real.sqrt 2) * (1 - invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity),
        abs_of_nonneg (by linarith [invMoment_one_div_sqrt_invMoment_two_le_one hn1])]
      have hsq1 : 1 / Real.sqrt 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by norm_num)
      exact (mul_le_mul hsq1 hratio_sub
        (by linarith [invMoment_one_div_sqrt_invMoment_two_le_one hn1]) zero_le_one).trans
        (by linarith)
    calc
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) -
          (-((1 / Real.sqrt 2 : ℝ) : ℂ))‖
          = ‖(inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) +
              (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) +
            ((-(((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) -
              (-((1 / Real.sqrt 2 : ℝ) : ℂ)))‖ := by ring_nf
      _ ≤ ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) +
            (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)‖ +
          ‖(-(((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) -
            (-((1 / Real.sqrt 2 : ℝ) : ℂ))‖ := norm_add_le _ _
      _ ≤ 20 / (n : ℝ) + 100 / (n : ℝ) := add_le_add (h1.trans h2) h3
      _ = 120 / (n : ℝ) := by ring
  have hhalf_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    nlinarith
  have hnorm_half : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hap_err :
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) *
        inner ℂ (ctqwEigenstatePlus n) (plusState n) - ((1 / 2 : ℝ) : ℂ)‖ ≤ 113 / (n : ℝ) := by
    rw [← hhalf_sq]
    have hsplit : inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) *
          inner ℂ (ctqwEigenstatePlus n) (plusState n) -
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
        (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
          ((1 / Real.sqrt 2 : ℝ) : ℂ)) * inner ℂ (ctqwEigenstatePlus n) (plusState n) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (inner ℂ (ctqwEigenstatePlus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
    rw [hsplit]
    have hb := (hunit_bound _ hp_norm1).2
    calc
      ‖_ + _‖ ≤ ‖(inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) * inner ℂ (ctqwEigenstatePlus n) (plusState n)‖ +
          ‖((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (inner ℂ (ctqwEigenstatePlus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
            ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ * ‖inner ℂ (ctqwEigenstatePlus n) (plusState n)‖ +
          ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ *
            ‖inner ℂ (ctqwEigenstatePlus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ (110 / (n : ℝ)) * 1 + 1 * (3 / (n : ℝ)) :=
          add_le_add (mul_le_mul hplus_0_err hb (norm_nonneg _) (by positivity))
            (mul_le_mul hnorm_half hplus_h0_err (norm_nonneg _) zero_le_one)
      _ = 113 / (n : ℝ) := by ring
  have ham_err :
      ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) *
        inner ℂ (ctqwEigenstateMinus n) (plusState n) - (-((1 / 2 : ℝ) : ℂ))‖ ≤ 127 / (n : ℝ) := by
    rw [← hhalf_sq]
    have hsplit : inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) *
          inner ℂ (ctqwEigenstateMinus n) (plusState n) -
          -(((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
        (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) -
          (-((1 / Real.sqrt 2 : ℝ) : ℂ))) * inner ℂ (ctqwEigenstateMinus n) (plusState n) +
        (-((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (inner ℂ (ctqwEigenstateMinus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
    rw [hsplit]
    have hb := (hunit_bound _ hm_norm1).2
    calc
      ‖_ + _‖ ≤ ‖(inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) -
            (-((1 / Real.sqrt 2 : ℝ) : ℂ))) * inner ℂ (ctqwEigenstateMinus n) (plusState n)‖ +
          ‖(-((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (inner ℂ (ctqwEigenstateMinus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) -
            (-((1 / Real.sqrt 2 : ℝ) : ℂ))‖ * ‖inner ℂ (ctqwEigenstateMinus n) (plusState n)‖ +
          ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ *
            ‖inner ℂ (ctqwEigenstateMinus n) (plusState n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ := by
          rw [norm_mul, norm_mul, norm_neg]
      _ ≤ (120 / (n : ℝ)) * 1 + 1 * (7 / (n : ℝ)) :=
          add_le_add (mul_le_mul hminus_0_err hb (norm_nonneg _) (by positivity))
            (mul_le_mul hnorm_half hminus_h0_err (norm_nonneg _) zero_le_one)
      _ = 127 / (n : ℝ) := by ring
  set ap : ℂ := inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) *
    inner ℂ (ctqwEigenstatePlus n) (plusState n)
  set am : ℂ := inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) *
    inner ℂ (ctqwEigenstateMinus n) (plusState n)
  set eΔ : ℂ := Complex.exp (Complex.I * ((spectralGap n * tStar n : ℝ) : ℂ))
  have ham_le1 : ‖am‖ ≤ 1 := by
    have hb := hunit_bound _ hm_norm1
    rw [show am = _ from rfl, norm_mul]
    exact (mul_le_mul hb.1 hb.2 (norm_nonneg _) zero_le_one).trans (by norm_num)
  have hsplit : ap + eΔ * am - 1 =
      (ap - ((1 / 2 : ℝ) : ℂ)) + (eΔ - (-1)) * am - (am - (-((1 / 2 : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hsplit]
  calc
    ‖(ap - ((1 / 2 : ℝ) : ℂ)) + (eΔ - (-1)) * am - (am - (-((1 / 2 : ℝ) : ℂ)))‖
        ≤ ‖(ap - ((1 / 2 : ℝ) : ℂ)) + (eΔ - (-1)) * am‖ + ‖am - (-((1 / 2 : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
    _ ≤ ‖ap - ((1 / 2 : ℝ) : ℂ)‖ + ‖(eΔ - (-1)) * am‖ + ‖am - (-((1 / 2 : ℝ) : ℂ))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ = ‖ap - ((1 / 2 : ℝ) : ℂ)‖ + ‖eΔ - (-1)‖ * ‖am‖ + ‖am - (-((1 / 2 : ℝ) : ℂ))‖ := by
          rw [norm_mul]
    _ ≤ 113 / (n : ℝ) + (1800 / (n : ℝ)) * 1 + 127 / (n : ℝ) :=
          add_le_add (add_le_add hap_err
            (mul_le_mul hexp_err ham_le1 (norm_nonneg _) (by positivity))) ham_err
    _ = 2040 / (n : ℝ) := by ring

/-- Explicit non-asymptotic bound `1 - ctqwOverlap n (0^n) (α*(n)) (t*(n)) ≤ 5000 / n` for
`n ≥ 600`. -/
theorem one_sub_ctqwOverlap_opt_le {n : ℕ} (hn : 600 ≤ n) :
    1 - ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) ≤ 5000 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα := alphaStar_pos hn1
  let j0 : Fin (n + 1) := 0
  let j1 : Fin (n + 1) := ⟨min 1 n, by omega⟩
  have hj01 : j0 ≠ j1 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [j0, j1, Fin.val_zero] at hv
    omega
  let f : Fin (n + 1) → ℂ := fun j ↦
    Complex.exp (-Complex.I * ((alphaStar n * secularRoot n (alphaStar n) j * tStar n : ℝ) : ℂ)) *
      (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstate n (alphaStar n) j) *
        inner ℂ (ctqwEigenstate n (alphaStar n) j) (plusState n))
  let rest : Finset (Fin (n + 1)) := (Finset.univ.erase j0).erase j1
  have hamp : inner ℂ (Cslib.Quantum.ket (zeroBitString n))
      (ctqwState n (zeroBitString n) (alphaStar n) (tStar n)) =
      f j0 + f j1 + ∑ j ∈ rest, f j := by
    rw [ctqwAmplitude_spectral_expansion n hα (tStar n)]
    have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j0)
    have hj1_mem : j1 ∈ Finset.univ.erase j0 :=
      Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase j0) f hj1_mem
    calc
      ∑ j : Fin (n + 1), f j = f j0 + ∑ j ∈ Finset.univ.erase j0, f j := h1.symm
      _ = f j0 + (f j1 + ∑ j ∈ rest, f j) := by rw [← h2]
      _ = f j0 + f j1 + ∑ j ∈ rest, f j := by ring
  let E0 : ℝ := alphaStar n * secularRoot n (alphaStar n) 0
  let E1 : ℝ := alphaStar n * secularRoot n (alphaStar n) j1
  have hE_diff : E0 - E1 = spectralGap n := by
    simp only [E0, E1, j1, spectralGap_eq, deltaPlus_eq, deltaMinus_eq]
    ring
  let phase0 : ℂ := Complex.exp (Complex.I * ((E0 * tStar n : ℝ) : ℂ))
  have hphase0_norm : ‖phase0‖ = 1 := by
    have : Complex.I * ((E0 * tStar n : ℝ) : ℂ) = ((E0 * tStar n : ℝ) : ℂ) * Complex.I :=
      mul_comm _ _
    simp only [phase0, this, Complex.norm_exp_ofReal_mul_I]
  have hmain_rew : phase0 * (f j0 + f j1) =
      inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) *
        inner ℂ (ctqwEigenstatePlus n) (plusState n) +
      Complex.exp (Complex.I * ((spectralGap n * tStar n : ℝ) : ℂ)) *
        (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstateMinus n) *
          inner ℂ (ctqwEigenstateMinus n) (plusState n)) := by
    simp only [phase0, f, j0, ctqwEigenstatePlus_eq, ctqwEigenstateMinus_eq, mul_add]
    congr 1
    · rw [← mul_assoc, ← Complex.exp_add]
      have h0 : Complex.I * ((E0 * tStar n : ℝ) : ℂ) +
          -Complex.I * ((alphaStar n * secularRoot n (alphaStar n) 0 * tStar n : ℝ) : ℂ) = 0 := by
        simp only [E0]; ring
      rw [h0, Complex.exp_zero, one_mul]
    · rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      have harg : Complex.I * ((E0 * tStar n : ℝ) : ℂ) +
          -Complex.I * ((alphaStar n * secularRoot n (alphaStar n) j1 * tStar n : ℝ) : ℂ) =
          Complex.I * (((E0 - E1) * tStar n : ℝ) : ℂ) := by
        simp only [E0, E1]; push_cast; ring
      rw [harg, hE_diff]
  have hmain_err : ‖phase0 * (f j0 + f j1) - 1‖ ≤ 2040 / (n : ℝ) := by
    rw [hmain_rew]
    exact ctqwAmplitude_main_le hn
  have htail_le : ‖∑ j ∈ rest, f j‖ ≤ 100 / (n : ℝ) := ctqwAmplitude_tail_le hn
  have hfull_err : ‖phase0 * inner ℂ (Cslib.Quantum.ket (zeroBitString n))
      (ctqwState n (zeroBitString n) (alphaStar n) (tStar n)) - 1‖ ≤ 2140 / (n : ℝ) := by
    rw [hamp, mul_add]
    calc
      ‖phase0 * (f j0 + f j1) + phase0 * ∑ j ∈ rest, f j - 1‖
          = ‖(phase0 * (f j0 + f j1) - 1) + phase0 * ∑ j ∈ rest, f j‖ := by ring_nf
      _ ≤ ‖phase0 * (f j0 + f j1) - 1‖ + ‖phase0 * ∑ j ∈ rest, f j‖ := norm_add_le _ _
      _ = ‖phase0 * (f j0 + f j1) - 1‖ + ‖∑ j ∈ rest, f j‖ := by
            rw [norm_mul, hphase0_norm, one_mul]
      _ ≤ 2040 / (n : ℝ) + 100 / (n : ℝ) := add_le_add hmain_err htail_le
      _ = 2140 / (n : ℝ) := by ring
  set z : ℂ := phase0 * inner ℂ (Cslib.Quantum.ket (zeroBitString n))
    (ctqwState n (zeroBitString n) (alphaStar n) (tStar n))
  have hznorm : ‖z‖ = ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n))
      (ctqwState n (zeroBitString n) (alphaStar n) (tStar n))‖ := by
    simp only [z, norm_mul, hphase0_norm, one_mul]
  have h1sub : 1 - ‖z‖ ≤ ‖z - 1‖ := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one, norm_sub_rev] at h
    exact h
  have hsq_le : 1 - ‖z‖ ^ 2 ≤ 2 * ‖z - 1‖ := by
    have : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [sq_nonneg (1 - ‖z‖)]
    linarith
  rw [ctqwOverlap_eq, ← hznorm]
  have h5000 : 2 * (2140 / (n : ℝ)) ≤ 5000 / (n : ℝ) := by
    rw [show 2 * (2140 / (n : ℝ)) = 4280 / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  linarith

/-- Section II.A, Eq. (5): the optimal CTQW overlap satisfies
`ctqwOverlap n (0^n) (α*(n)) (t*(n)) = 1 + O(1 / n)`. -/
theorem ctqwOverlap_opt_asymptotic :
    (fun n : ℕ ↦ ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) - 1) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5000, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ ?_⟩⟩
  have hR : ‖1 / (n : ℝ)‖ = 1 / (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, hR]
  have hle1 : ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) ≤ 1 :=
    ctqwOverlap_le_one n (zeroBitString n) (alphaStar n) (tStar n)
  have hlo := one_sub_ctqwOverlap_opt_le hn
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith [show 5000 * (1 / (n : ℝ)) = 5000 / (n : ℝ) by ring]

/-- Section II.A, Eq. (5) for any family of target bitstrings `w`:
`ctqwOverlap n (w n) (α*(n)) (t*(n)) = 1 + O(1 / n)`. -/
theorem ctqwOverlap_opt_target_asymptotic (w : ∀ n : ℕ, BitString n) :
    (fun n : ℕ ↦ ctqwOverlap n (w n) (alphaStar n) (tStar n) - 1) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have heq : (fun n : ℕ ↦ ctqwOverlap n (w n) (alphaStar n) (tStar n) - 1) =
      fun n : ℕ ↦ ctqwOverlap n (zeroBitString n) (alphaStar n) (tStar n) - 1 := by
    funext n
    rw [ctqwOverlap_target_indep]
  rw [heq]
  exact ctqwOverlap_opt_asymptotic

/-! ### Section II.A Eq. (3) sharp bounds & Formalization Note disproofs -/

/-- The unnormalized Eq. (3) target approximation `(1/√2)(|+⟩^{⊗ n} + |0^n⟩)`. -/
noncomputable def eq3ApproxPlus (n : ℕ) : Cslib.Quantum.Qubits n :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (plusState n + Cslib.Quantum.ket (zeroBitString n))

/-- The unnormalized Eq. (3) target approximation `(1/√2)(|+⟩^{⊗ n} - |0^n⟩)`. -/
noncomputable def eq3ApproxMinus (n : ℕ) : Cslib.Quantum.Qubits n :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (plusState n - Cslib.Quantum.ket (zeroBitString n))

/-- Section II.A, Eq. (3) & Appendix B Eq. (B12): the squared overlap
`|⟨(|+^n⟩ + |0^n⟩)/√2 | ψ_+⟩|^2 = 1 + O(1/n)`. -/
theorem eq3_overlap_asymptotic :
    (fun n : ℕ ↦ ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ ^ 2 - 1) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  have hinner_near :
      (fun n : ℕ ↦ inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n) - 1) =O[atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    have h1 : (fun n : ℕ ↦ inner ℂ (plusState n) (ctqwEigenstatePlus n) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      refine inner_plusState_ctqwEigenstatePlus_asymptotic.trans ?_
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, Filter.eventually_atTop.mpr ⟨16, fun n hn ↦ ?_⟩⟩
      have hsq := sq_le_sqrt_two_pow hn
      have hnr : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (by positivity), one_mul]
      calc
        1 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
        _ ≤ 1 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have h2 : (fun n : ℕ ↦ inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
        ((1 / Real.sqrt 2 : ℝ) : ℂ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
      have ha : (fun n : ℕ ↦ inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
          (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) =O[atTop]
          (fun n : ℕ ↦ 1 / (n : ℝ)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨10, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ ?_⟩⟩
        have hsq := sq_le_sqrt_two_pow (by omega : 16 ≤ n)
        have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hR : ‖1 / (n : ℝ)‖ = 1 / (n : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [hR]
        calc
          _ ≤ 4000 / Real.sqrt ((2 : ℝ) ^ n) := inner_ket_zero_ctqwEigenstatePlus_bound hn
          _ ≤ 4000 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
          _ ≤ 10 * (1 / (n : ℝ)) := by
                rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
      have hb : (fun n : ℕ ↦
          (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ) -
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) =O[atTop] (fun n : ℕ ↦ 1 / (n : ℝ)) := by
        have h := invMoment_one_div_sqrt_invMoment_two_sub_one_isBigO
        rw [Asymptotics.isBigO_iff] at h ⊢
        rcases h with ⟨C, hC⟩
        refine ⟨max C 0, ?_⟩
        filter_upwards [hC] with n hn
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have hfac : (1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) -
            1 / Real.sqrt 2 =
            (1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2) - 1) := by ring
        rw [hfac, abs_mul, abs_of_pos (by positivity)]
        have hsq1 : 1 / Real.sqrt 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr (by norm_num)
        rw [Real.norm_eq_abs] at hn
        calc
          1 / Real.sqrt 2 * |invMoment n 1 / Real.sqrt (invMoment n 2) - 1|
              ≤ 1 * (max C 0 * ‖1 / (n : ℝ)‖) :=
                mul_le_mul hsq1
                  (hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
                  (abs_nonneg _) zero_le_one
          _ = max C 0 * ‖1 / (n : ℝ)‖ := one_mul _
      have hadd := ha.add hb
      have heq : (fun n : ℕ ↦ inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
          ((1 / Real.sqrt 2 : ℝ) : ℂ)) =
          fun n : ℕ ↦ (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
            (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) +
          ((((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ) -
            ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by funext n; ring
      rw [heq]; exact hadd
    have heq : (fun n : ℕ ↦ inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n) - 1) =
        fun n : ℕ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((inner ℂ (plusState n) (ctqwEigenstatePlus n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
            (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
              ((1 / Real.sqrt 2 : ℝ) : ℂ))) := by
      funext n
      rw [eq3ApproxPlus, inner_smul_left, inner_add_left, Complex.conj_ofReal]
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [show Real.sqrt 2 ≠ 0 by positivity]; nlinarith
      rw [mul_add, mul_add, mul_sub, mul_sub, hsq]
      push_cast; ring
    rw [heq]
    exact (h1.add h2).const_mul_left _
  rw [Asymptotics.isBigO_iff] at hinner_near ⊢
  rcases hinner_near with ⟨C, hC⟩
  refine ⟨3 * max C 0, ?_⟩
  filter_upwards [hC, Filter.eventually_atTop.mpr ⟨Nat.ceil (max C 0) +
    1, fun n hn ↦ hn⟩] with n hn hnbig
  have hCnn : 0 ≤ max C 0 := le_max_right _ _
  have h1 : ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n) - 1‖ ≤ max C 0 * ‖1 / (n : ℝ)‖ :=
    hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hsmall : max C 0 * ‖1 / (n : ℝ)‖ ≤ 1 := by
    have hnr : max C 0 + 1 ≤ (n : ℝ) := by
      have h1' : (Nat.ceil (max C 0) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnbig
      linarith [Nat.le_ceil (max C 0)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div, div_le_one (by linarith)]
    linarith
  have hnorm_diff : |‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ - 1| ≤
      ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n) - 1‖ := by
    have := abs_norm_sub_norm_le (inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)) (1 : ℂ)
    simpa [norm_one] using this
  have hnorm_le2 : ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ ≤ 2 := by
    rw [abs_le] at hnorm_diff; linarith
  rw [Real.norm_eq_abs]
  have hfac : ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ ^ 2 - 1 =
      (‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ - 1) *
        (‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ + 1) := by ring
  have habs2 : |‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ + 1| =
      ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ + 1 := abs_of_nonneg (by positivity)
  rw [hfac, abs_mul, habs2]
  have hmul := mul_le_mul (hnorm_diff.trans h1)
    (show ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ + 1 ≤ 3 by linarith)
    (by positivity) (by positivity)
  linarith [show 3 * max C 0 * ‖1 / (n : ℝ)‖ = max C 0 * ‖1 / (n : ℝ)‖ * 3 by ring]

/-- Sharp Eq. (3) Euclidean norm error: `‖ψ_+ - (|+^n⟩ + |0^n⟩)/√2‖ = O(1 / √n)`. -/
theorem eq3_norm_error_asymptotic :
    (fun n : ℕ ↦ ‖ctqwEigenstatePlus n - eq3ApproxPlus n‖) =O[atTop]
      (fun n : ℕ ↦ 1 / Real.sqrt (n : ℝ)) := by
  have hovl := eq3_overlap_asymptotic
  rw [Asymptotics.isBigO_iff] at hovl ⊢
  rcases hovl with ⟨C, hC⟩
  let M : ℝ := Real.sqrt (2 * max C 0 + 4)
  refine ⟨M, ?_⟩
  filter_upwards [hC, Filter.eventually_atTop.mpr ⟨600, fun n hn ↦ hn⟩] with n hn hn600
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn600
  have hsq2n := sq_le_sqrt_two_pow hn16
  have hα := alphaStar_pos hn1
  have hpsi1 : ‖ctqwEigenstatePlus n‖ = 1 := by
    rw [ctqwEigenstatePlus_eq]; exact (orthonormal_ctqwEigenstate n hα).1 0
  have hket1 : ‖Cslib.Quantum.ket (zeroBitString n)‖ = 1 := norm_ket_zero n
  have hinner0p : inner ℂ (plusState n) (Cslib.Quantum.ket (zeroBitString n)) =
      ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString n)]
    · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, plusState_apply, RCLike.inner_apply, one_mul,
        map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv, one_div]
    · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu_sq : ‖eq3ApproxPlus n‖ ^ 2 = 1 + 1 / Real.sqrt ((2 : ℝ) ^ n) := by
    rw [eq3ApproxPlus, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), norm_add_sq (𝕜 := ℂ), norm_plusState,
      hket1, hinner0p, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  -- `inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)` is real and positive!
  have hre_inner : RCLike.re (inner ℂ (ctqwEigenstatePlus n) (eq3ApproxPlus n)) =
      ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ := by
    have hreal : ∃ r : ℝ, 0 ≤ r ∧ inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n) = (r : ℂ) := by
      have hp := inner_plusState_ctqwEigenstatePlus_eq hn600
      have h0 := inner_ket_zero_ctqwEigenstate n hα 0
      rw [eq3ApproxPlus, inner_smul_left, inner_add_left, Complex.conj_ofReal, hp,
        ctqwEigenstatePlus_eq, h0, eigenSign_eq]
      have hsign : (if (0 : Fin (n + 1)).val = 1 then (-1 : ℝ) else 1) = 1 := by simp
      rw [hsign, one_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
      refine ⟨(1 / Real.sqrt 2) * (1 / Real.sqrt (2 - normCorrPlus n) +
        alphaStar n / Real.sqrt (secularNormSq n (secularRoot n (alphaStar n) 0))),
        mul_nonneg (by positivity)
          (add_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
            (div_nonneg hα.le (Real.sqrt_nonneg _))), rfl⟩
    rcases hreal with ⟨r, hr, hreq⟩
    rw [← inner_conj_symm, hreq, Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hdiff_sq : ‖ctqwEigenstatePlus n - eq3ApproxPlus n‖ ^ 2 ≤
      (2 * max C 0 + 4) / (n : ℝ) := by
    rw [norm_sub_sq (𝕜 := ℂ), hpsi1, one_pow, hu_sq, hre_inner]
    have hnorm_ge : 1 - max C 0 / (n : ℝ) ≤ ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ := by
      have h1 : |‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ ^ 2 - 1| ≤
          max C 0 / (n : ℝ) := by
        have habsn : |1 / (n : ℝ)| = 1 / (n : ℝ) := abs_of_nonneg (by positivity)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, habsn] at hn
        have := hn.trans (mul_le_mul_of_nonneg_right (le_max_left C (0 : ℝ)) (by positivity))
        linarith [show max C 0 * (1 / (n : ℝ)) = max C 0 / (n : ℝ) by ring]
      rw [abs_le] at h1
      have hsq : 1 - max C 0 / (n : ℝ) ≤
        ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ ^ 2 := by
        linarith
      by_cases hx1 : 1 ≤ ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖
      · linarith [show (0 : ℝ) ≤ max C 0 / (n : ℝ) by positivity]
      · nlinarith [norm_nonneg (inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n))]
    have h2n_le : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ 4 / (n : ℝ) := by
      calc
        1 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq2n
        _ ≤ 4 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have : (2 * max C 0 + 4) / (n : ℝ) = 2 * (max C 0 / (n : ℝ)) + 4 / (n : ℝ) := by ring
    linarith
  have hR : ‖1 / Real.sqrt (n : ℝ)‖ = 1 / Real.sqrt (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hR]
  have hMnn : 0 ≤ M := Real.sqrt_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hrhs : (M * (1 / Real.sqrt (n : ℝ))) ^ 2 = (2 * max C 0 + 4) / (n : ℝ) := by
    have hMsq : M ^ 2 = 2 * max C 0 + 4 := Real.sq_sqrt (by positivity)
    rw [mul_pow, hMsq, div_pow, one_pow, Real.sq_sqrt (by positivity)]
    ring
  linarith

/-- Formalization Note disproof (Section II.A, Eq. 3, `main.tex:159-160`): for ANY sequence of
unit-modulus global phases `c : ℕ → ℂ`, the Euclidean norm error
`‖c n • |ψ_+⟩ - (|+⟩^{⊗ n} + |0^n⟩) / √2‖` is NOT `O(1 / n)` (it is `Θ(1 / √n)`). -/
theorem eq3_norm_error_not_isBigO_inv_n (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ = 1) :
    ¬ ((fun n : ℕ ↦ ‖c n • ctqwEigenstatePlus n - eq3ApproxPlus n‖) =O[atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ))) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Filter.eventually_atTop] at hC
  rcases hC with ⟨N0, hN0⟩
  let n : ℕ := max (max N0 1000000) (Nat.ceil (80 * (max C 0) ^ 2) + 1)
  have hnM : 1000000 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hn600 : 600 ≤ n := by omega
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnBig : Nat.ceil (80 * (max C 0) ^ 2) + 1 ≤ n := le_max_right _ _
  have hn1 : 1 ≤ n := by omega
  have hn16 : 16 ≤ n := by omega
  have hnr : (600 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn600
  have hsq2n := sq_le_sqrt_two_pow hn16
  have hα := alphaStar_pos hn1
  have hpsi1 : ‖ctqwEigenstatePlus n‖ = 1 := by
    rw [ctqwEigenstatePlus_eq]; exact (orthonormal_ctqwEigenstate n hα).1 0
  have hket1 : ‖Cslib.Quantum.ket (zeroBitString n)‖ = 1 := norm_ket_zero n
  have hinner0p : inner ℂ (plusState n) (Cslib.Quantum.ket (zeroBitString n)) =
      ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString n)]
    · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, plusState_apply, RCLike.inner_apply, one_mul,
        map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv, one_div]
    · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu_sq : ‖eq3ApproxPlus n‖ ^ 2 = 1 + 1 / Real.sqrt ((2 : ℝ) ^ n) := by
    rw [eq3ApproxPlus, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), norm_add_sq (𝕜 := ℂ), norm_plusState,
      hket1, hinner0p, RCLike.re_to_complex, Complex.ofReal_re]
    ring
  -- Upper bound on |⟨eq3ApproxPlus n | ψ_+⟩| ≤ 1 - 1 / (80 n) + 6000 / √(2^n):
  have hinner_le : ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ ≤
      1 - 1 / (80 * (n : ℝ)) + 6000 / Real.sqrt ((2 : ℝ) ^ n) := by
    rw [eq3ApproxPlus, inner_smul_left, inner_add_left, Complex.conj_ofReal]
    have hp_err : ‖inner ℂ (plusState n) (ctqwEigenstatePlus n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤
        1600 / Real.sqrt ((2 : ℝ) ^ n) := by
      have hCp := normCorrPlus_bounds hn600
      have hCp_nn : 0 ≤ normCorrPlus n :=
        (by positivity : (0 : ℝ) ≤ (1 / 60) / Real.sqrt ((2 : ℝ) ^ n)).trans hCp.1
      have hCp1 : normCorrPlus n ≤ 1 := by
        have h1 : 1600 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1600 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
        have h2 : 1600 / (n : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      rw [inner_plusState_ctqwEigenstatePlus_eq hn600, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hdiff_nn : 0 ≤ 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 := by
        have hle : Real.sqrt (2 - normCorrPlus n) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
        linarith [div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hle]
      have hdiff_le : 1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2 ≤ normCorrPlus n := by
        have hprod : (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
            (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2) =
            normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
          calc
            (1 / Real.sqrt (2 - normCorrPlus n) - 1 / Real.sqrt 2) *
                (1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2)
                = (1 / Real.sqrt (2 - normCorrPlus n)) ^ 2 - (1 / Real.sqrt 2) ^ 2 := by ring
            _ = 1 / (2 - normCorrPlus n) - 1 / 2 := by
                  rw [div_pow, one_pow, Real.sq_sqrt (by linarith), div_pow, one_pow,
                    Real.sq_sqrt (by norm_num)]
            _ = normCorrPlus n / (2 * (2 - normCorrPlus n)) := by
                  field_simp [show (2 : ℝ) - normCorrPlus n ≠ 0 by linarith]; ring
        have hsum_ge : (1 : ℝ) ≤ 1 / Real.sqrt (2 - normCorrPlus n) + 1 / Real.sqrt 2 := by
          have h1 : Real.sqrt (2 - normCorrPlus n) ≤ 2 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
          have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          linarith [div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) h1,
            div_le_div_of_nonneg_left zero_le_one (by positivity) h2]
        have hrhs : normCorrPlus n / (2 * (2 - normCorrPlus n)) ≤ normCorrPlus n :=
          div_le_self hCp_nn (by linarith)
        nlinarith
      rw [abs_of_nonneg hdiff_nn]
      exact hdiff_le.trans hCp.2
    have h0_err := inner_ket_zero_ctqwEigenstatePlus_bound hn600
    have hsplit : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (inner ℂ (plusState n) (ctqwEigenstatePlus n) +
            inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n)) =
        (((1 + invMoment n 1 / Real.sqrt (invMoment n 2)) / 2 : ℝ) : ℂ) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (inner ℂ (plusState n) (ctqwEigenstatePlus n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
            (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)) := by
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1
        have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [show Real.sqrt 2 ≠ 0 by positivity]; nlinarith
      push_cast
      have hsq' : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
        simpa [one_div] using hsq
      linear_combination (1 + (invMoment n 1 : ℂ) * (Real.sqrt (invMoment n 2) : ℂ)⁻¹) * hsq'
    rw [hsplit]
    have hnorm_half : ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        div_le_one (by positivity)]
      exact Real.one_le_sqrt.mpr (by norm_num)
    have hmain_le : ‖(((1 + invMoment n 1 / Real.sqrt (invMoment n 2)) / 2 : ℝ) : ℂ)‖ ≤
        1 - 1 / (80 * (n : ℝ)) := by
      have hnn : 0 ≤ (1 + invMoment n 1 / Real.sqrt (invMoment n 2)) / 2 :=
        div_nonneg (add_nonneg zero_le_one
          (div_nonneg (invMoment_pos (p := 1) hn1).le (Real.sqrt_nonneg _))) (by norm_num)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      have hgap := one_sub_invMoment_ratio_ge hn600
      linarith [show (1 / (40 * (n : ℝ))) / 2 = 1 / (80 * (n : ℝ)) by ring]
    calc
      ‖_ + _ + _‖ ≤ ‖(((1 + invMoment n 1 / Real.sqrt (invMoment n 2)) / 2 : ℝ) : ℂ) +
            ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (inner ℂ (plusState n) (ctqwEigenstatePlus n) - ((1 / Real.sqrt 2 : ℝ) : ℂ))‖ +
          ‖((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
              (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ ‖(((1 + invMoment n 1 / Real.sqrt (invMoment n 2)) / 2 : ℝ) : ℂ)‖ +
            ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ *
              ‖inner ℂ (plusState n) (ctqwEigenstatePlus n) - ((1 / Real.sqrt 2 : ℝ) : ℂ)‖ +
            ‖((1 / Real.sqrt 2 : ℝ) : ℂ)‖ *
              ‖inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (ctqwEigenstatePlus n) -
                (((1 / Real.sqrt 2) * (invMoment n 1 / Real.sqrt (invMoment n 2)) : ℝ) : ℂ)‖ := by
          gcongr
          · exact (norm_add_le _ _).trans (by rw [norm_mul])
          · rw [norm_mul]
      _ ≤ (1 - 1 / (80 * (n : ℝ))) + 1 * (1600 / Real.sqrt ((2 : ℝ) ^ n)) +
            1 * (4000 / Real.sqrt ((2 : ℝ) ^ n)) :=
          add_le_add
            (add_le_add hmain_le (mul_le_mul hnorm_half hp_err (norm_nonneg _) zero_le_one))
            (mul_le_mul hnorm_half h0_err (norm_nonneg _) zero_le_one)
      _ ≤ 1 - 1 / (80 * (n : ℝ)) + 6000 / Real.sqrt ((2 : ℝ) ^ n) := by
            have : (0 : ℝ) ≤ 1 / Real.sqrt ((2 : ℝ) ^ n) := by positivity
            linarith [show 1 * (1600 / Real.sqrt ((2 : ℝ) ^ n)) +
              1 * (4000 / Real.sqrt ((2 : ℝ) ^ n)) =
                5600 * (1 / Real.sqrt ((2 : ℝ) ^ n)) by ring,
              show 6000 / Real.sqrt ((2 : ℝ) ^ n) = 6000 * (1 / Real.sqrt ((2 : ℝ) ^ n)) by ring]
  -- Lower bound ‖c n • ψ_+ - eq3ApproxPlus n‖^2 ≥ 1 / (80 n):
  have hnorm_sq_ge : 1 / (80 * (n : ℝ)) ≤ ‖c n • ctqwEigenstatePlus n - eq3ApproxPlus n‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hc n, hpsi1, mul_one, one_pow, hu_sq]
    have hre_le : RCLike.re (inner ℂ (c n • ctqwEigenstatePlus n) (eq3ApproxPlus n)) ≤
        ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ := by
      have h1 : RCLike.re (inner ℂ (c n • ctqwEigenstatePlus n) (eq3ApproxPlus n)) ≤
          ‖inner ℂ (c n • ctqwEigenstatePlus n) (eq3ApproxPlus n)‖ :=
        RCLike.re_le_norm _
      have h2 : ‖inner ℂ (c n • ctqwEigenstatePlus n) (eq3ApproxPlus n)‖ =
          ‖inner ℂ (eq3ApproxPlus n) (ctqwEigenstatePlus n)‖ := by
        rw [inner_smul_left, norm_mul, Complex.norm_conj, hc n, one_mul,
          ← inner_conj_symm (ctqwEigenstatePlus n) (eq3ApproxPlus n), Complex.norm_conj]
      exact h1.trans_eq h2
    have h6000 : 12000 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1 / (80 * (n : ℝ)) := by
      have hnMr : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
      calc
        12000 / Real.sqrt ((2 : ℝ) ^ n) ≤ 12000 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq2n
        _ ≤ 1 / (80 * (n : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((2 : ℝ) ^ n) by positivity,
      show 2 * (6000 / Real.sqrt ((2 : ℝ) ^ n)) = 12000 / Real.sqrt ((2 : ℝ) ^ n) by ring]
  have hup := hN0 n hnN0
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hup
  have hup2 : ‖c n • ctqwEigenstatePlus n - eq3ApproxPlus n‖ ≤ max C 0 / (n : ℝ) := by
    have := hup.trans (mul_le_mul_of_nonneg_right (le_max_left C (0 : ℝ)) (by positivity))
    linarith [show max C 0 * (1 / (n : ℝ)) = max C 0 / (n : ℝ) by ring]
  have hsq_up : ‖c n • ctqwEigenstatePlus n - eq3ApproxPlus n‖ ^ 2 ≤
    (max C 0) ^ 2 / (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hup2 2
    linarith [show (max C 0 / (n : ℝ)) ^ 2 = (max C 0) ^ 2 / (n : ℝ) ^ 2 by ring]
  have hcontra : 1 / (80 * (n : ℝ)) ≤ (max C 0) ^ 2 / (n : ℝ) ^ 2 := hnorm_sq_ge.trans hsq_up
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcontra
  have hbig : 80 * (max C 0) ^ 2 < (n : ℝ) := by
    have : (Nat.ceil (80 * (max C 0) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnBig
    linarith [Nat.le_ceil (80 * (max C 0) ^ 2)]
  nlinarith


end Papers.arxiv_2403_15540
