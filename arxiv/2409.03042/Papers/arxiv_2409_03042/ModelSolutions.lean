module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debora A. F. Albanez, Maicon Jose
   Benvenutti, Samuel Little, Jing Tian, "Parameter Analysis in Continuous Data Assimilation for
   Various Turbulence Models", arXiv:2409.03042 (v1), https://arxiv.org/abs/2409.03042. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03042.Systems
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral Truncation Interpolants and Nonzero Model Solutions

This module constructs concrete, genuinely non-identity linear observational interpolants
$P_N : \dot{V}_2 \to \dot{V}_0$ (Fourier mode truncation below $|k|_\infty \le N$) satisfying
`IsInterpolantApprox`, together with explicit nonzero time-dependent CDA solution families on
single-mode shear flows $(0, 2 a_0 \cos x_1, 0)$ on $[0, 2\pi]^3$ used to verify joint
non-vacuity of `Theorem \ref{teoBardina}` and `Theorem \ref{teoNSalpha}` with $\alpha \ne \beta$,
$u_0 \ne 0$, $w_0 \ne u_0$, $f \ne 0$, and $I_h \ne \mathrm{id}$.

## Main declarations

* `Papers.«arxiv-2409.03042».spectralTruncInterp`: Fourier mode truncation $P_N$.
* `Papers.«arxiv-2409.03042».spectralTruncInterp_approx`: proof that $P_N$ satisfies
  `IsInterpolantApprox` when $L / (2\pi(N + 1)) \le h$ and $c_1 \ge 1$.
* `Papers.«arxiv-2409.03042».spectralTruncInterp_ne_embed`: exhibits a high-frequency field
  annihilated by $P_N$, proving $P_N$ is not the inclusion $\dot{V}_2 \hookrightarrow \dot{V}_0$.
* `Papers.«arxiv-2409.03042».singleMode_cda_witness`: nonzero steady reference and decaying CDA
  solutions for arbitrary $\nu, \alpha, \beta, \eta > 0$ and $a_0, b_0 \in \mathbb{R}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_03042

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Interval RealInnerProductSpace

/-! ### 1. Finite-mode Fourier truncation interpolant $P_N$ -/

/-- Fourier mode truncation $P_N : \dot{V}_2 \to \dot{V}_0$ keeping modes with
$\max(|k_0|, |k_1|, |k_2|) \le N$. -/
@[expose] def spectralTruncInterp {L : ℝ} (hL : 0 < L) (N : ℕ) :
    VVelField L 2 →ₗ[ℝ] VVelField L 0 where
  toFun u :=
    { hat := fun k j ↦
        if |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧ |k 2| ≤ (N : ℤ) then u.hat k j else 0
      zero_mean := by ext j; simp [u.zero_mean]
      herm := fun k j ↦ by
        simp only [Pi.neg_apply, abs_neg]
        split_ifs <;> simp [u.herm k j]
      div_free := fun k ↦ by
        split_ifs
        · exact u.div_free k
        · simp
      summable_sobolev := by
        refine Summable.of_nonneg_of_le
          (fun _ ↦ mul_nonneg (Real.rpow_nonneg (cubeFreqSq_nonneg L _) 0)
            (modeVecNormSq_nonneg _))
          (fun k ↦ ?_) (u.embed hL zero_le_two).summable_sobolev
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (cubeFreqSq_nonneg L k) 0)
        split_ifs
        · exact le_rfl
        · simp only [modeVecNormSq_def, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, Finset.sum_const_zero]
          exact modeVecNormSq_nonneg _ }
  map_add' u v := by ext k j; simp only [VVelField.add_hat]; split_ifs <;> simp
  map_smul' r u := by ext k j; simp only [VVelField.smul_hat]; split_ifs <;> simp

@[simp] theorem spectralTruncInterp_hat {L : ℝ} (hL : 0 < L) (N : ℕ) (u : VVelField L 2)
    (k : TauCeti.PDE.Mode3) (j : Fin 3) :
    (spectralTruncInterp hL N u).hat k j =
      if |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧ |k 2| ≤ (N : ℤ) then u.hat k j else 0 := rfl

/-- Fourier mode truncation $P_N$ satisfies `IsInterpolantApprox` whenever $c_1 \ge 1$, $c_2 > 0$,
and $L / (2\pi(N + 1)) \le h$. -/
theorem spectralTruncInterp_approx {L c₁ c₂ h : ℝ} (hL : 0 < L)
    (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂) (hh : 0 < h) (N : ℕ)
    (hN : L / (2 * Real.pi * ((N : ℝ) + 1)) ≤ h) :
    IsInterpolantApprox L c₁ c₂ h (spectralTruncInterp hL N) := by
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le zero_lt_one hc₁
  refine ⟨hc₁_pos, hc₂, hh, fun hL' φ ↦ ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlow_inv : 1 ≤ h ^ 2 * ((2 * Real.pi * ((N : ℝ) + 1) / L) ^ 2) := by
    have hden_pos : 0 < 2 * Real.pi * ((N : ℝ) + 1) / L := by positivity
    have h1 : 1 ≤ h * (2 * Real.pi * ((N : ℝ) + 1) / L) := by
      calc (1 : ℝ) = (L / (2 * Real.pi * ((N : ℝ) + 1))) * (2 * Real.pi * ((N : ℝ) + 1) / L) := by
            field_simp [hL.ne', hpi.ne']
        _ ≤ h * (2 * Real.pi * ((N : ℝ) + 1) / L) := mul_le_mul_of_nonneg_right hN hden_pos.le
    have hsq := pow_le_pow_left₀ zero_le_one h1 2
    simpa [mul_pow] using hsq
  have hpt : ∀ k : TauCeti.PDE.Mode3,
      cubeFreqSq L k ^ (0 : ℝ) *
          modeVecNormSq ((spectralTruncInterp hL N φ - φ.embed hL' zero_le_two).hat k) ≤
        h ^ 2 * (cubeFreqSq L k ^ (1 : ℝ) * modeVecNormSq ((φ.embed hL' one_le_two).hat k)) := by
    intro k
    simp only [Real.rpow_zero, one_mul, Real.rpow_one]
    have hdiff_k : (spectralTruncInterp hL N φ - φ.embed hL' zero_le_two).hat k =
        fun j ↦ (if |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧ |k 2| ≤ (N : ℤ)
          then φ.hat k j else 0) - φ.hat k j := by
      ext j; simp [VVelField.sub_hat, spectralTruncInterp_hat]
    rw [hdiff_k]
    by_cases hk : |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧ |k 2| ≤ (N : ℤ)
    · have hz : modeVecNormSq (fun j ↦ (if |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧
          |k 2| ≤ (N : ℤ) then φ.hat k j else 0) - φ.hat k j) = 0 := by
        simp [modeVecNormSq_def, hk]
      rw [hz]
      exact mul_nonneg (sq_nonneg h)
        (mul_nonneg (cubeFreqSq_nonneg L k) (modeVecNormSq_nonneg _))
    · have hex : ∃ i : Fin 3, (N : ℤ) < |k i| := by
        by_contra hall
        push Not at hall
        exact hk ⟨hall 0, hall 1, hall 2⟩
      obtain ⟨i, hi⟩ := hex
      have hiZ : (N : ℤ) + 1 ≤ |k i| := Int.add_one_le_of_lt hi
      have hiR : (N : ℝ) + 1 ≤ |(k i : ℝ)| := by exact_mod_cast hiZ
      have hfreq_i : (2 * Real.pi * ((N : ℝ) + 1) / L) ^ 2 ≤ cubeFreq L k i ^ 2 := by
        rw [cubeFreq_eq]
        have h1 : 2 * Real.pi * ((N : ℝ) + 1) / L ≤ |2 * Real.pi * (k i : ℝ) / L| := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos two_pos hpi), abs_of_pos hL]
          gcongr
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        simpa [sq_abs] using hsq
      have hfreq : (2 * Real.pi * ((N : ℝ) + 1) / L) ^ 2 ≤ cubeFreqSq L k :=
        hfreq_i.trans (by
          rw [cubeFreqSq_eq]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (cubeFreq L k j)) (Finset.mem_univ i))
      have h1_le : 1 ≤ h ^ 2 * cubeFreqSq L k :=
        hlow_inv.trans (mul_le_mul_of_nonneg_left hfreq (sq_nonneg h))
      have heq_hat : (fun j ↦ (if |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧
          |k 2| ≤ (N : ℤ) then φ.hat k j else 0) - φ.hat k j) = -φ.hat k := by
        ext j; simp [hk]
      rw [heq_hat, modeVecNormSq_neg]
      calc modeVecNormSq (φ.hat k) = 1 * modeVecNormSq (φ.hat k) := (one_mul _).symm
        _ ≤ (h ^ 2 * cubeFreqSq L k) * modeVecNormSq (φ.hat k) :=
            mul_le_mul_of_nonneg_right h1_le (modeVecNormSq_nonneg _)
        _ = h ^ 2 * (cubeFreqSq L k * modeVecNormSq (φ.hat k)) := by ring
  have hs_lhs := (spectralTruncInterp hL N φ - φ.embed hL' zero_le_two).summable_sobolev
  have hs_rhs := (φ.embed hL' one_le_two).summable_sobolev.mul_left (h ^ 2)
  have hts := hs_lhs.tsum_le_tsum hpt hs_rhs
  rw [tsum_mul_left] at hts
  have hnorm : normHSq L (spectralTruncInterp hL N φ - φ.embed hL' zero_le_two) ≤
      h ^ 2 * normVSq L (φ.embed hL' one_le_two) := by
    rw [normHSq_def, normVSq_def, normSobolevSq_def, normSobolevSq_def]
    have hL3 := mul_le_mul_of_nonneg_left hts (pow_nonneg hL.le 3)
    linarith
  have hV_nn : 0 ≤ h ^ 2 * normVSq L (φ.embed hL' one_le_two) :=
    mul_nonneg (sq_nonneg h) (normVSq_nonneg hL.le _)
  have hDA_nn : 0 ≤ c₂ * h ^ 4 * normDASq L φ :=
    mul_nonneg (mul_nonneg hc₂.le (pow_nonneg hh.le 4)) (normDASq_nonneg hL.le _)
  have h1 : h ^ 2 * normVSq L (φ.embed hL' one_le_two) ≤
      c₁ * (h ^ 2 * normVSq L (φ.embed hL' one_le_two)) := le_mul_of_one_le_left hV_nn hc₁
  linarith

/-! ### 2. Single-mode $x_0$-shear fields and nonzero CDA solution witness -/

private def xAxisMode (m : ℕ) : TauCeti.PDE.Mode3 := ![((m : ℤ)), 0, 0]

private def xAxisHat (m : ℕ) (k : TauCeti.PDE.Mode3) (j : Fin 3) : ℂ :=
  if (k = xAxisMode m ∨ k = -xAxisMode m) ∧ j = 1 then 1 else 0

private theorem xAxisMode_ne_zero {m : ℕ} (hm : m ≠ 0) : xAxisMode m ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [xAxisMode, Matrix.cons_val_zero, Pi.zero_apply, Int.natCast_eq_zero] at h0
  exact hm h0

private theorem xAxisMode_ne_neg {m : ℕ} (hm : m ≠ 0) : xAxisMode m ≠ -xAxisMode m := by
  intro h
  have h0 := congrFun h 0
  simp only [xAxisMode, Pi.neg_apply, Matrix.cons_val_zero] at h0
  omega

private theorem xAxisHat_eq_zero {m : ℕ} {k : TauCeti.PDE.Mode3}
    (hk : k ∉ ({xAxisMode m, -xAxisMode m} : Finset TauCeti.PDE.Mode3)) :
    modeVecNormSq (xAxisHat m k) = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  simp [modeVecNormSq_def, xAxisHat, hk.1, hk.2]

private def xAxisVelField (L : ℝ) (m : ℕ) (hm : m ≠ 0) (s : ℝ) : VVelField L s where
  hat := xAxisHat m
  zero_mean := by
    ext j
    have hne : (0 : TauCeti.PDE.Mode3) ≠ xAxisMode m := (xAxisMode_ne_zero hm).symm
    have hneg : (0 : TauCeti.PDE.Mode3) ≠ -xAxisMode m :=
      (neg_ne_zero.mpr (xAxisMode_ne_zero hm)).symm
    simp [xAxisHat, hne, hneg]
  herm k j := by
    have hiff : ((-k = xAxisMode m ∨ -k = -xAxisMode m) ∧ j = 1) ↔
        ((k = xAxisMode m ∨ k = -xAxisMode m) ∧ j = 1) := by
      constructor
      · rintro ⟨h1 | h2, hj⟩
        · exact ⟨Or.inr (neg_eq_iff_eq_neg.mp h1), hj⟩
        · exact ⟨Or.inl (neg_injective h2), hj⟩
      · rintro ⟨h1 | h2, hj⟩
        · exact ⟨Or.inr (by rw [h1]), hj⟩
        · exact ⟨Or.inl (by rw [h2, neg_neg]), hj⟩
    dsimp only [xAxisHat]
    split_ifs with hneg hk hk
    · simp only [map_one]
    · exact absurd (hiff.mp hneg) hk
    · exact absurd (hiff.mpr hk) hneg
    · simp only [map_zero]
  div_free k := by
    rw [Fin.sum_univ_three]
    have h0 : xAxisHat m k 0 = 0 := by simp [xAxisHat]
    have h2 : xAxisHat m k 2 = 0 := by simp [xAxisHat]
    have h1 : (cubeFreq L k 1 : ℂ) * xAxisHat m k 1 = 0 := by
      by_cases hk : k = xAxisMode m ∨ k = -xAxisMode m
      · rcases hk with rfl | rfl <;> simp [cubeFreq_eq, xAxisMode]
      · simp [xAxisHat, hk]
    rw [h0, h2, mul_zero, mul_zero, add_zero, zero_add, h1]
  summable_sobolev := by
    refine summable_of_ne_finset_zero (s := {xAxisMode m, -xAxisMode m}) fun k hk ↦ ?_
    rw [xAxisHat_eq_zero hk, mul_zero]

/-- `spectralTruncInterp` is strictly distinct from the inclusion $\dot{V}_2 \hookrightarrow
\dot{V}_0$: it annihilates the high-frequency shear mode at wavenumber $N + 1$. -/
theorem spectralTruncInterp_ne_embed {L : ℝ} (hL : 0 < L) (N : ℕ) :
    ∃ φ : VVelField L 2, spectralTruncInterp hL N φ ≠ φ.embed hL zero_le_two := by
  refine ⟨xAxisVelField L (N + 1) (Nat.succ_ne_zero N) 2, fun h ↦ ?_⟩
  have hpt := congrArg (fun u : VVelField L 0 ↦ u.hat (xAxisMode (N + 1)) 1) h
  have hnot : ¬(|(xAxisMode (N + 1) 0)| ≤ (N : ℤ) ∧
      |(xAxisMode (N + 1) 1)| ≤ (N : ℤ) ∧ |(xAxisMode (N + 1) 2)| ≤ (N : ℤ)) := by
    simp only [xAxisMode, Matrix.cons_val_zero, Nat.cast_add, Nat.cast_one, not_and]
    intro h0 _
    have hpos : (0 : ℤ) ≤ (N : ℤ) + 1 := by omega
    rw [abs_of_nonneg hpos] at h0
    omega
  simp only [spectralTruncInterp_hat, VVelField.embed_hat, hnot, ↓reduceIte] at hpt
  change (0 : ℂ) = xAxisHat (N + 1) (xAxisMode (N + 1)) 1 at hpt
  simp [xAxisHat] at hpt

private theorem cubeFreqSq_xAxis1 : cubeFreqSq (2 * Real.pi) (xAxisMode 1) = 1 := by
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [cubeFreqSq_eq, Fin.sum_univ_three]
  have h0 : cubeFreq (2 * Real.pi) (xAxisMode 1) 0 = 1 := by
    simp [cubeFreq_eq, xAxisMode]
  have h1 : cubeFreq (2 * Real.pi) (xAxisMode 1) 1 = 0 := by
    simp [cubeFreq_eq, xAxisMode]
  have h2 : cubeFreq (2 * Real.pi) (xAxisMode 1) 2 = 0 := by
    simp [cubeFreq_eq, xAxisMode]
  rw [h0, h1, h2]
  norm_num

private theorem normSobolevSq_xAxis1 (s : ℝ) :
    normSobolevSq (2 * Real.pi) s (xAxisVelField (2 * Real.pi) 1 one_ne_zero s) =
      (2 * Real.pi) ^ 3 * 2 := by
  rw [normSobolevSq_def]
  have hsum : (∑' k : TauCeti.PDE.Mode3,
      cubeFreqSq (2 * Real.pi) k ^ s *
        modeVecNormSq ((xAxisVelField (2 * Real.pi) 1 one_ne_zero s).hat k)) =
      ∑ k ∈ ({xAxisMode 1, -xAxisMode 1} : Finset TauCeti.PDE.Mode3),
        cubeFreqSq (2 * Real.pi) k ^ s *
          modeVecNormSq ((xAxisVelField (2 * Real.pi) 1 one_ne_zero s).hat k) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    change cubeFreqSq (2 * Real.pi) k ^ s * modeVecNormSq (xAxisHat 1 k) = 0
    rw [xAxisHat_eq_zero hk, mul_zero]
  rw [hsum, Finset.sum_pair (xAxisMode_ne_neg one_ne_zero)]
  change (2 * Real.pi) ^ 3 *
    (cubeFreqSq (2 * Real.pi) (xAxisMode 1) ^ s * modeVecNormSq (xAxisHat 1 (xAxisMode 1)) +
     cubeFreqSq (2 * Real.pi) (-xAxisMode 1) ^ s *
       modeVecNormSq (xAxisHat 1 (-xAxisMode 1))) = _
  rw [cubeFreqSq_neg, cubeFreqSq_xAxis1]
  have hm1 : modeVecNormSq (xAxisHat 1 (xAxisMode 1)) = 1 := by
    simp [modeVecNormSq_def, xAxisHat, Fin.sum_univ_three]
  have hm2 : modeVecNormSq (xAxisHat 1 (-xAxisMode 1)) = 1 := by
    simp [modeVecNormSq_def, xAxisHat, Fin.sum_univ_three]
  rw [hm1, hm2]
  norm_num

private theorem innerH_xAxis1_smul (a b : ℝ) :
    innerH (2 * Real.pi)
      (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero 0)
      (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero 0) =
      a * b * ((2 * Real.pi) ^ 3 * 2) := by
  rw [innerH_def, innerSobolev_smul_left, innerSobolev_comm, innerSobolev_smul_left,
    innerSobolev_self, normSobolevSq_xAxis1]
  ring

private theorem stokesOp_xAxis1_smul (a : ℝ) :
    stokesOp (2 * Real.pi) (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero 2) =
      a • xAxisVelField (2 * Real.pi) 1 one_ne_zero 0 := by
  ext k j
  simp only [stokesOp_hat, VVelField.smul_hat]
  change (cubeFreqSq (2 * Real.pi) k : ℂ) * ((a : ℂ) * xAxisHat 1 k j) =
    (a : ℂ) * xAxisHat 1 k j
  by_cases hk : k = xAxisMode 1 ∨ k = -xAxisMode 1
  · have hcf : cubeFreqSq (2 * Real.pi) k = 1 := by
      rcases hk with rfl | rfl
      · exact cubeFreqSq_xAxis1
      · rw [cubeFreqSq_neg, cubeFreqSq_xAxis1]
    rw [hcf]; simp
  · have hx0 : xAxisHat 1 k j = 0 := by simp [xAxisHat, hk]
    rw [hx0, mul_zero, mul_zero]

private theorem bilinearBModes_xAxis1_smul (a b s₁ s₂ : ℝ) :
    bilinearBModes (2 * Real.pi)
      (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat
      (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat = 0 := by
  have hconv : convectModes (2 * Real.pi)
      (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat
      (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat = 0 := by
    ext k j
    simp only [convectModes_def, TauCeti.PDE.fourierConv_def, VVelField.smul_hat, Pi.zero_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hz : ∀ m : TauCeti.PDE.Mode3,
        (a : ℂ) * (xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat m l *
          (Complex.I * (cubeFreq (2 * Real.pi) (k - m) l : ℂ) *
            ((b : ℂ) * (xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat (k - m) j)) = 0 := by
      intro m
      by_cases hl : l = 1
      · subst hl
        by_cases hm : k - m = xAxisMode 1 ∨ k - m = -xAxisMode 1
        · have hcf : cubeFreq (2 * Real.pi) (k - m) 1 = 0 := by
            rcases hm with h | h <;> simp [h, cubeFreq_eq, xAxisMode]
          rw [hcf]; simp
        · have hx : xAxisHat 1 (k - m) j = 0 := by simp [xAxisHat, hm]
          change ((a : ℂ) * xAxisHat 1 m 1) *
            (Complex.I * (cubeFreq (2 * Real.pi) (k - m) 1 : ℂ) *
              ((b : ℂ) * xAxisHat 1 (k - m) j)) = 0
          rw [hx]; simp
      · have hx : xAxisHat 1 m l = 0 := by simp [xAxisHat, hl]
        change ((a : ℂ) * xAxisHat 1 m l) * _ = 0
        rw [hx]; simp
    simp_rw [hz, tsum_zero]
  rw [bilinearBModes_def, hconv, lerayProjModes_zero_seq]

private theorem bilinearBTildeModes_xAxis1_smul (a b s₁ s₂ : ℝ) :
    bilinearBTildeModes (2 * Real.pi)
      (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat
      (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat = 0 := by
  have hcurl01 : ∀ m, ∀ c : Fin 3, c = 0 ∨ c = 1 →
      curlModes (2 * Real.pi) (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat m c = 0 := by
    intro m c hc
    have hx0 : xAxisHat 1 m 0 = 0 := by simp [xAxisHat]
    have hx2 : xAxisHat 1 m 2 = 0 := by simp [xAxisHat]
    have hf12 : (m = xAxisMode 1 ∨ m = -xAxisMode 1) →
        cubeFreq (2 * Real.pi) m 1 = 0 ∧ cubeFreq (2 * Real.pi) m 2 = 0 := fun hm ↦ by
      rcases hm with rfl | rfl <;> simp [cubeFreq_eq, xAxisMode]
    rcases hc with rfl | rfl
    · simp only [curlModes_def, VVelField.smul_hat]
      by_cases hm : m = xAxisMode 1 ∨ m = -xAxisMode 1
      · obtain ⟨hf1, hf2⟩ := hf12 hm
        change Complex.I * ((cubeFreq (2 * Real.pi) m 1 : ℂ) * ((b : ℂ) * xAxisHat 1 m 2) -
          (cubeFreq (2 * Real.pi) m 2 : ℂ) * ((b : ℂ) * xAxisHat 1 m 1)) = 0
        rw [hf1, hf2]; simp
      · have hx1 : xAxisHat 1 m 1 = 0 := by simp [xAxisHat, hm]
        change Complex.I * ((cubeFreq (2 * Real.pi) m 1 : ℂ) * ((b : ℂ) * xAxisHat 1 m 2) -
          (cubeFreq (2 * Real.pi) m 2 : ℂ) * ((b : ℂ) * xAxisHat 1 m 1)) = 0
        rw [hx1, hx2]; simp
    · simp only [curlModes_def, VVelField.smul_hat]
      change Complex.I * ((cubeFreq (2 * Real.pi) m 2 : ℂ) * ((b : ℂ) * xAxisHat 1 m 0) -
        (cubeFreq (2 * Real.pi) m 0 : ℂ) * ((b : ℂ) * xAxisHat 1 m 2)) = 0
      rw [hx0, hx2]; simp
  have hrot12 : ∀ k, ∀ j : Fin 3, j = 1 ∨ j = 2 →
      rotConvModes (2 * Real.pi)
        (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat
        (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat k j = 0 := by
    intro k j hj
    have hx0 : ∀ m, (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat m 0 = 0 := fun m ↦ by
      change (a : ℂ) * xAxisHat 1 m 0 = 0; simp [xAxisHat]
    have hx2 : ∀ m, (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat m 2 = 0 := fun m ↦ by
      change (a : ℂ) * xAxisHat 1 m 2 = 0; simp [xAxisHat]
    rcases hj with rfl | rfl
    · simp [rotConvModes_def, TauCeti.PDE.fourierConv_def, hx0, hx2]
    · simp [rotConvModes_def, TauCeti.PDE.fourierConv_def, hx0, hcurl01 _ 0 (Or.inl rfl)]
  have hrot0 : ∀ k, k 1 ≠ 0 ∨ k 2 ≠ 0 →
      rotConvModes (2 * Real.pi)
        (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat
        (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat k 0 = 0 := by
    intro k hk
    simp only [rotConvModes_def, TauCeti.PDE.fourierConv_def, VVelField.smul_hat]
    have h2 : ∀ m : TauCeti.PDE.Mode3,
        (a : ℂ) * (xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat m 2 *
          curlModes (2 * Real.pi)
            (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat (k - m) 1 = 0 := by
      intro m
      change (a : ℂ) * xAxisHat 1 m 2 * _ = 0
      simp [xAxisHat]
    simp_rw [h2, tsum_zero, sub_zero, neg_eq_zero]
    have hz : ∀ m : TauCeti.PDE.Mode3,
        (a : ℂ) * (xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat m 1 *
          curlModes (2 * Real.pi)
            (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat (k - m) 2 = 0 := by
      intro m
      by_cases hm : m = xAxisMode 1 ∨ m = -xAxisMode 1
      · by_cases hkm : k - m = xAxisMode 1 ∨ k - m = -xAxisMode 1
        · exfalso
          have hm12 : m 1 = 0 ∧ m 2 = 0 := by rcases hm with rfl | rfl <;> simp [xAxisMode]
          have hkm12 : (k - m) 1 = 0 ∧ (k - m) 2 = 0 := by
            rcases hkm with h | h <;> rw [h] <;> simp [xAxisMode]
          rcases hk with h | h
          · exact h (by have := hkm12.1; rw [Pi.sub_apply, hm12.1, sub_zero] at this; exact this)
          · exact h (by have := hkm12.2; rw [Pi.sub_apply, hm12.2, sub_zero] at this; exact this)
        · have hc : curlModes (2 * Real.pi)
              (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat (k - m) 2 = 0 := by
            simp only [curlModes_def, VVelField.smul_hat]
            have h0 : xAxisHat 1 (k - m) 0 = 0 := by simp [xAxisHat]
            have h1 : xAxisHat 1 (k - m) 1 = 0 := by simp [xAxisHat, hkm]
            change Complex.I * ((cubeFreq (2 * Real.pi) (k - m) 0 : ℂ) *
                ((b : ℂ) * xAxisHat 1 (k - m) 1) -
              (cubeFreq (2 * Real.pi) (k - m) 1 : ℂ) *
                ((b : ℂ) * xAxisHat 1 (k - m) 0)) = 0
            rw [h0, h1]; simp
          rw [hc, mul_zero]
      · have hx1 : xAxisHat 1 m 1 = 0 := by simp [xAxisHat, hm]
        change (a : ℂ) * xAxisHat 1 m 1 * _ = 0
        rw [hx1, mul_zero, zero_mul]
    simp_rw [hz, tsum_zero]
  ext k j
  rw [bilinearBTildeModes_def]
  by_cases hk0 : k = 0
  · subst hk0; simp [lerayProjModes_zero]
  · simp only [lerayProjModes_def, hk0, ↓reduceIte, Pi.zero_apply]
    set F := rotConvModes (2 * Real.pi)
      (a • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₁).hat
      (b • xAxisVelField (2 * Real.pi) 1 one_ne_zero s₂).hat
    by_cases hk12 : k 1 = 0 ∧ k 2 = 0
    · have hk_x : k 0 ≠ 0 :=
        fun h0 ↦ hk0 (funext fun i ↦ by fin_cases i <;> simp [h0, hk12.1, hk12.2])
      have hk0C : ((k 0 : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hk_x)
      have hdot : ∑ l : Fin 3, F k l * (k l : ℂ) = F k 0 * (k 0 : ℂ) := by
        rw [Fin.sum_univ_three, hk12.1, hk12.2]; simp
      have hnorm : ((∑ l : Fin 3, (k l : ℝ) ^ 2 : ℝ) : ℂ) = (k 0 : ℂ) ^ 2 := by
        rw [Fin.sum_univ_three, hk12.1, hk12.2]; push_cast; ring
      rw [hdot, hnorm]
      fin_cases j
      · change F k 0 - ((F k 0 * (k 0 : ℂ)) / (k 0 : ℂ) ^ 2) * (k 0 : ℂ) = 0
        field_simp [hk0C]; ring
      · change F k 1 - ((F k 0 * (k 0 : ℂ)) / (k 0 : ℂ) ^ 2) * (k 1 : ℂ) = 0
        simp [hrot12 k 1 (Or.inl rfl), hk12.1]
      · change F k 2 - ((F k 0 * (k 0 : ℂ)) / (k 0 : ℂ) ^ 2) * (k 2 : ℂ) = 0
        simp [hrot12 k 2 (Or.inr rfl), hk12.2]
    · have hk_ne : k 1 ≠ 0 ∨ k 2 ≠ 0 := not_and_or.mp hk12
      have hF0 : F k 0 = 0 := hrot0 k hk_ne
      have hF1 : F k 1 = 0 := hrot12 k 1 (Or.inl rfl)
      have hF2 : F k 2 = 0 := hrot12 k 2 (Or.inr rfl)
      have hdot : ∑ l : Fin 3, F k l * (k l : ℂ) = 0 := by
        rw [Fin.sum_univ_three, hF0, hF1, hF2]; simp
      rw [hdot, zero_div, zero_mul, sub_zero]
      fin_cases j
      · exact hF0
      · exact hF1
      · exact hF2

private theorem spectralTrunc_xAxis1_smul {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    spectralTruncInterp hL N (c • xAxisVelField L 1 one_ne_zero 2) =
      c • xAxisVelField L 1 one_ne_zero 0 := by
  ext k j
  simp only [spectralTruncInterp_hat, VVelField.smul_hat]
  by_cases hk : k = xAxisMode 1 ∨ k = -xAxisMode 1
  · have hmem : |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧ |k 2| ≤ (N : ℤ) := by
      rcases hk with rfl | rfl <;> simp [xAxisMode] <;> omega
    simp only [hmem]
    rfl
  · have hx0 : xAxisHat 1 k j = 0 := by simp [xAxisHat, hk]
    change (if |k 0| ≤ (N : ℤ) ∧ |k 1| ≤ (N : ℤ) ∧ |k 2| ≤ (N : ℤ) then
      (c : ℂ) * xAxisHat 1 k j else 0) = (c : ℂ) * xAxisHat 1 k j
    rw [hx0, mul_zero]
    split_ifs <;> rfl

/-- Explicit nonzero steady reference solutions and exponentially decaying CDA solutions on
$[0, 2\pi]^3$ for arbitrary parameters $\nu, \alpha, \beta, \eta > 0$, amplitudes
$a_0, b_0 \in \mathbb{R}$, and spectral truncation interpolant $I_h = P_N$ ($N \ge 1$). -/
theorem singleMode_cda_witness {ν α β η a₀ b₀ : ℝ}
    (hν : 0 < ν) (hβ : 0 < β) (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N) :
    let L : ℝ := 2 * Real.pi
    let hL : 0 < L := by positivity
    let I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0 := spectralTruncInterp hL N
    ∃ (u₀ w₀ : VVelField L 2) (f₀ : VVelField L 0)
      (u wB wN : ℝ → VVelField L 2) (u_t wB_t wN_t : ℝ → VVelField L 0),
      let E := (2 * Real.pi) ^ 3 * 2
      normHSq L (u₀.embed hL zero_le_two) = a₀ ^ 2 * E ∧
      normVSq L (u₀.embed hL one_le_two) = a₀ ^ 2 * E ∧
      normHSq L f₀ = (ν * (1 + α ^ 2) * a₀) ^ 2 * E ∧
      (a₀ ≠ 0 → u₀ ≠ 0) ∧
      (a₀ ≠ 0 → f₀ ≠ 0) ∧
      (b₀ ≠ a₀ → w₀ ≠ u₀) ∧
      IsBardinaSol L ν α u₀ (fun _ ↦ f₀) u u_t ∧
      IsNSAlphaSol L ν α u₀ (fun _ ↦ f₀) u u_t ∧
      IsBardinaCDASol L ν β η I_h w₀ (fun _ ↦ f₀) u wB wB_t ∧
      IsNSAlphaCDASol L ν β η I_h w₀ (fun _ ↦ f₀) u wN wN_t := by
  have hL : (0 : ℝ) < 2 * Real.pi := by have := Real.pi_pos; positivity
  set L : ℝ := 2 * Real.pi
  set E : ℝ := (2 * Real.pi) ^ 3 * 2
  set e₂ : VVelField L 2 := xAxisVelField L 1 one_ne_zero 2
  set e₀ : VVelField L 0 := xAxisVelField L 1 one_ne_zero 0
  set u₀ : VVelField L 2 := a₀ • e₂
  set w₀ : VVelField L 2 := b₀ • e₂
  set f₀ : VVelField L 0 := (ν * (1 + α ^ 2) * a₀) • e₀
  set I_h : VVelField L 2 →ₗ[ℝ] VVelField L 0 := spectralTruncInterp hL N
  have hE_pos : 0 < E := by have := Real.pi_pos; positivity
  have h1β2 : 0 < 1 + β ^ 2 := by positivity
  have hrB_den : 0 < ν * (1 + β ^ 2) + η := by positivity
  set rB : ℝ := (ν * (1 + β ^ 2) + η) / (1 + β ^ 2)
  set φBInf : ℝ := ((ν * (1 + α ^ 2) + η) / (ν * (1 + β ^ 2) + η)) * a₀
  let φB : ℝ → ℝ := fun t ↦ φBInf + (b₀ - φBInf) * Real.exp (-rB * t)
  let φB' : ℝ → ℝ := fun t ↦ -rB * ((b₀ - φBInf) * Real.exp (-rB * t))
  have hrN_den : 0 < ν + η := by positivity
  set rN : ℝ := ν + η
  set φNInf : ℝ := ((ν * (1 + α ^ 2) + η * (1 + β ^ 2)) / ((ν + η) * (1 + β ^ 2))) * a₀
  let φN : ℝ → ℝ := fun t ↦ φNInf + (b₀ - φNInf) * Real.exp (-rN * t)
  let φN' : ℝ → ℝ := fun t ↦ -rN * ((b₀ - φNInf) * Real.exp (-rN * t))
  have hφB_deriv : ∀ t : ℝ, HasDerivAt φB (φB' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ -rB * s) (-rB) t := by
      simpa using (hasDerivAt_id t).const_mul (-rB)
    have hexp := (Real.hasDerivAt_exp (-rB * t)).comp t hlin
    have hmul : HasDerivAt (fun s ↦ (b₀ - φBInf) * Real.exp (-rB * s))
        ((b₀ - φBInf) * (Real.exp (-rB * t) * -rB)) t := hexp.const_mul (b₀ - φBInf)
    convert hmul.const_add φBInf using 1
    dsimp only [φB']; ring
  have hφN_deriv : ∀ t : ℝ, HasDerivAt φN (φN' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ -rN * s) (-rN) t := by
      simpa using (hasDerivAt_id t).const_mul (-rN)
    have hexp := (Real.hasDerivAt_exp (-rN * t)).comp t hlin
    have hmul : HasDerivAt (fun s ↦ (b₀ - φNInf) * Real.exp (-rN * s))
        ((b₀ - φNInf) * (Real.exp (-rN * t) * -rN)) t := hexp.const_mul (b₀ - φNInf)
    convert hmul.const_add φNInf using 1
    dsimp only [φN']; ring
  have hφB_cont : Continuous φB :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφB_deriv t).continuousAt
  have hφB'_cont : Continuous φB' := by dsimp only [φB']; fun_prop
  have hφN_cont : Continuous φN :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφN_deriv t).continuousAt
  have hφN'_cont : Continuous φN' := by dsimp only [φN']; fun_prop
  have hφB_ode : ∀ t : ℝ,
      (1 + β ^ 2) * φB' t + ν * (1 + β ^ 2) * φB t =
        ν * (1 + α ^ 2) * a₀ - η * (φB t - a₀) := fun t ↦ by
    dsimp only [φB, φB', rB, φBInf]
    field_simp [h1β2.ne', hrB_den.ne']; ring
  have hφN_ode : ∀ t : ℝ,
      (1 + β ^ 2) * φN' t + ν * (1 + β ^ 2) * φN t =
        ν * (1 + α ^ 2) * a₀ - η * (1 + β ^ 2) * (φN t - a₀) := fun t ↦ by
    dsimp only [φN, φN', rN, φNInf]
    field_simp [h1β2.ne', hrN_den.ne']; ring
  have hu_embed0 : ∀ c : ℝ, (c • e₂).embed hL zero_le_two = c • e₀ := fun _ ↦ by ext k j; rfl
  have hu_embed1 : ∀ c : ℝ,
      (c • e₂).embed hL one_le_two = c • xAxisVelField L 1 one_ne_zero 1 := fun _ ↦ by
    ext k j; rfl
  have hnormH_smul : ∀ c : ℝ, normHSq L ((c • e₂).embed hL zero_le_two) = c ^ 2 * E := fun c ↦ by
    rw [hu_embed0, normHSq_def, ← innerSobolev_self, innerSobolev_smul_left,
      innerSobolev_comm, innerSobolev_smul_left, innerSobolev_self, normSobolevSq_xAxis1]
    ring
  have hnormV_smul : ∀ c : ℝ, normVSq L ((c • e₂).embed hL one_le_two) = c ^ 2 * E := fun c ↦ by
    rw [hu_embed1, normVSq_def, ← innerSobolev_self, innerSobolev_smul_left,
      innerSobolev_comm, innerSobolev_smul_left, innerSobolev_self, normSobolevSq_xAxis1]
    ring
  have he2_ne : ∀ {c d : ℝ}, c ≠ d → c • e₂ ≠ d • e₂ := fun {c d} hcd heq ↦ by
    have hpt := congrArg (fun v : VVelField L 2 ↦ v.hat (xAxisMode 1) 1) heq
    simp only [VVelField.smul_hat, e₂, xAxisVelField, xAxisHat, true_or, and_self,
      ↓reduceIte, mul_one, Complex.ofReal_inj] at hpt
    exact hcd hpt
  have hleray_x1 : ∀ c : ℝ, ∀ k j, lerayProjModes (c • e₀).hat k j = (c • e₀).hat k j := by
    intro c k j
    exact lerayProjModes_of_div_free hL (c • e₀).zero_mean (c • e₀).div_free k j
  have hmode_deriv_smul : ∀ {ψ ψ' : ℝ → ℝ} (_hψ : ∀ t, HasDerivAt ψ (ψ' t) t),
      ∀ t ≥ 0, ∀ k j,
      HasDerivAt (fun s ↦ (ψ s • e₂).hat k j) ((ψ' t • e₀).hat k j) t := by
    intro ψ ψ' hψ t _ k j
    have heq : (fun s ↦ (ψ s • e₂).hat k j) = fun s ↦ (ψ s : ℂ) * xAxisHat 1 k j := by
      ext s; rfl
    rw [heq]
    have hc : HasDerivAt (fun s ↦ (ψ s : ℂ)) (ψ' t : ℂ) t := (hψ t).ofReal_comp
    exact hc.mul_const (xAxisHat 1 k j)
  have hcda_diff_deriv : ∀ {ψ ψ' : ℝ → ℝ} (hψ : ∀ t, HasDerivAt ψ (ψ' t) t),
      ∀ (hL' : 0 < L) {u_t' : ℝ → VVelField L 0},
        (∀ t ≥ 0, ∀ k j, HasDerivAt (fun _ : ℝ ↦ u₀.hat k j) ((u_t' t).hat k j) t) →
        ∀ t ≥ 0, HasDerivAt
          (fun s ↦ normHSq L ((ψ s • e₂ - u₀).embed hL' zero_le_two) +
            β ^ 2 * normVSq L ((ψ s • e₂ - u₀).embed hL' one_le_two))
          (2 * (innerH L (ψ' t • e₀ - u_t' t) ((ψ t • e₂ - u₀).embed hL' zero_le_two) +
            β ^ 2 * innerH L (ψ' t • e₀ - u_t' t) (stokesOp L (ψ t • e₂ - u₀)))) t := by
    intro ψ ψ' hψ hL' u_t' hu_deriv t ht
    have hut0 : u_t' t = 0 := by
      ext k j
      exact (hu_deriv t ht k j).unique (hasDerivAt_const t (u₀.hat k j))
    have hfun : (fun s ↦ normHSq L ((ψ s • e₂ - u₀).embed hL' zero_le_two) +
          β ^ 2 * normVSq L ((ψ s • e₂ - u₀).embed hL' one_le_two)) =
        fun s ↦ (1 + β ^ 2) * E * (ψ s - a₀) ^ 2 := by
      ext s
      have heqs : ψ s • e₂ - u₀ = (ψ s - a₀) • e₂ := by
        ext k j; simp [u₀, VVelField.sub_hat, VVelField.smul_hat]; ring
      have hemb0 : ((ψ s - a₀) • e₂).embed hL' zero_le_two =
          ((ψ s - a₀) • e₂).embed hL zero_le_two := by ext k j; rfl
      have hemb1 : ((ψ s - a₀) • e₂).embed hL' one_le_two =
          ((ψ s - a₀) • e₂).embed hL one_le_two := by ext k j; rfl
      rw [heqs, hemb0, hemb1, hnormH_smul, hnormV_smul]
      ring
    have hrhs : 2 * (innerH L (ψ' t • e₀ - u_t' t) ((ψ t • e₂ - u₀).embed hL' zero_le_two) +
          β ^ 2 * innerH L (ψ' t • e₀ - u_t' t) (stokesOp L (ψ t • e₂ - u₀))) =
        (1 + β ^ 2) * E * (2 * (ψ t - a₀) * ψ' t) := by
      have heqt : ψ t • e₂ - u₀ = (ψ t - a₀) • e₂ := by
        ext k j; simp [u₀, VVelField.sub_hat, VVelField.smul_hat]; ring
      have hemb0 : ((ψ t - a₀) • e₂).embed hL' zero_le_two = (ψ t - a₀) • e₀ := by ext k j; rfl
      rw [hut0, sub_zero, heqt, hemb0, stokesOp_xAxis1_smul, innerH_xAxis1_smul]
      ring
    rw [hfun, hrhs]
    convert (((hψ t).sub_const a₀).pow 2).const_mul ((1 + β ^ 2) * E) using 1
    ring
  have hcda_diff_deriv_int : ∀ {ψ ψ' : ℝ → ℝ}, Continuous ψ → Continuous ψ' →
      ∀ (hL' : 0 < L) {u_t' : ℝ → VVelField L 0},
        (∀ t ≥ 0, ∀ k j, HasDerivAt (fun _ : ℝ ↦ u₀.hat k j) ((u_t' t).hat k j) t) →
        ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        IntervalIntegrable (fun s ↦ 2 * (innerH L (ψ' s • e₀ - u_t' s)
            ((ψ s • e₂ - u₀).embed hL' zero_le_two) +
          β ^ 2 * innerH L (ψ' s • e₀ - u_t' s) (stokesOp L (ψ s • e₂ - u₀)))) volume a b := by
    intro ψ ψ' hψc hψ'c hL' u_t' hu_deriv a b ha hab
    have hcont : Continuous fun s ↦ 2 * (1 + β ^ 2) * E * (ψ s - a₀) * ψ' s := by fun_prop
    refine (intervalIntegrable_congr fun s hs ↦ ?_).mp (hcont.intervalIntegrable a b)
    have hs0 : 0 ≤ s := by
      rw [Set.uIoc_of_le hab] at hs
      exact ha.trans hs.1.le
    have hut0 : u_t' s = 0 := by
      ext k j
      exact (hu_deriv s hs0 k j).unique (hasDerivAt_const s (u₀.hat k j))
    have heqs : ψ s • e₂ - u₀ = (ψ s - a₀) • e₂ := by
      ext k j; simp [u₀, VVelField.sub_hat, VVelField.smul_hat]; ring
    have hemb0 : ((ψ s - a₀) • e₂).embed hL' zero_le_two = (ψ s - a₀) • e₀ := by ext k j; rfl
    rw [hut0, sub_zero, heqs, hemb0, stokesOp_xAxis1_smul, innerH_xAxis1_smul]
    ring
  refine ⟨u₀, w₀, f₀, fun _ ↦ u₀, fun t ↦ φB t • e₂, fun t ↦ φN t • e₂,
    fun _ ↦ 0, fun t ↦ φB' t • e₀, fun t ↦ φN' t • e₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hnormH_smul a₀
  · exact hnormV_smul a₀
  · rw [normHSq_def, ← innerSobolev_self, innerSobolev_smul_left, innerSobolev_comm,
      innerSobolev_smul_left, innerSobolev_self, normSobolevSq_xAxis1]
    ring
  · intro ha0; simpa [u₀] using he2_ne ha0
  · intro ha0 hfeq
    have hpt := congrArg (fun v : VVelField L 0 ↦ v.hat (xAxisMode 1) 1) hfeq
    simp only [f₀, VVelField.smul_hat, e₀, xAxisVelField, xAxisHat, true_or, and_self,
      ↓reduceIte, mul_one, VVelField.zero_hat, Complex.ofReal_eq_zero, mul_eq_zero] at hpt
    rcases hpt with hna | ha
    · have h1α : 0 < 1 + α ^ 2 := by positivity
      rcases hna with hν0 | hα0
      · exact hν.ne' hν0
      · exact h1α.ne' hα0
    · exact ha0 ha
  · intro hba; exact he2_ne hba
  · refine ⟨rfl, fun t _ k j ↦ hasDerivAt_const t (u₀.hat k j), fun hL' t _ ↦ ?_,
      fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ _ _ ↦ intervalIntegrable_const,
      fun _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ _ ↦ intervalIntegrable_const,
      fun t _ k j ↦ ?_⟩
    · simpa only [innerH_zero_left, mul_zero, add_zero] using
        hasDerivAt_const t (normHSq (2 * Real.pi) (u₀.embed hL' zero_le_two) +
          α ^ 2 * normVSq (2 * Real.pi) (u₀.embed hL' one_le_two))
    · have hB0 := congrFun (congrFun (bilinearBModes_xAxis1_smul a₀ a₀ 2 2) k) j
      simp only [Pi.zero_apply] at hB0
      change ((1 + α ^ 2 * cubeFreqSq (2 * Real.pi) k : ℝ) : ℂ) * (0 : VVelField L 0).hat k j +
        ((ν * cubeFreqSq (2 * Real.pi) k * (1 + α ^ 2 * cubeFreqSq (2 * Real.pi) k) : ℝ) : ℂ) *
          (a₀ • e₂).hat k j +
        bilinearBModes (2 * Real.pi) (a₀ • e₂).hat (a₀ • e₂).hat k j = f₀.hat k j
      rw [hB0, VVelField.zero_hat, mul_zero, zero_add, add_zero]
      by_cases hk : k = xAxisMode 1 ∨ k = -xAxisMode 1
      · have hcf : cubeFreqSq (2 * Real.pi) k = 1 := by
          rcases hk with rfl | rfl
          · exact cubeFreqSq_xAxis1
          · rw [cubeFreqSq_neg, cubeFreqSq_xAxis1]
        rw [hcf]
        simp only [mul_one, f₀, VVelField.smul_hat, e₂, e₀, xAxisVelField]
        push_cast; ring
      · have hx : xAxisHat 1 k j = 0 := by simp [xAxisHat, hk]
        simp [f₀, e₂, e₀, xAxisVelField, hx]
  · refine ⟨rfl, fun t _ k j ↦ hasDerivAt_const t (u₀.hat k j), fun hL' t _ ↦ ?_,
      fun _ _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ _ _ ↦ intervalIntegrable_const,
      fun _ _ _ _ ↦ intervalIntegrable_const, fun _ _ _ _ ↦ intervalIntegrable_const,
      fun hL' t _ k j ↦ ?_⟩
    · simpa only [innerH_zero_left, mul_zero, add_zero] using
        hasDerivAt_const t (normHSq (2 * Real.pi) (u₀.embed hL' zero_le_two) +
          α ^ 2 * normVSq (2 * Real.pi) (u₀.embed hL' one_le_two))
    · have hv : (u₀.embed hL' zero_le_two) + α ^ 2 • stokesOp L u₀ =
          (a₀ * (1 + α ^ 2)) • e₀ := by
        ext k' j'
        have hs := congrArg (fun v : VVelField L 0 ↦ v.hat k' j') (stokesOp_xAxis1_smul a₀)
        simp only [VVelField.add_hat, VVelField.embed_hat, VVelField.smul_hat] at hs ⊢
        rw [hs]; simp [u₀, e₂, e₀, xAxisVelField]; ring
      rw [hv]
      have hB0 := congrFun (congrFun
        (bilinearBTildeModes_xAxis1_smul a₀ (a₀ * (1 + α ^ 2)) 2 0) k) j
      simp only [Pi.zero_apply] at hB0
      change ((1 + α ^ 2 * cubeFreqSq (2 * Real.pi) k : ℝ) : ℂ) * (0 : VVelField L 0).hat k j +
        ((ν * cubeFreqSq (2 * Real.pi) k * (1 + α ^ 2 * cubeFreqSq (2 * Real.pi) k) : ℝ) : ℂ) *
          u₀.hat k j +
        bilinearBTildeModes (2 * Real.pi) (a₀ • e₂).hat ((a₀ * (1 + α ^ 2)) • e₀).hat k j =
        f₀.hat k j
      rw [hB0, VVelField.zero_hat, mul_zero, zero_add, add_zero]
      by_cases hk : k = xAxisMode 1 ∨ k = -xAxisMode 1
      · have hcf : cubeFreqSq (2 * Real.pi) k = 1 := by
          rcases hk with rfl | rfl
          · exact cubeFreqSq_xAxis1
          · rw [cubeFreqSq_neg, cubeFreqSq_xAxis1]
        rw [hcf]
        simp only [mul_one, u₀, f₀, VVelField.smul_hat, e₂, e₀, xAxisVelField]
        push_cast; ring
      · have hx : xAxisHat 1 k j = 0 := by simp [xAxisHat, hk]
        simp [u₀, f₀, e₂, e₀, xAxisVelField, hx]
  · refine ⟨by simp [φB, w₀], hmode_deriv_smul hφB_deriv, hcda_diff_deriv hφB_deriv,
      hcda_diff_deriv_int hφB_cont hφB'_cont, fun t _ k j ↦ ?_⟩
    have hB0 := congrFun (congrFun (bilinearBModes_xAxis1_smul (φB t) (φB t) 2 2) k) j
    simp only [Pi.zero_apply] at hB0
    rw [hB0, add_zero]
    have hIh_sub : I_h (φB t • e₂) - I_h u₀ = (φB t - a₀) • e₀ := by
      rw [← map_sub]
      have heq : φB t • e₂ - u₀ = (φB t - a₀) • e₂ := by
        ext k' j'; simp [u₀, VVelField.sub_hat, VVelField.smul_hat]; ring
      rw [heq]
      exact spectralTrunc_xAxis1_smul hL hN (φB t - a₀)
    rw [hIh_sub, hleray_x1 (φB t - a₀) k j]
    by_cases hk : k = xAxisMode 1 ∨ k = -xAxisMode 1
    · have hcf : cubeFreqSq (2 * Real.pi) k = 1 := by
        rcases hk with rfl | rfl
        · exact cubeFreqSq_xAxis1
        · rw [cubeFreqSq_neg, cubeFreqSq_xAxis1]
      have hode := congrArg (fun x : ℝ ↦ (x : ℂ) * xAxisHat 1 k j) (hφB_ode t)
      change ((1 + β ^ 2 * cubeFreqSq (2 * Real.pi) k : ℝ) : ℂ) * (φB' t • e₀).hat k j +
        ((ν * cubeFreqSq (2 * Real.pi) k * (1 + β ^ 2 * cubeFreqSq (2 * Real.pi) k) : ℝ) : ℂ) *
          (φB t • e₂).hat k j =
        f₀.hat k j - (η : ℂ) * ((φB t - a₀) • e₀).hat k j
      rw [hcf]
      simp only [VVelField.smul_hat, f₀, e₂, e₀, xAxisVelField] at hode ⊢
      push_cast at hode ⊢
      linear_combination hode
    · have hx : xAxisHat 1 k j = 0 := by simp [xAxisHat, hk]
      simp [f₀, e₂, e₀, xAxisVelField, hx]
  · refine ⟨by simp [φN, w₀], hmode_deriv_smul hφN_deriv, hcda_diff_deriv hφN_deriv,
      hcda_diff_deriv_int hφN_cont hφN'_cont, fun hL' t _ k j ↦ ?_⟩
    have hz : ((φN t • e₂).embed hL' zero_le_two) + β ^ 2 • stokesOp L (φN t • e₂) =
        (φN t * (1 + β ^ 2)) • e₀ := by
      ext k' j'
      have hs := congrArg (fun v : VVelField L 0 ↦ v.hat k' j') (stokesOp_xAxis1_smul (φN t))
      simp only [VVelField.add_hat, VVelField.embed_hat, VVelField.smul_hat] at hs ⊢
      rw [hs]; simp [e₂, e₀, xAxisVelField]; ring
    rw [hz]
    have hB0 := congrFun (congrFun
      (bilinearBTildeModes_xAxis1_smul (φN t) (φN t * (1 + β ^ 2)) 2 0) k) j
    simp only [Pi.zero_apply] at hB0
    rw [hB0, add_zero]
    have hIh_sub : I_h (φN t • e₂) - I_h u₀ = (φN t - a₀) • e₀ := by
      rw [← map_sub]
      have heq : φN t • e₂ - u₀ = (φN t - a₀) • e₂ := by
        ext k' j'; simp [u₀, VVelField.sub_hat, VVelField.smul_hat]; ring
      rw [heq]
      exact spectralTrunc_xAxis1_smul hL hN (φN t - a₀)
    rw [hIh_sub, hleray_x1 (φN t - a₀) k j]
    by_cases hk : k = xAxisMode 1 ∨ k = -xAxisMode 1
    · have hcf : cubeFreqSq (2 * Real.pi) k = 1 := by
        rcases hk with rfl | rfl
        · exact cubeFreqSq_xAxis1
        · rw [cubeFreqSq_neg, cubeFreqSq_xAxis1]
      have hode := congrArg (fun x : ℝ ↦ (x : ℂ) * xAxisHat 1 k j) (hφN_ode t)
      change ((1 + β ^ 2 * cubeFreqSq (2 * Real.pi) k : ℝ) : ℂ) * (φN' t • e₀).hat k j +
        ((ν * cubeFreqSq (2 * Real.pi) k * (1 + β ^ 2 * cubeFreqSq (2 * Real.pi) k) : ℝ) : ℂ) *
          (φN t • e₂).hat k j =
        f₀.hat k j - ((η * (1 + β ^ 2 * cubeFreqSq (2 * Real.pi) k) : ℝ) : ℂ) *
          ((φN t - a₀) • e₀).hat k j
      rw [hcf]
      simp only [VVelField.smul_hat, f₀, e₂, e₀, xAxisVelField] at hode ⊢
      push_cast at hode ⊢
      linear_combination hode
    · have hx : xAxisHat 1 k j = 0 := by simp [xAxisHat, hk]
      simp [f₀, e₂, e₀, xAxisVelField, hx]

end Papers.arxiv_2409_03042
