module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20115.Defs
public import Papers.arxiv_2405_20115.MultipartiteIC
public import Papers.arxiv_2405_20115.Protocols
public import Papers.arxiv_2405_20115.MonogamyAndSecurity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Slice Reduction Analysis, Symmetries, and Compiled-Source Counterexamples

Formalization of the valid depolarization and output-flip symmetry steps of the tripartite slice
reduction together with explicit real-carrier counterexamples to the flawed intermediate steps in
the supplementary slice proof, off-slice counterexamples to Lemma 1, Result 1, and Result 2 under
`PerSenderProtocolIC`, and the counterexample to the sufficiency of the summed tripartite
information causality inequality Eq. (11) at Tsirelson's bound.

## Main declarations

- `flipOutputs3`, `isTripartiteCorr_flipOutputs3`, `isNoSignaling3_flipOutputs3`,
  `chshAB_flipOutputs3`, `chshBE_flipOutputs3`, `flipOutputs3_isotropicBox3`,
  `flipOutputs3_extraBox3`, `flipOutputs3_slice3D`, `flipOutputs3_symmetrize_eq_isotropicBox3`.
- `losrDepolarizeAB`, `isTripartiteCorr_losrDepolarizeAB`,
  `isNoSignaling3_losrDepolarizeAB`, `marginalAB_losrDepolarizeAB`,
  `chshAB_losrDepolarizeAB`, `losrDepolarizeAB_destroys_chshBE`.
- `extraBox3_marginals_and_symmetry`, `extraBox3_eq_local_mixture`,
  `slice3D_generators_linearIndependent`, `extraBox3_beats_whiteNoise_counterexample`.
- `offSlice_lemma1_and_result1_counterexample`, `offSlice_result2_counterexample`.
- `summed_tripartiteIC_holds_on_tsirelson_slice`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`), proved under standard Lean
axioms:
- `\label{lemma:optSlice}` and Supplementary Material `\label{ap:lemma1}`–`\label{desiredForm}`:
  `flipOutputs3`, `flipOutputs3_symmetrize_eq_isotropicBox3`, `losrDepolarizeAB`,
  `marginalAB_losrDepolarizeAB`, `losrDepolarizeAB_destroys_chshBE`,
  `extraBox3_marginals_and_symmetry`, `extraBox3_eq_local_mixture`,
  `slice3D_generators_linearIndependent`, `extraBox3_beats_whiteNoise_counterexample`,
  `offSlice_lemma1_and_result1_counterexample`, `offSlice_result2_counterexample`.
- `\label{eq:tripartite_IC}`, Result 1, and Result 2:
  `summed_tripartiteIC_holds_on_tsirelson_slice`.
-/

public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### Private polynomial and rational bounds on `fPhi` -/

section PrivateFPhiBounds

private lemma log_two_pos_slice : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have hexp := Real.sum_le_exp_of_nonneg (x := (7 : ℝ) / 10) (by norm_num) 4
  have hsum : (2 : ℝ) < ∑ i ∈ Finset.range 4, ((7 : ℝ) / 10) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (hsum.trans_le hexp)

private lemma two_thirds_lt_log_two : 2 / 3 < Real.log 2 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he1_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have he2 : Real.exp 2 < 8 := by
    have hadd : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
    nlinarith
  have helog : Real.exp (3 * Real.log 2) = 8 := by
    rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    norm_num
  have hlt : 2 < 3 * Real.log 2 := Real.exp_lt_exp.mp (by linarith)
  linarith

private lemma nine_thirteenths_lt_log_two : 9 / 13 < Real.log 2 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he9 : Real.exp 9 < 8192 := by
    rw [show (9 : ℝ) = (9 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)).trans (by norm_num)
  have helog : Real.exp (13 * Real.log 2) = 8192 := by
    rw [show (13 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (13 : ℕ)) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    norm_num
  have hlt : 9 < 13 * Real.log 2 := Real.exp_lt_exp.mp (by linarith)
  linarith

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hfg : ∀ u, f u = g u) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  rwa [← heq, ← hd]

private lemma nonneg_of_second_deriv_nonneg {F F' F'' : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF'0 : F' 0 = 0)
    (hF : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt F' (F'' x) x)
    (hF'' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ F'' x)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : 0 ≤ F t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [hF0]
  · have hmonoF' : MonotoneOn F' (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx ↦ (hF' x ⟨hx.1, hx.2.trans_lt ht1⟩).continuousAt.continuousWithinAt) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hF' x ⟨hx.1.le, hx.2.trans ht1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hF' x ⟨hx.1.le, hx.2.trans ht1⟩).deriv]
        exact hF'' x ⟨hx.1, hx.2.trans ht1⟩
    have hF'_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) t, 0 ≤ F' x := fun x hx ↦ by
      have h := hmonoF' ⟨le_rfl, ht0⟩ hx hx.1
      rwa [hF'0] at h
    have hmonoF : MonotoneOn F (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun x hx ↦ (hF x ⟨hx.1, hx.2.trans_lt ht1⟩).continuousAt.continuousWithinAt) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hF x ⟨hx.1.le, hx.2.trans ht1⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hF x ⟨hx.1.le, hx.2.trans ht1⟩).deriv]
        exact hF'_nonneg x ⟨hx.1.le, hx.2.le⟩
    have h := hmonoF ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rwa [hF0] at h

private lemma hasDerivAt_one_add (x : ℝ) : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x :=
  hasDerivAt_of_eq ((hasDerivAt_id x).const_add (1 : ℝ)) (fun _ ↦ rfl) rfl

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
  hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) (fun _ ↦ rfl) (by ring)

private lemma hasDerivAt_fPhi {x : ℝ} (hx : |x| < 1) :
    HasDerivAt fPhi (Real.log (1 + x) - Real.log (1 - x)) x := by
  have hx1 : 0 < 1 + x := by linarith [abs_lt.mp hx]
  have hx2 : 0 < 1 - x := by linarith [abs_lt.mp hx]
  have hd1 := hasDerivAt_one_add x
  have hd2 := hasDerivAt_one_sub x
  have hterm1 : HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u)) (Real.log (1 + x) + 1) x :=
    hasDerivAt_of_eq (hd1.mul (hd1.log hx1.ne')) (fun _ ↦ rfl) (by field_simp [hx1.ne'])
  have hterm2 : HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u))
      (-Real.log (1 - x) - 1) x :=
    hasDerivAt_of_eq (hd2.mul (hd2.log hx2.ne')) (fun _ ↦ rfl) (by field_simp [hx2.ne']; ring)
  exact hasDerivAt_of_eq (hterm1.add hterm2) (fun u ↦ (fPhi_def u).symm) (by ring)

private lemma hasDerivAt_log_ratio {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun u : ℝ ↦ Real.log (1 + u) - Real.log (1 - u)) (2 / (1 - x ^ 2)) x := by
  have hx1 : 0 < 1 + x := by linarith [abs_lt.mp hx]
  have hx2 : 0 < 1 - x := by linarith [abs_lt.mp hx]
  have hd1 := hasDerivAt_one_add x
  have hd2 := hasDerivAt_one_sub x
  refine hasDerivAt_of_eq ((hd1.log hx1.ne').sub (hd2.log hx2.ne')) (fun _ ↦ rfl) ?_
  have hprod : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
  rw [hprod]
  field_simp [hx1.ne', hx2.ne']; ring

private lemma continuous_fPhi : Continuous fPhi := by
  have heq : fPhi = fun u ↦ -Real.negMulLog (1 + u) - Real.negMulLog (1 - u) := by
    ext u; rw [fPhi_def, Real.negMulLog_def]; ring
  rw [heq]
  exact (Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).neg.sub
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

private lemma fPhi_lower_quartic_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 + t ^ 4 / 6 ≤ fPhi t := by
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · rw [fPhi_one]
    linarith [two_thirds_lt_log_two]
  · let F : ℝ → ℝ := fun x ↦ fPhi x - (x ^ 2 + x ^ 4 / 6)
    let F' : ℝ → ℝ := fun x ↦ (Real.log (1 + x) - Real.log (1 - x)) - (2 * x + 2 / 3 * x ^ 3)
    let F'' : ℝ → ℝ := fun x ↦ 2 * x ^ 4 / (1 - x ^ 2)
    suffices 0 ≤ F t by dsimp [F] at this; linarith
    refine nonneg_of_second_deriv_nonneg (F := F) (F' := F') (F'' := F'')
      (by simp [F]) (by simp [F']) ?_ ?_ ?_ ht0 hlt
    · intro x hx
      have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      have hp1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x :=
        hasDerivAt_of_eq (hasDerivAt_pow 2 x) (fun _ ↦ rfl) (by ring)
      have hp2 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 6) (2 / 3 * x ^ 3) x :=
        hasDerivAt_of_eq ((hasDerivAt_pow 4 x).div_const (6 : ℝ)) (fun _ ↦ rfl) (by ring)
      exact hasDerivAt_of_eq ((hasDerivAt_fPhi habs).sub (hp1.add hp2)) (fun _ ↦ rfl) rfl
    · intro x hx
      have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
      have hx_sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hp1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 x :=
        hasDerivAt_of_eq ((hasDerivAt_id x).const_mul (2 : ℝ)) (fun _ ↦ rfl) (by ring)
      have hp2 : HasDerivAt (fun u : ℝ ↦ 2 / 3 * u ^ 3) (2 * x ^ 2) x :=
        hasDerivAt_of_eq ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ)) (fun _ ↦ rfl) (by ring)
      refine hasDerivAt_of_eq ((hasDerivAt_log_ratio habs).sub (hp1.add hp2)) (fun _ ↦ rfl) ?_
      dsimp [F'']; field_simp [hx_sq]; ring
    · intro x hx
      have hpos : 0 ≤ 2 * x ^ 4 := by
        have := hx.1
        positivity
      exact div_nonneg hpos (by nlinarith [hx.1, hx.2])

private lemma fPhi_lower_quartic {t : ℝ} (ht : |t| ≤ 1) :
    t ^ 2 + t ^ 4 / 6 ≤ fPhi t := by
  rcases le_total 0 t with ht0 | ht0
  · exact fPhi_lower_quartic_nonneg ht0 ((abs_le.mp ht).2)
  · have h := fPhi_lower_quartic_nonneg (neg_nonneg.mpr ht0) (by linarith [(abs_le.mp ht).1])
    rw [fPhi_neg] at h
    linarith [show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring]

private lemma fPhi_upper_rational_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    fPhi t ≤ t ^ 2 + t ^ 4 / (6 * (1 - t ^ 2)) := by
  let F : ℝ → ℝ := fun x ↦ 5 / 6 * x ^ 2 - 1 / 6 + 1 / 6 * (1 - x ^ 2)⁻¹ - fPhi x
  let F' : ℝ → ℝ := fun x ↦
    5 / 3 * x + x / (3 * (1 - x ^ 2) ^ 2) - (Real.log (1 + x) - Real.log (1 - x))
  let F'' : ℝ → ℝ := fun x ↦ x ^ 4 * (9 - 5 * x ^ 2) / (3 * (1 - x ^ 2) ^ 3)
  have ht_sq : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hF_eq : F t = t ^ 2 + t ^ 4 / (6 * (1 - t ^ 2)) - fPhi t := by
    dsimp [F]; field_simp [ht_sq]; ring
  suffices 0 ≤ F t by linarith
  refine nonneg_of_second_deriv_nonneg (F := F) (F' := F') (F'' := F'')
    (by simp [F]) (by simp [F']) ?_ ?_ ?_ ht0 ht1
  · intro x hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx_sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd_omx2 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * x) x :=
      hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)) (fun _ ↦ rfl)
        (by ring)
    have hd_inv : HasDerivAt (fun u : ℝ ↦ 1 / 6 * (1 - u ^ 2)⁻¹)
        (x / (3 * (1 - x ^ 2) ^ 2)) x :=
      hasDerivAt_of_eq ((hd_omx2.inv hx_sq).const_mul (1 / 6 : ℝ)) (fun _ ↦ rfl)
        (by field_simp [hx_sq]; ring)
    have hd_quad : HasDerivAt (fun u : ℝ ↦ 5 / 6 * u ^ 2 - 1 / 6) (5 / 3 * x) x :=
      hasDerivAt_of_eq (((hasDerivAt_pow 2 x).const_mul (5 / 6 : ℝ)).sub_const (1 / 6 : ℝ))
        (fun _ ↦ rfl) (by ring)
    exact hasDerivAt_of_eq ((hd_quad.add hd_inv).sub (hasDerivAt_fPhi habs)) (fun _ ↦ rfl) rfl
  · intro x hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx_sq : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have hd_lin : HasDerivAt (fun u : ℝ ↦ 5 / 3 * u) (5 / 3) x :=
      hasDerivAt_of_eq ((hasDerivAt_id x).const_mul (5 / 3 : ℝ)) (fun _ ↦ rfl) (by ring)
    have hd_den : HasDerivAt (fun u : ℝ ↦ 3 * (1 - u ^ 2) ^ 2) (-12 * x * (1 - x ^ 2)) x := by
      have hd_in : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * x) x :=
        hasDerivAt_of_eq ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)) (fun _ ↦ rfl)
          (by ring)
      exact hasDerivAt_of_eq ((hd_in.pow 2).const_mul (3 : ℝ)) (fun _ ↦ rfl) (by ring)
    have hden_ne : (3 : ℝ) * (1 - x ^ 2) ^ 2 ≠ 0 := by positivity
    have hd_frac : HasDerivAt (fun u : ℝ ↦ u / (3 * (1 - u ^ 2) ^ 2))
        ((1 + 3 * x ^ 2) / (3 * (1 - x ^ 2) ^ 3)) x :=
      hasDerivAt_of_eq ((hasDerivAt_id x).div hd_den hden_ne) (fun _ ↦ rfl)
        (by dsimp; field_simp [hx_sq]; ring)
    refine hasDerivAt_of_eq ((hd_lin.add hd_frac).sub (hasDerivAt_log_ratio habs)) (fun _ ↦ rfl) ?_
    dsimp [F'']; field_simp [hx_sq]; ring
  · intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 ≤ 9 - 5 * x ^ 2 := by nlinarith [hx.1, hx.2]
    exact div_nonneg (mul_nonneg (by positivity) h2) (by positivity)

private lemma fPhi_upper_rational {t : ℝ} (ht : |t| < 1) :
    fPhi t ≤ t ^ 2 + t ^ 4 / (6 * (1 - t ^ 2)) := by
  rcases le_total 0 t with ht0 | ht0
  · exact fPhi_upper_rational_nonneg ht0 (abs_lt.mp ht).2
  · have h := fPhi_upper_rational_nonneg (neg_nonneg.mpr ht0) (by linarith [(abs_lt.mp ht).1])
    rw [fPhi_neg, show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring] at h
    exact h

private lemma fPhi_sextic_aux_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ t * (Real.log (1 + t) - Real.log (1 - t)) - 6 * fPhi t + 4 * t ^ 2 + 1 / 3 * t ^ 4 := by
  let K : ℝ → ℝ := fun x ↦
    x * (Real.log (1 + x) - Real.log (1 - x)) - 6 * fPhi x + 4 * x ^ 2 + 1 / 3 * x ^ 4
  let K' : ℝ → ℝ := fun x ↦
    -5 * (Real.log (1 + x) - Real.log (1 - x)) + (1 - x)⁻¹ - (1 + x)⁻¹ + 8 * x + 4 / 3 * x ^ 3
  let K'' : ℝ → ℝ := fun x ↦ 4 * x ^ 6 / (1 - x ^ 2) ^ 2
  change 0 ≤ K t
  refine nonneg_of_second_deriv_nonneg (F := K) (F' := K') (F'' := K'')
    (by simp [K]) (by simp [K']) ?_ ?_ ?_ ht0 ht1
  · intro x hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have hd_prod := (hasDerivAt_id x).mul (hasDerivAt_log_ratio habs)
    have hd_fPhi := (hasDerivAt_fPhi habs).const_mul (6 : ℝ)
    have hd_p1 : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 2) (8 * x) x :=
      hasDerivAt_of_eq ((hasDerivAt_pow 2 x).const_mul (4 : ℝ)) (fun _ ↦ rfl) (by ring)
    have hd_p2 : HasDerivAt (fun u : ℝ ↦ 1 / 3 * u ^ 4) (4 / 3 * x ^ 3) x :=
      hasDerivAt_of_eq ((hasDerivAt_pow 4 x).const_mul (1 / 3 : ℝ)) (fun _ ↦ rfl) (by ring)
    refine hasDerivAt_of_eq (((hd_prod.sub hd_fPhi).add hd_p1).add hd_p2) (fun _ ↦ rfl) ?_
    dsimp [K']
    have hprod : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [hprod]; field_simp [hx1.ne', hx2.ne']; ring
  · intro x hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 0 < 1 - x := by linarith [hx.2]
    have hd1 := hasDerivAt_one_add x
    have hd2 := hasDerivAt_one_sub x
    have hd_log := (hasDerivAt_log_ratio habs).const_mul (-5 : ℝ)
    have hd_inv2 : HasDerivAt (fun u : ℝ ↦ (1 - u)⁻¹) (((1 - x) ^ 2)⁻¹) x :=
      hasDerivAt_of_eq (hd2.inv hx2.ne') (fun _ ↦ rfl) (by ring)
    have hd_inv1 : HasDerivAt (fun u : ℝ ↦ (1 + u)⁻¹) (-((1 + x) ^ 2)⁻¹) x :=
      hasDerivAt_of_eq (hd1.inv hx1.ne') (fun _ ↦ rfl) (by ring)
    have hd_p1 : HasDerivAt (fun u : ℝ ↦ 8 * u) 8 x :=
      hasDerivAt_of_eq ((hasDerivAt_id x).const_mul (8 : ℝ)) (fun _ ↦ rfl) (by ring)
    have hd_p2 : HasDerivAt (fun u : ℝ ↦ 4 / 3 * u ^ 3) (4 * x ^ 2) x :=
      hasDerivAt_of_eq ((hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)) (fun _ ↦ rfl) (by ring)
    refine hasDerivAt_of_eq ((((hd_log.add hd_inv2).sub hd_inv1).add hd_p1).add hd_p2)
      (fun _ ↦ rfl) ?_
    dsimp [K'']
    have hprod : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [hprod]; field_simp [hx1.ne', hx2.ne']; ring
  · intro x hx
    have hx0 : 0 < x := hx.1
    exact div_nonneg (by positivity) (sq_nonneg _)

private lemma fPhi_upper_sextic_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    fPhi t ≤ t ^ 2 + t ^ 4 / 6 + (7 / 30) * t ^ 6 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
    · rw [fPhi_one]
      linarith [log_two_lt_seven_tenths]
    · let q : ℝ → ℝ := fun u ↦ (fPhi u - u ^ 2 - u ^ 4 / 6) / u ^ 6
      have hcont : ContinuousOn q (Set.Icc t 1) := by
        refine ContinuousOn.div ?_ (continuousOn_pow 6) fun u hu ↦
          pow_ne_zero 6 (ht_pos.trans_le hu.1).ne'
        exact ((continuous_fPhi.continuousOn.sub (continuousOn_pow 2)).sub
          ((continuousOn_pow 4).div_const 6))
      have hder_at : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt q
          ((u * (Real.log (1 + u) - Real.log (1 - u)) - 6 * fPhi u + 4 * u ^ 2 +
            1 / 3 * u ^ 4) / u ^ 7) u := by
        intro u hu
        have habs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
        have hu_ne : u ≠ 0 := hu.1.ne'
        have hd_num : HasDerivAt (fun x : ℝ ↦ fPhi x - x ^ 2 - x ^ 4 / 6)
            (Real.log (1 + u) - Real.log (1 - u) - 2 * u - 2 / 3 * u ^ 3) u := by
          have hp1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
            hasDerivAt_of_eq (hasDerivAt_pow 2 u) (fun _ ↦ rfl) (by ring)
          have hp2 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / 6) (2 / 3 * u ^ 3) u :=
            hasDerivAt_of_eq ((hasDerivAt_pow 4 u).div_const (6 : ℝ)) (fun _ ↦ rfl) (by ring)
          exact hasDerivAt_of_eq (((hasDerivAt_fPhi habs).sub hp1).sub hp2) (fun _ ↦ rfl) (by ring)
        have hd_den : HasDerivAt (fun x : ℝ ↦ x ^ 6) (6 * u ^ 5) u :=
          hasDerivAt_of_eq (hasDerivAt_pow 6 u) (fun _ ↦ rfl) (by ring)
        exact hasDerivAt_of_eq (hd_num.div hd_den (pow_ne_zero 6 hu_ne)) (fun _ ↦ rfl)
          (by field_simp [hu_ne]; ring)
      have hmono : MonotoneOn q (Set.Icc t 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t 1) hcont ?_ ?_
        · intro u hu
          rw [interior_Icc] at hu
          exact (hder_at u ⟨ht_pos.trans hu.1, hu.2⟩).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hu0 : 0 < u := ht_pos.trans hu.1
          rw [(hder_at u ⟨hu0, hu.2⟩).deriv]
          exact div_nonneg (fPhi_sextic_aux_nonneg hu0.le hu.2) (by positivity)
      have hle : q t ≤ q 1 := hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
      have hq1 : q 1 < 7 / 30 := by
        dsimp [q]; rw [fPhi_one]
        linarith [log_two_lt_seven_tenths]
      have hqt : q t ≤ 7 / 30 := hle.trans hq1.le
      dsimp [q] at hqt
      rw [div_le_iff₀ (by positivity)] at hqt
      linarith

private lemma fPhi_upper_sextic {t : ℝ} (ht : |t| ≤ 1) :
    fPhi t ≤ t ^ 2 + t ^ 4 / 6 + (7 / 30) * t ^ 6 := by
  rcases le_total 0 t with ht0 | ht0
  · exact fPhi_upper_sextic_nonneg ht0 (abs_le.mp ht).2
  · have h := fPhi_upper_sextic_nonneg (neg_nonneg.mpr ht0) (by linarith [(abs_le.mp ht).1])
    rw [fPhi_neg, show (-t) ^ 2 = t ^ 2 by ring, show (-t) ^ 4 = t ^ 4 by ring,
      show (-t) ^ 6 = t ^ 6 by ring] at h
    exact h

end PrivateFPhiBounds

/-! ### Simultaneous output-flip symmetry on tripartite correlations -/

section OutputFlipSymmetry

/-- Simultaneous bit-flip of all three parties' binary outputs $(a, b, e) \mapsto (\neg a, \neg b,
\neg e)$ on a tripartite correlation table. -/
@[expose] noncomputable def flipOutputs3 (p : TripartiteCorrelation) : TripartiteCorrelation :=
  fun x y z a b e ↦ p x y z (!a) (!b) (!e)

/-- Definitional unfolding of `flipOutputs3`. -/
lemma flipOutputs3_def (p : TripartiteCorrelation) :
    flipOutputs3 p = fun x y z a b e ↦ p x y z (!a) (!b) (!e) := rfl

/-- Pointwise evaluation of `flipOutputs3`. -/
@[simp] lemma flipOutputs3_apply (p : TripartiteCorrelation) (x y z a b e : Bool) :
    flipOutputs3 p x y z a b e = p x y z (!a) (!b) (!e) := rfl

/-- Simultaneous output flipping preserves tripartite correlation normalization and
nonnegativity. -/
theorem isTripartiteCorr_flipOutputs3 {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) : IsTripartiteCorr (flipOutputs3 p) := by
  rw [isTripartiteCorr_iff] at hp ⊢
  refine ⟨fun x y z a b e ↦ hp.1 x y z (!a) (!b) (!e), fun x y z ↦ ?_⟩
  have hsum := hp.2 x y z
  simp only [flipOutputs3_apply, Fintype.sum_bool, Bool.not_true, Bool.not_false] at hsum ⊢
  linarith

/-- Simultaneous output flipping preserves tripartite no-signaling. -/
theorem isNoSignaling3_flipOutputs3 {p : TripartiteCorrelation} (hns : IsNoSignaling3 p) :
    IsNoSignaling3 (flipOutputs3 p) := by
  rw [isNoSignaling3_iff] at hns ⊢
  refine ⟨fun x y z₁ z₂ a b ↦ ?_, fun x y₁ y₂ z a e ↦ ?_, fun x₁ x₂ y z b e ↦ ?_⟩
  · have h := hns.1 x y z₁ z₂ (!a) (!b)
    simp only [flipOutputs3_apply, Fintype.sum_bool, Bool.not_true, Bool.not_false] at h ⊢
    linarith
  · have h := hns.2.1 x y₁ y₂ z (!a) (!e)
    simp only [flipOutputs3_apply, Fintype.sum_bool, Bool.not_true, Bool.not_false] at h ⊢
    linarith
  · have h := hns.2.2 x₁ x₂ y z (!b) (!e)
    simp only [flipOutputs3_apply, Fintype.sum_bool, Bool.not_true, Bool.not_false] at h ⊢
    linarith

/-- Simultaneous output flipping preserves the $\mathcal{AB}$ CHSH value. -/
theorem chshAB_flipOutputs3 (p : TripartiteCorrelation) : chshAB (flipOutputs3 p) = chshAB p := by
  rw [chshAB_def, chshAB_def, chshValue_def, chshValue_def]
  simp only [marginalAB_apply, flipOutputs3_apply, Fintype.sum_bool]
  norm_num
  ring

/-- Simultaneous output flipping preserves the $\mathcal{BE}$ CHSH value. -/
theorem chshBE_flipOutputs3 (p : TripartiteCorrelation) : chshBE (flipOutputs3 p) = chshBE p := by
  rw [chshBE_def, chshBE_def, chshValue_def, chshValue_def]
  simp only [marginalBE_apply, flipOutputs3_apply, Fintype.sum_bool]
  norm_num
  ring

/-- Every point of the two-parameter slice `isotropicBox3 α γ` is invariant under `flipOutputs3`. -/
@[simp] theorem flipOutputs3_isotropicBox3 (α γ : ℝ) :
    flipOutputs3 (isotropicBox3 α γ) = isotropicBox3 α γ := by
  ext x y z a b e
  cases a <;> cases b <;> cases e <;> simp [flipOutputs3_apply, isotropicBox3_apply]

/-- The local correlation `extraBox3` is invariant under `flipOutputs3`. -/
@[simp] theorem flipOutputs3_extraBox3 : flipOutputs3 extraBox3 = extraBox3 := by
  ext x y z a b e
  cases a <;> cases e <;> simp [flipOutputs3_apply, extraBox3_apply]

/-- Every point of the three-parameter family `slice3D α γ lam` is invariant under `flipOutputs3`.
-/
@[simp] theorem flipOutputs3_slice3D (α γ lam : ℝ) :
    flipOutputs3 (slice3D α γ lam) = slice3D α γ lam := by
  ext x y z a b e
  cases a <;> cases b <;> cases e <;>
    simp [flipOutputs3_apply, slice3D_apply, extraBox3_apply]

/-- Mixing any correlation of the form
$\alpha\,\mathrm{PR}_{\mathcal{AB}}\otimes L_{\mathcal{E}} +
\gamma\,L_{\mathcal{A}}'\otimes \mathrm{PR}_{\mathcal{BE}} +
(1 - \alpha - \gamma) W_{\mathcal{ABE}}$
equally with its output-flipped partner `flipOutputs3` replaces the single-party marginals
$L_{\mathcal{A}}', L_{\mathcal{E}}$ by uniform white noise and yields `isotropicBox3 α γ`. -/
theorem flipOutputs3_symmetrize_eq_isotropicBox3 {L_A L_E : Bool → Bool → ℝ}
    (hLA : ∀ x, ∑ a : Bool, L_A x a = 1) (hLE : ∀ z, ∑ e : Bool, L_E z e = 1)
    (α γ : ℝ) :
    let p : TripartiteCorrelation := fun x y z a b e ↦
      α * prBox2 x y a b * L_E z e + γ * L_A x a * prBox2 y z b e + (1 - α - γ) * (1 / 8)
    (fun x y z a b e ↦ (p x y z a b e + flipOutputs3 p x y z a b e) / 2) =
      isotropicBox3 α γ := by
  intro p
  ext x y z a b e
  have hAx := hLA x
  have hEz := hLE z
  simp only [Fintype.sum_bool] at hAx hEz
  have hAx' : L_A x false = 1 - L_A x true := by linarith
  have hEz' : L_E z false = 1 - L_E z true := by linarith
  dsimp only [p]
  rw [flipOutputs3_apply, isotropicBox3_apply]
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases e <;>
    simp only [prBox2_apply, Bool.not_true, Bool.not_false] <;> norm_num <;>
    (try rw [hAx']) <;> (try rw [hEz']) <;> ring

end OutputFlipSymmetry

/-! ### Masanes–Acín–Gisin $\mathrm{LOSR}_{\mathcal{AB}}$ depolarization and marginal refutation -/

section LOSRDepolarization

/-- Explicit 8-element shared-randomness Masanes–Acín–Gisin $\mathrm{LOSR}_{\mathcal{AB}}$
depolarization map acting locally on parties $\mathcal{A}$ and $\mathcal{B}$ while leaving Eve's
input $z$ and output $e$ untouched. -/
@[expose] noncomputable def losrDepolarizeAB (p : TripartiteCorrelation) :
    TripartiteCorrelation :=
  fun x y z a b e ↦
    (1 / 8 : ℝ) * ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
      p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
        (xor b (xor ra (xor (rx && y) (rx && ry)))) e

/-- Definitional unfolding of `losrDepolarizeAB`. -/
lemma losrDepolarizeAB_def (p : TripartiteCorrelation) :
    losrDepolarizeAB p = fun x y z a b e ↦
      (1 / 8 : ℝ) * ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
        p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
          (xor b (xor ra (xor (rx && y) (rx && ry)))) e := rfl

/-- Pointwise evaluation of `losrDepolarizeAB`. -/
@[simp] lemma losrDepolarizeAB_apply (p : TripartiteCorrelation) (x y z a b e : Bool) :
    losrDepolarizeAB p x y z a b e =
      (1 / 8 : ℝ) * ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
        p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
          (xor b (xor ra (xor (rx && y) (rx && ry)))) e := rfl

private lemma sum_bool_xor_right (f : Bool → ℝ) (c : Bool) :
    (∑ u : Bool, f (xor u c)) = ∑ u : Bool, f u := by
  cases c <;> simp [add_comm]

/-- $\mathrm{LOSR}_{\mathcal{AB}}$ depolarization preserves tripartite correlation normalization
and nonnegativity. -/
theorem isTripartiteCorr_losrDepolarizeAB {p : TripartiteCorrelation}
    (hp : IsTripartiteCorr p) : IsTripartiteCorr (losrDepolarizeAB p) := by
  rw [isTripartiteCorr_iff] at hp ⊢
  refine ⟨fun x y z a b e ↦ ?_, fun x y z ↦ ?_⟩
  · rw [losrDepolarizeAB_apply]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun rx _ ↦
      Finset.sum_nonneg fun ry _ ↦ Finset.sum_nonneg fun ra _ ↦ hp.1 _ _ _ _ _ _)
  · simp only [losrDepolarizeAB_apply, ← Finset.mul_sum]
    have hcomm : (∑ a : Bool, ∑ b : Bool, ∑ e : Bool, ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
        p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
          (xor b (xor ra (xor (rx && y) (rx && ry)))) e) =
        ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool, ∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
        p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
          (xor b (xor ra (xor (rx && y) (rx && ry)))) e := by
      simp only [Fintype.sum_bool]; ring
    rw [hcomm]
    have hinner : ∀ rx ry ra : Bool,
        (∑ a : Bool, ∑ b : Bool, ∑ e : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e) = 1 := by
      intro rx ry ra
      have hb : ∀ a : Bool,
          (∑ b : Bool, ∑ e : Bool,
            p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
              (xor b (xor ra (xor (rx && y) (rx && ry)))) e) =
          ∑ b : Bool, ∑ e : Bool,
            p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry))) b e := fun a ↦
        sum_bool_xor_right
          (fun b ↦ ∑ e : Bool, p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry))) b e) _
      simp_rw [hb]
      rw [sum_bool_xor_right
        (fun a ↦ ∑ b : Bool, ∑ e : Bool, p (xor x rx) (xor y ry) z a b e) _,
        hp.2 (xor x rx) (xor y ry) z]
    simp_rw [hinner]; simp; norm_num

/-- $\mathrm{LOSR}_{\mathcal{AB}}$ depolarization preserves tripartite no-signaling. -/
theorem isNoSignaling3_losrDepolarizeAB {p : TripartiteCorrelation} (hns : IsNoSignaling3 p) :
    IsNoSignaling3 (losrDepolarizeAB p) := by
  rw [isNoSignaling3_iff] at hns ⊢
  refine ⟨fun x y z₁ z₂ a b ↦ ?_, fun x y₁ y₂ z a e ↦ ?_, fun x₁ x₂ y z b e ↦ ?_⟩
  · simp only [losrDepolarizeAB_apply, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ z : Bool,
        (∑ e : Bool, ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e) =
        ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool, ∑ e : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e := fun z ↦ by
      simp only [Fintype.sum_bool]; ring
    rw [hswap z₁, hswap z₂]
    exact Finset.sum_congr rfl fun rx _ ↦ Finset.sum_congr rfl fun ry _ ↦
      Finset.sum_congr rfl fun ra _ ↦ hns.1 _ _ z₁ z₂ _ _
  · simp only [losrDepolarizeAB_apply, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ y : Bool,
        (∑ b : Bool, ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e) =
        ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool, ∑ b : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry))) b e := fun y ↦ by
      have hcomm : (∑ b : Bool, ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e) =
          ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool, ∑ b : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e := by
        simp only [Fintype.sum_bool]; ring
      rw [hcomm]
      exact Finset.sum_congr rfl fun rx _ ↦ Finset.sum_congr rfl fun ry _ ↦
        Finset.sum_congr rfl fun ra _ ↦
          sum_bool_xor_right (fun b ↦ p (xor x rx) (xor y ry) z _ b e) _
    rw [hswap y₁, hswap y₂]
    exact Finset.sum_congr rfl fun rx _ ↦ Finset.sum_congr rfl fun ry _ ↦
      Finset.sum_congr rfl fun ra _ ↦ hns.2.1 _ (xor y₁ ry) (xor y₂ ry) z _ e
  · simp only [losrDepolarizeAB_apply, ← Finset.mul_sum]
    congr 1
    have hswap : ∀ x : Bool,
        (∑ a : Bool, ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e) =
        ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool, ∑ a : Bool,
          p (xor x rx) (xor y ry) z a
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e := fun x ↦ by
      have hcomm : (∑ a : Bool, ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e) =
          ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool, ∑ a : Bool,
          p (xor x rx) (xor y ry) z (xor a (xor ra (x && ry)))
            (xor b (xor ra (xor (rx && y) (rx && ry)))) e := by
        simp only [Fintype.sum_bool]; ring
      rw [hcomm]
      exact Finset.sum_congr rfl fun rx _ ↦ Finset.sum_congr rfl fun ry _ ↦
        Finset.sum_congr rfl fun ra _ ↦
          sum_bool_xor_right (fun a ↦ p (xor x rx) (xor y ry) z a _ e) _
    rw [hswap x₁, hswap x₂]
    exact Finset.sum_congr rfl fun rx _ ↦ Finset.sum_congr rfl fun ry _ ↦
      Finset.sum_congr rfl fun ra _ ↦ hns.2.2 (xor x₁ rx) (xor x₂ rx) _ z _ e

/-- Exact Masanes–Acín–Gisin depolarization on the $\mathcal{AB}$ marginal: for every normalized
nonnegative tripartite correlation $p$, the $\mathcal{AB}$ marginal of `losrDepolarizeAB p` is the
isotropic correlation `isotropicBox2 (2 * chshAB p - 1)`. -/
theorem marginalAB_losrDepolarizeAB {p : TripartiteCorrelation} (hp : IsTripartiteCorr p) :
    marginalAB (losrDepolarizeAB p) = isotropicBox2 (2 * chshAB p - 1) := by
  rw [isTripartiteCorr_iff] at hp
  set q : BinaryBipartiteCorr := marginalAB p
  have hq_norm : ∀ x' y' : Bool, ∑ a' : Bool, ∑ b' : Bool, q x' y' a' b' = 1 := fun x' y' ↦ by
    dsimp only [q]
    simp only [marginalAB_apply]
    exact hp.2 x' y' false
  have hmarg : ∀ x y a b : Bool, marginalAB (losrDepolarizeAB p) x y a b =
      (1 / 8 : ℝ) * ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
        q (xor x rx) (xor y ry) (xor a (xor ra (x && ry)))
          (xor b (xor ra (xor (rx && y) (rx && ry)))) := by
    intro x y a b
    dsimp only [q]
    simp only [marginalAB_apply, losrDepolarizeAB_apply, Fintype.sum_bool]
    ring
  have h00 := hq_norm false false
  have h01 := hq_norm false true
  have h10 := hq_norm true false
  have h11 := hq_norm true true
  simp only [Fintype.sum_bool] at h00 h01 h10 h11
  ext x y a b
  rw [hmarg x y a b, isotropicBox2_apply, prBox2_apply, whiteNoise2_apply, chshAB_def,
    chshValue_def]
  change (1 / 8 : ℝ) * ∑ rx : Bool, ∑ ry : Bool, ∑ ra : Bool,
      q (xor x rx) (xor y ry) (xor a (xor ra (x && ry)))
        (xor b (xor ra (xor (rx && y) (rx && ry)))) =
    (2 * ((∑ x' : Bool, ∑ y' : Bool, ∑ a' : Bool, ∑ b' : Bool,
      if xor a' b' = (x' && y') then q x' y' a' b' else 0) / 4) - 1) *
      (if xor a b = (x && y) then 1 / 2 else 0) +
    (1 - (2 * ((∑ x' : Bool, ∑ y' : Bool, ∑ a' : Bool, ∑ b' : Bool,
      if xor a' b' = (x' && y') then q x' y' a' b' else 0) / 4) - 1)) * (1 / 4)
  cases x <;> cases y <;> cases a <;> cases b <;>
    simp only [Fintype.sum_bool, Bool.false_xor, Bool.true_xor, Bool.xor_false, Bool.xor_true,
      Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
    linarith

/-- $\mathrm{LOSR}_{\mathcal{AB}}$ depolarization preserves $\beta(\mathcal{A}, \mathcal{B})$ on
every normalized nonnegative tripartite correlation. -/
theorem chshAB_losrDepolarizeAB {p : TripartiteCorrelation} (hp : IsTripartiteCorr p) :
    chshAB (losrDepolarizeAB p) = chshAB p := by
  rw [chshAB_def, marginalAB_losrDepolarizeAB hp, chshValue_isotropicBox2]; ring

/-- Counterexample showing that $\mathrm{LOSR}_{\mathcal{AB}}$ depolarization does **not** preserve
$\beta(\mathcal{B}, \mathcal{E})$: on the no-signaling correlation `isotropicBox3 0 1`
($\mathrm{PR}_{\mathcal{BE}} \otimes W_{\mathcal{A}}$, which has $\beta(\mathcal{B}, \mathcal{E}) =
1$), applying `losrDepolarizeAB` completely depolarizes the $\mathcal{BE}$ marginal to
`whiteNoise2`, reducing $\beta(\mathcal{B}, \mathcal{E})$ from $1$ to $1/2$. -/
theorem losrDepolarizeAB_destroys_chshBE :
    IsTripartiteCorr (isotropicBox3 0 1) ∧
      IsNoSignaling3 (isotropicBox3 0 1) ∧
      chshBE (isotropicBox3 0 1) = 1 ∧
      marginalBE (losrDepolarizeAB (isotropicBox3 0 1)) = whiteNoise2 ∧
      chshBE (losrDepolarizeAB (isotropicBox3 0 1)) = 1 / 2 ∧
      chshBE (losrDepolarizeAB (isotropicBox3 0 1)) ≠ chshBE (isotropicBox3 0 1) := by
  have hval : IsTripartiteCorr (isotropicBox3 0 1) :=
    isTripartiteCorr_isotropicBox3 le_rfl zero_le_one (by norm_num)
  have hns : IsNoSignaling3 (isotropicBox3 0 1) := isNoSignaling3_isotropicBox3 0 1
  have hbe_orig : chshBE (isotropicBox3 0 1) = 1 := by
    rw [chshBE_isotropicBox3]; norm_num
  have hmarg : marginalBE (losrDepolarizeAB (isotropicBox3 0 1)) = whiteNoise2 := by
    ext y z b e
    rw [marginalBE_apply, whiteNoise2_apply]
    cases y <;> cases z <;> cases b <;> cases e <;>
      simp [losrDepolarizeAB_apply, isotropicBox3_apply] <;> norm_num
  have hbe_dep : chshBE (losrDepolarizeAB (isotropicBox3 0 1)) = 1 / 2 := by
    rw [chshBE_def, hmarg, chshValue_whiteNoise2]
  exact ⟨hval, hns, hbe_orig, hmarg, hbe_dep, by linarith⟩

end LOSRDepolarization

/-! ### Three-dimensional symmetric subspace and counterexample to white-noise optimality -/

section ExtraBoxCounterexample

/-- `extraBox3` has white-noise $\mathcal{AB}$ and $\mathcal{BE}$ marginals and is invariant under
simultaneous output flipping `flipOutputs3`. -/
theorem extraBox3_marginals_and_symmetry :
    marginalAB extraBox3 = whiteNoise2 ∧
      marginalBE extraBox3 = whiteNoise2 ∧
      flipOutputs3 extraBox3 = extraBox3 := by
  refine ⟨?_, ?_, flipOutputs3_extraBox3⟩
  · ext x y a b
    rw [marginalAB_apply, whiteNoise2_apply]
    cases x <;> cases a <;> simp [extraBox3_apply] <;> norm_num
  · ext y z b e
    rw [marginalBE_apply, whiteNoise2_apply]
    cases z <;> cases e <;> simp [extraBox3_apply] <;> norm_num

/-- Explicit classical local hidden-variable decomposition of `extraBox3` as a uniform mixture of
eight deterministic product strategies. -/
theorem extraBox3_eq_local_mixture (x y z a b e : Bool) :
    extraBox3 x y z a b e =
      (1 / 8 : ℝ) * ∑ r1 : Bool, ∑ r2 : Bool, ∑ rb : Bool,
        (if a = (if x then r2 else r1) then 1 else 0) *
          (if b = rb then 1 else 0) *
          (if e = (if z then r2 else r1) then 1 else 0) := by
  cases x <;> cases z <;> cases a <;> cases b <;> cases e <;>
    simp [extraBox3_apply] <;> norm_num

/-- Linear independence of the four generators `isotropicBox3 1 0`
($\mathrm{PR}_{\mathcal{AB}} \otimes W_{\mathcal{E}}$), `isotropicBox3 0 1`
($\mathrm{PR}_{\mathcal{BE}} \otimes W_{\mathcal{A}}$), `extraBox3`, and `isotropicBox3 0 0`
($W_{\mathcal{ABE}}$), showing that `extraBox3` lies strictly outside the affine span of the
two-parameter slice `isotropicBox3 α γ`. -/
theorem slice3D_generators_linearIndependent {c₁ c₂ c₃ c₄ : ℝ}
    (h : ∀ x y z a b e,
      c₁ * isotropicBox3 1 0 x y z a b e + c₂ * isotropicBox3 0 1 x y z a b e +
        c₃ * extraBox3 x y z a b e + c₄ * isotropicBox3 0 0 x y z a b e = 0) :
    c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have h1 := h false false false false false true
  have h2 := h false false false true false false
  have h3 := h false false true false false true
  have h4 := h false false false false true false
  simp only [isotropicBox3_apply, extraBox3_apply] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Explicit counterexample demonstrating that replacing triple white noise $W_{\mathcal{ABE}}$ by
the classical local correlation `extraBox3` in the residual component $(1 - \alpha - \gamma)
\mathbb{P}_{\mathcal{ABE}}'''$ at $(\alpha, \gamma) = (69/100, 1/4)$ and channel noise rates
$(\varepsilon_1, \varepsilon_2) = (2/5, 0)$ strictly **decreases** the summed tripartite mutual
information functional while preserving normalization, nonnegativity, no-signaling, output-flip
symmetry, and both CHSH values $(\beta(\mathcal{A},\mathcal{B}), \beta(\mathcal{B},\mathcal{E})) =
(169/200, 5/8)$, and strictly separates `PerSenderProtocolIC` across **all** channel parameters
(`slice3D (69/100) (1/4) (6/100)` satisfies `PerSenderProtocolIC`, whereas
`isotropicBox3 (69/100) (1/4)` violates sender-$0$ capacity at $(2/5, 0)$). -/
theorem extraBox3_beats_whiteNoise_counterexample :
    let p_iso := isotropicBox3 (69 / 100) (1 / 4)
    let p_sl := slice3D (69 / 100) (1 / 4) (6 / 100)
    let hp_iso := isTripartiteCorr_isotropicBox3
      (by norm_num : (0 : ℝ) ≤ 69 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    let hp_sl := isTripartiteCorr_slice3D
      (by norm_num : (0 : ℝ) ≤ 69 / 100) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (0 : ℝ) ≤ 6 / 100) (by norm_num)
    let hε₁0 : (0 : ℝ) ≤ 2 / 5 := by norm_num
    let hε₁1 : (2 : ℝ) / 5 ≤ 1 := by norm_num
    let hε₂0 : (0 : ℝ) ≤ 0 := le_rfl
    let hε₂1 : (0 : ℝ) ≤ 1 := zero_le_one
    let P_iso (j : Fin 2) :=
      (tripartiteRACPMF p_iso hp_iso (roundInput j) (2 / 5) 0 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
    let P_sl (j : Fin 2) :=
      (tripartiteRACPMF p_sl hp_sl (roundInput j) (2 / 5) 0 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
    let C₁ := infoCapacity (binarySymmetricChannel (2 / 5) hε₁0 hε₁1)
    let C₂ := infoCapacity (binarySymmetricChannel 0 hε₂0 hε₂1)
    (IsTripartiteCorr p_iso ∧ IsTripartiteCorr p_sl ∧
      IsNoSignaling3 p_iso ∧ IsNoSignaling3 p_sl ∧
      flipOutputs3 p_iso = p_iso ∧ flipOutputs3 p_sl = p_sl ∧
      chshAB p_iso = 169 / 200 ∧ chshAB p_sl = 169 / 200 ∧
      chshBE p_iso = 5 / 8 ∧ chshBE p_sl = 5 / 8) ∧
    (PerSenderProtocolIC p_sl hp_sl ∧ ¬ PerSenderProtocolIC p_iso hp_iso) ∧
    (∑ k : Fin 2, ∑ j : Fin 2,
        mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j) <
      ∑ k : Fin 2, ∑ j : Fin 2,
        mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) ∧
    (C₁ < ∑ j : Fin 2,
        mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j) ∧
      (∑ j : Fin 2,
        mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j) < C₁) ∧
      (∑ j : Fin 2, mutualInfoBits (pX 1 j)
        (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j) < C₂)) := by
  intro p_iso p_sl hp_iso hp_sl hε₁0 hε₁1 hε₂0 hε₂1 P_iso P_sl C₁ C₂
  have hprops : IsTripartiteCorr p_iso ∧ IsTripartiteCorr p_sl ∧
      IsNoSignaling3 p_iso ∧ IsNoSignaling3 p_sl ∧
      flipOutputs3 p_iso = p_iso ∧ flipOutputs3 p_sl = p_sl ∧
      chshAB p_iso = 169 / 200 ∧ chshAB p_sl = 169 / 200 ∧
      chshBE p_iso = 5 / 8 ∧ chshBE p_sl = 5 / 8 := by
    refine ⟨hp_iso, hp_sl, isNoSignaling3_isotropicBox3 _ _, isNoSignaling3_slice3D _ _ _,
      flipOutputs3_isotropicBox3 _ _, flipOutputs3_slice3D _ _ _, ?_, ?_, ?_, ?_⟩ <;>
      simp [p_iso, p_sl, chshAB_isotropicBox3, chshAB_slice3D, chshBE_isotropicBox3,
        chshBE_slice3D] <;> norm_num
  have h_ic_sl : PerSenderProtocolIC p_sl hp_sl :=
    perSenderProtocolIC_slice3D_of_poly (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp_sl
  have h_not_ic_iso : ¬ PerSenderProtocolIC p_iso hp_iso := fun hic ↦ by
    have hq := perSenderProtocolIC_quadratic_ab (α := 69 / 100) (γ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hic
    norm_num at hq
  have h2log_pos : 0 < 2 * Real.log 2 := by linarith [log_two_pos_slice]
  have h2log_ne : 2 * Real.log 2 ≠ 0 := h2log_pos.ne'
  have hw_eval : ∀ w num : ℝ, w ≠ 0 →
      weightedPhi w num = w * fPhi (num / w) / (2 * Real.log 2) := by
    intro w num hw
    rw [weightedPhi_of_ne_zero hw, phiInfo_eq_fPhi_div]; ring
  have hm0_iso : ∀ j : Fin 2,
      mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j) =
        (weightedPhi (1 + (1 - 2 * 0) * (1 / 4)) ((1 - 2 * (2 / 5)) * (69 / 100)) +
          weightedPhi (1 - (1 - 2 * 0) * (1 / 4)) ((1 - 2 * (2 / 5)) * (69 / 100))) / 2 :=
    fun j ↦ isotropicBox3_protocol_mi_sender0 (α := 69 / 100) (γ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hε₁0 hε₁1 hε₂0 hε₂1 j
  have hm1_iso : ∀ j : Fin 2,
      mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j) =
        (weightedPhi (1 + (1 - 2 * (2 / 5)) * (69 / 100)) ((1 - 2 * 0) * (1 / 4)) +
          weightedPhi (1 - (1 - 2 * (2 / 5)) * (69 / 100)) ((1 - 2 * 0) * (1 / 4))) / 2 :=
    fun j ↦ isotropicBox3_protocol_mi_sender1 (α := 69 / 100) (γ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) hε₁0 hε₁1 hε₂0 hε₂1 j
  have hm0_sl : ∀ j : Fin 2,
      mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j) =
        (weightedPhi (1 + (1 - 2 * 0) * (1 / 4))
            ((1 - 2 * (2 / 5)) * (69 / 100 + (1 - 2 * 0) * (6 / 100) / 2)) +
          weightedPhi (1 - (1 - 2 * 0) * (1 / 4))
            ((1 - 2 * (2 / 5)) * (69 / 100 - (1 - 2 * 0) * (6 / 100) / 2))) / 2 :=
    fun j ↦ slice3D_protocol_mi_sender0 (α := 69 / 100) (γ := 1 / 4) (lam := 6 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε₁0 hε₁1 hε₂0 hε₂1 j
  have hm1_sl : ∀ j : Fin 2,
      mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j) =
        (weightedPhi (1 + (1 - 2 * (2 / 5)) * (69 / 100))
            ((1 - 2 * 0) * (1 / 4 + (1 - 2 * (2 / 5)) * (6 / 100) / 2)) +
          weightedPhi (1 - (1 - 2 * (2 / 5)) * (69 / 100))
            ((1 - 2 * 0) * (1 / 4 - (1 - 2 * (2 / 5)) * (6 / 100) / 2))) / 2 :=
    fun j ↦ slice3D_protocol_mi_sender1 (α := 69 / 100) (γ := 1 / 4) (lam := 6 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε₁0 hε₁1 hε₂0 hε₂1 j
  have htot_iso : (∑ k : Fin 2, ∑ j : Fin 2,
      mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) =
      (∑ j : Fin 2,
        mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) +
      (∑ j : Fin 2,
        mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) := by
    rw [Fin.sum_univ_two, show (1 : Fin 2) - 0 = 1 by decide,
      show (1 : Fin 2) - 1 = 0 by decide]
  have htot_sl : (∑ k : Fin 2, ∑ j : Fin 2,
      mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j)) =
      (∑ j : Fin 2,
        mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j)) +
      (∑ j : Fin 2,
        mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j)) := by
    rw [Fin.sum_univ_two, show (1 : Fin 2) - 0 = 1 by decide,
      show (1 : Fin 2) - 1 = 0 by decide]
  have hS0_iso : (∑ j : Fin 2,
      mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) *
        (2 * Real.log 2) =
      (5 / 4 : ℝ) * fPhi (69 / 625) + (3 / 4 : ℝ) * fPhi (23 / 125) := by
    rw [Fin.sum_univ_two, hm0_iso 0, hm0_iso 1]
    norm_num [hw_eval (5 / 4) _ (by norm_num), hw_eval (3 / 4) _ (by norm_num)]
    field_simp [h2log_ne]
  have hS1_iso : (∑ j : Fin 2,
      mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) *
        (2 * Real.log 2) =
      (569 / 500 : ℝ) * fPhi (125 / 569) + (431 / 500 : ℝ) * fPhi (125 / 431) := by
    rw [Fin.sum_univ_two, hm1_iso 0, hm1_iso 1]
    norm_num [hw_eval (569 / 500) _ (by norm_num), hw_eval (431 / 500) _ (by norm_num)]
    field_simp [h2log_ne]
  have hS0_sl : (∑ j : Fin 2,
      mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j)) *
        (2 * Real.log 2) =
      (5 / 4 : ℝ) * fPhi (72 / 625) + (3 / 4 : ℝ) * fPhi (22 / 125) := by
    rw [Fin.sum_univ_two, hm0_sl 0, hm0_sl 1]
    norm_num [hw_eval (5 / 4) _ (by norm_num), hw_eval (3 / 4) _ (by norm_num)]
    field_simp [h2log_ne]
  have hS1_sl : (∑ j : Fin 2,
      mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j)) *
        (2 * Real.log 2) =
      (569 / 500 : ℝ) * fPhi (128 / 569) + (431 / 500 : ℝ) * fPhi (122 / 431) := by
    rw [Fin.sum_univ_two, hm1_sl 0, hm1_sl 1]
    norm_num [hw_eval (569 / 500) _ (by norm_num), hw_eval (431 / 500) _ (by norm_num)]
    field_simp [h2log_ne]
  have hC1_eq : C₁ * (2 * Real.log 2) = fPhi (1 / 5) := by
    dsimp only [C₁]
    rw [← phiInfo_eq_infoCapacity_bsc hε₁0 hε₁1, show (1 : ℝ) - 2 * (2 / 5) = 1 / 5 by norm_num,
      phiInfo_eq_fPhi_div, div_mul_cancel₀ _ h2log_ne]
  have hC2_eq : C₂ = 1 := infoCapacity_bsc_zero
  rw [htot_sl, htot_iso]
  generalize (∑ j : Fin 2,
    mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) = s0_iso
    at hS0_iso ⊢
  generalize (∑ j : Fin 2,
    mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_iso j)) = s1_iso
    at hS1_iso ⊢
  generalize (∑ j : Fin 2,
    mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j)) = s0_sl
    at hS0_sl ⊢
  generalize (∑ j : Fin 2,
    mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P_sl j)) = s1_sl
    at hS1_sl ⊢
  refine ⟨hprops, ⟨h_ic_sl, h_not_ic_iso⟩, ?_⟩
  clear hm0_iso hm1_iso hm0_sl hm1_sl htot_iso htot_sl hprops h_ic_sl h_not_ic_iso
  clear P_iso P_sl hp_iso hp_sl p_iso p_sl
  clear_value C₁ C₂
  have hb_i0a := fPhi_lower_quartic (t := 69 / 625) (by norm_num)
  have hb_i0b := fPhi_lower_quartic (t := 23 / 125) (by norm_num)
  have hb_i1a := fPhi_lower_quartic (t := 125 / 569) (by norm_num)
  have hb_i1b := fPhi_lower_quartic (t := 125 / 431) (by norm_num)
  have hb_s0a := fPhi_upper_rational (t := 72 / 625) (by norm_num)
  have hb_s0b := fPhi_upper_rational (t := 22 / 125) (by norm_num)
  have hb_s1a := fPhi_upper_rational (t := 128 / 569) (by norm_num)
  have hb_s1b := fPhi_upper_rational (t := 122 / 431) (by norm_num)
  have hb_c1_lo := fPhi_lower_quartic (t := 1 / 5) (by norm_num)
  have hb_c1_hi := fPhi_upper_rational (t := 1 / 5) (by norm_num)
  have hS0_iso_lo : 408 / 10000 < s0_iso * (2 * Real.log 2) := by rw [hS0_iso]; linarith
  have hS1_iso_lo : 12888 / 100000 < s1_iso * (2 * Real.log 2) := by rw [hS1_iso]; linarith
  have hS0_sl_hi : s0_sl * (2 * Real.log 2) < 3999 / 100000 := by rw [hS0_sl]; linarith
  have hS1_sl_hi : s1_sl * (2 * Real.log 2) < 1282 / 10000 := by rw [hS1_sl]; linarith
  have hC1_lo : 4026 / 100000 < C₁ * (2 * Real.log 2) := by rw [hC1_eq]; linarith
  have hC1_hi : C₁ * (2 * Real.log 2) < 4028 / 100000 := by rw [hC1_eq]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · rw [hC2_eq]
    nlinarith [two_thirds_lt_log_two]

/-- Off-slice counterexample to both Lemma 1 (`\label{lemma:optSlice}`) and Result 1 under
`PerSenderProtocolIC`: the normalized no-signaling output-flip-symmetric correlation
`p = slice3D (1 / √2) (1 / 16) (√2 / 16)` satisfies `PerSenderProtocolIC` across **all** channel
noise parameters $\varepsilon_1, \varepsilon_2 \in [0, 1]$, attains Tsirelson's bound
$\beta(\mathcal{A}, \mathcal{B}) = \beta_Q$, yet achieves
$\beta(\mathcal{B}, \mathcal{E}) = 17/32 > 1/2 = f_{\mathcal{IC}}^M(\beta_Q)$, strictly exceeding
every `PerSenderProtocolIC`-permitted point on the two-parameter slice `isotropicBox3 α γ`. -/
theorem offSlice_lemma1_and_result1_counterexample :
    let p := slice3D (1 / Real.sqrt 2) (1 / 16) (Real.sqrt 2 / 16)
    ∃ hp : IsTripartiteCorr p,
      IsNoSignaling3 p ∧
      flipOutputs3 p = p ∧
      PerSenderProtocolIC p hp ∧
      chshAB p = tsirelsonBound ∧
      chshBE p = 17 / 32 ∧
      icSliceBound (chshAB p) < chshBE p ∧
      (∀ α γ : ℝ, 0 ≤ α → 0 ≤ γ → α + γ ≤ 1 →
        ∀ hp' : IsTripartiteCorr (isotropicBox3 α γ),
          PerSenderProtocolIC (isotropicBox3 α γ) hp' →
          chshAB (isotropicBox3 α γ) = chshAB p →
          chshBE (isotropicBox3 α γ) < chshBE p) := by
  intro p
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lo : (7 : ℝ) / 5 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsqrt_hi : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hα0 : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hγ0 : (0 : ℝ) ≤ 1 / 16 := by norm_num
  have hl0 : (0 : ℝ) ≤ Real.sqrt 2 / 16 := by positivity
  have hα_hi : 1 / Real.sqrt 2 < 5 / 7 := by
    rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  have hsum : 1 / Real.sqrt 2 + 1 / 16 + Real.sqrt 2 / 16 ≤ 1 := by linarith
  have hα_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsqrt_sq]
  have hl_sq : (Real.sqrt 2 / 16) ^ 2 = 1 / 128 := by rw [div_pow, hsqrt_sq]; norm_num
  have hαl : 1 / Real.sqrt 2 * (Real.sqrt 2 / 16) = 1 / 16 := by field_simp [hsqrt_pos.ne']
  have hmul : 2 * (1 / Real.sqrt 2) * (1 / 16) * (Real.sqrt 2 / 16) =
      1 / 8 * (1 / Real.sqrt 2 * (Real.sqrt 2 / 16)) := by ring
  have hp0_0 : 2 * (1 / Real.sqrt 2) ^ 2 ≤ 1 := by linarith
  have hp0_1 : 2 * (1 / Real.sqrt 2) ^ 2 + (1 / 16 : ℝ) ^ 2 -
      2 * (1 / Real.sqrt 2) * (1 / 16) * (Real.sqrt 2 / 16) +
      (Real.sqrt 2 / 16) ^ 2 / 2 ≤ 1 := by
    rw [hα_sq, hl_sq, hmul, hαl]; norm_num
  have hp1_0 : 2 * (1 / 16 : ℝ) ^ 2 ≤ 1 := by norm_num
  have hp1_1 : 2 * (1 / 16 : ℝ) ^ 2 + (1 / Real.sqrt 2) ^ 2 -
      2 * (1 / Real.sqrt 2) * (1 / 16) * (Real.sqrt 2 / 16) +
      (Real.sqrt 2 / 16) ^ 2 / 2 ≤ 1 := by
    rw [hα_sq, hl_sq, hmul, hαl]; norm_num
  let hp : IsTripartiteCorr p := isTripartiteCorr_slice3D hα0 hγ0 hl0 hsum
  have hic : PerSenderProtocolIC p hp :=
    perSenderProtocolIC_slice3D_of_poly hα0 hγ0 hl0 hsum hp0_0 hp0_1 hp1_0 hp1_1 hp
  have hab : chshAB p = tsirelsonBound := by
    dsimp [p]; rw [chshAB_slice3D, tsirelsonBound_def]
  have hbe : chshBE p = 17 / 32 := by
    dsimp [p]; rw [chshBE_slice3D]; norm_num
  have hic_lt : icSliceBound (chshAB p) < chshBE p := by
    rw [hab, icSliceBound_tsirelsonBound, hbe]; norm_num
  refine ⟨hp, isNoSignaling3_slice3D _ _ _, flipOutputs3_slice3D _ _ _, hic, hab, hbe, hic_lt, ?_⟩
  intro α γ hα hγ hsum' hp' hic' hab'
  have hle := perSenderProtocolIC_chshBE_le_icSliceBound hα hγ hsum' hic'
  rw [hab'] at hle
  exact hle.trans_lt hic_lt

/-- Off-slice counterexample to Result 2 under `PerSenderProtocolIC`: at the left endpoint
$\beta(\mathcal{A}, \mathcal{B}) = 8471 / 10000 \in [8471 / 10000, \beta_Q]$ of Result 2's claimed
security interval, `p = slice3D (3471 / 5000) (1 / 5) (529 / 5000)` is a normalized no-signaling
output-flip-symmetric correlation satisfying `PerSenderProtocolIC` across **all** channel noise
parameters $\varepsilon_1, \varepsilon_2 \in [0, 1]$, yet achieves
$\beta(\mathcal{B}, \mathcal{E}) = 3 / 5$ and violates the individual-attack DIQKD security
criterion $h_2(\beta(\mathcal{A}, \mathcal{B})) < 3 - 4\beta(\mathcal{B}, \mathcal{E})$. -/
theorem offSlice_result2_counterexample :
    let p := slice3D (3471 / 5000) (1 / 5) (529 / 5000)
    ∃ hp : IsTripartiteCorr p,
      IsNoSignaling3 p ∧
      flipOutputs3 p = p ∧
      PerSenderProtocolIC p hp ∧
      8471 / 10000 ≤ chshAB p ∧
      chshAB p ≤ tsirelsonBound ∧
      chshBE p = 3 / 5 ∧
      ¬ (bitEntropy (chshAB p) < 3 - 4 * chshBE p) := by
  intro p
  let hp : IsTripartiteCorr p := isTripartiteCorr_slice3D
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hic : PerSenderProtocolIC p hp :=
    perSenderProtocolIC_slice3D_of_poly (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  have hab : chshAB p = 8471 / 10000 := by
    dsimp [p]; rw [chshAB_slice3D]; norm_num
  have hbe : chshBE p = 3 / 5 := by
    dsimp [p]; rw [chshBE_slice3D]; norm_num
  have hab_hi : chshAB p ≤ tsirelsonBound := by
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt_hi : Real.sqrt 2 < 10 / 7 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    have hinv : (7 : ℝ) / 10 < 1 / Real.sqrt 2 := by
      rw [div_lt_div_iff₀ (by norm_num) hsqrt_pos]; linarith
    rw [hab, tsirelsonBound_def]
    linarith
  have hnot_sec : ¬ (bitEntropy (chshAB p) < 3 - 4 * chshBE p) := by
    rw [hab, hbe, not_lt]
    have hbit : bitEntropy (8471 / 10000) = 1 - fPhi (3471 / 5000) / (2 * Real.log 2) := by
      have h1 := phiInfo_def (3471 / 5000)
      have h2 := phiInfo_eq_fPhi_div (3471 / 5000)
      rw [show ((1 : ℝ) + 3471 / 5000) / 2 = 8471 / 10000 by norm_num] at h1
      linarith
    have hf := fPhi_upper_sextic (t := 3471 / 5000) (by norm_num)
    have hf_num : fPhi (3471 / 5000) < 547 / 1000 := lt_of_le_of_lt hf (by norm_num)
    have h2log : 18 / 13 < 2 * Real.log 2 := by linarith [nine_thirteenths_lt_log_two]
    have hdiv : fPhi (3471 / 5000) / (2 * Real.log 2) ≤ 2 / 5 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  exact ⟨hp, isNoSignaling3_slice3D _ _ _, flipOutputs3_slice3D _ _ _, hic,
    by rw [hab], hab_hi, hbe, hnot_sec⟩

end ExtraBoxCounterexample

/-! ### Insufficiency of the literal summed tripartite IC inequality at Tsirelson's bound -/

section SummedTripartiteICAtTsirelson

private lemma weightedPhi_symm_abs (a b : ℝ) :
    weightedPhi (1 + a) b + weightedPhi (1 - a) b =
      weightedPhi (1 + |a|) |b| + weightedPhi (1 - |a|) |b| := by
  have habs_b : ∀ w : ℝ, weightedPhi w |b| = weightedPhi w b := fun w ↦ by
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb]
    · rw [abs_of_nonpos hb, weightedPhi_neg_right]
  rw [habs_b, habs_b]
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha, show 1 + -a = 1 - a by ring, show 1 - -a = 1 + a by ring, add_comm]

private lemma phiInfo_abs (c : ℝ) : phiInfo |c| = phiInfo c := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
  · rw [abs_of_nonpos hc, phiInfo_neg]

private lemma inv_pow_quarter_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (1 / (1 + y * (1 / 4)) + 1 / (1 - y * (1 / 4)) ≤ 2 * (1 + y ^ 2 / 15)) ∧
      (1 / (1 + y * (1 / 4)) ^ 3 + 1 / (1 - y * (1 / 4)) ^ 3 ≤ 2 + 2 * y ^ 2) ∧
      (1 / (1 + y * (1 / 4)) ^ 5 + 1 / (1 - y * (1 / 4)) ^ 5 ≤ 2 + 7 * y ^ 2) := by
  have hu1 : 0 < 1 + y * (1 / 4) := by linarith
  have hu2 : 0 < 1 - y * (1 / 4) := by linarith
  have hs0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hs1 : y ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_add_div _ _ hu1.ne' hu2.ne', div_le_iff₀ (mul_pos hu1 hu2)]
    have h : (2 + 2 * y ^ 2 / 15) * ((1 + y * (1 / 4)) * (1 - y * (1 / 4))) -
        (1 * (1 - y * (1 / 4)) + (1 + y * (1 / 4)) * 1) =
        y ^ 2 * (1 - y ^ 2) / 120 := by ring
    nlinarith
  · rw [div_add_div _ _ (pow_ne_zero 3 hu1.ne') (pow_ne_zero 3 hu2.ne'),
      div_le_iff₀ (mul_pos (pow_pos hu1 3) (pow_pos hu2 3))]
    have hnum : 1 * (1 - y * (1 / 4)) ^ 3 + (1 + y * (1 / 4)) ^ 3 * 1 =
        2 + 3 / 8 * y ^ 2 := by ring
    have hden : (1 + y * (1 / 4)) ^ 3 * (1 - y * (1 / 4)) ^ 3 =
        (1 - y ^ 2 / 16) ^ 3 := by ring
    rw [hnum, hden]
    have hc3 : 1 - 3 / 16 * y ^ 2 ≤ (1 - y ^ 2 / 16) ^ 3 := by
      have : (1 - y ^ 2 / 16) ^ 3 - (1 - 3 / 16 * y ^ 2) =
          (y ^ 2) ^ 2 * (3 / 256 - y ^ 2 / 4096) := by ring
      nlinarith [sq_nonneg (y ^ 2)]
    nlinarith
  · rw [div_add_div _ _ (pow_ne_zero 5 hu1.ne') (pow_ne_zero 5 hu2.ne'),
      div_le_iff₀ (mul_pos (pow_pos hu1 5) (pow_pos hu2 5))]
    have hnum : 1 * (1 - y * (1 / 4)) ^ 5 + (1 + y * (1 / 4)) ^ 5 * 1 =
        2 + 5 / 4 * y ^ 2 + 5 / 128 * (y ^ 2) ^ 2 := by ring
    have hden : (1 + y * (1 / 4)) ^ 5 * (1 - y * (1 / 4)) ^ 5 =
        (1 - y ^ 2 / 16) ^ 5 := by ring
    rw [hnum, hden]
    have hc5 : 1 - 5 / 16 * y ^ 2 ≤ (1 - y ^ 2 / 16) ^ 5 := by
      have : (1 - y ^ 2 / 16) ^ 5 - (1 - 5 / 16 * y ^ 2) =
          (y ^ 2) ^ 2 * ((10 / 256 - 10 / 4096 * y ^ 2) +
            (y ^ 2) ^ 2 * (5 / 65536 - 1 / 1048576 * y ^ 2)) := by ring
      nlinarith [sq_nonneg (y ^ 2), sq_nonneg ((y ^ 2) ^ 2)]
    nlinarith [sq_nonneg (y ^ 2)]

private lemma sextic_weighted_upper {w a : ℝ} (hw : 0 < w) (ha0 : 0 ≤ a) (haw : a ≤ w) :
    w * fPhi (a / w) ≤ a ^ 2 / w + a ^ 4 / (6 * w ^ 3) + 7 / 30 * a ^ 6 / w ^ 5 := by
  have ht : |a / w| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg ha0 hw.le)]
    exact div_le_one_of_le₀ haw hw.le
  have h := mul_le_mul_of_nonneg_left (fPhi_upper_sextic ht) hw.le
  have hexp : w * ((a / w) ^ 2 + (a / w) ^ 4 / 6 + 7 / 30 * (a / w) ^ 6) =
      a ^ 2 / w + a ^ 4 / (6 * w ^ 3) + 7 / 30 * a ^ 6 / w ^ 5 := by
    field_simp [hw.ne']
  linarith

private lemma tsirelson_L1_bound {x y α₀ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hα₀_pos : 0 < α₀) (hα₀_hi : α₀ < 5 / 7)
    (hα₀_sq : α₀ ^ 2 = 1 / 2) :
    (1 + y * (1 / 4)) * fPhi (x * α₀ / (1 + y * (1 / 4))) +
      (1 - y * (1 / 4)) * fPhi (x * α₀ / (1 - y * (1 / 4))) ≤
      x ^ 2 + x ^ 4 / 6 + 1 / 2 * y ^ 2 := by
  obtain ⟨hu_sum1, hu_sum3, hu_sum5⟩ := inv_pow_quarter_bounds hy0 hy1
  set u1 := 1 + y * (1 / 4)
  set u2 := 1 - y * (1 / 4)
  have hu1_pos : 1 ≤ u1 := by dsimp [u1]; linarith
  have hu2_pos : 3 / 4 ≤ u2 := by dsimp [u2]; linarith
  have hs1 := sextic_weighted_upper (w := u1) (a := x * α₀) (by linarith) (by positivity)
    (by nlinarith)
  have hs2 := sextic_weighted_upper (w := u2) (a := x * α₀) (by linarith) (by positivity)
    (by nlinarith)
  clear_value u1 u2
  have hxa2 : (x * α₀) ^ 2 = x ^ 2 / 2 := by rw [mul_pow, hα₀_sq]; ring
  have hxa4 : (x * α₀) ^ 4 = x ^ 4 / 4 := by
    calc (x * α₀) ^ 4 = ((x * α₀) ^ 2) ^ 2 := by ring
      _ = x ^ 4 / 4 := by rw [hxa2]; ring
  have hxa6 : (x * α₀) ^ 6 = x ^ 6 / 8 := by
    calc (x * α₀) ^ 6 = ((x * α₀) ^ 2) ^ 3 := by ring
      _ = x ^ 6 / 8 := by rw [hxa2]; ring
  have hcomb : (x * α₀) ^ 2 / u1 + (x * α₀) ^ 4 / (6 * u1 ^ 3) +
        7 / 30 * (x * α₀) ^ 6 / u1 ^ 5 +
      ((x * α₀) ^ 2 / u2 + (x * α₀) ^ 4 / (6 * u2 ^ 3) +
        7 / 30 * (x * α₀) ^ 6 / u2 ^ 5) =
      (x ^ 2 / 2) * (1 / u1 + 1 / u2) + (x ^ 4 / 24) * (1 / u1 ^ 3 + 1 / u2 ^ 3) +
        (7 * x ^ 6 / 240) * (1 / u1 ^ 5 + 1 / u2 ^ 5) := by
    rw [hxa2, hxa4, hxa6]; ring
  have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
  have hx4_le1 : x ^ 4 ≤ 1 := by nlinarith [sq_nonneg x]
  have hx6_lex4 : x ^ 6 ≤ x ^ 4 := by
    have : x ^ 4 - x ^ 6 = x ^ 4 * (1 - x ^ 2) := by ring
    nlinarith [sq_nonneg (x ^ 2)]
  have hx6_le1 : x ^ 6 ≤ 1 := hx6_lex4.trans hx4_le1
  have ht_q := mul_le_mul_of_nonneg_left hu_sum1 (show 0 ≤ x ^ 2 / 2 by positivity)
  have ht_c := mul_le_mul_of_nonneg_left hu_sum3 (show 0 ≤ x ^ 4 / 24 by positivity)
  have ht_s := mul_le_mul_of_nonneg_left hu_sum5 (show 0 ≤ 7 * x ^ 6 / 240 by positivity)
  have hy_coeff := mul_le_mul_of_nonneg_right
    (show x ^ 2 / 15 + x ^ 4 / 12 + 49 / 240 * x ^ 6 ≤ 1 / 2 by linarith) (sq_nonneg y)
  linarith [sq_nonneg (x ^ 2)]

private lemma tsirelson_L2_bound {x y α₀ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hα₀_pos : 0 < α₀) (hα₀_hi : α₀ < 5 / 7)
    (hα₀_sq : α₀ ^ 2 = 1 / 2) :
    (1 + x * α₀) * fPhi (y * (1 / 4) / (1 + x * α₀)) +
      (1 - x * α₀) * fPhi (y * (1 / 4) / (1 - x * α₀)) ≤
      1 / 4 * y ^ 2 + 1 / 6 * y ^ 4 := by
  set v1 := 1 + x * α₀
  set v2 := 1 - x * α₀
  have hv1_pos : 1 ≤ v1 := by dsimp [v1]; nlinarith
  have hv2_pos : 2 / 7 ≤ v2 := by dsimp [v2]; nlinarith
  have hs3 := sextic_weighted_upper (w := v1) (a := y * (1 / 4)) (by linarith)
    (by positivity) (by linarith)
  have hs4 := sextic_weighted_upper (w := v2) (a := y * (1 / 4)) (by linarith)
    (by positivity) (by linarith)
  have hv_sum1 : 1 / v1 + 1 / v2 ≤ 4 := by
    have hv_prod : 1 / 2 ≤ v1 * v2 := by
      have hv_eq : v1 * v2 = 1 - x ^ 2 * α₀ ^ 2 := by dsimp [v1, v2]; ring
      rw [hv_eq, hα₀_sq]
      nlinarith [show x ^ 2 ≤ 1 by nlinarith]
    rw [div_add_div _ _ (by linarith) (by linarith), div_le_iff₀ (by linarith)]
    have : 1 * v2 + v1 * 1 = 2 := by dsimp [v1, v2]; ring
    linarith
  clear_value v1 v2
  have hv1_inv3 : 1 / v1 ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hv1_pos) (by positivity)
  have hv1_inv5 : 1 / v1 ^ 5 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hv1_pos) (by positivity)
  have hv2_inv : 1 / v2 ≤ 7 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hv2_inv3 : 1 / v2 ^ 3 ≤ 343 / 8 := by
    rw [← one_div_pow, show (343 : ℝ) / 8 = (7 / 2) ^ 3 by norm_num]
    exact pow_le_pow_left₀ (by positivity) hv2_inv 3
  have hv2_inv5 : 1 / v2 ^ 5 ≤ 16807 / 32 := by
    rw [← one_div_pow, show (16807 : ℝ) / 32 = (7 / 2) ^ 5 by norm_num]
    exact pow_le_pow_left₀ (by positivity) hv2_inv 5
  have hcomb : (y * (1 / 4)) ^ 2 / v1 + (y * (1 / 4)) ^ 4 / (6 * v1 ^ 3) +
        7 / 30 * (y * (1 / 4)) ^ 6 / v1 ^ 5 +
      ((y * (1 / 4)) ^ 2 / v2 + (y * (1 / 4)) ^ 4 / (6 * v2 ^ 3) +
        7 / 30 * (y * (1 / 4)) ^ 6 / v2 ^ 5) =
      (y ^ 2 / 16) * (1 / v1 + 1 / v2) + (y ^ 4 / 1536) * (1 / v1 ^ 3 + 1 / v2 ^ 3) +
        (7 * y ^ 6 / 122880) * (1 / v1 ^ 5 + 1 / v2 ^ 5) := by ring
  have hy6_ley4 : y ^ 6 ≤ y ^ 4 := by
    have : y ^ 4 - y ^ 6 = y ^ 4 * (1 - y ^ 2) := by ring
    nlinarith [sq_nonneg (y ^ 2), show y ^ 2 ≤ 1 by nlinarith]
  have ht_q := mul_le_mul_of_nonneg_left hv_sum1 (show 0 ≤ y ^ 2 / 16 by positivity)
  have ht_c := mul_le_mul_of_nonneg_left
    (show 1 / v1 ^ 3 + 1 / v2 ^ 3 ≤ 351 / 8 by linarith)
    (show 0 ≤ y ^ 4 / 1536 by positivity)
  have ht_s := mul_le_mul_of_nonneg_left
    (show 1 / v1 ^ 5 + 1 / v2 ^ 5 ≤ 16839 / 32 by linarith)
    (show 0 ≤ 7 * y ^ 6 / 122880 by positivity)
  linarith [show 0 ≤ y ^ 4 by positivity]

private lemma tsirelson_summed_poly_bound {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let α₀ := 1 / Real.sqrt 2
    let γ₀ := (1 / 4 : ℝ)
    (1 + y * γ₀) * fPhi (x * α₀ / (1 + y * γ₀)) +
      (1 - y * γ₀) * fPhi (x * α₀ / (1 - y * γ₀)) +
      (1 + x * α₀) * fPhi (y * γ₀ / (1 + x * α₀)) +
      (1 - x * α₀) * fPhi (y * γ₀ / (1 - x * α₀)) ≤ fPhi x + fPhi y := by
  intro α₀ γ₀
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lo : (7 : ℝ) / 5 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hα₀_pos : 0 < α₀ := div_pos one_pos hsqrt_pos
  have hα₀_hi : α₀ < 5 / 7 := by
    dsimp [α₀]; rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  have hα₀_sq : α₀ ^ 2 = 1 / 2 := by
    dsimp [α₀]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  clear_value α₀
  dsimp only [γ₀]
  have hL1 := tsirelson_L1_bound hx0 hx1 hy0 hy1 hα₀_pos hα₀_hi hα₀_sq
  have hL2 := tsirelson_L2_bound hx0 hx1 hy0 hy1 hα₀_pos hα₀_hi hα₀_sq
  have hfx := fPhi_lower_quartic (t := x) (abs_le.mpr ⟨by linarith, hx1⟩)
  have hfy := fPhi_lower_quartic (t := y) (abs_le.mpr ⟨by linarith, hy1⟩)
  linarith [sq_nonneg y]

/-- On the two-parameter slice point `isotropicBox3 (1 / √2) (1 / 4)` with
$\beta(\mathcal{A}, \mathcal{B}) = \beta_Q$ (Tsirelson's bound) and
$\beta(\mathcal{B}, \mathcal{E}) = 5/8 > 1/2$, the individual-attack DIQKD security condition
$h_2(\beta(\mathcal{A}, \mathcal{B})) < 3 - 4\beta(\mathcal{B}, \mathcal{E})$ fails, yet the
literal summed tripartite information causality inequality Eq. (11) holds for **every** pair of
binary symmetric channel noise rates $\varepsilon_1, \varepsilon_2 \in [0, 1]$, proving that the
summed inequality alone justifies neither Result 1 nor Result 2 without the per-sender refinement.
-/
theorem summed_tripartiteIC_holds_on_tsirelson_slice :
    let α₀ := 1 / Real.sqrt 2
    let γ₀ := (1 / 4 : ℝ)
    ∃ hp : IsTripartiteCorr (isotropicBox3 α₀ γ₀),
      chshAB (isotropicBox3 α₀ γ₀) = tsirelsonBound ∧
      chshBE (isotropicBox3 α₀ γ₀) = 5 / 8 ∧
      ¬ (bitEntropy (chshAB (isotropicBox3 α₀ γ₀)) <
          3 - 4 * chshBE (isotropicBox3 α₀ γ₀)) ∧
      ∀ (ε₁ ε₂ : ℝ) (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1),
        let P (j : Fin 2) := (tripartiteRACPMF (isotropicBox3 α₀ γ₀) hp (roundInput j)
          ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
        let lhs := ∑ k : Fin 2, ∑ j : Fin 2,
          mutualInfoBits (pX k j) (fun s ↦ (pX (1 - k) j s, pM'1 s, pM'2 s, pGuess s)) (P j)
        lhs ≤ infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1) +
            infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1) ∧
          lhs ≤ 2 - (bitEntropy (1 - ε₁) + bitEntropy (1 - ε₂)) := by
  intro α₀ γ₀
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lo : (7 : ℝ) / 5 < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hα₀ : 0 ≤ α₀ := div_nonneg zero_le_one hsqrt_pos.le
  have hγ₀ : 0 ≤ γ₀ := by dsimp [γ₀]; norm_num
  have hα₀_hi : α₀ < 5 / 7 := by
    dsimp [α₀]; rw [div_lt_div_iff₀ hsqrt_pos (by norm_num)]; linarith
  have hsum : α₀ + γ₀ ≤ 1 := by dsimp [γ₀]; linarith
  let hp := isTripartiteCorr_isotropicBox3 hα₀ hγ₀ hsum
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · rw [chshAB_isotropicBox3, tsirelsonBound_def]
  · rw [chshBE_isotropicBox3]; dsimp [γ₀]; norm_num
  · rw [chshAB_isotropicBox3, chshBE_isotropicBox3, not_lt]
    dsimp only [γ₀]
    have hbit : bitEntropy ((1 + α₀) / 2) = 1 - fPhi α₀ / (2 * Real.log 2) := by
      linarith [phiInfo_def α₀, phiInfo_eq_fPhi_div α₀]
    have hα₀_sq : α₀ ^ 2 = 1 / 2 := by
      dsimp [α₀]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hf := fPhi_upper_rational (t := α₀) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hf_val : α₀ ^ 2 + α₀ ^ 4 / (6 * (1 - α₀ ^ 2)) = 7 / 12 := by
      have hα₀_4 : α₀ ^ 4 = (α₀ ^ 2) ^ 2 := by ring
      rw [hα₀_4, hα₀_sq]; norm_num
    have h2log : 4 / 3 < 2 * Real.log 2 := by linarith [two_thirds_lt_log_two]
    have hdiv : fPhi α₀ / (2 * Real.log 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  · intro ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1 P lhs
    have hcap_eq : infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1) +
        infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1) =
        2 - (bitEntropy (1 - ε₁) + bitEntropy (1 - ε₂)) := by
      rw [← phiInfo_eq_infoCapacity_bsc hε₁0 hε₁1, ← phiInfo_eq_infoCapacity_bsc hε₂0 hε₂1,
        phiInfo_def, phiInfo_def,
        show (1 + (1 - 2 * ε₁)) / 2 = 1 - ε₁ by ring,
        show (1 + (1 - 2 * ε₂)) / 2 = 1 - ε₂ by ring]
      ring
    suffices hle : lhs ≤ infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1) +
        infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1) from ⟨hle, hcap_eq ▸ hle⟩
    set c₁ := 1 - 2 * ε₁
    set c₂ := 1 - 2 * ε₂
    set x := |c₁|
    set y := |c₂|
    have hx0 : 0 ≤ x := abs_nonneg c₁
    have hx1 : x ≤ 1 := abs_le.mpr ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
    have hy0 : 0 ≤ y := abs_nonneg c₂
    have hy1 : y ≤ 1 := abs_le.mpr ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
    have hm0 : ∀ j : Fin 2,
        mutualInfoBits (pX 0 j) (fun s ↦ (pX 1 j s, pM'1 s, pM'2 s, pGuess s)) (P j) =
          (weightedPhi (1 + c₂ * γ₀) (c₁ * α₀) + weightedPhi (1 - c₂ * γ₀) (c₁ * α₀)) / 2 :=
      fun j ↦ isotropicBox3_protocol_mi_sender0 hα₀ hγ₀ hsum hε₁0 hε₁1 hε₂0 hε₂1 j
    have hm1 : ∀ j : Fin 2,
        mutualInfoBits (pX 1 j) (fun s ↦ (pX 0 j s, pM'1 s, pM'2 s, pGuess s)) (P j) =
          (weightedPhi (1 + c₁ * α₀) (c₂ * γ₀) + weightedPhi (1 - c₁ * α₀) (c₂ * γ₀)) / 2 :=
      fun j ↦ isotropicBox3_protocol_mi_sender1 hα₀ hγ₀ hsum hε₁0 hε₁1 hε₂0 hε₂1 j
    have hlhs_eq : lhs =
        (weightedPhi (1 + y * γ₀) (x * α₀) + weightedPhi (1 - y * γ₀) (x * α₀)) +
          (weightedPhi (1 + x * α₀) (y * γ₀) + weightedPhi (1 - x * α₀) (y * γ₀)) := by
      dsimp only [lhs]
      rw [Fin.sum_univ_two, show (1 : Fin 2) - 0 = 1 by decide,
        show (1 : Fin 2) - 1 = 0 by decide, Fin.sum_univ_two, Fin.sum_univ_two,
        hm0 0, hm0 1, hm1 0, hm1 1]
      clear hm0 hm1
      clear_value P lhs hp
      have h1 := weightedPhi_symm_abs (c₂ * γ₀) (c₁ * α₀)
      have h2 := weightedPhi_symm_abs (c₁ * α₀) (c₂ * γ₀)
      rw [abs_mul, abs_mul, abs_of_nonneg hγ₀, abs_of_nonneg hα₀] at h1
      rw [abs_mul, abs_mul, abs_of_nonneg hα₀, abs_of_nonneg hγ₀] at h2
      change (weightedPhi (1 + c₂ * γ₀) (c₁ * α₀) + weightedPhi (1 - c₂ * γ₀) (c₁ * α₀)) / 2 +
          (weightedPhi (1 + c₂ * γ₀) (c₁ * α₀) + weightedPhi (1 - c₂ * γ₀) (c₁ * α₀)) / 2 +
          ((weightedPhi (1 + c₁ * α₀) (c₂ * γ₀) + weightedPhi (1 - c₁ * α₀) (c₂ * γ₀)) / 2 +
            (weightedPhi (1 + c₁ * α₀) (c₂ * γ₀) + weightedPhi (1 - c₁ * α₀) (c₂ * γ₀)) / 2) =
        (weightedPhi (1 + y * γ₀) (x * α₀) + weightedPhi (1 - y * γ₀) (x * α₀)) +
          (weightedPhi (1 + x * α₀) (y * γ₀) + weightedPhi (1 - x * α₀) (y * γ₀))
      linarith
    clear hm0 hm1
    clear_value P lhs hp
    have hrhs_eq : infoCapacity (binarySymmetricChannel ε₁ hε₁0 hε₁1) +
        infoCapacity (binarySymmetricChannel ε₂ hε₂0 hε₂1) =
        (fPhi x + fPhi y) / (2 * Real.log 2) := by
      rw [← phiInfo_eq_infoCapacity_bsc hε₁0 hε₁1, ← phiInfo_eq_infoCapacity_bsc hε₂0 hε₂1]
      change phiInfo c₁ + phiInfo c₂ = _
      rw [← phiInfo_abs c₁, ← phiInfo_abs c₂, phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div]
      ring
    have hw1 : 0 < 1 + y * γ₀ := by dsimp [γ₀]; linarith
    have hw2 : 0 < 1 - y * γ₀ := by dsimp [γ₀]; linarith
    have hw3 : 0 < 1 + x * α₀ := by nlinarith
    have hw4 : 0 < 1 - x * α₀ := by nlinarith
    have h2log_pos : 0 < 2 * Real.log 2 := by linarith [log_two_pos_slice]
    have h2log_ne : 2 * Real.log 2 ≠ 0 := h2log_pos.ne'
    rw [hlhs_eq, hrhs_eq, weightedPhi_of_ne_zero hw1.ne', weightedPhi_of_ne_zero hw2.ne',
      weightedPhi_of_ne_zero hw3.ne', weightedPhi_of_ne_zero hw4.ne',
      phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div, phiInfo_eq_fPhi_div]
    have hdiv : (1 + y * γ₀) * (fPhi (x * α₀ / (1 + y * γ₀)) / (2 * Real.log 2)) +
          (1 - y * γ₀) * (fPhi (x * α₀ / (1 - y * γ₀)) / (2 * Real.log 2)) +
          ((1 + x * α₀) * (fPhi (y * γ₀ / (1 + x * α₀)) / (2 * Real.log 2)) +
            (1 - x * α₀) * (fPhi (y * γ₀ / (1 - x * α₀)) / (2 * Real.log 2))) =
        ((1 + y * γ₀) * fPhi (x * α₀ / (1 + y * γ₀)) +
          (1 - y * γ₀) * fPhi (x * α₀ / (1 - y * γ₀)) +
          (1 + x * α₀) * fPhi (y * γ₀ / (1 + x * α₀)) +
          (1 - x * α₀) * fPhi (y * γ₀ / (1 - x * α₀))) / (2 * Real.log 2) := by
      field_simp [h2log_ne]; ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right (tsirelson_summed_poly_bound hx0 hx1 hy0 hy1) h2log_pos.le

end SummedTripartiteICAtTsirelson

end Papers.arxiv_2405_20115

end
