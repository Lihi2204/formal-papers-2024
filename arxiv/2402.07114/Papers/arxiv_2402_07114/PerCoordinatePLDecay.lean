module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Naman Agarwal, Sujay
   Sanghavi, Inderjit S. Dhillon, "Towards Quantifying the Preconditioning Effect of Adam",
   arXiv:2402.07114 (v1), https://arxiv.org/abs/2402.07114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07114.PerCoordinatePL

import Papers.arxiv_2402_07114.ScalarDecay

/-!
# Two-Stage Decay for Adam Under Per-Coordinate Smoothness and PL

Continuous-descent duration and two-stage decay lemmas (`lem2-dec15`, `lem1-dec15`) for Adam
without momentum under per-coordinate smoothness and smoothness-dependent global PL in Das,
Agarwal, Sanghavi, and Dhillon, *Towards Quantifying the Preconditioning Effect of Adam*
(`arXiv:2402.07114v1`, 2024).

## Main declarations

- `Papers.«arxiv-2402.07114».initScale`, `Papers.«arxiv-2402.07114».initScale_def`:
  initial step-size admissibility scale.
- `Papers.«arxiv-2402.07114».lem2_dec15`: continuous-descent duration and step-size
  admissibility (`lem2-dec15`).
- `Papers.«arxiv-2402.07114».lem1_dec15`: two-stage decay for Adam without momentum
  (`lem1-dec15`).

## Source correspondence

- `lem1-dec15`, `lem2-dec15` (`main-adam.tex`, lines 1427–1663): `initScale`, `lem2_dec15`,
  `lem1_dec15`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_07114

open Finset
open scoped RealInnerProductSpace

/-! ### Continuous-descent duration and two-stage decay (`lem2-dec15`, `lem1-dec15`) -/

section TwoStageAdamDecay

private lemma max_div_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) :
    max a b / c = max (a / c) (b / c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hc)]

private def lineSubopt {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  f x0 - sInf (Set.range fun h : ℝ ↦ f (x0 + h • EuclideanSpace.single i 1))

private lemma lineSubopt_le {d : ℕ} {fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfStar : ∀ z, fStar ≤ f z) (x0 : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    lineSubopt f x0 i ≤ f x0 - fStar :=
  sub_le_sub_left (le_csInf (Set.range_nonempty _) fun _ ⟨_, hr⟩ ↦ hr ▸ hfStar _) (f x0)

private def maxLineSubopt {d : ℕ} [NeZero d] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun i ↦ lineSubopt f x0 i

/-- Initial step-size admissibility scale
`max (min_i (grad x0 i)² / L i²) (phi² / lMax L²)`. -/
def initScale {d : ℕ} [NeZero d] (L : Fin d → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (phi : ℝ) : ℝ :=
  max (Finset.inf' Finset.univ Finset.univ_nonempty fun i ↦ (grad x0 i) ^ 2 / L i ^ 2)
    (phi ^ 2 / lMax L ^ 2)

/-- Definitional formula for `initScale`. -/
theorem initScale_def {d : ℕ} [NeZero d] (L : Fin d → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (phi : ℝ) :
    initScale L grad x0 phi =
      max (Finset.inf' Finset.univ Finset.univ_nonempty fun i ↦ (grad x0 i) ^ 2 / L i ^ 2)
        (phi ^ 2 / lMax L ^ 2) := rfl

private lemma initScale_le_coord {d : ℕ} [NeZero d] (L : Fin d → ℝ)
    (grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (phi : ℝ) (hL : ∀ i, 0 < L i) (i : Fin d) :
    initScale L grad x0 phi ≤ max ((grad x0 i) ^ 2) (phi ^ 2) / L i ^ 2 := by
  have h1 := Finset.inf'_le (fun j ↦ (grad x0 j) ^ 2 / L j ^ 2) (Finset.mem_univ i)
  have h2 : phi ^ 2 / lMax L ^ 2 ≤ phi ^ 2 / L i ^ 2 :=
    div_le_div_of_nonneg_left (sq_nonneg phi) (sq_pos_of_pos (hL i))
      (pow_le_pow_left₀ (hL i).le (le_lMax L i) 2)
  rw [initScale_def, max_div_of_nonneg (sq_nonneg (L i))]
  exact max_le_max h1 h2

/-- Continuous-descent duration and step-size admissibility (`lem2-dec15`):
for all `k ≤ KtildeR`, `α^2 ≤ initScale * δ_k^2` and
`α * √(μ̃ * (1 - β₂)) * β₂^(-(k+1)/2) / (2 * √Δ₀) ≤ 1`. -/
theorem lem2_dec15 {d : ℕ} [NeZero d] {L : Fin d → ℝ} {μTilde fStar phi alpha beta2 : ℝ}
    {delta : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad) (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (hΔ0 : 0 < f x0 - fStar) (hphi : 0 ≤ phi)
    (hphi_le : phi ≤ Real.sqrt (2 * lMin L * (f x0 - fStar)))
    (hα_pos : 0 < alpha) (hα_le : alpha ≤ Real.sqrt ((f x0 - fStar) / μTilde))
    (hβ2 : beta2 = 1 - alpha ^ 2 * μTilde / (16 * (f x0 - fStar)))
    (hδ : ∀ k, delta k = beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2)))
    (hM_pos : 0 < max (Finset.inf' Finset.univ Finset.univ_nonempty
      fun i ↦ (grad x0 i) ^ 2 / L i ^ 2) (phi ^ 2 / lMax L ^ 2)) :
    let Minit : ℝ := max (Finset.inf' Finset.univ Finset.univ_nonempty
      fun i ↦ (grad x0 i) ^ 2 / L i ^ 2) (phi ^ 2 / lMax L ^ 2)
    beta2 ∈ Set.Ioo (1 / 2) 1 ∧ Minit ≤ 2 * (f x0 - fStar) / μTilde ∧
      ∀ k : ℕ,
        (k : ℝ) ≤ Real.log (Minit / (2 * (1 - beta2) * alpha ^ 2)) / Real.log (1 / beta2) →
        alpha ^ 2 ≤ Minit * (delta k) ^ 2 ∧
          alpha * Real.sqrt (μTilde * (1 - beta2)) * beta2 ^ (-(((k : ℝ) + 1) / 2)) /
            (2 * Real.sqrt (f x0 - fStar)) ≤ 1 := by
  intro Minit
  have hμ := hpl.pos
  have h1sub : 1 - beta2 = alpha ^ 2 * μTilde / (16 * (f x0 - fStar)) := by rw [hβ2]; ring
  have h1sub_pos : 0 < 1 - beta2 := by rw [h1sub]; positivity
  have hα_sq : alpha ^ 2 ≤ (f x0 - fStar) / μTilde := by
    have h := pow_le_pow_left₀ hα_pos.le hα_le 2
    rwa [Real.sq_sqrt (div_pos hΔ0 hμ).le] at h
  have h1sub_le : 1 - beta2 ≤ 1 / 16 := by
    rw [h1sub, div_le_iff₀ (by positivity)]
    linarith only [(le_div_iff₀ hμ).mp hα_sq]
  have hβ2_half : 1 / 2 < beta2 := by linarith only [h1sub_le]
  have hβ2_pos : 0 < beta2 := by linarith only [hβ2_half]
  have hβ2_lt : beta2 < 1 := by linarith only [h1sub_pos]
  have hM_le : Minit ≤ 2 * (f x0 - fStar) / μTilde := by
    refine max_le ?_ ?_
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin d))).trans ?_
      have hg := lem12_jan18 hsm hpl.le_apply x0 0
      have hdiv1 : (grad x0 0) ^ 2 / L 0 ^ 2 ≤ 2 * (f x0 - fStar) / L 0 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (hpl.coord_pos 0)) (hpl.coord_pos 0)]
        have hL0 := hpl.coord_pos 0
        calc
          (grad x0 0) ^ 2 * L 0 ≤ (2 * L 0 * (f x0 - fStar)) * L 0 :=
            mul_le_mul_of_nonneg_right hg hL0.le
          _ = 2 * (f x0 - fStar) * L 0 ^ 2 := by ring
      exact hdiv1.trans (div_le_div_of_nonneg_left (by positivity) hμ
        (hpl.le_lMin.trans (lMin_le L 0)))
    · have hphi_sq : phi ^ 2 ≤ 2 * lMin L * (f x0 - fStar) := by
        have h := pow_le_pow_left₀ hphi hphi_le 2
        rwa [Real.sq_sqrt (mul_nonneg (mul_nonneg two_pos.le hpl.lMin_pos.le) hΔ0.le)] at h
      have hne : lMax L ≠ 0 := hpl.lMax_pos.ne'
      calc
        phi ^ 2 / lMax L ^ 2 ≤ (2 * lMin L * (f x0 - fStar)) / lMax L ^ 2 :=
          div_le_div_of_nonneg_right hphi_sq (sq_nonneg _)
        _ ≤ (2 * lMax L * (f x0 - fStar)) / lMax L ^ 2 := by gcongr; exact lMin_le_lMax L
        _ = 2 * (f x0 - fStar) / lMax L := by field_simp
        _ ≤ 2 * (f x0 - fStar) / μTilde :=
          div_le_div_of_nonneg_left (by positivity) hμ (hpl.le_lMin.trans (lMin_le_lMax L))
  refine ⟨⟨hβ2_half, hβ2_lt⟩, hM_le, fun k hk ↦ ?_⟩
  have hlog_pos : 0 < Real.log (1 / beta2) := Real.log_pos ((one_lt_div hβ2_pos).mpr hβ2_lt)
  have hmul :
      (k : ℝ) * Real.log (1 / beta2) ≤ Real.log (Minit / (2 * (1 - beta2) * alpha ^ 2)) :=
    (le_div_iff₀ hlog_pos).mp hk
  have hδ_sq : (delta k) ^ 2 = beta2 ^ k / (2 * (1 - beta2)) := by
    rw [hδ k, div_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hβ2_pos.le]
    push_cast; rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hstep : alpha ^ 2 ≤ Minit * (delta k) ^ 2 := by
    rw [hδ_sq]
    have harg_pos : 0 < Minit / (2 * (1 - beta2) * alpha ^ 2) := by positivity
    have hexp : (beta2 ^ k)⁻¹ ≤ Minit / (2 * (1 - beta2) * alpha ^ 2) := by
      have hle := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log harg_pos, Real.exp_nat_mul, Real.exp_log (div_pos one_pos hβ2_pos)] at hle
      simpa only [one_div, inv_pow] using hle
    have hpow_ne : beta2 ^ k ≠ 0 := (pow_pos hβ2_pos k).ne'
    have h1s_ne : 1 - beta2 ≠ 0 := h1sub_pos.ne'
    have ha_ne : alpha ≠ 0 := hα_pos.ne'
    have hmul2 := mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ beta2 ^ k * alpha ^ 2)
    calc
      alpha ^ 2 = (beta2 ^ k)⁻¹ * (beta2 ^ k * alpha ^ 2) := by field_simp
      _ ≤ Minit / (2 * (1 - beta2) * alpha ^ 2) * (beta2 ^ k * alpha ^ 2) := hmul2
      _ = Minit * (beta2 ^ k / (2 * (1 - beta2))) := by field_simp
  refine ⟨hstep, ?_⟩
  have h132 : alpha ^ 2 ≤ (f x0 - fStar) * beta2 ^ k / (μTilde * (1 - beta2)) := by
    rw [hδ_sq] at hstep
    have hμne : μTilde ≠ 0 := hμ.ne'
    have h1sne : 1 - beta2 ≠ 0 := h1sub_pos.ne'
    calc
      alpha ^ 2 ≤ Minit * (beta2 ^ k / (2 * (1 - beta2))) := hstep
      _ ≤ (2 * (f x0 - fStar) / μTilde) * (beta2 ^ k / (2 * (1 - beta2))) := by gcongr
      _ = (f x0 - fStar) * beta2 ^ k / (μTilde * (1 - beta2)) := by field_simp
  have h217 : alpha ^ 2 ≤ 4 * (f x0 - fStar) * beta2 ^ (k + 1) / (μTilde * (1 - beta2)) := by
    have hpow : beta2 ^ k ≤ 2 * beta2 ^ (k + 1) := by
      rw [pow_succ']
      linarith only [mul_le_mul_of_nonneg_right hβ2_half.le (pow_nonneg hβ2_pos.le k)]
    have hnn : 0 ≤ (f x0 - fStar) * beta2 ^ (k + 1) := by positivity
    refine h132.trans (div_le_div_of_nonneg_right ?_ (mul_pos hμ h1sub_pos).le)
    calc
      (f x0 - fStar) * beta2 ^ k ≤ (f x0 - fStar) * (2 * beta2 ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hpow hΔ0.le
      _ ≤ 4 * (f x0 - fStar) * beta2 ^ (k + 1) := by linarith only [hnn]
  have hsq : (alpha * Real.sqrt (μTilde * (1 - beta2)) * beta2 ^ (-(((k : ℝ) + 1) / 2)) /
      (2 * Real.sqrt (f x0 - fStar))) ^ 2 ≤ 1 ^ 2 := by
    have hrpow : (beta2 ^ (-(((k : ℝ) + 1) / 2))) ^ 2 = (beta2 ^ (k + 1))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hβ2_pos.le]
      push_cast
      rw [show (-(((k : ℝ) + 1) / 2)) * 2 = -((k : ℝ) + 1) by ring, Real.rpow_neg hβ2_pos.le,
        Real.rpow_add_one hβ2_pos.ne', Real.rpow_natCast, pow_succ]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hμ h1sub_pos).le, hrpow, mul_pow,
      Real.sq_sqrt hΔ0.le, one_pow, div_le_one (by positivity)]
    have hmul := (le_div_iff₀ (mul_pos hμ h1sub_pos)).mp h217
    have hpow_pos : 0 < beta2 ^ (k + 1) := pow_pos hβ2_pos (k + 1)
    calc
      alpha ^ 2 * (μTilde * (1 - beta2)) * (beta2 ^ (k + 1))⁻¹
        ≤ (4 * (f x0 - fStar) * beta2 ^ (k + 1)) * (beta2 ^ (k + 1))⁻¹ := by gcongr
      _ = 2 ^ 2 * (f x0 - fStar) := by rw [mul_assoc, mul_inv_cancel₀ hpow_pos.ne']; ring
  exact le_of_sq_le_sq hsq zero_le_one

private lemma adamNoMom_descent_step {d : ℕ} [NeZero d] {L : Fin d → ℝ}
    {μTilde fStar phi alpha beta2 : ℝ} {delta : ℕ → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)}
    (hsm : IsPerCoordSmooth L f grad) (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (hβ2_nn : 0 ≤ beta2) (hα_pos : 0 < alpha)
    {k : ℕ} (hk_adm : alpha ^ 2 ≤ initScale L grad x0 phi * (delta k) ^ 2) :
    let Δ := fun m ↦ f (adamNoMomIter grad alpha beta2 phi delta x0 m) - fStar
    let M := max (maxLineSubopt f x0) (phi ^ 2 / (2 * lMin L))
    let vhat := ∑ l ∈ Finset.range (k + 1), beta2 ^ (k - l) * Δ l
    0 < vhat + M * (delta k) ^ 2 ∧
      Δ (k + 1) ≤ (1 - alpha * Real.sqrt (μTilde / 2) / Real.sqrt (vhat + M * (delta k) ^ 2)) *
        Δ k := by
  intro Δ M vhat
  set xk := adamNoMomIter grad alpha beta2 phi delta x0 k
  set xk1 := adamNoMomIter grad alpha beta2 phi delta x0 (k + 1)
  have hL0 := hpl.coord_pos 0
  have hlMin := hpl.lMin_pos
  have hcoord_sq : ∀ i : Fin d,
      alpha ^ 2 * L i ^ 2 ≤ max ((grad x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2 := fun i ↦ by
    have hi := hk_adm.trans (mul_le_mul_of_nonneg_right
      (initScale_le_coord L grad x0 phi hpl.coord_pos i) (sq_nonneg (delta k)))
    exact (le_div_iff₀ (sq_pos_of_pos (hpl.coord_pos i))).mp
      (by simpa only [div_mul_eq_mul_div] using hi)
  have hden_M_pos : 0 < vhat + M * (delta k) ^ 2 := by
    have hmax : max ((grad x0 0) ^ 2) (phi ^ 2) / (2 * L 0) ≤ M := by
      rw [max_div_of_nonneg (mul_pos two_pos hL0).le]
      refine max_le_max ?_ (div_le_div_of_nonneg_left (sq_nonneg phi) (mul_pos two_pos hlMin)
        (mul_le_mul_of_nonneg_left (lMin_le L 0) two_pos.le))
      have hline0 : (grad x0 0) ^ 2 / (2 * L 0) ≤ lineSubopt f x0 0 :=
        (div_le_iff₀ (mul_pos two_pos hL0)).mpr
          ((lem12_jan18_line hsm hpl.le_apply x0 0).2.trans_eq (mul_comm _ _))
      exact hline0.trans
        (Finset.le_sup' (fun j ↦ lineSubopt f x0 j) (Finset.mem_univ (0 : Fin d)))
    have h0' : alpha ^ 2 * L 0 / 2 ≤ M * (delta k) ^ 2 := by
      have hne : L 0 ≠ 0 := hL0.ne'
      calc
        alpha ^ 2 * L 0 / 2 = (alpha ^ 2 * L 0 ^ 2) / (2 * L 0) := by field_simp
        _ ≤ (max ((grad x0 0) ^ 2) (phi ^ 2) * (delta k) ^ 2) / (2 * L 0) :=
          div_le_div_of_nonneg_right (hcoord_sq 0) (mul_pos two_pos hL0).le
        _ = (max ((grad x0 0) ^ 2) (phi ^ 2) / (2 * L 0)) * (delta k) ^ 2 := by ring
        _ ≤ M * (delta k) ^ 2 := mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
    have hvhat_nn : 0 ≤ vhat := Finset.sum_nonneg fun l _ ↦
      mul_nonneg (pow_nonneg hβ2_nn _) (hpl.sub_nonneg _)
    exact add_pos_of_nonneg_of_pos hvhat_nn ((by positivity : 0 < alpha ^ 2 * L 0 / 2).trans_le h0')
  refine ⟨hden_M_pos, ?_⟩
  let denom : Fin d → ℝ := fun i ↦
    Real.sqrt (adamPaperV grad alpha 0 beta2 phi delta x0 k i +
      max ((grad x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2)
  have hdenom_ge : ∀ i : Fin d, alpha * L i ≤ denom i := fun i ↦ by
    have hv_nn := adamPaperV_nonneg grad alpha 0 beta2 phi delta x0 hβ2_nn k i
    exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; linarith only [hv_nn, hcoord_sq i])
  have hdenom_pos : ∀ i : Fin d, 0 < denom i := fun i ↦
    (mul_pos hα_pos (hpl.coord_pos i)).trans_le (hdenom_ge i)
  have hdesc := lem11_jan18 hsm xk xk1
  have hstep_coord : ∀ i : Fin d, xk1 i - xk i = -alpha * grad xk i / denom i := fun i ↦ by
    have hsuc := adamNoMomIter_succ grad alpha beta2 phi delta x0 k i
    change xk1 i = xk i - alpha * grad xk i / denom i at hsuc
    rw [hsuc]; ring
  have hinner : ⟪grad xk, xk1 - xk⟫ = -alpha * ∑ i : Fin d, (grad xk i) ^ 2 / denom i := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsubi : (xk1 - xk) i = xk1 i - xk i := rfl
    rw [RCLike.inner_apply, conj_trivial, hsubi, hstep_coord i]; ring
  have hquad_term : (1 / 2 : ℝ) * ∑ i : Fin d, L i * (xk1 i - xk i) ^ 2 =
       (alpha ^ 2 / 2) * ∑ i : Fin d, L i * (grad xk i) ^ 2 / (denom i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hstep_coord i]; ring
  rw [hinner, hquad_term] at hdesc
  have hhalf : f xk1 - fStar ≤
      f xk - fStar - (alpha / 2) * ∑ i : Fin d, (grad xk i) ^ 2 / denom i := by
    have hsum_le : -alpha * ∑ i : Fin d, (grad xk i) ^ 2 / denom i +
        (alpha ^ 2 / 2) * ∑ i : Fin d, L i * (grad xk i) ^ 2 / (denom i) ^ 2 ≤
        -(alpha / 2) * ∑ i : Fin d, (grad xk i) ^ 2 / denom i := by
      rw [← sub_nonneg]
      have hid : -(alpha / 2) * ∑ i : Fin d, (grad xk i) ^ 2 / denom i -
          (-alpha * ∑ i : Fin d, (grad xk i) ^ 2 / denom i +
            (alpha ^ 2 / 2) * ∑ i : Fin d, L i * (grad xk i) ^ 2 / (denom i) ^ 2) =
          (alpha / 2) * ∑ i : Fin d, ((grad xk i) ^ 2 / denom i) *
            (1 - alpha * L i / denom i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdne : denom i ≠ 0 := (hdenom_pos i).ne'
        field_simp; ring
      rw [hid]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
        (div_nonneg (sq_nonneg _) (hdenom_pos i).le)
        (sub_nonneg.mpr ((div_le_one (hdenom_pos i)).mpr (hdenom_ge i))))
    linarith only [hdesc, hsum_le]
  have hdenom_le : ∀ i : Fin d,
      denom i ≤ Real.sqrt (2 * L i) * Real.sqrt (vhat + M * (delta k) ^ 2) := fun i ↦ by
    rw [← Real.sqrt_mul (mul_pos two_pos (hpl.coord_pos i)).le]
    refine Real.sqrt_le_sqrt ?_
    have hv_le : adamPaperV grad alpha 0 beta2 phi delta x0 k i ≤ 2 * L i * vhat := by
      rw [adamPaperV_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hg := lem12_jan18 hsm hpl.le_apply (adamNoMomIter grad alpha beta2 phi delta x0 l) i
      calc
        beta2 ^ (k - l) * (grad (adamNoMomIter grad alpha beta2 phi delta x0 l) i) ^ 2
          ≤ beta2 ^ (k - l) * (2 * L i * Δ l) :=
            mul_le_mul_of_nonneg_left hg (pow_nonneg hβ2_nn _)
        _ = 2 * L i * (beta2 ^ (k - l) * Δ l) := by ring
    have hmax_le : max ((grad x0 i) ^ 2) (phi ^ 2) ≤ 2 * L i * M := by
      have hg0 := (lem12_jan18_line hsm hpl.le_apply x0 i).2
      have h1 : (grad x0 i) ^ 2 ≤ 2 * L i * M := hg0.trans (mul_le_mul_of_nonneg_left
        ((Finset.le_sup' (fun j ↦ lineSubopt f x0 j) (Finset.mem_univ i)).trans (le_max_left _ _))
        (mul_pos two_pos (hpl.coord_pos i)).le)
      have hR_nn : 0 ≤ phi ^ 2 / (2 * lMin L) := by positivity
      have h2 : phi ^ 2 ≤ 2 * L i * M := by
        calc
          phi ^ 2 = 2 * lMin L * (phi ^ 2 / (2 * lMin L)) := by
            have hne : lMin L ≠ 0 := hlMin.ne'; field_simp
          _ ≤ 2 * L i * M := mul_le_mul (by linarith only [lMin_le L i]) (le_max_right _ _) hR_nn
            (mul_pos two_pos (hpl.coord_pos i)).le
      exact max_le h1 h2
    calc
      adamPaperV grad alpha 0 beta2 phi delta x0 k i +
          max ((grad x0 i) ^ 2) (phi ^ 2) * (delta k) ^ 2
        ≤ 2 * L i * vhat + (2 * L i * M) * (delta k) ^ 2 :=
          add_le_add hv_le (mul_le_mul_of_nonneg_right hmax_le (sq_nonneg _))
      _ = 2 * L i * (vhat + M * (delta k) ^ 2) := by ring
  have hsum_ge : (∑ i : Fin d, (grad xk i) ^ 2 / Real.sqrt (2 * L i)) /
      Real.sqrt (vhat + M * (delta k) ^ 2) ≤ ∑ i : Fin d, (grad xk i) ^ 2 / denom i := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hdenom_pos i) (hdenom_le i)
  have hpl_step : alpha * Real.sqrt (μTilde / 2) / Real.sqrt (vhat + M * (delta k) ^ 2) * Δ k ≤
      (alpha / 2) * ∑ i : Fin d, (grad xk i) ^ 2 / denom i := by
    have hμ := hpl.pos
    have hsqrt_eq : (alpha / 2) * Real.sqrt (2 * μTilde) = alpha * Real.sqrt (μTilde / 2) := by
      rw [show 2 * μTilde = 2 ^ 2 * (μTilde / 2) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq two_pos.le]; ring
    have hdiv_ge := (div_le_div_of_nonneg_right (hpl.sum_sq_div_sqrt_ge xk)
      (Real.sqrt_nonneg _)).trans hsum_ge
    calc
      alpha * Real.sqrt (μTilde / 2) / Real.sqrt (vhat + M * (delta k) ^ 2) * Δ k
        = (alpha / 2) * (Real.sqrt (2 * μTilde) * Δ k / Real.sqrt (vhat + M * (delta k) ^ 2)) := by
          rw [← hsqrt_eq]; ring
      _ ≤ (alpha / 2) * ∑ i : Fin d, (grad xk i) ^ 2 / denom i :=
          mul_le_mul_of_nonneg_left hdiv_ge (by positivity)
  change Δ (k + 1) ≤ _
  have hsub_le : f xk - fStar - (alpha / 2) * ∑ i : Fin d, (grad xk i) ^ 2 / denom i ≤
      Δ k - alpha * Real.sqrt (μTilde / 2) / Real.sqrt (vhat + M * (delta k) ^ 2) * Δ k :=
    sub_le_sub_left hpl_step (Δ k)
  exact (hhalf.trans hsub_le).trans_eq (by ring)

/-- Two-stage decay for Adam without momentum (`lem1-dec15`), instantiating
`twoStageLinearDecay` from `ScalarDecay.lean`. -/
theorem lem1_dec15 {d : ℕ} [NeZero d] {L : Fin d → ℝ} {μTilde fStar phi alpha beta2 : ℝ}
    {delta : ℕ → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {grad : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x0 : EuclideanSpace ℝ (Fin d)} {Ktilde : ℕ}
    (hsm : IsPerCoordSmooth L f grad) (hpl : IsSmoothDepGlobalPL μTilde fStar L f grad)
    (hΔ0 : 0 < f x0 - fStar) (hphi : 0 ≤ phi)
    (hphi_le : phi ≤ Real.sqrt (2 * lMin L * (f x0 - fStar)))
    (hα_pos : 0 < alpha) (hα_le : alpha ≤ Real.sqrt ((f x0 - fStar) / μTilde))
    (hβ2 : beta2 = 1 - alpha ^ 2 * μTilde / (16 * (f x0 - fStar)))
    (hδ : ∀ k, delta k = beta2 ^ ((k : ℝ) / 2) / Real.sqrt (2 * (1 - beta2)))
    (hKtilde : ∀ k ≤ Ktilde, alpha ^ 2 ≤
      max (Finset.inf' Finset.univ Finset.univ_nonempty fun i ↦ (grad x0 i) ^ 2 / L i ^ 2)
        (phi ^ 2 / lMax L ^ 2) * (delta k) ^ 2) :
    ∀ k ≤ Ktilde,
      f (adamNoMomIter grad alpha beta2 phi delta x0 (k + 1)) - fStar ≤
        Real.exp (-2 * (beta2 ^ (-(((k : ℝ) + 1) / 2)) - 1)) * (f x0 - fStar) := by
  set a : ℕ → ℝ := fun k ↦ f (adamNoMomIter grad alpha beta2 phi delta x0 k) - fStar
  set c : ℝ := alpha * Real.sqrt (μTilde / 2)
  set A : ℝ := f x0 - fStar
  set M : ℝ := max (maxLineSubopt f x0) (phi ^ 2 / (2 * lMin L))
  have hμ := hpl.pos
  have hc_pos : 0 < c := mul_pos hα_pos (Real.sqrt_pos.mpr (div_pos hμ two_pos))
  have hα_sq : alpha ^ 2 ≤ A / μTilde := by
    have h := pow_le_pow_left₀ hα_pos.le hα_le 2
    rwa [Real.sq_sqrt (div_pos hΔ0 hμ).le] at h
  have hcA : c ≤ Real.sqrt (2 * A) := by
    have hmul := (le_div_iff₀ hμ).mp hα_sq
    refine Real.le_sqrt_of_sq_le ?_
    calc
      c ^ 2 = alpha ^ 2 * (μTilde / 2) := by
        dsimp [c]; rw [mul_pow, Real.sq_sqrt (div_pos hμ two_pos).le]
      _ ≤ A / 2 := by linarith only [hmul]
      _ ≤ 2 * A := by linarith only [hΔ0]
  have hβ2_eq : 1 - c ^ 2 / (8 * A) = beta2 := by
    have hcsq : c ^ 2 = alpha ^ 2 * (μTilde / 2) := by
      dsimp [c]; rw [mul_pow, Real.sq_sqrt (div_pos hμ two_pos).le]
    have hAne : f x0 - fStar ≠ 0 := hΔ0.ne'
    rw [hcsq, hβ2]; dsimp only [A]; field_simp; ring
  have hβ2_nn : 0 ≤ beta2 := by
    have hmul := (le_div_iff₀ hμ).mp hα_sq
    rw [hβ2, sub_nonneg, div_le_one (by positivity)]; linarith only [hmul, hΔ0]
  have hMA : M ≤ A := by
    refine max_le (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ lineSubopt_le hpl.le_apply x0 i)
      ((div_le_iff₀ (mul_pos two_pos hpl.lMin_pos)).mpr ?_)
    have h := pow_le_pow_left₀ hphi hphi_le 2
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg two_pos.le hpl.lMin_pos.le) hΔ0.le)] at h
    linarith only [h]
  have hδ' : ∀ k, delta k = ((1 - c ^ 2 / (8 * A)) ^ ((k : ℝ) / 2)) /
      Real.sqrt (2 * (c ^ 2 / (8 * A))) := fun k ↦ by
    rw [hβ2_eq, show c ^ 2 / (8 * A) = 1 - beta2 by linarith only [hβ2_eq], hδ k]
  have hstep : ∀ k ≤ Ktilde,
      0 < (∑ l ∈ Finset.range (k + 1), (1 - c ^ 2 / (8 * A)) ^ (k - l) * a l) +
          M * (delta k) ^ 2 ∧
        a (k + 1) ≤ (1 - c / Real.sqrt ((∑ l ∈ Finset.range (k + 1),
          (1 - c ^ 2 / (8 * A)) ^ (k - l) * a l) + M * (delta k) ^ 2)) * a k := fun k hk ↦ by
    simpa only [hβ2_eq, a, c, M] using
      adamNoMom_descent_step hsm hpl hβ2_nn hα_pos (hKtilde k hk)
  have hdec := twoStageLinearDecay (a := a) (delta := delta) (c := c) (A := A) (M := M)
    (fun k ↦ hpl.sub_nonneg _) le_rfl hc_pos hΔ0 hcA hMA
    (fun k hk ↦ (hstep k hk).1) (fun k hk ↦ (hstep k hk).2) hδ'
  intro k hk
  simpa only [hβ2_eq, a, A, adamNoMomIter_zero] using hdec k hk

end TwoStageAdamDecay

end Papers.arxiv_2402_07114
