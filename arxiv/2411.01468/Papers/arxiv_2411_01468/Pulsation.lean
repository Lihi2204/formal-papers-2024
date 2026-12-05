module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2411_01468.InvariantSpectralDecomp
public import Papers.arxiv_2411_01468.KatoBranch

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantum Walk Pulsation and Optimal Running Time on $J(n, k) \wedge_{v^*} S_m$

Formalizes the perturbation eigenangle $\theta = \arccos \lambda(\epsilon)$, the optimal running
time $\tau = \lfloor \pi / (2\theta) \rfloor$, the uniform trigonometric approximation of the
star-graph finding probability $p_s(t) \approx \sin^2(t\theta)$, and the two main theorems of
Taisuke Hosaka and Etsuo Segawa, *Pulsation of quantum walk on Johnson graph*
(`arXiv:2411.01468v1`), under standard Lean axioms:

1. **Asymptotics of the eigenangle (`\eqref{eq: approx theta}`)**: proves
   $\theta / \sqrt{2 m k^k k! \epsilon^{k+1}} \to 1$ as $n \to \infty$ for
   $\epsilon = (k(n-k))^{-1}$ (`pulsationAngle_asymptotic`).
2. **Uniform star-finding probability approximation (`\eqref{eq: state star}`)**: combines the
   two-mode spectral truncation bound (`evolveState_inner_invArcBasisVec_approx`), the star-arc
   components (`smtDartState_inner_starOut`), the initial-state overlap
   (`smtDartState_inner_initialState_formula`), and the one-step reflection
   $\psi_{t+1}(S_+) = -\psi_t(S_-)$ (`evolveState_starIn_step_eq_neg_starOut`) to prove
   $\sup_{v^*, t \in \mathbb{N}} |p_s(t) - \sin^2(t\theta)| \to 0$ as $n \to \infty$
   (`starFindingProb_uniform_approx`).
3. **Theorem 1**: proves $p_s(2\ell \tau) \to 0$ and
   $p_s((2\ell + 1)\tau) \to 1$ uniformly in the center $v^*$ for every $\ell \in \mathbb{N}$
   (`pulsation_prob_even_tendsto`, `pulsation_prob_odd_tendsto`).
4. **Theorem 2**: proves the optimal running time scaling
   $\tau \sim \frac{\pi \sqrt{k (k!)^{1/k}}}{2\sqrt{2m}} \sqrt{N^{1 + 1/k}}$ where
   $N = \binom{n}{k}$ (`optimalTimeSteps_asymptotic`).
5. **Concrete non-vacuity checks**: verifies explicit cardinalities and initial star-finding
   probabilities on $J(5, 2) \wedge_{v^*} S_1$.

## Main declarations

- `Papers.arxiv_2411_01468.pulsationAngle`, `Papers.arxiv_2411_01468.optimalTimeSteps`
- `Papers.arxiv_2411_01468.pulsationAngle_asymptotic`
- `Papers.arxiv_2411_01468.starFindingProb_uniform_approx`
- `Papers.arxiv_2411_01468.pulsation_prob_even_tendsto`,
  `Papers.arxiv_2411_01468.pulsation_prob_odd_tendsto`
- `Papers.arxiv_2411_01468.optimalTimeSteps_asymptotic`
- `Papers.arxiv_2411_01468.card_johnsonVertex_five_two`,
  `Papers.arxiv_2411_01468.card_invArcClass_two`,
  `Papers.arxiv_2411_01468.starFindingProb_five_two_one_zero`,
  `Papers.arxiv_2411_01468.starFindingProb_five_two_one_one_nonneg`

## Source correspondence

Corresponds to `main.tex`, Section 3 and Section 4 (`\label{sec_proof}`, lines 1057–1114:
`\eqref{eq: state star}`, `\eqref{eq: approx theta}`, `\eqref{eq: N approx}`).

## Formalization Notes

None in this module; the one-step reflection $\psi_{t+1}(S_+) = -\psi_t(S_-)$ used in the proof of
`starFindingProb_uniform_approx` follows `evolveState_starIn_step_eq_neg_starOut` from
`InvariantSpectralDecomp` (correcting the transposed display $\psi_{t+1}(S_-) = -\psi_t(S_+)$ on
line 1090 of `main.tex`).
-/

@[expose] public section

open Finset Filter Matrix SimpleGraph Topology

namespace Papers.arxiv_2411_01468

/-! ### 1. Definitions of Eigenangle $\theta$ and Optimal Time Steps $\tau$ -/

/-- The perturbation eigenangle $\theta = \arccos \lambda(\epsilon)$ associated to the perturbed
largest eigenvalue $\lambda(\epsilon)$ of the projected random walk transition matrix $T(\epsilon)$
at $\epsilon = (k(n - k))^{-1}$ (`\label{subsec_QW}`, line 953). -/
noncomputable def pulsationAngle (n k m : ℕ) : ℝ :=
  Real.arccos (katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹))

/-- Definitional expansion of `pulsationAngle`. -/
theorem pulsationAngle_def (n k m : ℕ) :
    pulsationAngle n k m =
      Real.arccos (katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) := rfl

/-- The optimal running time $\tau = \lfloor \pi / (2\theta) \rfloor$ maximizing the star-graph
finding probability $p_s(\tau)$ (Theorem 1 & Theorem 2, line 1107). -/
noncomputable def optimalTimeSteps (n k m : ℕ) : ℕ :=
  ⌊Real.pi / (2 * pulsationAngle n k m)⌋₊

/-- Definitional expansion of `optimalTimeSteps`. -/
theorem optimalTimeSteps_def (n k m : ℕ) :
    optimalTimeSteps n k m = ⌊Real.pi / (2 * pulsationAngle n k m)⌋₊ := rfl

/-! ### 2. Asymptotics of the Perturbation Eigenangle (`\eqref{eq: approx theta}`) -/

private lemma tendsto_inv_deg_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((k * (n - k) : ℝ))⁻¹) atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) - (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-(k : ℝ)) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hk_pos h2)

private lemma eventually_inv_deg_pos {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, 0 < ((k * (n - k) : ℝ))⁻¹ := by
  refine eventually_atTop.mpr ⟨2 * k + 1, fun n hn ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  positivity

private lemma one_sub_katoEigenBranch_ratio_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
      (1 - katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) /
        ((m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)))
      atTop (nhds 1) := by
  rcases katoEigenBranch_asymptotic hk (m : ℝ) with ⟨ε₀, C, hε₀, hC, hbound⟩
  let C₀ : ℝ := (m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k
  have hC₀_pos : 0 < C₀ := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [C₀]; positivity
  have hev_lt : ∀ᶠ n : ℕ in atTop, ((k * (n - k) : ℝ))⁻¹ < ε₀ :=
    (tendsto_inv_deg_zero hk).eventually (gt_mem_nhds hε₀)
  have hlim_err : Tendsto (fun n : ℕ ↦ (C / C₀) * ((k * (n - k) : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_deg_zero hk).const_mul (C / C₀)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_err)
  filter_upwards [eventually_inv_deg_pos hk, hev_lt] with n hpos hlt
  set ε : ℝ := ((k * (n - k) : ℝ))⁻¹
  have hεk1 : 0 < C₀ * ε ^ (k + 1) := by positivity
  have hdiff : |(1 - katoEigenBranch k (m : ℝ) ε) - C₀ * ε ^ (k + 1)| ≤ C * ε ^ (k + 2) := by
    rw [show (1 - katoEigenBranch k (m : ℝ) ε) - C₀ * ε ^ (k + 1) =
      -(katoEigenBranch k (m : ℝ) ε - (1 - C₀ * ε ^ (k + 1))) by ring, abs_neg]
    exact hbound ε ⟨hpos, hlt⟩
  rw [Real.norm_eq_abs, div_sub_one hεk1.ne', abs_div, abs_of_pos hεk1]
  calc
    |(1 - katoEigenBranch k (m : ℝ) ε) - C₀ * ε ^ (k + 1)| / (C₀ * ε ^ (k + 1))
        ≤ (C * ε ^ (k + 2)) / (C₀ * ε ^ (k + 1)) := div_le_div_of_nonneg_right hdiff hεk1.le
    _ = (C / C₀) * ε := by rw [pow_succ]; field_simp [hC₀_pos.ne', hpos.ne']

private lemma katoEigenBranch_tendsto_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) atTop (nhds 1) := by
  let C₀ : ℝ := (m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k
  have h0 : Tendsto (fun n : ℕ ↦ C₀ * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)) atTop (nhds 0) := by
    simpa using ((tendsto_inv_deg_zero hk).pow (k + 1)).const_mul C₀
  have hprod := (one_sub_katoEigenBranch_ratio_tendsto hk hm).mul h0
  rw [one_mul] at hprod
  have hev : (fun n : ℕ ↦ 1 - katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) =ᶠ[atTop]
      (fun n : ℕ ↦
        ((1 - katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) /
          (C₀ * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1))) *
        (C₀ * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1))) := by
    filter_upwards [eventually_inv_deg_pos hk] with n hpos
    have hC₀_pos : 0 < C₀ := by
      have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
      dsimp only [C₀]; positivity
    exact (div_mul_cancel₀ _ (by positivity : C₀ * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1) ≠ 0)).symm
  have h1sub : Tendsto (fun n : ℕ ↦ 1 - katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹))
      atTop (nhds 0) := hprod.congr' hev.symm
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1sub

private lemma pulsationAngle_tendsto_zero {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ pulsationAngle n k m) atTop (nhds 0) := by
  have hcomp := Real.continuous_arccos.continuousAt.tendsto.comp (katoEigenBranch_tendsto_one hk hm)
  rwa [Real.arccos_one] at hcomp

private lemma eventually_pulsationAngle_mem_Ioo {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, pulsationAngle n k m ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hC₀_pos : 0 < (m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hratio_pos : ∀ᶠ n : ℕ in atTop,
      0 < (1 - katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) /
        ((m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)) :=
    (one_sub_katoEigenBranch_ratio_tendsto hk hm).eventually (lt_mem_nhds zero_lt_one)
  have hlam_pos : ∀ᶠ n : ℕ in atTop,
      0 < katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) :=
    (katoEigenBranch_tendsto_one hk hm).eventually (lt_mem_nhds zero_lt_one)
  filter_upwards [eventually_inv_deg_pos hk, hratio_pos, hlam_pos] with n hpos hrat hlam0
  have hden_pos :
      0 < (m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1) := by
    positivity
  have h1sub_pos : 0 < 1 - katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) :=
    (div_pos_iff_of_pos_right hden_pos).mp hrat
  have hlam_lt1 : katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) < 1 := by linarith
  refine ⟨Real.arccos_pos.mpr hlam_lt1, ?_⟩
  rw [pulsationAngle, ← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by linarith) hlam0 hlam_lt1.le

private lemma pulsationAngle_cos_eq {n k m : ℕ}
    (hθ : pulsationAngle n k m ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.cos (pulsationAngle n k m) =
      katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) := by
  rcases hθ with ⟨hθ0, hθpi⟩
  dsimp only [pulsationAngle] at hθ0 hθpi
  rw [pulsationAngle, Real.cos_arccos]
  · by_contra hlt; push Not at hlt
    have : Real.arccos (katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) = Real.pi :=
      Real.arccos_eq_pi.mpr (le_of_lt hlt)
    linarith [Real.pi_pos]
  · by_contra hgt; push Not at hgt
    have : Real.arccos (katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹)) = 0 :=
      Real.arccos_eq_zero.mpr (le_of_lt hgt)
    linarith

private lemma two_sin_half_pulsationAngle_ratio_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
      (2 * Real.sin (pulsationAngle n k m / 2)) /
        Real.sqrt (2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
          (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)))
      atTop (nhds 1) := by
  have hsqrt_lim := (Real.continuous_sqrt.continuousAt.tendsto.comp
    (one_sub_katoEigenBranch_ratio_tendsto hk hm))
  rw [Real.sqrt_one] at hsqrt_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards [eventually_inv_deg_pos hk, eventually_pulsationAngle_mem_Ioo hk hm] with n hpos hθ
  have hhalf_pos : 0 < pulsationAngle n k m / 2 := by linarith [hθ.1]
  have hhalf_lt_pi : pulsationAngle n k m / 2 < Real.pi := by linarith [hθ.2, Real.pi_pos]
  have hsin_pos : 0 < Real.sin (pulsationAngle n k m / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt_pi
  have hsin_sq : 2 * Real.sin (pulsationAngle n k m / 2) ^ 2 =
      1 - katoEigenBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) := by
    have h1 := Real.sin_sq_eq_half_sub (pulsationAngle n k m / 2)
    rw [show 2 * (pulsationAngle n k m / 2) = pulsationAngle n k m by ring,
      pulsationAngle_cos_eq hθ] at h1
    linarith
  have hden_pos : 0 < 2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
      (((k * (n - k) : ℝ))⁻¹) ^ (k + 1) := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hratio_nonneg : 0 ≤ (2 * Real.sin (pulsationAngle n k m / 2)) /
      Real.sqrt (2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
        (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)) := by positivity
  dsimp only [Function.comp]
  rw [← Real.sqrt_sq hratio_nonneg]
  congr 1
  rw [div_pow, Real.sq_sqrt hden_pos.le,
    show (2 * Real.sin (pulsationAngle n k m / 2)) ^ 2 =
      2 * (2 * Real.sin (pulsationAngle n k m / 2) ^ 2) by ring, hsin_sq]
  ring

private lemma pulsationAngle_div_two_sin_half_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ pulsationAngle n k m / (2 * Real.sin (pulsationAngle n k m / 2)))
      atTop (nhds 1) := by
  have hhalf_zero : Tendsto (fun n : ℕ ↦ pulsationAngle n k m / 2) atTop (nhds 0) := by
    simpa using (pulsationAngle_tendsto_zero hk hm).div_const 2
  have hlim_err : Tendsto (fun n : ℕ ↦ (pulsationAngle n k m / 2) ^ 2 / 6) atTop (nhds 0) := by
    simpa using (hhalf_zero.pow 2).div_const 6
  have hsin_div : Tendsto (fun n : ℕ ↦ Real.sin (pulsationAngle n k m / 2) /
      (pulsationAngle n k m / 2)) atTop (nhds 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_err)
    filter_upwards [eventually_pulsationAngle_mem_Ioo hk hm] with n hθ
    rcases hθ with ⟨hθ0, _⟩
    set x := pulsationAngle n k m / 2
    have hx_pos : 0 < x := by dsimp only [x]; linarith
    have hlt1 : Real.sin x / x < 1 := (div_lt_one hx_pos).mpr (Real.sin_lt hx_pos)
    have hgt1 : 1 - x ^ 2 / 6 < Real.sin x / x := by
      rw [lt_div_iff₀ hx_pos]
      linarith [Real.sin_gt_sub_cube hx_pos, show (1 - x ^ 2 / 6) * x = x - x ^ 3 / 6 by ring]
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hinv := hsin_div.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_pulsationAngle_mem_Ioo hk hm] with n _
  field_simp

/-- Asymptotic formula for the perturbation eigenangle (`\eqref{eq: approx theta}`):
$\theta / \sqrt{2 m k^k k! \epsilon^{k+1}} \to 1$ as $n \to \infty$ with
$\epsilon = (k(n - k))^{-1}$. -/
theorem pulsationAngle_asymptotic {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ pulsationAngle n k m /
      Real.sqrt (2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
        (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)))
      atTop (nhds 1) := by
  have hprod := (pulsationAngle_div_two_sin_half_tendsto hk hm).mul
    (two_sin_half_pulsationAngle_ratio_tendsto hk hm)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_pulsationAngle_mem_Ioo hk hm] with n hθ
  have hhalf_pos : 0 < pulsationAngle n k m / 2 := by linarith [hθ.1]
  have hhalf_lt_pi : pulsationAngle n k m / 2 < Real.pi := by linarith [hθ.2, Real.pi_pos]
  have hsin_ne : 2 * Real.sin (pulsationAngle n k m / 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt_pi).ne'
  rw [div_mul_div_cancel₀ hsin_ne]

/-! ### 3. Volume Scaling (`\eqref{eq: N approx}`) and Uniform Probability Approximation -/

private lemma descFactorial_div_pow_tendsto {k : ℕ} :
    ∀ j : ℕ, Tendsto (fun n : ℕ ↦ (Nat.descFactorial n j : ℝ) / ((n : ℝ) - (k : ℝ)) ^ j)
      atTop (nhds 1)
  | 0 => by simp
  | j + 1 => by
      have hfactor : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (j : ℝ)) / ((n : ℝ) - (k : ℝ)))
          atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) - (k : ℝ)) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-(k : ℝ)) h1
        have h0 : Tendsto (fun n : ℕ ↦ ((k : ℝ) - (j : ℝ)) / ((n : ℝ) - (k : ℝ)))
            atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop h2
        have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add h0
        rw [add_zero] at hadd
        refine hadd.congr' ?_
        filter_upwards [eventually_gt_atTop k] with n hn
        have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
        field_simp [hnk]; ring
      have hprod := hfactor.mul (descFactorial_div_pow_tendsto (k := k) j)
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (max j k)] with n hn
      have hjn : j ≤ n := by have := lt_of_le_of_lt (le_max_left j k) hn; omega
      have hkn : k < n := lt_of_le_of_lt (le_max_right j k) hn
      have hnk : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hjn, pow_succ']
      field_simp [hnk]

private lemma factorial_mul_choose_div_pow_tendsto (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((Nat.factorial k : ℝ) * (Nat.choose n k : ℝ)) / ((n : ℝ) - (k : ℝ)) ^ k)
      atTop (nhds 1) := by
  refine (descFactorial_div_pow_tendsto (k := k) k).congr fun n ↦ ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

private lemma card_johnsonDarts_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((k * (n - k) * Nat.choose n k : ℕ) : ℝ)) atTop atTop := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) - (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-(k : ℝ)) tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop hk_pos h2)
  filter_upwards [eventually_gt_atTop k] with n hn
  have hch1 : (1 : ℝ) ≤ (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n)]
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
  have hprod_pos : (0 : ℝ) < (k : ℝ) * ((n : ℝ) - (k : ℝ)) := mul_pos hk_pos hnk_pos
  nlinarith

private lemma Z_div_card_johnsonDarts_tendsto {k m : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦
      ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) /
        ((k * (n - k) * Nat.choose n k : ℕ) : ℝ)) atTop (nhds 1) := by
  have h0 : Tendsto (fun n : ℕ ↦
      (2 * (m : ℝ)) / ((k * (n - k) * Nat.choose n k : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (card_johnsonDarts_atTop hk)
  have h1 : Tendsto (fun n : ℕ ↦
      (1 : ℝ) + (2 * (m : ℝ)) / ((k * (n - k) * Nat.choose n k : ℕ) : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  have hAJ_pos : (0 : ℝ) < ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
  field_simp [hAJ_pos.ne']
  push_cast; ring

private lemma card_johnsonDarts_mul_eps_pow_tendsto {k m : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦
      ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
        ((m : ℝ) * (Nat.factorial k : ℝ) * (k : ℝ) ^ k * (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)))
      atTop (nhds (m : ℝ)) := by
  simpa using (factorial_mul_choose_div_pow_tendsto k).const_mul (m : ℝ) |>.congr' (by
    filter_upwards [eventually_gt_atTop k] with n hn
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hnk0 : (n : ℝ) - (k : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne (by omega))
    simp only [mul_pow, inv_pow, pow_succ]
    field_simp [hk0, hnk0]
    rw [Nat.cast_sub (by omega : k ≤ n)])

private lemma piStarLeafWeight_eq (n k m : ℕ) :
    piStarLeafWeight n k m = (m : ℝ) / ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := rfl

private lemma normPiWeight_eq (n k m : ℕ) (j : Fin (k + 1)) :
    normPiWeight n k m j =
      unnormPiWeight n k m j / ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := rfl

private lemma piStarLeafWeight_div_denomSq_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
      piStarLeafWeight n k m /
        (2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
          (((k * (n - k) : ℝ))⁻¹) ^ (k + 1)))
      atTop (nhds (1 / 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hprod := (Z_div_card_johnsonDarts_tendsto (m := m) hk).mul
    (card_johnsonDarts_mul_eps_pow_tendsto (m := m) hk)
  rw [one_mul] at hprod
  have hinv := (hprod.const_mul 2).inv₀ (by positivity : 2 * (m : ℝ) ≠ 0)
  rw [← (show (m : ℝ) * (2 * (m : ℝ))⁻¹ = 1 / 2 by field_simp [hm_pos.ne'])]
  refine (hinv.const_mul (m : ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop k] with n hn
  have hAJ_ne : ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))).ne'
  rw [piStarLeafWeight_eq]; field_simp [hAJ_ne]

private lemma sqrt_piStarLeafWeight_div_two_sin_half_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦
      Real.sqrt (piStarLeafWeight n k m) / (2 * Real.sin (pulsationAngle n k m / 2)))
      atTop (nhds (1 / Real.sqrt 2)) := by
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    (piStarLeafWeight_div_denomSq_tendsto hk hm)
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt
  have hdiv := hsqrt.div (two_sin_half_pulsationAngle_ratio_tendsto hk hm) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_inv_deg_pos hk, eventually_pulsationAngle_mem_Ioo hk hm] with n hpos hθ
  have hden_pos : 0 < 2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
      (((k * (n - k) : ℝ))⁻¹) ^ (k + 1) := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    positivity
  have hpi_nonneg : 0 ≤ piStarLeafWeight n k m := by rw [piStarLeafWeight_eq]; positivity
  dsimp only [Pi.div_apply, Function.comp]
  rw [Real.sqrt_div hpi_nonneg, div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hden_pos).ne']

private noncomputable def branchUnnormVec (n k m : ℕ) (j : Fin (k + 1)) : ℝ :=
  Real.sqrt (unnormPiWeight n k m j) *
    katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j

private noncomputable def branchNormFactor (n k m : ℕ) : ℝ :=
  Real.sqrt (∑ j : Fin (k + 1), branchUnnormVec n k m j ^ 2)

private noncomputable def branchNormEigvec (n k m : ℕ) (j : Fin (k + 1)) : ℝ :=
  branchUnnormVec n k m j / branchNormFactor n k m

private noncomputable def branchScaleCoeff (n k m : ℕ) : ℝ :=
  Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) / branchNormFactor n k m

private noncomputable def branchScaledEigvec (n k m : ℕ) (j : Fin (k + 1)) : ℝ :=
  branchScaleCoeff n k m * katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j

private lemma branchNormEigvec_eq_sqrt_normPi_mul {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (j : Fin (k + 1)) :
    branchNormEigvec n k m j =
      Real.sqrt (normPiWeight n k m j) * branchScaledEigvec n k m j := by
  have hZ_pos : (0 : ℝ) < ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * m + k * (n - k) * Nat.choose n k by
      have : 0 < k * (n - k) * Nat.choose n k :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
      omega)
  have hpi_nonneg : 0 ≤ unnormPiWeight n k m j := (unnormPiWeight_pos m hk h2k j).le
  rw [normPiWeight_eq, Real.sqrt_div hpi_nonneg]
  simp only [branchNormEigvec, branchUnnormVec, branchScaledEigvec, branchScaleCoeff]
  field_simp [(Real.sqrt_pos.mpr hZ_pos).ne']

private lemma branchNormFactor_pos {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) :
    0 < branchNormFactor n k m := by
  apply Real.sqrt_pos.mpr
  refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨Fin.last k, Finset.mem_univ _, ?_⟩
  rw [branchUnnormVec, katoEigvecBranch_last hk, mul_one,
    Real.sq_sqrt (unnormPiWeight_pos m hk h2k (Fin.last k)).le]
  exact unnormPiWeight_pos m hk h2k (Fin.last k)

private lemma branchNormEigvec_norm_sq {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) :
    ∑ j : Fin (k + 1), branchNormEigvec n k m j ^ 2 = 1 := by
  have hsum_pos : 0 < ∑ j : Fin (k + 1), branchUnnormVec n k m j ^ 2 := by
    refine Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨Fin.last k, Finset.mem_univ _, ?_⟩
    rw [branchUnnormVec, katoEigvecBranch_last hk, mul_one,
      Real.sq_sqrt (unnormPiWeight_pos m hk h2k (Fin.last k)).le]
    exact unnormPiWeight_pos m hk h2k (Fin.last k)
  simp only [branchNormEigvec, div_pow, ← Finset.sum_div]
  rw [branchNormFactor, Real.sq_sqrt hsum_pos.le]
  exact div_self hsum_pos.ne'

private lemma branchScaleCoeff_tendsto_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ branchScaleCoeff n k m) atTop (nhds 1) := by
  rcases katoEigvecBranch_sub_one_bound hk (m : ℝ) with ⟨ε₀, C₂, hε₀, hC₂, hbound⟩
  have hZ_atTop : Tendsto (fun n : ℕ ↦ ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))
      atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (card_johnsonDarts_atTop hk)
    filter_upwards with n
    exact_mod_cast Nat.le_add_left _ _
  have hpi_star_zero : Tendsto (fun n : ℕ ↦ piStarLeafWeight n k m) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hZ_atTop
  have hsum_pi : Tendsto (fun n : ℕ ↦ ∑ j : Fin (k + 1), normPiWeight n k m j) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 - piStarLeafWeight n k m) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hpi_star_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    linarith [piStarLeafWeight_add_sum_normPiWeight (m := m) (by omega : k ≤ n) hm]
  have hev_lt : ∀ᶠ n : ℕ in atTop, ((k * (n - k) : ℝ))⁻¹ < ε₀ :=
    (tendsto_inv_deg_zero hk).eventually (gt_mem_nhds hε₀)
  have hinv_sq_tendsto : Tendsto (fun n : ℕ ↦ (branchScaleCoeff n k m)⁻¹ ^ 2) atTop (nhds 1) := by
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        (branchScaleCoeff n k m)⁻¹ ^ 2 - ∑ j : Fin (k + 1), normPiWeight n k m j)
        atTop (nhds 0) := by
      have herr_lim : Tendsto (fun n : ℕ ↦
          2 * C₂ * ((k * (n - k) : ℝ))⁻¹ + (C₂ * ((k * (n - k) : ℝ))⁻¹) ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ C₂ * ((k * (n - k) : ℝ))⁻¹) atTop (nhds 0) := by
          simpa using (tendsto_inv_deg_zero hk).const_mul C₂
        simpa [mul_assoc] using (h1.const_mul 2).add (h1.pow 2)
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_lim)
      filter_upwards [eventually_ge_atTop (2 * k + 1), eventually_inv_deg_pos hk, hev_lt] with
        n hn hpos hlt
      have hZ_pos : (0 : ℝ) < ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * m + k * (n - k) * Nat.choose n k by
          have : 0 < k * (n - k) * Nat.choose n k :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
          omega)
      have hsq_eq : (branchScaleCoeff n k m)⁻¹ ^ 2 =
          ∑ j : Fin (k + 1), normPiWeight n k m j *
            (katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j) ^ 2 := by
        simp only [branchScaleCoeff, inv_div, div_pow, branchNormFactor,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sq_sqrt hZ_pos.le,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [normPiWeight_eq]
        simp only [branchUnnormVec, mul_pow, Real.sq_sqrt (unnormPiWeight_pos m hk hn j).le]
        ring
      rw [hsq_eq, ← Finset.sum_sub_distrib, sub_zero, Real.norm_eq_abs]
      have hsum_pi_le : ∑ j : Fin (k + 1), normPiWeight n k m j ≤ 1 := by
        have hpi_star_nonneg : 0 ≤ piStarLeafWeight n k m := by rw [piStarLeafWeight_eq]; positivity
        linarith [piStarLeafWeight_add_sum_normPiWeight (m := m) (by omega : k ≤ n) hm]
      calc
        |∑ j : Fin (k + 1), (normPiWeight n k m j *
              (katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j) ^ 2 -
            normPiWeight n k m j)|
            ≤ ∑ j : Fin (k + 1), |normPiWeight n k m j *
                ((katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j) ^ 2 - 1)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun j _ ↦ by ring_nf; exact le_rfl)
        _ ≤ ∑ j : Fin (k + 1), normPiWeight n k m j *
              (2 * C₂ * ((k * (n - k) : ℝ))⁻¹ + (C₂ * ((k * (n - k) : ℝ))⁻¹) ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hpi_nonneg : 0 ≤ normPiWeight n k m j := by
                rw [normPiWeight_eq]; exact div_nonneg (unnormPiWeight_pos m hk hn j).le hZ_pos.le
              rw [abs_mul, abs_of_nonneg hpi_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ hpi_nonneg
              set δ := katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j - 1
              have hδ : |δ| ≤ C₂ * ((k * (n - k) : ℝ))⁻¹ := hbound _ ⟨hpos, hlt⟩ j
              have hid : (katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j) ^ 2 - 1 =
                  2 * δ + δ ^ 2 := by dsimp only [δ]; ring
              rw [hid]
              calc
                |2 * δ + δ ^ 2| ≤ |2 * δ| + |δ ^ 2| := abs_add_le _ _
                _ = 2 * |δ| + |δ| ^ 2 := by rw [abs_mul, abs_pow]; norm_num
                _ ≤ 2 * C₂ * ((k * (n - k) : ℝ))⁻¹ + (C₂ * ((k * (n - k) : ℝ))⁻¹) ^ 2 := by
                      nlinarith [abs_nonneg δ]
        _ ≤ 2 * C₂ * ((k * (n - k) : ℝ))⁻¹ + (C₂ * ((k * (n - k) : ℝ))⁻¹) ^ 2 := by
              rw [← Finset.sum_mul]
              exact mul_le_of_le_one_left (by positivity) hsum_pi_le
    simpa using hdiff_zero.add hsum_pi
  have hsqrt_inv := Real.continuous_sqrt.continuousAt.tendsto.comp hinv_sq_tendsto
  rw [Real.sqrt_one] at hsqrt_inv
  have hinv_lim : Tendsto (fun n : ℕ ↦ (branchScaleCoeff n k m)⁻¹) atTop (nhds 1) := by
    refine hsqrt_inv.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * k + 1)] with n hn
    have hsc_pos : 0 < branchScaleCoeff n k m := by
      have hZ_pos : (0 : ℝ) < ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * m + k * (n - k) * Nat.choose n k by
          have : 0 < k * (n - k) * Nat.choose n k :=
            Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
          omega)
      exact div_pos (Real.sqrt_pos.mpr hZ_pos) (branchNormFactor_pos (m := m) hk hn)
    exact Real.sqrt_sq (inv_nonneg.mpr hsc_pos.le)
  simpa using hinv_lim.inv₀ one_ne_zero

private noncomputable def invArcClassCard (n k : ℕ) : InvArcClass k → ℕ
  | .loop j => johnsonA n (j.1 + 1) * (Nat.choose k (j.1 + 1) * Nat.choose (n - k) (j.1 + 1))
  | .forward j => johnsonB n k j.1 * (Nat.choose k j.1 * Nat.choose (n - k) j.1)
  | .backward j => johnsonC (j.1 + 1) * (Nat.choose k (j.1 + 1) * Nat.choose (n - k) (j.1 + 1))
  | .starIn => 0
  | .starOut => 0

private lemma card_invArcSet_eq_invArcClassCard {n k m : ℕ} (vStar : JohnsonVertex n k)
    (w : InvArcClass k) (hw : ¬ (w = .starIn ∨ w = .starOut)) :
    (invArcSet n k m vStar w).card = invArcClassCard n k w := by
  cases w with
  | loop j =>
      simp only [card_invArcSet, invArcClassCard, @card_shellJ n k (j.1 + 1) vStar (by omega)]
  | forward j =>
      simp only [card_invArcSet, invArcClassCard, @card_shellJ n k j.1 vStar (by omega)]
  | backward j =>
      simp only [card_invArcSet, invArcClassCard, @card_shellJ n k (j.1 + 1) vStar (by omega)]
  | starIn => simp at hw
  | starOut => simp at hw

private lemma sum_invArcClassCard_eq_card_johnsonDarts {n k m : ℕ} (hk : 1 ≤ k)
    (vStar : JohnsonVertex n k) :
    ∑ w : InvArcClass k, invArcClassCard n k w = k * (n - k) * Nat.choose n k := by
  have hpart : (Finset.univ : Finset (johnsonStarGraph n k m vStar).Dart) =
      Finset.univ.biUnion (invArcSet n k m vStar) :=
    (biUnion_invArcSet_eq_univ (m := m) hk vStar).symm
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (InvArcClass k))
      (invArcSet n k m vStar) := fun w₁ _ w₂ _ hne ↦
    invArcSet_pairwiseDisjoint hk vStar hne
  have hcard_all : Fintype.card (johnsonStarGraph n k m vStar).Dart =
      ∑ w : InvArcClass k, (invArcSet n k m vStar w).card := by
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hdisj]
  have hcard_darts : Fintype.card (johnsonStarGraph n k m vStar).Dart =
      2 * m + k * (n - k) * Nat.choose n k := by
    have hsplit : (Finset.univ : Finset (johnsonStarGraph n k m vStar).Dart) =
        Finset.univ.filter (isJohnsonDart (n := n) (k := k) (m := m) (vStar := vStar)) ∪
          (Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)) ∪
            Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar))) := by
      ext a
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      by_cases hJ : isJohnsonDart a
      · exact Or.inl hJ
      · exact Or.inr ((not_isJohnsonDart_iff_isStarDart a).mp hJ)
    have hd1 : Disjoint
        (Finset.univ.filter (isJohnsonDart (n := n) (k := k) (m := m) (vStar := vStar)))
        (Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)) ∪
          Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar))) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have hJ := (Finset.mem_filter.mp ha1).2
      have hS : isStarDart a := by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha2
        exact ha2
      exact (not_isJohnsonDart_iff_isStarDart a).mpr hS hJ
    have hd2 : Disjoint
        (Finset.univ.filter (isStarInDart (n := n) (k := k) (m := m) (vStar := vStar)))
        (Finset.univ.filter (isStarOutDart (n := n) (k := k) (m := m) (vStar := vStar))) := by
      refine Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ ?_
      simp only [isStarInDart_def, isStarOutDart_def] at h1 h2
      obtain ⟨v, hv1, _⟩ := h1
      obtain ⟨w, hw1, _⟩ := h2
      rw [hv1] at hw1
      cases hw1
    rw [← Finset.card_univ, hsplit, Finset.card_union_of_disjoint hd1,
      Finset.card_union_of_disjoint hd2,
      card_johnsonDarts, card_starInDarts, card_starOutDarts]
    omega
  have hstar_sum : (∑ w : InvArcClass k,
      if w = .starIn ∨ w = .starOut then (invArcSet n k m vStar w).card else 0) = 2 * m := by
    have hne : (InvArcClass.starIn : InvArcClass k) ≠ .starOut := by intro h; cases h
    rw [Finset.sum_eq_add (InvArcClass.starIn) (InvArcClass.starOut) hne
      (fun w _ ⟨h1, h2⟩ ↦ by simp [h1, h2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [or_true, true_or, ↓reduceIte, card_invArcSet]
    omega
  have hrem_sum : (∑ w : InvArcClass k, invArcClassCard n k w) +
      (∑ w : InvArcClass k,
        if w = .starIn ∨ w = .starOut then (invArcSet n k m vStar w).card else 0) =
      ∑ w : InvArcClass k, (invArcSet n k m vStar w).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w = .starIn ∨ w = .starOut
    · rcases hw with rfl | rfl <;> simp [invArcClassCard]
    · simp [hw, card_invArcSet_eq_invArcClassCard vStar w hw]
  omega

private noncomputable def initOverlapScalar (n k m : ℕ) : ℝ :=
  ∑ w : InvArcClass k,
    if w = .starIn ∨ w = .starOut then 0
    else ((invArcClassCard n k w : ℝ) /
      (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
        Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))) *
      Option.elim (invArcOriginIdx w) 0 (branchScaledEigvec n k m)

private lemma branchScaledEigvec_sub_one_uniform {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ δ > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ j : Fin (k + 1),
      |branchScaledEigvec n k m j - 1| < δ := by
  rcases katoEigvecBranch_sub_one_bound hk (m : ℝ) with ⟨ε₀, C₂, hε₀, hC₂, hbound⟩
  intro δ hδ
  have h1 : ∀ᶠ n : ℕ in atTop, |branchScaleCoeff n k m - 1| < δ / 3 :=
    (Metric.tendsto_nhds.mp (branchScaleCoeff_tendsto_one hk hm)) (δ / 3) (by positivity)
  have h2 : ∀ᶠ n : ℕ in atTop, |branchScaleCoeff n k m| < 2 := by
    have := (Metric.tendsto_nhds.mp (branchScaleCoeff_tendsto_one hk hm)) 1 zero_lt_one
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn
    linarith [abs_sub_abs_le_abs_sub (branchScaleCoeff n k m) 1, show |(1 : ℝ)| = 1 from abs_one]
  have h3 : ∀ᶠ n : ℕ in atTop, ((k * (n - k) : ℝ))⁻¹ < ε₀ :=
    (tendsto_inv_deg_zero hk).eventually (gt_mem_nhds hε₀)
  have h4 : ∀ᶠ n : ℕ in atTop, 2 * (C₂ * ((k * (n - k) : ℝ))⁻¹) < δ / 3 := by
    have h4' : Tendsto (fun n : ℕ ↦ (2 * C₂) * ((k * (n - k) : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_deg_zero hk).const_mul (2 * C₂)
    simpa [mul_assoc] using h4'.eventually (gt_mem_nhds (by positivity : 0 < δ / 3))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (eventually_inv_deg_pos hk |>.and (h1.and (h2.and (h3.and h4))))
  refine ⟨max (2 * k + 1) N₁, le_max_left _ _, fun n hn j ↦ ?_⟩
  obtain ⟨hpos, h1n, h2n, h3n, h4n⟩ := hN₁ n (le_of_max_le_right hn)
  have hf := hbound _ ⟨hpos, h3n⟩ j
  have hid : branchScaledEigvec n k m j - 1 =
      branchScaleCoeff n k m * (katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j - 1) +
        (branchScaleCoeff n k m - 1) := by
    dsimp only [branchScaledEigvec]; ring
  rw [hid]
  calc
    |branchScaleCoeff n k m * (katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j - 1) +
        (branchScaleCoeff n k m - 1)|
        ≤ |branchScaleCoeff n k m| *
            |katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) j - 1| +
          |branchScaleCoeff n k m - 1| := by
            rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 2 * (C₂ * ((k * (n - k) : ℝ))⁻¹) + |branchScaleCoeff n k m - 1| := by
          gcongr
    _ < δ / 3 + δ / 3 := add_lt_add h4n h1n
    _ < δ := by linarith

private lemma initOverlapScalar_tendsto_one {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ initOverlapScalar n k m) atTop (nhds 1) := by
  have hbase_tendsto : Tendsto (fun n : ℕ ↦
      ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) /
        (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
          Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ)))
      atTop (nhds 1) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (Z_div_card_johnsonDarts_tendsto (m := m) hk)).inv₀ (by norm_num : Real.sqrt 1 ≠ 0)
    rw [Real.sqrt_one, inv_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hAJ_pos : (0 : ℝ) < ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
    have hZ_pos : (0 : ℝ) < ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * m + k * (n - k) * Nat.choose n k by
        have : 0 < k * (n - k) * Nat.choose n k :=
          Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
        omega)
    dsimp only [Function.comp]
    rw [Real.sqrt_div hZ_pos.le, inv_div]
    have hsq : ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) =
        Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
          Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) :=
      (Real.mul_self_sqrt hAJ_pos.le).symm
    nth_rw 2 [hsq]
    field_simp [(Real.sqrt_pos.mpr hAJ_pos).ne', (Real.sqrt_pos.mpr hZ_pos).ne']
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₁, h2k1, hN₁⟩ := branchScaledEigvec_sub_one_uniform hk hm (η / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hbase_tendsto (η / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have h2k : 2 * k + 1 ≤ n := le_trans h2k1 hn1
  let vStar := canonicalCenter n k (by omega)
  have hsum_card : ∑ w : InvArcClass k, (invArcClassCard n k w : ℝ) =
      ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
    exact_mod_cast sum_invArcClassCard_eq_card_johnsonDarts (m := m) hk vStar
  let base := ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) /
    (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
      Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))
  have hbase_eq : (∑ w : InvArcClass k,
      if w = .starIn ∨ w = .starOut then (0 : ℝ)
      else (invArcClassCard n k w : ℝ) /
        (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
          Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))) = base := by
    have hite : ∀ w : InvArcClass k,
        (if w = .starIn ∨ w = .starOut then (0 : ℝ)
        else (invArcClassCard n k w : ℝ) /
          (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
            Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))) =
        (invArcClassCard n k w : ℝ) /
          (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
            Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ)) := fun w ↦ by
      by_cases hw : w = .starIn ∨ w = .starOut
      · rcases hw with rfl | rfl <;> simp [invArcClassCard]
      · simp [hw]
    simp_rw [hite, ← Finset.sum_div, hsum_card]; rfl
  have hbase_le : base ≤ 1 := by
    dsimp only [base]
    have hAJ_pos : (0 : ℝ) < ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
    have hAJ_le_Z : ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) ≤
        ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_left _ _
    have hsq_le : ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) ≤
        Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
          Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
      calc
        ((k * (n - k) * Nat.choose n k : ℕ) : ℝ)
            = Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
                Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) :=
              (Real.mul_self_sqrt hAJ_pos.le).symm
        _ ≤ Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
              Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAJ_le_Z) (Real.sqrt_nonneg _)
    exact (div_le_one (by positivity)).mpr hsq_le
  have hdiff1 : |initOverlapScalar n k m - base| ≤ η / 2 := by
    rw [← hbase_eq]
    dsimp only [initOverlapScalar]
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm_le : ∀ w : InvArcClass k,
        |(if w = .starIn ∨ w = .starOut then 0
          else ((invArcClassCard n k w : ℝ) /
            (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
              Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))) *
            Option.elim (invArcOriginIdx w) 0 (branchScaledEigvec n k m)) -
          (if w = .starIn ∨ w = .starOut then 0
          else (invArcClassCard n k w : ℝ) /
            (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
              Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ)))| ≤
        ((invArcClassCard n k w : ℝ) /
          (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
            Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))) * (η / 2) := by
      intro w
      by_cases hw : w = .starIn ∨ w = .starOut
      · rcases hw with rfl | rfl <;> simp [invArcClassCard]
      · simp only [hw, ↓reduceIte]
        have horig : ∃ j : Fin (k + 1), invArcOriginIdx w = some j := by
          cases w with
          | loop j => exact ⟨_, rfl⟩
          | forward j => exact ⟨_, rfl⟩
          | backward j => exact ⟨_, rfl⟩
          | starIn => simp at hw
          | starOut => simp at hw
        obtain ⟨j, hj⟩ := horig
        rw [hj]
        simp only [Option.elim]
        set c := (invArcClassCard n k w : ℝ) /
          (Real.sqrt ((k * (n - k) * Nat.choose n k : ℕ) : ℝ) *
            Real.sqrt ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ))
        have hc : 0 ≤ c := by dsimp only [c]; positivity
        rw [show c * branchScaledEigvec n k m j - c = c * (branchScaledEigvec n k m j - 1) by ring,
          abs_mul, abs_of_nonneg hc]
        exact mul_le_mul_of_nonneg_left (hN₁ n hn1 j).le hc
    refine le_trans (Finset.sum_le_sum fun w _ ↦ hterm_le w) ?_
    rw [← Finset.sum_mul, ← Finset.sum_div, hsum_card]
    exact mul_le_of_le_one_left (by positivity) hbase_le
  have hdiff2 : |base - 1| < η / 2 := by simpa [Real.dist_eq, base] using hN₂ n hn2
  rw [Real.dist_eq]
  linarith [abs_sub_le (initOverlapScalar n k m) base 1]

private lemma exp_two_mode_starOut_comb (θ : ℝ) (t : ℕ) :
    Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
        (1 - Complex.exp (-Complex.I * (θ : ℂ))) * (-Complex.exp (Complex.I * (θ : ℂ))) +
      Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) *
        (1 - Complex.exp (Complex.I * (θ : ℂ))) * (-Complex.exp (-Complex.I * (θ : ℂ))) =
    ((4 * Real.sin (θ / 2) * Real.sin (((t : ℝ) + 1 / 2) * θ) : ℝ) : ℂ) := by
  have he : ∀ s : ℝ,
      Complex.exp ((s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ)) *
        (1 - Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ))) *
        (-Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ))) =
      Complex.exp ((s * ((t : ℝ) * θ) : ℝ) * Complex.I) -
        Complex.exp ((s * (((t : ℝ) + 1) * θ) : ℝ) * Complex.I) := by
    intro s
    have ha : (s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ) + (s : ℂ) * Complex.I * (θ : ℂ) =
        (s * (((t : ℝ) + 1) * θ) : ℝ) * Complex.I := by push_cast; ring
    have hb : (s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ) +
        (-(s : ℂ) * Complex.I * (θ : ℂ) + (s : ℂ) * Complex.I * (θ : ℂ)) =
        (s * ((t : ℝ) * θ) : ℝ) * Complex.I := by push_cast; ring
    calc
      Complex.exp ((s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ)) *
          (1 - Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ))) *
          (-Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ)))
          = Complex.exp ((s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ)) *
              (Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
                Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ))) -
            Complex.exp ((s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ)) *
              Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ)) := by ring
      _ = Complex.exp ((s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ) +
            (-(s : ℂ) * Complex.I * (θ : ℂ) + (s : ℂ) * Complex.I * (θ : ℂ))) -
          Complex.exp ((s : ℂ) * Complex.I * (t : ℂ) * (θ : ℂ) +
            (s : ℂ) * Complex.I * (θ : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      _ = _ := by rw [ha, hb]
  have he1 : Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
      (1 - Complex.exp (-Complex.I * (θ : ℂ))) * (-Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (((t : ℝ) * θ : ℝ) * Complex.I) -
        Complex.exp ((((t : ℝ) + 1) * θ : ℝ) * Complex.I) := by
    convert he 1 using 3 <;> simp
  have he2 : Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) *
      (1 - Complex.exp (Complex.I * (θ : ℂ))) * (-Complex.exp (-Complex.I * (θ : ℂ))) =
      Complex.exp ((-((t : ℝ) * θ) : ℝ) * Complex.I) -
        Complex.exp ((-(((t : ℝ) + 1) * θ) : ℝ) * Complex.I) := by
    convert he (-1) using 3 <;> simp
  rw [he1, he2]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.ofReal_re]
    have htrig : Real.cos ((t : ℝ) * θ) - Real.cos (((t : ℝ) + 1) * θ) =
        2 * Real.sin (θ / 2) * Real.sin (((t : ℝ) + 1 / 2) * θ) := by
      have hc1 := Real.cos_sub (((t : ℝ) + 1 / 2) * θ) (θ / 2)
      have hc2 := Real.cos_add (((t : ℝ) + 1 / 2) * θ) (θ / 2)
      rw [show ((t : ℝ) + 1 / 2) * θ - θ / 2 = (t : ℝ) * θ by ring] at hc1
      rw [show ((t : ℝ) + 1 / 2) * θ + θ / 2 = ((t : ℝ) + 1) * θ by ring] at hc2
      linarith
    ring_nf at htrig ⊢
    linarith [htrig]
  · simp only [Complex.add_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Complex.ofReal_im]
    ring

private lemma starOut_inner_uniform_approx {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ η > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (vStar : JohnsonVertex n k) (t : ℕ),
      ‖(∑ a : (johnsonStarGraph n k m vStar).Dart,
          star (invArcBasisVec n k m vStar .starOut a) * evolveState n k m vStar t a) -
        ((1 / Real.sqrt 2 * Real.sin ((t : ℝ) * pulsationAngle n k m) : ℝ) : ℂ)‖ < η := by
  intro η hη
  have hθ_pos_ev := eventually_pulsationAngle_mem_Ioo hk hm
  have hθ_zero_ev := (Metric.tendsto_nhds.mp (pulsationAngle_tendsto_zero hk hm))
    (η / 4) (by positivity)
  have hcos_half_lim : Tendsto (fun n : ℕ ↦ Real.cos (pulsationAngle n k m / 2))
      atTop (nhds 1) := by
    have hc := Real.continuous_cos.continuousAt.tendsto.comp
      ((pulsationAngle_tendsto_zero hk hm).div_const 2)
    rw [zero_div, Real.cos_zero] at hc; exact hc
  have hcos_sq_lim : Tendsto (fun n : ℕ ↦ Real.cos (pulsationAngle n k m / 2) ^ 2)
      atTop (nhds 1) := by simpa using hcos_half_lim.pow 2
  have hcos_half_ev : ∀ᶠ n : ℕ in atTop,
      Real.cos (pulsationAngle n k m / 2) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
    filter_upwards [hθ_pos_ev,
      hcos_half_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hθ hgt'
    refine ⟨hgt', ?_⟩
    rcases hθ with ⟨hθ0, hθpi⟩
    have hlt := Real.strictAntiOn_cos (a := 0) (b := pulsationAngle n k m / 2)
      ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    exact lt_of_lt_of_eq hlt Real.cos_zero
  have hbeta_lim : Tendsto (fun n : ℕ ↦
      (Real.sqrt (piStarLeafWeight n k m) / (2 * Real.sin (pulsationAngle n k m / 2))) *
        (initOverlapScalar n k m * branchScaledEigvec n k m 0 /
          Real.cos (pulsationAngle n k m / 2) ^ 2))
      atTop (nhds (1 / Real.sqrt 2)) := by
    have h3 : Tendsto (fun n : ℕ ↦ branchScaledEigvec n k m 0) atTop (nhds 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N', _, hN'⟩ := branchScaledEigvec_sub_one_uniform hk hm ε hε
      exact ⟨N', fun n hn ↦ by rw [Real.dist_eq]; exact hN' n hn 0⟩
    have h234 := ((initOverlapScalar_tendsto_one hk hm).mul h3).div hcos_sq_lim one_ne_zero
    rw [one_mul, div_one] at h234
    simpa using (sqrt_piStarLeafWeight_div_two_sin_half_tendsto hk hm).mul h234
  have hbeta_ev : ∀ᶠ n : ℕ in atTop,
      |(Real.sqrt (piStarLeafWeight n k m) / (2 * Real.sin (pulsationAngle n k m / 2))) *
        (initOverlapScalar n k m * branchScaledEigvec n k m 0 /
          Real.cos (pulsationAngle n k m / 2) ^ 2) - 1 / Real.sqrt 2| < η / 4 := by
    filter_upwards [(Metric.tendsto_nhds.mp hbeta_lim) (η / 4) (by positivity)] with n hn
    rwa [Real.dist_eq] at hn
  have htrunc_lim : Tendsto (fun n : ℕ ↦
      2 * Real.sqrt (max 0 (1 - (initOverlapScalar n k m ^ 2 /
        Real.cos (pulsationAngle n k m / 2) ^ 2)))) atTop (nhds 0) := by
    have hdiv := ((initOverlapScalar_tendsto_one hk hm).pow 2).div hcos_sq_lim one_ne_zero
    rw [one_pow, div_one] at hdiv
    have hsub : Tendsto (fun n : ℕ ↦
        1 - (initOverlapScalar n k m ^ 2 / Real.cos (pulsationAngle n k m / 2) ^ 2))
        atTop (nhds 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    have hmax : Tendsto (fun n : ℕ ↦
        max 0 (1 - (initOverlapScalar n k m ^ 2 / Real.cos (pulsationAngle n k m / 2) ^ 2)))
        atTop (nhds 0) := by simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hsub
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hmax).const_mul 2
  have htrunc_ev : ∀ᶠ n : ℕ in atTop,
      2 * Real.sqrt (max 0 (1 - (initOverlapScalar n k m ^ 2 /
        Real.cos (pulsationAngle n k m / 2) ^ 2))) < η / 4 :=
    htrunc_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 4))
  rcases perturbT_mulVec_katoEigvecBranch hk (m : ℝ) with ⟨ε₁, hε₁, heig_branch⟩
  have heps_ev : ∀ᶠ n : ℕ in atTop, |((k * (n - k) : ℝ))⁻¹| < ε₁ := by
    filter_upwards [eventually_inv_deg_pos hk,
      (tendsto_inv_deg_zero hk).eventually (gt_mem_nhds hε₁)] with n hpos hlt
    rwa [abs_of_pos hpos]
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hθ_pos_ev.and (hθ_zero_ev.and (hcos_half_ev.and (hbeta_ev.and (htrunc_ev.and heps_ev)))))
  refine ⟨max (max (2 * k + 1) (k + m + 1)) N₂,
    le_trans (le_max_left _ _) (le_max_left _ _), fun n hn vStar t ↦ ?_⟩
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have h2k : 2 * k + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hkm : k + m + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  obtain ⟨hθ_mem, hθ_small, hcos_half, hbeta, htrunc, heps_lt⟩ := hN₂ n hn2
  set θ := pulsationAngle n k m
  have hθ_Ioo : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨hθ_mem.1, lt_trans hθ_mem.2 (half_lt_self Real.pi_pos)⟩
  have hsin_θ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2
  have hhalf_pos : 0 < θ / 2 := by linarith [hθ_mem.1]
  have hsin_half_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [hθ_mem.2, Real.pi_pos])
  have hcos_half_pos : 0 < Real.cos (θ / 2) := by linarith [hcos_half.1]
  have hm_lt_d : m < k * (n - k) := by
    have h1 : 1 * (m + 1) ≤ k * (n - k) := Nat.mul_le_mul hk (by omega)
    omega
  have hg₀_eig : symWalkMatrix n k m *ᵥ branchNormEigvec n k m =
      Real.cos θ • branchNormEigvec n k m := by
    have hT_eig : projWalkMatrix n k m *ᵥ
        katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) =
        Real.cos θ • katoEigvecBranch k (m : ℝ) (((k * (n - k) : ℝ))⁻¹) := by
      rw [projWalkMatrix_eq_perturbT hk h2k hm_lt_d, pulsationAngle_cos_eq hθ_mem]
      exact heig_branch _ heps_lt
    have hJ_unnorm :=
      (projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec hk h2k (Real.cos θ) _).mp hT_eig
    ext j
    have hj := congrFun hJ_unnorm j
    simp only [branchNormEigvec, branchUnnormVec, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul] at hj ⊢
    simp_rw [mul_div_assoc']; rw [← Finset.sum_div, hj]
  let gC : Fin (k + 1) → ℂ := fun j ↦ (branchNormEigvec n k m j : ℂ)
  let fC : Fin (k + 1) → ℂ := fun j ↦ (branchScaledEigvec n k m j : ℂ)
  have hgC_eq : gC = fun j ↦ (Real.sqrt (normPiWeight n k m j) : ℂ) * fC j := by
    ext j; dsimp only [gC, fC]
    rw [branchNormEigvec_eq_sqrt_normPi_mul hk h2k j, Complex.ofReal_mul]
  let ψPlus := smtDartState n k m vStar 1 θ gC
  let ψMinus := smtDartState n k m vStar (-1) θ gC
  let cPlus := ∑ a, star (ψPlus a) * initialState n k m vStar a
  let cMinus := ∑ a, star (ψMinus a) * initialState n k m vStar a
  have hc_sign : ∀ s : ℝ,
      (∑ a : (johnsonStarGraph n k m vStar).Dart,
        star (smtDartState n k m vStar s θ gC a) * initialState n k m vStar a) =
      ((1 - Complex.exp ((-(s : ℂ)) * Complex.I * (θ : ℂ))) /
        ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) * (initOverlapScalar n k m : ℂ) := by
    intro s
    have hconj : (∑ a : (johnsonStarGraph n k m vStar).Dart,
          star (smtDartState n k m vStar s θ gC a) * initialState n k m vStar a) =
        star (∑ a : (johnsonStarGraph n k m vStar).Dart,
          star (initialState n k m vStar a) * smtDartState n k m vStar s θ gC a) := by
      simp only [star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hinit : (∑ a : (johnsonStarGraph n k m vStar).Dart,
          star (initialState n k m vStar a) * smtDartState n k m vStar s θ gC a) =
        ((1 - Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ))) /
          ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) * (initOverlapScalar n k m : ℂ) := by
      rw [hgC_eq, smtDartState_inner_initialState_formula hk h2k hm vStar fC]
      congr 1
      dsimp only [initOverlapScalar]; push_cast
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w = .starIn ∨ w = .starOut
      · simp [hw]
      · simp only [hw, ↓reduceIte, card_invArcSet_eq_invArcClassCard vStar w hw]
        cases invArcOriginIdx w <;> simp [fC]
    rw [hconj, hinit, star_mul', star_div₀, star_sub, star_one,
      Complex.star_def, ← Complex.exp_conj]
    have harg : star (((s : ℂ)) * Complex.I * (θ : ℂ)) =
        (-(s : ℂ)) * Complex.I * (θ : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [Complex.star_def] at harg
    rw [harg]; simp only [Complex.conj_ofReal]
  have hcPlus_eq : cPlus = ((1 - Complex.exp (-Complex.I * (θ : ℂ))) /
      ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) * (initOverlapScalar n k m : ℂ) := by
    convert hc_sign 1 using 4; simp
  have hcMinus_eq : cMinus = ((1 - Complex.exp (Complex.I * (θ : ℂ))) /
      ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) * (initOverlapScalar n k m : ℂ) := by
    convert hc_sign (-1) using 4; simp
  have hsin_prod : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hden_sq_real : (Real.sqrt 2 * |Real.sin θ|) ^ 2 =
      8 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs, hsin_prod]; ring
  have hnorm_c_sum : ‖cPlus‖ ^ 2 + ‖cMinus‖ ^ 2 =
      initOverlapScalar n k m ^ 2 / Real.cos (θ / 2) ^ 2 := by
    have hexp_norm : ∀ s : ℝ, s = 1 ∨ s = -1 →
        ‖1 - Complex.exp ((s : ℂ) * Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      intro s hs
      have harg : (s : ℂ) * Complex.I * (θ : ℂ) = ((s * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
        Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im]
      have hcs : Real.cos (s * θ) = Real.cos θ := by rcases hs with rfl | rfl <;> simp
      have hss : Real.sin (s * θ) ^ 2 = Real.sin θ ^ 2 := by rcases hs with rfl | rfl <;> simp
      have h1 : (1 - Real.cos (s * θ)) * (1 - Real.cos (s * θ)) +
          (0 - Real.sin (s * θ)) * (0 - Real.sin (s * θ)) = 2 - 2 * Real.cos θ := by
        rw [hcs]; linear_combination hss + Real.sin_sq_add_cos_sq θ
      have h2 := Real.sin_sq_eq_half_sub (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
    rw [hcPlus_eq, hcMinus_eq]
    simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
    have hp1 : ‖1 - Complex.exp (-Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      convert hexp_norm (-1) (Or.inr rfl) using 3; simp
    have hp2 : ‖1 - Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      convert hexp_norm 1 (Or.inl rfl) using 3; simp
    rw [hp1, hp2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsin_prod]
    field_simp [hsin_half_pos.ne', hcos_half_pos.ne']; ring
  have happrox := evolveState_inner_invArcBasisVec_approx hk h2k hm vStar hθ_Ioo
    (branchNormEigvec_norm_sq hk h2k) hg₀_eig .starOut t
  dsimp only at happrox
  rw [hnorm_c_sum] at happrox
  have hout_plus : (∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starOut a) * ψPlus a) =
      -((Real.sqrt (piStarLeafWeight n k m) : ℂ) /
        ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ : ℂ)) * (branchScaledEigvec n k m 0 : ℂ) := by
    dsimp only [ψPlus]; rw [hgC_eq, smtDartState_inner_starOut hk h2k hm vStar fC]
    simp only [Complex.ofReal_one, one_mul]; rfl
  have hout_minus : (∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starOut a) * ψMinus a) =
      -((Real.sqrt (piStarLeafWeight n k m) : ℂ) /
        ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (θ : ℂ)) * (branchScaledEigvec n k m 0 : ℂ) := by
    dsimp only [ψMinus]; rw [hgC_eq, smtDartState_inner_starOut hk h2k hm vStar fC]
    have harg : ((-1 : ℝ) : ℂ) * Complex.I * (θ : ℂ) = -Complex.I * (θ : ℂ) := by push_cast; ring
    rw [harg]
  let beta : ℝ := (Real.sqrt (piStarLeafWeight n k m) / (2 * Real.sin (θ / 2))) *
    (initOverlapScalar n k m * branchScaledEigvec n k m 0 / Real.cos (θ / 2) ^ 2)
  let twoMode : ℂ :=
    Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * cPlus *
        (∑ a : (johnsonStarGraph n k m vStar).Dart,
          star (invArcBasisVec n k m vStar .starOut a) * ψPlus a) +
      Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) * cMinus *
        (∑ a : (johnsonStarGraph n k m vStar).Dart,
          star (invArcBasisVec n k m vStar .starOut a) * ψMinus a)
  have htwomode_eq : twoMode = ((beta * Real.sin (((t : ℝ) + 1 / 2) * θ) : ℝ) : ℂ) := by
    dsimp only [twoMode]
    rw [hcPlus_eq, hcMinus_eq, hout_plus, hout_minus]
    have hden_sq : ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ) *
        ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ) =
        ((8 * Real.sin (θ / 2) ^ 2 * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; rw [← sq]; exact hden_sq_real
    have hden_ne : ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
        (abs_ne_zero.mpr hsin_θ_pos.ne'))
    have hfac :
        Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
            (((1 - Complex.exp (-Complex.I * (θ : ℂ))) /
              ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) * (initOverlapScalar n k m : ℂ)) *
            (-((Real.sqrt (piStarLeafWeight n k m) : ℂ) /
              ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (θ : ℂ)) * (branchScaledEigvec n k m 0 : ℂ)) +
          Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) *
            (((1 - Complex.exp (Complex.I * (θ : ℂ))) /
              ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) * (initOverlapScalar n k m : ℂ)) *
            (-((Real.sqrt (piStarLeafWeight n k m) : ℂ) /
              ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (θ : ℂ)) * (branchScaledEigvec n k m 0 : ℂ)) =
        ((Real.sqrt (piStarLeafWeight n k m) : ℂ) * (initOverlapScalar n k m : ℂ) *
          (branchScaledEigvec n k m 0 : ℂ) *
          (Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) *
              (1 - Complex.exp (-Complex.I * (θ : ℂ))) * (-Complex.exp (Complex.I * (θ : ℂ))) +
            Complex.exp (-Complex.I * (t : ℂ) * (θ : ℂ)) *
              (1 - Complex.exp (Complex.I * (θ : ℂ))) * (-Complex.exp (-Complex.I * (θ : ℂ))))) /
          (((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ) * ((Real.sqrt 2 * |Real.sin θ| : ℝ) : ℂ)) := by
      field_simp [hden_ne]
    rw [hfac, exp_two_mode_starOut_comb θ t, hden_sq]
    dsimp only [beta]; push_cast
    have hsh_c : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_half_pos.ne'
    have hch_c : (Real.cos (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_half_pos.ne'
    field_simp [hsh_c, hch_c]; ring
  have hsin_shift : |Real.sin (((t : ℝ) + 1 / 2) * θ) - Real.sin ((t : ℝ) * θ)| ≤ η / 4 := by
    have h1 := Real.abs_sin_sub_sin_le (((t : ℝ) + 1 / 2) * θ) ((t : ℝ) * θ)
    rw [show ((t : ℝ) + 1 / 2) * θ - (t : ℝ) * θ = θ / 2 by ring, abs_of_pos hhalf_pos] at h1
    have h2 : θ < η / 4 := by
      have := hθ_small; rwa [Real.dist_eq, sub_zero, abs_of_pos hθ_mem.1] at this
    linarith [hθ_mem.1]
  have hbeta_term_bound :
      |beta * Real.sin (((t : ℝ) + 1 / 2) * θ) -
        (1 / Real.sqrt 2) * Real.sin ((t : ℝ) * θ)| < η / 2 := by
    have hsplit : beta * Real.sin (((t : ℝ) + 1 / 2) * θ) -
        (1 / Real.sqrt 2) * Real.sin ((t : ℝ) * θ) =
        (beta - 1 / Real.sqrt 2) * Real.sin (((t : ℝ) + 1 / 2) * θ) +
          (1 / Real.sqrt 2) * (Real.sin (((t : ℝ) + 1 / 2) * θ) - Real.sin ((t : ℝ) * θ)) := by
      ring
    rw [hsplit]
    have hs_le1 : |Real.sin (((t : ℝ) + 1 / 2) * θ)| ≤ 1 := Real.abs_sin_le_one _
    have hinv_sqrt2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
    have hinv_sqrt2_le : 1 / Real.sqrt 2 ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.le_sqrt_of_sq_le (by norm_num))
    calc
      |(beta - 1 / Real.sqrt 2) * Real.sin (((t : ℝ) + 1 / 2) * θ) +
          (1 / Real.sqrt 2) * (Real.sin (((t : ℝ) + 1 / 2) * θ) - Real.sin ((t : ℝ) * θ))|
          ≤ |beta - 1 / Real.sqrt 2| * |Real.sin (((t : ℝ) + 1 / 2) * θ)| +
            |1 / Real.sqrt 2| * |Real.sin (((t : ℝ) + 1 / 2) * θ) - Real.sin ((t : ℝ) * θ)| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |beta - 1 / Real.sqrt 2| * 1 + 1 * (η / 4) := by
            rw [abs_of_nonneg hinv_sqrt2]; gcongr
      _ < η / 4 + η / 4 := add_lt_add_of_lt_of_le
            (by dsimp only [beta]; rw [mul_one]; exact hbeta) (by linarith [hsin_shift])
      _ = η / 2 := by ring
  let target : ℂ := ((1 / Real.sqrt 2 * Real.sin ((t : ℝ) * θ) : ℝ) : ℂ)
  have h1 : ‖(∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starOut a) * evolveState n k m vStar t a) -
      twoMode‖ < η / 4 := lt_of_le_of_lt happrox htrunc
  have h2 : ‖twoMode - target‖ < η / 2 := by
    dsimp only [target]
    rw [htwomode_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hbeta_term_bound
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starOut a) * evolveState n k m vStar t a)
    twoMode target
  linarith

/-- Uniform trigonometric approximation of the star-graph finding probability
(`\eqref{eq: state star}`, lines 1094–1099):
$\sup_{v^*, t \in \mathbb{N}} |p_s(t) - \sin^2(t\theta)| \to 0$ as $n \to \infty$. -/
theorem starFindingProb_uniform_approx {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ η > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ (vStar : JohnsonVertex n k) (t : ℕ),
      |starFindingProb n k m vStar t - Real.sin ((t : ℝ) * pulsationAngle n k m) ^ 2| < η := by
  intro η hη
  let δ : ℝ := min 1 (η / 12)
  obtain ⟨N₁, h2k1, hN₁⟩ :=
    starOut_inner_uniform_approx hk hm δ (lt_min zero_lt_one (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (pulsationAngle_tendsto_zero hk hm)) (η / 4) (by positivity))
  refine ⟨max N₁ N₂, le_trans h2k1 (le_max_left _ _), fun n hn vStar t ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  rcases t with _ | s
  · simp [starFindingProb_zero, hη]
  · set θ := pulsationAngle n k m
    let S_out (r : ℕ) : ℂ := ∑ a : (johnsonStarGraph n k m vStar).Dart,
      star (invArcBasisVec n k m vStar .starOut a) * evolveState n k m vStar r a
    have hprob_eq : starFindingProb n k m vStar (s + 1) =
        ‖S_out s‖ ^ 2 + ‖S_out (s + 1)‖ ^ 2 := by
      dsimp only [S_out]
      rw [starFindingProb_eq_normSq_starIn_add_starOut hm vStar (s + 1),
        evolveState_starIn_step_eq_neg_starOut vStar s, norm_neg]
    have hsq_diff : ∀ r : ℕ, |‖S_out r‖ ^ 2 - (1 / 2) * Real.sin ((r : ℝ) * θ) ^ 2| < η / 4 := by
      intro r
      let w : ℂ := ((1 / Real.sqrt 2 * Real.sin ((r : ℝ) * θ) : ℝ) : ℂ)
      have hzw : ‖S_out r - w‖ < δ := hN₁ n hn1 vStar r
      have hw_norm : ‖w‖ ≤ 1 := by
        dsimp only [w]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2)]
        have h1 : 1 / Real.sqrt 2 ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr (by norm_num))).mpr (Real.le_sqrt_of_sq_le (by norm_num))
        nlinarith [Real.abs_sin_le_one ((r : ℝ) * θ), abs_nonneg (Real.sin ((r : ℝ) * θ))]
      have hz_norm : ‖S_out r‖ ≤ 2 := by
        linarith [norm_le_norm_add_norm_sub' (S_out r) w, show δ ≤ 1 from min_le_left _ _]
      have hw_sq : ‖w‖ ^ 2 = (1 / 2) * Real.sin ((r : ℝ) * θ) ^ 2 := by
        dsimp only [w]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, one_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hsum_nn : 0 ≤ ‖S_out r‖ + ‖w‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [← hw_sq, show ‖S_out r‖ ^ 2 - ‖w‖ ^ 2 = (‖S_out r‖ - ‖w‖) * (‖S_out r‖ + ‖w‖) by ring,
        abs_mul, abs_of_nonneg hsum_nn]
      have hnorm_sub : |‖S_out r‖ - ‖w‖| ≤ ‖S_out r - w‖ := abs_norm_sub_norm_le (S_out r) w
      have hδ_le : δ ≤ η / 12 := min_le_right _ _
      nlinarith [norm_nonneg (S_out r), norm_nonneg w, abs_nonneg (‖S_out r‖ - ‖w‖)]
    have hsin_step : |(1 / 2) * Real.sin ((s : ℝ) * θ) ^ 2 +
        (1 / 2) * Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2 -
        Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2| < η / 4 := by
      rw [show (1 / 2) * Real.sin ((s : ℝ) * θ) ^ 2 +
          (1 / 2) * Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2 -
          Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2 =
          (1 / 2) * (Real.sin ((s : ℝ) * θ) - Real.sin (((s + 1 : ℕ) : ℝ) * θ)) *
            (Real.sin ((s : ℝ) * θ) + Real.sin (((s + 1 : ℕ) : ℝ) * θ)) by ring,
        abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hs1 : |Real.sin ((s : ℝ) * θ) - Real.sin (((s + 1 : ℕ) : ℝ) * θ)| ≤ |θ| := by
        have h := Real.abs_sin_sub_sin_le ((s : ℝ) * θ) (((s + 1 : ℕ) : ℝ) * θ)
        push_cast at h ⊢
        rwa [show (s : ℝ) * θ - ((s : ℝ) + 1) * θ = -θ by ring, abs_neg] at h
      have hs2 : |Real.sin ((s : ℝ) * θ) + Real.sin (((s + 1 : ℕ) : ℝ) * θ)| ≤ 2 := by
        linarith [abs_add_le (Real.sin ((s : ℝ) * θ)) (Real.sin (((s + 1 : ℕ) : ℝ) * θ)),
          Real.abs_sin_le_one ((s : ℝ) * θ), Real.abs_sin_le_one (((s + 1 : ℕ) : ℝ) * θ)]
      have hθ_small : |θ| < η / 4 := by have := hN₂ n hn2; rwa [Real.dist_eq, sub_zero] at this
      nlinarith [abs_nonneg (Real.sin ((s : ℝ) * θ) - Real.sin (((s + 1 : ℕ) : ℝ) * θ)),
        abs_nonneg (Real.sin ((s : ℝ) * θ) + Real.sin (((s + 1 : ℕ) : ℝ) * θ)), abs_nonneg θ]
    rw [hprob_eq,
      show (‖S_out s‖ ^ 2 + ‖S_out (s + 1)‖ ^ 2) - Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2 =
        (‖S_out s‖ ^ 2 - (1 / 2) * Real.sin ((s : ℝ) * θ) ^ 2) +
        (‖S_out (s + 1)‖ ^ 2 - (1 / 2) * Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2) +
        ((1 / 2) * Real.sin ((s : ℝ) * θ) ^ 2 +
          (1 / 2) * Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2 -
          Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2) by ring]
    linarith [abs_add_le
      ((‖S_out s‖ ^ 2 - (1 / 2) * Real.sin ((s : ℝ) * θ) ^ 2) +
        (‖S_out (s + 1)‖ ^ 2 - (1 / 2) * Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2))
      ((1 / 2) * Real.sin ((s : ℝ) * θ) ^ 2 +
        (1 / 2) * Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2 -
        Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2),
      abs_add_le (‖S_out s‖ ^ 2 - (1 / 2) * Real.sin ((s : ℝ) * θ) ^ 2)
        (‖S_out (s + 1)‖ ^ 2 - (1 / 2) * Real.sin (((s + 1 : ℕ) : ℝ) * θ) ^ 2),
      hsq_diff s, hsq_diff (s + 1)]

/-! ### 4. Theorem 1 and Theorem 2 -/

private lemma optimalTimeSteps_mul_pulsationAngle_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (optimalTimeSteps n k m : ℝ) * pulsationAngle n k m)
      atTop (nhds (Real.pi / 2)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (pulsationAngle_tendsto_zero hk hm))
  filter_upwards [eventually_pulsationAngle_mem_Ioo hk hm] with n hθ
  have hle : (optimalTimeSteps n k m : ℝ) ≤ Real.pi / (2 * pulsationAngle n k m) :=
    Nat.floor_le (by have := Real.pi_pos; have := hθ.1; positivity)
  have hgt : Real.pi / (2 * pulsationAngle n k m) - 1 < (optimalTimeSteps n k m : ℝ) := by
    dsimp only [optimalTimeSteps]
    linarith [Nat.lt_floor_add_one (Real.pi / (2 * pulsationAngle n k m))]
  have hmul_le : (optimalTimeSteps n k m : ℝ) * pulsationAngle n k m ≤ Real.pi / 2 := by
    calc (optimalTimeSteps n k m : ℝ) * pulsationAngle n k m
        ≤ (Real.pi / (2 * pulsationAngle n k m)) * pulsationAngle n k m :=
          mul_le_mul_of_nonneg_right hle hθ.1.le
      _ = Real.pi / 2 := by field_simp [hθ.1.ne']
  have hmul_gt : Real.pi / 2 - pulsationAngle n k m <
      (optimalTimeSteps n k m : ℝ) * pulsationAngle n k m := by
    calc Real.pi / 2 - pulsationAngle n k m
        = (Real.pi / (2 * pulsationAngle n k m) - 1) * pulsationAngle n k m := by
          field_simp [hθ.1.ne']
      _ < (optimalTimeSteps n k m : ℝ) * pulsationAngle n k m :=
          mul_lt_mul_of_pos_right hgt hθ.1
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- **Theorem 1 (even multiples)**: for every $\ell \in \mathbb{N}$, the
star-graph finding probability after $2\ell \tau$ steps vanishes as $n \to \infty$ uniformly in the
center vertex $v^*$: $p_s(2\ell \tau) = o(1)$. -/
theorem pulsation_prob_even_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (ℓ : ℕ) :
    ∀ η > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ vStar : JohnsonVertex n k,
      starFindingProb n k m vStar (2 * ℓ * optimalTimeSteps n k m) < η := by
  intro η hη
  obtain ⟨N₁, h2k1, hN₁⟩ := starFindingProb_uniform_approx hk hm (η / 2) (by positivity)
  have harg_lim : Tendsto (fun n : ℕ ↦
      ((2 * ℓ * optimalTimeSteps n k m : ℕ) : ℝ) * pulsationAngle n k m)
      atTop (nhds ((ℓ : ℝ) * Real.pi)) := by
    have hmul := (optimalTimeSteps_mul_pulsationAngle_tendsto hk hm).const_mul (2 * (ℓ : ℝ))
    rw [show 2 * (ℓ : ℝ) * (Real.pi / 2) = (ℓ : ℝ) * Real.pi by ring] at hmul
    refine hmul.congr fun n ↦ ?_; push_cast; ring
  have hsin_lim : Tendsto (fun n : ℕ ↦
      Real.sin (((2 * ℓ * optimalTimeSteps n k m : ℕ) : ℝ) * pulsationAngle n k m) ^ 2)
      atTop (nhds 0) := by
    simpa [Real.sin_nat_mul_pi] using
      (Real.continuous_sin.continuousAt.tendsto.comp harg_lim).pow 2
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hsin_lim.eventually (gt_mem_nhds (by positivity : 0 < η / 2)))
  refine ⟨max N₁ N₂, le_trans h2k1 (le_max_left _ _), fun n hn vStar ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn) vStar (2 * ℓ * optimalTimeSteps n k m)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  linarith [(abs_lt.mp h1).2,
    sq_nonneg (Real.sin (((2 * ℓ * optimalTimeSteps n k m : ℕ) : ℝ) * pulsationAngle n k m))]

/-- **Theorem 1 (odd multiples)**: for every $\ell \in \mathbb{N}$, the
star-graph finding probability after $(2\ell + 1)\tau$ steps converges to $1$ as $n \to \infty$
uniformly in the center vertex $v^*$: $p_s((2\ell + 1)\tau) = 1 + o(1)$. -/
theorem pulsation_prob_odd_tendsto {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (ℓ : ℕ) :
    ∀ η > 0, ∃ N₀ : ℕ, 2 * k + 1 ≤ N₀ ∧ ∀ n ≥ N₀, ∀ vStar : JohnsonVertex n k,
      |starFindingProb n k m vStar ((2 * ℓ + 1) * optimalTimeSteps n k m) - 1| < η := by
  intro η hη
  obtain ⟨N₁, h2k1, hN₁⟩ := starFindingProb_uniform_approx hk hm (η / 2) (by positivity)
  have harg_lim : Tendsto (fun n : ℕ ↦
      (((2 * ℓ + 1) * optimalTimeSteps n k m : ℕ) : ℝ) * pulsationAngle n k m)
      atTop (nhds ((ℓ : ℝ) * Real.pi + Real.pi / 2)) := by
    have hmul := (optimalTimeSteps_mul_pulsationAngle_tendsto hk hm).const_mul (2 * (ℓ : ℝ) + 1)
    rw [show (2 * (ℓ : ℝ) + 1) * (Real.pi / 2) = (ℓ : ℝ) * Real.pi + Real.pi / 2 by ring] at hmul
    refine hmul.congr fun n ↦ ?_; push_cast; ring
  have hsin_lim : Tendsto (fun n : ℕ ↦
      Real.sin ((((2 * ℓ + 1) * optimalTimeSteps n k m : ℕ) : ℝ) * pulsationAngle n k m) ^ 2)
      atTop (nhds 1) := by
    have hcomp := (Real.continuous_sin.continuousAt.tendsto.comp harg_lim).pow 2
    rw [Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm ℓ 2, pow_mul] at hcomp
    norm_num at hcomp
    refine hcomp.congr fun n ↦ ?_; push_cast; ring
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp ((Metric.tendsto_nhds.mp hsin_lim) (η / 2) (by positivity))
  refine ⟨max N₁ N₂, le_trans h2k1 (le_max_left _ _), fun n hn vStar ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn) vStar ((2 * ℓ + 1) * optimalTimeSteps n k m)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq] at h2
  linarith [abs_sub_le (starFindingProb n k m vStar ((2 * ℓ + 1) * optimalTimeSteps n k m))
    (Real.sin ((((2 * ℓ + 1) * optimalTimeSteps n k m : ℕ) : ℝ) * pulsationAngle n k m) ^ 2) 1]

/-- **Theorem 2**: asymptotic scaling of the optimal running time
$\tau = \lfloor \pi / (2\theta) \rfloor$ in terms of $N = \binom{n}{k}$:
$$\tau \sim \frac{\pi \sqrt{k \cdot (k!)^{1/k}}}{2 \sqrt{2m}} \sqrt{N^{1 + 1/k}}$$
as $n \to \infty$ for fixed $k \ge 1$ and $m \ge 1$. -/
theorem optimalTimeSteps_asymptotic {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (optimalTimeSteps n k m : ℝ) /
      ((Real.pi * Real.sqrt ((k : ℝ) * ((Nat.factorial k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) /
        (2 * Real.sqrt (2 * (m : ℝ)))) *
       Real.sqrt ((Nat.choose n k : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)))))
      atTop (nhds 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let S : ℕ → ℝ := fun n ↦
    Real.sqrt (2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
      (((k * (n - k) : ℝ))⁻¹) ^ (k + 1))
  let D : ℕ → ℝ := fun n ↦
    (Real.pi * Real.sqrt ((k : ℝ) * ((Nat.factorial k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) /
      (2 * Real.sqrt (2 * (m : ℝ)))) *
    Real.sqrt ((Nat.choose n k : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)))
  have hfloor_div : Tendsto (fun n : ℕ ↦
      (optimalTimeSteps n k m : ℝ) / (Real.pi / (2 * pulsationAngle n k m)))
      atTop (nhds 1) := by
    have herr_lim : Tendsto (fun n : ℕ ↦ (2 * pulsationAngle n k m) / Real.pi)
        atTop (nhds 0) := by
      simpa using ((pulsationAngle_tendsto_zero hk hm).const_mul 2).div_const Real.pi
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_lim)
    filter_upwards [eventually_pulsationAngle_mem_Ioo hk hm] with n hθ
    have hT_pos : 0 < Real.pi / (2 * pulsationAngle n k m) :=
      div_pos Real.pi_pos (mul_pos two_pos hθ.1)
    have hle : (optimalTimeSteps n k m : ℝ) ≤ Real.pi / (2 * pulsationAngle n k m) :=
      Nat.floor_le hT_pos.le
    have hgt : Real.pi / (2 * pulsationAngle n k m) - 1 < (optimalTimeSteps n k m : ℝ) := by
      dsimp only [optimalTimeSteps]
      linarith [Nat.lt_floor_add_one (Real.pi / (2 * pulsationAngle n k m))]
    have hdiv_le : (optimalTimeSteps n k m : ℝ) / (Real.pi / (2 * pulsationAngle n k m)) ≤ 1 :=
      (div_le_one hT_pos).mpr hle
    have hdiv_gt : 1 - (2 * pulsationAngle n k m) / Real.pi <
        (optimalTimeSteps n k m : ℝ) / (Real.pi / (2 * pulsationAngle n k m)) := by
      rw [lt_div_iff₀ hT_pos]
      have : (1 - (2 * pulsationAngle n k m) / Real.pi) * (Real.pi / (2 * pulsationAngle n k m)) =
          Real.pi / (2 * pulsationAngle n k m) - 1 := by
        field_simp [Real.pi_pos.ne', hθ.1.ne']
      linarith
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hideal_S : Tendsto (fun n : ℕ ↦
      (Real.pi / (2 * pulsationAngle n k m)) / (Real.pi / (2 * S n))) atTop (nhds 1) := by
    have hinv := (pulsationAngle_asymptotic hk hm).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_inv_deg_pos hk, eventually_pulsationAngle_mem_Ioo hk hm] with
      n hpos hθ
    have hS_pos : 0 < S n := by dsimp only [S]; positivity
    dsimp only [S]
    field_simp [Real.pi_pos.ne', hθ.1.ne', hS_pos.ne']
  have hSD_sq : Tendsto (fun n : ℕ ↦ ((Real.pi / (2 * S n)) / D n) ^ 2) atTop (nhds 1) := by
    have hbase := (factorial_mul_choose_div_pow_tendsto k).rpow_const
      (p := 1 + (1 : ℝ) / (k : ℝ)) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hbase
    have hinv := hbase.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
    have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hS_sq : S n ^ 2 = 2 * (m : ℝ) * (k : ℝ) ^ k * (Nat.factorial k : ℝ) *
        (((k * (n - k) : ℝ))⁻¹) ^ (k + 1) := by dsimp only [S]; exact Real.sq_sqrt (by positivity)
    have hD_sq : D n ^ 2 =
        (Real.pi ^ 2 * ((k : ℝ) * ((Nat.factorial k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))) /
          (4 * (2 * (m : ℝ)))) * ((Nat.choose n k : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) := by
      dsimp only [D]
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hfact_rpow : (Nat.factorial k : ℝ) * ((Nat.factorial k : ℝ) ^ ((1 : ℝ) / (k : ℝ))) =
        (Nat.factorial k : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (Nat.factorial k : ℝ)]
      exact (Real.rpow_add hfact_pos _ _).symm
    have hnum_rpow : ((Nat.factorial k : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) *
        ((Nat.choose n k : ℝ) ^ (1 + (1 : ℝ) / (k : ℝ))) =
        ((Nat.factorial k : ℝ) * (Nat.choose n k : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ)) :=
      (Real.mul_rpow hfact_pos.le hch_pos.le).symm
    have hden_rpow : (((n : ℝ) - (k : ℝ)) ^ k) ^ (1 + (1 : ℝ) / (k : ℝ)) =
        ((n : ℝ) - (k : ℝ)) ^ (k + 1) := by
      rw [← Real.rpow_natCast ((n : ℝ) - (k : ℝ)) k, ← Real.rpow_mul hnk_pos.le]
      have hexp : (k : ℝ) * (1 + (1 : ℝ) / (k : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne']
      rw [hexp, Real.rpow_natCast]
    have hquot_rpow : (((Nat.factorial k : ℝ) * (Nat.choose n k : ℝ)) /
        ((n : ℝ) - (k : ℝ)) ^ k) ^ (1 + (1 : ℝ) / (k : ℝ)) =
        (((Nat.factorial k : ℝ) * (Nat.choose n k : ℝ)) ^ (1 + (1 : ℝ) / (k : ℝ))) /
          (((n : ℝ) - (k : ℝ)) ^ k) ^ (1 + (1 : ℝ) / (k : ℝ)) :=
      Real.div_rpow (by positivity) (by positivity) _
    rw [div_pow, div_pow, mul_pow, hS_sq, hD_sq, hquot_rpow, hden_rpow, ← hnum_rpow, ← hfact_rpow]
    rw [show (((k * (n - k) : ℝ))⁻¹) ^ (k + 1) =
        ((k : ℝ) ^ (k + 1))⁻¹ * (((n : ℝ) - (k : ℝ)) ^ (k + 1))⁻¹ by
      rw [mul_inv, mul_pow, inv_pow, inv_pow]]
    field_simp [Real.pi_pos.ne', hm_pos.ne', hk_pos.ne', hfact_pos.ne', hnk_pos.ne',
      (Real.rpow_pos_of_pos hfact_pos ((1 : ℝ) / (k : ℝ))).ne',
      (Real.rpow_pos_of_pos hch_pos (1 + (1 : ℝ) / (k : ℝ))).ne']
    rw [pow_succ (k : ℝ) k]; ring
  have hSD : Tendsto (fun n : ℕ ↦ (Real.pi / (2 * S n)) / D n) atTop (nhds 1) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hSD_sq
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
    have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact Real.sqrt_sq (by dsimp only [S, D]; positivity)
  have hprod := (hfloor_div.mul hideal_S).mul hSD
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop k, eventually_pulsationAngle_mem_Ioo hk hm] with n hn hθ
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hn)
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hS_pos : 0 < S n := by dsimp only [S]; positivity
  have hD_pos : 0 < D n := by dsimp only [D]; positivity
  dsimp only [D] at hD_pos ⊢
  field_simp [hS_pos.ne', (div_pos Real.pi_pos (mul_pos two_pos hθ.1)).ne',
    (div_pos Real.pi_pos (mul_pos two_pos hS_pos)).ne', hD_pos.ne', hθ.1.ne']

/-! ### 5. Concrete Non-Vacuity Witnesses on $J(5, 2) \wedge_{v^*} S_1$ -/

/-- The Johnson graph $J(5, 2)$ has $\binom{5}{2} = 10$ vertices. -/
theorem card_johnsonVertex_five_two : Fintype.card (JohnsonVertex 5 2) = 10 := by
  rw [card_johnsonVertex]; decide

/-- The invariant arc partition $A^{\mathrm{inv}}$ of $J(5, 2) \wedge_{v^*} S_1$ has
$3 \cdot 2 + 2 = 8$ arc classes. -/
theorem card_invArcClass_two : Fintype.card (InvArcClass 2) = 8 := by
  rw [card_invArcClass]

/-- On $J(5, 2) \wedge_{v^*} S_1$ with canonical center $\{0, 1\}$, the initial star-finding
probability vanishes: $p_s(0) = 0$. -/
theorem starFindingProb_five_two_one_zero :
    starFindingProb 5 2 1 (canonicalCenter 5 2 (by omega)) 0 = 0 :=
  starFindingProb_zero 5 2 1 (canonicalCenter 5 2 (by omega))

/-- On $J(5, 2) \wedge_{v^*} S_1$ with canonical center $\{0, 1\}$, the one-step star-finding
probability satisfies $0 \le p_s(1)$. -/
theorem starFindingProb_five_two_one_one_nonneg :
    0 ≤ starFindingProb 5 2 1 (canonicalCenter 5 2 (by omega)) 1 :=
  starFindingProb_nonneg 5 2 1 (canonicalCenter 5 2 (by omega)) 1

end Papers.arxiv_2411_01468
