module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14108.TwoDimJordan

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lower Bounds on Hyers–Ulam Constants for $2 \times 2$ Complex Systems

This module formalizes lower bounds on $(L^p, L^q)$ Hyers–Ulam stability constants for autonomous
two-dimensional complex linear systems $x' = A x$ on $[0, \infty)$ admitting an exponential
expansion, together with the sharpness lower bound for diagonal systems.

## Main declarations

- `Papers.arxiv_2409_14108.lpGammaFactor`: the scaling factor $(p\gamma)^{1/p}$ for
  $p \in [1, \infty)$ and $\gamma > 0$ (equal to $1$ when $p = \infty$), with positivity lemmas.
- `Papers.arxiv_2409_14108.norm_gamma_inv_add_one_mulVec_pos`: non-vanishing of
  $(\gamma A^{-1} + I_2) u$ for invertible $A$ with exponential expansion, $\gamma > 0$, and unit
  vectors $u \in \mathbb{C}^2$.
- `Papers.arxiv_2409_14108.eq_zero_of_isLinearSol_sub_exp_memLp`: uniqueness of the trivial
  linear solution $x \equiv 0$ among solutions with $x(t) - e^{-\gamma t} w \in L^p([0, \infty))$.
- `Papers.arxiv_2409_14108.lowerBound_hus_constant` and
  `Papers.arxiv_2409_14108.lowerBound_hus_constant_cases`: lower bound on every $(L^p, L^q)$
  Hyers–Ulam stability constant for $1 \le q \le p \le \infty$.
- `Papers.arxiv_2409_14108.example4_hus_constant_ge`: lower bound $1 / \min\{\mu_1, \mu_2\} =
  \|A^{-1}\|_\infty$ for diagonal systems with $\mu_1, \mu_2 > 0$ and $p = q \ge 1$.

## Source correspondence

Corresponds to Section 4, Theorem 3 (`\label{Lower:thm}`, lines 624–710) and the lower-bound
sharpness calculation in Example 4 (`\label{ex3}`, lines 723–749) of `arXiv:2409.14108`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_14108

/-! ### 1. Exponential scaling factor $(p\gamma)^{1/p}$ and half-line $L^p$ norms -/

section LpGammaFactor

/-- Scaling factor $(p \gamma)^{1/p}$ for $p \in [1, \infty)$ and $\gamma > 0$, taking the value
$1$ when $p = \infty$. -/
noncomputable def lpGammaFactor (p : ℝ≥0∞) (γ : ℝ) : ℝ :=
  if p = ∞ then 1 else (p.toReal * γ) ^ (1 / p.toReal)

lemma lpGammaFactor_def (p : ℝ≥0∞) (γ : ℝ) :
    lpGammaFactor p γ = if p = ∞ then 1 else (p.toReal * γ) ^ (1 / p.toReal) := rfl

@[simp]
lemma lpGammaFactor_top (γ : ℝ) : lpGammaFactor ∞ γ = 1 := by
  simp [lpGammaFactor_def]

lemma lpGammaFactor_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ∞) (γ : ℝ) :
    lpGammaFactor p γ = (p.toReal * γ) ^ (1 / p.toReal) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

lemma lpGammaFactor_pos {p : ℝ≥0∞} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    0 < lpGammaFactor p γ := by
  rw [lpGammaFactor_def]
  split_ifs with htop
  · exact zero_lt_one
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop
    exact Real.rpow_pos_of_pos (mul_pos hp_pos hγ) _

lemma lpGammaFactor_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ lpGammaFactor p γ :=
  (lpGammaFactor_pos hp hγ).le

/-- The $L^p([0, \infty))$ norm of $t \mapsto e^{-\gamma t}$ equals $(p\gamma)^{-1/p}$ for
$p \in [1, \infty]$ and $\gamma > 0$. -/
private lemma eLpNorm_exp_neg_mul_halfLineVol {p : ℝ≥0∞} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) :
    eLpNorm (fun t : ℝ ↦ Real.exp (-γ * t)) p halfLineVol =
      ENNReal.ofReal (1 / lpGammaFactor p γ) := by
  rw [← eLpNorm_indicator_Ici_eq]
  have hind : Set.indicator (Ici (0 : ℝ)) (fun t : ℝ ↦ Real.exp (-γ * t)) =
      fun t : ℝ ↦ if 0 ≤ t then Real.exp (-γ * t) else 0 := by
    ext t
    simp [Set.indicator]
  rw [hind, eLpNorm_exp_Ici_eq hγ hp]
  congr 1
  rw [expKernelNorm_def, lpGammaFactor_def]
  split_ifs with htop
  · norm_num
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop
    rw [mul_comm γ p.toReal, one_div, Real.inv_rpow (mul_pos hp_pos hγ).le, ← one_div]

private lemma eLpNorm_const_mul_exp_smul_halfLineVol {p : ℝ≥0∞} (hp : 1 ≤ p) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 ≤ c) (v : Vec2C) :
    eLpNorm (fun t : ℝ ↦ (c * Real.exp (-γ * t)) • v) p halfLineVol =
      ENNReal.ofReal (c * ‖v‖ / lpGammaFactor p γ) := by
  have hcont1 : Continuous (fun t : ℝ ↦ (c * Real.exp (-γ * t)) • v) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul continuous_const
  have hcont2 : Continuous (fun t : ℝ ↦ (c * ‖v‖) • Real.exp (-γ * t)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hnorm_eq : ∀ t : ℝ, ‖(c * Real.exp (-γ * t)) • v‖ =
      ‖(c * ‖v‖) • Real.exp (-γ * t)‖ := fun t ↦ by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hc (Real.exp_nonneg _)),
      norm_smul, Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    ring
  rw [eLpNorm_congr_norm_ae hcont1.aestronglyMeasurable hcont2.aestronglyMeasurable
      (Filter.Eventually.of_forall hnorm_eq)]
  change eLpNorm ((c * ‖v‖) • fun t : ℝ ↦ Real.exp (-γ * t)) p halfLineVol = _
  rw [eLpNorm_const_smul, eLpNorm_exp_neg_mul_halfLineVol hp hγ,
    Real.eNorm_eq_ofReal (mul_nonneg hc (norm_nonneg _)),
    ← ENNReal.ofReal_mul (mul_nonneg hc (norm_nonneg _))]
  congr 1
  ring

private lemma memLp_const_mul_exp_smul_halfLineVol {p : ℝ≥0∞} (hp : 1 ≤ p) {γ c : ℝ}
    (hγ : 0 < γ) (hc : 0 ≤ c) (v : Vec2C) :
    MemLp (fun t : ℝ ↦ (c * Real.exp (-γ * t)) • v) p halfLineVol := by
  change eLpNorm (fun t : ℝ ↦ (c * Real.exp (-γ * t)) • v) p halfLineVol < ∞
  rw [eLpNorm_const_mul_exp_smul_halfLineVol hp hγ hc v]
  exact ENNReal.ofReal_lt_top

end LpGammaFactor

/-! ### 2. Non-degeneracy of $(\gamma A^{-1} + I_2) u$ and $L^p$ uniqueness of linear solutions -/

section NonDegeneracyAndUniqueness

private lemma det_isUnit_of_isUnit {M : Mat2C} (hM : IsUnit M) : IsUnit M.det := by
  rwa [← Matrix.isUnit_iff_isUnit_det]

/-- If $A \in \mathbb{C}^{2 \times 2}$ is invertible, $x' = A x$ admits an exponential expansion on
$[0, \infty)$, $\gamma > 0$, and $u \in \mathbb{C}^2$ satisfies $\|u\| = 1$, then
$\|(\gamma A^{-1} + I_2) u\| > 0$. -/
theorem norm_gamma_inv_add_one_mulVec_pos {A : Mat2C} (hA : IsUnit A)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    {γ : ℝ} (hγ : 0 < γ) {u : Vec2C} (hu : ‖u‖ = 1) :
    0 < ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ := by
  refine lt_of_le_of_ne (norm_nonneg _) (fun h0 ↦ ?_)
  have hvec : ((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u = 0 := norm_eq_zero.mp h0.symm
  have hAu : A.mulVec u = (-γ) • u := by
    have hmul : A.mulVec (((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u) = 0 := by
      rw [hvec, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_nonsing_inv _ (det_isUnit_of_isUnit hA), Matrix.mul_one,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    have heq : A.mulVec u = -((γ : ℂ) • u) := eq_neg_of_add_eq_zero_right hmul
    rw [heq]
    ext i
    simp [Complex.real_smul]
  let x : ℝ → Vec2C := fun t ↦ Real.exp (-γ * t) • u
  have hx_sol : IsLinearSol (fun _ : ℝ ↦ toRealCLM2 A) x := by
    intro t _
    have h1 : HasDerivAt (fun τ : ℝ ↦ -γ * τ) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    have hd : HasDerivAt x ((-γ * Real.exp (-γ * t)) • u) t :=
      (h1.exp.smul_const u).congr_deriv (by rw [mul_comm])
    refine hd.hasDerivWithinAt.congr_deriv ?_
    dsimp [x]
    rw [Matrix.mulVec_smul, hAu, smul_smul]
    ring_nf
  obtain ⟨D, lam, hwith⟩ := hexp
  obtain ⟨hD, hlam, hbwd⟩ := hasExpExpansionWith_iff.mp hwith
  have hrate : 0 < lam + γ := add_pos hlam hγ
  set t : ℝ := max 0 (Real.log (D + 1) / (lam + γ))
  have ht0 : 0 ≤ t := le_max_left _ _
  have hx0 : x 0 = evolFamily (fun _ : ℝ ↦ toRealCLM2 A) 0 t (x t) :=
    hx_sol.eq_evolFamily continuousOn_const le_rfl ht0
  have h1 : (1 : ℝ) ≤ D * Real.exp (-(lam + γ) * t) := by
    calc (1 : ℝ) = ‖u‖ := hu.symm
      _ = ‖x 0‖ := by simp [x]
      _ = ‖evolFamily (fun _ : ℝ ↦ toRealCLM2 A) 0 t (x t)‖ := by rw [hx0]
      _ ≤ ‖evolFamily (fun _ : ℝ ↦ toRealCLM2 A) 0 t‖ * ‖x t‖ :=
          (evolFamily (fun _ : ℝ ↦ toRealCLM2 A) 0 t).le_opNorm (x t)
      _ ≤ (D * Real.exp (-lam * (t - 0))) * (Real.exp (-γ * t) * ‖u‖) := by
          refine mul_le_mul (hbwd 0 le_rfl t ht0 ht0) ?_ (norm_nonneg _)
            (mul_nonneg hD.le (Real.exp_nonneg _))
          simp [x, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ = D * Real.exp (-(lam + γ) * t) := by
          rw [hu, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
          congr 2
          ring
  have ht_ge : Real.log (D + 1) / (lam + γ) ≤ t := le_max_right _ _
  have hlog : Real.log (D + 1) ≤ (lam + γ) * t := (div_le_iff₀' hrate).mp ht_ge
  have hexp_le : Real.exp (-(lam + γ) * t) ≤ (D + 1)⁻¹ := by
    calc Real.exp (-(lam + γ) * t) ≤ Real.exp (-Real.log (D + 1)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (D + 1)))⁻¹ := Real.exp_neg _
      _ = (D + 1)⁻¹ := by rw [Real.exp_log (by linarith)]
  have hlt1 : D * Real.exp (-(lam + γ) * t) < 1 := by
    calc D * Real.exp (-(lam + γ) * t) ≤ D * (D + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le hD.le
      _ = D / (D + 1) := div_eq_mul_inv D (D + 1)
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

private lemma not_memLp_halfLineVol_of_unbounded {g : ℝ → Vec2C} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hunb : ∀ C : ℝ, 0 < C → ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, C ≤ ‖g t‖) :
    ¬ MemLp g p halfLineVol := by
  intro hg
  have hfin : eLpNorm g p halfLineVol ≠ ⊤ := hg.eLpNorm_lt_top.ne
  set C : ℝ := (eLpNorm g p halfLineVol).toReal + 1
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ (eLpNorm g p halfLineVol).toReal := ENNReal.toReal_nonneg
    dsimp [C]
    linarith
  obtain ⟨T, hT0, hT_ge⟩ := hunb C hC_pos
  let μ₀ : Measure ℝ := volume.restrict (Icc T (T + 1))
  have hμ₀_le : μ₀ ≤ halfLineVol :=
    Measure.restrict_mono (fun _ (ht : _ ∈ Icc T (T + 1)) ↦ hT0.trans ht.1) le_rfl
  have hμ₀_univ : μ₀ Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num
  have hμ₀_ne : μ₀ ≠ 0 := by
    intro h0
    rw [h0] at hμ₀_univ
    simp at hμ₀_univ
  have hae_bd : ∀ᵐ t ∂μ₀, ‖(fun _ : ℝ ↦ C) t‖ ≤ ‖g t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg hC_pos.le]
    exact hT_ge t ht.1
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hle : ENNReal.ofReal C ≤ eLpNorm g p halfLineVol := by
    calc ENNReal.ofReal C
        = ‖C‖ₑ * (μ₀ Set.univ) ^ (1 / p.toReal) := by
          rw [Real.eNorm_eq_ofReal hC_pos.le, hμ₀_univ, ENNReal.one_rpow, mul_one]
      _ = eLpNorm (fun _ : ℝ ↦ C) p μ₀ := (eLpNorm_const C hp0 hμ₀_ne).symm
      _ ≤ eLpNorm g p μ₀ := eLpNorm_mono_ae aestronglyMeasurable_const hae_bd
      _ ≤ eLpNorm g p halfLineVol := eLpNorm_mono_measure g hμ₀_le
  have hlt : eLpNorm g p halfLineVol < ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hC_pos).2 (by dsimp [C]; linarith)
  exact not_lt_of_ge hle hlt

private lemma exists_ge_of_exp_mul_pos {α a : ℝ} (hα : 0 < α) (ha : 0 < a) (B : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, B ≤ Real.exp (α * t) * a := by
  set T : ℝ := max 0 (Real.log (max 1 (B / a)) / α)
  refine ⟨T, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht_ge : Real.log (max 1 (B / a)) / α ≤ t := (le_max_right _ _).trans ht
  have hlog : Real.log (max 1 (B / a)) ≤ α * t := (div_le_iff₀' hα).mp ht_ge
  have hm_pos : 0 < max 1 (B / a) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp : max 1 (B / a) ≤ Real.exp (α * t) := by
    calc max 1 (B / a) = Real.exp (Real.log (max 1 (B / a))) := (Real.exp_log hm_pos).symm
      _ ≤ Real.exp (α * t) := Real.exp_le_exp.mpr hlog
  have hba : B / a ≤ Real.exp (α * t) := (le_max_right _ _).trans hexp
  exact (div_le_iff₀ ha).mp hba

private lemma fundMatDiag_unbounded {μ₁ μ₂ : ℂ} (hμ₁ : 0 < μ₁.re) (hμ₂ : 0 < μ₂.re)
    {c : Vec2C} (hc : c ≠ 0) (B : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, B ≤ ‖(fundMatDiag μ₁ μ₂ t).mulVec c‖ := by
  have hcomp : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hc
    ext i
    fin_cases i <;> simp [h.1, h.2]
  rcases hcomp with hc0 | hc1
  · obtain ⟨T, hT0, hT⟩ := exists_ge_of_exp_mul_pos hμ₁ (norm_pos_iff.mpr hc0) B
    refine ⟨T, hT0, fun t ht ↦ (hT t ht).trans ?_⟩
    have h0 : ‖(fundMatDiag μ₁ μ₂ t).mulVec c 0‖ = Real.exp (μ₁.re * t) * ‖c 0‖ := by
      simp [fundMatDiag_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.norm_exp]
    rw [← h0, norm_vec2C_eq]
    exact le_max_left _ _
  · obtain ⟨T, hT0, hT⟩ := exists_ge_of_exp_mul_pos hμ₂ (norm_pos_iff.mpr hc1) B
    refine ⟨T, hT0, fun t ht ↦ (hT t ht).trans ?_⟩
    have h1 : ‖(fundMatDiag μ₁ μ₂ t).mulVec c 1‖ = Real.exp (μ₂.re * t) * ‖c 1‖ := by
      simp [fundMatDiag_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.norm_exp]
    rw [← h1, norm_vec2C_eq]
    exact le_max_right _ _

private lemma fundMatJordan_unbounded {ν : ℂ} (hν : 0 < ν.re)
    {c : Vec2C} (hc : c ≠ 0) (B : ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, B ≤ ‖(fundMatJordan ν t).mulVec c‖ := by
  by_cases hc1 : c 1 ≠ 0
  · obtain ⟨T, hT0, hT⟩ := exists_ge_of_exp_mul_pos hν (norm_pos_iff.mpr hc1) B
    refine ⟨T, hT0, fun t ht ↦ (hT t ht).trans ?_⟩
    have h1 : ‖(fundMatJordan ν t).mulVec c 1‖ = Real.exp (ν.re * t) * ‖c 1‖ := by
      simp [fundMatJordan_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.norm_exp]
    rw [← h1, norm_vec2C_eq]
    exact le_max_right _ _
  · push Not at hc1
    have hc0 : c 0 ≠ 0 := by
      intro hc0
      apply hc
      ext i
      fin_cases i <;> simp [hc0, hc1]
    obtain ⟨T, hT0, hT⟩ := exists_ge_of_exp_mul_pos hν (norm_pos_iff.mpr hc0) B
    refine ⟨T, hT0, fun t ht ↦ (hT t ht).trans ?_⟩
    have h0 : ‖(fundMatJordan ν t).mulVec c 0‖ = Real.exp (ν.re * t) * ‖c 0‖ := by
      simp [fundMatJordan_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Complex.norm_exp, hc1]
    rw [← h0, norm_vec2C_eq]
    exact le_max_left _ _

/-- If $x' = A x$ admits an exponential expansion on $[0, \infty)$ and $x$ is a classical solution
such that $x(t) - e^{-\gamma t} w \in L^p([0, \infty), \mathbb{C}^2)$ for some $p \in [1, \infty]$,
$\gamma > 0$, and $w \in \mathbb{C}^2$, then $x(t) = 0$ for all $t \ge 0$. -/
theorem eq_zero_of_isLinearSol_sub_exp_memLp {A : Mat2C}
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    {x : ℝ → Vec2C} (hx : IsLinearSol (fun _ : ℝ ↦ toRealCLM2 A) x)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {γ : ℝ} (hγ : 0 < γ) (w : Vec2C)
    (hmem : MemLp (fun t : ℝ ↦ x t - Real.exp (-γ * t) • w) p halfLineVol) :
    ∀ t ≥ 0, x t = 0 := by
  have hx0 : x 0 = 0 := by
    by_contra hx0_ne
    obtain ⟨M, hM, hform⟩ := exists_conj_eq_diag_or_jordan A
    have hMinv : IsUnit M⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hM
    set c : Vec2C := M⁻¹.mulVec (x 0)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hx0_ne
      calc x 0 = (1 : Mat2C).mulVec (x 0) := (Matrix.one_mulVec (x 0)).symm
        _ = (M * M⁻¹).mulVec (x 0) := by
            rw [Matrix.mul_nonsing_inv _ (det_isUnit_of_isUnit hM)]
        _ = M.mulVec c := (Matrix.mulVec_mulVec (x 0) M M⁻¹).symm
        _ = 0 := by rw [hc0, Matrix.mulVec_zero]
    have hMinv_pos : 0 < matInfNorm M⁻¹ := matInfNorm_pos_of_isUnit hMinv
    have hx_conj : ∀ t ≥ 0,
        x t = M.mulVec ((evolFamily (fun _ : ℝ ↦ toRealCLM2 (M⁻¹ * A * M)) t 0) c) := by
      intro t ht
      rw [hx.eq_evolFamily continuousOn_const ht le_rfl, evolFamily_eq_conj A hM t 0]
      rfl
    have hnorm_x : ∀ t ≥ 0,
        ‖(evolFamily (fun _ : ℝ ↦ toRealCLM2 (M⁻¹ * A * M)) t 0) c‖ / matInfNorm M⁻¹ ≤ ‖x t‖ := by
      intro t ht
      rw [div_le_iff₀ hMinv_pos, hx_conj t ht]
      set z := (evolFamily (fun _ : ℝ ↦ toRealCLM2 (M⁻¹ * A * M)) t 0) c
      have hrec : z = toRealCLM2 M⁻¹ (M.mulVec z) := by
        simp only [toRealCLM2_apply, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (det_isUnit_of_isUnit hM), Matrix.one_mulVec]
      calc ‖z‖ = ‖toRealCLM2 M⁻¹ (M.mulVec z)‖ := by rw [← hrec]
        _ ≤ ‖toRealCLM2 M⁻¹‖ * ‖M.mulVec z‖ := (toRealCLM2 M⁻¹).le_opNorm _
        _ ≤ matInfNorm M⁻¹ * ‖M.mulVec z‖ :=
            mul_le_mul_of_nonneg_right (opNorm_toRealCLM2_le M⁻¹) (norm_nonneg _)
        _ = ‖M.mulVec z‖ * matInfNorm M⁻¹ := mul_comm _ _
    have hz_unb : ∀ B : ℝ, ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T,
        B ≤ ‖(evolFamily (fun _ : ℝ ↦ toRealCLM2 (M⁻¹ * A * M)) t 0) c‖ := by
      intro B
      rcases hform with ⟨μ₁, μ₂, hconj⟩ | ⟨ν, hconj⟩
      · obtain ⟨hμ₁, hμ₂, _⟩ := hasExpExpansionWith_of_conj_diagMat2 hM hconj hexp
        obtain ⟨T, hT0, hT⟩ := fundMatDiag_unbounded hμ₁ hμ₂ hc_ne B
        refine ⟨T, hT0, fun t ht ↦ ?_⟩
        rw [hconj, evolFamily_diagMat2, sub_zero, toRealCLM2_apply]
        exact hT t ht
      · obtain ⟨hν, _⟩ := hasExpExpansionWith_of_conj_jordanMat2 hM hconj hexp
        obtain ⟨T, hT0, hT⟩ := fundMatJordan_unbounded hν hc_ne B
        refine ⟨T, hT0, fun t ht ↦ ?_⟩
        rw [hconj, evolFamily_jordanMat2, sub_zero, toRealCLM2_apply]
        exact hT t ht
    refine not_memLp_halfLineVol_of_unbounded hp (fun C _ ↦ ?_) hmem
    obtain ⟨T, hT0, hT⟩ := hz_unb ((C + ‖w‖) * matInfNorm M⁻¹)
    refine ⟨T, hT0, fun t ht ↦ ?_⟩
    have ht_nonneg : 0 ≤ t := hT0.trans ht
    have h1 : C + ‖w‖ ≤ ‖x t‖ := by
      have hdiv : C + ‖w‖ ≤
          ‖(evolFamily (fun _ : ℝ ↦ toRealCLM2 (M⁻¹ * A * M)) t 0) c‖ / matInfNorm M⁻¹ :=
        (le_div_iff₀ hMinv_pos).mpr (hT t ht)
      exact hdiv.trans (hnorm_x t ht_nonneg)
    have h2 : ‖Real.exp (-γ * t) • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      have hexp1 : Real.exp (-γ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht_nonneg)
      exact mul_le_of_le_one_left (norm_nonneg w) hexp1
    have hrev : ‖x t‖ - ‖Real.exp (-γ * t) • w‖ ≤ ‖x t - Real.exp (-γ * t) • w‖ :=
      norm_sub_norm_le _ _
    linarith
  intro t ht
  rw [hx.eq_evolFamily continuousOn_const ht le_rfl, hx0, map_zero]

end NonDegeneracyAndUniqueness

/-! ### 3. Theorem 3: Lower bound on $(L^p, L^q)$ Hyers–Ulam stability constants -/

section TheoremThree

/-- Theorem 3 of `arXiv:2409.14108`: if $1 \le q \le p \le \infty$, $A$ is
invertible, and $x' = A x$ admits an exponential expansion on $[0, \infty)$, then every $(L^p, L^q)$
Hyers–Ulam stability constant $L$ satisfies
$$L \ge \frac{|A^{-1} u| (q\gamma)^{1/q}}{|(\gamma A^{-1} + I_2) u| (p\gamma)^{1/p}}$$
for every unit vector $u \in \mathbb{C}^2$ and every $\gamma > 0$
(with $(\infty \cdot \gamma)^{1/\infty} = 1$). -/
theorem lowerBound_hus_constant {A : Mat2C} (hA : IsUnit A)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) {L : ℝ}
    (hL : IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 A) (fun _ _ ↦ 0) p q L)
    {u : Vec2C} (hu : ‖u‖ = 1) {γ : ℝ} (hγ : 0 < γ) :
    (‖A⁻¹.mulVec u‖ * lpGammaFactor q γ) /
      (‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ * lpGammaFactor p γ) ≤ L := by
  let v : Vec2C := ((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u
  have hv_pos : 0 < ‖v‖ := norm_gamma_inv_add_one_mulVec_pos hA hexp hγ hu
  have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
  have hq_pos : 0 < lpGammaFactor q γ := lpGammaFactor_pos hq hγ
  have hp : 1 ≤ p := hq.trans hqp
  have hp_pos : 0 < lpGammaFactor p γ := lpGammaFactor_pos hp hγ
  let C : ℝ := lpGammaFactor q γ / ‖v‖
  have hC_pos : 0 < C := div_pos hq_pos hv_pos
  let w : Vec2C := (-C) • A⁻¹.mulVec u
  let y : ℝ → Vec2C := fun t ↦ Real.exp (-γ * t) • w
  have hy_deriv : ∀ t : ℝ, HasDerivAt y ((-γ * Real.exp (-γ * t)) • w) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -γ * τ) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    exact (h1.exp.smul_const w).congr_deriv (by rw [mul_comm])
  have hy_diff : DifferentiableOn ℝ y (Ici 0) :=
    fun t _ ↦ (hy_deriv t).differentiableAt.differentiableWithinAt
  have hy_derivWithin : ∀ t ≥ 0, derivWithin y (Ici 0) t = (-γ * Real.exp (-γ * t)) • w :=
    fun t ht ↦ (hy_deriv t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ici 0) t ht)
  have hy_cont_deriv : ContinuousOn (derivWithin y (Ici 0)) (Ici 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (-γ * Real.exp (-γ * t)) • w) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul continuous_const
    exact hcont.continuousOn.congr (fun t ht ↦ hy_derivWithin t ht)
  have hy_c1 : IsC1OnHalfLine y := ⟨hy_diff, hy_cont_deriv⟩
  have hAw : toRealCLM2 A w = (-C) • u := by
    dsimp [w]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (det_isUnit_of_isUnit hA), Matrix.one_mulVec]
  have hdiff_w : (-γ) • w - toRealCLM2 A w = C • v := by
    rw [hAw]
    dsimp [w, v]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp [Complex.real_smul]
    ring
  let g : ℝ → Vec2C := fun t ↦ derivWithin y (Ici 0) t - toRealCLM2 A (y t) - 0
  have hg_eq : ∀ t ≥ 0, g t = (C * Real.exp (-γ * t)) • v := fun t ht ↦ by
    have hdiff_w' : (-γ) • w - A.mulVec w = C • v := hdiff_w
    dsimp [g, y]
    rw [sub_zero, hy_derivWithin t ht, Matrix.mulVec_smul, mul_comm (-γ), ← smul_smul,
      ← smul_sub, hdiff_w', smul_smul, mul_comm]
  have hg_ae : g =ᶠ[ae halfLineVol] fun t : ℝ ↦ (C * Real.exp (-γ * t)) • v := by
    filter_upwards [halfLineVol_ae_nonneg] with t ht
    exact hg_eq t ht
  have hg_mem : MemLp g q halfLineVol :=
    (memLp_const_mul_exp_smul_halfLineVol hq hγ hC_pos.le v).ae_eq hg_ae.symm
  have hg_norm : eLpNorm g q halfLineVol ≤ ENNReal.ofReal 1 := by
    rw [eLpNorm_congr_ae hg_ae, eLpNorm_const_mul_exp_smul_halfLineVol hq hγ hC_pos.le v]
    have hval : C * ‖v‖ / lpGammaFactor q γ = 1 := by
      dsimp [C]
      field_simp [hv_ne, hq_pos.ne']
    rw [hval]
  obtain ⟨x, hx_semisol, hxy_mem, hxy_norm⟩ := hL.2 1 zero_lt_one y hy_c1 hg_mem hg_norm
  have hx_sol : IsLinearSol (fun _ : ℝ ↦ toRealCLM2 A) x :=
    isSemilinearSol_zero_iff.mp hx_semisol
  have hx_zero : ∀ t ≥ 0, x t = 0 :=
    eq_zero_of_isLinearSol_sub_exp_memLp hexp hx_sol hp hγ w hxy_mem
  have hxy_ae : (x - y) =ᶠ[ae halfLineVol]
      fun t : ℝ ↦ (C * Real.exp (-γ * t)) • (A⁻¹.mulVec u) := by
    filter_upwards [halfLineVol_ae_nonneg] with t ht
    simp only [Pi.sub_apply, hx_zero t ht, zero_sub]
    dsimp [y, w]
    rw [← smul_neg, neg_smul, neg_neg, smul_smul, mul_comm]
  rw [eLpNorm_congr_ae hxy_ae,
    eLpNorm_const_mul_exp_smul_halfLineVol hp hγ hC_pos.le (A⁻¹.mulVec u)] at hxy_norm
  have hreal : C * ‖A⁻¹.mulVec u‖ / lpGammaFactor p γ ≤ L * 1 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL.1.le zero_le_one)).mp hxy_norm
  dsimp [C, v] at hreal
  calc (‖A⁻¹.mulVec u‖ * lpGammaFactor q γ) /
        (‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ * lpGammaFactor p γ)
      = (lpGammaFactor q γ / ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖) *
          ‖A⁻¹.mulVec u‖ / lpGammaFactor p γ := by ring
    _ ≤ L * 1 := hreal
    _ = L := mul_one L

/-- Explicit three-branch case split of Theorem 3 of `arXiv:2409.14108` for
$p < \infty$, $p = \infty$ with $q \in [1, \infty)$, and $p = q = \infty$. -/
theorem lowerBound_hus_constant_cases {A : Mat2C} (hA : IsUnit A)
    (hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A))
    {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) {L : ℝ}
    (hL : IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 A) (fun _ _ ↦ 0) p q L)
    {u : Vec2C} (hu : ‖u‖ = 1) {γ : ℝ} (hγ : 0 < γ) :
    (p ≠ ∞ →
      (‖A⁻¹.mulVec u‖ * (q.toReal * γ) ^ (1 / q.toReal)) /
        (‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ * (p.toReal * γ) ^ (1 / p.toReal)) ≤ L) ∧
    (p = ∞ ∧ q ≠ ∞ →
      (‖A⁻¹.mulVec u‖ * (q.toReal * γ) ^ (1 / q.toReal)) /
        ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ ≤ L) ∧
    (p = ∞ ∧ q = ∞ →
      ‖A⁻¹.mulVec u‖ / ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ ≤ L) := by
  have hmain := lowerBound_hus_constant hA hexp hq hqp hL hu hγ
  refine ⟨fun hp_top ↦ ?_, fun ⟨hp_top, hq_top⟩ ↦ ?_, fun ⟨hp_top, hq_top⟩ ↦ ?_⟩
  · have hq_top : q ≠ ∞ := fun hq_eq ↦ hp_top (top_unique (hq_eq ▸ hqp))
    simpa only [lpGammaFactor_of_ne_top hq_top, lpGammaFactor_of_ne_top hp_top] using hmain
  · simpa only [hp_top, lpGammaFactor_top, mul_one, lpGammaFactor_of_ne_top hq_top] using hmain
  · simpa only [hp_top, hq_top, lpGammaFactor_top, mul_one] using hmain

end TheoremThree

/-! ### 4. Example 4: Sharp lower bound $1 / \min\{\mu_1, \mu_2\} = \|A^{-1}\|_\infty$ -/

section ExampleFour

/-- Invertibility of `diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)` when `0 < μ₁` and `0 < μ₂`. -/
lemma isUnit_diagMat2_of_pos {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IsUnit (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)) := by
  rw [diagMat2_def, isUnit_mat2_iff]
  simp [hμ₁.ne', hμ₂.ne']

/-- Explicit inverse of `diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)` when `0 < μ₁` and `0 < μ₂`. -/
lemma inv_diagMat2_of_pos {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ))⁻¹ = diagMat2 ((μ₁ : ℂ)⁻¹) ((μ₂ : ℂ)⁻¹) := by
  rw [diagMat2_def, diagMat2_def]
  have hdet : (μ₁ : ℂ) * (μ₂ : ℂ) - 0 * 0 ≠ 0 := by simp [hμ₁.ne', hμ₂.ne']
  rw [inv_mat2 hdet, mat2_smul]
  congr 1
  · field_simp [hμ₁.ne', hμ₂.ne']; ring
  · simp only [neg_zero, mul_zero]
  · simp only [neg_zero, mul_zero]
  · field_simp [hμ₁.ne', hμ₂.ne']; ring

/-- Matrix $\infty$-norm of the inverse of `diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)` for `μ₁, μ₂ > 0`. -/
lemma matInfNorm_inv_diagMat2_of_pos {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    matInfNorm ((diagMat2 (μ₁ : ℂ) (μ₂ : ℂ))⁻¹) = 1 / min μ₁ μ₂ := by
  rw [inv_diagMat2_of_pos hμ₁ hμ₂, matInfNorm_diagMat2, norm_inv, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hμ₁.le, Real.norm_of_nonneg hμ₂.le,
    one_div]
  rcases le_total μ₁ μ₂ with h12 | h21
  · rw [min_eq_left h12, max_eq_left (inv_anti₀ hμ₁ h12)]
  · rw [min_eq_right h21, max_eq_right (inv_anti₀ hμ₂ h21)]

/-- `diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)` with `0 < μ₁, μ₂` admits an exponential expansion on `[0, ∞)`. -/
lemma hasExpExpansion_diagMat2_of_pos {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ))) := by
  refine ⟨1, min μ₁ μ₂, hasExpExpansionWith_iff.mpr ⟨zero_lt_one, lt_min hμ₁ hμ₂, ?_⟩⟩
  intro t _ s _ hts
  rw [evolFamily_diagMat2, opNorm_toRealCLM2_eq, matInfNorm_fundMatDiag, one_mul]
  have hsub : 0 ≤ s - t := sub_nonneg.mpr hts
  refine max_le ?_ ?_
  · apply Real.exp_le_exp.mpr
    simp only [Complex.ofReal_re]
    have hmin : min μ₁ μ₂ ≤ μ₁ := min_le_left _ _
    nlinarith
  · apply Real.exp_le_exp.mpr
    simp only [Complex.ofReal_re]
    have hmin : min μ₁ μ₂ ≤ μ₂ := min_le_right _ _
    nlinarith

private lemma ge_inv_of_forall_pos_add {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hbound : ∀ γ : ℝ, 0 < γ → 1 / (γ + μ) ≤ L) :
    1 / μ ≤ L := by
  by_contra hlt
  push Not at hlt
  have hLμ : L * μ < 1 := (lt_div_iff₀ hμ).mp hlt
  set γ : ℝ := (1 - L * μ) / (2 * L)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hLμ) (mul_pos zero_lt_two hL)
  have h1 : 1 ≤ L * (γ + μ) := (div_le_iff₀ (add_pos hγ hμ)).mp (hbound γ hγ)
  have h2 : L * (γ + μ) = L * μ + (1 - L * μ) / 2 := by
    dsimp [γ]
    field_simp [hL.ne']
    ring
  linarith

/-- Lower bound calculation of Example 4 of `arXiv:2409.14108`: for the diagonal
system $x' = \mathrm{diag}(\mu_1, \mu_2) x$ with $\mu_1, \mu_2 > 0$ and any $p \in [1, \infty]$,
every $(L^p, L^p)$ Hyers–Ulam stability constant $L_*$ satisfies
$1 / \min\{\mu_1, \mu_2\} = \|A^{-1}\|_\infty \le L_*$. -/
theorem example4_hus_constant_ge {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {L : ℝ}
    (hL : IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
      (fun _ _ ↦ 0) p p L) :
    1 / min μ₁ μ₂ ≤ L := by
  let A := diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)
  have hA : IsUnit A := isUnit_diagMat2_of_pos hμ₁ hμ₂
  have hexp : HasExpExpansion (fun _ : ℝ ↦ toRealCLM2 A) := hasExpExpansion_diagMat2_of_pos hμ₁ hμ₂
  have hinv : A⁻¹ = diagMat2 ((μ₁ : ℂ)⁻¹) ((μ₂ : ℂ)⁻¹) := inv_diagMat2_of_pos hμ₁ hμ₂
  have hratio : ∀ {u : Vec2C}, ‖u‖ = 1 → ∀ {γ : ℝ}, 0 < γ →
      ‖A⁻¹.mulVec u‖ / ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ ≤ L := by
    intro u hu γ hγ
    have hlow := lowerBound_hus_constant hA hexp hp le_rfl hL hu hγ
    have hgp : lpGammaFactor p γ ≠ 0 := (lpGammaFactor_pos hp hγ).ne'
    have heq : (‖A⁻¹.mulVec u‖ * lpGammaFactor p γ) /
          (‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ * lpGammaFactor p γ) =
        ‖A⁻¹.mulVec u‖ / ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ :=
      mul_div_mul_right _ _ hgp
    rwa [heq] at hlow
  rcases le_total μ₂ μ₁ with h21 | h12
  · rw [min_eq_right h21]
    refine ge_inv_of_forall_pos_add hμ₂ hL.1 (fun γ hγ ↦ ?_)
    let u : Vec2C := ![0, 1]
    have hu : ‖u‖ = 1 := by
      rw [norm_vec2C_eq]
      simp [u]
    have hAu : ‖A⁻¹.mulVec u‖ = μ₂⁻¹ := by
      have hv : A⁻¹.mulVec u = ![0, (μ₂ : ℂ)⁻¹] := by
        ext i
        fin_cases i <;> simp [hinv, diagMat2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
      rw [hv, norm_vec2C_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hμ₂.le, max_eq_right (inv_nonneg.mpr hμ₂.le)]
    have hdenom : ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ = (γ + μ₂) / μ₂ := by
      have hv : ((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u = ![0, (γ : ℂ) * (μ₂ : ℂ)⁻¹ + 1] := by
        ext i
        fin_cases i <;> simp [hinv, diagMat2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
      rw [hv, norm_vec2C_eq]
      have hval : ((γ : ℂ) * (μ₂ : ℂ)⁻¹ + 1) = (((γ + μ₂) / μ₂ : ℝ) : ℂ) := by
        push_cast
        field_simp [hμ₂.ne']
      have hpos : 0 ≤ (γ + μ₂) / μ₂ := div_nonneg (add_pos hγ hμ₂).le hμ₂.le
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, hval, Complex.norm_real,
        Real.norm_of_nonneg hpos, max_eq_right hpos]
    have hbound := hratio hu hγ
    rw [hAu, hdenom] at hbound
    have heq : μ₂⁻¹ / ((γ + μ₂) / μ₂) = 1 / (γ + μ₂) := by
      field_simp [hμ₂.ne', (add_pos hγ hμ₂).ne']
    rwa [heq] at hbound
  · rw [min_eq_left h12]
    refine ge_inv_of_forall_pos_add hμ₁ hL.1 (fun γ hγ ↦ ?_)
    let u : Vec2C := ![1, 0]
    have hu : ‖u‖ = 1 := by
      rw [norm_vec2C_eq]
      simp [u]
    have hAu : ‖A⁻¹.mulVec u‖ = μ₁⁻¹ := by
      have hv : A⁻¹.mulVec u = ![(μ₁ : ℂ)⁻¹, 0] := by
        ext i
        fin_cases i <;> simp [hinv, diagMat2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
      rw [hv, norm_vec2C_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg hμ₁.le, max_eq_left (inv_nonneg.mpr hμ₁.le)]
    have hdenom : ‖((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u‖ = (γ + μ₁) / μ₁ := by
      have hv : ((γ : ℂ) • A⁻¹ + (1 : Mat2C)).mulVec u = ![(γ : ℂ) * (μ₁ : ℂ)⁻¹ + 1, 0] := by
        ext i
        fin_cases i <;> simp [hinv, diagMat2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u]
      rw [hv, norm_vec2C_eq]
      have hval : ((γ : ℂ) * (μ₁ : ℂ)⁻¹ + 1) = (((γ + μ₁) / μ₁ : ℝ) : ℂ) := by
        push_cast
        field_simp [hμ₁.ne']
      have hpos : 0 ≤ (γ + μ₁) / μ₁ := div_nonneg (add_pos hγ hμ₁).le hμ₁.le
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, hval, Complex.norm_real,
        Real.norm_of_nonneg hpos, max_eq_left hpos]
    have hbound := hratio hu hγ
    rw [hAu, hdenom] at hbound
    have heq : μ₁⁻¹ / ((γ + μ₁) / μ₁) = 1 / (γ + μ₁) := by
      field_simp [hμ₁.ne', (add_pos hγ hμ₁).ne']
    rwa [heq] at hbound

/-- Reformulation of Example 4 and Remark 1 of `arXiv:2409.14108` in terms of
the matrix $\infty$-norm $\|A^{-1}\|_\infty \le L_*$. -/
theorem example4_hus_constant_ge_matInfNorm_inv {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {L : ℝ}
    (hL : IsHUSConstant (fun _ : ℝ ↦ toRealCLM2 (diagMat2 (μ₁ : ℂ) (μ₂ : ℂ)))
      (fun _ _ ↦ 0) p p L) :
    matInfNorm ((diagMat2 (μ₁ : ℂ) (μ₂ : ℂ))⁻¹) ≤ L := by
  rw [matInfNorm_inv_diagMat2_of_pos hμ₁ hμ₂]
  exact example4_hus_constant_ge hμ₁ hμ₂ hp hL

end ExampleFour

end Papers.arxiv_2409_14108
