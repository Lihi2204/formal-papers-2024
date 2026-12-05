module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.HeightFunctionSolutions

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniqueness of Real Solutions for Distinct Bethe Quantum Numbers

This module proves Abstract `(i)` of Imoto and Deguchi (`arXiv:2409.05362v1`): uniqueness of
the real Bethe ansatz solution for distinct Bethe quantum numbers $J_1 \ne J_2$:
`hasDerivAt_heightFnCont_ellipse`, `heightFnCont_deriv_neg_of_diffP_le`,
`abs_heightFnCont_sub_lt_one_of_deriv_nonneg`, `unique_heightFnCont_root_of_ne`,
`existsUnique_heightFnCont_root_of_ne`, `pos_of_satisfiesLogBAE1_of_half_le`,
`mem_branch_of_satisfiesLogBAE1`, `unique_logBAE_of_ne_bqn`, and
`existsUnique_real_logBAE_top_pair`.
-/

public section

namespace Papers.arxiv_2409_05362

open Filter
open scoped Topology

private lemma cos_pos_Ioo {x : ℝ} (h1 : -Real.pi / 2 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

private lemma tan_pos_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    (cos_pos_Ioo (by linarith [Real.pi_pos]) h2)

private lemma branch_mem_Ioo_pos {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {l₁ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2)) :
    0 < l₁ ∧ l₁ < Real.pi / 2 := by
  have hsub := singularK_interval_Ioo_subset hN hNeven hζ hm hmN hl₁
  have hlo : 0 ≤ singularK N ζ ((m : ℝ) + 1 / 2) := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · rw [Int.cast_zero, zero_add, singularK_one_half hN hζ]
    · exact (singularK_mem_Ioo hN hζ hm1 hmN).2.1.le
  exact ⟨lt_of_le_of_lt hlo hl₁.1, hsub.2⟩

private lemma branch_diffP_mem_Ioo {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {μ₁ : ℝ}
    (hμ₁ : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2)) :
    diffP N ζ μ₁ ∈ Set.Ioo (-Real.pi) (Real.pi / 2) := by
  have hpos := branch_mem_Ioo_pos hN hNeven hζ hm hmN hμ₁
  have hm2 := mu2_mem_Ioo N ζ μ₁; rw [diffP_def]
  exact ⟨by linarith [hm2.1, hpos.2], by linarith [hm2.2, hpos.1]⟩

private lemma succ_half_le_top {N : ℕ} (hNeven : Even N) {m : ℤ}
    (htop : (m : ℝ) + 1 < (N : ℝ) / 2) : ((m + 1 : ℤ) : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := by
  rcases hNeven with ⟨r, rfl⟩
  have hm_lt : m + 1 < r := by
    exact_mod_cast (by push_cast at htop; linarith : (m : ℝ) + 1 < r)
  have : (m + 1 : ℝ) ≤ (r : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
  push_cast; linarith

/-! ## Exact Derivative Representation and Sign Analysis -/

private lemma sin_sq_add_tanh_sq_cos_sq_diffP {N : ℕ} {ζ μ₁ : ℝ}
    (hcos₁ : Real.cos μ₁ ≠ 0) (hden : mu2TanDen N ζ μ₁ ≠ 0) :
    (Real.sin (diffP N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (diffP N ζ μ₁) ^ 2) *
      (Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2) =
      Real.tanh ζ ^ 2 := by
  have hm2 := mu2_mem_Ioo N ζ μ₁
  have hcos₂ : Real.cos (mu2 N ζ μ₁) ≠ 0 := (cos_pos_Ioo hm2.1 hm2.2).ne'
  have hsin₂ : Real.sin (mu2 N ζ μ₁) = mu2Tan N ζ μ₁ * Real.cos (mu2 N ζ μ₁) := by
    rw [← show Real.tan (mu2 N ζ μ₁) = mu2Tan N ζ μ₁ from by rw [mu2_def, Real.tan_arctan],
      Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos₂]
  have hsin₁ : Real.sin μ₁ = Real.tan μ₁ * Real.cos μ₁ := by
    rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos₁]
  have hd_eq := mu2TanDen_def N ζ μ₁
  have hsec : 1 + Real.tan μ₁ ^ 2 = (Real.cos μ₁ ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos₁]; exact Real.cos_sq_add_sin_sq μ₁
  set r : ℝ := Real.cos (mu2 N ζ μ₁) / (mu2TanDen N ζ μ₁ * Real.cos μ₁)
  have hsin_d : Real.sin (diffP N ζ μ₁) = r * Real.tanh ζ * Real.cos (phaseA N ζ μ₁) := by
    rw [diffP_def, Real.sin_sub, hsin₂, hsin₁, mu2Tan_def]
    have h1 : (Real.tan μ₁ * Real.sin (phaseA N ζ μ₁) + Real.tanh ζ * Real.cos (phaseA N ζ μ₁)) /
        (Real.sin (phaseA N ζ μ₁) - Real.tan μ₁ * Real.tanh ζ * Real.cos (phaseA N ζ μ₁)) *
        Real.cos (mu2 N ζ μ₁) * Real.cos μ₁ - Real.cos (mu2 N ζ μ₁) * (Real.tan μ₁ * Real.cos μ₁) =
        Real.cos (mu2 N ζ μ₁) * Real.cos μ₁ / mu2TanDen N ζ μ₁ *
          ((1 + Real.tan μ₁ ^ 2) * Real.tanh ζ * Real.cos (phaseA N ζ μ₁)) := by
      rw [← hd_eq]; field_simp [hden]; rw [hd_eq]; ring
    rw [h1, hsec]; dsimp [r]; field_simp [hden, hcos₁]
  have hcos_d : Real.cos (diffP N ζ μ₁) = r * Real.sin (phaseA N ζ μ₁) := by
    rw [diffP_def, Real.cos_sub, hsin₂, hsin₁, mu2Tan_def]
    have h1 : Real.cos (mu2 N ζ μ₁) * Real.cos μ₁ +
        (Real.tan μ₁ * Real.sin (phaseA N ζ μ₁) + Real.tanh ζ * Real.cos (phaseA N ζ μ₁)) /
        (Real.sin (phaseA N ζ μ₁) - Real.tan μ₁ * Real.tanh ζ * Real.cos (phaseA N ζ μ₁)) *
        Real.cos (mu2 N ζ μ₁) * (Real.tan μ₁ * Real.cos μ₁) =
        Real.cos (mu2 N ζ μ₁) * Real.cos μ₁ / mu2TanDen N ζ μ₁ *
          ((1 + Real.tan μ₁ ^ 2) * Real.sin (phaseA N ζ μ₁)) := by
      rw [← hd_eq]; field_simp [hden]; rw [hd_eq]; ring
    rw [h1, hsec]; dsimp [r]; field_simp [hden, hcos₁]
  have h1d : r ^ 2 * (Real.sin (phaseA N ζ μ₁) ^ 2 +
      Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2) = 1 := by
    have h := Real.sin_sq_add_cos_sq (diffP N ζ μ₁); rw [hsin_d, hcos_d] at h; linear_combination h
  rw [show Real.sin (diffP N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (diffP N ζ μ₁) ^ 2 =
      r ^ 2 * Real.tanh ζ ^ 2 by
    rw [hsin_d, hcos_d]
    linear_combination r ^ 2 * Real.tanh ζ ^ 2 * Real.sin_sq_add_cos_sq (phaseA N ζ μ₁)]
  linear_combination Real.tanh ζ ^ 2 * h1d

private lemma tan_eq_mul_sin_div_cos_of_arctan {t μ α : ℝ} (ht : 0 < t)
    (hα : α = Real.arctan (Real.tan μ / t)) : Real.tan μ = t * Real.sin α / Real.cos α := by
  rw [mul_div_assoc, ← Real.tan_eq_sin_div_cos, hα, Real.tan_arctan, mul_div_cancel₀ _ ht.ne']

private lemma cos_sq_eq_of_arctan_div {t μ α : ℝ} (ht : 0 < t) (hcos : Real.cos μ ≠ 0)
    (hα : α = Real.arctan (Real.tan μ / t)) :
    Real.cos μ ^ 2 = Real.cos α ^ 2 / (Real.cos α ^ 2 + t ^ 2 * Real.sin α ^ 2) := by
  have hcosα : Real.cos α ≠ 0 := (hα ▸ Real.cos_arctan_pos _).ne'
  have hD : Real.cos α ^ 2 + t ^ 2 * Real.sin α ^ 2 ≠ 0 := by positivity
  have h1 : Real.cos μ ^ 2 * (1 + Real.tan μ ^ 2) = 1 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; exact Real.cos_sq_add_sin_sq μ
  rw [tan_eq_mul_sin_div_cos_of_arctan ht hα, div_pow, add_div' _ _ _ (pow_ne_zero 2 hcosα),
    one_mul] at h1
  rw [eq_div_iff hD]; field_simp [hcosα] at h1; linarith

private lemma phaseADeriv_eq_div_tanh_mul {N : ℕ} {ζ μ α : ℝ} (hζ : 0 < ζ)
    (hα : α = Real.arctan (Real.tan μ / Real.tanh (ζ / 2))) :
    phaseADeriv N ζ μ = (N : ℝ) / Real.tanh (ζ / 2) *
      (Real.cos α ^ 2 + Real.tanh (ζ / 2) ^ 2 * Real.sin α ^ 2) := by
  set t : ℝ := Real.tanh (ζ / 2); have ht : 0 < t := (tanh_half_mem_Ioo hζ).1
  have hcosα : Real.cos α ≠ 0 := (hα ▸ Real.cos_arctan_pos _).ne'
  have htan := tan_eq_mul_sin_div_cos_of_arctan ht hα
  have h1 : 1 + Real.tan μ ^ 2 = (Real.cos α ^ 2 + t ^ 2 * Real.sin α ^ 2) / Real.cos α ^ 2 := by
    rw [htan]; field_simp [hcosα]
  have h2 : t ^ 2 + Real.tan μ ^ 2 = t ^ 2 / Real.cos α ^ 2 := by
    rw [htan, div_pow, add_div' _ _ _ (pow_ne_zero 2 hcosα),
      show t ^ 2 * Real.cos α ^ 2 + (t * Real.sin α) ^ 2 =
        t ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one]
  rw [phaseADeriv_def, show Real.tanh (ζ / 2) = t from rfl, h1, h2]; field_simp [ht.ne', hcosα]

private lemma sin_cos_sub_of_arctan_div {t μ₁ μ₂ α β : ℝ} (ht : 0 < t)
    (hcos₁ : Real.cos μ₁ ≠ 0) (hcos₂ : Real.cos μ₂ ≠ 0)
    (hα : α = Real.arctan (Real.tan μ₁ / t)) (hβ : β = Real.arctan (Real.tan μ₂ / t)) :
    let u := (1 + t ^ 2) / 2; let c := Real.cos (α - β)
    let s := Real.sin (α - β); let X := (1 - t ^ 2) / (1 + t ^ 2) * Real.cos (α + β)
    Real.sin (μ₁ - μ₂) = (Real.cos μ₁ * Real.cos μ₂ / (Real.cos α * Real.cos β)) * (t * s) ∧
      Real.cos (μ₁ - μ₂) =
        (Real.cos μ₁ * Real.cos μ₂ / (Real.cos α * Real.cos β)) * (u * (c + X)) := by
  intro u c s X
  have hcα : Real.cos α ≠ 0 := (hα ▸ Real.cos_arctan_pos _).ne'
  have hcβ : Real.cos β ≠ 0 := (hβ ▸ Real.cos_arctan_pos _).ne'
  have hsin₁ : Real.sin μ₁ = t * Real.sin α / Real.cos α * Real.cos μ₁ := by
    rw [← tan_eq_mul_sin_div_cos_of_arctan ht hα, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos₁]
  have hsin₂ : Real.sin μ₂ = t * Real.sin β / Real.cos β * Real.cos μ₂ := by
    rw [← tan_eq_mul_sin_div_cos_of_arctan ht hβ, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcos₂]
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  constructor
  · rw [Real.sin_sub, hsin₁, hsin₂]; dsimp [s]; rw [Real.sin_sub]; field_simp [hcα, hcβ]
  · rw [Real.cos_sub, hsin₁, hsin₂]; dsimp [u, c, X]
    rw [Real.cos_sub, Real.cos_add]; field_simp [hcα, hcβ, h1t]; ring

/-- Exact ellipse-type formula for the derivative of `heightFnCont N ζ` whenever
$\mu_1 \in (-\pi/2, \pi/2)$, `mu2TanDen N ζ μ₁ ≠ 0`, and `diffP N ζ μ₁ ∈ (-π, π/2)`. -/
theorem hasDerivAt_heightFnCont_ellipse {N : ℕ} (hN : 0 < N) {ζ μ₁ : ℝ} (hζ : 0 < ζ)
    (hμ₁ : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hden : mu2TanDen N ζ μ₁ ≠ 0)
    (hdiff : diffP N ζ μ₁ ∈ Set.Ioo (-Real.pi) (Real.pi / 2)) :
    let t := Real.tanh (ζ / 2); let u := (1 + t ^ 2) / 2
    let α := Real.arctan (Real.tan μ₁ / t); let β := Real.arctan (Real.tan (mu2 N ζ μ₁) / t)
    let c := Real.cos (α - β); let s := Real.sin (α - β)
    let X := (1 - t ^ 2) / (1 + t ^ 2) * Real.cos (α + β)
    HasDerivAt (heightFnCont N ζ)
      ((N : ℝ) ^ 2 * u / (Real.pi * t) *
        (1 / (N : ℝ) ^ 2 -
          ((X + (1 - 1 / (N : ℝ)) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2))) μ₁ := by
  intro t u α β c s X
  set μ₂ : ℝ := mu2 N ζ μ₁
  have hm2 := mu2_mem_Ioo N ζ μ₁
  have hcos₁ : Real.cos μ₁ ≠ 0 := (cos_pos_Ioo hμ₁.1 hμ₁.2).ne'
  have hcos₂ : Real.cos μ₂ ≠ 0 := (cos_pos_Ioo hm2.1 hm2.2).ne'
  have ht_pos : 0 < t := (tanh_half_mem_Ioo hζ).1
  have htz : 0 < Real.tanh ζ := (tanh_mem_Ioo hζ).1
  refine (hasDerivAt_heightFnCont (N := N) hζ hcos₁ hden hdiff).congr_deriv ?_
  set D_A : ℝ := Real.sin (phaseA N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (phaseA N ζ μ₁) ^ 2
  set D_th : ℝ := Real.sin (diffP N ζ μ₁) ^ 2 + Real.tanh ζ ^ 2 * Real.cos (diffP N ζ μ₁) ^ 2
  have hprod : D_th * D_A = Real.tanh ζ ^ 2 := sin_sq_add_tanh_sq_cos_sq_diffP hcos₁ hden
  have hDA_pos : 0 < D_A := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ D_th) hle, sq_pos_of_pos htz]
  have hDth_pos : 0 < D_th := by
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle hDA_pos.le, sq_pos_of_pos htz]
  rw [show phaseADeriv N ζ μ₂ / Real.pi * (1 - Real.tanh ζ * phaseADeriv N ζ μ₁ / D_A) +
        Real.tanh ζ ^ 2 * phaseADeriv N ζ μ₁ / (Real.pi * D_th * D_A) =
      (phaseADeriv N ζ μ₁ + phaseADeriv N ζ μ₂ -
        phaseADeriv N ζ μ₁ * phaseADeriv N ζ μ₂ * D_th / Real.tanh ζ) / Real.pi by
    rw [show D_A = Real.tanh ζ ^ 2 / D_th by rw [eq_div_iff hDth_pos.ne']; linarith]
    field_simp [Real.pi_ne_zero, hDth_pos.ne', htz.ne']; ring]
  set D₁ : ℝ := Real.cos α ^ 2 + t ^ 2 * Real.sin α ^ 2
  set D₂ : ℝ := Real.cos β ^ 2 + t ^ 2 * Real.sin β ^ 2
  have hD₁_pos : 0 < D₁ := add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (Real.cos_arctan_pos _).ne') (by positivity)
  have hD₂_pos : 0 < D₂ := add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (Real.cos_arctan_pos _).ne') (by positivity)
  obtain ⟨hsin_sub, hcos_sub⟩ := sin_cos_sub_of_arctan_div ht_pos hcos₁ hcos₂ rfl rfl
  have h1t : 1 + t ^ 2 ≠ 0 := by positivity
  have hDth_eq : D_th = t ^ 2 * (s ^ 2 + (c + X) ^ 2) / (D₁ * D₂) := by
    dsimp only [D_th]
    rw [show diffP N ζ μ₁ = -(μ₁ - μ₂) by rw [diffP_def]; ring, Real.sin_neg, neg_sq, Real.cos_neg,
      hsin_sub, hcos_sub, tanh_eq_two_tanh_half ζ, show Real.tanh (ζ / 2) = t from rfl, mul_pow,
      mul_pow, mul_pow, div_pow, mul_pow, cos_sq_eq_of_arctan_div ht_pos hcos₁ rfl,
      cos_sq_eq_of_arctan_div ht_pos hcos₂ rfl]
    have hca : Real.cos α ≠ 0 := (Real.cos_arctan_pos _).ne'
    have hcb : Real.cos β ≠ 0 := (Real.cos_arctan_pos _).ne'
    dsimp only [D₁, D₂, u, c, s, X, α, β, μ₂]
    field_simp [hD₁_pos.ne', hD₂_pos.ne', hca, hcb, h1t]
  have hD_sum : D₁ + D₂ = 2 * u * (1 + X * c) := by
    have hαs : Real.sin α ^ 2 = 1 - Real.cos α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
    have hβs : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by linarith [Real.sin_sq_add_cos_sq β]
    have hcos_prod : Real.cos (α + β) * Real.cos (α - β) =
        Real.cos α ^ 2 * Real.cos β ^ 2 - (1 - Real.cos α ^ 2) * (1 - Real.cos β ^ 2) := by
      rw [Real.cos_add, Real.cos_sub]
      linear_combination -(1 - Real.cos β ^ 2) * hαs - Real.sin α ^ 2 * hβs
    dsimp [D₁, D₂, u, X, c]; rw [mul_assoc ((1 - t ^ 2) / (1 + t ^ 2)), hcos_prod, hαs, hβs]
    field_simp [h1t]; ring
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (α - β)
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hu_pos : 0 < u := by dsimp [u]; positivity
  rw [phaseADeriv_eq_div_tanh_mul hζ rfl, phaseADeriv_eq_div_tanh_mul hζ rfl, hDth_eq,
    tanh_eq_two_tanh_half ζ, show Real.tanh (ζ / 2) = t from rfl,
    show 2 * t / (1 + t ^ 2) = t / u by dsimp [u]; field_simp [hu_pos.ne', h1t],
    show (N : ℝ) / t * D₁ + (N : ℝ) / t * D₂ = (N : ℝ) / t * (D₁ + D₂) by ring, hD_sum]
  calc ((N : ℝ) / t * (2 * u * (1 + X * c)) - (N : ℝ) / t * D₁ * ((N : ℝ) / t * D₂) *
        (t ^ 2 * (s ^ 2 + (c + X) ^ 2) / (D₁ * D₂)) / (t / u)) / Real.pi
      = (N : ℝ) ^ 2 * u / (Real.pi * t) * (2 / (N : ℝ) * (1 + X * c) - s ^ 2 - (c + X) ^ 2) := by
        field_simp [Real.pi_ne_zero, ht_pos.ne', hD₁_pos.ne', hD₂_pos.ne', hu_pos.ne', hNpos]; ring
    _ = _ := by rw [show s ^ 2 = 1 - c ^ 2 by linarith [hcs]]; ring

/-! ## Derivative Negativity for `diffP ≤ -π/2` and Band Bound -/

private lemma cos_nonpos_of_mem_Ico_pi_div_two_pi {x : ℝ} (hlo : Real.pi / 2 ≤ x)
    (hhi : x < Real.pi) : Real.cos x ≤ 0 := by
  rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - x = -(x - Real.pi / 2) by ring, Real.sin_neg]
  exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

private lemma cos_neg_of_mem_Ioo_pi_div_two_pi {x : ℝ} (hlo : Real.pi / 2 < x)
    (hhi : x < Real.pi) : Real.cos x < 0 := by
  rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - x = -(x - Real.pi / 2) by ring, Real.sin_neg,
    neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma sin_gt_inv_sub_one_of_Ioo {N : ℕ} (hN : 4 ≤ N) {δ : ℝ}
    (hlo : Real.pi / (2 * (N : ℝ)) < δ) (hhi : δ < Real.pi / 2) :
    1 / ((N : ℝ) - 1) < Real.sin δ := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  set x : ℝ := Real.pi / (2 * (N : ℝ))
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_lt_half : x < 1 / 2 := by
    dsimp [x]; rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_lt_four]
  have hsin_x := Real.sin_gt_sub_cube hx_pos
  have hcube : x ^ 3 / 6 < x / 24 := by nlinarith [(by nlinarith : x ^ 2 < 1 / 4)]
  have hpi : 69 / (48 * (N : ℝ)) < 23 / 24 * x := by
    dsimp [x]; have h3 := Real.pi_gt_three
    rw [show (23 / 24 : ℝ) * (Real.pi / (2 * (N : ℝ))) = 23 * Real.pi / (48 * (N : ℝ)) by ring]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hcomp : 1 / ((N : ℝ) - 1) < 69 / (48 * (N : ℝ)) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
  have hmono := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [hx_lt_half, hhi]⟩
    ⟨by linarith [Real.pi_pos], hhi.le⟩ hlo
  linarith

private lemma cos_sub_pre_factor {N : ℕ} {ζ μ₁ : ℝ} (hζ : 0 < ζ)
    (hμ₁ : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    let t := Real.tanh (ζ / 2); let u := (1 + t ^ 2) / 2
    let α := Real.arctan (Real.tan μ₁ / t); let β := Real.arctan (Real.tan (mu2 N ζ μ₁) / t)
    0 < Real.cos μ₁ * Real.cos (mu2 N ζ μ₁) / (Real.cos α * Real.cos β) * u ∧
      Real.cos (μ₁ - mu2 N ζ μ₁) =
        Real.cos μ₁ * Real.cos (mu2 N ζ μ₁) / (Real.cos α * Real.cos β) * u *
          (Real.cos (α - β) + (1 - t ^ 2) / (1 + t ^ 2) * Real.cos (α + β)) := by
  intro t u α β
  have ht := tanh_half_mem_Ioo hζ; have hm2 := mu2_mem_Ioo N ζ μ₁
  have hcos₁ := cos_pos_Ioo hμ₁.1 hμ₁.2; have hcos₂ := cos_pos_Ioo hm2.1 hm2.2
  have hu_pos : 0 < u := by dsimp [u]; positivity
  refine ⟨mul_pos (div_pos (mul_pos hcos₁ hcos₂) (mul_pos (Real.cos_arctan_pos _)
    (Real.cos_arctan_pos _))) hu_pos, ?_⟩
  rw [(sin_cos_sub_of_arctan_div ht.1 hcos₁.ne' hcos₂.ne' rfl rfl).2]; dsimp [u]; ring

private lemma ellipse_cos_pos_of_add_pos {N : ℕ} (hN : 4 ≤ N) {c s X : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hcX : 0 < c + X)
    (hell : (X + (1 - 1 / (N : ℝ)) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2 ≤
      1 / (N : ℝ) ^ 2) : 0 < c := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  by_contra hc_np; push Not at hc_np
  have hX_gt : -(1 / (N : ℝ)) * c < X + (1 - 1 / (N : ℝ)) * c := by linarith
  have h0 : 0 ≤ -(1 / (N : ℝ)) * c := by nlinarith [show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  have hsq_gt : (1 / (N : ℝ) * c) ^ 2 < (X + (1 - 1 / (N : ℝ)) * c) ^ 2 := by nlinarith
  have hid : (1 / (N : ℝ) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2 =
      1 / (N : ℝ) ^ 2 + (1 - 2 / (N : ℝ)) * s ^ 2 := by linear_combination (1 / (N : ℝ) ^ 2) * hcs
  have h12 : 0 ≤ (1 - 2 / (N : ℝ)) * s ^ 2 :=
    mul_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; linarith) (sq_nonneg s)
  linarith

private lemma sin_abs_le_inv_sub_one {N : ℕ} (hN : 4 ≤ N) {X c s : ℝ}
    (hell : (X + (1 - 1 / (N : ℝ)) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2 ≤
      1 / (N : ℝ) ^ 2) : |s| ≤ 1 / ((N : ℝ) - 1) := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hsq : ((1 - 1 / (N : ℝ)) * |s|) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
    rw [mul_pow, sq_abs, show (1 / (N : ℝ)) ^ 2 = 1 / (N : ℝ) ^ 2 by ring]
    linarith [sq_nonneg (X + (1 - 1 / (N : ℝ)) * c)]
  have h1N : 0 < 1 - 1 / (N : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hNinv : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hmul : (1 - 1 / (N : ℝ)) * |s| ≤ 1 / (N : ℝ) := by
    nlinarith [mul_nonneg h1N.le (abs_nonneg s)]
  rw [le_div_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (N : ℝ))
  field_simp [show (N : ℝ) ≠ 0 by positivity] at this ⊢; linarith

/-- On each smooth branch interval $I_m$, if $P(\mu_1) \le -\pi/2$ (i.e. $\mu_1 - \mu_2 \ge \pi/2$),
then the derivative of `heightFnCont N ζ` at $\mu_1$ is strictly negative (for even $N \ge 4$). -/
theorem heightFnCont_deriv_neg_of_diffP_le {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2)
    {μ₁ : ℝ}
    (hμ₁ : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2))
    (hP : diffP N ζ μ₁ ≤ -Real.pi / 2) {d : ℝ}
    (hd : HasDerivAt (heightFnCont N ζ) d μ₁) : d < 0 := by
  obtain ⟨hN2, hNpos⟩ : 2 ≤ N ∧ 0 < N := by omega
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpos := branch_mem_Ioo_pos hN2 hNeven hζ hm hmN hμ₁
  have hμ₁_in : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hpos.1], hpos.2⟩
  have hden := (mu2TanDen_ne_zero_on_Ioo hN2 hNeven hζ hm hmN hμ₁).2
  have hdiff := branch_diffP_mem_Ioo hN2 hNeven hζ hm hmN hμ₁
  rw [hd.unique (hasDerivAt_heightFnCont_ellipse hNpos hζ hμ₁_in hden hdiff)]
  set t : ℝ := Real.tanh (ζ / 2); set μ₂ : ℝ := mu2 N ζ μ₁
  set α : ℝ := Real.arctan (Real.tan μ₁ / t); set β : ℝ := Real.arctan (Real.tan μ₂ / t)
  set c : ℝ := Real.cos (α - β); set s : ℝ := Real.sin (α - β)
  set X : ℝ := (1 - t ^ 2) / (1 + t ^ 2) * Real.cos (α + β)
  have ht := tanh_half_mem_Ioo hζ; have ht_pos : 0 < t := ht.1
  have hm2 := mu2_mem_Ioo N ζ μ₁; have hpi := Real.pi_pos
  have hpref_pos : 0 < (N : ℝ) ^ 2 * ((1 + t ^ 2) / 2) / (Real.pi * t) := by positivity
  suffices hell : 1 / (N : ℝ) ^ 2 <
      (X + (1 - 1 / (N : ℝ)) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2 from
    mul_neg_of_pos_of_neg hpref_pos (sub_neg.mpr hell)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (α - β)
  have hsub_ge : Real.pi / 2 ≤ μ₁ - μ₂ := by rw [diffP_def] at hP; linarith
  rcases eq_or_lt_of_le hsub_ge with heq | hgt
  · have hcX : c + X = 0 := by
      obtain ⟨hpre_pos, hcos_sub⟩ := cos_sub_pre_factor hζ hμ₁_in (N := N)
      have hc0 : Real.cos (μ₁ - μ₂) = 0 := by rw [← heq, Real.cos_pi_div_two]
      rw [hcos_sub] at hc0; exact (mul_eq_zero.mp hc0).resolve_left hpre_pos.ne'
    have hX_bd : |X| < 1 := by
      have hfp : 0 < (1 - t ^ 2) / (1 + t ^ 2) :=
        div_pos (by nlinarith [ht.1, ht.2]) (by positivity)
      have hfl : (1 - t ^ 2) / (1 + t ^ 2) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_pos ht.1]
      rw [show |X| = (1 - t ^ 2) / (1 + t ^ 2) * |Real.cos (α + β)| by
        dsimp [X]; rw [abs_mul, abs_of_pos hfp]]
      nlinarith [Real.abs_cos_le_one (α + β)]
    have hs2 : 0 < s ^ 2 := by have := abs_lt.mp hX_bd; nlinarith [show c = -X by linarith]
    have hid : (X + (1 - 1 / (N : ℝ)) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2 =
        1 / (N : ℝ) ^ 2 + (1 - 2 / (N : ℝ)) * s ^ 2 := by
      rw [show X = -c by linarith]; linear_combination (1 / (N : ℝ) ^ 2) * hcs
    have h12 : 0 < 1 - 2 / (N : ℝ) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
    linarith [mul_pos h12 hs2]
  · have hcX_neg : c + X < 0 := by
      obtain ⟨hpre_pos, hcos_sub⟩ := cos_sub_pre_factor hζ hμ₁_in (N := N)
      have hcos_neg := cos_neg_of_mem_Ioo_pi_div_two_pi hgt (by linarith [hpos.2, hm2.1])
      rw [hcos_sub] at hcos_neg
      exact (mul_neg_iff.mp hcos_neg).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (not_lt.mpr hpre_pos.le))
    have htop : (m : ℝ) + 1 < (N : ℝ) / 2 := by
      by_contra hnot; rcases hNeven with ⟨r, rfl⟩
      have hm_eq : (m : ℝ) + 1 / 2 = (((r + r : ℕ) : ℝ) - 1) / 2 := by
        push_cast at hmN hnot ⊢; linarith
      have hite : (if (m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2
          then singularK (r + r) ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) = Real.pi / 2 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      linarith [diffP_gt_neg_pi_div_two_top hN2 ⟨r, rfl⟩ hζ
        (by rw [← hm_eq]; exact ⟨hμ₁.1, hite ▸ hμ₁.2⟩)]
    have hm1N := succ_half_le_top hNeven htop
    have hμ₁_K1 : μ₁ < singularK N ζ ((m : ℝ) + 3 / 2) := by
      simpa [ite_eq_left_iff.mpr fun h ↦ absurd htop h] using hμ₁.2
    have hK1_spec := singularK_spec hN2 hζ (by omega : 1 ≤ m + 1) hm1N
    rw [show ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring] at hK1_spec
    set θ : ℝ := Real.pi * ((m : ℝ) + 3 / 2) / (N : ℝ)
    have hm_nn : (0 : ℝ) ≤ m := by exact_mod_cast hm
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have hθ_hi : θ ≤ Real.pi / 2 - Real.pi / (2 * (N : ℝ)) := by
      dsimp [θ]; push_cast at hm1N
      rw [show Real.pi / 2 - Real.pi / (2 * (N : ℝ)) =
          Real.pi * (((N : ℝ) - 1) / 2) / (N : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hpi.le)
        (by positivity)
    have hθ_lt : θ < Real.pi / 2 := by linarith [div_pos hpi (by positivity : 0 < 2 * (N : ℝ))]
    have htan_μ₁ : Real.tan μ₁ < t * Real.tan θ := by
      have h := Real.strictMonoOn_tan ⟨by linarith [hμ₁_in.1], hμ₁_in.2⟩
        ⟨by linarith [Real.neg_pi_div_two_lt_arctan (t * Real.tan θ)], Real.arctan_lt_pi_div_two _⟩
        (lt_trans hμ₁_K1 hK1_spec.1.2)
      rwa [Real.tan_arctan] at h
    have hα_hi : α < Real.pi / 2 - Real.pi / (2 * (N : ℝ)) := by
      have hdiv : Real.tan μ₁ / t < Real.tan θ := (div_lt_iff₀ ht_pos).mpr (by linarith [htan_μ₁])
      have harc := Real.arctan_strictMono hdiv
      rw [Real.arctan_tan (by linarith) hθ_lt] at harc; exact lt_of_lt_of_le harc hθ_hi
    have htan_μ₂ : Real.tan μ₂ < 0 := by
      have hp := tan_pos_Ioo (neg_pos.mpr (by linarith [hpos.2] : μ₂ < 0)) (by linarith [hm2.1])
      linarith [Real.tan_neg μ₂]
    have hβ_neg : β < 0 := Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos htan_μ₂ ht_pos)
    have hβ_lo : -Real.pi / 2 < β := by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _
    have hα_pos : 0 < α := Real.arctan_pos.mpr (div_pos (tan_pos_Ioo hpos.1 hpos.2) ht_pos)
    by_contra hle; push Not at hle
    have hc_neg : c < 0 := by
      have hneg := ellipse_cos_pos_of_add_pos hN (c := -c) (s := -s) (X := -X)
        (by linear_combination hcs) (by linarith)
        (by rw [show (-X + (1 - 1 / (N : ℝ)) * -c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * (-s) ^ 2 =
              (X + (1 - 1 / (N : ℝ)) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2 by ring]; exact hle)
      linarith
    have hαβ_gt : Real.pi / 2 < α - β := by
      by_contra hle2; push Not at hle2; linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle2⟩]
    have hs_eq : s = Real.sin (Real.pi - (α - β)) := by dsimp [s]; rw [Real.sin_pi_sub]
    have hs_gt : 1 / ((N : ℝ) - 1) < s :=
      hs_eq ▸ sin_gt_inv_sub_one_of_Ioo hN (by linarith) (by linarith)
    linarith [sin_abs_le_inv_sub_one hN hle, le_abs_self s]

/-- Wherever the derivative of `heightFnCont N ζ` on $I_m$ is nonnegative, `heightFnCont N ζ μ₁`
remains strictly within distance $1$ of $J_1 = m + 1/2$. -/
theorem abs_heightFnCont_sub_lt_one_of_deriv_nonneg {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m)
    (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {μ₁ : ℝ}
    (hμ₁ : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2))
    {d : ℝ} (hd : HasDerivAt (heightFnCont N ζ) d μ₁) (hd_nn : 0 ≤ d) :
    |heightFnCont N ζ μ₁ - ((m : ℝ) + 1 / 2)| < 1 := by
  obtain ⟨hN2, hNpos⟩ : 2 ≤ N ∧ 0 < N := by omega
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpos := branch_mem_Ioo_pos hN2 hNeven hζ hm hmN hμ₁
  have hμ₁_in : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hpos.1], hpos.2⟩
  have hden := (mu2TanDen_ne_zero_on_Ioo hN2 hNeven hζ hm hmN hμ₁).2
  have hdiff := branch_diffP_mem_Ioo hN2 hNeven hζ hm hmN hμ₁
  have hd_eq := hd.unique (hasDerivAt_heightFnCont_ellipse hNpos hζ hμ₁_in hden hdiff)
  set t : ℝ := Real.tanh (ζ / 2); set μ₂ : ℝ := mu2 N ζ μ₁
  set α : ℝ := Real.arctan (Real.tan μ₁ / t); set β : ℝ := Real.arctan (Real.tan μ₂ / t)
  set c : ℝ := Real.cos (α - β); set s : ℝ := Real.sin (α - β)
  set X : ℝ := (1 - t ^ 2) / (1 + t ^ 2) * Real.cos (α + β)
  have ht := tanh_half_mem_Ioo hζ; have ht_pos : 0 < t := ht.1
  have htz := tanh_mem_Ioo hζ; have hm2 := mu2_mem_Ioo N ζ μ₁; have hpi := Real.pi_pos
  have hell : (X + (1 - 1 / (N : ℝ)) * c) ^ 2 + (1 - 1 / (N : ℝ)) ^ 2 * s ^ 2 ≤
      1 / (N : ℝ) ^ 2 := by
    have hpref_pos : 0 < (N : ℝ) ^ 2 * ((1 + t ^ 2) / 2) / (Real.pi * t) := by positivity
    rw [hd_eq] at hd_nn; linarith [(mul_nonneg_iff_of_pos_left hpref_pos).mp hd_nn]
  have hdiff_gt : -Real.pi / 2 < diffP N ζ μ₁ := by
    by_contra hle; push Not at hle
    exact absurd hd_nn (not_le.mpr (heightFnCont_deriv_neg_of_diffP_le hN hNeven hζ hm hmN hμ₁
      hle hd))
  have hdiff_lt : diffP N ζ μ₁ < Real.pi / 2 := by rw [diffP_def]; linarith [hm2.2, hpos.1]
  have hsub_in : μ₁ - μ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
    rw [diffP_def] at hdiff_gt hdiff_lt; exact ⟨by linarith, by linarith⟩
  have hdiff_in : μ₂ - μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
    rw [diffP_def] at hdiff_gt hdiff_lt; exact ⟨hdiff_gt, hdiff_lt⟩
  have hc_pos : 0 < c := by
    obtain ⟨hpre_pos, hcos_sub⟩ := cos_sub_pre_factor hζ hμ₁_in (N := N)
    have hcos_sub_pos := cos_pos_Ioo hsub_in.1 hsub_in.2
    rw [hcos_sub] at hcos_sub_pos
    exact ellipse_cos_pos_of_add_pos hN (Real.cos_sq_add_sin_sq (α - β))
      ((mul_pos_iff_of_pos_left hpre_pos).mp hcos_sub_pos) hell
  have hα_pos : 0 < α := Real.arctan_pos.mpr (div_pos (tan_pos_Ioo hpos.1 hpos.2) ht_pos)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hβ_lo : -Real.pi / 2 < β := by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _
  have hβ_hi : β < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hαβ_lt : α - β < Real.pi / 2 := by
    by_contra hge; push Not at hge; linarith [cos_nonpos_of_mem_Ico_pi_div_two_pi hge (by linarith)]
  have hs_le := sin_abs_le_inv_sub_one hN hell
  have hsin_abs : |s| = Real.sin |α - β| := by
    dsimp [s]; rcases le_total 0 (α - β) with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
    · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
      have hneg := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0) (by linarith)
      rw [Real.sin_neg] at hneg; linarith
  have hαβ_bd : |α - β| ≤ Real.pi / (2 * ((N : ℝ) - 1)) := by
    have hjor := Real.mul_le_sin (abs_nonneg (α - β)) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2pi : 2 / Real.pi * |α - β| ≤ 1 / ((N : ℝ) - 1) := by linarith [hsin_abs]
    have hmul := mul_le_mul_of_nonneg_left h2pi (by positivity : 0 ≤ Real.pi / 2)
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
    rwa [show Real.pi / 2 * (2 / Real.pi * |α - β|) = |α - β| by field_simp [Real.pi_ne_zero],
      show Real.pi / 2 * (1 / ((N : ℝ) - 1)) = Real.pi / (2 * ((N : ℝ) - 1)) by
        field_simp [hNm1]] at hmul
  have hNdiff_bd : |(N : ℝ) * β - (N : ℝ) * α| < Real.pi := by
    rw [show (N : ℝ) * β - (N : ℝ) * α = -((N : ℝ) * (α - β)) by ring, abs_neg, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < N)]
    have h3 : (N : ℝ) * (Real.pi / (2 * ((N : ℝ) - 1))) < Real.pi := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    linarith [mul_le_mul_of_nonneg_left hαβ_bd (by positivity : (0 : ℝ) ≤ N)]
  have hne : diffP N ζ μ₁ ≠ -Real.pi / 2 := hdiff_gt.ne'
  rw [heightFnCont_eq_heightFn_of_ne hne]
  have hbae1 := ((satisfiesLogBAE_iff _ _ _ _ _ _).mp
    (satisfiesLogBAE_of_heightFn_eq hN2 hNeven hζ hm hmN hμ₁ hne rfl).2.2).1
  rw [satisfiesLogBAE1_iff, gaussFloor_eq_zero hsub_in.1 hsub_in.2, Int.cast_zero, mul_zero,
    add_zero] at hbae1
  have hNα : (N : ℝ) * α = Real.pi * ((m : ℝ) + 1 / 2) +
      Real.arctan (Real.tan (μ₁ - μ₂) / Real.tanh ζ) := by
    have hmul := congr_arg (fun x ↦ (N : ℝ) / 2 * x) hbae1
    dsimp [α]; field_simp [Real.pi_ne_zero] at hmul ⊢; linarith
  have hpi_h : Real.pi * heightFn N ζ μ₁ =
      (N : ℝ) * β + Real.arctan (Real.tan (μ₁ - μ₂) / Real.tanh ζ) := by
    have hfn := heightFn_def N ζ μ₁
    rw [show mu2 N ζ μ₁ = μ₂ from rfl, gaussFloor_eq_zero hdiff_in.1 hdiff_in.2, Int.cast_zero,
      sub_zero, show μ₂ - μ₁ = -(μ₁ - μ₂) by ring, Real.tan_neg, neg_div,
      Real.arctan_neg] at hfn
    have hmul := congr_arg (fun x ↦ Real.pi * x) hfn
    dsimp [β]; field_simp [Real.pi_ne_zero] at hmul ⊢; linarith
  have hNdiff_lr := abs_lt.mp hNdiff_bd
  have hpi_bd : -Real.pi < Real.pi * (heightFn N ζ μ₁ - ((m : ℝ) + 1 / 2)) ∧
      Real.pi * (heightFn N ζ μ₁ - ((m : ℝ) + 1 / 2)) < Real.pi := by
    by_cases hle : μ₂ ≤ μ₁
    · have htan_nn : 0 ≤ Real.tan (μ₁ - μ₂) := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle)
          (by linarith [hsub_in.2])) (cos_pos_Ioo hsub_in.1 hsub_in.2).le
      have harc_nn := Real.arctan_nonneg.mpr (div_nonneg htan_nn htz.1.le)
      have harc_lt := Real.arctan_lt_pi_div_two (Real.tan (μ₁ - μ₂) / Real.tanh ζ)
      have hβα : β ≤ α := Real.arctan_mono (div_le_div_of_nonneg_right
        (Real.strictMonoOn_tan.monotoneOn ⟨by linarith [hm2.1], hm2.2⟩
          ⟨by linarith [hμ₁_in.1], hμ₁_in.2⟩ hle) ht_pos.le)
      have hNβα : (N : ℝ) * β ≤ (N : ℝ) * α := mul_le_mul_of_nonneg_left hβα (by positivity)
      exact ⟨by linarith, by linarith⟩
    · push Not at hle
      have htan_neg : Real.tan (μ₁ - μ₂) < 0 := by
        have hp := tan_pos_Ioo (neg_pos.mpr (sub_neg.mpr hle)) (by linarith [hsub_in.1])
        linarith [Real.tan_neg (μ₁ - μ₂)]
      have harc_neg := Real.arctan_lt_zero.mpr (div_neg_of_neg_of_pos htan_neg htz.1)
      have harc_gt : -Real.pi / 2 < Real.arctan (Real.tan (μ₁ - μ₂) / Real.tanh ζ) := by
        rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _
      have hαβ : α < β := Real.arctan_strictMono (div_lt_div_of_pos_right
        (Real.strictMonoOn_tan ⟨by linarith [hμ₁_in.1], hμ₁_in.2⟩
          ⟨by linarith [hm2.1], hm2.2⟩ hle) ht_pos)
      have hNαβ : (N : ℝ) * α < (N : ℝ) * β := mul_lt_mul_of_pos_left hαβ (by positivity)
      exact ⟨by linarith, by linarith⟩
  rw [abs_lt]; constructor <;>
    · by_contra h; push Not at h; linarith [mul_le_mul_of_nonneg_left h hpi.le]

/-! ## Branch Uniqueness and Global `SatisfiesLogBAE` Uniqueness ($J_1 \ne J_2$) -/

private lemma injOn_ge_of_hasDerivAt_neg {f : ℝ → ℝ} {a b c : ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hf' : ∀ x ∈ Set.Ioo a b, ∃ d, HasDerivAt f d x ∧ (c ≤ f x → d < 0)) :
    ∀ ⦃x₁ x₂⦄, x₁ ∈ Set.Ioo a b → x₂ ∈ Set.Ioo a b → c ≤ f x₁ → f x₁ = f x₂ → x₁ = x₂ := by
  have haux : ∀ ⦃x₁ x₂⦄, x₁ ∈ Set.Ioo a b → x₂ ∈ Set.Ioo a b → x₁ < x₂ →
      c ≤ f x₁ → f x₁ = f x₂ → False := by
    intro x₁ x₂ hx₁ hx₂ hx₁₂ hfc heq
    obtain ⟨d₂, hd₂, hneg₂⟩ := hf' x₂ hx₂
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd₂) (Iio_mem_nhds (hneg₂ (heq ▸ hfc)))
    have hev : ∀ᶠ y in 𝓝[<] x₂, y ∈ Set.Ioo x₁ x₂ ∧ f x₂ < f y := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx₁₂), self_mem_nhdsWithin,
        Filter.Eventually.filter_mono (nhdsWithin_mono x₂ fun _ h ↦ ne_of_lt h) hslope]
        with y hy1 hy2 hsl
      rw [slope_def_field] at hsl; have hy_sub : y - x₂ < 0 := sub_neg.mpr hy2
      have hmul := mul_pos_of_neg_of_neg hsl hy_sub
      rw [div_mul_cancel₀ _ hy_sub.ne] at hmul; exact ⟨⟨hy1, hy2⟩, by linarith⟩
    rcases hev.exists with ⟨y, hy_in, hfy⟩
    have hsub : Set.Icc x₁ x₂ ⊆ Set.Ioo a b := fun z hz ↦
      ⟨lt_of_lt_of_le hx₁.1 hz.1, lt_of_le_of_lt hz.2 hx₂.2⟩
    obtain ⟨z, hz_in, hz_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hx₁₂.le) (hcont.mono hsub)
    have hfz_gt : f x₂ < f z := lt_of_lt_of_le hfy (hz_max ⟨hy_in.1.le, hy_in.2.le⟩)
    have hz_loc : IsLocalMax f z := hz_max.isLocalMax (Icc_mem_nhds
      (lt_of_le_of_ne hz_in.1 fun h ↦ by rw [← h, heq] at hfz_gt; exact lt_irrefl _ hfz_gt)
      (lt_of_le_of_ne hz_in.2 fun h ↦ by rw [h] at hfz_gt; exact lt_irrefl _ hfz_gt))
    obtain ⟨d_z, hd_z, hneg_z⟩ := hf' z (hsub hz_in)
    linarith [IsLocalMax.hasDerivAt_eq_zero hz_loc hd_z, hneg_z (by linarith)]
  intro x₁ x₂ hx₁ hx₂ hfc heq
  rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
  · exact False.elim (haux hx₁ hx₂ hlt hfc heq)
  · rfl
  · exact False.elim (haux hx₂ hx₁ hgt (heq ▸ hfc) heq.symm)

private lemma injOn_le_of_hasDerivAt_neg {f : ℝ → ℝ} {a b c : ℝ}
    (hcont : ContinuousOn f (Set.Ioo a b))
    (hf' : ∀ x ∈ Set.Ioo a b, ∃ d, HasDerivAt f d x ∧ (f x ≤ c → d < 0)) :
    ∀ ⦃x₁ x₂⦄, x₁ ∈ Set.Ioo a b → x₂ ∈ Set.Ioo a b → f x₁ ≤ c → f x₁ = f x₂ → x₁ = x₂ := by
  let g : ℝ → ℝ := fun x ↦ -f (-x)
  have hcont_g : ContinuousOn g (Set.Ioo (-b) (-a)) := ContinuousOn.neg
    (hcont.comp continuousOn_neg fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hg' : ∀ x ∈ Set.Ioo (-b) (-a), ∃ d, HasDerivAt g d x ∧ (-c ≤ g x → d < 0) := by
    intro x hx; obtain ⟨d, hd, hneg⟩ := hf' (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact ⟨d, ((hd.comp x (hasDerivAt_id x).neg).neg).congr_deriv (by ring),
      fun hcg ↦ hneg (by dsimp [g] at hcg; linarith)⟩
  intro x₁ x₂ hx₁ hx₂ hfc heq
  have hinj := injOn_ge_of_hasDerivAt_neg hcont_g hg'
    (x₁ := -x₁) (x₂ := -x₂) ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
    ⟨by linarith [hx₂.2], by linarith [hx₂.1]⟩ (by dsimp [g]; simpa using hfc)
    (by dsimp [g]; simp [heq])
  linarith

/-- On each smooth branch interval $I_m$, `heightFnCont N ζ μ₁ = J₂` has at most one solution
whenever $1 \le |J_2 - (m + 1/2)|$ (for even $N \ge 4$). -/
theorem unique_heightFnCont_root_of_ne {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2)
    {J₂ : ℝ} (hsep : 1 ≤ |J₂ - ((m : ℝ) + 1 / 2)|) {μ₁ μ₁' : ℝ}
    (hμ₁ : μ₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2))
    (hμ₁' : μ₁' ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2))
    (heq : heightFnCont N ζ μ₁ = J₂) (heq' : heightFnCont N ζ μ₁' = J₂) : μ₁ = μ₁' := by
  obtain ⟨hN2, hNpos⟩ : 2 ≤ N ∧ 0 < N := by omega
  have hcont := continuousOn_heightFnCont_Ioo hN2 hNeven hζ hm hmN
  have hderiv : ∀ x ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2),
      ∃ d, HasDerivAt (heightFnCont N ζ) d x ∧
        (1 ≤ |heightFnCont N ζ x - ((m : ℝ) + 1 / 2)| → d < 0) := by
    intro x hx; have hpos := branch_mem_Ioo_pos hN2 hNeven hζ hm hmN hx
    have hx_in : x ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, hpos.1], hpos.2⟩
    have hden := (mu2TanDen_ne_zero_on_Ioo hN2 hNeven hζ hm hmN hx).2
    have hdiff := branch_diffP_mem_Ioo hN2 hNeven hζ hm hmN hx
    refine ⟨_, hasDerivAt_heightFnCont_ellipse hNpos hζ hx_in hden hdiff, fun hge ↦ ?_⟩
    by_contra hnn; push Not at hnn
    linarith [abs_heightFnCont_sub_lt_one_of_deriv_nonneg hN hNeven hζ hm hmN hx
      (hasDerivAt_heightFnCont_ellipse hNpos hζ hx_in hden hdiff) hnn]
  rcases le_abs.mp hsep with hhi | hlo
  · refine injOn_ge_of_hasDerivAt_neg hcont ?_ hμ₁ hμ₁' (by linarith) (heq.trans heq'.symm)
    intro x hx; obtain ⟨d, hd, hneg⟩ := hderiv x hx
    exact ⟨d, hd, fun hfx ↦ hneg (le_trans hhi (le_abs_self _ |>.trans' (by linarith)))⟩
  · refine injOn_le_of_hasDerivAt_neg hcont ?_ hμ₁ hμ₁' (by linarith) (heq.trans heq'.symm)
    intro x hx; obtain ⟨d, hd, hneg⟩ := hderiv x hx
    exact ⟨d, hd, fun hfx ↦ hneg (by
      rw [abs_sub_comm]; linarith [le_abs_self (((m : ℝ) + 1 / 2) - heightFnCont N ζ x)])⟩

/-- Unique existence of the branch root `l₁ ∈ (K^{J₁}, K^{J₁ + 1})` for `heightFnCont N ζ l₁ = J₂`
when `J₁ ≠ J₂` and `J₂` is in the branch range (`exists_heightFnCont_root_of_pos` upgraded). -/
theorem existsUnique_heightFnCont_root_of_ne {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ}
    (hζ : 0 < ζ) {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) {J₂ : ℝ}
    (hJ₂ : IsValidBQN N J₂) (hne : (m : ℝ) + 1 / 2 ≠ J₂)
    (hJ₂_lo : -(((N : ℝ) - 3) / 2) ≤ J₂)
    (hJ₂_hi : J₂ ≤ ((N : ℝ) - 3) / 2 ∨ (1 ≤ m ∧ J₂ = ((N : ℝ) - 1) / 2)) :
    ∃! l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2)) (singularK N ζ ((m : ℝ) + 3 / 2)),
      heightFnCont N ζ l₁ = J₂ := by
  obtain ⟨l₁, hl₁_in, hl₁_eq, _, _⟩ :=
    exists_heightFnCont_root_of_pos hN hNeven hζ hm hmN hJ₂ hJ₂_lo hJ₂_hi
  have hsep : 1 ≤ |J₂ - ((m : ℝ) + 1 / 2)| := by
    rcases (isValidBQN_even_iff hNeven J₂).mp hJ₂ with ⟨k, rfl⟩
    have hdiff : (1 : ℝ) ≤ |(k - m : ℤ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun hk ↦ hne (by rw [hk]))
    simpa [show ((k : ℝ) + 1 / 2) - ((m : ℝ) + 1 / 2) = ((k - m : ℤ) : ℝ) by push_cast; ring]
      using hdiff
  have hite : (if (m : ℝ) + 1 < (N : ℝ) / 2
      then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) =
      singularK N ζ ((m : ℝ) + 3 / 2) := ite_eq_left_iff.mpr fun h ↦ absurd hmN h
  exact ⟨l₁, ⟨hl₁_in, hl₁_eq⟩, fun l₁' ⟨hl₁'_in, hl₁'_eq⟩ ↦ unique_heightFnCont_root_of_ne
    hN hNeven hζ hm (by linarith) hsep (by rwa [hite]) (by rwa [hite]) hl₁'_eq hl₁_eq⟩

/-- For $N \ge 1$, $\zeta > 0$, and $1/2 \le J_1$, any solution `(l₁, l₂) ∈ (-π/2, π/2)²` with
`cos (l₁ - l₂) ≠ 0` of `SatisfiesLogBAE1 N ζ J₁ l₁ l₂` satisfies `0 < l₁`. -/
theorem pos_of_satisfiesLogBAE1_of_half_le {N : ℕ} (hN : 1 ≤ N) {ζ J₁ l₁ l₂ : ℝ} (hζ : 0 < ζ)
    (hJ₁ : 1 / 2 ≤ J₁) (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (l₁ - l₂) ≠ 0)
    (h : SatisfiesLogBAE1 N ζ J₁ l₁ l₂) : 0 < l₁ := by
  by_contra hle; push Not at hle
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set t : ℝ := Real.tanh (ζ / 2); set τ : ℝ := Real.tanh ζ
  have ht := tanh_half_mem_Ioo hζ; have hτ := tanh_mem_Ioo hζ
  set a : ℝ := Real.arctan (Real.tan l₁ / t); set c : ℝ := Real.arctan (Real.tan (l₁ - l₂) / τ)
  rw [satisfiesLogBAE1_iff] at h
  have hEq : (N : ℝ) * a = Real.pi * J₁ + c + Real.pi * (gaussFloor (l₁ - l₂) : ℝ) := by
    have hmul := congr_arg (fun x ↦ (N : ℝ) / 2 * x) h
    dsimp [a, c, t, τ]; field_simp [hNpos.ne'] at hmul ⊢; linarith
  have ha_le : a ≤ 0 := by
    dsimp [a]; rw [Real.arctan_le_zero]; refine div_nonpos_of_nonpos_of_nonneg ?_ ht.1.le
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hp := tan_pos_Ioo (neg_pos.mpr hlt) (by linarith [hl₁.1]); linarith [Real.tan_neg l₁]
  have hNa_le : (N : ℝ) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNpos.le ha_le
  have hc_gt : -Real.pi / 2 < c := by rw [neg_div]; exact Real.neg_pi_div_two_lt_arctan _
  by_cases hmid : -Real.pi / 2 < l₁ - l₂
  · rw [gaussFloor_eq_zero hmid (by linarith [hl₂.1]), Int.cast_zero, mul_zero, add_zero] at hEq
    nlinarith [Real.pi_pos]
  · push Not at hmid
    have hlt_pi2 : l₁ - l₂ < -Real.pi / 2 := lt_of_le_of_ne hmid fun heq ↦
      hcd (by rw [heq, neg_div, Real.cos_neg, Real.cos_pi_div_two])
    rw [gaussFloor_eq_neg_one (by linarith [hl₁.1, hl₂.2, Real.pi_pos]) hlt_pi2, Int.cast_neg,
      Int.cast_one, mul_neg_one] at hEq
    have hpi_c_le : -(N : ℝ) * a ≤ Real.pi / 2 - c := by nlinarith [Real.pi_pos]
    set u : ℝ := -l₁; set θ : ℝ := l₁ - l₂ + Real.pi
    have hu_pos : 0 < u := by dsimp [u]; linarith [hl₂.2]
    have hu_lt : u < Real.pi / 2 := by dsimp [u]; linarith [hl₁.1]
    have hθ_lo : Real.pi / 2 - u < θ := by dsimp [u, θ]; linarith [hl₂.2]
    have hθ_hi : θ < Real.pi / 2 := by dsimp [θ]; linarith
    have hθ_pos : 0 < θ := lt_trans (by linarith) hθ_lo
    have htan_θ : (Real.tan u)⁻¹ < Real.tan θ := by
      rw [← Real.tan_pi_div_two_sub]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos, hu_lt], by linarith⟩
        ⟨by linarith [Real.pi_pos, hθ_pos], hθ_hi⟩ hθ_lo
    have htan_u_pos := tan_pos_Ioo hu_pos hu_lt; have htan_θ_pos := tan_pos_Ioo hθ_pos hθ_hi
    have hinv_lt : τ / Real.tan θ < τ * Real.tan u := by
      rw [div_lt_iff₀ htan_θ_pos, mul_assoc]
      have h1 : 1 < Real.tan u * Real.tan θ := by
        rw [mul_comm]; exact (inv_lt_iff_one_lt_mul₀ htan_u_pos).mp htan_θ
      nlinarith [hτ.1]
    have hτ_lt : τ < 1 / t := by
      dsimp [τ, t]; rw [tanh_eq_two_tanh_half ζ, lt_div_iff₀ ht.1, div_mul_eq_mul_div,
        div_lt_one (by positivity)]; nlinarith [ht.1, ht.2]
    have hmul_lt : τ * Real.tan u < Real.tan u / t := by
      rw [div_eq_mul_inv, ← one_div, mul_comm (Real.tan u)]
      exact mul_lt_mul_of_pos_right hτ_lt htan_u_pos
    have harc_c : Real.pi / 2 - c = Real.arctan (τ / Real.tan θ) := by
      dsimp [c, τ]; rw [show Real.tan (l₁ - l₂) = Real.tan θ by dsimp [θ]; rw [Real.tan_add_pi]]
      have hinv := Real.arctan_inv_of_pos (div_pos htan_θ_pos hτ.1)
      rw [inv_div] at hinv; linarith
    have ha_neg : -a = Real.arctan (Real.tan u / t) := by
      dsimp [a, u]; rw [Real.tan_neg, neg_div, Real.arctan_neg]
    have hlt_neg_a : Real.pi / 2 - c < -a := by
      rw [harc_c, ha_neg]; exact Real.arctan_strictMono (lt_trans hinv_lt hmul_lt)
    have hNa_ge : -a ≤ -(N : ℝ) * a := by
      have : 0 < -a := ha_neg ▸ Real.arctan_pos.mpr (div_pos htan_u_pos ht.1); nlinarith
    linarith

private lemma mu2TanDen_ne_zero_of_satisfiesLogBAE1 {N : ℕ} (hN : 0 < N) (hNeven : Even N)
    {ζ J₁ l₁ l₂ : ℝ} (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁)
    (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hcd : Real.cos (l₁ - l₂) ≠ 0) (h : SatisfiesLogBAE1 N ζ J₁ l₁ l₂) :
    mu2TanDen N ζ l₁ ≠ 0 := by
  intro hd0; rcases (isValidBQN_even_iff hNeven J₁).mp hJ₁ with ⟨m, rfl⟩
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; rw [satisfiesLogBAE1_iff] at h
  set g : ℤ := gaussFloor (l₁ - l₂)
  set θ₀ : ℝ := phaseA N ζ l₁ - Real.pi * ((m : ℝ) + 1 / 2); set θ : ℝ := θ₀ - Real.pi * (g : ℝ)
  have harc_eq : Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ) = θ := by
    have hmul := congr_arg (fun x ↦ (N : ℝ) / 2 * x) h
    dsimp [θ, θ₀, g]; rw [phaseA_def]; field_simp [hNne] at hmul ⊢; linarith
  have hcosθ_pos : 0 < Real.cos θ := cos_pos_Ioo
    (by rw [← harc_eq, neg_div]; exact Real.neg_pi_div_two_lt_arctan _)
    (by rw [← harc_eq]; exact Real.arctan_lt_pi_div_two _)
  have htanθ : Real.tan (l₁ - l₂) / Real.tanh ζ = Real.tan θ := by rw [← harc_eq, Real.tan_arctan]
  have hc1 := (cos_pos_Ioo hl₁.1 hl₁.2).ne'; have hc2 := (cos_pos_Ioo hl₂.1 hl₂.2).ne'
  have h12 : 1 + Real.tan l₁ * Real.tan l₂ ≠ 0 := fun h0 ↦ hcd <| by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at h0
    rw [Real.cos_sub]; field_simp [hc1, hc2] at h0; simpa using h0
  have htan_sub : Real.tan (l₁ - l₂) =
      (Real.tan l₁ - Real.tan l₂) / (1 + Real.tan l₁ * Real.tan l₂) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos]; field_simp [hc1, hc2]
  have hden₀ : Real.cos θ₀ + Real.tan l₁ * Real.tanh ζ * Real.sin θ₀ = 0 := by
    dsimp [θ₀]; rw [show phaseA N ζ l₁ - Real.pi * ((m : ℝ) + 1 / 2) =
        (phaseA N ζ l₁ - Real.pi / 2) - (m : ℝ) * Real.pi by ring,
      Real.cos_sub_int_mul_pi, Real.sin_sub_int_mul_pi, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]
    rw [mu2TanDen_def] at hd0; linear_combination (-1 : ℝ) ^ m * hd0
  have hden_θ : Real.cos θ + Real.tan l₁ * Real.tanh ζ * Real.sin θ = 0 := by
    rw [show θ₀ = θ + (g : ℝ) * Real.pi by dsimp [θ]; ring,
      Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi] at hden₀
    exact (mul_eq_zero.mp (by linear_combination hden₀ :
      (-1 : ℝ) ^ g * (Real.cos θ + Real.tan l₁ * Real.tanh ζ * Real.sin θ) = 0)).resolve_left
      (zpow_ne_zero g (by norm_num))
  rw [htan_sub, Real.tan_eq_sin_div_cos θ, div_div,
    div_eq_div_iff (mul_ne_zero h12 (tanh_mem_Ioo hζ).1.ne') hcosθ_pos.ne'] at htanθ
  have hnum_θ : Real.tan l₁ * Real.cos θ - Real.tanh ζ * Real.sin θ = 0 := by
    have hmul : Real.tan l₂ * (Real.cos θ + Real.tan l₁ * Real.tanh ζ * Real.sin θ) =
        Real.tan l₁ * Real.cos θ - Real.tanh ζ * Real.sin θ := by linarith
    rw [hden_θ, mul_zero] at hmul; exact hmul.symm
  have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp (by
    linear_combination Real.tan l₁ * hden_θ - hnum_θ :
      (1 + Real.tan l₁ ^ 2) * Real.tanh ζ * Real.sin θ = 0)).resolve_left
    (mul_ne_zero (by positivity) (tanh_mem_Ioo hζ).1.ne')
  rw [hsin0, mul_zero, add_zero] at hden_θ; exact hcosθ_pos.ne' hden_θ

private lemma phaseA_lambdaStar_of_int {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    {k : ℤ} (hk : 0 ≤ k) (hkN : (k : ℝ) < (N : ℝ) / 2) :
    phaseA N ζ (lambdaStar N ζ ((k : ℝ) - 1 / 2)) = (k : ℝ) * Real.pi := by
  have hNreal : (0 : ℝ) < N := by positivity
  have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 / 2 + 1 / 2 = (k : ℝ) := by ring
  have hlo : -Real.pi / 2 < Real.pi / N * ((k : ℝ) - 1 / 2 + 1 / 2) := by
    rw [hk1]; linarith [mul_nonneg (div_nonneg Real.pi_pos.le hNreal.le) hk0, Real.pi_pos]
  have hhi : Real.pi / N * ((k : ℝ) - 1 / 2 + 1 / 2) < Real.pi / 2 := by
    rw [hk1, div_mul_eq_mul_div, div_lt_div_iff₀ hNreal two_pos]; nlinarith [Real.pi_pos]
  rw [phaseA_lambdaStar hN hζ hlo hhi]; ring

/-- Every solution `(l₁, l₂) ∈ (-π/2, π/2)²` (`cos (l₁ - l₂) ≠ 0`) of `SatisfiesLogBAE1` with
$J_1 = m + 1/2$ ($0 \le m$, $J_1 \le (N-1)/2$) lies on the $m$-th branch `l₁ ∈ I_m` with
`l₂ = mu2 N ζ l₁`. -/
theorem mem_branch_of_satisfiesLogBAE1 {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) {l₁ l₂ : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (l₁ - l₂) ≠ 0)
    (h : SatisfiesLogBAE1 N ζ ((m : ℝ) + 1 / 2) l₁ l₂) :
    l₁ ∈ Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
        (if (m : ℝ) + 1 < (N : ℝ) / 2 then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) ∧
      l₂ = mu2 N ζ l₁ := by
  obtain ⟨hN2, hNpos⟩ : 2 ≤ N ∧ 0 < N := by omega
  have hm_nn : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hvalid : IsValidBQN N ((m : ℝ) + 1 / 2) := (isValidBQN_even_iff hNeven _).mpr ⟨m, rfl⟩
  have hden := mu2TanDen_ne_zero_of_satisfiesLogBAE1 hNpos hNeven hζ hvalid hl₁ hl₂ hcd h
  have hl₂_eq : l₂ = mu2 N ζ l₁ :=
    ((satisfiesLogBAE1_iff_mu2 hNpos hNeven hζ hvalid hl₁ hl₂ hcd hden).mp h).1
  have hl₁_pos := pos_of_satisfiesLogBAE1_of_half_le (by omega) hζ (by linarith) hl₁ hl₂ hcd h
  have hdiff_ne : l₁ - l₂ ≠ Real.pi / 2 := fun heq ↦ hcd (by rw [heq, Real.cos_pi_div_two])
  have hbae1 := h; rw [satisfiesLogBAE1_iff] at hbae1
  have hA_eq : phaseA N ζ l₁ = Real.pi * ((m : ℝ) + 1 / 2) +
      Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ) + Real.pi * (gaussFloor (l₁ - l₂) : ℝ) := by
    have hmul := congr_arg (fun x ↦ (N : ℝ) / 2 * x) hbae1
    rw [phaseA_def]; field_simp [show (N : ℝ) ≠ 0 by positivity] at hmul ⊢; linarith
  have harc_lo := Real.neg_pi_div_two_lt_arctan (Real.tan (l₁ - l₂) / Real.tanh ζ)
  have harc_hi := Real.arctan_lt_pi_div_two (Real.tan (l₁ - l₂) / Real.tanh ζ)
  have hmono_A := (strictMonoOn_phaseA hNpos hζ).monotoneOn
  refine ⟨?_, hl₂_eq⟩
  rcases lt_or_gt_of_ne hdiff_ne with hlt | hgt
  · rw [gaussFloor_eq_zero (by linarith [hl₂.2]) hlt, Int.cast_zero, mul_zero, add_zero] at hA_eq
    have hA_lo : (m : ℝ) * Real.pi < phaseA N ζ l₁ := by nlinarith [Real.pi_pos]
    have hA_hi : phaseA N ζ l₁ < ((m : ℝ) + 1) * Real.pi := by nlinarith [Real.pi_pos]
    have hlo : singularK N ζ ((m : ℝ) + 1 / 2) < l₁ := by
      rcases eq_or_lt_of_le hm with rfl | hm1
      · rwa [Int.cast_zero, zero_add, singularK_one_half hN2 hζ]
      · have hA_star := phaseA_lambdaStar_of_int hNpos hζ hm (by linarith)
        rw [show (m : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 - 1 by ring] at hA_star
        have hstar_lt : lambdaStar N ζ ((m : ℝ) + 1 / 2 - 1) < l₁ := by
          by_contra hle; push Not at hle; linarith [hmono_A hl₁
            ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hle]
        have hK_ne : l₁ ≠ singularK N ζ ((m : ℝ) + 1 / 2) := fun heq ↦
          hden (heq ▸ (singularK_spec hN2 hζ hm1 hmN).2)
        by_contra hle_K; push Not at hle_K
        have hm'N : ((m - 1 : ℤ) : ℝ) + 1 < (N : ℝ) / 2 := by push_cast; linarith
        have hdiff_lt := diffP_lt_neg_pi_div_two_of_mem hN2 hNeven hζ (by omega : 0 ≤ m - 1) hm'N
          ⟨by rwa [show ((m - 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 1 / 2 - 1 by push_cast; ring],
            by rw [show ((m - 1 : ℤ) : ℝ) + 3 / 2 = (m : ℝ) + 1 / 2 by push_cast; ring]
               exact lt_of_le_of_ne hle_K hK_ne⟩
        rw [diffP_def, ← hl₂_eq] at hdiff_lt; linarith
    have hhi : l₁ < (if (m : ℝ) + 1 < (N : ℝ) / 2
        then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2) := by
      split_ifs with htop
      · have hA_star := phaseA_lambdaStar_of_int hNpos hζ (by omega : 0 ≤ m + 1)
          (by push_cast; linarith)
        rw [show ((m + 1 : ℤ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
          show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl] at hA_star
        have hl₁_star : l₁ < lambdaStar N ζ ((m : ℝ) + 1 / 2) := by
          by_contra hge; push Not at hge; linarith [hmono_A
            ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hl₁ hge]
        exact lt_trans hl₁_star (singularK_lt_lambdaStar_lt_singularK hN2 hNeven hζ hm htop).2
      · exact hl₁.2
    exact ⟨hlo, hhi⟩
  · rw [gaussFloor_eq_one hgt (by linarith [hl₁.2, hl₂.1, Real.pi_pos]), Int.cast_one,
      mul_one] at hA_eq
    have hA_lo : ((m : ℝ) + 1) * Real.pi < phaseA N ζ l₁ := by nlinarith [Real.pi_pos]
    have hA_hi : phaseA N ζ l₁ < ((m : ℝ) + 2) * Real.pi := by nlinarith [Real.pi_pos]
    have htop : (m : ℝ) + 1 < (N : ℝ) / 2 := by
      by_contra hnot; rcases hNeven with ⟨r, rfl⟩
      have hm1_eq : (m : ℝ) + 1 = (r : ℝ) := by push_cast at hmN hnot ⊢; linarith
      have hA_ub : phaseA (r + r) ζ l₁ < (r : ℝ) * Real.pi := by
        rw [phaseA_def]
        have hlt := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two
          (Real.tan l₁ / Real.tanh (ζ / 2))) (by positivity : (0 : ℝ) < (r + r : ℕ))
        rwa [show ((r + r : ℕ) : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi by push_cast; ring] at hlt
      rw [hm1_eq] at hA_lo; linarith
    have hA_star := phaseA_lambdaStar_of_int hNpos hζ (by omega : 0 ≤ m + 1)
      (by push_cast; linarith)
    rw [show ((m + 1 : ℤ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
      show ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl] at hA_star
    have hstar_lt : lambdaStar N ζ ((m : ℝ) + 1 / 2) < l₁ := by
      by_contra hle; push Not at hle; linarith [hmono_A hl₁
        ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hle]
    have hm1N := succ_half_le_top hNeven htop
    have hK1_ne : l₁ ≠ singularK N ζ ((m : ℝ) + 3 / 2) := fun heq ↦ by
      have hz := (singularK_spec hN2 hζ (by omega : 1 ≤ m + 1) hm1N).2
      rw [show ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring, ← heq] at hz
      exact hden hz
    have hdiff_lt : diffP N ζ l₁ < -Real.pi / 2 := by rw [diffP_def, ← hl₂_eq]; linarith
    have hl₁_lt : l₁ < singularK N ζ ((m : ℝ) + 3 / 2) := by
      by_contra hge; push Not at hge
      have hgt_K1 : singularK N ζ ((m : ℝ) + 3 / 2) < l₁ := lt_of_le_of_ne hge hK1_ne.symm
      by_cases htop1 : ((m + 1 : ℤ) : ℝ) + 1 < (N : ℝ) / 2
      · have hA_star2 := phaseA_lambdaStar_of_int hNpos hζ (by omega : 0 ≤ m + 2)
          (by push_cast at htop1 ⊢; linarith)
        rw [show ((m + 2 : ℤ) : ℝ) - 1 / 2 = ((m + 1 : ℤ) : ℝ) + 1 / 2 by push_cast; ring,
          show ((m + 2 : ℤ) : ℝ) = (m : ℝ) + 2 by push_cast; ring] at hA_star2
        have hl₁_star2 : l₁ < lambdaStar N ζ (((m + 1 : ℤ) : ℝ) + 1 / 2) := by
          by_contra hge2; push Not at hge2; linarith [hmono_A
            ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hl₁ hge2]
        linarith [diffP_gt_neg_pi_div_two_of_mem hN2 hNeven hζ (by omega : 0 ≤ m + 1) htop1
          ⟨by rwa [show ((m + 1 : ℤ) : ℝ) + 1 / 2 = (m : ℝ) + 3 / 2 by push_cast; ring],
            hl₁_star2⟩]
      · rcases hNeven with ⟨r, rfl⟩
        have hm3_eq : (m : ℝ) + 3 / 2 = (((r + r : ℕ) : ℝ) - 1) / 2 := by
          push_cast at hm1N htop1 ⊢; linarith
        linarith [diffP_gt_neg_pi_div_two_top hN2 ⟨r, rfl⟩ hζ ⟨by rwa [← hm3_eq], hl₁.2⟩]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd htop h]
    exact ⟨lt_trans (singularK_lt_lambdaStar_lt_singularK hN2 hNeven hζ hm htop).1 hstar_lt, hl₁_lt⟩

private lemma unique_logBAE_of_ne_bqn_pos {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ J₁ J₂ : ℝ}
    (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁) (hJ₂ : IsValidBQN N J₂) (hJ₁_pos : 0 < J₁)
    (hne : J₁ ≠ J₂) {l₁ l₂ l₁' l₂' : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (l₁ - l₂) ≠ 0)
    (hl₁' : l₁' ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂' : l₂' ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd' : Real.cos (l₁' - l₂') ≠ 0)
    (h : SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) (h' : SatisfiesLogBAE N ζ J₁ J₂ l₁' l₂') :
    l₁ = l₁' ∧ l₂ = l₂' := by
  have hNpos : 0 < N := by omega
  have hbd := abs_bqn_le_of_satisfiesLogBAE (by omega : 2 ≤ N) hζ hJ₁ hJ₂ hl₁ hl₂ h
  rcases (isValidBQN_even_iff hNeven J₁).mp hJ₁ with ⟨m, rfl⟩
  have hm : 0 ≤ m := by
    have : (-1 : ℤ) < 2 * m := by exact_mod_cast (by linarith : (-1 : ℝ) < 2 * (m : ℝ))
    omega
  have hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2 := (abs_le.mp hbd.1).2
  have hsep : 1 ≤ |J₂ - ((m : ℝ) + 1 / 2)| := by
    rcases (isValidBQN_even_iff hNeven J₂).mp hJ₂ with ⟨k, rfl⟩
    have hdiff : (1 : ℝ) ≤ |(k - m : ℤ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun hk ↦ hne (by rw [hk]))
    simpa [show ((k : ℝ) + 1 / 2) - ((m : ℝ) + 1 / 2) = ((k - m : ℤ) : ℝ) by push_cast; ring]
      using hdiff
  have ⟨h1, h2⟩ := (satisfiesLogBAE_iff _ _ _ _ _ _).mp h
  have ⟨h1', h2'⟩ := (satisfiesLogBAE_iff _ _ _ _ _ _).mp h'
  obtain ⟨hbr1, rfl⟩ := mem_branch_of_satisfiesLogBAE1 hN hNeven hζ hm hmN hl₁ hl₂ hcd h1
  obtain ⟨hbr1', rfl⟩ := mem_branch_of_satisfiesLogBAE1 hN hNeven hζ hm hmN hl₁' hl₂' hcd' h1'
  have hl1_eq := unique_heightFnCont_root_of_ne hN hNeven hζ hm hmN hsep hbr1 hbr1'
    ((heightFnCont_eq_heightFn_of_ne fun heq ↦ hcd (by rw [diffP_def] at heq; rw [show
      l₁ - mu2 N ζ l₁ = Real.pi / 2 by linarith, Real.cos_pi_div_two])).trans
      (heightFn_eq_of_satisfiesLogBAE2 hNpos h2))
    ((heightFnCont_eq_heightFn_of_ne fun heq ↦ hcd' (by rw [diffP_def] at heq; rw [show
      l₁' - mu2 N ζ l₁' = Real.pi / 2 by linarith, Real.cos_pi_div_two])).trans
      (heightFn_eq_of_satisfiesLogBAE2 hNpos h2'))
  exact ⟨hl1_eq, by rw [hl1_eq]⟩

/-- **Abstract `(i)` uniqueness**: for even $N \ge 4$, $\zeta > 0$, and distinct valid Bethe
quantum numbers $J_1 \ne J_2$, the logarithmic Bethe ansatz equations `SatisfiesLogBAE` admit at
most one real solution $(\lambda_1, \lambda_2) \in (-\pi/2, \pi/2)^2$ with
$\cos(\lambda_1 - \lambda_2) \ne 0$. -/
theorem unique_logBAE_of_ne_bqn {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ J₁ J₂ : ℝ}
    (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁) (hJ₂ : IsValidBQN N J₂) (hne : J₁ ≠ J₂)
    {l₁ l₂ l₁' l₂' : ℝ}
    (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (l₁ - l₂) ≠ 0)
    (hl₁' : l₁' ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂' : l₂' ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd' : Real.cos (l₁' - l₂') ≠ 0)
    (h : SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂) (h' : SatisfiesLogBAE N ζ J₁ J₂ l₁' l₂') :
    l₁ = l₁' ∧ l₂ = l₂' := by
  have hJ1_ne0 : J₁ ≠ 0 := fun h0 ↦ by
    rcases (isValidBQN_even_iff hNeven J₁).mp hJ₁ with ⟨m, hm⟩
    have : 2 * m + 1 = 0 := by exact_mod_cast (by linarith : 2 * (m : ℝ) + 1 = 0)
    omega
  rcases lt_or_gt_of_ne hJ1_ne0 with hneg | hpos
  · have hnegBQN : ∀ {J : ℝ}, IsValidBQN N J → IsValidBQN N (-J) := fun hJ ↦ by
      rcases (isValidBQN_even_iff hNeven _).mp hJ with ⟨m, rfl⟩
      exact (isValidBQN_even_iff hNeven _).mpr ⟨-m - 1, by push_cast; ring⟩
    have hdiff_ne_int : ∀ {a b : ℝ}, a ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
        b ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) → Real.cos (a - b) ≠ 0 →
        ∀ k : ℤ, (2 * (a - b) + Real.pi) / (2 * Real.pi) ≠ (k : ℝ) := by
      intro a b ha hb hcab k hk
      have hkeq := (div_eq_iff (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mp hk
      have h1 : (-1 : ℤ) < 2 * k :=
        by exact_mod_cast (by nlinarith [ha.1, hb.2, Real.pi_pos, hkeq] : (-1 : ℝ) < 2 * (k : ℝ))
      have h2 : 2 * k < (3 : ℤ) :=
        by exact_mod_cast (by nlinarith [ha.2, hb.1, Real.pi_pos, hkeq] : 2 * (k : ℝ) < 3)
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp at hkeq; exact hcab (by rw [show a - b = -Real.pi / 2 by linarith, neg_div,
          Real.cos_neg, Real.cos_pi_div_two])
      · simp at hkeq; exact hcab (by rw [show a - b = Real.pi / 2 by linarith, Real.cos_pi_div_two])
    have hres := unique_logBAE_of_ne_bqn_pos hN hNeven hζ (hnegBQN hJ₁) (hnegBQN hJ₂)
      (by linarith) (fun heq ↦ hne (by linarith))
      ⟨by linarith [hl₁.2], by linarith [hl₁.1]⟩ ⟨by linarith [hl₂.2], by linarith [hl₂.1]⟩
      (by rwa [show -l₁ - -l₂ = -(l₁ - l₂) by ring, Real.cos_neg])
      ⟨by linarith [hl₁'.2], by linarith [hl₁'.1]⟩ ⟨by linarith [hl₂'.2], by linarith [hl₂'.1]⟩
      (by rwa [show -l₁' - -l₂' = -(l₁' - l₂') by ring, Real.cos_neg])
      (satisfiesLogBAE_neg (hdiff_ne_int hl₁ hl₂ hcd) h)
      (satisfiesLogBAE_neg (hdiff_ne_int hl₁' hl₂' hcd') h')
    exact ⟨by linarith [hres.1], by linarith [hres.2]⟩
  · exact unique_logBAE_of_ne_bqn_pos hN hNeven hζ hJ₁ hJ₂ hpos hne hl₁ hl₂ hcd hl₁' hl₂' hcd'
      h h'

/-- Unique existence of the real logarithmic and multiplicative BAE solution `(l₁, l₂)` in
`(-π/2, π/2)²` with `cos (l₁ - l₂) ≠ 0` and `l₁ ≠ l₂` for every top pair `(J₁, (N - 1)/2)` with
`3/2 ≤ J₁ ≤ (N - 3)/2` (`exists_real_logBAE_top_pair` upgraded). -/
theorem existsUnique_real_logBAE_top_pair {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ J₁ : ℝ}
    (hζ : 0 < ζ) (hJ₁ : IsValidBQN N J₁) (hlo : 3 / 2 ≤ J₁) (hhi : J₁ ≤ ((N : ℝ) - 3) / 2) :
    ∃! p : ℝ × ℝ, p.1 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      p.2 ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ Real.cos (p.1 - p.2) ≠ 0 ∧ p.1 ≠ p.2 ∧
      SatisfiesLogBAE N ζ J₁ (((N : ℝ) - 1) / 2) p.1 p.2 ∧
      SatisfiesMultBAE N ζ (p.1 : ℂ) (p.2 : ℂ) := by
  obtain ⟨l₁, l₂, hl₁, hl₂, hcd, hne, hlog, hmult⟩ :=
    exists_real_logBAE_top_pair hN hNeven hζ hJ₁ hlo hhi
  have hJ₂ : IsValidBQN N (((N : ℝ) - 1) / 2) := (isValidBQN_iff N _).mpr ⟨0, by simp⟩
  refine ⟨(l₁, l₂), ⟨hl₁, hl₂, hcd, hne, hlog, hmult⟩, fun q hq ↦ ?_⟩
  obtain ⟨hq1, hq2⟩ := unique_logBAE_of_ne_bqn hN hNeven hζ hJ₁ hJ₂ (by linarith)
    hq.1 hq.2.1 hq.2.2.1 hl₁ hl₂ hcd hq.2.2.2.2.1 hlog
  exact Prod.ext hq1 hq2

end Papers.arxiv_2409_05362
