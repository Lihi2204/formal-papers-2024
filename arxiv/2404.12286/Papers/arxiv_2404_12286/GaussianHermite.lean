module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.SuperCoherent

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.MemLp

/-!
# Gaussian–Hermite Transforms and Lemma 4.1 (`\label{unitary1}`)

Formalization of the Gaussian-polynomial subspaces `𝒞_#, ℳ_#` of `L²(ℝ)`, the super-coherent
subspaces `𝒮_#, 𝒩_#` of `ℓ²(ℕ)`, **Lemma 4.1 (`\label{unitary1}`)**, the actions of `a, a*, φ`
on `U(x^m e^{-α x² / 2})`, and the unitary identifications `U 𝒞_# = 𝒮_#` and `U ℳ_# = 𝒩_#` from
Section 4.1 of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`).

## Main declarations

- `gaussPolyFun`, `gaussPolyLp`, `norm_ofReal_lt_one_of_mem_Ioo`: `x^m e^{-α x² / 2} ∈ L²(ℝ)`
  (`α > 0`), with `posOp` and `posInvOp` actions (`posOp_gaussPolyLp`, `posInvOp_gaussPolyLp_succ`).
- `subspaceC0`, `subspaceC1`, `subspaceM0`, `subspaceM1`, `subspaceS0`, `subspaceS1`,
  `subspaceN0`, `subspaceN1`: the even/odd Gaussian and super-coherent subspaces, with parity
  and orthogonality relations.
- `wienerItoU_gaussPolyLp_zero`, `wienerItoU_gaussPolyLp_one`: **Lemma 4.1 (`\label{unitary1}`)**.
- `annihOp_wienerItoU_gaussPolyLp`, `creatOp_wienerItoU_gaussPolyLp`,
  `wienerItoU_posOp_gaussPolyLp`: explicit ladder-operator actions on `U(x^m e^{-α x² / 2})`.
- `map_subspaceC0_eq_subspaceS0`, `map_subspaceC1_eq_subspaceS1`,
  `map_subspaceM0_eq_subspaceN0`, `map_subspaceM1_eq_subspaceN1`: `U 𝒞_# = 𝒮_#` and
  `U ℳ_# = 𝒩_#`.

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v3`):
Section 4.1 (lines 622–683 and 750–780).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2404_12286

/-! ### 1. Gaussian-Polynomial Functions in $L^2(\mathbb{R})$ -/

section GaussianPoly

/-- The real-valued function `x ↦ x^m e^{-α x² / 2}` cast to `ℂ`. -/
@[expose]
def gaussPolyFun (m : ℕ) (α : ℝ) (x : ℝ) : ℂ :=
  ((x ^ m * Real.exp (-(α * x ^ 2 / 2)) : ℝ) : ℂ)

/-- Unfolding lemma for `gaussPolyFun`. -/
theorem gaussPolyFun_def (m : ℕ) (α : ℝ) (x : ℝ) :
    gaussPolyFun m α x = ((x ^ m * Real.exp (-(α * x ^ 2 / 2)) : ℝ) : ℂ) := rfl

/-- Every polynomial times a Gaussian `x^m e^{-b x²}` (`b > 0`) is integrable on `ℝ`. -/
theorem integrable_pow_mul_exp_neg_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-b * x ^ 2)) volume := by
  have hb2 : 0 < b / 2 := by positivity
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(b / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hb2
  let C : ℝ := 1 + (m.factorial : ℝ) * (2 / b) ^ m
  refine (hbase.const_mul C).mono'
    ((continuous_pow m).mul (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_pow 2))))).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hexp_ge : ((b / 2) * x ^ 2) ^ m / (m.factorial : ℝ) ≤ Real.exp ((b / 2) * x ^ 2) :=
    Real.pow_div_factorial_le_exp ((b / 2) * x ^ 2) (by positivity) m
  have hx2m : |x| ^ (2 * m) * Real.exp (-(b / 2) * x ^ 2) ≤ (m.factorial : ℝ) * (2 / b) ^ m := by
    have hpow : |x| ^ (2 * m) = (x ^ 2) ^ m := by rw [pow_mul, sq_abs]
    rw [hpow]
    have hmul : (x ^ 2) ^ m = (2 / b) ^ m * ((b / 2) * x ^ 2) ^ m := by
      rw [← mul_pow]; congr 1; field_simp [hb.ne']
    rw [hmul, mul_assoc]
    have h1 : ((b / 2) * x ^ 2) ^ m * Real.exp (-(b / 2) * x ^ 2) ≤ (m.factorial : ℝ) := by
      have hpos : 0 < Real.exp ((b / 2) * x ^ 2) := Real.exp_pos _
      have hneg : Real.exp (-(b / 2) * x ^ 2) = (Real.exp ((b / 2) * x ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hneg]
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      have hle : ((b / 2) * x ^ 2) ^ m ≤ (m.factorial : ℝ) * Real.exp ((b / 2) * x ^ 2) := by
        have h' := (div_le_iff₀ hfac).mp hexp_ge
        linarith
      calc ((b / 2) * x ^ 2) ^ m * (Real.exp ((b / 2) * x ^ 2))⁻¹
          ≤ ((m.factorial : ℝ) * Real.exp ((b / 2) * x ^ 2)) * (Real.exp ((b / 2) * x ^ 2))⁻¹ :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (m.factorial : ℝ) := by field_simp [hpos.ne']
    calc (2 / b) ^ m * (((b / 2) * x ^ 2) ^ m * Real.exp (-(b / 2) * x ^ 2))
        ≤ (2 / b) ^ m * (m.factorial : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (m.factorial : ℝ) * (2 / b) ^ m := mul_comm _ _
  have hxm_le : |x| ^ m ≤ 1 + |x| ^ (2 * m) := by
    by_cases hx1 : |x| ≤ 1
    · have h1 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      linarith [pow_nonneg (abs_nonneg x) (2 * m)]
    · push Not at hx1
      have h2 : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ hx1.le (by omega)
      linarith
  have hsplit : Real.exp (-b * x ^ 2) =
      Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hle1 : |x| ^ m * Real.exp (-(b / 2) * x ^ 2) ≤ C := by
    calc |x| ^ m * Real.exp (-(b / 2) * x ^ 2)
        ≤ (1 + |x| ^ (2 * m)) * Real.exp (-(b / 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_right hxm_le (Real.exp_pos _).le
      _ = Real.exp (-(b / 2) * x ^ 2) + |x| ^ (2 * m) * Real.exp (-(b / 2) * x ^ 2) := by ring
      _ ≤ 1 + (m.factorial : ℝ) * (2 / b) ^ m := by
          have hexp1 : Real.exp (-(b / 2) * x ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
          linarith
  calc |x| ^ m * (Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2))
      = (|x| ^ m * Real.exp (-(b / 2) * x ^ 2)) * Real.exp (-(b / 2) * x ^ 2) := by ring
    _ ≤ C * Real.exp (-(b / 2) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le

theorem integrable_gaussPolyFun (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (gaussPolyFun m α) volume := by
  have hreal : Integrable (fun x : ℝ ↦ x ^ m * Real.exp (-(α * x ^ 2 / 2))) volume := by
    refine (integrable_pow_mul_exp_neg_sq (b := α / 2) (by positivity) m).congr ?_
    filter_upwards with x
    congr 2; ring
  exact hreal.ofReal

theorem memLp_gaussPolyFun (m : ℕ) {α : ℝ} (hα : 0 < α) :
    MemLp (gaussPolyFun m α) 2 volume := by
  have hcont : Continuous (gaussPolyFun m α) := by
    unfold gaussPolyFun
    exact Complex.continuous_ofReal.comp
      ((continuous_pow m).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)).div_const 2).neg))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_pow_mul_exp_neg_sq hα (2 * m)).congr ?_
  filter_upwards with x
  simp only [gaussPolyFun, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
    abs_of_pos (Real.exp_pos _), mul_pow, ← pow_mul, mul_comm m 2]
  rw [show |x| ^ (2 * m) = x ^ (2 * m) by rw [pow_mul, sq_abs, ← pow_mul],
    ← Real.exp_nat_mul]
  congr 2; ring

/-- The Gaussian-polynomial vector `x^m e^{-α x² / 2}` in `L²(ℝ)` for `α > 0`. -/
@[expose]
def gaussPolyLp (m : ℕ) {α : ℝ} (hα : 0 < α) : L2R :=
  (memLp_gaussPolyFun m hα).toLp (gaussPolyFun m α)

/-- Unfolding lemma for `gaussPolyLp`. -/
theorem gaussPolyLp_def (m : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp m hα = (memLp_gaussPolyFun m hα).toLp (gaussPolyFun m α) := rfl

theorem coeFn_gaussPolyLp_ae (m : ℕ) {α : ℝ} (hα : 0 < α) :
    (gaussPolyLp m hα : ℝ → ℂ) =ᵐ[volume] gaussPolyFun m α :=
  MemLp.coeFn_toLp (memLp_gaussPolyFun m hα)

theorem gaussPolyLp_mem_posOp_domain (m : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp m hα ∈ posOp.domain := by
  rw [posOp_def, MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  refine (memLp_gaussPolyFun (m + 1) hα).ae_eq ?_
  filter_upwards [coeFn_gaussPolyLp_ae m hα] with x hx
  rw [hx]; simp only [gaussPolyFun, pow_succ']; push_cast; ring

theorem posOp_gaussPolyLp (m : ℕ) {α : ℝ} (hα : 0 < α) :
    posOp ⟨gaussPolyLp m hα, gaussPolyLp_mem_posOp_domain m hα⟩ = gaussPolyLp (m + 1) hα := by
  apply Lp.ext
  filter_upwards [MeasureTheory.l2MultOp_apply_ae volume (fun x : ℝ ↦ (x : ℂ))
      ⟨gaussPolyLp m hα, gaussPolyLp_mem_posOp_domain m hα⟩,
    coeFn_gaussPolyLp_ae m hα, coeFn_gaussPolyLp_ae (m + 1) hα] with x hM hm hms
  change (MeasureTheory.l2MultOp volume (fun x : ℝ ↦ (x : ℂ))
      ⟨gaussPolyLp m hα, gaussPolyLp_mem_posOp_domain m hα⟩ : L2R) x = _
  rw [hM, hm, hms]; simp only [gaussPolyFun, pow_succ']; push_cast; ring

theorem gaussPolyLp_succ_mem_posInvOp_domain (m : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp (m + 1) hα ∈ posInvOp.domain := by
  rw [posInvOp_def, MeasureTheory.l2MultOp_domain, MeasureTheory.mem_l2MultOpDomain_iff]
  refine (memLp_gaussPolyFun m hα).ae_eq ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [coeFn_gaussPolyLp_ae (m + 1) hα, hne] with x hx hx0
  rw [hx]; simp only [gaussPolyFun, pow_succ']
  have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  push_cast; field_simp [hx0']

theorem posInvOp_gaussPolyLp_succ (m : ℕ) {α : ℝ} (hα : 0 < α) :
    posInvOp ⟨gaussPolyLp (m + 1) hα, gaussPolyLp_succ_mem_posInvOp_domain m hα⟩ =
      gaussPolyLp m hα := by
  apply Lp.ext
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [MeasureTheory.l2MultOp_apply_ae volume (fun x : ℝ ↦ ((x : ℂ)⁻¹))
      ⟨gaussPolyLp (m + 1) hα, gaussPolyLp_succ_mem_posInvOp_domain m hα⟩,
    coeFn_gaussPolyLp_ae (m + 1) hα, coeFn_gaussPolyLp_ae m hα, hne] with x hM hms hm hx0
  change (MeasureTheory.l2MultOp volume (fun x : ℝ ↦ ((x : ℂ)⁻¹))
      ⟨gaussPolyLp (m + 1) hα, gaussPolyLp_succ_mem_posInvOp_domain m hα⟩ : L2R) x = _
  rw [hM, hms, hm]; simp only [gaussPolyFun, pow_succ']
  have hx0' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  push_cast; field_simp [hx0']

end GaussianPoly

/-! ### 2. Subspaces `𝒞_#, 𝒮_#, ℳ_#, 𝒩_#` -/

section Subspaces

/-- Helper converting a real parameter `β ∈ (0, 1)` to `‖(β : ℂ)‖ < 1`. -/
theorem norm_ofReal_lt_one_of_mem_Ioo {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : ‖(β : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_of_nonneg h0.le] using h1

/-- `𝒞_0 = LH {e^{-α x² / 2} | α ∈ (0, 1)}` in `L²(ℝ)` (Section 4.1). -/
@[expose]
def subspaceC0 : Submodule ℂ L2R :=
  Submodule.span ℂ {f : L2R | ∃ (α : ℝ) (h0 : 0 < α) (_ : α < 1), f = gaussPolyLp 0 h0}

/-- `𝒞_1 = LH {x e^{-α x² / 2} | α ∈ (0, 1)}` in `L²(ℝ)` (Section 4.1). -/
@[expose]
def subspaceC1 : Submodule ℂ L2R :=
  Submodule.span ℂ {f : L2R | ∃ (α : ℝ) (h0 : 0 < α) (_ : α < 1), f = gaussPolyLp 1 h0}

/-- `ℳ_0 = LH {x^{2n} e^{-α x² / 2} | n ∈ ℕ, α ∈ (0, 1)}` in `L²(ℝ)` (Section 4.1). -/
@[expose]
def subspaceM0 : Submodule ℂ L2R :=
  Submodule.span ℂ
    {f : L2R | ∃ (n : ℕ) (α : ℝ) (h0 : 0 < α) (_ : α < 1), f = gaussPolyLp (2 * n) h0}

/-- `ℳ_1 = LH {x^{2n+1} e^{-α x² / 2} | n ∈ ℕ, α ∈ (0, 1)}` in `L²(ℝ)` (Section 4.1). -/
@[expose]
def subspaceM1 : Submodule ℂ L2R :=
  Submodule.span ℂ
    {f : L2R | ∃ (n : ℕ) (α : ℝ) (h0 : 0 < α) (_ : α < 1), f = gaussPolyLp (2 * n + 1) h0}

/-- `𝒮_0 = LH {e^{β (a*)² / 2} Ω | β ∈ (0, 1)}` in `ℓ²(ℕ)` (Section 4.1). -/
@[expose]
def subspaceS0 : Submodule ℂ ell2 :=
  Submodule.span ℂ
    {v : ell2 | ∃ (β : ℝ) (h0 : 0 < β) (h1 : β < 1),
      v = superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1)}

/-- `𝒮_1 = LH {a* e^{β (a*)² / 2} Ω | β ∈ (0, 1)}` in `ℓ²(ℕ)` (Section 4.1). -/
@[expose]
def subspaceS1 : Submodule ℂ ell2 :=
  Submodule.span ℂ
    {v : ell2 | ∃ (β : ℝ) (h0 : 0 < β) (h1 : β < 1),
      v = creatOp ⟨superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1),
        by
          have h1' := superCoherent_mem_creatOp_pow_domain (β : ℂ)
            (norm_ofReal_lt_one_of_mem_Ioo h0 h1) 1
          rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at h1'
          exact h1'⟩}

/-- `𝒩_0 = LH {(a*)^{2n} e^{β (a*)² / 2} Ω | n ∈ ℕ, β ∈ (0, 1)}` in `ℓ²(ℕ)` (eq. `\label{NN1}`). -/
@[expose]
def subspaceN0 : Submodule ℂ ell2 :=
  Submodule.span ℂ
    {v : ell2 | ∃ (n : ℕ) (β : ℝ) (h0 : 0 < β) (h1 : β < 1),
      v = creatOp.pow (2 * n) ⟨superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1),
        superCoherent_mem_creatOp_pow_domain (β : ℂ)
          (norm_ofReal_lt_one_of_mem_Ioo h0 h1) (2 * n)⟩}

/-- `𝒩_1 = LH {(a*)^{2n+1} e^{β (a*)² / 2} Ω | n ∈ ℕ, β ∈ (0, 1)}` in `ℓ²(ℕ)`
(eq. `\label{NN2}`). -/
@[expose]
def subspaceN1 : Submodule ℂ ell2 :=
  Submodule.span ℂ
    {v : ell2 | ∃ (n : ℕ) (β : ℝ) (h0 : 0 < β) (h1 : β < 1),
      v = creatOp.pow (2 * n + 1) ⟨superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1),
        superCoherent_mem_creatOp_pow_domain (β : ℂ)
          (norm_ofReal_lt_one_of_mem_Ioo h0 h1) (2 * n + 1)⟩}

theorem linearPMap_pow_one_apply {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ.[ℂ] E) {x : E} (hx : x ∈ (A.pow 1).domain) :
    A.pow 1 ⟨x, hx⟩ = A ⟨x, by rwa [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hx⟩ := by
  rw [LinearPMap.pow_succ_apply]
  exact rfl

theorem linearPMap_pow_succ_right {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ.[ℂ] E) (k : ℕ) {x : E} (hx : x ∈ (A.pow (k + 1)).domain) :
    ∃ (hk : x ∈ (A.pow k).domain) (hA : A.pow k ⟨x, hk⟩ ∈ A.domain),
      A.pow (k + 1) ⟨x, hx⟩ = A ⟨A.pow k ⟨x, hk⟩, hA⟩ := by
  induction k generalizing x with
  | zero =>
    have h1 : x ∈ A.domain := by
      rwa [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hx
    refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top,
      h1, linearPMap_pow_one_apply A hx⟩
  | succ k ih =>
    have hdom1 : x ∈ A.domain := LinearPMap.domainPow_succ_le_domain A (k + 1) hx
    have hAx : A ⟨x, hdom1⟩ ∈ (A.pow (k + 1)).domain := LinearPMap.apply_mem_domainPow hx
    obtain ⟨hk', hA', heq'⟩ := ih hAx
    have hk : x ∈ (A.pow (k + 1)).domain := by
      rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
      exact ⟨hdom1, hk'⟩
    have hstep : A.pow (k + 1) ⟨x, hk⟩ = A.pow k ⟨A ⟨x, hdom1⟩, hk'⟩ := by
      rw [LinearPMap.pow_succ_apply]
    have hA : A.pow (k + 1) ⟨x, hk⟩ ∈ A.domain := hstep ▸ hA'
    refine ⟨hk, hA, ?_⟩
    rw [LinearPMap.pow_succ_apply, heq']
    exact congrArg (fun v ↦ A v) (Subtype.ext hstep.symm)

theorem creatOp_pow_apply_even_parity (m : ℕ) {φ : ell2} (hφ : φ ∈ (creatOp.pow m).domain) :
    (φ ∈ ell2Even → Even m → creatOp.pow m ⟨φ, hφ⟩ ∈ ell2Even) ∧
    (φ ∈ ell2Even → Odd m → creatOp.pow m ⟨φ, hφ⟩ ∈ ell2Odd) ∧
    (φ ∈ ell2Odd → Even m → creatOp.pow m ⟨φ, hφ⟩ ∈ ell2Odd) ∧
    (φ ∈ ell2Odd → Odd m → creatOp.pow m ⟨φ, hφ⟩ ∈ ell2Even) := by
  induction m generalizing φ with
  | zero =>
    refine ⟨fun h _ ↦ h, fun _ h ↦ (Nat.not_odd_zero h).elim, fun h _ ↦ h,
      fun _ h ↦ (Nat.not_odd_zero h).elim⟩
  | succ m ih =>
    have hdom1 : φ ∈ creatOp.domain := LinearPMap.domainPow_succ_le_domain creatOp m hφ
    have hdomm : creatOp ⟨φ, hdom1⟩ ∈ (creatOp.pow m).domain :=
      LinearPMap.apply_mem_domainPow hφ
    have hstep : creatOp.pow (m + 1) ⟨φ, hφ⟩ = creatOp.pow m ⟨creatOp ⟨φ, hdom1⟩, hdomm⟩ := by
      rw [LinearPMap.pow_succ_apply]
    have hswapE : φ ∈ ell2Even → creatOp ⟨φ, hdom1⟩ ∈ ell2Odd := by
      intro hE k
      cases k with
      | zero => rw [mul_zero, creatOp_apply_zero]
      | succ j =>
        change creatOp ⟨φ, hdom1⟩ (2 * j + 1 + 1) = 0
        rw [creatOp_apply_succ, hE j, mul_zero]
    have hswapO : φ ∈ ell2Odd → creatOp ⟨φ, hdom1⟩ ∈ ell2Even := by
      intro hO k
      rw [creatOp_apply_succ, hO k, mul_zero]
    obtain ⟨h1, h2, h3, h4⟩ := ih hdomm
    rw [hstep]
    refine ⟨fun hE hEv ↦ h4 (hswapE hE) (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEv)),
      fun hE hOd ↦ h3 (hswapE hE) (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hOd)),
      fun hO hEv ↦ h2 (hswapO hO) (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hEv)),
      fun hO hOd ↦ h1 (hswapO hO) (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hOd))⟩

theorem superCoherentVec_mem_ell2Even (β : ℂ) (hβ : ‖β‖ < 1) :
    superCoherentVec β hβ ∈ ell2Even :=
  fun k ↦ superCoherentVec_apply_odd β hβ k

theorem subspaceS0_le_subspaceN0 : subspaceS0 ≤ subspaceN0 := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨β, h0, h1, rfl⟩
  exact Submodule.subset_span ⟨0, β, h0, h1, rfl⟩

theorem subspaceS1_le_subspaceN1 : subspaceS1 ≤ subspaceN1 := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨β, h0, h1, rfl⟩
  refine Submodule.subset_span ⟨0, β, h0, h1, ?_⟩
  exact (linearPMap_pow_one_apply creatOp _).symm

theorem subspaceN0_le_ell2Even : subspaceN0 ≤ ell2Even := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n, β, h0, h1, rfl⟩
  exact (creatOp_pow_apply_even_parity (2 * n) _).1
    (superCoherentVec_mem_ell2Even _ _) ⟨n, by omega⟩

theorem subspaceN1_le_ell2Odd : subspaceN1 ≤ ell2Odd := by
  refine Submodule.span_le.mpr ?_
  rintro v ⟨n, β, h0, h1, rfl⟩
  exact (creatOp_pow_apply_even_parity (2 * n + 1) _).2.1
    (superCoherentVec_mem_ell2Even _ _) ⟨n, rfl⟩

theorem ell2Even_orthogonal_ell2Odd {φ ψ : ell2} (hφ : φ ∈ ell2Even) (hψ : ψ ∈ ell2Odd) :
    ⟪φ, ψ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  have hzero : (fun n : ℕ ↦ ⟪φ n, ψ n⟫_ℂ) = fun _ ↦ 0 := by
    funext n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, hψ k, inner_zero_right]
    · rw [hφ k, inner_zero_left]
  rw [hzero, tsum_zero]

theorem subspaceS0_orthogonal_subspaceS1 {φ ψ : ell2}
    (hφ : φ ∈ subspaceS0) (hψ : ψ ∈ subspaceS1) : ⟪φ, ψ⟫_ℂ = 0 :=
  ell2Even_orthogonal_ell2Odd
    (subspaceN0_le_ell2Even (subspaceS0_le_subspaceN0 hφ))
    (subspaceN1_le_ell2Odd (subspaceS1_le_subspaceN1 hψ))

theorem gaussPolyLp_even_mem_l2Even (n : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp (2 * n) hα ∈ l2Even := by
  change TauCeti.l2Reflect (gaussPolyLp (2 * n) hα) = gaussPolyLp (2 * n) hα
  apply Lp.ext
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_gaussPolyLp_ae (2 * n) hα)
  filter_upwards [TauCeti.coeFn_l2Reflect_ae (gaussPolyLp (2 * n) hα), hneg,
    coeFn_gaussPolyLp_ae (2 * n) hα] with x h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3]
  simp only [gaussPolyFun, neg_sq, pow_mul]

theorem gaussPolyLp_odd_mem_l2Odd (n : ℕ) {α : ℝ} (hα : 0 < α) :
    gaussPolyLp (2 * n + 1) hα ∈ l2Odd := by
  change TauCeti.l2Reflect (gaussPolyLp (2 * n + 1) hα) = -(gaussPolyLp (2 * n + 1) hα)
  apply Lp.ext
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_gaussPolyLp_ae (2 * n + 1) hα)
  filter_upwards [TauCeti.coeFn_l2Reflect_ae (gaussPolyLp (2 * n + 1) hα), hneg,
    Lp.coeFn_neg (gaussPolyLp (2 * n + 1) hα),
    coeFn_gaussPolyLp_ae (2 * n + 1) hα] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.neg_apply] at h2 h3
  rw [h1, h2, h3, h4]
  simp only [gaussPolyFun]
  rw [pow_succ, pow_mul, neg_sq, ← pow_mul]
  push_cast; rw [pow_succ]; ring

theorem subspaceC0_orthogonal_subspaceC1 {f g : L2R}
    (hf : f ∈ subspaceC0) (hg : g ∈ subspaceC1) : ⟪f, g⟫_ℂ = 0 := by
  rw [← wienerItoU.inner_map_map f g]
  have hM0 : subspaceC0 ≤ l2Even := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, h0, _, rfl⟩; exact gaussPolyLp_even_mem_l2Even 0 h0
  have hM1 : subspaceC1 ≤ l2Odd := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, h0, _, rfl⟩; exact gaussPolyLp_odd_mem_l2Odd 0 h0
  exact ell2Even_orthogonal_ell2Odd
    ((mem_l2Even_iff_wienerItoU f).mp (hM0 hf))
    ((mem_l2Odd_iff_wienerItoU g).mp (hM1 hg))

end Subspaces

/-! ### 3. Lemma 4.1 (`\label{unitary1}`) and Ladder Actions on $U(x^m e^{-\alpha x^2 / 2})$ -/

section Lemma41

/-- Real Hermite–Gaussian integral `I_n(α) = ∫ ψ_n(x) e^{-α x² / 2} dx`. -/
private def hermiteGaussInt (n : ℕ) (α : ℝ) : ℝ :=
  ∫ x : ℝ, TauCeti.hermiteFunction n x * Real.exp (-(α * x ^ 2 / 2))

private lemma hermiteGaussInt_zero {α : ℝ} (hα : 0 < α) :
    hermiteGaussInt 0 α = Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) := by
  unfold hermiteGaussInt
  have hcongr : (fun x : ℝ ↦ TauCeti.hermiteFunction 0 x * Real.exp (-(α * x ^ 2 / 2))) =
      fun x : ℝ ↦ (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp (-((1 + α) / 2) * x ^ 2) := by
    funext x
    rw [TauCeti.hermiteFunction_zero, div_eq_inv_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hcongr, integral_const_mul, integral_gaussian ((1 + α) / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1a : 0 < 1 + α := by linarith
  have hpi_pow : Real.sqrt (Real.sqrt Real.pi) = Real.pi ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hpi.le]; norm_num
  have hdiv : Real.pi / ((1 + α) / 2) = Real.pi * (2 / (1 + α)) := by field_simp [h1a.ne']
  rw [hdiv, Real.sqrt_mul hpi.le, hpi_pow, Real.sqrt_eq_rpow]
  have hpi4 : (Real.pi ^ ((1 : ℝ) / 4))⁻¹ * Real.pi ^ ((1 : ℝ) / 2) =
      Real.pi ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_neg hpi.le, ← Real.rpow_add hpi]; norm_num
  rw [← mul_assoc, hpi4]

private lemma hermiteGaussInt_odd (k : ℕ) (α : ℝ) :
    hermiteGaussInt (2 * k + 1) α = 0 := by
  unfold hermiteGaussInt
  have hneg : ∫ x : ℝ, TauCeti.hermiteFunction (2 * k + 1) (-x) *
      Real.exp (-(α * (-x) ^ 2 / 2)) =
      ∫ x : ℝ, TauCeti.hermiteFunction (2 * k + 1) x * Real.exp (-(α * x ^ 2 / 2)) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ TauCeti.hermiteFunction (2 * k + 1) x * Real.exp (-(α * x ^ 2 / 2)))
  have hodd : (fun x : ℝ ↦ TauCeti.hermiteFunction (2 * k + 1) (-x) *
      Real.exp (-(α * (-x) ^ 2 / 2))) =
      fun x : ℝ ↦ -(TauCeti.hermiteFunction (2 * k + 1) x * Real.exp (-(α * x ^ 2 / 2))) := by
    funext x
    rw [TauCeti.hermiteFunction_neg, neg_sq]
    have hm1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_add, pow_mul]
    rw [hm1]; ring
  rw [hodd, integral_neg] at hneg
  linarith

private lemma integrable_hermite_mul_gauss (n : ℕ) {α : ℝ} (hα : 0 < α) (m : ℕ) :
    Integrable (fun x : ℝ ↦ TauCeti.hermiteFunction n x *
      (x ^ m * Real.exp (-(α * x ^ 2 / 2)))) volume := by
  have h1 : MemLp (TauCeti.hermiteFunction n) 2 volume := TauCeti.memLp_two_hermiteFunction n
  have h2 : MemLp (fun x : ℝ ↦ x ^ m * Real.exp (-(α * x ^ 2 / 2))) 2 volume := by
    have hcont : Continuous (fun x : ℝ ↦ x ^ m * Real.exp (-(α * x ^ 2 / 2))) :=
      (continuous_pow m).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_pow 2)).div_const 2).neg)
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    refine (integrable_pow_mul_exp_neg_sq hα (2 * m)).congr ?_
    filter_upwards with x
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), mul_pow,
      ← pow_mul, mul_comm m 2]
    rw [show |x| ^ (2 * m) = x ^ (2 * m) by rw [pow_mul, sq_abs, ← pow_mul],
      ← Real.exp_nat_mul]
    congr 2; ring
  exact h1.integrable_mul h2

private lemma integral_deriv_hermite_mul_gaussPoly (n m : ℕ) {α : ℝ} (hα : 0 < α) :
    (∫ x : ℝ, deriv (TauCeti.hermiteFunction n) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2)))) =
      α * (∫ x : ℝ, TauCeti.hermiteFunction n x * (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2)))) -
        (m : ℝ) * (∫ x : ℝ, TauCeti.hermiteFunction n x *
          (x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)))) := by
  let u : ℝ → ℝ := TauCeti.hermiteFunction n
  let u' : ℝ → ℝ := deriv (TauCeti.hermiteFunction n)
  let v : ℝ → ℝ := fun x ↦ x ^ m * Real.exp (-(α * x ^ 2 / 2))
  let v' : ℝ → ℝ := fun x ↦ (m : ℝ) * x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)) -
      α * x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2))
  have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦
    (TauCeti.hasDerivAt_hermiteFunction n x).congr_deriv (TauCeti.deriv_hermiteFunction n x).symm
  have hv : ∀ x : ℝ, HasDerivAt v (v' x) x := fun x ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * x ^ (m - 1)) x := hasDerivAt_pow m x
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(α * t ^ 2 / 2)))
        (-α * x * Real.exp (-(α * x ^ 2 / 2))) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(α * t ^ 2 / 2)) (-α * x) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        convert ((hsq.const_mul α).div_const 2).neg using 1; ring
      simpa [mul_comm] using h1.exp
    convert hpow.mul hexp using 1
    dsimp only [v']; rw [pow_succ' x m]; ring
  have huv : Integrable (u * v) volume := integrable_hermite_mul_gauss n hα m
  have huv' : Integrable (u * v') volume := by
    have h1 := (integrable_hermite_mul_gauss n hα (m - 1)).const_mul (m : ℝ)
    have h2 := (integrable_hermite_mul_gauss n hα (m + 1)).const_mul α
    refine (h1.sub h2).congr ?_
    filter_upwards with x; simp only [u, v', Pi.mul_apply, Pi.sub_apply]; ring
  have hu'v : Integrable (u' * v) volume := by
    have h1 := (integrable_hermite_mul_gauss (n - 1) hα m).const_mul (Real.sqrt ((n : ℝ) / 2))
    have h2 := (integrable_hermite_mul_gauss (n + 1) hα m).const_mul
      (Real.sqrt (((n : ℝ) + 1) / 2))
    refine (h1.sub h2).congr ?_
    filter_upwards with x
    simp only [u', v, Pi.mul_apply, Pi.sub_apply, TauCeti.deriv_hermiteFunction]; ring
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) huv' hu'v huv
  have hrhs : (∫ x : ℝ, u x * v' x) =
      (m : ℝ) * (∫ x : ℝ, TauCeti.hermiteFunction n x *
          (x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)))) -
        α * (∫ x : ℝ, TauCeti.hermiteFunction n x *
          (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2)))) := by
    have hrew : (fun x : ℝ ↦ u x * v' x) = fun x : ℝ ↦
        (m : ℝ) * (TauCeti.hermiteFunction n x * (x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)))) -
        α * (TauCeti.hermiteFunction n x * (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2)))) := by
      funext x; dsimp only [u, v']; ring
    rw [hrew, integral_sub ((integrable_hermite_mul_gauss n hα (m - 1)).const_mul (m : ℝ))
        ((integrable_hermite_mul_gauss n hα (m + 1)).const_mul α),
      integral_const_mul, integral_const_mul]
  change (∫ x : ℝ, u' x * v x) = _
  linarith

private lemma hermiteGaussInt_recurrence (n : ℕ) {α : ℝ} (hα : 0 < α) :
    hermiteGaussInt (n + 1) α =
      ((1 - α) / (1 + α)) * Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) * hermiteGaussInt (n - 1) α := by
  have hibp := integral_deriv_hermite_mul_gaussPoly n 0 hα
  simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_one] at hibp
  have hlhs : (∫ x : ℝ, deriv (TauCeti.hermiteFunction n) x * Real.exp (-(α * x ^ 2 / 2))) =
      Real.sqrt ((n : ℝ) / 2) * hermiteGaussInt (n - 1) α -
        Real.sqrt (((n : ℝ) + 1) / 2) * hermiteGaussInt (n + 1) α := by
    have hrew : (fun x : ℝ ↦ deriv (TauCeti.hermiteFunction n) x * Real.exp (-(α * x ^ 2 / 2))) =
        fun x : ℝ ↦ Real.sqrt ((n : ℝ) / 2) *
          (TauCeti.hermiteFunction (n - 1) x * Real.exp (-(α * x ^ 2 / 2))) -
        Real.sqrt (((n : ℝ) + 1) / 2) *
          (TauCeti.hermiteFunction (n + 1) x * Real.exp (-(α * x ^ 2 / 2))) := by
      funext x; rw [TauCeti.deriv_hermiteFunction]; ring
    rw [hrew,
      integral_sub
        ((integrable_hermite_mul_gauss (n - 1) hα 0).const_mul (Real.sqrt ((n : ℝ) / 2)) |>.congr
          (by filter_upwards with x; simp))
        ((integrable_hermite_mul_gauss (n + 1) hα 0).const_mul (Real.sqrt (((n : ℝ) + 1) / 2))
          |>.congr (by filter_upwards with x; simp)),
      integral_const_mul, integral_const_mul]
    rfl
  have hrhs : (∫ x : ℝ, TauCeti.hermiteFunction n x * (x * Real.exp (-(α * x ^ 2 / 2)))) =
      Real.sqrt (((n : ℝ) + 1) / 2) * hermiteGaussInt (n + 1) α +
        Real.sqrt ((n : ℝ) / 2) * hermiteGaussInt (n - 1) α := by
    have hrew : (fun x : ℝ ↦ TauCeti.hermiteFunction n x * (x * Real.exp (-(α * x ^ 2 / 2)))) =
        fun x : ℝ ↦ Real.sqrt (((n : ℝ) + 1) / 2) *
          (TauCeti.hermiteFunction (n + 1) x * Real.exp (-(α * x ^ 2 / 2))) +
        Real.sqrt ((n : ℝ) / 2) *
          (TauCeti.hermiteFunction (n - 1) x * Real.exp (-(α * x ^ 2 / 2))) := by
      funext x
      calc TauCeti.hermiteFunction n x * (x * Real.exp (-(α * x ^ 2 / 2)))
          = (x * TauCeti.hermiteFunction n x) * Real.exp (-(α * x ^ 2 / 2)) := by ring
        _ = _ := by rw [TauCeti.mul_hermiteFunction]; ring
    rw [hrew,
      integral_add
        ((integrable_hermite_mul_gauss (n + 1) hα 0).const_mul (Real.sqrt (((n : ℝ) + 1) / 2))
          |>.congr (by filter_upwards with x; simp))
        ((integrable_hermite_mul_gauss (n - 1) hα 0).const_mul (Real.sqrt ((n : ℝ) / 2)) |>.congr
          (by filter_upwards with x; simp)),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hlhs, hrhs] at hibp
  have h1a : (1 + α) ≠ 0 := by linarith
  have hspos : Real.sqrt (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hratio : Real.sqrt ((n : ℝ) / 2) / Real.sqrt (((n : ℝ) + 1) / 2) =
      Real.sqrt ((n : ℝ) / ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp
  rw [← hratio]
  field_simp [h1a, hspos]
  linarith

private lemma hermiteGaussInt_even (k : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    hermiteGaussInt (2 * k) α =
      Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) *
        ((((1 - α) / (1 + α)) / 2) ^ k / (k.factorial : ℝ) *
          Real.sqrt ((2 * k).factorial : ℝ)) := by
  induction k with
  | zero => simp [hermiteGaussInt_zero h0]
  | succ k ih =>
    have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2k, hermiteGaussInt_recurrence (2 * k + 1) h0]
    simp only [Nat.add_sub_cancel]
    rw [ih]
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hfac : (((2 * (k + 1)).factorial : ℝ)) =
        ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * ((2 * k).factorial : ℝ) := by
      rw [h2k, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hsqrt_rel : Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
        Real.sqrt ((2 * k).factorial : ℝ) =
        (Real.sqrt ((2 * (k + 1)).factorial : ℝ)) / (2 * ((k : ℝ) + 1)) := by
      rw [hfac, Real.sqrt_mul (by positivity)]
      push_cast
      have h22 : (2 * (k : ℝ) + 2) = 2 * ((k : ℝ) + 1) := by ring
      have h21 : (2 * (k : ℝ) + 1 + 1) = 2 * ((k : ℝ) + 1) := by ring
      rw [h22, h21]
      have hmul : Real.sqrt ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) *
          (2 * ((k : ℝ) + 1)) =
          Real.sqrt (2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
        rw [Real.sqrt_div (by positivity),
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1)) (2 * (k : ℝ) + 1)]
        have hsq : Real.sqrt (2 * ((k : ℝ) + 1)) * Real.sqrt (2 * ((k : ℝ) + 1)) =
            2 * ((k : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
        have hne : Real.sqrt (2 * ((k : ℝ) + 1)) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        calc Real.sqrt (2 * (k : ℝ) + 1) / Real.sqrt (2 * ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 1))
            = Real.sqrt (2 * (k : ℝ) + 1) / Real.sqrt (2 * ((k : ℝ) + 1)) *
                (Real.sqrt (2 * ((k : ℝ) + 1)) * Real.sqrt (2 * ((k : ℝ) + 1))) := by rw [hsq]
          _ = Real.sqrt (2 * ((k : ℝ) + 1)) * Real.sqrt (2 * (k : ℝ) + 1) := by
                field_simp [hne]
      rw [eq_div_iff (by positivity : (2 * ((k : ℝ) + 1)) ≠ 0)]
      calc Real.sqrt ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) *
              Real.sqrt ((2 * k).factorial : ℝ) * (2 * ((k : ℝ) + 1))
          = (Real.sqrt ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) *
              (2 * ((k : ℝ) + 1))) * Real.sqrt ((2 * k).factorial : ℝ) := by ring
        _ = _ := by rw [hmul]
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    calc (1 - α) / (1 + α) * Real.sqrt ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1 + 1)) *
            (Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) *
              (((1 - α) / (1 + α) / 2) ^ k / (k.factorial : ℝ) *
                Real.sqrt ((2 * k).factorial : ℝ)))
        = Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) *
            (((1 - α) / (1 + α)) * (((1 - α) / (1 + α) / 2) ^ k / (k.factorial : ℝ)) *
              (Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
                Real.sqrt ((2 * k).factorial : ℝ))) := by push_cast; ring
      _ = Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) *
            (((1 - α) / (1 + α)) * (((1 - α) / (1 + α) / 2) ^ k / (k.factorial : ℝ)) *
              (Real.sqrt ((2 * (k + 1)).factorial : ℝ) / (2 * ((k : ℝ) + 1)))) := by
            rw [hsqrt_rel]
      _ = _ := by
            have h2k_eq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
            rw [h2k_eq]; field_simp [hfk, hk1]

/-- Helper: `β = (1 - α) / (1 + α) ∈ (0, 1)` for `α ∈ (0, 1)`. -/
theorem beta_of_alpha_mem_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    0 < (1 - α) / (1 + α) ∧ (1 - α) / (1 + α) < 1 :=
  ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma wienerItoU_gaussPolyLp_coord (m : ℕ) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    wienerItoU (gaussPolyLp m hα) n =
      ((∫ x : ℝ, TauCeti.hermiteFunction n x * (x ^ m * Real.exp (-(α * x ^ 2 / 2))) : ℝ) : ℂ) := by
  rw [wienerItoU_apply, L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪(TauCeti.hermiteFunctionLp ℂ n : ℝ → ℂ) x,
      (gaussPolyLp m hα : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((TauCeti.hermiteFunction n x *
        (x ^ m * Real.exp (-(α * x ^ 2 / 2))) : ℝ) : ℂ) := by
    filter_upwards [TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n,
      coeFn_gaussPolyLp_ae m hα] with x h1 h2
    rw [h1, h2]
    simp only [gaussPolyFun, Complex.coe_algebraMap, RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  rw [integral_congr_ae hae]
  exact Complex.ofRealCLM.integral_comp_comm (integrable_hermite_mul_gauss n hα m)

/-- **Lemma 4.1 (`\label{unitary1}`, Part 1)**: for `0 < α < 1`,
`U (e^{-α x² / 2}) = π^{1/4} √(2 / (1 + α)) e^{((1 - α) / (1 + α)) (a*)² / 2} Ω`. -/
theorem wienerItoU_gaussPolyLp_zero {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    wienerItoU (gaussPolyLp 0 h0) =
      ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) : ℝ) : ℂ) •
        superCoherentVec (((1 - α) / (1 + α) : ℝ) : ℂ)
          (norm_ofReal_lt_one_of_mem_Ioo (beta_of_alpha_mem_Ioo h0 h1).1
            (beta_of_alpha_mem_Ioo h0 h1).2) := by
  ext n
  rw [wienerItoU_gaussPolyLp_coord 0 h0 n, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hrew : (∫ x : ℝ, TauCeti.hermiteFunction n x * (x ^ 0 * Real.exp (-(α * x ^ 2 / 2)))) =
      hermiteGaussInt n α := by simp [hermiteGaussInt]
  rw [hrew]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, hermiteGaussInt_even k h0 h1, superCoherentVec_apply_even]
    push_cast; ring
  · rw [hermiteGaussInt_odd k α, superCoherentVec_apply_odd, mul_zero, Complex.ofReal_zero]

/-- **Lemma 4.1 (`\label{unitary1}`, Part 2)**: for `0 < α < 1`,
`U (x e^{-α x² / 2}) = π^{1/4} √(2/(1+α)) (√2/(1+α)) a* e^{((1-α)/(1+α)) (a*)² / 2} Ω`. -/
theorem wienerItoU_gaussPolyLp_one {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    wienerItoU (gaussPolyLp 1 h0) =
      ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) * (Real.sqrt 2 / (1 + α)) : ℝ) : ℂ) •
        creatOp ⟨superCoherentVec (((1 - α) / (1 + α) : ℝ) : ℂ)
            (norm_ofReal_lt_one_of_mem_Ioo (beta_of_alpha_mem_Ioo h0 h1).1
              (beta_of_alpha_mem_Ioo h0 h1).2),
          by
            have hdom := superCoherent_mem_creatOp_pow_domain (((1 - α) / (1 + α) : ℝ) : ℂ)
              (norm_ofReal_lt_one_of_mem_Ioo (beta_of_alpha_mem_Ioo h0 h1).1
                (beta_of_alpha_mem_Ioo h0 h1).2) 1
            rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at hdom
            exact hdom⟩ := by
  ext n
  rw [wienerItoU_gaussPolyLp_coord 1 h0 n, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have hmul_int : (∫ x : ℝ, TauCeti.hermiteFunction n x * (x ^ 1 * Real.exp (-(α * x ^ 2 / 2)))) =
      Real.sqrt (((n : ℝ) + 1) / 2) * hermiteGaussInt (n + 1) α +
        Real.sqrt ((n : ℝ) / 2) * hermiteGaussInt (n - 1) α := by
    have hcongr : (fun x : ℝ ↦ TauCeti.hermiteFunction n x *
        (x ^ 1 * Real.exp (-(α * x ^ 2 / 2)))) = fun x : ℝ ↦
        Real.sqrt (((n : ℝ) + 1) / 2) *
          (TauCeti.hermiteFunction (n + 1) x * Real.exp (-(α * x ^ 2 / 2))) +
        Real.sqrt ((n : ℝ) / 2) *
          (TauCeti.hermiteFunction (n - 1) x * Real.exp (-(α * x ^ 2 / 2))) := by
      funext x; rw [pow_one]
      calc TauCeti.hermiteFunction n x * (x * Real.exp (-(α * x ^ 2 / 2)))
          = (x * TauCeti.hermiteFunction n x) * Real.exp (-(α * x ^ 2 / 2)) := by ring
        _ = _ := by rw [TauCeti.mul_hermiteFunction]; ring
    rw [hcongr,
      integral_add
        ((integrable_hermite_mul_gauss (n + 1) h0 0).const_mul (Real.sqrt (((n : ℝ) + 1) / 2))
          |>.congr (by filter_upwards with x; simp))
        ((integrable_hermite_mul_gauss (n - 1) h0 0).const_mul (Real.sqrt ((n : ℝ) / 2)) |>.congr
          (by filter_upwards with x; simp)),
      integral_const_mul, integral_const_mul]
    rfl
  rw [hmul_int]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero =>
      simp only [add_zero, Nat.cast_zero, zero_add, zero_div, Real.sqrt_zero, zero_mul,
        show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, hermiteGaussInt_odd, mul_zero,
        Complex.ofReal_zero, creatOp_apply_zero]
    | succ j =>
      have hev : j + 1 + (j + 1) = 2 * (j + 1) := by omega
      rw [hev]
      have h2odd : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      rw [h2odd, hermiteGaussInt_odd (j + 1) α, hermiteGaussInt_odd j α]
      simp only [mul_zero, add_zero, Complex.ofReal_zero]
      have hsucc : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [hsucc, creatOp_apply_succ, superCoherentVec_apply_odd, mul_zero, mul_zero]
  · rw [hermiteGaussInt_recurrence (2 * k + 1) h0]
    simp only [Nat.add_sub_cancel]
    have hcoeff : Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) + 1) / 2) *
        (((1 - α) / (1 + α)) * Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
          hermiteGaussInt (2 * k) α) +
        Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) * hermiteGaussInt (2 * k) α =
        (Real.sqrt 2 / (1 + α)) * Real.sqrt ((2 * k : ℝ) + 1) * hermiteGaussInt (2 * k) α := by
      have hprod : Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) + 1) / 2) *
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) =
          Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [show (((2 * k + 1 : ℕ) : ℝ) + 1) ≠ 0 by positivity]
      have hs2 : Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) * 2 =
          Real.sqrt 2 * Real.sqrt ((2 * k : ℝ) + 1) := by
        rw [Real.sqrt_div (by positivity)]; push_cast
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [hne]; linarith
      have h1a : (1 + α) ≠ 0 := by linarith
      calc Real.sqrt ((((2 * k + 1 : ℕ) : ℝ) + 1) / 2) *
              (((1 - α) / (1 + α)) *
                Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1)) *
                hermiteGaussInt (2 * k) α) +
            Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) * hermiteGaussInt (2 * k) α
          = ((1 - α) / (1 + α) + 1) *
              (Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) * hermiteGaussInt (2 * k) α) := by
            have h := congrArg (· * (((1 - α) / (1 + α)) * hermiteGaussInt (2 * k) α)) hprod
            linarith
        _ = (1 / (1 + α)) * (Real.sqrt (((2 * k + 1 : ℕ) : ℝ) / 2) * 2) *
              hermiteGaussInt (2 * k) α := by field_simp [h1a]; ring
        _ = (1 / (1 + α)) * (Real.sqrt 2 * Real.sqrt ((2 * k : ℝ) + 1)) *
              hermiteGaussInt (2 * k) α := by rw [hs2]
        _ = _ := by ring
    rw [hcoeff, hermiteGaussInt_even k h0 h1, creatOp_apply_succ, superCoherentVec_apply_even]
    push_cast; ring

private lemma cayley_inv_Ioo {β : ℝ} (h0 : 0 < β) (h1 : β < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ (1 - α) / (1 + α) = β :=
  ⟨(1 - β) / (1 + β), (beta_of_alpha_mem_Ioo h0 h1).1, (beta_of_alpha_mem_Ioo h0 h1).2, by
    field_simp [show (1 + β) ≠ 0 by linarith]; ring⟩

/-- `U 𝒞_0 = 𝒮_0` (Section 4.1). -/
theorem map_subspaceC0_eq_subspaceS0 :
    subspaceC0.map wienerItoU.toLinearMap = subspaceS0 := by
  apply le_antisymm
  · rw [subspaceC0, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨f, ⟨α, h0, h1, rfl⟩, rfl⟩
    change wienerItoU (gaussPolyLp 0 h0) ∈ subspaceS0
    rw [wienerItoU_gaussPolyLp_zero h0 h1]
    exact subspaceS0.smul_mem _ (Submodule.subset_span
      ⟨(1 - α) / (1 + α), (beta_of_alpha_mem_Ioo h0 h1).1, (beta_of_alpha_mem_Ioo h0 h1).2, rfl⟩)
  · rw [subspaceS0, Submodule.span_le]
    rintro v ⟨β, h0, h1, rfl⟩
    obtain ⟨α, hα0, hα1, hinv⟩ := cayley_inv_Ioo h0 h1
    have hU := wienerItoU_gaussPolyLp_zero hα0 hα1
    have hc : ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.sqrt_pos.mpr (by positivity))).ne'
    have hmem : wienerItoU (gaussPolyLp 0 hα0) ∈ subspaceC0.map wienerItoU.toLinearMap :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨α, hα0, hα1, rfl⟩)
    have hv : superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1) =
        ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) : ℝ) : ℂ)⁻¹ •
          wienerItoU (gaussPolyLp 0 hα0) := by
      rw [hU, smul_smul, inv_mul_cancel₀ hc, one_smul]
      congr 1; exact_mod_cast hinv.symm
    rw [hv]
    exact (subspaceC0.map wienerItoU.toLinearMap).smul_mem _ hmem

/-- `U 𝒞_1 = 𝒮_1` (Section 4.1). -/
theorem map_subspaceC1_eq_subspaceS1 :
    subspaceC1.map wienerItoU.toLinearMap = subspaceS1 := by
  apply le_antisymm
  · rw [subspaceC1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨f, ⟨α, h0, h1, rfl⟩, rfl⟩
    change wienerItoU (gaussPolyLp 1 h0) ∈ subspaceS1
    rw [wienerItoU_gaussPolyLp_one h0 h1]
    exact subspaceS1.smul_mem _ (Submodule.subset_span
      ⟨(1 - α) / (1 + α), (beta_of_alpha_mem_Ioo h0 h1).1, (beta_of_alpha_mem_Ioo h0 h1).2, rfl⟩)
  · rw [subspaceS1, Submodule.span_le]
    rintro v ⟨β, h0, h1, rfl⟩
    obtain ⟨α, hα0, hα1, hinv⟩ := cayley_inv_Ioo h0 h1
    have hU := wienerItoU_gaussPolyLp_one hα0 hα1
    have hc : ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) *
        (Real.sqrt 2 / (1 + α)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.sqrt_pos.mpr (by positivity)))
        (div_pos (Real.sqrt_pos.mpr two_pos) (by linarith))).ne'
    have hmem : wienerItoU (gaussPolyLp 1 hα0) ∈ subspaceC1.map wienerItoU.toLinearMap :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨α, hα0, hα1, rfl⟩)
    have hdomβ :
        superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1) ∈ creatOp.domain := by
      have h1' := superCoherent_mem_creatOp_pow_domain (β : ℂ)
        (norm_ofReal_lt_one_of_mem_Ioo h0 h1) 1
      rw [LinearPMap.pow_domain, LinearPMap.domainPow_one] at h1'
      exact h1'
    have hv : creatOp ⟨superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1), hdomβ⟩ =
        ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) *
          (Real.sqrt 2 / (1 + α)) : ℝ) : ℂ)⁻¹ •
          wienerItoU (gaussPolyLp 1 hα0) := by
      rw [hU, smul_smul, inv_mul_cancel₀ hc, one_smul]
      congr 1; apply Subtype.ext; dsimp only; congr 1; exact_mod_cast hinv.symm
    rw [hv]
    exact (subspaceC1.map wienerItoU.toLinearMap).smul_mem _ hmem

private lemma integrable_deriv_hermite_mul_gauss (n m : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun x : ℝ ↦ deriv (TauCeti.hermiteFunction n) x *
      (x ^ m * Real.exp (-(α * x ^ 2 / 2)))) volume := by
  have h1 := (integrable_hermite_mul_gauss (n - 1) hα m).const_mul (Real.sqrt ((n : ℝ) / 2))
  have h2 := (integrable_hermite_mul_gauss (n + 1) hα m).const_mul
    (Real.sqrt (((n : ℝ) + 1) / 2))
  refine (h1.sub h2).congr ?_
  filter_upwards with x; simp only [Pi.sub_apply, TauCeti.deriv_hermiteFunction]; ring

private lemma annihOp_wienerItoU_gaussPolyLp_coord (n m : ℕ) {α : ℝ} (hα : 0 < α) :
    (Real.sqrt ((n : ℝ) + 1) : ℂ) * wienerItoU (gaussPolyLp m hα) (n + 1) =
      (((1 - α) / Real.sqrt 2 : ℝ) : ℂ) * wienerItoU (gaussPolyLp (m + 1) hα) n +
        (((m : ℝ) / Real.sqrt 2 : ℝ) : ℂ) * wienerItoU (gaussPolyLp (m - 1) hα) n := by
  rw [wienerItoU_gaussPolyLp_coord (m + 1) hα n, wienerItoU_gaussPolyLp_coord (m - 1) hα n,
    wienerItoU_gaussPolyLp_coord m hα (n + 1)]
  have hsub : (fun x : ℝ ↦ Real.sqrt (2 * ((n : ℝ) + 1)) *
      (TauCeti.hermiteFunction (n + 1) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2))))) =
      fun x : ℝ ↦ TauCeti.hermiteFunction n x * (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2))) -
        deriv (TauCeti.hermiteFunction n) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2))) := by
    funext x
    calc Real.sqrt (2 * ((n : ℝ) + 1)) *
          (TauCeti.hermiteFunction (n + 1) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2))))
        = (Real.sqrt (2 * ((n : ℝ) + 1)) * TauCeti.hermiteFunction (n + 1) x) *
            (x ^ m * Real.exp (-(α * x ^ 2 / 2))) := by ring
      _ = (x * TauCeti.hermiteFunction n x - deriv (TauCeti.hermiteFunction n) x) *
            (x ^ m * Real.exp (-(α * x ^ 2 / 2))) := by
            rw [← TauCeti.mul_sub_deriv_hermiteFunction]
      _ = _ := by rw [pow_succ' x m]; ring
  have hint := congrArg (fun f : ℝ → ℝ ↦ ∫ x : ℝ, f x) hsub
  rw [integral_const_mul, integral_sub (integrable_hermite_mul_gauss n hα (m + 1))
      (integrable_deriv_hermite_mul_gauss n m hα),
    integral_deriv_hermite_mul_gaussPoly n m hα, Real.sqrt_mul zero_le_two] at hint
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv := congrArg (· / Real.sqrt 2) hint
  rw [mul_assoc, mul_div_cancel_left₀ _ hs2] at hdiv
  have hreal : Real.sqrt ((n : ℝ) + 1) *
      (∫ x : ℝ, TauCeti.hermiteFunction (n + 1) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2)))) =
      ((1 - α) / Real.sqrt 2) *
        (∫ x : ℝ, TauCeti.hermiteFunction n x * (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2)))) +
      ((m : ℝ) / Real.sqrt 2) *
        (∫ x : ℝ, TauCeti.hermiteFunction n x * (x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)))) := by
    rw [hdiv]; ring
  have hC := congrArg ((↑· : ℝ → ℂ)) hreal
  push_cast at hC ⊢
  exact hC

/-- Action of `a` on `U (x^m e^{-α x² / 2})`:
`a (U g_{m, α}) = (1 / √2) ((1 - α) U g_{m+1, α} + m U g_{m-1, α})`. -/
theorem wienerItoU_gaussPolyLp_mem_annihOp_domain (m : ℕ) {α : ℝ} (hα : 0 < α) :
    wienerItoU (gaussPolyLp m hα) ∈ annihOp.domain := by
  let rhs : ell2 :=
    (((1 - α) / Real.sqrt 2 : ℝ) : ℂ) • wienerItoU (gaussPolyLp (m + 1) hα) +
      (((m : ℝ) / Real.sqrt 2 : ℝ) : ℂ) • wienerItoU (gaussPolyLp (m - 1) hα)
  rw [mem_annihOp_domain_iff]
  refine (summable_nat_add_iff 1).mp ?_
  refine (ell2_summable_norm_sq rhs).congr fun n ↦ ?_
  have hcoord : rhs n = (Real.sqrt ((n : ℝ) + 1) : ℂ) * wienerItoU (gaussPolyLp m hα) (n + 1) := by
    dsimp only [rhs]
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact (annihOp_wienerItoU_gaussPolyLp_coord n m hα).symm
  rw [hcoord, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  push_cast; rfl

theorem annihOp_wienerItoU_gaussPolyLp (m : ℕ) {α : ℝ} (hα : 0 < α) :
    annihOp ⟨wienerItoU (gaussPolyLp m hα), wienerItoU_gaussPolyLp_mem_annihOp_domain m hα⟩ =
      (((1 - α) / Real.sqrt 2 : ℝ) : ℂ) • wienerItoU (gaussPolyLp (m + 1) hα) +
        (((m : ℝ) / Real.sqrt 2 : ℝ) : ℂ) • wienerItoU (gaussPolyLp (m - 1) hα) := by
  ext n
  rw [annihOp_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact annihOp_wienerItoU_gaussPolyLp_coord n m hα

/-- Action of `a*` on `U (x^m e^{-α x² / 2})`:
`a* (U g_{m, α}) = (1 / √2) ((1 + α) U g_{m+1, α} - m U g_{m-1, α})`. -/
theorem wienerItoU_gaussPolyLp_mem_creatOp_domain (m : ℕ) {α : ℝ} (hα : 0 < α) :
    wienerItoU (gaussPolyLp m hα) ∈ creatOp.domain := by
  have h1 := wienerItoU_gaussPolyLp_mem_annihOp_domain m hα
  rw [mem_annihOp_domain_iff] at h1
  rw [mem_creatOp_domain_iff]
  exact h1

theorem creatOp_wienerItoU_gaussPolyLp (m : ℕ) {α : ℝ} (hα : 0 < α) :
    creatOp ⟨wienerItoU (gaussPolyLp m hα), wienerItoU_gaussPolyLp_mem_creatOp_domain m hα⟩ =
      (((1 + α) / Real.sqrt 2 : ℝ) : ℂ) • wienerItoU (gaussPolyLp (m + 1) hα) -
        (((m : ℝ) / Real.sqrt 2 : ℝ) : ℂ) • wienerItoU (gaussPolyLp (m - 1) hα) := by
  ext n
  have hadd_eq : (fun x : ℝ ↦ Real.sqrt (2 * (n : ℝ)) *
      (TauCeti.hermiteFunction (n - 1) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2))))) =
      fun x : ℝ ↦ TauCeti.hermiteFunction n x * (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2))) +
        deriv (TauCeti.hermiteFunction n) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2))) := by
    funext x
    calc Real.sqrt (2 * (n : ℝ)) *
          (TauCeti.hermiteFunction (n - 1) x * (x ^ m * Real.exp (-(α * x ^ 2 / 2))))
        = (Real.sqrt (2 * (n : ℝ)) * TauCeti.hermiteFunction (n - 1) x) *
            (x ^ m * Real.exp (-(α * x ^ 2 / 2))) := by ring
      _ = (x * TauCeti.hermiteFunction n x + deriv (TauCeti.hermiteFunction n) x) *
            (x ^ m * Real.exp (-(α * x ^ 2 / 2))) := by
            rw [← TauCeti.mul_add_deriv_hermiteFunction]
      _ = _ := by rw [pow_succ' x m]; ring
  have hint := congrArg (fun f : ℝ → ℝ ↦ ∫ x : ℝ, f x) hadd_eq
  rw [integral_const_mul, integral_add (integrable_hermite_mul_gauss n hα (m + 1))
      (integrable_deriv_hermite_mul_gauss n m hα),
    integral_deriv_hermite_mul_gaussPoly n m hα, Real.sqrt_mul zero_le_two] at hint
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hdiv := congrArg (· / Real.sqrt 2) hint
  rw [mul_assoc, mul_div_cancel_left₀ _ hs2] at hdiv
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, wienerItoU_gaussPolyLp_coord (m + 1) hα n,
    wienerItoU_gaussPolyLp_coord (m - 1) hα n]
  cases n with
  | zero =>
    rw [creatOp_apply_zero]
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_mul] at hdiv
    have hreal : (0 : ℝ) = ((1 + α) / Real.sqrt 2) *
        (∫ x : ℝ, TauCeti.hermiteFunction 0 x * (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2)))) -
        ((m : ℝ) / Real.sqrt 2) *
        (∫ x : ℝ, TauCeti.hermiteFunction 0 x * (x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)))) := by
      rw [hdiv]; ring
    have hC := congrArg ((↑· : ℝ → ℂ)) hreal
    push_cast at hC ⊢
    exact hC
  | succ k =>
    rw [creatOp_apply_succ, wienerItoU_gaussPolyLp_coord m hα k]
    simp only [Nat.add_sub_cancel] at hdiv
    push_cast at hdiv
    have hreal : Real.sqrt ((k : ℝ) + 1) *
        (∫ x : ℝ, TauCeti.hermiteFunction k x * (x ^ m * Real.exp (-(α * x ^ 2 / 2)))) =
        ((1 + α) / Real.sqrt 2) *
          (∫ x : ℝ, TauCeti.hermiteFunction (k + 1) x *
            (x ^ (m + 1) * Real.exp (-(α * x ^ 2 / 2)))) -
        ((m : ℝ) / Real.sqrt 2) *
          (∫ x : ℝ, TauCeti.hermiteFunction (k + 1) x *
            (x ^ (m - 1) * Real.exp (-(α * x ^ 2 / 2)))) := by
      rw [hdiv]; ring
    have hC := congrArg ((↑· : ℝ → ℂ)) hreal
    push_cast at hC ⊢
    exact hC

/-- Intertwining `U (q f) = φ (U f)` for `f = gaussPolyLp m hα`. -/
theorem wienerItoU_posOp_gaussPolyLp (m : ℕ) {α : ℝ} (hα : 0 < α) :
    wienerItoU (gaussPolyLp m hα) ∈ phiOp.domain ∧
    wienerItoU (gaussPolyLp (m + 1) hα) = phiOp ⟨wienerItoU (gaussPolyLp m hα),
      ⟨wienerItoU_gaussPolyLp_mem_annihOp_domain m hα,
        wienerItoU_gaussPolyLp_mem_creatOp_domain m hα⟩⟩ := by
  refine ⟨⟨wienerItoU_gaussPolyLp_mem_annihOp_domain m hα,
    wienerItoU_gaussPolyLp_mem_creatOp_domain m hα⟩, ?_⟩
  change wienerItoU (gaussPolyLp (m + 1) hα) =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (annihOp ⟨wienerItoU (gaussPolyLp m hα), wienerItoU_gaussPolyLp_mem_annihOp_domain m hα⟩ +
        creatOp ⟨wienerItoU (gaussPolyLp m hα), wienerItoU_gaussPolyLp_mem_creatOp_domain m hα⟩)
  rw [annihOp_wienerItoU_gaussPolyLp m hα, creatOp_wienerItoU_gaussPolyLp m hα]
  ext n
  simp only [lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
    smul_eq_mul]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  push_cast; field_simp [hs2]; rw [hsq]; ring

/-- Recurrence `U g_{m+1, α} = (√2 / (1 + α)) a* (U g_{m, α}) + (m / (1 + α)) U g_{m-1, α}`. -/
theorem wienerItoU_gaussPolyLp_succ_eq (m : ℕ) {α : ℝ} (hα : 0 < α) :
    wienerItoU (gaussPolyLp (m + 1) hα) =
      ((Real.sqrt 2 / (1 + α) : ℝ) : ℂ) •
          creatOp ⟨wienerItoU (gaussPolyLp m hα), wienerItoU_gaussPolyLp_mem_creatOp_domain m hα⟩ +
        (((m : ℝ) / (1 + α) : ℝ) : ℂ) • wienerItoU (gaussPolyLp (m - 1) hα) := by
  rw [creatOp_wienerItoU_gaussPolyLp m hα]
  ext n
  simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr two_pos).ne'
  have h1a : (1 : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + α ≠ 0 by linarith)
  push_cast; field_simp [hs2, h1a]; ring

private lemma wienerItoU_gaussPolyLp_mem_span_creatOp (m : ℕ) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    let β : ℝ := (1 - α) / (1 + α)
    let hβ := norm_ofReal_lt_one_of_mem_Ioo (beta_of_alpha_mem_Ioo h0 h1).1
      (beta_of_alpha_mem_Ioo h0 h1).2
    wienerItoU (gaussPolyLp m h0) ∈ Submodule.span ℂ
      {v : ell2 | ∃ j : ℕ, j ≤ m ∧ j % 2 = m % 2 ∧
        v = creatOp.pow j ⟨superCoherentVec (β : ℂ) hβ,
          superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ j⟩} := by
  intro β hβ
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 =>
      rw [wienerItoU_gaussPolyLp_zero h0 h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, le_rfl, rfl, rfl⟩)
    | 1 =>
      rw [wienerItoU_gaussPolyLp_one h0 h1]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, le_rfl, rfl, ?_⟩)
      exact (linearPMap_pow_one_apply creatOp _).symm
    | k + 2 =>
      rw [wienerItoU_gaussPolyLp_succ_eq (k + 1) h0]
      simp only [Nat.add_sub_cancel]
      let T : Submodule ℂ ell2 := Submodule.span ℂ
        {v : ell2 | ∃ j : ℕ, j ≤ k + 2 ∧ j % 2 = (k + 2) % 2 ∧
          v = creatOp.pow j ⟨superCoherentVec (β : ℂ) hβ,
            superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ j⟩}
      have hkm : wienerItoU (gaussPolyLp k h0) ∈ T := by
        refine Submodule.span_mono ?_ (ih k (by omega))
        rintro v ⟨j, hj, hmod, rfl⟩; exact ⟨j, by omega, by omega, rfl⟩
      have hstep : ∀ w ∈ Submodule.span ℂ
          {v : ell2 | ∃ j : ℕ, j ≤ k + 1 ∧ j % 2 = (k + 1) % 2 ∧
            v = creatOp.pow j ⟨superCoherentVec (β : ℂ) hβ,
              superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ j⟩},
          ∃ hw : w ∈ creatOp.domain, creatOp ⟨w, hw⟩ ∈ T := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨j, hj, hmod, rfl⟩
          obtain ⟨_, hA, heq⟩ := linearPMap_pow_succ_right creatOp j
            (superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ (j + 1))
          exact ⟨hA, heq ▸ Submodule.subset_span ⟨j + 1, by omega, by omega, rfl⟩⟩
        · refine ⟨creatOp.domain.zero_mem, ?_⟩
          have hz : creatOp ⟨0, creatOp.domain.zero_mem⟩ = 0 := creatOp.map_zero
          rw [hz]; exact T.zero_mem
        · rintro x y _ _ ⟨hx, hTx⟩ ⟨hy, hTy⟩
          exact ⟨creatOp.domain.add_mem hx hy,
            (creatOp.map_add ⟨x, hx⟩ ⟨y, hy⟩) ▸ T.add_mem hTx hTy⟩
        · rintro c x _ ⟨hx, hTx⟩
          exact ⟨creatOp.domain.smul_mem c hx,
            (creatOp.map_smul c ⟨x, hx⟩) ▸ T.smul_mem c hTx⟩
      obtain ⟨_, hTw⟩ := hstep _ (ih (k + 1) (by omega))
      exact T.add_mem (T.smul_mem _ hTw) (T.smul_mem _ hkm)

private lemma creatOp_pow_superCoherent_mem_map_gaussPoly (m : ℕ) {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) :
    let β : ℝ := (1 - α) / (1 + α)
    let hβ := norm_ofReal_lt_one_of_mem_Ioo (beta_of_alpha_mem_Ioo h0 h1).1
      (beta_of_alpha_mem_Ioo h0 h1).2
    creatOp.pow m ⟨superCoherentVec (β : ℂ) hβ,
        superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ m⟩ ∈ Submodule.span ℂ
      {v : ell2 | ∃ j : ℕ, j ≤ m ∧ j % 2 = m % 2 ∧ v = wienerItoU (gaussPolyLp j h0)} := by
  intro β hβ
  induction m with
  | zero =>
    have hU := wienerItoU_gaussPolyLp_zero h0 h1
    have hc : ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _)
        (Real.sqrt_pos.mpr (by positivity))).ne'
    have hv : creatOp.pow 0 ⟨superCoherentVec (β : ℂ) hβ,
        superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ 0⟩ =
        ((Real.pi ^ ((1 : ℝ) / 4) * Real.sqrt (2 / (1 + α)) : ℝ) : ℂ)⁻¹ •
          wienerItoU (gaussPolyLp 0 h0) := by
      change superCoherentVec (β : ℂ) hβ = _
      rw [hU, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, le_rfl, rfl, rfl⟩)
  | succ m ih =>
    obtain ⟨_, _, heq⟩ := linearPMap_pow_succ_right creatOp m
      (superCoherent_mem_creatOp_pow_domain (β : ℂ) hβ (m + 1))
    rw [heq]
    let T : Submodule ℂ ell2 := Submodule.span ℂ
      {v : ell2 | ∃ j : ℕ, j ≤ m + 1 ∧ j % 2 = (m + 1) % 2 ∧ v = wienerItoU (gaussPolyLp j h0)}
    have hstep : ∀ w ∈ Submodule.span ℂ
        {v : ell2 | ∃ j : ℕ, j ≤ m ∧ j % 2 = m % 2 ∧ v = wienerItoU (gaussPolyLp j h0)},
        ∃ hw : w ∈ creatOp.domain, creatOp ⟨w, hw⟩ ∈ T := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, hj, hmod, rfl⟩
        refine ⟨wienerItoU_gaussPolyLp_mem_creatOp_domain j h0, ?_⟩
        rw [creatOp_wienerItoU_gaussPolyLp j h0]
        have hm1 : wienerItoU (gaussPolyLp (j + 1) h0) ∈ T :=
          Submodule.subset_span ⟨j + 1, by omega, by omega, rfl⟩
        cases j with
        | zero =>
          simp only [Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_smul, sub_zero]
          exact T.smul_mem _ hm1
        | succ r =>
          exact T.sub_mem (T.smul_mem _ hm1)
            (T.smul_mem _ (Submodule.subset_span ⟨r, by omega, by omega, rfl⟩))
      · refine ⟨creatOp.domain.zero_mem, ?_⟩
        have hz : creatOp ⟨0, creatOp.domain.zero_mem⟩ = 0 := creatOp.map_zero
        rw [hz]; exact T.zero_mem
      · rintro x y _ _ ⟨hx, hTx⟩ ⟨hy, hTy⟩
        exact ⟨creatOp.domain.add_mem hx hy,
          (creatOp.map_add ⟨x, hx⟩ ⟨y, hy⟩) ▸ T.add_mem hTx hTy⟩
      · rintro c x _ ⟨hx, hTx⟩
        exact ⟨creatOp.domain.smul_mem c hx,
          (creatOp.map_smul c ⟨x, hx⟩) ▸ T.smul_mem c hTx⟩
    obtain ⟨_, hTw⟩ := hstep _ ih
    exact hTw

/-- `U ℳ_0 = 𝒩_0` (Section 4.1, line 779). -/
theorem map_subspaceM0_eq_subspaceN0 :
    subspaceM0.map wienerItoU.toLinearMap = subspaceN0 := by
  apply le_antisymm
  · rw [subspaceM0, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨f, ⟨n, α, h0, h1, rfl⟩, rfl⟩
    change wienerItoU (gaussPolyLp (2 * n) h0) ∈ subspaceN0
    refine Submodule.span_mono ?_ (wienerItoU_gaussPolyLp_mem_span_creatOp (2 * n) h0 h1)
    rintro v ⟨j, _, hmod, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = 2 * q := ⟨j / 2, by omega⟩
    exact ⟨q, (1 - α) / (1 + α), (beta_of_alpha_mem_Ioo h0 h1).1,
      (beta_of_alpha_mem_Ioo h0 h1).2, rfl⟩
  · rw [subspaceN0, Submodule.span_le]
    rintro v ⟨n, β, h0, h1, rfl⟩
    obtain ⟨α, hα0, hα1, hinv⟩ := cayley_inv_Ioo h0 h1
    have hrew : creatOp.pow (2 * n)
        ⟨superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1),
          superCoherent_mem_creatOp_pow_domain (β : ℂ)
            (norm_ofReal_lt_one_of_mem_Ioo h0 h1) (2 * n)⟩ =
        creatOp.pow (2 * n)
          ⟨superCoherentVec (((1 - α) / (1 + α) : ℝ) : ℂ)
              (norm_ofReal_lt_one_of_mem_Ioo (beta_of_alpha_mem_Ioo hα0 hα1).1
                (beta_of_alpha_mem_Ioo hα0 hα1).2),
            superCoherent_mem_creatOp_pow_domain _ _ (2 * n)⟩ := by
      congr 1; apply Subtype.ext; dsimp only; congr 1; exact_mod_cast hinv.symm
    rw [hrew]
    refine (Submodule.span_le.mpr ?_) (creatOp_pow_superCoherent_mem_map_gaussPoly (2 * n) hα0 hα1)
    rintro _ ⟨j, _, hmod, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = 2 * q := ⟨j / 2, by omega⟩
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨q, α, hα0, hα1, rfl⟩)

/-- `U ℳ_1 = 𝒩_1` (Section 4.1, line 779). -/
theorem map_subspaceM1_eq_subspaceN1 :
    subspaceM1.map wienerItoU.toLinearMap = subspaceN1 := by
  apply le_antisymm
  · rw [subspaceM1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨f, ⟨n, α, h0, h1, rfl⟩, rfl⟩
    change wienerItoU (gaussPolyLp (2 * n + 1) h0) ∈ subspaceN1
    refine Submodule.span_mono ?_ (wienerItoU_gaussPolyLp_mem_span_creatOp (2 * n + 1) h0 h1)
    rintro v ⟨j, _, hmod, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = 2 * q + 1 := ⟨j / 2, by omega⟩
    exact ⟨q, (1 - α) / (1 + α), (beta_of_alpha_mem_Ioo h0 h1).1,
      (beta_of_alpha_mem_Ioo h0 h1).2, rfl⟩
  · rw [subspaceN1, Submodule.span_le]
    rintro v ⟨n, β, h0, h1, rfl⟩
    obtain ⟨α, hα0, hα1, hinv⟩ := cayley_inv_Ioo h0 h1
    have hrew : creatOp.pow (2 * n + 1)
        ⟨superCoherentVec (β : ℂ) (norm_ofReal_lt_one_of_mem_Ioo h0 h1),
          superCoherent_mem_creatOp_pow_domain (β : ℂ)
            (norm_ofReal_lt_one_of_mem_Ioo h0 h1) (2 * n + 1)⟩ =
        creatOp.pow (2 * n + 1)
          ⟨superCoherentVec (((1 - α) / (1 + α) : ℝ) : ℂ)
              (norm_ofReal_lt_one_of_mem_Ioo (beta_of_alpha_mem_Ioo hα0 hα1).1
                (beta_of_alpha_mem_Ioo hα0 hα1).2),
            superCoherent_mem_creatOp_pow_domain _ _ (2 * n + 1)⟩ := by
      congr 1; apply Subtype.ext; dsimp only; congr 1; exact_mod_cast hinv.symm
    rw [hrew]
    refine (Submodule.span_le.mpr ?_)
      (creatOp_pow_superCoherent_mem_map_gaussPoly (2 * n + 1) hα0 hα1)
    rintro _ ⟨j, _, hmod, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, j = 2 * q + 1 := ⟨j / 2, by omega⟩
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨q, α, hα0, hα1, rfl⟩)

end Lemma41

end Papers.arxiv_2404_12286

end
