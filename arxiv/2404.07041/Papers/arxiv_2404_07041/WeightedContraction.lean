module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Denis Sidorov, "A note on spectral theory of integral-functional Volterra operators",
arXiv:2404.07041, https://arxiv.org/abs/2404.07041. Original paper copyright (c) 2024
Denis Sidorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/
public import Papers.arxiv_2404_07041.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Weighted Bielecki Contraction and Spectral Theorem for Integral-Functional Volterra Operators

This module formalizes the weighted Bielecki contraction argument and main spectral theorem for
`Papers.arxiv_2404_07041.volterraFunctionalCLM` on $C([-T, T], \mathbb{k})$ (`[RCLike 𝕜]`):
* The symmetric exponentially weighted Bielecki norm `Papers.arxiv_2404_07041.symmBieleckiNorm` on
  $[-T, T]$.
* The linear contraction operator `Papers.arxiv_2404_07041.weightedContractionLinear` and its
  contraction bound `Papers.arxiv_2404_07041.symmBieleckiNorm_weightedContractionLinear_le`.
* Existence of asymptotic eigenfunctions $\varphi_n(t) \sim t^n$ as $t \to 0$
  (`Papers.arxiv_2404_07041.exists_eigenvector_asymptotic_volterraFunctionalCLM`), the eigenvalue
  theorem `Papers.arxiv_2404_07041.hasEigenvalue_volterraFunctionalCLM` for
  $\lambda_n = a(0)\alpha^n$, and the constant-coefficient remark
  `Papers.arxiv_2404_07041.hasEigenvalue_volterraFunctionalCLM_of_const`.
* Intended-domain non-vacuity (`Papers.arxiv_2404_07041.main_theorem_nonconst_witness`) and a
  proof-step continuity counterexample
  (`Papers.arxiv_2404_07041.exists_cond1_cond2_discontinuous_quotient`).

## Main declarations

* `Papers.arxiv_2404_07041.symmBieleckiNorm`, `Papers.arxiv_2404_07041.symmBieleckiNorm_def`,
  `symmBieleckiNorm_nonneg`, `symmBieleckiNorm_zero`,
  `Papers.arxiv_2404_07041.symmBieleckiNorm_smul`,
  `Papers.arxiv_2404_07041.exp_neg_mul_norm_le_symmBieleckiNorm`,
  `Papers.arxiv_2404_07041.symmBieleckiNorm_le_sup`.
* `Papers.arxiv_2404_07041.weightedContractionLinear`,
  `Papers.arxiv_2404_07041.weightedContractionLinear_def`,
  `Papers.arxiv_2404_07041.weightedContractionLinear_apply`,
  `Papers.arxiv_2404_07041.symmBieleckiNorm_weightedContractionLinear_le`.
* `Papers.arxiv_2404_07041.exists_eigenvector_asymptotic_volterraFunctionalCLM`,
  `Papers.arxiv_2404_07041.hasEigenvalue_volterraFunctionalCLM`,
  `Papers.arxiv_2404_07041.hasEigenvalue_volterraFunctionalCLM_of_const`,
  `Papers.arxiv_2404_07041.main_theorem_nonconst_witness`,
  `Papers.arxiv_2404_07041.exists_cond1_cond2_discontinuous_quotient`.

## Source correspondence

* `templateArxiv.tex`, lines 112–128 (Conditions 1–2, Theorem, Remark):
  `Papers.arxiv_2404_07041.exists_eigenvector_asymptotic_volterraFunctionalCLM`,
  `Papers.arxiv_2404_07041.hasEigenvalue_volterraFunctionalCLM`,
  `Papers.arxiv_2404_07041.hasEigenvalue_volterraFunctionalCLM_of_const`,
  `Papers.arxiv_2404_07041.main_theorem_nonconst_witness`.
* `templateArxiv.tex`, lines 130–168 (eq. (3)–(5), weighted norm, contraction estimate):
  `Papers.arxiv_2404_07041.symmBieleckiNorm`,
  `Papers.arxiv_2404_07041.weightedContractionLinear`,
  `Papers.arxiv_2404_07041.symmBieleckiNorm_weightedContractionLinear_le`,
  `Papers.arxiv_2404_07041.exists_cond1_cond2_discontinuous_quotient`.
-/

@[expose] public section

open Set Filter intervalIntegral MeasureTheory
open scoped Asymptotics NNReal Pointwise Topology

namespace Papers.arxiv_2404_07041

/-! ### 1. Symmetric Bielecki Norm on `[-T, T]` -/

section SymmBieleckiNorm

/-- The symmetric Bielecki exponentially weighted supremum norm on `[-T, T]`. -/
noncomputable def symmBieleckiNorm {E : Type*} [NormedAddCommGroup E]
    (L T : ℝ) (v : ℝ → E) : ℝ :=
  sSup ((fun t ↦ Real.exp (-L * |t|) * ‖v t‖) '' Icc (-T) T)

/-- Definitional equality for `MeasureTheory.symmBieleckiNorm`. -/
theorem symmBieleckiNorm_def {E : Type*} [NormedAddCommGroup E] (L T : ℝ) (v : ℝ → E) :
    symmBieleckiNorm L T v = sSup ((fun t ↦ Real.exp (-L * |t|) * ‖v t‖) '' Icc (-T) T) := rfl

/-- `MeasureTheory.symmBieleckiNorm` is always nonnegative. -/
theorem symmBieleckiNorm_nonneg {E : Type*} [NormedAddCommGroup E] (L T : ℝ) (v : ℝ → E) :
    0 ≤ symmBieleckiNorm L T v :=
  Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

@[simp, grind =]
theorem symmBieleckiNorm_zero {E : Type*} [NormedAddCommGroup E] (L T : ℝ) :
    symmBieleckiNorm L T (0 : ℝ → E) = 0 := by
  refine le_antisymm ?_ (symmBieleckiNorm_nonneg L T 0)
  by_cases hne : (Icc (-T) T).Nonempty
  · exact csSup_le (hne.image _) (by rintro _ ⟨t, _, rfl⟩; simp)
  · simp [symmBieleckiNorm, not_nonempty_iff_eq_empty.mp hne]

@[simp, grind =]
theorem symmBieleckiNorm_smul {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] (L T : ℝ) (c : 𝕜) (v : ℝ → E) :
    symmBieleckiNorm L T (c • v) = ‖c‖ * symmBieleckiNorm L T v := by
  have himg : ((fun t ↦ Real.exp (-L * |t|) * ‖(c • v) t‖) '' Icc (-T) T) =
      ‖c‖ • ((fun t ↦ Real.exp (-L * |t|) * ‖v t‖) '' Icc (-T) T) := by
    ext y; simp only [Set.mem_image, Pi.smul_apply, norm_smul, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨Real.exp (-L * |t|) * ‖v t‖, ⟨t, ht, rfl⟩, by linarith⟩,
      fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ ⟨t, ht, by linarith⟩⟩
  rw [symmBieleckiNorm, himg, Real.sSup_smul_of_nonneg (norm_nonneg c), smul_eq_mul,
    symmBieleckiNorm]

/-- Pointwise weighted norm bound by `MeasureTheory.symmBieleckiNorm` on `[-T, T]`. -/
theorem exp_neg_mul_norm_le_symmBieleckiNorm {E : Type*} [NormedAddCommGroup E] {L T : ℝ}
    {v : ℝ → E} (hv : ContinuousOn v (Icc (-T) T)) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    Real.exp (-L * |t|) * ‖v t‖ ≤ symmBieleckiNorm L T v :=
  le_csSup (isCompact_Icc.bddAbove_image
    ((Continuous.continuousOn (by fun_prop)).mul hv.norm)) ⟨t, ht, rfl⟩

/-- For `0 ≤ L`, `MeasureTheory.symmBieleckiNorm L T v` is bounded by the unweighted sup norm. -/
theorem symmBieleckiNorm_le_sup {E : Type*} [NormedAddCommGroup E] {L T : ℝ} (hL : 0 ≤ L)
    {v : ℝ → E} (hv : ContinuousOn v (Icc (-T) T)) :
    symmBieleckiNorm L T v ≤ sSup ((fun t ↦ ‖v t‖) '' Icc (-T) T) := by
  by_cases hne : (Icc (-T) T).Nonempty
  · refine csSup_le (hne.image _) ?_; rintro _ ⟨t, ht, rfl⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL) (abs_nonneg t)))).trans
      (le_csSup (isCompact_Icc.bddAbove_image hv.norm) ⟨t, ht, rfl⟩)
  · simp [symmBieleckiNorm, not_nonempty_iff_eq_empty.mp hne]

end SymmBieleckiNorm

/-! ### 2. Weighted Contraction Linear Part and Estimate -/

section WeightedContractionLinear

private lemma mul_mem_Icc_neg_self' {T α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (ht : t ∈ Icc (-T) T) : α * t ∈ Icc (-T) T :=
  abs_le.mp (by rw [abs_mul, abs_of_nonneg hα0]; exact
    (mul_le_of_le_one_left (abs_nonneg t) hα1).trans (abs_le.mpr ht))

private lemma abs_le_of_mem_uIcc_zero {s t : ℝ} (hs : s ∈ uIcc 0 t) : |s| ≤ |t| := by
  rcases le_total 0 t with ht0 | ht0
  · rw [uIcc_of_le ht0] at hs; rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]; exact hs.2
  · rw [uIcc_of_ge ht0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; exact neg_le_neg hs.1

private lemma abs_integral_exp_mul_abs {L : ℝ} (hL : 0 < L) (t : ℝ) :
    |∫ s in (0 : ℝ)..t, Real.exp (L * |s|)| = (Real.exp (L * |t|) - 1) / L := by
  have hpos : ∀ r : ℝ, 0 ≤ r → (∫ s in (0 : ℝ)..r, Real.exp (L * s)) =
      (Real.exp (L * r) - 1) / L := fun r _ ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.exp (L * x) / L) (Real.exp (L * s)) s := fun s ↦ by
      have h2 := ((Real.hasDerivAt_exp (L * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul L)).div_const L
      rwa [mul_comm (Real.exp (L * s)) L, mul_div_cancel_left₀ _ hL.ne'] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (L * s)).intervalIntegrable _ _)]
    simp [sub_div]
  rcases le_total 0 t with ht | ht
  · rw [intervalIntegral.integral_congr fun s hs ↦ by rw [abs_of_nonneg (uIcc_of_le ht ▸ hs).1],
      hpos t ht, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL.le ht)))
        hL.le), abs_of_nonneg ht]
  · have hcomp := intervalIntegral.integral_comp_neg (a := t) (b := (0 : ℝ))
      (fun s ↦ Real.exp (L * s))
    simp only [neg_zero] at hcomp
    have hcongr : (∫ s in (0 : ℝ)..t, Real.exp (L * |s|)) =
        -∫ s in (0 : ℝ)..(-t), Real.exp (L * s) := by
      rw [intervalIntegral.integral_congr fun s hs ↦ by rw [abs_of_nonpos (uIcc_of_ge ht ▸ hs).2],
        ← hcomp, intervalIntegral.integral_symm 0 t, neg_neg]
    rw [hcongr, hpos (-t) (neg_nonneg.mpr ht), abs_neg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr
      (Real.one_le_exp (mul_nonneg hL.le (neg_nonneg.mpr ht)))) hL.le), abs_of_nonpos ht]

private lemma exp_neg_mul_abs_integral_exp {L : ℝ} (hL : 0 < L) (t : ℝ) :
    Real.exp (-L * |t|) * |∫ s in (0 : ℝ)..t, Real.exp (L * |s|)| =
      (1 - Real.exp (-L * |t|)) / L := by
  rw [abs_integral_exp_mul_abs hL t, show Real.exp (-L * |t|) * ((Real.exp (L * |t|) - 1) / L) =
      (Real.exp (-L * |t|) * Real.exp (L * |t|) - Real.exp (-L * |t|)) / L by ring,
    ← Real.exp_add, show -L * |t| + L * |t| = 0 by ring, Real.exp_zero]

private lemma norm_integral_le_exp_bound {𝕜 : Type*} [RCLike 𝕜]
    {f : ℝ → 𝕜} {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) {t : ℝ}
    (hf : ∀ s ∈ uIoc 0 t, ‖f s‖ ≤ B * Real.exp (L * |s|)) :
    Real.exp (-L * |t|) * ‖∫ s in (0 : ℝ)..t, f s‖ ≤ B * ((1 - Real.exp (-L * |t|)) / L) := by
  have hint : ‖∫ s in (0 : ℝ)..t, f s‖ ≤ B * |∫ s in (0 : ℝ)..t, Real.exp (L * |s|)| :=
    (intervalIntegral.norm_integral_le_abs_of_norm_le
      (ae_restrict_of_forall_mem measurableSet_uIoc hf)
      ((by fun_prop : Continuous fun s : ℝ ↦ B * Real.exp (L * |s|)).intervalIntegrable
        0 t)).trans_eq (by rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hB])
  calc Real.exp (-L * |t|) * ‖∫ s in (0 : ℝ)..t, f s‖
      ≤ Real.exp (-L * |t|) * (B * |∫ s in (0 : ℝ)..t, Real.exp (L * |s|)|) := by gcongr
    _ = B * ((1 - Real.exp (-L * |t|)) / L) := by
        rw [← exp_neg_mul_abs_integral_exp hL t]; ring

private lemma exp_convex_bound {L α u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Real.exp (-L * (1 - α) * u) + (1 - α) * (1 - Real.exp (-L * u)) ≤ 1 := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-L * u)) hα0
    (sub_nonneg.mpr hα1) (add_sub_cancel α 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [show -L * (1 - α) * u = (1 - α) * (-L * u) by ring]
  linarith

/-- Linear part of the weighted fixed-point operator for the eigenvalue equation at `a 0 * α ^ n`,
using the scaling factor `α ^ ε` and symmetric absolute-value scaling on `[-T, T]`. -/
noncomputable def weightedContractionLinear {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α ε : ℝ) (n : ℕ) (v : ℝ → 𝕜) (t : ℝ) : 𝕜 :=
  (a t / a 0) * ((α ^ ε : ℝ) : 𝕜) * v (α * t) + (a 0 * (α : 𝕜) ^ n)⁻¹ *
    ∫ s in (0 : ℝ)..t, K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s

/-- Function-level definitional equality for `MeasureTheory.weightedContractionLinear`. -/
theorem weightedContractionLinear_def {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α ε : ℝ) (n : ℕ) (v : ℝ → 𝕜) :
    weightedContractionLinear K a α ε n v = fun t ↦ (a t / a 0) * ((α ^ ε : ℝ) : 𝕜) * v (α * t) +
      (a 0 * (α : 𝕜) ^ n)⁻¹ * ∫ s in (0 : ℝ)..t,
        K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s := rfl

@[simp, grind =]
theorem weightedContractionLinear_apply {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α ε : ℝ) (n : ℕ) (v : ℝ → 𝕜) (t : ℝ) :
    weightedContractionLinear K a α ε n v t = (a t / a 0) * ((α ^ ε : ℝ) : 𝕜) * v (α * t) +
      (a 0 * (α : 𝕜) ^ n)⁻¹ * ∫ s in (0 : ℝ)..t,
        K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s := rfl

/-- Contraction bound for `MeasureTheory.weightedContractionLinear` in `symmBieleckiNorm`. -/
theorem symmBieleckiNorm_weightedContractionLinear_le {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α ε T q M_K L : ℝ} {n : ℕ}
    (hT : 0 < T) (ha0 : a 0 ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε)
    (hcond2 : ∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖)
    (hKM : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ‖K t s‖ ≤ M_K)
    {v : ℝ → 𝕜} (hv : ContinuousOn v (Icc (-T) T))
    (hL : M_K / (‖a 0‖ * α ^ n * q * (1 - α)) ≤ L) :
    symmBieleckiNorm L T (weightedContractionLinear K a α ε n v) ≤ q * symmBieleckiNorm L T v := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0
  have hαε_pos : 0 < α ^ ε := Real.rpow_pos_of_pos hα0 ε
  have hq0 : 0 < q := pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos ha0_pos hαε_pos) (hcond2 0 h0)) ha0_pos.le
  have hMK0 : 0 ≤ M_K := (norm_nonneg (K 0 0)).trans (hKM 0 h0 0 h0)
  have hden_pos : 0 < ‖a 0‖ * α ^ n * q * (1 - α) :=
    mul_pos (mul_pos (mul_pos ha0_pos (pow_pos hα0 n)) hq0) (sub_pos.mpr hα1)
  have hL0 : 0 ≤ L := (div_nonneg hMK0 hden_pos.le).trans hL
  set C := symmBieleckiNorm L T v; have hC0 : 0 ≤ C := symmBieleckiNorm_nonneg L T v
  refine csSup_le ⟨_, ⟨0, h0, rfl⟩⟩ ?_; rintro _ ⟨t, ht, rfl⟩
  dsimp only; rw [weightedContractionLinear_apply]
  have hv_bd : ∀ s ∈ Icc (-T) T, ‖v s‖ ≤ C * Real.exp (L * |s|) := fun s hs ↦ by
    have h2 := mul_le_mul_of_nonneg_left
      (exp_neg_mul_norm_le_symmBieleckiNorm (L := L) hv hs) (Real.exp_pos (L * |s|)).le
    rwa [← mul_assoc, ← Real.exp_add, show L * |s| + -L * |s| = 0 by ring, Real.exp_zero, one_mul,
      mul_comm (Real.exp (L * |s|)) C] at h2
  have hterm1 : Real.exp (-L * |t|) * ‖(a t / a 0) * ((α ^ ε : ℝ) : 𝕜) * v (α * t)‖ ≤
      q * Real.exp (-L * (1 - α) * |t|) * C := by
    have hcoeff : ‖a t / a 0‖ * |α ^ ε| ≤ q := by
      rw [norm_div, abs_of_pos hαε_pos, div_mul_eq_mul_div, div_le_iff₀ ha0_pos]; exact hcond2 t ht
    have hαt_norm := exp_neg_mul_norm_le_symmBieleckiNorm (L := L) hv
      (mul_mem_Icc_neg_self' hα0.le hα1.le ht)
    have hexp_split : Real.exp (-L * |t|) =
        Real.exp (-L * (1 - α) * |t|) * Real.exp (-L * |α * t|) := by
      rw [← Real.exp_add, abs_mul, abs_of_pos hα0]; congr 1; ring
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, hexp_split]
    calc Real.exp (-L * (1 - α) * |t|) * Real.exp (-L * |α * t|) *
          (‖a t / a 0‖ * |α ^ ε| * ‖v (α * t)‖)
        = (‖a t / a 0‖ * |α ^ ε|) * Real.exp (-L * (1 - α) * |t|) *
            (Real.exp (-L * |α * t|) * ‖v (α * t)‖) := by ring
      _ ≤ q * Real.exp (-L * (1 - α) * |t|) * C := by gcongr
  have hterm2 : Real.exp (-L * |t|) * ‖(a 0 * (α : 𝕜) ^ n)⁻¹ * ∫ s in (0 : ℝ)..t,
        K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s‖ ≤
      q * (1 - α) * (1 - Real.exp (-L * |t|)) * C := by
    by_cases hMKz : M_K = 0
    · have hint0 : ‖∫ s in (0 : ℝ)..t,
          K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s‖ ≤ 0 :=
        (intervalIntegral.norm_integral_le_abs_of_norm_le
          (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
            simp [norm_le_zero_iff.mp (hMKz ▸ hKM t ht s (uIcc_subset_Icc h0 ht
              (uIoc_subset_uIcc hs)))])
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume 0 t)).trans_eq
          (by simp)
      have h0le : 0 ≤ q * (1 - α) * (1 - Real.exp (-L * |t|)) * C := mul_nonneg (mul_nonneg
        (mul_nonneg hq0.le (sub_nonneg.mpr hα1.le)) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL0) (abs_nonneg t))))) hC0
      rw [norm_mul]; exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hint0)).trans h0le
    · have hL_pos : 0 < L :=
        lt_of_lt_of_le (div_pos (lt_of_le_of_ne hMK0 (Ne.symm hMKz)) hden_pos) hL
      have hf_bd : ∀ s ∈ uIoc 0 t, ‖K t s * ((s / t : ℝ) : 𝕜) ^ n *
          (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s‖ ≤ (M_K * C) * Real.exp (L * |s|) := fun s hs ↦ by
        have hs_uicc := uIoc_subset_uIcc hs; have hs_mem := uIcc_subset_Icc h0 ht hs_uicc
        have hdiv_le : |s| / |t| ≤ 1 := (div_le_one (abs_pos.mpr
          (by rintro rfl; simp at hs))).mpr (abs_le_of_mem_uIcc_zero hs_uicc)
        have hpow_le : |s / t| ^ n ≤ 1 := by
          rw [abs_div]; exact pow_le_one₀ (div_nonneg (abs_nonneg s) (abs_nonneg t)) hdiv_le
        have hrpow_le : |(|s| / |t|) ^ ε| ≤ 1 := by
          rw [abs_of_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg s) (abs_nonneg t)) ε)]
          exact Real.rpow_le_one (div_nonneg (abs_nonneg s) (abs_nonneg t)) hdiv_le hε0.le
        rw [norm_mul, norm_mul, norm_mul, norm_pow, RCLike.norm_ofReal, RCLike.norm_ofReal]
        calc ‖K t s‖ * |s / t| ^ n * |(|s| / |t|) ^ ε| * ‖v s‖
            ≤ M_K * 1 * 1 * (C * Real.exp (L * |s|)) := by
              gcongr; exacts [hKM t ht s hs_mem, hv_bd s hs_mem]
          _ = (M_K * C) * Real.exp (L * |s|) := by ring
      have hint_exp := norm_integral_le_exp_bound hL_pos (mul_nonneg hMK0 hC0) hf_bd
      have hcoeff_le : M_K / (‖a 0‖ * α ^ n * L) ≤ q * (1 - α) := by
        rw [div_le_iff₀ (mul_pos (mul_pos ha0_pos (pow_pos hα0 n)) hL_pos)]
        have h1 := mul_le_mul_of_nonneg_right hL hden_pos.le
        rw [div_mul_cancel₀ _ hden_pos.ne'] at h1; linarith
      have hexp_nonneg : 0 ≤ 1 - Real.exp (-L * |t|) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL0) (abs_nonneg t)))
      rw [norm_mul, norm_inv, norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_pos hα0]
      calc Real.exp (-L * |t|) * ((‖a 0‖ * α ^ n)⁻¹ * ‖∫ s in (0 : ℝ)..t,
              K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s‖)
          = (‖a 0‖ * α ^ n)⁻¹ * (Real.exp (-L * |t|) * ‖∫ s in (0 : ℝ)..t,
              K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s‖) := by ring
        _ ≤ (‖a 0‖ * α ^ n)⁻¹ * (M_K * C * ((1 - Real.exp (-L * |t|)) / L)) :=
            mul_le_mul_of_nonneg_left hint_exp
              (inv_nonneg.mpr (mul_nonneg ha0_pos.le (pow_nonneg hα0.le n)))
        _ = (M_K / (‖a 0‖ * α ^ n * L)) * (1 - Real.exp (-L * |t|)) * C := by ring
        _ ≤ (q * (1 - α)) * (1 - Real.exp (-L * |t|)) * C := by gcongr
  calc Real.exp (-L * |t|) * ‖(a t / a 0) * ((α ^ ε : ℝ) : 𝕜) * v (α * t) + (a 0 * (α : 𝕜) ^ n)⁻¹ *
          ∫ s in (0 : ℝ)..t, K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s‖
      ≤ Real.exp (-L * |t|) * ‖(a t / a 0) * ((α ^ ε : ℝ) : 𝕜) * v (α * t)‖ +
          Real.exp (-L * |t|) * ‖(a 0 * (α : 𝕜) ^ n)⁻¹ * ∫ s in (0 : ℝ)..t,
            K t s * ((s / t : ℝ) : 𝕜) ^ n * (((|s| / |t|) ^ ε : ℝ) : 𝕜) * v s‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
    _ ≤ q * Real.exp (-L * (1 - α) * |t|) * C +
          q * (1 - α) * (1 - Real.exp (-L * |t|)) * C := add_le_add hterm1 hterm2
    _ = q * C * (Real.exp (-L * (1 - α) * |t|) + (1 - α) * (1 - Real.exp (-L * |t|))) := by ring
    _ ≤ q * C * 1 := by gcongr; exact exp_convex_bound hα0.le hα1.le
    _ = q * C := mul_one _

end WeightedContractionLinear

/-! ### 3. Main Spectral Theorem and Constant-Coefficient Remark -/

section MainSpectralTheorem

private abbrev PuncturedSymmIcc (T : ℝ) : Type := {t : Icc (-T) T // (t : ℝ) ≠ 0}

private noncomputable def bcfExt {𝕜 : Type*} [RCLike 𝕜] (T L : ℝ)
    (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) (s : ℝ) : 𝕜 :=
  if hs : s ∈ Icc (-T) T ∧ s ≠ 0 then ((Real.exp (L * |s|) : ℝ) : 𝕜) * w ⟨⟨s, hs.1⟩, hs.2⟩ else 0

private lemma bcfExt_sub {𝕜 : Type*} [RCLike 𝕜] (T L : ℝ)
    (w₁ w₂ : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) (s : ℝ) :
    bcfExt T L w₁ s - bcfExt T L w₂ s = bcfExt T L (w₁ - w₂) s := by
  dsimp only [bcfExt]; split_ifs with hs <;> simp [mul_sub]

private lemma norm_bcfExt_le {𝕜 : Type*} [RCLike 𝕜] (T L : ℝ)
    (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) (s : ℝ) :
    ‖bcfExt T L w s‖ ≤ Real.exp (L * |s|) * ‖w‖ := by
  dsimp only [bcfExt]; split_ifs with hs
  · rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (Real.exp_pos _).le
  · rw [norm_zero]; exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

private noncomputable def bcfPerturb {𝕜 : Type*} [RCLike 𝕜] (T L ε : ℝ) (n : ℕ)
    (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) (s : ℝ) : 𝕜 :=
  ((s : 𝕜) ^ n * ((|s| ^ ε : ℝ) : 𝕜)) * bcfExt T L w s

private lemma bcfPerturb_zero {𝕜 : Type*} [RCLike 𝕜] (T L ε : ℝ) (hε0 : 0 < ε) (n : ℕ)
    (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) : bcfPerturb T L ε n w 0 = 0 := by
  simp [bcfPerturb, bcfExt, Real.zero_rpow hε0.ne']

private lemma continuousOn_bcfPerturb {𝕜 : Type*} [RCLike 𝕜] {T L ε : ℝ} (hε0 : 0 < ε)
    (n : ℕ) (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) :
    ContinuousOn (bcfPerturb T L ε n w) (Icc (-T) T) := by
  intro s₀ hs₀; rcases eq_or_ne s₀ 0 with rfl | hs₀_ne
  · rw [ContinuousWithinAt, bcfPerturb_zero T L ε hε0 n w, Metric.tendsto_nhds]; intro δ hδ
    have hlim : Tendsto (fun s : ℝ ↦ (|s| ^ n * |s| ^ ε) * (Real.exp (L * |s|) * ‖w‖))
        (𝓝[Icc (-T) T] 0) (𝓝 0) :=
      (((Continuous.tendsto (by fun_prop) 0).mul
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hε0.le).tendsto 0)).mul
        ((Continuous.tendsto (by fun_prop) 0).mul tendsto_const_nhds)).mono_left
        nhdsWithin_le_nhds |>.trans_eq (congrArg 𝓝 (by simp [Real.zero_rpow hε0.ne']))
    filter_upwards [hlim (gt_mem_nhds hδ)] with s hs_lt
    rw [dist_zero_right]; simp only [bcfPerturb, norm_mul, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) ε)]
    exact (mul_le_mul_of_nonneg_left (norm_bcfExt_le T L w s) (by positivity)).trans_lt
      (by simpa [mul_assoc] using hs_lt)
  · rw [← continuousWithinAt_inter' (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hs₀_ne))]
    let g : {s : ℝ // s ∈ Icc (-T) T ∩ {s | s ≠ 0}} → 𝕜 := fun s ↦
      (((s : ℝ) : 𝕜) ^ n * ((|(s : ℝ)| ^ ε : ℝ) : 𝕜) * (Real.exp (L * |(s : ℝ)|) : 𝕜)) *
        w ⟨⟨s.1, s.2.1⟩, s.2.2⟩
    have hcoe : Continuous fun s : {s : ℝ // s ∈ Icc (-T) T ∩ {s | s ≠ 0}} ↦ (s : ℝ) :=
      continuous_subtype_val
    have hg : Continuous g :=
      (((RCLike.continuous_ofReal.comp hcoe).pow n |>.mul (RCLike.continuous_ofReal.comp
        ((continuous_abs.comp hcoe).rpow_const fun _ ↦ Or.inr hε0.le))).mul
        (RCLike.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_abs.comp hcoe))))).mul
        (w.continuous.comp ((hcoe.subtype_mk _).subtype_mk _))
    refine (continuousOn_iff_continuous_domRestrict.mpr <| hg.congr fun s ↦ ?_) _ ⟨hs₀, hs₀_ne⟩
    have hs1 : (s : ℝ) ∈ Icc (-T) T := s.2.1; have hs2 : (s : ℝ) ≠ 0 := s.2.2
    simp [g, bcfPerturb, bcfExt, hs1, hs2, mul_assoc]

private noncomputable def scalePunctured {T α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (t : PuncturedSymmIcc T) : PuncturedSymmIcc T :=
  ⟨⟨α * (t : ℝ), mul_mem_Icc_neg_self' hα0.le hα1.le t.1.2⟩, mul_ne_zero hα0.ne' t.2⟩

private noncomputable def bcfMapInhom {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α ε L : ℝ) (n : ℕ) {T : ℝ} (t : PuncturedSymmIcc T) : 𝕜 :=
  ((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) * ((a (t : ℝ) - a 0) / a 0 / ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)) +
    ((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) *
      (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜))⁻¹ *
      (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * ((s : ℝ) : 𝕜) ^ n)

private noncomputable def bcfMapLin {𝕜 : Type*} [RCLike 𝕜]
    (K : ℝ → ℝ → 𝕜) (a : ℝ → 𝕜) (α T ε L : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ)
    (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) (t : PuncturedSymmIcc T) : 𝕜 :=
  ((Real.exp (-L * (1 - α) * |(t : ℝ)|) : ℝ) : 𝕜) * (a (t : ℝ) / a 0) * ((α ^ ε : ℝ) : 𝕜) *
      w (scalePunctured hα0 hα1 t) + ((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) *
    (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜))⁻¹ *
      (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * bcfPerturb T L ε n w s)

private lemma continuous_bcfMapFun {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α T ε L : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : a 0 ≠ 0) (hε0 : 0 < ε) (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T)) (n : ℕ)
    (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) :
    Continuous (fun t ↦ bcfMapInhom K a α ε L n t + bcfMapLin K a α T ε L hα0 hα1 n w t) := by
  have hcoe : Continuous fun t : PuncturedSymmIcc T ↦ (t : ℝ) :=
    continuous_subtype_val.comp continuous_subtype_val
  have ha_cont := ha.comp_continuous hcoe fun t ↦ t.1.2
  have hrpow_ne : ∀ t : PuncturedSymmIcc T, ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) ≠ 0 :=
    fun t ↦ RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr t.2) ε).ne'
  have hrpow_cont : Continuous fun t : PuncturedSymmIcc T ↦ ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp ((continuous_abs.comp hcoe).rpow_const fun _ ↦ Or.inr hε0.le)
  have hexp1 : Continuous fun t : PuncturedSymmIcc T ↦ ((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_abs.comp hcoe)))
  have hexp2 : Continuous fun t : PuncturedSymmIcc T ↦
      ((Real.exp (-L * (1 - α) * |(t : ℝ)|) : ℝ) : 𝕜) := RCLike.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp hcoe)))
  have hden_ne : ∀ t : PuncturedSymmIcc T,
      a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) ≠ 0 := fun t ↦
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero n (RCLike.ofReal_ne_zero.mpr hα0.ne')))
      (pow_ne_zero n (RCLike.ofReal_ne_zero.mpr t.2))) (hrpow_ne t)
  have hden_cont : Continuous fun t : PuncturedSymmIcc T ↦
      a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) :=
    (continuous_const.mul ((RCLike.continuous_ofReal.comp hcoe).pow n)).mul hrpow_cont
  have hint1 := (continuousOn_volterraIntegral_symm hT.le hK (by fun_prop : ContinuousOn
    (fun s : ℝ ↦ ((s : ℝ) : 𝕜) ^ n) (Icc (-T) T))).comp_continuous hcoe fun t ↦ t.1.2
  have hint2 : Continuous fun t : PuncturedSymmIcc T ↦
      ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * bcfPerturb T L ε n w s :=
    (continuousOn_volterraIntegral_symm hT.le hK
      (continuousOn_bcfPerturb hε0 n w)).comp_continuous hcoe fun t ↦ t.1.2
  exact ((hexp1.mul (((ha_cont.sub continuous_const).div_const _).div hrpow_cont hrpow_ne)).add
    ((hexp1.mul (hden_cont.inv₀ hden_ne)).mul hint1)).add
    ((((hexp2.mul (ha_cont.div_const _)).mul continuous_const).mul
      (w.continuous.comp (((continuous_const.mul hcoe).subtype_mk _).subtype_mk _))).add
    ((hexp1.mul (hden_cont.inv₀ hden_ne)).mul hint2))

private lemma norm_exp_inv_coeff {𝕜 : Type*} [RCLike 𝕜] (c0 : 𝕜) {α t ε L : ℝ}
    (hα0 : 0 < α) (ht_ne : t ≠ 0) (n : ℕ) :
    ‖((Real.exp (-L * |t|) : ℝ) : 𝕜) *
        (c0 * (α : 𝕜) ^ n * (t : 𝕜) ^ n * ((|t| ^ ε : ℝ) : 𝕜))⁻¹‖ =
      Real.exp (-L * |t|) * (‖c0‖ * α ^ n * |t| ^ n * |t| ^ ε)⁻¹ := by
  have hteps_pos : 0 < |t| ^ ε := Real.rpow_pos_of_pos (abs_pos.mpr ht_ne) ε
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), norm_inv, norm_mul, norm_mul,
    norm_mul, norm_pow, norm_pow, RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos hα0, abs_of_pos hteps_pos]

private lemma norm_bcfMapLin_le {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α T ε q M_K L : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : a 0 ≠ 0) (hε0 : 0 < ε) (hL : 0 < L)
    (hKM : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ‖K t s‖ ≤ M_K)
    (hcond2 : ∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖)
    (n : ℕ) (w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) (t : PuncturedSymmIcc T) :
    ‖bcfMapLin K a α T ε L hα0 hα1 n w t‖ ≤ (q + M_K / (‖a 0‖ * α ^ n * L)) * ‖w‖ := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0; have hαε_pos := Real.rpow_pos_of_pos hα0 ε
  have hq0 : 0 ≤ q :=
    nonneg_of_mul_nonneg_left ((mul_nonneg ha0_pos.le hαε_pos.le).trans (hcond2 0 h0)) ha0_pos
  have hexp1_le : Real.exp (-L * (1 - α) * |(t : ℝ)|) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le)
      (sub_nonneg.mpr hα1.le)) (abs_nonneg _))
  have hterm1 : ‖((Real.exp (-L * (1 - α) * |(t : ℝ)|) : ℝ) : 𝕜) * (a (t : ℝ) / a 0) *
      ((α ^ ε : ℝ) : 𝕜) * w (scalePunctured hα0 hα1 t)‖ ≤ q * ‖w‖ := by
    have hcoeff : ‖a (t : ℝ) / a 0‖ * |α ^ ε| ≤ q := by
      rw [norm_div, abs_of_pos hαε_pos, div_mul_eq_mul_div, div_le_iff₀ ha0_pos]
      exact hcond2 _ t.1.2
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos (Real.exp_pos _)]
    linarith [mul_le_mul (mul_le_mul hexp1_le hcoeff (mul_nonneg (norm_nonneg _) (abs_nonneg _))
      zero_le_one) (w.norm_coe_le_norm (scalePunctured hα0 hα1 t)) (norm_nonneg _)
      (mul_nonneg zero_le_one hq0)]
  have hterm2 : ‖((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) *
        (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜))⁻¹ *
        (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * bcfPerturb T L ε n w s)‖ ≤
      (M_K / (‖a 0‖ * α ^ n * L)) * ‖w‖ := by
    have htabs_pos : 0 < |(t : ℝ)| := abs_pos.mpr t.2
    have hteps_pos := Real.rpow_pos_of_pos htabs_pos ε
    have hMK0 : 0 ≤ M_K := (norm_nonneg (K 0 0)).trans (hKM 0 h0 0 h0)
    have hf_bd : ∀ s ∈ uIoc 0 (t : ℝ), ‖K (t : ℝ) s * bcfPerturb T L ε n w s‖ ≤
        (M_K * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε * ‖w‖) * Real.exp (L * |s|) := fun s hs ↦ by
      have hs_uicc := uIoc_subset_uIcc hs; have hst_abs := abs_le_of_mem_uIcc_zero hs_uicc
      have hpow_le := pow_le_pow_left₀ (abs_nonneg s) hst_abs n
      have hrpow_le := Real.rpow_le_rpow (abs_nonneg s) hst_abs hε0.le
      dsimp only [bcfPerturb]; rw [norm_mul, norm_mul, norm_mul, norm_pow, RCLike.norm_ofReal,
        RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) ε)]
      calc ‖K (t : ℝ) s‖ * (|s| ^ n * |s| ^ ε * ‖bcfExt T L w s‖)
          ≤ M_K * (|(t : ℝ)| ^ n * |(t : ℝ)| ^ ε * (Real.exp (L * |s|) * ‖w‖)) := by
            gcongr
            · exact hKM _ t.1.2 _ (uIcc_subset_Icc h0 t.1.2 hs_uicc)
            · exact norm_bcfExt_le T L w s
        _ = (M_K * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε * ‖w‖) * Real.exp (L * |s|) := by ring
    have hint_exp := norm_integral_le_exp_bound hL (by positivity :
        0 ≤ M_K * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε * ‖w‖) hf_bd
    have hdiv_le : (1 - Real.exp (-L * |(t : ℝ)|)) / L ≤ 1 / L :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-L * |(t : ℝ)|)]) hL.le
    rw [norm_mul, norm_exp_inv_coeff (a 0) hα0 t.2 n]
    calc Real.exp (-L * |(t : ℝ)|) * (‖a 0‖ * α ^ n * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε)⁻¹ *
          ‖∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * bcfPerturb T L ε n w s‖
        = (‖a 0‖ * α ^ n * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε)⁻¹ * (Real.exp (-L * |(t : ℝ)|) *
            ‖∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * bcfPerturb T L ε n w s‖) := by ring
      _ ≤ (‖a 0‖ * α ^ n * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε)⁻¹ * ((M_K * |(t : ℝ)| ^ n *
            |(t : ℝ)| ^ ε * ‖w‖) * ((1 - Real.exp (-L * |(t : ℝ)|)) / L)) :=
          mul_le_mul_of_nonneg_left hint_exp
            (inv_nonneg.mpr (by positivity : 0 ≤ ‖a 0‖ * α ^ n * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε))
      _ ≤ (‖a 0‖ * α ^ n * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε)⁻¹ *
            ((M_K * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε * ‖w‖) * (1 / L)) := by gcongr
      _ = (M_K / (‖a 0‖ * α ^ n * L)) * ‖w‖ := by
          field_simp [(pow_pos htabs_pos n).ne', hteps_pos.ne']
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

private lemma norm_bcfMapInhom_le {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {l : ℝ → ℝ} {α T ε M_K M_l L : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (ha0 : a 0 ≠ 0) (hε1 : ε < 1) (hL : 0 < L)
    (hKM : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ‖K t s‖ ≤ M_K)
    (hlM : ∀ t ∈ Icc (-T) T, l t ≤ M_l) (hcond1 : ∀ t ∈ Icc (-T) T, ‖a t - a 0‖ ≤ l t * |t| ^ ε)
    (n : ℕ) (t : PuncturedSymmIcc T) :
    ‖bcfMapInhom K a α ε L n t‖ ≤
      M_l / ‖a 0‖ + (M_K / (‖a 0‖ * α ^ n * (n + 1 : ℝ))) * T ^ (1 - ε) := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0
  have htabs_pos : 0 < |(t : ℝ)| := abs_pos.mpr t.2
  have hteps_pos := Real.rpow_pos_of_pos htabs_pos ε
  have hexp_le : Real.exp (-L * |(t : ℝ)|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) (abs_nonneg _))
  have hc1 : ‖((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) *
      ((a (t : ℝ) - a 0) / a 0 / ((|(t : ℝ)| ^ ε : ℝ) : 𝕜))‖ ≤ M_l / ‖a 0‖ := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (Real.exp_pos _), norm_div, norm_div,
      RCLike.norm_ofReal, abs_of_pos hteps_pos]
    have hq_le : ‖a (t : ℝ) - a 0‖ / ‖a 0‖ / |(t : ℝ)| ^ ε ≤ M_l / ‖a 0‖ := by
      rw [div_le_iff₀ hteps_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha0_pos]
      exact (hcond1 (t : ℝ) t.1.2).trans (mul_le_mul_of_nonneg_right (hlM _ t.1.2) hteps_pos.le)
    exact (mul_le_mul hexp_le hq_le (div_nonneg (div_nonneg (norm_nonneg _) ha0_pos.le)
      hteps_pos.le) zero_le_one).trans_eq (one_mul _)
  have hc2 : ‖((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) *
        (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜))⁻¹ *
        (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * ((s : ℝ) : 𝕜) ^ n)‖ ≤
      (M_K / (‖a 0‖ * α ^ n * (n + 1 : ℝ))) * T ^ (1 - ε) := by
    have hMK0 : 0 ≤ M_K := (norm_nonneg (K 0 0)).trans (hKM 0 h0 0 h0)
    have hint_le : ‖∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * ((s : ℝ) : 𝕜) ^ n‖ ≤
        M_K * (|(t : ℝ)| ^ (n + 1) / (n + 1 : ℝ)) :=
      (intervalIntegral.norm_integral_le_abs_of_norm_le
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [norm_mul, norm_pow, RCLike.norm_ofReal, sub_zero]
          exact mul_le_mul (hKM _ t.1.2 _ (uIcc_subset_Icc h0 t.1.2 (uIoc_subset_uIcc hs)))
            le_rfl (pow_nonneg (abs_nonneg s) n) hMK0)
        ((by fun_prop : Continuous fun s : ℝ ↦ M_K * |s - 0| ^ n).intervalIntegrable 0
          (t : ℝ))).trans_eq (by
        rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hMK0,
          intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc, sub_zero,
          abs_of_nonneg (div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity))])
    have htabs_eq : |(t : ℝ)| / |(t : ℝ)| ^ ε = |(t : ℝ)| ^ (1 - ε) := by
      rw [show (1 : ℝ) - ε = 1 + -ε by ring, Real.rpow_add htabs_pos, Real.rpow_one,
        Real.rpow_neg htabs_pos.le, div_eq_mul_inv]
    have hpow_le_T := Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr t.1.2) (sub_pos.mpr hε1).le
    rw [norm_mul, norm_exp_inv_coeff (a 0) hα0 t.2 n]
    calc Real.exp (-L * |(t : ℝ)|) * (‖a 0‖ * α ^ n * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε)⁻¹ *
          ‖∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * ((s : ℝ) : 𝕜) ^ n‖
        ≤ 1 * (‖a 0‖ * α ^ n * |(t : ℝ)| ^ n * |(t : ℝ)| ^ ε)⁻¹ *
            (M_K * (|(t : ℝ)| ^ (n + 1) / (n + 1 : ℝ))) := by gcongr
      _ = (M_K / (‖a 0‖ * α ^ n * (n + 1 : ℝ))) * |(t : ℝ)| ^ (1 - ε) := by
          rw [← htabs_eq, pow_succ']; field_simp [(pow_pos htabs_pos n).ne', hteps_pos.ne']
      _ ≤ (M_K / (‖a 0‖ * α ^ n * (n + 1 : ℝ))) * T ^ (1 - ε) := by gcongr
  exact (norm_add_le _ _).trans (add_le_add hc1 hc2)

private lemma bcfMapLin_sub {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α T ε L : ℝ} (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T)) (n : ℕ)
    (w₁ w₂ : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜) (t : PuncturedSymmIcc T) :
    bcfMapLin K a α T ε L hα0 hα1 n w₁ t - bcfMapLin K a α T ε L hα0 hα1 n w₂ t =
      bcfMapLin K a α T ε L hα0 hα1 n (w₁ - w₂) t := by
  have hsub := uIcc_subset_Icc ⟨neg_nonpos.mpr hT.le, hT.le⟩ t.1.2
  have hKt : ContinuousOn (K (t : ℝ)) (uIcc 0 (t : ℝ)) :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.1.2, hs⟩).mono hsub
  have hi1 : IntervalIntegrable (fun s ↦ K (t : ℝ) s * bcfPerturb T L ε n w₁ s) volume 0 (t : ℝ) :=
    (hKt.mul ((continuousOn_bcfPerturb hε0 n w₁).mono hsub)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s ↦ K (t : ℝ) s * bcfPerturb T L ε n w₂ s) volume 0 (t : ℝ) :=
    (hKt.mul ((continuousOn_bcfPerturb hε0 n w₂).mono hsub)).intervalIntegrable
  have hcongr : (∫ s in (0 : ℝ)..(t : ℝ),
      K (t : ℝ) s * bcfPerturb T L ε n w₁ s - K (t : ℝ) s * bcfPerturb T L ε n w₂ s) =
      ∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * bcfPerturb T L ε n (w₁ - w₂) s :=
    intervalIntegral.integral_congr fun s _ ↦ by simp only [bcfPerturb, ← bcfExt_sub]; ring
  simp only [bcfMapLin, FunLike.coe_sub, Pi.sub_apply]
  rw [← hcongr, intervalIntegral.integral_sub hi1 hi2]; ring

private lemma eigenEq_of_fixedPt_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {α T ε L : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha0 : a 0 ≠ 0) (n : ℕ) {w : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜}
    {t : Icc (-T) T} (ht_ne : (t : ℝ) ≠ 0)
    (hfp : w ⟨t, ht_ne⟩ =
      bcfMapInhom K a α ε L n ⟨t, ht_ne⟩ + bcfMapLin K a α T ε L hα0 hα1 n w ⟨t, ht_ne⟩) :
    (a 0 * (α : 𝕜) ^ n) * bcfPerturb T L ε n w (t : ℝ) =
      (a (t : ℝ) - a 0) * ((α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n) +
        (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * ((s : ℝ) : 𝕜) ^ n) +
        a (t : ℝ) * bcfPerturb T L ε n w (α * (t : ℝ)) +
        (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * bcfPerturb T L ε n w s) := by
  let tD : PuncturedSymmIcc T := ⟨t, ht_ne⟩
  have hrpow_ne : ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht_ne) ε).ne'
  have hden_ne : a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero n (RCLike.ofReal_ne_zero.mpr hα0.ne')))
      (pow_ne_zero n (RCLike.ofReal_ne_zero.mpr ht_ne))) hrpow_ne
  have hexp_cancel : ((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) *
      ((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) = 1 := by
    rw [← RCLike.ofReal_mul, ← Real.exp_add, show L * |(t : ℝ)| + -L * |(t : ℝ)| = 0 by ring,
      Real.exp_zero, RCLike.ofReal_one]
  have hpert_t : bcfPerturb T L ε n w (t : ℝ) = ((t : ℝ) : 𝕜) ^ n *
      ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) * ((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) * w tD := by
    simp [bcfPerturb, bcfExt, t.2, ht_ne, tD, mul_assoc]
  have hpert_αt : bcfPerturb T L ε n w (α * (t : ℝ)) =
      ((α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n) * ((|α * (t : ℝ)| ^ ε : ℝ) : 𝕜) *
        ((Real.exp (L * |α * (t : ℝ)|) : ℝ) : 𝕜) * w (scalePunctured hα0 hα1 tD) := by
    dsimp only [bcfPerturb, bcfExt, scalePunctured, tD]; split_ifs with h
    · push_cast; rw [mul_pow]; ring
    · exact absurd ⟨mul_mem_Icc_neg_self' hα0.le hα1.le t.2, mul_ne_zero hα0.ne' ht_ne⟩ h
  have hmul := congrArg (fun z : 𝕜 ↦ (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n *
      ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)) * (((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) * z)) hfp
  dsimp only [bcfMapInhom, bcfMapLin] at hmul
  have hR1 : (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)) *
      (((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) * (((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) *
        ((a (t : ℝ) - a 0) / a 0 / ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)))) =
      (a (t : ℝ) - a 0) * ((α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n) := by
    rw [← mul_assoc ((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜), hexp_cancel, one_mul]
    field_simp [ha0, hrpow_ne]
  have hR3 : (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)) *
      (((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) * (((Real.exp (-L * (1 - α) * |(t : ℝ)|) : ℝ) : 𝕜) *
        (a (t : ℝ) / a 0) * ((α ^ ε : ℝ) : 𝕜) * w (scalePunctured hα0 hα1 tD))) =
      a (t : ℝ) * bcfPerturb T L ε n w (α * (t : ℝ)) := by
    have hexp_scale : ((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) *
        ((Real.exp (-L * (1 - α) * |(t : ℝ)|) : ℝ) : 𝕜) =
        ((Real.exp (L * |α * (t : ℝ)|) : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, ← Real.exp_add, abs_mul, abs_of_pos hα0,
        show L * |(t : ℝ)| + -L * (1 - α) * |(t : ℝ)| = L * (α * |(t : ℝ)|) by ring]
    have hrpow_scale : ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) * ((α ^ ε : ℝ) : 𝕜) =
        ((|α * (t : ℝ)| ^ ε : ℝ) : 𝕜) := by
      rw [← RCLike.ofReal_mul, abs_mul, abs_of_pos hα0,
        Real.mul_rpow hα0.le (abs_nonneg _), mul_comm]
    calc _ = (a 0 * (a (t : ℝ) / a 0)) * ((α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n) *
          (((|(t : ℝ)| ^ ε : ℝ) : 𝕜) * ((α ^ ε : ℝ) : 𝕜)) * (((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) *
            ((Real.exp (-L * (1 - α) * |(t : ℝ)|) : ℝ) : 𝕜)) *
          w (scalePunctured hα0 hα1 tD) := by ring
      _ = _ := by rw [mul_div_cancel₀ _ ha0, hrpow_scale, hexp_scale]; simp only [hpert_αt]; ring
  have hcancel : ∀ I : 𝕜, (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)) *
      (((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) * (((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜) *
        (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜))⁻¹ * I)) = I := fun I ↦
    (by ring : _ = (((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) * ((Real.exp (-L * |(t : ℝ)|) : ℝ) : 𝕜)) *
      ((a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)) *
        (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜))⁻¹) * I).trans
      (by rw [hexp_cancel, mul_inv_cancel₀ hden_ne, one_mul, one_mul])
  rw [← show (a 0 * (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n * ((|(t : ℝ)| ^ ε : ℝ) : 𝕜)) *
        (((Real.exp (L * |(t : ℝ)|) : ℝ) : 𝕜) * w tD) =
        (a 0 * (α : 𝕜) ^ n) * bcfPerturb T L ε n w (t : ℝ) by rw [hpert_t]; ring, hmul]
  simp only [mul_add]; rw [hR1, hcancel, hR3, hcancel]; ring

/-- **Spectral existence theorem.** Suppose `0 < T`, `0 < α < 1`, `K` is continuous on
`[-T, T] × [-T, T]`, `a` and `l` are continuous on `[-T, T]` with `a 0 ≠ 0`, `0 < ε < 1`,
`‖a t - a 0‖ ≤ l t * |t| ^ ε` on `[-T, T]`, and `‖a t‖ * α ^ ε ≤ q * ‖a 0‖` on `[-T, T]` for
some `q < 1`. Then for every `n : ℕ` there exists a nonzero eigenfunction `φ : C(Icc (-T) T, 𝕜)`
of `MeasureTheory.volterraFunctionalCLM` with eigenvalue `a 0 * (α : 𝕜) ^ n` satisfying
`φ(t) ~ t ^ n` as `t → 0`. -/
theorem exists_eigenvector_asymptotic_volterraFunctionalCLM {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {l : ℝ → ℝ} {α T ε q : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T)) (ha0 : a 0 ≠ 0) (hl : ContinuousOn l (Icc (-T) T))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hcond1 : ∀ t ∈ Icc (-T) T, ‖a t - a 0‖ ≤ l t * |t| ^ ε)
    (hq : q < 1) (hcond2 : ∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖) (n : ℕ) :
    ∃ (φ : C(Icc (-T) T, 𝕜)), φ ≠ 0 ∧
      (∀ t : Icc (-T) T, (a 0 * (α : 𝕜) ^ n) * φ t =
        volterraFunctionalCLM K a α T hT.le hα0.le hα1.le hK ha φ t) ∧
      (let z₀ : Icc (-T) T := ⟨0, ⟨neg_nonpos.mpr hT.le, hT.le⟩⟩
      φ ~[𝓝 z₀] (fun t : Icc (-T) T ↦ ((t : ℝ) : 𝕜) ^ n) ∧
        Tendsto (fun t : Icc (-T) T ↦ φ t / ((t : ℝ) : 𝕜) ^ n) (𝓝[≠] z₀) (𝓝 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨neg_nonpos.mpr hT.le, hT.le⟩
  have ha0_pos : 0 < ‖a 0‖ := norm_pos_iff.mpr ha0
  have hq0 : 0 < q := pos_of_mul_pos_left
    (lt_of_lt_of_le (mul_pos ha0_pos (Real.rpow_pos_of_pos hα0 ε)) (hcond2 0 h0)) ha0_pos.le
  obtain ⟨M_K, hMK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK
  have hKM : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ‖K t s‖ ≤ M_K :=
    fun t ht s hs ↦ hMK (t, s) ⟨ht, hs⟩
  obtain ⟨M_l, hMl⟩ := isCompact_Icc.exists_bound_of_continuousOn hl
  have hlM : ∀ t ∈ Icc (-T) T, l t ≤ M_l := fun t ht ↦ (le_abs_self (l t)).trans (hMl t ht)
  let L : ℝ := 2 * M_K / (‖a 0‖ * α ^ n * (1 - q)) + 1
  have hden_pos : 0 < ‖a 0‖ * α ^ n * (1 - q) :=
    mul_pos (mul_pos ha0_pos (pow_pos hα0 n)) (sub_pos.mpr hq)
  have hL_pos : 0 < L := add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg zero_le_two
    ((norm_nonneg (K 0 0)).trans (hKM 0 h0 0 h0))) hden_pos.le) zero_lt_one
  let q' : ℝ := (1 + q) / 2; have hq'0 : 0 ≤ q' := by dsimp only [q']; linarith
  have hcontr_coeff : q + M_K / (‖a 0‖ * α ^ n * L) ≤ q' := by
    have hML : M_K / (‖a 0‖ * α ^ n * L) ≤ (1 - q) / 2 := by
      rw [div_le_iff₀ (mul_pos (mul_pos ha0_pos (pow_pos hα0 n)) hL_pos)]
      have h1 := mul_le_mul_of_nonneg_right (show 2 * M_K / (‖a 0‖ * α ^ n * (1 - q)) ≤ L by
        linarith) hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at h1; linarith
    dsimp only [q']; linarith
  let Φ : BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜 →
      BoundedContinuousFunction (PuncturedSymmIcc T) 𝕜 := fun w ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t ↦ bcfMapInhom K a α ε L n t + bcfMapLin K a α T ε L hα0 hα1 n w t)
      (continuous_bcfMapFun hT hα0 hα1 ha0 hε0 hK ha n w)
      (M_l / ‖a 0‖ + (M_K / (‖a 0‖ * α ^ n * (n + 1 : ℝ))) * T ^ (1 - ε) +
        (q + M_K / (‖a 0‖ * α ^ n * L)) * ‖w‖) fun t ↦ (norm_add_le _ _).trans (add_le_add
        (norm_bcfMapInhom_le hT hα0 ha0 hε1 hL_pos hKM hlM hcond1 n t)
        (norm_bcfMapLin_le hT hα0 hα1 ha0 hε0 hL_pos hKM hcond2 n w t))
  have hΦ_contr : ContractingWith (⟨q', hq'0⟩ : ℝ≥0) Φ := by
    refine ⟨NNReal.coe_lt_one.mp (show ((⟨q', hq'0⟩ : ℝ≥0) : ℝ) < 1 by dsimp only [q']; linarith),
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    refine (BoundedContinuousFunction.dist_le (mul_nonneg hq'0 dist_nonneg)).mpr fun t ↦ ?_
    rw [dist_eq_norm, show Φ w₁ t - Φ w₂ t = bcfMapLin K a α T ε L hα0 hα1 n (w₁ - w₂) t by
      change (bcfMapInhom K a α ε L n t + bcfMapLin K a α T ε L hα0 hα1 n w₁ t) -
          (bcfMapInhom K a α ε L n t + bcfMapLin K a α T ε L hα0 hα1 n w₂ t) = _
      rw [add_sub_add_left_eq_sub, bcfMapLin_sub hT hα0 hα1 hε0 hK n w₁ w₂ t]]
    have hlin := norm_bcfMapLin_le hT hα0 hα1 ha0 hε0 hL_pos hKM hcond2 n (w₁ - w₂) t
    rw [← dist_eq_norm] at hlin
    exact hlin.trans (mul_le_mul_of_nonneg_right hcontr_coeff dist_nonneg)
  have : Nonempty (PuncturedSymmIcc T) := ⟨⟨⟨T, ⟨by linarith, le_rfl⟩⟩, hT.ne'⟩⟩
  obtain ⟨w_fp, hw_fp, _⟩ := hΦ_contr.exists_fixedPoint 0 (edist_ne_top _ _)
  let φFun : ℝ → 𝕜 := fun t ↦ ((t : ℝ) : 𝕜) ^ n + bcfPerturb T L ε n w_fp t
  have hφFun_cont : ContinuousOn φFun (Icc (-T) T) :=
    (by fun_prop : ContinuousOn (fun t : ℝ ↦ ((t : ℝ) : 𝕜) ^ n) (Icc (-T) T)).add
      (continuousOn_bcfPerturb hε0 n w_fp)
  let φ : C(Icc (-T) T, 𝕜) := ⟨(Icc (-T) T).domRestrict φFun, hφFun_cont.domRestrict⟩
  have heig : ∀ t : Icc (-T) T, (a 0 * (α : 𝕜) ^ n) * φ t =
      volterraFunctionalCLM K a α T hT.le hα0.le hα1.le hK ha φ t := fun t ↦ by
    rw [volterraFunctionalCLM_apply_of_continuousOn K a α T hT.le hα0.le hα1.le hK ha hφFun_cont t,
      volterraFunctionalApply_apply]
    change (a 0 * (α : 𝕜) ^ n) * φFun t =
      (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * φFun s) + a (t : ℝ) * φFun (α * (t : ℝ))
    have hsub := uIcc_subset_Icc h0 t.2
    have hKt : ContinuousOn (K (t : ℝ)) (uIcc 0 (t : ℝ)) :=
      (hK.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.2, hs⟩).mono hsub
    have hi1 : IntervalIntegrable (fun s ↦ K (t : ℝ) s * ((s : ℝ) : 𝕜) ^ n) volume 0 (t : ℝ) :=
      (hKt.mul (by fun_prop : ContinuousOn (fun s : ℝ ↦ ((s : ℝ) : 𝕜) ^ n)
        (uIcc 0 (t : ℝ)))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ K (t : ℝ) s * bcfPerturb T L ε n w_fp s)
        volume 0 (t : ℝ) :=
      (hKt.mul ((continuousOn_bcfPerturb hε0 n w_fp).mono hsub)).intervalIntegrable
    have hcongr : (∫ s in (0 : ℝ)..(t : ℝ), K (t : ℝ) s * φFun s) =
        ∫ s in (0 : ℝ)..(t : ℝ),
          K (t : ℝ) s * ((s : ℝ) : 𝕜) ^ n + K (t : ℝ) s * bcfPerturb T L ε n w_fp s :=
      intervalIntegral.integral_congr fun s _ ↦ by simp [φFun, mul_add]
    rw [hcongr, intervalIntegral.integral_add hi1 hi2]
    rcases eq_or_ne (t : ℝ) 0 with ht0 | ht_ne
    · rw [ht0, mul_zero]; simp only [φFun, bcfPerturb_zero T L ε hε0 n w_fp, add_zero,
        intervalIntegral.integral_same, zero_add, RCLike.ofReal_zero]
      cases n with | zero => simp | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    · have hexpand := eigenEq_of_fixedPt_ne_zero hα0 hα1 ha0 n ht_ne
        (congrArg (· ⟨t, ht_ne⟩) hw_fp.symm)
      have hαt_pow : ((α * (t : ℝ) : ℝ) : 𝕜) ^ n = (α : 𝕜) ^ n * ((t : ℝ) : 𝕜) ^ n := by
        push_cast; exact mul_pow _ _ _
      simp only [φFun]; rw [mul_add, hexpand, hαt_pow]; ring
  let z₀ : Icc (-T) T := ⟨0, h0⟩
  let m : Icc (-T) T → 𝕜 := fun t ↦ 1 + ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) * bcfExt T L w_fp (t : ℝ)
  have hm_tendsto : Tendsto m (𝓝 z₀) (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hcoe : Continuous fun t : Icc (-T) T ↦ (t : ℝ) := continuous_subtype_val
    have hc : Continuous fun t : Icc (-T) T ↦
        |(t : ℝ)| ^ ε * (Real.exp (L * |(t : ℝ)|) * ‖w_fp‖) :=
      ((continuous_abs.comp hcoe).rpow_const fun _ ↦ Or.inr hε0.le).mul
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp hcoe))).mul
          continuous_const)
    filter_upwards [((hc.tendsto z₀).trans_eq
      (congrArg 𝓝 (by simp [z₀, Real.zero_rpow hε0.ne']))) (gt_mem_nhds hδ)] with t ht_lt
    rw [dist_eq_norm, show m t - 1 = ((|(t : ℝ)| ^ ε : ℝ) : 𝕜) * bcfExt T L w_fp (t : ℝ) by
      simp [m], norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) ε)]
    exact (mul_le_mul_of_nonneg_left (norm_bcfExt_le T L w_fp (t : ℝ))
      (Real.rpow_nonneg (abs_nonneg _) ε)).trans_lt ht_lt
  have hasymp : φ ~[𝓝 z₀] (fun t : Icc (-T) T ↦ ((t : ℝ) : 𝕜) ^ n) :=
    Asymptotics.isEquivalent_iff_exists_eq_mul.mpr ⟨m, hm_tendsto, Eventually.of_forall fun t ↦ by
      change φFun (t : ℝ) = m t * ((t : ℝ) : 𝕜) ^ n; simp only [φFun, m, bcfPerturb]; ring⟩
  have hquot : Tendsto (fun t : Icc (-T) T ↦ φ t / ((t : ℝ) : 𝕜) ^ n) (𝓝[≠] z₀) (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_ne_zero n (RCLike.ofReal_ne_zero.mpr fun h ↦ ht (Subtype.ext h)))).mp
      (hasymp.mono nhdsWithin_le_nhds)
  have hφ_ne : φ ≠ 0 := by
    have hne_bot : (𝓝[≠] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (Metric.mem_closure_iff.mpr fun δ hδ ↦ by
        let r : ℝ := min (δ / 2) T; have hr_pos : 0 < r := lt_min (half_pos hδ) hT
        refine ⟨⟨r, ⟨by linarith [min_le_right (δ / 2) T], min_le_right _ _⟩⟩,
          fun h ↦ hr_pos.ne' (congrArg Subtype.val h), ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, show (z₀ : ℝ) = 0 from rfl, zero_sub, abs_neg,
          abs_of_pos hr_pos]
        exact (min_le_left (δ / 2) T).trans_lt (half_lt_self hδ))
    obtain ⟨t, ht⟩ := hne_bot.nonempty_of_mem (hquot (Metric.ball_mem_nhds (1 : 𝕜) one_half_pos))
    intro hzero; simp only [hzero, ContinuousMap.coe_zero, Pi.zero_apply, zero_div] at ht
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_left, norm_one] at ht; linarith
  exact ⟨φ, hφ_ne, heig, hasymp, hquot⟩

/-- Under the local Hölder bound `‖a t - a 0‖ ≤ l t * |t| ^ ε` and contraction bound
`‖a t‖ * α ^ ε ≤ q * ‖a 0‖` (`q < 1`, `0 < α < 1`, `0 < ε < 1`, `0 < T`, `a 0 ≠ 0`),
`a 0 * (α : 𝕜) ^ n` is an eigenvalue of `MeasureTheory.volterraFunctionalCLM` for every
`n : ℕ`. -/
theorem hasEigenvalue_volterraFunctionalCLM {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {a : ℝ → 𝕜} {l : ℝ → ℝ} {α T ε q : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T))
    (ha : ContinuousOn a (Icc (-T) T)) (ha0 : a 0 ≠ 0) (hl : ContinuousOn l (Icc (-T) T))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hcond1 : ∀ t ∈ Icc (-T) T, ‖a t - a 0‖ ≤ l t * |t| ^ ε)
    (hq : q < 1) (hcond2 : ∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖) (n : ℕ) :
    Module.End.HasEigenvalue (volterraFunctionalCLM K a α T hT.le hα0.le hα1.le hK ha).toLinearMap
      (a 0 * (α : 𝕜) ^ n) := by
  obtain ⟨φ, hφ0, heig, _⟩ := exists_eigenvector_asymptotic_volterraFunctionalCLM
    hT hα0 hα1 hK ha ha0 hl hε0 hε1 hcond1 hq hcond2 n
  exact (volterraFunctionalCLM_hasEigenvalue_iff K a α T hT.le hα0.le hα1.le hK ha
    (a 0 * (α : 𝕜) ^ n)).mpr ⟨φ, hφ0, heig⟩

/-- When `a` is a nonzero constant `c`, `c * (α : 𝕜) ^ n` is an eigenvalue of
`MeasureTheory.volterraFunctionalCLM` for every `n : ℕ` (`0 < T`, `0 < α < 1`). -/
theorem hasEigenvalue_volterraFunctionalCLM_of_const {𝕜 : Type*} [RCLike 𝕜]
    {K : ℝ → ℝ → 𝕜} {c : 𝕜} (hc : c ≠ 0) {α T : ℝ}
    (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1)
    (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T)) (n : ℕ) :
    Module.End.HasEigenvalue (volterraFunctionalCLM K (fun _ ↦ c) α T hT.le hα0.le hα1.le hK
        continuousOn_const).toLinearMap (c * (α : 𝕜) ^ n) :=
  hasEigenvalue_volterraFunctionalCLM (l := fun _ ↦ 0) (q := α ^ (1 / 2 : ℝ))
    hT hα0 hα1 hK continuousOn_const hc continuousOn_const
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (fun t _ ↦ by simp)
    (Real.rpow_lt_one hα0.le hα1 (by norm_num)) (fun t _ ↦ by rw [mul_comm]) n

end MainSpectralTheorem

/-! ### 4. Intended-Domain Non-Vacuity and Proof-Step Continuity Counterexample -/

section Witnesses

private lemma div_four_sqrt_lt_one {m : ℝ} (hm : 2 ≤ m) : 5 / (4 * Real.sqrt m) < 1 := by
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by linarith)
  have hsq : (5 : ℝ) ^ 2 < (4 * Real.sqrt m) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  exact (div_lt_one (mul_pos (by norm_num) hsqrt_pos)).mpr (by nlinarith [hsqrt_pos])

private lemma rpow_inv_half (m : ℝ) : (1 / m) ^ (1 / 2 : ℝ) = (Real.sqrt m)⁻¹ := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]

/-- Non-constant witness `K t s = t + s + 1` and `a t = 2 + (1 / 2) * |t| ^ (1 / 2)` on
`[-1, 1]` with `α = 1 / 3`, `ε = 1 / 2`, `l _ = 1 / 2`, and `q = 5 / (4 * Real.sqrt 3)` jointly
satisfying all hypotheses of `MeasureTheory.hasEigenvalue_volterraFunctionalCLM`. -/
theorem main_theorem_nonconst_witness :
    ∃ (K : ℝ → ℝ → ℝ) (a l : ℝ → ℝ) (T α ε q : ℝ),
      K = (fun t s ↦ t + s + 1) ∧ a = (fun t ↦ 2 + (1 / 2 : ℝ) * |t| ^ (1 / 2 : ℝ)) ∧
      l = (fun _ ↦ 1 / 2) ∧ T = 1 ∧ α = 1 / 3 ∧ ε = 1 / 2 ∧ q = 5 / (4 * Real.sqrt 3) ∧
      0 < T ∧ 0 < α ∧ α < 1 ∧ ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T) ∧
      ContinuousOn a (Icc (-T) T) ∧ a 0 ≠ 0 ∧ ContinuousOn l (Icc (-T) T) ∧
      0 < ε ∧ ε < 1 ∧ (∀ t ∈ Icc (-T) T, ‖a t - a 0‖ ≤ l t * |t| ^ ε) ∧
      q < 1 ∧ (∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖) ∧ K 0 0 ≠ K 1 1 ∧ a 0 ≠ a 1 ∧
      (∀ (n : ℕ) (hT : 0 ≤ T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
        (hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T)) (ha : ContinuousOn a (Icc (-T) T)),
        Module.End.HasEigenvalue
          (volterraFunctionalCLM K a α T hT hα0 hα1 hK ha).toLinearMap (a 0 * α ^ n)) := by
  let K : ℝ → ℝ → ℝ := fun t s ↦ t + s + 1
  let a : ℝ → ℝ := fun t ↦ 2 + (1 / 2 : ℝ) * |t| ^ (1 / 2 : ℝ); let l : ℝ → ℝ := fun _ ↦ 1 / 2
  let T : ℝ := 1; let α : ℝ := 1 / 3; let ε : ℝ := 1 / 2; let q : ℝ := 5 / (4 * Real.sqrt 3)
  have hK : ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T) :=
    ((continuous_fst.add continuous_snd).add continuous_const).continuousOn
  have ha : ContinuousOn a (Icc (-T) T) := (continuous_const.add (continuous_const.mul
    (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)))).continuousOn
  have ha0_eq : a 0 = 2 := by simp [a]
  have ha0 : a 0 ≠ 0 := by norm_num [ha0_eq]
  have hcond1 : ∀ t ∈ Icc (-T) T, ‖a t - a 0‖ ≤ l t * |t| ^ ε := fun t _ ↦ by
    rw [ha0_eq]; simp only [a, l, ε, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), le_refl]
  have hq : q < 1 := div_four_sqrt_lt_one (by norm_num)
  have hcond2 : ∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖ := fun t ht ↦ by
    have hle1 : |t| ^ (1 / 2 : ℝ) ≤ 1 := by
      simpa [T] using Real.rpow_le_rpow (abs_nonneg t) (abs_le.mpr ht) (by norm_num)
    have hnorm_a : ‖a t‖ ≤ 5 / 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 + (1 / 2 : ℝ) * |t| ^ (1 / 2 : ℝ))]
      linarith
    rw [show q * ‖a 0‖ = 5 / 2 * (Real.sqrt 3)⁻¹ by
      rw [ha0_eq, Real.norm_eq_abs, abs_of_pos (by norm_num)]; dsimp [q]; ring]
    dsimp [α, ε]; rw [rpow_inv_half]
    exact mul_le_mul_of_nonneg_right hnorm_a (inv_nonneg.mpr (Real.sqrt_nonneg 3))
  refine ⟨K, a, l, T, α, ε, q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by norm_num [T], by norm_num [α],
    by norm_num [α], hK, ha, ha0, continuousOn_const, by norm_num [ε], by norm_num [ε], hcond1, hq,
    hcond2, by norm_num [K], by simp [a], fun n _ _ _ hK' ha' ↦
    hasEigenvalue_volterraFunctionalCLM (by norm_num [T]) (by norm_num [α]) (by norm_num [α])
      hK' ha' ha0 continuousOn_const (by norm_num [ε]) (by norm_num [ε]) hcond1 hq hcond2 n⟩

/-- Counterexample showing that the Hölder and contraction hypotheses
`‖a t - a 0‖ ≤ l t * |t| ^ ε` and `‖a t‖ * α ^ ε ≤ q * ‖a 0‖` (`q < 1`) do not imply continuity
of `(a t - a 0) / (a 0 * |t| ^ ε)` across `0`: for
`a t = 1 + (1 / 4) * |t| ^ (1 / 2) * Real.sin (Real.log |t|)` (`a 0 = 1`), `K = 0`, `T = 1`,
`α = ε = 1 / 2`, `l _ = 1 / 4`, and `q = 5 / (4 * Real.sqrt 2)`, all hypotheses hold yet the
quotient admits no continuous extension to `[-1, 1]`. -/
theorem exists_cond1_cond2_discontinuous_quotient :
    ∃ (K : ℝ → ℝ → ℝ) (a l : ℝ → ℝ) (T α ε q : ℝ),
      0 < T ∧ 0 < α ∧ α < 1 ∧ ContinuousOn K.uncurry (Icc (-T) T ×ˢ Icc (-T) T) ∧
      ContinuousOn a (Icc (-T) T) ∧ a 0 ≠ 0 ∧ ContinuousOn l (Icc (-T) T) ∧
      0 < ε ∧ ε < 1 ∧ (∀ t ∈ Icc (-T) T, ‖a t - a 0‖ ≤ l t * |t| ^ ε) ∧
      q < 1 ∧ (∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖) ∧
      (¬ ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-T) T) ∧
        EqOn g (fun t ↦ (a t - a 0) / (a 0 * |t| ^ ε)) (Icc (-T) T \ {0})) ∧
      (∀ n : ℕ, ¬ ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-T) T) ∧
        EqOn g (fun t ↦ (a t - a 0) / (a 0 * |t| ^ ε) +
          (a 0 * α ^ n * t ^ n * |t| ^ ε)⁻¹ * ∫ s in (0 : ℝ)..t, K t s * s ^ n)
          (Icc (-T) T \ {0})) := by
  let K : ℝ → ℝ → ℝ := fun _ _ ↦ 0; let l : ℝ → ℝ := fun _ ↦ 1 / 4
  let a : ℝ → ℝ := fun t ↦
    if t = 0 then 1 else 1 + (1 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ) * Real.sin (Real.log |t|)
  let T : ℝ := 1; let α : ℝ := 1 / 2; let ε : ℝ := 1 / 2; let q : ℝ := 5 / (4 * Real.sqrt 2)
  have ha_cont : Continuous a := by
    rw [continuous_iff_continuousAt]; intro t₀; rcases eq_or_ne t₀ 0 with rfl | ht₀
    · rw [ContinuousAt, show a 0 = 1 by simp [a], Metric.tendsto_nhds]; intro δ hδ
      have hlim : Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) :=
        (tendsto_const_nhds.mul ((continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).tendsto
          0)).trans_eq (congrArg 𝓝 (by norm_num : (1 / 4 : ℝ) * |(0 : ℝ)| ^ (1 / 2 : ℝ) = 0))
      filter_upwards [hlim (gt_mem_nhds hδ)] with t ht; rw [Real.dist_eq]
      by_cases h : t = 0
      · simpa [a, h] using hδ
      · simp only [a, h, ↓reduceIte, add_sub_cancel_left, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_lt ht
    · have hcont : ContinuousAt
          (fun t : ℝ ↦ 1 + (1 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ) * Real.sin (Real.log |t|)) t₀ :=
        continuousAt_const.add ((continuousAt_const.mul ((continuous_abs.rpow_const
          fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt)).mul
          (Real.continuous_sin.continuousAt.comp
            ((Real.continuousAt_log (abs_ne_zero.mpr ht₀)).comp continuous_abs.continuousAt)))
      exact hcont.congr (by filter_upwards [isOpen_ne.mem_nhds ht₀] with t ht; simp [a, ht])
  have ha0_eq : a 0 = 1 := by simp [a]
  have hcond1 : ∀ t ∈ Icc (-T) T, ‖a t - a 0‖ ≤ l t * |t| ^ ε := fun t _ ↦ by
    rw [ha0_eq]; by_cases ht : t = 0
    · simp [a, l, ε, ht]
    · simp only [a, ht, ↓reduceIte, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), l, ε]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hq : q < 1 := div_four_sqrt_lt_one (by norm_num)
  have hcond2 : ∀ t ∈ Icc (-T) T, ‖a t‖ * α ^ ε ≤ q * ‖a 0‖ := fun t ht ↦ by
    have hle1 : |t| ^ (1 / 2 : ℝ) ≤ 1 := by
      simpa [T] using Real.rpow_le_rpow (abs_nonneg t) (abs_le.mpr ht) (by norm_num)
    have hnorm_a : ‖a t‖ ≤ 5 / 4 := by
      by_cases ht0 : t = 0
      · simp [a, ht0]; norm_num
      · simp only [a, ht0, ↓reduceIte, Real.norm_eq_abs]; refine (abs_add_le _ _).trans ?_
        rw [abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        linarith [mul_le_of_le_one_right (by positivity : 0 ≤ (1 / 4 : ℝ) * |t| ^ (1 / 2 : ℝ))
          (Real.abs_sin_le_one (Real.log |t|))]
    rw [show q * ‖a 0‖ = 5 / 4 * (Real.sqrt 2)⁻¹ by
      rw [ha0_eq, Real.norm_eq_abs, abs_one, mul_one]; dsimp [q]; ring]
    dsimp [α, ε]; rw [rpow_inv_half]
    exact mul_le_mul_of_nonneg_right hnorm_a (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  have hno_cont : ¬ ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-T) T) ∧
      EqOn g (fun t ↦ (a t - a 0) / (a 0 * |t| ^ ε)) (Icc (-T) T \ {0}) := by
    rintro ⟨g, hg_cont, hg_eq⟩
    obtain ⟨δ, hδ, hδ_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hg_cont 0 (by norm_num [T])) (1 / 16 : ℝ) (by norm_num)
    let r0 := min 1 δ; have hr0 : 0 < r0 := lt_min zero_lt_one hδ
    obtain ⟨k, hk⟩ := exists_nat_gt ((-Real.log r0 + Real.pi / 2) / (2 * Real.pi))
    have hk_bd : -Real.log r0 + Real.pi / 2 < 2 * Real.pi * ((k : ℝ) + 1) := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp
        (show (-Real.log r0 + Real.pi / 2) / (2 * Real.pi) < (k : ℝ) + 1 by linarith)]
    let x := Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)) + Real.pi / 2)
    let y := Real.exp (-(2 * Real.pi * ((k : ℝ) + 1)))
    have hx_pos : 0 < x := Real.exp_pos _; have hy_pos : 0 < y := Real.exp_pos _
    have hx_lt : x < r0 := by rw [← Real.exp_log hr0, Real.exp_lt_exp]; linarith
    have hy_lt : y < r0 := by rw [← Real.exp_log hr0, Real.exp_lt_exp]; linarith [Real.pi_pos]
    have hx_mem : x ∈ Icc (-T) T \ {0} :=
      ⟨⟨by linarith, (hx_lt.trans_le (min_le_left _ _)).le⟩, hx_pos.ne'⟩
    have hy_mem : y ∈ Icc (-T) T \ {0} :=
      ⟨⟨by linarith, (hy_lt.trans_le (min_le_left _ _)).le⟩, hy_pos.ne'⟩
    have hx_sin : Real.sin (Real.log x) = 1 := by
      rw [Real.log_exp, show -(2 * Real.pi * ((k : ℝ) + 1)) + Real.pi / 2 =
          Real.pi / 2 + ↑(-(k + 1 : ℤ)) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    have hy_sin : Real.sin (Real.log y) = 0 := by
      rw [Real.log_exp, show -(2 * Real.pi * ((k : ℝ) + 1)) =
          0 + ↑(-(k + 1 : ℤ)) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_zero]
    have hgx : g x = 1 / 4 := by
      rw [hg_eq hx_mem, ha0_eq]; dsimp only; rw [one_mul]
      simp only [a, hx_pos.ne', ↓reduceIte, add_sub_cancel_left, ε, Real.log_abs, hx_sin, mul_one]
      field_simp [(Real.rpow_pos_of_pos (abs_pos.mpr hx_pos.ne') (1 / 2 : ℝ)).ne']
    have hgy : g y = 0 := by rw [hg_eq hy_mem, ha0_eq]; dsimp only; simp [a, hy_pos.ne', ε, hy_sin]
    have hdx := hδ_ball hx_mem.1
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]; exact hx_lt.trans_le (min_le_right _ _))
    have hdy := hδ_ball hy_mem.1
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hy_pos]; exact hy_lt.trans_le (min_le_right _ _))
    rw [Real.dist_eq, hgx] at hdx; rw [Real.dist_eq, hgy] at hdy
    linarith [(abs_lt.mp hdx).2, (abs_lt.mp hdy).1]
  refine ⟨K, a, l, T, α, ε, q, by norm_num [T], by norm_num [α], by norm_num [α],
    continuousOn_const, ha_cont.continuousOn, by norm_num [ha0_eq], continuousOn_const,
    by norm_num [ε], by norm_num [ε], hcond1, hq, hcond2, hno_cont, fun n ↦ ?_⟩
  rintro ⟨g, hg_cont, hg_eq⟩; exact hno_cont ⟨g, hg_cont, fun t ht ↦ by simpa [K] using hg_eq ht⟩

end Witnesses

end Papers.arxiv_2404_07041
