module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v1), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.HolderDefs
public import Papers.arxiv_2405_18926.HolderTaylorBounds

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Third-Derivative Local Dual Norm Bounds and Appendix D Smoothness Relations

Re-exports `HolderDefs` and `HolderTaylorBounds`, and establishes Lemma 1
and the Appendix D interpolation relations between second- and third-order local-norm smoothness
constants on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v1`).

## Main declarations

- `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.localDualNorm_thirdDerivVec_sq_le`,
  `Papers.arxiv_2405_18926.IsLocalThirdDerivHolder.localDualNorm_thirdDerivVec_damped_le`,
  `Papers.arxiv_2405_18926.IsLocalHessianHolder.localDualNorm_thirdDerivVec_le`,
  `Papers.arxiv_2405_18926.localDualNorm_thirdDerivVec_le_interp`,
  `Papers.arxiv_2405_18926.localDualNorm_thirdDerivVec_le_three_halves_sqrt`.

## Source correspondence

- `UN.tex` (`arXiv:2405.18926v1`):
  - Section 1.4 (Lemma 1 `\label{le:td_bound}`, lines 182–190, proof lines 1494–1518).
  - Appendix D (`\label{sec:smoothness_relations}`, lines 1057–1096).

## Formalization notes

- In Appendix D (`\label{sec:smoothness_relations}`, line 1070, `arXiv:2405.18926v1`), the
  displayed intermediate step carries a typographical factor `τ^{1 - γ}` and exponent
  `1 / (1 + ν - γ)` on `L_{3, ν}` in place of `(1 - γ) / (1 + ν - γ)` (which cancels cleanly at
  `γ = 0, ν = 1` to yield `(3 / 2) √(L_{2, 0} L_{3, 1})` in line 1072); formalized in
  `localDualNorm_thirdDerivVec_le_interp`. In lines 1088–1095, `‖∇^3 f(x)‖_{op, x}` and
  `‖∇^3 f(y)‖_{op, y}` are measured in distinct local Hessian norms unless related by a Hessian
  stability factor; the pointwise operator bounds at `x` hold unconditionally as formalized here.
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Third-derivative local dual norm bound and Appendix D smoothness relations -/

section ThirdDerivBound

variable {d : ℕ}

/-- Lemma 1: under `IsLocalThirdDerivHolder f ν L`,
`‖∇^3 f(x)[h, h]‖_x^* ≤ 2 * (L / (1 + ν)) ^ (1 / (1 + ν)) * ‖h‖_x ^ 2` for all `x, h`. -/
theorem IsLocalThirdDerivHolder.localDualNorm_thirdDerivVec_sq_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (x h : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (thirdDerivVec f x h h) ≤
      2 * (L / (1 + ν)) ^ (1 / (1 + ν)) * localNorm f x h ^ 2 := by
  have h1ν : 0 < 1 + ν := by linarith [hf.nu_nonneg]
  let s : ℝ := localNorm f x h
  have htau : ∀ (u : EuclideanSpace ℝ (Fin d)) (τ : ℝ), localNorm f x u ≤ 1 → 0 < τ →
      |⟪thirdDerivVec f x h h, u⟫_ℝ| ≤ (1 / τ + (L / (1 + ν)) * τ ^ ν) * s ^ 2 := by
    have honeside : ∀ (u : EuclideanSpace ℝ (Fin d)) (τ : ℝ), localNorm f x u ≤ 1 → 0 < τ →
        -⟪thirdDerivVec f x h h, u⟫_ℝ ≤ (1 / τ + (L / (1 + ν)) * τ ^ ν) * s ^ 2 := by
      intro u τ hu hτ
      have habs := (abs_le.mp (hf.abs_localNorm_sq_sub_le x (x + τ • u) h)).2
      rw [add_sub_cancel_left, inner_smul_right, localNorm_smul, abs_of_pos hτ] at habs
      have hpos_y : 0 ≤ localNorm f (x + τ • u) h ^ 2 := sq_nonneg _
      have hu_rpow : (τ * localNorm f x u) ^ (1 + ν) ≤ τ ^ (1 + ν) := by
        refine Real.rpow_le_rpow (mul_nonneg hτ.le (localNorm_nonneg f x u)) ?_ h1ν.le
        nlinarith [hτ, hu]
      have hbound : 0 ≤ s ^ 2 + τ * ⟪thirdDerivVec f x h h, u⟫_ℝ +
          (L / (1 + ν)) * τ ^ (1 + ν) * s ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu_rpow (div_nonneg hf.nonneg h1ν.le)) (sq_nonneg s)
        linarith
      have hdiv := div_le_div_of_nonneg_right
        (show -τ * ⟪thirdDerivVec f x h h, u⟫_ℝ ≤ s ^ 2 + (L / (1 + ν)) * τ ^ (1 + ν) * s ^ 2 by
          linarith) hτ.le
      have hlhs : (-τ * ⟪thirdDerivVec f x h h, u⟫_ℝ) / τ = -⟪thirdDerivVec f x h h, u⟫_ℝ := by
        field_simp [hτ.ne']
      have hrhs : (s ^ 2 + (L / (1 + ν)) * τ ^ (1 + ν) * s ^ 2) / τ =
          (1 / τ + (L / (1 + ν)) * τ ^ ν) * s ^ 2 := by
        rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hτ ν 1, Real.rpow_one]
        field_simp [hτ.ne']
      rwa [hlhs, hrhs] at hdiv
    intro u τ hu hτ
    refine abs_le.mpr ⟨by linarith [honeside u τ hu hτ], ?_⟩
    have hneg := honeside (-u) τ (by rwa [localNorm_neg]) hτ
    rwa [inner_neg_right, neg_neg] at hneg
  have hdual_tau : ∀ τ : ℝ, 0 < τ →
      localDualNorm f x (thirdDerivVec f x h h) ≤ (1 / τ + (L / (1 + ν)) * τ ^ ν) * s ^ 2 := by
    intro τ hτ
    have hB : 0 ≤ (1 / τ + (L / (1 + ν)) * τ ^ ν) * s ^ 2 :=
      mul_nonneg (add_nonneg (div_nonneg zero_le_one hτ.le)
        (mul_nonneg (div_nonneg hf.nonneg h1ν.le) (Real.rpow_nonneg hτ.le ν))) (sq_nonneg s)
    exact (hf.hasPosDefHessian.localDualNorm_le_iff_forall_inner_le x hB).mpr fun u hu ↦
      htau u τ hu hτ
  rcases eq_or_lt_of_le hf.nonneg with rfl | hL_pos
  · have hzero : localDualNorm f x (thirdDerivVec f x h h) = 0 := by
      refine le_antisymm ?_ (localDualNorm_nonneg f x _)
      by_contra! hpos
      let τ : ℝ := (s ^ 2 + 1) / localDualNorm f x (thirdDerivVec f x h h)
      have hτ : 0 < τ := div_pos (by positivity) hpos
      have hle := hdual_tau τ hτ
      simp only [zero_div, zero_mul, add_zero] at hle
      have hmul : localDualNorm f x (thirdDerivVec f x h h) * τ ≤ s ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hle hτ.le
        have hr : (1 / τ * s ^ 2) * τ = s ^ 2 := by field_simp [hτ.ne']
        linarith
      have heq : localDualNorm f x (thirdDerivVec f x h h) * τ = s ^ 2 + 1 := by
        dsimp [τ]
        field_simp [hpos.ne']
      linarith
    rw [hzero, zero_div, Real.zero_rpow (one_div_ne_zero h1ν.ne'), mul_zero, zero_mul]
  · let A : ℝ := L / (1 + ν)
    have hA : 0 < A := div_pos hL_pos h1ν
    let τ : ℝ := A ^ (-(1 / (1 + ν)))
    have hτ : 0 < τ := Real.rpow_pos_of_pos hA _
    have hinv : 1 / τ = A ^ (1 / (1 + ν)) := by
      rw [one_div, ← Real.rpow_neg hA.le, neg_neg]
    have hterm2 : A * τ ^ ν = A ^ (1 / (1 + ν)) := by
      dsimp [τ]
      rw [← Real.rpow_mul hA.le]
      nth_rw 1 [← Real.rpow_one A]
      rw [← Real.rpow_add hA]
      rw [show (1 : ℝ) + -(1 / (1 + ν)) * ν = 1 / (1 + ν) by field_simp [h1ν.ne']; ring]
    have hres := hdual_tau τ hτ
    change localDualNorm f x (thirdDerivVec f x h h) ≤ (1 / τ + A * τ ^ ν) * s ^ 2 at hres
    rw [hinv, hterm2] at hres
    linarith

/-- Damped-Newton specialization of `localDualNorm_thirdDerivVec_sq_le` along
`x_next = x - α • newtonDir f x` for `0 ≤ α`. -/
theorem IsLocalThirdDerivHolder.localDualNorm_thirdDerivVec_damped_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ν L : ℝ} (hf : IsLocalThirdDerivHolder f ν L)
    (x : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα : 0 ≤ α) :
    localDualNorm f x
        (thirdDerivVec f x ((x - α • newtonDir f x) - x) ((x - α • newtonDir f x) - x)) ≤
      2 * (L / (1 + ν)) ^ (1 / (1 + ν)) *
        (α * localDualNorm f x (gradient f x)) ^ 2 := by
  have h1 := hf.localDualNorm_thirdDerivVec_sq_le x ((x - α • newtonDir f x) - x)
  rwa [localNorm_dampedNewton_sub hf.hasPosDefHessian x hα] at h1

/-- Pointwise third-derivative operator bound under `IsLocalHessianHolder f 1 L` for `C^3` `f`:
`‖∇^3 f(x)[u, h]‖_x^* ≤ L * ‖u‖_x * ‖h‖_x`. -/
theorem IsLocalHessianHolder.localDualNorm_thirdDerivVec_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hf : IsLocalHessianHolder f 1 L)
    (hcd : ContDiff ℝ 3 f) (x u h : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (thirdDerivVec f x u h) ≤ L * localNorm f x u * localNorm f x h := by
  have hB : 0 ≤ L * localNorm f x u * localNorm f x h :=
    mul_nonneg (mul_nonneg hf.nonneg (localNorm_nonneg f x u)) (localNorm_nonneg f x h)
  refine (hf.hasPosDefHessian.localDualNorm_le_iff_forall_inner_le x hB).mpr fun v hv ↦ ?_
  have hd : HasDerivAt (fun τ : ℝ ↦ ⟪gradHessian f (x + τ • u) h, v⟫_ℝ)
      ⟪thirdDerivVec f x u h, v⟫_ℝ 0 := by
    simpa using (hasDerivAt_gradHessian_line hcd x u h 0).inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have hlim : Filter.Tendsto
      (fun τ : ℝ ↦ |τ⁻¹ * (⟪gradHessian f (x + τ • u) h, v⟫_ℝ - ⟪gradHessian f x h, v⟫_ℝ)|)
      (nhdsWithin 0 (Ioi 0)) (nhds |⟪thirdDerivVec f x u h, v⟫_ℝ|) := by
    simpa only [smul_eq_mul, zero_smul, zero_add, add_zero] using hd.tendsto_slope_zero_right.abs
  refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun τ hτ ↦ ?_)
  rw [mem_Ioi] at hτ
  have hcs := hf.hasPosDefHessian.abs_inner_le_localDualNorm_mul_localNorm x
    (gradHessian f x h - gradHessian f (x + τ • u) h) v
  have hsub : |⟪gradHessian f (x + τ • u) h, v⟫_ℝ - ⟪gradHessian f x h, v⟫_ℝ| =
      |⟪gradHessian f x h - gradHessian f (x + τ • u) h, v⟫_ℝ| := by
    rw [inner_sub_left, abs_sub_comm]
  have hhold := hf.localDualNorm_sub_le x (x + τ • u) h
  rw [sub_add_cancel_left, localNorm_neg, localNorm_smul, abs_of_pos hτ, Real.rpow_one] at hhold
  rw [abs_mul, abs_of_pos (inv_pos.mpr hτ), hsub]
  have hprod : |⟪gradHessian f x h - gradHessian f (x + τ • u) h, v⟫_ℝ| ≤
      τ * (L * localNorm f x u * localNorm f x h) := by
    calc |⟪gradHessian f x h - gradHessian f (x + τ • u) h, v⟫_ℝ|
        ≤ localDualNorm f x (gradHessian f x h - gradHessian f (x + τ • u) h) *
            localNorm f x v := hcs
      _ ≤ (L * (τ * localNorm f x u) * localNorm f x h) * 1 := by
          refine mul_le_mul hhold hv (localNorm_nonneg f x v) ?_
          exact mul_nonneg (mul_nonneg hf.nonneg (mul_nonneg hτ.le (localNorm_nonneg f x u)))
            (localNorm_nonneg f x h)
      _ = τ * (L * localNorm f x u * localNorm f x h) := by ring
  exact (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr hτ.le)).trans_eq
    (inv_mul_cancel_left₀ hτ.ne' _)

/-- Appendix D interpolation bound: when `f` satisfies both
`IsLocalHessianHolder f γ L₂` and `IsLocalThirdDerivHolder f ν L₃` with `γ < 1 + ν`,
`‖∇^3 f(x)[u, h]‖_x^*` is bounded by
`((2 + ν) / (1 + ν)) * L₂ ^ (ν / (1 + ν - γ)) * L₃ ^ ((1 - γ) / (1 + ν - γ)) * ‖u‖_x * ‖h‖_x`. -/
theorem localDualNorm_thirdDerivVec_le_interp
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {γ ν L₂ L₃ : ℝ}
    (hf2 : IsLocalHessianHolder f γ L₂) (hf3 : IsLocalThirdDerivHolder f ν L₃)
    (hγν : γ < 1 + ν) (x u h : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (thirdDerivVec f x u h) ≤
      ((2 + ν) / (1 + ν)) * L₂ ^ (ν / (1 + ν - γ)) * L₃ ^ ((1 - γ) / (1 + ν - γ)) *
        localNorm f x u * localNorm f x h := by
  have h1ν : 0 < 1 + ν := by linarith [hf3.nu_nonneg]
  have hden : 0 < 1 + ν - γ := sub_pos.mpr hγν
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hf2.nu_le_one
  by_cases hu0 : localNorm f x u = 0
  · have hu_eq : u = 0 := (hf2.hasPosDefHessian.localNorm_eq_zero_iff x).mp hu0
    subst hu_eq; simp
  have hu_pos : 0 < localNorm f x u := lt_of_le_of_ne (localNorm_nonneg f x u) (Ne.symm hu0)
  let u₀ : EuclideanSpace ℝ (Fin d) := (localNorm f x u)⁻¹ • u
  have hu₀_norm : localNorm f x u₀ = 1 := by
    dsimp [u₀]; rw [localNorm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  have htau : ∀ τ : ℝ, 0 < τ →
      localDualNorm f x (thirdDerivVec f x u₀ h) ≤
        (L₂ * τ ^ (γ - 1) + (L₃ / (1 + ν)) * τ ^ ν) * localNorm f x h := by
    intro τ hτ
    have hrem := hf3.localDualNorm_hessian_sub_thirdDeriv_le x (x + τ • u₀) h
    have hhold := hf2.localDualNorm_sub_le x (x + τ • u₀) h
    rw [add_sub_cancel_left, thirdDerivVec_smul_left, localNorm_smul, abs_of_pos hτ,
      hu₀_norm, mul_one] at hrem
    rw [sub_add_cancel_left, localNorm_neg, localNorm_smul, abs_of_pos hτ,
      hu₀_norm, mul_one] at hhold
    have hsum : τ • thirdDerivVec f x u₀ h =
        (gradHessian f (x + τ • u₀) h - gradHessian f x h) -
          (gradHessian f (x + τ • u₀) h - gradHessian f x h - τ • thirdDerivVec f x u₀ h) := by
      abel
    have htri : localDualNorm f x (τ • thirdDerivVec f x u₀ h) ≤
        L₂ * τ ^ γ * localNorm f x h + (L₃ / (1 + ν)) * τ ^ (1 + ν) * localNorm f x h := by
      rw [hsum]
      have h1 := hf2.hasPosDefHessian.localDualNorm_sub_le x
        (gradHessian f (x + τ • u₀) h - gradHessian f x h)
        (gradHessian f (x + τ • u₀) h - gradHessian f x h - τ • thirdDerivVec f x u₀ h)
      have hsym : localDualNorm f x (gradHessian f (x + τ • u₀) h - gradHessian f x h) =
          localDualNorm f x (gradHessian f x h - gradHessian f (x + τ • u₀) h) := by
        rw [← localDualNorm_neg, neg_sub]
      rw [hsym] at h1; linarith
    rw [localDualNorm_smul, abs_of_pos hτ] at htri
    have hdiv := div_le_div_of_nonneg_right htri hτ.le
    rw [mul_div_cancel_left₀ _ hτ.ne'] at hdiv
    refine hdiv.trans_eq ?_
    have hpow1 : τ ^ γ / τ = τ ^ (γ - 1) := (Real.rpow_sub_one hτ.ne' γ).symm
    have hpow2 : τ ^ (1 + ν) / τ = τ ^ ν := by
      rw [show (1 + ν : ℝ) = ν + 1 by ring, Real.rpow_add hτ ν 1, Real.rpow_one,
        mul_div_cancel_right₀ _ hτ.ne']
    calc (L₂ * τ ^ γ * localNorm f x h + (L₃ / (1 + ν)) * τ ^ (1 + ν) * localNorm f x h) / τ
        = (L₂ * (τ ^ γ / τ) + (L₃ / (1 + ν)) * (τ ^ (1 + ν) / τ)) * localNorm f x h := by ring
      _ = (L₂ * τ ^ (γ - 1) + (L₃ / (1 + ν)) * τ ^ ν) * localNorm f x h := by rw [hpow1, hpow2]
  suffices hu₀_bound : localDualNorm f x (thirdDerivVec f x u₀ h) ≤
      ((2 + ν) / (1 + ν)) * L₂ ^ (ν / (1 + ν - γ)) * L₃ ^ ((1 - γ) / (1 + ν - γ)) *
        localNorm f x h by
    have hu_eq : u = localNorm f x u • u₀ := by
      dsimp [u₀]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    conv_lhs => rw [hu_eq, thirdDerivVec_smul_left, localDualNorm_smul, abs_of_pos hu_pos]
    exact (mul_le_mul_of_nonneg_left hu₀_bound hu_pos.le).trans_eq (by ring)
  by_cases hh0 : localNorm f x h = 0
  · have hh_eq : h = 0 := (hf2.hasPosDefHessian.localNorm_eq_zero_iff x).mp hh0
    subst hh_eq; simp
  have hh_pos : 0 < localNorm f x h := lt_of_le_of_ne (localNorm_nonneg f x h) (Ne.symm hh0)
  rcases eq_or_lt_of_le hf2.nonneg with rfl | hL₂_pos
  · rcases eq_or_lt_of_le hf3.nu_nonneg with hν0 | hν_pos
    · rw [← hν0] at htau ⊢
      have h1γ_eq : (1 - γ) / (1 + 0 - γ) = 1 := by
        have hne : (1 : ℝ) + 0 - γ ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [zero_div, Real.rpow_zero, mul_one, h1γ_eq, Real.rpow_one]
      have h1 := htau 1 one_pos
      simp only [zero_add, add_zero, div_one, Real.one_rpow, mul_one] at h1
      nlinarith [hf3.nonneg, hh_pos]
    · rw [Real.zero_rpow (div_ne_zero hν_pos.ne' hden.ne'), mul_zero, zero_mul, zero_mul]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      by_cases hL₃0 : L₃ = 0
      · exact (htau 1 one_pos).trans (by rw [hL₃0]; norm_num; exact hε.le)
      · have hL₃_pos : 0 < L₃ := lt_of_le_of_ne hf3.nonneg (Ne.symm hL₃0)
        let τ : ℝ := (ε * (1 + ν) / (L₃ * localNorm f x h)) ^ (1 / ν)
        have hbase : 0 < ε * (1 + ν) / (L₃ * localNorm f x h) := by positivity
        have h1 := htau τ (Real.rpow_pos_of_pos hbase _)
        rw [zero_mul, zero_add] at h1
        have hpow : τ ^ ν = ε * (1 + ν) / (L₃ * localNorm f x h) := by
          dsimp [τ]; rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hν_pos.ne', Real.rpow_one]
        rw [hpow] at h1
        exact h1.trans_eq (by field_simp [h1ν.ne', hL₃_pos.ne', hh_pos.ne'])
  · rcases eq_or_lt_of_le hf3.nonneg with rfl | hL₃_pos
    · rcases eq_or_lt_of_le h1γ with h1γ0 | h1γ_pos
      · have hγ1 : γ = 1 := by linarith
        subst hγ1
        have hν_eq : ν / (1 + ν - 1) = 1 := by
          have hν_pos : 0 < ν := by linarith
          field_simp [hν_pos.ne']; ring
        rw [sub_self, zero_div, Real.rpow_zero, mul_one, hν_eq, Real.rpow_one]
        have h1 := htau 1 one_pos
        simp only [sub_self, Real.rpow_zero, mul_one, zero_div, zero_mul, add_zero] at h1
        have hcoef : 1 ≤ (2 + ν) / (1 + ν) := (one_le_div h1ν).mpr (by linarith)
        exact h1.trans (by nlinarith [mul_pos hL₂_pos hh_pos])
      · rw [Real.zero_rpow (div_ne_zero h1γ_pos.ne' hden.ne'), mul_zero, zero_mul]
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        let τ : ℝ := (L₂ * localNorm f x h / ε) ^ (1 / (1 - γ))
        have hbase : 0 < L₂ * localNorm f x h / ε := by positivity
        have h1 := htau τ (Real.rpow_pos_of_pos hbase _)
        rw [zero_div, zero_mul, add_zero] at h1
        have hpow : τ ^ (γ - 1) = ε / (L₂ * localNorm f x h) := by
          dsimp [τ]
          rw [← Real.rpow_mul hbase.le,
            show (1 / (1 - γ)) * (γ - 1) = -1 by field_simp [h1γ_pos.ne']; ring,
            Real.rpow_neg_one, inv_div]
        rw [hpow] at h1
        exact h1.trans_eq (by field_simp [hL₂_pos.ne', hh_pos.ne'])
    · let τ : ℝ := (L₂ / L₃) ^ (1 / (1 + ν - γ))
      have hratio : 0 < L₂ / L₃ := div_pos hL₂_pos hL₃_pos
      have hτ : 0 < τ := Real.rpow_pos_of_pos hratio _
      have hpow_den : τ ^ (1 + ν - γ) = L₂ / L₃ := by
        dsimp [τ]; rw [← Real.rpow_mul hratio.le, one_div_mul_cancel hden.ne', Real.rpow_one]
      have hsplit : τ ^ ν = τ ^ (1 + ν - γ) * τ ^ (γ - 1) := by
        rw [← Real.rpow_add hτ]; congr 1; ring
      have hL₂_eq : L₂ * τ ^ (γ - 1) = L₃ * τ ^ ν := by
        rw [hsplit, hpow_den]; field_simp [hL₂_pos.ne', hL₃_pos.ne']
      have hL₃_eq : L₃ * τ ^ ν = L₂ ^ (ν / (1 + ν - γ)) * L₃ ^ ((1 - γ) / (1 + ν - γ)) := by
        dsimp [τ]
        rw [← Real.rpow_mul hratio.le, Real.div_rpow hL₂_pos.le hL₃_pos.le, one_div_mul_eq_div,
          div_eq_mul_inv, ← Real.rpow_neg hL₃_pos.le, mul_left_comm]
        conv_lhs => rhs; lhs; rw [← Real.rpow_one L₃]
        rw [← Real.rpow_add hL₃_pos,
          show (1 : ℝ) + -(ν / (1 + ν - γ)) = (1 - γ) / (1 + ν - γ) by
            field_simp [hden.ne']; ring]
      have h1 := htau τ hτ
      rw [hL₂_eq, show L₃ * τ ^ ν + (L₃ / (1 + ν)) * τ ^ ν =
          ((2 + ν) / (1 + ν)) * (L₃ * τ ^ ν) by field_simp [h1ν.ne']; ring, hL₃_eq] at h1
      exact h1.trans_eq (by ring)

/-- Specialization of `localDualNorm_thirdDerivVec_le_interp` at `γ = 0`, `ν = 1`:
`‖∇^3 f(x)[u, h]‖_x^* ≤ (3 / 2) * √(L_{2, 0} * L_{3, 1}) * ‖u‖_x * ‖h‖_x`. -/
theorem localDualNorm_thirdDerivVec_le_three_halves_sqrt
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L₂ L₃ : ℝ}
    (hf2 : IsLocalHessianHolder f 0 L₂) (hf3 : IsLocalThirdDerivHolder f 1 L₃)
    (x u h : EuclideanSpace ℝ (Fin d)) :
    localDualNorm f x (thirdDerivVec f x u h) ≤
      (3 / 2 : ℝ) * Real.sqrt (L₂ * L₃) * localNorm f x u * localNorm f x h := by
  have h := localDualNorm_thirdDerivVec_le_interp hf2 hf3 (by norm_num) x u h
  refine h.trans_eq ?_
  have hcoef : ((2 + (1 : ℝ)) / (1 + 1)) = 3 / 2 := by norm_num
  have he1 : (1 : ℝ) / (1 + 1 - 0) = 1 / 2 := by norm_num
  have he2 : ((1 : ℝ) - 0) / (1 + 1 - 0) = 1 / 2 := by norm_num
  rw [hcoef, he1, he2, mul_assoc (3 / 2 : ℝ), ← Real.mul_rpow hf2.nonneg hf3.nonneg,
    ← Real.sqrt_eq_rpow]

end ThirdDerivBound

end Papers.arxiv_2405_18926
