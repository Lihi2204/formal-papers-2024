module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, "Stability and decay rate estimates for a nonlinear dispersed flow reactor
   model with boundary control", arXiv:2411.11550, https://arxiv.org/abs/2411.11550, DOI:
   https://doi.org/10.23919/ECC65951.2025.11187013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Semilinear.HilbertEnergy
public import PaperLib.Analysis.Semigroups.Semilinear.MildWellPosedness
public import Papers.arxiv_2411_11550.Semigroup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mild Solutions and Global Well-Posedness for the Nonlinear DFTR Problem

This file formalizes Section 2 (`Theorem 2.2`) and Section 4.1 (`Definition 4.1`
and `Theorem 4.2`) of `preprint.tex` (`arXiv:2411.11550`),
establishing global existence and uniqueness of mild solutions to the closed-loop semilinear DFTR
Cauchy problem `Eq. (3.6)` on `[0, T]` in `X = L²(0, l)` for every reaction order `n ≥ 0`
(in particular all `n > 0`):

* `IsDFTRMildSol`, `IsDFTRMildSolRaw`: mild solution predicate (`Definition 4.1`,
  `Eq. (4.3)`) for `dftrReaction`, and its literal unclamped version `IsDFTRMildSolRaw` when
  `0 ≤ M ≤ Cbar`.
* `dftrReaction_lipschitz_of_one_le`, `dftrReaction_lipschitz_of_lt_inf`: exact `L²` global
  Lipschitz estimates for `r` when `n ≥ 1` or when `0 < n < 1` with `M < inf \overline{C}_A`.
* `dftrReaction_continuous`: global continuity of `dftrReaction` on `L²(0, l)` for all `n ≥ 0`.
* `existsUnique_dftrMildSol_liYong`, `existsUnique_dftrMildSol_liYong_of_lt_inf`: direct
  applications of `Theorem 2.2`
  (`SemilinearEvolution.existsUnique_semilinearMildSolution_liYong`) in the globally Lipschitz
  regimes (`1 ≤ n`, and `0 ≤ n ≤ 1` with `0 < c ≤ \overline{C}_A - M`).
* `existsUnique_dftrMildSol`, `existsUnique_dftrMildSol_raw`: unconditional global mild
  well-posedness (`Theorem 4.2`) for all `n ≥ 0`, proved for `0 < n < 1` via uniform
  dissipative monotone regularizations `posRpowReg` and
  `SemilinearEvolution.existsUnique_semilinearMildSolution_of_dissipative_approx` (and specialized
  to the unclamped operator `dftrReactionRaw` whenever `0 ≤ M ≤ Cbar`).
* `dftrReaction_mu_r_counterexample_of_nonneg`, `dftrReaction_not_lipschitz_half`,
  `dftrReactionRawFun_not_dissipative_sq`: compiling counterexamples documenting why the `μ_r`
  Lipschitz bound in the proof of `Theorem 4.2` fails for `n = 1` when `l < 1`, why global
  Lipschitz continuity fails for `0 < n < 1` when `M > inf Cbar`, and why unclamped `r` fails
  dissipativity even for `n = 2` when `M > 2 * sup Cbar`.

## Source correspondence

* `preprint.tex` (`arXiv:2411.11550`, Section 2
  `Theorem 2.2`, Section 4.1 `Definition 4.1`, `Eq. (4.3)`,
  `Theorem 4.2`).

## Formalization Notes

See `README.md#formalization-notes` for the `μ_r` operator-norm error and the `0 < n < 1`
non-Lipschitz singularity in the paper's proof of `Theorem 4.2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_11550

/-! ### Mild solutions (`Definition 4.1`) -/

/-- A mild solution on `[0, T]` of the closed-loop semilinear DFTR Cauchy problem `Eq. (3.6)`
in `X = L²(0, l)` (`Definition 4.1`, `Eq. (4.3)`), defined via
`SemilinearEvolution.IsSemilinearMildSolution` for `dftrSemigroup` and `dftrReaction`. -/
@[nolint defsWithUnderscore]
def IsDFTRMildSol {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2)
    (k n M : ℝ) (hn : 0 ≤ n) (Cbar : ℝ → ℝ) (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (T : ℝ) (ξ₀ : dftrL2 l) (ξ : ℝ → dftrL2 l) : Prop :=
  SemilinearEvolution.IsSemilinearMildSolution
    (dftrSemigroup hl hDax hv hα)
    (fun _ x ↦ dftrReaction l k n M hn Cbar hC x)
    T ξ₀ ξ

/-- Equational unfolding of `IsDFTRMildSol`. -/
theorem isDFTRMildSol_def {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v)
    (hα : α ≤ 1 / 2) (k n M : ℝ) (hn : 0 ≤ n) (Cbar : ℝ → ℝ)
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (T : ℝ) (ξ₀ : dftrL2 l) (ξ : ℝ → dftrL2 l) :
    IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ =
      SemilinearEvolution.IsSemilinearMildSolution
        (dftrSemigroup hl hDax hv hα)
        (fun _ x ↦ dftrReaction l k n M hn Cbar hC x)
        T ξ₀ ξ := by
  rw [IsDFTRMildSol]

/-- Logical unfolding of `IsDFTRMildSol`. -/
@[simp, grind =]
theorem isDFTRMildSol_iff {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v)
    (hα : α ≤ 1 / 2) {k n M : ℝ} {hn : 0 ≤ n} {Cbar : ℝ → ℝ}
    {hC : ContinuousOn Cbar (Set.Icc 0 l)} {T : ℝ} {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l} :
    IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ ↔
      ContinuousOn ξ (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntegrableOn
            (fun s ↦ (dftrSemigroup hl hDax hv hα).realOperator (t - s)
              (dftrReaction l k n M hn Cbar hC (ξ s)))
            (Set.Ioc 0 t) volume ∧
          ξ t = (dftrSemigroup hl hDax hv hα).duhamel
            (fun s ↦ dftrReaction l k n M hn Cbar hC (ξ s)) ξ₀ t := by
  rw [IsDFTRMildSol, SemilinearEvolution.isSemilinearMildSolution_iff]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨inferInstance, h1, h2⟩

/-- Explicit variation-of-constants integral form `Eq. (4.3)` of `IsDFTRMildSol`. -/
theorem isDFTRMildSol_iff_integral {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v)
    (hα : α ≤ 1 / 2) {k n M : ℝ} {hn : 0 ≤ n} {Cbar : ℝ → ℝ}
    {hC : ContinuousOn Cbar (Set.Icc 0 l)} {T : ℝ} {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l} :
    IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ ↔
      ContinuousOn ξ (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          IntegrableOn
            (fun s ↦ (dftrSemigroup hl hDax hv hα).realOperator (t - s)
              (dftrReaction l k n M hn Cbar hC (ξ s)))
            (Set.Ioc 0 t) volume ∧
          ξ t = (dftrSemigroup hl hDax hv hα).realOperator t ξ₀ +
            ∫ s in Set.Ioc 0 t,
              (dftrSemigroup hl hDax hv hα).realOperator (t - s)
                (dftrReaction l k n M hn Cbar hC (ξ s)) := by
  rw [isDFTRMildSol_iff]
  simp only [StronglyContinuousSemigroup.duhamel_apply]

/-- Unclamped mild solution predicate (`Definition 4.1`, `Eq. (4.3)`) using the
literal unclamped reaction operator `dftrReactionRaw` on the physical sub-saturation regime
`0 ≤ M` and `∀ x ∈ Set.Icc 0 l, M ≤ Cbar x`. -/
@[nolint defsWithUnderscore]
def IsDFTRMildSolRaw {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v)
    (hα : α ≤ 1 / 2) (k n M : ℝ) (hn : 0 ≤ n) (hM : 0 ≤ M) (Cbar : ℝ → ℝ)
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x)
    (T : ℝ) (ξ₀ : dftrL2 l) (ξ : ℝ → dftrL2 l) : Prop :=
  SemilinearEvolution.IsSemilinearMildSolution
    (dftrSemigroup hl hDax hv hα)
    (fun _ x ↦ dftrReactionRaw l k n M hn hM Cbar hC hC_lb x)
    T ξ₀ ξ

/-- Equivalence between the literal unclamped mild solution predicate `IsDFTRMildSolRaw` and
`IsDFTRMildSol` whenever `0 ≤ M` and `∀ x ∈ Set.Icc 0 l, M ≤ Cbar x`. -/
theorem isDFTRMildSolRaw_iff_isDFTRMildSol {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) {k n M : ℝ} {hn : 0 ≤ n} {hM : 0 ≤ M} {Cbar : ℝ → ℝ}
    {hC : ContinuousOn Cbar (Set.Icc 0 l)} {hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x}
    {T : ℝ} {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l} :
    IsDFTRMildSolRaw hl hDax hv hα k n M hn hM Cbar hC hC_lb T ξ₀ ξ ↔
      IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ := by
  have hfun :
      (fun (_ : ℝ) (x : dftrL2 l) ↦ dftrReactionRaw l k n M hn hM Cbar hC hC_lb x) =
        fun _ x ↦ dftrReaction l k n M hn Cbar hC x := by
    funext _ x
    exact dftrReactionRaw_eq_dftrReaction hn hM hC hC_lb x
  rw [IsDFTRMildSolRaw, IsDFTRMildSol, hfun]

/-- Continuity of a mild solution on `[0, T]`. -/
theorem IsDFTRMildSol.continuousOn {l Dax v α k n M : ℝ} {hl : 0 < l} {hDax : 0 < Dax}
    {hv : 0 < v} {hα : α ≤ 1 / 2} {hn : 0 ≤ n} {Cbar : ℝ → ℝ}
    {hC : ContinuousOn Cbar (Set.Icc 0 l)} {T : ℝ} {ξ₀ : dftrL2 l} {ξ : ℝ → dftrL2 l}
    (hξ : IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ) :
    ContinuousOn ξ (Set.Icc 0 T) :=
  SemilinearEvolution.IsSemilinearMildSolution.continuousOn hξ

/-- A mild solution takes its initial value `ξ₀` at `t = 0` when `0 ≤ T`. -/
theorem IsDFTRMildSol.apply_zero {l Dax v α k n M : ℝ} {hl : 0 < l} {hDax : 0 < Dax}
    {hv : 0 < v} {hα : α ≤ 1 / 2} {hn : 0 ≤ n} {Cbar : ℝ → ℝ}
    {hC : ContinuousOn Cbar (Set.Icc 0 l)} {T : ℝ} (hT : 0 ≤ T) {ξ₀ : dftrL2 l}
    {ξ : ℝ → dftrL2 l} (hξ : IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ) :
    ξ 0 = ξ₀ :=
  SemilinearEvolution.IsSemilinearMildSolution.apply_zero hT hξ

/-! ### Lipschitz estimates, uniform approximation, and continuity of `dftrReaction` -/

private lemma abs_posRpow_sub_le_of_one_le {n B : ℝ} (hn : 1 ≤ n) (hB : 0 ≤ B)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ≤ B) (hy₂ : y₂ ≤ B) :
    |posRpow y₁ n - posRpow y₂ n| ≤ (n * B ^ (n - 1)) * |y₁ - y₂| := by
  let a := max y₁ 0
  let b := max y₂ 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := le_max_right _ _
  have haB : a ≤ B := max_le hy₁ hB
  have hbB : b ≤ B := max_le hy₂ hB
  have hab_max : |a - b| ≤ |y₁ - y₂| := by
    rcases le_total y₁ 0 with h1 | h1 <;> rcases le_total y₂ 0 with h2 | h2
    · simp [a, b, max_eq_right h1, max_eq_right h2]
    · rw [show a = 0 from max_eq_right h1, show b = y₂ from max_eq_left h2, zero_sub, abs_neg,
        abs_of_nonneg h2, abs_of_nonpos (by linarith)]
      linarith
    · rw [show a = y₁ from max_eq_left h1, show b = 0 from max_eq_right h2, sub_zero,
        abs_of_nonneg h1, abs_of_nonneg (by linarith)]
      linarith
    · rw [show a = y₁ from max_eq_left h1, show b = y₂ from max_eq_left h2]
  let K : ℝ≥0 := ⟨n * B ^ (n - 1), mul_nonneg (zero_le_one.trans hn) (Real.rpow_nonneg hB _)⟩
  have hdiff : ∀ x ∈ Set.Icc 0 B, DifferentiableAt ℝ (fun t : ℝ ↦ t ^ n) x := fun x _ ↦
    (Real.hasDerivAt_rpow_const (Or.inr hn)).differentiableAt
  have hbound : ∀ x ∈ Set.Icc 0 B, ‖deriv (fun t : ℝ ↦ t ^ n) x‖₊ ≤ K := fun x hx ↦ by
    rw [(Real.hasDerivAt_rpow_const (Or.inr hn)).deriv]
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (zero_le_one.trans hn) (Real.rpow_nonneg hx.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr hn))
      (zero_le_one.trans hn)
  have hlip := (convex_Icc 0 B).lipschitzOnWith_of_nnNorm_deriv_le hdiff hbound
  have hdist := hlip.dist_le_mul a ⟨ha0, haB⟩ b ⟨hb0, hbB⟩
  have hK : (K : ℝ) = n * B ^ (n - 1) := rfl
  rw [Real.dist_eq, Real.dist_eq, hK] at hdist
  rw [posRpow_def, posRpow_def]
  exact hdist.trans (mul_le_mul_of_nonneg_left hab_max K.2)

private lemma abs_rpow_sub_le_of_pos_bound {n c : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1) (hc : 0 < c)
    {y₁ y₂ : ℝ} (hy₁ : c ≤ y₁) (hy₂ : c ≤ y₂) :
    |y₁ ^ n - y₂ ^ n| ≤ (n * c ^ (n - 1)) * |y₁ - y₂| := by
  let K : ℝ≥0 := ⟨n * c ^ (n - 1), mul_nonneg hn0 (Real.rpow_nonneg hc.le _)⟩
  have hdiff : ∀ x ∈ Set.Ici c, DifferentiableAt ℝ (fun t : ℝ ↦ t ^ n) x := fun x hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hc.trans_le hx).ne')).differentiableAt
  have hbound : ∀ x ∈ Set.Ici c, ‖deriv (fun t : ℝ ↦ t ^ n) x‖₊ ≤ K := fun x hx ↦ by
    rw [(Real.hasDerivAt_rpow_const (Or.inl (hc.trans_le hx).ne')).deriv]
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hn0 (Real.rpow_nonneg (hc.trans_le hx).le _))]
    have hpow : x ^ (n - 1) ≤ c ^ (n - 1) := by
      rw [show n - 1 = -(1 - n) by ring, Real.rpow_neg (hc.trans_le hx).le,
        Real.rpow_neg hc.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc _) (Real.rpow_le_rpow hc.le hx (sub_nonneg.mpr hn1))
    exact mul_le_mul_of_nonneg_left hpow hn0
  have hlip := (convex_Ici c).lipschitzOnWith_of_nnNorm_deriv_le hdiff hbound
  have hdist := hlip.dist_le_mul y₁ hy₁ y₂ hy₂
  have hK : (K : ℝ) = n * c ^ (n - 1) := rfl
  rw [Real.dist_eq, Real.dist_eq, hK] at hdist
  exact hdist

private lemma abs_rpow_sub_le_of_le_one {n a b : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ n - b ^ n| ≤ |a - b| ^ n := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ n) (b ^ n), abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hmono : a ^ n ≤ b ^ n := Real.rpow_le_rpow ha hab hn0
  have hadd : b ^ n ≤ a ^ n + (b - a) ^ n := by
    have h := Real.rpow_add_le_add_rpow ha (sub_nonneg.mpr hab) hn0 hn1
    simpa only [add_sub_cancel] using h
  rw [abs_sub_comm (a ^ n) (b ^ n), abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

private lemma norm_lp_le_const_mul {l C : ℝ} (hC : 0 ≤ C) {f g : dftrL2 l}
    (hle : ∀ᵐ x ∂volume.restrict (Set.Ioo 0 l), ‖f x‖ ≤ C * ‖g x‖) :
    ‖f‖ ≤ C * ‖g‖ := by
  have h_ae : ∀ᵐ x ∂volume.restrict (dftrOpen l : Set ℝ), ‖f x‖ ≤ ‖(C • g) x‖ := by
    filter_upwards [hle, Lp.coeFn_smul C g] with x hx hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg hC]
    exact hx
  have h1 : ‖f‖ₑ ≤ ‖C • g‖ₑ := by
    rw [Lp.eNorm_def, Lp.eNorm_def]
    exact eLpNorm_mono_ae (Lp.aestronglyMeasurable f) h_ae
  have h2 := ENNReal.toReal_mono eNorm_ne_top h1
  rwa [toReal_eNorm f, toReal_eNorm (C • g), norm_smul, Real.norm_of_nonneg hC] at h2

/-- Global Lipschitz bound for `dftrReaction` on `L²(0, l)` when `1 ≤ n` and `|Cbar x| ≤ B` on
`[0, l]`: `‖r(ξ₁) - r(ξ₂)‖_{L²} ≤ |k| * n * (|M| + B) ^ (n - 1) * ‖ξ₁ - ξ₂‖_{L²}`.
Notice that the operator Lipschitz constant has no `l^{1/2}` factor. -/
theorem dftrReaction_lipschitz_of_one_le {l k n M B : ℝ} (hn : 1 ≤ n) (hB : 0 ≤ B)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_bdd : ∀ x ∈ Set.Icc 0 l, |Cbar x| ≤ B) (ξ₁ ξ₂ : dftrL2 l) :
    ‖dftrReaction l k n M (zero_le_one.trans hn) Cbar hC ξ₁ -
        dftrReaction l k n M (zero_le_one.trans hn) Cbar hC ξ₂‖ ≤
      (|k| * n * (|M| + B) ^ (n - 1)) * ‖ξ₁ - ξ₂‖ := by
  let L : ℝ := |k| * n * (|M| + B) ^ (n - 1)
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (abs_nonneg k) (zero_le_one.trans hn))
    (Real.rpow_nonneg (add_nonneg (abs_nonneg M) hB) _)
  refine norm_lp_le_const_mul hL0 ?_
  have hsub_r := Lp.coeFn_sub
    (dftrReaction l k n M (zero_le_one.trans hn) Cbar hC ξ₁)
    (dftrReaction l k n M (zero_le_one.trans hn) Cbar hC ξ₂)
  have hsub_ξ := Lp.coeFn_sub ξ₁ ξ₂
  filter_upwards [hsub_r, hsub_ξ,
    dftrReaction_ae_eq (zero_le_one.trans hn) hC ξ₁,
    dftrReaction_ae_eq (zero_le_one.trans hn) hC ξ₂,
    ae_restrict_mem measurableSet_Ioo] with x hsr hsξ hr1 hr2 hxI
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsr, Pi.sub_apply, hr1, hr2, hsξ, Pi.sub_apply,
    dftrReactionFun_def, dftrReactionFun_def]
  have hpt_eq :
      k * (posRpow (Cbar x) n - posRpow (sat M (ξ₁ x) + Cbar x) n) -
        k * (posRpow (Cbar x) n - posRpow (sat M (ξ₂ x) + Cbar x) n) =
      k * (posRpow (sat M (ξ₂ x) + Cbar x) n - posRpow (sat M (ξ₁ x) + Cbar x) n) := by ring
  rw [hpt_eq, abs_mul]
  have hCb : Cbar x ≤ B := (le_abs_self _).trans (hC_bdd x (Ioo_subset_Icc_self hxI))
  have h1 : sat M (ξ₂ x) + Cbar x ≤ |M| + B := add_le_add (sat_le_abs M _) hCb
  have h2 : sat M (ξ₁ x) + Cbar x ≤ |M| + B := add_le_add (sat_le_abs M _) hCb
  have hdiff := abs_posRpow_sub_le_of_one_le hn (add_nonneg (abs_nonneg M) hB) h1 h2
  have hsat_lip : |sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x)| ≤ |ξ₁ x - ξ₂ x| := by
    rw [show sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x) = sat M (ξ₂ x) - sat M (ξ₁ x) by
      ring, abs_sub_comm (ξ₁ x) (ξ₂ x)]
    exact abs_sat_sub_sat_le M (ξ₂ x) (ξ₁ x)
  calc |k| * |posRpow (sat M (ξ₂ x) + Cbar x) n - posRpow (sat M (ξ₁ x) + Cbar x) n|
      ≤ |k| * ((n * (|M| + B) ^ (n - 1)) *
          |sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x)|) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ ≤ |k| * ((n * (|M| + B) ^ (n - 1)) * |ξ₁ x - ξ₂ x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsat_lip
          (mul_nonneg (zero_le_one.trans hn)
            (Real.rpow_nonneg (add_nonneg (abs_nonneg M) hB) _))) (abs_nonneg _)
    _ = L * |ξ₁ x - ξ₂ x| := by dsimp only [L]; ring

/-- Global Lipschitz bound for `dftrReaction` in the sublinear case `0 ≤ n ≤ 1` when
`M ≥ 0` and `0 < c ≤ Cbar x - M` on `[0, l]` (i.e. saturation stays bounded away from `0`). -/
theorem dftrReaction_lipschitz_of_lt_inf {l k n M c : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hM : 0 ≤ M) (hc : 0 < c) {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_lb : ∀ x ∈ Set.Icc 0 l, c ≤ Cbar x - M) (ξ₁ ξ₂ : dftrL2 l) :
    ‖dftrReaction l k n M hn0 Cbar hC ξ₁ - dftrReaction l k n M hn0 Cbar hC ξ₂‖ ≤
      (|k| * n * c ^ (n - 1)) * ‖ξ₁ - ξ₂‖ := by
  let L : ℝ := |k| * n * c ^ (n - 1)
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (abs_nonneg k) hn0) (Real.rpow_nonneg hc.le _)
  refine norm_lp_le_const_mul hL0 ?_
  have hsub_r := Lp.coeFn_sub
    (dftrReaction l k n M hn0 Cbar hC ξ₁) (dftrReaction l k n M hn0 Cbar hC ξ₂)
  have hsub_ξ := Lp.coeFn_sub ξ₁ ξ₂
  filter_upwards [hsub_r, hsub_ξ, dftrReaction_ae_eq hn0 hC ξ₁, dftrReaction_ae_eq hn0 hC ξ₂,
    ae_restrict_mem measurableSet_Ioo] with x hsr hsξ hr1 hr2 hxI
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsr, Pi.sub_apply, hr1, hr2, hsξ, Pi.sub_apply,
    dftrReactionFun_def, dftrReactionFun_def]
  have hpt_eq :
      k * (posRpow (Cbar x) n - posRpow (sat M (ξ₁ x) + Cbar x) n) -
        k * (posRpow (Cbar x) n - posRpow (sat M (ξ₂ x) + Cbar x) n) =
      k * (posRpow (sat M (ξ₂ x) + Cbar x) n - posRpow (sat M (ξ₁ x) + Cbar x) n) := by ring
  rw [hpt_eq, abs_mul]
  have hsat_lb : ∀ w : ℝ, c ≤ sat M w + Cbar x := fun w ↦ by
    have habs : -M ≤ sat M w := (abs_le.mp (abs_sat_le hM w)).1
    linarith [hC_lb x (Ioo_subset_Icc_self hxI)]
  have h1 := hsat_lb (ξ₂ x)
  have h2 := hsat_lb (ξ₁ x)
  rw [posRpow_of_nonneg (hc.le.trans h1), posRpow_of_nonneg (hc.le.trans h2)]
  have hdiff := abs_rpow_sub_le_of_pos_bound hn0 hn1 hc h1 h2
  have hsat_lip : |sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x)| ≤ |ξ₁ x - ξ₂ x| := by
    rw [show sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x) = sat M (ξ₂ x) - sat M (ξ₁ x) by
      ring, abs_sub_comm (ξ₁ x) (ξ₂ x)]
    exact abs_sat_sub_sat_le M (ξ₂ x) (ξ₁ x)
  calc |k| * |(sat M (ξ₂ x) + Cbar x) ^ n - (sat M (ξ₁ x) + Cbar x) ^ n|
      ≤ |k| * ((n * c ^ (n - 1)) * |sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x)|) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ ≤ |k| * ((n * c ^ (n - 1)) * |ξ₁ x - ξ₂ x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsat_lip
          (mul_nonneg hn0 (Real.rpow_nonneg hc.le _))) (abs_nonneg _)
    _ = L * |ξ₁ x - ξ₂ x| := by dsimp only [L]; ring

/-! ### Monotone regularization for `0 < n ≤ 1` -/

private noncomputable def posRpowReg (δ y n : ℝ) : ℝ :=
  (max y 0 + δ) ^ n - δ ^ n

private lemma posRpowReg_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) {n : ℝ} (hn : 0 ≤ n) :
    0 ≤ posRpowReg δ y n := by
  dsimp only [posRpowReg]
  exact sub_nonneg.mpr (Real.rpow_le_rpow hδ (le_add_of_nonneg_left (le_max_right y 0)) hn)

private lemma posRpowReg_monotone {δ : ℝ} (hδ : 0 ≤ δ) (y₁ y₂ : ℝ) {n : ℝ} (hn : 0 ≤ n)
    (h : y₁ ≤ y₂) :
    posRpowReg δ y₁ n ≤ posRpowReg δ y₂ n := by
  dsimp only [posRpowReg]
  exact sub_le_sub_right (Real.rpow_le_rpow (add_nonneg (le_max_right y₁ 0) hδ)
    (add_le_add (max_le_max_right 0 h) le_rfl) hn) _

private lemma abs_posRpowReg_sub_le {δ : ℝ} (hδ : 0 < δ) {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (y₁ y₂ : ℝ) :
    |posRpowReg δ y₁ n - posRpowReg δ y₂ n| ≤ (n * δ ^ (n - 1)) * |y₁ - y₂| := by
  dsimp only [posRpowReg]
  rw [show (max y₁ 0 + δ) ^ n - δ ^ n - ((max y₂ 0 + δ) ^ n - δ ^ n) =
      (max y₁ 0 + δ) ^ n - (max y₂ 0 + δ) ^ n by ring]
  have hdiff := abs_rpow_sub_le_of_pos_bound hn0 hn1 hδ
    (le_add_of_nonneg_left (le_max_right y₁ 0)) (le_add_of_nonneg_left (le_max_right y₂ 0))
  have hsub : |max y₁ 0 + δ - (max y₂ 0 + δ)| ≤ |y₁ - y₂| := by
    rw [show max y₁ 0 + δ - (max y₂ 0 + δ) = max y₁ 0 - max y₂ 0 by ring]
    rcases le_total y₁ 0 with h1 | h1 <;> rcases le_total y₂ 0 with h2 | h2
    · simp [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_left h2]
  exact hdiff.trans (mul_le_mul_of_nonneg_left hsub
    (mul_nonneg hn0 (Real.rpow_nonneg hδ.le _)))

private lemma abs_posRpowReg_sub_posRpow_le {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ)
    {n : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1) :
    |posRpowReg δ y n - posRpow y n| ≤ δ ^ n := by
  rw [posRpowReg, posRpow_def]
  have h1 : (max y 0) ^ n ≤ (max y 0 + δ) ^ n :=
    Real.rpow_le_rpow (le_max_right y 0) (le_add_of_nonneg_right hδ) hn0
  have h2 : (max y 0 + δ) ^ n ≤ (max y 0) ^ n + δ ^ n :=
    Real.rpow_add_le_add_rpow (le_max_right y 0) hδ hn0 hn1
  rw [abs_le]
  constructor <;> linarith

private noncomputable def dftrReactionRegFun (k n M δ : ℝ) (Cbar ξ : ℝ → ℝ) (x : ℝ) : ℝ :=
  k * (posRpowReg δ (Cbar x) n - posRpowReg δ (sat M (ξ x) + Cbar x) n)

private lemma abs_dftrReactionRegFun_le {k n M δ B c : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    (hc : |c| ≤ B) (w : ℝ) :
    |k * (posRpowReg δ c n - posRpowReg δ (sat M w + c) n)| ≤
      |k| * ((max B 0 + δ) ^ n + (|M| + max B 0 + δ) ^ n) := by
  have hCb : max c 0 ≤ max B 0 :=
    max_le ((le_abs_self _).trans (hc.trans (le_max_left B 0))) (le_max_right B 0)
  have hSum_ub : max (sat M w + c) 0 ≤ |M| + max B 0 :=
    max_le (add_le_add (sat_le_abs M _) ((le_abs_self _).trans (hc.trans (le_max_left B 0))))
      (add_nonneg (abs_nonneg M) (le_max_right B 0))
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hnn1 := posRpowReg_nonneg hδ.le c hn
  have hnn2 := posRpowReg_nonneg hδ.le (sat M w + c) hn
  have hδ0 : 0 ≤ δ ^ n := Real.rpow_nonneg hδ.le n
  have h1 : posRpowReg δ c n ≤ (max B 0 + δ) ^ n := by
    dsimp only [posRpowReg]
    exact (sub_le_self _ hδ0).trans
      (Real.rpow_le_rpow (add_nonneg (le_max_right _ _) hδ.le) (add_le_add hCb le_rfl) hn)
  have h2 : posRpowReg δ (sat M w + c) n ≤ (|M| + max B 0 + δ) ^ n := by
    dsimp only [posRpowReg]
    exact (sub_le_self _ hδ0).trans (Real.rpow_le_rpow
      (add_nonneg (le_max_right (sat M w + c) 0) hδ.le)
      (add_le_add hSum_ub le_rfl) hn)
  calc |posRpowReg δ c n - posRpowReg δ (sat M w + c) n|
      ≤ |posRpowReg δ c n| + |posRpowReg δ (sat M w + c) n| := abs_sub _ _
    _ = posRpowReg δ c n + posRpowReg δ (sat M w + c) n := by
        rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    _ ≤ (max B 0 + δ) ^ n + (|M| + max B 0 + δ) ^ n := add_le_add h1 h2

private lemma memLp_dftrReactionRegFun (l k n M δ : ℝ) (hn : 0 ≤ n) (hδ : 0 < δ)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l) :
    MemLp (dftrReactionRegFun k n M δ Cbar ξ) 2 (volume.restrict (dftrOpen l : Set ℝ)) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  have hC_meas : AEStronglyMeasurable Cbar (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact (hC.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hpos_c : Continuous (fun y : ℝ ↦ posRpowReg δ y n) := by
    simp_rw [posRpowReg]
    exact (((continuous_id.max continuous_const).add continuous_const).rpow_const
      fun _ ↦ Or.inr hn).sub continuous_const
  have hsat_meas : AEStronglyMeasurable (fun x ↦ sat M (ξ x))
      (volume.restrict (dftrOpen l : Set ℝ)) :=
    (continuous_sat M).comp_aestronglyMeasurable (Lp.aestronglyMeasurable ξ)
  have h1 : AEStronglyMeasurable (fun x ↦ posRpowReg δ (Cbar x) n)
      (volume.restrict (dftrOpen l : Set ℝ)) :=
    hpos_c.comp_aestronglyMeasurable hC_meas
  have h2 : AEStronglyMeasurable (fun x ↦ posRpowReg δ (sat M (ξ x) + Cbar x) n)
      (volume.restrict (dftrOpen l : Set ℝ)) :=
    hpos_c.comp_aestronglyMeasurable (hsat_meas.add hC_meas)
  have hmeas : AEStronglyMeasurable (dftrReactionRegFun k n M δ Cbar ξ)
      (volume.restrict (dftrOpen l : Set ℝ)) :=
    (h1.sub h2).const_mul k
  have : IsFiniteMeasure (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact Real.isFiniteMeasure_restrict_Ioo 0 l
  let K : ℝ := |k| * ((max B 0 + δ) ^ n + (|M| + max B 0 + δ) ^ n)
  refine MemLp.of_bound hmeas K ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
    with x hx
  have hCb0 : |Cbar x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB x (Ioo_subset_Icc_self (coe_dftrOpen l ▸ hx))
  rw [Real.norm_eq_abs, dftrReactionRegFun]
  exact abs_dftrReactionRegFun_le hn hδ hCb0 (ξ x)

private noncomputable def dftrReactionReg (l k n M δ : ℝ) (hn : 0 ≤ n) (hδ : 0 < δ)
    (Cbar : ℝ → ℝ) (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l) : dftrL2 l :=
  (memLp_dftrReactionRegFun l k n M δ hn hδ hC ξ).toLp (dftrReactionRegFun k n M δ Cbar ξ)

private lemma dftrReactionReg_ae_eq {l k n M δ : ℝ} (hn : 0 ≤ n) (hδ : 0 < δ)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ : dftrL2 l) :
    (dftrReactionReg l k n M δ hn hδ Cbar hC ξ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 l)]
      dftrReactionRegFun k n M δ Cbar ξ :=
  (memLp_dftrReactionRegFun l k n M δ hn hδ hC ξ).coeFn_toLp

private lemma dftrReactionReg_lipschitz {l k n M δ : ℝ} (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hδ : 0 < δ) {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ₁ ξ₂ : dftrL2 l) :
    ‖dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ₁ -
        dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ₂‖ ≤
      (|k| * n * δ ^ (n - 1)) * ‖ξ₁ - ξ₂‖ := by
  let L : ℝ := |k| * n * δ ^ (n - 1)
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (abs_nonneg k) hn0) (Real.rpow_nonneg hδ.le _)
  refine norm_lp_le_const_mul hL0 ?_
  have hsub_r := Lp.coeFn_sub
    (dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ₁)
    (dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ₂)
  have hsub_ξ := Lp.coeFn_sub ξ₁ ξ₂
  filter_upwards [hsub_r, hsub_ξ, dftrReactionReg_ae_eq hn0 hδ hC ξ₁,
    dftrReactionReg_ae_eq hn0 hδ hC ξ₂] with x hsr hsξ hr1 hr2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsr, Pi.sub_apply, hr1, hr2, hsξ, Pi.sub_apply,
    dftrReactionRegFun, dftrReactionRegFun]
  have hpt_eq :
      k * (posRpowReg δ (Cbar x) n - posRpowReg δ (sat M (ξ₁ x) + Cbar x) n) -
        k * (posRpowReg δ (Cbar x) n - posRpowReg δ (sat M (ξ₂ x) + Cbar x) n) =
      k * (posRpowReg δ (sat M (ξ₂ x) + Cbar x) n -
        posRpowReg δ (sat M (ξ₁ x) + Cbar x) n) := by ring
  rw [hpt_eq, abs_mul]
  have hdiff := abs_posRpowReg_sub_le hδ hn0 hn1 (sat M (ξ₂ x) + Cbar x) (sat M (ξ₁ x) + Cbar x)
  have hsat_lip : |sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x)| ≤ |ξ₁ x - ξ₂ x| := by
    rw [show sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x) = sat M (ξ₂ x) - sat M (ξ₁ x) by
      ring, abs_sub_comm (ξ₁ x) (ξ₂ x)]
    exact abs_sat_sub_sat_le M (ξ₂ x) (ξ₁ x)
  calc |k| * |posRpowReg δ (sat M (ξ₂ x) + Cbar x) n - posRpowReg δ (sat M (ξ₁ x) + Cbar x) n|
      ≤ |k| * ((n * δ ^ (n - 1)) * |sat M (ξ₂ x) + Cbar x - (sat M (ξ₁ x) + Cbar x)|) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ ≤ |k| * ((n * δ ^ (n - 1)) * |ξ₁ x - ξ₂ x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsat_lip
          (mul_nonneg hn0 (Real.rpow_nonneg hδ.le _))) (abs_nonneg _)
    _ = L * |ξ₁ x - ξ₂ x| := by dsimp only [L]; ring

private lemma dftrReactionReg_dissipative {l k n M δ : ℝ} (hk : 0 ≤ k) (hn : 0 ≤ n)
    (hδ : 0 < δ) {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ₁ ξ₂ : dftrL2 l) :
    ⟪dftrReactionReg l k n M δ hn hδ Cbar hC ξ₁ -
        dftrReactionReg l k n M δ hn hδ Cbar hC ξ₂, ξ₁ - ξ₂⟫_ℝ ≤ 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_nonpos_of_ae ?_
  have hsub1 := Lp.coeFn_sub
    (dftrReactionReg l k n M δ hn hδ Cbar hC ξ₁)
    (dftrReactionReg l k n M δ hn hδ Cbar hC ξ₂)
  have hsub2 := Lp.coeFn_sub ξ₁ ξ₂
  filter_upwards [hsub1, hsub2, dftrReactionReg_ae_eq hn hδ hC ξ₁,
    dftrReactionReg_ae_eq hn hδ hC ξ₂] with x hs1 hs2 hr1 hr2
  rw [Real.inner_apply, hs1, hs2, Pi.sub_apply, Pi.sub_apply, hr1, hr2, dftrReactionRegFun,
    dftrReactionRegFun]
  have hpt :
      (k * (posRpowReg δ (Cbar x) n - posRpowReg δ (sat M (ξ₁ x) + Cbar x) n) -
        k * (posRpowReg δ (Cbar x) n - posRpowReg δ (sat M (ξ₂ x) + Cbar x) n)) *
        (ξ₁ x - ξ₂ x) =
      -k * ((ξ₁ x - ξ₂ x) *
        (posRpowReg δ (sat M (ξ₁ x) + Cbar x) n -
          posRpowReg δ (sat M (ξ₂ x) + Cbar x) n)) := by ring
  change _ ≤ (0 : ℝ)
  rw [hpt]
  have hmono : 0 ≤ (ξ₁ x - ξ₂ x) *
      (posRpowReg δ (sat M (ξ₁ x) + Cbar x) n - posRpowReg δ (sat M (ξ₂ x) + Cbar x) n) := by
    have hm : Monotone (fun y : ℝ ↦ posRpowReg δ (sat M y + Cbar x) n) := fun a b hab ↦
      posRpowReg_monotone hδ.le (sat M a + Cbar x) (sat M b + Cbar x) hn
        (add_le_add (sat_monotone M hab) le_rfl)
    rcases le_total (ξ₁ x) (ξ₂ x) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hm h))
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hm h))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hmono

private lemma dftrReactionReg_norm_sub_le {l k n M δ : ℝ} (hl : 0 < l) (hn0 : 0 ≤ n)
    (hn1 : n ≤ 1) (hδ : 0 < δ) {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (ξ : dftrL2 l) :
    ‖dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ - dftrReaction l k n M hn0 Cbar hC ξ‖ ≤
      2 * |k| * Real.sqrt l * δ ^ n := by
  let ε : ℝ := 2 * |k| * δ ^ n
  have hε0 : 0 ≤ ε := mul_nonneg (mul_nonneg two_pos.le (abs_nonneg k)) (Real.rpow_nonneg hδ.le _)
  have hbound : ∀ᵐ x ∂volume.restrict (dftrOpen l : Set ℝ),
      ‖(dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ -
          dftrReaction l k n M hn0 Cbar hC ξ) x‖ ≤ ε := by
    have hsub := Lp.coeFn_sub
      (dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ)
      (dftrReaction l k n M hn0 Cbar hC ξ)
    filter_upwards [hsub, dftrReactionReg_ae_eq hn0 hδ hC ξ, dftrReaction_ae_eq hn0 hC ξ]
      with x hxs hr_reg hr
    rw [Real.norm_eq_abs, hxs, Pi.sub_apply, hr_reg, hr, dftrReactionRegFun, dftrReactionFun_def]
    have hpt :
        k * (posRpowReg δ (Cbar x) n - posRpowReg δ (sat M (ξ x) + Cbar x) n) -
          k * (posRpow (Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n) =
        k * ((posRpowReg δ (Cbar x) n - posRpow (Cbar x) n) -
          (posRpowReg δ (sat M (ξ x) + Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n)) := by ring
    rw [hpt, abs_mul]
    have h1 := abs_posRpowReg_sub_posRpow_le hδ.le (Cbar x) hn0 hn1
    have h2 := abs_posRpowReg_sub_posRpow_le hδ.le (sat M (ξ x) + Cbar x) hn0 hn1
    calc |k| * |(posRpowReg δ (Cbar x) n - posRpow (Cbar x) n) -
            (posRpowReg δ (sat M (ξ x) + Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n)|
        ≤ |k| * (|posRpowReg δ (Cbar x) n - posRpow (Cbar x) n| +
            |posRpowReg δ (sat M (ξ x) + Cbar x) n - posRpow (sat M (ξ x) + Cbar x) n|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ ≤ |k| * (δ ^ n + δ ^ n) := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (abs_nonneg _)
      _ = ε := by dsimp only [ε]; ring
  have hen : ‖dftrReactionReg l k n M δ hn0 hδ Cbar hC ξ -
      dftrReaction l k n M hn0 Cbar hC ξ‖ₑ ≤
      (volume (dftrOpen l : Set ℝ)) ^ (1 / (2 : ℝ)) * ENNReal.ofReal ε := by
    rw [Lp.eNorm_def]
    have h := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hbound
    simpa only [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div] using h
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by rw [coe_dftrOpen, Real.volume_Ioo]; simp))
    ENNReal.ofReal_ne_top) hen
  have hvol : ((volume (dftrOpen l : Set ℝ)) ^ (1 / (2 : ℝ))).toReal = Real.sqrt l := by
    rw [coe_dftrOpen, Real.volume_Ioo, sub_zero, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hl.le, Real.sqrt_eq_rpow]
  rw [toReal_eNorm _, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0, hvol] at hreal
  linarith [show Real.sqrt l * ε = 2 * |k| * Real.sqrt l * δ ^ n by dsimp only [ε]; ring]

/-- **Global continuity of `dftrReaction`** on `L²(0, l)` for every `n ≥ 0` (`l > 0`). -/
theorem dftrReaction_continuous {l k n M : ℝ} (hl : 0 < l) (hn : 0 ≤ n)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) :
    Continuous (dftrReaction l k n M hn Cbar hC) := by
  by_cases hn1 : 1 ≤ n
  · obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
    let B : ℝ := max B0 0
    have hB : 0 ≤ B := le_max_right B0 0
    have hC_bdd : ∀ x ∈ Set.Icc 0 l, |Cbar x| ≤ B := fun x hx ↦
      le_trans (by simpa only [Real.norm_eq_abs] using hB0 x hx) (le_max_left B0 0)
    let L : ℝ := |k| * n * (|M| + B) ^ (n - 1)
    have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg (abs_nonneg k) hn)
      (Real.rpow_nonneg (add_nonneg (abs_nonneg M) hB) _)
    refine Metric.continuous_iff.mpr fun ξ₀ ε hε ↦ ?_
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun ξ hξ ↦ ?_⟩
    rw [dist_eq_norm] at hξ ⊢
    calc ‖dftrReaction l k n M hn Cbar hC ξ - dftrReaction l k n M hn Cbar hC ξ₀‖
        ≤ L * ‖ξ - ξ₀‖ := dftrReaction_lipschitz_of_one_le hn1 hB hC hC_bdd ξ ξ₀
      _ ≤ (L + 1) * ‖ξ - ξ₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hξ (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · have hn_le : n ≤ 1 := le_of_not_ge hn1
    rcases hn.eq_or_lt with rfl | hn_pos
    · have hzero : dftrReaction l k 0 M hn Cbar hC = 0 := by
        ext1 ξ
        apply Lp.ext
        filter_upwards [dftrReaction_ae_eq hn hC ξ,
          Lp.coeFn_zero ℝ 2 (volume.restrict (dftrOpen l : Set ℝ))] with x hx h0
        simp only [Pi.zero_apply] at h0 ⊢
        rw [hx, dftrReactionFun_def, posRpow_def, posRpow_def, Real.rpow_zero, Real.rpow_zero,
          sub_self, mul_zero, h0]
      rw [hzero]
      exact continuous_const
    · let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
      have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by positivity
      have hδ_lim : Tendsto δ atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      let F : ℕ → dftrL2 l → dftrL2 l :=
        fun m ξ ↦ dftrReactionReg l k n M (δ m) hn (hδ_pos m) Cbar hC ξ
      have hF_cont : ∀ m : ℕ, Continuous (F m) := fun m ↦ by
        let Lm : ℝ := |k| * n * (δ m) ^ (n - 1)
        have hLm0 : 0 ≤ Lm :=
          mul_nonneg (mul_nonneg (abs_nonneg k) hn) (Real.rpow_nonneg (hδ_pos m).le _)
        refine Metric.continuous_iff.mpr fun ξ₀ ε hε ↦ ?_
        refine ⟨ε / (Lm + 1), div_pos hε (by linarith), fun ξ hξ ↦ ?_⟩
        rw [dist_eq_norm] at hξ ⊢
        calc ‖F m ξ - F m ξ₀‖
            ≤ Lm * ‖ξ - ξ₀‖ := dftrReactionReg_lipschitz hn hn_le (hδ_pos m) hC ξ ξ₀
          _ ≤ (Lm + 1) * ‖ξ - ξ₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (Lm + 1) * (ε / (Lm + 1)) := mul_lt_mul_of_pos_left hξ (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      have hε_lim : Tendsto (fun m : ℕ ↦ 2 * |k| * Real.sqrt l * (δ m) ^ n) atTop (𝓝 0) := by
        have hpow : Tendsto (fun m : ℕ ↦ (δ m) ^ n) atTop (𝓝 0) := by
          have hcont : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝 0) (𝓝 ((0 : ℝ) ^ n)) :=
            (continuous_id.rpow_const fun (_ : ℝ) ↦ Or.inr hn).continuousAt.tendsto
          rw [Real.zero_rpow hn_pos.ne'] at hcont
          exact hcont.comp hδ_lim
        simpa only [mul_zero] using hpow.const_mul (2 * |k| * Real.sqrt l)
      have hunif : TendstoUniformly F (dftrReaction l k n M hn Cbar hC) atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        filter_upwards [hε_lim.eventually_lt_const hε] with m hm ξ
        rw [dist_comm, dist_eq_norm]
        exact (dftrReactionReg_norm_sub_le hl hn hn_le (hδ_pos m) hC ξ).trans_lt hm
      exact hunif.continuous (Eventually.of_forall hF_cont).frequently

/-! ### Global mild well-posedness (`Theorem 4.2`) -/

/-- **Li--Yong Lipschitz mild well-posedness (`Theorem 2.2` / `Theorem 4.2` for
`1 ≤ n`)**: when `1 ≤ n`, `dftrReaction` is globally Lipschitz on `L²(0, l)` and
`Theorem 2.2` (`SemilinearEvolution.existsUnique_semilinearMildSolution_liYong`) yields a
unique mild solution on `[0, T]` for every `ξ₀ ∈ L²(0, l)` and `T ≥ 0`. -/
theorem existsUnique_dftrMildSol_liYong {l Dax v α k n M T : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) (hn : 1 ≤ n) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ₀ : dftrL2 l) :
    ∃ ξ : ℝ → dftrL2 l,
      IsDFTRMildSol hl hDax hv hα k n M (zero_le_one.trans hn) Cbar hC T ξ₀ ξ ∧
      ∀ η : ℝ → dftrL2 l,
        IsDFTRMildSol hl hDax hv hα k n M (zero_le_one.trans hn) Cbar hC T ξ₀ η →
          Set.EqOn η ξ (Set.Icc 0 T) := by
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
  let B : ℝ := max B0 0
  have hB : 0 ≤ B := le_max_right B0 0
  have hC_bdd : ∀ x ∈ Set.Icc 0 l, |Cbar x| ≤ B := fun x hx ↦
    le_trans (by simpa only [Real.norm_eq_abs] using hB0 x hx) (le_max_left B0 0)
  let L : ℝ := |k| * n * (|M| + B) ^ (n - 1)
  have hcont := dftrReaction_continuous (k := k) (M := M) hl (zero_le_one.trans hn) hC
  refine SemilinearEvolution.existsUnique_semilinearMildSolution_liYong
    (dftrSemigroup hl hDax hv hα) hT (μ := fun _ ↦ L)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_ ?_ ?_ ξ₀
  · intro u
    exact (hcont.comp (u.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc)
        _))).aestronglyMeasurable
  · intro _ _ x₁ x₂
    exact dftrReaction_lipschitz_of_one_le hn hB hC hC_bdd x₁ x₂
  · intro _ _
    rw [dftrReaction_zero (zero_le_one.trans hn) hM hC, norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg k) (zero_le_one.trans hn))
      (Real.rpow_nonneg (add_nonneg (abs_nonneg M) hB) _)

/-- **Li--Yong Lipschitz mild well-posedness in the sub-saturation regime (`0 ≤ n ≤ 1`,
`0 < c ≤ Cbar x - M`)**: when saturation keeps concentrations bounded away from `0` by `c > 0`,
`dftrReaction` is globally Lipschitz with constant `|k| n c^{n - 1}`
(`dftrReaction_lipschitz_of_lt_inf`), so `Theorem 2.2`
(`SemilinearEvolution.existsUnique_semilinearMildSolution_liYong`) applies directly. -/
theorem existsUnique_dftrMildSol_liYong_of_lt_inf {l Dax v α k n M c T : ℝ} (hl : 0 < l)
    (hDax : 0 < Dax) (hv : 0 < v) (hα : α ≤ 1 / 2) (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hM : 0 ≤ M) (hc : 0 < c) (hT : 0 ≤ T) {Cbar : ℝ → ℝ}
    (hC : ContinuousOn Cbar (Set.Icc 0 l)) (hC_lb : ∀ x ∈ Set.Icc 0 l, c ≤ Cbar x - M)
    (ξ₀ : dftrL2 l) :
    ∃ ξ : ℝ → dftrL2 l,
      IsDFTRMildSol hl hDax hv hα k n M hn0 Cbar hC T ξ₀ ξ ∧
      ∀ η : ℝ → dftrL2 l,
        IsDFTRMildSol hl hDax hv hα k n M hn0 Cbar hC T ξ₀ η →
          Set.EqOn η ξ (Set.Icc 0 T) := by
  let L : ℝ := |k| * n * c ^ (n - 1)
  have hcont := dftrReaction_continuous (k := k) (M := M) hl hn0 hC
  refine SemilinearEvolution.existsUnique_semilinearMildSolution_liYong
    (dftrSemigroup hl hDax hv hα) hT (μ := fun _ ↦ L)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_ ?_ ?_ ξ₀
  · intro u
    exact (hcont.comp (u.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc)
        _))).aestronglyMeasurable
  · intro _ _ x₁ x₂
    exact dftrReaction_lipschitz_of_lt_inf hn0 hn1 hM hc hC hC_lb x₁ x₂
  · intro _ _
    rw [dftrReaction_zero hn0 hM hC, norm_zero]
    exact mul_nonneg (mul_nonneg (abs_nonneg k) hn0) (Real.rpow_nonneg hc.le _)

/-- **`Theorem 4.2` (`preprint.tex`, Section 4.1)**: for all `l > 0`, `D_ax > 0`, `v > 0`,
`α ≤ 1 / 2`, `k ≥ 0`, `n ≥ 0` (covering every `n > 0`), `M : ℝ`, continuous `\overline{C}_A` on
`[0, l]`, `T ≥ 0`, and initial state `ξ₀ ∈ L²(0, l)`, there exists a unique mild solution of
`Eq. (3.6)` on `[0, T]` in the sense of `Definition 4.1`.

For `n ≥ 1`, global Lipschitz continuity yields the result via `Theorem 2.2`; for
`0 < n < 1`, where `r` is non-Lipschitz when `M > inf \overline{C}_A`, we prove existence and
uniqueness via uniform dissipative monotone regularizations `posRpowReg` and
`SemilinearEvolution.existsUnique_semilinearMildSolution_of_dissipative_approx`. -/
theorem existsUnique_dftrMildSol {l Dax v α k n M T : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) (hk : 0 ≤ k) (hn : 0 ≤ n) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l)) (ξ₀ : dftrL2 l) :
    ∃ ξ : ℝ → dftrL2 l,
      IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ ξ ∧
      ∀ η : ℝ → dftrL2 l, IsDFTRMildSol hl hDax hv hα k n M hn Cbar hC T ξ₀ η →
        Set.EqOn η ξ (Set.Icc 0 T) := by
  by_cases hn1 : 1 ≤ n
  · obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hC
    let B : ℝ := max B0 0
    have hB : 0 ≤ B := le_max_right B0 0
    have hC_bdd : ∀ x ∈ Set.Icc 0 l, |Cbar x| ≤ B := fun x hx ↦
      le_trans (by simpa only [Real.norm_eq_abs] using hB0 x hx) (le_max_left B0 0)
    exact SemilinearEvolution.existsUnique_semilinearMildSolution_of_lipschitz
      (dftrSemigroup hl hDax hv hα) (dftrReaction_lipschitz_of_one_le hn1 hB hC hC_bdd) hT ξ₀
  · have hn_le : n ≤ 1 := le_of_not_ge hn1
    rcases hn.eq_or_lt with rfl | hn_pos
    · have hlip : ∀ x₁ x₂ : dftrL2 l,
          ‖dftrReaction l k 0 M hn Cbar hC x₁ - dftrReaction l k 0 M hn Cbar hC x₂‖ ≤
            (0 : ℝ) * ‖x₁ - x₂‖ := by
        intro x₁ x₂
        have heq : dftrReaction l k 0 M hn Cbar hC x₁ =
            dftrReaction l k 0 M hn Cbar hC x₂ := by
          apply Lp.ext
          filter_upwards [dftrReaction_ae_eq hn hC x₁, dftrReaction_ae_eq hn hC x₂]
            with x h1 h2
          rw [h1, h2]
          simp only [dftrReactionFun_def, posRpow_def, Real.rpow_zero, sub_self, mul_zero]
        rw [heq, sub_self, norm_zero, zero_mul]
      exact SemilinearEvolution.existsUnique_semilinearMildSolution_of_lipschitz
        (dftrSemigroup hl hDax hv hα) hlip hT ξ₀
    · let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
      have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by positivity
      have hδ_lim : Tendsto δ atTop (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      let fn : ℕ → ℝ → dftrL2 l → dftrL2 l :=
        fun m _ x ↦ dftrReactionReg l k n M (δ m) hn (hδ_pos m) Cbar hC x
      let L : ℕ → ℝ := fun m ↦ |k| * n * (δ m) ^ (n - 1)
      let ε : ℕ → ℝ := fun m ↦ 2 * |k| * Real.sqrt l * (δ m) ^ n
      have hf_cont : ContinuousOn (fun p : ℝ × dftrL2 l ↦ dftrReaction l k n M hn Cbar hC p.2)
          (Set.Icc 0 T ×ˢ Set.univ) :=
        ((dftrReaction_continuous hl hn hC).comp continuous_snd).continuousOn
      have hfn_cont : ∀ m : ℕ,
          ContinuousOn (fun p : ℝ × dftrL2 l ↦ fn m p.1 p.2) (Set.Icc 0 T ×ˢ Set.univ) :=
        fun m ↦ by
          have hLip := dftrReactionReg_lipschitz (l := l) (k := k) (M := M) hn hn_le (hδ_pos m) hC
          have hc : Continuous (fun x : dftrL2 l ↦
              dftrReactionReg l k n M (δ m) hn (hδ_pos m) Cbar hC x) := by
            refine Metric.continuous_iff.mpr fun ξ₁ η hη ↦ ?_
            refine ⟨η / (L m + 1), div_pos hη (by
              have hLm0 : 0 ≤ L m :=
                mul_nonneg (mul_nonneg (abs_nonneg k) hn) (Real.rpow_nonneg (hδ_pos m).le _)
              linarith), fun ξ₂ hξ₂ ↦ ?_⟩
            rw [dist_eq_norm] at hξ₂ ⊢
            have hLm0 : 0 ≤ L m :=
              mul_nonneg (mul_nonneg (abs_nonneg k) hn) (Real.rpow_nonneg (hδ_pos m).le _)
            calc ‖dftrReactionReg l k n M (δ m) hn (hδ_pos m) Cbar hC ξ₂ -
                    dftrReactionReg l k n M (δ m) hn (hδ_pos m) Cbar hC ξ₁‖
                ≤ L m * ‖ξ₂ - ξ₁‖ := hLip ξ₂ ξ₁
              _ ≤ (L m + 1) * ‖ξ₂ - ξ₁‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
              _ < (L m + 1) * (η / (L m + 1)) := mul_lt_mul_of_pos_left hξ₂ (by linarith)
              _ = η := mul_div_cancel₀ η (by linarith)
          exact (hc.comp continuous_snd).continuousOn
      have hε_lim : Tendsto ε atTop (𝓝 0) := by
        have hpow : Tendsto (fun m : ℕ ↦ (δ m) ^ n) atTop (𝓝 0) := by
          have hcont : Tendsto (fun x : ℝ ↦ x ^ n) (𝓝 0) (𝓝 ((0 : ℝ) ^ n)) :=
            (continuous_id.rpow_const fun (_ : ℝ) ↦ Or.inr hn).continuousAt.tendsto
          rw [Real.zero_rpow hn_pos.ne'] at hcont
          exact hcont.comp hδ_lim
        simpa only [ε, mul_zero] using hpow.const_mul (2 * |k| * Real.sqrt l)
      have hmain := SemilinearEvolution.existsUnique_semilinearMildSolution_of_dissipative_approx
        (dftrContractionSemigroup hl hDax hv hα) hT hf_cont hfn_cont
        (fun m _ _ x₁ x₂ ↦ dftrReactionReg_lipschitz hn hn_le (hδ_pos m) hC x₁ x₂)
        (fun m _ _ x₁ x₂ ↦ dftrReactionReg_dissipative hk hn (hδ_pos m) hC x₁ x₂)
        hε_lim (fun m _ _ x ↦ dftrReactionReg_norm_sub_le hl hn hn_le (hδ_pos m) hC x) ξ₀
      simpa only [IsDFTRMildSol, dftrSemigroup_def] using hmain

/-- **Literal unclamped `Theorem 4.2`**: whenever `0 ≤ M` and `∀ x ∈ Set.Icc 0 l, M ≤ Cbar x`
(so `sat M (ξ x) + Cbar x ≥ 0` everywhere on `[0, l]`), there exists a unique mild solution of
`Eq. (3.6)` for the literal unclamped operator `dftrReactionRaw`. -/
theorem existsUnique_dftrMildSol_raw {l Dax v α k n M T : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α ≤ 1 / 2) (hk : 0 ≤ k) (hn : 0 ≤ n) (hM : 0 ≤ M) (hT : 0 ≤ T)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_lb : ∀ x ∈ Set.Icc 0 l, M ≤ Cbar x) (ξ₀ : dftrL2 l) :
    ∃ ξ : ℝ → dftrL2 l,
      IsDFTRMildSolRaw hl hDax hv hα k n M hn hM Cbar hC hC_lb T ξ₀ ξ ∧
      ∀ η : ℝ → dftrL2 l,
        IsDFTRMildSolRaw hl hDax hv hα k n M hn hM Cbar hC hC_lb T ξ₀ η →
          Set.EqOn η ξ (Set.Icc 0 T) := by
  obtain ⟨ξ, hξ, huniq⟩ := existsUnique_dftrMildSol hl hDax hv hα hk hn hT hC ξ₀
  refine ⟨ξ, (isDFTRMildSolRaw_iff_isDFTRMildSol hl hDax hv hα).mpr hξ, fun η hη ↦ ?_⟩
  exact huniq η ((isDFTRMildSolRaw_iff_isDFTRMildSol hl hDax hv hα).mp hη)

/-! ### Compiling counterexamples to the `μ_r` Lipschitz proof in `Theorem 4.2` -/

private noncomputable def dftrConstL2 (l c : ℝ) : dftrL2 l :=
  have : IsFiniteMeasure (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact Real.isFiniteMeasure_restrict_Ioo 0 l
  (memLp_const c).toLp (fun _ ↦ c)

private lemma dftrConstL2_ae_eq (l c : ℝ) :
    (dftrConstL2 l c : ℝ → ℝ) =ᵐ[volume.restrict (dftrOpen l : Set ℝ)] fun _ ↦ c := by
  have : IsFiniteMeasure (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact Real.isFiniteMeasure_restrict_Ioo 0 l
  exact (memLp_const c).coeFn_toLp

private lemma dftrConstL2_norm {l c : ℝ} (hl : 0 < l) :
    ‖dftrConstL2 l c‖ = |c| * Real.sqrt l := by
  have : IsFiniteMeasure (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact Real.isFiniteMeasure_restrict_Ioo 0 l
  have hne : volume.restrict (dftrOpen l : Set ℝ) ≠ 0 := by
    rw [coe_dftrOpen, Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    simp [hl]
  rw [dftrConstL2, Lp.norm_toLp, eLpNorm_const c two_ne_zero hne]
  simp only [Measure.restrict_apply_univ, coe_dftrOpen, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c),
    ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hl.le, Real.sqrt_eq_rpow]

/-- **Counterexample 1 to the `μ_r` bound in the proof of `Theorem 4.2`**: whenever `n = 1`,
`0 < l < 1`, `0 < k`, `0 < M`, and `Cbar` is continuous and nonnegative on `[0, l]` (in
particular for any genuine `n = 1` steady state of `Eq. (3.2)` on `(0, l)`), the paper's
constant `μ_r := k * 1 * √l * (M + sup Cbar)^{1 - 1} = k √l` strictly underestimates the actual
`L²`-Lipschitz ratio `k` achieved by nonzero constant deviations `ξ₁ ≡ M`, `ξ₂ ≡ 0`. -/
theorem dftrReaction_mu_r_counterexample_of_nonneg {l k M B : ℝ} (hl : 0 < l) (hl1 : l < 1)
    (hk : 0 < k) (hM : 0 < M) {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x) :
    let μ_r : ℝ := k * 1 * Real.sqrt l * (M + B) ^ ((1 : ℝ) - 1)
    ∃ ξ₁ ξ₂ : dftrL2 l,
      μ_r * ‖ξ₁ - ξ₂‖ <
        ‖dftrReaction l k 1 M zero_le_one Cbar hC ξ₁ -
          dftrReaction l k 1 M zero_le_one Cbar hC ξ₂‖ := by
  intro μ_r
  refine ⟨dftrConstL2 l M, 0, ?_⟩
  have hr₁ : dftrReaction l k 1 M zero_le_one Cbar hC (dftrConstL2 l M) =
      dftrConstL2 l (-k * M) := by
    apply Lp.ext
    filter_upwards [dftrReaction_ae_eq zero_le_one hC (dftrConstL2 l M),
      dftrConstL2_ae_eq l M, dftrConstL2_ae_eq l (-k * M),
      ae_restrict_mem measurableSet_Ioo] with x hx hxM hxm hxI
    rw [hx, dftrReactionFun_def, hxM, hxm]
    have hCb : 0 ≤ Cbar x := hC_nn x (Ioo_subset_Icc_self hxI)
    rw [sat_eq_self_of_abs_le (by rw [abs_of_pos hM]), posRpow_of_nonneg hCb,
      posRpow_of_nonneg (add_nonneg hM.le hCb), Real.rpow_one, Real.rpow_one]
    ring
  have hr₂ : dftrReaction l k 1 M zero_le_one Cbar hC 0 = 0 :=
    dftrReaction_zero zero_le_one hM.le hC
  rw [sub_zero, hr₁, hr₂, sub_zero, dftrConstL2_norm hl, dftrConstL2_norm hl, abs_of_pos hM,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hM.le)]
  have hneg : -(-k * M) * Real.sqrt l = k * M * Real.sqrt l := by ring
  rw [hneg]
  have hμ : μ_r = k * Real.sqrt l := by
    dsimp only [μ_r]
    rw [sub_self, Real.rpow_zero, mul_one, mul_one]
  have hsqrt_lt : Real.sqrt l < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hpos : 0 < k * (M * Real.sqrt l) := mul_pos hk (mul_pos hM (Real.sqrt_pos.mpr hl))
  rw [hμ]
  calc (k * Real.sqrt l) * (M * Real.sqrt l)
      = Real.sqrt l * (k * (M * Real.sqrt l)) := by ring
    _ < 1 * (k * (M * Real.sqrt l)) := mul_lt_mul_of_pos_right hsqrt_lt hpos
    _ = k * M * Real.sqrt l := by ring

/-- **Counterexample 2 to global Lipschitz continuity for `0 < n < 1`**: whenever `n = 1 / 2`,
`k > 0`, `l > 0`, `Cbar` is continuous on `[0, l]` with `0 ≤ Cbar x ≤ B` on `[0, l]`, and
`B < M` (i.e. `M > sup Cbar` — realized on genuine positive steady states `IsSteadyState` with
large saturation threshold `M`), `dftrReaction` fails to satisfy any global Lipschitz bound on
`L²(0, l)`. -/
theorem dftrReaction_not_lipschitz_half {l k M B : ℝ} (hl : 0 < l) (hk : 0 < k) (hBM : B < M)
    {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x) (hC_bdd : ∀ x ∈ Set.Icc 0 l, Cbar x ≤ B) :
    ¬ ∃ L : ℝ, ∀ ξ₁ ξ₂ : dftrL2 l,
      ‖dftrReaction l k (1 / 2) M (by norm_num) Cbar hC ξ₁ -
          dftrReaction l k (1 / 2) M (by norm_num) Cbar hC ξ₂‖ ≤
        L * ‖ξ₁ - ξ₂‖ := by
  rintro ⟨L, hL⟩
  have hM : 0 < M := lt_of_le_of_lt ((hC_nn 0 (left_mem_Icc.mpr hl.le)).trans
    (hC_bdd 0 (left_mem_Icc.mpr hl.le))) hBM
  let K : ℝ := max L 0 + 1
  let δ : ℝ := min (M - B) (k ^ 2 / (4 * K ^ 2))
  have hKpos : 0 < K := by positivity
  have hδpos : 0 < δ := lt_min (sub_pos.mpr hBM) (by positivity)
  have hδMB : δ ≤ M - B := min_le_left _ _
  have hδ_small : 4 * K ^ 2 * δ ≤ k ^ 2 := by
    have h1 : δ ≤ k ^ 2 / (4 * K ^ 2) := min_le_right _ _
    calc 4 * K ^ 2 * δ ≤ 4 * K ^ 2 * (k ^ 2 / (4 * K ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k ^ 2 := by field_simp
  have hC_meas : AEStronglyMeasurable Cbar (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact (hC.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have : IsFiniteMeasure (volume.restrict (dftrOpen l : Set ℝ)) := by
    rw [coe_dftrOpen]
    exact Real.isFiniteMeasure_restrict_Ioo 0 l
  have hξ₁_mem : MemLp (fun x ↦ -Cbar x + δ) 2 (volume.restrict (dftrOpen l : Set ℝ)) := by
    refine MemLp.of_bound (hC_meas.neg.add aestronglyMeasurable_const) (max B 0 + δ) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
      with x hx
    have hxI : x ∈ Set.Icc 0 l := Ioo_subset_Icc_self hx
    have h1 : 0 ≤ Cbar x := hC_nn x hxI
    have h2 : Cbar x ≤ B := hC_bdd x hxI
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [le_max_left B 0, hδpos]
    · linarith [le_max_right B 0]
  have hξ₂_mem : MemLp (fun x ↦ -Cbar x) 2 (volume.restrict (dftrOpen l : Set ℝ)) := by
    refine MemLp.of_bound hC_meas.neg (max B 0) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
      with x hx
    have hxI : x ∈ Set.Icc 0 l := Ioo_subset_Icc_self hx
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (hC_nn x hxI)]
    exact (hC_bdd x hxI).trans (le_max_left B 0)
  let ξ₁ : dftrL2 l := hξ₁_mem.toLp (fun x ↦ -Cbar x + δ)
  let ξ₂ : dftrL2 l := hξ₂_mem.toLp (fun x ↦ -Cbar x)
  have hdiff_ξ : ξ₁ - ξ₂ = dftrConstL2 l δ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ξ₁ ξ₂, hξ₁_mem.coeFn_toLp, hξ₂_mem.coeFn_toLp,
      dftrConstL2_ae_eq l δ] with x hxs hx1 hx2 hxc
    rw [hxs, Pi.sub_apply, hx1, hx2, hxc]
    ring
  have hdiff_r :
      dftrReaction l k (1 / 2) M (by norm_num) Cbar hC ξ₁ -
        dftrReaction l k (1 / 2) M (by norm_num) Cbar hC ξ₂ = dftrConstL2 l (-k * Real.sqrt δ) := by
    apply Lp.ext
    filter_upwards
      [Lp.coeFn_sub
        (dftrReaction l k (1 / 2) M (by norm_num) Cbar hC ξ₁)
        (dftrReaction l k (1 / 2) M (by norm_num) Cbar hC ξ₂),
      dftrReaction_ae_eq (k := k) (n := 1 / 2) (M := M) (by norm_num) hC ξ₁,
      dftrReaction_ae_eq (k := k) (n := 1 / 2) (M := M) (by norm_num) hC ξ₂,
      hξ₁_mem.coeFn_toLp, hξ₂_mem.coeFn_toLp, dftrConstL2_ae_eq l (-k * Real.sqrt δ),
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (dftrOpen l : Set ℝ))]
      with x hxs hr1 hr2 hx1 hx2 hxc hxI
    have hxIcc : x ∈ Set.Icc 0 l := by
      rw [coe_dftrOpen] at hxI
      exact Ioo_subset_Icc_self hxI
    have hC0 : 0 ≤ Cbar x := hC_nn x hxIcc
    have hCB : Cbar x ≤ B := hC_bdd x hxIcc
    have hs1 : |-Cbar x + δ| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
    have hs2 : |-Cbar x| ≤ M := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [hxs, Pi.sub_apply, hr1, hr2, dftrReactionFun_def, dftrReactionFun_def, hx1, hx2, hxc,
      sat_eq_self_of_abs_le hs1, sat_eq_self_of_abs_le hs2]
    rw [show -Cbar x + δ + Cbar x = δ by ring, show -Cbar x + Cbar x = 0 by ring,
      posRpow_of_nonpos le_rfl (by norm_num), posRpow_of_nonneg hδpos.le, Real.sqrt_eq_rpow]
    ring
  have hbound := hL ξ₁ ξ₂
  rw [hdiff_r, hdiff_ξ, dftrConstL2_norm hl, dftrConstL2_norm hl,
    abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (Real.sqrt_nonneg _)),
    abs_of_pos hδpos] at hbound
  have hneg_l : -(-k * Real.sqrt δ) * Real.sqrt l = k * Real.sqrt δ * Real.sqrt l := by ring
  rw [hneg_l] at hbound
  have hsqrt_l : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have h1 : k * Real.sqrt δ ≤ L * δ := by nlinarith [hbound, hsqrt_l]
  have h2 : k * Real.sqrt δ ≤ K * δ :=
    h1.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left L 0]) hδpos.le)
  have h3 : (k * Real.sqrt δ) ^ 2 ≤ (K * δ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hk.le (Real.sqrt_nonneg _)) h2 2
  rw [mul_pow, Real.sq_sqrt hδpos.le, mul_pow] at h3
  have h4 : 4 * K ^ 2 * δ ^ 2 ≤ K ^ 2 * δ ^ 2 := by
    calc 4 * K ^ 2 * δ ^ 2 = (4 * K ^ 2 * δ) * δ := by ring
      _ ≤ k ^ 2 * δ := mul_le_mul_of_nonneg_right hδ_small hδpos.le
      _ ≤ K ^ 2 * δ ^ 2 := h3
  have hpos_kd : 0 < K ^ 2 * δ ^ 2 := by positivity
  linarith

/-- **Negative-concentration base witness for unclamped `r(ξ)` when `M > inf Cbar`**:
whenever `0 ≤ M`, `B < M`, and `Cbar x ≤ B` on `[0, l]`, the constant perturbation `ξ ≡ -M`
yields `sat M (ξ x) + Cbar x < 0` everywhere on `[0, l]`, so fractional real powers
`(sat M (ξ x) + Cbar x)^n` (e.g. `n = 1 / 2`) fall outside `[0, ∞)` without clamping. -/
theorem dftrReactionRawFun_neg_base_of_gt_inf {M B l : ℝ} (hM : 0 ≤ M) (hBM : B < M)
    {Cbar : ℝ → ℝ} (hC_bdd : ∀ x ∈ Set.Icc 0 l, Cbar x ≤ B) {x : ℝ} (hx : x ∈ Set.Icc 0 l) :
    sat M (-M) + Cbar x < 0 := by
  have hsat : sat M (-M) = -M := sat_eq_self_of_abs_le (by rw [abs_neg, abs_of_nonneg hM])
  linarith [hC_bdd x hx]

/-- **Dissipativity counterexample to unclamped `r(ξ)` when `M > 2 * sup Cbar`**: even for
integer order `n = 2` (Section 5, Table 1), whenever `l > 0`, `k > 0`, `0 ≤ Cbar x ≤ B` on
`[0, l]`, and `2 * B < M`, the literal unclamped formula `dftrReactionRawFun k 2 M Cbar`
violates dissipativity at `ξ ≡ -M`, yielding `0 < ⟪r_raw(ξ), ξ⟫_{L²}`. Thus either
`M ≤ inf Cbar` or clamping negative concentrations (`posRpow`) is necessary for dissipativity and
`Theorem 4.3` in the abstract `L²` formulation. -/
theorem dftrReactionRawFun_not_dissipative_sq {l k M B : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hBM : 2 * B < M) {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 l))
    (hC_nn : ∀ x ∈ Set.Icc 0 l, 0 ≤ Cbar x) (hC_bdd : ∀ x ∈ Set.Icc 0 l, Cbar x ≤ B) :
    0 < ∫ x in Set.Ioo 0 l,
      dftrReactionRawFun k 2 M Cbar (fun _ ↦ -M) x * (-M) := by
  have hB_nn : 0 ≤ B := (hC_nn 0 (left_mem_Icc.mpr hl.le)).trans (hC_bdd 0 (left_mem_Icc.mpr hl.le))
  have hM : 0 < M := by linarith
  have hsat : sat M (-M) = -M := sat_eq_self_of_abs_le (by rw [abs_neg, abs_of_pos hM])
  let c : ℝ := k * M ^ 2 * (M - 2 * B)
  have hc_pos : 0 < c := by
    have : 0 < M - 2 * B := sub_pos.mpr hBM
    positivity
  have hpt : ∀ x, dftrReactionRawFun k 2 M Cbar (fun _ ↦ -M) x * (-M) =
      k * M ^ 2 * (M - 2 * Cbar x) := fun x ↦ by
    rw [dftrReactionRawFun_def, hsat, Real.rpow_two, Real.rpow_two]
    ring
  simp_rw [hpt]
  have hcont : ContinuousOn (fun x ↦ k * M ^ 2 * (M - 2 * Cbar x)) (Set.Icc 0 l) :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hC))
  have hint : IntegrableOn (fun x ↦ k * M ^ 2 * (M - 2 * Cbar x)) (Set.Ioo 0 l) volume :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hbound : ∀ x ∈ Set.Ioo 0 l, c ≤ k * M ^ 2 * (M - 2 * Cbar x) := fun x hx ↦ by
    have hle : M - 2 * B ≤ M - 2 * Cbar x := by linarith [hC_bdd x (Ioo_subset_Icc_self hx)]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo 0 l) volume :=
    integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hmono : (∫ _ in Set.Ioo 0 l, c) ≤ ∫ x in Set.Ioo 0 l, k * M ^ 2 * (M - 2 * Cbar x) :=
    setIntegral_mono_on hint_const hint measurableSet_Ioo hbound
  have hconst_val : (∫ _ in Set.Ioo 0 l, c) = l * c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hl.le]
  rw [hconst_val] at hmono
  exact lt_of_lt_of_le (mul_pos hl hc_pos) hmono

end Papers.arxiv_2411_11550

end
