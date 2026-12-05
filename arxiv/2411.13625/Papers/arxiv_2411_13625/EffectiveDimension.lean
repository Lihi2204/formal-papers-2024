module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer, "Partition function approach
   to non-Gaussian likelihoods: information theory and state variables for Bayesian inference",
   arXiv:2411.13625 (v1), https://arxiv.org/abs/2411.13625, DOI:
   https://doi.org/10.33232/001c.131858. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13625.GaussianThermodynamics
public import Mathlib.Data.Fintype.Perm

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Effective Dimensionality and Weakly Non-Gaussian Wick Expansion

Formalizes Section 7 (`sect_effective_dimension`, `partition_info_new.tex`, lines 644–714,
Eqs. (76)–(87)) of `arXiv:2411.13625v1` under standard Lean axioms.

## Main declarations

* `gaussianPartitionBeta`, `gaussianPartitionBeta_inv_temp`: Gaussian Bayes partition function
  `Z_G[β, J] = √((2 π / β)^n) exp((β / 2) Jᵀ F⁻¹ J)` parameterized by inverse temperature `β`.
* `hasDerivAt_log_gaussianPartitionBeta_zero`, `hasDerivAt_deriv_log_gaussianPartitionBeta_zero`,
  `abs_deriv_log_gaussianPartitionBeta_one`, `gaussianInternalEnergy_one`: first and second
  `β`-derivatives of `ln Z_G[β, 0]` at `β = 1` equal to `n / 2` in magnitude (Eqs. (76)–(77)).
* `betaHeatCapacity`, `effectiveDimension`, `betaHeatCapacity_gaussian`,
  `effectiveDimension_gaussian`, `effectiveDimension_mul`: heat capacity analogue
  `C = β^2 ∂_β^2 ln Z` and effective dimension `n_eff = 2 C` recovering `n` for Gaussians
  (Eqs. (78)–(79), (83)).
* `PairPartition`, `iteratedLineDeriv`, `wickPairingSum`,
  `iteratedLineDeriv_exp_quad_zero_odd`, `iteratedLineDeriv_exp_quad_zero_even`: combinatorial
  pair partitions on `Fin k` and inductive proof of Wick's / Isserlis' theorem for multivariate
  source derivatives of `exp((β / 2) Jᵀ S J)` at `J = 0`.
* `weakNonGaussianFactor`, `weakNonGaussianFactor_zero`, `linearizedLogZNG`,
  `linearizedEffectiveDimension`, `linearizedDimDiscrepancy`, `linearizedDimDiscrepancy_eq`,
  `linearizedHeatCapacityDiscrepancy_eq`, `linearizedDimDiscrepancy_nonneg`,
  `abs_orderDimDiscrepancy_inv_temp`: weakly non-Gaussian cumulant expansion, linearized
  discrepancy `Δn = n - n_eff`, heat-capacity discrepancy `ΔC = Δn / 2`, nonnegativity for
  nonnegative cumulants, and temperature scaling `|Δn(1/T)| = |A_k| T^{-k/2-1}` (Eqs. (82)–(87)).

## Source correspondence

* Section 7 (`partition_info_new.tex`, lines 644–714, Eqs. (95)–(107)): Gaussian `β`-derivatives,
  effective dimension `n_eff = 2 C`, weakly non-Gaussian partition expansion, Wick pair-partition
  contractions, linearized discrepancy `Δn` and `ΔC`, and temperature scaling.
-/

open Filter Set

open scoped BigOperators Topology

namespace Papers.arxiv_2411_13625

public section

/-! ### 1. Gaussian Inverse-Temperature Derivatives and Heat Capacity -/

/-- Gaussian Bayes partition function `Z_G[β, J] = √((2 π / β)^n) exp((β / 2) Jᵀ F⁻¹ J)`
parameterized by inverse temperature `β` (Eq. (76), line 661). -/
noncomputable def gaussianPartitionBeta (n : ℕ) (beta : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt ((2 * Real.pi / beta) ^ n) * Real.exp ((beta / 2) * (J ⬝ᵥ F⁻¹.mulVec J))

theorem gaussianPartitionBeta_def (n : ℕ) (beta : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPartitionBeta n beta J F =
      Real.sqrt ((2 * Real.pi / beta) ^ n) * Real.exp ((beta / 2) * (J ⬝ᵥ F⁻¹.mulVec J)) := by
  rfl

@[simp]
theorem gaussianPartitionBeta_apply (n : ℕ) (beta : ℝ) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPartitionBeta n beta J F =
      Real.sqrt ((2 * Real.pi / beta) ^ n) * Real.exp ((beta / 2) * (J ⬝ᵥ F⁻¹.mulVec J)) := by
  rfl

/-- For `0 < beta`, `gaussianPartitionBeta n beta J F` is strictly positive. -/
theorem gaussianPartitionBeta_pos (n : ℕ) {beta : ℝ} (hbeta : 0 < beta) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    0 < gaussianPartitionBeta n beta J F := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [gaussianPartitionBeta_apply]
  exact mul_pos (Real.sqrt_pos.mpr (pow_pos (by positivity) n)) (Real.exp_pos _)

/-- At inverse temperature `β = T⁻¹` (`0 < T`), `Z_G[T⁻¹, J]` coincides with `Z_G[T, J]`. -/
theorem gaussianPartitionBeta_inv_temp (n : ℕ) {T : ℝ} (hT : 0 < T) (J : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    gaussianPartitionBeta n T⁻¹ J F = gaussianPartitionVal n T J F := by
  rw [gaussianPartitionBeta_apply, gaussianPartitionVal_apply, div_inv_eq_mul]
  congr 2
  have hTne : T ≠ 0 := hT.ne'
  field_simp [hTne]

private lemma log_gaussianPartitionBeta_zero_eq (n : ℕ) {beta : ℝ} (hbeta : 0 < beta)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    Real.log (gaussianPartitionBeta n beta 0 F) =
      ((n : ℝ) / 2) * (Real.log (2 * Real.pi) - Real.log beta) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [gaussianPartitionBeta_apply]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, Real.exp_zero, mul_one]
  rw [Real.log_sqrt (pow_nonneg (by positivity) n), Real.log_pow,
    Real.log_div (by positivity) hbeta.ne']
  ring

/-- First inverse-temperature derivative `∂_β ln Z_G[β, 0] = -n / (2 β)` for `0 < β`. -/
theorem hasDerivAt_log_gaussianPartitionBeta_zero (n : ℕ) {beta : ℝ} (hbeta : 0 < beta)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun b ↦ Real.log (gaussianPartitionBeta n b 0 F))
      (-(n : ℝ) / (2 * beta)) beta := by
  have hlog : HasDerivAt (fun b ↦ ((n : ℝ) / 2) * (Real.log (2 * Real.pi) - Real.log b))
      (((n : ℝ) / 2) * (0 - beta⁻¹)) beta :=
    ((hasDerivAt_const beta (Real.log (2 * Real.pi))).sub (Real.hasDerivAt_log hbeta.ne')).const_mul
      ((n : ℝ) / 2)
  have hev : (fun b ↦ Real.log (gaussianPartitionBeta n b 0 F)) =ᶠ[𝓝 beta]
      fun b ↦ ((n : ℝ) / 2) * (Real.log (2 * Real.pi) - Real.log b) := by
    refine eventually_of_mem (Ioi_mem_nhds hbeta) fun b hb ↦ ?_
    exact log_gaussianPartitionBeta_zero_eq n hb F
  convert hlog.congr_of_eventuallyEq hev using 1
  ring

/-- Second inverse-temperature derivative `∂_β^2 ln Z_G[β, 0] = n / (2 β^2)` for `0 < β`. -/
theorem hasDerivAt_deriv_log_gaussianPartitionBeta_zero (n : ℕ) {beta : ℝ} (hbeta : 0 < beta)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun b ↦ deriv (fun b' ↦ Real.log (gaussianPartitionBeta n b' 0 F)) b)
      ((n : ℝ) / (2 * beta ^ 2)) beta := by
  have hev : (fun b ↦ deriv (fun b' ↦ Real.log (gaussianPartitionBeta n b' 0 F)) b) =ᶠ[𝓝 beta]
      fun b ↦ (-(n : ℝ) / 2) * b⁻¹ := by
    refine eventually_of_mem (Ioi_mem_nhds hbeta) fun b hb ↦ ?_
    dsimp only
    rw [(hasDerivAt_log_gaussianPartitionBeta_zero n hb F).deriv]
    ring
  have hd : HasDerivAt (fun b : ℝ ↦ (-(n : ℝ) / 2) * b⁻¹)
      ((-(n : ℝ) / 2) * -(beta ^ 2)⁻¹) beta :=
    (hasDerivAt_inv hbeta.ne').const_mul (-(n : ℝ) / 2)
  convert hd.congr_of_eventuallyEq hev using 1
  ring

/-- Closed-form second derivative `iteratedDeriv 2 (ln Z_G[·, 0]) β = n / (2 β^2)` for `0 < β`. -/
theorem iteratedDeriv_two_log_gaussianPartitionBeta_zero (n : ℕ) {beta : ℝ} (hbeta : 0 < beta)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    iteratedDeriv 2 (fun b ↦ Real.log (gaussianPartitionBeta n b 0 F)) beta =
      (n : ℝ) / (2 * beta ^ 2) := by
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  exact (hasDerivAt_deriv_log_gaussianPartitionBeta_zero n hbeta F).deriv

/-- Gaussian dimension recovery from first and second `β`-derivatives at `β = 1` (Eq. (76)):
`|∂_β ln Z_G|_{β = 1} = |∂_β^2 ln Z_G|_{β = 1} = n / 2`. -/
theorem abs_deriv_log_gaussianPartitionBeta_one (n : ℕ) (F : Matrix (Fin n) (Fin n) ℝ) :
    |deriv (fun b ↦ Real.log (gaussianPartitionBeta n b 0 F)) 1| = (n : ℝ) / 2 ∧
      |iteratedDeriv 2 (fun b ↦ Real.log (gaussianPartitionBeta n b 0 F)) 1| = (n : ℝ) / 2 := by
  have h1 := (hasDerivAt_log_gaussianPartitionBeta_zero n zero_lt_one F).deriv
  have h2 := iteratedDeriv_two_log_gaussianPartitionBeta_zero n zero_lt_one F
  have hnonneg : 0 ≤ (n : ℝ) / 2 := by positivity
  rw [h1, h2]
  constructor
  · have heq : -(n : ℝ) / (2 * 1) = -((n : ℝ) / 2) := by ring
    rw [heq, abs_neg, abs_of_nonneg hnonneg]
  · have heq : (n : ℝ) / (2 * (1 : ℝ) ^ 2) = (n : ℝ) / 2 := by ring
    rw [heq, abs_of_nonneg hnonneg]

/-- Minimum Gaussian internal energy `U(T = 1) = n / 2` (Eq. (77)). -/
theorem gaussianInternalEnergy_one (n : ℕ) :
    gaussianInternalEnergy n 1 = (n : ℝ) / 2 := by
  simp [gaussianInternalEnergy_apply]

/-- Heat capacity analogue `C(β) = β^2 ∂_β^2 ln Z(β)` in inverse-temperature parameterization
(Eq. (78)). -/
noncomputable def betaHeatCapacity (Z : ℝ → ℝ) (beta : ℝ) : ℝ :=
  beta ^ 2 * iteratedDeriv 2 (fun b ↦ Real.log (Z b)) beta

theorem betaHeatCapacity_def (Z : ℝ → ℝ) (beta : ℝ) :
    betaHeatCapacity Z beta = beta ^ 2 * iteratedDeriv 2 (fun b ↦ Real.log (Z b)) beta := by
  rfl

@[simp]
theorem betaHeatCapacity_apply (Z : ℝ → ℝ) (beta : ℝ) :
    betaHeatCapacity Z beta = beta ^ 2 * iteratedDeriv 2 (fun b ↦ Real.log (Z b)) beta := by
  rfl

/-- Effective dimensionality `n_eff(β) = 2 C(β)` (Eq. (79)). -/
noncomputable def effectiveDimension (Z : ℝ → ℝ) (beta : ℝ) : ℝ :=
  2 * betaHeatCapacity Z beta

theorem effectiveDimension_def (Z : ℝ → ℝ) (beta : ℝ) :
    effectiveDimension Z beta = 2 * betaHeatCapacity Z beta := by
  rfl

@[simp]
theorem effectiveDimension_apply (Z : ℝ → ℝ) (beta : ℝ) :
    effectiveDimension Z beta = 2 * betaHeatCapacity Z beta := by
  rfl

/-- For a Gaussian partition function at `J = 0` and any `0 < β`, the heat capacity analogue
equals `n / 2` (Eq. (78)). -/
theorem betaHeatCapacity_gaussian (n : ℕ) {beta : ℝ} (hbeta : 0 < beta)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    betaHeatCapacity (fun b ↦ gaussianPartitionBeta n b 0 F) beta = (n : ℝ) / 2 := by
  rw [betaHeatCapacity_apply, iteratedDeriv_two_log_gaussianPartitionBeta_zero n hbeta F]
  have hbne : beta ≠ 0 := hbeta.ne'
  field_simp [hbne]

/-- For a Gaussian partition function at `J = 0` and any `0 < β`, `n_eff(β) = n`. -/
theorem effectiveDimension_gaussian (n : ℕ) {beta : ℝ} (hbeta : 0 < beta)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    effectiveDimension (fun b ↦ gaussianPartitionBeta n b 0 F) beta = (n : ℝ) := by
  rw [effectiveDimension_apply, betaHeatCapacity_gaussian n hbeta F]
  ring

/-- Additive decomposition `n_eff(Z_G · Z_NG) = n_eff(Z_G) + n_eff(Z_NG)` for positive twice-
differentiable partition factors (Eq. (83)). -/
theorem effectiveDimension_mul {Z_G Z_NG : ℝ → ℝ} {beta : ℝ}
    (hZG : ContDiffAt ℝ 2 Z_G beta) (hZNG : ContDiffAt ℝ 2 Z_NG beta)
    (hZG_pos : 0 < Z_G beta) (hZNG_pos : 0 < Z_NG beta) :
    effectiveDimension (fun b ↦ Z_G b * Z_NG b) beta =
      effectiveDimension Z_G beta + effectiveDimension Z_NG beta := by
  have hev : (fun b ↦ Real.log (Z_G b * Z_NG b)) =ᶠ[𝓝 beta]
      (fun b ↦ Real.log (Z_G b)) + (fun b ↦ Real.log (Z_NG b)) := by
    have hpos1 : ∀ᶠ b in 𝓝 beta, 0 < Z_G b :=
      hZG.continuousAt.eventually (Ioi_mem_nhds hZG_pos)
    have hpos2 : ∀ᶠ b in 𝓝 beta, 0 < Z_NG b :=
      hZNG.continuousAt.eventually (Ioi_mem_nhds hZNG_pos)
    filter_upwards [hpos1, hpos2] with b hb1 hb2
    exact Real.log_mul hb1.ne' hb2.ne'
  have hlog1 : ContDiffAt ℝ 2 (fun b ↦ Real.log (Z_G b)) beta :=
    hZG.log hZG_pos.ne'
  have hlog2 : ContDiffAt ℝ 2 (fun b ↦ Real.log (Z_NG b)) beta :=
    hZNG.log hZNG_pos.ne'
  rw [effectiveDimension_apply, effectiveDimension_apply, effectiveDimension_apply,
    betaHeatCapacity_apply, betaHeatCapacity_apply, betaHeatCapacity_apply,
    hev.iteratedDeriv_eq 2, iteratedDeriv_add hlog1 hlog2]
  ring

/-! ### 2. Pair Partitions and Wick's / Isserlis' Source Expansion -/

/-- A pair partition (perfect matching) on `Fin k`, represented canonically as a fixed-point-free
involution `σ : Equiv.Perm (Fin k)`. -/
abbrev PairPartition (k : ℕ) : Type :=
  {σ : Equiv.Perm (Fin k) // ∀ i : Fin k, σ (σ i) = i ∧ σ i ≠ i}

/-- Sum of Wick pair-contraction products `∑_{π ∈ P_2(Fin k)} ∏_{{i, j} ∈ π} S_{μ_i μ_j}`
for a matrix `S` and multi-index `μ : Fin k → Fin n` (Eqs. (84)–(86)). -/
noncomputable def wickPairingSum {n k : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin k → Fin n) : ℝ :=
  ∑ σ : PairPartition k,
    ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i), S (μ i) (μ (σ.1 i))

theorem wickPairingSum_def {n k : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin k → Fin n) :
    wickPairingSum S μ =
      ∑ σ : PairPartition k,
        ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i), S (μ i) (μ (σ.1 i)) := by
  rfl

/-- Iterated partial derivative `∂_{J_{μ_0}} ⋯ ∂_{J_{μ_{k-1}}} f(J)` along coordinate directions
`μ : Fin k → Fin n` (Eq. (82)). -/
noncomputable def iteratedLineDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ∀ {k : ℕ}, (Fin k → Fin n) → (Fin n → ℝ) → ℝ
  | 0, _, J => f J
  | _ + 1, μ, J =>
      deriv (fun s ↦ iteratedLineDeriv f (Fin.tail μ) (Function.update J (μ 0) s)) (J (μ 0))

@[simp]
theorem iteratedLineDeriv_zero {n : ℕ} (f : (Fin n → ℝ) → ℝ) (μ : Fin 0 → Fin n)
    (J : Fin n → ℝ) :
    iteratedLineDeriv f μ J = f J := by
  rfl

@[simp]
theorem iteratedLineDeriv_succ {n k : ℕ} (f : (Fin n → ℝ) → ℝ) (μ : Fin (k + 1) → Fin n)
    (J : Fin n → ℝ) :
    iteratedLineDeriv f μ J =
      deriv (fun s ↦ iteratedLineDeriv f (Fin.tail μ) (Function.update J (μ 0) s)) (J (μ 0)) := by
  rfl

private abbrev Involution (k : ℕ) : Type :=
  {σ : Equiv.Perm (Fin k) // ∀ i : Fin k, σ (σ i) = i}

private noncomputable def involutionWeight {n k : ℕ} (beta : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin k → Fin n) (J : Fin n → ℝ)
    (σ : Involution k) : ℝ :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i), beta * S (μ i) (μ (σ.1 i))) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i), beta * (S.mulVec J) (μ i))

private lemma decomposeFin_symm_zero_succ {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (Equiv.Perm.decomposeFin.symm (0, σ)) i.succ = (σ i).succ := by
  simp

private lemma decomposeFin_symm_zero_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Equiv.Perm.decomposeFin.symm (0, σ)) 0 = 0 := by
  simp

private lemma decomposeFin_zero_eq {k : ℕ} {τ : Equiv.Perm (Fin (k + 1))} (h0 : τ 0 = 0) :
    Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin τ).2) = τ := by
  have hsymm : Equiv.Perm.decomposeFin.symm (Equiv.Perm.decomposeFin τ) = τ :=
    Equiv.Perm.decomposeFin.symm_apply_apply τ
  have hfst : (Equiv.Perm.decomposeFin τ).1 = 0 := by
    have h0' := congrFun (congrArg DFunLike.coe hsymm) 0
    rw [Equiv.Perm.decomposeFin_symm_apply_zero, h0] at h0'
    exact h0'
  have hpair : ((Equiv.Perm.decomposeFin τ).1, (Equiv.Perm.decomposeFin τ).2) =
      (0, (Equiv.Perm.decomposeFin τ).2) := by
    rw [hfst]
  rw [← hpair]
  exact hsymm

private lemma decomposeFin_zero_succ {k : ℕ} {τ : Equiv.Perm (Fin (k + 1))} (h0 : τ 0 = 0)
    (i : Fin k) :
    ((Equiv.Perm.decomposeFin τ).2 i).succ = τ i.succ := by
  rw [← decomposeFin_symm_zero_succ, decomposeFin_zero_eq h0]

private def insertFixed {k : ℕ} (σ : Involution k) : Involution (k + 1) :=
  ⟨Equiv.Perm.decomposeFin.symm (0, σ.1), fun x ↦ by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i
      simp [σ.2 i]⟩

private lemma insertFixed_zero {k : ℕ} (σ : Involution k) :
    (insertFixed σ).1 0 = 0 :=
  decomposeFin_symm_zero_zero σ.1

private lemma insertFixed_succ {k : ℕ} (σ : Involution k) (i : Fin k) :
    (insertFixed σ).1 i.succ = (σ.1 i).succ :=
  decomposeFin_symm_zero_succ σ.1 i

private lemma swap_mul_invol_is_invol {α : Type*} [DecidableEq α] (a b : α)
    (τ : Equiv.Perm α) (hτ : ∀ x, τ (τ x) = x) (ha : τ a = a) (hb : τ b = b) :
    ∀ x, (Equiv.swap a b * τ) ((Equiv.swap a b * τ) x) = x := by
  have hcomm : Equiv.swap a b * τ = τ * Equiv.swap a b := by
    ext y
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hya : y = a
    · subst hya; simp [ha, hb]
    · by_cases hyb : y = b
      · subst hyb; simp [ha, hb]
      · have hnea : τ y ≠ a := fun h ↦ hya (τ.injective (h.trans ha.symm))
        have hneb : τ y ≠ b := fun h ↦ hyb (τ.injective (h.trans hb.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_of_ne_of_ne hnea hneb]
  intro x
  calc
    (Equiv.swap a b * τ) ((Equiv.swap a b * τ) x)
      = ((Equiv.swap a b * τ) * (Equiv.swap a b * τ)) x := rfl
    _ = ((Equiv.swap a b * Equiv.swap a b) * (τ * τ)) x := by
        rw [mul_assoc (Equiv.swap a b) τ, ← mul_assoc τ (Equiv.swap a b), ← hcomm,
          mul_assoc (Equiv.swap a b)]
        simp
    _ = (τ * τ) x := by simp
    _ = x := hτ x

private lemma swap_mul_invol_of_swap {α : Type*} [DecidableEq α] (a b : α)
    (τ : Equiv.Perm α) (hτ : ∀ x, τ (τ x) = x) (ha : τ a = b) (hb : τ b = a) :
    ∀ x, (Equiv.swap a b * τ) ((Equiv.swap a b * τ) x) = x := by
  have hcomm : Equiv.swap a b * τ = τ * Equiv.swap a b := by
    ext y
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases hya : y = a
    · subst hya; simp [ha, hb]
    · by_cases hyb : y = b
      · subst hyb; simp [ha, hb]
      · have hnea : τ y ≠ a := fun h ↦ hyb (τ.injective (h.trans hb.symm))
        have hneb : τ y ≠ b := fun h ↦ hya (τ.injective (h.trans ha.symm))
        rw [Equiv.swap_apply_of_ne_of_ne hya hyb, Equiv.swap_apply_of_ne_of_ne hnea hneb]
  intro x
  calc
    (Equiv.swap a b * τ) ((Equiv.swap a b * τ) x)
      = ((Equiv.swap a b * τ) * (Equiv.swap a b * τ)) x := rfl
    _ = ((Equiv.swap a b * Equiv.swap a b) * (τ * τ)) x := by
        rw [mul_assoc (Equiv.swap a b) τ, ← mul_assoc τ (Equiv.swap a b), ← hcomm,
          mul_assoc (Equiv.swap a b)]
        simp
    _ = (τ * τ) x := by simp
    _ = x := hτ x

private def insertPair {k : ℕ} (σ : Involution k) (j : Fin k) (hj : σ.1 j = j) :
    Involution (k + 1) :=
  ⟨Equiv.swap (0 : Fin (k + 1)) j.succ * (insertFixed σ).1,
    swap_mul_invol_is_invol 0 j.succ (insertFixed σ).1 (insertFixed σ).2
      (insertFixed_zero σ) (by rw [insertFixed_succ, hj])⟩

private lemma insertPair_zero {k : ℕ} (σ : Involution k) (j : Fin k) (hj : σ.1 j = j) :
    (insertPair σ j hj).1 0 = j.succ := by
  simp [insertPair, insertFixed_zero]

private lemma insertPair_succ_self {k : ℕ} (σ : Involution k) (j : Fin k) (hj : σ.1 j = j) :
    (insertPair σ j hj).1 j.succ = 0 := by
  simp [insertPair, insertFixed_succ, hj]

private lemma insertPair_succ_of_ne {k : ℕ} (σ : Involution k) {j i : Fin k}
    (hj : σ.1 j = j) (hij : i ≠ j) :
    (insertPair σ j hj).1 i.succ = (σ.1 i).succ := by
  have hne0 : (σ.1 i).succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero _
  have hnej : (σ.1 i).succ ≠ j.succ := by
    intro h
    apply hij
    have h1 : σ.1 i = j := Fin.succ_injective _ h
    calc
      i = σ.1 (σ.1 i) := (σ.2 i).symm
      _ = σ.1 j := by rw [h1]
      _ = j := hj
  simp [insertPair, insertFixed_succ, Equiv.swap_apply_of_ne_of_ne hne0 hnej]

private def restrictZero {k : ℕ} (τ : Involution (k + 1)) (h0 : τ.1 0 = 0) : Involution k :=
  ⟨(Equiv.Perm.decomposeFin τ.1).2, fun i ↦ by
    apply Fin.succ_injective
    rw [decomposeFin_zero_succ h0, decomposeFin_zero_succ h0, τ.2]⟩

private lemma insertFixed_restrictZero {k : ℕ} (τ : Involution (k + 1)) (h0 : τ.1 0 = 0) :
    insertFixed (restrictZero τ h0) = τ :=
  Subtype.ext (decomposeFin_zero_eq h0)

private lemma restrictZero_insertFixed {k : ℕ} (σ : Involution k) :
    restrictZero (insertFixed σ) (insertFixed_zero σ) = σ := by
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply Fin.succ_injective
  dsimp only [restrictZero]
  rw [decomposeFin_zero_succ (insertFixed_zero σ), insertFixed_succ]

private def involutionSuccEquiv (k : ℕ) :
    Involution k ⊕ (Σ σ : Involution k, {j : Fin k // σ.1 j = j}) ≃ Involution (k + 1) where
  toFun
    | Sum.inl σ => insertFixed σ
    | Sum.inr ⟨σ, j⟩ => insertPair σ j.1 j.2
  invFun τ :=
    if h0 : τ.1 0 = 0 then
      Sum.inl (restrictZero τ h0)
    else
      let j : Fin k := (τ.1 0).pred h0
      have hj_eq : j.succ = τ.1 0 := Fin.succ_pred _ h0
      have hτj : τ.1 j.succ = 0 := by rw [hj_eq, τ.2 0]
      let τ₀ : Involution (k + 1) :=
        ⟨Equiv.swap 0 j.succ * τ.1,
          swap_mul_invol_of_swap 0 j.succ τ.1 τ.2 hj_eq.symm hτj⟩
      have hτ₀0 : τ₀.1 0 = 0 := by
        dsimp only [τ₀]
        rw [Equiv.Perm.mul_apply, ← hj_eq, Equiv.swap_apply_right]
      have hσj : (restrictZero τ₀ hτ₀0).1 j = j := by
        apply Fin.succ_injective
        dsimp only [restrictZero]
        rw [decomposeFin_zero_succ hτ₀0]
        dsimp only [τ₀]
        rw [Equiv.Perm.mul_apply, hτj, Equiv.swap_apply_left]
      Sum.inr ⟨restrictZero τ₀ hτ₀0, ⟨j, hσj⟩⟩
  left_inv x := by
    cases x with
    | inl σ =>
        simp only [insertFixed_zero, ↓reduceDIte]
        exact congrArg Sum.inl (restrictZero_insertFixed σ)
    | inr p =>
        rcases p with ⟨σ, ⟨j, hj⟩⟩
        have hne0 : (insertPair σ j hj).1 0 ≠ 0 := by
          rw [insertPair_zero]; exact Fin.succ_ne_zero j
        simp only [hne0, ↓reduceDIte]
        have hj' : ((insertPair σ j hj).1 0).pred hne0 = j := by simp [insertPair_zero]
        simp only [hj']
        let τ₀ : Involution (k + 1) :=
          ⟨Equiv.swap (0 : Fin (k + 1)) j.succ * (insertPair σ j hj).1,
            swap_mul_invol_of_swap 0 j.succ (insertPair σ j hj).1 (insertPair σ j hj).2
              (insertPair_zero σ j hj).symm (insertPair_succ_self σ j hj)⟩
        have hτ₀0 : τ₀.1 0 = 0 := by
          dsimp only [τ₀]
          rw [Equiv.Perm.mul_apply, insertPair_zero, Equiv.swap_apply_right]
        have hτ₀_eq : τ₀ = insertFixed σ := by
          ext y
          simp [τ₀, insertPair]
        have hσ_eq : restrictZero τ₀ hτ₀0 = σ := by
          calc
            restrictZero τ₀ hτ₀0 = restrictZero (insertFixed σ) (insertFixed_zero σ) := by
              congr 1
            _ = σ := restrictZero_insertFixed σ
        refine congrArg Sum.inr (Sigma.ext hσ_eq ?_)
        exact (Subtype.heq_iff_coe_eq fun x ↦ by dsimp only; simp only [hj']; rw [hσ_eq]).mpr rfl
  right_inv τ := by
    by_cases h0 : τ.1 0 = 0
    · simp only [h0, ↓reduceDIte]
      exact insertFixed_restrictZero τ h0
    · simp only [h0, ↓reduceDIte]
      set j : Fin k := (τ.1 0).pred h0
      have hj_eq : j.succ = τ.1 0 := Fin.succ_pred _ h0
      ext x
      simp only [insertPair, insertFixed_restrictZero, Equiv.Perm.coe_mul, Function.comp_apply]
      simp

private lemma involutionWeight_insertFixed {n k : ℕ} (beta : ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin (k + 1) → Fin n) (J : Fin n → ℝ)
    (σ : Involution k) :
    involutionWeight beta S μ J (insertFixed σ) =
      beta * (S.mulVec J) (μ 0) * involutionWeight beta S (Fin.tail μ) J σ := by
  have hpairs : Finset.univ.filter (fun x : Fin (k + 1) ↦ x < (insertFixed σ).1 x) =
      (Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i)).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [insertFixed_zero]
    · intro i
      simp [insertFixed_succ, Fin.succ_lt_succ_iff]
  have hfix : Finset.univ.filter (fun x : Fin (k + 1) ↦ (insertFixed σ).1 x = x) =
      insert 0 ((Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).map
        ⟨Fin.succ, Fin.succ_injective k⟩) := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [insertFixed_zero]
    · intro i
      simp [insertFixed_succ]
  have hnotmem : (0 : Fin (k + 1)) ∉
      (Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
    simp
  rw [involutionWeight, involutionWeight, hpairs, hfix, Finset.prod_map,
    Finset.prod_insert hnotmem, Finset.prod_map]
  simp only [Function.Embedding.coeFn_mk]
  have hprod1 :
      (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
        beta * S (μ i.succ) (μ ((insertFixed σ).1 i.succ))) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
        beta * S (Fin.tail μ i) (Fin.tail μ (σ.1 i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [insertFixed_succ]
    rfl
  have hprod2 :
      (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i),
        beta * (S.mulVec J) (μ i.succ)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i),
        beta * (S.mulVec J) (Fin.tail μ i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rfl
  rw [hprod1, hprod2]
  ring

private lemma involutionWeight_insertPair {n k : ℕ} (beta : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (μ : Fin (k + 1) → Fin n) (J : Fin n → ℝ)
    (σ : Involution k) (j : Fin k) (hj : σ.1 j = j) :
    involutionWeight beta S μ J (insertPair σ j hj) =
      (beta * S (Fin.tail μ j) (μ 0)) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
          beta * S (Fin.tail μ i) (Fin.tail μ (σ.1 i))) *
        (∏ i ∈ (Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).erase j,
          beta * (S.mulVec J) (Fin.tail μ i)) := by
  have hpairs : Finset.univ.filter (fun x : Fin (k + 1) ↦ x < (insertPair σ j hj).1 x) =
      insert 0 ((Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i)).map
        ⟨Fin.succ, Fin.succ_injective k⟩) := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [insertPair_zero]
    · intro i
      by_cases hij : i = j
      · subst hij
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertPair_succ_self, hj,
          Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj,
          exists_eq_right, lt_irrefl, or_false]
        exact iff_of_false (Nat.not_lt_zero _) (Fin.succ_ne_zero i)
      · simp [insertPair_succ_of_ne σ hj hij, Fin.succ_lt_succ_iff]
  have hfix : Finset.univ.filter (fun x : Fin (k + 1) ↦ (insertPair σ j hj).1 x = x) =
      ((Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).erase j).map
        ⟨Fin.succ, Fin.succ_injective k⟩ := by
    ext x
    refine Fin.cases ?_ ?_ x
    · simp [insertPair_zero]
    · intro i
      by_cases hij : i = j
      · subst hij
        simp [insertPair_succ_self, (Fin.succ_ne_zero i).symm]
      · simp [insertPair_succ_of_ne σ hj hij, hij]
  have hnotmem : (0 : Fin (k + 1)) ∉
      (Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i)).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
    simp
  rw [involutionWeight, hpairs, hfix, Finset.prod_insert hnotmem, Finset.prod_map, Finset.prod_map,
    insertPair_zero]
  simp only [Function.Embedding.coeFn_mk]
  have hsymm_entry : S (μ 0) (μ j.succ) = S (Fin.tail μ j) (μ 0) := by
    have h := congrFun (congrFun hS (μ 0)) (μ j.succ)
    simpa [Matrix.transpose_apply, Fin.tail] using h.symm
  have hprod1 :
      (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
        beta * S (μ i.succ) (μ ((insertPair σ j hj).1 i.succ))) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
        beta * S (Fin.tail μ i) (Fin.tail μ (σ.1 i)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hlt : i < σ.1 i := (Finset.mem_filter.mp hi).2
    have hij : i ≠ j := by
      intro h; subst h; rw [hj] at hlt; exact lt_irrefl _ hlt
    rw [insertPair_succ_of_ne σ hj hij]
    rfl
  have hprod2 :
      (∏ i ∈ (Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).erase j,
        beta * (S.mulVec J) (μ i.succ)) =
      ∏ i ∈ (Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).erase j,
        beta * (S.mulVec J) (Fin.tail μ i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rfl
  rw [hsymm_entry, hprod1, hprod2]

private lemma hasDerivAt_mulVec_update {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (J : Fin n → ℝ) (α ν : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ (S.mulVec (Function.update J α s)) ν) (S ν α) s₀ := by
  have hfun : (fun s ↦ (S.mulVec (Function.update J α s)) ν) =
      fun s ↦ (∑ i ∈ Finset.univ.erase α, S ν i * J i) + S ν α * s := by
    ext s
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ S ν i * Function.update J α s i)
      (Finset.mem_univ α)]
    simp only [Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hfun]
  simpa using ((hasDerivAt_id s₀).const_mul (S ν α)).const_add
    (∑ i ∈ Finset.univ.erase α, S ν i * J i)

private lemma hasDerivAt_quad_update {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (J : Fin n → ℝ) (α : Fin n) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (Function.update J α s ⬝ᵥ S.mulVec (Function.update J α s)))
      ((S.mulVec J) α) (J α) := by
  have hupd : ∀ s, Function.update J α s = J + (s - J α) • Pi.single α (1 : ℝ) := fun s ↦ by
    ext i
    by_cases hi : i = α
    · subst hi; simp
    · simp [hi]
  have hcross : J ⬝ᵥ S.mulVec (Pi.single α (1 : ℝ)) = (S.mulVec J) α := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : S i α = S α i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hS α) i
    rw [hij, mul_comm]
  have hcross' : (Pi.single α (1 : ℝ)) ⬝ᵥ S.mulVec J = (S.mulVec J) α := by
    simp [dotProduct, Pi.single_apply]
  have hdiag : (Pi.single α (1 : ℝ)) ⬝ᵥ S.mulVec (Pi.single α (1 : ℝ)) = S α α := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hfun : (fun s ↦ (1 / 2 : ℝ) *
      (Function.update J α s ⬝ᵥ S.mulVec (Function.update J α s))) =
      fun s ↦ (1 / 2 : ℝ) * ((J ⬝ᵥ S.mulVec J) + 2 * (s - J α) * (S.mulVec J) α +
        (s - J α) ^ 2 * S α α) := by
    ext s
    congr 1
    rw [hupd s, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross, hcross', hdiag]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ ↦ s - J α) 1 (J α) := (hasDerivAt_id (J α)).sub_const (J α)
  have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (s - J α) * (S.mulVec J) α)
      (2 * 1 * (S.mulVec J) α) (J α) :=
    (hlin.const_mul 2).mul_const ((S.mulVec J) α)
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - J α) ^ 2 * S α α)
      ((2 * (J α - J α) ^ 1 * 1) * S α α) (J α) :=
    (hlin.pow 2).mul_const (S α α)
  have htot := ((h1.const_add (J ⬝ᵥ S.mulVec J)).add h2).const_mul (1 / 2 : ℝ)
  convert htot using 1
  ring

private lemma hasDerivAt_finset_prod_of_hasDerivAt {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (f' : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty =>
      simp [hasDerivAt_const]
  | @insert a s ha ih =>
      have hfa : HasDerivAt (f a) (f' a) x := hf a (Finset.mem_insert_self a s)
      have hfs : HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
          (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hprod := hfa.mul hfs
      have hfun : (fun t ↦ ∏ i ∈ insert a s, f i t) =
          fun t ↦ f a t * ∏ i ∈ s, f i t := by
        ext t
        exact Finset.prod_insert ha
      rw [hfun, Finset.sum_insert ha, Finset.erase_insert ha]
      convert hprod using 1
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      have herase : (insert a s).erase i = insert a (s.erase i) :=
        Finset.erase_insert_of_ne hne
      have hnotmem : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [herase, Finset.prod_insert hnotmem]
      ring

private lemma iteratedLineDeriv_exp_quad_eq {n : ℕ} (beta : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    ∀ {k : ℕ} (μ : Fin k → Fin n) (J : Fin n → ℝ),
      iteratedLineDeriv (fun j ↦ Real.exp ((beta / 2) * (j ⬝ᵥ S.mulVec j))) μ J =
        (∑ σ : Involution k, involutionWeight beta S μ J σ) *
          Real.exp ((beta / 2) * (J ⬝ᵥ S.mulVec J)) := by
  intro k
  induction k with
  | zero =>
      intro μ J
      have huniv : (Finset.univ : Finset (Involution 0)) = {⟨1, fun i ↦ Fin.elim0 i⟩} := by
        ext σ
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i
        exact Fin.elim0 i
      rw [iteratedLineDeriv_zero, huniv, Finset.sum_singleton, involutionWeight]
      simp
  | succ k ih =>
      intro μ J
      let s₀ : ℝ := J (μ 0)
      let J₀ : Fin n → ℝ := Function.update J (μ 0) s₀
      have hJ₀ : J₀ = J := Function.update_eq_self (μ 0) J
      have hW_deriv : ∀ σ : Involution k,
          HasDerivAt (fun s ↦ involutionWeight beta S (Fin.tail μ) (Function.update J (μ 0) s) σ)
            (∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i),
              (beta * S (Fin.tail μ j) (μ 0)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
                  beta * S (Fin.tail μ i) (Fin.tail μ (σ.1 i))) *
                (∏ i ∈ (Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).erase j,
                  beta * (S.mulVec J) (Fin.tail μ i))) s₀ := by
        intro σ
        have hprod := hasDerivAt_finset_prod_of_hasDerivAt
          (s := Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i))
          (f := fun (i : Fin k) (s : ℝ) ↦
            beta * (S.mulVec (Function.update J (μ 0) s)) (Fin.tail μ i))
          (f' := fun i : Fin k ↦ beta * S (Fin.tail μ i) (μ 0))
          (x := s₀)
          (fun i _ ↦ (hasDerivAt_mulVec_update S J (μ 0) (Fin.tail μ i) s₀).const_mul beta)
        have htot := hprod.const_mul
          (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
            beta * S (Fin.tail μ i) (Fin.tail μ (σ.1 i)))
        refine htot.congr_deriv ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [s₀, Function.update_eq_self]
        ring
      have hsum_deriv : HasDerivAt
          (fun s ↦ ∑ σ : Involution k,
            involutionWeight beta S (Fin.tail μ) (Function.update J (μ 0) s) σ)
          (∑ σ : Involution k,
            ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i),
              (beta * S (Fin.tail μ j) (μ 0)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
                  beta * S (Fin.tail μ i) (Fin.tail μ (σ.1 i))) *
                (∏ i ∈ (Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).erase j,
                  beta * (S.mulVec J) (Fin.tail μ i))) s₀ := by
        have h0 := HasDerivAt.sum (u := Finset.univ) fun σ _ ↦ hW_deriv σ
        convert h0 using 1
        ext s
        simp
      have hexp_eq :
          (fun s ↦ Real.exp ((beta / 2) *
            (Function.update J (μ 0) s ⬝ᵥ S.mulVec (Function.update J (μ 0) s)))) =
          fun s ↦ Real.exp (beta * ((1 / 2 : ℝ) *
            (Function.update J (μ 0) s ⬝ᵥ S.mulVec (Function.update J (μ 0) s)))) := by
        ext s
        congr 1
        ring
      have hexp_deriv : HasDerivAt
          (fun s ↦ Real.exp ((beta / 2) *
            (Function.update J (μ 0) s ⬝ᵥ S.mulVec (Function.update J (μ 0) s))))
          (Real.exp ((beta / 2) * (J ⬝ᵥ S.mulVec J)) * (beta * (S.mulVec J) (μ 0))) s₀ := by
        rw [hexp_eq]
        have harg := (hasDerivAt_quad_update hS J (μ 0)).const_mul beta
        convert harg.exp using 2
        simp only [Function.update_eq_self]
        congr 1
        ring
      have hfull := hsum_deriv.mul hexp_deriv
      have hfun : (fun s ↦ iteratedLineDeriv
          (fun j ↦ Real.exp ((beta / 2) * (j ⬝ᵥ S.mulVec j)))
          (Fin.tail μ) (Function.update J (μ 0) s)) =
          fun s ↦ (∑ σ : Involution k,
            involutionWeight beta S (Fin.tail μ) (Function.update J (μ 0) s) σ) *
              Real.exp ((beta / 2) *
                (Function.update J (μ 0) s ⬝ᵥ S.mulVec (Function.update J (μ 0) s))) := by
        ext s
        exact ih (Fin.tail μ) (Function.update J (μ 0) s)
      rw [iteratedLineDeriv_succ, hfun]
      change deriv
        ((fun s ↦ ∑ σ : Involution k,
            involutionWeight beta S (Fin.tail μ) (Function.update J (μ 0) s) σ) *
          (fun s ↦ Real.exp ((beta / 2) *
            (Function.update J (μ 0) s ⬝ᵥ S.mulVec (Function.update J (μ 0) s))))) s₀ = _
      rw [hfull.deriv]
      simp only [s₀, Function.update_eq_self]
      have hsplit : (∑ τ : Involution (k + 1), involutionWeight beta S μ J τ) =
          (∑ σ : Involution k, involutionWeight beta S μ J (insertFixed σ)) +
            ∑ σ : Involution k,
              ∑ j : {j : Fin k // σ.1 j = j},
                involutionWeight beta S μ J (insertPair σ j.1 j.2) := by
        rw [← Equiv.sum_comp (involutionSuccEquiv k) (involutionWeight beta S μ J),
          Fintype.sum_sum_type, Fintype.sum_sigma]
        rfl
      rw [hsplit]
      have hterm1 : (∑ σ : Involution k, involutionWeight beta S μ J (insertFixed σ)) =
          (∑ σ : Involution k, involutionWeight beta S (Fin.tail μ) J σ) *
            (beta * (S.mulVec J) (μ 0)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [involutionWeight_insertFixed]
        ring
      have hterm2 :
          (∑ σ : Involution k,
            ∑ j : {j : Fin k // σ.1 j = j},
              involutionWeight beta S μ J (insertPair σ j.1 j.2)) =
          ∑ σ : Involution k,
            ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i),
              (beta * S (Fin.tail μ j) (μ 0)) *
                (∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i),
                  beta * S (Fin.tail μ i) (Fin.tail μ (σ.1 i))) *
                (∏ i ∈ (Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i)).erase j,
                  beta * (S.mulVec J) (Fin.tail μ i)) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        refine Finset.sum_bij (fun (j : {j : Fin k // σ.1 j = j}) _ ↦ j.1) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩
        · intro j₁ _ j₂ _ h
          exact Subtype.ext h
        · intro j hj
          exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          exact involutionWeight_insertPair beta hS μ J σ j.1 j.2
      rw [hterm1, hterm2]
      ring

private lemma pairPartition_card_lt {k : ℕ} (σ : PairPartition k) :
    2 * (Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i)).card = k := by
  let S_lt := Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i)
  let S_gt := Finset.univ.filter (fun i : Fin k ↦ σ.1 i < i)
  have hbij : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun i _ ↦ σ.1 i) ?_ ?_ ?_
    · intro i hi
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [(σ.2 i).1]
      exact hi
    · intro i₁ _ i₂ _ h
      exact σ.1.injective h
    · intro j hj
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ.1 j, ?_, (σ.2 j).1⟩
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(σ.2 j).1]
      exact hj
  have hunion : S_lt ∪ S_gt = Finset.univ := by
    ext i
    simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy i (σ.1 i) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact False.elim ((σ.2 i).2 heq.symm)
    · exact Or.inr hgt
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm h1 h2
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
  change S_lt.card = S_gt.card at hbij
  change k = S_lt.card + S_gt.card at hcard
  change 2 * S_lt.card = k
  omega

/-- Wick's / Isserlis' theorem for odd order: every odd-order source derivative of
`exp((β / 2) Jᵀ S J)` vanishes at `J = 0`. -/
theorem iteratedLineDeriv_exp_quad_zero_odd {n k : ℕ} (hk : Odd k) (beta : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (μ : Fin k → Fin n) :
    iteratedLineDeriv (fun j ↦ Real.exp ((beta / 2) * (j ⬝ᵥ S.mulVec j))) μ 0 = 0 := by
  rw [iteratedLineDeriv_exp_quad_eq beta hS μ 0]
  have hsum : (∑ σ : Involution k, involutionWeight beta S μ 0 σ) = 0 := by
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases hfp : ∃ i : Fin k, σ.1 i = i
    · rcases hfp with ⟨i₀, hi₀⟩
      have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
      rw [involutionWeight, Finset.prod_eq_zero hmem (by simp), mul_zero]
    · push Not at hfp
      let τ : PairPartition k := ⟨σ.1, fun i ↦ ⟨σ.2 i, hfp i⟩⟩
      have hcard := pairPartition_card_lt τ
      rcases hk with ⟨m, hm⟩
      omega
  rw [hsum, zero_mul]

/-- Wick's / Isserlis' theorem for even order: the `k`-th source derivative of
`exp((β / 2) Jᵀ S J)` at `J = 0` equals `β^(k / 2)` times the pair-partition sum of `S`
(Eqs. (82), (84)). -/
theorem iteratedLineDeriv_exp_quad_zero_even {n k : ℕ} (_hk : Even k) (beta : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (μ : Fin k → Fin n) :
    iteratedLineDeriv (fun j ↦ Real.exp ((beta / 2) * (j ⬝ᵥ S.mulVec j))) μ 0 =
      beta ^ (k / 2) * wickPairingSum S μ := by
  rw [iteratedLineDeriv_exp_quad_eq beta hS μ 0]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, Real.exp_zero, mul_one]
  let p : Involution k → Prop := fun σ ↦ ∀ i : Fin k, σ.1 i ≠ i
  classical
  have hsum_filter : (∑ σ : Involution k, involutionWeight beta S μ 0 σ) =
      ∑ σ ∈ Finset.univ.filter p, involutionWeight beta S μ 0 σ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
    have hzero : (∑ σ ∈ Finset.univ.filter (fun σ ↦ ¬ p σ), involutionWeight beta S μ 0 σ) = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      have hnp : ¬ ∀ i : Fin k, σ.1 i ≠ i := (Finset.mem_filter.mp hσ).2
      push Not at hnp
      rcases hnp with ⟨i₀, hi₀⟩
      have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
      rw [involutionWeight, Finset.prod_eq_zero hmem (by simp), mul_zero]
    rw [hzero, add_zero]
  rw [hsum_filter, wickPairingSum_def, Finset.mul_sum]
  refine Finset.sum_bij (fun σ hσ ↦ (⟨σ.1, fun i ↦ ⟨σ.2 i, (Finset.mem_filter.mp hσ).2 i⟩⟩ :
      PairPartition k)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ _ σ₂ _ h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) x
  · intro τ _
    refine ⟨⟨τ.1, fun i ↦ (τ.2 i).1⟩, ?_, Subtype.ext (Equiv.ext fun _ ↦ rfl)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (τ.2 i).2⟩
  · intro σ hσ
    let τ : PairPartition k := ⟨σ.1, fun i ↦ ⟨σ.2 i, (Finset.mem_filter.mp hσ).2 i⟩⟩
    have hemp : Finset.univ.filter (fun i : Fin k ↦ σ.1 i = i) = ∅ := by
      ext i
      simp [(Finset.mem_filter.mp hσ).2 i]
    rw [involutionWeight, hemp, Finset.prod_empty, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i)).card = k / 2 := by
      have h2 := pairPartition_card_lt τ
      change 2 * (Finset.univ.filter (fun i : Fin k ↦ i < σ.1 i)).card = k at h2
      omega
    rw [hcard]

/-! ### 3. Linearized Effective-Dimension Discrepancy and Temperature Scaling -/

/-- Weakly non-Gaussian multiplicative factor `Z_NG(β, J)` truncated at order `N` (Eq. (82)). -/
noncomputable def weakNonGaussianFactor {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) (J : Fin n → ℝ) : ℝ :=
  1 - beta * ∑ k ∈ Finset.Icc 3 N, ∑ μ : Fin k → Fin n,
    (C k μ / (k.factorial : ℝ)) *
      Real.exp (-(beta / 2) * (J ⬝ᵥ S.mulVec J)) *
      iteratedLineDeriv (fun j ↦ Real.exp ((beta / 2) * (j ⬝ᵥ S.mulVec j))) μ J

theorem weakNonGaussianFactor_def {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) (J : Fin n → ℝ) :
    weakNonGaussianFactor N C S beta J =
      1 - beta * ∑ k ∈ Finset.Icc 3 N, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ)) *
          Real.exp (-(beta / 2) * (J ⬝ᵥ S.mulVec J)) *
          iteratedLineDeriv (fun j ↦ Real.exp ((beta / 2) * (j ⬝ᵥ S.mulVec j))) μ J := by
  rfl

/-- Evaluation of `Z_NG(β, 0)` at vanishing source `J = 0`: odd cumulant orders vanish and only
even orders `k ≥ 4` survive (Eq. (84)). -/
theorem weakNonGaussianFactor_zero {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (beta : ℝ) :
    weakNonGaussianFactor N C S beta 0 =
      1 - ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ)) * beta ^ (k / 2 + 1) * wickPairingSum S μ := by
  rw [weakNonGaussianFactor_def]
  simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, Real.exp_zero, mul_one]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 3 N) Even]
  have hodd : (∑ k ∈ (Finset.Icc 3 N).filter (fun k ↦ ¬ Even k),
      beta * ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ)) *
          iteratedLineDeriv (fun j ↦ Real.exp ((beta / 2) * (j ⬝ᵥ S.mulVec j))) μ 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_odd : Odd k := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
    simp [iteratedLineDeriv_exp_quad_zero_odd hk_odd beta hS]
  rw [hodd, add_zero]
  have hfilter : (Finset.Icc 3 N).filter Even = (Finset.Icc 4 N).filter Even := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk3, hkN⟩, hke⟩
      refine ⟨⟨?_, hkN⟩, hke⟩
      rcases hke with ⟨m, hm⟩
      omega
    · rintro ⟨⟨hk4, hkN⟩, hke⟩
      exact ⟨⟨by omega, hkN⟩, hke⟩
  rw [hfilter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hke : Even k := (Finset.mem_filter.mp hk).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [iteratedLineDeriv_exp_quad_zero_even hke beta hS μ, pow_succ]
  ring

/-- Linearized logarithm `ln Z_NG(β, 0) ≈ Z_NG(β, 0) - 1` of the weakly non-Gaussian factor
(Eq. (84)). -/
noncomputable def linearizedLogZNG {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) : ℝ :=
  weakNonGaussianFactor N C S beta 0 - 1

theorem linearizedLogZNG_def {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) :
    linearizedLogZNG N C S beta = weakNonGaussianFactor N C S beta 0 - 1 := by
  rfl

/-- Linearized effective dimension `n_eff(β) = n + 2 β^2 ∂_β^2 (Z_NG(β, 0) - 1)` (Eqs. (83)–(84)).
-/
noncomputable def linearizedEffectiveDimension {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) : ℝ :=
  (n : ℝ) + 2 * beta ^ 2 * iteratedDeriv 2 (linearizedLogZNG N C S) beta

/-- Linearized effective-dimension discrepancy `Δn := n - n_eff` (Eqs. (84)–(85)). -/
noncomputable def linearizedDimDiscrepancy {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) : ℝ :=
  (n : ℝ) - linearizedEffectiveDimension N C S beta

theorem linearizedDimDiscrepancy_eq_neg_two_mul {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) :
    linearizedDimDiscrepancy N C S beta =
      -2 * beta ^ 2 * iteratedDeriv 2 (linearizedLogZNG N C S) beta := by
  rw [linearizedDimDiscrepancy, linearizedEffectiveDimension]
  ring

private lemma two_mul_sq_iteratedDeriv_two_pow_even {k : ℕ} (hk4 : 4 ≤ k) (hke : Even k)
    (beta : ℝ) :
    2 * beta ^ 2 * iteratedDeriv 2 (fun b : ℝ ↦ b ^ (k / 2 + 1)) beta =
      ((k : ℝ) * ((k : ℝ) + 2) / 2) * beta ^ (k / 2 + 1) := by
  rcases hke with ⟨m, hm⟩
  have hk_div : k / 2 = m := by omega
  have hm2 : 2 ≤ m := by omega
  rw [hk_div, iteratedDeriv_pow]
  have hdesc : ((m + 1).descFactorial 2 : ℝ) = ((m + 1) * m : ℝ) := by
    simp [Nat.descFactorial_succ]
    ring
  have hpow : beta ^ 2 * beta ^ (m + 1 - 2) = beta ^ (m + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by
    have : k = 2 * m := by omega
    exact_mod_cast this
  rw [hdesc, hk_cast]
  calc
    2 * beta ^ 2 * (((m + 1) * m : ℝ) * beta ^ (m + 1 - 2))
      = 2 * ((m + 1) * m : ℝ) * (beta ^ 2 * beta ^ (m + 1 - 2)) := by ring
    _ = (2 * (m : ℝ) * (2 * (m : ℝ) + 2) / 2) * beta ^ (m + 1) := by
        rw [hpow]; ring

/-- Closed-form linearized effective-dimension discrepancy `Δn` in terms of even-order cumulants
and Wick pair-partition contractions (Eq. (85)). -/
theorem linearizedDimDiscrepancy_eq {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (beta : ℝ) :
    linearizedDimDiscrepancy N C S beta =
      ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        C k μ * (((k : ℝ) + 2) / (2 * ((k - 1).factorial : ℝ))) *
          beta ^ (k / 2 + 1) * wickPairingSum S μ := by
  have hfun : linearizedLogZNG N C S =
      -(fun b ↦ ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) * b ^ (k / 2 + 1)) := by
    ext b
    simp only [Pi.neg_apply]
    rw [linearizedLogZNG_def, weakNonGaussianFactor_zero N C hS b, sub_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [linearizedDimDiscrepancy_eq_neg_two_mul, hfun, iteratedDeriv_neg]
  have hsum1 : iteratedDeriv 2
      (fun b ↦ ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) * b ^ (k / 2 + 1)) beta =
      ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) *
          iteratedDeriv 2 (fun b : ℝ ↦ b ^ (k / 2 + 1)) beta := by
    have h1 : (fun b ↦ ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) * b ^ (k / 2 + 1)) =
        ∑ k ∈ (Finset.Icc 4 N).filter Even, fun b ↦ ∑ μ : Fin k → Fin n,
          (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) * b ^ (k / 2 + 1) := by
      ext b
      simp only [Finset.sum_apply]
    rw [h1, iteratedDeriv_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 : (fun b ↦ ∑ μ : Fin k → Fin n,
          (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) * b ^ (k / 2 + 1)) =
          ∑ μ : Fin k → Fin n, fun b ↦
            (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) * b ^ (k / 2 + 1) := by
        ext b
        simp only [Finset.sum_apply]
      rw [h2, iteratedDeriv_sum]
      · refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [iteratedDeriv_const_mul]
        exact (contDiff_id.pow (k / 2 + 1)).contDiffAt
      · intro μ _
        exact ((contDiff_id.pow (k / 2 + 1)).const_smul
          (C k μ / (k.factorial : ℝ) * wickPairingSum S μ)).contDiffAt
    · intro k _
      exact ContDiffAt.sum (s := Finset.univ) fun μ _ ↦
        ((contDiff_id.pow (k / 2 + 1)).const_smul
          (C k μ / (k.factorial : ℝ) * wickPairingSum S μ)).contDiffAt
  rw [hsum1]
  have hmul : -2 * beta ^ 2 *
      -(∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) *
          iteratedDeriv 2 (fun b : ℝ ↦ b ^ (k / 2 + 1)) beta) =
      ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) *
          (2 * beta ^ 2 * iteratedDeriv 2 (fun b : ℝ ↦ b ^ (k / 2 + 1)) beta) := by
    have hneg : -2 * beta ^ 2 *
        -(∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
          (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) *
            iteratedDeriv 2 (fun b : ℝ ↦ b ^ (k / 2 + 1)) beta) =
        (2 * beta ^ 2) *
          (∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
            (C k μ / (k.factorial : ℝ) * wickPairingSum S μ) *
              iteratedDeriv 2 (fun b : ℝ ↦ b ^ (k / 2 + 1)) beta) := by ring
    rw [hneg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  rw [hmul]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  have hk4 : 4 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hke : Even k := (Finset.mem_filter.mp hk).2
  rw [two_mul_sq_iteratedDeriv_two_pow_even hk4 hke beta]
  have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk_eq.symm
    conv_lhs => rw [hk_eq, Nat.factorial_succ]
    push_cast
    rw [hk_cast]
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac1 : ((k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  rw [hfac]
  field_simp [hkne, hfac1]

/-- Linearized heat capacity analogue `C_non-Gauss(β) = n / 2 + β^2 ∂_β^2 (Z_NG(β, 0) - 1)`. -/
noncomputable def linearizedHeatCapacity {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) : ℝ :=
  (n : ℝ) / 2 + beta ^ 2 * iteratedDeriv 2 (linearizedLogZNG N C S) beta

/-- Linearized heat-capacity discrepancy `ΔC := C_Gauss - C_non-Gauss` (Eq. (86)). -/
noncomputable def linearizedHeatCapacityDiscrepancy {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) : ℝ :=
  (n : ℝ) / 2 - linearizedHeatCapacity N C S beta

/-- Relation `ΔC = Δn / 2` between heat-capacity and effective-dimension discrepancies. -/
theorem linearizedHeatCapacityDiscrepancy_eq_half_dimDiscrepancy {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) :
    linearizedHeatCapacityDiscrepancy N C S beta =
      linearizedDimDiscrepancy N C S beta / 2 := by
  rw [linearizedHeatCapacityDiscrepancy, linearizedHeatCapacity,
    linearizedDimDiscrepancy_eq_neg_two_mul]
  ring

/-- Closed-form linearized heat-capacity discrepancy `ΔC` (Eq. (86)). -/
theorem linearizedHeatCapacityDiscrepancy_eq {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    (beta : ℝ) :
    linearizedHeatCapacityDiscrepancy N C S beta =
      (1 / 4 : ℝ) * ∑ k ∈ (Finset.Icc 4 N).filter Even, ∑ μ : Fin k → Fin n,
        C k μ * (((k : ℝ) + 2) / ((k - 1).factorial : ℝ)) *
          beta ^ (k / 2 + 1) * wickPairingSum S μ := by
  rw [linearizedHeatCapacityDiscrepancy_eq_half_dimDiscrepancy,
    linearizedDimDiscrepancy_eq N C hS beta, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  ring

/-- Nonnegativity of `Δn` (hence `n_eff ≤ n` in the linearized regime) when `β ≥ 0`, all
even-order cumulants `C_{μ_1…μ_k} ≥ 0`, and `S` is symmetric with nonnegative entries. -/
theorem linearizedDimDiscrepancy_nonneg {n : ℕ} (N : ℕ)
    (C : ∀ k : ℕ, (Fin k → Fin n) → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm)
    {beta : ℝ} (hbeta : 0 ≤ beta)
    (hC : ∀ k ∈ (Finset.Icc 4 N).filter Even, ∀ μ : Fin k → Fin n, 0 ≤ C k μ)
    (hS_nonneg : ∀ i j : Fin n, 0 ≤ S i j) :
    0 ≤ linearizedDimDiscrepancy N C S beta ∧
      linearizedEffectiveDimension N C S beta ≤ (n : ℝ) := by
  have hnonneg : 0 ≤ linearizedDimDiscrepancy N C S beta := by
    rw [linearizedDimDiscrepancy_eq N C hS beta]
    refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun μ _ ↦ ?_
    have hwick : 0 ≤ wickPairingSum S μ :=
      Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hS_nonneg _ _
    have hCk : 0 ≤ C k μ := hC k hk μ
    have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k - 1))
    have hnum : 0 ≤ (k : ℝ) + 2 := add_nonneg (Nat.cast_nonneg k) zero_le_two
    have hcoeff : 0 ≤ ((k : ℝ) + 2) / (2 * ((k - 1).factorial : ℝ)) :=
      div_nonneg hnum (mul_nonneg zero_le_two hfac_pos.le)
    have hbpow : 0 ≤ beta ^ (k / 2 + 1) := pow_nonneg hbeta _
    exact mul_nonneg (mul_nonneg (mul_nonneg hCk hcoeff) hbpow) hwick
  refine ⟨hnonneg, ?_⟩
  rw [linearizedDimDiscrepancy] at hnonneg
  linarith

/-- Single-order discrepancy contribution `Δn_k(β)` of an even cumulant order `k` (Eq. (87)). -/
noncomputable def orderDimDiscrepancy {n : ℕ} (k : ℕ)
    (C_k : (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (beta : ℝ) : ℝ :=
  ∑ μ : Fin k → Fin n,
    C_k μ * (((k : ℝ) + 2) / (2 * ((k - 1).factorial : ℝ))) *
      beta ^ (k / 2 + 1) * wickPairingSum S μ

/-- Temperature scaling `|Δn_k(1 / T)| = |A_k| T^{-k/2 - 1}` for even order `k` and `0 < T`
(Eq. (87)). -/
theorem abs_orderDimDiscrepancy_inv_temp {n k : ℕ} (hke : Even k)
    (C_k : (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {T : ℝ} (hT : 0 < T) :
    |orderDimDiscrepancy k C_k S T⁻¹| =
      |∑ μ : Fin k → Fin n,
        C_k μ * (((k : ℝ) + 2) / (2 * ((k - 1).factorial : ℝ))) * wickPairingSum S μ| *
        T ^ (-(k : ℝ) / 2 - 1) := by
  have hfactor : orderDimDiscrepancy k C_k S T⁻¹ =
      (∑ μ : Fin k → Fin n,
        C_k μ * (((k : ℝ) + 2) / (2 * ((k - 1).factorial : ℝ))) * wickPairingSum S μ) *
        (T⁻¹) ^ (k / 2 + 1) := by
    rw [orderDimDiscrepancy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    ring
  have hpow_rpow : (T⁻¹) ^ (k / 2 + 1) = T ^ (-(k : ℝ) / 2 - 1) := by
    rcases hke with ⟨m, hm⟩
    have hk_div : k / 2 = m := by omega
    have hk_cast : (k : ℝ) = 2 * (m : ℝ) := by
      have : k = 2 * m := by omega
      exact_mod_cast this
    rw [hk_div, hk_cast, ← Real.rpow_natCast T⁻¹ (m + 1), Real.inv_rpow hT.le,
      ← Real.rpow_neg hT.le]
    congr 1
    push_cast
    ring
  rw [hfactor, hpow_rpow, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hT _)]

/-- Monotonic decay of `|Δn_k(1 / T)|` with increasing temperature `0 < T₁ < T₂` for any
non-vanishing even cumulant order `k ≥ 4` (Eq. (87), Figure 8). -/
theorem abs_orderDimDiscrepancy_inv_temp_anti {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k)
    (C_k : (Fin k → Fin n) → ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∑ μ : Fin k → Fin n,
      C_k μ * (((k : ℝ) + 2) / (2 * ((k - 1).factorial : ℝ))) * wickPairingSum S μ ≠ 0)
    {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ < T₂) :
    |orderDimDiscrepancy k C_k S T₂⁻¹| < |orderDimDiscrepancy k C_k S T₁⁻¹| := by
  have hT₂ : 0 < T₂ := hT₁.trans hT₁₂
  rw [abs_orderDimDiscrepancy_inv_temp hke C_k S hT₂,
    abs_orderDimDiscrepancy_inv_temp hke C_k S hT₁]
  refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr hA)
  have hexp : -(k : ℝ) / 2 - 1 < 0 := by
    have hk_pos : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  exact Real.rpow_lt_rpow_of_neg hT₁ hT₁₂ hexp

end

end Papers.arxiv_2411_13625
