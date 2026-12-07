module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haolin Zou, Arnab Auddy, Kamiar Rahnama Rad, Arian Maleki, "Theoretical Analysis of Leave-one-out
Cross Validation for Non-differentiable Penalties under High-dimensional Settings",
arXiv:2402.08543 (v2), https://arxiv.org/abs/2402.08543. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2402_08543.RiskBoundV2

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Second-Moment Bound for Leave-One-Out Risk Error Term $V_1$

This module formalizes Lemma `\label{lem:v1}` and its proof in Appendix `\label{sec:pf-lemv1}` of
Zou, Auddy, Rahnama Rad, and Maleki (`arXiv:2402.08543v2`), bounding the second moment of the
first cross-validation error decomposition term $V_1$ via leave-two-out conditional orthogonality
and stability:

- `Papers.«arxiv-2402.08543».cv1Const`, `Papers.«arxiv-2402.08543».cv1Const_def`,
  `Papers.«arxiv-2402.08543».cv1Const_nonneg`
- `Papers.«arxiv-2402.08543».memLp_cvTermV1_and_integral_sq_le`

## Main declarations

- `Papers.«arxiv-2402.08543».cv1Const`
- `Papers.«arxiv-2402.08543».cv1Const_nonneg`
- `Papers.«arxiv-2402.08543».memLp_cvTermV1_and_integral_sq_le`

## Source correspondence

Corresponds to `Consistency_LO.tex` (`arXiv:2402.08543v2`):
- Section 3.2, `\label{lem:v1}` (lines 815–823) and Appendix `\label{sec:pf-lemv1}`,
  `\label{eq:constant_v2}` (lines 1674–1816): `cv1Const`,
  `memLp_cvTermV1_and_integral_sq_le`.

## Formalization notes

1. As in `RiskBoundV2.lean`, for $p = 1$ the Gaussian eighth-norm moment satisfies
   $\mathbb{E}\|X_i\|^8 \le 105 C_X^4$ rather than $24 C_X^4$, so `cv1Const` replaces $(24)^{1/4}$
   by $(105)^{1/4}$ to hold uniformly for all $p \ge 1$, $n \ge 1$.
2. As documented in `MomentBounds.lean`, the moment constants $C_\phi$, $C_\beta$, and $C_\ell$
   additionally depend on the polynomial-growth constant $C$ from Assumption A5, and the
   estimator moment bounds require $0 \in \Theta$ and $r_0(0) = 0$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace MatrixOrder NNReal ENNReal Topology

namespace Papers.arxiv_2402_08543

section V1Bound

/-- Explicit constant `C_{v1}` in `\label{lem:v1}` and `\label{eq:constant_v2}` bounding
`n * 𝔼[V_1^2]`. -/
def cv1Const (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) : ℝ :=
  2 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 *
      (1 + (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y s)) +
    33 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (max C_X 0) ^ 2 *
      (ellDerivMomentConst γ₀ lam η C C_X s C_Y) ^ ((1 : ℝ) / 4) * max γ₀ 0 *
      Real.sqrt (1 + (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (2 * s))) /
      (min (2 * lam * η) 1) ^ 2

/-- Definitional unfolding of `cv1Const`. -/
theorem cv1Const_def (γ₀ lam η C C_X : ℝ) (s : ℕ) (C_Y : ℕ → ℝ) :
    cv1Const γ₀ lam η C C_X s C_Y =
      2 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 *
          (1 + (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y s)) +
        33 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * (max C_X 0) ^ 2 *
          (ellDerivMomentConst γ₀ lam η C C_X s C_Y) ^ ((1 : ℝ) / 4) * max γ₀ 0 *
          Real.sqrt (1 + (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (2 * s))) /
          (min (2 * lam * η) 1) ^ 2 :=
  rfl

/-- Nonnegativity of `cv1Const` under nonnegative parameters. -/
theorem cv1Const_nonneg {γ₀ lam η C C_X : ℝ} {s : ℕ} (C_Y : ℕ → ℝ)
    (hγ₀ : 0 ≤ γ₀) (hlam : 0 ≤ lam) (hη : 0 ≤ η) (hC : 0 ≤ C) :
    0 ≤ cv1Const γ₀ lam η C C_X s C_Y := by
  rw [cv1Const_def]
  have hb_nn : 0 ≤ 1 + (if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y s) := by
    split_ifs
    · norm_num
    · linarith [betaMomentConst_nonneg (s := s) C_Y (s : ℝ) hγ₀ hlam hη hC]
  have hell_nn := ellDerivMomentConst_nonneg (C_X := C_X) (s := s) C_Y hγ₀ hlam hη hC
  exact add_nonneg (mul_nonneg (by positivity) hb_nn)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (sq_nonneg _)) (Real.rpow_nonneg hell_nn _)) (le_max_right _ _)) (Real.sqrt_nonneg _))
      (sq_nonneg _))

private lemma integral_centered_condExp_mul_zero {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {A F : Ω → ℝ}
    (hA_L2 : MemLp A 2 P) (hF_L2 : MemLp F 2 P) (hA_meas : StronglyMeasurable[m] A) :
    ∫ ω, A ω * (F ω - P[F | m] ω) ∂P = 0 := by
  have : SigmaFinite (P.trim hm) := inferInstance
  let Fc : Ω → ℝ := fun ω ↦ F ω - P[F | m] ω
  have hFc_L2 : MemLp Fc 2 P := hF_L2.sub (hF_L2.condExp one_le_two)
  have hpull : P[A * Fc | m] =ᵐ[P] A * P[Fc | m] :=
    condExp_mul_of_stronglyMeasurable_left hA_meas
      (hA_L2.integrable_mul hFc_L2) (hFc_L2.integrable one_le_two)
  have hFc_ce_zero : P[Fc | m] =ᵐ[P] 0 := by
    have hF_int : Integrable F P := hF_L2.integrable one_le_two
    have hce_int : Integrable (P[F | m]) P := integrable_condExp
    have hsub := condExp_sub hF_int hce_int m
    have hconst : P[P[F | m] | m] = P[F | m] :=
      condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp hce_int
    filter_upwards [hsub] with ω hω
    change P[F - P[F | m] | m] ω = 0
    rw [hω, Pi.sub_apply, hconst, sub_self]
  calc ∫ ω, A ω * Fc ω ∂P
      = ∫ ω, P[A * Fc | m] ω ∂P := (integral_condExp hm).symm
    _ = ∫ ω, (A * P[Fc | m]) ω ∂P := integral_congr_ae hpull
    _ = ∫ _ω, (0 : ℝ) ∂P :=
        integral_congr_ae (hFc_ce_zero.mono fun ω hω ↦ by simp [Pi.mul_apply, hω])
    _ = 0 := integral_zero Ω ℝ

private lemma cross_product_eq_rem_of_orthog {Ω : Type*} {mᵢ mⱼ mᵢⱼ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmᵢ : mᵢ ≤ mΩ) (hmⱼ : mⱼ ≤ mΩ) (hm_lt_i : mᵢⱼ ≤ mᵢ) (hm_lt_j : mᵢⱼ ≤ mⱼ)
    {Φᵢ Φⱼ Uᵢ Uⱼ : Ω → ℝ}
    (hΦᵢ_L2 : MemLp Φᵢ 2 P) (hΦⱼ_L2 : MemLp Φⱼ 2 P)
    (hUᵢ_L2 : MemLp Uᵢ 2 P) (hUⱼ_L2 : MemLp Uⱼ 2 P)
    (hUᵢ_meas_j : StronglyMeasurable[mⱼ] Uᵢ) (hUⱼ_meas_i : StronglyMeasurable[mᵢ] Uⱼ)
    (hUᵢ_ce : P[Uᵢ | mᵢ] =ᵐ[P] P[Uᵢ | mᵢⱼ]) (hUⱼ_ce : P[Uⱼ | mⱼ] =ᵐ[P] P[Uⱼ | mᵢⱼ]) :
    ∫ ω, (Φᵢ ω - P[Φᵢ | mᵢ] ω) * (Φⱼ ω - P[Φⱼ | mⱼ] ω) ∂P =
      ∫ ω, ((Φᵢ ω - Uᵢ ω) - P[Φᵢ - Uᵢ | mᵢ] ω) *
        ((Φⱼ ω - Uⱼ ω) - P[Φⱼ - Uⱼ | mⱼ] ω) ∂P := by
  let Wᵢ : Ω → ℝ := fun ω ↦ Φᵢ ω - P[Φᵢ | mᵢ] ω
  let Wⱼ : Ω → ℝ := fun ω ↦ Φⱼ ω - P[Φⱼ | mⱼ] ω
  let Aᵢ : Ω → ℝ := fun ω ↦ Uᵢ ω - P[Uᵢ | mᵢⱼ] ω
  let Aⱼ : Ω → ℝ := fun ω ↦ Uⱼ ω - P[Uⱼ | mᵢⱼ] ω
  let Bᵢ : Ω → ℝ := fun ω ↦ (Φᵢ ω - Uᵢ ω) - P[Φᵢ - Uᵢ | mᵢ] ω
  let Bⱼ : Ω → ℝ := fun ω ↦ (Φⱼ ω - Uⱼ ω) - P[Φⱼ - Uⱼ | mⱼ] ω
  have hWⱼ_L2 : MemLp Wⱼ 2 P := hΦⱼ_L2.sub (hΦⱼ_L2.condExp one_le_two)
  have hAᵢ_L2 : MemLp Aᵢ 2 P := hUᵢ_L2.sub (hUᵢ_L2.condExp one_le_two)
  have hAⱼ_L2 : MemLp Aⱼ 2 P := hUⱼ_L2.sub (hUⱼ_L2.condExp one_le_two)
  have hBᵢ_L2 : MemLp Bᵢ 2 P := (hΦᵢ_L2.sub hUᵢ_L2).sub ((hΦᵢ_L2.sub hUᵢ_L2).condExp one_le_two)
  have hBⱼ_L2 : MemLp Bⱼ 2 P := (hΦⱼ_L2.sub hUⱼ_L2).sub ((hΦⱼ_L2.sub hUⱼ_L2).condExp one_le_two)
  have hWᵢ_split : Wᵢ =ᵐ[P] fun ω ↦ Aᵢ ω + Bᵢ ω := by
    filter_upwards [condExp_sub (hΦᵢ_L2.integrable one_le_two) (hUᵢ_L2.integrable one_le_two) mᵢ,
      hUᵢ_ce] with ω h1 h2
    dsimp only [Wᵢ, Aᵢ, Bᵢ]; rw [Pi.sub_apply] at h1; linarith
  have hWⱼ_split : Wⱼ =ᵐ[P] fun ω ↦ Aⱼ ω + Bⱼ ω := by
    filter_upwards [condExp_sub (hΦⱼ_L2.integrable one_le_two) (hUⱼ_L2.integrable one_le_two) mⱼ,
      hUⱼ_ce] with ω h1 h2
    dsimp only [Wⱼ, Aⱼ, Bⱼ]; rw [Pi.sub_apply] at h1; linarith
  have hzero_Ai_Wj : ∫ ω, Aᵢ ω * Wⱼ ω ∂P = 0 :=
    integral_centered_condExp_mul_zero hmⱼ hAᵢ_L2 hΦⱼ_L2
      (hUᵢ_meas_j.sub (stronglyMeasurable_condExp.mono hm_lt_j))
  have hzero_Bi_Aj : ∫ ω, Bᵢ ω * Aⱼ ω ∂P = 0 := by
    rw [show (∫ ω, Bᵢ ω * Aⱼ ω ∂P) = ∫ ω, Aⱼ ω * Bᵢ ω ∂P by congr 1 with ω; ring]
    exact integral_centered_condExp_mul_zero hmᵢ hAⱼ_L2 (hΦᵢ_L2.sub hUᵢ_L2)
      (hUⱼ_meas_i.sub (stronglyMeasurable_condExp.mono hm_lt_i))
  have hint_AiWj : Integrable (fun ω ↦ Aᵢ ω * Wⱼ ω) P := hAᵢ_L2.integrable_mul hWⱼ_L2
  have hint_BiAj : Integrable (fun ω ↦ Bᵢ ω * Aⱼ ω) P := hBᵢ_L2.integrable_mul hAⱼ_L2
  have hint_sum12 : Integrable (fun ω ↦ Aᵢ ω * Wⱼ ω + Bᵢ ω * Aⱼ ω) P := hint_AiWj.add hint_BiAj
  have hint_BiBj : Integrable (fun ω ↦ Bᵢ ω * Bⱼ ω) P := hBᵢ_L2.integrable_mul hBⱼ_L2
  have hexp_ae : (fun ω ↦ Wᵢ ω * Wⱼ ω) =ᵐ[P]
      fun ω ↦ (Aᵢ ω * Wⱼ ω + Bᵢ ω * Aⱼ ω) + Bᵢ ω * Bⱼ ω := by
    filter_upwards [hWᵢ_split, hWⱼ_split] with ω h1 h2
    calc Wᵢ ω * Wⱼ ω = (Aᵢ ω + Bᵢ ω) * Wⱼ ω := by rw [h1]
      _ = Aᵢ ω * Wⱼ ω + Bᵢ ω * (Aⱼ ω + Bⱼ ω) := by rw [add_mul, h2]
      _ = (Aᵢ ω * Wⱼ ω + Bᵢ ω * Aⱼ ω) + Bᵢ ω * Bⱼ ω := by ring
  calc ∫ ω, Wᵢ ω * Wⱼ ω ∂P
      = ∫ ω, ((Aᵢ ω * Wⱼ ω + Bᵢ ω * Aⱼ ω) + Bᵢ ω * Bⱼ ω) ∂P := integral_congr_ae hexp_ae
    _ = (∫ ω, Aᵢ ω * Wⱼ ω ∂P + ∫ ω, Bᵢ ω * Aⱼ ω ∂P) + ∫ ω, Bᵢ ω * Bⱼ ω ∂P := by
        rw [integral_add hint_sum12 hint_BiBj, integral_add hint_AiWj hint_BiAj]
    _ = ∫ ω, Bᵢ ω * Bⱼ ω ∂P := by rw [hzero_Ai_Wj, hzero_Bi_Aj]; ring

private lemma leaveTwo_remainder_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ φ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_growth : IsPolyGrowthLoss C s ℓ)
    (hφ_meas : Measurable (Function.uncurry φ)) (hφ_growth : IsPolyGrowthLoss C s φ)
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hY_indep : iIndepFun Y P)
    (hX_law : ∀ j, HasLaw (X j) (multivariateGaussian 0 Cov) P)
    (hY_mom : ∀ j, HasBoundedMoments P (Y j) C_Y)
    (k l : Fin n)
    (hΦk_L2 : MemLp (fun ω ↦ φ (Y k ω) ⟪X k ω,
      rermMinimizerLeaveOne k Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)⟫_ℝ) 2 P) :
    let βLOk := fun ω ↦ rermMinimizerLeaveOne k Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
    let βLTkl := fun ω ↦ rermMinimizerLeaveTwo k l Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
    let B2s := if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (2 * s)
    let C_v1_2 := 33 * (phiMomentConst C s C_X (C_Y (4 * s))) ^ 2 * C_X ^ 2 *
      (ellDerivMomentConst γ₀ lam η C C_X s C_Y) ^ ((1 : ℝ) / 4) * γ₀ *
      Real.sqrt (1 + B2s) / (min (2 * lam * η) 1) ^ 2
    MemLp (fun ω ↦ φ (Y k ω) ⟪X k ω, βLOk ω⟫_ℝ - φ (Y k ω) ⟪X k ω, βLTkl ω⟫_ℝ) 2 P ∧
      ∫ ω, (φ (Y k ω) ⟪X k ω, βLOk ω⟫_ℝ - φ (Y k ω) ⟪X k ω, βLTkl ω⟫_ℝ) ^ 2 ∂P ≤
        C_v1_2 / n := by
  intro βLOk βLTkl B2s C_v1_2
  have : IsProbabilityMeasure P := (hX_law k).isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hℓ_cont_y : ∀ a, Continuous (ℓ a) := fun a ↦ (hℓ_growth.differentiable a).continuous
  have hk_not_lo : k ∉ Finset.univ.erase k := Finset.notMem_erase k Finset.univ
  have hk_not_lt : k ∉ (Finset.univ.erase k).erase l := fun h ↦
    hk_not_lo (Finset.erase_subset l _ h)
  have hl_not_lt : l ∉ (Finset.univ.erase k).erase l := Finset.notMem_erase l _
  have hm_sub_lo : subsetSigmaAlg (Finset.univ.erase k) Y X ≤ mΩ :=
    subsetSigmaAlg_le _ (fun j _ ↦ hY_meas j) (fun j _ ↦ hX_meas j)
  have hm_sub_lt : subsetSigmaAlg ((Finset.univ.erase k).erase l) Y X ≤ mΩ :=
    subsetSigmaAlg_le _ (fun j _ ↦ hY_meas j) (fun j _ ↦ hX_meas j)
  have hW_lo : Measurable[subsetSigmaAlg (Finset.univ.erase k) Y X] βLOk := by
    have := measurable_rermMinimizerLeaveOne_leaveOneSigmaAlg k Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt
    rwa [leaveOneSigmaAlg_def] at this
  have hW_lt : Measurable[subsetSigmaAlg ((Finset.univ.erase k).erase l) Y X] βLTkl := by
    have := measurable_rermMinimizerLeaveTwo_leaveTwoSigmaAlg k l Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt
    rwa [leaveTwoSigmaAlg_def] at this
  have hβLO_meas : Measurable βLOk := hW_lo.mono hm_sub_lo le_rfl
  have hβLT_meas : Measurable βLTkl := hW_lt.mono hm_sub_lt le_rfl
  have hind_Zk_lo := indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas hk_not_lo
  have hind_Zk_lt := indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas hk_not_lt
  have hU_mom := integral_inv_p_norm_sq_pow_le_leaveTwo hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
    hY_meas hX_meas hY_mom k l s
  have hU_sq := integrable_polyBound_sq_of_indepFun hp hm_sub_lt hW_lt hU_mom.1 hU_mom.2
    (hY_meas k) (hX_meas k) hind_Zk_lt hCov_psd hCX hCov_le (hX_law k) (hY_mom k) hφ_meas
    hφ_growth.abs_le
  have hU_meas : Measurable (fun ω ↦ φ (Y k ω) ⟪X k ω, βLTkl ω⟫_ℝ) :=
    hφ_meas.comp ((hY_meas k).prodMk (continuous_inner.measurable.comp
      ((hX_meas k).prodMk hβLT_meas)))
  let R : Ω → ℝ := fun ω ↦ φ (Y k ω) ⟪X k ω, βLOk ω⟫_ℝ - φ (Y k ω) ⟪X k ω, βLTkl ω⟫_ℝ
  have hR_L2 : MemLp R 2 P :=
    hΦk_L2.sub ((memLp_two_iff_integrable_sq hU_meas.aestronglyMeasurable).mpr hU_sq.1)
  refine ⟨hR_L2, ?_⟩
  have hdφ_meas := measurable_deriv_of_measurable_uncurry hφ_meas hφ_growth.differentiable
  have hB2s_eq : (if 2 * s = 0 then (1 : ℝ) else betaMomentConst γ₀ lam η C s C_Y (2 * s : ℕ)) =
      B2s := by dsimp only [B2s]; simp [Nat.cast_mul]
  have hβLO_mom2s := integral_inv_p_norm_sq_pow_le_leaveOne hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
    hY_meas hX_meas hY_mom k (2 * s)
  have hβLT_mom2s := integral_inv_p_norm_sq_pow_le_leaveTwo hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
    hY_meas hX_meas hY_mom k l (2 * s)
  rw [hB2s_eq] at hβLO_mom2s hβLT_mom2s
  have hd1_4 := integrable_polyBound_pow_four_of_indepFun hp hm_sub_lo hW_lo
    hβLO_mom2s.1 hβLO_mom2s.2 (hY_meas k) (hX_meas k) hind_Zk_lo hCov_psd hCX hCov_le
    (hX_law k) (hY_mom k) hdφ_meas hφ_growth.abs_deriv_le
  have hd2_4 := integrable_polyBound_pow_four_of_indepFun hp hm_sub_lt hW_lt
    hβLT_mom2s.1 hβLT_mom2s.2 (hY_meas k) (hX_meas k) hind_Zk_lt hCov_psd hCX hCov_le
    (hX_law k) (hY_mom k) hdφ_meas hφ_growth.abs_deriv_le
  let d₁ : Ω → ℝ := fun ω ↦ |deriv (φ (Y k ω)) ⟪X k ω, βLOk ω⟫_ℝ|
  let d₂ : Ω → ℝ := fun ω ↦ |deriv (φ (Y k ω)) ⟪X k ω, βLTkl ω⟫_ℝ|
  let D : Ω → ℝ := fun ω ↦ d₁ ω + d₂ ω
  have hd₁_meas : Measurable d₁ := continuous_abs.measurable.comp
    (hdφ_meas.comp ((hY_meas k).prodMk (continuous_inner.measurable.comp
      ((hX_meas k).prodMk hβLO_meas))))
  have hd₂_meas : Measurable d₂ := continuous_abs.measurable.comp
    (hdφ_meas.comp ((hY_meas k).prodMk (continuous_inner.measurable.comp
      ((hX_meas k).prodMk hβLT_meas))))
  have hD_meas : Measurable D := hd₁_meas.add hd₂_meas
  have hD4_pt : ∀ ω, D ω ^ 4 ≤ 8 * ((deriv (φ (Y k ω)) ⟪X k ω, βLOk ω⟫_ℝ) ^ 4 +
      (deriv (φ (Y k ω)) ⟪X k ω, βLTkl ω⟫_ℝ) ^ 4) := fun ω ↦ by
    have h1 : (d₁ ω + d₂ ω) ^ 2 ≤ 2 * (d₁ ω ^ 2 + d₂ ω ^ 2) := by
      nlinarith [sq_nonneg (d₁ ω - d₂ ω)]
    have h2 : (d₁ ω ^ 2 + d₂ ω ^ 2) ^ 2 ≤ 2 * (d₁ ω ^ 4 + d₂ ω ^ 4) := by
      nlinarith [sq_nonneg (d₁ ω ^ 2 - d₂ ω ^ 2)]
    have habs1 : d₁ ω ^ 4 = (deriv (φ (Y k ω)) ⟪X k ω, βLOk ω⟫_ℝ) ^ 4 := by
      dsimp only [d₁]; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    have habs2 : d₂ ω ^ 4 = (deriv (φ (Y k ω)) ⟪X k ω, βLTkl ω⟫_ℝ) ^ 4 := by
      dsimp only [d₂]; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    calc D ω ^ 4
        = ((d₁ ω + d₂ ω) ^ 2) ^ 2 := by dsimp only [D]; ring
      _ ≤ (2 * (d₁ ω ^ 2 + d₂ ω ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ ≤ 2 ^ 2 * (2 * (d₁ ω ^ 4 + d₂ ω ^ 4)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2 ^ 2)
      _ = 8 * ((deriv (φ (Y k ω)) ⟪X k ω, βLOk ω⟫_ℝ) ^ 4 +
            (deriv (φ (Y k ω)) ⟪X k ω, βLTkl ω⟫_ℝ) ^ 4) := by rw [habs1, habs2]; ring
  have hD4_dom : Integrable (fun ω ↦ 8 * ((deriv (φ (Y k ω)) ⟪X k ω, βLOk ω⟫_ℝ) ^ 4 +
      (deriv (φ (Y k ω)) ⟪X k ω, βLTkl ω⟫_ℝ) ^ 4)) P := (hd1_4.1.add hd2_4.1).const_mul 8
  have hD4_int : Integrable (fun ω ↦ D ω ^ 4) P :=
    hD4_dom.mono' (hD_meas.pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hD4_pt ω)
  have hD2_L2 : MemLp (fun ω ↦ D ω ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (hD_meas.pow_const 2).aestronglyMeasurable).mpr
      (hD4_int.congr (Eventually.of_forall fun ω ↦ by dsimp only; ring))
  let c_phi : ℝ := phiMomentConst C s C_X (C_Y (4 * s))
  have hD4_bd : ∫ ω, D ω ^ 4 ∂P ≤ 32 * c_phi ^ 4 * (1 + B2s) := by
    calc ∫ ω, D ω ^ 4 ∂P
        ≤ 8 * (∫ ω, (deriv (φ (Y k ω)) ⟪X k ω, βLOk ω⟫_ℝ) ^ 4 ∂P +
            ∫ ω, (deriv (φ (Y k ω)) ⟪X k ω, βLTkl ω⟫_ℝ) ^ 4 ∂P) :=
          (integral_mono hD4_int hD4_dom hD4_pt).trans_eq
            (by rw [integral_const_mul, integral_add hd1_4.1 hd2_4.1])
      _ ≤ 8 * (2 * c_phi ^ 4 * (1 + B2s) + 2 * c_phi ^ 4 * (1 + B2s)) := by
          linarith [hd1_4.2, hd2_4.2]
      _ = 32 * c_phi ^ 4 * (1 + B2s) := by ring
  let V : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦ βLOk ω - βLTkl ω
  have hV_meas_lo : Measurable[subsetSigmaAlg (Finset.univ.erase k) Y X] V :=
    hW_lo.sub (hW_lt.mono (subsetSigmaAlg_mono (Finset.erase_subset l _) Y X) le_rfl)
  have hind_Zl_lt : Indep (MeasurableSpace.comap (fun ω ↦ (Y l ω, X l ω)) inferInstance)
      (leaveTwoSigmaAlg k l Y X) P := by
    rw [leaveTwoSigmaAlg_def]
    exact indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas hl_not_lt
  have hdl8_lt := integral_deriv_ell_pow_eight_le_leaveTwo hp hγ₀ hnp hlam hη_pos hη_lt
    hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
    hY_meas hX_meas hY_mom hCov_psd hCX hCov_le k l (hX_law l) hind_Zl_lt
  let c_ell : ℝ := ellDerivMomentConst γ₀ lam η C C_X s C_Y
  have hc_ell_nn : 0 ≤ c_ell :=
    ellDerivMomentConst_nonneg C_Y hγ₀.le hlam.le hη_pos.le hℓ_growth.pos.le
  obtain ⟨hLl2_L2, hsqrt_Ll4⟩ := dl_norm_pow_four_bound hp hc_ell_nn hCX hCov_psd hCov_le
    hℓ_meas hℓ_growth (hY_meas l) (hX_meas l) hβLT_meas (hX_law l) hdl8_lt.1 hdl8_lt.2
  let m_lam : ℝ := min (2 * lam * η) 1
  have hm_lam_pos : 0 < m_lam := lt_min (by positivity) zero_lt_one
  let L_l : Ω → ℝ := fun ω ↦ |deriv (ℓ (Y l ω)) ⟪X l ω, βLTkl ω⟫_ℝ| * ‖X l ω‖
  have hV_stab : ∀ ω, ‖V ω‖ ^ 4 ≤ (1 / m_lam ^ 4) * (L_l ω ^ 2) ^ 2 := fun ω ↦
    (pow_le_pow_left₀ (norm_nonneg (V ω))
      (norm_rermMinimizerLeaveOne_sub_leaveTwo_le_min k l (fun j ↦ Y j ω) (fun j ↦ X j ω)
        hΘ_closed hΘ_conv ⟨0, hΘ₀⟩ hℓ_growth.convexOn hℓ_growth.nonneg hℓ_cont_y
        (hℓ_growth.differentiable (Y l ω)) hr₀_conv hr₀_nn hr₀_cont hlam hη_pos hη_lt) 4).trans_eq
      (by ring)
  have hV4_dom : Integrable (fun ω ↦ (1 / m_lam ^ 4) * (L_l ω ^ 2) ^ 2) P :=
    hLl2_L2.integrable_sq.const_mul _
  have hV4_int : Integrable (fun ω ↦ ‖V ω‖ ^ 4) P :=
    hV4_dom.mono' ((continuous_norm.measurable.comp
      (hV_meas_lo.mono hm_sub_lo le_rfl)).pow_const 4).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hV_stab ω)
  have hind_Xk_lo : Indep (MeasurableSpace.comap (X k) inferInstance)
      (subsetSigmaAlg (Finset.univ.erase k) Y X) P :=
    indep_of_indep_of_le_left hind_Zk_lo
      (MeasurableSpace.comap_le_comap_of_eq_comp Prod.snd measurable_snd rfl)
  have hproj4 := integral_inner_pow_four_subset_le hp hm_sub_lo hV_meas_lo hV4_int
    (hX_meas k) hind_Xk_lo hCov_psd hCX hCov_le (hX_law k)
  have hproj2_meas : Measurable (fun ω ↦ ⟪X k ω, V ω⟫_ℝ ^ 2) :=
    (continuous_inner.measurable.comp ((hX_meas k).prodMk
      (hV_meas_lo.mono hm_sub_lo le_rfl))).pow_const 2
  have hproj2_L2 : MemLp (fun ω ↦ ⟪X k ω, V ω⟫_ℝ ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq hproj2_meas.aestronglyMeasurable).mpr
      (hproj4.1.congr (Eventually.of_forall fun ω ↦ by dsimp only; ring))
  have hR_pt_sq : ∀ ω, (R ω) ^ 2 ≤ D ω ^ 2 * ⟪X k ω, V ω⟫_ℝ ^ 2 := fun ω ↦ by
    have hconv := abs_sub_le_add_abs_deriv_mul_of_convexOn (hφ_growth.convexOn (Y k ω))
      (hφ_growth.differentiable (Y k ω)) ⟪X k ω, βLTkl ω⟫_ℝ ⟪X k ω, βLOk ω⟫_ℝ
    rw [← inner_sub_right] at hconv
    have hconv' : |R ω| ≤ D ω * |⟪X k ω, V ω⟫_ℝ| := by
      simpa only [R, D, d₁, d₂, V, add_comm (d₂ ω)] using hconv
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hconv' 2
  have hcs := integral_mul_le_sqrt_mul_sqrt_of_nonneg
    (fun ω ↦ sq_nonneg (D ω)) (fun ω ↦ sq_nonneg _) hD2_L2 hproj2_L2
  rw [show (∫ ω, (D ω ^ 2) ^ 2 ∂P) = ∫ ω, D ω ^ 4 ∂P by congr 1 with ω; ring,
    show (∫ ω, (⟪X k ω, V ω⟫_ℝ ^ 2) ^ 2 ∂P) = ∫ ω, ⟪X k ω, V ω⟫_ℝ ^ 4 ∂P by
      congr 1 with ω; ring] at hcs
  have hsqrt_D4 : Real.sqrt (∫ ω, D ω ^ 4 ∂P) ≤
      Real.sqrt 32 * c_phi ^ 2 * Real.sqrt (1 + B2s) :=
    (Real.sqrt_le_sqrt hD4_bd).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show c_phi ^ 4 = (c_phi ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)])
  have hV4_bd : ∫ ω, ‖V ω‖ ^ 4 ∂P ≤ (1 / m_lam ^ 4) * ∫ ω, (L_l ω ^ 2) ^ 2 ∂P :=
    (integral_mono hV4_int hV4_dom hV_stab).trans_eq (integral_const_mul _ _)
  have hsqrt_P4 : Real.sqrt (∫ ω, ⟪X k ω, V ω⟫_ℝ ^ 4 ∂P) ≤
      Real.sqrt 3 * (C_X / p) / m_lam ^ 2 *
        (c_ell ^ ((1 : ℝ) / 4) * (105 : ℝ) ^ ((1 : ℝ) / 4) * C_X) := by
    have hcomb : ∫ ω, ⟪X k ω, V ω⟫_ℝ ^ 4 ∂P ≤
        (3 * ((C_X / p) / m_lam ^ 2) ^ 2) * ∫ ω, (L_l ω ^ 2) ^ 2 ∂P :=
      (hproj4.2.trans (mul_le_mul_of_nonneg_left hV4_bd (by positivity))).trans_eq (by ring)
    refine ((Real.sqrt_le_sqrt hcomb).trans_eq ?_).trans
      (mul_le_mul_of_nonneg_left hsqrt_Ll4 (by positivity))
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (div_nonneg (div_nonneg hCX hp_pos.le) (sq_nonneg _)), mul_div_assoc]
  have hnum_v1 : Real.sqrt 32 * Real.sqrt 3 * (105 : ℝ) ^ ((1 : ℝ) / 4) ≤ 33 := by
    have h96 : Real.sqrt 32 * Real.sqrt 3 = Real.sqrt 96 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have h96_le : Real.sqrt 96 ≤ 49 / 5 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    rw [h96]
    exact (mul_le_mul h96_le fourth_root_105_le (by positivity) (by norm_num)).trans (by norm_num)
  have hp_inv_le : (p : ℝ)⁻¹ ≤ γ₀ / n := by
    rw [le_div_iff₀ hn_pos, mul_comm, ← div_eq_mul_inv]; exact hnp
  calc ∫ ω, (R ω) ^ 2 ∂P
      ≤ Real.sqrt (∫ ω, D ω ^ 4 ∂P) * Real.sqrt (∫ ω, ⟪X k ω, V ω⟫_ℝ ^ 4 ∂P) :=
        (integral_mono hR_L2.integrable_sq (hD2_L2.integrable_mul hproj2_L2) hR_pt_sq).trans hcs
    _ ≤ (Real.sqrt 32 * c_phi ^ 2 * Real.sqrt (1 + B2s)) *
          (Real.sqrt 3 * (C_X / p) / m_lam ^ 2 *
            (c_ell ^ ((1 : ℝ) / 4) * (105 : ℝ) ^ ((1 : ℝ) / 4) * C_X)) :=
        mul_le_mul hsqrt_D4 hsqrt_P4 (Real.sqrt_nonneg _) (by positivity)
    _ = (Real.sqrt 32 * Real.sqrt 3 * (105 : ℝ) ^ ((1 : ℝ) / 4)) *
          (c_phi ^ 2 * C_X ^ 2 * c_ell ^ ((1 : ℝ) / 4) * Real.sqrt (1 + B2s) / m_lam ^ 2) *
          (p : ℝ)⁻¹ := by rw [div_eq_mul_inv C_X]; ring
    _ ≤ 33 * (c_phi ^ 2 * C_X ^ 2 * c_ell ^ ((1 : ℝ) / 4) * Real.sqrt (1 + B2s) / m_lam ^ 2) *
          (γ₀ / n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hnum_v1 (by positivity)) hp_inv_le
          (inv_nonneg.mpr hp_pos.le) (by positivity)
    _ = C_v1_2 / n := by dsimp only [C_v1_2, c_phi, c_ell, m_lam]; ring

/-- Upper bound on `𝔼[V_1^2]` (`\label{lem:v1}`): under Assumptions A1–A5 with `0 ∈ Θ` and
`r₀ 0 = 0`, `cvTermV1` belongs to `L²(P)` and satisfies
`∫ ω, (cvTermV1 P φ Y X β̂_{/·} ω) ^ 2 ∂P ≤ cv1Const γ₀ lam η C C_X s C_Y / n`. -/
theorem memLp_cvTermV1_and_integral_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {γ₀ lam η C C_X : ℝ} {s : ℕ} {C_Y : ℕ → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {ℓ φ : ℝ → ℝ → ℝ}
    {r₀ : EuclideanSpace ℝ (Fin p) → ℝ} {Cov : Matrix (Fin p) (Fin p) ℝ}
    {Y₀ : Ω → ℝ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)}
    {Y : Fin n → Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    (hγ₀ : 0 < γ₀) (hnp : (n : ℝ) / p ≤ γ₀)
    (hlam : 0 < lam) (hη_pos : 0 < η) (hη_lt : η < 1)
    (hΘ_closed : IsClosed Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ₀ : (0 : EuclideanSpace ℝ (Fin p)) ∈ Θ)
    (hr₀_conv : ConvexOn ℝ Set.univ r₀) (hr₀_nn : ∀ β, 0 ≤ r₀ β) (hr₀_cont : Continuous r₀)
    (hr₀_zero : r₀ 0 = 0)
    (hℓ_meas : Measurable (Function.uncurry ℓ)) (hℓ_growth : IsPolyGrowthLoss C s ℓ)
    (hφ_meas : Measurable (Function.uncurry φ)) (hφ_growth : IsPolyGrowthLoss C s φ)
    (hCov_psd : Cov.PosSemidef) (hCX : 0 ≤ C_X)
    (hCov_le : ∀ v : EuclideanSpace ℝ (Fin p), ⟪v, Cov.toEuclideanLin v⟫_ℝ ≤ (C_X / p) * ‖v‖ ^ 2)
    (hiid : iIndepFun (fun k : Option (Fin n) ↦
      Option.elim k (fun ω ↦ (Y₀ ω, X₀ ω)) (fun j ω ↦ (Y j ω, X j ω))) P)
    (hY₀_meas : Measurable Y₀) (hX₀_meas : Measurable X₀)
    (hY_meas : ∀ j, Measurable (Y j)) (hX_meas : ∀ j, Measurable (X j))
    (hident : ∀ j, IdentDistrib (fun ω ↦ (Y j ω, X j ω)) (fun ω ↦ (Y₀ ω, X₀ ω)) P P)
    (hX₀_law : HasLaw X₀ (multivariateGaussian 0 Cov) P)
    (hY₀_mom : HasBoundedMoments P Y₀ C_Y) :
    MemLp (cvTermV1 P φ Y X
      (fun i ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω))) 2 P ∧
    ∫ ω, (cvTermV1 P φ Y X
      (fun i ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η
        (fun j ↦ Y j ω) (fun j ↦ X j ω)) ω) ^ 2 ∂P ≤
      cv1Const γ₀ lam η C C_X s C_Y / n := by
  have : IsProbabilityMeasure P := hX₀_law.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hℓ_cont_y : ∀ a, Continuous (ℓ a) := fun a ↦ (hℓ_growth.differentiable a).continuous
  obtain ⟨hY_indep, hX_law, hY_mom⟩ := iid_transfer_props hiid hident hX₀_law hY₀_mom
  let βLO : Fin n → Ω → EuclideanSpace ℝ (Fin p) :=
    fun i ω ↦ rermMinimizerLeaveOne i Θ ℓ r₀ lam η (fun j ↦ Y j ω) (fun j ↦ X j ω)
  let βLT : Fin n → Fin n → Ω → EuclideanSpace ℝ (Fin p) :=
    fun i j ω ↦ rermMinimizerLeaveTwo i j Θ ℓ r₀ lam η (fun k ↦ Y k ω) (fun k ↦ X k ω)
  have hm_lo : ∀ i, leaveOneSigmaAlg i Y X ≤ mΩ := fun i ↦ by
    rw [leaveOneSigmaAlg_def]
    exact subsetSigmaAlg_le (Finset.univ.erase i) (fun j _ ↦ hY_meas j) (fun j _ ↦ hX_meas j)
  have hm_lt : ∀ i j, leaveTwoSigmaAlg i j Y X ≤ mΩ := fun i j ↦ by
    rw [leaveTwoSigmaAlg_def]
    exact subsetSigmaAlg_le ((Finset.univ.erase i).erase j) (fun k _ ↦ hY_meas k)
      (fun k _ ↦ hX_meas k)
  have hβLO_meas_lo : ∀ i, Measurable[leaveOneSigmaAlg i Y X] (βLO i) := fun i ↦
    measurable_rermMinimizerLeaveOne_leaveOneSigmaAlg i Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt
  have hβLO_meas : ∀ i, Measurable (βLO i) := fun i ↦ (hβLO_meas_lo i).mono (hm_lo i) le_rfl
  have hβLT_meas_lt : ∀ i j, Measurable[leaveTwoSigmaAlg i j Y X] (βLT i j) := fun i j ↦
    measurable_rermMinimizerLeaveTwo_leaveTwoSigmaAlg i j Y X hΘ_closed hΘ_conv ⟨0, hΘ₀⟩
      hℓ_growth.convexOn hℓ_growth.nonneg hℓ_meas hℓ_cont_y hr₀_conv hr₀_nn hr₀_cont
      hlam hη_pos hη_lt
  let Z : Fin n → Ω → ℝ × EuclideanSpace ℝ (Fin p) := fun i ω ↦ (Y i ω, X i ω)
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ (hY_meas i).prodMk (hX_meas i)
  let Gφ : EuclideanSpace ℝ (Fin p) × (ℝ × EuclideanSpace ℝ (Fin p)) → ℝ :=
    fun q ↦ φ q.2.1 ⟪q.2.2, q.1⟫_ℝ
  have hGφ_meas : Measurable Gφ :=
    hφ_meas.comp ((measurable_fst.comp measurable_snd).prodMk (continuous_inner.measurable.comp
      ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
  let Φ : Fin n → Ω → ℝ := fun i ω ↦ φ (Y i ω) ⟪X i ω, βLO i ω⟫_ℝ
  let W_i : Fin n → Ω → ℝ := fun i ω ↦ Φ i ω - P[Φ i | leaveOneSigmaAlg i Y X] ω
  let c_phi : ℝ := phiMomentConst C s C_X (C_Y (4 * s))
  let Bs : ℝ := if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y s
  let B2s : ℝ := if s = 0 then 1 else betaMomentConst γ₀ lam η C s C_Y (2 * s)
  let c_ell : ℝ := ellDerivMomentConst γ₀ lam η C C_X s C_Y
  have hc_ell_nn : 0 ≤ c_ell :=
    ellDerivMomentConst_nonneg C_Y hγ₀.le hlam.le hη_pos.le hℓ_growth.pos.le
  let C_v1_1 : ℝ := 2 * c_phi ^ 2 * (1 + Bs)
  let C_v1_2 : ℝ := 33 * c_phi ^ 2 * C_X ^ 2 * c_ell ^ ((1 : ℝ) / 4) * γ₀ *
    Real.sqrt (1 + B2s) / (min (2 * lam * η) 1) ^ 2
  have hDiag : ∀ i, MemLp (Φ i) 2 P ∧ MemLp (W_i i) 2 P ∧
      ∫ ω, (W_i i ω) ^ 2 ∂P ≤ C_v1_1 := fun i ↦ by
    have hm_sub : subsetSigmaAlg (Finset.univ.erase i) Y X ≤ mΩ := by
      have := hm_lo i; rwa [leaveOneSigmaAlg_def] at this
    have hW_sub : Measurable[subsetSigmaAlg (Finset.univ.erase i) Y X] (βLO i) := by
      have := hβLO_meas_lo i; rwa [leaveOneSigmaAlg_def] at this
    have hind_sub := indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas
      (Finset.notMem_erase i Finset.univ)
    have hβ_mom_s := integral_inv_p_norm_sq_pow_le_leaveOne hp hγ₀ hnp hlam hη_pos hη_lt
      hΘ_closed hΘ_conv hΘ₀ hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hY_indep
      hY_meas hX_meas hY_mom i s
    have hsq := integrable_polyBound_sq_of_indepFun hp hm_sub hW_sub hβ_mom_s.1 hβ_mom_s.2
      (hY_meas i) (hX_meas i) hind_sub hCov_psd hCX hCov_le (hX_law i) (hY_mom i) hφ_meas
      hφ_growth.abs_le
    have hΦ_meas : Measurable (Φ i) := hGφ_meas.comp ((hβLO_meas i).prodMk (hZ_meas i))
    have hΦ_L2 : MemLp (Φ i) 2 P :=
      (memLp_two_iff_integrable_sq hΦ_meas.aestronglyMeasurable).mpr hsq.1
    have hcond := memLp_sub_condExp_and_integral_sq_le (hm_lo i) hΦ_L2
    exact ⟨hΦ_L2, hcond.1, hcond.2.trans hsq.2⟩
  have hRem_sq : ∀ k l,
      MemLp (fun ω ↦ Φ k ω - φ (Y k ω) ⟪X k ω, βLT k l ω⟫_ℝ) 2 P ∧
      ∫ ω, (Φ k ω - φ (Y k ω) ⟪X k ω, βLT k l ω⟫_ℝ) ^ 2 ∂P ≤ C_v1_2 / n := fun k l ↦
    leaveTwo_remainder_sq_le hn hp hγ₀ hnp hlam hη_pos hη_lt hΘ_closed hΘ_conv hΘ₀
      hr₀_conv hr₀_nn hr₀_cont hr₀_zero hℓ_meas hℓ_growth hφ_meas hφ_growth hCov_psd hCX hCov_le
      hiid hY₀_meas hX₀_meas hY_meas hX_meas hY_indep hX_law hY_mom k l (hDiag k).1
  have hCross : ∀ i j, i ≠ j → ∫ ω, W_i i ω * W_i j ω ∂P ≤ C_v1_2 / n := fun i j hij ↦ by
    have hij_symm : j ≠ i := hij.symm
    have hset_eq : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i :=
      Finset.erase_right_comm
    have hβLT_symm : βLT j i = βLT i j := by
      ext ω; dsimp only [βLT]
      rw [rermMinimizerLeaveTwo_eq_subset, rermMinimizerLeaveTwo_eq_subset, hset_eq]
    have hm_lt_eq : leaveTwoSigmaAlg j i Y X = leaveTwoSigmaAlg i j Y X := by
      rw [leaveTwoSigmaAlg_def, leaveTwoSigmaAlg_def, hset_eq]
    have hm_lt_le_i : leaveTwoSigmaAlg i j Y X ≤ leaveOneSigmaAlg i Y X := by
      rw [leaveTwoSigmaAlg_def, leaveOneSigmaAlg_def]
      exact subsetSigmaAlg_mono (Finset.erase_subset j _) Y X
    have hm_lt_le_j : leaveTwoSigmaAlg i j Y X ≤ leaveOneSigmaAlg j Y X := by
      rw [← hm_lt_eq, leaveTwoSigmaAlg_def, leaveOneSigmaAlg_def]
      exact subsetSigmaAlg_mono (Finset.erase_subset i _) Y X
    let U_i : Ω → ℝ := fun ω ↦ φ (Y i ω) ⟪X i ω, βLT i j ω⟫_ℝ
    let U_j : Ω → ℝ := fun ω ↦ φ (Y j ω) ⟪X j ω, βLT i j ω⟫_ℝ
    have hU_ce_inv : ∀ k l,
        (P[fun ω ↦ φ (Y k ω) ⟪X k ω, βLT k l ω⟫_ℝ | leaveOneSigmaAlg k Y X]) =ᵐ[P]
          P[fun ω ↦ φ (Y k ω) ⟪X k ω, βLT k l ω⟫_ℝ | leaveTwoSigmaAlg k l Y X] := fun k l ↦ by
      have hm_kl_le : leaveTwoSigmaAlg k l Y X ≤ leaveOneSigmaAlg k Y X := by
        rw [leaveTwoSigmaAlg_def, leaveOneSigmaAlg_def]
        exact subsetSigmaAlg_mono (Finset.erase_subset l _) Y X
      have hk_not_lo : k ∉ Finset.univ.erase k := Finset.notMem_erase k Finset.univ
      have hind_lo : Indep (MeasurableSpace.comap (Z k) inferInstance)
          (leaveOneSigmaAlg k Y X) P := by
        rw [leaveOneSigmaAlg_def]
        exact indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas hk_not_lo
      have hind_lt : Indep (MeasurableSpace.comap (Z k) inferInstance)
          (leaveTwoSigmaAlg k l Y X) P := by
        rw [leaveTwoSigmaAlg_def]
        exact indep_obs_subsetSigmaAlg hiid hY₀_meas hX₀_meas hY_meas hX_meas
          (fun h ↦ hk_not_lo (Finset.erase_subset l _ h))
      have hUk_L2 : MemLp (fun ω ↦ Gφ (βLT k l ω, Z k ω)) 2 P :=
        ((hDiag k).1.sub (hRem_sq k l).1).ae_eq (Eventually.of_forall fun ω ↦ by
          rw [Pi.sub_apply]; dsimp only [Gφ, Φ, Z]; ring)
      exact (condExp_comp_ae_eq_integral_of_indep (hm_lo k)
        ((hβLT_meas_lt k l).mono hm_kl_le le_rfl) (hZ_meas k) hind_lo hGφ_meas
        (hUk_L2.integrable one_le_two)).trans
        (condExp_comp_ae_eq_integral_of_indep (hm_lt k l) (hβLT_meas_lt k l)
          (hZ_meas k) hind_lt hGφ_meas (hUk_L2.integrable one_le_two)).symm
    have hZ_meas_lo : ∀ a b, a ≠ b → Measurable[leaveOneSigmaAlg b Y X] (Z a) := fun a b hab ↦ by
      have hm_map : Measurable[leaveOneSigmaAlg b Y X]
          (fun ω (k : ↥(Finset.univ.erase b)) ↦ (Y k ω, X k ω)) := by
        rw [leaveOneSigmaAlg_def, subsetSigmaAlg_def]; exact comap_measurable _
      exact (measurable_pi_apply
        (⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩ : ↥(Finset.univ.erase b))).comp hm_map
    have hUi_meas_j : StronglyMeasurable[leaveOneSigmaAlg j Y X] U_i :=
      (hGφ_meas.comp (((hβLT_meas_lt i j).mono hm_lt_le_j le_rfl).prodMk
        (hZ_meas_lo i j hij))).stronglyMeasurable
    have hUj_meas_i : StronglyMeasurable[leaveOneSigmaAlg i Y X] U_j :=
      (hGφ_meas.comp (((hβLT_meas_lt i j).mono hm_lt_le_i le_rfl).prodMk
        (hZ_meas_lo j i hij_symm))).stronglyMeasurable
    have hUi_L2 : MemLp U_i 2 P :=
      ((hDiag i).1.sub (hRem_sq i j).1).ae_eq (Eventually.of_forall fun ω ↦ by
        rw [Pi.sub_apply]; dsimp only [U_i]; ring)
    have hUj_eq : U_j = fun ω ↦ φ (Y j ω) ⟪X j ω, βLT j i ω⟫_ℝ := by
      ext ω; dsimp only [U_j]; rw [hβLT_symm]
    have hUj_L2 : MemLp U_j 2 P := by
      rw [hUj_eq]
      exact ((hDiag j).1.sub (hRem_sq j i).1).ae_eq (Eventually.of_forall fun ω ↦ by
        rw [Pi.sub_apply]; ring)
    have hUj_ce : P[U_j | leaveOneSigmaAlg j Y X] =ᵐ[P] P[U_j | leaveTwoSigmaAlg i j Y X] := by
      rw [hUj_eq, ← hm_lt_eq]; exact hU_ce_inv j i
    have horth := cross_product_eq_rem_of_orthog (hm_lo i) (hm_lo j) hm_lt_le_i hm_lt_le_j
      (hDiag i).1 (hDiag j).1 hUi_L2 hUj_L2 hUi_meas_j hUj_meas_i (hU_ce_inv i j) hUj_ce
    let Bᵢ : Ω → ℝ := fun ω ↦ (Φ i ω - U_i ω) - P[Φ i - U_i | leaveOneSigmaAlg i Y X] ω
    let Bⱼ : Ω → ℝ := fun ω ↦ (Φ j ω - U_j ω) - P[Φ j - U_j | leaveOneSigmaAlg j Y X] ω
    have hRj_eq : Φ j - U_j = fun ω ↦ Φ j ω - φ (Y j ω) ⟪X j ω, βLT j i ω⟫_ℝ := by
      ext ω; rw [Pi.sub_apply, hUj_eq]
    have hBi : MemLp Bᵢ 2 P ∧ ∫ ω, (Bᵢ ω) ^ 2 ∂P ≤ C_v1_2 / n := by
      have hcond := memLp_sub_condExp_and_integral_sq_le (hm_lo i) (hRem_sq i j).1
      exact ⟨hcond.1, hcond.2.trans (hRem_sq i j).2⟩
    have hBj : MemLp Bⱼ 2 P ∧ ∫ ω, (Bⱼ ω) ^ 2 ∂P ≤ C_v1_2 / n := by
      have hR_L2 : MemLp (Φ j - U_j) 2 P := by rw [hRj_eq]; exact (hRem_sq j i).1
      have hR_bd : ∫ ω, ((Φ j - U_j) ω) ^ 2 ∂P ≤ C_v1_2 / n := by
        rw [hRj_eq]; exact (hRem_sq j i).2
      have hcond := memLp_sub_condExp_and_integral_sq_le (hm_lo j) hR_L2
      exact ⟨hcond.1, hcond.2.trans hR_bd⟩
    have hBi2_int : Integrable (fun ω ↦ (Bᵢ ω) ^ 2) P := hBi.1.integrable_sq
    have hBj2_int : Integrable (fun ω ↦ (Bⱼ ω) ^ 2) P := hBj.1.integrable_sq
    have hBiBj_dom : Integrable (fun ω ↦ ((Bᵢ ω) ^ 2 + (Bⱼ ω) ^ 2) / 2) P :=
      (hBi2_int.add hBj2_int).div_const 2
    rw [show ∫ ω, W_i i ω * W_i j ω ∂P = ∫ ω, Bᵢ ω * Bⱼ ω ∂P from horth]
    calc ∫ ω, Bᵢ ω * Bⱼ ω ∂P
        ≤ (∫ ω, (Bᵢ ω) ^ 2 ∂P + ∫ ω, (Bⱼ ω) ^ 2 ∂P) / 2 :=
          (integral_mono (hBi.1.integrable_mul hBj.1) hBiBj_dom
            fun ω ↦ by rw [Pi.mul_apply]; nlinarith [sq_nonneg (Bᵢ ω - Bⱼ ω)]).trans_eq
            (by rw [integral_div, integral_add hBi2_int hBj2_int])
      _ ≤ (C_v1_2 / n + C_v1_2 / n) / 2 := by linarith [hBi.2, hBj.2]
      _ = C_v1_2 / n := by ring
  have hV1_eq : cvTermV1 P φ Y X βLO = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, W_i i ω := by
    ext ω; rw [cvTermV1_def, leaveOneOutRisk_def, ← mul_sub, ← Finset.sum_sub_distrib]
  have hV1_L2 : MemLp (cvTermV1 P φ Y X βLO) 2 P := by
    rw [hV1_eq]; exact (memLp_finsetSum Finset.univ fun i _ ↦ (hDiag i).2.1).const_mul (n : ℝ)⁻¹
  refine ⟨hV1_L2, ?_⟩
  have hW_mul_int : ∀ i j, Integrable (fun ω ↦ W_i i ω * W_i j ω) P := fun i j ↦
    (hDiag i).2.1.integrable_mul (hDiag j).2.1
  have hsum_sq_eq : ∫ ω, (cvTermV1 P φ Y X βLO ω) ^ 2 ∂P =
      (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∫ ω, W_i i ω * W_i j ω ∂P := by
    have hfun : (fun ω ↦ (cvTermV1 P φ Y X βLO ω) ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, W_i i ω * W_i j ω := by
      ext ω; rw [hV1_eq, mul_pow, sq (∑ i : Fin n, W_i i ω), Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hfun, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hW_mul_int i j]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum Finset.univ fun j _ ↦ hW_mul_int i j
  have hC_v1_2_nn : 0 ≤ C_v1_2 := by
    dsimp only [C_v1_2]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (sq_nonneg _)) (Real.rpow_nonneg hc_ell_nn _)) hγ₀.le) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hinner_sum : ∀ i : Fin n,
      ∑ j : Fin n, ∫ ω, W_i i ω * W_i j ω ∂P ≤ C_v1_1 + C_v1_2 := fun i ↦ by
    classical
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ∫ ω, W_i i ω * W_i j ω ∂P) (Finset.mem_univ i)]
    have hdiag_i : ∫ ω, W_i i ω * W_i i ω ∂P ≤ C_v1_1 := by simpa only [← sq] using (hDiag i).2.2
    have hoff_i : ∑ j ∈ Finset.univ.erase i, ∫ ω, W_i i ω * W_i j ω ∂P ≤ C_v1_2 := by
      calc ∑ j ∈ Finset.univ.erase i, ∫ ω, W_i i ω * W_i j ω ∂P
          ≤ ((Finset.univ.erase i).card : ℝ) * (C_v1_2 / n) :=
            (Finset.sum_le_sum fun j hj ↦ hCross i j (Finset.ne_of_mem_erase hj).symm).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ (n : ℝ) * (C_v1_2 / n) := by
            gcongr; exact mod_cast (Finset.card_erase_le (s := Finset.univ) (a := i)).trans_eq
              (by simp)
        _ = C_v1_2 := mul_div_cancel₀ _ hn_pos.ne'
    exact add_le_add hdiag_i hoff_i
  have hcv1_eq : C_v1_1 + C_v1_2 = cv1Const γ₀ lam η C C_X s C_Y := by
    rw [cv1Const_def, max_eq_left hCX, max_eq_left hγ₀.le]
  rw [hsum_sq_eq]
  calc (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ∫ ω, W_i i ω * W_i j ω ∂P
      ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, (C_v1_1 + C_v1_2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinner_sum i) (sq_nonneg _)
    _ = cv1Const γ₀ lam η C C_X s C_Y / n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq, mul_assoc,
          inv_mul_cancel_left₀ hn_pos.ne', ← div_eq_inv_mul, hcv1_eq]

end V1Bound

end Papers.arxiv_2402_08543
