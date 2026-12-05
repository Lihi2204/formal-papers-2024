module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergiy Shklyar,
"First-order planar autoregressive model", arXiv:2402.01563 (v1),
https://arxiv.org/abs/2402.01563v1 (DOI: 10.15559/24-VMSTA263; Modern Stochastics:
Theory and Applications 12(1), 83-121, 2025). Original paper copyright (c) 2024
the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/
public import Papers.arxiv_2402_01563.Existence
public import Papers.arxiv_2402_01563.ParameterSymmetry

import Papers.arxiv_2402_01563.AppendixProbability
import Papers.arxiv_2402_01563.Autocovariance
import Papers.arxiv_2402_01563.Stability
import Papers.arxiv_2402_01563.Uniqueness

/-!
# Causality of First-Order Planar Autoregressive Random Fields

Characterization of wide-sense stationarity, $L^2(\Omega, P)$ series structure, innovation
cross-covariances, and necessary and sufficient coefficient inequalities for causality of a
stationary solution to
$$X_{i,j} = a X_{i-1,j} + b X_{i,j-1} + c X_{i-1,j-1} + \epsilon_{i,j}$$
on $\mathbb{Z}^2$ under standard Lean axioms:

1. Any planar random field $X$ causal with respect to planar white noise $\epsilon$ (or any
   wide-sense stationary field $\xi$) is wide-sense stationary and jointly wide-sense stationary
   with $\epsilon$, belongs to $L^2(\Omega, P)$ with unconditional `Lp ℝ 2 P` and iterated-sum
   expansions, has zero mean, and satisfies the quadrant cross-covariance formula
   $\mathrm{Cov}_P(X_{i,j}, \epsilon_{k,l}) =
   \psi_{i-k, j-l} \sigma^2 \mathbf{1}_{k \le i, l \le j}$.
2. For $\sigma^2 > 0$, a wide-sense stationary solution $X$ of the planar AR(1) recurrence is
   causal with respect to $\epsilon$ if and only if all four linear factors
   $1 - a - b - c$, $1 - a + b + c$, $1 + a - b + c$, $1 + a + b - c$ are strictly positive; when
   causal, the impulse-response coefficients in any absolutely summable causal representation are
   uniquely determined and equal the explicit binomial sum `planarCausalCoeff a b c k l`.

## Main declarations

- `IsPlanarCausal.isPlanarStationary`, `IsPlanarCausal.isJointlyPlanarStationary`,
  `IsPlanarCausal.memLp`, `IsPlanarCausal.integral_eq_zero`, `isPlanarCausal_iff_iterated`:
  wide-sense stationarity, joint stationarity, $L^2$ integrability, zero expectation, and
  iterated-series equivalence for causal planar fields.
- `memLp_of_causal_series`, `hasSum_toLp_of_causal_series`, `toLp_eq_tsum_of_causal_series`,
  `ae_summable_and_tsum_prod_of_causal_series`, `cov_causal_series_whiteNoise`: $L^2(\Omega, P)$
  and almost-sure iterated-sum representations and white-noise cross-covariance formula.
- `planarMovingAverageSol_eq_tsum_planarCausalCoeff`,
  `ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos`,
  `ae_eq_tsum_planarCausalCoeff_of_isPlanarCausalCoeffs`: causal moving-average series
  representation under $f_1, f_2, f_3, f_4 > 0$.
- `eq_planarTransferCoeff_of_causal_rep`, `planarFactors_pos_of_mul_pos_of_sum_pos`,
  `planarFactors_pos_of_isPlanarCausal`, `isPlanarCausal_iff_planarFactors_pos`,
  `isPlanarCausal_iff_isPlanarCausalCoeffs`, `eq_planarCausalCoeff_of_causal_rep`,
  `eq_planarCausalCoeff_of_iterated_causal_rep`, `ae_eq_tsum_planarCausalCoeff_of_isPlanarCausal`,
  `isPlanarCausal_and_coeff_iff`: necessary and sufficient four-inequality criterion for causality
  and uniqueness of the causal binomial coefficients.

## Source correspondence

- `\label{neq:causal_abscon}`, `\label{eq:causal_eq}` (`arXiv:2402.01563v1`):
  `IsPlanarCausal.isPlanarStationary_of_isPlanarStationary`,
  `IsPlanarCausal.isJointlyPlanarStationary_of_isPlanarStationary`,
  `IsPlanarCausal.isPlanarStationary`, `IsPlanarCausal.isJointlyPlanarStationary`,
  `ae_summable_and_tsum_prod_of_causal_series`, `isPlanarCausal_iff_iterated`,
  `memLp_of_causal_series`, `IsPlanarCausal.memLp`, `hasSum_toLp_of_causal_series`,
  `toLp_eq_tsum_of_causal_series`, `IsPlanarCausal.integral_eq_zero`,
  `cov_causal_series_whiteNoise`.
- `\label{prop:withpsikl-causal}`, `\label{eq:deff1..f4}`
  (`arXiv:2402.01563v1`):
  `planarMovingAverageSol_eq_tsum_planarCausalCoeff`,
  `isPlanarCausal_planarMovingAverageSol_of_planarFactors_pos`,
  `ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos`,
  `ae_eq_tsum_planarCausalCoeff_of_isPlanarCausalCoeffs`,
  `isPlanarCausal_of_planarFactors_pos`, `eq_planarTransferCoeff_of_causal_rep`,
  `planarFactors_pos_of_mul_pos_of_sum_pos`, `planarFactors_pos_of_isPlanarCausal`,
  `isPlanarCausal_iff_planarFactors_pos`, `isPlanarCausal_iff_isPlanarCausalCoeffs`,
  `eq_planarCausalCoeff_of_causal_rep`, `eq_planarCausalCoeff_of_iterated_causal_rep`,
  `ae_eq_tsum_planarCausalCoeff_of_isPlanarCausal`, `isPlanarCausal_and_coeff_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_01563

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Real Topology

/-! ### Zero-extension helpers from $\mathbb{N}^2$ to $\mathbb{Z}^2$ -/

private def natProdToIntProd (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ), (p.2 : ℤ))

private lemma injective_natProdToIntProd : Function.Injective natProdToIntProd :=
  fun _ _ h ↦ Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Int.ofNat.inj (Prod.mk.inj h).2)

private lemma mem_range_natProdToIntProd_iff {q : ℤ × ℤ} :
    q ∈ Set.range natProdToIntProd ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 := by
  refine ⟨fun ⟨⟨k, l⟩, hkl⟩ ↦ ?_, fun ⟨hq1, hq2⟩ ↦ ⟨(q.1.toNat, q.2.toNat),
    Prod.ext (Int.toNat_of_nonneg hq1) (Int.toNat_of_nonneg hq2)⟩⟩
  subst hkl; exact ⟨Int.natCast_nonneg k, Int.natCast_nonneg l⟩

private def causalZeroExt (ψ : ℕ × ℕ → ℝ) (q : ℤ × ℤ) : ℝ :=
  if 0 ≤ q.1 ∧ 0 ≤ q.2 then ψ (q.1.toNat, q.2.toNat) else 0

private lemma causalZeroExt_natProd (ψ : ℕ × ℕ → ℝ) (p : ℕ × ℕ) :
    causalZeroExt ψ (natProdToIntProd p) = ψ p := by
  rcases p with ⟨k, l⟩; simp [causalZeroExt, natProdToIntProd]

private lemma causalZeroExt_eq_zero_of_not_mem (ψ : ℕ × ℕ → ℝ) {q : ℤ × ℤ}
    (hq : q ∉ Set.range natProdToIntProd) : causalZeroExt ψ q = 0 := by
  rw [mem_range_natProdToIntProd_iff] at hq; simp [causalZeroExt, hq]

private lemma summable_abs_causalZeroExt {ψ : ℕ × ℕ → ℝ}
    (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|)) :
    Summable (fun q : ℤ × ℤ ↦ |causalZeroExt ψ q|) := by
  refine (injective_natProdToIntProd.summable_iff fun q hq ↦ ?_).mp
    (hψ.congr fun p ↦ by simp [causalZeroExt_natProd])
  simp [causalZeroExt_eq_zero_of_not_mem ψ hq]

private lemma tsum_causal_eq_tsum_causalZeroExt {Ω : Type*} (ψ : ℕ × ℕ → ℝ)
    (ξ : ℤ × ℤ → Ω → ℝ) (i j : ℤ) (ω : Ω) :
    (∑' p : ℕ × ℕ, ψ p * ξ (i - p.1, j - p.2) ω) =
      ∑' q : ℤ × ℤ, causalZeroExt ψ q * ξ ((i, j) - q) ω := by
  have hsupp : Function.support (fun q : ℤ × ℤ ↦ causalZeroExt ψ q * ξ ((i, j) - q) ω) ⊆
      Set.range natProdToIntProd := fun q hq ↦ by
    by_contra hnot; exact hq (by simp [causalZeroExt_eq_zero_of_not_mem ψ hnot])
  rw [← injective_natProdToIntProd.tsum_eq hsupp]
  exact tsum_congr fun p ↦ by rw [causalZeroExt_natProd]; rfl

private lemma covariance_congr_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ Y : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) : cov[X₁, Y; P] = cov[X₂, Y; P] := by
  simp only [covariance, integral_congr_ae hX]
  refine integral_congr_ae ?_; filter_upwards [hX] with _ hω; rw [hω]

private lemma covariance_congr_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y₁ Y₂ : Ω → ℝ} (hY : Y₁ =ᵐ[P] Y₂) : cov[X, Y₁; P] = cov[X, Y₂; P] := by
  rw [covariance_comm, covariance_congr_left hY, covariance_comm]

private lemma ae_eq_zero_of_memLp_two_integral_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hsq : ∫ ω, (Z ω) ^ 2 ∂P = 0) :
    Z =ᵐ[P] 0 := by
  have hae_sq : (fun ω ↦ (Z ω) ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hZ.integrable_sq).mp hsq
  filter_upwards [hae_sq] with _ hω using sq_eq_zero_iff.mp hω

/-! ### Stationarity, $L^2(\Omega, P)$ representation, and cross-covariance of causal fields -/

section CausalSeries

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Any planar random field $X$ that is causal with respect to a wide-sense stationary field $\xi$
is jointly wide-sense stationary with $\xi$. -/
theorem IsPlanarCausal.isJointlyPlanarStationary_of_isPlanarStationary [IsProbabilityMeasure P]
    {ξ X : ℤ × ℤ → Ω → ℝ} (hξ : IsPlanarStationary ξ P) (hc : IsPlanarCausal ξ X P) :
    IsJointlyPlanarStationary X ξ P := by
  obtain ⟨ψ, hψ, hrep⟩ := hc
  let Y : ℤ × ℤ → Ω → ℝ := fun p ω ↦ ∑' q : ℤ × ℤ, causalZeroExt ψ q * ξ (p - q) ω
  have hY_joint : IsJointlyPlanarStationary Y ξ P :=
    hξ.isJointlyPlanarStationary_linearFilter (summable_abs_causalZeroExt hψ)
  have hXY (p : ℤ × ℤ) : X p =ᵐ[P] Y p := by
    filter_upwards [hrep p.1 p.2] with ω hω
    exact hω.trans (tsum_causal_eq_tsum_causalZeroExt ψ ξ p.1 p.2 ω)
  have hX_stat : IsPlanarStationary X P := by
    refine ⟨fun p ↦ (hY_joint.1.memLp p).ae_eq (hXY p).symm, fun p ↦ ?_, fun p h ↦ ?_⟩
    · rw [integral_congr_ae (hXY p), integral_congr_ae (hXY (0, 0)), hY_joint.1.integral_eq p]
    · rw [covariance_congr_left (hXY p), covariance_congr_right (hXY (p - h)),
        covariance_congr_left (hXY h), covariance_congr_right (hXY (0, 0)),
        hY_joint.1.cov_sub_eq p h]
  refine ⟨hX_stat, hξ, fun p h ↦ ?_⟩
  rw [covariance_congr_left (hXY (p + h)), covariance_congr_left (hXY h), hY_joint.2.2 p h]

/-- Any planar random field $X$ that is causal with respect to a wide-sense stationary field $\xi$
is wide-sense stationary. -/
theorem IsPlanarCausal.isPlanarStationary_of_isPlanarStationary [IsProbabilityMeasure P]
    {ξ X : ℤ × ℤ → Ω → ℝ} (hξ : IsPlanarStationary ξ P) (hc : IsPlanarCausal ξ X P) :
    IsPlanarStationary X P :=
  (hc.isJointlyPlanarStationary_of_isPlanarStationary hξ).1

/-- Any planar random field $X$ that is causal with respect to planar white noise $\epsilon$ is
wide-sense stationary. -/
theorem IsPlanarCausal.isPlanarStationary [IsProbabilityMeasure P]
    {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hc : IsPlanarCausal ε X P) :
    IsPlanarStationary X P :=
  hc.isPlanarStationary_of_isPlanarStationary hε.isPlanarStationary

/-- Any planar random field $X$ that is causal with respect to planar white noise $\epsilon$ is
jointly wide-sense stationary with $\epsilon$. -/
theorem IsPlanarCausal.isJointlyPlanarStationary [IsProbabilityMeasure P]
    {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hc : IsPlanarCausal ε X P) :
    IsJointlyPlanarStationary X ε P :=
  hc.isJointlyPlanarStationary_of_isPlanarStationary hε.isPlanarStationary

/-- Almost-sure absolute summability and iterated-sum identity
$\sum_{k=0}^\infty \sum_{l=0}^\infty \psi_{k,l} \epsilon_{i-k, j-l}(\omega) =
\sum_{(k,l) \in \mathbb{N}^2} \psi_{k,l} \epsilon_{i-k, j-l}(\omega)$ for a causal white-noise
series with $\sum_{k,l \ge 0} |\psi_{k,l}| < \infty$. -/
theorem ae_summable_and_tsum_prod_of_causal_series
    {ε : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {ψ : ℕ × ℕ → ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|)) (i j : ℤ) :
    ∀ᵐ ω ∂P,
      Summable (fun p : ℕ × ℕ ↦ |ψ p * ε (i - p.1, j - p.2) ω|) ∧
        (∑' k : ℕ, ∑' l : ℕ, ψ (k, l) * ε (i - k, j - l) ω) =
          ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω := by
  have hae := ae_summable_abs_mul_of_summable_abs (fun q : ℤ × ℤ ↦ hε.memLp ((i, j) - q))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq ((i, j) - q)).le⟩ (summable_abs_causalZeroExt hψ)
  filter_upwards [hae] with ω hω
  have hsum_abs : Summable (fun p : ℕ × ℕ ↦ |ψ p * ε (i - p.1, j - p.2) ω|) :=
    (hω.comp_injective injective_natProdToIntProd).congr fun p ↦ by
      simp only [Function.comp_def, causalZeroExt_natProd]; rfl
  have hsum := Summable.of_abs hsum_abs
  have hrow (k : ℕ) : Summable (fun l : ℕ ↦ ψ (k, l) * ε (i - k, j - l) ω) :=
    hsum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  exact ⟨hsum_abs, (hsum.tsum_prod' hrow).symm⟩

/-- Equivalence between `IsPlanarCausal ε X P` and the iterated double-series formulation
$\sum_{k=0}^\infty \sum_{l=0}^\infty |\psi_{k,l}| < \infty$ with
$X_{i,j} = \sum_{k=0}^\infty \sum_{l=0}^\infty \psi_{k,l} \epsilon_{i-k, j-l}$ a.e. -/
theorem isPlanarCausal_iff_iterated {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) :
    IsPlanarCausal ε X P ↔
      ∃ ψ : ℕ × ℕ → ℝ,
        (∀ k : ℕ, Summable (fun l : ℕ ↦ |ψ (k, l)|)) ∧
        Summable (fun k : ℕ ↦ ∑' l : ℕ, |ψ (k, l)|) ∧
        ∀ i j : ℤ, ∀ᵐ ω ∂P,
          X (i, j) ω = ∑' k : ℕ, ∑' l : ℕ, ψ (k, l) * ε (i - k, j - l) ω := by
  refine ⟨fun ⟨ψ, hψ, hrep⟩ ↦ ?_, fun ⟨ψ, hrow, hcol, hrep⟩ ↦ ?_⟩
  · obtain ⟨hrow, hcol⟩ := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ |ψ p|)
      fun _ ↦ abs_nonneg _).mp hψ
    refine ⟨ψ, hrow, hcol, fun i j ↦ ?_⟩
    filter_upwards [hrep i j, ae_summable_and_tsum_prod_of_causal_series hε hψ i j] with ω h1 h2
    exact h1.trans h2.2.symm
  · have hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|) :=
      (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ |ψ p|) fun _ ↦ abs_nonneg _).mpr ⟨hrow, hcol⟩
    refine ⟨ψ, hψ, fun i j ↦ ?_⟩
    filter_upwards [hrep i j, ae_summable_and_tsum_prod_of_causal_series hε hψ i j] with ω h1 h2
    exact h1.trans h2.2

/-- Square-integrability (`MemLp (X p) 2 P`) of any field represented almost everywhere by an
absolutely summable causal white-noise series. -/
theorem memLp_of_causal_series {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {ψ : ℕ × ℕ → ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|))
    (hX : ∀ i j : ℤ, X (i, j) =ᵐ[P]
      fun ω ↦ ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω)
    (p : ℤ × ℤ) : MemLp (X p) 2 P := by
  refine (memLp_two_tsum_of_summable_abs (fun q : ℤ × ℤ ↦ hε.memLp (p - q))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq (p - q)).le⟩ (summable_abs_causalZeroExt hψ)).ae_eq ?_
  filter_upwards [hX p.1 p.2] with ω hω
  exact (tsum_causal_eq_tsum_causalZeroExt ψ ε p.1 p.2 ω).symm.trans hω.symm

/-- Every site of a planar field causal with respect to white noise belongs to
$L^2(\Omega, P)$. -/
theorem IsPlanarCausal.memLp {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hc : IsPlanarCausal ε X P) (p : ℤ × ℤ) :
    MemLp (X p) 2 P :=
  let ⟨_, hψ, hX⟩ := hc; memLp_of_causal_series hε hψ hX p

/-- Unconditional `HasSum` convergence in `Lp ℝ 2 P` of the causal white-noise series to
`hlp.toLp (X (i, j))`. -/
theorem hasSum_toLp_of_causal_series {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {ψ : ℕ × ℕ → ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|))
    (hX : ∀ i j : ℤ, X (i, j) =ᵐ[P]
      fun ω ↦ ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω)
    (i j : ℤ) {hlp : MemLp (X (i, j)) 2 P} :
    HasSum
      (fun p : ℕ × ℕ ↦ ψ p • (hε.memLp (i - p.1, j - p.2)).toLp (ε (i - p.1, j - p.2)))
      (hlp.toLp (X (i, j))) := by
  obtain ⟨hS, htoLp⟩ := memLp_two_tsum_and_toLp_eq (fun q : ℤ × ℤ ↦ hε.memLp ((i, j) - q))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq ((i, j) - q)).le⟩ (summable_abs_causalZeroExt hψ)
  have hhas := hasSum_lp_two_of_summable_abs (fun q : ℤ × ℤ ↦ hε.memLp ((i, j) - q))
    ⟨σSq, fun q ↦ (hε.integral_sq_eq ((i, j) - q)).le⟩ (summable_abs_causalZeroExt hψ)
  have hlp_eq : hlp.toLp (X (i, j)) =
      hS.toLp (fun ω ↦ ∑' q : ℤ × ℤ, causalZeroExt ψ q * ε ((i, j) - q) ω) := by
    apply Lp.ext; refine hlp.coeFn_toLp.trans ((hX i j).trans ?_)
    filter_upwards [hS.coeFn_toLp] with ω hω
    exact (tsum_causal_eq_tsum_causalZeroExt ψ ε i j ω).trans hω.symm
  rw [hlp_eq, htoLp]
  have hvanish : ∀ q ∉ Set.range natProdToIntProd,
      causalZeroExt ψ q • (hε.memLp ((i, j) - q)).toLp (ε ((i, j) - q)) = 0 := fun q hq ↦ by
    rw [causalZeroExt_eq_zero_of_not_mem ψ hq, zero_smul]
  refine ((injective_natProdToIntProd.hasSum_iff hvanish).mpr hhas).congr_fun fun p ↦ ?_
  rw [Function.comp_apply, causalZeroExt_natProd]; rfl

/-- Equality in `Lp ℝ 2 P` between `toLp (X (i, j))` and the `tsum` of weighted white-noise
innovations for a causal series representation. -/
theorem toLp_eq_tsum_of_causal_series {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {ψ : ℕ × ℕ → ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|))
    (hX : ∀ i j : ℤ, X (i, j) =ᵐ[P]
      fun ω ↦ ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω)
    (i j : ℤ) {hlp : MemLp (X (i, j)) 2 P} :
    hlp.toLp (X (i, j)) =
      ∑' p : ℕ × ℕ, ψ p • (hε.memLp (i - p.1, j - p.2)).toLp (ε (i - p.1, j - p.2)) :=
  (hasSum_toLp_of_causal_series hε hψ hX i j).tsum_eq.symm

/-- Every planar random field causal with respect to planar white noise has zero expectation at
all lattice sites. -/
theorem IsPlanarCausal.integral_eq_zero [IsProbabilityMeasure P]
    {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ}
    (hε : IsPlanarWhiteNoise ε σSq P) (hc : IsPlanarCausal ε X P) (p : ℤ × ℤ) :
    ∫ ω, X p ω ∂P = 0 := by
  obtain ⟨ψ, hψ, hX⟩ := hc
  have hae : X p =ᵐ[P] fun ω ↦ ∑' q : ℤ × ℤ, causalZeroExt ψ q * ε (p - q) ω := by
    filter_upwards [hX p.1 p.2] with ω hω
    exact hω.trans (tsum_causal_eq_tsum_causalZeroExt ψ ε p.1 p.2 ω)
  rw [integral_congr_ae hae,
    (integral_tsum_mul_of_summable_abs (fun q ↦ hε.memLp (p - q))
      ⟨σSq, fun q ↦ (hε.integral_sq_eq (p - q)).le⟩ (summable_abs_causalZeroExt hψ)).2]
  simp [hε.integral_eq_zero]

/-- Cross-covariance formula between a causal white-noise series $X$ and the driving white noise
$\epsilon$ at arbitrary lattice sites $(i, j), (k, l) \in \mathbb{Z}^2$. -/
theorem cov_causal_series_whiteNoise [IsProbabilityMeasure P]
    {ε X : ℤ × ℤ → Ω → ℝ} {σSq : ℝ} {ψ : ℕ × ℕ → ℝ} (hε : IsPlanarWhiteNoise ε σSq P)
    (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|))
    (hX : ∀ i j : ℤ, X (i, j) =ᵐ[P]
      fun ω ↦ ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω)
    (i j k l : ℤ) :
    cov[X (i, j), ε (k, l); P] =
      if k ≤ i ∧ l ≤ j then ψ ((i - k).toNat, (j - l).toNat) * σSq else 0 := by
  have hae : X (i, j) =ᵐ[P] fun ω ↦ ∑' q : ℤ × ℤ, causalZeroExt ψ q * ε ((i, j) - q) ω := by
    filter_upwards [hX i j] with ω hω
    exact hω.trans (tsum_causal_eq_tsum_causalZeroExt ψ ε i j ω)
  rw [covariance_congr_left hae,
    (covariance_tsum_mul_left_of_summable_abs (fun q ↦ hε.memLp ((i, j) - q))
      ⟨σSq, fun q ↦ (hε.integral_sq_eq ((i, j) - q)).le⟩
      (summable_abs_causalZeroExt hψ) (hε.memLp (k, l))).2,
    tsum_eq_single (i - k, j - l)]
  · have hsub : ((i, j) : ℤ × ℤ) - (i - k, j - l) = (k, l) := by ext <;> dsimp <;> ring
    rw [hsub, covariance_self (hε.memLp (k, l)).aemeasurable, hε.variance_eq (k, l)]
    dsimp only [causalZeroExt]
    rw [if_congr (show (0 ≤ i - k ∧ 0 ≤ j - l) ↔ (k ≤ i ∧ l ≤ j) by omega) rfl rfl]
    split_ifs <;> ring
  · intro q hq
    have hne : ((i, j) : ℤ × ℤ) - q ≠ (k, l) := fun heq ↦ hq <| by
      rcases q with ⟨q₁, q₂⟩; rw [Prod.mk_sub_mk, Prod.mk.injEq] at heq; rw [Prod.mk.injEq]; omega
    rw [hε.cov_eq_zero hne, mul_zero]

end CausalSeries

/-! ### Causality criterion and uniqueness of causal binomial coefficients -/

/-- When $f_1, f_2, f_3, f_4 > 0$, `planarMovingAverageSol a b c ε` coincides pointwise at every
site and sample point with the causal series driven by `planarCausalCoeff a b c`. -/
theorem planarMovingAverageSol_eq_tsum_planarCausalCoeff {a b c : ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c)
    {Ω : Type*} (ε : ℤ × ℤ → Ω → ℝ) (i j : ℤ) (ω : Ω) :
    planarMovingAverageSol a b c ε (i, j) ω =
      ∑' p : ℕ × ℕ, planarCausalCoeff a b c p.1 p.2 * ε (i - p.1, j - p.2) ω := by
  rw [planarMovingAverageSol_apply, tsum_causal_eq_tsum_causalZeroExt]
  exact tsum_congr fun q ↦ by
    rw [planarTransferCoeff_eq_planarCausalCoeffInt hf₁ hf₂ hf₃ hf₄ q.1 q.2,
      planarCausalCoeffInt_apply]; rfl

/-- When $f_1, f_2, f_3, f_4 > 0$, `planarMovingAverageSol a b c ε` is causal with respect to
$\epsilon$ on any measure space. -/
theorem isPlanarCausal_planarMovingAverageSol_of_planarFactors_pos {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {a b c : ℝ} {ε : ℤ × ℤ → Ω → ℝ}
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    IsPlanarCausal ε (planarMovingAverageSol a b c ε) P :=
  ⟨fun p ↦ planarCausalCoeff a b c p.1 p.2, summable_abs_planarCausalCoeff hf₁ hf₂ hf₃ hf₄,
    fun i j ↦ Filter.Eventually.of_forall fun ω ↦
      planarMovingAverageSol_eq_tsum_planarCausalCoeff hf₁ hf₂ hf₃ hf₄ ε i j ω⟩

/-- Algebraic sign-determination lemma: if $f_1 f_2 > 0$, $f_1 f_3 > 0$, $f_1 f_2 f_3 f_4 > 0$,
and $f_1 + f_2 + f_3 + f_4 > 0$, then all four quantities $f_1, f_2, f_3, f_4$ are strictly
positive. -/
theorem planarFactors_pos_of_mul_pos_of_sum_pos {f₁ f₂ f₃ f₄ : ℝ}
    (h12 : 0 < f₁ * f₂) (h13 : 0 < f₁ * f₃) (h1234 : 0 < f₁ * f₂ * f₃ * f₄)
    (hsum : 0 < f₁ + f₂ + f₃ + f₄) :
    0 < f₁ ∧ 0 < f₂ ∧ 0 < f₃ ∧ 0 < f₄ := by
  have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ by simp [h0] at h12
  have hf₁ : 0 < f₁ := by
    rcases lt_or_gt_of_ne hf₁_ne with hf₁_neg | hf₁_pos
    · exfalso
      have hf₂_neg : f₂ < 0 := by nlinarith
      have hf₃_neg : f₃ < 0 := by nlinarith
      have h123_neg : f₁ * f₂ * f₃ < 0 :=
        mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hf₁_neg hf₂_neg) hf₃_neg
      linarith [show f₄ < 0 by nlinarith]
    · exact hf₁_pos
  have hf₂ : 0 < f₂ := by nlinarith
  have hf₃ : 0 < f₃ := by nlinarith
  have h123 : 0 < f₁ * f₂ * f₃ := mul_pos (mul_pos hf₁ hf₂) hf₃
  exact ⟨hf₁, hf₂, hf₃, by nlinarith⟩

section StationaryARSolCausality

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b c σSq : ℝ} {ε X : ℤ × ℤ → Ω → ℝ}

/-- When $f_1, f_2, f_3, f_4 > 0$, any wide-sense stationary solution $X$ of the planar AR(1)
equation driven by planar white noise $\epsilon$ satisfies the causal representation
$X_{i,j} = \sum_{(k,l) \in \mathbb{N}^2} \psi_{k,l} \epsilon_{i-k, j-l}$ almost surely with
`planarCausalCoeff a b c`. -/
theorem ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) (i j : ℤ) :
    ∀ᵐ ω ∂P,
      X (i, j) ω =
        ∑' p : ℕ × ℕ, planarCausalCoeff a b c p.1 p.2 * ε (i - p.1, j - p.2) ω := by
  have hD := planarDiscriminant_pos_of_planarFactors_pos hf₁ hf₂ hf₃ hf₄
  have hσ_nn : 0 ≤ σSq :=
    hε.integral_sq_eq (0, 0) ▸ integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hσ_nn with rfl | hσ
  · have hX_mean := (integral_eq_zero_and_hasPlanarSpectralDensity_of_planarDiscriminant_pos
      hD hε hX hsol).1 (i, j)
    have hX_var := variance_eq_of_planarDiscriminant_pos hD hε hX hsol (i, j)
    rw [zero_div] at hX_var
    have hX_sq : ∫ ω, (X (i, j) ω) ^ 2 ∂P = 0 := by
      rw [← variance_of_integral_eq_zero (hX.memLp (i, j)).aemeasurable hX_mean, hX_var]
    have hX0 := ae_eq_zero_of_memLp_two_integral_sq_eq_zero (hX.memLp (i, j)) hX_sq
    have hε0 : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, ε (i - p.1, j - p.2) ω = 0 :=
      ae_all_iff.mpr fun p ↦ ae_eq_zero_of_memLp_two_integral_sq_eq_zero
        (hε.memLp (i - p.1, j - p.2)) (hε.integral_sq_eq (i - p.1, j - p.2))
    filter_upwards [hX0, hε0] with _ hωX hωε; simp [hωX, hωε]
  · filter_upwards [ae_eq_planarMovingAverageSol_of_planarDiscriminant_pos
      hσ hD hε hX hsol (i, j)] with ω hω
    exact hω.trans (planarMovingAverageSol_eq_tsum_planarCausalCoeff hf₁ hf₂ hf₃ hf₄ ε i j ω)

/-- `IsPlanarCausalCoeffs` form of `ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos`. -/
theorem ae_eq_tsum_planarCausalCoeff_of_isPlanarCausalCoeffs (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hc : IsPlanarCausalCoeffs a b c) (i j : ℤ) :
    ∀ᵐ ω ∂P,
      X (i, j) ω =
        ∑' p : ℕ × ℕ, planarCausalCoeff a b c p.1 p.2 * ε (i - p.1, j - p.2) ω := by
  rw [isPlanarCausalCoeffs_iff] at hc
  exact ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos
    hε hX hsol hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 i j

/-- **Sufficiency for causality.** If $f_1, f_2, f_3, f_4 > 0$, any wide-sense stationary solution
$X$ of `IsPlanarARSol a b c ε X P` driven by planar white noise $\epsilon$ is causal with respect
to $\epsilon$. -/
theorem isPlanarCausal_of_planarFactors_pos (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hf₁ : 0 < planarFactor1 a b c) (hf₂ : 0 < planarFactor2 a b c)
    (hf₃ : 0 < planarFactor3 a b c) (hf₄ : 0 < planarFactor4 a b c) :
    IsPlanarCausal ε X P :=
  ⟨fun p ↦ planarCausalCoeff a b c p.1 p.2, summable_abs_planarCausalCoeff hf₁ hf₂ hf₃ hf₄,
    ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos hε hX hsol hf₁ hf₂ hf₃ hf₄⟩

/-- If $\sigma^2 > 0$ and a stationary planar AR(1) solution $X$ admits an absolutely summable
causal representation $X_{i,j} = \sum_{k,l \ge 0} \psi_{k,l} \epsilon_{i-k, j-l}$ a.e., then
$\psi_{k,l}$ equals the Fourier transfer coefficient `planarTransferCoeff a b c k l` for all
$k, l \in \mathbb{N}$, and `planarTransferCoeff a b c k l = 0` whenever $k < 0$ or $l < 0$. -/
theorem eq_planarTransferCoeff_of_causal_rep {ψ : ℕ × ℕ → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|))
    (hrep : ∀ i j : ℤ, ∀ᵐ ω ∂P,
      X (i, j) ω = ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω) :
    (∀ k l : ℕ, ψ (k, l) = planarTransferCoeff a b c k l) ∧
      (∀ k l : ℤ, (k < 0 ∨ l < 0) → planarTransferCoeff a b c k l = 0) := by
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  have hcov_eq (k l : ℤ) :
      (if -k ≤ 0 ∧ -l ≤ 0 then ψ ((- -k).toNat, (- -l).toNat) * σSq else 0) =
        σSq * planarTransferCoeff a b c k l := by
    have h1 := cov_causal_series_whiteNoise hε hψ hrep 0 0 (-k) (-l)
    have h2 := cov_sol_whiteNoise_eq hD hε hX hsol 0 0 k l
    simp only [zero_sub] at h1 h2; exact h1.symm.trans h2
  refine ⟨fun k l ↦ ?_, fun k l hkl ↦ ?_⟩
  · have h := hcov_eq k l
    simp only [show -(k : ℤ) ≤ 0 ∧ -(l : ℤ) ≤ 0 by omega, and_self, ↓reduceIte, neg_neg,
      Int.toNat_natCast] at h
    exact mul_right_cancel₀ hσ.ne' (by linarith)
  · have h := hcov_eq k l
    simp only [show ¬ (-k ≤ 0 ∧ -l ≤ 0) by omega, ↓reduceIte] at h
    exact mul_left_cancel₀ hσ.ne' (by linarith)

/-- **Necessity for causality.** When $\sigma^2 > 0$, if a wide-sense stationary solution $X$ of
the planar AR(1) recurrence is causal with respect to $\epsilon$, then all four linear factors
$f_1, f_2, f_3, f_4$ are strictly positive. -/
theorem planarFactors_pos_of_isPlanarCausal (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hc : IsPlanarCausal ε X P) :
    0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
      0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c := by
  obtain ⟨ψ, hψ, hrep⟩ := hc
  have hD := planarDiscriminant_pos_of_isPlanarARSol hσ hε hX hsol
  have hψ_eq := (eq_planarTransferCoeff_of_causal_rep hσ hε hX hsol hψ hrep).1
  have hnot_all_zero : ¬ (∀ k l : ℕ, planarTransferCoeff a b c k l = 0) := fun hall ↦ by
    have hX0 (i j : ℤ) : X (i, j) =ᵐ[P] 0 := by
      filter_upwards [hrep i j] with ω hω
      rw [hω]; simp [fun p : ℕ × ℕ ↦ (hψ_eq p.1 p.2).trans (hall p.1 p.2)]
    have hε0 : ε (0, 0) =ᵐ[P] 0 := by
      filter_upwards [hsol 0 0, hX0 0 0, hX0 (0 - 1) 0, hX0 0 (0 - 1),
        hX0 (0 - 1) (0 - 1)] with ω h0 h00 h10 h01 h11
      simp only [Pi.zero_apply] at h00 h10 h01 h11 ⊢; rw [h00, h10, h01, h11] at h0; linarith
    have hae_sq : (fun ω ↦ (ε (0, 0) ω) ^ 2) =ᵐ[P] 0 := by
      filter_upwards [hε0] with _ hω; simp [hω]
    have hsq0 : ∫ ω, (ε (0, 0) ω) ^ 2 ∂P = 0 := by rw [integral_congr_ae hae_sq]; simp
    linarith [hε.integral_sq_eq (0, 0)]
  have hD_13_24 : (planarFactor1 a b c * planarFactor3 a b c) *
      (planarFactor2 a b c * planarFactor4 a b c) = planarDiscriminant a b c := by
    rw [planarDiscriminant_def]; ring
  have hD_12_34 : (planarFactor1 a b c * planarFactor2 a b c) *
      (planarFactor3 a b c * planarFactor4 a b c) = planarDiscriminant a b c := by
    rw [planarDiscriminant_def]; ring
  have h13_pos : 0 < planarFactor1 a b c * planarFactor3 a b c := by
    rcases lt_or_gt_of_ne
        (fun h0 : planarFactor1 a b c * planarFactor3 a b c = 0 ↦ by
          rw [h0, zero_mul] at hD_13_24; linarith) with hneg | hpos
    · exact (hnot_all_zero fun k l ↦ planarTransferCoeff_eq_zero_of_nonneg_left_of_neg_mul
        hneg (by nlinarith) (Int.natCast_nonneg k) l).elim
    · exact hpos
  have h12_pos : 0 < planarFactor1 a b c * planarFactor2 a b c := by
    rcases lt_or_gt_of_ne
        (fun h0 : planarFactor1 a b c * planarFactor2 a b c = 0 ↦ by
          rw [h0, zero_mul] at hD_12_34; linarith) with hneg | hpos
    · exact (hnot_all_zero fun k l ↦ planarTransferCoeff_eq_zero_of_nonneg_right_of_neg_mul
        hneg (by nlinarith) k (Int.natCast_nonneg l)).elim
    · exact hpos
  exact planarFactors_pos_of_mul_pos_of_sum_pos h12_pos h13_pos
    (planarDiscriminant_def a b c ▸ hD) (by linarith [sum_planarFactors a b c])

/-- **Necessary and sufficient four-inequality criterion for causality.** Let $\sigma^2 > 0$,
$\epsilon$ be planar white noise with variance $\sigma^2$, and $X$ be a wide-sense stationary
field satisfying `IsPlanarARSol a b c ε X P`. Then $X$ is causal with respect to $\epsilon$ if and
only if $1 - a - b - c > 0$, $1 - a + b + c > 0$, $1 + a - b + c > 0$, and $1 + a + b - c > 0$. -/
theorem isPlanarCausal_iff_planarFactors_pos (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarCausal ε X P ↔
      0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
        0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c :=
  ⟨planarFactors_pos_of_isPlanarCausal hσ hε hX hsol,
    fun ⟨hf₁, hf₂, hf₃, hf₄⟩ ↦ isPlanarCausal_of_planarFactors_pos hε hX hsol hf₁ hf₂ hf₃ hf₄⟩

/-- Equivalence between stochastic causality `IsPlanarCausal ε X P` of a stationary planar AR(1)
solution ($\sigma^2 > 0$) and the algebraic coefficient predicate `IsPlanarCausalCoeffs a b c`. -/
theorem isPlanarCausal_iff_isPlanarCausalCoeffs (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    IsPlanarCausal ε X P ↔ IsPlanarCausalCoeffs a b c := by
  rw [isPlanarCausal_iff_planarFactors_pos hσ hε hX hsol, isPlanarCausalCoeffs_iff]

/-- **Uniqueness and binomial evaluation of causal moving-average coefficients.** When
$\sigma^2 > 0$, if a wide-sense stationary planar AR(1) solution $X$ admits an absolutely summable
causal representation $X_{i,j} = \sum_{k,l \ge 0} \psi_{k,l} \epsilon_{i-k, j-l}$ almost
everywhere, then $\psi_{k,l} = \text{`planarCausalCoeff` } a \; b \; c \; k \; l$ for all
$k, l \in \mathbb{N}$. -/
theorem eq_planarCausalCoeff_of_causal_rep {ψ : ℕ × ℕ → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|))
    (hrep : ∀ i j : ℤ, ∀ᵐ ω ∂P,
      X (i, j) ω = ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω)
    (k l : ℕ) :
    ψ (k, l) = planarCausalCoeff a b c k l := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ :=
    planarFactors_pos_of_isPlanarCausal hσ hε hX hsol ⟨ψ, hψ, hrep⟩
  rw [(eq_planarTransferCoeff_of_causal_rep hσ hε hX hsol hψ hrep).1 k l,
    planarTransferCoeff_eq_planarCausalCoeff hf₁ hf₂ hf₃ hf₄ k l]

/-- Iterated-series form of `eq_planarCausalCoeff_of_causal_rep` for
$\sum_{k=0}^\infty \sum_{l=0}^\infty |\psi_{k,l}| < \infty$ and
$X_{i,j} = \sum_{k=0}^\infty \sum_{l=0}^\infty \psi_{k,l} \epsilon_{i-k, j-l}$ a.e. -/
theorem eq_planarCausalCoeff_of_iterated_causal_rep {ψ : ℕ × ℕ → ℝ}
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hrow : ∀ k : ℕ, Summable (fun l : ℕ ↦ |ψ (k, l)|))
    (hcol : Summable (fun k : ℕ ↦ ∑' l : ℕ, |ψ (k, l)|))
    (hrep : ∀ i j : ℤ, ∀ᵐ ω ∂P,
      X (i, j) ω = ∑' k : ℕ, ∑' l : ℕ, ψ (k, l) * ε (i - k, j - l) ω)
    (k l : ℕ) :
    ψ (k, l) = planarCausalCoeff a b c k l := by
  have hψ : Summable (fun p : ℕ × ℕ ↦ |ψ p|) :=
    (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ |ψ p|) fun _ ↦ abs_nonneg _).mpr ⟨hrow, hcol⟩
  refine eq_planarCausalCoeff_of_causal_rep hσ hε hX hsol hψ (fun i j ↦ ?_) k l
  filter_upwards [hrep i j, ae_summable_and_tsum_prod_of_causal_series hε hψ i j] with _ h1 h2
  exact h1.trans h2.2

/-- When $\sigma^2 > 0$ and a stationary planar AR(1) solution $X$ is causal with respect to
$\epsilon$, $X$ equals $\sum_{(k,l) \in \mathbb{N}^2} \psi_{k,l} \epsilon_{i-k, j-l}$ almost
surely with `planarCausalCoeff a b c`. -/
theorem ae_eq_tsum_planarCausalCoeff_of_isPlanarCausal
    (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P)
    (hc : IsPlanarCausal ε X P) (i j : ℤ) :
    ∀ᵐ ω ∂P,
      X (i, j) ω =
        ∑' p : ℕ × ℕ, planarCausalCoeff a b c p.1 p.2 * ε (i - p.1, j - p.2) ω := by
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := planarFactors_pos_of_isPlanarCausal hσ hε hX hsol hc
  exact ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos hε hX hsol hf₁ hf₂ hf₃ hf₄ i j

/-- **Complete causality characterization and impulse-response formula.** Let $\sigma^2 > 0$,
$\epsilon$ be planar white noise with variance $\sigma^2$, and $X$ be a wide-sense stationary
field satisfying `IsPlanarARSol a b c ε X P`. Then $X$ is causal with respect to $\epsilon$ if and
only if all four linear factors $1 - a - b - c$, $1 - a + b + c$, $1 + a - b + c$,
$1 + a + b - c$ are strictly positive; moreover, when $X$ is causal, `planarCausalCoeff a b c` is
absolutely summable, represents $X$ almost everywhere, and is the unique absolutely summable
coefficient array in any causal representation of $X$. -/
theorem isPlanarCausal_and_coeff_iff (hσ : 0 < σSq) (hε : IsPlanarWhiteNoise ε σSq P)
    (hX : IsPlanarStationary X P) (hsol : IsPlanarARSol a b c ε X P) :
    (IsPlanarCausal ε X P ↔
      0 < planarFactor1 a b c ∧ 0 < planarFactor2 a b c ∧
        0 < planarFactor3 a b c ∧ 0 < planarFactor4 a b c) ∧
    (IsPlanarCausal ε X P →
      Summable (fun p : ℕ × ℕ ↦ |planarCausalCoeff a b c p.1 p.2|) ∧
      (∀ i j : ℤ, ∀ᵐ ω ∂P,
        X (i, j) ω =
          ∑' p : ℕ × ℕ, planarCausalCoeff a b c p.1 p.2 * ε (i - p.1, j - p.2) ω) ∧
      ∀ ψ : ℕ × ℕ → ℝ, Summable (fun p : ℕ × ℕ ↦ |ψ p|) →
        (∀ i j : ℤ, ∀ᵐ ω ∂P,
          X (i, j) ω = ∑' p : ℕ × ℕ, ψ p * ε (i - p.1, j - p.2) ω) →
        ∀ k l : ℕ, ψ (k, l) = planarCausalCoeff a b c k l) := by
  refine ⟨isPlanarCausal_iff_planarFactors_pos hσ hε hX hsol, fun hc ↦ ?_⟩
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := planarFactors_pos_of_isPlanarCausal hσ hε hX hsol hc
  exact ⟨summable_abs_planarCausalCoeff hf₁ hf₂ hf₃ hf₄,
    ae_eq_tsum_planarCausalCoeff_of_planarFactors_pos hε hX hsol hf₁ hf₂ hf₃ hf₄,
    fun _ hψ hrep k l ↦ eq_planarCausalCoeff_of_causal_rep hσ hε hX hsol hψ hrep k l⟩

end StationaryARSolCausality

end Papers.arxiv_2402_01563
