module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2409_11371.CesaroIntegrals
public import Papers.arxiv_2409_11371.CompactSpectralLB
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.GeneralizedCesaro
public import Papers.arxiv_2409_11371.GeneralizedCesaroCompact
public import Papers.arxiv_2409_11371.GeneralizedCesaroSpectral
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Mean Ergodicity and Non-Supercyclicity of Generalized Cesàro Operators $C_t$

This module formalizes the kernel and range characterization of $I - C_t$, power boundedness,
uniform mean ergodicity, and non-supercyclicity of the generalized Cesàro operators $C_t$
($t \in [0, 1)$) on $VH(\mathbb{D})$ and $H(\mathbb{D})$ from Section 3 of José Bonet's
*Cesàro operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371`)
under standard Lean axioms.

## Main declarations

* `ker_id_sub_generalizedCesaroLogCLM`, `finrank_ker_id_sub_generalizedCesaroLogCLM`,
  `isClosed_range_id_sub_generalizedCesaroLogCLM`, `range_id_sub_generalizedCesaroLogCLM`,
  `disjoint_ker_range_id_sub_generalizedCesaroLogCLM`:
  one-dimensionality of $\ker(I - C_t) = \mathbb{C} \cdot g_0$, hyperplane identification
  $\mathrm{Im}(I - C_t) = \{g \in VH(\mathbb{D}) : g(0) = 0\}$, and direct-sum disjointness
  $\ker(I - C_t) \cap \mathrm{Im}(I - C_t) = \{0\}$.
* `isPowerBounded_generalizedCesaroLogCLM`, `isUniformlyMeanErgodic_generalizedCesaroLogCLM`:
  power boundedness and uniform mean ergodicity of $C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ for
  $t \in [0, 1)$.
* `not_isSupercyclic_generalizedCesaroHolomorphicCLM`,
  `not_isSupercyclic_generalizedCesaroLogCLM`, `meanergodicGeneralizedCesaroLogCLM`:
  non-supercyclicity of $C_t$ on $H(\mathbb{D})$ ($t \in [0, 1]$) and on $VH(\mathbb{D})$
  ($t \in [0, 1)$), and combined dynamical statement on $VH(\mathbb{D})$.

## Source correspondence

* `main.tex`, Section 3 (lines 533–546):
  Proposition `meanergodicCt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11371

open Bornology Filter Function Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder Interval NNReal Real

/-! ### Power boundedness, uniform mean ergodicity, and non-supercyclicity of $C_t$ -/

section ErgodicAndDynamics

/-- For $t \in [0, 1)$, $\ker(I - C_t)$ in $VH(\mathbb{D})$ is spanned by
$g_0(z) = (1 - t z)^{-1}$. -/
theorem ker_id_sub_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    LinearMap.ker
      (((ContinuousLinearMap.id ℂ LogGrowthHolomorphic - generalizedCesaroLogCLM t ht :
        LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic)) :
        LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic) =
      Submodule.span ℂ {generalizedCesaroEigenvectorLog t ht 0} := by
  simpa using ker_sub_generalizedCesaroLogCLM t ht 0

/-- For $t \in [0, 1)$, $\dim \ker(I - C_t) = 1$ in $VH(\mathbb{D})$. -/
theorem finrank_ker_id_sub_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    Module.finrank ℂ
      (LinearMap.ker
        (((ContinuousLinearMap.id ℂ LogGrowthHolomorphic - generalizedCesaroLogCLM t ht :
          LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic)) :
          LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic)) = 1 := by
  rw [ker_id_sub_generalizedCesaroLogCLM t ht]
  exact finrank_span_singleton (generalizedCesaroEigenvectorLog_ne_zero t ht 0)

/-- For $t \in [0, 1)$, the range $\mathrm{Im}(I - C_t)$ is a closed subspace of
$VH(\mathbb{D})$. -/
theorem isClosed_range_id_sub_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    IsClosed
      (LinearMap.range
        (((ContinuousLinearMap.id ℂ LogGrowthHolomorphic - generalizedCesaroLogCLM t ht :
          LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic)) :
          LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic) : Set LogGrowthHolomorphic) :=
  (isCompactLCHSOp_generalizedCesaroLogCLM t ht).isClosed_range_one_sub

/-- For $t \in [0, 1)$, the range $\mathrm{Im}(I - C_t)$ coincides with the hyperplane
$\{g \in VH(\mathbb{D}) : g(0) = 0\}$. -/
theorem range_id_sub_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    LinearMap.range
      (((ContinuousLinearMap.id ℂ LogGrowthHolomorphic - generalizedCesaroLogCLM t ht :
        LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic)) :
        LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic) =
      LinearMap.ker
        (LogGrowthHolomorphic.evalZeroCLM : LogGrowthHolomorphic →ₗ[ℂ] ℂ) := by
  let R : Submodule ℂ LogGrowthHolomorphic :=
    LinearMap.range
      (((ContinuousLinearMap.id ℂ LogGrowthHolomorphic - generalizedCesaroLogCLM t ht :
        LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic)) :
        LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic)
  let H : Submodule ℂ LogGrowthHolomorphic :=
    LinearMap.ker (LogGrowthHolomorphic.evalZeroCLM : LogGrowthHolomorphic →ₗ[ℂ] ℂ)
  have hRH : R ≤ H := by
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    change LogGrowthHolomorphic.evalZeroCLM (f - generalizedCesaroLogCLM t ht f) = 0
    rw [map_sub, evalZeroCLM_generalizedCesaroLogCLM, sub_self]
  refine le_antisymm hRH fun h₀ hh₀ ↦ ?_
  by_contra hh₀R
  have _ : FiniteDimensional ℂ (LogGrowthHolomorphic ⧸ R) :=
    (isCompactLCHSOp_generalizedCesaroLogCLM t ht).finiteDimensional_quotient_range_one_sub
  have hcodim : Module.finrank ℂ (LogGrowthHolomorphic ⧸ R) = 1 :=
    ((isCompactLCHSOp_generalizedCesaroLogCLM t ht).finrank_quotient_range_one_sub_eq_ker).trans
      (finrank_ker_id_sub_generalizedCesaroLogCLM t ht)
  let g₀ := generalizedCesaroEigenvectorLog t ht 0
  let v : Fin 2 → (LogGrowthHolomorphic ⧸ R) := ![R.mkQ g₀, R.mkQ h₀]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_two] at hc
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rw [← map_smul, ← map_smul, ← map_add, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hc
    have heval : LogGrowthHolomorphic.evalZeroCLM (c 0 • g₀ + c 1 • h₀) = 0 := hRH hc
    have hh₀_eval : LogGrowthHolomorphic.evalZeroCLM h₀ = 0 := hh₀
    rw [map_add, map_smul, map_smul, evalZeroCLM_generalizedCesaroEigenvectorLog_zero,
      hh₀_eval, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero] at heval
    intro i
    fin_cases i
    · exact heval
    · by_contra hc1
      rw [heval, zero_smul, zero_add] at hc
      exact hh₀R ((Submodule.smul_mem_iff R hc1).mp hc)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, hcodim] at hcard
  omega

/-- For $t \in [0, 1)$, $\ker(I - C_t) \cap \mathrm{Im}(I - C_t) = \{0\}$ in $VH(\mathbb{D})$. -/
theorem disjoint_ker_range_id_sub_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    Disjoint
      (LinearMap.ker
        (((ContinuousLinearMap.id ℂ LogGrowthHolomorphic - generalizedCesaroLogCLM t ht :
          LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic)) :
          LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic))
      (LinearMap.range
        (((ContinuousLinearMap.id ℂ LogGrowthHolomorphic - generalizedCesaroLogCLM t ht :
          LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic)) :
          LogGrowthHolomorphic →ₗ[ℂ] LogGrowthHolomorphic)) := by
  rw [Submodule.disjoint_def]
  intro h hker hrange
  rw [ker_id_sub_generalizedCesaroLogCLM t ht, Submodule.mem_span_singleton] at hker
  rw [range_id_sub_generalizedCesaroLogCLM t ht, LinearMap.mem_ker] at hrange
  obtain ⟨c, rfl⟩ := hker
  change LogGrowthHolomorphic.evalZeroCLM (c • generalizedCesaroEigenvectorLog t ht 0) = 0
    at hrange
  rw [map_smul, evalZeroCLM_generalizedCesaroEigenvectorLog_zero, smul_eq_mul, mul_one] at hrange
  rw [hrange, zero_smul]

/-- For $t \in [0, 1)$, $1 \in \sigma(C_t; VH(\mathbb{D}))$. -/
theorem one_mem_lchsSpectrum_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    (1 : ℂ) ∈ lchsSpectrum (generalizedCesaroLogCLM t ht) := by
  rw [lchsSpectrum_generalizedCesaroLogCLM t ht]
  exact Or.inl ⟨0, by norm_num⟩

/-- For $t \in [0, 1)$, $\sigma(C_t; VH(\mathbb{D})) \setminus \{1\} \subseteq
\overline{B(0, 1/2)}$. -/
theorem lchsSpectrum_diff_one_subset_closedBall_half (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    lchsSpectrum (generalizedCesaroLogCLM t ht) \ {1} ⊆ Metric.closedBall 0 (1 / 2) := by
  rintro μ ⟨hμ, hne1⟩
  rw [mem_singleton_iff] at hne1
  rw [lchsSpectrum_generalizedCesaroLogCLM t ht] at hμ
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hμ with ⟨m, rfl⟩ | rfl
  · rcases m with _ | k
    · exact absurd (by norm_num : (1 : ℂ) / ((0 + 1 : ℕ) : ℂ) = 1) hne1
    · dsimp only
      rw [one_div, norm_inv, Complex.norm_natCast]
      have hk2 : (2 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 1 + 1)
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hk2
  · norm_num

/-- For every $t \in [0, 1)$, the generalized Cesàro operator
$C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ is power bounded. -/
theorem isPowerBounded_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    IsPowerBounded (generalizedCesaroLogCLM t ht) :=
  (isLBSystem_logGrowth.compact_isPowerBounded_and_isUniformlyMeanErgodic
    (isCompactLCHSOp_generalizedCesaroLogCLM t ht)
    (one_mem_lchsSpectrum_generalizedCesaroLogCLM t ht)
    ⟨1 / 2, by norm_num, by norm_num, lchsSpectrum_diff_one_subset_closedBall_half t ht⟩
    (disjoint_ker_range_id_sub_generalizedCesaroLogCLM t ht)).1

/-- For every $t \in [0, 1)$, the generalized Cesàro operator
$C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ is uniformly mean ergodic. -/
theorem isUniformlyMeanErgodic_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    IsUniformlyMeanErgodic (generalizedCesaroLogCLM t ht) :=
  (isLBSystem_logGrowth.compact_isPowerBounded_and_isUniformlyMeanErgodic
    (isCompactLCHSOp_generalizedCesaroLogCLM t ht)
    (one_mem_lchsSpectrum_generalizedCesaroLogCLM t ht)
    ⟨1 / 2, by norm_num, by norm_num, lchsSpectrum_diff_one_subset_closedBall_half t ht⟩
    (disjoint_ker_range_id_sub_generalizedCesaroLogCLM t ht)).2

private lemma taylorCoeff_zero_pow_generalizedCesaroHolomorphicCLM (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (f : HolomorphicOnDisc) (k : ℕ) :
    taylorCoeff ((generalizedCesaroHolomorphicCLM t ht ^ k) f) 0 = taylorCoeff f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change taylorCoeff (generalizedCesaroHolomorphicCLM t ht
      ((generalizedCesaroHolomorphicCLM t ht ^ k) f)) 0 = taylorCoeff f 0
    rw [taylorCoeff_generalizedCesaroHolomorphicCLM, discreteGeneralizedCesaro_apply]
    simpa using ih

private lemma taylorCoeff_one_pow_generalizedCesaroHolomorphicCLM (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (f : HolomorphicOnDisc) (k : ℕ) :
    taylorCoeff ((generalizedCesaroHolomorphicCLM t ht ^ k) f) 1 =
      (t : ℂ) * taylorCoeff f 0 +
        ((2 : ℂ)⁻¹) ^ k * (taylorCoeff f 1 - (t : ℂ) * taylorCoeff f 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change taylorCoeff (generalizedCesaroHolomorphicCLM t ht
      ((generalizedCesaroHolomorphicCLM t ht ^ k) f)) 1 = _
    rw [taylorCoeff_generalizedCesaroHolomorphicCLM, discreteGeneralizedCesaro_apply,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      taylorCoeff_zero_pow_generalizedCesaroHolomorphicCLM t ht f k, ih]
    simp only [Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, one_mul, Nat.cast_add,
      Nat.cast_one]
    rw [pow_succ]
    ring

/-- For every $t \in [0, 1]$, the generalized Cesàro operator
$C_t : H(\mathbb{D}) \to H(\mathbb{D})$ is not supercyclic. -/
theorem not_isSupercyclic_generalizedCesaroHolomorphicCLM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ¬ IsSupercyclic (generalizedCesaroHolomorphicCLM t ht) := by
  rintro ⟨f, hf⟩
  let T := generalizedCesaroHolomorphicCLM t ht
  let a₀ : ℂ := taylorCoeff f 0
  let a₁ : ℂ := taylorCoeff f 1
  by_cases ha₀ : a₀ = 0
  · let U : Set HolomorphicOnDisc := taylorCoeffCLM 0 ⁻¹' ball (1 : ℂ) (1 / 2)
    have hU_open : IsOpen U := isOpen_ball.preimage (taylorCoeffCLM 0).continuous
    have hU_ne : U.Nonempty := ⟨ofPolynomial 1, by
      rw [mem_preimage, taylorCoeffCLM_apply, taylorCoeff_ofPolynomial]
      simp⟩
    obtain ⟨y, hyU, c, k, rfl⟩ := hf.inter_open_nonempty U hU_open hU_ne
    have hy0 : taylorCoeffCLM 0 (c • (T ^ k) f) = 0 := by
      rw [taylorCoeffCLM_apply, taylorCoeff_smul,
        taylorCoeff_zero_pow_generalizedCesaroHolomorphicCLM t ht f k,
        show taylorCoeff f 0 = a₀ from rfl, ha₀, mul_zero]
    change taylorCoeffCLM 0 (c • (T ^ k) f) ∈ ball (1 : ℂ) (1 / 2) at hyU
    rw [hy0, mem_ball, dist_zero_left, norm_one] at hyU
    linarith
  · have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
    let B : ℝ := 2 * ‖a₀‖ + ‖a₁‖
    have hB_nn : 0 ≤ B := by positivity
    let R : ℝ := (3 / (2 * ‖a₀‖)) * B
    have hR_nn : 0 ≤ R := by positivity
    let p : Polynomial ℂ := 1 + Polynomial.C ((R + 2 : ℝ) : ℂ) * Polynomial.X
    let U : Set HolomorphicOnDisc :=
      (taylorCoeffCLM 0 ⁻¹' ball (1 : ℂ) (1 / 2)) ∩
        (taylorCoeffCLM 1 ⁻¹' ball ((R + 2 : ℝ) : ℂ) 1)
    have hU_open : IsOpen U :=
      (isOpen_ball.preimage (taylorCoeffCLM 0).continuous).inter
        (isOpen_ball.preimage (taylorCoeffCLM 1).continuous)
    have hU_ne : U.Nonempty := ⟨ofPolynomial p, by
      rw [mem_inter_iff, mem_preimage, mem_preimage, taylorCoeffCLM_apply, taylorCoeffCLM_apply,
        taylorCoeff_ofPolynomial, taylorCoeff_ofPolynomial]
      simp [p, Polynomial.coeff_one]⟩
    obtain ⟨y, ⟨hy0, hy1⟩, c, k, rfl⟩ := hf.inter_open_nonempty U hU_open hU_ne
    have hc_a0 : ‖c * a₀ - 1‖ < 1 / 2 := by
      simpa [taylorCoeffCLM_apply, taylorCoeff_smul,
        taylorCoeff_zero_pow_generalizedCesaroHolomorphicCLM t ht f k, a₀,
        mem_ball, dist_eq_norm] using hy0
    have hca0_le : ‖c‖ * ‖a₀‖ ≤ 3 / 2 := by
      have htri : ‖c * a₀‖ ≤ ‖c * a₀ - 1‖ + ‖(1 : ℂ)‖ := by
        simpa using norm_add_le (c * a₀ - 1) 1
      rw [norm_mul, norm_one] at htri
      linarith
    have hc_le : ‖c‖ ≤ 3 / (2 * ‖a₀‖) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hk1_le : ‖taylorCoeff ((T ^ k) f) 1‖ ≤ B := by
      rw [taylorCoeff_one_pow_generalizedCesaroHolomorphicCLM t ht f k]
      have ht_le : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
      have hta0 : ‖(t : ℂ) * a₀‖ ≤ ‖a₀‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg a₀) ht_le
      have h2k : ‖((2 : ℂ)⁻¹) ^ k‖ ≤ 1 := by
        rw [norm_pow, norm_inv, Complex.norm_ofNat]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hsub_le : ‖a₁ - (t : ℂ) * a₀‖ ≤ ‖a₁‖ + ‖a₀‖ := by
        linarith [norm_sub_le a₁ ((t : ℂ) * a₀)]
      calc ‖(t : ℂ) * a₀ + ((2 : ℂ)⁻¹) ^ k * (a₁ - (t : ℂ) * a₀)‖
          ≤ ‖(t : ℂ) * a₀‖ + ‖((2 : ℂ)⁻¹) ^ k * (a₁ - (t : ℂ) * a₀)‖ := norm_add_le _ _
        _ = ‖(t : ℂ) * a₀‖ + ‖((2 : ℂ)⁻¹) ^ k‖ * ‖a₁ - (t : ℂ) * a₀‖ := by
            rw [norm_mul (((2 : ℂ)⁻¹) ^ k)]
        _ ≤ ‖a₀‖ + 1 * (‖a₁‖ + ‖a₀‖) :=
            add_le_add hta0 (mul_le_mul h2k hsub_le (norm_nonneg _) zero_le_one)
        _ = B := by dsimp [B]; ring
    have hy1_upper : ‖taylorCoeff (c • (T ^ k) f) 1‖ ≤ R := by
      rw [taylorCoeff_smul, norm_mul]
      exact mul_le_mul hc_le hk1_le (norm_nonneg _) (by positivity)
    have hy1_dist : ‖taylorCoeff (c • (T ^ k) f) 1 - ((R + 2 : ℝ) : ℂ)‖ < 1 := by
      simpa [taylorCoeffCLM_apply, mem_ball, dist_eq_norm] using hy1
    have hrev := norm_sub_norm_le (((R + 2 : ℝ) : ℂ)) (taylorCoeff (c • (T ^ k) f) 1)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ R + 2),
      norm_sub_rev] at hrev
    linarith

/-- For every $t \in [0, 1)$, the generalized Cesàro operator
$C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not supercyclic. -/
theorem not_isSupercyclic_generalizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    ¬ IsSupercyclic (generalizedCesaroLogCLM t ht) :=
  not_isSupercyclic_of_denseRange_comp LogGrowthHolomorphic.toHolomorphicCLM
    LogGrowthHolomorphic.denseRange_toHolomorphicCLM
    (toHolomorphicCLM_generalizedCesaroLogCLM t ht).symm
    (not_isSupercyclic_generalizedCesaroHolomorphicCLM t (Ico_subset_Icc_self ht))

/-- For every $t \in [0, 1)$, the generalized Cesàro operator
$C_t : VH(\mathbb{D}) \to VH(\mathbb{D})$ is power bounded and uniformly mean ergodic,
but is not supercyclic. -/
theorem meanergodicGeneralizedCesaroLogCLM (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    IsPowerBounded (generalizedCesaroLogCLM t ht) ∧
      IsUniformlyMeanErgodic (generalizedCesaroLogCLM t ht) ∧
      ¬ IsSupercyclic (generalizedCesaroLogCLM t ht) :=
  ⟨isPowerBounded_generalizedCesaroLogCLM t ht,
    isUniformlyMeanErgodic_generalizedCesaroLogCLM t ht,
    not_isSupercyclic_generalizedCesaroLogCLM t ht⟩

end ErgodicAndDynamics

end Papers.arxiv_2409_11371
