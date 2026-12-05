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

public import Papers.arxiv_2409_11371.CesaroLogContinuity
public import Papers.arxiv_2409_11371.CesaroOperator
public import Papers.arxiv_2409_11371.DiscHolomorphic
public import Papers.arxiv_2409_11371.InductiveLimits
public import Papers.arxiv_2409_11371.LogGrowthSpace

import Papers.arxiv_2409_11371.CesaroIntegrals
import Papers.arxiv_2409_11371.CesaroSpectrum
import Papers.arxiv_2409_11371.CesaroSpectrumPoint
import Papers.arxiv_2409_11371.CompactSpectralLB

/-!
# Non-Compactness and Dynamical / Ergodic Properties of $\mathsf{C}$ on $VH(\mathbb{D})$

This module formalizes Corollary 2.5 (`noncompactCesaro`) and Proposition 2.6
(`meanergodicCesaro`) of José Bonet's *Cesàro operators on the space of analytic functions with
logarithmic growth* (`arXiv:2409.11371`) under standard Lean axioms:

* $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not compact
  (`not_isCompactLCHSOp_cesaroLogCLM`), deduced from Theorem 2.4 (`spectrumCesaro`) and the
  Riesz–Schauder spectral structure of compact operators on complete locally convex Hausdorff
  spaces.
* $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not mean ergodic
  (`not_isMeanErgodic_cesaroLogCLM`), not power bounded (`not_isPowerBounded_cesaroLogCLM`), and
  not supercyclic (`not_isSupercyclic_cesaroLogCLM`), packaged together as `meanergodicCesaro`.

## Main declarations

* `not_isCompactLCHSOp_cesaroLogCLM`:
  Corollary 2.5 — $\mathsf{C}$ is not compact on $VH(\mathbb{D})$.
* `not_isMeanErgodic_cesaroLogCLM`, `not_isPowerBounded_cesaroLogCLM`,
  `not_isSupercyclic_cesaroHolomorphicCLM`, `not_isSupercyclic_cesaroLogCLM`, `meanergodicCesaro`:
  Proposition 2.6 — failure of power boundedness, mean ergodicity, and supercyclicity of
  $\mathsf{C}$ on $VH(\mathbb{D})$ (and non-supercyclicity of $\mathsf{C}$ on $H(\mathbb{D})$).

## Source correspondence

* `main.tex`, Section 2 (lines 391–427):
  Corollary `noncompactCesaro` (`not_isCompactLCHSOp_cesaroLogCLM`) and Proposition
  `meanergodicCesaro` (`not_isPowerBounded_cesaroLogCLM`, `not_isMeanErgodic_cesaroLogCLM`,
  `not_isSupercyclic_cesaroHolomorphicCLM`, `not_isSupercyclic_cesaroLogCLM`, `meanergodicCesaro`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_11371

open Bornology Filter Metric Set Topology TopologicalSpace
open scoped BigOperators NNReal Real

/-! ### Corollary 2.5: Non-compactness of $\mathsf{C}$ on $VH(\mathbb{D})$ -/

section NoncompactCesaro

/-- The classical Cesàro operator $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not
compact. -/
theorem not_isCompactLCHSOp_cesaroLogCLM : ¬ IsCompactLCHSOp cesaroLogCLM := by
  intro hcomp
  have h1_spec : (1 : ℂ) ∈ lchsSpectrum cesaroLogCLM := by
    rw [lchsSpectrum_cesaroLogCLM]
    exact Or.inr (by norm_num)
  have h1_pt : (1 : ℂ) ∈ pointSpectrum cesaroLogCLM :=
    (hcomp.mem_lchsSpectrum_iff_mem_pointSpectrum one_ne_zero).mp h1_spec
  rw [pointSpectrum_cesaroLogCLM] at h1_pt
  exact h1_pt

end NoncompactCesaro

/-! ### Proposition 2.6: Mean ergodicity, power boundedness, and supercyclicity -/

section MeanErgodicAndSupercyclicCesaro

/-- $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not mean ergodic: by Yosida's theorem,
mean ergodicity would imply $VH(\mathbb{D}) = \ker(I - \mathsf{C}) \oplus
\overline{\mathrm{Im}(I - \mathsf{C})}$, whereas $\ker(I - \mathsf{C}) = \{0\}$ and
$\overline{\mathrm{Im}(I - \mathsf{C})} \subseteq \{f \in VH(\mathbb{D}) : f(0) = 0\}$. -/
theorem not_isMeanErgodic_cesaroLogCLM : ¬ IsMeanErgodic cesaroLogCLM := by
  intro herg
  let A : LogGrowthHolomorphic →L[ℂ] LogGrowthHolomorphic :=
    ContinuousLinearMap.id ℂ LogGrowthHolomorphic - cesaroLogCLM
  have hcompl := herg.isCompl_ker_closure_range
  change IsCompl (LinearMap.ker A.toLinearMap)
    (LinearMap.range A.toLinearMap).topologicalClosure at hcompl
  have hA_inj : Function.Injective A := by
    by_contra hnot
    have hpt : (1 : ℂ) ∈ pointSpectrum cesaroLogCLM := by
      rw [mem_pointSpectrum_iff, one_smul]
      exact hnot
    rw [pointSpectrum_cesaroLogCLM] at hpt
    exact hpt
  have hker_bot : LinearMap.ker A.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hA_inj
  have hcl_le :
      (LinearMap.range A.toLinearMap).topologicalClosure ≤
        LinearMap.ker LogGrowthHolomorphic.evalZeroCLM.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ LogGrowthHolomorphic.evalZeroCLM.isClosed_ker
    rintro _ ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    change LogGrowthHolomorphic.evalZeroCLM (f - cesaroLogCLM f) = 0
    rw [map_sub, evalZeroCLM_cesaroLogCLM, sub_self]
  have htop_eq : (LinearMap.range A.toLinearMap).topologicalClosure = ⊤ := by
    have hsup := hcompl.sup_eq_top
    rwa [hker_bot, bot_sup_eq] at hsup
  have hone_mem : LogGrowthHolomorphic.ofPolynomial 1 ∈
      LinearMap.ker LogGrowthHolomorphic.evalZeroCLM.toLinearMap :=
    hcl_le (htop_eq.symm ▸ Submodule.mem_top)
  rw [LinearMap.mem_ker] at hone_mem
  change LogGrowthHolomorphic.evalZeroCLM (LogGrowthHolomorphic.ofPolynomial 1) = 0 at hone_mem
  rw [LogGrowthHolomorphic.evalZeroCLM_apply, LogGrowthHolomorphic.toHolomorphic_ofPolynomial,
    toFunC_ofPolynomial 1 (by simp), Polynomial.eval_one] at hone_mem
  exact one_ne_zero hone_mem

/-- $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not power bounded: since $VH(\mathbb{D})$
is a Montel space, any power-bounded operator on $VH(\mathbb{D})$ is uniformly mean ergodic and
hence mean ergodic. -/
theorem not_isPowerBounded_cesaroLogCLM : ¬ IsPowerBounded cesaroLogCLM :=
  fun hpb ↦ not_isMeanErgodic_cesaroLogCLM hpb.isUniformlyMeanErgodic_of_montelSpace.isMeanErgodic

private lemma taylorCoeff_cesaroHolomorphicCLM_pow_zero (f : HolomorphicOnDisc) (m : ℕ) :
    taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 0 = taylorCoeff f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      taylorCoeff_cesaroHolomorphicCLM, Finset.range_one, Finset.sum_singleton, zero_add,
      Nat.cast_one, div_one, ih]

private lemma taylorCoeff_cesaroHolomorphicCLM_pow_one (f : HolomorphicOnDisc) (m : ℕ) :
    taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 1 =
      taylorCoeff f 0 + ((2 : ℂ)⁻¹) ^ m * (taylorCoeff f 1 - taylorCoeff f 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      taylorCoeff_cesaroHolomorphicCLM, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, taylorCoeff_cesaroHolomorphicCLM_pow_zero, ih]
    push_cast
    ring

/-- The classical Cesàro operator $\mathsf{C} : H(\mathbb{D}) \to H(\mathbb{D})$ is not
supercyclic. -/
theorem not_isSupercyclic_cesaroHolomorphicCLM : ¬ IsSupercyclic cesaroHolomorphicCLM := by
  rintro ⟨f, hf_dense⟩
  let a₀ : ℂ := taylorCoeff f 0
  let a₁ : ℂ := taylorCoeff f 1
  let B : ℝ := 2 * ‖a₀‖ + ‖a₁‖
  let R : ℝ := (3 / (2 * ‖a₀‖)) * B
  let M : ℝ := R + 2
  have hB_nn : 0 ≤ B := by positivity
  have hR_nn : 0 ≤ R := by positivity
  have hM_pos : 0 < M := by dsimp [M]; linarith
  let p : Polynomial ℂ := 1 + Polynomial.C (M : ℂ) * Polynomial.X
  let g : HolomorphicOnDisc := ofPolynomial p
  let U : Set HolomorphicOnDisc :=
    (taylorCoeffCLM 0) ⁻¹' ball (1 : ℂ) (1 / 2) ∩
      (taylorCoeffCLM 1) ⁻¹' ball (M : ℂ) 1
  have hU_open : IsOpen U :=
    (isOpen_ball.preimage (taylorCoeffCLM 0).continuous).inter
      (isOpen_ball.preimage (taylorCoeffCLM 1).continuous)
  have hgU : g ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, taylorCoeffCLM_apply, taylorCoeff_ofPolynomial, Metric.mem_ball]
      have hp0 : p.coeff 0 = 1 := by simp [p]
      rw [hp0, dist_self]
      norm_num
    · rw [mem_preimage, taylorCoeffCLM_apply, taylorCoeff_ofPolynomial, Metric.mem_ball]
      have hp1 : p.coeff 1 = (M : ℂ) := by simp [p, Polynomial.coeff_one]
      rw [hp1, dist_self]
      norm_num
  obtain ⟨_, ⟨hU0, hU1⟩, c, m, rfl⟩ := hf_dense.inter_open_nonempty U hU_open ⟨g, hgU⟩
  rw [mem_preimage, map_smul, smul_eq_mul, taylorCoeffCLM_apply,
    taylorCoeff_cesaroHolomorphicCLM_pow_zero, Metric.mem_ball, dist_eq_norm] at hU0
  rw [mem_preimage, map_smul, smul_eq_mul, taylorCoeffCLM_apply, Metric.mem_ball,
    dist_eq_norm] at hU1
  change ‖c * a₀ - 1‖ < 1 / 2 at hU0
  have ha₀_ne : a₀ ≠ 0 := by
    intro ha0
    rw [ha0] at hU0
    norm_num at hU0
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
  have hca₀_le : ‖c‖ * ‖a₀‖ ≤ 3 / 2 := by
    have htri := norm_add_le (c * a₀ - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_mul, norm_one] at htri
    linarith
  have hc_le : ‖c‖ ≤ 3 / (2 * ‖a₀‖) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hpow_le : ‖(2 : ℂ)⁻¹‖ ^ m ≤ 1 := by
    have hhalf : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
    exact pow_le_one₀ (norm_nonneg _) hhalf
  have hcoeff1_le : ‖taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 1‖ ≤ B := by
    rw [taylorCoeff_cesaroHolomorphicCLM_pow_one]
    change ‖a₀ + (2 : ℂ)⁻¹ ^ m * (a₁ - a₀)‖ ≤ B
    calc ‖a₀ + (2 : ℂ)⁻¹ ^ m * (a₁ - a₀)‖
        ≤ ‖a₀‖ + ‖(2 : ℂ)⁻¹ ^ m * (a₁ - a₀)‖ := norm_add_le _ _
      _ = ‖a₀‖ + ‖(2 : ℂ)⁻¹‖ ^ m * ‖a₁ - a₀‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖a₀‖ + 1 * (‖a₁‖ + ‖a₀‖) :=
          add_le_add_right
            (mul_le_mul hpow_le (norm_sub_le a₁ a₀) (norm_nonneg _) zero_le_one) ‖a₀‖
      _ = B := by dsimp [B]; ring
  have hcm1_le : ‖c * taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 1‖ ≤ R := by
    rw [norm_mul]
    exact mul_le_mul hc_le hcoeff1_le (norm_nonneg _) (by positivity)
  have hM_le : M ≤ ‖c * taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 1‖ +
      ‖c * taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 1 - (M : ℂ)‖ := by
    have htri := norm_sub_le (c * taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 1)
      (c * taylorCoeff ((cesaroHolomorphicCLM ^ m) f) 1 - (M : ℂ))
    rw [sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at htri
    exact htri
  dsimp [M] at hM_le
  linarith

/-- $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not supercyclic, deduced from the
non-supercyclicity of $\mathsf{C}$ on $H(\mathbb{D})$ via the dense-range intertwining inclusion
$VH(\mathbb{D}) \hookrightarrow H(\mathbb{D})$. -/
theorem not_isSupercyclic_cesaroLogCLM : ¬ IsSupercyclic cesaroLogCLM :=
  not_isSupercyclic_of_denseRange_comp LogGrowthHolomorphic.toHolomorphicCLM
    LogGrowthHolomorphic.denseRange_toHolomorphicCLM
    toHolomorphicCLM_cesaroLogCLM.symm
    not_isSupercyclic_cesaroHolomorphicCLM

/-- The classical Cesàro operator $\mathsf{C} : VH(\mathbb{D}) \to VH(\mathbb{D})$ is not power
bounded, not mean ergodic, and not supercyclic. -/
theorem meanergodicCesaro :
    ¬ IsPowerBounded cesaroLogCLM ∧
      ¬ IsMeanErgodic cesaroLogCLM ∧
        ¬ IsSupercyclic cesaroLogCLM :=
  ⟨not_isPowerBounded_cesaroLogCLM, not_isMeanErgodic_cesaroLogCLM,
    not_isSupercyclic_cesaroLogCLM⟩

end MeanErgodicAndSupercyclicCesaro

end Papers.arxiv_2409_11371
