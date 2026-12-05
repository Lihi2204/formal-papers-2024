module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Chen, "Stochastic motions of the
   two-dimensional many-body delta-Bose gas, IV: Transformations of relative motions",
   arXiv:2401.17243v2, https://arxiv.org/abs/2401.17243v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
public import Papers.arxiv_2401_17243.RelativeMotion

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Intended-Domain Non-Vacuity and Sharpness Witnesses (`arXiv:2401.17243`)

Genuine intended-domain positive witnesses and hypothesis-sharpness counterexamples for
Yu-Ting Chen, *Stochastic motions of the two-dimensional many-body delta-Bose gas, IV:
Transformations of relative motions* (`SDBG4_arXiv_v2.tex`),
verified under standard Lean axioms in dimension `d = 2` with `N = 3` and `N = 4` particles:

1. **Concrete `N = 3, d = 2` and `N = 4` linear-algebraic benchmarks**:
   - Nontrivial `3`-particle initial state `witnessInit32 : Fin 3 → EuclideanSpace ℝ (Fin 2)` with
     distinct pairwise positions and nonzero center of mass `witnessCenter32`.
   - Concrete failure of difference-consistency (`badRel3`) proving non-surjectivity of
     `relDiffMap 3 2`, alongside `N = 4` overdetermination `4 < Fintype.card (PairIdx 4)`.
2. **Nontrivial coupled `2D` `3`-body Langevin SDE positive witness**:
   - Built on canonical `[Nontrivial]` Wiener space `(Fin 3 × Fin 2) → ℕ → C(unitInterval, ℝ)`
     with `piGluedWienerMeasure`, genuine natural filtration `witnessFiltration`, nonzero
     symmetric off-diagonal interaction coefficient `witnessCoeff 3` (`a_{ij} = 1` for `i ≠ j`),
     and `ProbabilityTheory.pathwiseFlow`.
   - Verifies simultaneously that `IsParticleLangevinSDE`,
     `isRelMotionLangevinSDE_of_isParticleLangevinSDE`,
     `isRelMotionLangevinSDE_const_of_isParticleLangevinSDE`, `stochasticCenterOfMass_eq`,
     `ae_isDiffConsistent_of_isRelMotionLangevinSDE`,
     `isParticleLangevinSDE_of_isRelMotionLangevinSDE`, `relToParticle_particleToRel_eq`, and the
     quotient bijection `relMotionLangevinEquiv` are jointly non-vacuous.
3. **Sharpness counterexamples**:
   - Asymmetric off-diagonal coefficient `asymCoeff` violates both `IsParticleLangevinSDE` and
     coefficient recovery (`Remark 2.4 (1°)`).
   - Non-difference-consistent relative family `badRel3` violates `IsDiffConsistent`,
     `Set.range (relDiffMap 3 2)`, and `IsRelMotionLangevinSDE` (`Problem 1.1 (1°),(3°)`).
   - Duplicated/correlated particle noise `dupParticleBM32` violates both `IsParticleLangevinSDE`
     and `IsRelMotionLangevinSDE` (`relMotionBM` degenerates to `0`).

## Main declarations

* `pairwiseRepulsionDrift`, `lipschitzWith_pairwiseRepulsionDrift`, `witnessCoeff`,
  `witnessParticleZ`, `witnessFiltration`, `witnessInit32`, `witnessCenter32`.
* `isParticleLangevinSDE_witnessParticleZ`, `witness_sde_joint_domain_nonvacuity`.
* `badRel3`, `asymCoeff`, `dupParticleBM32`, `witness_sharpness_counterexamples`.

## Source correspondence

* Intended-domain witnesses (`d = 2`, `N = 3, 4`) for `\label{sec:intro}`, `\label{prob:RM}`,
  `\label{def:dc}`, `\label{prop:RM}`, and `\label{rmk:com}` in
  `SDBG4_arXiv_v2.tex`.

-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_17243

section DriftAndFlow

/-- Linearly coupled symmetric pairwise attraction drift
`(z ↦ (i ↦ - ∑_{j ≠ i} (z i - z j)))` on `(Fin N → EuclideanSpace ℝ (Fin d))`. -/
def pairwiseRepulsionDrift (N d : ℕ) :
    (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
  fun z i ↦ - ∑ j ∈ Finset.univ.erase i, (z i - z j)

/-- Defining formula for `pairwiseRepulsionDrift`. -/
theorem pairwiseRepulsionDrift_def (N d : ℕ) (z : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    pairwiseRepulsionDrift N d z i = - ∑ j ∈ Finset.univ.erase i, (z i - z j) := rfl

/-- `pairwiseRepulsionDrift N d` is globally `(2 * (N - 1))`-Lipschitz. -/
theorem lipschitzWith_pairwiseRepulsionDrift (N d : ℕ) :
    LipschitzWith ((2 * (N - 1) : ℕ) : ℝ≥0) (pairwiseRepulsionDrift N d) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro i
  simp only [pairwiseRepulsionDrift, neg_sub_neg, ← Finset.sum_sub_distrib, dist_eq_norm]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.univ.erase i, ‖(y i - y j) - (x i - x j)‖
      ≤ ∑ j ∈ Finset.univ.erase i, (‖x i - y i‖ + ‖x j - y j‖) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [show (y i - y j) - (x i - x j) = (y i - x i) - (y j - x j) by abel]
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_sub_rev (y i), norm_sub_rev (y j)]
    _ ≤ ∑ _j ∈ Finset.univ.erase i, (2 : ℝ) * ‖x - y‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : ‖x i - y i‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
        have h2 : ‖x j - y j‖ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) j
        linarith
    _ = (((2 * (N - 1) : ℕ) : ℝ≥0) : ℝ) * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin, nsmul_eq_mul, NNReal.coe_natCast, Nat.cast_mul, Nat.cast_ofNat]
        ring

private lemma nnvolume_integral_eq_intervalIntegral {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] (g : ℝ → E₀) (t : ℝ≥0) :
    (∫ s in Ioc (0 : ℝ≥0) t, g (s : ℝ) ∂nnvolume) = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hcomp : ((↑) ⁻¹' Ioc (0 : ℝ) (t : ℝ)) = Ioc (0 : ℝ≥0) t := by
    ext x; simp [Set.mem_Ioc]
  have hmap := he.setIntegral_map (μ := nnvolume) g (Ioc (0 : ℝ) (t : ℝ))
  have hsub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  rw [map_coe_nnvolume, Measure.restrict_restrict_of_subset hsub,
    ← intervalIntegral.integral_of_le t.coe_nonneg] at hmap
  rw [hcomp] at hmap
  exact hmap.symm

/-- Nonzero symmetric off-diagonal interaction weights
$a_{ij}(s,\omega) = \mathbf{1}_{i \neq j}$. -/
def witnessCoeff (N : ℕ) {Ω : Type*} (i j : Fin N) (_ : ℝ≥0) (_ : Ω) : ℝ :=
  if i ≠ j then 1 else 0

/-- Defining formula for `witnessCoeff`. -/
theorem witnessCoeff_def (N : ℕ) {Ω : Type*} (i j : Fin N) (s : ℝ≥0) (ω : Ω) :
    witnessCoeff N i j s ω = if i ≠ j then 1 else 0 := rfl

@[simp]
theorem witnessCoeff_apply (N : ℕ) {Ω : Type*} (i j : Fin N) (s : ℝ≥0) (ω : Ω) :
    witnessCoeff N i j s ω = if i ≠ j then 1 else 0 := rfl

/-- Off-diagonal symmetry of `witnessCoeff`. -/
theorem witnessCoeff_symm (N : ℕ) {Ω : Type*} {i j : Fin N} (hij : i ≠ j) :
    (witnessCoeff N (Ω := Ω) i j) = witnessCoeff N j i := by
  ext s ω; simp [hij, hij.symm]

/-- Deterministic constant coefficients `witnessCoeff` are progressively measurable with respect
to any filtration `ℱ`. -/
theorem isProgressive_witnessCoeff (N : ℕ) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (i j : Fin N) :
    IsProgressive ℱ (witnessCoeff N i j) :=
  fun _ ↦ measurable_const

/-- Pathwise Langevin solution driven by `canonicalParticleBM N d` with drift
`pairwiseRepulsionDrift N d` and initial state `z₀`. -/
def witnessParticleZ (N d : ℕ) (z₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (t : ℝ≥0) (ω : (Fin N × Fin d) → ℕ → C(unitInterval, ℝ)) :
    EuclideanSpace ℝ (Fin d) :=
  pathwiseFlow (pairwiseRepulsionDrift N d)
    (fun s i' ↦ canonicalParticleBM N d i' s.toNNReal ω) z₀ (t : ℝ) i

/-- Initial value of `witnessParticleZ` equals `z₀` pointwise. -/
@[simp]
theorem witnessParticleZ_zero (N d : ℕ) (z₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (ω : (Fin N × Fin d) → ℕ → C(unitInterval, ℝ)) :
    witnessParticleZ N d z₀ i 0 ω = z₀ i := by
  simp [witnessParticleZ]

/-- Genuine natural filtration generated by `piGluedWienerProcess (Fin N × Fin d)`. -/
def witnessFiltration (N d : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ((Fin N × Fin d) → ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural (fun u ω (p : Fin N × Fin d) ↦ piGluedWienerProcess (Fin N × Fin d) p u ω)
    fun u ↦ (Measurable.of_eval fun p ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply p)).stronglyMeasurable

/-- The coupled linear Langevin solution `witnessParticleZ N d z₀` satisfies class `[N]`
(`IsParticleLangevinSDE`) with nonzero symmetric off-diagonal interaction `witnessCoeff N` and
canonical driving Brownian motions `canonicalParticleBM N d` relative to any filtration `ℱ`. -/
theorem isParticleLangevinSDE_witnessParticleZ (N d : ℕ)
    (z₀ : Fin N → EuclideanSpace ℝ (Fin d))
    (ℱ : Filtration ℝ≥0
      (inferInstance : MeasurableSpace ((Fin N × Fin d) → ℕ → C(unitInterval, ℝ)))) :
    IsParticleLangevinSDE ℱ (piGluedWienerMeasure (Fin N × Fin d)) (witnessParticleZ N d z₀)
      (witnessCoeff N) (canonicalParticleBM N d) := by
  let w : ((Fin N × Fin d) → ℕ → C(unitInterval, ℝ)) → ℝ →
      Fin N → EuclideanSpace ℝ (Fin d) :=
    fun ω s i' ↦ canonicalParticleBM N d i' s.toNNReal ω
  have hw_cont : ∀ ω, Continuous (w ω) := fun ω ↦ by
    refine continuous_pi fun i' ↦ ?_
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun k ↦ (continuous_gluedWienerProcess (ω (i', k))).comp
        continuous_real_toNNReal)
  have hw_zero : ∀ ω, w ω 0 = 0 := fun ω ↦ by
    ext i' k
    simp [w]
  have hZ_cont : ∀ i ω, Continuous (fun t : ℝ≥0 ↦ witnessParticleZ N d z₀ i t ω) :=
    fun i ω ↦
      ((continuous_apply i).comp (continuous_pathwiseFlow _ (hw_cont ω) z₀)).comp
        NNReal.continuous_coe
  refine ⟨?_, fun i j _ ↦ isProgressive_witnessCoeff N ℱ i j,
    fun _ _ hij ↦ witnessCoeff_symm N hij, ?_, ?_⟩
  · simpa only [canonicalParticleBM_apply] using
      isIndepBrownian_piGluedWienerProcess (Fin N × Fin d)
  · refine Filter.Eventually.of_forall fun ω i j hij t ↦ ?_
    have hc : ContinuousOn
        (fun s : ℝ≥0 ↦ witnessParticleZ N d z₀ i s ω - witnessParticleZ N d z₀ j s ω)
        (Icc 0 t) :=
      ((hZ_cont i ω).sub (hZ_cont j ω)).continuousOn
    have hint_diff : IntegrableOn
        (fun s : ℝ≥0 ↦ witnessParticleZ N d z₀ i s ω - witnessParticleZ N d z₀ j s ω)
        (Ioc 0 t) nnvolume :=
      (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hcoeff : ∀ s : ℝ≥0, witnessCoeff N i j s ω = 1 := fun _ ↦ by simp [hij]
    simpa only [hcoeff, one_smul] using hint_diff
  · refine Filter.Eventually.of_forall fun ω i t ↦ ?_
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ pairwiseRepulsionDrift N d
          (pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s)) volume 0 (t : ℝ) := by
      have hc : Continuous fun s : ℝ ↦ pairwiseRepulsionDrift N d
          (pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s) :=
        (lipschitzWith_pairwiseRepulsionDrift N d).continuous.comp
          (continuous_pathwiseFlow _ (hw_cont ω) z₀)
      exact hc.intervalIntegrable 0 t
    have heq := congrArg (fun f : Fin N → EuclideanSpace ℝ (Fin d) ↦ f i)
      (pathwiseFlow_eq_integral (lipschitzWith_pairwiseRepulsionDrift N d) (hw_cont ω) z₀ (t : ℝ))
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hint
    simp only [ContinuousLinearMap.proj_apply] at hproj
    have hsum_int :
        (∫ s in (0 : ℝ)..(t : ℝ), -∑ j ∈ Finset.univ.erase i,
          (pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s i -
            pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s j)) =
        - ∑ j ∈ Finset.univ.erase i, ∫ s in (0 : ℝ)..(t : ℝ),
          (pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s i -
            pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s j) := by
      have hint_j : ∀ j ∈ Finset.univ.erase i, IntervalIntegrable
          (fun s : ℝ ↦ pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s i -
            pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s j) volume 0 (t : ℝ) :=
        fun j _ ↦ by
          have hc : Continuous fun s : ℝ ↦
              pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s i -
                pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s j :=
            ((continuous_apply i).comp (continuous_pathwiseFlow _ (hw_cont ω) z₀)).sub
              ((continuous_apply j).comp (continuous_pathwiseFlow _ (hw_cont ω) z₀))
          exact hc.intervalIntegrable 0 t
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum hint_j]
    have hsum_eq :
        (∑ j ∈ Finset.univ.erase i, ∫ s in Ioc (0 : ℝ≥0) t,
          witnessCoeff N i j s ω •
            (witnessParticleZ N d z₀ i s ω - witnessParticleZ N d z₀ j s ω) ∂nnvolume) =
        ∑ j ∈ Finset.univ.erase i, ∫ s in (0 : ℝ)..(t : ℝ),
          (pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s i -
            pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hf : (fun s : ℝ≥0 ↦ witnessCoeff N i j s ω •
          (witnessParticleZ N d z₀ i s ω - witnessParticleZ N d z₀ j s ω)) =
          fun s : ℝ≥0 ↦ witnessParticleZ N d z₀ i s ω - witnessParticleZ N d z₀ j s ω := by
        ext s k; simp [hij]
      rw [hf]
      exact nnvolume_integral_eq_intervalIntegral
        (fun s : ℝ ↦ pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s i -
          pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ s j) t
    rw [witnessParticleZ_zero, hsum_eq]
    change pathwiseFlow (pairwiseRepulsionDrift N d) (w ω) z₀ (t : ℝ) i = _
    rw [heq]
    simp only [Pi.add_apply, hw_zero ω, sub_zero, ← hproj,
      pairwiseRepulsionDrift, hsum_int, w, Real.toNNReal_coe]
    abel

end DriftAndFlow

section IntendedDomainWitnesses

/-- Non-degenerate 2D three-particle initial configuration `z₀(0)=(0,0), z₀(1)=(3,0),
z₀(2)=(0,3)` with pairwise separated particles and nonzero center of mass `(1,1)`. -/
def witnessInit32 : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => WithLp.toLp 2 ![3, 0]
  | 2 => WithLp.toLp 2 ![0, 3]

/-- Center of mass `(3⁻¹ : ℝ) • ∑ i, witnessInit32 i = (1, 1) ≠ 0`. -/
def witnessCenter32 : EuclideanSpace ℝ (Fin 2) :=
  (3 : ℝ)⁻¹ • ∑ i : Fin 3, witnessInit32 i

/-- Pointwise separation and nonzero center of mass of `witnessInit32`. -/
theorem witnessInit32_nondegenerate :
    (∀ i j : Fin 3, i ≠ j → witnessInit32 i ≠ witnessInit32 j) ∧ witnessCenter32 ≠ 0 := by
  refine ⟨fun i j hij heq ↦ ?_, fun h0 ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1)) heq
      simp only [witnessInit32, PiLp.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Prod.mk.injEq] at h01
      norm_num at h01
  · have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [witnessCenter32, Fin.sum_univ_three, witnessInit32, PiLp.smul_apply,
      PiLp.add_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, add_zero, zero_add]
      at hc0
    norm_num at hc0

/-- Concrete non-difference-consistent family `badRel3` on `PairIdx 3` in `ℝ²` failing `def:dc`. -/
def badRel3 : PairIdx 3 → EuclideanSpace ℝ (Fin 2) :=
  fun p ↦ if p.hi = 2 ∧ p.lo = 0 then 0 else WithLp.toLp 2 ![1, 0]

/-- `badRel3` fails difference-consistency (`IsDiffConsistent`) and lies outside
`Set.range (relDiffMap 3 2)`. -/
theorem badRel3_not_isDiffConsistent :
    ¬ IsDiffConsistent badRel3 ∧ badRel3 ∉ Set.range (relDiffMap 3 2) := by
  have hnot : ¬ IsDiffConsistent badRel3 := fun hdc ↦ by
    have heq := hdc (PairIdx.adjOfNat 1 (by norm_num)) (PairIdx.adjOfNat 0 (by norm_num)) rfl
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have hL1 : badRel3 (PairIdx.adjOfNat 1 (by norm_num)) = WithLp.toLp 2 ![1, 0] := by
      simp [badRel3]
    have hL2 : badRel3 (PairIdx.adjOfNat 0 (by norm_num)) = WithLp.toLp 2 ![1, 0] := by
      simp [badRel3]
    have hcond : ((PairIdx.adjOfNat 1 (by norm_num : 2 < 3)).oplus
        (PairIdx.adjOfNat 0 (by norm_num : 1 < 3)) rfl).hi = 2 ∧
        ((PairIdx.adjOfNat 1 (by norm_num : 2 < 3)).oplus
        (PairIdx.adjOfNat 0 (by norm_num : 1 < 3)) rfl).lo = 0 := by decide
    have hR : badRel3 ((PairIdx.adjOfNat 1 (by norm_num)).oplus
        (PairIdx.adjOfNat 0 (by norm_num)) rfl) = 0 := by
      simp only [badRel3, hcond, and_self, ↓reduceIte]
    rw [PiLp.add_apply, hL1, hL2, hR] at hc
    simp only [Matrix.cons_val_zero, PiLp.zero_apply] at hc
    norm_num at hc
  exact ⟨hnot, fun hm ↦ hnot ((mem_range_relDiffMap_iff badRel3).mp hm)⟩

/-- Asymmetric off-diagonal coefficient matrix violating `a_{ij} = a_{ji}`. -/
def asymCoeff (N : ℕ) {Ω : Type*} (i j : Fin N) (_ : ℝ≥0) (_ : Ω) : ℝ :=
  if i < j then 1 else if j < i then 2 else 0

/-- Duplicated 2D Brownian motion across `Fin 3` particles (zero relative Brownian motion). -/
def dupParticleBM32 (_ : Fin 3) (t : ℝ≥0)
    (ω : (Fin 3 × Fin 2) → ℕ → C(unitInterval, ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  canonicalParticleBM 3 2 0 t ω

/-- **Intended-domain joint non-vacuity witness (`N = 3, d = 2`)**: exhibits a genuine nontrivial
probability space, filtration, nonzero coupled interacting 3-particle Langevin SDE in class `[3]`,
center-of-mass identity, forward class `[ℰ_3]` solution with nonzero deterministic initial center,
pathwise difference-consistency, backward class `[3]` reconstruction, inverse-law recovery, and
`N = 3, 4` linear-algebraic benchmarks simultaneously. -/
theorem witness_sde_joint_domain_nonvacuity :
    let Ω := (Fin 3 × Fin 2) → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 3 × Fin 2)
    let ℱ := witnessFiltration 3 2
    let W := canonicalParticleBM 3 2
    let Z := witnessParticleZ 3 2 witnessInit32
    let a := witnessCoeff 3 (Ω := Ω)
    Nontrivial Ω ∧
    (∀ i j : Fin 3, i ≠ j → ∀ ω, a i j 0 ω ≠ 0) ∧
    (∀ i j : Fin 3, i ≠ j → witnessInit32 i ≠ witnessInit32 j) ∧
    witnessCenter32 ≠ 0 ∧
    IsParticleLangevinSDE ℱ P Z a W ∧
    IsRelMotionLangevinSDE ℱ P (relMotionBM Z) (centerOfMassBM Z) (particleToRelCoeff a)
      (relMotionBM W) (centerOfMassBM W) ∧
    (IsRelMotionLangevinSDE ℱ P (relMotionBM Z)
      (fun t ω ↦ witnessCenter32 + centerOfMassBM W t ω) (particleToRelCoeff a) (relMotionBM W)
      (centerOfMassBM W) ∧
      centerOfMassBM Z ≡ᵐ[P] fun t ω ↦ witnessCenter32 + centerOfMassBM W t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, IsDiffConsistent (fun i ↦ relMotionBM Z i t ω)) ∧
    IsParticleLangevinSDE ℱ P (relToParticleProcess (relMotionBM Z) (centerOfMassBM Z))
      (relToParticleCoeff (particleToRelCoeff a))
      (relToParticleBM (relMotionBM W) (centerOfMassBM W)) ∧
    (relToParticleProcess (relMotionBM Z) (centerOfMassBM Z) = Z ∧
      (∀ i j : Fin 3, i ≠ j → relToParticleCoeff (particleToRelCoeff a) i j = a i j) ∧
      relToParticleBM (relMotionBM W) (centerOfMassBM W) = W) ∧
    (qMatrix 3 * mMatrix 3 = 1 ∧ diffCenterMatrix 3 * diffCenterInvMatrix 3 = 1) ∧
    invVec (fun k : Fin 2 ↦ relDiffMap 3 2 witnessInit32 (PairIdx.adj k)) witnessCenter32 =
      witnessInit32 ∧
    (4 < Fintype.card (PairIdx 4)) := by
  let Ω := (Fin 3 × Fin 2) → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 3 × Fin 2)
  let ℱ := witnessFiltration 3 2
  let W := canonicalParticleBM 3 2
  let Z := witnessParticleZ 3 2 witnessInit32
  let a := witnessCoeff 3 (Ω := Ω)
  have hN3 : (2 : ℕ) ≤ 3 := by norm_num
  have hS : IsParticleLangevinSDE ℱ P Z a W :=
    isParticleLangevinSDE_witnessParticleZ 3 2 witnessInit32 ℱ
  have hE := isRelMotionLangevinSDE_of_isParticleLangevinSDE hN3 hS
  have hz0 : ∀ᵐ ω ∂P, (3 : ℝ)⁻¹ • ∑ i : Fin 3, Z i 0 ω = witnessCenter32 :=
    Filter.Eventually.of_forall fun ω ↦ by
      simp only [Z, witnessParticleZ_zero, witnessCenter32]
  refine ⟨inferInstance, fun i j hij ω ↦ by simp [hij],
    witnessInit32_nondegenerate.1, witnessInit32_nondegenerate.2, hS, hE,
    isRelMotionLangevinSDE_const_of_isParticleLangevinSDE hN3 hS hz0,
    ae_isDiffConsistent_of_isRelMotionLangevinSDE hE,
    isParticleLangevinSDE_of_isRelMotionLangevinSDE hN3 hE,
    relToParticle_particleToRel_eq hN3 hS,
    ⟨qMatrix_mul_mMatrix 3, diffCenterMatrix_mul_diffCenterInvMatrix 3⟩, ?_,
    card_lt_card_pairIdx_of_four_le le_rfl⟩
  simpa only [relDiffMap_apply, PairIdx.adj_hi, PairIdx.adj_lo, witnessCenter32, Nat.cast_ofNat]
    using invVec_relDiff_mean (N := 3) (by norm_num : 1 ≤ 3) witnessInit32

/-- **Sharpness counterexamples (`N = 3, d = 2`)**:
(1) asymmetric `asymCoeff` violates `IsParticleLangevinSDE` and `relToParticleCoeff` symmetry;
(2) non-difference-consistent `badRel3` violates `IsRelMotionLangevinSDE` and
`Set.range relDiffMap`;
(3) duplicated particle Brownian motion `dupParticleBM32` violates both `IsParticleLangevinSDE`
and `IsRelMotionLangevinSDE`. -/
theorem witness_sharpness_counterexamples :
    let Ω := (Fin 3 × Fin 2) → ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := piGluedWienerMeasure (Fin 3 × Fin 2)
    let ℱ := witnessFiltration 3 2
    let W := canonicalParticleBM 3 2
    let Z := witnessParticleZ 3 2 witnessInit32
    ¬ IsParticleLangevinSDE ℱ P Z (asymCoeff 3) W ∧
    ¬ (∀ i j : Fin 3, i ≠ j →
      relToParticleCoeff (particleToRelCoeff (fun i j ↦ asymCoeff 3 (Ω := Ω) i j 0)) i j =
        asymCoeff 3 (Ω := Ω) i j 0) ∧
    (∀ ZSigma aRel, ¬ IsRelMotionLangevinSDE ℱ P (fun i _ _ ↦ badRel3 i) ZSigma aRel
      (relMotionBM W) (centerOfMassBM W)) ∧
    ¬ IsParticleLangevinSDE ℱ P Z (witnessCoeff 3) dupParticleBM32 ∧
    (∀ ZRel ZSigma aRel WSigma, ¬ IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel
      (relMotionBM dupParticleBM32) WSigma) := by
  let Ω := (Fin 3 × Fin 2) → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 3 × Fin 2)
  let ℱ := witnessFiltration 3 2
  let W := canonicalParticleBM 3 2
  let Z := witnessParticleZ 3 2 witnessInit32
  have h1 : ¬ IsParticleLangevinSDE ℱ P Z (asymCoeff 3) W := fun hS ↦ by
    have heq := congrFun (congrFun (hS.2.2.1 0 1 (by decide)) 0) default
    norm_num [asymCoeff] at heq
  have h2 : ¬ (∀ i j : Fin 3, i ≠ j →
      relToParticleCoeff (particleToRelCoeff (fun i j ↦ asymCoeff 3 (Ω := Ω) i j 0)) i j =
        asymCoeff 3 (Ω := Ω) i j 0) := by
    rw [relToParticleCoeff_particleToRelCoeff_iff]
    intro hsym
    have heq := congrFun (hsym 0 1 (by decide)) default
    norm_num [asymCoeff] at heq
  have h3 : ∀ ZSigma aRel, ¬ IsRelMotionLangevinSDE ℱ P (fun i _ _ ↦ badRel3 i) ZSigma aRel
      (relMotionBM W) (centerOfMassBM W) := fun ZSigma aRel hE ↦ by
    obtain ⟨_, hdc⟩ := (hE.2.2.1 : ∀ᵐ _ ∂P, IsDiffConsistent badRel3).exists
    exact badRel3_not_isDiffConsistent.1 hdc
  have h4 : ¬ IsParticleLangevinSDE ℱ P Z (witnessCoeff 3) dupParticleBM32 := fun hS ↦ by
    have hcov := hS.1.toIsIndepPreBrownian.covariance_eval_of_ne
      (i := ((0 : Fin 3), (0 : Fin 2))) (j := ((1 : Fin 3), (0 : Fin 2))) (by decide) 1 1
    have hbm := isIndepPreBrownian_piGluedWienerProcess (Fin 3 × Fin 2)
    have hcov1 := (hbm.coord (0, 0)).covariance_eval 1 1
    simp only [min_self, NNReal.coe_one, dupParticleBM32, canonicalParticleBM_apply]
      at hcov hcov1
    exact one_ne_zero (hcov1.symm.trans hcov)
  have h5 : ∀ ZRel ZSigma aRel WSigma, ¬ IsRelMotionLangevinSDE ℱ P ZRel ZSigma aRel
      (relMotionBM dupParticleBM32) WSigma := fun ZRel ZSigma aRel WSigma hE ↦ by
    have hBM0 := (hE.2.2.2.2.2.2.2.2.1 (PairIdx.adj 0)).toIsIndepPreBrownian.coord 0
    have hcov := hBM0.covariance_eval 1 1
    have hzero : (fun ω ↦ (relMotionBM dupParticleBM32 (PairIdx.adj 0) 1 ω).ofLp 0) = 0 := by
      ext ω; simp [relMotionBM_apply, dupParticleBM32]
    simp only [hzero, covariance_zero_left, min_self, NNReal.coe_one] at hcov
    exact zero_ne_one hcov
  exact ⟨h1, h2, h3, h4, h5⟩

end IntendedDomainWitnesses

end Papers.arxiv_2401_17243
