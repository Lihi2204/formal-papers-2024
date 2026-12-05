module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Fan, Xiaoliang Li, Shuoguo Zhang,
   Xiangyu Hu, Nikolaus A. Adams, "Analysis of the particle relaxation method for generating
   uniform particle distributions in smoothed particle hydrodynamics", arXiv:2403.00623,
   https://arxiv.org/abs/2403.00623. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Basic
public import PaperLib.NumericalAnalysis.Interpolation.RadialKernel.Wendland
public import Papers.arxiv_2403_00623.OptimizationFramework
public import Papers.arxiv_2403_00623.PlanarBravais

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Topology.Algebra.Order.Field

/-!
# Target Lattice Pattern Prediction and Bounded-Domain Asymptotic Invariance

This module formalizes Section 5 (`\label{eq:ep}`, Sections 5.1–5.2)
and Appendix B (`\label{validationpatt}`, Eq. (37)) of Fan, Li, Zhang, Hu, and Adams
(`arXiv:2403.00623v1`) under standard Lean axioms:

1. **Interior pattern error functional (`discreteVolumeSumError`, `periodicPatternError`)**:
   * Definition $E_P = \sum_{i=1}^N v_i^{-1} v_0 \tilde{v}$, equivalence with the
     double kernel interaction sum $\sum_{i, j} W(\|\mathbf{x}_i - \mathbf{x}_j\|) v_0 \tilde{v}$,
     and decomposition of `discreteTotalError` into $E_P - \mathcal{V} + E_{\mathrm{bdry}}$.
   * Reduction to $E_P = \mathcal{V} (\tilde{v} / v_c)$ when every
     particle has uniform characteristic volume $v_i = v_c$ and $v_0 = \mathcal{V} / N$.
   * Antitone equivalence $E_P(B_1) \le E_P(B_2) \iff v_c(B_2) \le v_c(B_1)$ for $\mathcal{V},
     \tilde{v} > 0$, proving that minimizing $E_P$ is equivalent to maximizing $v_c$, and
     showing that the infimum of $E_P$ across all five two-dimensional Bravais lattice families
     (`IsBravaisBasis`) is attained in the oblique/parallelogram family.
   * Exact radial norm formula $\|(m\mathbf{e}_1 + n\mathbf{e}_2)\| = \sqrt{m^2 k + n^2 / k}$
     for unit-area rectangular lattices, matching the parameterization in Eq. (37) of
     Appendix B.
2. **Bounded-domain boundary/interior partition and asymptotic limit**:
   * Partitioning $N = N_1 + N_2$ into near-boundary particles $S_b$ with $v_p \ge v_b > 0$ and
     interior particles $S_i = \mathrm{univ} \setminus S_b$ with $v_q = v_c$, establishing the
     non-negative interior lower bound $E_P \ge \tilde{v} v_0 N_2 / v_c$ and the two-sided
     sandwich inequality
     $\tilde{v} v_0 (-N_1 / v_b + N_2 / v_c) \le E_P \le \tilde{v} v_0 (N_1 / v_b + N_2 / v_c)$.
   * Convergence $E_P - \tilde{v} v_0 N_2 / v_c \to 0$ whenever $\tilde{v} v_0 N_1 / v_b \to 0$
     as $N \to \infty$, showing that the interior characteristic volume $v_c$ governs pattern
     selection in bounded domains as well.
3. **Effective particle spacing and 2D Wendland scale invariance**:
   * Effective spacing $dp = \sqrt{\mathcal{V}/N} = \sqrt{v_0}$ (`effectiveParticleSpacing`) and
     exact scale homogeneity $v_c(s \cdot B; s h) / s^2 = v_c(B; h)$ for the 2D quintic Wendland
     kernel `RadialBasis.wendlandSphProfile 2`, proving that $h / dp$ in a bounded domain
     reproduces the exact unit-area characteristic volume ranking at $h / \Delta x$.

## Main declarations

* `discreteVolumeSumError`, `discreteVolumeSumError_def`, `discreteVolumeSumError_eq_sum_kernel`,
  `discreteTotalError_eq_discreteVolumeSumError_sub_add`: interior pattern error functional.
* `periodicPatternError`, `periodicPatternError_def`, `periodicPatternError_eq_of_uniform_volume`,
  `periodicPatternError_le_iff_characteristicVolume_ge`, `IsBravaisBasis`,
  `characteristicVolume_le_optimalParallelogramCharVol`, `sInf_parallelogramPatternError_eq`,
  `periodicPatternError_parallelogram_le_all`, `norm_rectangularLatticeBasis_point`: periodic
  pattern error and Bravais lattice minimization.
* `boundedPatternError_ge_interior`, `boundedPatternError_sandwich`,
  `tendsto_boundedPatternError_sub_interior`, `tendsto_boundedPatternError_of_tendsto_interior`:
  bounded-domain boundary/interior error bounds and asymptotic limit.
* `effectiveParticleSpacing`, `effectiveParticleSpacing_def`, `effectiveParticleSpacing_pos`,
  `effectiveParticleSpacing_sq`, `scaledBasis`, `wendland2D_latticeKernelSum_scale`,
  `wendland2D_characteristicVolume_scale`, `wendland2D_characteristicVolume_div_avgParticleVolume`:
  effective spacing and 2D Wendland scale invariance.

## Source correspondence

`ex_article.tex` (`arXiv:2403.00623v1`, Section 5 & Appendix B):
* Section 5.1:
  `discreteVolumeSumError`, `discreteVolumeSumError_eq_sum_kernel`, `periodicPatternError`,
  `periodicPatternError_eq_of_uniform_volume`,
  `periodicPatternError_le_iff_characteristicVolume_ge`, `IsBravaisBasis`,
  `periodicPatternError_parallelogram_le_all`.
* Section 5.2 (Eqs. (32)–(34), lines 463–501): `boundedPatternError_ge_interior`,
  `boundedPatternError_sandwich`, `tendsto_boundedPatternError_sub_interior`,
  `tendsto_boundedPatternError_of_tendsto_interior`, `effectiveParticleSpacing`,
  `effectiveParticleSpacing_sq`, `scaledBasis`, `wendland2D_latticeKernelSum_scale`,
  `wendland2D_characteristicVolume_scale`, `wendland2D_characteristicVolume_div_avgParticleVolume`.
* Appendix B (`\label{validationpatt}`, Eq. (37)): `norm_rectangularLatticeBasis_point`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open PaperLib
open scoped Topology

namespace Papers.arxiv_2403_00623

/-! ### 1. Interior pattern error functional and periodic Bravais lattice selection -/

/-- Interior pattern error functional $E_P = \sum_{i=1}^N v_i^{-1} v_0 \tilde{v}$ from
Eq. (28) of `arXiv:2403.00623v1`. -/
@[expose] noncomputable def discreteVolumeSumError {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde : ℝ) : ℝ :=
  ∑ i : Fin N, (particleVolume W x i)⁻¹ * v₀ * vtilde

/-- Definitional unfolding of `discreteVolumeSumError`. -/
theorem discreteVolumeSumError_def {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde : ℝ) :
    discreteVolumeSumError W x v₀ vtilde =
      ∑ i : Fin N, (particleVolume W x i)⁻¹ * v₀ * vtilde :=
  rfl

/-- Expansion of `discreteVolumeSumError` as the double kernel interaction sum
$\sum_{i=1}^N \sum_{j=1}^N W(\|\mathbf{x}_i - \mathbf{x}_j\|) v_0 \tilde{v}$. -/
theorem discreteVolumeSumError_eq_sum_kernel {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde : ℝ) :
    discreteVolumeSumError W x v₀ vtilde =
      ∑ i : Fin N, ∑ j : Fin N, W ‖x i - x j‖ * v₀ * vtilde := by
  simp only [discreteVolumeSumError, particleVolume_def, inv_inv, Finset.sum_mul]

/-- Decomposition of the discrete total error `discreteTotalError` into the interior pattern
error $E_P$, minus $\mathcal{V}$, plus the boundary quadrature term. -/
theorem discreteTotalError_eq_discreteVolumeSumError_sub_add {d N : ℕ} (h : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (v₀ vtilde V : ℝ) :
    discreteTotalError h W φ x v₀ vtilde V =
      discreteVolumeSumError W x v₀ vtilde - V + boundaryErrorTerm h W φ x vtilde := by
  change (∑ i : Fin N, ∑ j : Fin N, W ‖x i - x j‖ * v₀ * vtilde) - V +
    boundaryErrorTerm h W φ x vtilde = _
  rw [discreteVolumeSumError_eq_sum_kernel]

/-- Periodic interior pattern error $E_P = \mathcal{V} (\tilde{v} / v_c)$ for a planar Bravais
lattice basis $B$ from Eq. (29) of `arXiv:2403.00623v1`. -/
@[expose] noncomputable def periodicPatternError (W : ℝ → ℝ) (h V vtilde : ℝ)
    (B : PlanarLatticeBasis) : ℝ :=
  V * (vtilde / characteristicVolume W h B)

/-- Definitional unfolding of `periodicPatternError`. -/
theorem periodicPatternError_def (W : ℝ → ℝ) (h V vtilde : ℝ) (B : PlanarLatticeBasis) :
    periodicPatternError W h V vtilde B = V * (vtilde / characteristicVolume W h B) :=
  rfl

/-- When all $N \ge 1$ particles have constant local volume $v_i = v_c(B)$ and
$v_0 = \mathcal{V} / N$, `discreteVolumeSumError` coincides with `periodicPatternError`. -/
theorem periodicPatternError_eq_of_uniform_volume {d N : ℕ} [NeZero N] (W : ℝ → ℝ) (h V vtilde : ℝ)
    (B : PlanarLatticeBasis) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hunif : ∀ i : Fin N, particleVolume W x i = characteristicVolume W h B) :
    discreteVolumeSumError W x (avgParticleVolume V N) vtilde =
      periodicPatternError W h V vtilde B := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [discreteVolumeSumError, hunif, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, avgParticleVolume_def, periodicPatternError, div_eq_mul_inv]
  field_simp [hN]

/-- For $\mathcal{V} > 0$, $\tilde{v} > 0$, and any radial mollifier $W$, minimizing
`periodicPatternError` is equivalent to maximizing `characteristicVolume`. -/
theorem periodicPatternError_le_iff_characteristicVolume_ge {d : ℕ} {h V vtilde : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (hV : 0 < V) (hvtilde : 0 < vtilde)
    (B₁ B₂ : PlanarLatticeBasis) :
    periodicPatternError W h V vtilde B₁ ≤ periodicPatternError W h V vtilde B₂ ↔
      characteristicVolume W h B₂ ≤ characteristicVolume W h B₁ := by
  have hv₁ : 0 < characteristicVolume W h B₁ := characteristicVolume_pos (d := d) B₁
  have hv₂ : 0 < characteristicVolume W h B₂ := characteristicVolume_pos (d := d) B₂
  simp only [periodicPatternError, mul_le_mul_iff_right₀ hV, div_le_div_iff₀ hv₁ hv₂,
    mul_le_mul_iff_right₀ hvtilde]

/-- Predicate characterizing bases belonging to one of the five unit-area two-dimensional Bravais
lattice families (square, hexagonal, rectangular, centered rectangular / diamond, or oblique /
parallelogram) from Table 1. -/
@[expose] def IsBravaisBasis (B : PlanarLatticeBasis) : Prop :=
  B = squareLatticeBasis ∨
    B = hexagonalLatticeBasis ∨
    (∃ (k : ℝ) (hk : 0 < k), B = rectangularLatticeBasis k hk) ∨
    (∃ (k : ℝ) (hk : 0 < k), B = diamondLatticeBasis k hk) ∨
    (∃ (k : ℝ) (hk : 0 < k) (r : ℝ), B = parallelogramLatticeBasis k hk r)

private lemma bddAbove_parallelogramCharVol_local {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] :
    BddAbove {v : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      v = characteristicVolume W h (parallelogramLatticeBasis k hk r)} := by
  refine ⟨(W 0)⁻¹, ?_⟩
  rintro v ⟨k, hk, r, rfl⟩
  exact characteristicVolume_le_one_div (d := d) _

private lemma squareCharVol_mem_parallelogramSet {W : ℝ → ℝ} {h : ℝ} :
    squareCharVol W h ∈ {v : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      v = characteristicVolume W h (parallelogramLatticeBasis k hk r)} := by
  refine ⟨1, zero_lt_one, 0, ?_⟩
  rw [parallelogramLatticeBasis_zero_slant zero_lt_one, rectangularLatticeBasis_one]
  rfl

/-- Every unit-area 2D Bravais lattice basis has characteristic volume bounded above by the
supremum `optimalParallelogramCharVol` over the oblique/parallelogram family. -/
theorem characteristicVolume_le_optimalParallelogramCharVol {d : ℕ} {h : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] {B : PlanarLatticeBasis} (hB : IsBravaisBasis B) :
    characteristicVolume W h B ≤ optimalParallelogramCharVol W h := by
  rcases hB with rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨k, hk, r, rfl⟩
  · exact (squareCharVol_le_optimalRectangularCharVol (d := d)).trans
      (optimalRectangularCharVol_le_optimalParallelogramCharVol (d := d))
  · exact (hexagonalCharVol_le_optimalDiamondCharVol (d := d)).trans
      (optimalDiamondCharVol_le_optimalParallelogramCharVol (d := d))
  · have hbdd : BddAbove {v : ℝ | ∃ (k' : ℝ) (hk' : 0 < k'),
        v = characteristicVolume W h (rectangularLatticeBasis k' hk')} := by
      refine ⟨(W 0)⁻¹, ?_⟩
      rintro v ⟨k', hk', rfl⟩
      exact characteristicVolume_le_one_div (d := d) _
    exact (le_csSup hbdd ⟨k, hk, rfl⟩).trans
      (optimalRectangularCharVol_le_optimalParallelogramCharVol (d := d))
  · have hbdd : BddAbove {v : ℝ | ∃ (k' : ℝ) (hk' : 0 < k'),
        v = characteristicVolume W h (diamondLatticeBasis k' hk')} := by
      refine ⟨(W 0)⁻¹, ?_⟩
      rintro v ⟨k', hk', rfl⟩
      exact characteristicVolume_le_one_div (d := d) _
    exact (le_csSup hbdd ⟨k, hk, rfl⟩).trans
      (optimalDiamondCharVol_le_optimalParallelogramCharVol (d := d))
  · exact le_csSup (bddAbove_parallelogramCharVol_local (d := d)) ⟨k, hk, r, rfl⟩

/-- Exact formula for the infimum of `periodicPatternError` over the oblique/parallelogram
Bravais lattice family in terms of `optimalParallelogramCharVol`. -/
theorem sInf_parallelogramPatternError_eq {d : ℕ} {h V vtilde : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (hV : 0 < V) (hvtilde : 0 < vtilde) :
    sInf {e : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      e = periodicPatternError W h V vtilde (parallelogramLatticeBasis k hk r)} =
      V * (vtilde / optimalParallelogramCharVol W h) := by
  have hsq_pos : 0 < squareCharVol W h := characteristicVolume_pos (d := d) squareLatticeBasis
  have hopt_ge : squareCharVol W h ≤ optimalParallelogramCharVol W h :=
    le_csSup (bddAbove_parallelogramCharVol_local (d := d)) squareCharVol_mem_parallelogramSet
  have hopt_pos : 0 < optimalParallelogramCharVol W h := lt_of_lt_of_le hsq_pos hopt_ge
  have hbdd : BddBelow {e : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      e = periodicPatternError W h V vtilde (parallelogramLatticeBasis k hk r)} := by
    refine ⟨0, ?_⟩
    rintro e ⟨k, hk, r, rfl⟩
    have hv_pos : 0 < characteristicVolume W h (parallelogramLatticeBasis k hk r) :=
      characteristicVolume_pos (d := d) _
    rw [periodicPatternError]
    positivity
  have hne : {e : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      e = periodicPatternError W h V vtilde (parallelogramLatticeBasis k hk r)}.Nonempty :=
    ⟨periodicPatternError W h V vtilde squareLatticeBasis, 1, zero_lt_one, 0, by
      rw [parallelogramLatticeBasis_zero_slant zero_lt_one, rectangularLatticeBasis_one]⟩
  have hne_v : {v : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      v = characteristicVolume W h (parallelogramLatticeBasis k hk r)}.Nonempty :=
    ⟨squareCharVol W h, squareCharVol_mem_parallelogramSet⟩
  refine le_antisymm ?_ ?_
  · rcases le_or_gt (sInf {e : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
        e = periodicPatternError W h V vtilde (parallelogramLatticeBasis k hk r)}) 0 with
      hinf_le | hinf_pos
    · exact hinf_le.trans (by positivity)
    · have hsup_le : optimalParallelogramCharVol W h ≤ V * vtilde /
          sInf {e : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
            e = periodicPatternError W h V vtilde (parallelogramLatticeBasis k hk r)} := by
        refine csSup_le hne_v ?_
        rintro v ⟨k, hk, r, rfl⟩
        have hv_pos : 0 < characteristicVolume W h (parallelogramLatticeBasis k hk r) :=
          characteristicVolume_pos (d := d) _
        have hmem : periodicPatternError W h V vtilde (parallelogramLatticeBasis k hk r) ∈
            {e : ℝ | ∃ (k' : ℝ) (hk' : 0 < k') (r' : ℝ),
              e = periodicPatternError W h V vtilde (parallelogramLatticeBasis k' hk' r')} :=
          ⟨k, hk, r, rfl⟩
        have hle := csInf_le hbdd hmem
        rw [periodicPatternError, ← mul_div_assoc] at hle
        exact (le_div_iff₀ hinf_pos).mpr
          (by rw [mul_comm]; exact (le_div_iff₀ hv_pos).mp hle)
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hopt_pos).mpr
        (by rw [mul_comm]; exact (le_div_iff₀ hinf_pos).mp hsup_le)
  · refine le_csInf hne ?_
    rintro e ⟨k, hk, r, rfl⟩
    have hv_pos : 0 < characteristicVolume W h (parallelogramLatticeBasis k hk r) :=
      characteristicVolume_pos (d := d) _
    have hv_le : characteristicVolume W h (parallelogramLatticeBasis k hk r) ≤
        optimalParallelogramCharVol W h :=
      le_csSup (bddAbove_parallelogramCharVol_local (d := d)) ⟨k, hk, r, rfl⟩
    simp only [periodicPatternError, mul_le_mul_iff_right₀ hV,
      div_le_div_iff₀ hopt_pos hv_pos, mul_le_mul_iff_right₀ hvtilde]
    exact hv_le

/-- Across all five unit-area two-dimensional Bravais lattice families, the infimum of
`periodicPatternError` is attained in the oblique/parallelogram family. -/
theorem periodicPatternError_parallelogram_le_all {d : ℕ} {h V vtilde : ℝ} {W : ℝ → ℝ}
    [RadialBasis.IsRadialMollifier d h W] (hV : 0 < V) (hvtilde : 0 < vtilde)
    {B : PlanarLatticeBasis} (hB : IsBravaisBasis B) :
    sInf {e : ℝ | ∃ (k : ℝ) (hk : 0 < k) (r : ℝ),
      e = periodicPatternError W h V vtilde (parallelogramLatticeBasis k hk r)} ≤
      periodicPatternError W h V vtilde B := by
  rw [sInf_parallelogramPatternError_eq (d := d) hV hvtilde]
  have hsq_pos : 0 < squareCharVol W h := characteristicVolume_pos (d := d) squareLatticeBasis
  have hopt_pos : 0 < optimalParallelogramCharVol W h :=
    lt_of_lt_of_le hsq_pos (le_csSup (bddAbove_parallelogramCharVol_local (d := d))
      squareCharVol_mem_parallelogramSet)
  have hv_pos : 0 < characteristicVolume W h B := characteristicVolume_pos (d := d) B
  simp only [periodicPatternError, mul_le_mul_iff_right₀ hV,
    div_le_div_iff₀ hopt_pos hv_pos, mul_le_mul_iff_right₀ hvtilde]
  exact characteristicVolume_le_optimalParallelogramCharVol (d := d) hB

/-- Explicit radial distance formula
$\|m\mathbf{e}_1 + n\mathbf{e}_2\| = \sqrt{m^2 k + n^2 / k}$ for the unit-area rectangular
lattice basis `rectangularLatticeBasis k hk`, matching Eq. (37) of Appendix B. -/
theorem norm_rectangularLatticeBasis_point {k : ℝ} (hk : 0 < k) (m n : ℤ) :
    ‖(rectangularLatticeBasis k hk).point m n‖ =
      Real.sqrt ((m : ℝ) ^ 2 * k + (n : ℝ) ^ 2 / k) := by
  have hsk : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have hsk_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  have hvec : (rectangularLatticeBasis k hk).point m n =
      mkVec2 ((m : ℝ) * Real.sqrt k) ((n : ℝ) * (Real.sqrt k)⁻¹) := by
    change (m : ℝ) • mkVec2 (Real.sqrt k) 0 + (n : ℝ) • mkVec2 0 (Real.sqrt k)⁻¹ = _
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        mkVec2_zero, mkVec2_one, mul_zero, add_zero, zero_add]
  have hsq : ‖(rectangularLatticeBasis k hk).point m n‖ ^ 2 =
      (m : ℝ) ^ 2 * k + (n : ℝ) ^ 2 / k := by
    rw [hvec, norm_sq_mkVec2]
    calc
      ((m : ℝ) * Real.sqrt k) ^ 2 + ((n : ℝ) * (Real.sqrt k)⁻¹) ^ 2
        = (m : ℝ) ^ 2 * (Real.sqrt k ^ 2) + (n : ℝ) ^ 2 / (Real.sqrt k ^ 2) := by
            field_simp [hsk_ne]
      _ = (m : ℝ) ^ 2 * k + (n : ℝ) ^ 2 / k := by rw [hsk]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-! ### 2. Bounded-domain boundary/interior decomposition and asymptotic limit -/

private lemma sum_interior_volume_inv_eq {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde vc : ℝ)
    (S_i : Finset (Fin N)) (hint : ∀ q ∈ S_i, particleVolume W x q = vc) :
    (∑ q ∈ S_i, (particleVolume W x q)⁻¹ * v₀ * vtilde) =
      vtilde * v₀ * ((S_i.card : ℝ) * (1 / vc)) := by
  have hcongr : (∑ q ∈ S_i, (particleVolume W x q)⁻¹ * v₀ * vtilde) =
      ∑ _q ∈ S_i, vc⁻¹ * v₀ * vtilde :=
    Finset.sum_congr rfl fun q hq ↦ by rw [hint q hq]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, one_div]
  ring

private lemma sum_boundary_volume_inv_bounds {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {v₀ vtilde vb : ℝ}
    (hv₀ : 0 ≤ v₀) (hvtilde : 0 ≤ vtilde) (hvb : 0 < vb)
    (S_b : Finset (Fin N)) (hbdry : ∀ p ∈ S_b, vb ≤ particleVolume W x p) :
    0 ≤ (∑ p ∈ S_b, (particleVolume W x p)⁻¹ * v₀ * vtilde) ∧
      (∑ p ∈ S_b, (particleVolume W x p)⁻¹ * v₀ * vtilde) ≤
        vtilde * v₀ * ((S_b.card : ℝ) * (1 / vb)) := by
  have hprod_nn : 0 ≤ v₀ * vtilde := mul_nonneg hv₀ hvtilde
  refine ⟨?_, ?_⟩
  · refine Finset.sum_nonneg fun p hp ↦ ?_
    have hp_pos : 0 < particleVolume W x p := lt_of_lt_of_le hvb (hbdry p hp)
    rw [mul_assoc]
    exact mul_nonneg (inv_nonneg.mpr hp_pos.le) hprod_nn
  · calc
      ∑ p ∈ S_b, (particleVolume W x p)⁻¹ * v₀ * vtilde
        ≤ ∑ _p ∈ S_b, vb⁻¹ * v₀ * vtilde := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hvb (hbdry p hp)) hprod_nn
      _ = vtilde * v₀ * ((S_b.card : ℝ) * (1 / vb)) := by
          rw [Finset.sum_const, nsmul_eq_mul, one_div]
          ring

/-- Non-negative interior lower bound
$\tilde{v} v_0 N_2 / v_c \le E_P$ for a bounded domain partitioned into near-boundary particles
$S_b$ and interior particles $S_i = \mathrm{univ} \setminus S_b$ with uniform interior volume
$v_c$. -/
theorem boundedPatternError_ge_interior {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {v₀ vtilde vb : ℝ} (vc : ℝ)
    (hv₀ : 0 ≤ v₀) (hvtilde : 0 ≤ vtilde) (hvb : 0 < vb)
    (S_b : Finset (Fin N)) (hbdry : ∀ p ∈ S_b, vb ≤ particleVolume W x p)
    (hint : ∀ q ∈ Finset.univ \ S_b, particleVolume W x q = vc) :
    vtilde * v₀ * (((Finset.univ \ S_b).card : ℝ) * (1 / vc)) ≤
      discreteVolumeSumError W x v₀ vtilde := by
  have hsplit := Finset.sum_sdiff (Finset.subset_univ S_b)
    (f := fun i : Fin N ↦ (particleVolume W x i)⁻¹ * v₀ * vtilde)
  have hb := (sum_boundary_volume_inv_bounds W x hv₀ hvtilde hvb S_b hbdry).1
  have hi := sum_interior_volume_inv_eq W x v₀ vtilde vc (Finset.univ \ S_b) hint
  rw [discreteVolumeSumError, ← hsplit, hi]
  linarith

/-- Two-sided bounded-domain sandwich inequality (Eq. (33), line 485 of `arXiv:2403.00623v1`):
$\tilde{v} v_0 (-N_1 / v_b + N_2 / v_c) \le E_P \le \tilde{v} v_0 (N_1 / v_b + N_2 / v_c)$. -/
theorem boundedPatternError_sandwich {d N : ℕ} (W : ℝ → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {v₀ vtilde vb : ℝ} (vc : ℝ)
    (hv₀ : 0 ≤ v₀) (hvtilde : 0 ≤ vtilde) (hvb : 0 < vb)
    (S_b : Finset (Fin N)) (hbdry : ∀ p ∈ S_b, vb ≤ particleVolume W x p)
    (hint : ∀ q ∈ Finset.univ \ S_b, particleVolume W x q = vc) :
    vtilde * v₀ * (-(S_b.card : ℝ) * (1 / vb) +
        ((Finset.univ \ S_b).card : ℝ) * (1 / vc)) ≤
      discreteVolumeSumError W x v₀ vtilde ∧
    discreteVolumeSumError W x v₀ vtilde ≤
      vtilde * v₀ * ((S_b.card : ℝ) * (1 / vb) +
        ((Finset.univ \ S_b).card : ℝ) * (1 / vc)) := by
  have hsplit := Finset.sum_sdiff (Finset.subset_univ S_b)
    (f := fun i : Fin N ↦ (particleVolume W x i)⁻¹ * v₀ * vtilde)
  have hb := sum_boundary_volume_inv_bounds W x hv₀ hvtilde hvb S_b hbdry
  have hi := sum_interior_volume_inv_eq W x v₀ vtilde vc (Finset.univ \ S_b) hint
  have hterm_nn : 0 ≤ vtilde * v₀ * ((S_b.card : ℝ) * (1 / vb)) :=
    mul_nonneg (mul_nonneg hvtilde hv₀)
      (mul_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hvb.le))
  rw [discreteVolumeSumError, ← hsplit, hi]
  refine ⟨?_, ?_⟩
  · have hleft : vtilde * v₀ * (-(S_b.card : ℝ) * (1 / vb) +
        ((Finset.univ \ S_b).card : ℝ) * (1 / vc)) =
        -(vtilde * v₀ * ((S_b.card : ℝ) * (1 / vb))) +
          vtilde * v₀ * (((Finset.univ \ S_b).card : ℝ) * (1 / vc)) := by ring
    linarith
  · have hright : vtilde * v₀ * ((S_b.card : ℝ) * (1 / vb) +
        ((Finset.univ \ S_b).card : ℝ) * (1 / vc)) =
        vtilde * v₀ * ((S_b.card : ℝ) * (1 / vb)) +
          vtilde * v₀ * (((Finset.univ \ S_b).card : ℝ) * (1 / vc)) := by ring
    linarith

/-- Asymptotic vanishing of the boundary discrepancy $E_P - \tilde{v} v_0 N_2 / v_c \to 0$ as
$N \to \infty$ whenever $\tilde{v} v_0 N_1 / v_b \to 0$ (Eq. (34), lines 487–491). -/
theorem tendsto_boundedPatternError_sub_interior {d : ℕ} (W : ℝ → ℝ)
    (x : ∀ N : ℕ, Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde vb : ℕ → ℝ) (vc : ℝ)
    (hv₀ : ∀ N, 0 ≤ v₀ N) (hvtilde : ∀ N, 0 ≤ vtilde N) (hvb : ∀ N, 0 < vb N)
    (S_b : ∀ N : ℕ, Finset (Fin N))
    (hbdry : ∀ N, ∀ p ∈ S_b N, vb N ≤ particleVolume W (x N) p)
    (hint : ∀ N, ∀ q ∈ Finset.univ \ S_b N, particleVolume W (x N) q = vc)
    (hlim : Tendsto (fun N : ℕ ↦ vtilde N * v₀ N * ((S_b N).card : ℝ) / vb N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
        discreteVolumeSumError W (x N) (v₀ N) (vtilde N) -
          vtilde N * v₀ N * (((Finset.univ \ S_b N).card : ℝ) * (1 / vc)))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim.neg) hlim
    (fun N ↦ ?_) (fun N ↦ ?_)
  · have hs := (boundedPatternError_sandwich W (x N) vc (hv₀ N) (hvtilde N) (hvb N)
      (S_b N) (hbdry N) (hint N)).1
    have hmul : vtilde N * v₀ N * ((S_b N).card : ℝ) / vb N =
        vtilde N * v₀ N * ((S_b N).card : ℝ) * (1 / vb N) := by ring
    linarith
  · have hs := (boundedPatternError_sandwich W (x N) vc (hv₀ N) (hvtilde N) (hvb N)
      (S_b N) (hbdry N) (hint N)).2
    have hmul : vtilde N * v₀ N * ((S_b N).card : ℝ) / vb N =
        vtilde N * v₀ N * ((S_b N).card : ℝ) * (1 / vb N) := by ring
    linarith

/-- Consequently, when the interior contribution $\tilde{v} v_0 N_2 / v_c$ converges to $L$,
the bounded-domain pattern error $E_P$ converges to the same limit $L$. -/
theorem tendsto_boundedPatternError_of_tendsto_interior {d : ℕ} (W : ℝ → ℝ)
    (x : ∀ N : ℕ, Fin N → EuclideanSpace ℝ (Fin d)) (v₀ vtilde vb : ℕ → ℝ) (vc L : ℝ)
    (hv₀ : ∀ N, 0 ≤ v₀ N) (hvtilde : ∀ N, 0 ≤ vtilde N) (hvb : ∀ N, 0 < vb N)
    (S_b : ∀ N : ℕ, Finset (Fin N))
    (hbdry : ∀ N, ∀ p ∈ S_b N, vb N ≤ particleVolume W (x N) p)
    (hint : ∀ N, ∀ q ∈ Finset.univ \ S_b N, particleVolume W (x N) q = vc)
    (hlim_bdry : Tendsto (fun N : ℕ ↦ vtilde N * v₀ N * ((S_b N).card : ℝ) / vb N) atTop (𝓝 0))
    (hlim_int : Tendsto (fun N : ℕ ↦
        vtilde N * v₀ N * (((Finset.univ \ S_b N).card : ℝ) * (1 / vc)))
      atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ discreteVolumeSumError W (x N) (v₀ N) (vtilde N)) atTop (𝓝 L) := by
  have hdiff := tendsto_boundedPatternError_sub_interior W x v₀ vtilde vb vc
    hv₀ hvtilde hvb S_b hbdry hint hlim_bdry
  simpa using hdiff.add hlim_int

/-! ### 3. Effective particle spacing and 2D Wendland scale invariance -/

/-- Effective particle spacing $dp = \sqrt{\mathcal{V} / N} = \sqrt{v_0}$ in a bounded domain of
volume $\mathcal{V}$ with $N$ particles (line 496 of `arXiv:2403.00623v1`). -/
@[expose] noncomputable def effectiveParticleSpacing (V : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (avgParticleVolume V N)

/-- Definitional unfolding of `effectiveParticleSpacing`. -/
theorem effectiveParticleSpacing_def (V : ℝ) (N : ℕ) :
    effectiveParticleSpacing V N = Real.sqrt (avgParticleVolume V N) :=
  rfl

/-- Strict positivity of `effectiveParticleSpacing V N` for $\mathcal{V} > 0$ and $N \ge 1$. -/
theorem effectiveParticleSpacing_pos {V : ℝ} {N : ℕ} [NeZero N] (hV : 0 < V) :
    0 < effectiveParticleSpacing V N := by
  rw [effectiveParticleSpacing, avgParticleVolume_def]
  exact Real.sqrt_pos.mpr (div_pos hV (Nat.cast_pos.mpr (NeZero.pos N)))

/-- Identity $dp^2 = v_0 = \mathcal{V} / N$ for $\mathcal{V} \ge 0$. -/
theorem effectiveParticleSpacing_sq {V : ℝ} (hV : 0 ≤ V) (N : ℕ) :
    effectiveParticleSpacing V N ^ 2 = avgParticleVolume V N := by
  rw [effectiveParticleSpacing, avgParticleVolume_def]
  exact Real.sq_sqrt (div_nonneg hV (Nat.cast_nonneg N))

/-- Homothetic rescaling $s \cdot B = (s\mathbf{e}_1, s\mathbf{e}_2)$ of a planar Bravais lattice
basis by a positive scale factor $s > 0$. -/
@[expose] noncomputable def scaledBasis (s : ℝ) (hs : 0 < s)
    (B : PlanarLatticeBasis) : PlanarLatticeBasis where
  e₁ := s • B.e₁
  e₂ := s • B.e₂
  det_ne_zero := by
    have hdet : (s • B.e₁) 0 * (s • B.e₂) 1 - (s • B.e₁) 1 * (s • B.e₂) 0 =
        s ^ 2 * (B.e₁ 0 * B.e₂ 1 - B.e₁ 1 * B.e₂ 0) := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero 2 hs.ne') B.det_ne_zero

@[simp]
theorem scaledBasis_point {s : ℝ} (hs : 0 < s) (B : PlanarLatticeBasis) (m n : ℤ) :
    (scaledBasis s hs B).point m n = s • B.point m n := by
  change (m : ℝ) • (s • B.e₁) + (n : ℝ) • (s • B.e₂) = s • ((m : ℝ) • B.e₁ + (n : ℝ) • B.e₂)
  simp only [smul_add, smul_smul, mul_comm]

theorem scaledBasis_unitCellArea {s : ℝ} (hs : 0 < s) (B : PlanarLatticeBasis) :
    (scaledBasis s hs B).unitCellArea = s ^ 2 * B.unitCellArea := by
  have hdet : (s • B.e₁) 0 * (s • B.e₂) 1 - (s • B.e₁) 1 * (s • B.e₂) 0 =
      s ^ 2 * (B.e₁ 0 * B.e₂ 1 - B.e₁ 1 * B.e₂ 0) := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  change |(s • B.e₁) 0 * (s • B.e₂) 1 - (s • B.e₁) 1 * (s • B.e₂) 0| =
    s ^ 2 * |B.e₁ 0 * B.e₂ 1 - B.e₁ 1 * B.e₂ 0|
  rw [hdet, abs_mul, abs_pow, abs_of_pos hs]

/-- Scale homogeneity of the 2D quintic Wendland lattice kernel sum under simultaneous rescaling
of the lattice basis $B \mapsto s \cdot B$ and cutoff radius $h \mapsto s h$ ($s > 0$). -/
theorem wendland2D_latticeKernelSum_scale {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (B : PlanarLatticeBasis) :
    latticeKernelSum (RadialBasis.wendlandSphProfile 2 (s * h)) (s * h) (scaledBasis s hs B) =
      s⁻¹ ^ 2 * latticeKernelSum (RadialBasis.wendlandSphProfile 2 h) h B := by
  have hmoll₁ := RadialBasis.isRadialMollifier_wendlandSphProfile 2 (mul_pos hs hh)
  have hmoll₂ := RadialBasis.isRadialMollifier_wendlandSphProfile 2 hh
  let M := max ((scaledBasis s hs B).cutoffBound (s * h)) (B.cutoffBound h)
  have h1 := @latticeKernelSum_eq_sum_of_cutoff 2 (s * h)
    (RadialBasis.wendlandSphProfile 2 (s * h)) hmoll₁ (scaledBasis s hs B)
    (PlanarLatticeBasis.cutoffBox M)
    (Finset.product_subset_product
      (Finset.Icc_subset_Icc (by omega) (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega)))
  have h2 := @latticeKernelSum_eq_sum_of_cutoff 2 h
    (RadialBasis.wendlandSphProfile 2 h) hmoll₂ B
    (PlanarLatticeBasis.cutoffBox M)
    (Finset.product_subset_product
      (Finset.Icc_subset_Icc (by omega) (by omega))
      (Finset.Icc_subset_Icc (by omega) (by omega)))
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [scaledBasis_point, norm_smul, Real.norm_of_nonneg hs.le,
    RadialBasis.wendlandSphProfile_mul_scale 2 hs hh ‖B.point p.1 p.2‖]

/-- Dimensionless characteristic volume invariance
$v_c(s \cdot B; s h) / s^2 = v_c(B; h)$ for the 2D quintic Wendland kernel (`line 499` of
`arXiv:2403.00623v1`), showing that $h / dp$ in a bounded domain reproduces the exact unit-area
pattern ranking at $h / \Delta x$. -/
theorem wendland2D_characteristicVolume_scale {s h : ℝ} (hs : 0 < s) (hh : 0 < h)
    (B : PlanarLatticeBasis) :
    characteristicVolume (RadialBasis.wendlandSphProfile 2 (s * h)) (s * h)
        (scaledBasis s hs B) / s ^ 2 =
      characteristicVolume (RadialBasis.wendlandSphProfile 2 h) h B := by
  have hs_ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  change (latticeKernelSum (RadialBasis.wendlandSphProfile 2 (s * h)) (s * h)
    (scaledBasis s hs B))⁻¹ / s ^ 2 = (latticeKernelSum (RadialBasis.wendlandSphProfile 2 h) h B)⁻¹
  rw [wendland2D_latticeKernelSum_scale hs hh B, mul_inv, inv_pow, inv_inv,
    mul_div_cancel_left₀ _ hs_ne]

/-- Specialization to $s = dp = \sqrt{\mathcal{V} / N}$: the ratio $v_c(dp \cdot B; h) / v_0$
equals the unit-area characteristic volume $v_c(B; h / dp)$ at dimensionless cutoff ratio
$h / dp$. -/
theorem wendland2D_characteristicVolume_div_avgParticleVolume {V h : ℝ} {N : ℕ} [NeZero N]
    (hV : 0 < V) (hh : 0 < h) (B : PlanarLatticeBasis) :
    characteristicVolume (RadialBasis.wendlandSphProfile 2 h) h
        (scaledBasis (effectiveParticleSpacing V N) (effectiveParticleSpacing_pos hV) B) /
        avgParticleVolume V N =
      characteristicVolume
        (RadialBasis.wendlandSphProfile 2 (h / effectiveParticleSpacing V N))
        (h / effectiveParticleSpacing V N) B := by
  let dp := effectiveParticleSpacing V N
  have hdp : 0 < dp := effectiveParticleSpacing_pos hV
  have hratio : 0 < h / dp := div_pos hh hdp
  have hmul : dp * (h / dp) = h := mul_div_cancel₀ h hdp.ne'
  have hscale := wendland2D_characteristicVolume_scale hdp hratio B
  rw [← effectiveParticleSpacing_sq hV.le N]
  simpa only [dp, hmul] using hscale

end Papers.arxiv_2403_00623

end
