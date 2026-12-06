module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.AppendixBridge
public import Papers.arxiv_2412_12070.ExpectationTransference

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Support Counterexample and Hausdorff Dimension Upper Bound Core

This module formalizes the support counterexample to the literal statement of Theorem 1.8
(Theorem 1.8 without $[0, 1]^k$ support) and the quantitative Hausdorff dimension upper
bound core for Theorem 1.15 (Section 5.3) of Chow–Yu, *Simultaneous
and multiplicative Diophantine approximation on missing-digit fractals* (`arXiv:2412.12070`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Support counterexample to Theorem 1.8**: `shiftedCubeLebesgue`,
   `isProbabilityMeasure_shiftedCubeLebesgue`, `isSplitMeasure_shiftedCubeLebesgue`,
   `norm_integral_stdAddChar_shiftedCubeLebesgue`, `not_isKhinchinMeasure_shiftedCubeLebesgue`,
   and `not_isGallagherMeasure_shiftedCubeLebesgue`, showing that Lebesgue measure on $[2, 3]^k$
   is a split probability measure whose full-$\mathbb{R}^k$ Fourier transform has the same modulus
   as `unitCubeLebesgue k`, yet fails both Khinchin and Gallagher zero–one laws because
   $W_k(\psi), W_k^\times(\psi) \subseteq [0, 1)^k$.
2. **Hausdorff upper bound core for Theorem 1.15 and sharpness**:
   `dimH_inhomSimulApproxSet_inter_missingDigitFractal_le_of_mul_lt`,
   `dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`,
   `exists_eps_dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`,
   `not_firstTermDominates_of_gt`, and the genuine-carrier sharpness theorem
   `exists_missingDigitFractal_not_firstTermDominates` showing that Eq. (5.2)
   fails for $t > 1 / (k - \kappa) - 1$ on proper missing-digit fractals satisfying the weak
   $\ell^1$ Fourier dimension assumption.

## Main declarations

- `Papers.arxiv_2412_12070.shiftedCubeLebesgue`,
  `Papers.arxiv_2412_12070.shiftedCubeLebesgue_def`,
  `Papers.arxiv_2412_12070.isProbabilityMeasure_shiftedCubeLebesgue`,
  `Papers.arxiv_2412_12070.isSplitMeasure_shiftedCubeLebesgue`,
  `Papers.arxiv_2412_12070.norm_integral_stdAddChar_shiftedCubeLebesgue`,
  `Papers.arxiv_2412_12070.not_isKhinchinMeasure_shiftedCubeLebesgue`,
  `Papers.arxiv_2412_12070.not_isGallagherMeasure_shiftedCubeLebesgue`.
- `Papers.arxiv_2412_12070.dimH_inhomSimulApproxSet_inter_missingDigitFractal_le_of_mul_lt`,
  `Papers.arxiv_2412_12070.dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`,
  `Papers.arxiv_2412_12070.exists_eps_dimH_inhomSimulApproxSet_inter_missingDigitFractal_le`,
  `Papers.arxiv_2412_12070.not_firstTermDominates_of_gt`,
  `Papers.arxiv_2412_12070.exists_missingDigitFractal_not_firstTermDominates`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 589–602 (Theorem 1.8), lines
717–730 (Theorem 1.15), and lines 1791–1870 (§5.3).

## Formalization Notes

- `GallagherOnFractals.tex` Theorem 1.8 (`arXiv:2412.12070`): states the
  conclusion for a Borel probability measure on $\mathbb{R}^k$ without explicitly repeating the
  $[0, 1]^k$ support hypothesis present in Theorem 1.12;
  `not_isKhinchinMeasure_shiftedCubeLebesgue` and `not_isGallagherMeasure_shiftedCubeLebesgue`
  show that support in $[0, 1]^k$ is essential.
- `GallagherOnFractals.tex` Theorem 1.15 (`arXiv:2412.12070`,
  lines 717–730): quantifies $\varepsilon > 0$ before fixing the missing-digit fractal
  $\mathcal{K}$, whereas Eq. (5.2) requires $t < 1 / (k - \kappa) - 1$, so
  $\varepsilon$ genuinely depends on $\mathcal{K}$ (`not_firstTermDominates_of_gt`,
  `exists_missingDigitFractal_not_firstTermDominates`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

private lemma one_lt_log_three' : (1 : ℝ) < Real.log 3 := by
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp

/-! ### Support counterexample to Theorem 1.8 (without `[0, 1]^k` support) -/

/-- Shifted-cube Lebesgue probability measure $\mathrm{vol}|_{[2, 3]^k}$ on $\mathbb{R}^k$. -/
noncomputable def shiftedCubeLebesgue (k : ℕ) : Measure (Fin k → ℝ) :=
  (volume : Measure (Fin k → ℝ)).restrict (Set.Icc (fun _ : Fin k ↦ (2 : ℝ)) (fun _ ↦ 3))

/-- Definitional expansion of `shiftedCubeLebesgue`. -/
theorem shiftedCubeLebesgue_def (k : ℕ) :
    shiftedCubeLebesgue k =
      (volume : Measure (Fin k → ℝ)).restrict (Set.Icc (fun _ : Fin k ↦ (2 : ℝ)) (fun _ ↦ 3)) := by
  rw [shiftedCubeLebesgue]

/-- `shiftedCubeLebesgue k` is a Borel probability measure on $\mathbb{R}^k$. -/
instance isProbabilityMeasure_shiftedCubeLebesgue (k : ℕ) :
    IsProbabilityMeasure (shiftedCubeLebesgue k) where
  measure_univ := by
    rw [shiftedCubeLebesgue_def, Measure.restrict_apply_univ, Real.volume_Icc_pi]
    simp [show (3 : ℝ) - 2 = 1 by norm_num]

/-- `shiftedCubeLebesgue k` is a split product probability measure on $\mathbb{R}^k$. -/
theorem isSplitMeasure_shiftedCubeLebesgue (k : ℕ) :
    IsSplitMeasure (shiftedCubeLebesgue k) := by
  rw [isSplitMeasure_def]
  let ν₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (2 : ℝ) 3)
  have hν₁ : IsProbabilityMeasure ν₁ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    simp [show (3 : ℝ) - 2 = 1 by norm_num]⟩
  refine ⟨fun _ ↦ ν₁, fun _ ↦ hν₁, ?_⟩
  have hcube : Set.Icc (fun _ : Fin k ↦ (2 : ℝ)) (fun _ ↦ 3) =
      Set.univ.pi (fun _ : Fin k ↦ Set.Icc (2 : ℝ) 3) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [shiftedCubeLebesgue_def, hcube, show (volume : Measure (Fin k → ℝ)) =
    Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ)) from rfl, Measure.restrict_pi_pi]

/-- Full-$\mathbb{R}^k$ Fourier transform of `shiftedCubeLebesgue k` has the same modulus at every
integer frequency $\boldsymbol{\xi} \in \mathbb{Z}^k$ as `unitCubeLebesgue k`. -/
theorem norm_integral_stdAddChar_shiftedCubeLebesgue (k : ℕ) (ξ : Fin k → ℤ) :
    ‖∫ x, stdAddChar (-dotIntReal ξ x) ∂(shiftedCubeLebesgue k)‖ =
      ‖measureFourierCoeff (unitCubeLebesgue k) ξ‖ := by
  let shift : (Fin k → ℝ) → (Fin k → ℝ) := fun x ↦ x + fun _ ↦ (2 : ℝ)
  have hshift_meas : Measurable shift := measurable_id.add measurable_const
  have hmap : (unitCubeLebesgue k).map shift = shiftedCubeLebesgue k := by
    ext s hs
    rw [Measure.map_apply hshift_meas hs, unitCubeLebesgue_def, shiftedCubeLebesgue_def,
      Measure.restrict_apply (hshift_meas hs), Measure.restrict_apply hs]
    have hpre : shift ⁻¹' s ∩ Set.Icc (0 : Fin k → ℝ) 1 =
        shift ⁻¹' (s ∩ Set.Icc (fun _ : Fin k ↦ (2 : ℝ)) (fun _ ↦ 3)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Pi.le_def, shift,
        Pi.add_apply, Pi.zero_apply, Pi.one_apply]
      constructor <;> rintro ⟨hx1, hx2, hx3⟩ <;>
        exact ⟨hx1, fun j ↦ by linarith [hx2 j], fun j ↦ by linarith [hx3 j]⟩
    rw [hpre, ← Measure.map_apply hshift_meas (hs.inter isClosed_Icc.measurableSet)]
    exact congrArg (fun ν : Measure (Fin k → ℝ) ↦ ν (s ∩ Set.Icc (fun _ ↦ 2) (fun _ ↦ 3)))
      (Measure.IsAddRightInvariant.map_add_right_eq_self (μ := (volume : Measure (Fin k → ℝ)))
        (fun _ ↦ (2 : ℝ)))
  have hcont : Continuous (fun x : Fin k → ℝ ↦ stdAddChar (-dotIntReal ξ x)) := by
    simp_rw [dotIntReal_def]; fun_prop
  rw [← hmap, integral_map hshift_meas.aemeasurable hcont.aestronglyMeasurable,
    measureFourierCoeff_eq_integral (unitCubeLebesgue_compl_Icc k)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [shift]
  have hdot : -dotIntReal ξ (x + fun _ ↦ (2 : ℝ)) =
      -dotIntReal ξ x + ((-2 * ∑ j : Fin k, ξ j : ℤ) : ℝ) := by
    simp only [dotIntReal_def, Pi.add_apply, mul_add, Finset.sum_add_distrib, Int.cast_mul,
      Int.cast_neg, Int.cast_ofNat, Int.cast_sum, Finset.mul_sum]
    rw [neg_add]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdot, stdAddChar_add_intCast]

private lemma shiftedCubeLebesgue_unitHalfOpenCube_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    shiftedCubeLebesgue k (unitHalfOpenCube k) = 0 := by
  rw [shiftedCubeLebesgue_def, Measure.restrict_apply (measurableSet_unitHalfOpenCube k)]
  have hempty : unitHalfOpenCube k ∩ Set.Icc (fun _ : Fin k ↦ (2 : ℝ)) (fun _ ↦ 3) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, mem_unitHalfOpenCube, Set.mem_Icc, Pi.le_def,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2 _
    let j₀ : Fin k := ⟨0, hk⟩
    linarith [(hx1 j₀).2, hx2 j₀]
  rw [hempty, measure_empty]

/-- **Support counterexample for Khinchin's law (Theorem 1.8)**: for every $k \ge 1$,
`shiftedCubeLebesgue k` is not a Khinchin measure. -/
theorem not_isKhinchinMeasure_shiftedCubeLebesgue {k : ℕ} (hk : 1 ≤ k) :
    ¬IsKhinchinMeasure (shiftedCubeLebesgue k) := by
  intro hkh
  rw [isKhinchinMeasure_def] at hkh
  let ψ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hψ : IsApproximationFunction ψ := by
    rw [isApproximationFunction_def]
    exact ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ _ _ _ ↦ le_rfl⟩
  have hdiv : ¬Summable fun n : ℕ ↦ ψ (n + 1) ^ k := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    have hc : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 ((1 / 2 : ℝ) ^ k)) :=
      tendsto_const_nhds
    have h0 : (1 / 2 : ℝ) ^ k = 0 := tendsto_nhds_unique hc ht
    exact (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k).ne' h0
  have h1 : shiftedCubeLebesgue k (simulApproxSet k ψ) = 1 := (hkh ψ hψ).2 hdiv
  have h0 : shiftedCubeLebesgue k (simulApproxSet k ψ) = 0 :=
    measure_mono_null (fun _ hx ↦ (mem_simulApproxSet.mp hx).1)
      (shiftedCubeLebesgue_unitHalfOpenCube_eq_zero hk)
  exact zero_ne_one (h0.symm.trans h1)

/-- **Support counterexample for Gallagher's law (Theorem 1.8)**: for every $k \ge 1$,
`shiftedCubeLebesgue k` is not a Gallagher measure. -/
theorem not_isGallagherMeasure_shiftedCubeLebesgue {k : ℕ} (hk : 1 ≤ k) :
    ¬IsGallagherMeasure (shiftedCubeLebesgue k) := by
  intro hgal
  rw [isGallagherMeasure_def] at hgal
  let ψ : ℕ → ℝ := fun _ ↦ 1 / 2
  have hψ : IsApproximationFunction ψ := by
    rw [isApproximationFunction_def]
    exact ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ _ _ _ ↦ le_rfl⟩
  have hdiv : ¬Summable fun n : ℕ ↦ ψ (n + 1) * Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1) := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp ht).2 (1 / 4) (by norm_num))
    let n := max N 2
    have hlt := hN n (le_max_left N 2)
    have h3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      have : 3 ≤ n + 1 := by omega
      exact_mod_cast this
    have hlog1 : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      one_lt_log_three'.le.trans (Real.log_le_log (by norm_num) h3)
    have hpow1 : (1 : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) ^ (k - 1) := one_le_pow₀ hlog1
    dsimp only [ψ] at hlt
    linarith
  have h1 : shiftedCubeLebesgue k (multApproxSet k ψ) = 1 := (hgal ψ hψ).2 hdiv
  have h0 : shiftedCubeLebesgue k (multApproxSet k ψ) = 0 :=
    measure_mono_null (fun _ hx ↦ (mem_multApproxSet.mp hx).1)
      (shiftedCubeLebesgue_unitHalfOpenCube_eq_zero hk)
  exact zero_ne_one (h0.symm.trans h1)

/-- For every $k \ge 1$ and $s < k$, the full-$\mathbb{R}^k$ Fourier transform of
`shiftedCubeLebesgue k` satisfies the $\ell^1$ growth bound
$\sum_{\|\boldsymbol{\xi}\|_\infty \le Q} |\int_{\mathbb{R}^k} e(-\boldsymbol{\xi} \cdot
\mathbf{x})\,\mathrm{d}\mu(\mathbf{x})| \le C Q^{k - s}$ for all $Q \ge 1$, matching
$\dim_{\ell^1}(\lambda_k) = k > k - \frac{k - 1}{k + 1}$ ($k \ge 2$). -/
theorem exists_fullFourierL1Bound_shiftedCubeLebesgue {k : ℕ} {s : ℝ} (hs : s < (k : ℝ)) :
    ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
      (∑ ξ ∈ freqBox k Q, ‖∫ x, stdAddChar (-dotIntReal ξ x) ∂(shiftedCubeLebesgue k)‖) ≤
        C * Q ^ ((k : ℝ) - s) := by
  have hs' : s < fourierLtDim 1 (unitCubeLebesgue k) := by
    rw [← fourierL1Dim_def, fourierL1Dim_unitCubeLebesgue]; exact hs
  obtain ⟨C, hC, hbound⟩ := sum_freqBox_le_of_lt_fourierLtDim zero_le_one hs'
  refine ⟨C, hC, fun Q hQ ↦ ?_⟩
  simpa only [Real.rpow_one, norm_integral_stdAddChar_shiftedCubeLebesgue] using hbound Q hQ

/-! ### Hausdorff upper bound core for Theorem 1.15 and sharpness -/

private lemma exists_vitali_subfinset {X : Type*} [PseudoMetricSpace X]
    (Z : Finset X) {r : ℝ} (hr : 0 < r) :
    ∃ J : Finset X, J ⊆ Z ∧
      Set.PairwiseDisjoint (J : Set X) (fun z ↦ Metric.ball z r) ∧
      ∀ w ∈ Z, ∃ z ∈ J, dist w z < 2 * r := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | @insert w Z hw ih =>
      obtain ⟨J, hJZ, hdisj, hcov⟩ := ih
      by_cases hnear : ∃ z ∈ J, dist w z < 2 * r
      · refine ⟨J, hJZ.trans (Finset.subset_insert w Z), hdisj, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | huZ
        · exact hnear
        · exact hcov u huZ
      · push Not at hnear
        refine ⟨insert w J, Finset.insert_subset_insert w hJZ, ?_, fun u hu ↦ ?_⟩
        · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨hdisj, fun z hz _ ↦ Set.disjoint_left.mpr fun x hxw hxz ↦ ?_⟩
          rw [Metric.mem_ball] at hxw hxz
          have htri : dist w z ≤ dist w x + dist x z := dist_triangle w x z
          rw [dist_comm w x] at htri
          linarith [hnear z hz]
        · rcases Finset.mem_insert.mp hu with rfl | huZ
          · exact ⟨u, Finset.mem_insert_self u J, by rw [dist_self]; linarith⟩
          · obtain ⟨z, hzJ, hdz⟩ := hcov u huZ
            exact ⟨z, Finset.mem_insert_of_mem hzJ, hdz⟩

/-- **Quantitative Hausdorff upper bound core (Theorem 1.15)**:
for any missing-digit fractal $\mathcal{K}_{b,\mathcal{D}} \subseteq [0, 1]^k$ ($k \ge 1$,
$b \ge 2$, $\mathcal{D}$ nonempty) and any $t \ge 0$ satisfying
$(t + 1)(k - \dim_{\ell^1}(\mu_{b,\mathcal{D}})) < 1$,
$$\dim_{\mathrm{H}}(W_k(n \mapsto n^{-t}, \mathbf{y}) \cap \mathcal{K}_{b,\mathcal{D}}) \le
  \min\!\left(\frac{k + 1}{t + 1}, k\right) + \dim_{\mathrm{H}}(\mathcal{K}_{b,\mathcal{D}}) - k.$$
-/
theorem dimH_inhomSimulApproxSet_inter_missingDigitFractal_le_of_mul_lt {k b : ℕ} (hk : 1 ≤ k)
    (hb : 2 ≤ b) {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) (y : Fin k → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht_mul : (t + 1) * ((k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D)) < 1) :
    dimH (inhomSimulApproxSet k (fun n ↦ (n : ℝ) ^ (-t)) y ∩ missingDigitFractal D) ≤
      ENNReal.ofReal (min (((k : ℝ) + 1) / (t + 1)) (k : ℝ) +
        (dimH (missingDigitFractal D)).toReal - (k : ℝ)) := by
  classical
  let μ : Measure (Fin k → ℝ) := cantorLebesgueMeasure D
  let K : Set (Fin k → ℝ) := missingDigitFractal D
  let κ : ℝ := fourierL1Dim μ
  let κ₂ : ℝ := missingDigitDim b D
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cantorLebesgueMeasure hD
  have hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
    rw [show μ = missingDigitMeasure (uniformDigitMeasure D) from cantorLebesgueMeasure_def D]
    exact missingDigitMeasure_compl_Icc_eq_zero _
  have hdimK : dimH K = ENNReal.ofReal κ₂ := dimH_missingDigitFractal hb hD
  have hκ₂_nn : 0 ≤ κ₂ := missingDigitDim_nonneg hb hD
  have hdimK_toReal : (dimH K).toReal = κ₂ := by
    rw [hdimK, ENNReal.toReal_ofReal hκ₂_nn]
  rw [hdimK_toReal]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases ht_le : t ≤ 1 / (k : ℝ)
  · have hmin : min (((k : ℝ) + 1) / (t + 1)) (k : ℝ) = (k : ℝ) := by
      refine min_eq_right ?_
      rw [le_div_iff₀ (by linarith)]
      have htk : t * (k : ℝ) ≤ 1 := (le_div_iff₀ hk_pos).mp ht_le
      nlinarith
    rw [hmin, add_sub_cancel_left, ← hdimK]
    exact dimH_mono Set.inter_subset_right
  push Not at ht_le
  have ht_pos : 0 < t := lt_trans (by positivity) ht_le
  have hmin : min (((k : ℝ) + 1) / (t + 1)) (k : ℝ) = ((k : ℝ) + 1) / (t + 1) := by
    refine min_eq_left (le_of_lt ?_)
    rw [div_lt_iff₀ (by linarith)]
    have htk : 1 < t * (k : ℝ) := (div_lt_iff₀ hk_pos).mp ht_le
    nlinarith
  rw [hmin]
  let s₀ : ℝ := ((k : ℝ) + 1) / (t + 1) + κ₂ - (k : ℝ)
  suffices hforall : ∀ s : ℝ, max 0 s₀ < s →
      dimH (inhomSimulApproxSet k (fun n ↦ (n : ℝ) ^ (-t)) y ∩ K) ≤ ENNReal.ofReal s by
    refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
    rcases eq_or_ne γ ⊤ with rfl | hγ_ne
    · simp
    let γR : ℝ := γ.toReal
    have hγR_pos : 0 < γR := ENNReal.toReal_pos hγ.ne' hγ_ne
    have h1 := hforall (max 0 s₀ + γR) (by linarith)
    have h2 : ENNReal.ofReal (max 0 s₀ + γR) = ENNReal.ofReal s₀ + γ := by
      rw [ENNReal.ofReal_add (le_max_left 0 s₀) hγR_pos.le, ENNReal.ofReal_toReal hγ_ne]
      congr 1
      rcases le_total 0 s₀ with hs0 | hs0
      · rw [max_eq_right hs0]
      · rw [max_eq_left hs0, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hs0]
    exact h1.trans_eq h2
  intro s hs
  have hs_pos : 0 < s := (le_max_left 0 s₀).trans_lt hs
  have hs_gt : s₀ < s := (le_max_right 0 s₀).trans_lt hs
  let Δ : ℝ := 1 - (t + 1) * ((k : ℝ) - κ)
  have hΔ_pos : 0 < Δ := sub_pos.mpr ht_mul
  let ε : ℝ := Δ / (2 * (t + 2))
  have hε_pos : 0 < ε := by positivity
  have hexp_dom : (k : ℝ) + ε - (t + 1) * (κ - ε) ≤ 1 - (k : ℝ) * t := by
    have hhalf : (t + 2) * ε = Δ / 2 := by
      dsimp only [ε]; have hne : t + 2 ≠ 0 := by linarith
      field_simp [hne]
    dsimp only [Δ] at hhalf
    linarith
  obtain ⟨Cetp, hCetp, hETP_bound⟩ :=
    dyadic_general_ETP_cube_subset contDiff_ballBump hasCompactSupport_ballBump μ hμ_supp hε_pos
  let r : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1))
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by dsimp only [r]; positivity
  have h3r_half : ∀ m ≥ 2, 3 * r m ≤ 1 / 2 := fun m hm ↦ by
    dsimp only [r]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hm
    have hpow : ((2 : ℝ) ^ m) ^ (-(t + 1)) ≤ 1 / 4 := by
      calc ((2 : ℝ) ^ m) ^ (-(t + 1))
          ≤ ((2 : ℝ) ^ m) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = ((2 : ℝ) ^ m)⁻¹ := Real.rpow_neg_one _
        _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
        _ = 1 / 4 := by norm_num
    linarith
  let center : ℕ → (Fin k → ℤ) → Fin k → ℝ := fun n a j ↦ ((a j : ℝ) + y j) / (n : ℝ)
  let Aset : ℕ → Set (Fin k → ℝ) := fun n ↦
    {x ∈ unitHalfOpenCube k | ∀ j : Fin k, Real.distInt ((n : ℝ) * x j - y j) < (n : ℝ) ^ (-t)}
  let Abox : ℕ → Finset (Fin k → ℤ) := fun m ↦
    Fintype.piFinset fun j : Fin k ↦
      Finset.Icc (-⌈2 * (2 : ℝ) ^ m + |y j| + 1⌉) ⌈2 * (2 : ℝ) ^ m + |y j| + 1⌉
  let Pset : ℕ → Finset (ℕ × (Fin k → ℤ)) := fun m ↦
    ((Finset.Ico (2 ^ m) (2 * 2 ^ m)) ×ˢ Abox m).filter fun p ↦
      (Metric.closedBall (center p.1 p.2) (2 * r m) ∩ K).Nonempty
  let pickZ : ℕ → ℕ × (Fin k → ℤ) → Fin k → ℝ := fun m p ↦
    if h : (Metric.closedBall (center p.1 p.2) (2 * r m) ∩ K).Nonempty then h.choose else 0
  let Zset : ℕ → Finset (Fin k → ℝ) := fun m ↦ (Pset m).image (pickZ m)
  have hZ_spec : ∀ m, ∀ z ∈ Zset m,
      z ∈ K ∧ ∃ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), ∃ a : Fin k → ℤ,
        dist z (center n a) ≤ 2 * r m := by
    intro m z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    have hne : (Metric.closedBall (center p.1 p.2) (2 * r m) ∩ K).Nonempty :=
      (Finset.mem_filter.mp hp).2
    have hmem : pickZ m p ∈ Metric.closedBall (center p.1 p.2) (2 * r m) ∩ K := by
      simp only [pickZ, hne, ↓reduceDIte]; exact hne.choose_spec
    exact ⟨hmem.2, p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, p.2,
      Metric.mem_closedBall.mp hmem.1⟩
  have hZ_cov : ∀ m ≥ 2, ∀ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m), ∀ x ∈ Aset n ∩ K,
      ∃ w ∈ Zset m, dist x w ≤ 4 * r m := by
    intro m _hm n hn x ⟨hxA, hxK⟩
    have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    let a : Fin k → ℤ := fun j ↦ round ((n : ℝ) * x j - y j)
    have hdist_xa : dist x (center n a) ≤ 2 * r m := by
      refine (dist_pi_le_iff (by positivity)).mpr fun j ↦ ?_
      rw [Real.dist_eq]
      have hrew : x j - center n a j = ((n : ℝ) * x j - y j - (a j : ℝ)) / (n : ℝ) := by
        dsimp only [center]; field_simp [hn_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      have hd1 : |(n : ℝ) * x j - y j - (a j : ℝ)| < (n : ℝ) ^ (-t) := by
        simpa [a, Real.distInt_def] using hxA.2 j
      have hNm_le : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hpow_le : (n : ℝ) ^ (-t) ≤ ((2 : ℝ) ^ m) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hNm_le (by linarith)
      have h2rm : 2 * r m * (n : ℝ) ≥ ((2 : ℝ) ^ m) ^ (-t) := by
        dsimp only [r]
        have hmul : 2 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1))) * (2 : ℝ) ^ m =
            ((2 : ℝ) ^ m) ^ (-t) := by
          conv_lhs => rw [show 2 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1))) * (2 : ℝ) ^ m =
            ((2 : ℝ) ^ m) ^ (-(t + 1)) * ((2 : ℝ) ^ m) ^ (1 : ℝ) by rw [Real.rpow_one]; ring]
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
        calc ((2 : ℝ) ^ m) ^ (-t)
            = 2 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1))) * (2 : ℝ) ^ m := hmul.symm
          _ ≤ 2 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1))) * (n : ℝ) := by gcongr
      linarith
    have ha_mem : a ∈ Abox m := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hxj := (mem_unitHalfOpenCube.mp hxA.1) j
      have hn_lt : (n : ℝ) ≤ 2 * (2 : ℝ) ^ m := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
      have hhalf : |(n : ℝ) * x j - y j - (a j : ℝ)| ≤ 1 / 2 := abs_sub_round _
      have habs_a : |(a j : ℝ)| ≤ 2 * (2 : ℝ) ^ m + |y j| + 1 := by
        have h1 : |(n : ℝ) * x j| ≤ 2 * (2 : ℝ) ^ m := by
          rw [abs_of_nonneg (mul_nonneg hn_pos.le hxj.1)]
          nlinarith [hxj.2]
        have h2 := abs_le.mp hhalf
        rw [abs_le]
        constructor <;> linarith [abs_le.mp h1, neg_abs_le (y j), le_abs_self (y j)]
      have hB : 2 * (2 : ℝ) ^ m + |y j| + 1 ≤ (⌈2 * (2 : ℝ) ^ m + |y j| + 1⌉ : ℝ) := Int.le_ceil _
      have hle := abs_le.mp (habs_a.trans hB)
      exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
    have hp_mem : (n, a) ∈ Pset m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn, ha_mem⟩,
        ⟨x, Metric.mem_closedBall.mpr hdist_xa, hxK⟩⟩
    have hne : (Metric.closedBall (center n a) (2 * r m) ∩ K).Nonempty :=
      ⟨x, Metric.mem_closedBall.mpr hdist_xa, hxK⟩
    refine ⟨pickZ m (n, a), Finset.mem_image_of_mem _ hp_mem, ?_⟩
    have hw_ball : dist (pickZ m (n, a)) (center n a) ≤ 2 * r m := by
      have hspec : pickZ m (n, a) ∈ Metric.closedBall (center n a) (2 * r m) ∩ K := by
        simp only [pickZ, hne, ↓reduceDIte]; exact hne.choose_spec
      exact Metric.mem_closedBall.mp hspec.1
    have htri := dist_triangle x (center n a) (pickZ m (n, a))
    rw [dist_comm (center n a)] at htri
    linarith
  choose J hJ_sub hJ_disj hJ_cov using fun m : ℕ ↦ exists_vitali_subfinset (Zset m) (hr_pos m)
  let Cvol : ℝ := (3 * ∫ t : ℝ, ballBump t) ^ k + Cetp * (3 / 2 : ℝ) ^ (κ - ε)
  have hCvol_pos : 0 < Cvol := by
    have hI := integral_ballBump_pos
    positivity
  have hJ_card : ∀ m ≥ 2, ((J m).card : ℝ) ≤
      (Cvol * (D.card : ℝ)) * (r m) ^ (-κ₂) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) := by
    intro m hm
    let Fm : (Fin k → ℝ) → ℝ := fun x ↦
      ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
        periodizedRectBump ballBump y n (fun _ ↦ 3 * r m) x
    have hFm_nn : ∀ x, 0 ≤ Fm x := fun x ↦
      Finset.sum_nonneg fun n _ ↦ periodizedRectBump_ballBump_nonneg y n _ x
    have hFm_int : Integrable Fm μ :=
      integrable_finsetSum _ fun n hn ↦
        (memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump
          ((Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hn).1)
          (fun _ ↦ by linarith [hr_pos m]) y μ).integrable one_le_two
    let U : Set (Fin k → ℝ) := ⋃ z ∈ J m, Metric.ball z (r m)
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion (J m) fun _ _ ↦ measurableSet_ball
    have hU_one : ∀ u ∈ U, 1 ≤ Fm u := by
      intro u hu
      simp only [U, Set.mem_iUnion, exists_prop] at hu
      obtain ⟨z, hzJ, huz⟩ := hu
      obtain ⟨_, n, hn, a, hza⟩ := hZ_spec m z (hJ_sub m hzJ)
      have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hua : dist u (center n a) ≤ 3 * r m := by
        have htri := dist_triangle u z (center n a)
        have h1 : dist u z < r m := Metric.mem_ball.mp huz
        linarith
      have h1 : 1 ≤ periodizedRectBump ballBump y n (fun _ ↦ 3 * r m) u := by
        refine one_le_periodizedRectBump_ballBump y hn1 (fun _ ↦ by linarith [hr_pos m]) fun j ↦ ?_
        have hdj : |u j - center n a j| ≤ 3 * r m := by
          rw [← Real.dist_eq]; exact (dist_le_pi_dist u _ j).trans hua
        have hrew : (n : ℝ) * u j - y j - (a j : ℝ) = (n : ℝ) * (u j - center n a j) := by
          dsimp only [center]; field_simp [hn_pos.ne']; ring
        calc Real.distInt ((n : ℝ) * u j - y j)
            ≤ |(n : ℝ) * u j - y j - (a j : ℝ)| := Real.distInt_le_abs_sub_int _ (a j)
          _ = (n : ℝ) * |u j - center n a j| := by rw [hrew, abs_mul, abs_of_pos hn_pos]
          _ ≤ (n : ℝ) * (3 * r m) := mul_le_mul_of_nonneg_left hdj hn_pos.le
      exact h1.trans (Finset.single_le_sum
        (f := fun n ↦ periodizedRectBump ballBump y n (fun _ ↦ 3 * r m) u)
        (fun n _ ↦ periodizedRectBump_ballBump_nonneg y n _ u) hn)
    have hμU_low : ((J m).card : ℝ) * ((D.card : ℝ)⁻¹ * (r m) ^ κ₂) ≤ μ.real U := by
      have hdisj_U : μ U = ∑ z ∈ J m, μ (Metric.ball z (r m)) :=
        measure_biUnion_finset (hJ_disj m) fun _ _ ↦ measurableSet_ball
      have hball_low : ∀ z ∈ J m, ENNReal.ofReal ((D.card : ℝ)⁻¹ * (r m) ^ κ₂) ≤
          μ (Metric.ball z (r m)) := fun z hz ↦
        (le_cantorLebesgueMeasure_ball hb hD (hZ_spec m z (hJ_sub m hz)).1 (hr_pos m)
          (by linarith [h3r_half m hm, hr_pos m])).trans
          (measure_mono Set.inter_subset_right)
      have hsum_low : ENNReal.ofReal (((J m).card : ℝ) * ((D.card : ℝ)⁻¹ * (r m) ^ κ₂)) ≤ μ U := by
        rw [hdisj_U]
        calc ENNReal.ofReal (((J m).card : ℝ) * ((D.card : ℝ)⁻¹ * (r m) ^ κ₂))
            = ∑ _z ∈ J m, ENNReal.ofReal ((D.card : ℝ)⁻¹ * (r m) ^ κ₂) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
          _ ≤ ∑ z ∈ J m, μ (Metric.ball z (r m)) := Finset.sum_le_sum hball_low
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ U)).mp hsum_low
    have hμU_int : μ.real U ≤ ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
        cubeIntegral μ (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m)) := by
      have h1 : μ.real U = ∫ _u in U, (1 : ℝ) ∂μ := by simp [Measure.real]
      have h2 : ∫ _u in U, (1 : ℝ) ∂μ ≤ ∫ u in U, Fm u ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ U))
          hFm_int.integrableOn hU_meas hU_one
      have h3 : ∫ u in U, Fm u ∂μ ≤ ∫ u, Fm u ∂μ :=
        setIntegral_le_integral hFm_int (Eventually.of_forall hFm_nn)
      have h4 : ∫ u, Fm u ∂μ = ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
          cubeIntegral μ (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m)) := by
        rw [integral_finsetSum _ fun n hn ↦
          (memLp_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump
            ((Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hn).1)
            (fun _ ↦ by linarith [hr_pos m]) y μ).integrable one_le_two]
        exact Finset.sum_congr rfl fun n _ ↦ (cubeIntegral_eq_integral hμ_supp _).symm
      linarith
    have hleb_sum :
        (∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
          lebesgueCubeIntegral (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m))) ≤
        (3 * ∫ t : ℝ, ballBump t) ^ k * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) := by
      have hI_pos : 0 < ∫ t : ℝ, ballBump t := integral_ballBump_pos
      have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
          lebesgueCubeIntegral (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m)) ≤
            (3 * ∫ t : ℝ, ballBump t) ^ k * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * t) := fun n hn ↦ by
        have hn1 : 1 ≤ n := (Nat.one_le_two_pow (n := m)).trans (Finset.mem_Ico.mp hn).1
        have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ m := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
        rw [lebesgueCubeIntegral_def,
          lebesgueCubeIntegral_periodizedRectBump continuous_ballBump hasCompactSupport_ballBump
            hn1 (fun _ ↦ by linarith [hr_pos m]) y]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc (n : ℝ) ^ k * (3 * r m) ^ k * (∫ t : ℝ, ballBump t) ^ k
            ≤ (2 * (2 : ℝ) ^ m) ^ k * (3 * r m) ^ k * (∫ t : ℝ, ballBump t) ^ k := by gcongr
          _ = (3 * ∫ t : ℝ, ballBump t) ^ k *
                (((2 : ℝ) ^ m) ^ (k : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1) * (k : ℝ))) := by
              dsimp only [r]
              rw [show (3 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1)))) ^ k =
                (3 / 2 : ℝ) ^ k * (((2 : ℝ) ^ m) ^ (-(t + 1))) ^ k by
                  rw [← mul_pow]; congr 1; ring]
              rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ m) k,
                ← Real.rpow_natCast (((2 : ℝ) ^ m) ^ (-(t + 1))) k,
                ← Real.rpow_mul (by positivity)]
              have h23 : (2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k = (3 : ℝ) ^ k := by
                rw [← mul_pow]; norm_num
              calc (2 : ℝ) ^ k * ((2 : ℝ) ^ m) ^ (k : ℝ) *
                    ((3 / 2 : ℝ) ^ k * ((2 : ℝ) ^ m) ^ (-(t + 1) * (k : ℝ))) *
                    (∫ t : ℝ, ballBump t) ^ k
                  = ((2 : ℝ) ^ k * (3 / 2 : ℝ) ^ k) * (∫ t : ℝ, ballBump t) ^ k *
                      (((2 : ℝ) ^ m) ^ (k : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1) * (k : ℝ))) := by ring
                _ = (3 : ℝ) ^ k * (∫ t : ℝ, ballBump t) ^ k *
                      (((2 : ℝ) ^ m) ^ (k : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1) * (k : ℝ))) := by
                    rw [h23]
          _ = (3 * ∫ t : ℝ, ballBump t) ^ k * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * t) := by
              rw [← Real.rpow_add (by positivity)]; congr 2; ring
      have hcard : ((Finset.Ico (2 ^ m) (2 * 2 ^ m)).card : ℝ) = (2 : ℝ) ^ m := by
        rw [Nat.card_Ico, show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega]; norm_cast
      calc ∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
              lebesgueCubeIntegral (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m))
          ≤ ∑ _n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
              (3 * ∫ t : ℝ, ballBump t) ^ k * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * t) :=
            Finset.sum_le_sum hterm
        _ = (3 * ∫ t : ℝ, ballBump t) ^ k * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * t)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
        _ = (3 * ∫ t : ℝ, ballBump t) ^ k * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) := by
            congr 1
            calc (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * t)
                = ((2 : ℝ) ^ m) ^ (1 : ℝ) * ((2 : ℝ) ^ m) ^ (-(k : ℝ) * t) := by
                  rw [Real.rpow_one]
              _ = ((2 : ℝ) ^ m) ^ (1 + -(k : ℝ) * t) := (Real.rpow_add (by positivity) _ _).symm
              _ = ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) := by ring_nf
    have hetp_sum :
        |dyadicETPErrorSubset μ ballBump y (fun _ ↦ 3 * r m) (Finset.Ico (2 ^ m) (2 * 2 ^ m))| ≤
          Cetp * (3 / 2 : ℝ) ^ (κ - ε) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) := by
      have h1 := hETP_bound (2 ^ m) Nat.one_le_two_pow _ Finset.Subset.rfl y (3 * r m)
        (by linarith [hr_pos m]) (h3r_half m hm)
      have hcastN : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by norm_cast
      rw [hcastN] at h1
      have h3r_eq : (3 * r m) ^ (κ - ε) =
          (3 / 2 : ℝ) ^ (κ - ε) * ((2 : ℝ) ^ m) ^ (-(t + 1) * (κ - ε)) := by
        dsimp only [r]
        rw [show 3 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1))) =
          (3 / 2 : ℝ) * ((2 : ℝ) ^ m) ^ (-(t + 1)) by ring,
          Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
      calc |dyadicETPErrorSubset μ ballBump y (fun _ ↦ 3 * r m) (Finset.Ico (2 ^ m) (2 * 2 ^ m))|
          ≤ Cetp * ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * (3 * r m) ^ (κ - ε) := h1
        _ = Cetp * (3 / 2 : ℝ) ^ (κ - ε) *
              (((2 : ℝ) ^ m) ^ ((k : ℝ) + ε) * ((2 : ℝ) ^ m) ^ (-(t + 1) * (κ - ε))) := by
            rw [h3r_eq]; ring
        _ = Cetp * (3 / 2 : ℝ) ^ (κ - ε) *
              ((2 : ℝ) ^ m) ^ ((k : ℝ) + ε - (t + 1) * (κ - ε)) := by
            rw [← Real.rpow_add (by positivity)]; congr 2; ring
        _ ≤ Cetp * (3 / 2 : ℝ) ^ (κ - ε) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hexp_dom) (by positivity)
    have hsum_le :
        (∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
          cubeIntegral μ (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m))) ≤
        Cvol * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) := by
      have hsplit :
          (∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
            cubeIntegral μ (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m))) =
          (∑ n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m),
            lebesgueCubeIntegral (periodizedRectBump ballBump y n (fun _ ↦ 3 * r m))) +
          dyadicETPErrorSubset μ ballBump y (fun _ ↦ 3 * r m) (Finset.Ico (2 ^ m) (2 * 2 ^ m)) := by
        rw [dyadicETPErrorSubset_def, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsplit]
      dsimp only [Cvol]
      linarith [(abs_le.mp hetp_sum).2]
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD.card_pos
    have hrk_pos : 0 < (r m) ^ κ₂ := Real.rpow_pos_of_pos (hr_pos m) κ₂
    have hcomb : ((J m).card : ℝ) * ((D.card : ℝ)⁻¹ * (r m) ^ κ₂) ≤
        Cvol * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) :=
      hμU_low.trans (hμU_int.trans hsum_le)
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (mul_nonneg hD_pos.le (Real.rpow_nonneg (hr_pos m).le (-κ₂)))
    have hcancel :
        ((J m).card : ℝ) * ((D.card : ℝ)⁻¹ * (r m) ^ κ₂) * ((D.card : ℝ) * (r m) ^ (-κ₂)) =
          ((J m).card : ℝ) := by
      rw [show ((J m).card : ℝ) * ((D.card : ℝ)⁻¹ * (r m) ^ κ₂) * ((D.card : ℝ) * (r m) ^ (-κ₂)) =
        ((J m).card : ℝ) * ((D.card : ℝ)⁻¹ * (D.card : ℝ)) * ((r m) ^ κ₂ * (r m) ^ (-κ₂)) by ring,
        inv_mul_cancel₀ hD_pos.ne', ← Real.rpow_add (hr_pos m), add_neg_cancel, Real.rpow_zero,
        mul_one, mul_one]
    rw [hcancel] at hmul
    calc ((J m).card : ℝ)
        ≤ Cvol * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) * ((D.card : ℝ) * (r m) ^ (-κ₂)) := hmul
      _ = (Cvol * (D.card : ℝ)) * (r m) ^ (-κ₂) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) := by ring
  let J' : ℕ → Finset (Fin k → ℝ) := fun m ↦ if 2 ≤ m then J m else ∅
  let T : Type := Σ m : ℕ, Option {z : Fin k → ℝ // z ∈ J' m}
  have hT_inf : Infinite T := Infinite.of_injective (fun m : ℕ ↦ (⟨m, none⟩ : T))
    fun _ _ h ↦ by simpa using congrArg Sigma.fst h
  have hT_cnt : Countable T := inferInstance
  obtain ⟨e⟩ : Nonempty (ℕ ≃ T) := nonempty_equiv_of_countable
  let E' : T → Set (Fin k → ℝ) := fun p ↦
    match p.2 with
    | none => ∅
    | some z => Metric.closedBall z.1 (6 * r p.1)
  let E : ℕ → Set (Fin k → ℝ) := fun i ↦ E' (e i)
  have hE_bdd : ∀ i, Metric.ediam (E i) ≠ ⊤ := fun i ↦ by
    dsimp only [E, E']
    cases (e i).2 with
    | none => simp
    | some z => exact Metric.isBounded_closedBall.ediam_ne_top
  let α : ℝ := (t + 1) * (s - s₀)
  have hα_pos : 0 < α := mul_pos (by linarith) (sub_pos.mpr hs_gt)
  let q : ℝ := (2 : ℝ) ^ (-α)
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα_pos)
  let Csum : ℝ := (Cvol * (D.card : ℝ)) * (12 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s - κ₂)
  have hfiber_le : ∀ m : ℕ,
      (∑' o : Option {z : Fin k → ℝ // z ∈ J' m}, Metric.diam (E' ⟨m, o⟩) ^ s) ≤
        Csum * q ^ m := fun m ↦ by
    have hsum_opt :
        (∑' o : Option {z : Fin k → ℝ // z ∈ J' m}, Metric.diam (E' ⟨m, o⟩) ^ s) =
          ∑ z ∈ J' m, Metric.diam (Metric.closedBall z (6 * r m)) ^ s := by
      rw [tsum_fintype, Fintype.sum_option]
      simp only [E', Metric.diam_empty, Real.zero_rpow hs_pos.ne', zero_add]
      rw [← Finset.sum_coe_sort (J' m)]
    rw [hsum_opt]
    dsimp only [J']
    split_ifs with hm
    · have hdiam : ∀ z ∈ J m, Metric.diam (Metric.closedBall z (6 * r m)) ^ s ≤
          (12 * r m) ^ s := fun z _ ↦
        Real.rpow_le_rpow Metric.diam_nonneg
          ((Metric.diam_closedBall (by linarith [hr_pos m])).trans_eq (by ring)) hs_pos.le
      have hexp_eq : (-(t + 1)) * (s - κ₂) + (1 - (k : ℝ) * t) = -α := by
        dsimp only [α, s₀]
        have ht1 : t + 1 ≠ 0 := by linarith
        field_simp [ht1]
        ring
      have hqm : ((2 : ℝ) ^ m) ^ (-α) = q ^ m := by
        dsimp only [q]
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two, mul_comm,
          Real.rpow_mul zero_le_two, Real.rpow_natCast]
      calc ∑ z ∈ J m, Metric.diam (Metric.closedBall z (6 * r m)) ^ s
          ≤ ∑ _z ∈ J m, (12 * r m) ^ s := Finset.sum_le_sum hdiam
        _ = ((J m).card : ℝ) * (12 * r m) ^ s := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Cvol * (D.card : ℝ)) * (r m) ^ (-κ₂) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t)) *
              (12 * r m) ^ s :=
            mul_le_mul_of_nonneg_right (hJ_card m hm) (by positivity)
        _ = (Cvol * (D.card : ℝ)) * (12 : ℝ) ^ s *
              ((r m) ^ (s - κ₂) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t)) := by
            rw [Real.mul_rpow (by norm_num) (hr_pos m).le]
            have hr_comb : (r m) ^ (-κ₂) * (r m) ^ s = (r m) ^ (s - κ₂) := by
              rw [← Real.rpow_add (hr_pos m)]; congr 1; ring
            calc (Cvol * (D.card : ℝ)) * (r m) ^ (-κ₂) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) *
                  ((12 : ℝ) ^ s * (r m) ^ s)
                = (Cvol * (D.card : ℝ)) * (12 : ℝ) ^ s *
                    (((r m) ^ (-κ₂) * (r m) ^ s) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t)) := by ring
              _ = _ := by rw [hr_comb]
        _ = Csum * q ^ m := by
            have hrm : (r m) ^ (s - κ₂) * ((2 : ℝ) ^ m) ^ (1 - (k : ℝ) * t) =
                (1 / 2 : ℝ) ^ (s - κ₂) * q ^ m := by
              dsimp only [r]
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
                mul_assoc, ← Real.rpow_add (by positivity), hexp_eq, hqm]
            rw [hrm]
            dsimp only [Csum]
            ring
    · simp only [Finset.sum_empty]
      exact mul_nonneg (by positivity) (pow_nonneg hq_nn m)
  have hE_sum : Summable fun i : ℕ ↦ Metric.diam (E i) ^ s := by
    rw [show (fun i : ℕ ↦ Metric.diam (E i) ^ s) = (fun p : T ↦ Metric.diam (E' p) ^ s) ∘ e
      from rfl, e.summable_iff]
    refine (summable_sigma_of_nonneg fun p ↦ Real.rpow_nonneg Metric.diam_nonneg s).mpr
      ⟨fun m ↦ Summable.of_finite, ?_⟩
    exact Summable.of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg Metric.diam_nonneg s) hfiber_le
      ((summable_geometric_of_lt_one hq_nn hq_lt1).mul_left Csum)
  have hsub : inhomSimulApproxSet k (fun n ↦ (n : ℝ) ^ (-t)) y ∩ K ⊆
      Filter.limsup E Filter.atTop := by
    intro x ⟨hxW, hxK⟩
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    rw [mem_inhomSimulApproxSet_iff_frequently, Filter.frequently_atTop] at hxW
    intro N
    let M : ℕ := max 2 (((Finset.range N).sup fun i ↦ (e i).1) + 1)
    obtain ⟨n, hnM, hn1, hjn⟩ := hxW.2 (2 ^ M)
    let m := Nat.log 2 n
    have hm_ge : M ≤ m := Nat.le_log_of_pow_le (by omega) hnM
    have hm2 : 2 ≤ m := (le_max_left _ _).trans hm_ge
    have hn_mem : n ∈ Finset.Ico (2 ^ m) (2 * 2 ^ m) := by
      refine Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      simpa [m, pow_succ, mul_comm] using h
    obtain ⟨w, hwZ, hxw⟩ := hZ_cov m hm2 n hn_mem x ⟨⟨hxW.1, hjn⟩, hxK⟩
    obtain ⟨z, hzJ, hwz⟩ := hJ_cov m w hwZ
    have hzJ' : z ∈ J' m := by simp [J', hm2, hzJ]
    let i : ℕ := e.symm ⟨m, some ⟨z, hzJ'⟩⟩
    have hi_ge : N ≤ i := by
      by_contra hlt
      push Not at hlt
      have hsup : (e i).1 ≤ (Finset.range N).sup fun j ↦ (e j).1 :=
        Finset.le_sup (f := fun j ↦ (e j).1) (Finset.mem_range.mpr hlt)
      have hei : (e i).1 = m := by simp [i]
      have hM_gt : ((Finset.range N).sup fun j ↦ (e j).1) + 1 ≤ M := le_max_right _ _
      omega
    refine ⟨i, hi_ge, ?_⟩
    have hEi : E i = Metric.closedBall z (6 * r m) := by
      dsimp only [E, i]
      rw [Equiv.apply_symm_apply]
    rw [hEi, Metric.mem_closedBall]
    linarith [dist_triangle x w z]
  exact (dimH_mono hsub).trans (dimH_limsup_le E hs_pos hE_bdd hE_sum)

/-- **Hausdorff dimension upper bound (Theorem 1.15, explicit range)**:
for any missing-digit fractal $\mathcal{K}_{b,\mathcal{D}}$ ($k \ge 1$, $b \ge 2$, $\mathcal{D}$
nonempty), the quantitative Hausdorff dimension upper bound holds for every
$0 \le t < \frac{1}{k - \dim_{\ell^1}(\mu_{b,\mathcal{D}})} - 1$. -/
theorem dimH_inhomSimulApproxSet_inter_missingDigitFractal_le {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) (y : Fin k → ℝ)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht_lt : t < 1 / ((k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D)) - 1) :
    dimH (inhomSimulApproxSet k (fun n ↦ (n : ℝ) ^ (-t)) y ∩ missingDigitFractal D) ≤
      ENNReal.ofReal (min (((k : ℝ) + 1) / (t + 1)) (k : ℝ) +
        (dimH (missingDigitFractal D)).toReal - (k : ℝ)) := by
  let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
    isProbabilityMeasure_uniformDigitMeasure hD
  let _ : IsProbabilityMeasure (cantorLebesgueMeasure D) :=
    isProbabilityMeasure_cantorLebesgueMeasure hD
  have hμ_Icc : 0 < cantorLebesgueMeasure D (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [cantorLebesgueMeasure_def, (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp
      (missingDigitMeasure_compl_Icc_eq_zero _)]
    exact zero_lt_one
  have hκ_le : fourierL1Dim (cantorLebesgueMeasure D) ≤ (k : ℝ) := by
    rw [fourierL1Dim_def]
    exact fourierLtDim_le_dim zero_le_one _ hμ_Icc
  have hdiff_pos : 0 < (k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D) := by
    rcases lt_or_eq_of_le hκ_le with hlt | heq
    · linarith
    · exfalso; rw [heq, sub_self, div_zero] at ht_lt; linarith
  have hmul : (t + 1) * ((k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D)) < 1 :=
    (lt_div_iff₀ hdiff_pos).mp (by linarith)
  exact dimH_inhomSimulApproxSet_inter_missingDigitFractal_le_of_mul_lt hk hb hD y ht0 hmul

/-- **Existential-$\varepsilon$ form of Theorem 1.15**: for every
missing-digit fractal $\mathcal{K}_{b,\mathcal{D}}$ whose Cantor–Lebesgue measure satisfies
$\dim_{\ell^1}(\mu_{b,\mathcal{D}}) > k - \frac{k}{k + 1}$, there exists $\varepsilon > 0$
(depending on $\mathcal{K}_{b,\mathcal{D}}$) such that the Hausdorff dimension upper bound holds
for all $0 \le t < \frac{1}{k} + \varepsilon$. -/
theorem exists_eps_dimH_inhomSimulApproxSet_inter_missingDigitFractal_le {k b : ℕ} (hk : 1 ≤ k)
    (hb : 2 ≤ b) {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) (y : Fin k → ℝ)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < 1 / (k : ℝ) + ε →
      dimH (inhomSimulApproxSet k (fun n ↦ (n : ℝ) ^ (-t)) y ∩ missingDigitFractal D) ≤
        ENNReal.ofReal (min (((k : ℝ) + 1) / (t + 1)) (k : ℝ) +
          (dimH (missingDigitFractal D)).toReal - (k : ℝ)) := by
  let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
    isProbabilityMeasure_uniformDigitMeasure hD
  let _ : IsProbabilityMeasure (cantorLebesgueMeasure D) :=
    isProbabilityMeasure_cantorLebesgueMeasure hD
  have hμ_Icc : 0 < cantorLebesgueMeasure D (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [cantorLebesgueMeasure_def, (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp
      (missingDigitMeasure_compl_Icc_eq_zero _)]
    exact zero_lt_one
  have hκ_nn : 0 ≤ fourierL1Dim (cantorLebesgueMeasure D) := by
    rw [fourierL1Dim_def]
    exact fourierLtDim_nonneg zero_le_one _ hμ_Icc
  have hκ_le : fourierL1Dim (cantorLebesgueMeasure D) ≤ (k : ℝ) := by
    rw [fourierL1Dim_def]
    exact fourierLtDim_le_dim zero_le_one _ hμ_Icc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let d : ℝ := (k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D)
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hκ_le
  have hd_le : d ≤ (k : ℝ) := by dsimp only [d]; linarith
  have hd_lt : ((k : ℝ) + 1) / (k : ℝ) * d < 1 := by
    dsimp only [d]
    have h1 : (k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D) < (k : ℝ) / ((k : ℝ) + 1) := by
      linarith
    calc ((k : ℝ) + 1) / (k : ℝ) * ((k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D))
        < ((k : ℝ) + 1) / (k : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = 1 := by field_simp [hk_pos.ne']
  let ε : ℝ := (1 - ((k : ℝ) + 1) / (k : ℝ) * d) / (k : ℝ)
  refine ⟨ε, div_pos (sub_pos.mpr hd_lt) hk_pos, fun t ht0 ht_lt ↦ ?_⟩
  refine dimH_inhomSimulApproxSet_inter_missingDigitFractal_le_of_mul_lt hk hb hD y ht0 ?_
  change (t + 1) * d < 1
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · rw [← hd0, mul_zero]; exact zero_lt_one
  · calc (t + 1) * d
        < (1 / (k : ℝ) + ε + 1) * d := mul_lt_mul_of_pos_right (by linarith) hd_pos
      _ = ((k : ℝ) + 1) / (k : ℝ) * d + ε * d := by field_simp [hk_pos.ne']; ring
      _ ≤ ((k : ℝ) + 1) / (k : ℝ) * d + ε * (k : ℝ) := by
          have hε0 : 0 ≤ ε := (div_pos (sub_pos.mpr hd_lt) hk_pos).le
          gcongr
      _ = 1 := by dsimp only [ε]; rw [div_mul_cancel₀ _ hk_pos.ne']; ring

/-- **Sharpness of the threshold in Eq. (5.2) (Theorem 1.15)**: for
$\kappa < k$ and $t > \frac{1}{k - \kappa} - 1$, the comparison
$n^k (n^{-(t+1)})^\kappa \le C n (n^{-t})^k$ fails for every constant $C > 0$, showing that
Eq. (5.2) in the proof of Theorem 1.15 requires $\varepsilon$ to depend on
$\mathcal{K}$. -/
theorem not_firstTermDominates_of_gt {k : ℕ} {κ t : ℝ}
    (hκk : κ < (k : ℝ)) (ht : 1 / ((k : ℝ) - κ) - 1 < t) :
    ¬∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ k * ((n : ℝ) ^ (-(t + 1))) ^ κ ≤ C * (n : ℝ) * ((n : ℝ) ^ (-t)) ^ k := by
  rintro ⟨C, hC, hbound⟩
  have hdiff : 0 < (k : ℝ) - κ := sub_pos.mpr hκk
  have hδ : 0 < (t + 1) * ((k : ℝ) - κ) - 1 := by
    have h1 : 1 / ((k : ℝ) - κ) < t + 1 := by linarith
    have h2 := (div_lt_iff₀ hdiff).mp h1
    linarith
  let δ : ℝ := (t + 1) * ((k : ℝ) - κ) - 1
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop C))
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hgt : C < (n : ℝ) ^ δ := hN n (le_max_left N 1)
  have hle := hbound n hn1
  have hlhs : (n : ℝ) ^ k * ((n : ℝ) ^ (-(t + 1))) ^ κ =
      (n : ℝ) ^ δ * ((n : ℝ) * ((n : ℝ) ^ (-t)) ^ k) := by
    rw [← Real.rpow_natCast (n : ℝ) k, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_add hn_pos, ← Real.rpow_natCast ((n : ℝ) ^ (-t)) k,
      ← Real.rpow_mul hn_pos.le]
    conv_rhs => rw [show (n : ℝ) * (n : ℝ) ^ (-t * (k : ℝ)) =
      (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-t * (k : ℝ)) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; dsimp only [δ]; ring
  rw [hlhs, mul_assoc] at hle
  have hrhs_pos : 0 < (n : ℝ) * ((n : ℝ) ^ (-t)) ^ k :=
    mul_pos hn_pos (pow_pos (Real.rpow_pos_of_pos hn_pos _) k)
  have hleC : (n : ℝ) ^ δ ≤ C := le_of_mul_le_mul_right hle hrhs_pos
  linarith

/-! ### Fourier $\ell^1$ dimension upper bound and genuine-carrier sharpness for Theorem 1.15 -/

private lemma fourierL1Dim_cantorLebesgueMeasure_le_missingDigitDim {k b : ℕ}
    (hb : 2 ≤ b) {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    fourierL1Dim (cantorLebesgueMeasure D) ≤ missingDigitDim b D := by
  let μ : Measure (Fin k → ℝ) := cantorLebesgueMeasure D
  let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
    isProbabilityMeasure_uniformDigitMeasure hD
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cantorLebesgueMeasure hD
  have hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
    rw [show μ = missingDigitMeasure (uniformDigitMeasure D) from cantorLebesgueMeasure_def D]
    exact missingDigitMeasure_compl_Icc_eq_zero _
  let κ₂ : ℝ := missingDigitDim b D
  have hD_pos : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD.card_pos
  obtain ⟨z₀, hz₀⟩ := missingDigitFractal_nonempty hD
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hlt
  have hs_lt_fourier : s < fourierLtDim 1 μ := by rwa [← fourierL1Dim_def]
  obtain ⟨C, hC_pos, hbound⟩ := sum_freqBox_le_of_lt_fourierLtDim zero_le_one hs_lt_fourier
  have hδ_pos : 0 < s - κ₂ := sub_pos.mpr hs_gt
  have hbound_Q : ∀ Q : ℕ, 1 ≤ Q →
      (D.card : ℝ)⁻¹ * (6 * (Q : ℝ)) ^ (-κ₂) ≤
        ((4 : ℝ) ^ k * C) * (Q : ℝ) ^ (-s) := fun Q hQ ↦ by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hQ1_pos : (0 : ℝ) < ((Q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos Q
    have hQ1_ne : ((Q + 1 : ℕ) : ℝ) ≠ 0 := hQ1_pos.ne'
    let F : (Fin k → ℝ) → ℝ := fun x ↦
      ∏ j : Fin k, ((((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
        ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ ^ 2)
    have hF_nn : ∀ x, 0 ≤ F x := fun x ↦
      Finset.prod_nonneg fun _ _ ↦ by positivity
    have hF_cont : Continuous F := by
      have heq : F = fun x ↦
          ∏ j : Fin k, ((((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ ^ 2) := rfl
      rw [heq]; fun_prop
    have hF_le1 : ∀ x, F x ≤ 1 := fun x ↦ by
      refine Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
      have hsum_le : ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ ≤
          ((Q + 1 : ℕ) : ℝ) := by
        calc ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖
            ≤ ∑ _r ∈ Finset.range (Q + 1), (1 : ℝ) :=
              (norm_sum_le _ _).trans_eq (by
                simp only [norm_stdAddChar, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  mul_one])
          _ = ((Q + 1 : ℕ) : ℝ) := by simp
      calc (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ ^ 2
          ≤ (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((Q + 1 : ℕ) : ℝ) ^ 2 := by gcongr
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hQ1_ne)
    have hF_int : Integrable F μ :=
      Integrable.of_bound hF_cont.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hF_nn x)]; exact hF_le1 x)
    let rad : ℝ := (6 * (Q : ℝ))⁻¹
    have hrad_pos : 0 < rad := by dsimp only [rad]; positivity
    have hrad_le1 : rad ≤ 1 := by
      dsimp only [rad]
      exact inv_le_one_of_one_le₀ (by linarith [show (1 : ℝ) ≤ (Q : ℝ) by exact_mod_cast hQ])
    have hF_ball : ∀ x ∈ Metric.ball z₀ rad, (1 / 4 : ℝ) ^ k ≤ F x := fun x hx ↦ by
      have hdist : dist x z₀ < rad := Metric.mem_ball.mp hx
      have hcoord : ∀ j : Fin k, (1 / 4 : ℝ) ≤
          (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
            ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ ^ 2 := fun j ↦ by
        have hxj : |x j - z₀ j| < rad := by
          rw [← Real.dist_eq]; exact (dist_le_pi_dist x z₀ j).trans_lt hdist
        have hre_term : ∀ r ∈ Finset.range (Q + 1),
            (1 / 2 : ℝ) ≤ (stdAddChar ((r : ℝ) * (x j - z₀ j))).re := fun r hr ↦ by
          have hr_le : (r : ℝ) ≤ (Q : ℝ) := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have harg : |(r : ℝ) * (x j - z₀ j)| ≤ 1 / 6 := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
            calc (r : ℝ) * |x j - z₀ j| ≤ (Q : ℝ) * rad := by gcongr
              _ = 1 / 6 := by dsimp only [rad]; field_simp [hQ_pos.ne']
          have hθ3 : |2 * Real.pi * ((r : ℝ) * (x j - z₀ j))| ≤ Real.pi / 3 := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((r : ℝ) * (x j - z₀ j))) := by
            rw [← Real.cos_abs, ← Real.cos_pi_div_three]
            exact Real.strictAntiOn_cos.antitoneOn
              ⟨abs_nonneg _, hθ3.trans (by linarith [Real.pi_pos])⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ3
          rw [stdAddChar_eq_exp]
          have heq : 2 * ↑Real.pi * Complex.I * ↑((r : ℝ) * (x j - z₀ j)) =
              ↑(2 * Real.pi * ((r : ℝ) * (x j - z₀ j))) * Complex.I := by
            push_cast; ring
          rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
            add_zero]
          exact hcos_ge
        have hre_sum : ((Q + 1 : ℕ) : ℝ) / 2 ≤
            (∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))).re := by
          rw [Complex.re_sum]
          calc ((Q + 1 : ℕ) : ℝ) / 2
              = ∑ _r ∈ Finset.range (Q + 1), (1 / 2 : ℝ) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ ∑ r ∈ Finset.range (Q + 1), (stdAddChar ((r : ℝ) * (x j - z₀ j))).re :=
                Finset.sum_le_sum hre_term
        have hnorm_ge : ((Q + 1 : ℕ) : ℝ) / 2 ≤
            ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ :=
          hre_sum.trans (Complex.re_le_norm _)
        have hsq_ge : (((Q + 1 : ℕ) : ℝ) / 2) ^ 2 ≤
            ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hnorm_ge 2
        calc (1 / 4 : ℝ) = (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ * (((Q + 1 : ℕ) : ℝ) / 2) ^ 2 := by
              field_simp [hQ1_ne]; ring
          _ ≤ (((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
                ‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ ^ 2 := by
              gcongr
      calc (1 / 4 : ℝ) ^ k = ∏ _j : Fin k, (1 / 4 : ℝ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ F x := Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ hcoord j
    have hlow_int : (1 / 4 : ℝ) ^ k * ((D.card : ℝ)⁻¹ * rad ^ κ₂) ≤ ∫ x, F x ∂μ := by
      have hball_low : (D.card : ℝ)⁻¹ * rad ^ κ₂ ≤ μ.real (Metric.ball z₀ rad) := by
        have h1 : ENNReal.ofReal ((D.card : ℝ)⁻¹ * rad ^ κ₂) ≤ μ (Metric.ball z₀ rad) :=
          (le_cantorLebesgueMeasure_ball hb hD hz₀ hrad_pos hrad_le1).trans
            (measure_mono Set.inter_subset_right)
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp h1
      have hconst : (1 / 4 : ℝ) ^ k * μ.real (Metric.ball z₀ rad) =
          ∫ _x in Metric.ball z₀ rad, (1 / 4 : ℝ) ^ k ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc (1 / 4 : ℝ) ^ k * ((D.card : ℝ)⁻¹ * rad ^ κ₂)
          ≤ (1 / 4 : ℝ) ^ k * μ.real (Metric.ball z₀ rad) := by gcongr
        _ = ∫ _x in Metric.ball z₀ rad, (1 / 4 : ℝ) ^ k ∂μ := hconst
        _ ≤ ∫ x in Metric.ball z₀ rad, F x ∂μ :=
            setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ _))
              hF_int.integrableOn measurableSet_ball hF_ball
        _ ≤ ∫ x, F x ∂μ := setIntegral_le_integral hF_int (Eventually.of_forall hF_nn)
    let R : Finset (Fin k → ℕ) := Fintype.piFinset fun _ : Fin k ↦ Finset.range (Q + 1)
    have hF_expand : ∀ x : Fin k → ℝ, (F x : ℂ) =
        ((((Q + 1 : ℕ) : ℂ) ^ 2)⁻¹) ^ k *
          ∑ r ∈ R, ∑ l ∈ R,
            stdAddChar (dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) z₀) *
              stdAddChar (-dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) x) := by
      intro x
      dsimp only [F]
      push_cast
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hfactor : ∀ j : Fin k,
          (‖∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))‖ : ℂ) ^ 2 =
            ∑ r ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1),
              stdAddChar ((((l : ℤ) - (r : ℤ) : ℤ) : ℝ) * z₀ j) *
                stdAddChar (-((((l : ℤ) - (r : ℤ) : ℤ) : ℝ) * x j)) := fun j ↦ by
        rw [← Complex.mul_conj', starRingEnd_apply]
        have hstar : star (∑ r ∈ Finset.range (Q + 1), stdAddChar ((r : ℝ) * (x j - z₀ j))) =
            ∑ l ∈ Finset.range (Q + 1), star (stdAddChar ((l : ℝ) * (x j - z₀ j))) :=
          map_sum (starRingEnd ℂ) _ _
        rw [hstar, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hconj : star (stdAddChar ((l : ℝ) * (x j - z₀ j))) =
            stdAddChar (-(l : ℝ) * (x j - z₀ j)) := by
          rw [stdAddChar_def, stdAddChar_def, CircleMethod.star_stdExp, neg_mul]
        rw [hconj, ← stdAddChar_add, ← stdAddChar_add]
        congr 1; push_cast; ring
      have hprod_sum :
          (∏ j : Fin k, ∑ r ∈ Finset.range (Q + 1), ∑ l ∈ Finset.range (Q + 1),
            stdAddChar ((((l : ℤ) - (r : ℤ) : ℤ) : ℝ) * z₀ j) *
              stdAddChar (-((((l : ℤ) - (r : ℤ) : ℤ) : ℝ) * x j))) =
          ∑ r ∈ R, ∑ l ∈ R,
            ∏ j : Fin k,
              (stdAddChar ((((l j : ℤ) - (r j : ℤ) : ℤ) : ℝ) * z₀ j) *
                stdAddChar (-((((l j : ℤ) - (r j : ℤ) : ℤ) : ℝ) * x j))) := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.prod_univ_sum]
      simp_rw [hfactor]
      rw [hprod_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hstd_prod : ∀ g : Fin k → ℝ,
          (∏ j : Fin k, stdAddChar (g j)) = stdAddChar (∑ j : Fin k, g j) := fun g ↦ by
        induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
        | empty => simp
        | cons j s hjs ih => rw [Finset.prod_cons, Finset.sum_cons, stdAddChar_add, ih]
      rw [Finset.prod_mul_distrib, hstd_prod, hstd_prod, dotIntReal_def, dotIntReal_def,
        ← Finset.sum_neg_distrib]
    have hint_F_eq : (∫ x, (F x : ℂ) ∂μ) =
        ((((Q + 1 : ℕ) : ℂ) ^ 2)⁻¹) ^ k *
          ∑ r ∈ R, ∑ l ∈ R,
            stdAddChar (dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) z₀) *
              measureFourierCoeff μ (fun j ↦ (l j : ℤ) - (r j : ℤ)) := by
      simp_rw [hF_expand]
      rw [integral_const_mul]
      congr 1
      have hint_term : ∀ r l : Fin k → ℕ, Integrable (fun x : Fin k → ℝ ↦
          stdAddChar (dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) z₀) *
            stdAddChar (-dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) x)) μ := fun r l ↦ by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1
          (Eventually.of_forall fun x ↦ ?_)
        · simp_rw [dotIntReal_def]; fun_prop
        · rw [norm_mul, norm_stdAddChar, norm_stdAddChar, mul_one]
      rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun l _ ↦ hint_term r l]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_finsetSum _ fun l _ ↦ hint_term r l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_const_mul, measureFourierCoeff_eq_integral hμ_supp]
    have hupper_int : ∫ x, F x ∂μ ≤ ((Q : ℝ) ^ k)⁻¹ * (C * (Q : ℝ) ^ ((k : ℝ) - s)) := by
      have hreal : ‖(∫ x, (F x : ℂ) ∂μ)‖ = ∫ x, F x ∂μ := by
        have hint_cast : (∫ x, (F x : ℂ) ∂μ) = ((∫ x, F x ∂μ : ℝ) : ℂ) := integral_ofReal
        rw [hint_cast, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hF_nn)]
      have hcard_R : (R.card : ℝ) = ((Q + 1 : ℕ) : ℝ) ^ k := by
        simp [R]
      have hsum_R : ∀ r ∈ R,
          (∑ l ∈ R, ‖measureFourierCoeff μ (fun j ↦ (l j : ℤ) - (r j : ℤ))‖) ≤
            ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := fun r hr ↦ by
        let φ : (Fin k → ℕ) → (Fin k → ℤ) := fun l j ↦ (l j : ℤ) - (r j : ℤ)
        have hφ_inj : Function.Injective φ := fun l₁ l₂ h ↦ by
          ext j
          have hj := congrFun h j
          dsimp only [φ] at hj
          omega
        calc ∑ l ∈ R, ‖measureFourierCoeff μ (φ l)‖
            = ∑ ξ ∈ R.image φ, ‖measureFourierCoeff μ ξ‖ :=
              (Finset.sum_image (f := fun ξ ↦ ‖measureFourierCoeff μ ξ‖)
                fun _ _ _ _ h ↦ hφ_inj h).symm
          _ ≤ ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
              intro ξ hξ
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hξ
              rw [mem_freqBox_iff]
              refine ⟨Nat.cast_nonneg Q, fun j ↦ ?_⟩
              have hlj : l j ≤ Q :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hl) j))
              have hrj : r j ≤ Q :=
                Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hr) j))
              dsimp only [φ]
              have h1 : (|(l j : ℤ) - (r j : ℤ)| : ℝ) ≤ (Q : ℝ) := by
                have hZ : |(l j : ℤ) - (r j : ℤ)| ≤ (Q : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
                exact_mod_cast hZ
              simpa [Int.cast_abs] using h1
      have hnorm_le : ∫ x, F x ∂μ ≤
          (((Q + 1 : ℕ) : ℝ) ^ k)⁻¹ *
            ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := by
        rw [← hreal, hint_F_eq, norm_mul, norm_pow, norm_inv, norm_pow, Complex.norm_natCast]
        have hdouble :
            ‖∑ r ∈ R, ∑ l ∈ R,
              stdAddChar (dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) z₀) *
                measureFourierCoeff μ (fun j ↦ (l j : ℤ) - (r j : ℤ))‖ ≤
            ((Q + 1 : ℕ) : ℝ) ^ k *
              ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := by
          calc ‖∑ r ∈ R, ∑ l ∈ R,
                  stdAddChar (dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) z₀) *
                    measureFourierCoeff μ (fun j ↦ (l j : ℤ) - (r j : ℤ))‖
              ≤ ∑ r ∈ R, ‖∑ l ∈ R,
                  stdAddChar (dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) z₀) *
                    measureFourierCoeff μ (fun j ↦ (l j : ℤ) - (r j : ℤ))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ r ∈ R, ∑ l ∈ R,
                  ‖measureFourierCoeff μ (fun j ↦ (l j : ℤ) - (r j : ℤ))‖ := by
                refine Finset.sum_le_sum fun r _ ↦ (norm_sum_le _ _).trans ?_
                refine Finset.sum_le_sum fun l _ ↦ ?_
                rw [norm_mul, norm_stdAddChar, one_mul]
            _ ≤ ∑ _r ∈ R, ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ :=
                Finset.sum_le_sum hsum_R
            _ = ((Q + 1 : ℕ) : ℝ) ^ k *
                  ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard_R]
        calc ((((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ k *
              ‖∑ r ∈ R, ∑ l ∈ R,
                stdAddChar (dotIntReal (fun j ↦ (l j : ℤ) - (r j : ℤ)) z₀) *
                  measureFourierCoeff μ (fun j ↦ (l j : ℤ) - (r j : ℤ))‖
            ≤ ((((Q + 1 : ℕ) : ℝ) ^ 2)⁻¹) ^ k *
                (((Q + 1 : ℕ) : ℝ) ^ k *
                  ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖) := by gcongr
          _ = (((Q + 1 : ℕ) : ℝ) ^ k)⁻¹ *
                ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ := by
              rw [inv_pow, ← pow_mul, show 2 * k = k + k by ring, pow_add, mul_inv]
              have hne : ((Q + 1 : ℕ) : ℝ) ^ k ≠ 0 := by positivity
              field_simp [hne]
      have hbox_le : (∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖) ≤
          C * (Q : ℝ) ^ ((k : ℝ) - s) := by
        simpa [Real.rpow_one] using hbound (Q : ℝ) (by exact_mod_cast hQ)
      have hinv_le : (((Q + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ ((Q : ℝ) ^ k)⁻¹ := by
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ hQ_pos.le ?_ k)
        exact_mod_cast Nat.le_succ Q
      calc ∫ x, F x ∂μ
          ≤ (((Q + 1 : ℕ) : ℝ) ^ k)⁻¹ * ∑ ξ ∈ freqBox k (Q : ℝ), ‖measureFourierCoeff μ ξ‖ :=
            hnorm_le
        _ ≤ ((Q : ℝ) ^ k)⁻¹ * (C * (Q : ℝ) ^ ((k : ℝ) - s)) :=
            mul_le_mul hinv_le hbox_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    have hcomb : (1 / 4 : ℝ) ^ k * ((D.card : ℝ)⁻¹ * (6 * (Q : ℝ)) ^ (-κ₂)) ≤
        C * (Q : ℝ) ^ (-s) := by
      have hrad_pow : rad ^ κ₂ = (6 * (Q : ℝ)) ^ (-κ₂) := by
        dsimp only [rad]
        rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      have hrhs_eq : ((Q : ℝ) ^ k)⁻¹ * (C * (Q : ℝ) ^ ((k : ℝ) - s)) = C * (Q : ℝ) ^ (-s) := by
        rw [← Real.rpow_natCast (Q : ℝ) k, ← Real.rpow_neg hQ_pos.le]
        calc (Q : ℝ) ^ (-(k : ℝ)) * (C * (Q : ℝ) ^ ((k : ℝ) - s))
            = C * ((Q : ℝ) ^ (-(k : ℝ)) * (Q : ℝ) ^ ((k : ℝ) - s)) := by ring
          _ = C * (Q : ℝ) ^ (-(k : ℝ) + ((k : ℝ) - s)) := by rw [← Real.rpow_add hQ_pos]
          _ = C * (Q : ℝ) ^ (-s) := by congr 2; ring
      rw [← hrad_pow, ← hrhs_eq]
      exact hlow_int.trans hupper_int
    have hmul4 := mul_le_mul_of_nonneg_left hcomb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k)
    have h4cancel : (4 : ℝ) ^ k * ((1 / 4 : ℝ) ^ k * ((D.card : ℝ)⁻¹ * (6 * (Q : ℝ)) ^ (-κ₂))) =
        (D.card : ℝ)⁻¹ * (6 * (Q : ℝ)) ^ (-κ₂) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [h4cancel, ← mul_assoc] at hmul4
    exact hmul4
  let B : ℝ := (D.card : ℝ) * (6 : ℝ) ^ κ₂ * ((4 : ℝ) ^ k * C)
  have htend : Tendsto (fun Q : ℕ ↦ (Q : ℝ) ^ (s - κ₂)) atTop atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_gt_atTop B))
  let Q : ℕ := max N 1
  have hQ1 : 1 ≤ Q := le_max_right N 1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
  have hgt : B < (Q : ℝ) ^ (s - κ₂) := hN Q (le_max_left N 1)
  have hle := hbound_Q Q hQ1
  rw [Real.mul_rpow (by norm_num) hQ_pos.le] at hle
  have hQ_le : (Q : ℝ) ^ (s - κ₂) ≤ B := by
    have hmul := mul_le_mul_of_nonneg_right hle
      (mul_nonneg (mul_nonneg hD_pos.le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 6) κ₂))
        (Real.rpow_nonneg hQ_pos.le s))
    have hL : (D.card : ℝ)⁻¹ * ((6 : ℝ) ^ (-κ₂) * (Q : ℝ) ^ (-κ₂)) *
        ((D.card : ℝ) * (6 : ℝ) ^ κ₂ * (Q : ℝ) ^ s) = (Q : ℝ) ^ (s - κ₂) := by
      calc (D.card : ℝ)⁻¹ * ((6 : ℝ) ^ (-κ₂) * (Q : ℝ) ^ (-κ₂)) *
              ((D.card : ℝ) * (6 : ℝ) ^ κ₂ * (Q : ℝ) ^ s)
          = ((D.card : ℝ)⁻¹ * (D.card : ℝ)) * ((6 : ℝ) ^ (-κ₂) * (6 : ℝ) ^ κ₂) *
              ((Q : ℝ) ^ (-κ₂) * (Q : ℝ) ^ s) := by ring
        _ = (Q : ℝ) ^ (s - κ₂) := by
            rw [inv_mul_cancel₀ hD_pos.ne', ← Real.rpow_add (by norm_num), neg_add_cancel,
              Real.rpow_zero, one_mul, one_mul, ← Real.rpow_add hQ_pos]
            congr 1; ring
    have hR : (4 : ℝ) ^ k * C * (Q : ℝ) ^ (-s) *
        ((D.card : ℝ) * (6 : ℝ) ^ κ₂ * (Q : ℝ) ^ s) = B := by
      dsimp only [B]
      calc (4 : ℝ) ^ k * C * (Q : ℝ) ^ (-s) *
              ((D.card : ℝ) * (6 : ℝ) ^ κ₂ * (Q : ℝ) ^ s)
          = (D.card : ℝ) * (6 : ℝ) ^ κ₂ * ((4 : ℝ) ^ k * C) *
              ((Q : ℝ) ^ (-s) * (Q : ℝ) ^ s) := by ring
        _ = (D.card : ℝ) * (6 : ℝ) ^ κ₂ * ((4 : ℝ) ^ k * C) := by
            rw [← Real.rpow_add hQ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hL, hR] at hmul
    exact hmul
  linarith

/-- **Genuine-carrier sharpness of Theorem 1.15**: for every
dimension $k \ge 1$ and every $\varepsilon > 0$, there exists a proper missing-digit fractal
$\mathcal{K}_{b, \mathcal{D}} \subseteq [0, 1]^k$ ($b \ge 4$) whose Cantor–Lebesgue measure
$\mu_{b, \mathcal{D}}$ satisfies the weak $\ell^1$ Fourier dimension hypothesis
$\dim_{\ell^1}(\mu_{b, \mathcal{D}}) > k - \frac{k}{k + 1}$, yet Eq. (5.2)
fails at $t = \frac{1}{k} + \frac{\varepsilon}{2} < \frac{1}{k} + \varepsilon$ for
$\kappa = \dim_{\ell^1}(\mu_{b, \mathcal{D}})$. Thus Eq. (5.2) in the proof of
Theorem 1.15 requires $\varepsilon$ to depend on $\mathcal{K}$. -/
theorem exists_missingDigitFractal_not_firstTermDominates {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (b : ℕ), 4 ≤ b ∧ ∃ (D : Finset (Fin k → Fin b)), D.Nonempty ∧
      IsProperMissingDigitFractal (missingDigitFractal D) ∧
      (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D) ∧
      let κ := fourierL1Dim (cantorLebesgueMeasure D)
      let t := 1 / (k : ℝ) + ε / 2
      t < 1 / (k : ℝ) + ε ∧
      ¬∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
        (n : ℝ) ^ k * ((n : ℝ) ^ (-(t + 1))) ^ κ ≤ C * (n : ℝ) * ((n : ℝ) ^ (-t)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let t : ℝ := 1 / (k : ℝ) + ε / 2
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  let κ_crit : ℝ := (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1)
  let κ_lim : ℝ := (k : ℝ) - 1 / (t + 1)
  have hcrit_lt_lim : κ_crit < κ_lim := by
    dsimp only [κ_crit, κ_lim, t]
    have h1 : (k : ℝ) / ((k : ℝ) + 1) > 1 / (1 / (k : ℝ) + ε / 2 + 1) := by
      rw [gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h2 : (1 / (k : ℝ) + ε / 2 + 1) * (k : ℝ) = (k : ℝ) + 1 + ε * (k : ℝ) / 2 := by
        field_simp [hk_pos.ne']; ring
      nlinarith [mul_pos hε hk_pos]
    linarith
  have hlim_lt_k : κ_lim < (k : ℝ) := by
    dsimp only [κ_lim]; linarith [div_pos one_pos (by linarith : 0 < t + 1)]
  let δ : ℝ := min (κ_lim - κ_crit) ((k : ℝ) / ((k : ℝ) + 1)) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact half_pos (lt_min (sub_pos.mpr hcrit_lt_lim) (by positivity))
  let α : ℝ := 1 - (k : ℝ) / ((k : ℝ) + 1) + δ
  have hα_pos : 0 < α := by
    have h1 : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by
    dsimp only [α, δ]
    have hle : min (κ_lim - κ_crit) ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) :=
      min_le_right _ _
    linarith [div_pos hk_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  -- Choose base b large enough that the box-bound error and rounding error fit inside δ / 2.
  have herr_tend : Tendsto
      (fun b : ℕ ↦ (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ)) atTop (𝓝 0) := by
    have hlog_atTop : Tendsto (fun b : ℕ ↦ Real.log (b : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hsqrt_atTop := Real.tendsto_sqrt_atTop.comp hlog_atTop
    have hupper : Tendsto (fun b : ℕ ↦
        (k : ℝ) * Real.log 2 / Real.log (b : ℝ) +
          (2 * (k : ℝ)) / Real.sqrt (Real.log (b : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlog_atTop).add
        (tendsto_const_nhds.div_atTop hsqrt_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · refine (eventually_ge_atTop 4).mono fun b hb ↦ ?_
      have hlogb_gt1 : 1 < Real.log (b : ℝ) := by
        have h3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
        exact one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) h3)
      have h2L : 1 ≤ 2 * Real.log (b : ℝ) := by linarith
      exact div_nonneg (mul_nonneg hk_pos.le (Real.log_nonneg h2L)) (by linarith)
    · refine (eventually_ge_atTop 4).mono fun b hb ↦ ?_
      let L : ℝ := Real.log (b : ℝ)
      have hL_gt1 : 1 < L := by
        have h3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
        exact one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) h3)
      have hL_pos : 0 < L := by linarith
      have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
      have hlogL_le : Real.log L ≤ 2 * Real.sqrt L := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_pos, Real.log_sqrt hL_pos.le]
      have hnum : (k : ℝ) * Real.log (2 * L) ≤
          (k : ℝ) * Real.log 2 + 2 * (k : ℝ) * Real.sqrt L := by
        rw [Real.log_mul (by norm_num) hL_pos.ne']
        nlinarith
      have hsq : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_pos.le).symm
      refine (div_le_div_of_nonneg_right hnum hL_pos.le).trans_eq ?_
      rw [add_div]; congr 1
      exact (congrArg (fun d ↦ 2 * (k : ℝ) * Real.sqrt L / d) hsq).trans
        (mul_div_mul_right (2 * (k : ℝ)) (Real.sqrt L) hsqrt_pos.ne')
  obtain ⟨B₁, hB₁⟩ :=
    Filter.eventually_atTop.mp ((tendsto_order.mp herr_tend).2 (δ / 2) (half_pos hδ_pos))
  have hpow_tend : Tendsto (fun b : ℕ ↦ (b : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have hpow_diff_tend : Tendsto (fun b : ℕ ↦ (b : ℝ) ^ (1 - α)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hα_lt1)).comp tendsto_natCast_atTop_atTop
  obtain ⟨B₂, hB₂⟩ := Filter.eventually_atTop.mp
    (hpow_tend.eventually (Filter.eventually_gt_atTop (4 / (1 - Real.exp (-(δ / 2))))))
  obtain ⟨B₃, hB₃⟩ := Filter.eventually_atTop.mp
    (hpow_diff_tend.eventually (Filter.eventually_gt_atTop 2))
  let b : ℕ := max 4 (max B₁ (max B₂ (max B₃ 10)))
  have hb4 : 4 ≤ b := le_max_left _ _
  have hbB₁ : B₁ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hbB₂ : B₂ ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hbB₃ : B₃ ≤ b :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlogb_gt1 : (1 : ℝ) < Real.log (b : ℝ) := by
    have h3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
    exact one_lt_log_three'.trans_le (Real.log_le_log (by norm_num) h3)
  have hlogb_pos : 0 < Real.log (b : ℝ) := by linarith
  have h1sub_pos : 0 < 1 - Real.exp (-(δ / 2)) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hδ_pos))]
  have hbα_gt : 4 / (1 - Real.exp (-(δ / 2))) < (b : ℝ) ^ α := hB₂ b hbB₂
  have hbα_gt4 : 4 < (b : ℝ) ^ α := by
    have h1 : 1 - Real.exp (-(δ / 2)) < 1 := by linarith [Real.exp_pos (-(δ / 2))]
    have h2 : 4 < 4 / (1 - Real.exp (-(δ / 2))) := by
      rw [lt_div_iff₀ h1sub_pos]; linarith
    linarith
  let a : ℕ := ⌊(b : ℝ) ^ α⌋₊
  have ha_ge2 : 2 ≤ a := by
    have h3 : 3 ≤ a := Nat.le_floor (by norm_num; linarith)
    omega
  have ha_le_pow : (a : ℝ) ≤ (b : ℝ) ^ α := Nat.floor_le (by positivity)
  have hpow_lt_a1 : (b : ℝ) ^ α - 1 < (a : ℝ) := by
    linarith [Nat.lt_floor_add_one ((b : ℝ) ^ α)]
  have ha_lt_b : a < b := by
    have hba : 2 < (b : ℝ) ^ (1 - α) := hB₃ b hbB₃
    have hmul : (b : ℝ) ^ α * (b : ℝ) ^ (1 - α) = (b : ℝ) := by
      rw [← Real.rpow_add hb_pos, add_sub_cancel, Real.rpow_one]
    have hlt_R : (a : ℝ) < (b : ℝ) := by
      have : (b : ℝ) ^ α < (b : ℝ) := by nlinarith [Real.rpow_pos_of_pos hb_pos α]
      linarith
    exact_mod_cast hlt_R
  let j₀ : Fin k := ⟨0, hk⟩
  let aVec : Fin k → ℝ := fun _ ↦ 0
  let cVec : Fin k → ℝ := fun j ↦ if j = j₀ then ((a - 1 : ℕ) : ℝ) else ((b - 1 : ℕ) : ℝ)
  let D : Finset (Fin k → Fin b) :=
    Finset.univ.filter fun d : Fin k → Fin b ↦
      ∀ r : Fin k, aVec r ≤ ((d r : ℕ) : ℝ) ∧ ((d r : ℕ) : ℝ) ≤ cVec r
  have hD_pi : D = Fintype.piFinset fun j : Fin k ↦
      if j = j₀ then Finset.univ.filter (fun x : Fin b ↦ x.1 < a) else Finset.univ := by
    ext d
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, aVec, cVec]
    refine forall_congr' fun j ↦ ?_
    split_ifs with hj
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hle : (d j : ℕ) ≤ a - 1 := by exact_mod_cast h.2
        omega
      · intro h
        refine ⟨Nat.cast_nonneg _, ?_⟩
        have hle : (d j : ℕ) ≤ a - 1 := by omega
        exact_mod_cast hle
    · constructor
      · intro _; exact Finset.mem_univ _
      · intro _
        refine ⟨Nat.cast_nonneg _, ?_⟩
        have hlt := (d j).isLt
        have hle : (d j : ℕ) ≤ b - 1 := by omega
        exact_mod_cast hle
  have hcard_lt : (Finset.univ.filter (fun x : Fin b ↦ x.1 < a)).card = a := by
    have heq : Finset.univ.filter (fun x : Fin b ↦ x.1 < a) =
        (Finset.range a).attach.image fun n ↦ ⟨n.1, (Finset.mem_range.mp n.2).trans ha_lt_b⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and]
      constructor
      · intro hx
        exact ⟨⟨x.1, Finset.mem_range.mpr hx⟩, Fin.ext rfl⟩
      · rintro ⟨⟨n, hn⟩, rfl⟩
        exact Finset.mem_range.mp hn
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      exact Subtype.ext (congrArg Fin.val hxy)
  have hD_card : D.card = a * b ^ (k - 1) := by
    rw [hD_pi, Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    simp only [ite_true, hcard_lt]
    congr 1
    have hprod : (∏ x ∈ Finset.univ.erase j₀,
        (if x = j₀ then Finset.univ.filter (fun y : Fin b ↦ y.1 < a) else Finset.univ).card) =
        ∏ _x ∈ Finset.univ.erase j₀, b := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj),
        Finset.card_univ, Fintype.card_fin]
    rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin]
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by
    rw [hD_card]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hD_proper : IsProperMissingDigitFractal (missingDigitFractal D) := by
    rw [isProperMissingDigitFractal_missingDigitFractal_iff_card (by omega), hD_card]
    refine ⟨?_, ?_⟩
    · have h1 : 1 ≤ b ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · calc a * b ^ (k - 1) < b * b ^ (k - 1) := Nat.mul_lt_mul_of_pos_right ha_lt_b (by positivity)
        _ = b ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hdim_upper : missingDigitDim b D ≤ ((k : ℝ) - 1) + α := by
    rw [missingDigitDim_def, hD_card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by exact_mod_cast (by omega : a ≠ 0)) (by positivity), Real.log_pow,
      add_div, mul_div_cancel_right₀ _ hlogb_pos.ne']
    have hlog_a : Real.log (a : ℝ) / Real.log (b : ℝ) ≤ α := by
      rw [div_le_iff₀ hlogb_pos]
      have h1 : Real.log (a : ℝ) ≤ Real.log ((b : ℝ) ^ α) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) ha_le_pow
      rwa [Real.log_rpow hb_pos] at h1
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk]
    rw [hkm1]; linarith
  have hdim_lower : ((k : ℝ) - 1) + α - δ / 2 < missingDigitDim b D := by
    rw [missingDigitDim_def, hD_card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by exact_mod_cast (by omega : a ≠ 0)) (by positivity), Real.log_pow,
      add_div, mul_div_cancel_right₀ _ hlogb_pos.ne']
    have hratio : Real.exp (-(δ / 2)) < (a : ℝ) / (b : ℝ) ^ α := by
      have h1 : 1 / (b : ℝ) ^ α < 1 - Real.exp (-(δ / 2)) := by
        have h4 : 4 / (b : ℝ) ^ α < 1 - Real.exp (-(δ / 2)) := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos hb_pos α)]
          have := (div_lt_iff₀ h1sub_pos).mp hbα_gt
          linarith
        have hpos : 0 < (b : ℝ) ^ α := Real.rpow_pos_of_pos hb_pos α
        have : 1 / (b : ℝ) ^ α ≤ 4 / (b : ℝ) ^ α := by gcongr; norm_num
        linarith
      have h2 : 1 - 1 / (b : ℝ) ^ α < (a : ℝ) / (b : ℝ) ^ α := by
        rw [sub_lt_iff_lt_add, ← add_div, one_lt_div (Real.rpow_pos_of_pos hb_pos α)]
        linarith
      linarith
    have hlog_a : α - δ / 2 < Real.log (a : ℝ) / Real.log (b : ℝ) := by
      have h1 : -(δ / 2) < Real.log ((a : ℝ) / (b : ℝ) ^ α) := by
        rw [← Real.log_exp (-(δ / 2))]
        exact Real.log_lt_log (Real.exp_pos _) hratio
      rw [Real.log_div (by exact_mod_cast (by omega : a ≠ 0)) (Real.rpow_pos_of_pos hb_pos α).ne',
        Real.log_rpow hb_pos] at h1
      have h2 : -(δ / 2) * Real.log (b : ℝ) < Real.log (a : ℝ) - α * Real.log (b : ℝ) := by
        nlinarith [half_pos hδ_pos]
      rw [lt_div_iff₀ hlogb_pos]
      linarith
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk]
    rw [hkm1]; linarith
  have hκ_ge : missingDigitDim b D -
      (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) ≤
      fourierL1Dim (cantorLebesgueMeasure D) :=
    fourierL1Dim_cantorLebesgueMeasure_box_ge hb4 aVec cVec hD_ne rfl
  have hκ_le : fourierL1Dim (cantorLebesgueMeasure D) ≤ missingDigitDim b D :=
    fourierL1Dim_cantorLebesgueMeasure_le_missingDigitDim (by omega) hD_ne
  have hκ_weak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D) := by
    have herr : (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) < δ / 2 :=
      hB₁ b hbB₁
    dsimp only [α] at hdim_lower
    linarith
  have hκ_lt_lim : fourierL1Dim (cantorLebesgueMeasure D) < κ_lim := by
    have hle : δ ≤ (κ_lim - κ_crit) / 2 := by
      dsimp only [δ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h1 : ((k : ℝ) - 1) + α = κ_crit + δ := by dsimp only [α, κ_crit]; ring
    linarith [hκ_le, hdim_upper, hcrit_lt_lim]
  have hκ_lt_k : fourierL1Dim (cantorLebesgueMeasure D) < (k : ℝ) := hκ_lt_lim.trans hlim_lt_k
  have ht_gt : 1 / ((k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D)) - 1 < t := by
    have hdiff_pos : 0 < (k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D) := sub_pos.mpr hκ_lt_k
    have h1 : 1 / (t + 1) < (k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D) := by
      dsimp only [κ_lim] at hκ_lt_lim; linarith
    have h2 : 1 / ((k : ℝ) - fourierL1Dim (cantorLebesgueMeasure D)) < t + 1 := by
      rw [div_lt_iff₀ hdiff_pos]
      have h3 := (div_lt_iff₀ (by linarith : 0 < t + 1)).mp h1
      linarith
    linarith
  refine ⟨b, hb4, D, hD_ne, hD_proper, hκ_weak, by linarith,
    not_firstTermDominates_of_gt hκ_lt_k ht_gt⟩

end Papers.arxiv_2412_12070
