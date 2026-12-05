module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.DirichletCharacterization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scale-Only and Shift-Only Invariant Families and Exponent-Range Witnesses

Formalization of the closing Section 5 discussion (`main.tex`, lines 1387–1435) of Frank Redig
and Berend van Tol, *"Non-equilibrium steady states with a spatial Markov structure"*
(`arXiv:2411.11425v1`), together with negative-exponent and kernel-covariance witnesses for
Theorem 5.3, under standard Lean axioms:

* **General covariance propagation**: scale or shift covariance of a generating kernel `g`
  implies `IsScaleInvariant (kernelFamilyOfG g)` or `IsShiftInvariant (kernelFamilyOfG g)` at all
  orders `n ≥ 1`.
* **Scale-only invariant generating densities** (`scaleKernel σ φ`): algebraic recovery
  $g(a, \theta) = (a \vee \theta)^\sigma \varphi((a \wedge \theta)/(a \vee \theta))$, one-site
  density formula matching `main.tex:1407`, validity of `IsTwoSidedMarkov`, `IsSymmetricFamily`,
  and `IsScaleInvariant`, and a concrete scale-invariant witness failing shift invariance.
* **Shift-only invariant generating densities** (`shiftKernel u φ`): algebraic recovery
  $g(a, \theta) = e^{u(a \wedge \theta)} \varphi(|\theta - a|)$, one-site density formula matching
  `main.tex:1430`, validity of `IsTwoSidedMarkov`, `IsSymmetricFamily`, and `IsShiftInvariant`, and
  a concrete shift-invariant witness `shiftKernel 1 (fun _ ↦ 1)` failing `IsScaleInvariant`
  (refuting `main.tex:1434`'s `"indeed scale invariant"` slip).
* **Negative-exponent witness (`-1 < σ < 0`) and kernel-covariance witness**:
  `orderedDirichletFamily (1 / 2)` satisfies every hypothesis of Theorem 5.3 with
  `σ = -1 / 2 < 0` and cannot coincide with `orderedDirichletFamily s` for any `s ≥ 1` (`σ ≥ 0`),
  and `orderedDirichletFamily 2` with `g(u, v) = |u - v|` provides an unconditional joint witness
  for `dirichlet_kernel_eq_rpow_of_scale_shift`.

## Source correspondence & notes

* Section 5 closing discussion (`main.tex`, lines 1387–1435): `scaleKernel`,
  `eq_scaleKernel_of_scale_cov`, `oneSite_kernelFamilyOfG_scaleKernel_eq`,
  `isTwoSidedMarkov_symmetric_scaleInvariant_scaleKernel`,
  `exists_scaleInvariant_not_shiftInvariant`, `shiftKernel`, `eq_shiftKernel_of_shift_cov`,
  `oneSite_kernelFamilyOfG_shiftKernel_eq`,
  `isTwoSidedMarkov_symmetric_shiftInvariant_shiftKernel`,
  `exists_shiftInvariant_not_scaleInvariant`.
* Source notes (see `Papers/arxiv_2411_11425/README.md`, `## Formalization Notes`): in
  `main.tex:1421`, shift invariance defines $\varphi(x) := g(1, x)$ on $(0, 1]$ instead of
  evaluating at `0` (`g 0 x`) or shifting to `1` (`g 1 (1 + d)`); at `main.tex:1430`, the indicator
  $\mathds{1}(\theta \in I_{a,b})$ is omitted; at `main.tex:1434`, `"scale invariant"` is written
  for `"shift invariant"` (`exists_shiftInvariant_not_scaleInvariant`); and at `main.tex:1258`,
  $\sigma \in \mathbb{R}^+$ omits $-1 < \sigma \le 0$
  (`exists_neg_rpow_orderedDirichlet_scale_shift_invariant`).
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory
open scoped ENNReal

/-! ### Change-of-variables and general invariance propagation for `kernelFamilyOfG` -/

private lemma smul_mem_orderedSimplex_iff' {n : ℕ} {a b γ : ℝ} (hγ : 0 < γ) {θ : Fin n → ℝ} :
    (fun i ↦ γ * θ i) ∈ orderedSimplex n (γ * a) (γ * b) ↔ θ ∈ orderedSimplex n a b := by
  have hu (x : ℝ) : γ * x ∈ Set.uIoo (γ * a) (γ * b) ↔ x ∈ Set.uIoo a b := by
    simp_rw [Set.uIoo, ← mul_min_of_nonneg _ _ hγ.le, ← mul_max_of_nonneg _ _ hγ.le,
      Set.mem_Ioo, mul_lt_mul_iff_right₀ hγ]
  simp [mem_orderedSimplex, hu, StrictMono, StrictAnti, mul_lt_mul_iff_right₀ hγ]

private lemma add_mem_orderedSimplex_iff' {n : ℕ} {a b γ : ℝ} {θ : Fin n → ℝ} :
    (fun i ↦ θ i + γ) ∈ orderedSimplex n (a + γ) (b + γ) ↔ θ ∈ orderedSimplex n a b := by
  have hu (x : ℝ) : x + γ ∈ Set.uIoo (a + γ) (b + γ) ↔ x ∈ Set.uIoo a b := by
    simp [Set.uIoo, min_add_add_right, max_add_add_right]
  simp [mem_orderedSimplex, hu, StrictMono, StrictAnti]

private lemma boundaryCoord_smul' {n : ℕ} (γ a b : ℝ) (θ : Fin n → ℝ) (i : Fin (n + 2)) :
    boundaryCoord (γ * a) (γ * b) (fun k ↦ γ * θ k) i = γ * boundaryCoord a b θ i := by
  rw [boundaryCoord_def, boundaryCoord_def]; dsimp only; split_ifs <;> rfl

private lemma boundaryCoord_add' {n : ℕ} (γ a b : ℝ) (θ : Fin n → ℝ) (i : Fin (n + 2)) :
    boundaryCoord (a + γ) (b + γ) (fun k ↦ θ k + γ) i = boundaryCoord a b θ i + γ := by
  rw [boundaryCoord_def, boundaryCoord_def]; dsimp only; split_ifs <;> rfl

private lemma boundaryCoord_pos_of_mem_orderedSimplex {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {θ : Fin n → ℝ} (hθ : θ ∈ orderedSimplex n a b) (i : Fin (n + 2)) :
    0 < boundaryCoord a b θ i := by
  rw [boundaryCoord_def]; dsimp only; split_ifs
  · exact ha
  · exact hb
  · exact lt_trans (lt_min ha hb) ((mem_orderedSimplex.mp hθ).1 _).1

private lemma min_lt_boundaryCoord_of_mem {n : ℕ} {a b : ℝ} {θ : Fin n → ℝ}
    (hθ : θ ∈ orderedSimplex n a b) (i : Fin (n + 2)) :
    min a b ≤ boundaryCoord a b θ i := by
  rw [boundaryCoord_def]; dsimp only; split_ifs
  · exact min_le_left a b
  · exact min_le_right a b
  · exact ((mem_orderedSimplex.mp hθ).1 _).1.le

private noncomputable def scaleEquiv (n : ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun θ i := γ * θ i
  invFun θ i := γ⁻¹ * θ i
  left_inv θ := by ext i; simp [hγ]
  right_inv θ := by ext i; simp [hγ]
  measurable_toFun := Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)
  measurable_invFun := Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i)

private lemma map_scaleEquiv_volume (n : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    (volume : Measure (Fin n → ℝ)).map (scaleEquiv n hγ.ne') =
      (ENNReal.ofReal γ⁻¹ ^ n) • (volume : Measure (Fin n → ℝ)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal γ⁻¹
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hγ)).ne'
  have hpi : (c ^ n)⁻¹ • ((volume : Measure (Fin n → ℝ)).map (scaleEquiv n hγ.ne')) =
      (volume : Measure (Fin n → ℝ)) := by
    rw [volume_pi]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [smul_apply, Measure.map_apply (scaleEquiv n hγ.ne').measurable
      (MeasurableSet.univ_pi hs)]
    have hpre : scaleEquiv n hγ.ne' ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i ↦ (fun x : ℝ ↦ γ • x) ⁻¹' s i := by
      ext θ; simp [scaleEquiv, smul_eq_mul]
    rw [hpre, Measure.pi_pi]
    have hcoord (i : Fin n) : volume ((fun x : ℝ ↦ γ • x) ⁻¹' s i) = c * volume (s i) := by
      rw [Measure.addHaar_preimage_smul volume hγ.ne' (s i)]
      simp [c, abs_of_pos hγ, abs_inv]
    simp_rw [hcoord, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero n hc0)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), one_mul]
  calc (volume : Measure (Fin n → ℝ)).map (scaleEquiv n hγ.ne')
      = (c ^ n * (c ^ n)⁻¹) • ((volume : Measure (Fin n → ℝ)).map (scaleEquiv n hγ.ne')) := by
        rw [ENNReal.mul_inv_cancel (pow_ne_zero n hc0) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
          one_smul]
    _ = (c ^ n) • ((c ^ n)⁻¹ • ((volume : Measure (Fin n → ℝ)).map (scaleEquiv n hγ.ne'))) :=
        mul_smul _ _ _
    _ = (ENNReal.ofReal γ⁻¹ ^ n) • (volume : Measure (Fin n → ℝ)) := by rw [hpi]

private lemma integral_comp_scale {n : ℕ} {γ : ℝ} (hγ : 0 < γ) (F : (Fin n → ℝ) → ℝ) :
    (∫ φ : Fin n → ℝ, F φ) = γ ^ n * ∫ θ : Fin n → ℝ, F (fun i ↦ γ * θ i) := by
  let e := scaleEquiv n hγ.ne'
  have hmap := e.measurableEmbedding.integral_map (μ := (volume : Measure (Fin n → ℝ))) F
  rw [map_scaleEquiv_volume n hγ, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hγ.le), inv_pow, smul_eq_mul] at hmap
  have hmul : (γ ^ n)⁻¹ * ∫ φ : Fin n → ℝ, F φ = ∫ θ : Fin n → ℝ, F (fun i ↦ γ * θ i) := hmap
  calc ∫ φ : Fin n → ℝ, F φ = γ ^ n * ((γ ^ n)⁻¹ * ∫ φ : Fin n → ℝ, F φ) := by
        rw [mul_inv_cancel_left₀ (pow_pos hγ n).ne']
    _ = γ ^ n * ∫ θ : Fin n → ℝ, F (fun i ↦ γ * θ i) := by rw [hmul]

/-- Scale covariance of a jointly measurable kernel `g` implies
`IsScaleInvariant (kernelFamilyOfG g)` at all orders `n ≥ 1`. -/
theorem isScaleInvariant_kernelFamilyOfG_of_cov {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hcov : ∀ {γ : ℝ}, 0 < γ → ∃ c : ℝ, c ≠ 0 ∧
      ∀ {u v : ℝ}, 0 < u → 0 < v → g (γ * u) (γ * v) = c * g u v) :
    IsScaleInvariant (kernelFamilyOfG g) := by
  rw [isScaleInvariant_iff]; intro n hn a b γ ha hb hab hγ θ hθ
  obtain ⟨c, hc0, hc⟩ := hcov hγ
  have hθ' := (smul_mem_orderedSimplex_iff' hγ).mpr hθ
  rw [kernelFamilyOfG_of_mem g hn hθ, kernelFamilyOfG_of_mem g hn hθ']
  have hK : ∀ {φ : Fin n → ℝ}, φ ∈ orderedSimplex n a b →
      simplexKernelProd g n (γ * a) (γ * b) (fun i ↦ γ * φ i) =
        c ^ (n + 1) * simplexKernelProd g n a b φ := fun {φ} hφ ↦ by
    rw [simplexKernelProd_def, simplexKernelProd_def]
    simp_rw [boundaryCoord_smul']
    have hterm (i : Fin (n + 1)) :
        g (γ * boundaryCoord a b φ i.castSucc) (γ * boundaryCoord a b φ i.succ) =
          c * g (boundaryCoord a b φ i.castSucc) (boundaryCoord a b φ i.succ) :=
      hc (boundaryCoord_pos_of_mem_orderedSimplex ha hb hφ _)
        (boundaryCoord_pos_of_mem_orderedSimplex ha hb hφ _)
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hZ : simplexPartition g n (γ * a) (γ * b) =
      γ ^ n * (c ^ (n + 1) * simplexPartition g n a b) := by
    let F : (Fin n → ℝ) → ℝ :=
      (orderedSimplex n (γ * a) (γ * b)).indicator (simplexKernelProd g n (γ * a) (γ * b))
    have hFm : Measurable F := by
      have hK_m : Measurable (fun φ : Fin n → ℝ ↦ simplexKernelProd g n (γ * a) (γ * b) φ) := by
        simp_rw [simplexKernelProd_def]
        exact Finset.univ.measurable_prod fun i _ ↦ hg.comp (Measurable.prodMk
          (by simp only [boundaryCoord_def]; split_ifs <;> fun_prop)
          (by simp only [boundaryCoord_def]; split_ifs <;> fun_prop))
      exact hK_m.indicator (measurableSet_orderedSimplex n (γ * a) (γ * b))
    rw [simplexPartition_def, ← integral_indicator (measurableSet_orderedSimplex n (γ * a) (γ * b)),
      integral_comp_scale hγ F]
    congr 1
    have hfun : (fun φ : Fin n → ℝ ↦ F (fun i ↦ γ * φ i)) =
        fun φ ↦ c ^ (n + 1) * (orderedSimplex n a b).indicator (simplexKernelProd g n a b) φ := by
      ext φ; dsimp only [F]; by_cases hφ : φ ∈ orderedSimplex n a b
      · rw [Set.indicator_of_mem ((smul_mem_orderedSimplex_iff' hγ).mpr hφ),
          Set.indicator_of_mem hφ, hK hφ]
      · rw [Set.indicator_of_notMem (fun h ↦ hφ ((smul_mem_orderedSimplex_iff' hγ).mp h)),
          Set.indicator_of_notMem hφ, mul_zero]
    rw [hfun, integral_const_mul, integral_indicator (measurableSet_orderedSimplex n a b),
      ← simplexPartition_def]
  rw [hZ, hK hθ]
  have hpow : γ ^ n ≠ 0 := (pow_pos hγ n).ne'
  have hcpow : c ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hc0
  rw [mul_inv, mul_inv]
  field_simp [hpow, hcpow]

/-- Shift covariance of a kernel `g` on `(0, ∞)²` implies `IsShiftInvariant (kernelFamilyOfG g)` at
all orders `n ≥ 1`. -/
theorem isShiftInvariant_kernelFamilyOfG_of_cov {g : ℝ → ℝ → ℝ}
    (hcov : ∀ {z γ : ℝ}, 0 < z → -z < γ → ∃ c : ℝ, c ≠ 0 ∧
      ∀ {u v : ℝ}, z ≤ u → z ≤ v → g (u + γ) (v + γ) = c * g u v) :
    IsShiftInvariant (kernelFamilyOfG g) := by
  rw [isShiftInvariant_iff]; intro n hn a b γ ha hb hab hγ θ hθ
  have hm_pos : 0 < min a b := lt_min ha hb
  obtain ⟨c, hc0, hc⟩ := hcov hm_pos hγ
  have hθ' := (add_mem_orderedSimplex_iff' (γ := γ)).mpr hθ
  rw [kernelFamilyOfG_of_mem g hn hθ, kernelFamilyOfG_of_mem g hn hθ']
  have hK : ∀ {φ : Fin n → ℝ}, φ ∈ orderedSimplex n a b →
      simplexKernelProd g n (a + γ) (b + γ) (fun i ↦ φ i + γ) =
        c ^ (n + 1) * simplexKernelProd g n a b φ := fun {φ} hφ ↦ by
    rw [simplexKernelProd_def, simplexKernelProd_def]
    simp_rw [boundaryCoord_add']
    have hterm (i : Fin (n + 1)) :
        g (boundaryCoord a b φ i.castSucc + γ) (boundaryCoord a b φ i.succ + γ) =
          c * g (boundaryCoord a b φ i.castSucc) (boundaryCoord a b φ i.succ) :=
      hc (min_lt_boundaryCoord_of_mem hφ _) (min_lt_boundaryCoord_of_mem hφ _)
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hZ : simplexPartition g n (a + γ) (b + γ) = c ^ (n + 1) * simplexPartition g n a b := by
    rw [simplexPartition_def, ← integral_indicator (measurableSet_orderedSimplex n (a + γ) (b + γ)),
      ← integral_add_right_eq_self _ (fun _ : Fin n ↦ γ)]
    have hfun : (fun φ : Fin n → ℝ ↦ (orderedSimplex n (a + γ) (b + γ)).indicator
          (simplexKernelProd g n (a + γ) (b + γ)) (φ + fun _ ↦ γ)) =
        fun φ ↦ c ^ (n + 1) * (orderedSimplex n a b).indicator (simplexKernelProd g n a b) φ := by
      ext φ
      change (orderedSimplex n (a + γ) (b + γ)).indicator
          (simplexKernelProd g n (a + γ) (b + γ)) (fun i ↦ φ i + γ) = _
      by_cases hφ : φ ∈ orderedSimplex n a b
      · rw [Set.indicator_of_mem ((add_mem_orderedSimplex_iff' (γ := γ)).mpr hφ),
          Set.indicator_of_mem hφ, hK hφ]
      · rw [Set.indicator_of_notMem (fun h ↦ hφ ((add_mem_orderedSimplex_iff' (γ := γ)).mp h)),
          Set.indicator_of_notMem hφ, mul_zero]
    rw [hfun, integral_const_mul, integral_indicator (measurableSet_orderedSimplex n a b),
      ← simplexPartition_def]
  rw [hZ, hK hθ]
  have hcpow : c ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hc0
  rw [mul_inv]
  field_simp [hcpow]

/-! ### Scale-only invariant generating densities (`main.tex:1390–1410`) -/

/-- General scale-covariant symmetric generating kernel
$g_{\sigma, \varphi}(u, v) := (u \vee v)^\sigma \varphi((u \wedge v)/(u \vee v))$
from `main.tex:1401`. -/
noncomputable def scaleKernel (σ : ℝ) (φ : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (max u v) ^ σ * φ (min u v / max u v)

theorem scaleKernel_def (σ : ℝ) (φ : ℝ → ℝ) (u v : ℝ) :
    scaleKernel σ φ u v = (max u v) ^ σ * φ (min u v / max u v) := by rfl

/-- Symmetry `scaleKernel σ φ u v = scaleKernel σ φ v u`. -/
theorem scaleKernel_symm (σ : ℝ) (φ : ℝ → ℝ) (u v : ℝ) :
    scaleKernel σ φ u v = scaleKernel σ φ v u := by
  simp only [scaleKernel_def, max_comm u v, min_comm u v]

/-- Scaling covariance of `scaleKernel σ φ` on `(0, ∞)²`. -/
theorem scaleKernel_smul (σ : ℝ) (φ : ℝ → ℝ) {γ u v : ℝ} (hγ : 0 < γ) (hu : 0 < u) (_hv : 0 < v) :
    scaleKernel σ φ (γ * u) (γ * v) = γ ^ σ * scaleKernel σ φ u v := by
  have hm : 0 < max u v := lt_of_lt_of_le hu (le_max_left u v)
  rw [scaleKernel_def, scaleKernel_def, ← mul_max_of_nonneg _ _ hγ.le,
    ← mul_min_of_nonneg _ _ hγ.le, Real.mul_rpow hγ.le hm.le,
    mul_div_mul_left _ _ hγ.ne', mul_assoc]

/-- Algebraic recovery (`main.tex:1398–1402`): any symmetric kernel on `(0, ∞)²` with
$g(\gamma a, \gamma \theta) = \gamma^\sigma g(a, \theta)$ equals `scaleKernel σ (g 1)` on
`(0, ∞)²`. -/
theorem eq_scaleKernel_of_scale_cov {g : ℝ → ℝ → ℝ} {σ : ℝ}
    (hsym : ∀ {u v : ℝ}, 0 < u → 0 < v → g u v = g v u)
    (hcov : ∀ {γ a θ : ℝ}, 0 < γ → 0 < a → 0 < θ → g (γ * a) (γ * θ) = γ ^ σ * g a θ)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    g a θ = scaleKernel σ (g 1) a θ := by
  have hm : 0 < max a θ := lt_of_lt_of_le ha (le_max_left a θ)
  have hsc := hcov hm (div_pos ha hm) (div_pos hθ hm)
  rw [mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne'] at hsc
  rw [hsc, scaleKernel_def]; congr 1
  rcases le_total a θ with h | h
  · rw [max_eq_right h, min_eq_left h, div_self hθ.ne']
    exact hsym (div_pos ha hθ) one_pos
  · rw [max_eq_left h, min_eq_right h, div_self ha.ne']

private lemma simplexPartition_one_eq (g : ℝ → ℝ → ℝ) (a b : ℝ) :
    simplexPartition g 1 a b = ∫ s in Set.uIoo a b, g a s * g s b := by
  let e : ℝ ≃ᵐ (Fin 1 → ℝ) := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' orderedSimplex 1 a b = Set.uIoo a b := by
    ext x; exact const_mem_orderedSimplex_one_iff
  rw [simplexPartition_def, ← hmp.setIntegral_preimage_emb e.measurableEmbedding
    (simplexKernelProd g 1 a b) (orderedSimplex 1 a b), hpre]
  exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ simplexKernelProd_one g a b (fun _ ↦ s)

/-- One-site density formula matching `main.tex:1407`: for distinct `a, b > 0`,
$\Lambda^1_{a,b}(\theta) = f(a,b) \theta^\sigma \varphi((a \wedge b)/\theta)
\varphi(\theta / (a \vee b)) \mathbf{1}_{I_{a,b}}(\theta)$. -/
theorem oneSite_kernelFamilyOfG_scaleKernel_eq (σ : ℝ) (φ : ℝ → ℝ)
    {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (hab : a ≠ b) (θ : ℝ) :
    kernelFamilyOfG (scaleKernel σ φ) 1 a b (fun _ ↦ θ) =
      (Set.uIoo a b).indicator (fun t ↦
        (∫ s in Set.uIoo a b, s ^ σ * φ (min a b / s) * φ (s / max a b))⁻¹ *
          t ^ σ * φ (min a b / t) * φ (t / max a b)) θ := by
  have hprod : ∀ t ∈ Set.uIoo a b,
      scaleKernel σ φ a t * scaleKernel σ φ t b =
        (max a b) ^ σ * (t ^ σ * φ (min a b / t) * φ (t / max a b)) := by
    intro t ht
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [Set.uIoo_of_lt hlt] at ht
      rw [min_eq_left hlt.le, max_eq_right hlt.le, scaleKernel_def, scaleKernel_def,
        max_eq_right ht.1.le, min_eq_left ht.1.le, max_eq_right ht.2.le, min_eq_left ht.2.le]
      ring
    · rw [Set.uIoo_of_gt hgt] at ht
      rw [min_eq_right hgt.le, max_eq_left hgt.le, scaleKernel_def, scaleKernel_def,
        max_eq_left ht.2.le, min_eq_right ht.2.le, max_eq_left ht.1.le, min_eq_right ht.1.le]
      ring
  by_cases hθ : θ ∈ Set.uIoo a b
  · have hmem : (fun _ : Fin 1 ↦ θ) ∈ orderedSimplex 1 a b :=
      const_mem_orderedSimplex_one_iff.mpr hθ
    have hZ : simplexPartition (scaleKernel σ φ) 1 a b =
        (max a b) ^ σ * ∫ s in Set.uIoo a b, s ^ σ * φ (min a b / s) * φ (s / max a b) := by
      rw [simplexPartition_one_eq,
        setIntegral_congr_fun (s := Set.uIoo a b) measurableSet_Ioo hprod, integral_const_mul]
    have hmax_pos : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
    have hmax_ne : (max a b) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hmax_pos σ).ne'
    rw [kernelFamilyOfG_of_mem _ le_rfl hmem, Set.indicator_of_mem hθ, hZ,
      simplexKernelProd_one, hprod θ hθ, mul_inv]
    calc ((max a b) ^ σ)⁻¹ *
            (∫ s in Set.uIoo a b, s ^ σ * φ (min a b / s) * φ (s / max a b))⁻¹ *
          ((max a b) ^ σ * (θ ^ σ * φ (min a b / θ) * φ (θ / max a b)))
        = (∫ s in Set.uIoo a b, s ^ σ * φ (min a b / s) * φ (s / max a b))⁻¹ *
            ((((max a b) ^ σ)⁻¹ * (max a b) ^ σ) *
              (θ ^ σ * φ (min a b / θ) * φ (θ / max a b))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hmax_ne, one_mul]; ring
  · have hnot : (fun _ : Fin 1 ↦ θ) ∉ orderedSimplex 1 a b :=
      fun h ↦ hθ (const_mem_orderedSimplex_one_iff.mp h)
    rw [kernelFamilyOfG_of_notMem _ le_rfl hnot, Set.indicator_of_notMem hθ]

/-- Joint measurability of `scaleKernel σ φ` whenever `φ` is Borel measurable. -/
theorem measurable_scaleKernel (σ : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (Function.uncurry (scaleKernel σ φ)) := by
  have hmax : Measurable (fun p : ℝ × ℝ ↦ max p.1 p.2) := measurable_fst.max measurable_snd
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  exact (hmax.pow_const σ).mul (hφ.comp (hmin.div hmax))

/-- Positivity of `scaleKernel σ φ` on `(0, ∞)²` whenever `φ > 0` on `(0, 1]`. -/
theorem scaleKernel_pos (σ : ℝ) {φ : ℝ → ℝ} (hφ : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < scaleKernel σ φ u v := by
  have hmax : 0 < max u v := lt_of_lt_of_le hu (le_max_left u v)
  have hmin : 0 < min u v := lt_min hu hv
  have hratio : min u v / max u v ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos hmin hmax, (div_le_one hmax).mpr (min_le_max (a := u) (b := v))⟩
  rw [scaleKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos hmax σ) (hφ _ hratio)

/-- Under simplex integrability, `kernelFamilyOfG (scaleKernel σ φ)` is a symmetric, two-sided
spatial Markov, and scale-invariant density family (`main.tex:1410`). -/
theorem isTwoSidedMarkov_symmetric_scaleInvariant_scaleKernel (σ : ℝ) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφp : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x)
    (hint : ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
      IntegrableOn (simplexKernelProd (scaleKernel σ φ) n a b) (orderedSimplex n a b) volume) :
    IsTwoSidedMarkov (kernelFamilyOfG (scaleKernel σ φ)) ∧
      IsSymmetricFamily (kernelFamilyOfG (scaleKernel σ φ)) ∧
      IsScaleInvariant (kernelFamilyOfG (scaleKernel σ φ)) := by
  have hm := measurable_scaleKernel σ hφm
  obtain ⟨hM, hSym⟩ := isTwoSidedMarkov_and_symmetric_kernelFamilyOfG hm
    (fun {_ _} _ _ ↦ scaleKernel_symm σ φ _ _) (fun {u v} hu hv ↦ scaleKernel_pos σ hφp hu hv) hint
  refine ⟨hM, hSym, isScaleInvariant_kernelFamilyOfG_of_cov hm fun {γ} hγ ↦
    ⟨γ ^ σ, (Real.rpow_pos_of_pos hγ σ).ne', fun {u v} hu hv ↦ scaleKernel_smul σ φ hγ hu hv⟩⟩

/-- If `φ` is measurable, continuous on `(0, 1]`, and strictly positive on `(0, 1]`, then
`kernelFamilyOfG (scaleKernel σ φ)` is automatically simplex-integrable and therefore a symmetric,
two-sided Markov, and scale-invariant family for any `σ : ℝ`. -/
theorem isTwoSidedMarkov_symmetric_scaleInvariant_scaleKernel_of_continuousOn (σ : ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφc : ContinuousOn φ (Set.Ioc (0 : ℝ) 1))
    (hφp : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 < φ x) :
    IsTwoSidedMarkov (kernelFamilyOfG (scaleKernel σ φ)) ∧
      IsSymmetricFamily (kernelFamilyOfG (scaleKernel σ φ)) ∧
      IsScaleInvariant (kernelFamilyOfG (scaleKernel σ φ)) := by
  refine isTwoSidedMarkov_symmetric_scaleInvariant_scaleKernel σ hφm hφp fun n _ a b ha hb _ ↦ ?_
  refine continuousOn_pos_integrableOn_simplexKernelProd (measurable_scaleKernel σ hφm) ?_ n ha hb
  have hmax_cont : ContinuousOn (fun p : ℝ × ℝ ↦ max p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (continuous_fst.max continuous_snd).continuousOn
  have hmin_cont : ContinuousOn (fun p : ℝ × ℝ ↦ min p.1 p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    (continuous_fst.min continuous_snd).continuousOn
  have hmax_ne : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), max p.1 p.2 ≠ 0 :=
    fun p hp ↦ (lt_of_lt_of_le hp.1 (le_max_left p.1 p.2)).ne'
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ min p.1 p.2 / max p.1 p.2)
      (Set.Ioi 0 ×ˢ Set.Ioi 0) (Set.Ioc 0 1) := fun p hp ↦
    ⟨div_pos (lt_min hp.1 hp.2) (lt_of_lt_of_le hp.1 (le_max_left p.1 p.2)),
      (div_le_one (lt_of_lt_of_le hp.1 (le_max_left p.1 p.2))).mpr
        (min_le_max (a := p.1) (b := p.2))⟩
  exact (hmax_cont.rpow_const fun p hp ↦ Or.inl (hmax_ne p hp)).mul
    (hφc.comp (hmin_cont.div hmax_cont hmax_ne) hmaps)

/-- Explicit scale-invariant symmetric two-sided Markov family that is **not** shift invariant:
`scaleKernel 0 (fun x ↦ 1 + x)` (`g(u, v) = 1 + (u ∧ v) / (u ∨ v)`). -/
theorem exists_scaleInvariant_not_shiftInvariant :
    ∃ Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ,
      IsTwoSidedMarkov Λ ∧ IsSymmetricFamily Λ ∧ IsScaleInvariant Λ ∧ ¬ IsShiftInvariant Λ := by
  let φ : ℝ → ℝ := fun x ↦ 1 + x
  let g : ℝ → ℝ → ℝ := scaleKernel 0 φ
  have hφc : ContinuousOn φ (Set.Ioc (0 : ℝ) 1) := (continuous_const.add continuous_id).continuousOn
  obtain ⟨hM, hSym, hSc⟩ := isTwoSidedMarkov_symmetric_scaleInvariant_scaleKernel_of_continuousOn
    (0 : ℝ) (measurable_const.add measurable_id) hφc (fun x hx ↦ by dsimp [φ]; linarith [hx.1])
  refine ⟨kernelFamilyOfG g, hM, hSym, hSc, fun hSh ↦ ?_⟩
  have hmem1 : (fun _ : Fin 1 ↦ (5 / 4 : ℝ)) ∈ orderedSimplex 1 1 3 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hmem2 : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ orderedSimplex 1 1 3 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hmem1' : (fun _ : Fin 1 ↦ (9 / 4 : ℝ)) ∈ orderedSimplex 1 2 4 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hmem2' : (fun _ : Fin 1 ↦ (3 : ℝ)) ∈ orderedSimplex 1 2 4 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hs1 := hSh.apply le_rfl (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
    (by norm_num) (by norm_num : -(min (1 : ℝ) 3) < 1) hmem1
  have hs2 := hSh.apply le_rfl (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
    (by norm_num) (by norm_num : -(min (1 : ℝ) 3) < 1) hmem2
  have h54 : (fun _ : Fin 1 ↦ (5 / 4 : ℝ) + 1) = fun _ ↦ 9 / 4 := by ext; norm_num
  have h21 : (fun _ : Fin 1 ↦ (2 : ℝ) + 1) = fun _ ↦ 3 := by ext; norm_num
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num, h54,
    kernelFamilyOfG_of_mem g le_rfl hmem1, kernelFamilyOfG_of_mem g le_rfl hmem1'] at hs1
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num, h21,
    kernelFamilyOfG_of_mem g le_rfl hmem2, kernelFamilyOfG_of_mem g le_rfl hmem2'] at hs2
  have hZ1 : (simplexPartition g 1 1 3)⁻¹ ≠ 0 := by
    have hm : (2 : ℝ) ∈ Set.uIoo 1 3 := by rw [Set.uIoo_of_lt (by norm_num)]; norm_num
    have hsupp := Set.ext_iff.mp
      (hM.support_one_eq_uIoo (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
        (by norm_num)) 2
    rw [Function.mem_support] at hsupp
    have hne : kernelFamilyOfG g 1 1 3 (fun _ ↦ 2) ≠ 0 := hsupp.mpr hm
    rw [kernelFamilyOfG_of_mem g le_rfl hmem2] at hne
    exact left_ne_zero_of_mul hne
  have hZ2 : (simplexPartition g 1 2 4)⁻¹ ≠ 0 := by
    have hm : (3 : ℝ) ∈ Set.uIoo 2 4 := by rw [Set.uIoo_of_lt (by norm_num)]; norm_num
    have hsupp := Set.ext_iff.mp
      (hM.support_one_eq_uIoo (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4)
        (by norm_num)) 3
    rw [Function.mem_support] at hsupp
    have hne : kernelFamilyOfG g 1 2 4 (fun _ ↦ 3) ≠ 0 := hsupp.mpr hm
    rw [kernelFamilyOfG_of_mem g le_rfl hmem2'] at hne
    exact left_ne_zero_of_mul hne
  have hcross : simplexKernelProd g 1 1 3 (fun _ ↦ 5 / 4) *
      simplexKernelProd g 1 2 4 (fun _ ↦ 3) =
      simplexKernelProd g 1 2 4 (fun _ ↦ 9 / 4) *
      simplexKernelProd g 1 1 3 (fun _ ↦ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hZ1 hZ2)
    calc (simplexPartition g 1 1 3)⁻¹ * (simplexPartition g 1 2 4)⁻¹ *
          (simplexKernelProd g 1 1 3 (fun _ ↦ 5 / 4) * simplexKernelProd g 1 2 4 (fun _ ↦ 3))
        = ((simplexPartition g 1 1 3)⁻¹ * simplexKernelProd g 1 1 3 (fun _ ↦ 5 / 4)) *
          ((simplexPartition g 1 2 4)⁻¹ * simplexKernelProd g 1 2 4 (fun _ ↦ 3)) := by ring
      _ = ((simplexPartition g 1 2 4)⁻¹ * simplexKernelProd g 1 2 4 (fun _ ↦ 9 / 4)) *
          ((simplexPartition g 1 1 3)⁻¹ * simplexKernelProd g 1 1 3 (fun _ ↦ 2)) := by
          rw [hs1, ← hs2]
      _ = (simplexPartition g 1 1 3)⁻¹ * (simplexPartition g 1 2 4)⁻¹ *
          (simplexKernelProd g 1 2 4 (fun _ ↦ 9 / 4) *
            simplexKernelProd g 1 1 3 (fun _ ↦ 2)) := by ring
  simp only [simplexKernelProd_one, g, scaleKernel_def, φ] at hcross
  norm_num at hcross

/-! ### Shift-only invariant generating densities (`main.tex:1413–1435`) -/

/-- General shift-covariant symmetric generating kernel
$g_{u, \varphi}(a, \theta) := e^{u(a \wedge \theta)} \varphi(|\theta - a|)$
from `main.tex:1424`. -/
noncomputable def shiftKernel (u : ℝ) (φ : ℝ → ℝ) (a θ : ℝ) : ℝ :=
  Real.exp (u * min a θ) * φ |θ - a|

theorem shiftKernel_def (u : ℝ) (φ : ℝ → ℝ) (a θ : ℝ) :
    shiftKernel u φ a θ = Real.exp (u * min a θ) * φ |θ - a| := by rfl

/-- Symmetry `shiftKernel u φ a θ = shiftKernel u φ θ a`. -/
theorem shiftKernel_symm (u : ℝ) (φ : ℝ → ℝ) (a θ : ℝ) :
    shiftKernel u φ a θ = shiftKernel u φ θ a := by
  simp only [shiftKernel_def, min_comm a θ, abs_sub_comm θ a]

/-- Shift covariance of `shiftKernel u φ` on `ℝ²`. -/
theorem shiftKernel_add (u : ℝ) (φ : ℝ → ℝ) (a θ γ : ℝ) :
    shiftKernel u φ (a + γ) (θ + γ) = Real.exp (u * γ) * shiftKernel u φ a θ := by
  rw [shiftKernel_def, shiftKernel_def, min_add_add_right, mul_add, Real.exp_add,
    add_sub_add_right_eq_sub]
  ring

/-- Algebraic recovery on `[0, ∞)²` (`main.tex:1424`): if `g` satisfies
$g(a + \gamma, \theta + \gamma) = e^{u\gamma} g(a, \theta)$ for `a, θ ≥ 0` and `-min a θ ≤ γ`,
then `g a θ = shiftKernel u (g 0) a θ` for all `a, θ ≥ 0`. -/
theorem eq_shiftKernel_of_shift_cov_nonneg {g : ℝ → ℝ → ℝ} {u : ℝ}
    (hsym : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → g x y = g y x)
    (hcov : ∀ {γ a θ : ℝ}, -(min a θ) ≤ γ → 0 ≤ a → 0 ≤ θ →
      g (a + γ) (θ + γ) = Real.exp (u * γ) * g a θ)
    {a θ : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) :
    g a θ = shiftKernel u (g 0) a θ := by
  have hm : 0 ≤ min a θ := le_min ha hθ
  have hsh := hcov (by linarith : -(min a θ) ≤ -(min a θ)) ha hθ
  have ha' : 0 ≤ a + -(min a θ) := by linarith [min_le_left a θ]
  have hθ' : 0 ≤ θ + -(min a θ) := by linarith [min_le_right a θ]
  have h0 : g a θ = Real.exp (u * min a θ) * g (a - min a θ) (θ - min a θ) := by
    calc g a θ = Real.exp (u * min a θ) * (Real.exp (u * -(min a θ)) * g a θ) := by
          rw [← mul_assoc, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (u * min a θ) * g (a - min a θ) (θ - min a θ) := by
          rw [← hsh, sub_eq_add_neg, sub_eq_add_neg]
  rw [h0, shiftKernel_def]; congr 1
  rcases le_total a θ with h | h
  · rw [min_eq_left h, sub_self, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [min_eq_right h, sub_self, hsym (sub_nonneg.mpr h) le_rfl,
      abs_sub_comm θ a, abs_of_nonneg (sub_nonneg.mpr h)]

/-- Repaired algebraic recovery on `(0, ∞)² \ Δ` (`main.tex:1421–1424`): any symmetric kernel on
`(0, ∞)²` satisfying $g(a + \gamma, \theta + \gamma) = e^{u\gamma} g(a, \theta)$ for
`γ > -(a ∧ θ)` equals `shiftKernel u (fun d ↦ Real.exp (-u) * g 1 (1 + d))` on
`(0, ∞)² \ Δ` (evaluating `g` strictly at positive arguments rather than at `0`). -/
theorem eq_shiftKernel_of_shift_cov {g : ℝ → ℝ → ℝ} {u : ℝ}
    (hsym : ∀ {x y : ℝ}, 0 < x → 0 < y → g x y = g y x)
    (hcov : ∀ {γ a θ : ℝ}, -(min a θ) < γ → 0 < a → 0 < θ →
      g (a + γ) (θ + γ) = Real.exp (u * γ) * g a θ)
    {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (haθ : a ≠ θ) :
    g a θ = shiftKernel u (fun d ↦ Real.exp (-u) * g 1 (1 + d)) a θ := by
  have hm : 0 < min a θ := lt_min ha hθ
  have hγ : -(min a θ) < 1 - min a θ := by linarith
  have hsh := hcov hγ ha hθ
  have hstep : g a θ =
    Real.exp (u * (min a θ - 1)) * g (a + (1 - min a θ)) (θ + (1 - min a θ)) := by
    calc g a θ = Real.exp (u * (min a θ - 1)) * (Real.exp (u * (1 - min a θ)) * g a θ) := by
          rw [← mul_assoc, ← Real.exp_add, show u * (min a θ - 1) + u * (1 - min a θ) = 0 by ring,
            Real.exp_zero, one_mul]
      _ = Real.exp (u * (min a θ - 1)) * g (a + (1 - min a θ)) (θ + (1 - min a θ)) := by
          rw [← hsh]
  have hexp : Real.exp (u * (min a θ - 1)) = Real.exp (u * min a θ) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hstep, hexp, shiftKernel_def]
  rcases lt_or_gt_of_ne haθ with hlt | hgt
  · rw [min_eq_left hlt.le, show a + (1 - a) = 1 by ring,
      show θ + (1 - a) = 1 + (θ - a) by ring, abs_of_pos (sub_pos.mpr hlt), mul_assoc]
  · rw [min_eq_right hgt.le, show a + (1 - θ) = 1 + (a - θ) by ring,
      show θ + (1 - θ) = 1 by ring, hsym (by linarith) one_pos, abs_sub_comm θ a,
      abs_of_pos (sub_pos.mpr hgt), mul_assoc]

/-- One-site density formula matching `main.tex:1430` (with the missing indicator
$\mathbf{1}_{I_{a,b}}(\theta)$ restored): for distinct `a, b > 0`,
$\Lambda^1_{a,b}(\theta) = f(a,b) e^{u\theta} \varphi(|\theta - a|)
\varphi(|\theta - b|) \mathbf{1}_{I_{a,b}}(\theta)$. -/
theorem oneSite_kernelFamilyOfG_shiftKernel_eq (u : ℝ) (φ : ℝ → ℝ)
    {a b : ℝ} (hab : a ≠ b) (θ : ℝ) :
    kernelFamilyOfG (shiftKernel u φ) 1 a b (fun _ ↦ θ) =
      (Set.uIoo a b).indicator (fun t ↦
        (∫ s in Set.uIoo a b, Real.exp (u * s) * φ |s - a| * φ |s - b|)⁻¹ *
          Real.exp (u * t) * φ |t - a| * φ |t - b|) θ := by
  have hprod : ∀ t ∈ Set.uIoo a b,
      shiftKernel u φ a t * shiftKernel u φ t b =
        Real.exp (u * min a b) * (Real.exp (u * t) * φ |t - a| * φ |t - b|) := by
    intro t ht
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [Set.uIoo_of_lt hlt] at ht
      rw [min_eq_left hlt.le, shiftKernel_def, shiftKernel_def,
        min_eq_left ht.1.le, min_eq_left ht.2.le, abs_sub_comm b t]
      ring
    · rw [Set.uIoo_of_gt hgt] at ht
      rw [min_eq_right hgt.le, shiftKernel_def, shiftKernel_def,
        min_eq_right ht.2.le, min_eq_right ht.1.le, abs_sub_comm b t]
      ring
  by_cases hθ : θ ∈ Set.uIoo a b
  · have hmem : (fun _ : Fin 1 ↦ θ) ∈ orderedSimplex 1 a b :=
      const_mem_orderedSimplex_one_iff.mpr hθ
    have hZ : simplexPartition (shiftKernel u φ) 1 a b =
        Real.exp (u * min a b) *
          ∫ s in Set.uIoo a b, Real.exp (u * s) * φ |s - a| * φ |s - b| := by
      rw [simplexPartition_one_eq,
        setIntegral_congr_fun (s := Set.uIoo a b) measurableSet_Ioo hprod, integral_const_mul]
    have hexp_ne : Real.exp (u * min a b) ≠ 0 := (Real.exp_pos _).ne'
    rw [kernelFamilyOfG_of_mem _ le_rfl hmem, Set.indicator_of_mem hθ, hZ,
      simplexKernelProd_one, hprod θ hθ, mul_inv]
    calc (Real.exp (u * min a b))⁻¹ *
            (∫ s in Set.uIoo a b, Real.exp (u * s) * φ |s - a| * φ |s - b|)⁻¹ *
          (Real.exp (u * min a b) * (Real.exp (u * θ) * φ |θ - a| * φ |θ - b|))
        = (∫ s in Set.uIoo a b, Real.exp (u * s) * φ |s - a| * φ |s - b|)⁻¹ *
            (((Real.exp (u * min a b))⁻¹ * Real.exp (u * min a b)) *
              (Real.exp (u * θ) * φ |θ - a| * φ |θ - b|)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hexp_ne, one_mul]; ring
  · have hnot : (fun _ : Fin 1 ↦ θ) ∉ orderedSimplex 1 a b :=
      fun h ↦ hθ (const_mem_orderedSimplex_one_iff.mp h)
    rw [kernelFamilyOfG_of_notMem _ le_rfl hnot, Set.indicator_of_notMem hθ]

/-- Joint measurability of `shiftKernel u φ` whenever `φ` is Borel measurable. -/
theorem measurable_shiftKernel (u : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (Function.uncurry (shiftKernel u φ)) := by
  have hmin : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  have habs : Measurable (fun p : ℝ × ℝ ↦ |p.2 - p.1|) :=
    continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)
  exact (measurable_const.mul hmin).exp.mul (hφ.comp habs)

/-- Positivity of `shiftKernel u φ` on `ℝ²` whenever `φ > 0` on `[0, ∞)`. -/
theorem shiftKernel_pos (u : ℝ) {φ : ℝ → ℝ} (hφ : ∀ d : ℝ, 0 ≤ d → 0 < φ d) (a θ : ℝ) :
    0 < shiftKernel u φ a θ :=
  mul_pos (Real.exp_pos _) (hφ _ (abs_nonneg _))

/-- Under simplex integrability, `kernelFamilyOfG (shiftKernel u φ)` is a symmetric, two-sided
spatial Markov, and shift-invariant density family (`main.tex:1434`, repaired from
`"scale invariant"` to `"shift invariant"`). -/
theorem isTwoSidedMarkov_symmetric_shiftInvariant_shiftKernel (u : ℝ) {φ : ℝ → ℝ}
    (hφm : Measurable φ) (hφp : ∀ d : ℝ, 0 ≤ d → 0 < φ d)
    (hint : ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
      IntegrableOn (simplexKernelProd (shiftKernel u φ) n a b) (orderedSimplex n a b) volume) :
    IsTwoSidedMarkov (kernelFamilyOfG (shiftKernel u φ)) ∧
      IsSymmetricFamily (kernelFamilyOfG (shiftKernel u φ)) ∧
      IsShiftInvariant (kernelFamilyOfG (shiftKernel u φ)) := by
  have hm := measurable_shiftKernel u hφm
  obtain ⟨hM, hSym⟩ := isTwoSidedMarkov_and_symmetric_kernelFamilyOfG hm
    (fun {_ _} _ _ ↦ shiftKernel_symm u φ _ _) (fun {x y} _ _ ↦ shiftKernel_pos u hφp x y) hint
  refine ⟨hM, hSym, isShiftInvariant_kernelFamilyOfG_of_cov fun {z γ} _ _ ↦
    ⟨Real.exp (u * γ), (Real.exp_pos _).ne', fun {x y} _ _ ↦ shiftKernel_add u φ x y γ⟩⟩

/-- If `φ` is measurable, continuous on `[0, ∞)`, and strictly positive on `[0, ∞)`, then
`kernelFamilyOfG (shiftKernel u φ)` is automatically simplex-integrable and therefore a symmetric,
two-sided Markov, and shift-invariant family. -/
theorem isTwoSidedMarkov_symmetric_shiftInvariant_shiftKernel_of_continuousOn (u : ℝ)
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφc : ContinuousOn φ (Set.Ici (0 : ℝ)))
    (hφp : ∀ d : ℝ, 0 ≤ d → 0 < φ d) :
    IsTwoSidedMarkov (kernelFamilyOfG (shiftKernel u φ)) ∧
      IsSymmetricFamily (kernelFamilyOfG (shiftKernel u φ)) ∧
      IsShiftInvariant (kernelFamilyOfG (shiftKernel u φ)) := by
  refine isTwoSidedMarkov_symmetric_shiftInvariant_shiftKernel u hφm hφp fun n _ a b ha hb _ ↦ ?_
  refine continuousOn_pos_integrableOn_simplexKernelProd (measurable_shiftKernel u hφm) ?_ n ha hb
  have hexp_cont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (u * min p.1 p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.min continuous_snd))
  have habs_cont : Continuous (fun p : ℝ × ℝ ↦ |p.2 - p.1|) :=
    continuous_abs.comp (continuous_snd.sub continuous_fst)
  have hmaps : Set.MapsTo (fun p : ℝ × ℝ ↦ |p.2 - p.1|) (Set.Ioi 0 ×ˢ Set.Ioi 0) (Set.Ici 0) :=
    fun _ _ ↦ abs_nonneg _
  exact hexp_cont.continuousOn.mul (hφc.comp habs_cont.continuousOn hmaps)

/-- Explicit shift-invariant symmetric two-sided Markov family that is **not** scale invariant:
`shiftKernel 1 (fun _ ↦ 1)` (`g(a, θ) = exp (a ∧ θ)`), refuting the `"indeed scale invariant"`
slip at `main.tex:1434`. -/
theorem exists_shiftInvariant_not_scaleInvariant :
    ∃ Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ,
      IsTwoSidedMarkov Λ ∧ IsSymmetricFamily Λ ∧ IsShiftInvariant Λ ∧ ¬ IsScaleInvariant Λ := by
  let φ : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ → ℝ := shiftKernel 1 φ
  obtain ⟨hM, hSym, hSh⟩ := isTwoSidedMarkov_symmetric_shiftInvariant_shiftKernel_of_continuousOn
    (1 : ℝ) measurable_const continuousOn_const (fun _ _ ↦ zero_lt_one)
  refine ⟨kernelFamilyOfG g, hM, hSym, hSh, fun hSc ↦ ?_⟩
  have hmem1 : (fun _ : Fin 1 ↦ (3 / 2 : ℝ)) ∈ orderedSimplex 1 1 3 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hmem2 : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈ orderedSimplex 1 1 3 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hmem1' : (fun _ : Fin 1 ↦ (3 : ℝ)) ∈ orderedSimplex 1 2 6 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hmem2' : (fun _ : Fin 1 ↦ (4 : ℝ)) ∈ orderedSimplex 1 2 6 := by
    rw [const_mem_orderedSimplex_one_iff, Set.uIoo_of_lt (by norm_num)]; norm_num
  have hsc1 := hSc.apply le_rfl (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
    (by norm_num) (by norm_num : (0 : ℝ) < 2) hmem1
  have hsc2 := hSc.apply le_rfl (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
    (by norm_num) (by norm_num : (0 : ℝ) < 2) hmem2
  have h32 : (fun _ : Fin 1 ↦ (2 : ℝ) * (3 / 2)) = fun _ ↦ 3 := by ext; norm_num
  have h22 : (fun _ : Fin 1 ↦ (2 : ℝ) * 2) = fun _ ↦ 4 := by ext; norm_num
  rw [show (2 : ℝ) * 1 = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num, h32,
    kernelFamilyOfG_of_mem g le_rfl hmem1, kernelFamilyOfG_of_mem g le_rfl hmem1'] at hsc1
  rw [show (2 : ℝ) * 1 = 2 by norm_num, show (2 : ℝ) * 3 = 6 by norm_num, h22,
    kernelFamilyOfG_of_mem g le_rfl hmem2, kernelFamilyOfG_of_mem g le_rfl hmem2'] at hsc2
  have hZ1 : (simplexPartition g 1 1 3)⁻¹ ≠ 0 := by
    have hm : (2 : ℝ) ∈ Set.uIoo 1 3 := by rw [Set.uIoo_of_lt (by norm_num)]; norm_num
    have hsupp := Set.ext_iff.mp
      (hM.support_one_eq_uIoo (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
        (by norm_num)) 2
    rw [Function.mem_support] at hsupp
    have hne : kernelFamilyOfG g 1 1 3 (fun _ ↦ 2) ≠ 0 := hsupp.mpr hm
    rw [kernelFamilyOfG_of_mem g le_rfl hmem2] at hne
    exact left_ne_zero_of_mul hne
  have hZ2 : (simplexPartition g 1 2 6)⁻¹ ≠ 0 := by
    have hm : (3 : ℝ) ∈ Set.uIoo 2 6 := by rw [Set.uIoo_of_lt (by norm_num)]; norm_num
    have hsupp := Set.ext_iff.mp
      (hM.support_one_eq_uIoo (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 6)
        (by norm_num)) 3
    rw [Function.mem_support] at hsupp
    have hne : kernelFamilyOfG g 1 2 6 (fun _ ↦ 3) ≠ 0 := hsupp.mpr hm
    rw [kernelFamilyOfG_of_mem g le_rfl hmem1'] at hne
    exact left_ne_zero_of_mul hne
  simp only [pow_one] at hsc1 hsc2
  have hcross : simplexKernelProd g 1 1 3 (fun _ ↦ 3 / 2) *
      simplexKernelProd g 1 2 6 (fun _ ↦ 4) =
      simplexKernelProd g 1 2 6 (fun _ ↦ 3) *
      simplexKernelProd g 1 1 3 (fun _ ↦ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero hZ1 hZ2)
    calc (simplexPartition g 1 1 3)⁻¹ * (simplexPartition g 1 2 6)⁻¹ *
          (simplexKernelProd g 1 1 3 (fun _ ↦ 3 / 2) * simplexKernelProd g 1 2 6 (fun _ ↦ 4))
        = ((simplexPartition g 1 1 3)⁻¹ * simplexKernelProd g 1 1 3 (fun _ ↦ 3 / 2)) *
          ((simplexPartition g 1 2 6)⁻¹ * simplexKernelProd g 1 2 6 (fun _ ↦ 4)) := by ring
      _ = (2 * ((simplexPartition g 1 2 6)⁻¹ * simplexKernelProd g 1 2 6 (fun _ ↦ 3))) *
          ((simplexPartition g 1 2 6)⁻¹ * simplexKernelProd g 1 2 6 (fun _ ↦ 4)) := by
          rw [hsc1]
      _ = ((simplexPartition g 1 2 6)⁻¹ * simplexKernelProd g 1 2 6 (fun _ ↦ 3)) *
          (2 * ((simplexPartition g 1 2 6)⁻¹ * simplexKernelProd g 1 2 6 (fun _ ↦ 4))) := by ring
      _ = ((simplexPartition g 1 2 6)⁻¹ * simplexKernelProd g 1 2 6 (fun _ ↦ 3)) *
          ((simplexPartition g 1 1 3)⁻¹ * simplexKernelProd g 1 1 3 (fun _ ↦ 2)) := by
          rw [← hsc2]
      _ = _ := by ring
  simp only [simplexKernelProd_one, g, shiftKernel_def, φ, mul_one] at hcross
  norm_num [min_eq_left, min_eq_right, ← Real.exp_add] at hcross

/-! ### Negative-exponent witness (`-1 < σ < 0`) and Theorem 5.3 joint witness -/

private lemma differentiableAt_abs_sub_rpow (σ x : ℝ) {y : ℝ} (hxy : x ≠ y) :
    DifferentiableAt ℝ (fun z : ℝ ↦ |x - z| ^ σ) y := by
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · refine (((hasDerivAt_id' y).sub_const x).rpow_const (p := σ)
      (Or.inl (sub_pos.mpr hlt).ne')).differentiableAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hlt) fun z (hz : x < z) ↦ ?_)
    dsimp only [id]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hz)]
  · refine (((hasDerivAt_const y x).sub (hasDerivAt_id' y)).rpow_const (p := σ)
      (Or.inl (sub_pos.mpr hgt).ne')).differentiableAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hgt) fun z (hz : z < x) ↦ ?_)
    dsimp only [Pi.sub_apply, id]; rw [abs_of_pos (sub_pos.mpr hz)]

private lemma orderedDirichletFamily_one_eq {s : ℝ} (hs : 0 < s) {a b x : ℝ} (hab : a ≠ b)
    (hx : x ∈ Set.uIoo a b) :
    orderedDirichletFamily s 1 a b (fun _ ↦ x) =
      (dirichletFactorF s 1 a b / (Real.Gamma s) ^ 2) *
        |b - x| ^ (s - 1) * |x - a| ^ (s - 1) := by
  rw [← siteMarginal_one (orderedDirichletFamily s) a b x,
    siteMarginal_orderedDirichletFamily hs 0 hab x, Set.indicator_of_mem hx, dirichletFactorF_def]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, sub_zero, mul_one]
  rw [Real.rpow_neg (abs_nonneg _)]
  ring

private lemma inv_dirichletFactorF_one_eq {s : ℝ} (hs : 0 < s) {a b : ℝ} (hab : a ≠ b) :
    (dirichletFactorF s 1 a b / (Real.Gamma s) ^ 2)⁻¹ =
      ∫ t in Set.uIoo a b, |a - t| ^ (s - 1) * |b - t| ^ (s - 1) := by
  have hcongr : (fun t : ℝ ↦ |a - t| ^ (s - 1) * |b - t| ^ (s - 1)) =
      fun t : ℝ ↦ |b - t| ^ (s - 1) * |t - a| ^ (s - 1) := by
    ext t; rw [abs_sub_comm a t, mul_comm]
  rw [hcongr, setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow hs hs hab, dirichletFactorF_def]
  simp only [Nat.cast_one]
  rw [show s * (1 + 1) = s + s by ring]
  have hba : 0 < |b - a| := abs_sub_pos.mpr hab.symm
  field_simp [(Real.Gamma_pos_of_pos hs).ne', (Real.Gamma_pos_of_pos (add_pos hs hs)).ne',
    (Real.rpow_pos_of_pos hba (s + s - 1)).ne']

/-- Witness refuting the `σ ∈ ℝ⁺` restriction in Theorem 5.3 (`main.tex:1258`):
`orderedDirichletFamily (1 / 2)` satisfies every hypothesis of Theorem 5.3 with power-law
generating kernel `g(u, v) = |u - v| ^ (-1 / 2)` (`σ = -1 / 2 < 0`, `-1 < σ`), and does not
coincide with `orderedDirichletFamily s` for any `s ≥ 1` (`σ ≥ 0`). -/
theorem exists_neg_rpow_orderedDirichlet_scale_shift_invariant :
    ∃ (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (f g : ℝ → ℝ → ℝ) (σ : ℝ),
      Λ = orderedDirichletFamily (1 / 2) ∧
      -1 < σ ∧ σ < 0 ∧
      IsTwoSidedMarkov Λ ∧ IsSymmetricFamily Λ ∧ IsScaleInvariant Λ ∧ IsShiftInvariant Λ ∧
      (∀ {u v : ℝ}, 0 < u → 0 < v → g u v = g v u) ∧
      (∀ {u v : ℝ}, 0 < u → 0 < v → 0 ≤ g u v) ∧
      (∀ {x : ℝ}, 0 < x → ∀ {y : ℝ}, 0 < y → x ≠ y → DifferentiableAt ℝ (g x) y) ∧
      (∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
        (f a b)⁻¹ = ∫ t in Set.uIoo a b, g a t * g b t) ∧
      (∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x ∈ Set.uIoo a b,
        Λ 1 a b (fun _ ↦ x) = f a b * g b x * g a x) ∧
      (∀ {a x : ℝ}, 0 < a → 0 < x → a ≠ x → g a x = 1 * |a - x| ^ σ) ∧
      (∀ s : ℝ, 1 ≤ s → Λ ≠ orderedDirichletFamily s) := by
  have hs₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hexp_half : (1 / 2 : ℝ) - 1 = -1 / 2 := by norm_num
  let g : ℝ → ℝ → ℝ := fun u v ↦ |u - v| ^ (-1 / 2 : ℝ)
  let f : ℝ → ℝ → ℝ := fun a b ↦ dirichletFactorF (1 / 2) 1 a b / (Real.Gamma (1 / 2)) ^ 2
  refine ⟨orderedDirichletFamily (1 / 2), f, g, -1 / 2, rfl, by norm_num, by norm_num,
    isTwoSidedMarkov_orderedDirichletFamily hs₀, isSymmetricFamily_orderedDirichletFamily (1 / 2),
    isScaleInvariant_orderedDirichletFamily, isShiftInvariant_orderedDirichletFamily,
    fun _ _ ↦ by simp [g, abs_sub_comm], fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _,
    fun {x} _ {y} _ hxy ↦ differentiableAt_abs_sub_rpow (-1 / 2) x hxy,
    fun {_ _} _ _ hab ↦ by
      simpa only [f, g, hexp_half] using inv_dirichletFactorF_one_eq hs₀ hab,
    fun {_ _} _ _ hab x hx ↦ by
      simpa only [f, g, hexp_half, abs_sub_comm x _] using orderedDirichletFamily_one_eq hs₀ hab hx,
    fun _ _ _ ↦ by simp [g], fun s hs hEq ↦ ?_⟩
  have hs_pos : 0 < s := by linarith
  have hx1 : (3 / 2 : ℝ) ∈ Set.uIoo 1 2 := by rw [Set.uIoo_of_lt (by norm_num)]; norm_num
  have hx2 : (5 / 4 : ℝ) ∈ Set.uIoo 1 2 := by rw [Set.uIoo_of_lt (by norm_num)]; norm_num
  have h11 : orderedDirichletFamily (1 / 2) 1 1 2 (fun _ ↦ 3 / 2) =
      orderedDirichletFamily s 1 1 2 (fun _ ↦ 3 / 2) := by rw [hEq]
  have h12 : orderedDirichletFamily (1 / 2) 1 1 2 (fun _ ↦ 5 / 4) =
      orderedDirichletFamily s 1 1 2 (fun _ ↦ 5 / 4) := by rw [hEq]
  rw [orderedDirichletFamily_one_eq hs₀ (by norm_num) hx1,
    orderedDirichletFamily_one_eq hs_pos (by norm_num) hx1] at h11
  rw [orderedDirichletFamily_one_eq hs₀ (by norm_num) hx2,
    orderedDirichletFamily_one_eq hs_pos (by norm_num) hx2] at h12
  let C₀ : ℝ := dirichletFactorF (1 / 2) 1 1 2 / (Real.Gamma (1 / 2)) ^ 2
  let Cs : ℝ := dirichletFactorF s 1 1 2 / (Real.Gamma s) ^ 2
  have hC₀ : C₀ ≠ 0 := by
    dsimp only [C₀]; rw [dirichletFactorF_def]
    exact div_ne_zero (div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' (by norm_num))
      (pow_ne_zero 2 (Real.Gamma_pos_of_pos hs₀).ne')
  have hCs : Cs ≠ 0 := by
    dsimp only [Cs]; rw [dirichletFactorF_def]
    exact div_ne_zero (div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' (by norm_num))
      (pow_ne_zero 2 (Real.Gamma_pos_of_pos hs_pos).ne')
  have hrat : (|2 - (3 / 2 : ℝ)| ^ ((1 / 2 : ℝ) - 1) * |(3 / 2 : ℝ) - 1| ^ ((1 / 2 : ℝ) - 1)) *
      (|2 - (5 / 4 : ℝ)| ^ (s - 1) * |(5 / 4 : ℝ) - 1| ^ (s - 1)) =
      (|2 - (3 / 2 : ℝ)| ^ (s - 1) * |(3 / 2 : ℝ) - 1| ^ (s - 1)) *
      (|2 - (5 / 4 : ℝ)| ^ ((1 / 2 : ℝ) - 1) * |(5 / 4 : ℝ) - 1| ^ ((1 / 2 : ℝ) - 1)) := by
    apply mul_left_cancel₀ (mul_ne_zero hC₀ hCs)
    calc C₀ * Cs * _
        = (C₀ * |2 - (3 / 2 : ℝ)| ^ ((1 / 2 : ℝ) - 1) * |(3 / 2 : ℝ) - 1| ^ ((1 / 2 : ℝ) - 1)) *
          (Cs * |2 - (5 / 4 : ℝ)| ^ (s - 1) * |(5 / 4 : ℝ) - 1| ^ (s - 1)) := by ring
      _ = (Cs * |2 - (3 / 2 : ℝ)| ^ (s - 1) * |(3 / 2 : ℝ) - 1| ^ (s - 1)) *
          (C₀ * |2 - (5 / 4 : ℝ)| ^ ((1 / 2 : ℝ) - 1) * |(5 / 4 : ℝ) - 1| ^ ((1 / 2 : ℝ) - 1)) := by
          rw [h11, ← h12]
      _ = _ := by ring
  have hnorm_half : |2 - (3 / 2 : ℝ)| = 1 / 2 ∧ |(3 / 2 : ℝ) - 1| = 1 / 2 ∧
      |2 - (5 / 4 : ℝ)| = 3 / 4 ∧ |(5 / 4 : ℝ) - 1| = 1 / 4 := by norm_num
  rw [hnorm_half.1, hnorm_half.2.1, hnorm_half.2.2.1, hnorm_half.2.2.2,
    ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num),
    ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)] at hrat
  norm_num only at hrat
  have hpow_eq : (4 / 3 : ℝ) ^ (-1 / 2 : ℝ) = (4 / 3 : ℝ) ^ (s - 1) := by
    rw [show (4 / 3 : ℝ) = (1 / 4) * (3 / 16)⁻¹ by norm_num,
      Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by norm_num) (by positivity),
      Real.inv_rpow (by norm_num), Real.inv_rpow (by norm_num)]
    have h1 : (1 / 4 : ℝ) ^ (-1 / 2 : ℝ) = 2 := by norm_num
    have hpos1 : (0 : ℝ) < (3 / 16 : ℝ) ^ (-1 / 2 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (3 / 16 : ℝ) ^ (s - 1) := by positivity
    rw [h1, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff hpos1.ne' hpos2.ne',
      show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
    exact hrat
  have hexp := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 4 / 3) (by norm_num)).mp hpow_eq
  linarith

/-- Unconditional joint-hypothesis non-vacuity witness for
`dirichlet_kernel_eq_rpow_of_scale_shift` (`orderedDirichletFamily 2` with `g(u, v) = |u - v|`,
`t = 1`, and `σ = 1`). -/
theorem exists_dirichlet_kernel_witness_of_scale_shift :
    ∃ (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (f g : ℝ → ℝ → ℝ),
      IsTwoSidedMarkov Λ ∧
      (∀ {u v : ℝ}, 0 < u → 0 < v → g u v = g v u) ∧
      (∀ {u v : ℝ}, 0 < u → 0 < v → 0 ≤ g u v) ∧
      (∀ {x : ℝ}, 0 < x → ∀ {y : ℝ}, 0 < y → x ≠ y → DifferentiableAt ℝ (g x) y) ∧
      (∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
        (f a b)⁻¹ = ∫ t in Set.uIoo a b, g a t * g b t) ∧
      (∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ x ∈ Set.uIoo a b,
        Λ 1 a b (fun _ ↦ x) = f a b * g b x * g a x) ∧
      (∀ {γ : ℝ}, 0 < γ → ∃ c : ℝ, ∀ {a x : ℝ}, 0 < a → 0 < x → a ≠ x →
        g (γ * a) (γ * x) = c * g a x) ∧
      (∀ {γ : ℝ}, 0 < γ → ∃ c : ℝ, ∀ {a x : ℝ}, 0 < a → 0 < x → a ≠ x →
        g (a + γ) (x + γ) = c * g a x) := by
  have hs₂ : (0 : ℝ) < 2 := by norm_num
  have hexp_two : (2 : ℝ) - 1 = 1 := by norm_num
  let g : ℝ → ℝ → ℝ := fun u v ↦ |u - v|
  let f : ℝ → ℝ → ℝ := fun a b ↦ dirichletFactorF 2 1 a b / (Real.Gamma 2) ^ 2
  refine ⟨orderedDirichletFamily 2, f, g, isTwoSidedMarkov_orderedDirichletFamily hs₂,
    fun _ _ ↦ abs_sub_comm _ _, fun _ _ ↦ abs_nonneg _,
    fun {x} _ {y} _ hxy ↦ by
      simpa only [g, Real.rpow_one] using differentiableAt_abs_sub_rpow 1 x hxy,
    fun {_ _} _ _ hab ↦ by
      simpa only [f, g, hexp_two, Real.rpow_one] using inv_dirichletFactorF_one_eq hs₂ hab,
    fun {_ _} _ _ hab x hx ↦ by
      simpa only [f, g, hexp_two, Real.rpow_one, abs_sub_comm x _] using
        orderedDirichletFamily_one_eq hs₂ hab hx,
    fun {γ} hγ ↦ ⟨γ, fun {a x} _ _ _ ↦ by
      simp only [g, ← mul_sub, abs_mul, abs_of_pos hγ]⟩,
    fun {γ} _ ↦ ⟨1, fun {a x} _ _ _ ↦ by
      simp only [g, add_sub_add_right_eq_sub, one_mul]⟩⟩

end Papers.arxiv_2411_11425

end
