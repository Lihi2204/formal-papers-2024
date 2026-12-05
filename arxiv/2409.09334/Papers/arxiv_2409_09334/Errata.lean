module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Saber Jafarpour, Yongxin Chen,
   "Probabilistic Reachability of Discrete-Time Nonlinear Stochastic Systems", arXiv:2409.09334
   (v1), https://arxiv.org/abs/2409.09334v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09334.Defs
public import Papers.arxiv_2409_09334.ReachableSet
public import Papers.arxiv_2409_09334.StochasticDeviation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Formal Counterexamples (`arXiv:2409.09334v1`)

This module formalizes concrete counterexamples on canonical carriers (`EuclideanSpace ℝ (Fin 1)`)
satisfying all standing assumptions of `arXiv:2409.09334v1` (`ass: Lipschitz f` and
`ass: bounded sigma`) for the statement discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2409_09334.errata_E1_zero_lipschitz_counterexample`
- `Papers.arxiv_2409_09334.errata_E2_geometric_exponent_t1`
- `Papers.arxiv_2409_09334.errata_E2_nonconvex_input_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.09334v1`):
- `\eqref{eq: Psi val}` (`main.tex:360`) and `\label{thm: high-prob}` (`main.tex:593-620`):
  `errata_E1_zero_lipschitz_counterexample`.
- `\eqref{eq:over-c}`, and `\label{assum:1}` (`main.tex:771-797`):
  `errata_E2_geometric_exponent_t1`, `errata_E2_nonconvex_input_counterexample`.

## Formalization Notes

- **E1 (`eq: Psi val`, `main.tex:360`)**: When $L_0 = 0$, $\psi_0 = L_0^2 = 0$, so $\psi_0^{-1}$ in
  $\psi_{t-1} \sum_{k=0}^{t-1} \sigma_k^2 \psi_k^{-1}$ divides by zero and the rescaling factor
  $\prod_{k=0}^{t-1} L_k$ vanishes, whereas `capPsi L σ 2 = 1` matches the true mean-squared
  deviation $\mathbb{E}[\|X_2 - x_2\|^2] = 1$.
- **E2 (`eq:over-c`, `prop: case 1`, `assum:1`, `main.tex:771-797`)**: The geometric series sum in
  the Lipschitz-bound over-approximation radius has exponent $t$ (`geomSum L_d t = ∑ k < t, L_d^k`)
  rather than $t - 1$, and applying the Mean Value Theorem between perturbed and nominal inputs
  requires convexity of the input set $\mathcal{U}$.
-/

public section

namespace Papers.arxiv_2409_09334

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal NNReal Pointwise

/-! ### E1: Zero Lipschitz Constant in `eq: Psi val` -/

section ErrataE1

private lemma iIndepFun_singleStep_rademacher :
    iIndepFun
      (fun (k : ℕ) (ω : Fin 1 → Bool) ↦
        if k = 0 then rademacherEuclideanVec (Fin 1) ω else 0)
      (rademacherProductMeasure (Fin 1)) := by
  let P := rademacherProductMeasure (Fin 1)
  let w : ℕ → (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ if k = 0 then rademacherEuclideanVec (Fin 1) ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hzero_set : ∀ k ∈ S, k ≠ 0 →
      w k ⁻¹' sets k = Set.univ ∨ w k ⁻¹' sets k = ∅ := by
    intro k _ hk
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ sets k
    · left
      ext ω
      simp [w, hk, h0]
    · right
      ext ω
      simp [w, hk, h0]
  by_cases h0S : (0 : ℕ) ∈ S
  · by_cases hempty : ∃ k ∈ S.erase 0, w k ⁻¹' sets k = ∅
    · obtain ⟨k₀, hk₀S, hk₀E⟩ := hempty
      have hk₀_mem : k₀ ∈ S := Finset.mem_of_mem_erase hk₀S
      have hLHS : P (⋂ k ∈ S, w k ⁻¹' sets k) = 0 := by
        have hsub : (⋂ k ∈ S, w k ⁻¹' sets k) ⊆ ∅ := by
          intro ω hω
          rw [Set.mem_iInter₂] at hω
          have := hω k₀ hk₀_mem
          rwa [hk₀E] at this
        rw [Set.subset_empty_iff.mp hsub, measure_empty]
      have hRHS : (∏ k ∈ S, P (w k ⁻¹' sets k)) = 0 := by
        refine Finset.prod_eq_zero hk₀_mem ?_
        rw [hk₀E, measure_empty]
      rw [hLHS, hRHS]
    · push Not at hempty
      have huniv_erase : ∀ k ∈ S.erase 0, w k ⁻¹' sets k = Set.univ := by
        intro k hk
        rcases hzero_set k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk) with h | h
        · exact h
        · exact False.elim ((hempty k hk).ne_empty h)
      have hLHS : (⋂ k ∈ S, w k ⁻¹' sets k) = w 0 ⁻¹' sets 0 := by
        rw [← Finset.insert_erase h0S, Finset.set_biInter_insert]
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iInter, and_iff_left_iff_imp]
        intro _ k hk
        rw [huniv_erase k hk]
        trivial
      have hRHS : (∏ k ∈ S, P (w k ⁻¹' sets k)) = P (w 0 ⁻¹' sets 0) := by
        rw [← Finset.insert_erase h0S, Finset.prod_insert (Finset.notMem_erase 0 S)]
        have hprod1 : (∏ k ∈ S.erase 0, P (w k ⁻¹' sets k)) = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          rw [huniv_erase k hk, measure_univ]
        rw [hprod1, mul_one]
      rw [hLHS, hRHS]
  · by_cases hempty : ∃ k ∈ S, w k ⁻¹' sets k = ∅
    · obtain ⟨k₀, hk₀S, hk₀E⟩ := hempty
      have hLHS : P (⋂ k ∈ S, w k ⁻¹' sets k) = 0 := by
        have hsub : (⋂ k ∈ S, w k ⁻¹' sets k) ⊆ ∅ := by
          intro ω hω
          rw [Set.mem_iInter₂] at hω
          have := hω k₀ hk₀S
          rwa [hk₀E] at this
        rw [Set.subset_empty_iff.mp hsub, measure_empty]
      have hRHS : (∏ k ∈ S, P (w k ⁻¹' sets k)) = 0 := by
        refine Finset.prod_eq_zero hk₀S ?_
        rw [hk₀E, measure_empty]
      rw [hLHS, hRHS]
    · push Not at hempty
      have huniv : ∀ k ∈ S, w k ⁻¹' sets k = Set.univ := by
        intro k hk
        have hk0 : k ≠ 0 := fun h ↦ h0S (h ▸ hk)
        rcases hzero_set k hk hk0 with h | h
        · exact h
        · exact False.elim ((hempty k hk).ne_empty h)
      have hLHS : (⋂ k ∈ S, w k ⁻¹' sets k) = Set.univ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_univ, iff_true]
        intro k hk
        rw [huniv k hk]
        trivial
      have hRHS : (∏ k ∈ S, P (w k ⁻¹' sets k)) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        rw [huniv k hk, measure_univ]
      rw [hLHS, measure_univ, hRHS]

/-- **Erratum E1 counterexample**:
For the $1$-dimensional system $f(x, u, 0) = 0$, $f(x, u, t) = x$ ($t \ge 1$) with Lipschitz
constants $L_0 = 0, L_1 = 1$, independent zero-mean Rademacher disturbance $w_0 \in \{-e_0, e_0\}$
($\sigma_0 = 1$) and $w_k = 0$ ($k \ge 1$, $\sigma_k = 0$), and horizon $t = 2$:
1. All standing system and disturbance assumptions hold (`IsDriftLipschitz f L`,
   `∀ k, Measurable (w k)`, `∀ k, IsSubGaussianVec (w k) (σ k) P`, and `iIndepFun w P`);
2. $\psi_0 = L_0^2 = 0$, so $\psi_0^{-1}$ in $\psi_{t-1} \sum_{k=0}^{t-1} \sigma_k^2 \psi_k^{-1}$
   divides by zero;
3. `capPsi L σ 2 = 1`, matching $\|X_2(\omega) - x_2\| = 1$ for all $\omega$ and
   $\mathbb{E}[\|X_2 - x_2\|^2] = 1$. -/
theorem errata_E1_zero_lipschitz_counterexample :
    let P := rademacherProductMeasure (Fin 1)
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℕ →
        EuclideanSpace ℝ (Fin 1) :=
      fun x _ t ↦ if t = 0 then 0 else x
    let L : ℕ → ℝ := fun t ↦ if t = 0 then 0 else 1
    let σ : ℕ → ℝ := fun t ↦ if t = 0 then 1 else 0
    let w : ℕ → (Fin 1 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun k ω ↦ if k = 0 then rademacherEuclideanVec (Fin 1) ω else 0
    IsDriftLipschitz f L ∧
      (∀ k, Measurable (w k)) ∧
      (∀ k, IsSubGaussianVec (w k) (σ k) P) ∧
      iIndepFun w P ∧
      psi L 0 = 0 ∧
      capPsi L σ 2 = 1 ∧
      (∀ ω, ‖stochTrajectory f w 0 (fun _ ↦ 0) 2 ω - detTrajectory f 0 (fun _ ↦ 0) 2‖ = 1) ∧
      ∫ ω, ‖stochTrajectory f w 0 (fun _ ↦ 0) 2 ω -
          detTrajectory f 0 (fun _ ↦ 0) 2‖ ^ 2 ∂P = 1 := by
  dsimp only
  have hdev : ∀ ω,
      ‖stochTrajectory (fun x _ t ↦ if t = 0 then 0 else x)
          (fun k ω ↦ if k = 0 then rademacherEuclideanVec (Fin 1) ω else 0)
          0 (fun _ ↦ 0) 2 ω -
        detTrajectory (fun x _ t ↦ if t = 0 then 0 else x) 0 (fun _ ↦ 0) 2‖ = 1 := by
    intro ω
    simp [stochTrajectory_succ, detTrajectory_succ, norm_rademacherEuclideanVec]
  have hp1 : varProxy 1 = 1 := NNReal.coe_injective (by simp)
  have hp0 : varProxy 0 = 0 := NNReal.coe_injective (by simp)
  refine ⟨?_, ?_, ?_, iIndepFun_singleStep_rademacher, ?_, ?_, hdev, ?_⟩
  · intro t
    by_cases ht : t = 0
    · subst ht
      refine ⟨by simp, fun x y u ↦ ?_⟩
      simp
    · refine ⟨by simp [ht], fun x y u ↦ ?_⟩
      simp [ht]
  · intro k
    by_cases hk : k = 0
    · subst hk
      exact Measurable.of_discrete
    · simp [hk]
  · intro k
    by_cases hk : k = 0
    · subst hk
      have hrad := isSubgaussianVec_rademacherEuclideanVec (Fin 1)
      rw [← hp1] at hrad
      exact isSubGaussianVec_of_isSubgaussianVec_euclidean zero_le_one hrad
    · simp only [hk, ↓reduceIte]
      refine isSubGaussianVec_of_isSubgaussianVec le_rfl (by simp) ?_
      rw [hp0]
      exact IsSubgaussianVec.zero
  · simp [psi_zero]
  · simp [capPsi_def, psiFactor_def]
  · exact (integral_congr_ae (g := fun _ ↦ (1 : ℝ))
      (ae_of_all _ fun ω ↦ by
        simp [stochTrajectory_succ, detTrajectory_succ, norm_rademacherEuclideanVec])).trans
      (by simp [integral_const, Measure.real])

end ErrataE1

/-! ### E2: Geometric Series Exponent & Non-Convex Input Set in Lipschitz Bound Reachability -/

section ErrataE2

/-- **Erratum E2(a) counterexample**:
For the $1$-dimensional linear system $f(x, u, t) = 2x + u$ ($L_d = 2, \rho = 1$) at $t = 1$ with
nominal $x^*_0 = 0, u^*_\tau = 0$, $r_1 = 0, r_2 = 1$, and perturbed input $u_\tau = e_0 \in
\overline{B}(0, 1)$:
- `IsDriftLipschitz f (fun _ ↦ 2)` and `HasDiffDriftBounds f Set.univ 2 1` hold;
- $\|x_1 - x^*_1\| = 1$;
- The source formula $L_d^t r_1 + \rho \frac{L_d^{t-1} - 1}{L_d - 1} r_2$ evaluates to $0 < 1$,
  whereas the repaired formula $L_d^t r_1 + \rho (\mathrm{geomSum}\;L_d\;t) r_2$ evaluates to
  $1$. -/
theorem errata_E2_geometric_exponent_t1 :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℕ →
        EuclideanSpace ℝ (Fin 1) :=
      fun x u _ ↦ (2 : ℝ) • x + u
    IsDriftLipschitz f (fun _ ↦ 2) ∧
      HasDiffDriftBounds f Set.univ 2 1 ∧
      let x₀ : EuclideanSpace ℝ (Fin 1) := 0
      let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
      let uStar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
      ‖detTrajectory f x₀ u 1 - detTrajectory f x₀ uStar 1‖ = 1 ∧
        (2 : ℝ) ^ (1 : ℕ) * 0 + 1 * (((2 : ℝ) ^ (1 - 1) - 1) / (2 - 1)) * 1 = 0 ∧
        (2 : ℝ) ^ (1 : ℕ) * 0 + 1 * geomSum 2 1 * 1 = 1 := by
  dsimp only
  rw [isDriftLipschitz_iff, hasDiffDriftBounds_iff]
  refine ⟨fun _ ↦ ⟨by norm_num, fun x y u ↦ ?_⟩, ⟨by norm_num, by norm_num, fun x u _ _ ↦ ?_⟩, ?_⟩
  · rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  · have hfx : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • x' + u) =
        fun x' ↦ ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x' + u := rfl
    have hfu : (fun u' : EuclideanSpace ℝ (Fin 1) ↦ (2 : ℝ) • x + u') =
        fun u' ↦ (2 : ℝ) • x + (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) u' := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfx]
      exact ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
        |>.differentiableAt.add_const u
    · rw [hfx, fderiv_add_const, ContinuousLinearMap.fderiv, norm_smul,
        Real.norm_of_nonneg (by norm_num)]
      have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      nlinarith
    · rw [hfu]
      exact (ContinuousLinearMap.id ℝ _).differentiableAt.const_add ((2 : ℝ) • x)
    · rw [hfu, fderiv_const_add, ContinuousLinearMap.fderiv]
      exact ContinuousLinearMap.norm_id_le
  · refine ⟨?_, by norm_num, ?_⟩
    · simp [detTrajectory_succ]
    · rw [geomSum_succ, geomSum_zero]
      norm_num

/-- **Erratum E2(b) counterexample**:
On the non-convex two-point input set $\mathcal{U} = \{-e_0, e_0\} \subseteq \mathbb{R}^1$, the
smooth drift $f(x, u, t) = \sin(\frac{\pi}{2} u)$ satisfies `IsDriftLipschitz f (fun _ ↦ 0)`,
$D_x f(x, u, t) = 0$, and $D_u f(x, u, t) = 0$ for all $u \in \mathcal{U}$ ($L_d = 0, \rho = 0$),
yet $\|f(0, e_0, 0) - f(0, -e_0, 0)\| = 2 > 0$. Thus convexity of $\mathcal{U}$ is necessary for
the Mean Value Theorem step in `detTrajectory_norm_sub_le_of_hasDiffDriftBounds`. -/
theorem errata_E2_nonconvex_input_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℕ →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ u _ ↦ EuclideanSpace.single (0 : Fin 1) (Real.sin (Real.pi / 2 * u 0))
    let Uset : Set (EuclideanSpace ℝ (Fin 1)) :=
      {-EuclideanSpace.single (0 : Fin 1) (1 : ℝ), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)}
    IsDriftLipschitz f (fun _ ↦ 0) ∧
      HasDiffDriftBounds f Uset 0 0 ∧
      ‖f 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 -
        f 0 (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0‖ = 2 := by
  dsimp only
  rw [isDriftLipschitz_iff, hasDiffDriftBounds_iff]
  refine ⟨fun _ ↦ ⟨le_rfl, fun x y u ↦ by simp⟩, ⟨le_rfl, le_rfl, fun _ u _ hu ↦ ?_⟩, ?_⟩
  · let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun u' ↦ Real.pi / 2 * u' 0
    let Lsingle : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hproj : DifferentiableAt ℝ (fun u' : EuclideanSpace ℝ (Fin 1) ↦ u' 0) u :=
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt
    have hg : DifferentiableAt ℝ g u :=
      (differentiableAt_const _).mul hproj
    have hsin : DifferentiableAt ℝ (fun u' ↦ Real.sin (g u')) u :=
      Real.differentiableAt_sin.comp u hg
    have heq :
        (fun u' : EuclideanSpace ℝ (Fin 1) ↦
          EuclideanSpace.single (0 : Fin 1) (Real.sin (Real.pi / 2 * u' 0))) =
        Lsingle ∘ (fun u' ↦ Real.sin (g u')) := by
      ext u' j
      fin_cases j
      simp [Lsingle, g]
    refine ⟨differentiableAt_const _, ?_, ?_, ?_⟩
    · rw [fderiv_const_apply]
      simp
    · rw [heq]
      exact Lsingle.differentiableAt.comp u hsin
    · have hcos : Real.cos (g u) = 0 := by
        rcases hu with rfl | rfl
        · simp [g, Real.cos_neg, Real.cos_pi_div_two]
        · simp [g, Real.cos_pi_div_two]
      have hderiv_sin : fderiv ℝ (fun u' ↦ Real.sin (g u')) u = 0 := by
        rw [fderiv_sin hg, hcos, zero_smul]
      rw [heq, fderiv_comp _ Lsingle.differentiableAt hsin, Lsingle.fderiv,
        hderiv_sin, ContinuousLinearMap.comp_zero, norm_zero]
  · have hpos :
        EuclideanSpace.single (0 : Fin 1)
          (Real.sin (Real.pi / 2 * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)) =
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext j
      fin_cases j
      simp [Real.sin_pi_div_two]
    have hneg :
        EuclideanSpace.single (0 : Fin 1)
          (Real.sin (Real.pi / 2 * (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0)) =
          EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) := by
      ext j
      fin_cases j
      simp [Real.sin_neg, Real.sin_pi_div_two]
    rw [hpos, hneg]
    have hsub :
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) - EuclideanSpace.single (0 : Fin 1) (-1 : ℝ) =
          EuclideanSpace.single (0 : Fin 1) (2 : ℝ) := by
      ext j
      fin_cases j
      simp
      norm_num
    rw [hsub]
    simp

end ErrataE2

end Papers.arxiv_2409_09334
