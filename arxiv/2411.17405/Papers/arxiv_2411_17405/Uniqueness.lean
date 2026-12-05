/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Hieu Giang, "Existence and uniqueness
   results for a nonlinear Budiansky-Sanders shell model", arXiv:2411.17405,
   https://arxiv.org/abs/2411.17405. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17405.Existence

/-!
# Nonlinear Budiansky--Sanders Shell Model: Uniqueness of Minimizers

Formalizes Section 4, Theorem `\ref{s4-t2}` (Steps 1--3, `\eqref{s4-t2-e1}`--`\eqref{s4-t2-e11}`)
of Trung Hieu Giang, *Existence and uniqueness results for a nonlinear Budiansky-Sanders shell
model* (`arXiv:2411.17405v1`):

* `Papers.arxiv_2411_17405.minimizer_strain_bound`: Step 1 (`\eqref{s4-t2-e1}`--
  `\eqref{s4-t2-e5}`) — linear in-force-norm $O(\max_i \|f^i\|_2)$ bounds on
  $\sum_{\alpha,\beta} \|G^{BS}_{\alpha\beta}(\boldsymbol{\eta}_{\boldsymbol{f}})\|_2$ and
  $\sum_{\alpha,\beta} \|\rho^{BS}_{\alpha\beta}(\boldsymbol{\eta}_{\boldsymbol{f}})\|_2$ for
  any global minimizer $\boldsymbol{\eta}_{\boldsymbol{f}} \in \mathbb{X}_0$ under small forces.
* `Papers.arxiv_2411_17405.totalEnergy_taylor_lower_bound`: Step 3 (`\eqref{s4-t2-e8}`--
  `\eqref{s4-t2-e11}`) — quantitative coercive lower bound on
  $J_{BS}(\boldsymbol{\eta}) - J_{BS}(\boldsymbol{\eta}_{\boldsymbol{f}})$ around any critical
  point $\boldsymbol{\eta}_{\boldsymbol{f}} \in \mathbb{X}_0$.
* `Papers.arxiv_2411_17405.unique_minimizer_of_small_force` and
  `Papers.arxiv_2411_17405.existsUnique_minimizer_small_force`: Theorem `\ref{s4-t2}` —
  uniqueness (and existence-uniqueness) of the global minimizer in $\mathbb{X}_0$ when the
  applied force $\boldsymbol{f} \in (L^2(\Omega))^3$ is sufficiently small.
* `Papers.arxiv_2411_17405.existsUnique_minimizer_ellipticParaboloidShell` and
  `Papers.arxiv_2411_17405.existsUnique_minimizer_cylinderShell`: concrete non-vacuity
  instantiations on curved shells.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric ParametricSurface Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2411_17405

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Step 1: Small-force strain bounds `\eqref{s4-t2-e1}`--`\eqref{s4-t2-e5}` -/

private lemma sq_sum_eight_le (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma sq_sum_fin2_fin2_le_four (f : Fin 2 → Fin 2 → ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2, f α β) ^ 2 ≤
      4 * ∑ α : Fin 2, ∑ β : Fin 2, (f α β) ^ 2 := by
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (f 0 0 - f 0 1), sq_nonneg (f 0 0 - f 1 0),
    sq_nonneg (f 0 0 - f 1 1), sq_nonneg (f 0 1 - f 1 0),
    sq_nonneg (f 0 1 - f 1 1), sq_nonneg (f 1 0 - f 1 1)]

/-- Step 1 of the proof of Theorem `\ref{s4-t2}` (`\eqref{s4-t2-e1}`--`\eqref{s4-t2-e5}`):
for sufficiently small applied forces `f` with `l := max_i ‖f^i‖_2 < δ₁`, every global minimizer
`η_f ∈ 𝕏₀` satisfies
`∑_{α,β} ‖G^{BS}_{αβ}(η_f)‖_2 ≤ M * l` and `∑_{α,β} ‖ρ^{BS}_{αβ}(η_f)‖_2 ≤ M * l`. -/
theorem minimizer_strain_bound (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ δ₁ M : ℝ, 0 < δ₁ ∧ 0 < M ∧
      ∀ (f : ForceField G) {η_f : AdmissibleSpace G},
        IsMinOn (totalEnergy G ε lam mu f) Set.univ η_f →
        max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < δ₁ →
        (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η_f α β‖) ≤
            M * max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) ∧
          (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η_f α β‖) ≤
            M * max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) := by
  obtain ⟨c_W, _, C₂, hc_W, _, hC₂, hstep1⟩ := totalEnergy_ge_step1 G hε0 hε1 hlam hmu
  obtain ⟨C', hC', hadm⟩ := exists_admissibleNorm_le_modifiedStrainBending G
  let K : ℝ := C₂ * C'
  have hK : 0 < K := by positivity
  refine ⟨c_W / (16 * K), 16 * K / c_W, by positivity, by positivity, ?_⟩
  intro f η_f hmin hl_lt
  let l : ℝ := max ‖f 0‖ (max ‖f 1‖ ‖f 2‖)
  have hl0 : 0 ≤ l := le_trans (norm_nonneg (f 0)) (le_max_left _ _)
  obtain ⟨M_a, hMa0, hMa⟩ :
      ∃ M_a : ℝ, 0 ≤ M_a ∧ ∀ y ∈ (G.Ω : Set ℝ²), |partialDerivAreaSum G y| ≤ M_a := by
    rcases (G.Ω : Set ℝ²).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun y hy ↦ by rw [hemp] at hy; exact False.elim hy⟩
    · obtain ⟨y₀, _, hmax⟩ := G.hb.isCompact_closure.exists_isMaxOn hne.closure
        (continuousOn_partialDerivAreaSum G).norm
      refine ⟨‖partialDerivAreaSum G y₀‖, norm_nonneg _, fun y hy ↦ ?_⟩
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hmax (subset_closure hy)
  have h0_wit : IsSpecialForceWitness G 0 0 := by
    have hval0 :
        (W1p.value (0 : W1p volume G.Ω 2) : Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²))) = 0 := by
      rw [← W1p.valueL_apply]; exact map_zero _
    refine ⟨?_, ?_, ?_⟩ <;> simp [hval0]
  have hE_le0 : totalEnergy G ε lam mu f η_f ≤ 0 := by
    have h1 := isMinOn_iff.mp hmin 0 (mem_univ _)
    rwa [totalEnergy_zero] at h1
  have hE_ge := hstep1 0 f f 0 h0_wit (fun i ↦ (zero_add (f i)).symm) hMa0 hMa η_f
  have h0norm : ‖((0 : W1p volume G.Ω 2) : W1p volume G.Ω 2)‖ = 0 := norm_zero
  simp only [h0norm, mul_zero, zero_mul, sub_zero, add_zero] at hE_ge
  let M_sum : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η_f α β‖
  let B_sum : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η_f α β‖
  let M_sq : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η_f α β‖ ^ 2
  let B_sq : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G η_f α β‖ ^ 2
  have hM_sum_nn : 0 ≤ M_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB_sum_nn : 0 ≤ B_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM_sq_nn : 0 ≤ M_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hB_sq_nn : 0 ≤ B_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hadm' : admissibleNorm G η_f ≤ C' * (M_sum + B_sum + B_sq) := by
    have h1 := hadm η_f
    have hsplit : ∑ α : Fin 2, ∑ β : Fin 2,
        (‖modifiedMembraneStrain G η_f α β‖ + ‖modifiedBendingStrain G η_f α β‖) =
        M_sum + B_sum := by
      simp only [M_sum, B_sum, Fin.sum_univ_two]; ring
    rwa [hsplit] at h1
  have hquad_le : c_W * (M_sq + B_sq) ≤ K * l * (M_sum + B_sum + B_sq) := by
    have h1 : c_W * (M_sq + B_sq) ≤ C₂ * l * admissibleNorm G η_f := by linarith
    have h2 : C₂ * l * admissibleNorm G η_f ≤ C₂ * l * (C' * (M_sum + B_sum + B_sq)) :=
      mul_le_mul_of_nonneg_left hadm' (by positivity)
    exact h1.trans (h2.trans_eq (by dsimp only [K]; ring))
  have hsq_eight : (M_sum + B_sum) ^ 2 ≤ 8 * (M_sq + B_sq) := by
    have h1 := sq_sum_eight_le M_sum B_sum
    have h2 : M_sum ^ 2 ≤ 4 * M_sq := sq_sum_fin2_fin2_le_four _
    have h3 : B_sum ^ 2 ≤ 4 * B_sq := sq_sum_fin2_fin2_le_four _
    linarith
  have hB_sq_le_sum_sq : B_sq ≤ (M_sum + B_sum) ^ 2 := by
    have h1 : B_sq ≤ B_sum ^ 2 := by
      dsimp only [B_sq, B_sum]
      simp only [Fin.sum_univ_two]
      nlinarith [norm_nonneg (modifiedBendingStrain G η_f 0 0),
        norm_nonneg (modifiedBendingStrain G η_f 0 1),
        norm_nonneg (modifiedBendingStrain G η_f 1 0),
        norm_nonneg (modifiedBendingStrain G η_f 1 1)]
    nlinarith [mul_nonneg hM_sum_nn hB_sum_nn]
  have hKl_lt : K * l < c_W / 16 := by
    have hmul : l * (16 * K) < c_W := (lt_div_iff₀ (by positivity)).mp hl_lt
    linarith
  have hlin_sq : (c_W / 16) * (M_sum + B_sum) ^ 2 ≤ K * l * (M_sum + B_sum) := by
    have h1 : (c_W / 8) * (M_sum + B_sum) ^ 2 ≤ c_W * (M_sq + B_sq) := by nlinarith
    have h2 : K * l * B_sq ≤ (c_W / 16) * (M_sum + B_sum) ^ 2 :=
      mul_le_mul hKl_lt.le hB_sq_le_sum_sq hB_sq_nn (by positivity)
    have h3 : K * l * (M_sum + B_sum + B_sq) = K * l * (M_sum + B_sum) + K * l * B_sq := by
      ring
    linarith
  have hsum_le : M_sum + B_sum ≤ (16 * K / c_W) * l := by
    by_cases hS : M_sum + B_sum = 0
    · rw [hS]; positivity
    · have hS_pos : 0 < M_sum + B_sum :=
        lt_of_le_of_ne (add_nonneg hM_sum_nn hB_sum_nn) (Ne.symm hS)
      have hcancel : (c_W / 16) * (M_sum + B_sum) ≤ K * l := by
        nlinarith [sq (M_sum + B_sum)]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_W]
      linarith
  exact ⟨by linarith, by linarith⟩

/-! ### Step 3: Coercive Taylor lower bound and Theorem `\ref{s4-t2}` -/

private lemma continuousOn_invFirstFundForm (G : ShellGeometry) (i j : Fin 2) :
    ContinuousOn (fun p ↦ invFirstFundForm G.θ p i j) (closure (G.Ω : Set ℝ²)) := by
  have hθ2 : ContDiffOn ℝ 2 G.θ G.V := G.hθ.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)
  have hI0 (a b : Fin 2) : ContinuousOn (fun p ↦ firstFundForm G.θ p a b) G.V := by
    have ha := (hθ2.fderiv_of_isOpen G.hV (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ³
      (EuclideanSpace.single (𝕜 := ℝ) a 1)).continuous.comp_continuousOn ha).inner
      ((ContinuousLinearMap.apply ℝ ℝ³
        (EuclideanSpace.single (𝕜 := ℝ) b 1)).continuous.comp_continuousOn ha)
  have hdet : ContinuousOn (fun p ↦ (firstFundForm G.θ p).det) G.V := by
    simp_rw [Matrix.det_fin_two]
    exact ((hI0 0 0).mul (hI0 1 1)).sub ((hI0 0 1).mul (hI0 1 0))
  have hadj : ContinuousOn (fun p ↦ (firstFundForm G.θ p).adjugate i j) G.V := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact hI0 1 1
    · exact (hI0 0 1).neg
    · exact (hI0 1 0).neg
    · exact hI0 0 0
  refine ContinuousOn.mono ?_ G.hclV
  refine ((hdet.inv₀ fun p hp ↦ ((firstFundForm_det_pos_iff G.θ p).mpr (G.hnc p hp)).ne').mul
    hadj).congr fun p _ ↦ ?_
  change invFirstFundForm G.θ p i j =
    (firstFundForm G.θ p).det⁻¹ * (firstFundForm G.θ p).adjugate i j
  rw [invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]

private lemma exists_invFirstFundForm_bound (G : ShellGeometry) :
    ∃ M_inv : ℝ, 0 ≤ M_inv ∧
      ∀ (i j : Fin 2) {y : ℝ²}, y ∈ (G.Ω : Set ℝ²) → |invFirstFundForm G.θ y i j| ≤ M_inv := by
  rcases (G.Ω : Set ℝ²).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun _ _ y hy ↦ by rw [hemp] at hy; exact False.elim hy⟩
  · have hbound (i j : Fin 2) :
        ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ (G.Ω : Set ℝ²), |invFirstFundForm G.θ y i j| ≤ M := by
      obtain ⟨y₀, _, hmax⟩ := G.hb.isCompact_closure.exists_isMaxOn hne.closure
        (continuousOn_invFirstFundForm G i j).norm
      refine ⟨‖invFirstFundForm G.θ y₀ i j‖, norm_nonneg _, fun y hy ↦ ?_⟩
      simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs] using hmax (subset_closure hy)
    obtain ⟨M00, h00_nn, h00⟩ := hbound 0 0
    obtain ⟨M01, h01_nn, h01⟩ := hbound 0 1
    obtain ⟨M10, h10_nn, h10⟩ := hbound 1 0
    obtain ⟨M11, h11_nn, h11⟩ := hbound 1 1
    refine ⟨max (max M00 M01) (max M10 M11), by positivity, fun i j y hy ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact (h00 y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (h01 y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (h10 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h11 y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma incrementMembraneStrain_symm_ae (G : ShellGeometry)
    (η₀ ζ : AdmissibleSpace G) :
    ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      (Matrix.of fun α β ↦ incrementMembraneStrain G η₀ ζ α β y).IsSymm := by
  have h1 := modifiedMembraneStrain_symm_ae G (η₀ + ζ)
  have h2 := modifiedMembraneStrain_symm_ae G η₀
  have hadd01 := Lp.coeFn_add (modifiedMembraneStrain G η₀ 0 1)
    (incrementMembraneStrain G η₀ ζ 0 1)
  have hadd10 := Lp.coeFn_add (modifiedMembraneStrain G η₀ 1 0)
    (incrementMembraneStrain G η₀ ζ 1 0)
  have h01 : modifiedMembraneStrain G (η₀ + ζ) 0 1 =
      modifiedMembraneStrain G η₀ 0 1 + incrementMembraneStrain G η₀ ζ 0 1 :=
    modifiedMembraneStrain_add G η₀ ζ 0 1
  have h10 : modifiedMembraneStrain G (η₀ + ζ) 1 0 =
      modifiedMembraneStrain G η₀ 1 0 + incrementMembraneStrain G η₀ ζ 1 0 :=
    modifiedMembraneStrain_add G η₀ ζ 1 0
  filter_upwards [(h1.and h2).and (hadd01.and hadd10)] with y ⟨⟨hs1, hs2⟩, ⟨ha01, ha10⟩⟩
  ext α β
  fin_cases α <;> fin_cases β
  · rfl
  · have htot : modifiedMembraneStrain G (η₀ + ζ) 1 0 y =
        modifiedMembraneStrain G (η₀ + ζ) 0 1 y := congrFun (congrFun hs1 0) 1
    have hbase : modifiedMembraneStrain G η₀ 1 0 y =
        modifiedMembraneStrain G η₀ 0 1 y := congrFun (congrFun hs2 0) 1
    have hp01 : modifiedMembraneStrain G (η₀ + ζ) 0 1 y =
        modifiedMembraneStrain G η₀ 0 1 y + incrementMembraneStrain G η₀ ζ 0 1 y := by
      rw [h01]; exact ha01
    have hp10 : modifiedMembraneStrain G (η₀ + ζ) 1 0 y =
        modifiedMembraneStrain G η₀ 1 0 y + incrementMembraneStrain G η₀ ζ 1 0 y := by
      rw [h10]; exact ha10
    change incrementMembraneStrain G η₀ ζ 1 0 y = incrementMembraneStrain G η₀ ζ 0 1 y
    linarith
  · have htot : modifiedMembraneStrain G (η₀ + ζ) 1 0 y =
        modifiedMembraneStrain G (η₀ + ζ) 0 1 y := congrFun (congrFun hs1 0) 1
    have hbase : modifiedMembraneStrain G η₀ 1 0 y =
        modifiedMembraneStrain G η₀ 0 1 y := congrFun (congrFun hs2 0) 1
    have hp01 : modifiedMembraneStrain G (η₀ + ζ) 0 1 y =
        modifiedMembraneStrain G η₀ 0 1 y + incrementMembraneStrain G η₀ ζ 0 1 y := by
      rw [h01]; exact ha01
    have hp10 : modifiedMembraneStrain G (η₀ + ζ) 1 0 y =
        modifiedMembraneStrain G η₀ 1 0 y + incrementMembraneStrain G η₀ ζ 1 0 y := by
      rw [h10]; exact ha10
    change incrementMembraneStrain G η₀ ζ 0 1 y = incrementMembraneStrain G η₀ ζ 1 0 y
    linarith
  · rfl

private lemma integrable_sum2 {μ : Measure ℝ²} (f : Fin 2 → ℝ² → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun y ↦ ∑ i : Fin 2, f i y) μ := by
  simp only [Fin.sum_univ_two]
  exact (hf 0).add (hf 1)

private lemma integral_sum2 {μ : Measure ℝ²} (f : Fin 2 → ℝ² → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    (∫ y, ∑ i : Fin 2, f i y ∂μ) = ∑ i : Fin 2, ∫ y, f i y ∂μ := by
  simp only [Fin.sum_univ_two]
  exact integral_add (hf 0) (hf 1)

private lemma quad_elasticity_lower_bound (G : ShellGeometry) {lam mu c_e aMin w : ℝ}
    (hc_e : 0 < c_e) (haMin : 0 < aMin) (hw : 0 ≤ w)
    (haMin_le : ∀ y ∈ (G.Ω : Set ℝ²), aMin ≤ areaElement G.θ y)
    (hcoerc : ∀ y ∈ (G.Ω : Set ℝ²), ∀ t : Matrix (Fin 2) (Fin 2) ℝ, t.IsSymm →
      c_e * ∑ α : Fin 2, ∑ β : Fin 2, (t α β) ^ 2 ≤
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * t σ τ * t α β)
    (T : Fin 2 → Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
    (hsym : ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      (Matrix.of fun α β ↦ T α β y).IsSymm) :
    (c_e * aMin * w) * ∑ α : Fin 2, ∑ β : Fin 2, ‖T α β‖ ^ 2 ≤
      ∫ y in (G.Ω : Set ℝ²),
        (w * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y) *
        areaElement G.θ y := by
  have hae : ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      (c_e * aMin * w) * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y ≤
      (w * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y) * areaElement G.θ y := by
    filter_upwards [ae_restrict_mem G.Ω.isOpen.measurableSet, hsym] with y hyΩ hty
    have hell := hcoerc y hyΩ (Matrix.of fun α β ↦ T α β y) hty
    have hnonneg : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have hquad : c_e * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y ≤
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y := by
      calc c_e * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y
          = c_e * ∑ α : Fin 2, ∑ β : Fin 2, (T α β y) ^ 2 := by simp_rw [sq]
        _ ≤ ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
              elasticityTensor G lam mu y α β σ τ * T σ τ y * T α β y := hell
        _ = ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
              elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
              Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    have ha_le : aMin ≤ areaElement G.θ y := haMin_le y hyΩ
    have h1 : w * (c_e * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y) ≤
        w * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y :=
      mul_le_mul_of_nonneg_left hquad hw
    have hpos_lhs : 0 ≤ w * (c_e * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y) := by positivity
    nlinarith [show (c_e * aMin * w) * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y =
      aMin * (w * (c_e * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y)) by ring]
  have hint_l : Integrable (fun y ↦
      (c_e * aMin * w) * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y)
      (volume.restrict (G.Ω : Set ℝ²)) :=
    (integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦
      lp2_integrable_mul (T α β) (T α β)).const_mul _
  have hint_r : Integrable (fun y ↦
      (w * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y) * areaElement G.θ y)
      (volume.restrict (G.Ω : Set ℝ²)) := by
    have hrew : (fun y ↦
        (w * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y) * areaElement G.θ y) =
        fun y ↦ w * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) * (T α β y * T σ τ y) := by
      ext y; simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
        Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
    have hint_term (α β σ τ : Fin 2) :
        Integrable (fun y ↦ (elasticityTensor G lam mu y α β σ τ * areaElement G.θ y) *
          (T α β y * T σ τ y)) (volume.restrict (G.Ω : Set ℝ²)) := by
      have hcont : ContinuousOn (fun y ↦ elasticityTensor G lam mu y α β σ τ * areaElement G.θ y)
          (closure (G.Ω : Set ℝ²)) := by
        have hcomp : ContinuousOn (fun y ↦ elasticityTensor G lam mu y α β σ τ)
            (closure (G.Ω : Set ℝ²)) := by
          simp only [elasticityTensor_def, shellElasticTensor_def]
          have ha1 := continuousOn_invFirstFundForm G α β
          have ha2 := continuousOn_invFirstFundForm G σ τ
          have ha3 := continuousOn_invFirstFundForm G α σ
          have ha4 := continuousOn_invFirstFundForm G β τ
          have ha5 := continuousOn_invFirstFundForm G α τ
          have ha6 := continuousOn_invFirstFundForm G β σ
          exact ((continuousOn_const.mul ha1).mul ha2).add
            (continuousOn_const.mul ((ha3.mul ha4).add (ha5.mul ha6)))
        exact hcomp.mul G.harea_cont
      refine (lp2_integrable_mul
          (continuousOnClosureMulL G.hb hcont (T α β)) (T σ τ)).congr ?_
      filter_upwards [continuousOnClosureMulL_apply_ae G.hb hcont (T α β)] with y hy
      rw [hy]; ring
    rw [hrew]
    exact (integrable_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦
      integrable_sum2 _ fun σ ↦ integrable_sum2 _ fun τ ↦ hint_term α β σ τ).const_mul w
  have hint_eq : (∫ y in (G.Ω : Set ℝ²),
      (c_e * aMin * w) * ∑ α : Fin 2, ∑ β : Fin 2, T α β y * T α β y) =
      (c_e * aMin * w) * ∑ α : Fin 2, ∑ β : Fin 2, ‖T α β‖ ^ 2 := by
    rw [integral_const_mul,
      integral_sum2 _ fun α ↦ integrable_sum2 _ fun β ↦ lp2_integrable_mul (T α β) (T α β)]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [integral_sum2 _ fun β ↦ lp2_integrable_mul (T α β) (T α β)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    exact (lp2_norm_sq_eq_integral (T α β)).symm
  rw [← hint_eq]
  exact integral_mono_ae hint_l hint_r hae

private lemma coupling_integral_abs_le (G : ShellGeometry) {M_inv aMax : ℝ}
    (hMinv : 0 ≤ M_inv) (haMax : 0 ≤ aMax)
    (hMinv_le : ∀ (i j : Fin 2) {y : ℝ²}, y ∈ (G.Ω : Set ℝ²) → |invFirstFundForm G.θ y i j| ≤ M_inv)
    (haMax_le : ∀ y ∈ (G.Ω : Set ℝ²), areaElement G.θ y ≤ aMax)
    (η₀ ζ : AdmissibleSpace G) (i j k l α β σ τ : Fin 2) :
    |∫ y in (G.Ω : Set ℝ²),
        invFirstFundForm G.θ y i j * invFirstFundForm G.θ y k l *
          modifiedMembraneStrain G η₀ α β y *
          W1p.value (normalRot G ζ σ).1 y *
          W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y| ≤
      (M_inv ^ 2 * aMax) * ‖modifiedMembraneStrain G η₀ α β‖ *
        (1 / 2 : ℝ) *
          ((eLpNorm (W1p.value (normalRot G ζ σ : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2 +
            (eLpNorm (W1p.value (normalRot G ζ τ : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2) := by
  let w : ℝ² → ℝ := fun y ↦
    invFirstFundForm G.θ y i j * invFirstFundForm G.θ y k l * areaElement G.θ y
  have hw_cont : ContinuousOn w (closure (G.Ω : Set ℝ²)) :=
    ((continuousOn_invFirstFundForm G i j).mul (continuousOn_invFirstFundForm G k l)).mul
      G.harea_cont
  have hw_bound : ∀ y ∈ (G.Ω : Set ℝ²), |w y| ≤ M_inv ^ 2 * aMax := by
    intro y hy
    dsimp only [w]
    rw [abs_mul, abs_mul, abs_of_nonneg (areaElement_nonneg G.θ y)]
    have h1 := hMinv_le i j hy
    have h2 := hMinv_le k l hy
    have h3 := haMax_le y hy
    have h12 : |invFirstFundForm G.θ y i j| * |invFirstFundForm G.θ y k l| ≤ M_inv ^ 2 := by
      nlinarith [abs_nonneg (invFirstFundForm G.θ y i j), abs_nonneg (invFirstFundForm G.θ y k l)]
    nlinarith [sq_nonneg M_inv, areaElement_nonneg G.θ y]
  have hae : (fun y ↦
      invFirstFundForm G.θ y i j * invFirstFundForm G.θ y k l *
        modifiedMembraneStrain G η₀ α β y *
        W1p.value (normalRot G ζ σ).1 y *
        W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) =ᵐ[
      volume.restrict (G.Ω : Set ℝ²)]
      fun y ↦ modifiedMembraneStrain G η₀ α β y *
        w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y * w y := by
    filter_upwards [w1p0MulL2_apply_ae G (normalRot G ζ σ) (normalRot G ζ τ)] with y hy
    dsimp only [w]; rw [hy]; ring
  have hint : Integrable (fun y ↦
      modifiedMembraneStrain G η₀ α β y *
        w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y * w y)
      (volume.restrict (G.Ω : Set ℝ²)) := by
    refine (lp2_integrable_mul
        (continuousOnClosureMulL G.hb hw_cont (modifiedMembraneStrain G η₀ α β))
        (w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ))).congr ?_
    filter_upwards [continuousOnClosureMulL_apply_ae G.hb hw_cont
      (modifiedMembraneStrain G η₀ α β)] with y hy
    rw [hy]; ring
  have hint_rhs : Integrable (fun y ↦
      (M_inv ^ 2 * aMax) *
        (|modifiedMembraneStrain G η₀ α β y| *
          |w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y|))
      (volume.restrict (G.Ω : Set ℝ²)) :=
    ((lp2_integrable_mul (modifiedMembraneStrain G η₀ α β)
      (w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ))).abs.congr
      (Eventually.of_forall fun y ↦ abs_mul _ _)).const_mul _
  have hae_norm : ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      ‖modifiedMembraneStrain G η₀ α β y *
        w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y * w y‖ ≤
      (M_inv ^ 2 * aMax) *
        (|modifiedMembraneStrain G η₀ α β y| *
          |w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y|) := by
    filter_upwards [ae_restrict_mem G.Ω.isOpen.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hw_bound y hy
    have hprod_nn : 0 ≤ |modifiedMembraneStrain G η₀ α β y| *
        |w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have hcs : (∫ y in (G.Ω : Set ℝ²),
      |modifiedMembraneStrain G η₀ α β y| *
        |w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y|) ≤
      ‖modifiedMembraneStrain G η₀ α β‖ *
        ‖w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ)‖ := by
    let u := modifiedMembraneStrain G η₀ α β
    let v := w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ)
    change (∫ y in (G.Ω : Set ℝ²), |u y| * |v y|) ≤ ‖u‖ * ‖v‖
    by_cases hu0 : ‖u‖ = 0
    · have hu_eq : u = 0 := norm_eq_zero.mp hu0
      have hae0 : (fun y ↦ |u y| * |v y|) =ᵐ[volume.restrict (G.Ω : Set ℝ²)] fun _ ↦ 0 := by
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (G.Ω : Set ℝ²))] with y hy0
        rw [hu_eq, hy0]; simp
      rw [integral_congr_ae hae0, integral_zero, hu0, zero_mul]
    · by_cases hv0 : ‖v‖ = 0
      · have hv_eq : v = 0 := norm_eq_zero.mp hv0
        have hae0 : (fun y ↦ |u y| * |v y|) =ᵐ[volume.restrict (G.Ω : Set ℝ²)] fun _ ↦ 0 := by
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (G.Ω : Set ℝ²))] with y hy0
          rw [hv_eq, hy0]; simp
        rw [integral_congr_ae hae0, integral_zero, hv0, mul_zero]
      · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
        let t : ℝ := ‖v‖ / ‖u‖
        have ht_pos : 0 < t := div_pos hv_pos hu_pos
        have hint_lhs : Integrable (fun y ↦ |u y| * |v y|) (volume.restrict (G.Ω : Set ℝ²)) :=
          (lp2_integrable_mul u v).abs.congr (Eventually.of_forall fun y ↦ abs_mul _ _)
        have hint_amgm : Integrable (fun y ↦ (t / 2) * (u y * u y) + (1 / (2 * t)) * (v y * v y))
            (volume.restrict (G.Ω : Set ℝ²)) :=
          ((lp2_integrable_mul u u).const_mul _).add ((lp2_integrable_mul v v).const_mul _)
        have hpt : ∀ y, |u y| * |v y| ≤ (t / 2) * (u y * u y) + (1 / (2 * t)) * (v y * v y) := by
          intro y
          have hsq : 0 ≤ (t * |u y| - |v y|) ^ 2 := sq_nonneg _
          have hau : |u y| ^ 2 = u y * u y := by rw [sq_abs, sq]
          have hav : |v y| ^ 2 = v y * v y := by rw [sq_abs, sq]
          have h1 : 2 * t * (|u y| * |v y|) ≤ t ^ 2 * (u y * u y) + v y * v y := by nlinarith
          have h2 : |u y| * |v y| ≤ (t ^ 2 * (u y * u y) + v y * v y) / (2 * t) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith)
          refine h2.trans_eq ?_
          field_simp [ht_pos.ne']
        calc (∫ y in (G.Ω : Set ℝ²), |u y| * |v y|)
            ≤ ∫ y in (G.Ω : Set ℝ²), ((t / 2) * (u y * u y) + (1 / (2 * t)) * (v y * v y)) :=
              integral_mono hint_lhs hint_amgm hpt
          _ = (t / 2) * ‖u‖ ^ 2 + (1 / (2 * t)) * ‖v‖ ^ 2 := by
              rw [integral_add ((lp2_integrable_mul u u).const_mul _)
                ((lp2_integrable_mul v v).const_mul _),
                integral_const_mul, integral_const_mul,
                ← lp2_norm_sq_eq_integral, ← lp2_norm_sq_eq_integral]
          _ = ‖u‖ * ‖v‖ := by
              dsimp only [t]
              field_simp [hu_pos.ne', hv_pos.ne']
              norm_num
  have hmul_le := norm_w1p0MulL2_le G (normalRot G ζ σ) (normalRot G ζ τ)
  let nσ := (eLpNorm (W1p.value (normalRot G ζ σ : W1p volume G.Ω 2) : ℝ² → ℝ) 4
    (volume.restrict (G.Ω : Set ℝ²))).toReal
  let nτ := (eLpNorm (W1p.value (normalRot G ζ τ : W1p volume G.Ω 2) : ℝ² → ℝ) 4
    (volume.restrict (G.Ω : Set ℝ²))).toReal
  have hamgm : nσ * nτ ≤ (1 / 2 : ℝ) * (nσ ^ 2 + nτ ^ 2) := by nlinarith [sq_nonneg (nσ - nτ)]
  calc |∫ y in (G.Ω : Set ℝ²),
          invFirstFundForm G.θ y i j * invFirstFundForm G.θ y k l *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y|
      = |∫ y in (G.Ω : Set ℝ²),
          modifiedMembraneStrain G η₀ α β y *
            w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y * w y| := by
        rw [integral_congr_ae hae]
    _ ≤ ∫ y in (G.Ω : Set ℝ²),
          ‖modifiedMembraneStrain G η₀ α β y *
            w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y * w y‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ y in (G.Ω : Set ℝ²),
          (M_inv ^ 2 * aMax) *
            (|modifiedMembraneStrain G η₀ α β y| *
              |w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y|) :=
        integral_mono_ae hint.norm hint_rhs hae_norm
    _ = (M_inv ^ 2 * aMax) * ∫ y in (G.Ω : Set ℝ²),
          |modifiedMembraneStrain G η₀ α β y| *
            |w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ) y| := integral_const_mul _ _
    _ ≤ (M_inv ^ 2 * aMax) *
          (‖modifiedMembraneStrain G η₀ α β‖ *
            ‖w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ)‖) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ (M_inv ^ 2 * aMax) * ‖modifiedMembraneStrain G η₀ α β‖ *
          (1 / 2 : ℝ) * (nσ ^ 2 + nτ ^ 2) := by
        have h1 :
            ‖w1p0MulL2 G (normalRot G ζ σ) (normalRot G ζ τ)‖ ≤ (1 / 2 : ℝ) * (nσ ^ 2 + nτ ^ 2) :=
          hmul_le.trans hamgm
        have hcoeff_nn : 0 ≤ (M_inv ^ 2 * aMax) * ‖modifiedMembraneStrain G η₀ α β‖ := by
          positivity
        nlinarith

private lemma coupling_four_sum_abs_le (G : ShellGeometry) {M_inv aMax C_rot : ℝ}
    (hMinv : 0 ≤ M_inv) (haMax : 0 < aMax) (hC_rot : 0 < C_rot)
    (hMinv_le : ∀ (i j : Fin 2) {y : ℝ²}, y ∈ (G.Ω : Set ℝ²) → |invFirstFundForm G.θ y i j| ≤ M_inv)
    (haMax_le : ∀ y ∈ (G.Ω : Set ℝ²), areaElement G.θ y ≤ aMax)
    (hrot : ∀ ζ : AdmissibleSpace G,
      ∑ α : Fin 2, (eLpNorm (W1p.value (normalRot G ζ α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2 ≤
        C_rot * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2)
    (η₀ ζ : AdmissibleSpace G)
    (i₁ j₁ i₂ j₂ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2) :
    |∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
      ∫ y in (G.Ω : Set ℝ²),
        invFirstFundForm G.θ y (i₁ α β σ τ) (j₁ α β σ τ) *
          invFirstFundForm G.θ y (i₂ α β σ τ) (j₂ α β σ τ) *
          modifiedMembraneStrain G η₀ α β y *
          W1p.value (normalRot G ζ σ).1 y *
          W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y| ≤
    4 * (M_inv ^ 2 * aMax) * C_rot *
      (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η₀ α β‖) *
      (∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2) := by
  let n₄ : Fin 2 → ℝ := fun σ ↦
    (eLpNorm (W1p.value (normalRot G ζ σ : W1p volume G.Ω 2) : ℝ² → ℝ) 4
      (volume.restrict (G.Ω : Set ℝ²))).toReal
  let G_sum : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η₀ α β‖
  let R_sq : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2
  have hG_sum_nn : 0 ≤ G_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR_sq_nn : 0 ≤ R_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htri :
      |∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        ∫ y in (G.Ω : Set ℝ²),
          invFirstFundForm G.θ y (i₁ α β σ τ) (j₁ α β σ τ) *
            invFirstFundForm G.θ y (i₂ α β σ τ) (j₂ α β σ τ) *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y| ≤
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        |∫ y in (G.Ω : Set ℝ²),
          invFirstFundForm G.θ y (i₁ α β σ τ) (j₁ α β σ τ) *
            invFirstFundForm G.θ y (i₂ α β σ τ) (j₂ α β σ τ) *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)))
  have hterm_le :
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        |∫ y in (G.Ω : Set ℝ²),
          invFirstFundForm G.θ y (i₁ α β σ τ) (j₁ α β σ τ) *
            invFirstFundForm G.θ y (i₂ α β σ τ) (j₂ α β σ τ) *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y|) ≤
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        (M_inv ^ 2 * aMax) * ‖modifiedMembraneStrain G η₀ α β‖ *
          (1 / 2 : ℝ) * (n₄ σ ^ 2 + n₄ τ ^ 2) :=
    Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦
      Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun τ _ ↦
        coupling_integral_abs_le G hMinv haMax.le hMinv_le (fun y hy ↦ (haMax_le y hy))
          η₀ ζ (i₁ α β σ τ) (j₁ α β σ τ) (i₂ α β σ τ) (j₂ α β σ τ) α β σ τ
  have hfact :
      (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        (M_inv ^ 2 * aMax) * ‖modifiedMembraneStrain G η₀ α β‖ *
          (1 / 2 : ℝ) * (n₄ σ ^ 2 + n₄ τ ^ 2)) =
      2 * (M_inv ^ 2 * aMax) * G_sum * (n₄ 0 ^ 2 + n₄ 1 ^ 2) := by
    dsimp only [G_sum]; simp only [Fin.sum_univ_two]; ring
  have hrot_bound : n₄ 0 ^ 2 + n₄ 1 ^ 2 ≤ C_rot * R_sq := by
    have h1 := hrot ζ; dsimp only [n₄, R_sq] at h1 ⊢; rwa [Fin.sum_univ_two] at h1
  calc |∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
        ∫ y in (G.Ω : Set ℝ²),
          invFirstFundForm G.θ y (i₁ α β σ τ) (j₁ α β σ τ) *
            invFirstFundForm G.θ y (i₂ α β σ τ) (j₂ α β σ τ) *
            modifiedMembraneStrain G η₀ α β y *
            W1p.value (normalRot G ζ σ).1 y *
            W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y|
      ≤ 2 * (M_inv ^ 2 * aMax) * G_sum * (n₄ 0 ^ 2 + n₄ 1 ^ 2) :=
        htri.trans (hterm_le.trans_eq hfact)
    _ ≤ 2 * (M_inv ^ 2 * aMax) * G_sum * (C_rot * R_sq) :=
        mul_le_mul_of_nonneg_left hrot_bound (by positivity)
    _ ≤ 4 * (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq := by
        have hnn : 0 ≤ (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq := by positivity
        nlinarith

private lemma quad_elasticity_cW_lower_bound (G : ShellGeometry) {lam mu c_e aMin c_W w : ℝ}
    (hc_e : 0 < c_e) (haMin : 0 < aMin) (hw : 0 ≤ w) (hc_le : c_W ≤ c_e * aMin * w)
    (haMin_le : ∀ y ∈ (G.Ω : Set ℝ²), aMin ≤ areaElement G.θ y)
    (hcoerc : ∀ y ∈ (G.Ω : Set ℝ²), ∀ t : Matrix (Fin 2) (Fin 2) ℝ, t.IsSymm →
      c_e * ∑ α : Fin 2, ∑ β : Fin 2, (t α β) ^ 2 ≤
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * t σ τ * t α β)
    (T : Fin 2 → Fin 2 → Lp ℝ 2 (volume.restrict (G.Ω : Set ℝ²)))
    (hsym : ∀ᵐ y ∂volume.restrict (G.Ω : Set ℝ²),
      (Matrix.of fun α β ↦ T α β y).IsSymm) :
    c_W * ∑ α : Fin 2, ∑ β : Fin 2, ‖T α β‖ ^ 2 ≤
      ∫ y in (G.Ω : Set ℝ²),
        (w * ∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          elasticityTensor G lam mu y α β σ τ * T α β y * T σ τ y) *
        areaElement G.θ y := by
  have h1 := quad_elasticity_lower_bound G (w := w) hc_e haMin hw haMin_le hcoerc T hsym
  have hsum_nn : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ‖T α β‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right hc_le hsum_nn).trans h1

private lemma taylor_step3_algebra {E₀ E I_A I_1 I_2 I_R c_W C_12 c₁ c₂ K G_sum A_sq R_sq : ℝ}
    (htaylor : E = E₀ + I_A + c₁ * I_1 + c₂ * I_2 + I_R)
    (hquad_A : c_W * A_sq ≤ I_A)
    (hquad_R : c_W * R_sq ≤ I_R)
    (hcoup1 : -c₁ * (K * G_sum * R_sq) ≤ c₁ * I_1)
    (hcoup2 : -c₂ * (K * G_sum * R_sq) ≤ c₂ * I_2)
    (hC12 : (c₁ + c₂) * (K * G_sum * R_sq) ≤ C_12 * G_sum * (A_sq + R_sq)) :
    E₀ + (c_W - C_12 * G_sum) * (A_sq + R_sq) ≤ E := by
  linarith

/-- Step 3 quantitative Taylor lower bound (`\eqref{s4-t2-e8}`--`\eqref{s4-t2-e11}` of `main.tex`):
around any critical point `η₀ ∈ 𝕏₀` of `J_{BS}`, with `ζ := η - η₀`,
`J_{BS}(η) ≥ J_{BS}(η₀) + (c_W - C_12 * ∑_{α,β} ‖G^{BS}_{αβ}(η₀)‖_2) *
  (∑_{α,β} ‖A_{αβ}(η₀, ζ)‖_2^2 + ∑_{α,β} ‖ρ^{BS}_{αβ}(ζ)‖_2^2)`. -/
theorem totalEnergy_taylor_lower_bound (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ c_W C_12 : ℝ, 0 < c_W ∧ 0 < C_12 ∧
      ∀ (f : ForceField G) (η₀ η : AdmissibleSpace G),
        (∀ ζ : AdmissibleSpace G, firstVariation G ε lam mu f η₀ ζ = 0) →
        let ζ := η - η₀
        totalEnergy G ε lam mu f η₀ +
          (c_W - C_12 * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η₀ α β‖) *
            (∑ α : Fin 2, ∑ β : Fin 2, ‖incrementMembraneStrain G η₀ ζ α β‖ ^ 2 +
              ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2) ≤
        totalEnergy G ε lam mu f η := by
  obtain ⟨c_e, hc_e, hcoerc⟩ := elasticityTensor_coercive G hlam hmu
  obtain ⟨aMin, aMax, haMin, haMin_le, ha⟩ := G.areaBounds
  have haMax : 0 < aMax := haMin.trans_le haMin_le
  obtain ⟨M_inv, hMinv, hMinv_le⟩ := exists_invFirstFundForm_bound G
  obtain ⟨C_rot, hC_rot, hrot⟩ := exists_normalRot_L4_sq_le_bending G
  let c_W : ℝ := c_e * aMin * ε ^ 3 / 6
  let C_lam : ℝ := (ε / 2) * (4 * lam * mu / (lam + 2 * mu)) + 2 * ε * mu
  let C_12 : ℝ := 4 * (C_lam + 1) * (M_inv ^ 2 * aMax) * C_rot + 1
  refine ⟨c_W, C_12, by positivity, by positivity, fun f η₀ η hcrit ↦ ?_⟩
  intro ζ
  have htaylor := totalEnergy_taylor_at_critical G ε lam mu f hcrit η
  dsimp only at htaylor
  have hε_pow : ε ^ 3 / 6 ≤ ε / 2 := by
    have h1 : ε ^ 3 ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
    rw [pow_one] at h1
    linarith
  have hc_le_A : c_W ≤ c_e * aMin * (ε / 2) := by
    dsimp only [c_W]; nlinarith [mul_pos hc_e haMin]
  have hc_le_R : c_W ≤ c_e * aMin * (ε ^ 3 / 6) := by
    dsimp only [c_W]; linarith
  have hquad_A := quad_elasticity_cW_lower_bound G hc_e haMin (by positivity) hc_le_A
    (fun y hy ↦ (ha y hy).1) hcoerc
    (incrementMembraneStrain G η₀ ζ) (incrementMembraneStrain_symm_ae G η₀ ζ)
  have hquad_R := quad_elasticity_cW_lower_bound G hc_e haMin (by positivity) hc_le_R
    (fun y hy ↦ (ha y hy).1) hcoerc
    (modifiedBendingStrain G ζ) (modifiedBendingStrain_symm_ae G ζ)
  let G_sum : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η₀ α β‖
  let R_sq : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2
  have hG_sum_nn : 0 ≤ G_sum :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR_sq_nn : 0 ≤ R_sq :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc1_nn : 0 ≤ (ε / 2) * (4 * lam * mu / (lam + 2 * mu)) := by positivity
  have hc2_nn : 0 ≤ 2 * ε * mu := by positivity
  have hbound1 := coupling_four_sum_abs_le G hMinv haMax hC_rot hMinv_le (fun y hy ↦ (ha y hy).2)
    hrot η₀ ζ (fun α _ _ _ ↦ α) (fun _ β _ _ ↦ β) (fun _ _ σ _ ↦ σ) (fun _ _ _ τ ↦ τ)
  have hbound2 := coupling_four_sum_abs_le G hMinv haMax hC_rot hMinv_le (fun y hy ↦ (ha y hy).2)
    hrot η₀ ζ (fun α _ _ _ ↦ α) (fun _ _ σ _ ↦ σ) (fun _ β _ _ ↦ β) (fun _ _ _ τ ↦ τ)
  change _ ≤ 4 * (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq at hbound1 hbound2
  have hcoup1_ge :
      -((ε / 2) * (4 * lam * mu / (lam + 2 * mu))) *
        (4 * (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq) ≤
      (ε / 2) * (4 * lam * mu / (lam + 2 * mu)) *
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          ∫ y in (G.Ω : Set ℝ²),
            invFirstFundForm G.θ y α β * invFirstFundForm G.θ y σ τ *
              modifiedMembraneStrain G η₀ α β y *
              W1p.value (normalRot G ζ σ).1 y *
              W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) :=
    ((neg_mul _ _).trans (neg_mul_eq_mul_neg _ _)).trans_le
      (mul_le_mul_of_nonneg_left ((neg_le_neg hbound1).trans (neg_abs_le _)) hc1_nn)
  have hcoup2_ge :
      -(2 * ε * mu) * (4 * (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq) ≤
      2 * ε * mu *
        (∑ α : Fin 2, ∑ β : Fin 2, ∑ σ : Fin 2, ∑ τ : Fin 2,
          ∫ y in (G.Ω : Set ℝ²),
            invFirstFundForm G.θ y α σ * invFirstFundForm G.θ y β τ *
              modifiedMembraneStrain G η₀ α β y *
              W1p.value (normalRot G ζ σ).1 y *
              W1p.value (normalRot G ζ τ).1 y * areaElement G.θ y) :=
    ((neg_mul _ _).trans (neg_mul_eq_mul_neg _ _)).trans_le
      (mul_le_mul_of_nonneg_left ((neg_le_neg hbound2).trans (neg_abs_le _)) hc2_nn)
  have hA_sq_nn : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ‖incrementMembraneStrain G η₀ ζ α β‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC12_ge :
      ((ε / 2) * (4 * lam * mu / (lam + 2 * mu)) + 2 * ε * mu) *
        (4 * (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq) ≤
      C_12 * G_sum *
        (∑ α : Fin 2, ∑ β : Fin 2, ‖incrementMembraneStrain G η₀ ζ α β‖ ^ 2 + R_sq) := by
    have h1 : C_lam * (4 * (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq) ≤
        C_12 * G_sum * R_sq := by
      dsimp only [C_12]
      have hpos : 0 ≤ (M_inv ^ 2 * aMax) * C_rot * G_sum * R_sq := by positivity
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA_sq_nn) (by positivity))
  exact taylor_step3_algebra htaylor hquad_A hquad_R hcoup1_ge hcoup2_ge hC12_ge

/-- **Uniqueness of the global minimizer under small applied forces** (Theorem `\ref{s4-t2}` of
`main.tex`): for any smooth shell geometry `G : ShellGeometry`, `0 < ε ≤ 1`, `0 ≤ lam`, `0 < mu`,
there exists `δ_u > 0` such that whenever `max_i ‖f^i‖_2 < δ_u`, any two global minimizers
`η₁, η₂ ∈ 𝕏₀` of `totalEnergy G ε lam mu f` are equal. -/
theorem unique_minimizer_of_small_force (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ δ_u : ℝ, 0 < δ_u ∧
      ∀ (f : ForceField G) {η₁ η₂ : AdmissibleSpace G},
        max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < δ_u →
        IsMinOn (totalEnergy G ε lam mu f) Set.univ η₁ →
        IsMinOn (totalEnergy G ε lam mu f) Set.univ η₂ →
        η₁ = η₂ := by
  obtain ⟨δ₁, M, hδ₁, hM, hstrain⟩ := minimizer_strain_bound G hε0 hε1 hlam hmu
  obtain ⟨c_W, C_12, hc_W, hC12, htaylor⟩ := totalEnergy_taylor_lower_bound G hε0 hε1 hlam hmu
  obtain ⟨C_rot, hC_rot, hrot⟩ := exists_normalRot_L4_sq_le_bending G
  obtain ⟨C', hC', hcoerc_lin⟩ := exists_admissibleNorm_le_strainBending G
  refine ⟨min δ₁ (c_W / (2 * C_12 * M)), lt_min hδ₁ (by positivity),
    fun f η₁ η₂ hf hmin1 hmin2 ↦ ?_⟩
  have hf_δ₁ : max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < δ₁ := hf.trans_le (min_le_left _ _)
  have hf_δ₂ : max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < c_W / (2 * C_12 * M) :=
    hf.trans_le (min_le_right _ _)
  obtain ⟨hG_bound, _⟩ := hstrain f hmin1 hf_δ₁
  have hcoeff_pos :
      0 < c_W - C_12 * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η₁ α β‖ := by
    have hmul : max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) * (2 * C_12 * M) < c_W :=
      (lt_div_iff₀ (by positivity)).mp hf_δ₂
    have h1 : C_12 * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η₁ α β‖ ≤
        C_12 * (M * max ‖f 0‖ (max ‖f 1‖ ‖f 2‖)) :=
      mul_le_mul_of_nonneg_left hG_bound hC12.le
    linarith
  let ζ : AdmissibleSpace G := η₂ - η₁
  have hlow := htaylor f η₁ η₂ (firstVariation_eq_zero_of_isMinOn G ε lam mu f hmin1)
  dsimp only at hlow
  change totalEnergy G ε lam mu f η₁ +
      (c_W - C_12 * ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedMembraneStrain G η₁ α β‖) *
        (∑ α : Fin 2, ∑ β : Fin 2, ‖incrementMembraneStrain G η₁ ζ α β‖ ^ 2 +
          ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2) ≤
    totalEnergy G ε lam mu f η₂ at hlow
  have hE2_le_E1 : totalEnergy G ε lam mu f η₂ ≤ totalEnergy G ε lam mu f η₁ :=
    isMinOn_iff.mp hmin2 η₁ (mem_univ _)
  have hsum_A_nn : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ‖incrementMembraneStrain G η₁ ζ α β‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_R_nn : 0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_zero :
      ∑ α : Fin 2, ∑ β : Fin 2, ‖incrementMembraneStrain G η₁ ζ α β‖ ^ 2 +
        ∑ α : Fin 2, ∑ β : Fin 2, ‖modifiedBendingStrain G ζ α β‖ ^ 2 = 0 := by
    nlinarith
  have hR_zero (α β : Fin 2) : modifiedBendingStrain G ζ α β = 0 := by
    have hsq : ‖modifiedBendingStrain G ζ α β‖ ^ 2 = 0 := by
      have h1 : ‖modifiedBendingStrain G ζ α β‖ ^ 2 ≤
          ∑ a : Fin 2, ∑ b : Fin 2, ‖modifiedBendingStrain G ζ a b‖ ^ 2 :=
        (Finset.single_le_sum (f := fun b : Fin 2 ↦ ‖modifiedBendingStrain G ζ α b‖ ^ 2)
          (fun b _ ↦ sq_nonneg _) (Finset.mem_univ β)).trans
          (Finset.single_le_sum
            (f := fun a : Fin 2 ↦ ∑ b : Fin 2, ‖modifiedBendingStrain G ζ a b‖ ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α))
      linarith [sq_nonneg ‖modifiedBendingStrain G ζ α β‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hA_zero (α β : Fin 2) : incrementMembraneStrain G η₁ ζ α β = 0 := by
    have hsq : ‖incrementMembraneStrain G η₁ ζ α β‖ ^ 2 = 0 := by
      have h1 : ‖incrementMembraneStrain G η₁ ζ α β‖ ^ 2 ≤
          ∑ a : Fin 2, ∑ b : Fin 2, ‖incrementMembraneStrain G η₁ ζ a b‖ ^ 2 :=
        (Finset.single_le_sum (f := fun b : Fin 2 ↦ ‖incrementMembraneStrain G η₁ ζ α b‖ ^ 2)
          (fun b _ ↦ sq_nonneg _) (Finset.mem_univ β)).trans
          (Finset.single_le_sum
            (f := fun a : Fin 2 ↦ ∑ b : Fin 2, ‖incrementMembraneStrain G η₁ ζ a b‖ ^ 2)
            (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α))
      linarith [sq_nonneg ‖incrementMembraneStrain G η₁ ζ α β‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hrot_L4_zero (α : Fin 2) :
      (eLpNorm (W1p.value (normalRot G ζ α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²))).toReal = 0 := by
    have h1 := hrot ζ
    simp only [hR_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h1
    have h2 : (eLpNorm (W1p.value (normalRot G ζ α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
        (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2 ≤ 0 :=
      (Finset.single_le_sum
        (f := fun a : Fin 2 ↦ (eLpNorm (W1p.value (normalRot G ζ a : W1p volume G.Ω 2) : ℝ² → ℝ) 4
          (volume.restrict (G.Ω : Set ℝ²))).toReal ^ 2)
        (fun a _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans h1
    exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
  have hγ_zero (α β : Fin 2) : linearMembraneStrain G ζ α β = 0 := by
    have hm1 : w1p0MulL2 G (normalRot G η₁ α) (normalRot G ζ β) = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      calc ‖w1p0MulL2 G (normalRot G η₁ α) (normalRot G ζ β)‖
          ≤ (eLpNorm (W1p.value (normalRot G η₁ α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal *
            (eLpNorm (W1p.value (normalRot G ζ β : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal := norm_w1p0MulL2_le G _ _
        _ = 0 := by rw [hrot_L4_zero β, mul_zero]
    have hm2 : w1p0MulL2 G (normalRot G ζ α) (normalRot G η₁ β) = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      calc ‖w1p0MulL2 G (normalRot G ζ α) (normalRot G η₁ β)‖
          ≤ (eLpNorm (W1p.value (normalRot G ζ α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal *
            (eLpNorm (W1p.value (normalRot G η₁ β : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal := norm_w1p0MulL2_le G _ _
        _ = 0 := by rw [hrot_L4_zero α, zero_mul]
    have hm3 : w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β) = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      calc ‖w1p0MulL2 G (normalRot G ζ α) (normalRot G ζ β)‖
          ≤ (eLpNorm (W1p.value (normalRot G ζ α : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal *
            (eLpNorm (W1p.value (normalRot G ζ β : W1p volume G.Ω 2) : ℝ² → ℝ) 4
              (volume.restrict (G.Ω : Set ℝ²))).toReal := norm_w1p0MulL2_le G _ _
        _ = 0 := by rw [hrot_L4_zero α, zero_mul]
    have hA := hA_zero α β
    rw [incrementMembraneStrain_def, linearMembraneVariation_def, hm1, hm2, hm3, add_zero,
      smul_zero, add_zero, add_zero] at hA
    exact hA
  have hζ_zero : ζ = 0 := by
    have hadm0 : admissibleNorm G ζ ≤ 0 := by
      have h1 := hcoerc_lin ζ
      simp only [hγ_zero, hR_zero, norm_zero, add_zero, Finset.sum_const_zero, mul_zero] at h1
      exact h1
    exact norm_le_zero_iff.mp ((norm_le_admissibleNorm G ζ).trans hadm0)
  exact (sub_eq_zero.mp hζ_zero).symm

/-- Combined existence and uniqueness of the global minimizer of `J_{BS}` on `𝕏₀` for any smooth
shell geometry `G : ShellGeometry` when the applied force `f ∈ (L²(Ω))³` is sufficiently small
(Theorems `\ref{s1-t1}` & `\ref{s4-t2}` of `main.tex`). -/
theorem existsUnique_minimizer_small_force (G : ShellGeometry) {ε lam mu : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlam : 0 ≤ lam) (hmu : 0 < mu) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ForceField G,
        max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < δ →
        ∃! η₀ : AdmissibleSpace G,
          IsMinOn (totalEnergy G ε lam mu f) Set.univ η₀ := by
  obtain ⟨δ_e, hδ_e, hex⟩ := exists_minimizer_small_force G hε0 hε1 hlam hmu
  obtain ⟨δ_u, hδ_u, hunique⟩ := unique_minimizer_of_small_force G hε0 hε1 hlam hmu
  refine ⟨min δ_e δ_u, lt_min hδ_e hδ_u, fun f hf ↦ ?_⟩
  obtain ⟨η₀, hmin⟩ := hex f (hf.trans_le (min_le_left _ _))
  exact ⟨η₀, hmin, fun η hmin' ↦ hunique f (hf.trans_le (min_le_right _ _)) hmin' hmin⟩

/-! ### Concrete intended-domain instantiations on curved shells -/

/-- Non-vacuity instantiation of `existsUnique_minimizer_small_force` on the curved elliptic
paraboloid shell `ellipticParaboloidShell` with positive shell thickness `ε = 1 / 10` and Lamé
parameters `λ = 1`, `μ = 1`. -/
theorem existsUnique_minimizer_ellipticParaboloidShell :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ForceField ellipticParaboloidShell,
        max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < δ →
        ∃! η₀ : AdmissibleSpace ellipticParaboloidShell,
          IsMinOn (totalEnergy ellipticParaboloidShell (1 / 10) 1 1 f) Set.univ η₀ :=
  existsUnique_minimizer_small_force ellipticParaboloidShell
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Non-vacuity instantiation of `existsUnique_minimizer_small_force` on the curved circular
cylindrical shell `cylinderShell` with positive shell thickness `ε = 1 / 10` and Lamé
parameters `λ = 1`, `μ = 1`. -/
theorem existsUnique_minimizer_cylinderShell :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ForceField cylinderShell,
        max ‖f 0‖ (max ‖f 1‖ ‖f 2‖) < δ →
        ∃! η₀ : AdmissibleSpace cylinderShell,
          IsMinOn (totalEnergy cylinderShell (1 / 10) 1 1 f) Set.univ η₀ :=
  existsUnique_minimizer_small_force cylinderShell
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2411_17405

end
