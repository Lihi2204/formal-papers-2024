module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Zhang, "Model Predictive Control for
   T-S Fuzzy Markovian Jump Systems Using Dynamic Prediction Optimization", arXiv:2408.14759
   (v1), https://arxiv.org/abs/2408.14759. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2408_14759.PerturbationDesign
public import Papers.arxiv_2408_14759.TerminalConstraints

/-!
# Projected Initial Feasible Region, OP3, Lemma 5, OP4, and OP5

This module formalizes the second half of Section 4.1 and all of Section 4.2 of the paper under
standard Lean axioms: the projected initial feasible region $\Sigma_{x\xi,\imath}$, exact
projection bounds and the strict-convexity discrepancy between $\Sigma_{x\xi,\imath}$ and the
exact projection of the fuzzy-blended ellipsoid $\Sigma_{\xi,\imath}$, the terminal-set inclusion
part of Lemma 4 ($\Sigma_{x,\imath} \subseteq \Sigma_{x\xi,\imath}$), off-line optimization
problems **OP3** and **OP4**, Lemma 5 (augmented Lyapunov decrease condition), and online
controller-state optimization problem **OP5**. (Constructive **OP2** $\to$ **OP3** feasibility for
rule-independent $W_{\imath,\hbar} = W_\imath$ and the rule-dependent $W_{\imath,\hbar}$
counterexample for Lemma 4 live in `Lemma4Analysis.lean`.)

## Main declarations

* `blendedL`, `projectedFeasibleRegion`, `factorizedCalP_mulVec_optimal_eta`,
  `augQuadNormSq_factorizedCalP_optimal_eta`, `quadNormSq_inv_le_augQuadNormSq_factorizedCalP`,
  `quadNormSq_blendedL_inv_le_sum_inv`, `quadNormSq_blendedL_inv_le_augQuadNormSq_blendedCalP`,
  `exists_eta_mem_augmentedEllipsoid_of_rule_const`,
  `exists_eta_mem_augmentedEllipsoid_of_weighted_inv`,
  `projectedFeasibleRegion_strict_superset_counterexample`: Projected initial feasible region
  $\Sigma_{x\xi,\imath}$, exact projection bounds, and rule-dependent strict-superset
  counterexample.
* `lemma4_terminal_subset_projectedFeasibleRegion`, `op3Objective`, `OP3Feasible`: Terminal set
  inclusion (Lemma 4) and off-line optimization problem **OP3**.
* `augPsi`, `blendedAugPsi`, `augLyapunov`, `augLyapunov_eq_add`, `augPsi_posDef`, `lemma5Matrix`,
  `lemma5_augmented_lyapunov_decrease`, `op4Objective`, `OP4Feasible`, `op5Objective`, `op5LMI`,
  `op5_lmi_iff_mem_augmentedEllipsoid`: Block-diagonal augmented Lyapunov decrease (Lemma 5),
  **OP4**, and **OP5**.

## Source correspondence

* Section 4.1, equation (48), Lemma 4, and **OP3**:
  `blendedL`, `projectedFeasibleRegion`, `lemma4_terminal_subset_projectedFeasibleRegion`,
  `op3Objective`, `OP3Feasible`.
* Section 4.2, equations (49)–(52) (`\label{eq:4-26-1}`–`\label{eq:4-29}`), Lemma 5, **OP4**,
  and **OP5**: `augPsi`, `blendedAugPsi`, `augLyapunov`, `lemma5Matrix`,
  `lemma5_augmented_lyapunov_decrease`, `op4Objective`, `OP4Feasible`, `op5Objective`, `op5LMI`,
  `op5_lmi_iff_mem_augmentedEllipsoid`.

## Formalization notes

* In Section 4.1 equation (48) and the proof of Theorem 1, the paper states
  that $\Sigma_{x\xi,\imath} = \{x \mid x^T L_{\imath\vartheta}^{-1} x \le 1\}$ is the exact
  projection of $\Sigma_{\xi,\imath} = \{\xi \mid \xi^T \mathcal{P}_{\imath\vartheta} \xi \le 1\}$
  and that $x_0 \in \Sigma_{x\xi,\zeta_0}$ implies $\exists \eta_0, \xi_0 \in \Sigma_{\xi,\zeta_0}$.
  While the projection is always contained in $\Sigma_{x\xi,\imath}$
  (`quadNormSq_blendedL_inv_le_augQuadNormSq_blendedCalP`) and equals $\Sigma_{x\xi,\imath}$ when
  $M, L, E, F$ are rule-independent (`exists_eta_mem_augmentedEllipsoid_of_rule_const`), strict
  convexity of matrix inversion makes $\Sigma_{x\xi,\imath}$ a strict superset whenever
  $L_{\imath,\upsilon}$ varies across active rules
  (`projectedFeasibleRegion_strict_superset_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2408_14759

open Matrix BigOperators

private theorem dotProduct_mulVec_symm {m : Type*} [Fintype m] {A : Matrix m m ℝ} (hA : Aᵀ = A)
    (u v : m → ℝ) : u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  rw [dotProduct_mulVec, ← hA, vecMul_transpose, hA, dotProduct_comm]

private theorem inv_transpose_mul_transpose {n : ℕ} {A : SqMat n} (hA : IsUnit A.det) :
    (A⁻¹)ᵀ * Aᵀ = 1 := by
  rw [← transpose_mul, mul_nonsing_inv A hA, transpose_one]

private theorem quadNormSq_one {n : ℕ} (x : Fin n → ℝ) : quadNormSq (1 : SqMat n) x = x ⬝ᵥ x := by
  rw [quadNormSq_def, one_mulVec]

private theorem triple_sum_weight_mul_of_middle {t v : ℕ} {θ : Fin t → ℝ} {ϑ ϑ_next : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ_next : IsMembershipWeight ϑ_next) (f : Fin v → ℝ) :
    (∑ υ : Fin v, ϑ υ * f υ) =
      ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * f υ := by
  calc (∑ υ : Fin v, ϑ υ * f υ)
      = (∑ ħ : Fin t, θ ħ) * (∑ υ : Fin v, ϑ υ * f υ) * (∑ ω : Fin v, ϑ_next ω) := by
        rw [hθ.sum_eq_one, hϑ_next.sum_eq_one, one_mul, mul_one]
    _ = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * f υ := by
        rw [Finset.sum_mul_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ħ _ => Finset.sum_congr rfl fun υ _ =>
          Finset.sum_congr rfl fun ω _ => by ring

/-! ### 1. Projected Initial Feasible Region $\Sigma_{x\xi, \imath}$ and Exact Projection Bounds -/

/-- Fuzzy-blended matrix $L_{\imath\vartheta} = \sum_{\upsilon=1}^v \vartheta_\upsilon
L_{\imath,\upsilon}$ for the projected initial feasible region. -/
def blendedL {N v n_x : ℕ} (L : Fin N → Fin v → SqMat n_x) (i : Fin N) (ϑ : Fin v → ℝ) :
    SqMat n_x :=
  ∑ υ : Fin v, ϑ υ • L i υ

theorem blendedL_def {N v n_x : ℕ} (L : Fin N → Fin v → SqMat n_x) (i : Fin N) (ϑ : Fin v → ℝ) :
    blendedL L i ϑ = ∑ υ : Fin v, ϑ υ • L i υ := rfl

/-- Projected initial feasible region
$\Sigma_{x\xi,\imath} = \{x \mid x^T L_{\imath\vartheta}^{-1} x \le 1\}$. -/
noncomputable def projectedFeasibleRegion {N v n_x : ℕ} (L : Fin N → Fin v → SqMat n_x)
    (i : Fin N) (ϑ : Fin v → ℝ) : Set (Fin n_x → ℝ) :=
  {x | quadNormSq (blendedL L i ϑ)⁻¹ x ≤ 1}

@[simp, grind =]
theorem mem_projectedFeasibleRegion_iff {N v n_x : ℕ} {L : Fin N → Fin v → SqMat n_x} {i : Fin N}
    {ϑ : Fin v → ℝ} {x : Fin n_x → ℝ} :
    x ∈ projectedFeasibleRegion L i ϑ ↔ quadNormSq (blendedL L i ϑ)⁻¹ x ≤ 1 := Iff.rfl

theorem zero_mem_projectedFeasibleRegion {N v n_x : ℕ} (L : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) : (0 : Fin n_x → ℝ) ∈ projectedFeasibleRegion L i ϑ := by
  simp [projectedFeasibleRegion]

/-- Positive definiteness of the fuzzy-blended matrix $L_{\imath\vartheta}$. -/
theorem blendedL_posDef {N v n_x : ℕ} {L : Fin N → Fin v → SqMat n_x} {i : Fin N} {ϑ : Fin v → ℝ}
    (hL : ∀ υ, (L i υ).PosDef) (hϑ : IsMembershipWeight ϑ) : (blendedL L i ϑ).PosDef := by
  have h_herm : (blendedL L i ϑ).IsHermitian := by
    rw [blendedL, IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun υ _ => ?_
    rw [conjTranspose_smul, star_trivial, (hL υ).isHermitian.eq]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun x hx => ?_⟩
  change 0 < quadNormSq (blendedL L i ϑ) x
  rw [blendedL, quadNormSq_sum_matrix]
  simp_rw [quadNormSq_smul_matrix]
  obtain ⟨υ₀, hυ₀_pos⟩ := hϑ.exists_pos
  have h_nonneg : ∀ υ ∈ Finset.univ, 0 ≤ ϑ υ * quadNormSq (L i υ) x := fun υ _ =>
    mul_nonneg (hϑ.nonneg υ) (quadNormSq_nonneg (hL υ).posSemidef x)
  exact Finset.sum_pos' h_nonneg
    ⟨υ₀, Finset.mem_univ υ₀, mul_pos hυ₀_pos (quadNormSq_pos (hL υ₀) hx)⟩

/-- Projection vector identity under the optimal initial controller state $\eta = F^T L^{-1} x$. -/
theorem factorizedCalP_mulVec_optimal_eta {n_x : ℕ} {M L E F : SqMat n_x} (hEF : E * Fᵀ = M - L)
    (hM_unit : IsUnit M.det) (hL_unit : IsUnit L.det) (hF_unit : IsUnit F.det) (x : Fin n_x → ℝ) :
    factorizedCalP M L E F *ᵥ augState x ((Fᵀ * L⁻¹) *ᵥ x) = augState (L⁻¹ *ᵥ x) 0 := by
  rw [factorizedCalP_def, augState_def, augState_def, fromBlocks_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, mulVec_mulVec, mulVec_mulVec]
  congr 1
  · have h_top : M⁻¹ + M⁻¹ * E * (Fᵀ * L⁻¹) = L⁻¹ := by
      calc M⁻¹ + M⁻¹ * E * (Fᵀ * L⁻¹)
          = M⁻¹ * (L * L⁻¹) + M⁻¹ * ((E * Fᵀ) * L⁻¹) := by
            rw [mul_nonsing_inv L hL_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (M⁻¹ * (L + (M - L))) * L⁻¹ := by
            rw [hEF, ← Matrix.mul_add, ← add_mul, Matrix.mul_assoc]
        _ = L⁻¹ := by rw [add_sub_cancel, nonsing_inv_mul M hM_unit, Matrix.one_mul]
    rw [← add_mulVec, h_top]
  · have h_bot : Eᵀ * M⁻¹ + -(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ) * (Fᵀ * L⁻¹) = 0 := by
      calc Eᵀ * M⁻¹ + -(Eᵀ * M⁻¹ * L * (F⁻¹)ᵀ) * (Fᵀ * L⁻¹)
          = Eᵀ * M⁻¹ + -(Eᵀ * M⁻¹ * L * ((F⁻¹)ᵀ * Fᵀ) * L⁻¹) := by
            rw [Matrix.neg_mul]; simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [inv_transpose_mul_transpose hF_unit, Matrix.mul_one, Matrix.mul_assoc (Eᵀ * M⁻¹),
                mul_nonsing_inv L hL_unit, Matrix.mul_one, add_neg_cancel]
    rw [← add_mulVec, h_bot, zero_mulVec]

/-- Exact projection quadratic form identity with $\eta = F^T L^{-1} x$. -/
theorem augQuadNormSq_factorizedCalP_optimal_eta {n_x : ℕ} {M L E F : SqMat n_x}
    (hEF : E * Fᵀ = M - L) (hM_unit : IsUnit M.det) (hL_unit : IsUnit L.det)
    (hF_unit : IsUnit F.det) (x : Fin n_x → ℝ) :
    augQuadNormSq (factorizedCalP M L E F) (augState x ((Fᵀ * L⁻¹) *ᵥ x)) = quadNormSq L⁻¹ x := by
  rw [augQuadNormSq_def, factorizedCalP_mulVec_optimal_eta hEF hM_unit hL_unit hF_unit,
      dotProduct_augState, dotProduct_zero, add_zero, quadNormSq_def]

/-- Minimum over $\eta$ of the augmented quadratic form $\xi^T \mathcal{P} \xi$. -/
theorem quadNormSq_inv_le_augQuadNormSq_factorizedCalP {n_x : ℕ} {M L E F : SqMat n_x}
    (hM : M.PosDef) (hLM : (L - M).PosDef) (hEF : E * Fᵀ = M - L) (hF_unit : IsUnit F.det)
    (x η : Fin n_x → ℝ) :
    quadNormSq L⁻¹ x ≤ augQuadNormSq (factorizedCalP M L E F) (augState x η) := by
  have hL : L.PosDef := by have h := hLM.add hM; rwa [sub_add_cancel] at h
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)
  have hL_unit : IsUnit L.det := isUnit_iff_ne_zero.mpr (ne_of_gt hL.det_pos)
  have hP : (factorizedCalP M L E F).PosDef := factorizedCalP_posDef hM hLM hEF hF_unit
  have hM_symm : Mᵀ = M := by
    have h := hM.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hL_symm : Lᵀ = L := by
    have h := hL.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
  have hP_symm := factorizedCalP_transpose hM_symm hL_symm hEF hM_unit hF_unit
  let η₀ : Fin n_x → ℝ := (Fᵀ * L⁻¹) *ᵥ x
  let δ : Fin n_x → ℝ := η - η₀
  have h_decomp : augState x η = augState x η₀ + augState 0 δ := by
    rw [← augState_add, add_zero]; dsimp [δ]; rw [add_sub_cancel]
  have hP_η₀ : factorizedCalP M L E F *ᵥ augState x η₀ = augState (L⁻¹ *ᵥ x) 0 :=
      factorizedCalP_mulVec_optimal_eta hEF hM_unit hL_unit hF_unit x
  have h_orth₁ : augState 0 δ ⬝ᵥ (factorizedCalP M L E F *ᵥ augState x η₀) = 0 := by
    rw [hP_η₀, dotProduct_augState, zero_dotProduct, dotProduct_zero, add_zero]
  have h_orth₂ : augState x η₀ ⬝ᵥ (factorizedCalP M L E F *ᵥ augState 0 δ) = 0 := by
    rw [dotProduct_mulVec_symm hP_symm, h_orth₁]
  have h_expand : augQuadNormSq (factorizedCalP M L E F) (augState x η) = quadNormSq L⁻¹ x +
      augQuadNormSq (factorizedCalP M L E F) (augState 0 δ) := by
    rw [h_decomp, augQuadNormSq_def, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        h_orth₁, h_orth₂, add_zero, zero_add, ← augQuadNormSq_def, ← augQuadNormSq_def,
        augQuadNormSq_factorizedCalP_optimal_eta hEF hM_unit hL_unit hF_unit]
  rw [h_expand]
  exact le_add_of_nonneg_right (augQuadNormSq_nonneg hP.posSemidef (augState 0 δ))

/-- Matrix convexity of inversion: $x^T (\sum_\upsilon \vartheta_\upsilon L_\upsilon)^{-1} x \le
\sum_\upsilon \vartheta_\upsilon x^T L_\upsilon^{-1} x$ for positive definite $L_\upsilon$. -/
theorem quadNormSq_blendedL_inv_le_sum_inv {N v n_x : ℕ} {L : Fin N → Fin v → SqMat n_x}
    {i : Fin N} {ϑ : Fin v → ℝ} (hL : ∀ υ, (L i υ).PosDef) (hϑ : IsMembershipWeight ϑ)
    (x : Fin n_x → ℝ) :
    quadNormSq (blendedL L i ϑ)⁻¹ x ≤ ∑ υ : Fin v, ϑ υ * quadNormSq (L i υ)⁻¹ x := by
  have hLbar : (blendedL L i ϑ).PosDef := blendedL_posDef hL hϑ
  have hLbar_unit : IsUnit (blendedL L i ϑ).det := isUnit_iff_ne_zero.mpr (ne_of_gt hLbar.det_pos)
  let y : Fin n_x → ℝ := (blendedL L i ϑ)⁻¹ *ᵥ x
  have hLbar_y : blendedL L i ϑ *ᵥ y = x := by
    simp only [y, mulVec_mulVec, mul_nonsing_inv (blendedL L i ϑ) hLbar_unit, one_mulVec]
  have h_term : ∀ υ : Fin v,
      0 ≤ quadNormSq (L i υ)⁻¹ x - 2 * (x ⬝ᵥ y) + quadNormSq (L i υ) y := by
    intro υ
    have hL_unit : IsUnit (L i υ).det := isUnit_iff_ne_zero.mpr (ne_of_gt (hL υ).det_pos)
    have hL_symm : (L i υ)ᵀ = L i υ := by
      have h := (hL υ).isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at h
    let z : Fin n_x → ℝ := (L i υ)⁻¹ *ᵥ x - y
    have h_nonneg : 0 ≤ quadNormSq (L i υ) z := quadNormSq_nonneg (hL υ).posSemidef z
    have hL_inv_x : L i υ *ᵥ ((L i υ)⁻¹ *ᵥ x) = x := by
      rw [mulVec_mulVec, mul_nonsing_inv (L i υ) hL_unit, one_mulVec]
    have h_symm_xy : ((L i υ)⁻¹ *ᵥ x) ⬝ᵥ (L i υ *ᵥ y) = x ⬝ᵥ y := by
      rw [dotProduct_mulVec_symm hL_symm, hL_inv_x, dotProduct_comm]
    have h_expand :
        quadNormSq (L i υ) z = quadNormSq (L i υ)⁻¹ x - 2 * (x ⬝ᵥ y) + quadNormSq (L i υ) y := by
      simp only [quadNormSq_def, z]
      rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hL_inv_x, h_symm_xy,
        dotProduct_comm ((L i υ)⁻¹ *ᵥ x) x, dotProduct_comm y x]
      ring
    linarith
  have h_sum : 0 ≤ ∑ υ : Fin v,
      ϑ υ * (quadNormSq (L i υ)⁻¹ x - 2 * (x ⬝ᵥ y) + quadNormSq (L i υ) y) :=
    Finset.sum_nonneg fun υ _ => mul_nonneg (hϑ.nonneg υ) (h_term υ)
  have h_eval :
      (∑ υ : Fin v, ϑ υ * (quadNormSq (L i υ)⁻¹ x - 2 * (x ⬝ᵥ y) + quadNormSq (L i υ) y)) =
        (∑ υ : Fin v, ϑ υ * quadNormSq (L i υ)⁻¹ x) - 2 * (x ⬝ᵥ y) +
          quadNormSq (blendedL L i ϑ) y := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hϑ.sum_eq_one, one_mul]
    congr 1
    rw [blendedL, quadNormSq_sum_matrix]
    simp_rw [quadNormSq_smul_matrix]
  have h_yLbar : quadNormSq (blendedL L i ϑ) y = x ⬝ᵥ y := by
    rw [quadNormSq_def, hLbar_y, dotProduct_comm]
  have h_xy : x ⬝ᵥ y = quadNormSq (blendedL L i ϑ)⁻¹ x := rfl
  linarith

/-- The true projection of the fuzzy-blended augmented ellipsoid $\Sigma_{\xi,\imath}$ onto $x$
is always contained in $\Sigma_{x\xi,\imath}$: for every $\eta$,
$x^T L_{\imath\vartheta}^{-1} x \le \xi^T \mathcal{P}_{\imath\vartheta} \xi$. -/
theorem quadNormSq_blendedL_inv_le_augQuadNormSq_blendedCalP {N v n_x : ℕ}
    {M L E F : Fin N → Fin v → SqMat n_x} {i : Fin N} {ϑ : Fin v → ℝ}
    (hM : ∀ υ, (M i υ).PosDef) (hLM : ∀ υ, (L i υ - M i υ).PosDef)
    (hEF : ∀ υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) (hF_unit : ∀ υ, IsUnit (F i υ).det)
    (hϑ : IsMembershipWeight ϑ) (x η : Fin n_x → ℝ) :
    let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
    quadNormSq (blendedL L i ϑ)⁻¹ x ≤ augQuadNormSq (blendedCalP calP_fam i ϑ) (augState x η) := by
  intro calP_fam
  have hL : ∀ υ, (L i υ).PosDef := fun υ => by
    have h := (hLM υ).add (hM υ); rwa [sub_add_cancel] at h
  calc quadNormSq (blendedL L i ϑ)⁻¹ x
      ≤ ∑ υ : Fin v, ϑ υ * quadNormSq (L i υ)⁻¹ x :=
        quadNormSq_blendedL_inv_le_sum_inv hL hϑ x
    _ ≤ ∑ υ : Fin v, ϑ υ * augQuadNormSq (calP_fam i υ) (augState x η) := by
        refine Finset.sum_le_sum fun υ _ => mul_le_mul_of_nonneg_left ?_ (hϑ.nonneg υ)
        exact quadNormSq_inv_le_augQuadNormSq_factorizedCalP (hM υ) (hLM υ) (hEF υ) (hF_unit υ) x η
    _ = augQuadNormSq (blendedCalP calP_fam i ϑ) (augState x η) := by
        simp [blendedCalP_def, augQuadNormSq_sum_matrix, augQuadNormSq_smul_matrix]

/-- When the factorization matrices $(M, L, E, F)$ are rule-independent for mode $\imath$ (in
particular, whenever $v = 1$), the projection of $\Sigma_{\xi,\imath}$ onto $x$ equals
$\Sigma_{x\xi,\imath}$ exactly: $x \in \Sigma_{x\xi,\imath}$ implies
$(x, F^T L^{-1} x) \in \Sigma_{\xi,\imath}$. -/
theorem exists_eta_mem_augmentedEllipsoid_of_rule_const {N v n_x : ℕ} [NeZero v]
    {M L E F : Fin N → Fin v → SqMat n_x} {i : Fin N} {ϑ : Fin v → ℝ}
    (hM_const : ∀ υ, M i υ = M i 0) (hL_const : ∀ υ, L i υ = L i 0)
    (hE_const : ∀ υ, E i υ = E i 0) (hF_const : ∀ υ, F i υ = F i 0)
    (hM : (M i 0).PosDef) (hL : (L i 0).PosDef) (hEF : E i 0 * (F i 0)ᵀ = M i 0 - L i 0)
    (hF_unit : IsUnit (F i 0).det) (hϑ : IsMembershipWeight ϑ) {x : Fin n_x → ℝ}
    (hx : x ∈ projectedFeasibleRegion L i ϑ) :
    let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
    augState x (((F i 0)ᵀ * (L i 0)⁻¹) *ᵥ x) ∈ augmentedEllipsoid calP_fam i ϑ := by
  intro calP_fam
  have hM_unit : IsUnit (M i 0).det := isUnit_iff_ne_zero.mpr (ne_of_gt hM.det_pos)
  have hL_unit : IsUnit (L i 0).det := isUnit_iff_ne_zero.mpr (ne_of_gt hL.det_pos)
  have hblendedL : blendedL L i ϑ = L i 0 := by
    rw [blendedL]
    have h1 : (∑ υ : Fin v, ϑ υ • L i υ) = ∑ υ : Fin v, ϑ υ • L i 0 :=
      Finset.sum_congr rfl fun υ _ => by rw [hL_const υ]
    rw [h1, ← Finset.sum_smul, hϑ.sum_eq_one, one_smul]
  have hblendedP : blendedCalP calP_fam i ϑ = calP_fam i 0 := by
    rw [blendedCalP_def]
    have h1 : (∑ υ : Fin v, ϑ υ • calP_fam i υ) = ∑ υ : Fin v, ϑ υ • calP_fam i 0 :=
      Finset.sum_congr rfl fun υ _ => by
        dsimp only [calP_fam]
        rw [hM_const υ, hL_const υ, hE_const υ, hF_const υ]
    rw [h1, ← Finset.sum_smul, hϑ.sum_eq_one, one_smul]
  rw [mem_projectedFeasibleRegion_iff, hblendedL] at hx
  rw [mem_augmentedEllipsoid_iff, hblendedP]
  dsimp only [calP_fam]
  rw [augQuadNormSq_factorizedCalP_optimal_eta hEF hM_unit hL_unit hF_unit]
  exact hx

/-- When the projection gain $R = F_{\imath,\upsilon}^T L_{\imath,\upsilon}^{-1}$ is independent of
the controller rule $\upsilon$ (for example, $F_{\imath,\upsilon} = L_{\imath,\upsilon}$ with
$R = I$), any state $x$ satisfying the weighted inverse bound
$\sum_\upsilon \vartheta_\upsilon x^T L_{\imath,\upsilon}^{-1} x \le 1$ lifts to
$(x, R x) \in \Sigma_{\xi,\imath}$. -/
theorem exists_eta_mem_augmentedEllipsoid_of_weighted_inv {N v n_x : ℕ}
    {M L E F : Fin N → Fin v → SqMat n_x} {i : Fin N} {R : SqMat n_x} {ϑ : Fin v → ℝ}
    (hM : ∀ υ, (M i υ).PosDef) (hL : ∀ υ, (L i υ).PosDef)
    (hEF : ∀ υ, E i υ * (F i υ)ᵀ = M i υ - L i υ) (hF_unit : ∀ υ, IsUnit (F i υ).det)
    (hR : ∀ υ, (F i υ)ᵀ * (L i υ)⁻¹ = R) {x : Fin n_x → ℝ}
    (hx : ∑ υ : Fin v, ϑ υ * quadNormSq (L i υ)⁻¹ x ≤ 1) :
    let calP_fam := fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)
    augState x (R *ᵥ x) ∈ augmentedEllipsoid calP_fam i ϑ := by
  intro calP_fam
  rw [mem_augmentedEllipsoid_iff, blendedCalP_def, augQuadNormSq_sum_matrix]
  simp_rw [augQuadNormSq_smul_matrix]
  have h_eq :
      (∑ υ : Fin v, ϑ υ * augQuadNormSq (calP_fam i υ) (augState x (R *ᵥ x))) =
        ∑ υ : Fin v, ϑ υ * quadNormSq (L i υ)⁻¹ x := by
    refine Finset.sum_congr rfl fun υ _ => congr_arg (ϑ υ * ·) ?_
    have hM_unit : IsUnit (M i υ).det := isUnit_iff_ne_zero.mpr (ne_of_gt (hM υ).det_pos)
    have hL_unit : IsUnit (L i υ).det := isUnit_iff_ne_zero.mpr (ne_of_gt (hL υ).det_pos)
    rw [← hR υ]
    exact augQuadNormSq_factorizedCalP_optimal_eta (hEF υ) hM_unit hL_unit (hF_unit υ) x
  rw [h_eq]
  exact hx

/-- Counterexample showing that when $L_{\imath,\upsilon}$ varies across active controller rules,
$\Sigma_{x\xi,\imath} = \{x \mid x^T L_{\imath\vartheta}^{-1} x \le 1\}$ is strictly larger than
the projection of $\Sigma_{\xi,\imath}$: for $N = 1, v = 2, n_x = 1$ with $L_{0,0} = 1,
L_{0,1} = 3, \vartheta = (1/2, 1/2)$, the state $x = \sqrt{2}$ lies in $\Sigma_{x\xi,0}$ while
$(x, \eta) \notin \Sigma_{\xi,0}$ for every $\eta \in \mathbb{R}$. -/
theorem projectedFeasibleRegion_strict_superset_counterexample :
    ∃ (M L E F : Fin 1 → Fin 2 → SqMat 1) (ϑ : Fin 2 → ℝ) (x : Fin 1 → ℝ),
      IsMembershipWeight ϑ ∧
      (∀ υ, (M 0 υ).PosDef) ∧
      (∀ υ, (L 0 υ - M 0 υ).PosDef) ∧
      (∀ υ, E 0 υ * (F 0 υ)ᵀ = M 0 υ - L 0 υ) ∧
      (∀ υ, IsUnit (F 0 υ).det) ∧
      x ∈ projectedFeasibleRegion L 0 ϑ ∧
      ∀ η : Fin 1 → ℝ,
        augState x η ∉
          augmentedEllipsoid (fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)) 0 ϑ := by
  let M : Fin 1 → Fin 2 → SqMat 1 := fun _ _ => (1 / 2 : ℝ) • (1 : SqMat 1)
  let L : Fin 1 → Fin 2 → SqMat 1 := fun _ υ =>
    if υ = 0 then (1 : SqMat 1) else (3 : ℝ) • (1 : SqMat 1)
  let E : Fin 1 → Fin 2 → SqMat 1 := fun _ υ => M 0 υ - L 0 υ
  let F : Fin 1 → Fin 2 → SqMat 1 := fun _ _ => (1 : SqMat 1)
  let ϑ : Fin 2 → ℝ := fun _ => 1 / 2
  let x : Fin 1 → ℝ := fun _ => Real.sqrt 2
  have hϑ : IsMembershipWeight ϑ :=
    ⟨fun _ => by norm_num [ϑ], by simp [ϑ]⟩
  have hM : ∀ υ, (M 0 υ).PosDef := fun _ => PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hLM : ∀ υ, (L 0 υ - M 0 υ).PosDef := fun υ => by
    fin_cases υ
    · change (L 0 0 - M 0 0).PosDef
      have h_eq : L 0 0 - M 0 0 = (1 / 2 : ℝ) • (1 : SqMat 1) := by
        ext r c; fin_cases r; fin_cases c; simp [L, M]; norm_num
      rw [h_eq]; exact PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
    · change (L 0 1 - M 0 1).PosDef
      have h_eq : L 0 1 - M 0 1 = (5 / 2 : ℝ) • (1 : SqMat 1) := by
        ext r c; fin_cases r; fin_cases c; simp [L, M]; norm_num
      rw [h_eq]; exact PosDef.one.smul (by norm_num : (0 : ℝ) < 5 / 2)
  have hEF : ∀ υ, E 0 υ * (F 0 υ)ᵀ = M 0 υ - L 0 υ := fun υ => by
    simp [E, F]
  have hF_unit : ∀ υ, IsUnit (F 0 υ).det := fun _ => by simp [F]
  refine ⟨M, L, E, F, ϑ, x, hϑ, hM, hLM, hEF, hF_unit, ?_, ?_⟩
  · rw [mem_projectedFeasibleRegion_iff]
    have hLbar : blendedL L 0 ϑ = (2 : ℝ) • (1 : SqMat 1) := by
      ext r c; fin_cases r; fin_cases c
      simp [blendedL, L, ϑ, Fin.sum_univ_two]; norm_num
    have hLbar_inv : (blendedL L 0 ϑ)⁻¹ = (1 / 2 : ℝ) • (1 : SqMat 1) := by
      rw [hLbar]
      have h_mul : ((2 : ℝ) • (1 : SqMat 1)) * ((1 / 2 : ℝ) • (1 : SqMat 1)) = 1 := by
        ext r c; fin_cases r; fin_cases c; simp
      exact Matrix.inv_eq_right_inv h_mul
    rw [hLbar_inv, quadNormSq_smul_matrix, quadNormSq_one]
    have hxx : x ⬝ᵥ x = 2 := by
      simp [x, dotProduct, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hxx]; norm_num
  · intro η h_mem
    rw [mem_augmentedEllipsoid_iff] at h_mem
    have h_low : ∑ υ : Fin 2, ϑ υ * quadNormSq (L 0 υ)⁻¹ x ≤
        augQuadNormSq
          (blendedCalP (fun j υ => factorizedCalP (M j υ) (L j υ) (E j υ) (F j υ)) 0 ϑ)
          (augState x η) := by
      rw [blendedCalP_def, augQuadNormSq_sum_matrix]
      simp_rw [augQuadNormSq_smul_matrix]
      refine Finset.sum_le_sum fun υ _ => mul_le_mul_of_nonneg_left ?_ (hϑ.nonneg υ)
      exact quadNormSq_inv_le_augQuadNormSq_factorizedCalP (hM υ) (hLM υ) (hEF υ) (hF_unit υ) x η
    have hL0_inv : (L 0 0)⁻¹ = (1 : SqMat 1) := by
      have h : L 0 0 = 1 := by simp [L]
      rw [h]; exact Matrix.inv_eq_right_inv (Matrix.one_mul 1)
    have hL1_inv : (L 0 1)⁻¹ = (1 / 3 : ℝ) • (1 : SqMat 1) := by
      have h : L 0 1 = (3 : ℝ) • (1 : SqMat 1) := by simp [L]
      rw [h]
      have h_mul : ((3 : ℝ) • (1 : SqMat 1)) * ((1 / 3 : ℝ) • (1 : SqMat 1)) = 1 := by
        ext r c; fin_cases r; fin_cases c; simp
      exact Matrix.inv_eq_right_inv h_mul
    have hxx : x ⬝ᵥ x = 2 := by
      simp [x, dotProduct, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h_sum_val : ∑ υ : Fin 2, ϑ υ * quadNormSq (L 0 υ)⁻¹ x = 4 / 3 := by
      rw [Fin.sum_univ_two, hL0_inv, hL1_inv, quadNormSq_one, quadNormSq_smul_matrix,
        quadNormSq_one, hxx]
      dsimp [ϑ]; norm_num
    linarith

/-! ### 2. Lemma 4 (Terminal Set Inclusion & Constructive OP3 Feasibility) and OP3 -/

/-- Terminal constraint set inclusion $\Sigma_{x, \imath} \subseteq \Sigma_{x\xi, \imath}$. -/
theorem lemma4_terminal_subset_projectedFeasibleRegion {N t v n_x : ℕ}
    {P : Fin N → Fin t → SqMat n_x} {L : Fin N → Fin v → SqMat n_x} {σ : ℝ} (hσ : 0 < σ)
    {i : Fin N} {θ : Fin t → ℝ} {ϑ : Fin v → ℝ}
    (h_dom : (blendedP P i θ - σ • (blendedL L i ϑ)⁻¹).PosSemidef) :
    terminalConstraintSet P σ i θ ⊆ projectedFeasibleRegion L i ϑ := by
  intro x hx
  rw [mem_terminalConstraintSet_iff] at hx
  rw [mem_projectedFeasibleRegion_iff]
  have h_diff := quadNormSq_nonneg h_dom x
  rw [quadNormSq_sub_matrix, quadNormSq_smul_matrix] at h_diff
  exact le_of_mul_le_mul_left (by linarith : σ * quadNormSq (blendedL L i ϑ)⁻¹ x ≤ σ * 1) hσ

/-- Objective function $-\log \det L_{\imath, \upsilon}$ of optimization problem **OP3**. -/
noncomputable def op3Objective {n_x : ℕ} (L : SqMat n_x) : ℝ := -Real.log L.det

theorem op3Objective_def {n_x : ℕ} (L : SqMat n_x) : op3Objective L = -Real.log L.det := rfl

/-- Feasibility predicate for off-line optimization problem **OP3**. -/
def OP3Feasible {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (K : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (M L : Fin N → Fin v → SqMat n_x)
    (X : Fin N → Fin v → Matrix (Fin n_u) (Fin n_x) ℝ)
    (Y : Fin N → Fin N → Fin v → Fin v → SqMat n_x)
    (U_bold : SqMat n_u) (u_max : Fin n_u → ℝ)
    (X_bold Φ : SqMat n_x) (x_max : Fin n_x → ℝ) : Prop :=
  (∀ i υ, (M i υ).PosDef) ∧
  (∀ i υ, (L i υ).PosDef) ∧
  U_bold.PosDef ∧
  X_bold.PosDef ∧
  (∀ i ħ υ ω, (-lemma3DynLMI sys K L M X Y i ħ υ ω).PosDef) ∧
  (∀ i υ, (-lemma3InputLMI U_bold (K i υ) (L i υ) (M i υ) (X i υ)).PosSemidef) ∧
  (∀ e : Fin n_u, U_bold e e ≤ (u_max e) ^ 2) ∧
  (∀ i υ, (-lemma3StateLMI X_bold Φ (L i υ) (M i υ)).PosSemidef) ∧
  (∀ f : Fin n_x, X_bold f f ≤ (x_max f) ^ 2)

/-! ### 3. Online Controller-State Optimization, Lemma 5, OP4, and OP5 -/

/-- Block-diagonal rule-level augmented Lyapunov matrix $\Psi_{\imath, \upsilon}$. -/
def augPsi {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N) (υ : Fin v) :
    AugMat n_x :=
  Matrix.fromBlocks (Psi_xx i υ) 0 0 (Psi_eta i υ)

theorem augPsi_def {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (υ : Fin v) :
    augPsi Psi_xx Psi_eta i υ = Matrix.fromBlocks (Psi_xx i υ) 0 0 (Psi_eta i υ) := rfl

/-- Fuzzy-blended block-diagonal augmented Lyapunov matrix $\Psi_{\imath\vartheta}$. -/
def blendedAugPsi {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) : AugMat n_x :=
  ∑ υ : Fin v, ϑ υ • augPsi Psi_xx Psi_eta i υ

theorem blendedAugPsi_def {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) :
    blendedAugPsi Psi_xx Psi_eta i ϑ = ∑ υ : Fin v, ϑ υ • augPsi Psi_xx Psi_eta i υ := rfl

theorem blendedAugPsi_eq_fromBlocks {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x)
    (i : Fin N) (ϑ : Fin v → ℝ) :
    blendedAugPsi Psi_xx Psi_eta i ϑ =
      Matrix.fromBlocks (∑ υ : Fin v, ϑ υ • Psi_xx i υ) 0 0 (∑ υ : Fin v, ϑ υ • Psi_eta i υ) := by
  ext (r | r) (c | c) <;> simp [blendedAugPsi, augPsi, Matrix.sum_apply]

/-- Augmented quadratic Lyapunov function
$V_{s+\ell|s}(\xi) = \xi^T \Psi_{\imath\vartheta} \xi$. -/
def augLyapunov {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) (ξ : AugVec n_x) : ℝ :=
  augQuadNormSq (blendedAugPsi Psi_xx Psi_eta i ϑ) ξ

theorem augLyapunov_def {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) (ξ : AugVec n_x) :
    augLyapunov Psi_xx Psi_eta i ϑ ξ = augQuadNormSq (blendedAugPsi Psi_xx Psi_eta i ϑ) ξ := rfl

/-- Additive decomposition of the augmented Lyapunov function into state and controller terms. -/
theorem augLyapunov_eq_add {N v n_x : ℕ} (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) (x η : Fin n_x → ℝ) :
    augLyapunov Psi_xx Psi_eta i ϑ (augState x η) =
      quadNormSq (∑ υ : Fin v, ϑ υ • Psi_xx i υ) x +
      quadNormSq (∑ υ : Fin v, ϑ υ • Psi_eta i υ) η := by
  rw [augLyapunov, blendedAugPsi_eq_fromBlocks, augQuadNormSq_fromBlocks_diag]

theorem augPsi_posDef {N v n_x : ℕ} {Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x} {i : Fin N}
    {υ : Fin v} (hxx : (Psi_xx i υ).PosDef) (heta : (Psi_eta i υ).PosDef) :
    (augPsi Psi_xx Psi_eta i υ).PosDef := by
  have h_herm : (augPsi Psi_xx Psi_eta i υ).IsHermitian := by
    rw [IsHermitian, augPsi, fromBlocks_conjTranspose, hxx.isHermitian.eq, heta.isHermitian.eq,
        conjTranspose_zero]
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h_herm, fun ξ hξ => ?_⟩
  let x : Fin n_x → ℝ := ξ ∘ Sum.inl
  let η : Fin n_x → ℝ := ξ ∘ Sum.inr
  have hξ_eq : ξ = augState x η := by ext (r | r) <;> rfl
  change 0 < augQuadNormSq (augPsi Psi_xx Psi_eta i υ) ξ
  rw [hξ_eq, augPsi, augQuadNormSq_fromBlocks_diag]
  by_cases hx : x = 0
  · have hη : η ≠ 0 := fun hη => hξ (by rw [hξ_eq, hx, hη, augState_zero_zero])
    rw [hx, quadNormSq_zero, zero_add]; exact quadNormSq_pos heta hη
  · exact add_pos_of_pos_of_nonneg (quadNormSq_pos hxx hx) (quadNormSq_nonneg heta.posSemidef η)

/-- Rule-level Lyapunov difference matrix for the augmented system. -/
def lemma5Matrix {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x n_u)
    (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (S : SqMat n_x) (R : SqMat n_u) (i : Fin N)
    (ħ : Fin t) (υ ω : Fin v) : AugMat n_x :=
  (augRuleXi sys ctrl i ħ υ)ᵀ * (∑ j : Fin N, sys.P i j • augPsi Psi_xx Psi_eta j ω) *
    augRuleXi sys ctrl i ħ υ - augPsi Psi_xx Psi_eta i υ +
    augStateProjᵀ * S * augStateProj + (augControlGain ctrl i υ)ᵀ * R * augControlGain ctrl i υ

theorem lemma5Matrix_def {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u)
    (ctrl : DPOController N v n_x n_u) (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x)
    (S : SqMat n_x) (R : SqMat n_u) (i : Fin N) (ħ : Fin t) (υ ω : Fin v) :
    lemma5Matrix sys ctrl Psi_xx Psi_eta S R i ħ υ ω =
      (augRuleXi sys ctrl i ħ υ)ᵀ * (∑ j : Fin N, sys.P i j • augPsi Psi_xx Psi_eta j ω) *
        augRuleXi sys ctrl i ħ υ - augPsi Psi_xx Psi_eta i υ +
        augStateProjᵀ * S * augStateProj +
        (augControlGain ctrl i υ)ᵀ * R * augControlGain ctrl i υ := rfl

/-- Expected one-step augmented Lyapunov decrease bound (Lemma 5) under the rule-level LMI
conditions. -/
theorem lemma5_augmented_lyapunov_decrease {N t v n_x n_u : ℕ} {sys : FMJS N t n_x n_u}
    {ctrl : DPOController N v n_x n_u} {Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x}
    {S : SqMat n_x} {R : SqMat n_u}
    (hPsi_xx : ∀ j ω, (Psi_xx j ω).PosDef) (hPsi_eta : ∀ j ω, (Psi_eta j ω).PosDef)
    (hR : R.PosSemidef)
    (h_lmi : ∀ i ħ υ ω, (-lemma5Matrix sys ctrl Psi_xx Psi_eta S R i ħ υ ω).PosDef)
    (i : Fin N) {θ : Fin t → ℝ} {ϑ ϑ_next : Fin v → ℝ}
    (hθ : IsMembershipWeight θ) (hϑ : IsMembershipWeight ϑ) (hϑ_next : IsMembershipWeight ϑ_next)
    (x η : Fin n_x → ℝ) :
    (∑ j : Fin N, sys.P i j *
      augLyapunov Psi_xx Psi_eta j ϑ_next (blendedAugXi sys ctrl i θ ϑ *ᵥ augState x η)) -
      augLyapunov Psi_xx Psi_eta i ϑ (augState x η) ≤
      -stageCost S R x (ctrl.controlInput i ϑ x η) := by
  let ξ := augState x η
  let Q := ∑ j : Fin N, sys.P i j • blendedAugPsi Psi_xx Psi_eta j ϑ_next
  have h_jensen_Q := (augQuadNormSq_expected_blendedAugXi_le sys ctrl (augPsi Psi_xx Psi_eta) i hθ
      hϑ hϑ_next (fun j ω => (augPsi_posDef (hPsi_xx j ω) (hPsi_eta j ω)).posSemidef) ξ).2
  have h_jensen_R : quadNormSq R (ctrl.controlInput i ϑ x η) ≤ ∑ υ : Fin v, ϑ υ * augQuadNormSq
      ((augControlGain ctrl i υ)ᵀ * R * augControlGain ctrl i υ) ξ := by
    rw [← blendedAugControlGain_mulVec_augState, blendedAugControlGain_def, sum_smul_matrix_mulVec]
    have h1 := dotProduct_mulVec_convex_sum_le hR hϑ.nonneg hϑ.sum_eq_one (fun υ => augControlGain
        ctrl i υ *ᵥ ξ)
    have h2 : (∑ υ : Fin v, ϑ υ * ((augControlGain ctrl i υ *ᵥ ξ) ⬝ᵥ (R *ᵥ (augControlGain ctrl i υ
        *ᵥ ξ)))) = ∑ υ : Fin v, ϑ υ * augQuadNormSq ((augControlGain ctrl i υ)ᵀ * R * augControlGain
        ctrl i υ) ξ := by
      refine Finset.sum_congr rfl (fun υ _ => congr_arg (ϑ υ * ·) ?_)
      simp only [augQuadNormSq_def, ← mulVec_mulVec]
      rw [dotProduct_mulVec ξ (augControlGain ctrl i υ)ᵀ, vecMul_transpose]
    rw [quadNormSq_def]; dsimp [ξ] at h1; linarith
  have h_triple_R : (∑ υ : Fin v, ϑ υ * augQuadNormSq ((augControlGain ctrl i υ)ᵀ * R *
      augControlGain ctrl i υ) ξ) = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) *
      augQuadNormSq ((augControlGain ctrl i υ)ᵀ * R * augControlGain ctrl i υ) ξ :=
      triple_sum_weight_mul_of_middle hθ hϑ_next (fun υ => augQuadNormSq ((augControlGain ctrl i υ)ᵀ
      * R * augControlGain ctrl i υ) ξ)
  have h_S_eq : quadNormSq S x = augQuadNormSq (augStateProjᵀ * S * augStateProj) ξ := by
    calc quadNormSq S x = quadNormSq S (augStateProj *ᵥ ξ) := by
          dsimp [ξ]; rw [augStateProj_mulVec_augState]
      _ = augQuadNormSq (augStateProjᵀ * S * augStateProj) ξ := by
          simp only [quadNormSq_def, augQuadNormSq_def, ← mulVec_mulVec]
          rw [dotProduct_mulVec ξ augStateProjᵀ, vecMul_transpose]
  have h_triple_S : quadNormSq S x = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) *
      augQuadNormSq (augStateProjᵀ * S * augStateProj) ξ := by
    rw [h_S_eq, ← triple_sum_weight_mul_of_middle hθ hϑ_next (fun _ => augQuadNormSq (augStateProjᵀ
        * S * augStateProj) ξ), ← Finset.sum_mul, hϑ.sum_eq_one, one_mul]
  have h_triple_Psi : augLyapunov Psi_xx Psi_eta i ϑ ξ = ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ
      * ϑ υ * ϑ_next ω) * augQuadNormSq (augPsi Psi_xx Psi_eta i υ) ξ := by
    simp only [augLyapunov, blendedAugPsi, augQuadNormSq_sum_matrix, augQuadNormSq_smul_matrix]
    exact triple_sum_weight_mul_of_middle hθ hϑ_next (fun υ => augQuadNormSq (augPsi Psi_xx Psi_eta
        i υ) ξ)
  have h_exp_next : (∑ j : Fin N, sys.P i j * augLyapunov Psi_xx Psi_eta j ϑ_next (blendedAugXi sys
      ctrl i θ ϑ *ᵥ ξ)) = augQuadNormSq Q (blendedAugXi sys ctrl i θ ϑ *ᵥ ξ) := by
    simp [Q, augLyapunov, augQuadNormSq_sum_matrix, augQuadNormSq_smul_matrix]
  have h_rule_nonpos : (∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) *
      augQuadNormSq (lemma5Matrix sys ctrl Psi_xx Psi_eta S R i ħ υ ω) ξ) ≤ 0 := by
    have h_nonneg : 0 ≤ ∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) *
        augQuadNormSq (-lemma5Matrix sys ctrl Psi_xx Psi_eta S R i ħ υ ω) ξ := by
      refine Finset.sum_nonneg (fun ħ _ => Finset.sum_nonneg (fun υ _ => Finset.sum_nonneg (fun ω _
          => ?_)))
      exact mul_nonneg (mul_nonneg (mul_nonneg (hθ.nonneg ħ) (hϑ.nonneg υ)) (hϑ_next.nonneg ω))
          (augQuadNormSq_nonneg (h_lmi i ħ υ ω).posSemidef ξ)
    simp_rw [augQuadNormSq_neg_matrix, mul_neg, Finset.sum_neg_distrib] at h_nonneg; linarith
  have h_rule_expand : (∑ ħ : Fin t, ∑ υ : Fin v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) *
      augQuadNormSq (lemma5Matrix sys ctrl Psi_xx Psi_eta S R i ħ υ ω) ξ) = (∑ ħ : Fin t, ∑ υ : Fin
      v, ∑ ω : Fin v, (θ ħ * ϑ υ * ϑ_next ω) * augQuadNormSq ((augRuleXi sys ctrl i ħ υ)ᵀ * (∑ j :
      Fin N, sys.P i j • augPsi Psi_xx Psi_eta j ω) * augRuleXi sys ctrl i ħ υ) ξ) - augLyapunov
      Psi_xx Psi_eta i ϑ ξ + quadNormSq S x + (∑ υ : Fin v, ϑ υ * augQuadNormSq ((augControlGain
      ctrl i υ)ᵀ * R * augControlGain ctrl i υ) ξ) := by
    rw [h_triple_Psi, h_triple_S, h_triple_R]
    simp_rw [lemma5Matrix, augQuadNormSq_add_matrix, augQuadNormSq_sub_matrix, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h_exp_next, stageCost_def]; dsimp only [Q, blendedAugPsi, ξ] at h_jensen_Q h_rule_expand ⊢
  linarith

/-- Trace objective function of off-line optimization problem **OP4**. -/
def op4Objective {n_x : ℕ} (Psi_xx Psi_eta : SqMat n_x) : ℝ := Psi_xx.trace + Psi_eta.trace

theorem op4Objective_def {n_x : ℕ} (Psi_xx Psi_eta : SqMat n_x) :
    op4Objective Psi_xx Psi_eta = Psi_xx.trace + Psi_eta.trace := rfl

/-- Feasibility predicate for off-line optimization problem **OP4**. -/
def OP4Feasible {N t v n_x n_u : ℕ} (sys : FMJS N t n_x n_u) (ctrl : DPOController N v n_x n_u)
    (Psi_xx Psi_eta : Fin N → Fin v → SqMat n_x) (S : SqMat n_x) (R : SqMat n_u) : Prop :=
  (∀ i υ, (Psi_xx i υ).PosDef) ∧
  (∀ i υ, (Psi_eta i υ).PosDef) ∧
  (∀ i ħ υ ω, (-lemma5Matrix sys ctrl Psi_xx Psi_eta S R i ħ υ ω).PosDef)

/-- Online controller-state quadratic objective function of **OP5**. -/
def op5Objective {N v n_x : ℕ} (Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N) (ϑ : Fin v → ℝ)
    (η : Fin n_x → ℝ) : ℝ :=
  quadNormSq (∑ υ : Fin v, ϑ υ • Psi_eta i υ) η

theorem op5Objective_def {N v n_x : ℕ} (Psi_eta : Fin N → Fin v → SqMat n_x) (i : Fin N)
    (ϑ : Fin v → ℝ) (η : Fin n_x → ℝ) :
    op5Objective Psi_eta i ϑ η = quadNormSq (∑ υ : Fin v, ϑ υ • Psi_eta i υ) η := rfl

/-- Schur-complement LMI block matrix of online optimization problem **OP5**. -/
noncomputable def op5LMI {n_x : ℕ} (calP_mat : AugMat n_x) (ξ : AugVec n_x) :
    Matrix (Unit ⊕ (Fin n_x ⊕ Fin n_x)) (Unit ⊕ (Fin n_x ⊕ Fin n_x)) ℝ :=
  Matrix.fromBlocks (-1) (Matrix.replicateRow Unit ξ) (Matrix.replicateCol Unit ξ) (-calP_mat⁻¹)

theorem op5LMI_def {n_x : ℕ} (calP_mat : AugMat n_x) (ξ : AugVec n_x) :
    op5LMI calP_mat ξ =
      Matrix.fromBlocks (-1) (Matrix.replicateRow Unit ξ) (Matrix.replicateCol Unit ξ)
        (-calP_mat⁻¹) := rfl

/-- Schur-complement equivalence between the **OP5** LMI and $\xi_s \in \Sigma_{\xi, \imath}$. -/
theorem op5_lmi_iff_mem_augmentedEllipsoid {n_x : ℕ} {calP_mat : AugMat n_x} (hP : calP_mat.PosDef)
    (ξ : AugVec n_x) :
    (-op5LMI calP_mat ξ).PosSemidef ↔ augQuadNormSq calP_mat ξ ≤ 1 := by
  let _ : Invertible calP_mat := hP.isUnit.invertible
  let _ : Invertible calP_mat⁻¹ := hP.inv.isUnit.invertible
  have hP_symm : ∀ r c, calP_mat c r = calP_mat r c := fun r c => by
    have h1 := hP.isHermitian.eq; rw [conjTranspose_eq_transpose_of_trivial] at h1
    exact congr_fun (congr_fun h1 r) c
  have h_neg : -op5LMI calP_mat ξ = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (-Matrix.replicateRow
      Unit ξ) (-Matrix.replicateRow Unit ξ)ᴴ calP_mat⁻¹ := by
    rw [op5LMI, fromBlocks_neg, neg_neg, neg_neg, conjTranspose_neg, conjTranspose_replicateRow,
        star_trivial]
  rw [h_neg, PosDef.fromBlocks₂₂ _ _ hP.inv, Matrix.inv_inv_of_invertible calP_mat]
  let S : Matrix Unit Unit ℝ := (1 : Matrix Unit Unit ℝ) - (-Matrix.replicateRow Unit ξ) * calP_mat
      * (-Matrix.replicateRow Unit ξ)ᴴ
  have hS_entry : S () () = 1 - augQuadNormSq calP_mat ξ := by
    simp only [S, conjTranspose_neg, conjTranspose_replicateRow, star_trivial, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
        replicateRow_apply, replicateCol_apply, augQuadNormSq_def, mulVec, dotProduct,
        Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun c _ => by rw [hP_symm r c]; ring)
  have hS_herm : S.IsHermitian := by ext ⟨⟩ ⟨⟩; rfl
  rw [posSemidef_iff_dotProduct_mulVec]; constructor
  · intro h; have h1 := h.2 (fun _ => 1)
    simp only [star_trivial, dotProduct, mulVec, Fintype.univ_punit, Finset.sum_singleton, one_mul,
        mul_one] at h1
    change 0 ≤ S () () at h1; rw [hS_entry] at h1; linarith
  · intro hle; refine ⟨hS_herm, fun u => ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fintype.univ_punit, Finset.sum_singleton]
    change 0 ≤ u () * (S () () * u ()); rw [hS_entry]
    calc 0 ≤ (1 - augQuadNormSq calP_mat ξ) * (u () * u ()) := by
          exact mul_nonneg (by linarith) (mul_self_nonneg (u ()))
      _ = u () * ((1 - augQuadNormSq calP_mat ξ) * u ()) := by ring

end Papers.arxiv_2408_14759
