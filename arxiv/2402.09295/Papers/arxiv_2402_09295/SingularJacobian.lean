module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09295.SingularDecomposition
public import PaperLib.Analysis.Calculus.CubicTaylor

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Singular Cone Bounds and Jacobian Invertibility

Block-diagonal singular preconditioner $L(x) = \hat{D}(x)^{-1} P_N + A_R^{-1} P_R$, cone aspect
estimates on $\hat{W}$, and invertibility of $f'(x)$ on $\hat{W}$ with anisotropic inverse bounds
$O(\|P_N(x - x^*)\|^{-1})$ on $N$ and $O(1)$ on $R$ (`arXiv:2402.09295`, Section 2).

## Main declarations

- `singularPrecond`: block-diagonal singular preconditioner $\hat{D}(x)^{-1} P_N + A_R^{-1} P_R$.
- `nullProj_sub_ne_zero_of_mem_singularCone`, `norm_sub_le_of_mem_singularCone`: cone aspect
  bounds $P_N(x - x^*) \ne 0$ and $\|x - x^*\| \le (1 + \hat{\sigma}) \|P_N(x - x^*)\|$ on
  $\hat{W}$.
- `singular_jacobian_invertible`: invertibility of $f'(x)$ on $\hat{W}$ with anisotropic inverse
  estimates on $N$ and $R$.

## Source correspondence

- Section 2 (`DaPoRe24_ACSE.tex:461-466`): invertibility of $f'(x)$ on the singular cone
  $\hat{W} = B_{\hat{\rho}}(x^*) \cap \{x : \|P_R(x - x^*)\| < \hat{\sigma} \|P_N(x - x^*)\|\}$
  when $\dim N = 1$ and $\hat{D}$ is nonsingular (Decker--Keller--Kelley 1983).
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2402_09295

section SingularJacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Block-diagonal singular preconditioner
$L(x) = \hat{D}(x)^{-1} P_N + A_R^{-1} P_R : E \toL[\mathbb{R}] E$. -/
def singularPrecond (f : E → E) (xStar x : E) : E →L[ℝ] E :=
  twoRegularNullInv f xStar x + rangeRightInv (fderiv ℝ f xStar)

/-- Explicit formula unfolding `singularPrecond`. -/
lemma singularPrecond_def (f : E → E) (xStar x : E) :
    singularPrecond f xStar x =
      twoRegularNullInv f xStar x + rangeRightInv (fderiv ℝ f xStar) := by
  rw [singularPrecond]

/-- Evaluation lemma for `singularPrecond`. -/
@[simp]
lemma singularPrecond_apply (f : E → E) (xStar x v : E) :
    singularPrecond f xStar x v =
      twoRegularNullInv f xStar x v + rangeRightInv (fderiv ℝ f xStar) v := by
  rw [singularPrecond_def]; rfl

/-- Every point `x ∈ singularCone A xStar rhoHat sigmaHat` with `0 < sigmaHat` has
`0 < ‖nullProj A (x - xStar)‖` and `nullProj A (x - xStar) ≠ 0`. -/
lemma nullProj_sub_ne_zero_of_mem_singularCone {A : E →L[ℝ] E} {xStar x : E}
    {rhoHat sigmaHat : ℝ} (hsigma : 0 < sigmaHat)
    (hx : x ∈ singularCone A xStar rhoHat sigmaHat) :
    0 < ‖nullProj A (x - xStar)‖ ∧ nullProj A (x - xStar) ≠ 0 := by
  rw [mem_singularCone_iff] at hx
  have hNpos : 0 < ‖nullProj A (x - xStar)‖ :=
    pos_of_mul_pos_right (lt_of_le_of_lt (norm_nonneg _) hx.2) hsigma.le
  exact ⟨hNpos, norm_pos_iff.mp hNpos⟩

/-- In the singular cone, `‖x - xStar‖ ≤ (1 + sigmaHat) * ‖nullProj A (x - xStar)‖` when `R ⊥ N`. -/
lemma norm_sub_le_of_mem_singularCone {A : E →L[ℝ] E}
    (hperp : Submodule.IsOrtho (rangeSubspace A) (nullSubspace A))
    {xStar x : E} {rhoHat sigmaHat : ℝ}
    (hx : x ∈ singularCone A xStar rhoHat sigmaHat) :
    ‖x - xStar‖ ≤ (1 + sigmaHat) * ‖nullProj A (x - xStar)‖ := by
  rw [mem_singularCone_iff] at hx
  calc ‖x - xStar‖
      ≤ ‖nullProj A (x - xStar)‖ + sigmaHat * ‖nullProj A (x - xStar)‖ :=
        (norm_le_norm_nullProj_add_norm_rangeProj hperp (x - xStar)).trans
          (add_le_add_right hx.2.le _)
    _ = (1 + sigmaHat) * ‖nullProj A (x - xStar)‖ := by ring

end SingularJacobian

section TaylorAndUnits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_op2_apply_le {B : E →L[ℝ] E →L[ℝ] E} {M : ℝ} (hB : ‖B‖ ≤ M) (u v : E) :
    ‖B u v‖ ≤ M * ‖u‖ * ‖v‖ := by
  calc ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖B‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (M * ‖u‖) * ‖v‖ := by gcongr
    _ = M * ‖u‖ * ‖v‖ := by ring

/-- Uniform derivative bounds on the unit closed ball around `xStar` for a `C³` map `f : E → E`. -/
private lemma exists_closedBall_c3_bounds [ProperSpace E] {f : E → E}
    (hf : ContDiff ℝ 3 f) (xStar : E) :
    ∃ M₁ M₂ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ z ∈ Metric.closedBall xStar 1,
        ‖fderiv ℝ f z‖ ≤ M₁ ∧
        ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂ ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃ := by
  have hK : IsCompact (Metric.closedBall xStar 1) := isCompact_closedBall xStar 1
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    (hf.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous.continuousOn
  obtain ⟨B₃, hB₃⟩ := hK.exists_bound_of_continuousOn
    (((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous.continuousOn
  refine ⟨max B₁ 0, max B₂ 0, max B₃ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun z hz ↦ ⟨(hB₁ z hz).trans (le_max_left _ _), (hB₂ z hz).trans (le_max_left _ _),
      (hB₃ z hz).trans (le_max_left _ _)⟩⟩

/-- Lipschitz bound on `fderiv ℝ f` inside `Metric.closedBall xStar 1`. -/
private lemma norm_fderiv_sub_le_of_closedBall {f : E → E} (hf : ContDiff ℝ 3 f)
    {xStar : E} {M₂ : ℝ} (_hM₂0 : 0 ≤ M₂)
    (hM₂ : ∀ z ∈ Metric.closedBall xStar 1, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ Metric.closedBall xStar 1) (hz₂ : z₂ ∈ Metric.closedBall xStar 1) :
    ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ ≤ M₂ * ‖z₁ - z₂‖ := by
  have hdiff1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdiff1 u) ?_
    (convex_segment z₂ z₁) (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
  intro u hu
  exact hM₂ u ((convex_closedBall xStar 1).segment_subset hz₂ hz₁ hu)

/-- First-order Taylor remainder bound `‖f'(z) - f'(x*) - f''(x*)(z - x*)‖ ≤ (3/2) M₃ ‖z - x*‖²`
on `Metric.closedBall xStar 1`. -/
private lemma norm_fderiv_taylor1_le_of_closedBall [CompleteSpace E] {f : E → E}
    (hf : ContDiff ℝ 3 f) {xStar : E} {M₃ : ℝ} (_hM₃0 : 0 ≤ M₃)
    (hM₃ : ∀ z ∈ Metric.closedBall xStar 1, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃)
    {z : E} (hz : z ∈ Metric.closedBall xStar 1) :
    ‖fderiv ℝ f z - fderiv ℝ f xStar - fderiv ℝ (fderiv ℝ f) xStar (z - xStar)‖ ≤
      (3 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by
  have hg : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have hxStar : xStar ∈ Metric.closedBall xStar 1 := Metric.mem_closedBall_self zero_le_one
  have hrem2 : ‖ContDiff.taylorRemainder2 (fderiv ℝ f) xStar (z - xStar)‖ ≤
      (1 / 2 : ℝ) * (2 * M₃) * ‖z - xStar‖ ^ 2 := by
    refine ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le hg fun t ht ↦ ?_
    have hseg : xStar + t • (z - xStar) ∈ segment ℝ xStar z :=
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
    have hmem : xStar + t • (z - xStar) ∈ Metric.closedBall xStar 1 :=
      (convex_closedBall xStar 1).segment_subset hxStar hz hseg
    calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (xStar + t • (z - xStar)) -
            fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar‖
        ≤ M₃ + M₃ := (norm_sub_le _ _).trans (add_le_add (hM₃ _ hmem) (hM₃ _ hxStar))
      _ = 2 * M₃ := by ring
  have hterm3 : ‖(1 / 2 : ℝ) •
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖ ≤
      (1 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hB₃ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar‖ ≤ M₃ := hM₃ xStar hxStar
    have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖ ≤
        M₃ * ‖z - xStar‖ ^ 2 := by
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar)‖ * ‖z - xStar‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar‖ * ‖z - xStar‖) * ‖z - xStar‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M₃ * ‖z - xStar‖) * ‖z - xStar‖ := by gcongr
        _ = M₃ * ‖z - xStar‖ ^ 2 := by ring
    calc (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖
        ≤ (1 / 2 : ℝ) * (M₃ * ‖z - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by ring
  have heq : fderiv ℝ f z - fderiv ℝ f xStar - fderiv ℝ (fderiv ℝ f) xStar (z - xStar) =
      ContDiff.taylorRemainder2 (fderiv ℝ f) xStar (z - xStar) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar) := by
    rw [ContDiff.taylorRemainder2_def, add_sub_cancel]; abel
  rw [heq]
  calc ‖ContDiff.taylorRemainder2 (fderiv ℝ f) xStar (z - xStar) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖
      ≤ (1 / 2 : ℝ) * (2 * M₃) * ‖z - xStar‖ ^ 2 + (1 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hrem2 hterm3)
    _ = (3 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by ring

/-- Left-invertibility and operator norm bound `‖u⁻¹‖ ≤ 2` for an operator `U` with
`‖U - 1‖ ≤ 1 / 2` on a complete real normed space `E`. -/
private lemma isUnit_and_norm_inv_le_two_of_norm_sub_one_le_half [CompleteSpace E]
    {U : E →L[ℝ] E} (hU : ‖U - 1‖ ≤ 1 / 2) :
    IsUnit U ∧ ‖U.inverse‖ ≤ 2 := by
  by_cases hsub : Subsingleton E
  · have hU1 : U = 1 := Subsingleton.elim U 1
    rw [hU1]
    refine ⟨isUnit_one, ?_⟩
    have hinv0 : (1 : E →L[ℝ] E).inverse = 0 := Subsingleton.elim _ _
    rw [hinv0, norm_zero]
    norm_num
  · have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    have hnorm1 : ‖((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ = 1 := ContinuousLinearMap.norm_id
    have hnorm1_plain : ‖(1 : E →L[ℝ] E)‖ = 1 := ContinuousLinearMap.norm_id
    have hinv1 : ‖(((1 : (E →L[ℝ] E)ˣ)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ = 1 := hnorm1
    have hnear : ‖U - ((1 : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖ <
        ‖(((1 : (E →L[ℝ] E)ˣ)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)‖⁻¹ := by
      rw [hinv1, inv_one]
      exact lt_of_le_of_lt hU (by norm_num)
    let u := Units.ofNearby (1 : (E →L[ℝ] E)ˣ) U hnear
    have hu_val : (u : E →L[ℝ] E) = U := Units.val_ofNearby _ U hnear
    have hunit : IsUnit U := hu_val ▸ u.isUnit
    let V : E →L[ℝ] E := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
    have hinv_eq : U.inverse = V := by
      rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← hu_val, Ring.inverse_unit]
    have h_id : V = 1 - (U - 1) * V := by
      have hmul : U * V = 1 := by
        simp [hu_val, V]
      calc V = 1 * V := (one_mul V).symm
        _ = (U - (U - 1)) * V := by rw [sub_sub_cancel]
        _ = U * V - (U - 1) * V := sub_mul U (U - 1) V
        _ = 1 - (U - 1) * V := by rw [hmul]
    have hnorm_uinv : ‖V‖ ≤ 2 := by
      have hmul_norm : ‖(U - 1) * V‖ ≤ ‖U - 1‖ * ‖V‖ :=
        ContinuousLinearMap.opNorm_comp_le (U - 1) V
      have h1 : ‖V‖ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖U - 1‖ * ‖V‖ := by
        have hsub := norm_sub_le (1 : E →L[ℝ] E) ((U - 1) * V)
        have h_id_norm : ‖V‖ = ‖(1 : E →L[ℝ] E) - (U - 1) * V‖ := congrArg norm h_id
        linarith
      have h2 : ‖U - 1‖ * ‖V‖ ≤ (1 / 2 : ℝ) * ‖V‖ :=
        mul_le_mul_of_nonneg_right hU (norm_nonneg V)
      rw [hnorm1_plain] at h1
      linarith
    exact ⟨hunit, hinv_eq ▸ hnorm_uinv⟩

end TaylorAndUnits

section SingularJacobianInvertible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Invertibility of $f'(x)$ on the singular cone $\hat{W}$ together with anisotropic inverse
bounds $O(\|P_N(x - x^*)\|^{-1})$ on $N$ and $O(1)$ on $R$. -/
theorem singular_jacobian_invertible {f : E → E} {xStar φ : E}
    (hf : ContDiff ℝ 3 f)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ)) :
    ∃ rho₀ > 0, ∃ sigma₀ > 0, ∃ C_N > 0, ∃ C_R' > 0,
      ∀ {rhoHat sigmaHat : ℝ}, 0 < rhoHat → rhoHat ≤ rho₀ →
        0 < sigmaHat → sigmaHat ≤ sigma₀ →
        ∀ {x : E}, x ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat →
          nullProj (fderiv ℝ f xStar) (x - xStar) ≠ 0 ∧
          IsUnit (fderiv ℝ f x) ∧
          (∀ u : E, ‖(fderiv ℝ f x).inverse (nullProj (fderiv ℝ f xStar) u)‖ ≤
            C_N * ‖u‖ / ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖) ∧
          (∀ u : E, ‖(fderiv ℝ f x).inverse (rangeProj (fderiv ℝ f xStar) u)‖ ≤
            C_R' * ‖u‖) ∧
          (∀ u : E, ‖(fderiv ℝ f x).inverse u‖ ≤
            C_N * ‖nullProj (fderiv ℝ f xStar) u‖ /
              ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖ +
            C_R' * ‖rangeProj (fderiv ℝ f xStar) u‖) := by
  obtain ⟨M₁, M₂, M₃, _, hM₂0, hM₃0, hM⟩ := exists_closedBall_c3_bounds hf xStar
  let A := fderiv ℝ f xStar
  let B := fderiv ℝ (fderiv ℝ f) xStar
  let C_D := ‖φ‖ * ‖(twoRegularNullOp f xStar φ).inverse‖
  let K_M := 1 + C_D * M₂
  let K_E1 := C_D * M₂
  let K_E2 := 3 * C_D * M₃ + ‖rangeRightInv A‖ * M₂
  let sigma₀ := min 1 (1 / (4 * K_M * K_E1 + 1))
  let rho₀ := min 1 (1 / (4 * K_M * K_E2 + 1))
  let C_N := 2 * K_M * C_D + 1
  let C_R' := 2 * K_M * ‖rangeRightInv A‖ + 1
  refine ⟨rho₀, by positivity, sigma₀, by positivity, C_N, by positivity, C_R', by positivity, ?_⟩
  intro rhoHat sigmaHat hrho0 hrho hsigma0 hsigma x hx
  have hx_cone := hx
  rw [mem_singularCone_iff, dist_eq_norm] at hx_cone
  obtain ⟨hxN_pos, hxN_ne⟩ := nullProj_sub_ne_zero_of_mem_singularCone hsigma0 hx
  have he_lt1 : ‖x - xStar‖ < 1 := lt_of_lt_of_le hx_cone.1 (hrho.trans (min_le_left _ _))
  have hx_ball : x ∈ Metric.closedBall xStar 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact he_lt1.le
  have hsigma_le1 : sigmaHat ≤ 1 := hsigma.trans (min_le_left _ _)
  have he_le_N : ‖x - xStar‖ ≤ 2 * ‖nullProj A (x - xStar)‖ :=
    (norm_sub_le_of_mem_singularCone hperp hx).trans (by gcongr; linarith)
  have hDinv_norm : ‖twoRegularNullInv f xStar x‖ ≤ C_D / ‖nullProj A (x - xStar)‖ :=
    norm_twoRegularNullInv_le hdim hφ_mem hφ_ne hD_unit hxN_ne
  let Mx : E →L[ℝ] E :=
    (twoRegularNullInv f xStar x).comp ((B (nullProj A (x - xStar))).comp (rangeProj A))
  have hMx_sq : Mx * Mx = 0 := by
    ext v
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, zero_apply, Mx]
    rw [rangeProj_twoRegularNullInv f xStar x _ hperp, map_zero, map_zero]
  have hB_le : ‖B‖ ≤ M₂ := (hM xStar (Metric.mem_closedBall_self zero_le_one)).2.1
  have hMx_norm : ‖Mx‖ ≤ C_D * M₂ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hM₂0)
    intro v
    have h1 := (norm_op2_apply_le hB_le (nullProj A (x - xStar)) (rangeProj A v)).trans <|
      mul_le_mul_of_nonneg_left (norm_rangeProj_le A v) (by positivity)
    calc ‖Mx v‖ ≤ ‖twoRegularNullInv f xStar x‖ * ‖B (nullProj A (x - xStar)) (rangeProj A v)‖ := by
          dsimp [Mx]; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C_D / ‖nullProj A (x - xStar)‖) * (M₂ * ‖nullProj A (x - xStar)‖ * ‖v‖) :=
          mul_le_mul hDinv_norm h1 (norm_nonneg _) (by positivity)
      _ = (C_D * M₂) * ‖v‖ := by
          rw [div_mul_eq_mul_div, div_eq_iff hxN_pos.ne']; ring
  have h1mMx_norm : ‖(1 : E →L[ℝ] E) - Mx‖ ≤ K_M :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hMx_norm)
  let Ex : E →L[ℝ] E := singularPrecond f xStar x * fderiv ℝ f x - (1 + Mx)
  have hEx_norm : ‖Ex‖ ≤ K_E1 * sigmaHat + K_E2 * ‖x - xStar‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv_decomp : v = nullProj A v + rangeProj A v := (nullProj_add_rangeProj hperp v).symm
    have he_decomp : x - xStar = nullProj A (x - xStar) + rangeProj A (x - xStar) :=
      (nullProj_add_rangeProj hperp (x - xStar)).symm
    let R₁ := fderiv ℝ f x - A - B (x - xStar)
    have hf_split : fderiv ℝ f x = A + B (x - xStar) + R₁ := by dsimp [R₁]; abel
    have hN_part : twoRegularNullInv f xStar x (fderiv ℝ f x v) =
        nullProj A v + Mx v +
          twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v) := by
      have hA_zero : twoRegularNullInv f xStar x (A v) = 0 := by
        rw [← twoRegularNullInv_nullProj, nullProj_apply_self hperp v, map_zero]
      have hBe_split : B (x - xStar) v =
          B (nullProj A (x - xStar)) (nullProj A v) +
          B (nullProj A (x - xStar)) (rangeProj A v) +
          B (rangeProj A (x - xStar)) v := by
        conv_lhs => rw [he_decomp]
        simp only [add_apply, map_add]
        conv_lhs => arg 1; rw [hv_decomp]
        simp only [map_add]
      have hBN_id : twoRegularNullInv f xStar x (B (nullProj A (x - xStar)) (nullProj A v)) =
          nullProj A v := by
        have h := twoRegularNullInv_twoRegularOp hdim hφ_mem hφ_ne hD_unit hxN_ne v
        dsimp only [A, B] at h ⊢
        rw [← twoRegularNullInv_nullProj, ← twoRegularOp_apply]; exact h
      rw [hf_split]
      simp only [add_apply, map_add, hA_zero, zero_add, hBe_split, hBN_id]
      dsimp [Mx]; abel
    have hR_part : rangeRightInv A (fderiv ℝ f x v) =
        rangeProj A v + rangeRightInv A ((fderiv ℝ f x - A) v) := by
      have hfA : fderiv ℝ f x v = A v + (fderiv ℝ f x - A) v := by simp
      rw [hfA, map_add, rangeRightInv_apply_self hperp v]
    have hEx_v : Ex v =
        twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v) +
          rangeRightInv A ((fderiv ℝ f x - A) v) := by
      dsimp [Ex]
      simp only [sub_apply, mul_apply_eq_comp, singularPrecond_apply, add_apply,
        one_apply_eq_self, hN_part]
      change nullProj A v + Mx v +
          twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v) +
          rangeRightInv A (fderiv ℝ f x v) - (v + Mx v) = _
      rw [hR_part]
      have hv_id : nullProj A v + rangeProj A v = v := nullProj_add_rangeProj hperp v
      calc nullProj A v + Mx v +
            twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v) +
            (rangeProj A v + rangeRightInv A ((fderiv ℝ f x - A) v)) - (v + Mx v)
          = (nullProj A v + rangeProj A v - v) +
              twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v) +
              rangeRightInv A ((fderiv ℝ f x - A) v) := by abel
        _ = twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v) +
              rangeRightInv A ((fderiv ℝ f x - A) v) := by rw [hv_id, sub_self, zero_add]
    have hR₁_le : ‖R₁‖ ≤ (3 / 2 : ℝ) * M₃ * ‖x - xStar‖ ^ 2 :=
      norm_fderiv_taylor1_le_of_closedBall hf hM₃0 (fun z hz ↦ (hM z hz).2.2) hx_ball
    have hfA_le : ‖fderiv ℝ f x - A‖ ≤ M₂ * ‖x - xStar‖ :=
      norm_fderiv_sub_le_of_closedBall hf hM₂0 (fun z hz ↦ (hM z hz).2.1)
        hx_ball (Metric.mem_closedBall_self zero_le_one)
    have ht1 : ‖twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v)‖ ≤
        (K_E1 * sigmaHat + 3 * C_D * M₃ * ‖x - xStar‖) * ‖v‖ := by
      have harg : ‖B (rangeProj A (x - xStar)) v + R₁ v‖ ≤
          (M₂ * (sigmaHat * ‖nullProj A (x - xStar)‖) +
            (3 / 2 : ℝ) * M₃ * (2 * ‖nullProj A (x - xStar)‖) * ‖x - xStar‖) * ‖v‖ := by
        calc ‖B (rangeProj A (x - xStar)) v + R₁ v‖
            ≤ M₂ * ‖rangeProj A (x - xStar)‖ * ‖v‖ + ‖R₁‖ * ‖v‖ :=
              (norm_add_le _ _).trans
                (add_le_add (norm_op2_apply_le hB_le _ _) (ContinuousLinearMap.le_opNorm _ _))
          _ ≤ M₂ * (sigmaHat * ‖nullProj A (x - xStar)‖) * ‖v‖ +
                ((3 / 2 : ℝ) * M₃ * (‖x - xStar‖ * ‖x - xStar‖)) * ‖v‖ := by
              rw [← sq]; gcongr; exact hx_cone.2.le
          _ ≤ M₂ * (sigmaHat * ‖nullProj A (x - xStar)‖) * ‖v‖ +
                ((3 / 2 : ℝ) * M₃ * ((2 * ‖nullProj A (x - xStar)‖) * ‖x - xStar‖)) * ‖v‖ := by
              gcongr
          _ = (M₂ * (sigmaHat * ‖nullProj A (x - xStar)‖) +
                (3 / 2 : ℝ) * M₃ * (2 * ‖nullProj A (x - xStar)‖) * ‖x - xStar‖) * ‖v‖ := by ring
      calc ‖twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v)‖
          ≤ (C_D / ‖nullProj A (x - xStar)‖) *
              ((M₂ * (sigmaHat * ‖nullProj A (x - xStar)‖) +
                (3 / 2 : ℝ) * M₃ * (2 * ‖nullProj A (x - xStar)‖) * ‖x - xStar‖) * ‖v‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hDinv_norm harg (norm_nonneg _) (by positivity))
        _ = (K_E1 * sigmaHat + 3 * C_D * M₃ * ‖x - xStar‖) * ‖v‖ := by
            dsimp [K_E1]; rw [div_mul_eq_mul_div, div_eq_iff hxN_pos.ne']; ring
    have ht2 : ‖rangeRightInv A ((fderiv ℝ f x - A) v)‖ ≤
        (‖rangeRightInv A‖ * M₂ * ‖x - xStar‖) * ‖v‖ := by
      calc ‖rangeRightInv A ((fderiv ℝ f x - A) v)‖
          ≤ ‖rangeRightInv A‖ * (‖fderiv ℝ f x - A‖ * ‖v‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ ‖rangeRightInv A‖ * ((M₂ * ‖x - xStar‖) * ‖v‖) := by gcongr
        _ = (‖rangeRightInv A‖ * M₂ * ‖x - xStar‖) * ‖v‖ := by ring
    rw [hEx_v]
    calc ‖twoRegularNullInv f xStar x (B (rangeProj A (x - xStar)) v + R₁ v) +
            rangeRightInv A ((fderiv ℝ f x - A) v)‖
        ≤ (K_E1 * sigmaHat + 3 * C_D * M₃ * ‖x - xStar‖) * ‖v‖ +
            (‖rangeRightInv A‖ * M₂ * ‖x - xStar‖) * ‖v‖ :=
          (norm_add_le _ _).trans (add_le_add ht1 ht2)
      _ = (K_E1 * sigmaHat + K_E2 * ‖x - xStar‖) * ‖v‖ := by dsimp [K_E2]; ring
  let U := (1 - Mx) * (singularPrecond f xStar x * fderiv ℝ f x)
  have hU_sub : U - 1 = (1 - Mx) * Ex := by
    have h1m : (1 - Mx) * (1 + Mx) = (1 : E →L[ℝ] E) := by
      calc (1 - Mx) * (1 + Mx) = 1 - Mx * Mx := by noncomm_ring
        _ = 1 := by rw [hMx_sq, sub_zero]
    calc U - 1 = (1 - Mx) * ((1 + Mx) + Ex) - 1 := by dsimp [U, Ex]; rw [add_sub_cancel]
      _ = (1 - Mx) * (1 + Mx) + (1 - Mx) * Ex - 1 := by rw [mul_add]
      _ = (1 - Mx) * Ex := by rw [h1m, add_sub_cancel_left]
  have hU_norm : ‖U - 1‖ ≤ 1 / 2 := by
    have hK_E1_bound : K_M * (K_E1 * sigmaHat) ≤ 1 / 4 := by
      have hs2 : sigmaHat * (4 * K_M * K_E1 + 1) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (hsigma.trans (min_le_right _ _))
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ K_M by positivity) (show (0 : ℝ) ≤ K_E1 by positivity)]
    have hK_E2_bound : K_M * (K_E2 * ‖x - xStar‖) ≤ 1 / 4 := by
      have hr2 : ‖x - xStar‖ * (4 * K_M * K_E2 + 1) ≤ 1 :=
        (le_div_iff₀ (by positivity)).mp (hx_cone.1.le.trans (hrho.trans (min_le_right _ _)))
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ K_M by positivity) (show (0 : ℝ) ≤ K_E2 by positivity)]
    calc ‖U - 1‖ ≤ ‖(1 : E →L[ℝ] E) - Mx‖ * ‖Ex‖ := by
          rw [hU_sub]; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K_M * (K_E1 * sigmaHat + K_E2 * ‖x - xStar‖) :=
          mul_le_mul h1mMx_norm hEx_norm (norm_nonneg _) (by positivity)
      _ = K_M * (K_E1 * sigmaHat) + K_M * (K_E2 * ‖x - xStar‖) := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hK_E1_bound hK_E2_bound
      _ = 1 / 2 := by norm_num
  obtain ⟨hU_unit, hUinv_norm⟩ := isUnit_and_norm_inv_le_two_of_norm_sub_one_le_half hU_norm
  let L_left := U.inverse * (1 - Mx) * singularPrecond f xStar x
  have hL_left : L_left * fderiv ℝ f x = 1 := by
    have hU_mul : U.inverse * U = 1 := by
      rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← hU_unit.unit_spec, Ring.inverse_unit]
      exact Units.inv_mul hU_unit.unit
    calc L_left * fderiv ℝ f x
        = U.inverse * ((1 - Mx) * (singularPrecond f xStar x * fderiv ℝ f x)) := by
          dsimp [L_left]; simp only [mul_assoc]
      _ = 1 := hU_mul
  have hinj : Function.Injective (fderiv ℝ f x) := by
    intro v₁ v₂ h
    have h1 := congrArg (fun T : E →L[ℝ] E ↦ T v₁) hL_left
    have h2 := congrArg (fun T : E →L[ℝ] E ↦ T v₂) hL_left
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1 h2
    rw [← h1, ← h2, h]
  have hf_unit : IsUnit (fderiv ℝ f x) :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hfinv_eq : (fderiv ℝ f x).inverse = L_left := by
    have hright : fderiv ℝ f x * (fderiv ℝ f x).inverse = 1 := by
      rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← hf_unit.unit_spec, Ring.inverse_unit]
      exact Units.mul_inv hf_unit.unit
    calc (fderiv ℝ f x).inverse = (L_left * fderiv ℝ f x) * (fderiv ℝ f x).inverse := by
          rw [hL_left, one_mul]
      _ = L_left := by simp only [mul_assoc, hright, mul_one]
  have hQ_norm : ‖U.inverse * (1 - Mx)‖ ≤ 2 * K_M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hUinv_norm h1mMx_norm (norm_nonneg _) (by norm_num))
  have hN_bound : ∀ u : E,
      ‖(fderiv ℝ f x).inverse (nullProj A u)‖ ≤ C_N * ‖u‖ / ‖nullProj A (x - xStar)‖ := by
    intro u
    have hL_null : L_left (nullProj A u) =
        (U.inverse * (1 - Mx)) (twoRegularNullInv f xStar x (nullProj A u)) := by
      dsimp [L_left, A]
      simp only [mul_apply_eq_comp, singularPrecond_apply, rangeRightInv_nullProj hperp u, add_zero]
    rw [hfinv_eq, hL_null]
    calc ‖(U.inverse * (1 - Mx)) (twoRegularNullInv f xStar x (nullProj A u))‖
        ≤ (2 * K_M) * (‖twoRegularNullInv f xStar x‖ * ‖nullProj A u‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hQ_norm (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity))
      _ ≤ (2 * K_M) * ((C_D / ‖nullProj A (x - xStar)‖) * ‖u‖) := by
          gcongr; exact norm_nullProj_le A u
      _ = (2 * K_M * C_D) * ‖u‖ / ‖nullProj A (x - xStar)‖ := by ring
      _ ≤ C_N * ‖u‖ / ‖nullProj A (x - xStar)‖ := by dsimp [C_N]; gcongr; linarith
  have hR_bound : ∀ u : E,
      ‖(fderiv ℝ f x).inverse (rangeProj A u)‖ ≤ C_R' * ‖u‖ := by
    intro u
    have hL_range : L_left (rangeProj A u) =
        (U.inverse * (1 - Mx)) (rangeRightInv A (rangeProj A u)) := by
      dsimp [L_left, A]
      simp only [mul_apply_eq_comp, singularPrecond_apply,
        twoRegularNullInv_rangeProj f xStar x u hperp, zero_add]
    rw [hfinv_eq, hL_range]
    calc ‖(U.inverse * (1 - Mx)) (rangeRightInv A (rangeProj A u))‖
        ≤ (2 * K_M) * (‖rangeRightInv A‖ * ‖rangeProj A u‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hQ_norm (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity))
      _ ≤ (2 * K_M) * (‖rangeRightInv A‖ * ‖u‖) := by gcongr; exact norm_rangeProj_le A u
      _ = (2 * K_M * ‖rangeRightInv A‖) * ‖u‖ := by ring
      _ ≤ C_R' * ‖u‖ := by dsimp [C_R']; gcongr; linarith
  refine ⟨hxN_ne, hf_unit, hN_bound, hR_bound, fun u ↦ ?_⟩
  calc ‖(fderiv ℝ f x).inverse u‖
      ≤ ‖(fderiv ℝ f x).inverse (nullProj A u)‖ + ‖(fderiv ℝ f x).inverse (rangeProj A u)‖ := by
          conv_lhs => rw [← nullProj_add_rangeProj hperp u, map_add]
          exact norm_add_le _ _
    _ ≤ C_N * ‖nullProj A u‖ / ‖nullProj A (x - xStar)‖ + C_R' * ‖rangeProj A u‖ := by
          have h1 := hN_bound (nullProj A u)
          have h2 := hR_bound (rangeProj A u)
          rw [nullProj_nullProj] at h1; rw [rangeProj_rangeProj] at h2
          exact add_le_add h1 h2

end SingularJacobianInvertible

end Papers.arxiv_2402_09295
