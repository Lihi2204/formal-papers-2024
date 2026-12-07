module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim K. Ozaslan, Mihailo R. Jovanović,
   "From exponential to finite/fixed-time stability: Applications to optimization",
   arXiv:2409.11713, https://arxiv.org/abs/2409.11713. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.PrimalDual.AugmentedLagrangianFlow
public import Papers.arxiv_2409_11713.NormalizedFlows

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fixed-Time Stabilization of Primal–Dual Optimization Flows (Section 4)

Formalization of Section 4 of Ozaslan and Jovanović (`arXiv:2409.11713`):

1. **Composite problems and proximal augmented Lagrangian flow** (`cor_pal_fxd`, Corollary 1,
corresponding to equations `(18)`–`(20)`).
2. **Linearly constrained problems and generalized Lagrangian flow** (`cor_gen_lag_fxd`,
   Corollary 2, corresponding to equations `(21)`–`(24)`).
3. **Combined equality and inequality constraints** (`remark_eq_ineq_constraints`, Remark 5).
4. **Positive orthant invariance of dual variables** (`genLag_dual_orthant_invariant`, Section 4.2).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_11713

/-! ### 1. Full-Row-Rank Adjoint Coercivity and Equilibrium Shift Helpers -/

section Helpers

/-- Surjectivity (full row rank) of a linear map $T : \mathbb{R}^n \to_L \mathbb{R}^d$ implies a
strictly positive minimum singular value bound $\|T^* y\| \ge \sigma_{\min}\|y\|$. -/
private lemma exists_adjoint_lowerBound_of_surjective {n d : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hT : Function.Surjective T) :
    ∃ σ_min > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d), σ_min * ‖y‖ ≤ ‖T.adjoint y‖ := by
  have hadj_inj : ∀ y : EuclideanSpace ℝ (Fin d), T.adjoint y = 0 → y = 0 := fun y hy ↦ by
    obtain ⟨x, hx⟩ := hT y
    have h0 : inner ℝ y y = 0 := by
      calc inner ℝ y y = inner ℝ (T x) y := by rw [hx]
        _ = inner ℝ x (T.adjoint y) := (ContinuousLinearMap.adjoint_inner_right T x y).symm
        _ = 0 := by rw [hy, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((real_inner_self_eq_norm_sq y).symm.trans h0))
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    have hy0 : y = 0 := Subsingleton.elim y 0
    simp [hy0]
  · have hne_d : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    have hsp_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).mpr zero_le_one
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hsp_ne
        (T.adjoint.continuous.norm.continuousOn)
    have hy₀_norm : ‖y₀‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hy₀_mem
    have hy₀_ne : y₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hy₀_norm]; exact one_ne_zero)
    have hσ_pos : 0 < ‖T.adjoint y₀‖ :=
      norm_pos_iff.mpr fun h0 ↦ hy₀_ne (hadj_inj y₀ h0)
    refine ⟨‖T.adjoint y₀‖, hσ_pos, fun y ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu_mem : (‖y‖⁻¹ • y) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hy_pos.ne']
      have hle := hy₀_min hu_mem
      dsimp [Function.comp_def] at hle
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
      linarith [(le_inv_mul_iff₀ hy_pos).mp hle]

private lemma fixedTime_around_equilibrium {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
    {F : E → E} {zStar : E} {V : E → ℝ} {gradV : E → E}
    {K_F : ℝ≥0} {L_V k₁ k₂ k₃ η₁ η₂ lam₁ lam₂ : ℝ}
    (hF_lip : LipschitzWith K_F F) (hzStar : F zStar = 0)
    (hV_grad : TauCeti.HasLipschitzGrad L_V V gradV)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hVz : V zStar = 0)
    (hbounds : ∀ z : E, k₁ * ‖z - zStar‖ ^ 2 ≤ V z ∧ V z ≤ k₂ * ‖z - zStar‖ ^ 2)
    (hdec : ∀ z : E, inner ℝ (gradV z) (F z) ≤ -k₃ * ‖z - zStar‖ ^ 2)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    let F_shift : E → E := fun w ↦ F (zStar + w)
    let σ_fxd : E → ℝ := fxdScaling F η₁ η₂ lam₁ lam₂
    IsGloballyFixedTimeStable (normalizedField (fxdScaling F_shift η₁ η₂ lam₁ lam₂) F_shift) ∧
      (∀ z₀ : E,
        (∃ z : ℝ → E, ODE.IsGlobalForwardODESol (normalizedField σ_fxd F) Set.univ z₀ z) ∧
        (∀ z₁ z₂ : ℝ → E,
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F) Set.univ z₀ z₁ →
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F) Set.univ z₀ z₂ →
          ∀ t ≥ (0 : ℝ), z₁ t = z₂ t)) ∧
      (∃ Tbar ≥ (0 : ℝ), ∀ z : ℝ → E,
        ODE.IsGlobalForwardODESol (normalizedField σ_fxd F) Set.univ (z 0) z →
        ∀ t ≥ Tbar, z t = zStar) := by
  dsimp only
  let F_shift : E → E := fun w ↦ F (zStar + w)
  let V_shift : E → ℝ := fun w ↦ V (zStar + w)
  let gradV_shift : E → E := fun w ↦ gradV (zStar + w)
  let σ_fxd : E → ℝ := fxdScaling F η₁ η₂ lam₁ lam₂
  let σ_shift : E → ℝ := fxdScaling F_shift η₁ η₂ lam₁ lam₂
  have hF_shift0 : F_shift 0 = 0 := by simp [F_shift, hzStar]
  let L : ℝ := (K_F : ℝ) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hLip : ∀ w₁ w₂ : E, ‖F_shift w₁ - F_shift w₂‖ ≤ L * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    have hd := hF_lip.dist_le_mul (zStar + w₁) (zStar + w₂)
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub] at hd
    calc ‖F_shift w₁ - F_shift w₂‖
        ≤ (K_F : ℝ) * ‖w₁ - w₂‖ := hd
      _ ≤ L * ‖w₁ - w₂‖ := by dsimp [L]; nlinarith [norm_nonneg (w₁ - w₂)]
  let L_V' : ℝ := L_V + 1
  have hL_V' : 0 < L_V' := by have := hV_grad.1; dsimp [L_V']; positivity
  have hV_shift_grad : TauCeti.HasLipschitzGrad L_V' V_shift gradV_shift := by
    refine (TauCeti.hasLipschitzGrad_iff).mpr ⟨hL_V'.le, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
    · have hd1 := hasGradientAt_iff_hasFDerivAt.mpr (hV_grad.2.1 (zStar + w))
      have hd2 : HasFDerivAt (fun u : E ↦ zStar + u) (ContinuousLinearMap.id ℝ E) w := by
        simpa [Pi.add_def] using (hasFDerivAt_const zStar w).add (hasFDerivAt_id w)
      have hc := HasFDerivAt.comp w hd1 hd2
      exact hc.congr_fderiv (by ext u; simp [gradV_shift, InnerProductSpace.toDual_apply_apply])
    · have hd := hV_grad.2.2 (zStar + w₁) (zStar + w₂)
      rw [add_sub_add_left_eq_sub] at hd
      calc ‖gradV_shift w₁ - gradV_shift w₂‖
          ≤ L_V * ‖w₁ - w₂‖ := hd
        _ ≤ L_V' * ‖w₁ - w₂‖ := by dsimp [L_V']; nlinarith [norm_nonneg (w₁ - w₂)]
  have hV_shift_cd : ContDiff ℝ 1 V_shift := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun w ↦ (hV_shift_grad.2.1 w).differentiableAt, ?_⟩
    have hfderiv : fderiv ℝ V_shift = fun w ↦ innerSL ℝ (gradV_shift w) :=
      funext fun w ↦ (hV_shift_grad.2.1 w).fderiv
    rw [hfderiv]
    have hgrad_cont : Continuous gradV_shift := by
      refine LipschitzWith.continuous (K := ⟨L_V', hL_V'.le⟩)
        (LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_)
      rw [dist_eq_norm, dist_eq_norm]
      exact hV_shift_grad.2.2 w₁ w₂
    exact (innerSL ℝ).continuous.comp hgrad_cont
  have hV_shift0 : V_shift 0 = 0 := by simp [V_shift, hVz]
  have hbounds_shift : ∀ w : E, k₁ * ‖w‖ ^ 2 ≤ V_shift w ∧ V_shift w ≤ k₂ * ‖w‖ ^ 2 := fun w ↦ by
    simpa [V_shift] using hbounds (zStar + w)
  have hdec_shift : ∀ w : E, inner ℝ (gradV_shift w) (F_shift w) ≤ -k₃ * ‖w‖ ^ 2 := fun w ↦ by
    simpa [gradV_shift, F_shift] using hdec (zStar + w)
  have hlyap_shift : IsQuadraticLyapunov F_shift V_shift k₁ k₂ k₃ := by
    refine ⟨hV_shift_cd, hk₁, hk₂, hk₃, hV_shift0, hbounds_shift, fun w ↦ ?_⟩
    rw [(hV_shift_grad.2.1 w).fderiv, innerSL_apply_apply]
    exact hdec_shift w
  have hlow : HasLowerGrowthBound F_shift (k₃ / L_V') 1 :=
    grad_lower_of_lipschitzGrad_lyapunov hk₁ hk₃ hL_V' hV_shift_grad hbounds_shift hdec_shift
  obtain ⟨hstab, Tbar, hTbar_nn, _, htraj_shift, _⟩ :=
    theorem_fxd_unsimplified hlyap_shift hF_shift0 hL hLip (div_pos hk₃ hL_V') zero_lt_one hlow
      hη₁ hη₂ hlam₁₀ hlam₁₁ hlam₂
  have heu := lemma_exst_uni_fxd (isGloballyExpStable_of_quadraticLyapunov hlyap_shift)
    hL hLip hη₁ hη₂ hlam₁₁ hlam₂
  have hfield_rel : ∀ w : E,
      normalizedField σ_shift F_shift w = normalizedField σ_fxd F (zStar + w) := fun _ ↦ rfl
  have hsol_iff : ∀ (z₀ : E) (z : ℝ → E),
      ODE.IsGlobalForwardODESol (normalizedField σ_fxd F) Set.univ z₀ z ↔
      ODE.IsGlobalForwardODESol (normalizedField σ_shift F_shift) Set.univ (z₀ - zStar)
        (fun t ↦ z t - zStar) := fun z₀ z ↦ by
    constructor
    · intro hz
      refine ⟨by dsimp only; rw [hz.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      have hd := (hz.2.2 t ht).sub_const zStar
      have heq_f : normalizedField σ_shift F_shift (z t - zStar) =
          normalizedField σ_fxd F (z t) := by
        rw [hfield_rel, add_sub_cancel]
      rwa [heq_f]
    · intro hw
      refine ⟨by have h0 := hw.apply_zero; simpa [add_sub_cancel] using sub_eq_iff_eq_add'.mp h0,
        fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
      have hd := (hw.2.2 t ht).const_add zStar
      have heq_f : normalizedField σ_shift F_shift (z t - zStar) =
          normalizedField σ_fxd F (z t) := by
        rw [hfield_rel, add_sub_cancel]
      rw [heq_f] at hd
      simpa [add_sub_cancel] using hd
  refine ⟨hstab, fun z₀ ↦ ⟨?_, ?_⟩, ⟨Tbar, hTbar_nn, fun z hz t ht ↦ ?_⟩⟩
  · obtain ⟨w, hw⟩ := (heu (z₀ - zStar)).1
    refine ⟨fun t ↦ zStar + w t, (hsol_iff z₀ (fun t ↦ zStar + w t)).mpr ?_⟩
    simpa [add_sub_cancel_left] using hw
  · intro z₁ z₂ hz₁ hz₂ t ht
    have h1 := (hsol_iff z₀ z₁).mp hz₁
    have h2 := (hsol_iff z₀ z₂).mp hz₂
    have heq := (heu (z₀ - zStar)).2 (fun s ↦ z₁ s - zStar) (fun s ↦ z₂ s - zStar) h1 h2 t ht
    exact sub_left_inj.mp heq
  · have hw := (hsol_iff (z 0) z).mp hz
    have hw' : ODE.IsGlobalForwardODESol (normalizedField σ_shift F_shift) Set.univ
        ((fun s ↦ z s - zStar) 0) (fun s ↦ z s - zStar) := by
      simpa [hw.apply_zero] using hw
    have hw0 := (htraj_shift (fun s ↦ z s - zStar) hw').1 t ht
    exact sub_eq_zero.mp hw0

end Helpers

/-! ### 2. Composite Optimization and Proximal Augmented Lagrangian Flow (Corollary 1) -/

section CompositeOptimization

/-- **Corollary 1**: for $\mu_f$-strongly convex $f : \mathbb{R}^n \to
\mathbb{R}$ with $L_f$-Lipschitz gradient, proper lower semicontinuous convex
$g : \mathbb{R}^d \to \overline{\mathbb{R}}$, penalty $\mu > 0$, and full-row-rank (surjective)
$T : \mathbb{R}^n \to_L \mathbb{R}^d$, the proximal augmented Lagrangian `(19)` has a unique
saddle point $z^\star = (x^\star, y^\star)$, and $z^\star$ is a globally fixed-time stable
equilibrium of the scaled primal–dual gradient flow $\dot{z} = \sigma_{\mathrm{fxd}}(z)
F_{\mathrm{PAL}}(z)$ with scaling factor `(13)`. -/
theorem cor_pal_fxd {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ_f L_f : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    {g : EuclideanSpace ℝ (Fin d) → EReal} (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hT : Function.Surjective T)
    {μ : ℝ≥0} (hμ : 0 < μ)
    {η₁ η₂ lam₁ lam₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    let F_PAL := Optimization.proxAugLagField gradf g T μ
    let σ_fxd := fxdScaling F_PAL η₁ η₂ lam₁ lam₂
    ∃! zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      (F_PAL zStar = 0 ∧
        zStar.snd ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) g (T zStar.fst) ∧
        gradf zStar.fst + T.adjoint zStar.snd = 0) ∧
      IsGloballyFixedTimeStable
        (normalizedField (fxdScaling (fun w ↦ F_PAL (zStar + w)) η₁ η₂ lam₁ lam₂)
          (fun w ↦ F_PAL (zStar + w))) ∧
      (∀ z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
        (∃ z : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_PAL) Set.univ z₀ z) ∧
        (∀ z₁ z₂ : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_PAL) Set.univ z₀ z₁ →
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_PAL) Set.univ z₀ z₂ →
          ∀ t ≥ (0 : ℝ), z₁ t = z₂ t)) ∧
      (∃ Tbar ≥ (0 : ℝ), ∀ z : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
        ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_PAL) Set.univ (z 0) z →
        ∀ t ≥ Tbar, z t = zStar) := by
  dsimp only
  obtain ⟨σ_min, hσ_pos, hT_lb⟩ := exists_adjoint_lowerBound_of_surjective T hT
  obtain ⟨zStar, hzStar_prop, hzStar_uniq⟩ :=
    Optimization.existsUnique_proxAugLag_equilibrium hμf hf_sc hf_lip hg_prop hg_conv hg_lsc
      hμ hσ_pos hT_lb
  obtain ⟨V, gradV, L_V, k₁, k₂, k₃, hV_grad, hk₁, hk₂, hk₃, hVz, hbounds, hdec⟩ :=
    Optimization.proxAugLagField_quadraticLyapunov hμf hf_sc hf_lip hg_prop hg_conv hg_lsc
      hμ hσ_pos hT_lb hzStar_prop.1
  obtain ⟨hstab, heu, hTbar⟩ := fixedTime_around_equilibrium
    (Optimization.lipschitzWith_proxAugLagField hf_lip hg_prop hg_conv hg_lsc T hμ)
    hzStar_prop.1 hV_grad hk₁ hk₂ hk₃ hVz hbounds hdec hη₁ hη₂ hlam₁₀ hlam₁₁ hlam₂
  exact ⟨zStar, ⟨hzStar_prop, hstab, heu, hTbar⟩, fun w hw ↦ hzStar_uniq w hw.1⟩

end CompositeOptimization

/-! ### 3. Linearly Constrained Problems and Generalized Lagrangian Flow (Corollary 2 & Remark 5) -/

section LinearlyConstrainedOptimization

/-- **Corollary 2**: for $\mu_f$-strongly convex $f : \mathbb{R}^n \to
\mathbb{R}$ with $L_f$-Lipschitz gradient, penalty $\mu > 0$, and full-row-rank (surjective)
$A : \mathbb{R}^n \to_L \mathbb{R}^d$, the generalized augmented Lagrangian `(22)` has a unique
saddle point $z^\star$, and $z^\star$ is a globally fixed-time stable equilibrium of the scaled
primal–dual gradient flow $\dot{z} = \sigma_{\mathrm{fxd}}(z) F_{\mathrm{GL}}(z)$ with scaling
factor `(13)`. -/
theorem cor_gen_lag_fxd {n d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ_f L_f : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    (hA : Function.Surjective A)
    {μ : ℝ} (hμ : 0 < μ)
    {η₁ η₂ lam₁ lam₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    let F_GL := Optimization.genAugLagField gradf A b μ (fun _ ↦ true)
    let σ_fxd := fxdScaling F_GL η₁ η₂ lam₁ lam₂
    ∃! zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
      F_GL zStar = 0 ∧
      IsGloballyFixedTimeStable
        (normalizedField (fxdScaling (fun w ↦ F_GL (zStar + w)) η₁ η₂ lam₁ lam₂)
          (fun w ↦ F_GL (zStar + w))) ∧
      (∀ z₀ : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
        (∃ z : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_GL) Set.univ z₀ z) ∧
        (∀ z₁ z₂ : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_GL) Set.univ z₀ z₁ →
          ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_GL) Set.univ z₀ z₂ →
          ∀ t ≥ (0 : ℝ), z₁ t = z₂ t)) ∧
      (∃ Tbar ≥ (0 : ℝ), ∀ z : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)),
        ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_GL) Set.univ (z 0) z →
        ∀ t ≥ Tbar, z t = zStar) := by
  dsimp only
  obtain ⟨σ_min, hσ_pos, hA_lb⟩ := exists_adjoint_lowerBound_of_surjective A hA
  obtain ⟨zStar, hzStar_eq, hzStar_uniq⟩ :=
    Optimization.existsUnique_genAugLag_equilibrium hμf hf_sc hf_lip A b hμ hσ_pos
      (fun _ ↦ true) hA_lb
  obtain ⟨V, gradV, L_V, k₁, k₂, k₃, hV_grad, hk₁, hk₂, hk₃, hVz, hbounds, hdec⟩ :=
    Optimization.genAugLagField_quadraticLyapunov hμf hf_sc hf_lip A b hμ hσ_pos
      (fun _ ↦ true) hA_lb hzStar_eq
  obtain ⟨hstab, heu, hTbar⟩ := fixedTime_around_equilibrium
    (Optimization.lipschitzWith_genAugLagField hf_lip A b hμ (fun _ ↦ true))
    hzStar_eq hV_grad hk₁ hk₂ hk₃ hVz hbounds hdec hη₁ hη₂ hlam₁₀ hlam₁₁ hlam₂
  exact ⟨zStar, ⟨hzStar_eq, hstab, heu, hTbar⟩, fun w hw ↦ hzStar_uniq w hw.1⟩

/-- **Remark 5** (Section 4.2, mixed inequality and equality constraints): when both linear
inequality constraints $Ax - b \le 0$ and equality constraints $Cx - d = 0$ are present and the
stacked operator $M = [A^T\; C^T]^T$ has full row rank (is surjective), the generalized augmented
Lagrangian flow with inequality mask on the $A$-block and equality mask on the $C$-block has a
unique equilibrium $z^\star$ and is globally fixed-time stable under $\sigma_{\mathrm{fxd}}$. -/
theorem remark_eq_ineq_constraints {n d₁ d₂ : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ_f L_f : ℝ}
    (hμf : 0 < μ_f) (hf_sc : StrongConvexOn Set.univ μ_f f)
    (hf_lip : TauCeti.HasLipschitzGrad L_f f gradf)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d₁))
    (b : EuclideanSpace ℝ (Fin d₁))
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (d : EuclideanSpace ℝ (Fin d₂))
    (hAC : Function.Surjective fun x : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.toLp 2 (Fin.addCases (fun i ↦ A x i) (fun j ↦ C x j)) :
        EuclideanSpace ℝ (Fin (d₁ + d₂))))
    {μ : ℝ} (hμ : 0 < μ)
    {η₁ η₂ lam₁ lam₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1) (hlam₂ : 0 < lam₂) :
    let M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ A x i) (fun j ↦ C x j))
          map_add' := fun x y ↦ by
            ext k
            refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [map_add]
          map_smul' := fun r x ↦ by
            ext k
            refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [map_smul] }
    let r : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
      WithLp.toLp 2 (Fin.addCases (fun i ↦ b i) (fun j ↦ d j))
    let isIneq : Fin (d₁ + d₂) → Bool := Fin.addCases (fun _ ↦ true) (fun _ ↦ false)
    let F_GL := Optimization.genAugLagField gradf M r μ isIneq
    let σ_fxd := fxdScaling F_GL η₁ η₂ lam₁ lam₂
    ∃! zStar : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (d₁ + d₂))),
      F_GL zStar = 0 ∧
      IsGloballyFixedTimeStable
        (normalizedField (fxdScaling (fun w ↦ F_GL (zStar + w)) η₁ η₂ lam₁ lam₂)
          (fun w ↦ F_GL (zStar + w))) ∧
      (∃ Tbar ≥ (0 : ℝ), ∀ z : ℝ →
        WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (d₁ + d₂))),
        ODE.IsGlobalForwardODESol (normalizedField σ_fxd F_GL) Set.univ (z 0) z →
        ∀ t ≥ Tbar, z t = zStar) := by
  dsimp only
  let M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ A x i) (fun j ↦ C x j))
        map_add' := fun x y ↦ by
          ext k
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [map_add]
        map_smul' := fun r x ↦ by
          ext k
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [map_smul] }
  let r : EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    WithLp.toLp 2 (Fin.addCases (fun i ↦ b i) (fun j ↦ d j))
  let isIneq : Fin (d₁ + d₂) → Bool := Fin.addCases (fun _ ↦ true) (fun _ ↦ false)
  have hM_surj : Function.Surjective M := hAC
  obtain ⟨σ_min, hσ_pos, hM_lb⟩ := exists_adjoint_lowerBound_of_surjective M hM_surj
  obtain ⟨zStar, hzStar_eq, hzStar_uniq⟩ :=
    Optimization.existsUnique_genAugLag_equilibrium hμf hf_sc hf_lip M r hμ hσ_pos isIneq hM_lb
  obtain ⟨V, gradV, L_V, k₁, k₂, k₃, hV_grad, hk₁, hk₂, hk₃, hVz, hbounds, hdec⟩ :=
    Optimization.genAugLagField_quadraticLyapunov hμf hf_sc hf_lip M r hμ hσ_pos isIneq
      hM_lb hzStar_eq
  obtain ⟨hstab, _, hTbar⟩ := fixedTime_around_equilibrium
    (Optimization.lipschitzWith_genAugLagField hf_lip M r hμ isIneq)
    hzStar_eq hV_grad hk₁ hk₂ hk₃ hVz hbounds hdec hη₁ hη₂ hlam₁₀ hlam₁₁ hlam₂
  exact ⟨zStar, ⟨hzStar_eq, hstab, hTbar⟩, fun w hw ↦ hzStar_uniq w hw.1⟩

/-- **Positive orthant invariance of dual variables** (Section 4.2): for linear
inequality constraints $Ax - b \le 0$, if the initial dual vector satisfies $y_i(0) \ge 0$ for all
$i \in \{1, \dots, d\}$, then along any global forward trajectory $z(t) = (x(t), y(t))$ of the
fixed-time scaled generalized augmented Lagrangian flow $\dot{z} = \sigma_{\mathrm{fxd}}(z)
F_{\mathrm{GL}}(z)$, the dual variables remain nonnegative ($y_i(t) \ge 0$) for all $t \ge 0$. -/
theorem genLag_dual_orthant_invariant {n d : ℕ}
    {gradf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ)
    {η₁ η₂ lam₁ lam₂ : ℝ}
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hlam₁₀ : 0 < lam₁) (hlam₁₁ : lam₁ < 1)
    {z : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d))}
    (hz : ODE.IsGlobalForwardODESol
      (normalizedField
        (fxdScaling (Optimization.genAugLagField gradf A b μ (fun _ ↦ true)) η₁ η₂ lam₁ lam₂)
        (Optimization.genAugLagField gradf A b μ (fun _ ↦ true)))
      Set.univ (z 0) z)
    (hy₀ : ∀ i : Fin d, 0 ≤ (z 0).snd i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    0 ≤ (z t).snd i := by
  let F_GL := Optimization.genAugLagField gradf A b μ (fun _ ↦ true)
  let σ_fxd := fxdScaling F_GL η₁ η₂ lam₁ lam₂
  by_contra hneg
  push Not at hneg
  let coord : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin d)))
  have hcoord_cont : ContinuousOn (fun s ↦ (z s).snd i) (Icc 0 t) :=
    coord.continuous.comp_continuousOn (hz.continuousOn.mono Icc_subset_Ici_self)
  let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ (z s).snd i}
  have hS_closed : IsClosed S :=
    hcoord_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_comp : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed fun _ hs ↦ hs.1
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hy₀ i⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_comp.sSup_mem hS_ne
  have hs₀_ne_t : s₀ ≠ t := by
    intro h_eq
    have : 0 ≤ (z t).snd i := h_eq ▸ hs₀_mem.2
    linarith
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 hs₀_ne_t
  have hIoc_neg : ∀ s ∈ Ioc s₀ t, (z s).snd i < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩
    have hle : s ≤ s₀ := le_csSup hS_comp.bddAbove hs_mem
    linarith [hs.1]
  have hIcc_nonpos : ∀ s ∈ Icc s₀ t, (z s).snd i ≤ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · let u : ℕ → ℝ := fun k ↦ s₀ + (t - s₀) / ((k : ℝ) + 2)
      have hu_mem : ∀ k : ℕ, u k ∈ Ioc s₀ t := fun k ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h1 : 0 < (t - s₀) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr hs₀_lt) hk_pos
        have h2 : (t - s₀) / ((k : ℝ) + 2) ≤ t - s₀ :=
          div_le_self (sub_nonneg.mpr hs₀_lt.le) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
      have hu_tendsto : Tendsto u atTop (𝓝 s₀) := by
        have h0 : Tendsto (fun k : ℕ ↦ (t - s₀) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [u] using tendsto_const_nhds.add h0
      have hcomp_tendsto : Tendsto (fun k : ℕ ↦ (z (u k)).snd i) atTop (𝓝 ((z s₀).snd i)) :=
        (hcoord_cont s₀ ⟨hs₀_mem.1.1, hs₀_mem.1.2⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
            (Filter.Eventually.of_forall fun k ↦
              ⟨hs₀_mem.1.1.trans (hu_mem k).1.le, (hu_mem k).2⟩))
      exact le_of_tendsto' hcomp_tendsto fun k ↦ (hIoc_neg (u k) (hu_mem k)).le
    · exact (hIoc_neg s ⟨hgt, hs.2⟩).le
  have hV_deriv : ∀ s ∈ Ico s₀ t,
      HasDerivWithinAt (fun r ↦ -(z r).snd i)
        (-coord (normalizedField σ_fxd F_GL (z s))) (Ici s) s := by
    intro s hs
    have hs_nn : 0 ≤ s := hs₀_mem.1.1.trans hs.1
    have hd := ((coord.hasFDerivAt.comp_hasDerivWithinAt s (hz.2.2 s hs_nn)).mono
      (Ici_subset_Ici.mpr hs_nn)).neg
    exact hd
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -(z s).snd i)
    (V' := fun s ↦ -coord (normalizedField σ_fxd F_GL (z s)))
    (a := s₀) (b := t) (lam := 0)
    (hcoord_cont.neg.mono (Icc_subset_Icc_left hs₀_mem.1.1))
    hV_deriv
    (fun s hs ↦ by
      simp only [zero_mul, neg_zero]
      rw [neg_nonpos]
      by_cases hFs : F_GL (z s) = 0
      · simp only [normalizedField_apply, hFs, smul_zero, map_zero, le_refl]
      · have hnonpos : (z s).snd i ≤ 0 := hIcc_nonpos s ⟨hs.1, hs.2.le⟩
        have hσ_nn : 0 ≤ σ_fxd (z s) := fxdScaling_nonneg F_GL hη₁.le hη₂.le lam₁ lam₂ (z s)
        have hval : coord (normalizedField σ_fxd F_GL (z s)) =
            σ_fxd (z s) * (μ⁻¹ * (max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0 -
              (z s).snd i)) := by
          rw [normalizedField_apply, map_smul, smul_eq_mul]
          congr 1
        rw [hval]
        have hmax_nn : 0 ≤ max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0 := le_max_right _ _
        have hdiff_nn : 0 ≤ max (μ * ((A (z s).fst - b) i) + (z s).snd i) 0 - (z s).snd i :=
          sub_nonneg.mpr (hnonpos.trans hmax_nn)
        exact mul_nonneg hσ_nn (mul_nonneg (inv_nonneg.mpr hμ.le) hdiff_nn))
    ⟨hs₀_lt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hcomp
  linarith [hs₀_mem.2]

end LinearlyConstrainedOptimization

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

private lemma strongConvexOn_half_norm_sq_e2 :
    StrongConvexOn Set.univ (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 : ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right]
    simp; ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  dsimp only
  simp only [smul_eq_mul]
  rw [h1, h2]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  linarith

/-- Non-degenerate (`EuclideanSpace ℝ (Fin 2)`) joint-hypothesis witness for `cor_pal_fxd`,
`cor_gen_lag_fxd`, `remark_eq_ineq_constraints`, and `genLag_dual_orthant_invariant`. -/
theorem optimizationFlows_fin2_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let E1 := EuclideanSpace ℝ (Fin 1)
    let proj0 : E2 →L[ℝ] E1 := LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0)
        map_add' := fun _ _ ↦ by ext i; rfl
        map_smul' := fun _ _ ↦ by ext i; rfl }
    let F_PAL := Optimization.proxAugLagField (id : E2 → E2) (fun _ : E1 ↦ (0 : EReal)) proj0 1
    let F_GL := Optimization.genAugLagField (id : E2 → E2) proj0 0 1 (fun _ ↦ true)
    (∃ zStar, F_PAL zStar = 0 ∧ IsGloballyFixedTimeStable
      (normalizedField (fxdScaling (fun w ↦ F_PAL (zStar + w)) 1 1 (1 / 2) 2)
        (fun w ↦ F_PAL (zStar + w)))) ∧
    (∃ zStar, F_GL zStar = 0 ∧ IsGloballyFixedTimeStable
      (normalizedField (fxdScaling (fun w ↦ F_GL (zStar + w)) 1 1 (1 / 2) 2)
        (fun w ↦ F_GL (zStar + w)))) := by
  dsimp only
  let E2 := EuclideanSpace ℝ (Fin 2)
  let E1 := EuclideanSpace ℝ (Fin 1)
  let proj0 : E2 →L[ℝ] E1 := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 0)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  let proj1 : E2 →L[ℝ] E1 := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ ↦ x 1)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
  have hT : Function.Surjective proj0 := fun y ↦
    ⟨EuclideanSpace.single 0 (y 0), by ext i; fin_cases i; simp [proj0]⟩
  have hAC : Function.Surjective (fun x : E2 ↦
      (WithLp.toLp 2 (Fin.addCases (fun i ↦ proj0 x i) (fun j ↦ proj1 x j)) :
        EuclideanSpace ℝ (Fin (1 + 1)))) := fun y ↦ by
    refine ⟨WithLp.toLp 2 ![y 0, y 1], ?_⟩
    ext k; fin_cases k <;> simp [proj0, proj1, Fin.addCases]
  have hpal := cor_pal_fxd zero_lt_one strongConvexOn_half_norm_sq_e2
    TauCeti.hasLipschitzGrad_half_norm_sq (TauCeti.isProper_coe _)
    (fun p hp q hq a b ha hb _ ↦ by
      change (0 : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
      exact EReal.coe_nonneg.mpr
        (by nlinarith [EReal.coe_nonneg.mp hp, EReal.coe_nonneg.mp hq]))
    continuous_const.lowerSemicontinuous proj0 hT (μ := 1) zero_lt_one
    (lam₁ := 1 / 2) (lam₂ := 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hgl := cor_gen_lag_fxd zero_lt_one strongConvexOn_half_norm_sq_e2
    TauCeti.hasLipschitzGrad_half_norm_sq proj0 0 hT (μ := 1) zero_lt_one
    (lam₁ := 1 / 2) (lam₂ := 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hrem := remark_eq_ineq_constraints zero_lt_one strongConvexOn_half_norm_sq_e2
    TauCeti.hasLipschitzGrad_half_norm_sq proj0 0 proj1 0 hAC (μ := 1) zero_lt_one
    (lam₁ := 1 / 2) (lam₂ := 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨zP, hzP, _⟩ := hpal
  obtain ⟨zG, hzG, _⟩ := hgl
  obtain ⟨zR, hzR, _⟩ := hrem
  obtain ⟨z_traj, hz_traj⟩ := (hzG.2.2.1 0).1
  have hz_traj0 : ODE.IsGlobalForwardODESol
      (normalizedField (fxdScaling (Optimization.genAugLagField (id : E2 → E2) proj0 0 1
        (fun _ ↦ true)) 1 1 (1 / 2) 2)
        (Optimization.genAugLagField (id : E2 → E2) proj0 0 1 (fun _ ↦ true)))
      Set.univ (z_traj 0) z_traj := by simpa [hz_traj.apply_zero] using hz_traj
  have _horth := genLag_dual_orthant_invariant proj0 0 zero_lt_one zero_lt_one zero_lt_one
    (lam₁ := 1 / 2) (lam₂ := 2) (by norm_num) (by norm_num) hz_traj0
    (fun i ↦ by rw [hz_traj.apply_zero]; simp) zero_le_one 0
  have _ := hzR.1
  exact ⟨⟨zP, hzP.1.1, hzP.2.1⟩, ⟨zG, hzG.1, hzG.2.1⟩⟩

/-- Non-vacuity witness showing a global ODE trajectory exists for
`theorem_fxd_counterexample_small_k2`. -/
theorem theorem_fxd_counterexample_small_k2_nonvacuous :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let F : E1 → E1 := fun x ↦ -x
    ∃ x : ℝ → E1, ODE.IsGlobalForwardODESol
      (normalizedField (fxdScaling F 1 1 (1 / 2) 2) F) Set.univ (x 0) x ∧
      ‖x 0‖ = 1 ∧ x (9 / 20000) ≠ 0 := by
  have hce := theorem_fxd_counterexample_small_k2
  dsimp only at hce
  obtain ⟨x, hx⟩ := (lemma_exst_uni_fxd (isGloballyExpStable_of_quadraticLyapunov hce.1) zero_lt_one
    hce.2.2.1 zero_lt_one zero_lt_one (lam₁ := 1 / 2) (lam₂ := 2) (by norm_num) (by norm_num)
    (EuclideanSpace.single 0 (1 : ℝ))).1
  have hx0 : ‖x 0‖ = 1 := by rw [hx.apply_zero]; simp [PiLp.norm_single]
  have hx' : ODE.IsGlobalForwardODESol (normalizedField (fxdScaling
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x) 1 1 (1 / 2) 2)
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ -x)) Set.univ (x 0) x := by
    simpa [hx.apply_zero] using hx
  exact ⟨x, hx', hx0, hce.2.2.2.2.1 ▸ hce.2.2.2.2.2 x hx' hx0⟩

end Witnesses

end Papers.arxiv_2409_11713
