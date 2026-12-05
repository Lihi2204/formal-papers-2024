module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07562.SamplePathAndDesign

/-!
# Conservative GP Prior Space, Worst-Case Error, and Deterministic UQ Bounds

This module formalizes the RKHS structure of the numerical analysis-informed prior in the objective
($k_0^2 \to \infty$) limit, the normalized-error multiplication linear isometry equivalence,
worst-case extrapolation error realization and GRE weight optimality, the RKHS seminorm identity for
$\sigma_n^2[f]$, and the deterministic relative-error uncertainty quantification bound from Sections
2.3, 2.6 and Appendices B.4 and B.8 of Oates, Karvonen, Teckentrup, Strocchi, and Niederer,
*Probabilistic Richardson Extrapolation* (`arXiv:2401.07562v1`), proved under standard Lean axioms.

## Source correspondence & main declarations

* **Section 2.3**: `kerFun_eq_zero_of_scaledErrorKernel_zero`,
  `apply_eq_zero_of_scaledErrorKernel_zero`, `scaledErrorSubspaceKolmogorovEquiv`,
  `scaledErrorKolmogorovEquiv`, `scaledErrorKolmogorovEquiv_apply`, `naInformedSpace`,
  `naInformedSeminorm`, `naInformedSeminorm_const_add`, `naInformedSeminorm_scaledError`.
* **Appendix B.4 (Proposition 18)**:
  `greWorstCaseError`, `greWorstCaseError_sq`, `greWorstCaseError_eq_sqrt`, `greWeights`,
  `dotProduct_ones_greWeights`, `sum_greWeights_mul_eq_grePosteriorMean`,
  `greWorstCaseError_greWeights_sq`, `greWorstCaseError_greWeights_le`,
  `abs_sub_grePosteriorMean_zero_le_cov`, `abs_sub_grePosteriorMean_zero_le_quadForm`.
* **Section 2.6 & Appendix B.8 (Propositions 19–20)**:
  `grePosteriorMean_sub_zero_eq_kernelInterpolant`, `greSigmaSq_eq_norm_kernelInterpolant_sq`,
  `greSigmaSq_eq_naInformedSeminorm_sq`, `greSigmaSq_const_add_le_norm_sq`,
  `grePosteriorCov_zero_pos`, `abs_sub_grePosteriorMean_div_sqrt_cov_le`.
-/

public section

open Set Filter Function Matrix ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Matrix Real Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2401_07562

/-! ### 1. Conservative GP Prior Space, Seminorm, and Normalized-Error Isometry -/
section PriorSpaceAndIsometry
section AbstractScaledRKHS
variable {α : Type*} (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
  [CompleteSpace Hb] [RKHS ℝ Hb α ℝ] {b : α → ℝ} {ke : α → α → ℝ}
/-- At any root $b(z_0) = 0$, `RKHS.kerFun Hb z₀ 1` of `scaledErrorKernel b ke` vanishes. -/
theorem kerFun_eq_zero_of_scaledErrorKernel_zero
    (hker : ∀ x y, RKHS.kernel Hb x y 1 = scaledErrorKernel b ke x y) {z₀ : α} (hb₀ : b z₀ = 0) :
    RKHS.kerFun Hb z₀ 1 = 0 := by
  have hsq : ‖RKHS.kerFun Hb z₀ 1‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← RKHS.kernel_inner Hb z₀ z₀ 1 1]; simp [hker z₀ z₀, hb₀]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
/-- Every $g$ in an RKHS with scalar kernel `scaledErrorKernel b ke` vanishes at roots of $b$. -/
theorem apply_eq_zero_of_scaledErrorKernel_zero
    (hker : ∀ x y, RKHS.kernel Hb x y 1 = scaledErrorKernel b ke x y) {z₀ : α} (hb₀ : b z₀ = 0)
    (g : Hb) : g z₀ = 0 := by
  have hinner : ⟪RKHS.kerFun Hb z₀ 1, g⟫_ℝ = g z₀ := by simp
  rw [← hinner, kerFun_eq_zero_of_scaledErrorKernel_zero Hb hker hb₀, inner_zero_left]
end AbstractScaledRKHS

section SubspaceIsometry
variable {α : Type*}
private lemma inner_subspaceScaledFeature {b : α → ℝ} {ke : α → α → ℝ} (hke : Matrix.PosSemidef ke)
    (u v : {x : α // b x ≠ 0}) :
    let hkbSub := (posSemidef_scaledErrorKernel b hke).submatrix
      (Subtype.val : {x : α // b x ≠ 0} → α)
    ⟪(b u.1)⁻¹ • hkbSub.kolmogorovFeature u, (b v.1)⁻¹ • hkbSub.kolmogorovFeature v⟫_ℝ =
      ke u.1 v.1 := by
  intro hkbSub; rw [real_inner_smul_left, real_inner_smul_right, hkbSub.inner_kolmogorovFeature]
  change (b u.1)⁻¹ * ((b v.1)⁻¹ * (b u.1 * b v.1 * ke u.1 v.1)) = ke u.1 v.1; field_simp [u.2, v.2]
private lemma dense_subspaceScaledFeature {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) :
    let hkbSub := (posSemidef_scaledErrorKernel b hke).submatrix
      (Subtype.val : {x : α // b x ≠ 0} → α)
    (Submodule.span ℝ (Set.range fun u : {x : α // b x ≠ 0} ↦
      (b u.1)⁻¹ • hkbSub.kolmogorovFeature u)).topologicalClosure = ⊤ := by
  intro hkbSub
  let S := Submodule.span ℝ
    (Set.range fun u : {x : α // b x ≠ 0} ↦ (b u.1)⁻¹ • hkbSub.kolmogorovFeature u)
  have hle : Submodule.span ℝ (Set.range hkbSub.kolmogorovFeature) ≤ S := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨u, rfl⟩
    have hu : hkbSub.kolmogorovFeature u = b u.1 • ((b u.1)⁻¹ • hkbSub.kolmogorovFeature u) := by
      rw [smul_smul, mul_inv_cancel₀ u.2, one_smul]
    rw [hu]; exact S.smul_mem (b u.1) (Submodule.subset_span ⟨u, rfl⟩)
  exact top_unique (hkbSub.kolmogorovFeature_dense ▸ Submodule.topologicalClosure_mono hle)
/-- **Normalized-error multiplication linear isometry equivalence on $\{x \mid b(x) \ne 0\}$**. -/
noncomputable def scaledErrorSubspaceKolmogorovEquiv {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) :
    (hke.submatrix (Subtype.val : {x : α // b x ≠ 0} → α)).KolmogorovSpace ≃ₗᵢ[ℝ]
      ((posSemidef_scaledErrorKernel b hke).submatrix
        (Subtype.val : {x : α // b x ≠ 0} → α)).KolmogorovSpace :=
  let hkbSub := (posSemidef_scaledErrorKernel b hke).submatrix
    (Subtype.val : {x : α // b x ≠ 0} → α)
  (hke.submatrix (Subtype.val : {x : α // b x ≠ 0} → α)).kolmogorovEquiv
    (fun u ↦ (b u.1)⁻¹ • hkbSub.kolmogorovFeature u)
    (inner_subspaceScaledFeature hke) (dense_subspaceScaledFeature hke)
/-- Pointwise multiplication action of `scaledErrorSubspaceKolmogorovEquiv` on $\{b \ne 0\}$. -/
theorem scaledErrorSubspaceKolmogorovEquiv_apply {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke)
    (e : (hke.submatrix (Subtype.val : {x : α // b x ≠ 0} → α)).KolmogorovSpace)
    (u : {x : α // b x ≠ 0}) :
    let hkeSub := hke.submatrix (Subtype.val : {x : α // b x ≠ 0} → α)
    let hkbSub := (posSemidef_scaledErrorKernel b hke).submatrix
      (Subtype.val : {x : α // b x ≠ 0} → α)
    let : RKHS ℝ hkeSub.KolmogorovSpace {x : α // b x ≠ 0} ℝ := hkeSub.rkhs
    let : RKHS ℝ hkbSub.KolmogorovSpace {x : α // b x ≠ 0} ℝ := hkbSub.rkhs
    scaledErrorSubspaceKolmogorovEquiv hke e u = b u.1 * e u := by
  intro hkeSub hkbSub _ _
  have hka := hkeSub.kolmogorovEquiv_apply (fun v ↦ (b v.1)⁻¹ • hkbSub.kolmogorovFeature v)
    (inner_subspaceScaledFeature hke) (dense_subspaceScaledFeature hke) u
  have hfeat : hkbSub.kolmogorovFeature u =
      b u.1 • scaledErrorSubspaceKolmogorovEquiv hke (hkeSub.kolmogorovFeature u) := by
    change hkbSub.kolmogorovFeature u =
      b u.1 • hkeSub.kolmogorovEquiv _ _ _ (hkeSub.kolmogorovFeature u)
    rw [hka, smul_smul, mul_inv_cancel₀ u.2, one_smul]
  rw [hkbSub.rkhs_apply, hfeat, real_inner_smul_left, LinearIsometryEquiv.inner_map_map,
    hkeSub.rkhs_apply]
/-- Pointwise division action of `(scaledErrorSubspaceKolmogorovEquiv hke).symm` on $\{b \ne 0\}$.
-/
theorem scaledErrorSubspaceKolmogorovEquiv_symm_apply {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke)
    (g : ((posSemidef_scaledErrorKernel b hke).submatrix
      (Subtype.val : {x : α // b x ≠ 0} → α)).KolmogorovSpace) (u : {x : α // b x ≠ 0}) :
    let hkeSub := hke.submatrix (Subtype.val : {x : α // b x ≠ 0} → α)
    let hkbSub := (posSemidef_scaledErrorKernel b hke).submatrix
      (Subtype.val : {x : α // b x ≠ 0} → α)
    let : RKHS ℝ hkeSub.KolmogorovSpace {x : α // b x ≠ 0} ℝ := hkeSub.rkhs
    let : RKHS ℝ hkbSub.KolmogorovSpace {x : α // b x ≠ 0} ℝ := hkbSub.rkhs
    (scaledErrorSubspaceKolmogorovEquiv hke).symm g u = g u / b u.1 := by
  intro _ _ _ _
  have happ := scaledErrorSubspaceKolmogorovEquiv_apply hke
    ((scaledErrorSubspaceKolmogorovEquiv hke).symm g) u
  rw [LinearIsometryEquiv.apply_symm_apply] at happ
  exact (eq_div_iff u.2).mpr (by linarith)
private lemma inner_globalScaledFeature {b : α → ℝ} {ke : α → α → ℝ} (hke : Matrix.PosSemidef ke)
    (u v : {x : α // b x ≠ 0}) :
    let hkb := posSemidef_scaledErrorKernel b hke
    ⟪(b u.1)⁻¹ • hkb.kolmogorovFeature u.1, (b v.1)⁻¹ • hkb.kolmogorovFeature v.1⟫_ℝ =
      ke u.1 v.1 := by
  intro hkb; rw [real_inner_smul_left, real_inner_smul_right, hkb.inner_kolmogorovFeature]
  change (b u.1)⁻¹ * ((b v.1)⁻¹ * (b u.1 * b v.1 * ke u.1 v.1)) = ke u.1 v.1; field_simp [u.2, v.2]
private lemma dense_globalScaledFeature {b : α → ℝ} {ke : α → α → ℝ} (hke : Matrix.PosSemidef ke) :
    let hkb := posSemidef_scaledErrorKernel b hke
    (Submodule.span ℝ (Set.range fun u : {x : α // b x ≠ 0} ↦
      (b u.1)⁻¹ • hkb.kolmogorovFeature u.1)).topologicalClosure = ⊤ := by
  intro hkb
  let S := Submodule.span ℝ
    (Set.range fun u : {x : α // b x ≠ 0} ↦ (b u.1)⁻¹ • hkb.kolmogorovFeature u.1)
  have hle : Submodule.span ℝ (Set.range hkb.kolmogorovFeature) ≤ S := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨x, rfl⟩
    by_cases hx : b x = 0
    · have h0 : hkb.kolmogorovFeature x = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hkb.norm_kolmogorovFeature_sq]; simp [hx]))
      rw [h0]; exact S.zero_mem
    · have heq : hkb.kolmogorovFeature x = b x • ((b x)⁻¹ • hkb.kolmogorovFeature x) := by
        rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
      rw [heq]; exact S.smul_mem (b x) (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  exact top_unique (hkb.kolmogorovFeature_dense ▸ Submodule.topologicalClosure_mono hle)
end SubspaceIsometry

section GlobalIsometry
variable {α : Type*} [TopologicalSpace α]
/-- Density of $\{x \mid b(x) \ne 0\}$ when $b(x) \ne 0$ for $x \ne z_0$ and
$z_0 \in \overline{\{x \mid x \ne z_0\}}$. -/
theorem dense_ne_zero_of_mem_closure {b : α → ℝ} {z₀ : α} (hb_ne : ∀ x ≠ z₀, b x ≠ 0)
    (hz₀ : z₀ ∈ closure {x : α | x ≠ z₀}) : Dense {x : α | b x ≠ 0} := fun x ↦ by
  by_cases hx : x = z₀
  · subst hx; exact closure_mono (fun y hy ↦ hb_ne y hy) hz₀
  · exact subset_closure (hb_ne x hx)
private lemma dense_globalFeature_subspace {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) (hke_cont : Continuous (Function.uncurry ke))
    (hb_dense : Dense {x : α | b x ≠ 0}) :
    (Submodule.span ℝ (Set.range fun u : {x : α // b x ≠ 0} ↦
      hke.kolmogorovFeature u.1)).topologicalClosure = ⊤ := by
  let S := Submodule.span ℝ (Set.range fun u : {x : α // b x ≠ 0} ↦ hke.kolmogorovFeature u.1)
  have hfeat_cont : Continuous hke.kolmogorovFeature := hke.continuous_kolmogorovFeature hke_cont
  have hspan : Submodule.span ℝ (Set.range hke.kolmogorovFeature) ≤ S.topologicalClosure := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨x, rfl⟩
    refine closure_mono ?_ (mem_closure_image hfeat_cont.continuousAt (hb_dense x))
    rintro _ ⟨y, hy, rfl⟩; exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  exact top_unique (hke.kolmogorovFeature_dense ▸
    Submodule.topologicalClosure_minimal _ hspan S.isClosed_topologicalClosure)
/-- **Global normalized-error multiplication linear isometry equivalence** between
`hke.KolmogorovSpace` and `(posSemidef_scaledErrorKernel b hke).KolmogorovSpace`. -/
noncomputable def scaledErrorKolmogorovEquiv {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) (hke_cont : Continuous (Function.uncurry ke))
    (hb_dense : Dense {x : α | b x ≠ 0}) :
    hke.KolmogorovSpace ≃ₗᵢ[ℝ] (posSemidef_scaledErrorKernel b hke).KolmogorovSpace :=
  let hkeSub := hke.submatrix (Subtype.val : {x : α // b x ≠ 0} → α)
  let hkb := posSemidef_scaledErrorKernel b hke
  (hkeSub.kolmogorovEquiv (fun u ↦ hke.kolmogorovFeature u.1)
      (fun u v ↦ hke.inner_kolmogorovFeature u.1 v.1)
      (dense_globalFeature_subspace hke hke_cont hb_dense)).symm.trans
    (hkeSub.kolmogorovEquiv (fun u ↦ (b u.1)⁻¹ • hkb.kolmogorovFeature u.1)
      (inner_globalScaledFeature hke) (dense_globalScaledFeature hke))
/-- `scaledErrorKolmogorovEquiv` preserves the Hilbert-space norm. -/
theorem norm_scaledErrorKolmogorovEquiv {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) (hke_cont : Continuous (Function.uncurry ke))
    (hb_dense : Dense {x : α | b x ≠ 0}) (e : hke.KolmogorovSpace) :
    ‖scaledErrorKolmogorovEquiv hke hke_cont hb_dense e‖ = ‖e‖ :=
  (scaledErrorKolmogorovEquiv hke hke_cont hb_dense).norm_map e
/-- Pointwise evaluation formula $(\text{scaledErrorKolmogorovEquiv}\ e)(x) = b(x) e(x)$. -/
theorem scaledErrorKolmogorovEquiv_apply {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) (hke_cont : Continuous (Function.uncurry ke))
    (hb_dense : Dense {x : α | b x ≠ 0}) (e : hke.KolmogorovSpace) (x : α) :
    let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
    let : RKHS ℝ (posSemidef_scaledErrorKernel b hke).KolmogorovSpace α ℝ :=
      (posSemidef_scaledErrorKernel b hke).rkhs
    scaledErrorKolmogorovEquiv hke hke_cont hb_dense e x = b x * e x := by
  intro _ _
  let hkeSub := hke.submatrix (Subtype.val : {y : α // b y ≠ 0} → α)
  let hkb := posSemidef_scaledErrorKernel b hke
  let T := scaledErrorKolmogorovEquiv hke hke_cont hb_dense
  have hsymm_feat : T.symm (hkb.kolmogorovFeature x) = b x • hke.kolmogorovFeature x := by
    by_cases hx : b x = 0
    · have h0 : hkb.kolmogorovFeature x = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hkb.norm_kolmogorovFeature_sq]; simp [hx]))
      rw [h0, hx, zero_smul, map_zero]
    · let E₁ := hkeSub.kolmogorovEquiv (fun u ↦ hke.kolmogorovFeature u.1)
        (fun u v ↦ hke.inner_kolmogorovFeature u.1 v.1)
        (dense_globalFeature_subspace hke hke_cont hb_dense)
      let E₂ := hkeSub.kolmogorovEquiv (fun u ↦ (b u.1)⁻¹ • hkb.kolmogorovFeature u.1)
        (inner_globalScaledFeature hke) (dense_globalScaledFeature hke)
      let u : {y : α // b y ≠ 0} := ⟨x, hx⟩
      have hka₂ := hkeSub.kolmogorovEquiv_apply (fun v ↦ (b v.1)⁻¹ • hkb.kolmogorovFeature v.1)
        (inner_globalScaledFeature hke) (dense_globalScaledFeature hke) u
      have hE₂ : hkb.kolmogorovFeature x = b x • E₂ (hkeSub.kolmogorovFeature u) := by
        change hkb.kolmogorovFeature x =
          b x • hkeSub.kolmogorovEquiv _ _ _ (hkeSub.kolmogorovFeature u)
        rw [hka₂, smul_smul, mul_inv_cancel₀ hx, one_smul]
      have hE₁ : E₁ (hkeSub.kolmogorovFeature u) = hke.kolmogorovFeature x :=
        hkeSub.kolmogorovEquiv_apply _ _ _ u
      change E₁ (E₂.symm (hkb.kolmogorovFeature x)) = b x • hke.kolmogorovFeature x
      rw [hE₂, map_smul, E₂.symm_apply_apply, map_smul, hE₁]
  rw [hkb.rkhs_apply, ← T.apply_symm_apply (hkb.kolmogorovFeature x),
    T.inner_map_map, hsymm_feat, real_inner_smul_left, hke.rkhs_apply]
/-- Pointwise normalized-error formula $((T^{-1} g)(x)) = g(x) / b(x)$ whenever $b(x) \ne 0$. -/
theorem scaledErrorKolmogorovEquiv_symm_apply {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) (hke_cont : Continuous (Function.uncurry ke))
    (hb_dense : Dense {x : α | b x ≠ 0})
    (g : (posSemidef_scaledErrorKernel b hke).KolmogorovSpace) {x : α} (hx : b x ≠ 0) :
    let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
    let : RKHS ℝ (posSemidef_scaledErrorKernel b hke).KolmogorovSpace α ℝ :=
      (posSemidef_scaledErrorKernel b hke).rkhs
    (scaledErrorKolmogorovEquiv hke hke_cont hb_dense).symm g x = g x / b x := by
  intro _ _
  have happ := scaledErrorKolmogorovEquiv_apply hke hke_cont hb_dense
    ((scaledErrorKolmogorovEquiv hke hke_cont hb_dense).symm g) x
  rw [LinearIsometryEquiv.apply_symm_apply] at happ; exact (eq_div_iff hx).mpr (by linarith)
end GlobalIsometry

section ObjectivePriorSpace
variable {α : Type*}
/-- The objective-prior function space $\mathcal{H}_k(\mathcal{X})$ of functions $f(x) = \mu + g(x)$
with $\mu \in \mathbb{R}$ and $g \in \text{Hb}$. -/
def naInformedSpace (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    [RKHS ℝ Hb α ℝ] : Submodule ℝ (α → ℝ) where
  carrier := {f : α → ℝ | ∃ (μ : ℝ) (g : Hb), ∀ x, f x = μ + g x}
  add_mem' := by
    rintro f₁ f₂ ⟨μ₁, g₁, hf₁⟩ ⟨μ₂, g₂, hf₂⟩
    exact ⟨μ₁ + μ₂, g₁ + g₂, fun x ↦ by simp only [Pi.add_apply, hf₁ x, hf₂ x, RKHS.coe_add]; ring⟩
  zero_mem' := ⟨0, 0, fun _ ↦ by simp⟩
  smul_mem' := by
    rintro c f ⟨μ, g, hf⟩
    exact ⟨c * μ, c • g, fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, hf x, RKHS.coe_smul]; ring⟩
/-- Canonical centered decomposition $f(x) = f(z_0) + g(x)$ on `naInformedSpace Hb` when
$b(z_0) = 0$. -/
theorem mem_naInformedSpace_iff_exists_centered {Hb : Type*} [NormedAddCommGroup Hb]
    [InnerProductSpace ℝ Hb] [CompleteSpace Hb] [RKHS ℝ Hb α ℝ] {b : α → ℝ} {ke : α → α → ℝ}
    (hker : ∀ x y, RKHS.kernel Hb x y 1 = scaledErrorKernel b ke x y) {z₀ : α} (hb₀ : b z₀ = 0)
    {f : α → ℝ} : f ∈ naInformedSpace Hb ↔ ∃ g : Hb, ∀ x, f x = f z₀ + g x := by
  refine ⟨fun ⟨μ, g, hf⟩ ↦ ⟨g, fun x ↦ ?_⟩, fun ⟨g, hf⟩ ↦ ⟨f z₀, g, hf⟩⟩
  rw [hf x, hf z₀, apply_eq_zero_of_scaledErrorKernel_zero Hb hker hb₀ g, add_zero]
/-- The objective-prior seminorm $|f|_{\mathcal{H}_k(\mathcal{X})} := \|\bar{f}\|_{\text{Hb}}$ at
root $z_0$ where $f(x) = f(z_0) + \bar{f}(x)$. -/
noncomputable def naInformedSeminorm (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    [RKHS ℝ Hb α ℝ] (z₀ : α) (f : α → ℝ) : ℝ := by
  classical exact if hf : ∃ g : Hb, ∀ x, f x = f z₀ + g x then ‖hf.choose‖ else 0
/-- Evaluation of `naInformedSeminorm` when $f(x) = f(z_0) + g(x)$ for $g \in \text{Hb}$. -/
theorem naInformedSeminorm_eq_norm {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    [RKHS ℝ Hb α ℝ] {z₀ : α} {f : α → ℝ} {g : Hb} (hf : ∀ x, f x = f z₀ + g x) :
    naInformedSeminorm Hb z₀ f = ‖g‖ := by
  classical
  have hex : ∃ g' : Hb, ∀ x, f x = f z₀ + g' x := ⟨g, hf⟩
  simp only [naInformedSeminorm, hex, ↓reduceDIte]
  congr 1; ext x; linarith [hex.choose_spec x, hf x]
/-- Seminorm identity $|x \mapsto \mu + g(x)|_{\mathcal{H}_k(\mathcal{X})} = \|g\|_{\text{Hb}}$ when
$b(z_0) = 0$. -/
theorem naInformedSeminorm_const_add {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    [CompleteSpace Hb] [RKHS ℝ Hb α ℝ] {b : α → ℝ} {ke : α → α → ℝ}
    (hker : ∀ x y, RKHS.kernel Hb x y 1 = scaledErrorKernel b ke x y) {z₀ : α} (hb₀ : b z₀ = 0)
    (μ : ℝ) (g : Hb) : naInformedSeminorm Hb z₀ (fun x ↦ μ + g x) = ‖g‖ :=
  naInformedSeminorm_eq_norm fun x ↦ by
    rw [apply_eq_zero_of_scaledErrorKernel_zero Hb hker hb₀ g, add_zero]
/-- **Equivalence of the two formulations of $|f|_{\mathcal{H}_k(\mathcal{X})}$**: for
$f(x) = \mu + b(x) e(x)$ with $e \in \mathcal{H}_{k_e}$, $|f|_{\mathcal{H}_k(\mathcal{X})} =
\|e\|_{\mathcal{H}_{k_e}}$. -/
theorem naInformedSeminorm_scaledError [TopologicalSpace α] {b : α → ℝ} {ke : α → α → ℝ}
    (hke : Matrix.PosSemidef ke) (hke_cont : Continuous (Function.uncurry ke))
    (hb_dense : Dense {x : α | b x ≠ 0}) {z₀ : α} (hb₀ : b z₀ = 0)
    (μ : ℝ) (e : hke.KolmogorovSpace) :
    let : RKHS ℝ hke.KolmogorovSpace α ℝ := hke.rkhs
    let hkb := posSemidef_scaledErrorKernel b hke
    let : RKHS ℝ hkb.KolmogorovSpace α ℝ := hkb.rkhs
    (fun x ↦ μ + b x * e x) ∈ naInformedSpace hkb.KolmogorovSpace ∧
      naInformedSeminorm hkb.KolmogorovSpace z₀ (fun x ↦ μ + b x * e x) = ‖e‖ := by
  intro _ hkb _
  let g : hkb.KolmogorovSpace := scaledErrorKolmogorovEquiv hke hke_cont hb_dense e
  have hfg : (fun x ↦ μ + b x * e x) = fun x ↦ μ + g x := by
    ext x
    have happ := scaledErrorKolmogorovEquiv_apply hke hke_cont hb_dense e x
    dsimp only at happ; rw [← happ]
  rw [hfg]
  exact ⟨⟨μ, g, fun _ ↦ rfl⟩, (naInformedSeminorm_const_add hkb.rkhs_kernel_one hb₀ μ g).trans
    (norm_scaledErrorKolmogorovEquiv hke hke_cont hb_dense e)⟩
end ObjectivePriorSpace
end PriorSpaceAndIsometry

/-! ### 2. Worst-Case Extrapolation Error and Optimality of GRE Weights -/
section WorstCaseError
variable {α ι : Type*} [Fintype ι]
/-- The worst-case extrapolation error $\mathrm{wce}(\mathsf{s}) = \sup\{|f(z_0) - \sum_i w_i
f(x_i)| : f \in \mathcal{H}_k(\mathcal{X}),\, |f|_{\mathcal{H}_k(\mathcal{X})} \le 1\}$. -/
noncomputable def greWorstCaseError (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    [RKHS ℝ Hb α ℝ] (z₀ : α) (x : ι → α) (w : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f ∈ naInformedSpace Hb,
    naInformedSeminorm Hb z₀ f ≤ 1 ∧ r = |f z₀ - ∑ i, w i * f (x i)|}
/-- Definitional expansion of `greWorstCaseError`. -/
lemma greWorstCaseError_def (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    [RKHS ℝ Hb α ℝ] (z₀ : α) (x : ι → α) (w : ι → ℝ) :
    greWorstCaseError Hb z₀ x w = sSup {r : ℝ | ∃ f ∈ naInformedSpace Hb,
      naInformedSeminorm Hb z₀ f ≤ 1 ∧ r = |f z₀ - ∑ i, w i * f (x i)|} := by rfl
private lemma sum_mul_const_add_of_sum_eq_one {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1)
    (μ : ℝ) (v : ι → ℝ) : μ - ∑ i, w i * (μ + v i) = -∑ i, w i * v i := by
  have hsum : ∑ i, w i = 1 := by simpa [dotProduct] using hw
  have hexp : ∑ i, w i * (μ + v i) = (∑ i, w i) * μ + ∑ i, w i * v i := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hexp, hsum, one_mul]; ring

section CompleteWorstCase
variable (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
  [RKHS ℝ Hb α ℝ] {b : α → ℝ} {ke : α → α → ℝ}
private lemma greWorstCaseError_eq_norm_quadratureErrorCLM
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v) {z₀ : α} (hb₀ : b z₀ = 0)
    (x : ι → α) {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1) :
    greWorstCaseError Hb z₀ x w = ‖RKHS.quadratureErrorCLM (0 : Hb) x w‖ := by
  have hset : {r : ℝ | ∃ f ∈ naInformedSpace Hb,
      naInformedSeminorm Hb z₀ f ≤ 1 ∧ r = |f z₀ - ∑ i, w i * f (x i)|} =
      {r : ℝ | ∃ g : Hb, ‖g‖ ≤ 1 ∧ r = |RKHS.quadratureErrorCLM (0 : Hb) x w g|} := by
    ext r; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨f, hf, hnorm, hr⟩ ↦ ?_, fun ⟨g, hg, hr⟩ ↦ ?_⟩
    · obtain ⟨g, hfg⟩ := (mem_naInformedSpace_iff_exists_centered hker hb₀).mp hf
      rw [naInformedSeminorm_eq_norm hfg] at hnorm; refine ⟨g, hnorm, ?_⟩
      have hsum : ∑ i, w i * f (x i) = ∑ i, w i * (f z₀ + g (x i)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hfg (x i)]
      rw [hr, hsum, sum_mul_const_add_of_sum_eq_one hw, RKHS.quadratureErrorCLM_apply,
        inner_zero_right, zero_sub]
    · refine ⟨fun z ↦ g z, ⟨0, g, fun _ ↦ by simp⟩,
        (naInformedSeminorm_eq_norm fun _ ↦ by
          rw [apply_eq_zero_of_scaledErrorKernel_zero Hb hker hb₀ g, zero_add]).le.trans hg, ?_⟩
      dsimp only; rw [apply_eq_zero_of_scaledErrorKernel_zero Hb hker hb₀ g, hr,
        RKHS.quadratureErrorCLM_apply, inner_zero_right]
  rw [greWorstCaseError_def, hset]
  set L := RKHS.quadratureErrorCLM (0 : Hb) x w
  let S : Set ℝ := {r : ℝ | ∃ g : Hb, ‖g‖ ≤ 1 ∧ r = |L g|}
  have hS_bdd : BddAbove S := ⟨‖L‖, fun _ ⟨g, hg, hr⟩ ↦ by
    rw [hr, ← Real.norm_eq_abs]
    exact (L.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg L) hg)⟩
  refine le_antisymm (csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨g, hg, hr⟩ ↦ by
    rw [hr, ← Real.norm_eq_abs]
    exact (L.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg L) hg)) ?_
  set ξ := RKHS.quadratureRepresenter (0 : Hb) x w
  rw [RKHS.norm_quadratureErrorCLM_eq]
  by_cases hξ : ‖ξ‖ = 0
  · rw [hξ]; exact le_csSup hS_bdd ⟨0, by simp, by simp⟩
  · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ)
    refine le_csSup hS_bdd ⟨‖ξ‖⁻¹ • ξ, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hξ_pos.le), inv_mul_cancel₀ hξ_pos.ne']
    · rw [← RKHS.inner_quadratureRepresenter, real_inner_smul_left, real_inner_self_eq_norm_sq,
        sq, ← mul_assoc, inv_mul_cancel₀ hξ_pos.ne', one_mul, abs_of_pos hξ_pos]
/-- **Exact quadratic form for squared worst-case extrapolation error**:
$\mathrm{wce}(w)^2 = w^\top \mathbf{K}_b w$ whenever $\mathbf{1}^\top w = 1$ and $b(z_0) = 0$. -/
theorem greWorstCaseError_sq
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v) {z₀ : α} (hb₀ : b z₀ = 0)
    (x : ι → α) {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1) :
    greWorstCaseError Hb z₀ x w ^ 2 = dotProduct w (scaledErrorGram b ke x *ᵥ w) := by
  rw [greWorstCaseError_eq_norm_quadratureErrorCLM Hb hker hb₀ x hw,
    RKHS.norm_quadratureErrorCLM_sq]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, RKHS.coe_zero,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero, zero_add, hker,
    dotProduct, Matrix.mulVec, scaledErrorGram_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Exact square-root formula $\mathrm{wce}(w) = \sqrt{w^\top \mathbf{K}_b w}$. -/
theorem greWorstCaseError_eq_sqrt
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v) {z₀ : α} (hb₀ : b z₀ = 0)
    (x : ι → α) {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1) :
    greWorstCaseError Hb z₀ x w = √(dotProduct w (scaledErrorGram b ke x *ᵥ w)) := by
  have hnonneg : 0 ≤ greWorstCaseError Hb z₀ x w := by
    rw [greWorstCaseError_eq_norm_quadratureErrorCLM Hb hker hb₀ x hw]; exact norm_nonneg _
  rw [← greWorstCaseError_sq Hb hker hb₀ x hw, Real.sqrt_sq hnonneg]
/-- Deterministic RKHS extrapolation bound $|f(z_0) - \sum_i w_i f(x_i)| \le \sqrt{w^\top
\mathbf{K}_b w} \cdot \|g\|$ for $\mathbf{1}^\top w = 1$. -/
theorem abs_sub_sum_mul_le_sqrt_quadForm
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v) {z₀ : α} (hb₀ : b z₀ = 0)
    (x : ι → α) {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1)
    {f : α → ℝ} (μ : ℝ) (g : Hb) (hf : ∀ z, f z = μ + g z) :
    |f z₀ - ∑ i, w i * f (x i)| ≤ √(dotProduct w (scaledErrorGram b ke x *ᵥ w)) * ‖g‖ := by
  have hfz₀ : f z₀ = μ := by
    rw [hf z₀, apply_eq_zero_of_scaledErrorKernel_zero Hb hker hb₀ g, add_zero]
  have hsum : (∑ i, w i * f (x i)) = ∑ i, w i * (μ + g (x i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hf (x i)]
  rw [hfz₀, hsum, sum_mul_const_add_of_sum_eq_one hw]
  have heval : -∑ i, w i * g (x i) = RKHS.quadratureErrorCLM (0 : Hb) x w g := by
    rw [RKHS.quadratureErrorCLM_apply, inner_zero_right, zero_sub]
  rw [heval, ← Real.norm_eq_abs, ← greWorstCaseError_eq_sqrt Hb hker hb₀ x hw,
    greWorstCaseError_eq_norm_quadratureErrorCLM Hb hker hb₀ x hw]
  exact (RKHS.quadratureErrorCLM (0 : Hb) x w).le_opNorm g
end CompleteWorstCase

section GREWeights
variable [DecidableEq ι]
/-- The Gauss–Richardson optimal extrapolation weight vector
$w_{\mathrm{GRE}} = (\mathbf{1}^\top \mathbf{K}_b^{-1} \mathbf{1})^{-1} \mathbf{K}_b^{-1}
\mathbf{1}$. -/
noncomputable def greWeights (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) : ι → ℝ :=
  (oedPrecisionObjective b ke x)⁻¹ • ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)
/-- Definitional expansion of `greWeights`. -/
lemma greWeights_def (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) :
    greWeights b ke x =
      (oedPrecisionObjective b ke x)⁻¹ • ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1) := by rfl
/-- Unit-sum normalization $\mathbf{1}^\top w_{\mathrm{GRE}} = 1$. -/
theorem dotProduct_ones_greWeights [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) : dotProduct (fun _ ↦ 1) (greWeights b ke x) = 1 := by
  rw [greWeights_def, dotProduct_smul, smul_eq_mul, ← oedPrecisionObjective_def]
  exact inv_mul_cancel₀ (oedPrecisionObjective_pos hKb).ne'
/-- Applying `greWeights b ke x` to data $y$ yields `grePosteriorMean b ke x y z₀` at $b(z_0) = 0$.
-/
theorem sum_greWeights_mul_eq_grePosteriorMean {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) {z₀ : α} (hb₀ : b z₀ = 0) :
    ∑ i, greWeights b ke x i * y i = grePosteriorMean b ke x y z₀ := by
  have hsymm : ((scaledErrorGram b ke x)⁻¹)ᵀ = (scaledErrorGram b ke x)⁻¹ :=
    hKb.isHermitian.inv.eq
  change dotProduct (greWeights b ke x) y = grePosteriorMean b ke x y z₀
  rw [greWeights_def, smul_dotProduct, smul_eq_mul, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm,
    grePosteriorMean_zero_eq b ke x y hb₀, oedPrecisionObjective_def, div_eq_inv_mul]
private lemma quadForm_greWeights [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) :
    dotProduct (greWeights b ke x) (scaledErrorGram b ke x *ᵥ greWeights b ke x) =
      (oedPrecisionObjective b ke x)⁻¹ := by
  have hKw : scaledErrorGram b ke x *ᵥ greWeights b ke x =
      (oedPrecisionObjective b ke x)⁻¹ • (fun _ ↦ 1) := by
    rw [greWeights_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hKb.det_pos.ne'.isUnit, Matrix.one_mulVec]
  rw [hKw, dotProduct_smul, dotProduct_comm, dotProduct_ones_greWeights hKb, smul_eq_mul, mul_one]

section CompleteGREWeights
variable [Nonempty ι] (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
  [CompleteSpace Hb] [RKHS ℝ Hb α ℝ] {b : α → ℝ} {ke : α → α → ℝ}
/-- Squared worst-case error of `greWeights` equals `(oedPrecisionObjective b ke x)⁻¹` and
`greUnitPosteriorCov b ke x z₀ z₀`. -/
theorem greWorstCaseError_greWeights_sq
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) {z₀ : α} (hb₀ : b z₀ = 0) :
    greWorstCaseError Hb z₀ x (greWeights b ke x) ^ 2 = (oedPrecisionObjective b ke x)⁻¹ ∧
      greWorstCaseError Hb z₀ x (greWeights b ke x) ^ 2 = greUnitPosteriorCov b ke x z₀ z₀ := by
  have hsq : greWorstCaseError Hb z₀ x (greWeights b ke x) ^ 2 =
      (oedPrecisionObjective b ke x)⁻¹ := by
    rw [greWorstCaseError_sq Hb hker hb₀ x (dotProduct_ones_greWeights hKb),
      quadForm_greWeights hKb]
  exact ⟨hsq, hsq.trans (by rw [greUnitPosteriorCov_zero_eq b ke x hb₀, oedPrecisionObjective_def])⟩
/-- **Worst-case error optimality of the Gauss–Richardson point estimator** over all unit-sum
linear extrapolation rules $\mathbf{1}^\top w = 1$. -/
theorem greWorstCaseError_greWeights_le
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) {z₀ : α} (hb₀ : b z₀ = 0)
    {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1) :
    greWorstCaseError Hb z₀ x (greWeights b ke x) ≤ greWorstCaseError Hb z₀ x w := by
  rw [greWorstCaseError_eq_sqrt Hb hker hb₀ x (dotProduct_ones_greWeights hKb),
    greWorstCaseError_eq_sqrt Hb hker hb₀ x hw, quadForm_greWeights hKb]
  exact Real.sqrt_le_sqrt (inv_oedPrecisionObjective_le_quadForm_of_sum_eq_one hKb hw)
/-- **Fundamental deterministic RKHS error bound for the GRE point estimator**:
$|f(z_0) - m_n[f](z_0)| \le \sqrt{\text{greUnitPosteriorCov}(z_0, z_0)} \cdot \|g\|$. -/
theorem abs_sub_grePosteriorMean_zero_le_cov
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) {z₀ : α} (hb₀ : b z₀ = 0)
    {f : α → ℝ} (μ : ℝ) (g : Hb) (hf : ∀ z, f z = μ + g z) :
    |f z₀ - grePosteriorMean b ke x (fun i ↦ f (x i)) z₀| ≤
      √(greUnitPosteriorCov b ke x z₀ z₀) * ‖g‖ := by
  rw [← sum_greWeights_mul_eq_grePosteriorMean hKb (fun i ↦ f (x i)) hb₀]
  refine (abs_sub_sum_mul_le_sqrt_quadForm Hb hker hb₀ x
    (dotProduct_ones_greWeights hKb) μ g hf).trans_eq ?_
  rw [quadForm_greWeights hKb, greUnitPosteriorCov_zero_eq b ke x hb₀, oedPrecisionObjective_def]
/-- **Variational quadratic-form RKHS error bound**: for every $\mathbf{1}^\top w = 1$,
$|f(z_0) - m_n[f](z_0)| \le \sqrt{w^\top \mathbf{K}_b w} \cdot \|g\|$. -/
theorem abs_sub_grePosteriorMean_zero_le_quadForm
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) {z₀ : α} (hb₀ : b z₀ = 0)
    {w : ι → ℝ} (hw : dotProduct (fun _ ↦ 1) w = 1)
    {f : α → ℝ} (μ : ℝ) (g : Hb) (hf : ∀ z, f z = μ + g z) :
    |f z₀ - grePosteriorMean b ke x (fun i ↦ f (x i)) z₀| ≤
      √(dotProduct w (scaledErrorGram b ke x *ᵥ w)) * ‖g‖ := by
  refine (abs_sub_grePosteriorMean_zero_le_cov Hb hker hKb hb₀ μ g hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg g)
  rw [greUnitPosteriorCov_zero_eq b ke x hb₀, ← oedPrecisionObjective_def]
  exact Real.sqrt_le_sqrt (inv_oedPrecisionObjective_le_quadForm_of_sum_eq_one hKb hw)
end CompleteGREWeights
end GREWeights
end WorstCaseError

/-! ### 3. Scale Estimator Seminorm Identity and Deterministic UQ Bound -/
section UncertaintyQuantification
private lemma collocationMatrix_eq_scaledErrorGram {α ι : Type*} (Hb : Type*)
    [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb] [RKHS ℝ Hb α ℝ]
    {b : α → ℝ} {ke : α → α → ℝ}
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v) (x : ι → α) :
    RKHS.collocationMatrix Hb x = scaledErrorGram b ke x := by
  ext i j; rw [RKHS.collocationMatrix_apply, scaledErrorGram_apply, hker]

section FintypeUQ
variable {α ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Nonnegativity of `greSigmaSq b ke x y` when `(scaledErrorGram b ke x).PosDef`. -/
theorem greSigmaSq_nonneg {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) : 0 ≤ greSigmaSq b ke x y := by
  rw [greSigmaSq_eq_ordinaryKrigingVarMLE, ProbabilityTheory.ordinaryKrigingVarMLE_def]
  set v := y - ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y • fun _ ↦ 1
  have hv : 0 ≤ dotProduct v ((scaledErrorGram b ke x)⁻¹ *ᵥ v) := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (hKb.inv.dotProduct_mulVec_pos hv0).le
  exact div_nonneg hv (Nat.cast_nonneg _)
/-- Strict positivity of `grePosteriorCov b ke x y z₀ z₀` when `0 < greSigmaSq b ke x y`. -/
theorem grePosteriorCov_zero_pos [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) {y : ι → ℝ} (hσ : 0 < greSigmaSq b ke x y)
    {z₀ : α} (hb₀ : b z₀ = 0) : 0 < grePosteriorCov b ke x y z₀ z₀ := by
  rw [grePosteriorCov_zero_eq b ke x y hb₀]
  exact div_pos hσ (oedPrecisionObjective_pos hKb)

section RKHSUQ
variable (Hb : Type*) [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb] [CompleteSpace Hb]
  [RKHS ℝ Hb α ℝ] {b : α → ℝ} {ke : α → α → ℝ}
/-- Centered posterior mean $m_n[y] - m_n[y](z_0)$ coincides with `RKHS.kernelInterpolant`. -/
theorem grePosteriorMean_sub_zero_eq_kernelInterpolant
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    (x : ι → α) (y : ι → ℝ) {z₀ : α} (hb₀ : b z₀ = 0) (z : α) :
    grePosteriorMean b ke x y z - grePosteriorMean b ke x y z₀ =
      RKHS.kernelInterpolant Hb x (fun i ↦ y i - grePosteriorMean b ke x y z₀) z := by
  have hsymm : ∀ u v, scaledErrorKernel b ke u v = scaledErrorKernel b ke v u := fun u v ↦ by
    rw [← hker u v, ← hker v u]
    simpa [RKHS.kernel_inner] using (RKHS.kerFun_inner u (1 : ℝ) (RKHS.kerFun Hb v 1)).symm
  rw [RKHS.kernelInterpolant_apply_eq_dotProduct, collocationMatrix_eq_scaledErrorGram Hb hker x,
    grePosteriorMean_zero_eq_ordinaryKrigingMean b ke x y hb₀, grePosteriorMean_def,
    add_sub_cancel_left]
  congr 1
  · ext i; rw [hker z (x i), hsymm z (x i), scaledErrorVec_apply]
  · congr 1; ext i; simp
/-- **Explicit kernel-interpolant RKHS norm identity for $\sigma_n^2[y]$**. -/
theorem greSigmaSq_eq_norm_kernelInterpolant_sq
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) {z₀ : α} (hb₀ : b z₀ = 0) :
    (1 / (Fintype.card ι : ℝ)) *
        ‖RKHS.kernelInterpolant Hb x (fun i ↦ y i - grePosteriorMean b ke x y z₀)‖ ^ 2 =
      greSigmaSq b ke x y := by
  have hcol : (RKHS.collocationMatrix Hb x).PosDef := by
    rwa [collocationMatrix_eq_scaledErrorGram Hb hker x]
  rw [RKHS.norm_kernelInterpolant_sq hcol, collocationMatrix_eq_scaledErrorGram Hb hker x,
    grePosteriorMean_zero_eq_ordinaryKrigingMean b ke x y hb₀,
    greSigmaSq_eq_ordinaryKrigingVarMLE, ProbabilityTheory.ordinaryKrigingVarMLE_def]
  have hvec : (fun i ↦ y i - ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y) =
      y - ProbabilityTheory.ordinaryKrigingMean (scaledErrorGram b ke x) y • fun _ ↦ 1 := by
    ext i; simp
  rw [hvec, one_div, inv_mul_eq_div]
/-- **Objective-prior seminorm identity for $\sigma_n^2[y]$**:
$\frac{1}{n} |m_n[y]|_{\mathcal{H}_k(\mathcal{X})}^2 = \sigma_n^2[y]$. -/
theorem greSigmaSq_eq_naInformedSeminorm_sq
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) {z₀ : α} (hb₀ : b z₀ = 0) :
    (1 / (Fintype.card ι : ℝ)) * (naInformedSeminorm Hb z₀ (grePosteriorMean b ke x y)) ^ 2 =
      greSigmaSq b ke x y := by
  have hsemi : naInformedSeminorm Hb z₀ (grePosteriorMean b ke x y) =
      ‖RKHS.kernelInterpolant Hb x (fun i ↦ y i - grePosteriorMean b ke x y z₀)‖ :=
    naInformedSeminorm_eq_norm fun z ↦ by
      linarith [grePosteriorMean_sub_zero_eq_kernelInterpolant Hb hker x y hb₀ z]
  rw [hsemi, greSigmaSq_eq_norm_kernelInterpolant_sq Hb hker hKb y hb₀]
/-- **Minimal-norm upper bound on `greSigmaSq`**: $\sigma_n^2[\mu + g] \le \frac{1}{n} \|g\|^2$. -/
theorem greSigmaSq_const_add_le_norm_sq [Nonempty ι]
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) (μ : ℝ) (g : Hb) :
    greSigmaSq b ke x (fun i ↦ μ + g (x i)) ≤ (1 / (Fintype.card ι : ℝ)) * ‖g‖ ^ 2 := by
  set K := scaledErrorGram b ke x
  let ones : ι → ℝ := fun _ ↦ 1; let u : ι → ℝ := fun i ↦ g (x i)
  have hs_pos : 0 < dotProduct ones (K⁻¹ *ᵥ ones) := oedPrecisionObjective_pos hKb
  have hshift : ProbabilityTheory.ordinaryKrigingMean K (fun i ↦ μ + g (x i)) =
      μ + ProbabilityTheory.ordinaryKrigingMean K u := by
    have hy : (fun i ↦ μ + g (x i)) = μ • ones + u := by ext i; simp [ones, u]
    rw [hy, ProbabilityTheory.ordinaryKrigingMean_def, ProbabilityTheory.ordinaryKrigingMean_def,
      Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    change (μ * dotProduct ones (K⁻¹ *ᵥ ones) + dotProduct ones (K⁻¹ *ᵥ u)) /
        dotProduct ones (K⁻¹ *ᵥ ones) =
      μ + dotProduct ones (K⁻¹ *ᵥ u) / dotProduct ones (K⁻¹ *ᵥ ones)
    field_simp [hs_pos.ne']
  have hvar_eq : greSigmaSq b ke x (fun i ↦ μ + g (x i)) = greSigmaSq b ke x u := by
    rw [greSigmaSq_eq_ordinaryKrigingVarMLE, greSigmaSq_eq_ordinaryKrigingVarMLE,
      ProbabilityTheory.ordinaryKrigingVarMLE_def, ProbabilityTheory.ordinaryKrigingVarMLE_def,
      hshift]
    have hres : (fun i ↦ μ + g (x i)) -
        (μ + ProbabilityTheory.ordinaryKrigingMean K u) • ones =
        u - ProbabilityTheory.ordinaryKrigingMean K u • ones := by ext i; simp [ones, u]
    rw [hres]
  have hcol : (RKHS.collocationMatrix Hb x).PosDef := by
    rwa [collocationMatrix_eq_scaledErrorGram Hb hker x]
  have hu_le : dotProduct u (K⁻¹ *ᵥ u) ≤ ‖g‖ ^ 2 := by
    have hpyth := RKHS.norm_sub_kernelInterpolant_sq hcol g
    rw [collocationMatrix_eq_scaledErrorGram Hb hker x] at hpyth
    linarith [sq_nonneg ‖g - RKHS.kernelInterpolant Hb x u‖]
  rw [hvar_eq, greSigmaSq_eq hKb u, one_div, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith [div_nonneg (sq_nonneg (dotProduct ones (K⁻¹ *ᵥ u))) hs_pos.le]
/-- **Deterministic standardized-error bound for GRE uncertainty quantification**:
$|f(z_0) - m_n[f](z_0)| / \sqrt{k_n[f](z_0, z_0)} \le \|g\| / \sqrt{\sigma_n^2[f]}$. -/
theorem abs_sub_grePosteriorMean_div_sqrt_cov_le [Nonempty ι]
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) {z₀ : α} (hb₀ : b z₀ = 0)
    {f : α → ℝ} (μ : ℝ) (g : Hb) (hf : ∀ z, f z = μ + g z)
    (hσ : 0 < greSigmaSq b ke x (fun i ↦ f (x i))) :
    0 < grePosteriorCov b ke x (fun i ↦ f (x i)) z₀ z₀ ∧
      |f z₀ - grePosteriorMean b ke x (fun i ↦ f (x i)) z₀| /
        √(grePosteriorCov b ke x (fun i ↦ f (x i)) z₀ z₀) ≤
        ‖g‖ / √(greSigmaSq b ke x (fun i ↦ f (x i))) := by
  let y : ι → ℝ := fun i ↦ f (x i)
  refine ⟨grePosteriorCov_zero_pos hKb hσ hb₀, ?_⟩
  have hunit_pos : 0 < greUnitPosteriorCov b ke x z₀ z₀ := by
    rw [greUnitPosteriorCov_zero_eq b ke x hb₀]
    exact inv_pos.mpr (oedPrecisionObjective_pos hKb)
  have habs := abs_sub_grePosteriorMean_zero_le_cov Hb hker hKb hb₀ μ g hf
  rw [grePosteriorCov_def, Real.sqrt_mul hσ.le]
  have hσ_sqrt_pos : 0 < √(greSigmaSq b ke x y) := Real.sqrt_pos.mpr hσ
  have hu_sqrt_pos : 0 < √(greUnitPosteriorCov b ke x z₀ z₀) := Real.sqrt_pos.mpr hunit_pos
  rw [div_le_div_iff₀ (mul_pos hσ_sqrt_pos hu_sqrt_pos) hσ_sqrt_pos]
  calc |f z₀ - grePosteriorMean b ke x y z₀| * √(greSigmaSq b ke x y)
      ≤ (√(greUnitPosteriorCov b ke x z₀ z₀) * ‖g‖) * √(greSigmaSq b ke x y) :=
        mul_le_mul_of_nonneg_right habs hσ_sqrt_pos.le
    _ = ‖g‖ * (√(greSigmaSq b ke x y) * √(greUnitPosteriorCov b ke x z₀ z₀)) := by ring
end RKHSUQ
end FintypeUQ
end UncertaintyQuantification

end Papers.arxiv_2401_07562
