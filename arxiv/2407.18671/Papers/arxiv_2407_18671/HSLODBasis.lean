module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18671.SLODBasis
public import Papers.arxiv_2407_18671.Localization
public import Papers.arxiv_2407_18671.StiffnessConditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Hierarchical Super-Localized Orthogonal Decomposition (HSLOD) Basis

Formalizes Section 3.2 and Appendix B of `arXiv:2407.18671`: global SLOD counterparts and
their localization error estimate, unnormalized and energy-normalized HSLOD basis functions,
inter-level $L^2$-orthogonality, practical submesh stabilization, the Appendix B constrained
least-squares system and energy bound, and the HSLOD localization error estimate (Lemma 3.5).

## Source correspondence

Section 3.2 (`HSLOD-basis-function-definition` through
`Lemma-error-estimate-localization-more-stable`) and Appendix B (`HSLOD-projection-appdx`
through `HSLOD-energy-norm-bound-appdx`) of `arXiv:2407.18671`.
-/

public section

namespace Papers.arxiv_2407_18671

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti

/-! ### Private algebraic and Sobolev helpers -/

private lemma submodule_coe_sum_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (W : Submodule ℝ M) {κ : Type*} (s : Finset κ) (c : κ → ℝ) (u : κ → W) :
    ((∑ i ∈ s, c i • u i : W) : M) = ∑ i ∈ s, c i • (u i : M) :=
  (Submodule.coe_sum W (fun i ↦ c i • u i) s).trans
    (Finset.sum_congr rfl fun i _ ↦ W.coe_smul (c i) (u i))

private lemma w1p_value_sum_smul {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {κ : Type*}
    (s : Finset κ) (c : κ → ℝ) (u : κ → W1p volume Ω 2) :
    W1p.value (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • W1p.value (u i) := by
  rw [← W1p.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, W1p.valueL_apply]

private lemma sum_abs_le_sqrt_card_mul_norm {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    ∑ T ∈ S, |f T| ≤ Real.sqrt (S.card : ℝ) * ‖WithLp.toLp 2 (fun T : S ↦ f T.1)‖ := by
  have hcs : (∑ T ∈ S, |f T|) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, |f T| ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun T ↦ |f T|)
  have hnorm_sq : ‖WithLp.toLp 2 (fun T : S ↦ f T.1)‖ ^ 2 = ∑ T ∈ S, |f T| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs]
    exact Finset.sum_coe_sort S (fun T ↦ |f T| ^ 2)
  exact (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    (hcs.trans_eq (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnorm_sq]))

private lemma cellAverage_lp_eq_inv_vol_mul_inner {n L : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {H₀ : ℝ}
    (ℋ : DyadicMeshHierarchy Ω H₀ L) (ℓ : Fin (L + 1)) (C : ℋ.Idx ℓ)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    (⨍ x in ((ℋ.mesh ℓ).cell C : Set (EuclideanSpace ℝ (Fin (n + 1)))), g x) =
      ((ℋ.meshSize ℓ) ^ (n + 1))⁻¹ * ⟪g, (ℋ.mesh ℓ).cellIndicator C⟫_ℝ := by
  rw [setAverage_eq, smul_eq_mul, (ℋ.mesh ℓ).volume_real_cell C,
    ← (ℋ.mesh ℓ).inner_cellIndicator_eq_setIntegral, ℋ.meshSize_def ℓ]

section LocalSolW1p0Helpers

variable {n : ℕ} (E : EllipticCoefficient n) {ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  (hω : ω ≤ E.domain) (Vtilde : Submodule ℝ (W1p volume ω 2))
  (hclosed : IsClosed (Vtilde : Set (W1p volume ω 2)))

private lemma localSolW1p0_add
    (g₁ g₂ : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.localSolW1p0 hω Vtilde hclosed (g₁ + g₂) =
      E.localSolW1p0 hω Vtilde hclosed g₁ + E.localSolW1p0 hω Vtilde hclosed g₂ :=
  Subtype.val_injective ((E.coe_localSolW1p0 hω Vtilde hclosed _).trans
    ((congrArg Subtype.val (E.localSolOp_add hω Vtilde hclosed g₁ g₂)).trans
      (((localZeroSpace Vtilde).coe_add _ _).trans (((W1p0 volume ω 2).coe_add _ _).trans
        (congrArg₂ (· + ·) (E.coe_localSolW1p0 hω Vtilde hclosed g₁)
          (E.coe_localSolW1p0 hω Vtilde hclosed g₂))).symm)))

private lemma localSolW1p0_smul (c : ℝ)
    (g : Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.localSolW1p0 hω Vtilde hclosed (c • g) = c • E.localSolW1p0 hω Vtilde hclosed g :=
  Subtype.val_injective ((E.coe_localSolW1p0 hω Vtilde hclosed _).trans
    ((congrArg Subtype.val (E.localSolOp_smul hω Vtilde hclosed c g)).trans
      (((localZeroSpace Vtilde).coe_smul c _).trans (((W1p0 volume ω 2).coe_smul c _).trans
        (congrArg (c • ·) (E.coe_localSolW1p0 hω Vtilde hclosed g))).symm)))

private lemma localSolW1p0_sum_smul {κ : Type*} (s : Finset κ) (c : κ → ℝ)
    (g : κ → Lp ℝ 2 (volume.restrict (ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    E.localSolW1p0 hω Vtilde hclosed (∑ i ∈ s, c i • g i) =
      ∑ i ∈ s, c i • E.localSolW1p0 hω Vtilde hclosed (g i) :=
  Subtype.val_injective ((E.coe_localSolW1p0 hω Vtilde hclosed _).trans
    ((congrArg Subtype.val (E.localSolOp_sum hω Vtilde hclosed s _)).trans
      ((Submodule.coe_sum (localZeroSpace Vtilde) _ s).trans ((Finset.sum_congr rfl fun i _ ↦
        (congrArg Subtype.val (E.localSolOp_smul hω Vtilde hclosed (c i) (g i))).trans
          ((localZeroSpace Vtilde).coe_smul (c i) _)).trans
        (((submodule_coe_sum_smul (W1p0 volume ω 2) s c _).trans (Finset.sum_congr rfl fun i _ ↦
          congrArg (c i • ·) (E.coe_localSolW1p0 hω Vtilde hclosed (g i))))).symm))))

end LocalSolW1p0Helpers

/-! ### Section 1: Global SLOD counterpart and localization estimate -/

section SLODCounterpart

variable {n : ℕ} (E : EllipticCoefficient n) {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : CartesianMesh E.domain H ι) (S : Finset ι)
  (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
  (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))

/-- Unnormalized SLOD companion $g_{T,\ell} + \sum_{K \in S \setminus \{T\}} c_K g_{K,\ell}$. -/
noncomputable def slodCompanionUnnorm (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    Lp ℝ 2 (volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  lodCompanion E M S Vtilde hclosed T +
    ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K • lodCompanion E M S Vtilde hclosed K.1

/-- Normalized SLOD companion $g^{\mathrm{SLOD}}_{\ell,T}$ (Eq. `SLOD-global-counterpart`). -/
noncomputable def slodCompanion (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    Lp ℝ 2 (volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
    slodCompanionUnnorm E M S Vtilde hclosed T c

theorem slodCompanion_def (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodCompanion E M S Vtilde hclosed T c =
      (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
        slodCompanionUnnorm E M S Vtilde hclosed T c := by rfl

theorem extendW1p0_localSolW1p0_slodCompanionUnnorm (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    E.extendW1p0 (M.patchDomain_le_dom S) (E.localSolW1p0 (M.patchDomain_le_dom S) Vtilde hclosed
        (slodCompanionUnnorm E M S Vtilde hclosed T c)) =
      slodUnnorm E M S Vtilde hclosed T c := by
  have h2 := (localSolW1p0_sum_smul E (M.patchDomain_le_dom S) Vtilde hclosed Finset.univ c
    (fun K ↦ lodCompanion E M S Vtilde hclosed K.1)).trans ((Finset.sum_congr rfl fun K _ ↦
      congrArg (c K • ·) (lodBasisLocal_def E M S Vtilde hclosed K.1).symm).trans
      (slodCorrectionLocal_def E M S Vtilde hclosed T c).symm)
  exact (congrArg (E.extendW1p0 (M.patchDomain_le_dom S))
    ((localSolW1p0_add E (M.patchDomain_le_dom S) Vtilde hclosed _ _).trans
      (congrArg₂ (· + ·) (lodBasisLocal_def E M S Vtilde hclosed T).symm h2))).trans
    (slodUnnorm_def E M S Vtilde hclosed T c).symm

theorem extendW1p0_localSolW1p0_slodCompanion (T : {K : ι // K ∈ S})
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    E.extendW1p0 (M.patchDomain_le_dom S) (E.localSolW1p0 (M.patchDomain_le_dom S) Vtilde hclosed
        (slodCompanion E M S Vtilde hclosed T c)) =
      slodNormalized E M S Vtilde hclosed T c := by
  let a := (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹
  have h2 := ((E.extendW1p0 (M.patchDomain_le_dom S)).map_smul a _).trans
    (congrArg (a • ·) (extendW1p0_localSolW1p0_slodCompanionUnnorm E M S Vtilde hclosed T c))
  exact (congrArg (E.extendW1p0 (M.patchDomain_le_dom S))
      (localSolW1p0_smul E (M.patchDomain_le_dom S) Vtilde hclosed a
        (slodCompanionUnnorm E M S Vtilde hclosed T c))).trans
    (h2.trans (slodNormalized_def E M S Vtilde hclosed T c).symm)

section GlobalCounterpart

variable (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
  (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))

/-- Global SLOD counterpart $\theta_{\ell,T} = \mathcal{A}_h^{-1} \mathcal{E}_{\widetilde{\omega}}(
g^{\mathrm{SLOD}}_{\ell,T}) \in V_h$ (Eq. `SLOD-global-counterpart`). -/
noncomputable def slodGlobalCounterpart
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    W1p0 volume E.domain 2 :=
  ⟨(E.galerkinSolOp Vh hVh hVh_cl
      (E.extendL2 (M.patchDomain_le_dom S) (slodCompanion E M S Vtilde hclosed T c))).1,
    hVh (E.galerkinSolOp Vh hVh hVh_cl
      (E.extendL2 (M.patchDomain_le_dom S) (slodCompanion E M S Vtilde hclosed T c))).2⟩

theorem slodGlobalCounterpart_coe
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    (slodGlobalCounterpart E M S Vtilde hclosed Vh hVh hVh_cl T c : W1p volume E.domain 2) =
      (E.galerkinSolOp Vh hVh hVh_cl
        (E.extendL2 (M.patchDomain_le_dom S) (slodCompanion E M S Vtilde hclosed T c))).1 := by rfl

/-- **SLOD localization error estimate (Eq. `candidate-local-error-estimate`)**:
$\|\theta_{\ell,T} - \hat{\theta}^{\mathrm{SLOD}}_{\ell,T}\|_a \le
\frac{1 + \mathrm{diam}(\Omega)/\pi}{\sqrt{\alpha}}
\|\gamma_{\hat{\theta}^{\mathrm{SLOD}}_{\ell,T}}\|_{X_{\widetilde{\omega}}'}$. -/
theorem energyNorm_slodGlobalCounterpart_sub_slodNormalized_le
    (hrest : ∀ v ∈ Vh, W1p.restrictL (M.patchDomain_le_dom S) v ∈ Vtilde)
    (hext : ∀ u (hu : u ∈ localZeroSpace Vtilde),
      ((E.extendW1p0 (M.patchDomain_le_dom S) ⟨u, localZeroSpace_le_right Vtilde hu⟩ :
        W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    E.energyNorm ((slodGlobalCounterpart E M S Vtilde hclosed Vh hVh hVh_cl T c :
          W1p volume E.domain 2) -
        (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2)) ≤
      ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
        ‖E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
          (slodCompanion E M S Vtilde hclosed T c)‖ := by
  have heq := congrArg₂ (· - ·)
    (congrArg Subtype.val (extendW1p0_localSolW1p0_slodCompanion E M S Vtilde hclosed T c).symm)
    (slodGlobalCounterpart_coe E M S Vtilde hclosed Vh hVh hVh_cl T c)
  exact le_of_eq_of_le ((E.energyNorm_sub_comm _ _).trans (congrArg E.energyNorm heq))
    (localization_error_bound_conormalDer E (M.patchDomain_le_dom S) Vh hVh hVh_cl Vtilde
      hclosed hrest hext (slodCompanion E M S Vtilde hclosed T c))

end GlobalCounterpart

end SLODCounterpart

/-! ### Section 2: HSLOD basis functions, inter-level orthogonality, and practical stability -/

section HSLODBasisConstruction

variable {n L : ℕ} {H₀ : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  (ℋ : DyadicMeshHierarchy Ω H₀ L)

/-- Effective SLOD support set at level $\ell$: $\{T_0\}$ at $\ell = 0$ and $S_\omega$ at
$\ell > 0$. -/
def hslodSupport (ℓ : Fin (L + 1)) (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ)) : Finset (ℋ.Idx ℓ) :=
  if ℓ.1 = 0 then {T₀} else S

section HSLODFamily

variable (E : EllipticCoefficient n) (ℋ : DyadicMeshHierarchy E.domain H₀ L)
  (ℓ : Fin (L + 1)) (θ : ℋ.Idx ℓ → W1p0 volume E.domain 2)
  (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ)) (d : ℋ.Idx ℓ → ℝ)

/-- Unnormalized HSLOD basis function $\hat{\varphi}^{\mathrm{HSLOD}}_{\ell,i} \in H^1_0(\Omega)$
(Eq. `HSLOD-basis-function-definition`). -/
noncomputable def hslodUnnorm : W1p0 volume E.domain 2 :=
  if ℓ.1 = 0 then θ T₀ else ∑ T ∈ S, d T • θ T

theorem hslodUnnorm_def :
    hslodUnnorm E ℋ ℓ θ T₀ S d = if ℓ.1 = 0 then θ T₀ else ∑ T ∈ S, d T • θ T := by rfl

theorem hslodUnnorm_coe :
    (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2) =
      if ℓ.1 = 0 then (θ T₀ : W1p volume E.domain 2)
      else ∑ T ∈ S, d T • (θ T : W1p volume E.domain 2) := by
  by_cases h0 : ℓ.1 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), congrArg Subtype.val
      ((hslodUnnorm_def E ℋ ℓ θ T₀ S d).trans (ite_eq_left_iff.mpr fun h ↦ absurd h0 h))]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), congrArg Subtype.val
      ((hslodUnnorm_def E ℋ ℓ θ T₀ S d).trans (ite_eq_right_iff.mpr fun h ↦ absurd h h0)),
      submodule_coe_sum_smul (W1p0 volume E.domain 2) S d θ]

/-- Normalized HSLOD coefficients $\hat{d}_T^{(\ell,i)} =
d_T^{(\ell,i)} / \|\hat{\varphi}^{\mathrm{HSLOD}}_{\ell,i}\|_a$. -/
noncomputable def hslodNormalizedCoeff (T : ℋ.Idx ℓ) : ℝ :=
  (if ℓ.1 = 0 then (if T = T₀ then 1 else 0) else d T) /
    E.energyNorm (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2)

/-- Energy-normalized HSLOD basis function $\hat{\varphi}_{\ell,i} =
\hat{\varphi}^{\mathrm{HSLOD}}_{\ell,i} / \|\hat{\varphi}^{\mathrm{HSLOD}}_{\ell,i}\|_a$
(Eq. `HSLOD-function-normalized`). -/
noncomputable def hslodNormalized : W1p0 volume E.domain 2 :=
  (E.energyNorm (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2))⁻¹ •
    hslodUnnorm E ℋ ℓ θ T₀ S d

theorem hslodNormalized_def :
    hslodNormalized E ℋ ℓ θ T₀ S d =
      (E.energyNorm (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2))⁻¹ •
        hslodUnnorm E ℋ ℓ θ T₀ S d := by rfl

theorem hslodNormalized_coe :
    (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2) =
      (E.energyNorm (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2))⁻¹ •
        (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2) :=
  (congrArg Subtype.val (hslodNormalized_def E ℋ ℓ θ T₀ S d)).trans
    ((W1p0 volume E.domain 2).coe_smul _ _)

theorem hslodNormalized_coe_eq_sum :
    (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2) =
      ∑ T ∈ hslodSupport ℋ ℓ T₀ S,
        hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • (θ T : W1p volume E.domain 2) := by
  let a := (E.energyNorm (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2))⁻¹
  let f : ℋ.Idx ℓ → W1p volume E.domain 2 := fun T ↦
    hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • (θ T : W1p volume E.domain 2)
  by_cases h0 : ℓ.1 = 0
  · have hsup : hslodSupport ℋ ℓ T₀ S = {T₀} := ite_eq_left_iff.mpr fun h ↦ absurd h0 h
    have hun := (hslodUnnorm_coe E ℋ ℓ θ T₀ S d).trans (ite_eq_left_iff.mpr fun h ↦ absurd h0 h)
    have hcoeff : hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T₀ = a := by
      have h1 : (if ℓ.1 = 0 then (if T₀ = T₀ then (1 : ℝ) else 0) else d T₀) = 1 :=
        (ite_eq_left_iff.mpr fun h ↦ absurd h0 h).trans (ite_eq_left rfl)
      change (if ℓ.1 = 0 then (if T₀ = T₀ then (1 : ℝ) else 0) else d T₀) * a = a; rw [h1, one_mul]
    exact (hslodNormalized_coe E ℋ ℓ θ T₀ S d).trans ((congrArg₂ (· • ·) hcoeff.symm hun).trans
      ((Finset.sum_singleton f T₀).symm.trans (congrArg (Finset.sum · f) hsup.symm)))
  · have hsup : hslodSupport ℋ ℓ T₀ S = S := ite_eq_right_iff.mpr fun h ↦ absurd h h0
    have hun := (hslodUnnorm_coe E ℋ ℓ θ T₀ S d).trans (ite_eq_right_iff.mpr fun h ↦ absurd h h0)
    have hterm : ∀ T ∈ S, a • (d T • (θ T : W1p volume E.domain 2)) = f T := fun T _ ↦ by
      have hsc : a * d T = hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T := by
        change a * d T = (if ℓ.1 = 0 then (if T = T₀ then (1 : ℝ) else 0) else d T) * a
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, mul_comm]
      exact (smul_smul a (d T) _).trans (congrArg (· • (θ T : W1p volume E.domain 2)) hsc)
    exact (hslodNormalized_coe E ℋ ℓ θ T₀ S d).trans ((congrArg (a • ·) hun).trans
      (Finset.smul_sum.trans
        ((Finset.sum_congr rfl hterm).trans (congrArg (Finset.sum · f) hsup.symm))))

/-- Unit energy norm $\|\hat{\varphi}_{\ell,i}\|_a = 1$ when
$\hat{\varphi}^{\mathrm{HSLOD}}_{\ell,i} \neq 0$. -/
theorem energyNorm_hslodNormalized (hne : hslodUnnorm E ℋ ℓ θ T₀ S d ≠ 0) :
    E.energyNorm (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2) = 1 := by
  have hpos : 0 < E.energyNorm (hslodUnnorm E ℋ ℓ θ T₀ S d : W1p volume E.domain 2) :=
    lt_of_le_of_ne (E.energyNorm_nonneg _)
      (Ne.symm fun h0 ↦ hne ((E.energyNorm_eq_zero_iff _).mp h0))
  rw [hslodNormalized_coe, E.energyNorm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Global HSLOD counterpart $\varphi_{\ell,i} = \sum_{T \in S_\omega} \hat{d}_T^{(\ell,i)}
\theta_{\ell,T} \in V_h$ (Eq. `Counterpart-HSLOD-global-basis-func`). -/
noncomputable def hslodGlobalCounterpart (θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2) :
    W1p0 volume E.domain 2 :=
  ∑ T ∈ hslodSupport ℋ ℓ T₀ S, hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • θ_glob T

theorem hslodGlobalCounterpart_def (θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2) :
    hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob =
      ∑ T ∈ hslodSupport ℋ ℓ T₀ S, hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • θ_glob T := by rfl

theorem hslodGlobalCounterpart_coe (θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2) :
    (hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) =
      ∑ T ∈ hslodSupport ℋ ℓ T₀ S,
        hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • (θ_glob T : W1p volume E.domain 2) :=
  (congrArg Subtype.val (hslodGlobalCounterpart_def E ℋ ℓ θ T₀ S d θ_glob)).trans
    (submodule_coe_sum_smul (W1p0 volume E.domain 2) (hslodSupport ℋ ℓ T₀ S) _ θ_glob)

private lemma w1p_sum_sub_eq {M : Type*} [AddCommGroup M] {ι : Type*}
    (s : Finset ι) (f g : ι → M) :
    (∑ i ∈ s, f i) - (∑ i ∈ s, g i) = ∑ i ∈ s, (f i - g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, sub_self]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
        sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc, add_assoc]
      congr 1
      exact add_left_comm (∑ i ∈ s, f i) (-g a) (-(∑ i ∈ s, g i))

theorem hslodGlobalCounterpart_coe_sub_hslodNormalized_coe
    (θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2) :
    (hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
        (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2) =
      ∑ T ∈ hslodSupport ℋ ℓ T₀ S,
        hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T •
          ((θ_glob T : W1p volume E.domain 2) - (θ T : W1p volume E.domain 2)) := by
  classical
  have h1 := hslodGlobalCounterpart_coe E ℋ ℓ θ T₀ S d θ_glob
  have h2 := hslodNormalized_coe_eq_sum E ℋ ℓ θ T₀ S d
  calc (hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
          (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2)
      = (∑ T ∈ hslodSupport ℋ ℓ T₀ S,
          hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • (θ_glob T : W1p volume E.domain 2)) -
        (∑ T ∈ hslodSupport ℋ ℓ T₀ S,
          hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • (θ T : W1p volume E.domain 2)) :=
        congrArg₂ (· - ·) h1 h2
    _ = ∑ T ∈ hslodSupport ℋ ℓ T₀ S,
          (hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • (θ_glob T : W1p volume E.domain 2) -
            hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T • (θ T : W1p volume E.domain 2)) :=
        w1p_sum_sub_eq (hslodSupport ℋ ℓ T₀ S) _ _
    _ = ∑ T ∈ hslodSupport ℋ ℓ T₀ S,
          hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T •
            ((θ_glob T : W1p volume E.domain 2) - (θ T : W1p volume E.domain 2)) :=
        Finset.sum_congr rfl fun T _ ↦ (smul_sub _ _ _).symm

end HSLODFamily

/-- Exact inter-level $L^2$-orthogonality condition $\Pi_{\ell-1} u = 0$
(Eq. `Projection1-pw-for-Aorthogonality`) at level $\ell + 1$ (`ℓ : Fin L`). -/
def IsInterLevelOrthogonal (ℓ : Fin L) (u : W1p0 volume Ω 2) : Prop :=
  (ℋ.mesh ℓ.castSucc).l2Proj (W1p.value (u : W1p volume Ω 2)) = 0

theorem isInterLevelOrthogonal_smul (ℓ : Fin L) (c : ℝ) {u : W1p0 volume Ω 2}
    (hu : IsInterLevelOrthogonal ℋ ℓ u) : IsInterLevelOrthogonal ℋ ℓ (c • u) := by
  rw [IsInterLevelOrthogonal, (W1p0 volume Ω 2).coe_smul c u, ← W1p.valueL_apply, map_smul,
    W1p.valueL_apply, (ℋ.mesh ℓ.castSucc).l2Proj_smul, hu, smul_zero]

theorem isInterLevelOrthogonal_hslodNormalized_of_unnorm (E : EllipticCoefficient n)
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    (θ : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2)
    (T₀ : ℋ.Idx ℓ.succ) (S : Finset (ℋ.Idx ℓ.succ)) (d : ℋ.Idx ℓ.succ → ℝ)
    (horth : IsInterLevelOrthogonal ℋ ℓ (hslodUnnorm E ℋ ℓ.succ θ T₀ S d)) :
    IsInterLevelOrthogonal ℋ ℓ (hslodNormalized E ℋ ℓ.succ θ T₀ S d) :=
  isInterLevelOrthogonal_smul ℋ ℓ _ horth

theorem isInterLevelOrthogonal_iff_forall_cellAverage_eq_zero
    (ℓ : Fin L) (u : W1p0 volume Ω 2) :
    IsInterLevelOrthogonal ℋ ℓ u ↔
      ∀ P : ℋ.Idx ℓ.castSucc,
        (⨍ x in ((ℋ.mesh ℓ.castSucc).cell P : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (u : W1p volume Ω 2) x) = 0 := by
  rw [IsInterLevelOrthogonal, (ℋ.mesh ℓ.castSucc).l2Proj_def]
  refine ⟨fun h0 P ↦ ?_, fun hall ↦ Finset.sum_eq_zero fun P _ ↦ by rw [hall P, zero_smul]⟩
  have hin := congrArg (fun v ↦ ⟪v, (ℋ.mesh ℓ.castSucc).cellIndicator P⟫_ℝ) h0
  rw [sum_inner] at hin
  simp only [real_inner_smul_left, (ℋ.mesh ℓ.castSucc).inner_cellIndicator_eq,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inner_zero_left] at hin
  have hpow : (H₀ / (2 : ℝ) ^ (ℓ.castSucc : ℕ)) ^ (n + 1) ≠ 0 := by
    have hp := ℋ.meshSize_pos ℓ.castSucc
    rw [ℋ.meshSize_def] at hp; exact pow_ne_zero (n + 1) hp.ne'
  exact (mul_eq_zero.mp hin).resolve_right hpow

/-- Compatibility with `minEigenvalue_stiffnessMatrix_ge_of_l2Proj_eq_zero`. -/
theorem minEigenvalue_stiffnessMatrix_ge_of_isInterLevelOrthogonal (E : EllipticCoefficient n)
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : κ → W1p0 volume E.domain 2) (horth : ∀ i : κ, IsInterLevelOrthogonal ℋ ℓ (φ i)) :
    (π ^ 2 * E.alpha / 4) *
        (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ.succ φ)).minEigenvalue ≤
      (stiffnessMatrix_isHermitian E φ).minEigenvalue :=
  minEigenvalue_stiffnessMatrix_ge_of_l2Proj_eq_zero E ℋ ℓ φ horth

/-- Compatibility with `l2CondNumber_stiffnessMatrix_le_of_l2Proj_eq_zero`. -/
theorem l2CondNumber_stiffnessMatrix_le_of_isInterLevelOrthogonal (E : EllipticCoefficient n)
    (ℋ : DyadicMeshHierarchy E.domain H₀ L) (ℓ : Fin L)
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (φ : κ → W1p0 volume E.domain 2) (horth : ∀ i : κ, IsInterLevelOrthogonal ℋ ℓ (φ i))
    (hnorm : ∀ i : κ, E.energyNorm (φ i : W1p volume E.domain 2) = 1) {nOverlap : ℕ}
    (hoverlap : ∀ i : κ,
      (Finset.univ.filter fun j : κ ↦
        E.energyForm (φ i : W1p volume E.domain 2) (φ j : W1p volume E.domain 2) ≠ 0).card ≤
        nOverlap)
    (hPpos : 0 < (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ.succ φ)).minEigenvalue) :
    (stiffnessMatrix E φ).PosDef ∧
      (stiffnessMatrix E φ).l2CondNumber ≤ (4 * (nOverlap : ℝ)) / (π ^ 2 * E.alpha *
        (transpose_mul_self_isHermitian (scaledProjMatrix ℋ ℓ.succ φ)).minEigenvalue) :=
  l2CondNumber_stiffnessMatrix_le_of_l2Proj_eq_zero E ℋ ℓ φ horth hnorm hoverlap hPpos

/-- $L^2$-orthogonal projection $\widetilde{\Pi}_{\ell,\tilde{S}}$ onto
$\mathbb{Q}^0(\tilde{S})$. -/
noncomputable def submeshL2Proj (ℓ : Fin (L + 1)) (Stilde : Finset (ℋ.Idx ℓ))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
  ∑ K ∈ Stilde,
    (⨍ x in ((ℋ.mesh ℓ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))), f x) •
      (ℋ.mesh ℓ).cellIndicator K

/-- Practical HSLOD stabilization condition $\widetilde{\Pi}_\ell u = \chi_{T_i}$
(Eq. `HSLOD-Stability-Practical-Condition`). -/
def IsHSLODPracticallyStable (ℓ : Fin (L + 1)) (Stilde : Finset (ℋ.Idx ℓ))
    (Ti : ℋ.Idx ℓ) (u : W1p0 volume Ω 2) : Prop :=
  submeshL2Proj ℋ ℓ Stilde (W1p.value (u : W1p volume Ω 2)) = (ℋ.mesh ℓ).cellIndicator Ti

theorem isHSLODPracticallyStable_iff (ℓ : Fin (L + 1)) (Stilde : Finset (ℋ.Idx ℓ))
    {Ti : ℋ.Idx ℓ} (hTi : Ti ∈ Stilde) (u : W1p0 volume Ω 2) :
    IsHSLODPracticallyStable ℋ ℓ Stilde Ti u ↔
      ∀ K ∈ Stilde,
        (⨍ x in ((ℋ.mesh ℓ).cell K : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (u : W1p volume Ω 2) x) = if K = Ti then 1 else 0 := by
  rw [IsHSLODPracticallyStable, submeshL2Proj]
  have hpow : (H₀ / (2 : ℝ) ^ (ℓ : ℕ)) ^ (n + 1) ≠ 0 := by
    have hp := ℋ.meshSize_pos ℓ; rw [ℋ.meshSize_def] at hp; exact pow_ne_zero (n + 1) hp.ne'
  refine ⟨fun heq K hK ↦ ?_, fun hall ↦ ?_⟩
  · have hin := congrArg (fun v ↦ ⟪v, (ℋ.mesh ℓ).cellIndicator K⟫_ℝ) heq
    rw [sum_inner, Finset.sum_eq_single K] at hin
    · rw [real_inner_smul_left, (ℋ.mesh ℓ).inner_cellIndicator_eq,
        (ℋ.mesh ℓ).inner_cellIndicator_eq] at hin
      simp only [↓reduceIte] at hin
      by_cases hKTi : K = Ti
      · subst hKTi; simp only [↓reduceIte] at hin ⊢
        exact mul_right_cancel₀ hpow (by simpa using hin)
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hKTi h.symm))] at hin
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hKTi h))]
        exact (mul_eq_zero.mp hin).resolve_right hpow
    · exact fun J _ hJK ↦ by
        rw [real_inner_smul_left, (ℋ.mesh ℓ).inner_cellIndicator_eq,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hJK h)), mul_zero]
    · exact fun hnot ↦ absurd hK hnot
  · rw [Finset.sum_eq_single Ti (fun K hK hKTi ↦ by
        rw [hall K hK, ite_eq_right_iff.mpr (fun h ↦ False.elim (hKTi h)), zero_smul])
      (fun hnot ↦ absurd hTi hnot), hall Ti hTi]; simp

end HSLODBasisConstruction

/-! ### Section 3: Appendix B least-squares system and energy bound -/

section AppendixBLeastSquares

variable {n L : ℕ} {H₀ : ℝ} (E : EllipticCoefficient n)
  (ℋ : DyadicMeshHierarchy E.domain H₀ L)

/-- Coarse-cell projection matrix $\mathbf{Q} \in \mathbb{R}^{N_q \times N_s}$
(Appendix B, L1095) with entries $\mathbf{Q}_{P,T} = \fint_P \tilde{\theta}_T\,\mathrm{d}x$. -/
noncomputable def hslodOrthMatrix (ℓ : Fin L)
    (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (Sω : Finset (ℋ.Idx ℓ.succ))
    (θtilde : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2) :
    Matrix ((ℋ.mesh ℓ.castSucc).cellsIn ω) Sω ℝ :=
  Matrix.of fun P T ↦
    ⨍ x in ((ℋ.mesh ℓ.castSucc).cell P.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value (θtilde T.1 : W1p volume E.domain 2) x

@[simp] theorem hslodOrthMatrix_apply (ℓ : Fin L)
    (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (Sω : Finset (ℋ.Idx ℓ.succ))
    (θtilde : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2)
    (P : (ℋ.mesh ℓ.castSucc).cellsIn ω) (T : Sω) :
    hslodOrthMatrix E ℋ ℓ ω Sω θtilde P T =
      ⨍ x in ((ℋ.mesh ℓ.castSucc).cell P.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (θtilde T.1 : W1p volume E.domain 2) x := by rfl

/-- Fine-cell projection matrix $\mathbf{C} \in \mathbb{R}^{N_c \times N_s}$
(Appendix B, L1095) with entries $\mathbf{C}_{K,T} = \fint_K \tilde{\theta}_T\,\mathrm{d}x$. -/
noncomputable def hslodProjMatrix (ℓ : Fin L) (Sc Sω : Finset (ℋ.Idx ℓ.succ))
    (θtilde : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2) : Matrix Sc Sω ℝ :=
  Matrix.of fun K T ↦
    ⨍ x in ((ℋ.mesh ℓ.succ).cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value (θtilde T.1 : W1p volume E.domain 2) x

@[simp] theorem hslodProjMatrix_apply (ℓ : Fin L) (Sc Sω : Finset (ℋ.Idx ℓ.succ))
    (θtilde : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2) (K : Sc) (T : Sω) :
    hslodProjMatrix E ℋ ℓ Sc Sω θtilde K T =
      ⨍ x in ((ℋ.mesh ℓ.succ).cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value (θtilde T.1 : W1p volume E.domain 2) x := by rfl

/-- Exact SLOD projection coefficients in $\mathbf{C}$ (Appendix B, L1092–1095):
for $\tilde{\theta}_T = \tilde{\theta}^{\mathrm{SLOD}}_{\ell,T}$, $\mathbf{C}_{K,T} = 1$ if
$K = T$, $c_K^{(T)}$ if $K \in \widetilde{S}_T \setminus \{T\}$, and $0$ otherwise. -/
theorem hslodProjMatrix_apply_slodUnnorm (ℓ : Fin L) (Sc Sω : Finset (ℋ.Idx ℓ.succ))
    (slodPatch : ℋ.Idx ℓ.succ → Finset (ℋ.Idx ℓ.succ)) (hmem : ∀ T, T ∈ slodPatch T)
    (Vtilde : ∀ T, Submodule ℝ (W1p volume ((ℋ.mesh ℓ.succ).patchDomain (slodPatch T)) 2))
    (hclosed : ∀ T,
      IsClosed (Vtilde T : Set (W1p volume ((ℋ.mesh ℓ.succ).patchDomain (slodPatch T)) 2)))
    (c : ∀ T, {K : {K : ℋ.Idx ℓ.succ // K ∈ slodPatch T} // K ≠ ⟨T, hmem T⟩} → ℝ)
    (hD : ∀ T ∈ Sω,
      (lodSchurMatrix E (ℋ.mesh ℓ.succ) (slodPatch T) (Vtilde T) (hclosed T)).PosDef)
    (K : Sc) (T : Sω) :
    hslodProjMatrix E ℋ ℓ Sc Sω
        (fun J ↦ slodUnnorm E (ℋ.mesh ℓ.succ) (slodPatch J) (Vtilde J) (hclosed J)
          ⟨J, hmem J⟩ (c J)) K T =
      if hK : K.1 ∈ slodPatch T.1 then
        if hne : (⟨K.1, hK⟩ : {J // J ∈ slodPatch T.1}) ≠ ⟨T.1, hmem T.1⟩ then
          c T.1 ⟨⟨K.1, hK⟩, hne⟩
        else 1
      else 0 := by
  let M := ℋ.mesh ℓ.succ
  have hpow : (H₀ / (2 : ℝ) ^ (ℓ.succ : ℕ)) ^ (n + 1) ≠ 0 := by
    have hp := ℋ.meshSize_pos ℓ.succ; rw [ℋ.meshSize_def] at hp; exact pow_ne_zero (n + 1) hp.ne'
  rw [hslodProjMatrix_apply]
  change (⨍ x in (M.cell K.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      W1p.value (slodUnnorm E M (slodPatch T.1) (Vtilde T.1) (hclosed T.1)
        ⟨T.1, hmem T.1⟩ (c T.1) : W1p volume E.domain 2) x) = _
  rw [setAverage_eq, smul_eq_mul, M.volume_real_cell K.1, ← M.inner_cellIndicator_eq_setIntegral,
    ← M.inner_l2Proj_cellIndicator, l2Proj_slodUnnorm E M (slodPatch T.1) (Vtilde T.1)
      (hclosed T.1) (hD T.1 T.2) ⟨T.1, hmem T.1⟩ (c T.1), inner_add_left, sum_inner]
  simp only [real_inner_smul_left, M.inner_cellIndicator_eq]
  by_cases hK : K.1 ∈ slodPatch T.1
  · rw [dite_eq_left hK]
    by_cases hne : (⟨K.1, hK⟩ : {J // J ∈ slodPatch T.1}) ≠ ⟨T.1, hmem T.1⟩
    · have hKT : T.1 ≠ K.1 := fun h ↦ hne (Subtype.ext h.symm)
      rw [dite_eq_left hne, ite_eq_right_iff.mpr (fun h ↦ False.elim (hKT h)), zero_add,
        Finset.sum_eq_single ⟨⟨K.1, hK⟩, hne⟩]
      · simp only [↓reduceIte]; field_simp [hpow]
      · exact fun J _ hJ ↦ by
          have hne' : (J.1 : ℋ.Idx ℓ.succ) ≠ K.1 := fun h ↦ hJ (Subtype.ext (Subtype.ext h))
          rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne' h)), mul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
    · have hKT : T.1 = K.1 := (congrArg Subtype.val (not_ne_iff.mp hne)).symm
      rw [dite_eq_right hne, ite_eq_left hKT, Finset.sum_eq_zero, add_zero, inv_mul_cancel₀ hpow]
      exact fun J _ ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (J.2 (Subtype.ext (h.trans hKT.symm)))),
          mul_zero]
  · have hKT : T.1 ≠ K.1 := fun h ↦ hK (h ▸ hmem T.1)
    rw [dite_eq_right hK, ite_eq_right_iff.mpr (fun h ↦ False.elim (hKT h)), zero_add,
      Finset.sum_eq_zero, mul_zero]
    intro J _
    have hJK : (J.1 : ℋ.Idx ℓ.succ) ≠ K.1 := fun h ↦ hK (h ▸ J.1.2)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hJK h)), mul_zero]

private lemma cellAverage_sum_sub_eq_mulVec {ℓ : Fin L} {κ : Type*} (S : Finset κ)
    (θtilde : κ → W1p0 volume E.domain 2) (dtilde : κ → ℝ) (C : ℋ.Idx ℓ.castSucc) :
    (⨍ x in ((ℋ.mesh ℓ.castSucc).cell C : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value ((∑ T ∈ S, dtilde T • θtilde T : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) x) =
      ∑ T ∈ S, dtilde T *
        (⨍ x in ((ℋ.mesh ℓ.castSucc).cell C : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (θtilde T : W1p volume E.domain 2) x) := by
  have hval := (congrArg W1p.value (submodule_coe_sum_smul (W1p0 volume E.domain 2) S dtilde
    θtilde)).trans (w1p_value_sum_smul S dtilde _)
  rw [cellAverage_lp_eq_inv_vol_mul_inner ℋ ℓ.castSucc C, hval, sum_inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [real_inner_smul_left, cellAverage_lp_eq_inv_vol_mul_inner ℋ ℓ.castSucc C]; ring

private lemma cellAverage_sum_subtype_eq {ℓ : Fin L} (Sω : Finset (ℋ.Idx ℓ.succ))
    (θtilde : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2) (dtilde : Sω → ℝ)
    (C : ℋ.Idx ℓ.castSucc) :
    (⨍ x in ((ℋ.mesh ℓ.castSucc).cell C : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        W1p.value ((∑ T : Sω, dtilde T • θtilde T.1 : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) x) =
      ∑ T : Sω, dtilde T *
        (⨍ x in ((ℋ.mesh ℓ.castSucc).cell C : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value (θtilde T.1 : W1p volume E.domain 2) x) := by
  have hcoe := submodule_coe_sum_smul (W1p0 volume E.domain 2) Finset.univ dtilde
    (fun T : Sω ↦ θtilde T.1)
  have hval : W1p.value (∑ T : Sω, dtilde T • (θtilde T.1 : W1p volume E.domain 2)) =
      ∑ T : Sω, dtilde T • W1p.value (θtilde T.1 : W1p volume E.domain 2) :=
    w1p_value_sum_smul Finset.univ dtilde (fun T : Sω ↦ (θtilde T.1 : W1p volume E.domain 2))
  rw [cellAverage_lp_eq_inv_vol_mul_inner ℋ ℓ.castSucc C,
    congrArg W1p.value hcoe, hval, sum_inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [real_inner_smul_left, cellAverage_lp_eq_inv_vol_mul_inner ℋ ℓ.castSucc C]; ring

/-- Inter-level orthogonality equivalence $\mathbf{Q}\tilde{\mathbf{d}}^{(i)} = 0 \iff
\Pi_{\ell-1}\bigl(\sum_{T \in S_\omega} \tilde{d}_T^{(i)} \tilde{\theta}_T\bigr) = 0$
(Appendix B, L1095). -/
theorem hslodOrthMatrix_mulVec_eq_zero_iff (ℓ : Fin L) (S₀ : Finset (ℋ.Idx ℓ.castSucc))
    (Sω : Finset (ℋ.Idx ℓ.succ)) (θtilde : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2)
    (hsupp : ∀ T ∈ Sω, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ ((ℋ.mesh ℓ.castSucc).patchDomain S₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (θtilde T : W1p volume E.domain 2) x = 0)
    (dtilde : Sω → ℝ) :
    hslodOrthMatrix E ℋ ℓ ((ℋ.mesh ℓ.castSucc).patchDomain S₀) Sω θtilde *ᵥ dtilde = 0 ↔
      IsInterLevelOrthogonal ℋ ℓ (∑ T : Sω, dtilde T • θtilde T.1) := by
  let ω := (ℋ.mesh ℓ.castSucc).patchDomain S₀
  have hcell : ∀ P : (ℋ.mesh ℓ.castSucc).cellsIn ω,
      (hslodOrthMatrix E ℋ ℓ ω Sω θtilde *ᵥ dtilde) P =
        ⨍ x in ((ℋ.mesh ℓ.castSucc).cell P.1 : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          W1p.value ((∑ T : Sω, dtilde T • θtilde T.1 : W1p0 volume E.domain 2) :
            W1p volume E.domain 2) x := fun P ↦ by
    rw [cellAverage_sum_subtype_eq E ℋ Sω θtilde dtilde P.1]
    simp only [Matrix.mulVec, dotProduct, hslodOrthMatrix_apply]
    exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
  rw [isInterLevelOrthogonal_iff_forall_cellAverage_eq_zero]
  refine ⟨fun hQ P ↦ ?_, fun hall ↦ by ext P; rw [Pi.zero_apply, hcell P]; exact hall P.1⟩
  by_cases hP : P ∈ (ℋ.mesh ℓ.castSucc).cellsIn ω
  · have h0 := congrFun hQ ⟨P, hP⟩; rw [Pi.zero_apply, hcell ⟨P, hP⟩] at h0; exact h0
  · have hnotS₀ : P ∉ S₀ := by rwa [← (ℋ.mesh ℓ.castSucc).cellsIn_patchDomain S₀]
    have hdisj := (ℋ.mesh ℓ.castSucc).disjoint_cell_patchDomain_of_notMem hnotS₀
    rw [cellAverage_sum_subtype_eq E ℋ Sω θtilde dtilde P]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    have hae : (W1p.value (θtilde T.1 : W1p volume E.domain 2) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[
          volume.restrict ((ℋ.mesh ℓ.castSucc).cell P :
            Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          ((ℋ.mesh ℓ.castSucc).cell_subset_dom P) (hsupp T.1 T.2),
        ae_restrict_mem ((ℋ.mesh ℓ.castSucc).cell P).isOpen.measurableSet] with x hx hxP
      exact hx (Set.disjoint_left.mp hdisj hxP)
    rw [setAverage_eq, integral_congr_ae hae, integral_zero, smul_zero, mul_zero]

/-- Kernel-basis parametrization $\tilde{\mathbf{d}} = \mathbf{K}\mathbf{y}$ with
$\mathbf{Q}\mathbf{K} = 0$ implies inter-level orthogonality (Appendix B, L1095). -/
theorem isInterLevelOrthogonal_of_orthMatrix_mul_eq_zero (ℓ : Fin L)
    (S₀ : Finset (ℋ.Idx ℓ.castSucc)) (Sω : Finset (ℋ.Idx ℓ.succ))
    (θtilde : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2)
    (hsupp : ∀ T ∈ Sω, ∀ᵐ x ∂volume.restrict E.domSet,
      x ∉ ((ℋ.mesh ℓ.castSucc).patchDomain S₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        W1p.value (θtilde T : W1p volume E.domain 2) x = 0)
    {κ_K : Type*} [Fintype κ_K] (K : Matrix Sω κ_K ℝ)
    (hQK : hslodOrthMatrix E ℋ ℓ ((ℋ.mesh ℓ.castSucc).patchDomain S₀) Sω θtilde * K = 0)
    (y : κ_K → ℝ) :
    IsInterLevelOrthogonal ℋ ℓ (∑ T : Sω, (K *ᵥ y) T • θtilde T.1) := by
  rw [← hslodOrthMatrix_mulVec_eq_zero_iff E ℋ ℓ S₀ Sω θtilde hsupp, Matrix.mulVec_mulVec,
    hQK, Matrix.zero_mulVec]

/-- Normal-equation characterization of $\min_{\mathbf{y}} \|\mathbf{C}\mathbf{K}\mathbf{y} -
\mathbf{e}_{T_i}\|_2$ (Eqs. `HSLOD-conditions-discrete-version`–`d-coeffs-lsqr-solution`). -/
theorem hslod_lsqr_normal_eq_iff {Sc Sω κ_K : Type*} [Fintype Sc] [Fintype Sω] [Fintype κ_K]
    [DecidableEq Sc] [DecidableEq κ_K] (C : Matrix Sc Sω ℝ) (K : Matrix Sω κ_K ℝ)
    (Ti : Sc) (y : κ_K → ℝ) :
    (C * K).IsLeastSquaresSol (WithLp.toLp 2 (Pi.single Ti 1)) (WithLp.toLp 2 y) ↔
      ((C * K)ᵀ * (C * K)) *ᵥ y = (C * K)ᵀ *ᵥ Pi.single Ti 1 := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Unique normal-equation solution
$\mathbf{y} = ((\mathbf{C}\mathbf{K})^T \mathbf{C}\mathbf{K})^{-1}
(\mathbf{C}\mathbf{K})^T \mathbf{e}_{T_i}$ (Eq. `d-coeffs-lsqr-solution`). -/
theorem hslod_lsqr_unique_of_posDef {Sc Sω κ_K : Type*} [Fintype Sc] [Fintype Sω] [Fintype κ_K]
    [DecidableEq Sc] [DecidableEq κ_K] (C : Matrix Sc Sω ℝ) (K : Matrix Sω κ_K ℝ)
    (hCK : ((C * K)ᵀ * (C * K)).PosDef) (Ti : Sc) (y : κ_K → ℝ) :
    (C * K).IsLeastSquaresSol (WithLp.toLp 2 (Pi.single Ti 1)) (WithLp.toLp 2 y) ↔
      y = ((C * K)ᵀ * (C * K))⁻¹ *ᵥ ((C * K)ᵀ *ᵥ Pi.single Ti 1) := by
  rw [hslod_lsqr_normal_eq_iff]
  let A : Matrix κ_K κ_K ℝ := (C * K)ᵀ * (C * K)
  let rhs : κ_K → ℝ := (C * K)ᵀ *ᵥ Pi.single Ti 1
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hCK.det_pos.ne'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : A⁻¹ *ᵥ (A *ᵥ y) = A⁻¹ *ᵥ rhs := congrArg (A⁻¹ *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec] at h1
    exact h1
  · have h1 : A *ᵥ (A⁻¹ *ᵥ rhs) = A *ᵥ y := (congrArg (A *ᵥ ·) h).symm
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec] at h1
    exact h1.symm

/-- Energy-norm bound on unnormalized HSLOD basis functions (Eq. `HSLOD-energy-norm-bound-appdx`):
$\|\hat{\varphi}^{\mathrm{HSLOD}}_{\ell,i}\|_a \le C_\dagger N_s H_\ell^{\frac{d}{2}-1}$. -/
theorem energyNorm_hslodUnnorm_le (ℓ : Fin L) (θ : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2)
    (T₀ : ℋ.Idx ℓ.succ) (S : Finset (ℋ.Idx ℓ.succ)) (d : ℋ.Idx ℓ.succ → ℝ)
    (hnorm : ∀ T ∈ S, E.energyNorm (θ T : W1p volume E.domain 2) = 1) {C_dagger : ℝ}
    (hd : ∀ T ∈ S, |d T| ≤ C_dagger * (ℋ.meshSize ℓ.succ) ^ (((n + 1 : ℝ) / 2) - 1)) :
    E.energyNorm (hslodUnnorm E ℋ ℓ.succ θ T₀ S d : W1p volume E.domain 2) ≤
      C_dagger * (S.card : ℝ) * (ℋ.meshSize ℓ.succ) ^ (((n + 1 : ℝ) / 2) - 1) :=
  (congrArg E.energyNorm ((hslodUnnorm_coe E ℋ ℓ.succ θ T₀ S d).trans
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero ℓ.1)))).trans_le
    (energyNorm_sum_smul_le_of_normalized E S (fun T ↦ (θ T : W1p volume E.domain 2)) d hnorm hd)

end AppendixBLeastSquares

/-! ### Section 4: Coefficient norm bound and Lemma 3.5 -/

section HSLODLocalizationError

variable {n L : ℕ} {H₀ : ℝ} (E : EllipticCoefficient n)
  (ℋ : DyadicMeshHierarchy E.domain H₀ L)

/-- Normalized HSLOD coefficient vector $\hat{\mathbf{d}}^{(\ell,i)} \in
\mathbb{R}^{S_{\mathrm{eff}}}$. -/
noncomputable def hslodCoeffVector (ℓ : Fin (L + 1)) (θ : ℋ.Idx ℓ → W1p0 volume E.domain 2)
    (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ)) (d : ℋ.Idx ℓ → ℝ) :
    EuclideanSpace ℝ (hslodSupport ℋ ℓ T₀ S) :=
  WithLp.toLp 2 (fun T : hslodSupport ℋ ℓ T₀ S ↦ hslodNormalizedCoeff E ℋ ℓ θ T₀ S d T.1)

/-- **Coefficient norm bound (Section 3.2, L544–546)**:
$\|\hat{\mathbf{d}}^{(\ell,i)}\|_2 \le \lambda_{\min}(\hat{\mathbb{A}}^{(\omega_{J_i})})^{-1/2} =
\sqrt{\kappa(\hat{\mathbb{A}}^{(\omega_{J_i})}) /
\lambda_{\max}(\hat{\mathbb{A}}^{(\omega_{J_i})})}$. -/
theorem hslod_coeff_norm_le_inv_sqrt_minEigenvalue (ℓ : Fin L)
    (θ : ℋ.Idx ℓ.succ → W1p0 volume E.domain 2)
    (T₀ : ℋ.Idx ℓ.succ) (S : Finset (ℋ.Idx ℓ.succ)) (d : ℋ.Idx ℓ.succ → ℝ)
    (hS : S.Nonempty) (hne : hslodUnnorm E ℋ ℓ.succ θ T₀ S d ≠ 0)
    (hA : (stiffnessMatrix E (fun T : S ↦ θ T.1)).PosDef) :
    let _inst : Nonempty S := hS.to_subtype
    ‖WithLp.toLp 2 (fun T : S ↦ hslodNormalizedCoeff E ℋ ℓ.succ θ T₀ S d T.1)‖ ≤
        1 / Real.sqrt hA.isHermitian.minEigenvalue ∧
      1 / Real.sqrt hA.isHermitian.minEigenvalue =
        Real.sqrt ((stiffnessMatrix E (fun T : S ↦ θ T.1)).l2CondNumber /
          hA.isHermitian.maxEigenvalue) := by
  let _inst : Nonempty S := hS.to_subtype
  have hsup : hslodSupport ℋ ℓ.succ T₀ S = S :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero ℓ.1)
  have hsum :
      ∑ T : S, hslodNormalizedCoeff E ℋ ℓ.succ θ T₀ S d T.1 • (θ T.1 : W1p volume E.domain 2) =
        (hslodNormalized E ℋ ℓ.succ θ T₀ S d : W1p volume E.domain 2) :=
    (Finset.sum_coe_sort S (fun T ↦
      hslodNormalizedCoeff E ℋ ℓ.succ θ T₀ S d T • (θ T : W1p volume E.domain 2))).trans
      ((congrArg (fun s ↦ ∑ T ∈ s,
        hslodNormalizedCoeff E ℋ ℓ.succ θ T₀ S d T • (θ T : W1p volume E.domain 2)) hsup.symm).trans
        (hslodNormalized_coe_eq_sum E ℋ ℓ.succ θ T₀ S d).symm)
  exact norm_coeff_le_inv_sqrt_minEigenvalue E hA
    ((congrArg E.energyNorm hsum).trans (energyNorm_hslodNormalized E ℋ ℓ.succ θ T₀ S d hne))

/-- Single-function HSLOD localization error bound from local SLOD counterpart estimates:
$\|\varphi_{\ell,i} - \hat{\varphi}_{\ell,i}\|_a \le
\frac{(1 + \mathrm{diam}(\Omega)/\pi)\sqrt{N_E}}{\sqrt{\alpha}} \zeta_{\mathrm{loc}}
\sigma_{\mathrm{loc}}$. -/
theorem hslod_localization_error_le_local (ℓ : Fin (L + 1))
    (θ θ_glob : ℋ.Idx ℓ → W1p0 volume E.domain 2)
    (T₀ : ℋ.Idx ℓ) (S : Finset (ℋ.Idx ℓ)) (d : ℋ.Idx ℓ → ℝ)
    {N_E : ℕ} {ζ_loc σ_loc : ℝ} (_hζ : 0 ≤ ζ_loc) (hσ : 0 ≤ σ_loc)
    (hcard : (hslodSupport ℋ ℓ T₀ S).card ≤ N_E)
    (hcoeff : ‖hslodCoeffVector E ℋ ℓ θ T₀ S d‖ ≤ ζ_loc)
    (hloc : ∀ T ∈ hslodSupport ℋ ℓ T₀ S,
      E.energyNorm ((θ_glob T : W1p volume E.domain 2) - (θ T : W1p volume E.domain 2)) ≤
        ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) * σ_loc) :
    E.energyNorm ((hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
        (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2)) ≤
      (((1 + Metric.diam E.domSet / π) * Real.sqrt (N_E : ℝ)) / Real.sqrt E.alpha) *
        ζ_loc * σ_loc := by
  let S_eff := hslodSupport ℋ ℓ T₀ S
  let dhat := hslodNormalizedCoeff E ℋ ℓ θ T₀ S d
  let cPF := (1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha
  have hcPF : 0 ≤ cPF := div_nonneg (add_nonneg zero_le_one
    (div_nonneg Metric.diam_nonneg Real.pi_pos.le)) (Real.sqrt_nonneg _)
  have htri :
      E.energyNorm ((hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
          (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2)) ≤
        ∑ T ∈ S_eff, |dhat T| *
          E.energyNorm ((θ_glob T : W1p volume E.domain 2) - (θ T : W1p volume E.domain 2)) :=
    ((congrArg E.energyNorm
      (hslodGlobalCounterpart_coe_sub_hslodNormalized_coe E ℋ ℓ θ T₀ S d θ_glob)).trans_le
      (E.energyNorm_sum_le S_eff _)).trans_eq
      (Finset.sum_congr rfl fun T _ ↦ E.energyNorm_smul _ _)
  have hsum_le :
      ∑ T ∈ S_eff, |dhat T| *
          E.energyNorm ((θ_glob T : W1p volume E.domain 2) - (θ T : W1p volume E.domain 2)) ≤
        (cPF * σ_loc) * ∑ T ∈ S_eff, |dhat T| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun T hT ↦ ?_; rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hloc T hT) (abs_nonneg _)
  have hcs : ∑ T ∈ S_eff, |dhat T| ≤ Real.sqrt (N_E : ℝ) * ζ_loc :=
    (sum_abs_le_sqrt_card_mul_norm S_eff dhat).trans (mul_le_mul
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard)) hcoeff (norm_nonneg _) (Real.sqrt_nonneg _))
  calc E.energyNorm ((hslodGlobalCounterpart E ℋ ℓ θ T₀ S d θ_glob : W1p volume E.domain 2) -
          (hslodNormalized E ℋ ℓ θ T₀ S d : W1p volume E.domain 2))
      ≤ (cPF * σ_loc) * ∑ T ∈ S_eff, |dhat T| := htri.trans hsum_le
    _ ≤ (cPF * σ_loc) * (Real.sqrt (N_E : ℝ) * ζ_loc) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg hcPF hσ)
    _ = (((1 + Metric.diam E.domSet / π) * Real.sqrt (N_E : ℝ)) / Real.sqrt E.alpha) *
          ζ_loc * σ_loc := by dsimp [cPF]; ring

/-- **Lemma 3.5 (`Lemma-error-estimate-localization-more-stable`)**:
uniform HSLOD energy-norm localization error estimate
$$\|\varphi_{\ell,i} - \hat{\varphi}_{\ell,i}\|_a \le
\frac{(1 + \mathrm{diam}(\Omega)/\pi)\sqrt{N_E}}{\sqrt{\alpha}} \zeta \sigma$$
across all levels $\ell \in \{0,\ldots,L\}$ and basis indices $i \in \{1,\ldots,N_\ell^b\}$. -/
theorem hslod_localization_error_le
    (slodPatch : ∀ ℓ : Fin (L + 1), ℋ.Idx ℓ → Finset (ℋ.Idx ℓ)) (hmem : ∀ ℓ T, T ∈ slodPatch ℓ T)
    (Vtilde : ∀ ℓ (T : ℋ.Idx ℓ),
      Submodule ℝ (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2))
    (hclosed : ∀ ℓ (T : ℋ.Idx ℓ),
      IsClosed (Vtilde ℓ T : Set (W1p volume ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) 2)))
    (Vh : Submodule ℝ (W1p volume E.domain 2)) (hVh : Vh ≤ W1p0 volume E.domain 2)
    (hVh_cl : IsClosed (Vh : Set (W1p volume E.domain 2)))
    (c : ∀ ℓ (T : ℋ.Idx ℓ),
      {K : {K : ℋ.Idx ℓ // K ∈ slodPatch ℓ T} // K ≠ ⟨T, hmem ℓ T⟩} → ℝ)
    (T₀ : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ)
    (S : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → Finset (ℋ.Idx ℓ))
    (d : ∀ ℓ : Fin (L + 1), Fin (ℋ.levelBasisCount ℓ) → ℋ.Idx ℓ → ℝ)
    (hrest : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        ∀ v ∈ Vh, W1p.restrictL ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T)) v ∈ Vtilde ℓ T)
    (hext : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        ∀ u (hu : u ∈ localZeroSpace (Vtilde ℓ T)),
          ((E.extendW1p0 ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
            ⟨u, localZeroSpace_le_right (Vtilde ℓ T) hu⟩ :
            W1p0 volume E.domain 2) : W1p volume E.domain 2) ∈ Vh)
    {N_E : ℕ} {ζ σ : ℝ} (hζ : 0 ≤ ζ) (hσ : 0 ≤ σ)
    (hcard : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      (hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i)).card ≤ N_E)
    (hcoeff : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ‖hslodCoeffVector E ℋ ℓ (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T)
        (Vtilde ℓ T) (hclosed ℓ T) ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i)‖ ≤ ζ)
    (hconorm : ∀ ℓ (i : Fin (ℋ.levelBasisCount ℓ)),
      ∀ T ∈ hslodSupport ℋ ℓ (T₀ ℓ i) (S ℓ i),
        let _instS : SeminormedAddCommGroup
            (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) (Vtilde ℓ T)) :=
          inferInstance
        let _instN : NormedSpace ℝ
            (TraceSpace ((ℋ.mesh ℓ).patchDomain (slodPatch ℓ T)) (Vtilde ℓ T)) :=
          inferInstance
        ‖E.conormalFunctional ((ℋ.mesh ℓ).patchDomain_le_dom (slodPatch ℓ T))
          (Vtilde ℓ T) (hclosed ℓ T)
          (slodCompanion E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
            ⟨T, hmem ℓ T⟩ (c ℓ T))‖ ≤ σ)
    (ℓ : Fin (L + 1)) (i : Fin (ℋ.levelBasisCount ℓ)) :
    E.energyNorm ((hslodGlobalCounterpart E ℋ ℓ
        (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
          ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i)
        (fun T ↦ slodGlobalCounterpart E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
          Vh hVh hVh_cl ⟨T, hmem ℓ T⟩ (c ℓ T)) : W1p volume E.domain 2) -
      (hslodNormalized E ℋ ℓ
        (fun T ↦ slodNormalized E (ℋ.mesh ℓ) (slodPatch ℓ T) (Vtilde ℓ T) (hclosed ℓ T)
          ⟨T, hmem ℓ T⟩ (c ℓ T)) (T₀ ℓ i) (S ℓ i) (d ℓ i) : W1p volume E.domain 2)) ≤
      (((1 + Metric.diam E.domSet / π) * Real.sqrt (N_E : ℝ)) / Real.sqrt E.alpha) * ζ * σ :=
  hslod_localization_error_le_local E ℋ ℓ _ _ (T₀ ℓ i) (S ℓ i) (d ℓ i) hζ hσ
    (hcard ℓ i) (hcoeff ℓ i) fun T hT ↦
      (energyNorm_slodGlobalCounterpart_sub_slodNormalized_le E (ℋ.mesh ℓ) (slodPatch ℓ T)
        (Vtilde ℓ T) (hclosed ℓ T) Vh hVh hVh_cl (hrest ℓ i T hT) (hext ℓ i T hT)
        ⟨T, hmem ℓ T⟩ (c ℓ T)).trans
        (mul_le_mul_of_nonneg_left (hconorm ℓ i T hT) (div_nonneg
          (add_nonneg zero_le_one (div_nonneg Metric.diam_nonneg Real.pi_pos.le))
          (Real.sqrt_nonneg _)))

end HSLODLocalizationError

end Papers.arxiv_2407_18671
