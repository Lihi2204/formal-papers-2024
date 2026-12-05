module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Brantley Vose, "Recovering
   a group from few orbits", arXiv:2411.17434v1, https://arxiv.org/abs/2411.17434v1 (2024 preprint;
   journal version DOI: https://doi.org/10.1016/j.acha.2025.101836). Original preprint copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17434.MultiOrbit
public import Papers.arxiv_2411_17434.OrbitSpanEquiv

/-!
# Concrete Group Recovery from Generic Orbits

Formalization of Corollary 3.5 (`\label{cor.near-opt generic recovery}`) from Section 3.2
(*Linearly extending the action*) of *Recovering a group from few orbits* (`arXiv:2411.17434`) by
Dustin G. Mixon and Brantley Vose:

1. **Failure of concrete recovery below the multiplicity threshold
   (`\label{item.determine repn a}`)**:
   when `k` fails `SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k`, every
   `k`-tuple `v : Fin k → V` spans a `G`-invariant subspace `S` of codimension `≥ r`, and by
   constructing an alternative finite subgroup `H ≤ (V ≃ₗᵢ[F] V)` agreeing with `G` on `S` and
   differing on `Sᗮ` (via Weyl's unitary trick applied to a minimum-dimension nontrivial
   representation of `G`), `H ≠ G` realizes the exact same `k` orbits
   (`MulAction.orbit H (v i) = MulAction.orbit G (v i)` for all `i`)
   (`exists_ne_subgroup_same_orbits_of_not_threshold`).
2. **Concrete group recovery above the thresholds (`\label{item.determine repn b}`)**:
   when `complexExtDegree F ≤ k` and
   `SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k`, for generic
   `v : Fin k → V`:
   - `G` acts trivially on `(Submodule.span F (multiOrbitUnion G v))ᗮ`
     (`generic_orthogonal_trivial_of_threshold`),
   - an element `M : V ≃ₗᵢ[F] V` belongs to `G` if and only if `M` preserves `multiOrbitUnion G v`
     and fixes `(Submodule.span F (multiOrbitUnion G v))ᗮ` pointwise
     (`generic_mem_subgroup_iff_orbit_and_orthogonal`), and
   - any finite subgroup `H ≤ (V ≃ₗᵢ[F] V)` with the same `k` orbits as `G` on `v` that acts
     trivially on `(Submodule.span F (multiOrbitUnion G v))ᗮ` equals `G`
     (`generic_subgroup_eq_of_orbits_eq`).

## Main declarations

- Corollary 3.5(a):
  `Papers.arxiv_2411_17434.exists_ne_subgroup_same_orbits_of_not_threshold`.
- Corollary 3.5(b):
  `Papers.arxiv_2411_17434.generic_orthogonal_trivial_of_threshold`,
  `Papers.arxiv_2411_17434.generic_mem_subgroup_iff_orbit_and_orthogonal`,
  `Papers.arxiv_2411_17434.generic_subgroup_eq_of_orbits_eq`,
  `Papers.arxiv_2411_17434.forall_subgroup_generic_eq_of_orbits_eq`,
  `Papers.arxiv_2411_17434.concreteRecovery_nonvacuous_complex`.

## Source correspondence

- Section 3.2 (`\label{cor.near-opt generic recovery}`):
  - Part (a) (`\label{item.determine repn a}`):
    `exists_ne_subgroup_same_orbits_of_not_threshold`.
  - Part (b) (`\label{item.determine repn b}`):
    `generic_orthogonal_trivial_of_threshold`, `generic_mem_subgroup_iff_orbit_and_orthogonal`,
    `generic_subgroup_eq_of_orbits_eq`, `forall_subgroup_generic_eq_of_orbits_eq`.
-/

@[expose] public section

open Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2411_17434

/-! ### 1. Orthogonal Complement Invariance and Block-Diagonal Isometric Actions -/

section OrthogonalActions

variable {F V : Type*} [RCLike F] [NormedAddCommGroup V] [InnerProductSpace F V]
  [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private lemma multiOrbitUnion_span_smul_mem (G : Subgroup (V ≃ₗᵢ[F] V)) {k : ℕ}
    (v : Fin k → V) (g : G) {x : V} (hx : x ∈ Submodule.span F (multiOrbitUnion G v)) :
    g • x ∈ Submodule.span F (multiOrbitUnion G v) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    apply Submodule.subset_span
    rw [mem_multiOrbitUnion_iff] at hy ⊢
    obtain ⟨i, h, rfl⟩ := hy
    exact ⟨i, g * h, (mul_smul g h (v i)).symm⟩
  | zero => simp
  | add a b _ _ iha ihb =>
    rw [smul_add]
    exact Submodule.add_mem _ iha ihb
  | smul c a _ iha =>
    rw [smul_comm]
    exact Submodule.smul_mem _ c iha

omit [FiniteDimensional F V] in
private lemma multiOrbitUnion_span_orthogonal_smul_mem (G : Subgroup (V ≃ₗᵢ[F] V)) {k : ℕ}
    (v : Fin k → V) (g : G) {y : V}
    (hy : y ∈ (Submodule.span F (multiOrbitUnion G v))ᗮ) :
    g • y ∈ (Submodule.span F (multiOrbitUnion G v))ᗮ := by
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro s hs
  have hsinv : g⁻¹ • s ∈ Submodule.span F (multiOrbitUnion G v) :=
    multiOrbitUnion_span_smul_mem G v g⁻¹ hs
  have h1 : ⟪g.1 (g⁻¹.1 s), g.1 y⟫_F = ⟪g⁻¹.1 s, y⟫_F := g.1.inner_map_map (g⁻¹.1 s) y
  have h2 : g.1 (g⁻¹.1 s) = s := by
    change (g * g⁻¹).1 s = s
    simp
  rw [h2] at h1
  exact h1.trans (hy (g⁻¹ • s) hsinv)

omit [FiniteDimensional F V] in
private noncomputable def restrictSubmoduleIsometry (G : Subgroup (V ≃ₗᵢ[F] V))
    (S : Submodule F V) (hS : ∀ g : G, ∀ s ∈ S, g • s ∈ S) (g : G) :
    S ≃ₗᵢ[F] S where
  toFun s := ⟨g • s.1, hS g s.1 s.2⟩
  invFun s := ⟨g⁻¹ • s.1, hS g⁻¹ s.1 s.2⟩
  left_inv s := by
    apply Subtype.ext
    change (g⁻¹ * g) • s.1 = s.1
    simp
  right_inv s := by
    apply Subtype.ext
    change (g * g⁻¹) • s.1 = s.1
    simp
  map_add' s₁ s₂ := by
    apply Subtype.ext
    exact smul_add g s₁.1 s₂.1
  map_smul' c s := by
    apply Subtype.ext
    exact smul_comm g c s.1
  norm_map' s := g.1.norm_map s.1

private lemma starProjection_orthogonal_eq_zero_of_mem (S : Submodule F V) {s : V} (hs : s ∈ S) :
    Sᗮ.starProjection s = 0 := by
  have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := S) s
  rw [Submodule.starProjection_eq_self_iff.mpr hs] at h1
  exact add_eq_left.mp h1

private lemma starProjection_eq_zero_of_mem_orthogonal (S : Submodule F V) {y : V} (hy : y ∈ Sᗮ) :
    S.starProjection y = 0 := by
  have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := S) y
  rw [Submodule.starProjection_eq_self_iff.mpr hy] at h1
  exact add_eq_right.mp h1

private noncomputable def blockOrthogonalIso (S : Submodule F V)
    (U₁ : S ≃ₗᵢ[F] S) (U₂ : Sᗮ ≃ₗᵢ[F] Sᗮ) : V ≃ₗᵢ[F] V where
  toFun x :=
    (U₁ ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩ : V) +
      (U₂ ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩ : V)
  invFun x :=
    (U₁.symm ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩ : V) +
      (U₂.symm ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩ : V)
  left_inv x := by
    let p₁ : S := ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩
    let p₂ : Sᗮ := ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩
    have hp₁ : (⟨S.starProjection ((U₁ p₁ : V) + (U₂ p₂ : V)),
        Submodule.starProjection_apply_mem S _⟩ : S) = U₁ p₁ := by
      apply Subtype.ext
      dsimp only
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (U₁ p₁).2,
        starProjection_eq_zero_of_mem_orthogonal S (U₂ p₂).2, add_zero]
    have hp₂ : (⟨Sᗮ.starProjection ((U₁ p₁ : V) + (U₂ p₂ : V)),
        Submodule.starProjection_apply_mem Sᗮ _⟩ : Sᗮ) = U₂ p₂ := by
      apply Subtype.ext
      dsimp only
      rw [map_add, starProjection_orthogonal_eq_zero_of_mem S (U₁ p₁).2,
        zero_add, Submodule.starProjection_eq_self_iff.mpr (U₂ p₂).2]
    change (U₁.symm ⟨S.starProjection ((U₁ p₁ : V) + (U₂ p₂ : V)), _⟩ : V) +
      (U₂.symm ⟨Sᗮ.starProjection ((U₁ p₁ : V) + (U₂ p₂ : V)), _⟩ : V) = x
    rw [hp₁, hp₂, U₁.symm_apply_apply, U₂.symm_apply_apply]
    exact Submodule.starProjection_add_starProjection_orthogonal x
  right_inv x := by
    let p₁ : S := ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩
    let p₂ : Sᗮ := ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩
    have hp₁ : (⟨S.starProjection ((U₁.symm p₁ : V) + (U₂.symm p₂ : V)),
        Submodule.starProjection_apply_mem S _⟩ : S) = U₁.symm p₁ := by
      apply Subtype.ext
      dsimp only
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr (U₁.symm p₁).2,
        starProjection_eq_zero_of_mem_orthogonal S (U₂.symm p₂).2, add_zero]
    have hp₂ : (⟨Sᗮ.starProjection ((U₁.symm p₁ : V) + (U₂.symm p₂ : V)),
        Submodule.starProjection_apply_mem Sᗮ _⟩ : Sᗮ) = U₂.symm p₂ := by
      apply Subtype.ext
      dsimp only
      rw [map_add, starProjection_orthogonal_eq_zero_of_mem S (U₁.symm p₁).2,
        zero_add, Submodule.starProjection_eq_self_iff.mpr (U₂.symm p₂).2]
    change (U₁ ⟨S.starProjection ((U₁.symm p₁ : V) + (U₂.symm p₂ : V)), _⟩ : V) +
      (U₂ ⟨Sᗮ.starProjection ((U₁.symm p₁ : V) + (U₂.symm p₂ : V)), _⟩ : V) = x
    rw [hp₁, hp₂, U₁.apply_symm_apply, U₂.apply_symm_apply]
    exact Submodule.starProjection_add_starProjection_orthogonal x
  map_add' x y := by
    have h₁ : (⟨S.starProjection (x + y), Submodule.starProjection_apply_mem S _⟩ : S) =
        ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩ +
          ⟨S.starProjection y, Submodule.starProjection_apply_mem S y⟩ :=
      Subtype.ext (map_add S.starProjection x y)
    have h₂ : (⟨Sᗮ.starProjection (x + y), Submodule.starProjection_apply_mem Sᗮ _⟩ : Sᗮ) =
        ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩ +
          ⟨Sᗮ.starProjection y, Submodule.starProjection_apply_mem Sᗮ y⟩ :=
      Subtype.ext (map_add Sᗮ.starProjection x y)
    rw [h₁, h₂, map_add, map_add, Submodule.coe_add, Submodule.coe_add]
    abel
  map_smul' c x := by
    have h₁ : (⟨S.starProjection (c • x), Submodule.starProjection_apply_mem S _⟩ : S) =
        c • ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩ :=
      Subtype.ext (map_smul S.starProjection c x)
    have h₂ : (⟨Sᗮ.starProjection (c • x), Submodule.starProjection_apply_mem Sᗮ _⟩ : Sᗮ) =
        c • ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩ :=
      Subtype.ext (map_smul Sᗮ.starProjection c x)
    rw [h₁, h₂, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, smul_add,
      RingHom.id_apply]
  norm_map' x := by
    let p₁ : S := ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩
    let p₂ : Sᗮ := ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩
    have horth1 : ⟪(U₁ p₁ : V), (U₂ p₂ : V)⟫_F = 0 :=
      Submodule.inner_right_of_mem_orthogonal (U₁ p₁).2 (U₂ p₂).2
    have horth0 : ⟪(p₁ : V), (p₂ : V)⟫_F = 0 :=
      Submodule.inner_right_of_mem_orthogonal p₁.2 p₂.2
    have hsq : ‖(U₁ p₁ : V) + (U₂ p₂ : V)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [sq]
      rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth1]
      have hn1 : ‖(U₁ p₁ : V)‖ = ‖(p₁ : V)‖ := U₁.norm_map p₁
      have hn2 : ‖(U₂ p₂ : V)‖ = ‖(p₂ : V)‖ := U₂.norm_map p₂
      rw [hn1, hn2, ← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth0,
        Submodule.starProjection_add_starProjection_orthogonal]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

private lemma blockOrthogonalIso_apply_of_mem (S : Submodule F V)
    (U₁ : S ≃ₗᵢ[F] S) (U₂ : Sᗮ ≃ₗᵢ[F] Sᗮ) {s : V} (hs : s ∈ S) :
    blockOrthogonalIso S U₁ U₂ s = (U₁ ⟨s, hs⟩ : V) := by
  have hp₁ : (⟨S.starProjection s, Submodule.starProjection_apply_mem S s⟩ : S) = ⟨s, hs⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hs)
  have hp₂ : (⟨Sᗮ.starProjection s, Submodule.starProjection_apply_mem Sᗮ s⟩ : Sᗮ) = 0 :=
    Subtype.ext (starProjection_orthogonal_eq_zero_of_mem S hs)
  change (U₁ ⟨S.starProjection s, _⟩ : V) + (U₂ ⟨Sᗮ.starProjection s, _⟩ : V) = _
  rw [hp₁, hp₂, map_zero, Submodule.coe_zero, add_zero]

private lemma blockOrthogonalIso_apply_of_mem_orthogonal (S : Submodule F V)
    (U₁ : S ≃ₗᵢ[F] S) (U₂ : Sᗮ ≃ₗᵢ[F] Sᗮ) {y : V} (hy : y ∈ Sᗮ) :
    blockOrthogonalIso S U₁ U₂ y = (U₂ ⟨y, hy⟩ : V) := by
  have hp₁ : (⟨S.starProjection y, Submodule.starProjection_apply_mem S y⟩ : S) = 0 :=
    Subtype.ext (starProjection_eq_zero_of_mem_orthogonal S hy)
  have hp₂ : (⟨Sᗮ.starProjection y, Submodule.starProjection_apply_mem Sᗮ y⟩ : Sᗮ) = ⟨y, hy⟩ :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hy)
  change (U₁ ⟨S.starProjection y, _⟩ : V) + (U₂ ⟨Sᗮ.starProjection y, _⟩ : V) = _
  rw [hp₁, hp₂, map_zero, Submodule.coe_zero, zero_add]

private noncomputable def blockOrthogonalHom {G : Type*} [Group G] (S : Submodule F V)
    (ψ₁ : G →* (S ≃ₗᵢ[F] S)) (ψ₂ : G →* (Sᗮ ≃ₗᵢ[F] Sᗮ)) : G →* (V ≃ₗᵢ[F] V) where
  toFun g := blockOrthogonalIso S (ψ₁ g) (ψ₂ g)
  map_one' := by
    ext x
    rw [map_one, map_one]
    change (⟨S.starProjection x, _⟩ : S).1 + (⟨Sᗮ.starProjection x, _⟩ : Sᗮ).1 = x
    exact Submodule.starProjection_add_starProjection_orthogonal x
  map_mul' g h := by
    ext x
    rw [map_mul, map_mul]
    have hsplit : x = S.starProjection x + Sᗮ.starProjection x :=
      (Submodule.starProjection_add_starProjection_orthogonal x).symm
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    simp only [LinearIsometryEquiv.coe_mul, Function.comp_apply, map_add,
      blockOrthogonalIso_apply_of_mem S _ _ (Submodule.starProjection_apply_mem S x),
      blockOrthogonalIso_apply_of_mem_orthogonal S _ _ (Submodule.starProjection_apply_mem Sᗮ x),
      blockOrthogonalIso_apply_of_mem S _ _
        (ψ₁ h ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩).2,
      blockOrthogonalIso_apply_of_mem_orthogonal S _ _
        (ψ₂ h ⟨Sᗮ.starProjection x, Submodule.starProjection_apply_mem Sᗮ x⟩).2]

private def AvgVec (F : Type*) (n : ℕ) := Fin n → F

private lemma exists_unitary_of_avgCore {G : Type*} [Group G] (m : ℕ)
    (τ : G →* ((Fin m → F) →ₗ[F] (Fin m → F)))
    (core : InnerProductSpace.Core F (Fin m → F))
    (hinv : ∀ (h : G) (u : Fin m → F), core.inner (τ h u) (τ h u) = core.inner u u) :
    ∃ φ : G →* (EuclideanSpace F (Fin m) ≃ₗᵢ[F] EuclideanSpace F (Fin m)),
      (∃ g : G, φ g ≠ 1) ↔ (∃ g : G, τ g ≠ 1) := by
  let _ : AddCommGroup (AvgVec F m) := Pi.addCommGroup
  let _ : Module F (AvgVec F m) := Pi.module _ _ _
  let _ : InnerProductSpace.Core F (AvgVec F m) := core
  let _ : NormedAddCommGroup (AvgVec F m) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := F)
  let _ : InnerProductSpace F (AvgVec F m) := InnerProductSpace.ofCore _
  let eAvg : AvgVec F m ≃ₗ[F] (Fin m → F) := LinearEquiv.refl F (Fin m → F)
  let _ : FiniteDimensional F (AvgVec F m) := Module.Finite.equiv eAvg.symm
  have hnorm_inv (h : G) (u : AvgVec F m) : ‖eAvg.symm (τ h (eAvg u))‖ = ‖u‖ := by
    have hsq : ‖eAvg.symm (τ h (eAvg u))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := F),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := F)]
      exact congrArg (RCLike.re (K := F)) (hinv h (eAvg u))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  let φ0 : G →* (AvgVec F m ≃ₗᵢ[F] AvgVec F m) :=
    { toFun := fun g ↦
        { toFun := fun u ↦ eAvg.symm (τ g (eAvg u))
          invFun := fun u ↦ eAvg.symm (τ g⁻¹ (eAvg u))
          left_inv := fun u ↦ by
            change eAvg.symm ((τ g⁻¹ * τ g) (eAvg u)) = u
            rw [← map_mul, inv_mul_cancel, map_one]; rfl
          right_inv := fun u ↦ by
            change eAvg.symm ((τ g * τ g⁻¹) (eAvg u)) = u
            rw [← map_mul, mul_inv_cancel, map_one]; rfl
          map_add' := fun u v ↦ by
            change eAvg.symm (τ g (eAvg u + eAvg v)) = _
            rw [map_add, map_add]
          map_smul' := fun c u ↦ by
            change eAvg.symm (τ g (c • eAvg u)) = _
            rw [map_smul, map_smul]; rfl
          norm_map' := hnorm_inv g }
      map_one' := by
        refine LinearIsometryEquiv.ext fun u ↦ ?_
        change eAvg.symm (τ 1 (eAvg u)) = u
        rw [map_one]; rfl
      map_mul' := fun g h ↦ by
        refine LinearIsometryEquiv.ext fun u ↦ ?_
        change eAvg.symm (τ (g * h) (eAvg u)) = eAvg.symm (τ g (τ h (eAvg u)))
        rw [map_mul]; rfl }
  let bOr := stdOrthonormalBasis F (AvgVec F m)
  have hfin_eq : Module.finrank F (AvgVec F m) = m :=
    eAvg.finrank_eq.trans (Module.finrank_fin_fun F)
  let eStd : AvgVec F m ≃ₗᵢ[F] EuclideanSpace F (Fin m) :=
    (bOr.reindex (finCongr hfin_eq)).repr
  refine ⟨{ toFun := fun g ↦ eStd.symm.trans ((φ0 g).trans eStd)
            map_one' := by
              refine LinearIsometryEquiv.ext fun u ↦ ?_
              simp
            map_mul' := fun g h ↦ by
              refine LinearIsometryEquiv.ext fun u ↦ ?_
              simp }, ?_⟩
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, fun hτg ↦ hg ?_⟩
    refine LinearIsometryEquiv.ext fun u ↦ ?_
    simp [φ0, hτg]
  · rintro ⟨g, hτg⟩
    refine ⟨g, fun hφg ↦ hτg ?_⟩
    refine LinearMap.ext fun u ↦ ?_
    have hg1 := congrArg (fun f ↦ eStd.symm (f (eStd (eAvg.symm u)))) hφg
    simpa [φ0] using hg1

@[instance_reducible]
private noncomputable def avgInnerCore {G : Type*} [Group G] [Fintype G] (m : ℕ)
    (τ : G →* ((Fin m → F) →ₗ[F] (Fin m → F))) :
    InnerProductSpace.Core F (Fin m → F) where
  inner u v := ∑ g : G, ∑ i, starRingEnd F (τ g u i) * τ g v i
  conj_inner_symm u v := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  re_inner_nonneg u := by
    rw [map_sum]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp [mul_comm, RCLike.mul_conj]
  add_left u₁ u₂ v := by
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  smul_left u v c := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
  definite u hu := by
    have hre : ∑ g : G, ∑ i, ‖τ g u i‖ ^ 2 = 0 := by
      have h0 := congrArg (RCLike.re (K := F)) hu
      simpa [mul_comm (starRingEnd F _), RCLike.mul_conj] using h0
    have h1 : ∑ i, ‖τ 1 u i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _).mp hre 1 (Finset.mem_univ 1)
    refine funext fun i ↦ ?_
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h1 i
      (Finset.mem_univ i)
    rw [map_one] at hi
    change ‖u i‖ ^ 2 = 0 at hi
    rw [sq_eq_zero_iff, norm_eq_zero] at hi
    exact hi

private lemma exists_weyl_unitary_hom {G W : Type*} [Group G] [Finite G]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] (σ : Representation F G W) :
    ∃ (n : ℕ), n = Module.finrank F W ∧ ∃ φ : G →* (EuclideanSpace F (Fin n) ≃ₗᵢ[F]
      EuclideanSpace F (Fin n)), (∃ g : G, φ g ≠ 1) ↔ ¬Representation.IsTrivial σ := by
  classical
  cases nonempty_fintype G
  let m := Module.finrank F W
  obtain ⟨bW⟩ : Nonempty (Module.Basis (Fin m) F W) := ⟨Module.finBasis F W⟩
  let eFn : W ≃ₗ[F] (Fin m → F) := bW.equivFun
  let τ : Representation F G (Fin m → F) :=
    { toFun := fun g ↦ (eFn.toLinearMap ∘ₗ σ g) ∘ₗ eFn.symm.toLinearMap
      map_one' := by
        refine LinearMap.ext fun u ↦ ?_
        change eFn (σ 1 (eFn.symm u)) = u
        rw [map_one]
        exact eFn.apply_symm_apply u
      map_mul' := fun g h ↦ by
        refine LinearMap.ext fun u ↦ ?_
        simp [map_mul] }
  obtain ⟨φ, hφ_iff⟩ := exists_unitary_of_avgCore m τ (avgInnerCore m τ) fun h u ↦ by
    change ∑ g : G, ∑ i, starRingEnd F (τ g (τ h u) i) * τ g (τ h u) i =
      ∑ g : G, ∑ i, starRingEnd F (τ g u i) * τ g u i
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
    simp [Equiv.coe_mulRight, map_mul]
  refine ⟨m, rfl, φ, hφ_iff.trans ?_⟩
  constructor
  · rintro ⟨g, hg⟩ htriv
    apply hg
    refine LinearMap.ext fun w ↦ ?_
    change eFn (σ g (eFn.symm w)) = w
    rw [htriv.out g]
    exact eFn.apply_symm_apply w
  · intro hnt
    by_contra! hall
    apply hnt
    refine ⟨fun g ↦ LinearMap.ext fun w ↦ ?_⟩
    have hτg : τ g (eFn w) = eFn w := by
      rw [hall g]
      rfl
    change eFn (σ g (eFn.symm (eFn w))) = eFn w at hτg
    rw [eFn.symm_apply_apply] at hτg
    exact eFn.injective hτg

private lemma exists_orthogonal_nontrivial_action {G : Type*} [Group G]
    (U : Submodule F V)
    {n : ℕ} (hn : n ≤ Module.finrank F U)
    (φ : G →* (EuclideanSpace F (Fin n) ≃ₗᵢ[F] EuclideanSpace F (Fin n)))
    (hφ : ∃ g : G, φ g ≠ 1) :
    ∃ ψ : G →* (U ≃ₗᵢ[F] U), ∃ g : G, ψ g ≠ 1 := by
  let bU := stdOrthonormalBasis F U
  let emb : Fin n ↪ Fin (Module.finrank F U) := Fin.castLEEmb hn
  let W₀ : Submodule F U := Submodule.span F (Set.range fun i : Fin n ↦ bU (emb i))
  have hbW_orth : Orthonormal F (fun i : Fin n ↦ (⟨bU (emb i),
      Submodule.subset_span ⟨i, rfl⟩⟩ : W₀)) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪bU (emb i), bU (emb j)⟫_F = if i = j then 1 else 0
    rw [orthonormal_iff_ite.mp bU.orthonormal (emb i) (emb j)]
    simp [emb.injective.eq_iff]
  have hbW_span : ⊤ ≤ Submodule.span F (Set.range fun i : Fin n ↦
      (⟨bU (emb i), Submodule.subset_span ⟨i, rfl⟩⟩ : W₀)) := by
    rintro ⟨u, hu⟩ _
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => exact Submodule.zero_mem _
    | add a b _ _ iha ihb => exact Submodule.add_mem _ (iha trivial) (ihb trivial)
    | smul c a _ iha => exact Submodule.smul_mem _ c (iha trivial)
  let bW : OrthonormalBasis (Fin n) F W₀ := OrthonormalBasis.mk hbW_orth hbW_span
  let eW : EuclideanSpace F (Fin n) ≃ₗᵢ[F] W₀ := bW.repr.symm
  let ψW : G →* (W₀ ≃ₗᵢ[F] W₀) :=
    { toFun := fun g ↦ eW.symm.trans ((φ g).trans eW)
      map_one' := by
        refine LinearIsometryEquiv.ext fun x ↦ ?_
        simp
      map_mul' := fun g h ↦ by
        refine LinearIsometryEquiv.ext fun x ↦ ?_
        simp }
  refine ⟨blockOrthogonalHom W₀ ψW 1, ?_⟩
  obtain ⟨g, hg⟩ := hφ
  refine ⟨g, fun h1 ↦ hg ?_⟩
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  have hgx := congrArg (fun f : U ≃ₗᵢ[F] U ↦ (f (eW x : U) : U)) h1
  rw [blockOrthogonalHom] at hgx
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk] at hgx
  rw [MonoidHom.one_apply, blockOrthogonalIso_apply_of_mem W₀ (ψW g) 1 (eW x).2] at hgx
  have hψW_eq : (ψW g ⟨(eW x : U), (eW x).2⟩ : U) = (eW (φ g x) : U) := by
    have hsub : (⟨(eW x : U), (eW x).2⟩ : W₀) = eW x := Subtype.ext rfl
    rw [hsub]
    dsimp only [ψW, MonoidHom.coe_mk, OneHom.coe_mk, LinearIsometryEquiv.trans_apply]
    rw [eW.symm_apply_apply]
  have hwx : eW (φ g x) = eW x := Subtype.ext (hψW_eq.symm.trans hgx)
  exact eW.injective hwx

/-- **Corollary 3.5(a) (`\label{item.determine repn a}`)**: if `k` does not satisfy the concrete
recovery threshold `\eqref{eq.threshold for repn}` for a nontrivial finite subgroup
`G ≤ (V ≃ₗᵢ[F] V)`, then for every `k`-tuple `v : Fin k → V`, there exists a distinct finite
subgroup `H ≤ (V ≃ₗᵢ[F] V)` (`H ≠ G`) whose `k` orbits `MulAction.orbit H (v i)` coincide with
`MulAction.orbit G (v i)`. -/
theorem exists_ne_subgroup_same_orbits_of_not_threshold (G : Subgroup (V ≃ₗᵢ[F] V))
    [Finite G] [Nontrivial G] {k : ℕ}
    (hk : ¬SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k)
    (v : Fin k → V) :
    ∃ H : Subgroup (V ≃ₗᵢ[F] V), Finite H ∧ H ≠ G ∧
      ∀ i : Fin k, (MulAction.orbit H (v i) : Set V) = MulAction.orbit G (v i) := by
  classical
  cases nonempty_fintype G
  have : NeZero (Nat.card G : F) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let ρ := subgroupRepresentation F V G
  let S : Submodule F V := Submodule.span F (multiOrbitUnion G v)
  have hS_inv : ∀ g : G, ∀ s ∈ S, g • s ∈ S := fun g s hs ↦ multiOrbitUnion_span_smul_mem G v g hs
  let ψS : G →* (S ≃ₗᵢ[F] S) :=
    { toFun := restrictSubmoduleIsometry G S hS_inv
      map_one' := by ext s; rfl
      map_mul' := fun _ _ ↦ by ext s; rfl }
  have horb_eq (ψ₂ : G →* (Sᗮ ≃ₗᵢ[F] Sᗮ)) (i : Fin k) :
      (MulAction.orbit (blockOrthogonalHom S ψS ψ₂).range (v i) : Set V) =
        MulAction.orbit G (v i) := by
    ext y
    simp only [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨_, g, rfl⟩, rfl⟩
      have hvi : v i ∈ S := Submodule.subset_span (self_mem_multiOrbitUnion G v i)
      refine ⟨g, ?_⟩
      change g • v i = blockOrthogonalIso S (ψS g) (ψ₂ g) (v i)
      rw [blockOrthogonalIso_apply_of_mem S (ψS g) (ψ₂ g) hvi]
      rfl
    · rintro ⟨g, rfl⟩
      have hvi : v i ∈ S := Submodule.subset_span (self_mem_multiOrbitUnion G v i)
      refine ⟨⟨blockOrthogonalHom S ψS ψ₂ g, ⟨g, rfl⟩⟩, ?_⟩
      change blockOrthogonalIso S (ψS g) (ψ₂ g) (v i) = g • v i
      rw [blockOrthogonalIso_apply_of_mem S (ψS g) (ψ₂ g) hvi]
      rfl
  by_cases htriv_orth : ∀ g : G, ∀ y ∈ Sᗮ, g • y = y
  · have hcod_ge : minNontrivialRepDim F G ≤ Module.finrank F (V ⧸ S) := by
      by_contra! hlt
      apply hk
      have htfae := orbit_span_codim_tfae ρ k
      have h24 :
          (∃ w : Fin k → V,
            Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (w i))) <
              minNontrivialRepDim F G) ↔
          SatisfiesConcreteRecoveryThreshold ρ k :=
        htfae.out 2 4
      have h2 : ∃ w : Fin k → V,
          Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (w i))) <
            minNontrivialRepDim F G := by
        refine ⟨v, ?_⟩
        have hunion : (⋃ i : Fin k, repOrbit ρ (v i)) = multiOrbitUnion G v := by
          ext x
          simp [ρ, multiOrbitUnion_def]
        rwa [hunion]
      exact h24.mp h2
    have hfin_orth : minNontrivialRepDim F G ≤ Module.finrank F Sᗮ := by
      have h1 := S.finrank_quotient_add_finrank
      have h2 := S.finrank_add_finrank_orthogonal
      omega
    obtain ⟨W, _, _, _, σ, hσ_nt, hσ_dim⟩ :=
      exists_nontrivial_rep_finrank_eq_minNontrivialRepDim (F := F) (G := G)
    obtain ⟨n, hn_eq, φ, hφ_iff⟩ := exists_weyl_unitary_hom (F := F) σ
    obtain ⟨ψ₂, g₀, hg₀⟩ :=
      exists_orthogonal_nontrivial_action Sᗮ (hn_eq ▸ hσ_dim ▸ hfin_orth) φ (hφ_iff.mpr hσ_nt)
    let H := (blockOrthogonalHom S ψS ψ₂).range
    refine ⟨H, inferInstance, ?_, horb_eq ψ₂⟩
    intro hHG
    apply hg₀
    refine LinearIsometryEquiv.ext fun z ↦ Subtype.ext ?_
    rcases z with ⟨y, hy⟩
    have hmem_range : blockOrthogonalHom S ψS ψ₂ g₀ ∈ H := ⟨g₀, rfl⟩
    rw [hHG] at hmem_range
    have hact1 : (blockOrthogonalHom S ψS ψ₂ g₀) y = (ψ₂ g₀ ⟨y, hy⟩ : V) :=
      blockOrthogonalIso_apply_of_mem_orthogonal S (ψS g₀) (ψ₂ g₀) hy
    have hact2 : (blockOrthogonalHom S ψS ψ₂ g₀) y = y :=
      htriv_orth ⟨blockOrthogonalHom S ψS ψ₂ g₀, hmem_range⟩ y hy
    exact hact1.symm.trans hact2
  · push Not at htriv_orth
    obtain ⟨g₀, y₀, hy₀, hgy₀⟩ := htriv_orth
    let H := (blockOrthogonalHom S ψS 1).range
    refine ⟨H, inferInstance, ?_, horb_eq 1⟩
    intro hHG
    obtain ⟨g', hg'⟩ : g₀.1 ∈ H := hHG.symm ▸ g₀.2
    apply hgy₀
    have h1 : (blockOrthogonalHom S ψS 1 g') y₀ = y₀ := by
      change blockOrthogonalIso S (ψS g') 1 y₀ = y₀
      rw [blockOrthogonalIso_apply_of_mem_orthogonal S (ψS g') 1 hy₀]
      rfl
    change g₀.1 y₀ = y₀
    rw [← hg']
    exact h1

/-! ### 2. Concrete Group Recovery Above the Thresholds (`\label{item.determine repn b}`) -/

/-- When `k` satisfies `SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k`,
for generic `v : Fin k → V`, every `g : G` acts trivially on
`(Submodule.span F (multiOrbitUnion G v))ᗮ`. -/
theorem generic_orthogonal_trivial_of_threshold (G : Subgroup (V ≃ₗᵢ[F] V))
    [Finite G] [Nontrivial G] {k : ℕ}
    (hk : SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k) :
    IsGenericCond fun v : Fin k → V ↦
      ∀ (g : G) (y : V), y ∈ (Submodule.span F (multiOrbitUnion G v))ᗮ → g • y = y := by
  classical
  cases nonempty_fintype G
  have : NeZero (Nat.card G : F) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let ρ := subgroupRepresentation F V G
  have htfae := orbit_span_codim_tfae ρ k
  have h14 :
      IsGenericCond (fun v : Fin k → V ↦
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G) ↔
      SatisfiesConcreteRecoveryThreshold ρ k :=
    htfae.out 1 4
  refine (h14.mpr hk).mono fun v hcod g y hy ↦ ?_
  let S : Submodule F V := Submodule.span F (multiOrbitUnion G v)
  have hunion : (⋃ i : Fin k, repOrbit ρ (v i)) = multiOrbitUnion G v := by
    ext x
    simp [ρ, multiOrbitUnion_def]
  have hsub_eq : Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i)) = S :=
    congrArg (Submodule.span F) hunion
  have hcod_lt : Module.finrank F (V ⧸ S) < minNontrivialRepDim F G := by
    rw [← (Submodule.quotEquivOfEq _ _ hsub_eq).finrank_eq]
    exact hcod
  have hfin_orth : Module.finrank F Sᗮ < minNontrivialRepDim F G := by
    have h1 := S.finrank_quotient_add_finrank
    have h2 := S.finrank_add_finrank_orthogonal
    omega
  let ρOrth : Representation F G Sᗮ :=
    { toFun := fun h ↦
        { toFun := fun z ↦ ⟨h • z.1, multiOrbitUnion_span_orthogonal_smul_mem G v h z.2⟩
          map_add' := fun z₁ z₂ ↦ Subtype.ext (smul_add h z₁.1 z₂.1)
          map_smul' := fun c z ↦ Subtype.ext (smul_comm h c z.1) }
      map_one' := by ext z; simp
      map_mul' := fun h₁ h₂ ↦ by ext z; simp [mul_smul] }
  have htriv : Representation.IsTrivial ρOrth := by
    by_contra hnt
    have hle := minNontrivialRepDim_le_finrank_of_nontrivial ρOrth hnt
    omega
  have hact := LinearMap.congr_fun (htriv.out g) ⟨y, hy⟩
  exact congrArg Subtype.val hact

/-- **Corollary 3.5(b) (subgroup characterization, `\label{item.determine repn b}`)**: if
`complexExtDegree F ≤ k` and `SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k`,
then for generic `v : Fin k → V`, an element `M : V ≃ₗᵢ[F] V` belongs to `G` if and only if
`M` maps `multiOrbitUnion G v` into itself and fixes `(Submodule.span F (multiOrbitUnion G v))ᗮ`
pointwise. -/
theorem generic_mem_subgroup_iff_orbit_and_orthogonal (G : Subgroup (V ≃ₗᵢ[F] V))
    [Finite G] [Nontrivial G] {k : ℕ}
    (hk_deg : complexExtDegree F ≤ k)
    (hk_thr : SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k) :
    IsGenericCond fun v : Fin k → V ↦
      ∀ M : V ≃ₗᵢ[F] V, M ∈ G ↔
        (∀ x ∈ multiOrbitUnion G v, M x ∈ multiOrbitUnion G v) ∧
        (∀ y ∈ (Submodule.span F (multiOrbitUnion G v))ᗮ, M y = y) := by
  refine ((generic_multiOrbitToSubsetAut_bijective G hk_deg).and
    (generic_orthogonal_trivial_of_threshold G hk_thr)).mono fun v ⟨hbij, horth⟩ M ↦ ?_
  constructor
  · intro hM
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ horth ⟨M, hM⟩ y hy⟩
    rw [mem_multiOrbitUnion_iff] at hx ⊢
    obtain ⟨i, h, rfl⟩ := hx
    exact ⟨i, ⟨M, hM⟩ * h, (mul_smul (⟨M, hM⟩ : G) h (v i)).symm⟩
  · rintro ⟨horb, hfix⟩
    let U := multiOrbitUnion G v
    have hfinU : Finite U := instFiniteMultiOrbitUnion G v
    let σU : subsetAut F U :=
      subsetAutRestrictOfFinite (Set.subset_univ U)
        ((subsetAutUnivMulEquiv F V).symm M) (fun x ↦ horb x.1 x.2)
    obtain ⟨g, hg⟩ := hbij.2 σU
    suffices hMeq : M = g.1 by
      rw [hMeq]
      exact g.2
    ext w
    let S := Submodule.span F U
    have hsplit : w = S.starProjection w + Sᗮ.starProjection w :=
      (Submodule.starProjection_add_starProjection_orthogonal w).symm
    have hS_eq : ∀ s ∈ S, M s = g.1 s := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem x hx =>
        have hgx := congrArg (fun ρ : subsetAut F U ↦ (ρ.1 ⟨x, hx⟩).1) hg
        exact hgx.symm
      | zero => simp
      | add a b _ _ iha ihb => simp [map_add, iha, ihb]
      | smul c a _ iha => simp [map_smul, iha]
    have hOrth_eq : ∀ y ∈ Sᗮ, M y = g.1 y := by
      intro y hy
      rw [hfix y hy]
      exact (horth g y hy).symm
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    rw [map_add, map_add, hS_eq _ (Submodule.starProjection_apply_mem S w),
      hOrth_eq _ (Submodule.starProjection_apply_mem Sᗮ w)]

/-- **Corollary 3.5(b) (concrete subgroup uniqueness, `\label{item.determine repn b}`)**: if
`complexExtDegree F ≤ k` and `SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k`,
then for generic `v : Fin k → V`, any finite subgroup `H ≤ (V ≃ₗᵢ[F] V)` having the same `k`
orbits on `v` (`MulAction.orbit H (v i) = MulAction.orbit G (v i)`) and acting trivially on
`(Submodule.span F (multiOrbitUnion G v))ᗮ` equals `G`. -/
theorem generic_subgroup_eq_of_orbits_eq (G : Subgroup (V ≃ₗᵢ[F] V))
    [Finite G] [Nontrivial G] {k : ℕ}
    (hk_deg : complexExtDegree F ≤ k)
    (hk_thr : SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k) :
    IsGenericCond fun v : Fin k → V ↦
      ∀ H : Subgroup (V ≃ₗᵢ[F] V), Finite H →
        (∀ i : Fin k, (MulAction.orbit H (v i) : Set V) = MulAction.orbit G (v i)) →
        (∀ (h : H) (y : V), y ∈ (Submodule.span F (multiOrbitUnion G v))ᗮ → h • y = y) →
        H = G := by
  have hk1 : 1 ≤ k := le_trans (one_le_complexExtDegree F) hk_deg
  let i0 : Fin k := ⟨0, by omega⟩
  refine ((generic_mem_subgroup_iff_orbit_and_orthogonal G hk_deg hk_thr).and
    ((generic_natCard_orbit_eq G).comp_eval i0)).mono
    fun v ⟨hchar, hcard0⟩ H hfinH horbs horthH ↦ ?_
  have hle : H ≤ G := by
    intro M hM
    rw [hchar M]
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ horthH ⟨M, hM⟩ y hy⟩
    rw [mem_multiOrbitUnion_iff] at hx ⊢
    obtain ⟨i, hxi⟩ := hx
    rw [← horbs i] at hxi
    obtain ⟨h, rfl⟩ := hxi
    refine ⟨i, ?_⟩
    rw [← horbs i]
    exact ⟨⟨M, hM⟩ * h, (mul_smul (⟨M, hM⟩ : H) h (v i)).symm⟩
  have hcard_ge : Nat.card G ≤ Nat.card H := by
    rw [← hcard0, ← horbs i0]
    let f : H → MulAction.orbit H (v i0) := fun h ↦ ⟨h • v i0, MulAction.mem_orbit (v i0) h⟩
    have hf_surj : Function.Surjective f := fun ⟨_, ⟨h, rfl⟩⟩ ↦ ⟨h, rfl⟩
    exact Nat.card_le_card_of_surjective f hf_surj
  exact Subgroup.eq_of_le_of_card_ge hle hcard_ge

/-- **Corollary 3.5(b) (unconditional concrete subgroup uniqueness,
`\label{item.determine repn b}`)**: if `complexExtDegree F ≤ k` and
`SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k`, then for every finite
subgroup `H ≤ (V ≃ₗᵢ[F] V)`, for generic `v : Fin k → V`, having the same `k` orbits as `G`
(`MulAction.orbit H (v i) = MulAction.orbit G (v i)` for all `i`) implies `H = G`, without
assuming a priori that `H` acts trivially on `(Submodule.span F (multiOrbitUnion G v))ᗮ`. -/
theorem forall_subgroup_generic_eq_of_orbits_eq (G : Subgroup (V ≃ₗᵢ[F] V))
    [Finite G] [Nontrivial G] {k : ℕ}
    (hk_deg : complexExtDegree F ≤ k)
    (hk_thr : SatisfiesConcreteRecoveryThreshold (subgroupRepresentation F V G) k)
    (H : Subgroup (V ≃ₗᵢ[F] V)) [Finite H] :
    IsGenericCond fun v : Fin k → V ↦
      (∀ i : Fin k, (MulAction.orbit H (v i) : Set V) = MulAction.orbit G (v i)) → H = G := by
  classical
  cases nonempty_fintype G
  have : NeZero (Nat.card G : F) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let ρ := subgroupRepresentation F V G
  have htfae := orbit_span_codim_tfae ρ k
  have hcod_gen :
      IsGenericCond fun v : Fin k → V ↦
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G :=
    (htfae.out 1 4).mpr hk_thr
  refine ((((generic_subgroup_eq_of_orbits_eq G hk_deg hk_thr).and hcod_gen).and
    (generic_multiOrbitToSubsetAut_mulEquiv G hk_deg)).and
    (generic_multiOrbitToSubsetAut_mulEquiv H hk_deg)).mono
    fun v ⟨⟨⟨huniq, hcod⟩, ⟨eG⟩⟩, ⟨eH⟩⟩ horbs ↦ ?_
  have hU : multiOrbitUnion H v = multiOrbitUnion G v := by
    ext x
    simp only [mem_multiOrbitUnion_iff, horbs]
  let eH' : H ≃* subsetAut F (multiOrbitUnion G v) := by
    rw [← hU]
    exact eH
  let eHG : H ≃* G := eH'.trans eG.symm
  let S : Submodule F V := Submodule.span F (multiOrbitUnion G v)
  have hunion : (⋃ i : Fin k, repOrbit ρ (v i)) = multiOrbitUnion G v := by
    ext x
    simp [ρ, multiOrbitUnion_def]
  have hsub_eq : Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i)) = S :=
    congrArg (Submodule.span F) hunion
  have hcod_lt : Module.finrank F (V ⧸ S) < minNontrivialRepDim F G := by
    rw [← (Submodule.quotEquivOfEq _ _ hsub_eq).finrank_eq]
    exact hcod
  have hfin_orth : Module.finrank F Sᗮ < minNontrivialRepDim F G := by
    have h1 := S.finrank_quotient_add_finrank
    have h2 := S.finrank_add_finrank_orthogonal
    omega
  have hH_orth : ∀ (h : H) {y : V}, y ∈ Sᗮ → h • y ∈ Sᗮ := by
    intro h y hy
    have hy' : y ∈ (Submodule.span F (multiOrbitUnion H v))ᗮ := by rwa [hU]
    have hsm := multiOrbitUnion_span_orthogonal_smul_mem H v h hy'
    rwa [hU] at hsm
  let ρOrth : Representation F G Sᗮ :=
    { toFun := fun g ↦
        { toFun := fun z ↦ ⟨eHG.symm g • z.1, hH_orth (eHG.symm g) z.2⟩
          map_add' := fun z₁ z₂ ↦ Subtype.ext (smul_add (eHG.symm g) z₁.1 z₂.1)
          map_smul' := fun c z ↦ Subtype.ext (smul_comm (eHG.symm g) c z.1) }
      map_one' := by ext z; simp
      map_mul' := fun g₁ g₂ ↦ by ext z; simp [mul_smul] }
  have htriv : Representation.IsTrivial ρOrth := by
    by_contra hnt
    have hle := minNontrivialRepDim_le_finrank_of_nontrivial ρOrth hnt
    omega
  refine huniq H inferInstance horbs fun h y hy ↦ ?_
  have hact := LinearMap.congr_fun (htriv.out (eHG h)) ⟨y, hy⟩
  have hval : eHG.symm (eHG h) • y = y := congrArg Subtype.val hact
  rwa [eHG.symm_apply_apply] at hval

/-- **Joint non-vacuity instantiation of Corollary 3.5(b)**: for the nontrivial finite unitary
subgroup `G = {±1} ≤ \mathrm{U}(\mathbb{C}^2)` and `k = 2`, both `complexExtDegree ℂ ≤ 2` and
`SatisfiesConcreteRecoveryThreshold (subgroupRepresentation ℂ (EuclideanSpace ℂ (Fin 2)) G) 2`
hold, so `generic_mem_subgroup_iff_orbit_and_orthogonal` applies non-vacuously. -/
theorem concreteRecovery_nonvacuous_complex :
    ∃ (G : Subgroup (EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (_ : Finite G) (_ : Nontrivial G),
      complexExtDegree ℂ ≤ 2 ∧
      SatisfiesConcreteRecoveryThreshold
        (subgroupRepresentation ℂ (EuclideanSpace ℂ (Fin 2)) G) 2 ∧
      IsGenericCond fun v : Fin 2 → EuclideanSpace ℂ (Fin 2) ↦
        ∀ M : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2), M ∈ G ↔
          (∀ x ∈ multiOrbitUnion G v, M x ∈ multiOrbitUnion G v) ∧
          (∀ y ∈ (Submodule.span ℂ (multiOrbitUnion G v))ᗮ, M y = y) := by
  classical
  let V := EuclideanSpace ℂ (Fin 2)
  let negIso : V ≃ₗᵢ[ℂ] V :=
    { toLinearEquiv := LinearEquiv.neg ℂ
      norm_map' := norm_neg }
  have hnegIso (x : V) : negIso x = -x := rfl
  have hneg_sq : negIso * negIso = 1 := by
    ext x
    simp [hnegIso]
  let G : Subgroup (V ≃ₗᵢ[ℂ] V) :=
    { carrier := {1, negIso}
      mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hneg_sq]
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right hneg_sq) }
  let gNeg : G := ⟨negIso, Or.inr rfl⟩
  have hG_cases : ∀ g : G, g = 1 ∨ g = gNeg := by
    rintro ⟨g, hg | hg⟩
    · exact Or.inl (Subtype.ext hg)
    · exact Or.inr (Subtype.ext hg)
  have hgNeg_ne : gNeg ≠ 1 := by
    intro h
    let x₀ : V := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))
    have hv : negIso x₀ = (1 : V ≃ₗᵢ[ℂ] V) x₀ :=
      congrArg (fun f ↦ f x₀) (congrArg Subtype.val h)
    have h0 := congrArg (fun x : V ↦ x.ofLp 0) hv
    change -(1 : ℂ) = 1 at h0
    norm_num at h0
  let eG : G ≃ Bool :=
    { toFun := fun g ↦ decide (g = gNeg)
      invFun := fun b ↦ bif b then gNeg else 1
      left_inv := fun g ↦ by
        rcases hG_cases g with rfl | rfl
        · dsimp only; rw [decide_eq_false hgNeg_ne.symm]; rfl
        · dsimp only; rw [decide_eq_true rfl]; rfl
      right_inv := fun b ↦ by
        cases b
        · exact decide_eq_false hgNeg_ne.symm
        · exact decide_eq_true rfl }
  let _ : Finite G := Finite.of_equiv Bool eG.symm
  let _ : Nontrivial G := ⟨⟨1, gNeg, hgNeg_ne.symm⟩⟩
  have hk_deg : complexExtDegree ℂ ≤ 2 := by
    rw [complexExtDegree_complex]
    omega
  have hk_thr : SatisfiesConcreteRecoveryThreshold (subgroupRepresentation ℂ V G) 2 := by
    rw [satisfiesConcreteRecoveryThreshold_iff_nat]
    intro S
    cases nonempty_fintype (TauCeti.SimpleClasses (FDRep ℂ G))
    obtain ⟨eV⟩ := exists_isotypic_equiv_directSum (subgroupRepresentation ℂ V G)
    let idx := Σ T : TauCeti.SimpleClasses (FDRep ℂ G),
      Fin (repMultiplicity (subgroupRepresentation ℂ V G) T)
    have hsum : Module.finrank ℂ V =
        ∑ T : TauCeti.SimpleClasses (FDRep ℂ G),
          repMultiplicity (subgroupRepresentation ℂ V G) T * Module.finrank ℂ T.repr := by
      rw [eV.toLinearEquiv.finrank_eq,
        (DirectSum.linearEquivFunOnFintype ℂ idx (fun p ↦ p.1.repr)).finrank_eq,
        Module.finrank_pi_fintype, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      calc (∑ _ : Fin (repMultiplicity (subgroupRepresentation ℂ V G) T),
              Module.finrank ℂ T.repr)
        _ = (Finset.univ : Finset (Fin (repMultiplicity (subgroupRepresentation ℂ V G) T))).card *
              Module.finrank ℂ T.repr :=
          Finset.sum_const_nat (fun _ _ ↦ rfl)
        _ = repMultiplicity (subgroupRepresentation ℂ V G) T * Module.finrank ℂ T.repr := by
          rw [Finset.card_univ, Fintype.card_fin]
    have hterm_le : repMultiplicity (subgroupRepresentation ℂ V G) S * Module.finrank ℂ S.repr ≤
        Module.finrank ℂ V := by
      rw [hsum]
      exact Finset.single_le_sum (f := fun T : TauCeti.SimpleClasses (FDRep ℂ G) ↦
        repMultiplicity (subgroupRepresentation ℂ V G) T * Module.finrank ℂ T.repr)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S)
    have hfinV : Module.finrank ℂ V = 2 := finrank_euclideanSpace_fin
    have : Nontrivial S.repr :=
      (FDRep.simple_iff_isIrreducible S.repr).mp inferInstance |>.nontrivial
    have hdimS : 1 ≤ Module.finrank ℂ S.repr := Module.finrank_pos
    have hm_le : repMultiplicity (subgroupRepresentation ℂ V G) S ≤ 2 := by nlinarith
    have hreg : 1 ≤ repMultiplicity (Representation.leftRegular ℂ G) S :=
      repMultiplicity_leftRegular_pos S
    omega
  exact ⟨G, inferInstance, inferInstance, hk_deg, hk_thr,
    generic_mem_subgroup_iff_orbit_and_orthogonal G hk_deg hk_thr⟩

end OrthogonalActions

end Papers.arxiv_2411_17434
