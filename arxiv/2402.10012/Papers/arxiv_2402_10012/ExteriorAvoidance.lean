/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty, Arijit Ghosh, Soumi
   Nandi, "A geometric proof of the infinite $(p, q)$-theorem for hyperplane piercing",
   arXiv:2402.10012, https://arxiv.org/abs/2402.10012, DOI:
   https://doi.org/10.1556/012.2026.04357. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10012.Defs

import PaperLib.Geometry.Euclidean.KellerPerlesCompactness

/-!
# Orthogonal Projection Towers and Exterior Cone Avoidance (`arXiv:2402.10012`)

Projection reduction infrastructure (Keller–Perles finite-subcollection tower construction via
`EuclideanGeometry.hasFiniteHyperplaneTransversal_card_le_of_finite_subsets`) and compact
hyperplane avoidance lemmas for the exterior cone `regionQ`, bounded cone `regionR` with apex,
and small balls around the convergence point.

## Main declarations

- **Orthogonal projection & Keller–Perles tower**: `exists_orth_proj_equiv`,
  `build_keller_perles_tower`, `lift_seq_from_keller_perles_tower`.
- **Exterior cone avoidance**: `no_hyperplane_inter_regionQ_of_not_parallel`.
- **Bounded-case apex and ball avoidance**: `no_hyperplane_inter_regionR_with_apex`,
  `no_hyperplane_inter_ball_of_not_mem`.

## Source correspondence

- `hyperplane_proof.tex` (`\label{lem:KP}`, lines 119–123):
  discharged via `EuclideanGeometry.hasFiniteHyperplaneTransversal_card_le_of_finite_subsets` in
  `build_keller_perles_tower`.
- `hyperplane_proof.tex` (`\label{cl:Q_r}`, lines 255–277):
  `no_hyperplane_inter_regionQ_of_not_parallel`.
- `hyperplane_proof.tex` (Steps I and II, lines 167–188):
  `no_hyperplane_inter_regionR_with_apex`, `no_hyperplane_inter_ball_of_not_mem`.

## Formalization Notes

See `README.md#formalization-notes` regarding `definitions.tex` lines 20–25 (`coneDiskLiteral`,
`regionRLiteral`, `regionQLiteral`).
-/

public section

namespace Papers.arxiv_2402_10012

open EuclideanGeometry
open scoped InnerProductSpace

section ProjectionInfrastructure

/-- Orthogonal projection onto `(ℝ ∙ v)ᗮ` identified isometrically with
`EuclideanSpace ℝ (Fin (d - 1))` for a unit vector `v : EuclideanSpace ℝ (Fin d)` (`d ≥ 1`),
lifting arbitrary hyperplanes in `ℝ^(d - 1)` and projecting hyperplanes parallel to `v`. -/
theorem exists_orth_proj_equiv {d : ℕ} (hd : 0 < d) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) :
    ∃ π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)),
      (∀ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane →
        ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane ∧
          (∀ x : EuclideanSpace ℝ (Fin d), x ∈ H ↔ π x ∈ H')) ∧
      (∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        v ∈ H.direction →
        ∃ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane ∧
          (∀ x : EuclideanSpace ℝ (Fin d), x ∈ H ↔ π x ∈ H')) ∧
      (∀ x, π x = 0 ↔ x ∈ ℝ ∙ v) ∧
      (∀ x y, ‖π x - π y‖ ≤ ‖x - y‖) := by
  have horth_dim : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
    have hsum := (ℝ ∙ v).finrank_add_finrank_orthogonal
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
    rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at hsum
    omega
  let e : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    (stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex (finCongr horth_dim) |>.repr
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    e.toLinearIsometry.toContinuousLinearMap.comp (ℝ ∙ v)ᗮ.orthogonalProjectionOnto
  have hπ_apply : ∀ x, π x = e ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x) := fun _ ↦ rfl
  have hπ_ker : ∀ x, π x = 0 ↔ x ∈ ℝ ∙ v := fun x ↦ by
    rw [hπ_apply]
    constructor
    · intro hx
      have hx0 : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x = 0 :=
        e.injective (hx.trans (map_zero e).symm)
      rw [← (ℝ ∙ v).orthogonal_orthogonal]
      exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := (ℝ ∙ v)ᗮ)).mp hx0
    · intro hx
      have hx' : x ∈ (ℝ ∙ v)ᗮᗮ := by rwa [(ℝ ∙ v).orthogonal_orthogonal]
      rw [(Submodule.orthogonalProjectionOnto_eq_zero_iff (K := (ℝ ∙ v)ᗮ)).mpr hx', map_zero]
  have hπ_norm : ∀ x y, ‖π x - π y‖ ≤ ‖x - y‖ := fun x y ↦ by
    rw [← map_sub, hπ_apply, e.norm_map]
    exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _
  refine ⟨π, ?_, ?_, hπ_ker, hπ_norm⟩
  · intro H' hH'
    obtain ⟨u', c', hu'_ne, hH'_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_normal.mp hH'
    let u : EuclideanSpace ℝ (Fin d) := (e.symm u' : EuclideanSpace ℝ (Fin d))
    have hu_orth : u ∈ (ℝ ∙ v)ᗮ := (e.symm u').2
    have hu_ne : u ≠ 0 := fun h0 ↦ hu'_ne (by
      have he0 : e.symm u' = 0 := Subtype.ext h0
      exact e.symm.injective (he0.trans (map_zero e.symm).symm))
    have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫_ℝ = ⟪u', π x⟫_ℝ := fun x ↦ by
      have hdecomp :
          x = (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x + (ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x :=
        ((ℝ ∙ v)ᗮ.starProjection_add_starProjection_orthogonal x).symm
      have h2 : ⟪u, ((ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hu_orth
          ((ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x).2
      calc
        ⟪u, x⟫_ℝ
            = ⟪u, ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))⟫_ℝ +
                ⟪u, ((ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
              conv_lhs => rw [hdecomp]
              exact inner_add_right _ _ _
        _ = ⟪e.symm u', (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x⟫_ℝ := by
          rw [h2, add_zero]; rfl
        _ = ⟪e (e.symm u'), e ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x)⟫_ℝ :=
          (e.inner_map_map _ _).symm
        _ = ⟪u', π x⟫_ℝ := by rw [e.apply_symm_apply]; rfl
    let H := AffineSubspace.hyperplaneOfNormal u c'
    refine ⟨H, AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu_ne c', fun x ↦ ?_⟩
    rw [AffineSubspace.mem_hyperplaneOfNormal hu_ne, hinner_eq x]
    have hmem : π x ∈ (H' : Set _) ↔ ⟪u', π x⟫_ℝ = c' := by rw [hH'_eq]; rfl
    exact hmem.symm
  · intro H hH hv_dir
    obtain ⟨u, c, hu_ne, hH_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_normal.mp hH
    obtain ⟨x₀, hx₀⟩ := hH.nonempty
    have hx₀_eq : ⟪u, x₀⟫_ℝ = c := by
      have hm : x₀ ∈ (H : Set _) := hx₀
      rw [hH_eq] at hm
      exact hm
    have huv : ⟪u, v⟫_ℝ = 0 := by
      have hv_mem : v +ᵥ x₀ ∈ (H : Set _) :=
        AffineSubspace.vadd_mem_of_mem_direction hv_dir hx₀
      rw [hH_eq] at hv_mem
      have hadd : ⟪u, v + x₀⟫_ℝ = ⟪u, v⟫_ℝ + ⟪u, x₀⟫_ℝ := inner_add_right u v x₀
      change ⟪u, v + x₀⟫_ℝ = c at hv_mem
      linarith
    have hu_orth : u ∈ (ℝ ∙ v)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (real_inner_comm u v).symm ▸ huv
    let u' : EuclideanSpace ℝ (Fin (d - 1)) := e ⟨u, hu_orth⟩
    have hu'_ne : u' ≠ 0 := fun h0 ↦ hu_ne (by
      have hsub0 : (⟨u, hu_orth⟩ : (ℝ ∙ v)ᗮ) = 0 :=
        e.injective (h0.trans (map_zero e).symm)
      exact congrArg Subtype.val hsub0)
    have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin d), ⟪u, x⟫_ℝ = ⟪u', π x⟫_ℝ := fun x ↦ by
      have hdecomp :
          x = (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x + (ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x :=
        ((ℝ ∙ v)ᗮ.starProjection_add_starProjection_orthogonal x).symm
      have h2 : ⟪u, ((ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hu_orth
          ((ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x).2
      calc
        ⟪u, x⟫_ℝ
            = ⟪u, ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))⟫_ℝ +
                ⟪u, ((ℝ ∙ v)ᗮᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
              conv_lhs => rw [hdecomp]
              exact inner_add_right _ _ _
        _ = ⟪(⟨u, hu_orth⟩ : (ℝ ∙ v)ᗮ), (ℝ ∙ v)ᗮ.orthogonalProjectionOnto x⟫_ℝ := by
          rw [h2, add_zero]; rfl
        _ = ⟪u', π x⟫_ℝ := (e.inner_map_map _ _).symm
    let H' := AffineSubspace.hyperplaneOfNormal u' c
    refine ⟨H', AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu'_ne c, fun x ↦ ?_⟩
    have hxH : x ∈ (H : Set _) ↔ ⟪u, x⟫_ℝ = c := by rw [hH_eq]; rfl
    change x ∈ (H : Set _) ↔ π x ∈ (H' : Set _)
    rw [hxH, SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu'_ne, hinner_eq x]

/-- Lifting hyperplane transversals from projected compact sets back through `π`. -/
private lemma hasFiniteHyperplaneTransversal_of_image_le {d : ℕ}
    (π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (hlift : ∀ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane →
      ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane ∧
        (∀ x : EuclideanSpace ℝ (Fin d), x ∈ H ↔ π x ∈ H'))
    {ℱ₀ : Set (Set (EuclideanSpace ℝ (Fin d)))} {m : ℕ}
    (hfin : ∃ 𝒮' : Set (Set (EuclideanSpace ℝ (Fin (d - 1)))),
      𝒮'.Finite ∧ 𝒮'.ncard ≤ m ∧ IsHyperplaneTransversal ((fun B ↦ π '' B) '' ℱ₀) 𝒮') :
    ∃ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))),
      𝒮.Finite ∧ 𝒮.ncard ≤ m ∧ IsHyperplaneTransversal ℱ₀ 𝒮 := by
  classical
  obtain ⟨𝒮', h𝒮'_fin, h𝒮'_card, h𝒮'_tr⟩ := hfin
  rw [isHyperplaneTransversal_iff, Set.isTransversal_iff] at h𝒮'_tr
  obtain ⟨h𝒮'_sub, h𝒮'_pierce⟩ := h𝒮'_tr
  have hex : ∀ S' ∈ 𝒮', ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
      H.IsAffineHyperplane ∧ ∀ x : EuclideanSpace ℝ (Fin d), x ∈ H ↔ π x ∈ S' := fun S' hS' ↦ by
    obtain ⟨H', hH', rfl⟩ := mem_hyperplanes_iff.mp (h𝒮'_sub hS')
    exact hlift H' hH'
  let liftS : 𝒮' → Set (EuclideanSpace ℝ (Fin d)) := fun S' ↦
    ((hex S'.1 S'.2).choose : Set (EuclideanSpace ℝ (Fin d)))
  have hliftS_mem : ∀ S' : 𝒮', liftS S' ∈ hyperplanes (EuclideanSpace ℝ (Fin d)) := fun S' ↦
    mem_hyperplanes_iff.mpr ⟨_, (hex S'.1 S'.2).choose_spec.1, rfl⟩
  let 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))) := Set.range liftS
  have h𝒮_fin : 𝒮.Finite := by
    have : Finite 𝒮' := h𝒮'_fin.to_subtype
    exact Set.finite_range liftS
  have h𝒮_card : 𝒮.ncard ≤ m := by
    have : Finite 𝒮' := h𝒮'_fin.to_subtype
    have hEq_img : 𝒮 = liftS '' Set.univ := by simp [𝒮]
    have hle1 : 𝒮.ncard ≤ (Set.univ : Set 𝒮').ncard := by
      rw [hEq_img]
      exact Set.ncard_image_le Set.finite_univ
    have hle2 : (Set.univ : Set 𝒮').ncard = Nat.card 𝒮' := Set.ncard_univ 𝒮'
    have hle3 : Nat.card 𝒮' = 𝒮'.ncard := Nat.card_coe_set_eq 𝒮'
    omega
  refine ⟨𝒮, h𝒮_fin, h𝒮_card, isHyperplaneTransversal_iff.mpr (Set.isTransversal_iff.mpr
    ⟨?_, fun B hB ↦ ?_⟩)⟩
  · rintro _ ⟨S', hS', rfl⟩
    exact hliftS_mem S'
  · obtain ⟨S', hS', _, ⟨x, hxB, rfl⟩, hyS'⟩ := h𝒮'_pierce (π '' B) ⟨B, hB, rfl⟩
    refine ⟨liftS ⟨S', hS'⟩, ⟨⟨S', hS'⟩, rfl⟩, x, hxB, ?_⟩
    exact ((hex S' hS').choose_spec.2 x).mpr hyS'

/-- Finite subfamily requiring `> n` hyperplanes in any hyperplane transversal, via
Keller–Perles compactness (`hasFiniteHyperplaneTransversal_card_le_of_finite_subsets`). -/
private lemma exists_finite_min_transversal_gt {d : ℕ} (hd : 0 < d)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ B ∈ ℱ, IsCompact B ∧ IsConnected B)
    (hℱ : IsHyperplaneCollection ℱ) (n : ℕ) :
    ∃ 𝒮₀ : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (𝒮₀ : Set (Set (EuclideanSpace ℝ (Fin d)))) ⊆ ℱ ∧
      ∀ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))),
        𝒮.Finite → IsHyperplaneTransversal (𝒮₀ : Set (Set (EuclideanSpace ℝ (Fin d)))) 𝒮 →
        n < 𝒮.ncard := by
  classical
  by_contra hnot
  push Not at hnot
  have hfin : ∀ ℱ₀ : Finset (Set (EuclideanSpace ℝ (Fin d))),
      (ℱ₀ : Set _) ⊆ ℱ →
      ∃ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))),
        𝒮.Finite ∧ 𝒮.ncard ≤ n ∧ IsHyperplaneTransversal (ℱ₀ : Set _) 𝒮 := fun ℱ₀ hℱ₀ ↦ by
    obtain ⟨𝒮, h𝒮_fin, h𝒮_tr, h𝒮_card⟩ := hnot ℱ₀ hℱ₀
    exact ⟨𝒮, h𝒮_fin, h𝒮_card, h𝒮_tr⟩
  have hd_fr : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; exact hd
  obtain ⟨𝒮, h𝒮_fin, _, h𝒮_tr⟩ :=
    hasFiniteHyperplaneTransversal_card_le_of_finite_subsets hd_fr
      (fun B hB ↦ (hcomp B hB).1) hfin
  rw [isHyperplaneCollection_iff, hasFiniteHyperplaneTransversal_iff,
    Set.hasFiniteTransversal_iff] at hℱ
  exact hℱ ⟨𝒮, h𝒮_fin, (isHyperplaneTransversal_iff.mp h𝒮_tr)⟩

/-- Given nested tail hyperplane collections `Sub m : ℕ → Set (Set ℝ^d)` (`Sub m n ⊆ ℱ n`),
constructs finite subcollections `𝒮_at m`, strictly increasing thresholds `N_at : ℕ → ℕ`, and
witness indices `idxOf m B ∈ [N_at m, N_at (m + 1))` with `B ∈ Sub m (idxOf m B)` whose
projected sequence `fun m ↦ (π '' ·) '' 𝒮_at m` is a tail hyperplane collection in `ℝ^(d - 1)`. -/
theorem build_keller_perles_tower {d : ℕ} (hd : 0 < d)
    {ℱ : ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hcomp : ∀ n, ∀ B ∈ ℱ n, IsCompact B ∧ IsConnected B)
    (Sub : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d))))
    (hSub_sub : ∀ m n, Sub m n ⊆ ℱ n)
    (hSub_tail : ∀ m, IsTailHyperplaneCollection (Sub m))
    (π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (hlift : ∀ H' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d - 1))), H'.IsAffineHyperplane →
      ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane ∧
        (∀ x : EuclideanSpace ℝ (Fin d), x ∈ H ↔ π x ∈ H')) :
    ∃ (N_at : ℕ → ℕ) (𝒮_at : ℕ → Finset (Set (EuclideanSpace ℝ (Fin d))))
      (idxOf : ℕ → Set (EuclideanSpace ℝ (Fin d)) → ℕ),
      StrictMono N_at ∧
      (∀ m, ∀ B ∈ 𝒮_at m, N_at m ≤ idxOf m B ∧ idxOf m B < N_at (m + 1) ∧
        B ∈ Sub m (idxOf m B)) ∧
      IsTailHyperplaneCollection (fun m ↦ (fun B ↦ π '' B) '' (𝒮_at m : Set _)) := by
  classical
  have hstep : ∀ (m N : ℕ), ∃ (N' : ℕ) (𝒮₀ : Finset (Set (EuclideanSpace ℝ (Fin d)))),
      N < N' ∧
      (∀ B ∈ 𝒮₀, ∃ n, N ≤ n ∧ n < N' ∧ B ∈ Sub m n) ∧
      (∀ 𝒮 : Set (Set (EuclideanSpace ℝ (Fin d))),
        𝒮.Finite → IsHyperplaneTransversal (𝒮₀ : Set _) 𝒮 → m < 𝒮.ncard) := by
    intro m N
    let 𝓤 : Set (Set (EuclideanSpace ℝ (Fin d))) := ⋃ n ≥ N, Sub m n
    have h𝓤_comp : ∀ B ∈ 𝓤, IsCompact B ∧ IsConnected B := fun B hB ↦ by
      simp only [𝓤, Set.mem_iUnion, exists_prop] at hB
      obtain ⟨n, _, hBn⟩ := hB
      exact hcomp n B (hSub_sub m n hBn)
    obtain ⟨𝒮₀, h𝒮₀_sub, h𝒮₀_gt⟩ := exists_finite_min_transversal_gt hd h𝓤_comp
      (isTailHyperplaneCollection_iff.mp (hSub_tail m) N) m
    have hidx : ∀ B ∈ 𝒮₀, ∃ n, N ≤ n ∧ B ∈ Sub m n := fun B hB ↦ by
      have hBU := h𝒮₀_sub hB
      simp only [𝓤, Set.mem_iUnion, exists_prop] at hBU
      exact hBU
    let nOf : Set (EuclideanSpace ℝ (Fin d)) → ℕ := fun B ↦
      if h : B ∈ 𝒮₀ then (hidx B h).choose else N
    let N' : ℕ := max (N + 1) (𝒮₀.sup nOf + 1)
    refine ⟨N', 𝒮₀, by omega, fun B hB ↦ ?_, h𝒮₀_gt⟩
    have hn_ge : N ≤ (hidx B hB).choose := (hidx B hB).choose_spec.1
    have hn_mem : B ∈ Sub m (hidx B hB).choose := (hidx B hB).choose_spec.2
    have hn_le : nOf B ≤ 𝒮₀.sup nOf := Finset.le_sup (f := nOf) hB
    have hn_eq : nOf B = (hidx B hB).choose := by simp [nOf, hB]
    exact ⟨(hidx B hB).choose, hn_ge, by omega, hn_mem⟩
  let stepState : ℕ → ℕ × Finset (Set (EuclideanSpace ℝ (Fin d))) :=
    Nat.rec (0, (hstep 0 0).choose_spec.choose) fun m st ↦
      let prevN' := (hstep m st.1).choose
      (prevN', (hstep (m + 1) prevN').choose_spec.choose)
  let N_at : ℕ → ℕ := fun m ↦ (stepState m).1
  let 𝒮_at : ℕ → Finset (Set (EuclideanSpace ℝ (Fin d))) := fun m ↦ (stepState m).2
  have hN_step : ∀ m, N_at (m + 1) = (hstep m (N_at m)).choose := fun m ↦ rfl
  have h𝒮_step : ∀ m, 𝒮_at m = (hstep m (N_at m)).choose_spec.choose := fun m ↦ by
    cases m with
    | zero => rfl
    | succ m' => rfl
  have hN_strict : StrictMono N_at := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hN_step m]
    exact (hstep m (N_at m)).choose_spec.choose_spec.1
  let idxOf : ℕ → Set (EuclideanSpace ℝ (Fin d)) → ℕ := fun m B ↦
    if h : B ∈ 𝒮_at m then
      (((hstep m (N_at m)).choose_spec.choose_spec.2.1 B
        (by rw [← h𝒮_step m]; exact h))).choose
    else 0
  refine ⟨N_at, 𝒮_at, idxOf, hN_strict, fun m B hB ↦ ?_, ?_⟩
  · have hspec := ((hstep m (N_at m)).choose_spec.choose_spec.2.1 B
      (by rw [← h𝒮_step m]; exact hB)).choose_spec
    simp only [idxOf, hB, ↓reduceDIte]
    have hlt : (((hstep m (N_at m)).choose_spec.choose_spec.2.1 B
        (by rw [← h𝒮_step m]; exact hB))).choose < N_at (m + 1) := by
      rw [hN_step m]
      exact hspec.2.1
    exact ⟨hspec.1, hlt, hspec.2.2⟩
  · rw [isTailHyperplaneCollection_iff]
    intro M
    by_contra hM
    rw [isHyperplaneCollection_iff, not_not, hasFiniteHyperplaneTransversal_iff,
      Set.hasFiniteTransversal_iff] at hM
    obtain ⟨𝒮', h𝒮'_fin, h𝒮'_tr⟩ := hM
    rw [Set.isTransversal_iff] at h𝒮'_tr
    obtain ⟨h𝒮'_sub, h𝒮'_pierce⟩ := h𝒮'_tr
    let m : ℕ := max M 𝒮'.ncard
    have hm_ge : M ≤ m := le_max_left _ _
    have hm_card : 𝒮'.ncard ≤ m := le_max_right _ _
    have htr_m : IsHyperplaneTransversal ((fun B ↦ π '' B) '' (𝒮_at m : Set _)) 𝒮' :=
      isHyperplaneTransversal_iff.mpr (Set.isTransversal_iff.mpr
        ⟨h𝒮'_sub, fun C ⟨B, hB, hBC⟩ ↦ hBC ▸ h𝒮'_pierce (π '' B)
          (Set.mem_iUnion₂.mpr ⟨m, hm_ge, B, hB, rfl⟩)⟩)
    obtain ⟨𝒮, h𝒮_fin, h𝒮_card, h𝒮_tr⟩ :=
      hasFiniteHyperplaneTransversal_of_image_le π hlift ⟨𝒮', h𝒮'_fin, hm_card, htr_m⟩
    have hgt := (hstep m (N_at m)).choose_spec.choose_spec.2.2 𝒮 h𝒮_fin
      (by rw [← h𝒮_step m]; exact h𝒮_tr)
    omega

/-- Lifting helper through `build_keller_perles_tower`: given a projected sequence
`C k ∈ ℋ_proj (idx_m k)`, extracts preimage sets `B' k ∈ Sub (idx_m k) (idx_n k)` with `idx_n`
strictly increasing and `π '' B' k = C k`. -/
theorem lift_seq_from_keller_perles_tower {d : ℕ}
    {Sub : ℕ → ℕ → Set (Set (EuclideanSpace ℝ (Fin d)))}
    {N_at : ℕ → ℕ} {𝒮_at : ℕ → Finset (Set (EuclideanSpace ℝ (Fin d)))}
    {idxOf : ℕ → Set (EuclideanSpace ℝ (Fin d)) → ℕ}
    (hN_strict : StrictMono N_at)
    (h𝒮_prop : ∀ m, ∀ B ∈ 𝒮_at m, N_at m ≤ idxOf m B ∧ idxOf m B < N_at (m + 1) ∧
      B ∈ Sub m (idxOf m B))
    (π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    {idx_m : ℕ → ℕ} {C : ℕ → Set (EuclideanSpace ℝ (Fin (d - 1)))}
    (hidx_m : StrictMono idx_m)
    (hC_mem : ∀ k, C k ∈ ((fun B ↦ π '' B) '' (𝒮_at (idx_m k) : Set _))) :
    ∃ (idx_n : ℕ → ℕ) (B' : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      StrictMono idx_n ∧ (∀ k, B' k ∈ Sub (idx_m k) (idx_n k)) ∧ (∀ k, π '' B' k = C k) := by
  classical
  let liftB : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ (hC_mem k).choose
  have hliftB_mem : ∀ k, liftB k ∈ 𝒮_at (idx_m k) := fun k ↦ (hC_mem k).choose_spec.1
  have hliftB_img : ∀ k, π '' liftB k = C k := fun k ↦ (hC_mem k).choose_spec.2
  let idx_n : ℕ → ℕ := fun k ↦ idxOf (idx_m k) (liftB k)
  refine ⟨idx_n, liftB, ?_, fun k ↦ (h𝒮_prop (idx_m k) (liftB k) (hliftB_mem k)).2.2,
    hliftB_img⟩
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hk1 := (h𝒮_prop (idx_m k) (liftB k) (hliftB_mem k)).2.1
  have hk2 := (h𝒮_prop (idx_m (k + 1)) (liftB (k + 1)) (hliftB_mem (k + 1))).1
  have hm_le : idx_m k + 1 ≤ idx_m (k + 1) := hidx_m (Nat.lt_succ_self k)
  exact hk1.trans_le ((hN_strict.monotone hm_le).trans hk2)

end ProjectionInfrastructure

section ExteriorAvoidance

private lemma regionQ_posCone_lower_bound {d : ℕ} {p v x u : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) {N : ℕ} (hx : x ∈ regionQ p v N) :
    ∃ t : ℝ, 0 ≤ t ∧ ‖x - p‖ ≤ t * (1 + 1 / (N : ℝ)) ∧
      t * (|⟪u, v⟫_ℝ| - 1 / (N : ℝ)) ≤ |⟪u, x - p⟫_ℝ| := by
  rw [mem_regionQ_iff, mem_unboundedCone_iff] at hx
  obtain ⟨⟨y, hy_pos, hy_eq⟩, _⟩ := hx
  obtain ⟨t, ht, z, hz, rfl⟩ := mem_posCone_iff.mp hy_pos
  rw [mem_coneDisk_iff] at hz
  have hz_norm : ‖z‖ ≤ 1 + 1 / (N : ℝ) := by
    calc
      ‖z‖ = ‖v + (z - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖z - v‖ := norm_add_le _ _
      _ ≤ 1 + 1 / (N : ℝ) := by rw [hv]; gcongr; exact hz.2
  have hx_sub : x - p = t • z := by rw [hy_eq, add_sub_cancel_left]
  refine ⟨t, ht, ?_, ?_⟩
  · rw [hx_sub, norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hz_norm ht
  · have hinner_eq : ⟪u, x - p⟫_ℝ = t * (⟪u, v⟫_ℝ + ⟪u, z - v⟫_ℝ) := by
      rw [hx_sub, real_inner_smul_right]
      congr 1
      rw [← inner_add_right, add_sub_cancel]
    have hdiff : |⟪u, z - v⟫_ℝ| ≤ 1 / (N : ℝ) := by
      calc
        |⟪u, z - v⟫_ℝ| ≤ ‖u‖ * ‖z - v‖ := abs_real_inner_le_norm u (z - v)
        _ = ‖z - v‖ := by rw [hu, one_mul]
        _ ≤ 1 / (N : ℝ) := hz.2
    have htri : |⟪u, v⟫_ℝ| - 1 / (N : ℝ) ≤ |⟪u, v⟫_ℝ + ⟪u, z - v⟫_ℝ| := by
      have h1 : |⟪u, v⟫_ℝ| ≤ |⟪u, v⟫_ℝ + ⟪u, z - v⟫_ℝ| + |⟪u, z - v⟫_ℝ| := by
        simpa [add_sub_cancel_right] using abs_add_le (⟪u, v⟫_ℝ + ⟪u, z - v⟫_ℝ) (-⟪u, z - v⟫_ℝ)
      linarith
    rw [hinner_eq, abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left htri ht

private lemma mem_unit_sphere_of_norm_eq_one {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, hu]

private lemma choose_tuple_in_hyperplane_eq {d : ℕ} {k : ℕ}
    (B : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hH_eq : (H : Set (EuclideanSpace ℝ (Fin d))) = {x | ⟪u, x⟫_ℝ = c})
    (hpierce : ∀ i, (B i ∩ (H : Set _)).Nonempty) :
    ∃ b : Fin k → EuclideanSpace ℝ (Fin d), (∀ i, b i ∈ B i) ∧ ∀ i, ⟪u, b i⟫_ℝ = c := by
  classical
  refine ⟨fun i ↦ (hpierce i).choose, fun i ↦ (hpierce i).choose_spec.1, fun i ↦ ?_⟩
  exact hH_eq.subset (hpierce i).choose_spec.2

private def incidencePairSet {d k : ℕ} (B : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (a : (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :
    Set ((Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
  {q ∈ (Set.pi Set.univ B) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    ∀ i : Fin k, ⟪q.2, q.1 i - a q.1⟫_ℝ = 0}

private lemma isCompact_incidencePairSet {d k : ℕ}
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))} (hB_comp : ∀ i, IsCompact (B i))
    {a : (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous a) :
    IsCompact (incidencePairSet B a) := by
  let P := (Fin k → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
  let M : Set P :=
    (Set.pi Set.univ B) ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
  have hM_comp : IsCompact M :=
    (isCompact_univ_pi hB_comp).prod (isCompact_sphere 0 1)
  have hZ_closed : IsClosed (incidencePairSet B a) := by
    have heq : incidencePairSet B a =
        M ∩ ⋂ i : Fin k, {q : P | ⟪q.2, q.1 i - a q.1⟫_ℝ = 0} := by
      ext q
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mp h2⟩⟩
    rw [heq]
    refine hM_comp.isClosed.inter (isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const)
    exact continuous_snd.inner
      (((continuous_apply i).comp continuous_fst).sub (ha_cont.comp continuous_fst))
  exact hM_comp.of_isClosed_subset hZ_closed (fun _ hq ↦ hq.1)

private lemma mem_incidencePairSet_of_hyperplane {d k : ℕ}
    {B : Fin k → Set (EuclideanSpace ℝ (Fin d))}
    {a : (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {b : Fin k → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)}
    (hb : ∀ i, b i ∈ B i) (hu : ‖u‖ = 1) (ha : ∀ i, ⟪u, b i - a b⟫_ℝ = 0) :
    (b, u) ∈ incidencePairSet B a :=
  ⟨⟨fun i _ ↦ hb i, mem_unit_sphere_of_norm_eq_one hu⟩, ha⟩

/-- **Hyperplane avoidance of exterior cone `regionQ p v n`**: let
`B : Fin d → Set (EuclideanSpace ℝ (Fin d))` be compact sets and `p, v ∈ ℝ^d` with `‖v‖ = 1`
(`d ≥ 1`) such that no hyperplane piercing all `B i` contains a line parallel to `v` (i.e.
`v ∈ H.direction`). Then there exists `N ≥ 1` such that for all `n ≥ N`, no hyperplane piercing all
`B i` intersects `regionQ p v n`. -/
theorem no_hyperplane_inter_regionQ_of_not_parallel {d : ℕ}
    (B : Fin d → Set (EuclideanSpace ℝ (Fin d))) (hB_comp : ∀ i, IsCompact (B i))
    (p v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    (hno_par : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
      (∀ i, (B i ∩ (H : Set _)).Nonempty) → v ∉ H.direction) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        (∀ i, (B i ∩ (H : Set _)).Nonempty) → ¬ ((regionQ p v n) ∩ (H : Set _)).Nonempty := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    subst hd0
    have hv0 := hv
    rw [Subsingleton.elim v 0, norm_zero] at hv0
    norm_num at hv0
  let P := (Fin d → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
  let a : (Fin d → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun b ↦ b ⟨0, hd⟩
  have ha_cont : Continuous a := continuous_apply (⟨0, hd⟩ : Fin d)
  let Z : Set P := incidencePairSet B a
  have hZ_comp : IsCompact Z := isCompact_incidencePairSet hB_comp ha_cont
  have hZ_v_ne : ∀ q ∈ Z, ⟪q.2, v⟫_ℝ ≠ 0 := fun ⟨b, u⟩ hq huv ↦ by
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq.1.2
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
    let H := AffineSubspace.hyperplaneOfNormal u ⟪u, b ⟨0, hd⟩⟫_ℝ
    have hH : H.IsAffineHyperplane := AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu_ne _
    have hpierce : ∀ i : Fin d, (B i ∩ (H : Set _)).Nonempty := fun i ↦ by
      refine ⟨b i, hq.1.1 i (Set.mem_univ _), ?_⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu_ne]
      have hi := hq.2 i
      dsimp [a] at hi
      rw [inner_sub_right, sub_eq_zero] at hi
      exact hi
    apply hno_par H hH hpierce
    rw [AffineSubspace.direction_hyperplaneOfNormal,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact huv
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · refine ⟨1, Nat.one_pos, fun _ _ H hH hpierce _ ↦ ?_⟩
    obtain ⟨u, c, hu_norm, hH_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_unit_normal.mp hH
    obtain ⟨b, hb_mem, hbi⟩ := choose_tuple_in_hyperplane_eq B hH_eq hpierce
    have hbu_mem : (b, u) ∈ Z := mem_incidencePairSet_of_hyperplane hb_mem hu_norm fun i ↦ by
      dsimp [a]; rw [inner_sub_right, hbi i, hbi ⟨0, hd⟩, sub_self]
    rw [hZ_empty] at hbu_mem
    exact hbu_mem
  · let g_v : P → ℝ := fun q ↦ |⟪q.2, v⟫_ℝ|
    have hg_v_cont : Continuous g_v := (continuous_snd.inner continuous_const).abs
    obtain ⟨q_min, hq_min_mem, hq_min⟩ := hZ_comp.exists_isMinOn hZ_ne hg_v_cont.continuousOn
    let δ : ℝ := g_v q_min
    have hδ_pos : 0 < δ := abs_pos.mpr (hZ_v_ne q_min hq_min_mem)
    let g_p : P → ℝ := fun q ↦ |⟪q.2, q.1 ⟨0, hd⟩ - p⟫_ℝ|
    have hg_p_cont : Continuous g_p :=
      (continuous_snd.inner (((continuous_apply (⟨0, hd⟩ : Fin d)).comp continuous_fst).sub
        continuous_const)).abs
    obtain ⟨q_max, _, hq_max⟩ := hZ_comp.exists_isMaxOn hZ_ne hg_p_cont.continuousOn
    let C₀ : ℝ := g_p q_max
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hδ_pos)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * (C₀ + 1) / δ)
    let N : ℕ := max (N₁ + 1) (max N₂ 1)
    have hN_pos : 0 < N := by omega
    refine ⟨N, hN_pos, fun n hn H hH hpierce ⟨x, hxQ, hxH⟩ ↦ ?_⟩
    obtain ⟨u, c, hu_norm, hH_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_unit_normal.mp hH
    obtain ⟨b, hb_mem, hbi⟩ := choose_tuple_in_hyperplane_eq B hH_eq hpierce
    have hbu_mem : (b, u) ∈ Z := mem_incidencePairSet_of_hyperplane hb_mem hu_norm fun i ↦ by
      dsimp [a]; rw [inner_sub_right, hbi i, hbi ⟨0, hd⟩, sub_self]
    have hδ_le : δ ≤ |⟪u, v⟫_ℝ| := hq_min hbu_mem
    have hC₀_ge : |⟪u, b ⟨0, hd⟩ - p⟫_ℝ| ≤ C₀ := hq_max hbu_mem
    have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
    obtain ⟨t, ht_nonneg, hx_norm_le, hx_inner_ge⟩ :=
      regionQ_posCone_lower_bound hv hu_norm hxQ
    have hx_dist_ge : (n : ℝ) ≤ ‖x - p‖ := by
      rw [mem_regionQ_iff] at hxQ
      simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hxQ.2
    have hn1_le : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      exact div_le_one_of_le₀ h1 (by positivity)
    have ht_ge : (n : ℝ) / 2 ≤ t := by
      have hle2 : ‖x - p‖ ≤ t * 2 :=
        hx_norm_le.trans (mul_le_mul_of_nonneg_left (by linarith) ht_nonneg)
      linarith
    have hn_inv_lt : (1 : ℝ) / (n : ℝ) ≤ δ / 2 := by
      have hN1_le_n : N₁ + 1 ≤ n := le_trans (le_max_left _ _) hn
      have h1 : (1 : ℝ) / (n : ℝ) ≤ 1 / ((N₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN1_le_n)
      exact h1.trans hN₁.le
    have hux_eq : ⟪u, x - p⟫_ℝ = ⟪u, b ⟨0, hd⟩ - p⟫_ℝ := by
      have hx_c : ⟪u, x⟫_ℝ = c := hH_eq.subset hxH
      rw [inner_sub_right, inner_sub_right, hx_c, hbi ⟨0, hd⟩]
    have hlower : ((n : ℝ) / 2) * (δ / 2) ≤ |⟪u, x - p⟫_ℝ| := by
      have hfactor1 : δ / 2 ≤ |⟪u, v⟫_ℝ| - 1 / (n : ℝ) := by linarith
      have hprod : ((n : ℝ) / 2) * (δ / 2) ≤ t * (|⟪u, v⟫_ℝ| - 1 / (n : ℝ)) := by
        have hn2_nonneg : 0 ≤ (n : ℝ) / 2 := by positivity
        have hδ2_nonneg : 0 ≤ δ / 2 := by positivity
        exact mul_le_mul ht_ge hfactor1 hδ2_nonneg ht_nonneg
      exact hprod.trans hx_inner_ge
    have hC₀_lt : C₀ < ((n : ℝ) / 2) * (δ / 2) := by
      have hN2_le_n : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hN2_lt_n : (4 * (C₀ + 1) / δ) < (n : ℝ) :=
        lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hN2_le_n)
      have h4C : 4 * (C₀ + 1) < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN2_lt_n
      linarith
    rw [hux_eq] at hlower
    linarith

/-- **Bounded-cone apex avoidance**: given compact sets `B : Fin (d - 1) → Set ℝ^d` and vectors
`p, v ∈ ℝ^d` such that no hyperplane through `p` with `v ∈ H.direction` pierces every `B i`, there
exists `N ≥ 1` such that for all `n ≥ N`, no hyperplane through `p` pierces every `B i` together
with any set `B' ⊆ regionR p v n` not containing `p`. -/
theorem no_hyperplane_inter_regionR_with_apex {d : ℕ}
    (B : Fin (d - 1) → Set (EuclideanSpace ℝ (Fin d))) (hB_comp : ∀ i, IsCompact (B i))
    (p v : EuclideanSpace ℝ (Fin d))
    (hno_proj : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
      v ∈ H.direction → p ∈ (H : Set _) → ¬ ∀ i, (B i ∩ (H : Set _)).Nonempty) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ∀ B' : Set (EuclideanSpace ℝ (Fin d)), B' ⊆ regionR p v n → p ∉ B' →
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        p ∈ (H : Set _) → (B' ∩ (H : Set _)).Nonempty →
        ¬ ∀ i, (B i ∩ (H : Set _)).Nonempty := by
  classical
  let P := (Fin (d - 1) → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
  let Z : Set P := incidencePairSet B (fun _ ↦ p)
  have hZ_comp : IsCompact Z := isCompact_incidencePairSet hB_comp continuous_const
  have hZ_v_ne : ∀ q ∈ Z, ⟪q.2, v⟫_ℝ ≠ 0 := fun ⟨b, u⟩ hq huv ↦ by
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq.1.2
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
    let H := AffineSubspace.hyperplaneOfNormal u ⟪u, p⟫_ℝ
    have hH : H.IsAffineHyperplane := AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu_ne _
    have hpH : p ∈ (H : Set _) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu_ne]
    have hv_dir : v ∈ H.direction := by
      rw [AffineSubspace.direction_hyperplaneOfNormal,
        Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact huv
    apply hno_proj H hH hv_dir hpH
    intro i
    refine ⟨b i, hq.1.1 i (Set.mem_univ _), ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu_ne]
    have hi := hq.2 i
    rw [inner_sub_right, sub_eq_zero] at hi
    exact hi
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · refine ⟨1, Nat.one_pos, fun _ _ _ _ _ H hH hpH _ hpierce ↦ ?_⟩
    obtain ⟨u, c, hu_norm, hH_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_unit_normal.mp hH
    obtain ⟨b, hb_mem, hbi⟩ := choose_tuple_in_hyperplane_eq B hH_eq hpierce
    have hpc : ⟪u, p⟫_ℝ = c := hH_eq.subset hpH
    have hbu_mem : (b, u) ∈ Z := mem_incidencePairSet_of_hyperplane hb_mem hu_norm fun i ↦ by
      rw [inner_sub_right, hbi i, hpc, sub_self]
    rw [hZ_empty] at hbu_mem
    exact hbu_mem
  · let g_v : P → ℝ := fun q ↦ |⟪q.2, v⟫_ℝ|
    have hg_v_cont : Continuous g_v := (continuous_snd.inner continuous_const).abs
    obtain ⟨q_min, hq_min_mem, hq_min⟩ := hZ_comp.exists_isMinOn hZ_ne hg_v_cont.continuousOn
    let δ : ℝ := g_v q_min
    have hδ_pos : 0 < δ := abs_pos.mpr (hZ_v_ne q_min hq_min_mem)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N + 1, Nat.succ_pos N, fun n hn B' hB'sub hpB' H hH hpH ⟨x, hxB', hxH⟩ hpierce ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos N) hn
    have h1n_lt : 1 / (n : ℝ) < δ := by
      have h1 : 1 / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      exact h1.trans_lt hN
    obtain ⟨u, c, hu_norm, hH_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_unit_normal.mp hH
    have hpc : ⟪u, p⟫_ℝ = c := hH_eq.subset hpH
    have hxc : ⟪u, x⟫_ℝ = c := hH_eq.subset hxH
    obtain ⟨b, hb_mem, hbi⟩ := choose_tuple_in_hyperplane_eq B hH_eq hpierce
    have hbu_mem : (b, u) ∈ Z := mem_incidencePairSet_of_hyperplane hb_mem hu_norm fun i ↦ by
      rw [inner_sub_right, hbi i, hpc, sub_self]
    have hδ_le : δ ≤ |⟪u, v⟫_ℝ| := hq_min hbu_mem
    have hx_reg : x ∈ unboundedCone p (coneDisk v n) ∧ x ∈ Metric.ball p (1 / (n : ℝ)) := by
      simpa [mem_regionR_iff] using hB'sub hxB'
    obtain ⟨y, hy_pos, hy_eq⟩ := mem_unboundedCone_iff.mp hx_reg.1
    obtain ⟨t, ht, z, hz, hy_z⟩ := mem_posCone_iff.mp hy_pos
    subst hy_z
    have hx_ne_p : x ≠ p := fun hxp ↦ hpB' (hxp ▸ hxB')
    have ht_pos : 0 < t := lt_of_le_of_ne ht fun ht0 ↦ hx_ne_p (by
      rw [hy_eq, ← ht0, zero_smul, add_zero])
    rw [mem_coneDisk_iff] at hz
    have huxp : ⟪u, x - p⟫_ℝ = 0 := by rw [inner_sub_right, hxc, hpc, sub_self]
    have hx_sub : x - p = t • z := by rw [hy_eq, add_sub_cancel_left]
    have huz : ⟪u, z⟫_ℝ = 0 := by
      have h1 : t * ⟪u, z⟫_ℝ = 0 := by
        rw [← real_inner_smul_right, ← hx_sub]
        exact huxp
      exact (mul_eq_zero.mp h1).resolve_left ht_pos.ne'
    have huv_eq : |⟪u, v⟫_ℝ| = |⟪u, v - z⟫_ℝ| := by
      have : ⟪u, v⟫_ℝ = ⟪u, v - z⟫_ℝ := by rw [inner_sub_right, huz, sub_zero]
      rw [this]
    have hle_1n : |⟪u, v - z⟫_ℝ| ≤ 1 / (n : ℝ) := by
      calc
        |⟪u, v - z⟫_ℝ| ≤ ‖u‖ * ‖v - z‖ := abs_real_inner_le_norm u (v - z)
        _ = ‖z - v‖ := by rw [hu_norm, one_mul, norm_sub_rev]
        _ ≤ 1 / (n : ℝ) := hz.2
    linarith

/-- **Small-ball apex avoidance**: for `d ≥ 1`, given compact sets `B : Fin d → Set ℝ^d` and
`p ∈ ℝ^d` such that no hyperplane piercing every `B i` contains `p`, there exists `N ≥ 1` such that
for all `n ≥ N`, no hyperplane piercing every `B i` meets any `B' ⊆ Metric.ball p (1 / n)`. -/
theorem no_hyperplane_inter_ball_of_not_mem {d : ℕ} (hd : 0 < d)
    (B : Fin d → Set (EuclideanSpace ℝ (Fin d))) (hB_comp : ∀ i, IsCompact (B i))
    (p : EuclideanSpace ℝ (Fin d))
    (hno_p : ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
      (∀ i, (B i ∩ (H : Set _)).Nonempty) → p ∉ (H : Set _)) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      ∀ B' : Set (EuclideanSpace ℝ (Fin d)), B' ⊆ Metric.ball p (1 / (n : ℝ)) →
      ∀ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)), H.IsAffineHyperplane →
        (B' ∩ (H : Set _)).Nonempty → ¬ ∀ i, (B i ∩ (H : Set _)).Nonempty := by
  classical
  let P := (Fin d → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
  let a : (Fin d → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun b ↦ b ⟨0, hd⟩
  have ha_cont : Continuous a := continuous_apply (⟨0, hd⟩ : Fin d)
  let Z : Set P := incidencePairSet B a
  have hZ_comp : IsCompact Z := isCompact_incidencePairSet hB_comp ha_cont
  have hZ_p_ne : ∀ q ∈ Z, ⟪q.2, p - q.1 ⟨0, hd⟩⟫_ℝ ≠ 0 := fun ⟨b, u⟩ hq hp0 ↦ by
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hq.1.2
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; norm_num)
    let H := AffineSubspace.hyperplaneOfNormal u ⟪u, b ⟨0, hd⟩⟫_ℝ
    have hH : H.IsAffineHyperplane := AffineSubspace.isAffineHyperplane_hyperplaneOfNormal hu_ne _
    have hpH : p ∈ (H : Set _) := by
      rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu_ne]
      rw [inner_sub_right, sub_eq_zero] at hp0
      exact hp0
    refine hno_p H hH (fun i ↦ ⟨b i, hq.1.1 i (Set.mem_univ _), ?_⟩) hpH
    rw [SetLike.mem_coe, AffineSubspace.mem_hyperplaneOfNormal hu_ne]
    have hi := hq.2 i
    dsimp [a] at hi
    rw [inner_sub_right, sub_eq_zero] at hi
    exact hi
  rcases Z.eq_empty_or_nonempty with hZ_empty | hZ_ne
  · refine ⟨1, Nat.one_pos, fun _ _ _ _ H hH _ hpierce ↦ ?_⟩
    obtain ⟨u, c, hu_norm, hH_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_unit_normal.mp hH
    obtain ⟨b, hb_mem, hbi⟩ := choose_tuple_in_hyperplane_eq B hH_eq hpierce
    have hbu_mem : (b, u) ∈ Z := mem_incidencePairSet_of_hyperplane hb_mem hu_norm fun i ↦ by
      dsimp [a]; rw [inner_sub_right, hbi i, hbi ⟨0, hd⟩, sub_self]
    rw [hZ_empty] at hbu_mem
    exact hbu_mem
  · let g : P → ℝ := fun q ↦ |⟪q.2, p - q.1 ⟨0, hd⟩⟫_ℝ|
    have hg_cont : Continuous g :=
      (continuous_snd.inner
        (continuous_const.sub ((continuous_apply (⟨0, hd⟩ : Fin d)).comp continuous_fst))).abs
    obtain ⟨q_min, hq_min_mem, hq_min⟩ := hZ_comp.exists_isMinOn hZ_ne hg_cont.continuousOn
    let δ : ℝ := g q_min
    have hδ_pos : 0 < δ := abs_pos.mpr (hZ_p_ne q_min hq_min_mem)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N + 1, Nat.succ_pos N, fun n hn B' hB'sub H hH ⟨x, hxB', hxH⟩ hpierce ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos N) hn
    have h1n_lt : 1 / (n : ℝ) < δ := by
      have h1 : 1 / (n : ℝ) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      exact h1.trans_lt hN
    obtain ⟨u, c, hu_norm, hH_eq⟩ :=
      AffineSubspace.isAffineHyperplane_iff_exists_unit_normal.mp hH
    have hxc : ⟪u, x⟫_ℝ = c := hH_eq.subset hxH
    obtain ⟨b, hb_mem, hbi⟩ := choose_tuple_in_hyperplane_eq B hH_eq hpierce
    have hbu_mem : (b, u) ∈ Z := mem_incidencePairSet_of_hyperplane hb_mem hu_norm fun i ↦ by
      dsimp [a]; rw [inner_sub_right, hbi i, hbi ⟨0, hd⟩, sub_self]
    have hδ_le : δ ≤ |⟪u, p - b ⟨0, hd⟩⟫_ℝ| := hq_min hbu_mem
    have hx_ball : ‖p - x‖ < 1 / (n : ℝ) := by
      have hx := hB'sub hxB'
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx
      exact hx
    have hle : |⟪u, p - b ⟨0, hd⟩⟫_ℝ| < 1 / (n : ℝ) := by
      have heq : ⟪u, p - b ⟨0, hd⟩⟫_ℝ = ⟪u, p - x⟫_ℝ := by
        rw [inner_sub_right, inner_sub_right, hbi ⟨0, hd⟩, hxc]
      rw [heq]
      calc
        |⟪u, p - x⟫_ℝ| ≤ ‖u‖ * ‖p - x‖ := abs_real_inner_le_norm u (p - x)
        _ = ‖p - x‖ := by rw [hu_norm, one_mul]
        _ < 1 / (n : ℝ) := hx_ball
    linarith

end ExteriorAvoidance

end Papers.arxiv_2402_10012
