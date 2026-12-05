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

public import Papers.arxiv_2411_17434.TwoOrbit

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Orbit Pairing Lemma and Multi-Orbit Theorem

Formalization of Section 3.1 (*Recovering the action on generic orbits*) of
*Recovering a group from few orbits* (`arXiv:2411.17434`) by Dustin G. Mixon and Brantley Vose:

1. **Orbit pairing lemma (`\label{lem:pairing}`)**:
   - The nearest-neighbor orbit map
     `orbitPairNearest G v w : MulAction.orbit G v → MulAction.orbit G w` sending `x ∈ G v` to
     `argmin_{y ∈ G w} ‖x - y‖`, which is a well-defined `G`-equivariant bijection whenever
     pairwise distances `‖v - h • w‖` are distinct for `h ∈ G` and both orbits have full
     cardinality `Nat.card G` (`orbitPairNearest_equivariant`, `orbitPairNearest_bijective`).
   - Generic orbit pairing (`generic_orbit_pairing`): for generic `(v, w) ∈ V × V`, every
     `σ ∈ subsetAut 𝕜 (multiOrbitUnion G ![v, w])` preserves `MulAction.orbit G v` and is uniquely
     determined by its restriction to `MulAction.orbit G v`.
2. **Multi-orbit theorem (`\label{thm:permutation-extension}`)**:
   - For a finite-dimensional Hilbert space `V` over `F ∈ {ℝ, ℂ}` (`[RCLike F]`) and a finite
     subgroup `G ≤ (V ≃ₗᵢ[F] V)`, whenever `k ≥ complexExtDegree F` (`[ℂ : F]`), for generic
     `(v₀, …, v_{k-1}) ∈ V^k`, the canonical homomorphism
     `multiOrbitToSubsetAut G v : G →* subsetAut F (multiOrbitUnion G v)` is bijective
     (`generic_multiOrbitToSubsetAut_bijective`, `generic_multiOrbitToSubsetAut_mulEquiv`).

## Main declarations

- Orbit pairing lemma: `Papers.arxiv_2411_17434.orbitPairNearest`,
  `Papers.arxiv_2411_17434.orbitPairNearest_spec`,
  `Papers.arxiv_2411_17434.orbitPairNearest_eq_of_le`,
  `Papers.arxiv_2411_17434.orbitPairNearest_equivariant`,
  `Papers.arxiv_2411_17434.orbitPairNearest_bijective`,
  `Papers.arxiv_2411_17434.generic_orbit_pairing`.
- Multi-orbit theorem: `Papers.arxiv_2411_17434.generic_multiOrbitToSubsetAut_bijective`,
  `Papers.arxiv_2411_17434.generic_multiOrbitToSubsetAut_mulEquiv`.

## Source correspondence

- Section 3.1 (`\label{lem:pairing}`, Orbit pairing lemma): `orbitPairNearest`,
  `orbitPairNearest_spec`, `orbitPairNearest_eq_of_le`, `orbitPairNearest_equivariant`,
  `orbitPairNearest_bijective`, `generic_orbit_pairing`.
- Section 3.1 (`\label{thm:permutation-extension}`, Multi-orbit theorem):
  `generic_multiOrbitToSubsetAut_bijective`, `generic_multiOrbitToSubsetAut_mulEquiv`.
-/

@[expose] public section

open Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2411_17434

/-! ### 1. Orbit Pairing Lemma (`\label{lem:pairing}`) -/

section OrbitPairing

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- For a finite group `G` acting on `V`, every point `x : V` admits a nearest neighbor in the
orbit `MulAction.orbit G w`. -/
theorem exists_orbit_nearest (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] (w : V) (x : V) :
    ∃ y : MulAction.orbit G w, ∀ z : MulAction.orbit G w, ‖x - y.1‖ ≤ ‖x - z.1‖ := by
  cases nonempty_fintype G
  let f : G → ℝ := fun g ↦ ‖x - g • w‖
  obtain ⟨g₀, _, hg₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨⟨g₀ • w, MulAction.mem_orbit w g₀⟩, fun z ↦ ?_⟩
  obtain ⟨g, hg⟩ := z.2
  rw [← hg]
  exact hg₀ g (Finset.mem_univ g)

/-- The nearest-neighbor map `β : MulAction.orbit G v → MulAction.orbit G w` sending `x ∈ G v` to a
point `y ∈ G w` minimizing `‖x - y‖`. -/
noncomputable def orbitPairNearest (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] (v w : V)
    (x : MulAction.orbit G v) : MulAction.orbit G w :=
  Classical.choose (exists_orbit_nearest G w x.1)

/-- `orbitPairNearest G v w x` minimizes `‖x - z‖` over all `z ∈ MulAction.orbit G w`. -/
theorem orbitPairNearest_spec (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] (v w : V)
    (x : MulAction.orbit G v) (z : MulAction.orbit G w) :
    ‖x.1 - (orbitPairNearest G v w x).1‖ ≤ ‖x.1 - z.1‖ :=
  Classical.choose_spec (exists_orbit_nearest G w x.1) z

private lemma dist_orbit_smul_eq (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (v w : V) (g h : G) :
    ‖g • v - h • w‖ = ‖v - (g⁻¹ * h) • w‖ := by
  have h1 : ‖g.1 (v - (g⁻¹ * h).1 w)‖ = ‖v - (g⁻¹ * h).1 w‖ :=
    g.1.norm_map (v - (g⁻¹ * h).1 w)
  have h2 : g.1 (v - (g⁻¹ * h).1 w) = g • v - h • w := by
    rw [map_sub]
    have hgh : g.1 ((g⁻¹ * h).1 w) = h.1 w := by
      change (g * (g⁻¹ * h)).1 w = h.1 w
      simp
    rw [hgh]
    rfl
  rw [← h2]
  exact h1

/-- Uniqueness of the nearest neighbor in `MulAction.orbit G w` when `h ↦ ‖v - h • w‖` is
injective on `G`. -/
theorem orbitPairNearest_eq_of_le (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] {v w : V}
    (hdist : ∀ h k : G, h ≠ k → ‖v - h • w‖ ≠ ‖v - k • w‖)
    (x : MulAction.orbit G v) (y : MulAction.orbit G w)
    (hy : ∀ z : MulAction.orbit G w, ‖x.1 - y.1‖ ≤ ‖x.1 - z.1‖) :
    y = orbitPairNearest G v w x := by
  obtain ⟨g, hgx⟩ := x.2
  obtain ⟨h₁, hh₁y⟩ := y.2
  obtain ⟨h₂, hh₂b⟩ := (orbitPairNearest G v w x).2
  have hgx' : g • v = x.1 := hgx
  have hh₁y' : h₁ • w = y.1 := hh₁y
  have hh₂b' : h₂ • w = (orbitPairNearest G v w x).1 := hh₂b
  have hle₁ : ‖x.1 - y.1‖ ≤ ‖x.1 - (orbitPairNearest G v w x).1‖ :=
    hy (orbitPairNearest G v w x)
  have hle₂ : ‖x.1 - (orbitPairNearest G v w x).1‖ ≤ ‖x.1 - y.1‖ :=
    orbitPairNearest_spec G v w x y
  have heq_norm : ‖g • v - h₁ • w‖ = ‖g • v - h₂ • w‖ := by
    rw [hgx', hh₁y', hh₂b']
    exact le_antisymm hle₁ hle₂
  rw [dist_orbit_smul_eq, dist_orbit_smul_eq] at heq_norm
  have hgrp : g⁻¹ * h₁ = g⁻¹ * h₂ := by
    by_contra hne
    exact hdist (g⁻¹ * h₁) (g⁻¹ * h₂) hne heq_norm
  have hh12 : h₁ = h₂ := mul_left_cancel hgrp
  ext
  rw [← hh₁y', ← hh₂b', hh12]

/-- Equivariance of `orbitPairNearest G v w` with respect to any subset automorphism
`σ ∈ subsetAut 𝕜 (multiOrbitUnion G ![v, w])` that maps `MulAction.orbit G v` and
`MulAction.orbit G w` into themselves. -/
theorem orbitPairNearest_equivariant (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] {v w : V}
    (hdist : ∀ h k : G, h ≠ k → ‖v - h • w‖ ≠ ‖v - k • w‖)
    (σ : subsetAut 𝕜 (multiOrbitUnion G ![v, w]))
    (hσv : ∀ x : MulAction.orbit G v,
      (σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![v, w] 0 x.2⟩).1 ∈ MulAction.orbit G v)
    (hσw : ∀ y : MulAction.orbit G w,
      (σ.1 ⟨y.1, orbit_subset_multiOrbitUnion G ![v, w] 1 y.2⟩).1 ∈ MulAction.orbit G w)
    (x : MulAction.orbit G v) :
    orbitPairNearest G v w
      ⟨(σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![v, w] 0 x.2⟩).1, hσv x⟩ =
    ⟨(σ.1 ⟨(orbitPairNearest G v w x).1,
      orbit_subset_multiOrbitUnion G ![v, w] 1 (orbitPairNearest G v w x).2⟩).1,
      hσw (orbitPairNearest G v w x)⟩ := by
  let σv : subsetAut 𝕜 (MulAction.orbit G v) :=
    subsetAutRestrictOfFinite (orbit_subset_multiOrbitUnion G ![v, w] 0) σ hσv
  let σw : subsetAut 𝕜 (MulAction.orbit G w) :=
    subsetAutRestrictOfFinite (orbit_subset_multiOrbitUnion G ![v, w] 1) σ hσw
  change orbitPairNearest G v w (σv.1 x) = σw.1 (orbitPairNearest G v w x)
  refine (orbitPairNearest_eq_of_le G hdist (σv.1 x) (σw.1 (orbitPairNearest G v w x))
    fun z ↦ ?_).symm
  obtain ⟨M, hM⟩ := σ.2
  have hMx : M x.1 = (σv.1 x).1 := hM ⟨x.1, orbit_subset_multiOrbitUnion G ![v, w] 0 x.2⟩
  have hMβ : M (orbitPairNearest G v w x).1 = (σw.1 (orbitPairNearest G v w x)).1 :=
    hM ⟨(orbitPairNearest G v w x).1,
      orbit_subset_multiOrbitUnion G ![v, w] 1 (orbitPairNearest G v w x).2⟩
  have hMinv : M ((σw⁻¹.1 z).1) = z.1 := by
    have h1 := hM ⟨(σw⁻¹.1 z).1, orbit_subset_multiOrbitUnion G ![v, w] 1 (σw⁻¹.1 z).2⟩
    have h2 : (σw.1 (σw⁻¹.1 z)).1 = z.1 := congrArg Subtype.val (σw.1.apply_symm_apply z)
    exact h1.trans h2
  calc
    ‖(σv.1 x).1 - (σw.1 (orbitPairNearest G v w x)).1‖
      = ‖M x.1 - M (orbitPairNearest G v w x).1‖ := by rw [hMx, hMβ]
    _ = ‖M (x.1 - (orbitPairNearest G v w x).1)‖ := by rw [map_sub]
    _ = ‖x.1 - (orbitPairNearest G v w x).1‖ := M.norm_map _
    _ ≤ ‖x.1 - (σw⁻¹.1 z).1‖ := orbitPairNearest_spec G v w x (σw⁻¹.1 z)
    _ = ‖M (x.1 - (σw⁻¹.1 z).1)‖ := (M.norm_map _).symm
    _ = ‖M x.1 - M ((σw⁻¹.1 z).1)‖ := by rw [map_sub]
    _ = ‖(σv.1 x).1 - z.1‖ := by rw [hMx, hMinv]

/-- In particular, `orbitPairNearest G v w` is `G`-equivariant and bijective whenever
`h ↦ ‖v - h • w‖` is injective on `G` and both orbits have full cardinality `Nat.card G`. -/
theorem orbitPairNearest_bijective (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] {v w : V}
    (hdist : ∀ h k : G, h ≠ k → ‖v - h • w‖ ≠ ‖v - k • w‖)
    (hcard_v : Nat.card (MulAction.orbit G v) = Nat.card G)
    (hcard_w : Nat.card (MulAction.orbit G w) = Nat.card G) :
    Function.Bijective (orbitPairNearest G v w) := by
  cases nonempty_fintype G
  have hfin_v : Finite (MulAction.orbit G v) := inferInstance
  have hfin_w : Finite (MulAction.orbit G w) := inferInstance
  cases nonempty_fintype (MulAction.orbit G v)
  cases nonempty_fintype (MulAction.orbit G w)
  have hsurj : Function.Surjective (orbitPairNearest G v w) := by
    intro y
    obtain ⟨k₀, hk₀⟩ := (orbitPairNearest G v w ⟨v, MulAction.mem_orbit_self v⟩).2
    obtain ⟨h, hhy⟩ := y.2
    let g : G := h * k₀⁻¹
    refine ⟨⟨g • v, MulAction.mem_orbit v g⟩, ?_⟩
    have heq := orbitPairNearest_equivariant G hdist (multiOrbitToSubsetAut G ![v, w] g)
      (fun x ↦ by
        obtain ⟨a, ha⟩ := x.2
        have ha' : a • v = x.1 := ha
        change g • x.1 ∈ MulAction.orbit G v
        rw [← ha']
        exact ⟨g * a, (mul_smul g a v).symm⟩)
      (fun z ↦ by
        obtain ⟨a, ha⟩ := z.2
        have ha' : a • w = z.1 := ha
        change g • z.1 ∈ MulAction.orbit G w
        rw [← ha']
        exact ⟨g * a, (mul_smul g a w).symm⟩)
      ⟨v, MulAction.mem_orbit_self v⟩
    ext
    have hlhs :
        (⟨((multiOrbitToSubsetAut G ![v, w] g).1
          ⟨v, orbit_subset_multiOrbitUnion G ![v, w] 0 (MulAction.mem_orbit_self v)⟩).1,
          by exact ⟨g * 1, (mul_smul g 1 v).symm⟩⟩ : MulAction.orbit G v) =
        ⟨g • v, MulAction.mem_orbit v g⟩ := by
      ext; rfl
    rw [← hlhs]
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    have hk₀' : k₀ • w = (orbitPairNearest G v w ⟨v, MulAction.mem_orbit_self v⟩).1 := hk₀
    have hhy' : h • w = y.1 := hhy
    rw [hval, multiOrbitToSubsetAut_apply_coe, ← hk₀', ← hhy', ← mul_smul]
    simp [g]
  have hcard_eq : Fintype.card (MulAction.orbit G v) = Fintype.card (MulAction.orbit G w) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_v, hcard_w]
  exact (Fintype.bijective_iff_surjective_and_card (orbitPairNearest G v w)).2
    ⟨hsurj, hcard_eq⟩

private lemma isGeneric_orbit_dist_ne_of_ne [FiniteDimensional 𝕜 V]
    (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {h k : G} (hhk : h ≠ k) :
    IsGeneric {p : V × V | ‖p.1 - h • p.2‖ ≠ ‖p.1 - k • p.2‖} := by
  let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ 𝕜 V
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ 𝕜 V
  let T : V →ₗ[𝕜] V := k.1.toLinearMap - h.1.toLinearMap
  have hT : T ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    exact hhk (Subtype.ext (LinearIsometryEquiv.toLinearEquiv_injective
      (LinearEquiv.toLinearMap_inj.1 heq.symm)))
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : V, T u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT (LinearMap.ext hall)
  let b := Module.finBasis ℝ (V × V)
  let poly : MvPolynomial (Fin (Module.finrank ℝ (V × V))) ℝ :=
    ∑ i, ∑ j,
      MvPolynomial.C (2 * RCLike.re ⟪(b i).1, T (b j).2⟫_𝕜) *
        MvPolynomial.X i * MvPolynomial.X j
  have hpoly : ∀ p : V × V,
      ‖p.1 - h • p.2‖ ^ 2 - ‖p.1 - k • p.2‖ ^ 2 = MvPolynomial.eval (b.equivFun p) poly := by
    intro p
    have hdiff_sq :
        ‖p.1 - h • p.2‖ ^ 2 - ‖p.1 - k • p.2‖ ^ 2 = 2 * RCLike.re ⟪p.1, T p.2⟫_𝕜 := by
      have hh_norm : ‖h • p.2‖ = ‖p.2‖ := h.1.norm_map p.2
      have hk_norm : ‖k • p.2‖ = ‖p.2‖ := k.1.norm_map p.2
      rw [norm_sub_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), hh_norm, hk_norm]
      have hT_ip : ⟪p.1, T p.2⟫_𝕜 = ⟪p.1, k • p.2⟫_𝕜 - ⟪p.1, h • p.2⟫_𝕜 := by
        simp [T, inner_sub_right]; rfl
      rw [hT_ip, map_sub]
      ring
    rw [hdiff_sq]
    let B : (V × V) →ₗ[ℝ] (V × V) →ₗ[ℝ] ℝ :=
      { toFun := fun q₁ ↦
          { toFun := fun q₂ ↦ 2 * RCLike.re ⟪q₁.1, T q₂.2⟫_𝕜
            map_add' := fun a b ↦ by
              simp only [Prod.snd_add, map_add, inner_add_right]
              ring
            map_smul' := fun r a ↦ by
              change 2 * RCLike.re ⟪q₁.1, T ((r : 𝕜) • a.2)⟫_𝕜 =
                r * (2 * RCLike.re ⟪q₁.1, T a.2⟫_𝕜)
              rw [map_smul, inner_smul_right, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im]
              ring }
        map_add' := fun a b ↦ LinearMap.ext fun q₂ ↦ by
          simp only [Prod.fst_add, inner_add_left, map_add, LinearMap.add_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
          ring
        map_smul' := fun r a ↦ LinearMap.ext fun q₂ ↦ by
          change 2 * RCLike.re ⟪(r : 𝕜) • a.1, T q₂.2⟫_𝕜 =
            r * (2 * RCLike.re ⟪a.1, T q₂.2⟫_𝕜)
          rw [inner_smul_left, RCLike.conj_ofReal, RCLike.mul_re, RCLike.ofReal_re,
            RCLike.ofReal_im]
          ring }
    change B p p = MvPolynomial.eval (b.equivFun p) poly
    conv_lhs => rw [← b.sum_equivFun p]
    simp only [poly, B, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hiff : ∀ p : V × V,
      ‖p.1 - h • p.2‖ ^ 2 - ‖p.1 - k • p.2‖ ^ 2 ≠ 0 ↔ ‖p.1 - h • p.2‖ ≠ ‖p.1 - k • p.2‖ := by
    intro p
    rw [sub_ne_zero]
    exact ⟨fun h heq ↦ h (by rw [heq]), fun h hsq ↦
      h ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq)⟩
  have hne0 :
      ‖(T u₀, u₀).1 - h • (T u₀, u₀).2‖ ^ 2 - ‖(T u₀, u₀).1 - k • (T u₀, u₀).2‖ ^ 2 ≠ 0 := by
    have hdiff_sq :
        ‖T u₀ - h • u₀‖ ^ 2 - ‖T u₀ - k • u₀‖ ^ 2 = 2 * RCLike.re ⟪T u₀, T u₀⟫_𝕜 := by
      have hh_norm : ‖h • u₀‖ = ‖u₀‖ := h.1.norm_map u₀
      have hk_norm : ‖k • u₀‖ = ‖u₀‖ := k.1.norm_map u₀
      rw [norm_sub_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), hh_norm, hk_norm]
      have hT_ip : ⟪T u₀, T u₀⟫_𝕜 = ⟪T u₀, k • u₀⟫_𝕜 - ⟪T u₀, h • u₀⟫_𝕜 := by
        calc
          ⟪T u₀, T u₀⟫_𝕜 = ⟪T u₀, k • u₀ - h • u₀⟫_𝕜 := rfl
          _ = ⟪T u₀, k • u₀⟫_𝕜 - ⟪T u₀, h • u₀⟫_𝕜 := inner_sub_right _ _ _
      rw [hT_ip, map_sub]
      ring
    dsimp only
    rw [hdiff_sq, inner_self_eq_norm_sq_to_K]
    norm_cast
    simp [hu₀]
  have hgen := isGeneric_of_mvPolynomial_exists_ne_zero b ⟨poly, hpoly⟩ ⟨(T u₀, u₀), hne0⟩
  convert hgen using 1
  ext p
  exact (hiff p).symm

/-- **Orbit pairing lemma (`\label{lem:pairing}`)**: for a finite-dimensional real or complex
Hilbert space `V` and a finite subgroup `G ≤ (V ≃ₗᵢ[𝕜] V)`, for generic `(v, w) ∈ V × V`, every
`σ ∈ subsetAut 𝕜 (multiOrbitUnion G ![v, w])` preserves `MulAction.orbit G v`, and any two
elements of `subsetAut 𝕜 (multiOrbitUnion G ![v, w])` with the same restriction to
`MulAction.orbit G v` are equal. -/
theorem generic_orbit_pairing [FiniteDimensional 𝕜 V]
    (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] :
    IsGenericCond fun p : V × V ↦
      ∃ hinv : ∀ (σ : subsetAut 𝕜 (multiOrbitUnion G ![p.1, p.2]))
          (x : MulAction.orbit G p.1),
        (σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1 ∈
          MulAction.orbit G p.1,
      ∀ σ τ : subsetAut 𝕜 (multiOrbitUnion G ![p.1, p.2]),
        subsetAutRestrictOfFinite (orbit_subset_multiOrbitUnion G ![p.1, p.2] 0) σ (hinv σ) =
        subsetAutRestrictOfFinite (orbit_subset_multiOrbitUnion G ![p.1, p.2] 0) τ (hinv τ) →
        σ = τ := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · refine isGenericCond_true.mono fun p _ ↦ ?_
    refine ⟨fun _ x ↦ MulAction.mem_orbit_iff.mpr ⟨1, Subsingleton.elim _ _⟩, fun σ τ _ ↦ ?_⟩
    ext x
    exact Subsingleton.elim _ _
  · have hpair : ∀ q : {q : G × G // q.1 ≠ q.2},
        IsGenericCond (fun p : V × V ↦ ‖p.1 - q.1.1 • p.2‖ ≠ ‖p.1 - q.1.2 • p.2‖) :=
      fun q ↦ (isGeneric_orbit_dist_ne_of_ne G q.2).isGenericCond
    refine ((((isGeneric_norm_ne_norm (𝕜 := 𝕜) (V := V)).isGenericCond.and
      (isGenericCond_forall_finite hpair)).and
      (generic_natCard_orbit_eq G).fst).and
      (generic_natCard_orbit_eq G).snd).mono
      fun p ⟨⟨⟨hnorm, hdist⟩, hcard_v⟩, hcard_w⟩ ↦ ?_
    have hinv_v : ∀ (σ : subsetAut 𝕜 (multiOrbitUnion G ![p.1, p.2]))
        (x : MulAction.orbit G p.1),
        (σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1 ∈
          MulAction.orbit G p.1 := by
      intro σ x
      have hmem := (σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).2
      rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hmem
      rcases hmem with hv | ⟨g, hg⟩
      · exact hv
      · exfalso
        apply hnorm
        obtain ⟨a, ha⟩ := x.2
        have ha' : a • p.1 = x.1 := ha
        have hg' : g • p.2 = (σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1 := hg
        have hn1 : ‖(σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1‖ = ‖p.1‖ := by
          rw [subsetAut_norm_eq, ← ha']
          exact a.1.norm_map p.1
        have hn2 : ‖(σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1‖ = ‖p.2‖ := by
          rw [← hg']
          exact g.1.norm_map p.2
        exact hn1.symm.trans hn2
    have hinv_w : ∀ (σ : subsetAut 𝕜 (multiOrbitUnion G ![p.1, p.2]))
        (y : MulAction.orbit G p.2),
        (σ.1 ⟨y.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 1 y.2⟩).1 ∈
          MulAction.orbit G p.2 := by
      intro σ y
      have hmem := (σ.1 ⟨y.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 1 y.2⟩).2
      rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hmem
      rcases hmem with ⟨g, hg⟩ | hw
      · exfalso
        apply hnorm
        obtain ⟨a, ha⟩ := y.2
        have ha' : a • p.2 = y.1 := ha
        have hg' : g • p.1 = (σ.1 ⟨y.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 1 y.2⟩).1 := hg
        have hn1 : ‖(σ.1 ⟨y.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 1 y.2⟩).1‖ = ‖p.2‖ := by
          rw [subsetAut_norm_eq, ← ha']
          exact a.1.norm_map p.2
        have hn2 : ‖(σ.1 ⟨y.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 1 y.2⟩).1‖ = ‖p.1‖ := by
          rw [← hg']
          exact g.1.norm_map p.1
        exact hn2.symm.trans hn1
      · exact hw
    refine ⟨hinv_v, fun σ τ hres ↦ ?_⟩
    have hdist' : ∀ h k : G, h ≠ k → ‖p.1 - h • p.2‖ ≠ ‖p.1 - k • p.2‖ :=
      fun h k hhk ↦ hdist ⟨(h, k), hhk⟩
    have hβ_bij := orbitPairNearest_bijective G hdist' hcard_v hcard_w
    ext z
    have hz := z.2
    rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hz
    rcases hz with hzv | hzw
    · exact congrArg (fun ρ : subsetAut 𝕜 (MulAction.orbit G p.1) ↦ (ρ.1 ⟨z.1, hzv⟩).1) hres
    · obtain ⟨x, hx⟩ := hβ_bij.2 ⟨z.1, hzw⟩
      have hσ_eq := congrArg Subtype.val
        (orbitPairNearest_equivariant G hdist' σ (hinv_v σ) (hinv_w σ) x)
      have hτ_eq := congrArg Subtype.val
        (orbitPairNearest_equivariant G hdist' τ (hinv_v τ) (hinv_w τ) x)
      have hxv : (σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1 =
          (τ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1 :=
        congrArg (fun ρ : subsetAut 𝕜 (MulAction.orbit G p.1) ↦ (ρ.1 x).1) hres
      have hsub_x :
          (⟨(σ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1, hinv_v σ x⟩ :
            MulAction.orbit G p.1) =
          ⟨(τ.1 ⟨x.1, orbit_subset_multiOrbitUnion G ![p.1, p.2] 0 x.2⟩).1, hinv_v τ x⟩ :=
        Subtype.ext hxv
      have hx_val : (orbitPairNearest G p.1 p.2 x).1 = z.1 := congrArg Subtype.val hx
      have hz_eq :
          (⟨(orbitPairNearest G p.1 p.2 x).1,
              orbit_subset_multiOrbitUnion G ![p.1, p.2] 1
                (orbitPairNearest G p.1 p.2 x).2⟩ :
            multiOrbitUnion G ![p.1, p.2]) = z :=
        Subtype.ext hx_val
      dsimp only at hσ_eq hτ_eq
      rw [← hz_eq, ← hσ_eq, ← hτ_eq, hsub_x]

end OrbitPairing

/-! ### 2. Multi-Orbit Theorem (`\label{thm:permutation-extension}`) -/

section MultiOrbitTheorem

private lemma generic_orbitToSubsetAut_bijective_of_I_ne_zero
    {F V : Type*} [RCLike F] [NormedAddCommGroup V] [InnerProductSpace F V]
    [FiniteDimensional F V] (hI : (RCLike.I : F) ≠ 0)
    (G : Subgroup (V ≃ₗᵢ[F] V)) [Finite G] :
    IsGenericCond fun v : V ↦ Function.Bijective (orbitToSubsetAut G v) := by
  have him : RCLike.im (RCLike.I : F) = 1 :=
    (RCLike.I_eq_zero_or_im_I_eq_one (K := F)).resolve_left hI
  have hsurj_rc : Function.Surjective (rclikeToComplex F) := fun w ↦
    ⟨(w.re : F) + (w.im : F) * RCLike.I, by
      simp [rclikeToComplex_apply, him, Complex.re_add_im]⟩
  let eFC : F ≃+* ℂ :=
    RingEquiv.ofBijective (rclikeToComplex F) ⟨(rclikeToComplex F).injective, hsurj_rc⟩
  have heFC_re (z : F) : (eFC z).re = RCLike.re z := by
    change (rclikeToComplex F z).re = RCLike.re z
    rw [rclikeToComplex_apply]
    simp
  have heFC_im (z : F) : (eFC z).im = RCLike.im z := by
    change (rclikeToComplex F z).im = RCLike.im z
    rw [rclikeToComplex_apply]
    simp
  let _ : Module ℂ V := Module.compHom V eFC.symm.toRingHom
  have hsmul_def (c : ℂ) (x : V) : (c • x : V) = (eFC.symm c : F) • x := rfl
  have hnorm_symm (c : ℂ) : ‖eFC.symm c‖ = ‖c‖ := by
    have hsq : ‖eFC.symm c‖ ^ 2 = ‖c‖ ^ 2 := by
      have hre_c : (RCLike.re (eFC.symm c) : ℝ) = c.re := by
        rw [← heFC_re, eFC.apply_symm_apply]
      have him_c : (RCLike.im (eFC.symm c) : ℝ) = c.im := by
        rw [← heFC_im, eFC.apply_symm_apply]
      have h2 : ‖eFC.symm c‖ ^ 2 =
          RCLike.re (eFC.symm c) * RCLike.re (eFC.symm c) +
            RCLike.im (eFC.symm c) * RCLike.im (eFC.symm c) :=
        RCLike.norm_sq_eq_def_ax (eFC.symm c)
      rw [h2, hre_c, him_c, Complex.sq_norm, Complex.normSq_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
  let _ : InnerProductSpace ℂ V :=
    { inner := fun x y ↦ eFC ⟪x, y⟫_F
      norm_smul_le := fun c x ↦ by
        rw [hsmul_def, norm_smul, hnorm_symm]
      norm_sq_eq_re_inner := fun x ↦ by
        change ‖x‖ ^ 2 = (eFC ⟪x, x⟫_F).re
        rw [heFC_re, inner_self_eq_norm_sq_to_K]
        simp
      conj_inner_symm := fun x y ↦ by
        change starRingEnd ℂ (eFC ⟪y, x⟫_F) = eFC ⟪x, y⟫_F
        rw [← inner_conj_symm (𝕜 := F) y x]
        apply Complex.ext
        · change (eFC (starRingEnd F ⟪x, y⟫_F)).re = (eFC ⟪x, y⟫_F).re
          rw [heFC_re, heFC_re, RCLike.conj_re]
        · change -(eFC (starRingEnd F ⟪x, y⟫_F)).im = (eFC ⟪x, y⟫_F).im
          rw [heFC_im, heFC_im, RCLike.conj_im, neg_neg]
      add_left := fun x y z ↦ by
        change eFC ⟪x + y, z⟫_F = eFC ⟪x, z⟫_F + eFC ⟪y, z⟫_F
        rw [inner_add_left, map_add]
      smul_left := fun x y c ↦ by
        change eFC ⟪(eFC.symm c : F) • x, y⟫_F = starRingEnd ℂ c * eFC ⟪x, y⟫_F
        rw [inner_smul_left, map_mul]
        congr 1
        apply Complex.ext
        · change (eFC (starRingEnd F (eFC.symm c))).re = c.re
          rw [heFC_re, RCLike.conj_re, ← heFC_re, eFC.apply_symm_apply]
        · change (eFC (starRingEnd F (eFC.symm c))).im = -c.im
          rw [heFC_im, RCLike.conj_im, ← heFC_im, eFC.apply_symm_apply] }
  have : FiniteDimensional ℂ V := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := F) (M := V)
    refine Module.Finite.of_fg_top ⟨s, ?_⟩
    rw [eq_top_iff]
    intro x hx_top
    clear hx_top
    have hx : x ∈ Submodule.span F (s : Set V) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add a b _ _ iha ihb => exact Submodule.add_mem _ iha ihb
    | smul a y _ ihy =>
      have hsm : a • y = (eFC a : ℂ) • y := by
        rw [hsmul_def, eFC.symm_apply_apply]
      rw [hsm]
      exact Submodule.smul_mem _ (eFC a) ihy
  let liftIso : (V ≃ₗᵢ[F] V) ≃* (V ≃ₗᵢ[ℂ] V) :=
    { toFun := fun M ↦
        { toFun := M
          invFun := M.symm
          left_inv := M.left_inv
          right_inv := M.right_inv
          map_add' := M.map_add
          map_smul' := fun c x ↦ M.map_smul (eFC.symm c) x
          norm_map' := M.norm_map }
      invFun := fun M ↦
        { toFun := M
          invFun := M.symm
          left_inv := M.left_inv
          right_inv := M.right_inv
          map_add' := M.map_add
          map_smul' := fun a x ↦ by
            have hsm : a • x = (eFC a : ℂ) • x := by
              rw [hsmul_def, eFC.symm_apply_apply]
            have hsm2 : a • M x = (eFC a : ℂ) • M x := by
              rw [hsmul_def, eFC.symm_apply_apply]
            change M (a • x) = a • M x
            rw [hsm, hsm2, M.map_smul]
          norm_map' := M.norm_map }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let Gℂ : Subgroup (V ≃ₗᵢ[ℂ] V) := G.map liftIso.toMonoidHom
  let eG : G ≃* Gℂ := G.equivMapOfInjective liftIso.toMonoidHom liftIso.injective
  have : Finite Gℂ := Finite.of_equiv G eG.toEquiv
  refine (generic_orbitToSubsetAut_bijective Gℂ).mono fun v hbijℂ ↦ ?_
  have horb : MulAction.orbit Gℂ v = MulAction.orbit G v := by
    ext y
    simp only [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g', rfl⟩
      obtain ⟨g, rfl⟩ := eG.surjective g'
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨eG g, rfl⟩
  refine ⟨fun g h hgh ↦ ?_, fun σ ↦ ?_⟩
  · apply eG.injective
    apply hbijℂ.1
    ext x
    have hx' : x.1 ∈ MulAction.orbit G v := horb ▸ x.2
    exact congrArg (fun ρ : subsetAut F (MulAction.orbit G v) ↦
      (ρ.1 ⟨x.1, hx'⟩).1) hgh
  · let σℂ : subsetAut ℂ (MulAction.orbit Gℂ v) :=
      ⟨{ toFun := fun x ↦
           let y : V := (σ.1 ⟨x.1, horb ▸ x.2⟩).1
           ⟨y, show y ∈ MulAction.orbit Gℂ v by rw [horb]; exact (σ.1 ⟨x.1, horb ▸ x.2⟩).2⟩
         invFun := fun x ↦
           let y : V := (σ⁻¹.1 ⟨x.1, horb ▸ x.2⟩).1
           ⟨y, show y ∈ MulAction.orbit Gℂ v by rw [horb]; exact (σ⁻¹.1 ⟨x.1, horb ▸ x.2⟩).2⟩
         left_inv := fun x ↦ Subtype.ext (by simp)
         right_inv := fun x ↦ Subtype.ext (by simp) },
       by
         obtain ⟨M, hM⟩ := σ.2
         exact ⟨liftIso M, fun x ↦ hM ⟨x.1, horb ▸ x.2⟩⟩⟩
    obtain ⟨g', hg'⟩ := hbijℂ.2 σℂ
    obtain ⟨g, rfl⟩ := eG.surjective g'
    refine ⟨g, ?_⟩
    ext x
    exact congrArg (fun ρ : subsetAut ℂ (MulAction.orbit Gℂ v) ↦
      (ρ.1 ⟨x.1, horb.symm ▸ x.2⟩).1) hg'

private lemma generic_multiOrbitToSubsetAut_bijective_two_of_I_ne_zero
    {F V : Type*} [RCLike F] [NormedAddCommGroup V] [InnerProductSpace F V]
    [FiniteDimensional F V] (hI : (RCLike.I : F) ≠ 0)
    (G : Subgroup (V ≃ₗᵢ[F] V)) [Finite G] :
    IsGenericCond fun p : V × V ↦ Function.Bijective (multiOrbitToSubsetAut G ![p.1, p.2]) := by
  have h1ℂ := generic_orbitToSubsetAut_bijective_of_I_ne_zero hI G
  refine (((generic_natCard_orbit_eq G).fst.and h1ℂ.fst).and
    (generic_orbit_pairing G)).mono
    fun p ⟨⟨hcard, hbij1⟩, ⟨hinv, huniq⟩⟩ ↦ ?_
  have hinj : Function.Injective (multiOrbitToSubsetAut G ![p.1, p.2]) :=
    multiOrbitToSubsetAut_injective_of_natCard_eq G ⟨0, hcard⟩
  refine ⟨hinj, fun σ ↦ ?_⟩
  let σ₀ : subsetAut F (MulAction.orbit G p.1) :=
    subsetAutRestrictOfFinite (orbit_subset_multiOrbitUnion G ![p.1, p.2] 0) σ (hinv σ)
  obtain ⟨g, hg⟩ := hbij1.2 σ₀
  refine ⟨g, huniq (multiOrbitToSubsetAut G ![p.1, p.2] g) σ ?_⟩
  ext x
  exact congrArg (fun ρ : subsetAut F (MulAction.orbit G p.1) ↦ (ρ.1 x).1) hg

private lemma generic_multiOrbitToSubsetAut_bijective_two
    {F V : Type*} [RCLike F] [NormedAddCommGroup V] [InnerProductSpace F V]
    [FiniteDimensional F V] (G : Subgroup (V ≃ₗᵢ[F] V)) [Finite G] :
    IsGenericCond fun p : V × V ↦ Function.Bijective (multiOrbitToSubsetAut G ![p.1, p.2]) := by
  by_cases hI : (RCLike.I : F) = 0
  · let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal F V
    have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ F V
    have hsurj : Function.Surjective (algebraMap ℝ F) := fun z ↦
      ⟨RCLike.re z, by simpa [hI] using RCLike.re_add_im z⟩
    let liftIso : (V ≃ₗᵢ[F] V) ≃* (V ≃ₗᵢ[ℝ] V) :=
      { toFun := fun M ↦
          { toFun := M
            invFun := M.symm
            left_inv := M.left_inv
            right_inv := M.right_inv
            map_add' := M.map_add
            map_smul' := fun r x ↦ by
              change M (algebraMap ℝ F r • x) = algebraMap ℝ F r • M x
              exact M.map_smul (algebraMap ℝ F r) x
            norm_map' := M.norm_map }
        invFun := fun M ↦
          { toFun := M
            invFun := M.symm
            left_inv := M.left_inv
            right_inv := M.right_inv
            map_add' := M.map_add
            map_smul' := fun a x ↦ by
              obtain ⟨r, rfl⟩ := hsurj a
              change M (algebraMap ℝ F r • x) = algebraMap ℝ F r • M x
              exact M.map_smul r x
            norm_map' := M.norm_map }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let Gℝ : Subgroup (V ≃ₗᵢ[ℝ] V) := G.map liftIso.toMonoidHom
    let eG : G ≃* Gℝ := G.equivMapOfInjective liftIso.toMonoidHom liftIso.injective
    have : Finite Gℝ := Finite.of_equiv G eG.toEquiv
    refine (generic_twoOrbitToSubsetAut_bijective Gℝ).mono fun p hbijℝ ↦ ?_
    have hunion : multiOrbitUnion Gℝ ![p.1, p.2] = multiOrbitUnion G ![p.1, p.2] := by
      ext y
      simp only [mem_multiOrbitUnion_iff, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨i, g', rfl⟩
        obtain ⟨g, rfl⟩ := eG.surjective g'
        exact ⟨i, g, rfl⟩
      · rintro ⟨i, g, rfl⟩
        exact ⟨i, eG g, rfl⟩
    refine ⟨fun g h hgh ↦ ?_, fun σ ↦ ?_⟩
    · apply eG.injective
      apply hbijℝ.1
      ext x
      have hx' : x.1 ∈ multiOrbitUnion G ![p.1, p.2] := hunion ▸ x.2
      exact congrArg (fun ρ : subsetAut F (multiOrbitUnion G ![p.1, p.2]) ↦
        (ρ.1 ⟨x.1, hx'⟩).1) hgh
    · let σℝ : subsetAut ℝ (multiOrbitUnion Gℝ ![p.1, p.2]) :=
        ⟨{ toFun := fun x ↦
             let y : V := (σ.1 ⟨x.1, hunion ▸ x.2⟩).1
             ⟨y, show y ∈ multiOrbitUnion Gℝ ![p.1, p.2] by
               rw [hunion]; exact (σ.1 ⟨x.1, hunion ▸ x.2⟩).2⟩
           invFun := fun x ↦
             let y : V := (σ⁻¹.1 ⟨x.1, hunion ▸ x.2⟩).1
             ⟨y, show y ∈ multiOrbitUnion Gℝ ![p.1, p.2] by
               rw [hunion]; exact (σ⁻¹.1 ⟨x.1, hunion ▸ x.2⟩).2⟩
           left_inv := fun x ↦ Subtype.ext (by simp)
           right_inv := fun x ↦ Subtype.ext (by simp) },
         by
           obtain ⟨M, hM⟩ := σ.2
           exact ⟨liftIso M, fun x ↦ hM ⟨x.1, hunion ▸ x.2⟩⟩⟩
      obtain ⟨g', hg'⟩ := hbijℝ.2 σℝ
      obtain ⟨g, rfl⟩ := eG.surjective g'
      refine ⟨g, ?_⟩
      ext x
      exact congrArg (fun ρ : subsetAut ℝ (multiOrbitUnion Gℝ ![p.1, p.2]) ↦
        (ρ.1 ⟨x.1, hunion.symm ▸ x.2⟩).1) hg'
  · exact generic_multiOrbitToSubsetAut_bijective_two_of_I_ne_zero hI G

private lemma generic_multiOrbitToSubsetAut_bijective_one
    {F V : Type*} [RCLike F] [NormedAddCommGroup V] [InnerProductSpace F V]
    [FiniteDimensional F V] (hI : (RCLike.I : F) ≠ 0)
    (G : Subgroup (V ≃ₗᵢ[F] V)) [Finite G] :
    IsGenericCond fun v : Fin 1 → V ↦ Function.Bijective (multiOrbitToSubsetAut G v) := by
  refine ((isGenericCond_comp_homeomorph (Homeomorph.funUnique (Fin 1) V)).2
    (generic_orbitToSubsetAut_bijective_of_I_ne_zero hI G)).mono fun v hbij ↦ ?_
  have hunion : multiOrbitUnion G v = MulAction.orbit G (v 0) := by
    ext y
    simp [mem_multiOrbitUnion_iff]
  refine ⟨fun g h hgh ↦ hbij.1 ?_, fun σ ↦ ?_⟩
  · ext x
    exact congrArg (fun ρ : subsetAut F (multiOrbitUnion G v) ↦
      (ρ.1 ⟨x.1, hunion.symm ▸ x.2⟩).1) hgh
  · let σ₀ : subsetAut F (MulAction.orbit G (v 0)) :=
      ⟨{ toFun := fun x ↦
           let y : V := (σ.1 ⟨x.1, hunion.symm ▸ x.2⟩).1
           ⟨y, show y ∈ MulAction.orbit G (v 0) by
             rw [← hunion]; exact (σ.1 ⟨x.1, hunion.symm ▸ x.2⟩).2⟩
         invFun := fun x ↦
           let y : V := (σ⁻¹.1 ⟨x.1, hunion.symm ▸ x.2⟩).1
           ⟨y, show y ∈ MulAction.orbit G (v 0) by
             rw [← hunion]; exact (σ⁻¹.1 ⟨x.1, hunion.symm ▸ x.2⟩).2⟩
         left_inv := fun x ↦ Subtype.ext (by simp)
         right_inv := fun x ↦ Subtype.ext (by simp) },
       by
         obtain ⟨M, hM⟩ := σ.2
         exact ⟨M, fun x ↦ hM ⟨x.1, hunion.symm ▸ x.2⟩⟩⟩
    obtain ⟨g, hg⟩ := hbij.2 σ₀
    refine ⟨g, ?_⟩
    ext x
    exact congrArg (fun ρ : subsetAut F (MulAction.orbit G (v 0)) ↦
      (ρ.1 ⟨x.1, hunion ▸ x.2⟩).1) hg

/-- **Multi-orbit theorem (bijectivity form)** (`\label{thm:permutation-extension}`):
for a finite-dimensional Hilbert space `V` over `F ∈ {ℝ, ℂ}` (`[RCLike F]`) and a finite subgroup
`G ≤ (V ≃ₗᵢ[F] V)`, whenever `complexExtDegree F ≤ k`, for generic `v : Fin k → V`, the canonical
action homomorphism `multiOrbitToSubsetAut G v : G →* subsetAut F (multiOrbitUnion G v)` is
bijective. -/
theorem generic_multiOrbitToSubsetAut_bijective {F V : Type*} [RCLike F]
    [NormedAddCommGroup V] [InnerProductSpace F V] [FiniteDimensional F V]
    (G : Subgroup (V ≃ₗᵢ[F] V)) [Finite G] {k : ℕ} (hk : complexExtDegree F ≤ k) :
    IsGenericCond fun v : Fin k → V ↦ Function.Bijective (multiOrbitToSubsetAut G v) := by
  have hk1 : 1 ≤ k := le_trans (one_le_complexExtDegree F) hk
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · have hI : (RCLike.I : F) ≠ 0 := by
      intro hI0
      have h2 := complexExtDegree_eq_two_of_I_eq_zero hI0
      omega
    exact generic_multiOrbitToSubsetAut_bijective_one hI G
  · rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
    · refine ((isGenericCond_comp_homeomorph (Homeomorph.finTwoArrow (X := V))).2
        (generic_multiOrbitToSubsetAut_bijective_two G)).mono fun v hbij ↦ ?_
      have hv : ![(Homeomorph.finTwoArrow v).1, (Homeomorph.finTwoArrow v).2] = v := by
        ext i; fin_cases i <;> rfl
      rwa [hv] at hbij
    · let i0 : Fin k := ⟨0, by omega⟩
      have hpair : ∀ j : {j : Fin k // j ≠ i0},
          IsGenericCond (fun v : Fin k → V ↦
            Function.Bijective (multiOrbitToSubsetAut G ![v i0, v j.1])) :=
        fun j ↦ (generic_multiOrbitToSubsetAut_bijective_two G).comp_pair_of_ne j.2.symm
      rcases subsingleton_or_nontrivial V with hsub | hnontriv
      · refine isGenericCond_true.mono fun v _ ↦ ?_
        refine ⟨fun g h _ ↦ Subtype.ext (LinearIsometryEquiv.ext fun x ↦ Subsingleton.elim _ _),
          fun σ ↦ ⟨1, ?_⟩⟩
        ext x
        exact Subsingleton.elim _ _
      · have hnorms : ∀ q : {q : Fin k × Fin k // q.1 ≠ q.2},
            IsGenericCond (fun v : Fin k → V ↦ ‖v q.1.1‖ ≠ ‖v q.1.2‖) :=
          fun q ↦ (isGeneric_norm_ne_norm (𝕜 := F) (V := V)).isGenericCond.comp_pair_of_ne q.2
        refine (((generic_natCard_orbit_eq G).comp_eval i0 |>.and
          (isGenericCond_forall_finite hpair)).and
          (isGenericCond_forall_finite hnorms)).mono
          fun v ⟨⟨hcard0, hpair_bij⟩, hnorm_ne⟩ ↦ ?_
        have hinj : Function.Injective (multiOrbitToSubsetAut G v) :=
          multiOrbitToSubsetAut_injective_of_natCard_eq G ⟨i0, hcard0⟩
        have hsmul0_inj : Function.Injective (fun g : G ↦ g • v i0) :=
          natCard_orbit_eq_iff_smul_injective.1 hcard0
        refine ⟨hinj, fun σ ↦ ?_⟩
        have hsub_pair (j : Fin k) :
            multiOrbitUnion G ![v i0, v j] ⊆ multiOrbitUnion G v := by
          intro y hy
          rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hy
          rw [mem_multiOrbitUnion_iff]
          rcases hy with h0 | hj
          · exact ⟨i0, h0⟩
          · exact ⟨j, hj⟩
        have hinv_pair (j : Fin k) (x : multiOrbitUnion G ![v i0, v j]) :
            (σ.1 ⟨x.1, hsub_pair j x.2⟩).1 ∈ multiOrbitUnion G ![v i0, v j] := by
          have hmem := (σ.1 ⟨x.1, hsub_pair j x.2⟩).2
          rw [mem_multiOrbitUnion_iff] at hmem
          obtain ⟨l, hl⟩ := hmem
          have hx := x.2
          rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two] at hx
          have hnorm_eq_l : ‖(σ.1 ⟨x.1, hsub_pair j x.2⟩).1‖ = ‖v l‖ := by
            obtain ⟨a, ha⟩ := hl
            have ha' : a • v l = (σ.1 ⟨x.1, hsub_pair j x.2⟩).1 := ha
            rw [← ha']
            exact a.1.norm_map (v l)
          rw [subsetAut_norm_eq] at hnorm_eq_l
          rw [mem_multiOrbitUnion_iff, Fin.exists_fin_two]
          rcases hx with ⟨a, ha⟩ | ⟨a, ha⟩
          · have ha' : a • v i0 = x.1 := ha
            have hnorm_i0 : ‖x.1‖ = ‖v i0‖ := by rw [← ha']; exact a.1.norm_map (v i0)
            have hli0 : l = i0 := by
              by_contra hne
              exact hnorm_ne ⟨(l, i0), hne⟩ (hnorm_eq_l.symm.trans hnorm_i0)
            exact Or.inl (hli0 ▸ hl)
          · have ha' : a • v j = x.1 := ha
            have hnorm_j : ‖x.1‖ = ‖v j‖ := by rw [← ha']; exact a.1.norm_map (v j)
            have hlj : l = j := by
              by_contra hne
              exact hnorm_ne ⟨(l, j), hne⟩ (hnorm_eq_l.symm.trans hnorm_j)
            exact Or.inr (hlj ▸ hl)
        have hpair_el (j : Fin k) (hji : j ≠ i0) :
            ∃ gj : G, ∀ x : multiOrbitUnion G ![v i0, v j],
              (σ.1 ⟨x.1, hsub_pair j x.2⟩).1 = gj • x.1 := by
          let σj : subsetAut F (multiOrbitUnion G ![v i0, v j]) :=
            subsetAutRestrictOfFinite (hsub_pair j) σ (hinv_pair j)
          obtain ⟨gj, hgj⟩ := (hpair_bij ⟨j, hji⟩).2 σj
          refine ⟨gj, fun x ↦ ?_⟩
          have hx := congrArg
            (fun ρ : subsetAut F (multiOrbitUnion G ![v i0, v j]) ↦ (ρ.1 x).1) hgj
          exact hx.symm
        let i1 : Fin k := ⟨1, by omega⟩
        have hi1 : i1 ≠ i0 := by
          intro h
          have : (1 : ℕ) = 0 := congrArg Fin.val h
          omega
        obtain ⟨g1, hg1⟩ := hpair_el i1 hi1
        refine ⟨g1, ?_⟩
        ext y
        have hy := y.2
        rw [mem_multiOrbitUnion_iff] at hy
        obtain ⟨j, hj⟩ := hy
        by_cases hji0 : j = i0
        · have hy0 : y.1 ∈ multiOrbitUnion G ![v i0, v i1] :=
            orbit_subset_multiOrbitUnion G ![v i0, v i1] 0 (hji0 ▸ hj)
          have hsub_y :
              (⟨y.1, hsub_pair i1 hy0⟩ : multiOrbitUnion G v) = y := Subtype.ext rfl
          rw [← hsub_y]
          exact (hg1 ⟨y.1, hy0⟩).symm
        · obtain ⟨gj, hgj⟩ := hpair_el j hji0
          have hv0_i1 : v i0 ∈ multiOrbitUnion G ![v i0, v i1] :=
            self_mem_multiOrbitUnion G ![v i0, v i1] 0
          have hv0_j : v i0 ∈ multiOrbitUnion G ![v i0, v j] :=
            self_mem_multiOrbitUnion G ![v i0, v j] 0
          have h_eq_v0 : gj • v i0 = g1 • v i0 := by
            have h1 := hgj ⟨v i0, hv0_j⟩
            have h2 := hg1 ⟨v i0, hv0_i1⟩
            exact h1.symm.trans h2
          have hgj_eq : gj = g1 := hsmul0_inj h_eq_v0
          have hyj : y.1 ∈ multiOrbitUnion G ![v i0, v j] :=
            orbit_subset_multiOrbitUnion G ![v i0, v j] 1 hj
          have hsub_y :
              (⟨y.1, hsub_pair j hyj⟩ : multiOrbitUnion G v) = y := Subtype.ext rfl
          rw [← hsub_y, hgj ⟨y.1, hyj⟩, hgj_eq]
          rfl

/-- **Multi-orbit theorem (isomorphism form)** (`\label{thm:permutation-extension}`):
for a finite-dimensional Hilbert space `V` over `F ∈ {ℝ, ℂ}` (`[RCLike F]`) and a finite subgroup
`G ≤ (V ≃ₗᵢ[F] V)`, whenever `complexExtDegree F ≤ k`, for generic `v : Fin k → V`, `G` is
isomorphic to `subsetAut F (multiOrbitUnion G v)`. -/
theorem generic_multiOrbitToSubsetAut_mulEquiv {F V : Type*} [RCLike F]
    [NormedAddCommGroup V] [InnerProductSpace F V] [FiniteDimensional F V]
    (G : Subgroup (V ≃ₗᵢ[F] V)) [Finite G] {k : ℕ} (hk : complexExtDegree F ≤ k) :
    IsGenericCond fun v : Fin k → V ↦ Nonempty (G ≃* subsetAut F (multiOrbitUnion G v)) :=
  (generic_multiOrbitToSubsetAut_bijective G hk).mono fun v hbij ↦
    ⟨MulEquiv.ofBijective (multiOrbitToSubsetAut G v) hbij⟩

end MultiOrbitTheorem

end Papers.arxiv_2411_17434
