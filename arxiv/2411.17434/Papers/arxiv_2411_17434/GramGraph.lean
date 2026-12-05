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

public import Papers.arxiv_2411_17434.Digraphs

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Gram Graph Characterization, One-Orbit Theorem, and Real Gram Graph Conjecture

Formalization of the first half of Section 2 (`\label{sec.abstract recovery}`) of
*Recovering a group from few orbits* (`arXiv:2411.17434`) by Dustin G. Mixon and Brantley Vose:

1. **Gram graph characterization (`\label{Gram-graph-characterization}`,
   `\label{thm.generic gram graph}`)**:
   the linear operator kernel `gramGraphKernel 𝕜 G` (`g` over `ℂ` and `g + g⁻¹` over `ℝ`), the
   complete edge-labeled Cayley-type digraph `cayleyLambdaGraph 𝕜 G` (isomorphic over `ℂ` to
   `completeCayleyGraph G`), the generic level-set equivalence
   `generic_inner_orbit_levelSets_iff_gramGraphKernel`, and the generic isomorphism
   `generic_gramGraph_iso_cayleyLambdaGraph`.
2. **One-orbit theorem (`\label{thm:one-orbit}`, `\label{cor.complex gram graph to G}`)**:
   for a finite subgroup `G` of unitary automorphisms of a finite-dimensional complex inner
   product space `V`, a generic orbit `G v` has Gram graph isomorphic to `completeCayleyGraph G`
   with label-preserving automorphism group isomorphic to `G`, determines `G` up to group
   isomorphism, and has subset automorphism group `subsetAut ℂ (MulAction.orbit G v)` canonically
   isomorphic to `G`.
3. **Real Gram graph conjecture (`\label{conj.real gram graph to G}`)**:
   the predicate `RealGramGraphDeterminesGroup` asserting that for finite subgroups of real
   orthogonal groups, the Gram graph of a generic orbit determines the acting group up to
   isomorphism.

## Main declarations

- Gram graph characterization: `Papers.arxiv_2411_17434.gramGraphKernel`,
  `Papers.arxiv_2411_17434.cayleyLambdaGraph`,
  `Papers.arxiv_2411_17434.cayleyLambdaGraphComplexIsoCompleteCayley`,
  `Papers.arxiv_2411_17434.generic_inner_orbit_levelSets_iff_gramGraphKernel`,
  `Papers.arxiv_2411_17434.generic_gramGraph_iso_cayleyLambdaGraph`.
- One-orbit theorem: `Papers.arxiv_2411_17434.generic_gramGraph_iso_completeCayleyGraph_complex`,
  `Papers.arxiv_2411_17434.generic_labelPreservingAut_gramGraph_mulEquiv_complex`,
  `Papers.arxiv_2411_17434.one_orbit_gramGraph_determines_group`,
  `Papers.arxiv_2411_17434.generic_orbitToSubsetAut_bijective`,
  `Papers.arxiv_2411_17434.generic_orbitToSubsetAut_mulEquiv`.
- Real Gram graph conjecture: `Papers.arxiv_2411_17434.RealGramGraphDeterminesGroup`.

## Source correspondence

- Section 2 (`\label{Gram-graph-characterization}`, `\label{thm.generic gram graph}`):
  `gramGraphKernel`, `cayleyLambdaGraph`, `cayleyLambdaGraphComplexIsoCompleteCayley`,
  `generic_inner_orbit_levelSets_iff_gramGraphKernel`, `generic_gramGraph_iso_cayleyLambdaGraph`.
- Section 2 (`\label{thm:one-orbit}`, `\label{cor.complex gram graph to G}`):
  `generic_gramGraph_iso_completeCayleyGraph_complex`,
  `generic_labelPreservingAut_gramGraph_mulEquiv_complex`,
  `one_orbit_gramGraph_determines_group`, `generic_orbitToSubsetAut_bijective`,
  `generic_orbitToSubsetAut_mulEquiv`.
- Section 2 (`\label{conj.real gram graph to G}`): `RealGramGraphDeterminesGroup`.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2411_17434

/-! ### 1. Gram Graph Characterization -/

section GramGraphCharacterization

variable (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The linear operator kernel `λ : G → (V →ₗ[𝕜] V)` governing edge labels of a generic orbit's
Gram graph: `g` when `(RCLike.I : 𝕜) ≠ 0` (`𝕜 = ℂ`) and `g + g⁻¹` when `(RCLike.I : 𝕜) = 0`
(`𝕜 = ℝ`). -/
noncomputable def gramGraphKernel (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (g : G) : V →ₗ[𝕜] V := by
  classical
  exact if (RCLike.I : 𝕜) = 0 then g.1.toLinearMap + g⁻¹.1.toLinearMap else g.1.toLinearMap

theorem gramGraphKernel_def (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (g : G) :
    gramGraphKernel 𝕜 G g =
      by classical exact if (RCLike.I : 𝕜) = 0 then g.1.toLinearMap + g⁻¹.1.toLinearMap
        else g.1.toLinearMap := rfl

variable {𝕜}

/-- When `(RCLike.I : 𝕜) ≠ 0` (the complex case), `gramGraphKernel 𝕜 G g` is `g.1.toLinearMap`. -/
theorem gramGraphKernel_of_I_ne_zero (hI : (RCLike.I : 𝕜) ≠ 0) (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (g : G) :
    gramGraphKernel 𝕜 G g = g.1.toLinearMap := by
  classical
  simp [gramGraphKernel_def, hI]

/-- When `(RCLike.I : 𝕜) = 0` (the real case), `gramGraphKernel 𝕜 G g` is
`g.1.toLinearMap + g⁻¹.1.toLinearMap`. -/
theorem gramGraphKernel_of_I_eq_zero (hI : (RCLike.I : 𝕜) = 0) (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (g : G) :
    gramGraphKernel 𝕜 G g = g.1.toLinearMap + g⁻¹.1.toLinearMap := by
  classical
  simp [gramGraphKernel_def, hI]

@[simp, grind =]
theorem gramGraphKernel_complex {Vc : Type*} [NormedAddCommGroup Vc] [InnerProductSpace ℂ Vc]
    (G : Subgroup (Vc ≃ₗᵢ[ℂ] Vc)) (g : G) :
    gramGraphKernel ℂ G g = g.1.toLinearMap :=
  gramGraphKernel_of_I_ne_zero Complex.I_ne_zero G g

@[simp, grind =]
theorem gramGraphKernel_real {Vr : Type*} [NormedAddCommGroup Vr] [InnerProductSpace ℝ Vr]
    (G : Subgroup (Vr ≃ₗᵢ[ℝ] Vr)) (g : G) :
    gramGraphKernel ℝ G g = g.1.toLinearMap + g⁻¹.1.toLinearMap :=
  gramGraphKernel_of_I_eq_zero rfl G g

variable (𝕜) in
/-- The complete edge-labeled directed graph on vertex set `G` in which each directed edge `(h, k)`
carries label `gramGraphKernel 𝕜 G (h⁻¹ * k)`. -/
noncomputable def cayleyLambdaGraph (G : Subgroup (V ≃ₗᵢ[𝕜] V)) : EdgeLabeledDigraph :=
  EdgeLabeledDigraph.complete G (fun h k : G ↦ gramGraphKernel 𝕜 G (h⁻¹ * k))

theorem cayleyLambdaGraph_def (G : Subgroup (V ≃ₗᵢ[𝕜] V)) :
    cayleyLambdaGraph 𝕜 G =
      EdgeLabeledDigraph.complete G (fun h k : G ↦ gramGraphKernel 𝕜 G (h⁻¹ * k)) := rfl

theorem cayleyLambdaGraph_vert (G : Subgroup (V ≃ₗᵢ[𝕜] V)) :
    (cayleyLambdaGraph 𝕜 G).vert = G := rfl

@[simp]
theorem cayleyLambdaGraph_adj (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (h k : G) :
    (cayleyLambdaGraph 𝕜 G).graph.Adj h k := trivial

/-- Over `ℂ`, `cayleyLambdaGraph ℂ G` is canonically isomorphic as an edge-labeled directed graph
to `completeCayleyGraph G` with identity vertex bijection. -/
noncomputable def cayleyLambdaGraphComplexIsoCompleteCayley {Vc : Type*} [NormedAddCommGroup Vc]
    [InnerProductSpace ℂ Vc] (G : Subgroup (Vc ≃ₗᵢ[ℂ] Vc)) :
    (cayleyLambdaGraph ℂ G).Iso (completeCayleyGraph G) :=
  EdgeLabeledDigraph.completeIsoOfLevelSets
    (fun h k : G ↦ gramGraphKernel ℂ G (h⁻¹ * k))
    (fun h k : G ↦ h⁻¹ * k)
    (Equiv.refl G)
    fun h₁ k₁ h₂ k₂ ↦ by
      simp only [gramGraphKernel_complex, Equiv.refl_apply]
      exact ⟨fun h ↦ Subtype.ext (LinearIsometryEquiv.toLinearEquiv_injective
        (LinearEquiv.toLinearMap_inj.1 h)), fun h ↦ by rw [h]⟩

@[simp]
theorem vertEquiv_cayleyLambdaGraphComplexIsoCompleteCayley {Vc : Type*} [NormedAddCommGroup Vc]
    [InnerProductSpace ℂ Vc] (G : Subgroup (Vc ≃ₗᵢ[ℂ] Vc)) :
    (cayleyLambdaGraphComplexIsoCompleteCayley G).vertEquiv = Equiv.refl G := rfl

/-- Intermediate claim in the Gram graph characterization: for a finite subgroup
`G ≤ (V ≃ₗᵢ[𝕜] V)` of a finite-dimensional `𝕜`-inner product space (`𝕜 ∈ {ℝ, ℂ}`), for generic
`x ∈ V`, the level sets of `g ↦ ⟪x, g • x⟫_𝕜` coincide with those of `gramGraphKernel 𝕜 G`. -/
theorem generic_inner_orbit_levelSets_iff_gramGraphKernel [FiniteDimensional 𝕜 V]
    (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] :
    IsGenericCond fun x : V ↦ ∀ h k : G,
      (⟪x, h • x⟫_𝕜 = ⟪x, k • x⟫_𝕜 ↔ gramGraphKernel 𝕜 G h = gramGraphKernel 𝕜 G k) := by
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hconj : ∀ z : 𝕜, conj z = z := by
      intro z
      rw [RCLike.conj_eq_re_sub_im]
      have hz : z = (RCLike.re z : 𝕜) := by
        simpa [hI] using (RCLike.re_add_im z).symm
      conv_rhs => rw [hz]
      simp [hI]
    have hadj_g : ∀ (g : G) (u v : V), ⟪g • u, v⟫_𝕜 = ⟪u, g⁻¹ • v⟫_𝕜 := by
      intro g u v
      have h1 : ⟪g.1 u, g.1 (g⁻¹.1 v)⟫_𝕜 = ⟪u, g⁻¹.1 v⟫_𝕜 := g.1.inner_map_map u (g⁻¹.1 v)
      have h2 : g.1 (g⁻¹.1 v) = v := by
        change (g * g⁻¹).1 v = v
        simp
      rw [h2] at h1
      exact h1
    have hker_sym : ∀ (g : G) (u v : V),
        ⟪gramGraphKernel 𝕜 G g u, v⟫_𝕜 = ⟪u, gramGraphKernel 𝕜 G g v⟫_𝕜 := by
      intro g u v
      rw [gramGraphKernel_of_I_eq_zero hI]
      simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
      have h1 : ⟪g.1.toLinearMap u, v⟫_𝕜 = ⟪u, g⁻¹.1.toLinearMap v⟫_𝕜 := hadj_g g u v
      have h2 : ⟪g⁻¹.1.toLinearMap u, v⟫_𝕜 = ⟪u, g.1.toLinearMap v⟫_𝕜 := by
        change ⟪g⁻¹ • u, v⟫_𝕜 = ⟪u, g • v⟫_𝕜
        simpa only [inv_inv] using hadj_g g⁻¹ u v
      rw [h1, h2, add_comm]
    have hker_diag : ∀ (g : G) (x : V),
        ⟪x, gramGraphKernel 𝕜 G g x⟫_𝕜 = (2 : 𝕜) * ⟪x, g • x⟫_𝕜 := by
      intro g x
      rw [gramGraphKernel_of_I_eq_zero hI]
      simp only [LinearMap.add_apply, inner_add_right]
      have hinv : ⟪x, g⁻¹ • x⟫_𝕜 = ⟪x, g • x⟫_𝕜 := by
        calc
          ⟪x, g⁻¹ • x⟫_𝕜 = ⟪g • x, x⟫_𝕜 := (hadj_g g x x).symm
          _ = conj ⟪x, g • x⟫_𝕜 := (inner_conj_symm _ _).symm
          _ = ⟪x, g • x⟫_𝕜 := hconj _
      change ⟪x, g • x⟫_𝕜 + ⟪x, g⁻¹ • x⟫_𝕜 = (2 : 𝕜) * ⟪x, g • x⟫_𝕜
      rw [hinv]
      ring
    have hpair : ∀ q : {p : G × G // gramGraphKernel 𝕜 G p.1 ≠ gramGraphKernel 𝕜 G p.2},
        IsGenericCond (fun x : V ↦ ⟪x, q.1.1 • x⟫_𝕜 ≠ ⟪x, q.1.2 • x⟫_𝕜) := by
      intro q
      let T : V →ₗ[𝕜] V := gramGraphKernel 𝕜 G q.1.1 - gramGraphKernel 𝕜 G q.1.2
      have hT : T ≠ 0 := sub_ne_zero.2 q.2
      have hTsym : ∀ u v : V, ⟪T u, v⟫_𝕜 = ⟪u, T v⟫_𝕜 := by
        intro u v
        simp only [T, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hker_sym]
      refine (isGeneric_inner_self_ne_zero_of_I_eq_zero hI hTsym hT).isGenericCond.mono
        fun x hx ↦ ?_
      intro heq
      apply hx
      have hsub : ⟪x, T x⟫_𝕜 = ⟪x, gramGraphKernel 𝕜 G q.1.1 x⟫_𝕜 -
          ⟪x, gramGraphKernel 𝕜 G q.1.2 x⟫_𝕜 := by
        simp [T, inner_sub_right]
      rw [hsub, hker_diag, hker_diag, heq, sub_self]
    refine (isGenericCond_forall_finite hpair).mono fun x hx h k ↦ ?_
    refine ⟨fun heq ↦ ?_, fun hker ↦ ?_⟩
    · by_contra hne
      exact hx ⟨(h, k), hne⟩ heq
    · have h2 : (2 : 𝕜) * ⟪x, h • x⟫_𝕜 = (2 : 𝕜) * ⟪x, k • x⟫_𝕜 := by
        rw [← hker_diag, ← hker_diag, hker]
      exact mul_left_cancel₀ two_ne_zero h2
  · have hpair : ∀ q : {p : G × G // p.1 ≠ p.2},
        IsGenericCond (fun x : V ↦ ⟪x, q.1.1 • x⟫_𝕜 ≠ ⟪x, q.1.2 • x⟫_𝕜) := by
      intro q
      let T : V →ₗ[𝕜] V := q.1.1.1.toLinearMap - q.1.2.1.toLinearMap
      have hT : T ≠ 0 := by
        rw [sub_ne_zero]
        intro heq
        exact q.2 (Subtype.ext (LinearIsometryEquiv.toLinearEquiv_injective
          (LinearEquiv.toLinearMap_inj.1 heq)))
      refine (isGeneric_inner_self_ne_zero_of_I_ne_zero hI hT).isGenericCond.mono fun x hx heq ↦ ?_
      apply hx
      have hsub : ⟪x, T x⟫_𝕜 = ⟪x, q.1.1 • x⟫_𝕜 - ⟪x, q.1.2 • x⟫_𝕜 := by
        simp [T, inner_sub_right, Subgroup.smul_def]
      rw [hsub, heq, sub_self]
    refine (isGenericCond_forall_finite hpair).mono fun x hx h k ↦ ?_
    refine ⟨fun heq ↦ ?_, fun hker ↦ ?_⟩
    · have hhk : h = k := by
        by_contra hne
        exact hx ⟨(h, k), hne⟩ heq
      rw [hhk]
    · rw [gramGraphKernel_of_I_ne_zero hI, gramGraphKernel_of_I_ne_zero hI] at hker
      have hhk : h = k := Subtype.ext (LinearIsometryEquiv.toLinearEquiv_injective
        (LinearEquiv.toLinearMap_inj.1 hker))
      rw [hhk]

/-- **Gram graph characterization** (`\label{Gram-graph-characterization}`,
`\label{thm.generic gram graph}`): for any finite subgroup `G ≤ (V ≃ₗᵢ[𝕜] V)` of a
finite-dimensional `𝕜`-inner product space (`𝕜 ∈ {ℝ, ℂ}`), for generic `x ∈ V`, the Gram graph of
`MulAction.orbit G x` is isomorphic as an edge-labeled directed graph to `cayleyLambdaGraph 𝕜 G`.
-/
theorem generic_gramGraph_iso_cayleyLambdaGraph [FiniteDimensional 𝕜 V]
    (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] :
    IsGenericCond fun x : V ↦
      Nonempty ((gramGraph 𝕜 (MulAction.orbit G x)).Iso (cayleyLambdaGraph 𝕜 G)) := by
  refine ((generic_smul_injective G).and
    (generic_inner_orbit_levelSets_iff_gramGraphKernel G)).mono fun x ⟨hinj, hlvl⟩ ↦ ?_
  let fV : G ≃ MulAction.orbit G x :=
    Equiv.ofBijective (fun g : G ↦ ⟨g • x, MulAction.mem_orbit x g⟩)
      ⟨fun g h hgh ↦ hinj (congrArg Subtype.val hgh), fun ⟨_, ⟨g, rfl⟩⟩ ↦ ⟨g, rfl⟩⟩
  have hshift : ∀ (h k : G), ⟪h • x, k • x⟫_𝕜 = ⟪x, (h⁻¹ * k) • x⟫_𝕜 := by
    intro h k
    have h1 : ⟪h.1 x, h.1 ((h⁻¹ * k).1 x)⟫_𝕜 = ⟪x, (h⁻¹ * k).1 x⟫_𝕜 :=
      h.1.inner_map_map x ((h⁻¹ * k).1 x)
    have h2 : h.1 ((h⁻¹ * k).1 x) = k.1 x := by
      change (h * (h⁻¹ * k)).1 x = k.1 x
      simp
    rw [h2] at h1
    exact h1
  refine ⟨(EdgeLabeledDigraph.completeIsoOfLevelSets
    (fun h k : G ↦ gramGraphKernel 𝕜 G (h⁻¹ * k))
    (fun s t : MulAction.orbit G x ↦ ⟪s.1, t.1⟫_𝕜)
    fV
    fun h₁ k₁ h₂ k₂ ↦ ?_).symm⟩
  change gramGraphKernel 𝕜 G (h₁⁻¹ * k₁) = gramGraphKernel 𝕜 G (h₂⁻¹ * k₂) ↔
    ⟪h₁ • x, k₁ • x⟫_𝕜 = ⟪h₂ • x, k₂ • x⟫_𝕜
  rw [hshift h₁ k₁, hshift h₂ k₂, hlvl (h₁⁻¹ * k₁) (h₂⁻¹ * k₂)]

end GramGraphCharacterization

/-! ### 2. One-Orbit Theorem -/

section OneOrbitTheorem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- For a finite subgroup `G ≤ (V ≃ₗᵢ[ℂ] V)` of a finite-dimensional complex inner product space
`V`, for generic `v ∈ V`, `gramGraph ℂ (MulAction.orbit G v)` is isomorphic to
`completeCayleyGraph G`. -/
theorem generic_gramGraph_iso_completeCayleyGraph_complex
    (G : Subgroup (V ≃ₗᵢ[ℂ] V)) [Finite G] :
    IsGenericCond fun v : V ↦
      Nonempty ((gramGraph ℂ (MulAction.orbit G v)).Iso (completeCayleyGraph G)) :=
  (generic_gramGraph_iso_cayleyLambdaGraph G).mono fun _ ⟨e⟩ ↦
    ⟨e.trans (cayleyLambdaGraphComplexIsoCompleteCayley G)⟩

/-- For a finite subgroup `G ≤ (V ≃ₗᵢ[ℂ] V)` of a finite-dimensional complex inner product space
`V`, for generic `v ∈ V`, the label-preserving automorphism group of
`gramGraph ℂ (MulAction.orbit G v)` is isomorphic to `G`. -/
theorem generic_labelPreservingAut_gramGraph_mulEquiv_complex
    (G : Subgroup (V ≃ₗᵢ[ℂ] V)) [Finite G] :
    IsGenericCond fun v : V ↦
      Nonempty (LabelPreservingAut (gramGraph ℂ (MulAction.orbit G v)) ≃* G) :=
  (generic_gramGraph_iso_completeCayleyGraph_complex G).mono fun _ ⟨e⟩ ↦
    ⟨e.labelPreservingAutMulEquiv.trans (labelPreservingAutCompleteCayleyMulEquiv G)⟩

/-- **One-orbit theorem, part (a)** (`\label{thm:one-orbit}`,
`\label{cor.complex gram graph to G}`): for finite subgroups `G₁ ≤ \mathrm{U}(V₁)` and
`G₂ ≤ \mathrm{U}(V₂)` of finite-dimensional complex inner product spaces, for generic
`(v₁, v₂) ∈ V₁ × V₂`, an isomorphism between the Gram graphs of `G₁ v₁` and `G₂ v₂` implies
`G₁ ≃* G₂`. -/
theorem one_orbit_gramGraph_determines_group {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    (G₁ : Subgroup (V₁ ≃ₗᵢ[ℂ] V₁)) [Finite G₁]
    (G₂ : Subgroup (V₂ ≃ₗᵢ[ℂ] V₂)) [Finite G₂] :
    IsGenericCond fun p : V₁ × V₂ ↦
      Nonempty ((gramGraph ℂ (MulAction.orbit G₁ p.1)).Iso
        (gramGraph ℂ (MulAction.orbit G₂ p.2))) → Nonempty (G₁ ≃* G₂) :=
  ((generic_labelPreservingAut_gramGraph_mulEquiv_complex G₁).prod
    (generic_labelPreservingAut_gramGraph_mulEquiv_complex G₂)).mono
    fun _ ⟨⟨e₁⟩, ⟨e₂⟩⟩ ⟨f⟩ ↦ ⟨e₁.symm.trans (f.labelPreservingAutMulEquiv.trans e₂)⟩

/-- **One-orbit theorem, part (b)** (`\label{thm:one-orbit}`,
`\label{cor.complex gram graph to G}`): for a finite subgroup `G ≤ \mathrm{U}(V)` of a
finite-dimensional complex inner product space `V`, for generic `v ∈ V`, the canonical action
homomorphism `orbitToSubsetAut G v : G →* subsetAut ℂ (MulAction.orbit G v)` is bijective. -/
theorem generic_orbitToSubsetAut_bijective (G : Subgroup (V ≃ₗᵢ[ℂ] V)) [Finite G] :
    IsGenericCond fun v : V ↦ Function.Bijective (orbitToSubsetAut G v) := by
  refine ((generic_natCard_orbit_eq G).and
    (generic_labelPreservingAut_gramGraph_mulEquiv_complex G)).mono fun v ⟨hcard, ⟨e⟩⟩ ↦ ?_
  have hinj₁ : Function.Injective (orbitToSubsetAut G v) :=
    orbitToSubsetAut_injective_of_natCard_eq G hcard
  have hinj₂ : Function.Injective (subsetAutToLabelPreservingAut ℂ (MulAction.orbit G v)) :=
    subsetAutToLabelPreservingAut_injective ℂ (MulAction.orbit G v)
  let compMap : G → G :=
    fun g ↦ e (subsetAutToLabelPreservingAut ℂ (MulAction.orbit G v) (orbitToSubsetAut G v g))
  have hcomp_inj : Function.Injective compMap :=
    e.injective.comp (hinj₂.comp hinj₁)
  have hcomp_surj : Function.Surjective compMap :=
    (Finite.injective_iff_bijective.1 hcomp_inj).2
  refine ⟨hinj₁, fun σ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hcomp_surj (e (subsetAutToLabelPreservingAut ℂ (MulAction.orbit G v) σ))
  exact ⟨g, hinj₂ (e.injective hg)⟩

/-- **One-orbit theorem, part (b) (isomorphism form)**: for a finite subgroup `G ≤ \mathrm{U}(V)` of
a finite-dimensional complex inner product space `V`, for generic `v ∈ V`, `G` is isomorphic to
`subsetAut ℂ (MulAction.orbit G v)`. -/
theorem generic_orbitToSubsetAut_mulEquiv (G : Subgroup (V ≃ₗᵢ[ℂ] V)) [Finite G] :
    IsGenericCond fun v : V ↦ Nonempty (G ≃* subsetAut ℂ (MulAction.orbit G v)) :=
  (generic_orbitToSubsetAut_bijective G).mono fun v hbij ↦
    ⟨MulEquiv.ofBijective (orbitToSubsetAut G v) hbij⟩

end OneOrbitTheorem

/-! ### 3. Real Gram Graph Conjecture -/

/-- **Conjecture 2.7** (`\label{conj.real gram graph to G}`): for any two finite-dimensional real
inner product spaces `V₁, V₂` and finite subgroups `G₁ ≤ \mathrm{O}(V₁)`, `G₂ ≤ \mathrm{O}(V₂)`,
for generic `(x₁, x₂) ∈ V₁ × V₂`, an isomorphism between the Gram graphs of `G₁ x₁` and `G₂ x₂`
implies `G₁ ≃* G₂`. -/
def RealGramGraphDeterminesGroup.{u₁, u₂} : Prop :=
  ∀ (V₁ : Type u₁) (V₂ : Type u₂)
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (G₁ : Subgroup (V₁ ≃ₗᵢ[ℝ] V₁)) [Finite G₁]
    (G₂ : Subgroup (V₂ ≃ₗᵢ[ℝ] V₂)) [Finite G₂],
    IsGenericCond fun p : V₁ × V₂ ↦
      Nonempty ((gramGraph ℝ (MulAction.orbit G₁ p.1)).Iso
        (gramGraph ℝ (MulAction.orbit G₂ p.2))) → Nonempty (G₁ ≃* G₂)

end Papers.arxiv_2411_17434
