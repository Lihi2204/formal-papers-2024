module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Eimear Byrne, Andrew
   Fulcher, "The Free Product of $q$-Matroids", arXiv:2412.13025,
   https://arxiv.org/abs/2412.13025, DOI: https://doi.org/10.37236/13647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13025.Representability
public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.Evasive

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Evasive Subspaces, Clubs, and Uniform Free Products (Section 5.2)

This module formalizes Section 5.2 of Alfarano, Byrne, and Fulcher
(*The Free Product of $q$-Matroids*, `arXiv:2412.13025`), developing evasive subspaces,
linear-set weights, representability criteria for free products of uniform $q$-matroids, and
the characterization of representations of free products of rank-one uniform $q$-matroids via
$i$-clubs on the projective line.

All proofs use standard Lean axioms only.

## Main declarations

- `subspaceWeight`, `IsAEvasive`, `Lambda`, `LambdaAvoidLeft`,
  `isAEvasive_lambda_iff_projectivization_isEvasive`: weights, $(\mathcal{A}, h)$-evasivity,
  and equivalence with `Projectivization.IsEvasive`.
- `freeProduct_uniform_isIndep_iff`, `systemFreeProduct_represents_uniform_iff`,
  `isAEvasive_of_represents_freeProduct_uniform`: independence, representability, and evasivity
  for the free product of two uniform $q$-matroids.
- `IsIClub`, `isIClub_systemFreeProduct_iff_collinear`,
  `systemFreeProduct_represents_uniform_one_iff_isIClub`: $i$-clubs on the projective line and
  their equivalence with representations of
  $\mathcal{U}_{1, n_1}(q) \square \mathcal{U}_{1, n_2}(q)$.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

open scoped LinearAlgebra.Projectivization

/-! ### 1. Evasive Subspaces, Linear Sets, and Uniform Free Products -/

/-- The set `Λ_h` of all `h`-dimensional $K$-subspaces of `W`. -/
def Lambda (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (h : ℕ) :
    Set (Submodule K W) :=
  {A | Module.finrank K A = h}

/-- The set `Λ_{h, k₁}` of `h`-dimensional $K$-subspaces of `V₁ × V₂` not containing
`V₁ × {0}`. -/
def LambdaAvoidLeft (K V₁ V₂ : Type*) [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] (h : ℕ) :
    Set (Submodule K (V₁ × V₂)) :=
  {A | Module.finrank K A = h ∧ ¬ LinearMap.range (LinearMap.inl K V₁ V₂) ≤ A}

/-- An `i`-club of rank `n` in `ℙ K V` is an $F$-subspace `S` of $F$-dimension `n` whose linear
set has one point of weight `i` and all other points of weight `1`. -/
def IsIClub (K : Type*) [Field K] {F V : Type*} [Field F] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    (i n : ℕ) (S : Submodule F V) : Prop :=
  Module.finrank F S = n ∧
    ∃ P₀ ∈ Projectivization.linearSet K S,
      Projectivization.linearSetWeight K S P₀ = i ∧
      ∀ Q ∈ Projectivization.linearSet K S, Q ≠ P₀ →
        Projectivization.linearSetWeight K S Q = 1

section EvasiveAndUniform

variable {F K W V₁ V₂ : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup W] [Module F W] [Module K W] [IsScalarTower F K W]
  [AddCommGroup V₁] [Module F V₁] [Module K V₁] [IsScalarTower F K V₁]
  [AddCommGroup V₂] [Module F V₂] [Module K V₂] [IsScalarTower F K V₂]

/-- The weight `wt_S(V) = dim_F (S ⊓ V)` of an $F$-subspace `V` in `S`. -/
def subspaceWeight (S V : Submodule F W) : ℕ :=
  Module.finrank F ↥(S ⊓ V)

theorem subspaceWeight_def (S V : Submodule F W) :
    subspaceWeight S V = Module.finrank F ↥(S ⊓ V) := by rfl

/-- The weight of the $F$-restriction of a projective point's underlying line agrees with
`Projectivization.linearSetWeight`. -/
theorem subspaceWeight_restrictScalars_submodule_eq_linearSetWeight
    (S : Submodule F W) (P : ℙ K W) :
    subspaceWeight S (P.submodule.restrictScalars F) = Projectivization.linearSetWeight K S P := by
  rw [subspaceWeight_def, Projectivization.linearSetWeight_def, inf_comm]

/-- A subspace `S` is `(𝒜, h)`-evasive if every `A ∈ 𝒜` has weight at most `h` in `S`. -/
def IsAEvasive (𝒜 : Set (Submodule F W)) (h : ℕ) (S : Submodule F W) : Prop :=
  ∀ A ∈ 𝒜, subspaceWeight S A ≤ h

theorem isAEvasive_def (𝒜 : Set (Submodule F W)) (h : ℕ) (S : Submodule F W) :
    IsAEvasive 𝒜 h S ↔ ∀ A ∈ 𝒜, subspaceWeight S A ≤ h := by rfl

@[simp]
theorem mem_lambda_iff (h : ℕ) (A : Submodule K W) :
    A ∈ Lambda K W h ↔ Module.finrank K A = h := by rfl

@[simp]
theorem mem_lambdaAvoidLeft_iff (h : ℕ) (A : Submodule K (V₁ × V₂)) :
    A ∈ LambdaAvoidLeft K V₁ V₂ h ↔
      Module.finrank K A = h ∧ ¬ LinearMap.range (LinearMap.inl K V₁ V₂) ≤ A := by rfl

/-- For a spanning $q$-system `S`, `(Λ_a, b)`-evasivity coincides with
`Projectivization.IsEvasive K a b S`. -/
theorem isAEvasive_lambda_iff_projectivization_isEvasive
    [FiniteDimensional F W] [FiniteDimensional K W]
    {a b : ℕ} {S : Submodule F W} (hspan : Submodule.span K (S : Set W) = ⊤) :
    IsAEvasive ((fun A : Submodule K W ↦ A.restrictScalars F) '' Lambda K W a) b S ↔
      Projectivization.IsEvasive K a b S := by
  rw [isAEvasive_def, Projectivization.isEvasive_iff]
  constructor
  · intro h
    refine ⟨hspan, fun A _ hA ↦ ⟨inferInstance, ?_⟩⟩
    have h1 := h (A.restrictScalars F) ⟨A, hA, rfl⟩
    rwa [subspaceWeight_def, inf_comm] at h1
  · rintro ⟨_, h⟩ _ ⟨A, hA, rfl⟩
    rw [subspaceWeight_def, inf_comm]
    exact (h A inferInstance hA).2

/-- Independent spaces of the free product of two uniform $q$-matroids. -/
theorem freeProduct_uniform_isIndep_iff {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ Module.finrank F E₁) (I : Submodule F (E₁ × E₂)) :
    (freeProduct (QMatroid.uniform F E₁ k₁) (QMatroid.uniform F E₂ k₂)).IsIndep I ↔
      Module.finrank F I ≤ k₁ + k₂ ∧ Module.finrank F (fstInfInl I) ≤ k₁ := by
  rw [freeProduct_isIndep_iff, mem_freeProductIndepSet_iff, QMatroid.uniform_isIndep_iff,
    nullity_apply, rankLack_apply, QMatroid.rank_def, QMatroid.uniform_def, QMatroid.uniform_def,
    QMatroid.uniform_def, finrank_top]
  have hdim := finrank_eq_finrank_fstInfInl_add_finrank_sndProj I
  omega

private lemma qMatroid_eq_of_isIndep_iff {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M₁ M₂ : QMatroid F E}
    (h : ∀ I : Submodule F E, M₁.IsIndep I ↔ M₂.IsIndep I) : M₁ = M₂ := by
  apply QMatroid.ext_rk; intro V
  rw [QMatroid.rk_eq_sSup_finrank_isIndep, QMatroid.rk_eq_sSup_finrank_isIndep]
  congr 1; congr 1; ext I; exact and_congr_right fun _ ↦ h I

private lemma fstInfInl_map_prodCongr_aux {E₁ E₂ E₁' E₂' : Type*}
    [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]
    [AddCommGroup E₁'] [Module F E₁'] [AddCommGroup E₂'] [Module F E₂']
    (e₁ : E₁ ≃ₗ[F] E₁') (e₂ : E₂ ≃ₗ[F] E₂') (X : Submodule F (E₁ × E₂)) :
    fstInfInl (X.map (e₁.prodCongr e₂).toLinearMap) = (fstInfInl X).map e₁.toLinearMap := by
  ext x'
  simp only [mem_fstInfInl_iff, Submodule.mem_map, LinearEquiv.coe_coe,
    LinearEquiv.prodCongr_apply, Prod.mk.injEq]
  refine ⟨fun ⟨⟨a, b⟩, hab, hx, hb⟩ ↦ ?_, fun ⟨a, ha, hx⟩ ↦ ⟨(a, 0), ha, hx, map_zero _⟩⟩
  have hb0 : b = 0 := e₂.injective (by simpa using hb); subst hb0; exact ⟨a, hab, hx⟩

private lemma finrank_fstInfInl_comap_systemFreeProductEquiv
    (S₁ : Submodule F V₁) (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁)
    (I : Submodule F (systemFreeProduct S₁ S₂ σ)) :
    Module.finrank F (fstInfInl (I.map (systemFreeProductEquiv S₁ S₂ σ).symm.toLinearMap)) =
      Module.finrank F ↥(I.map (systemFreeProduct S₁ S₂ σ).subtype ⊓
        S₁.map (LinearMap.inl F V₁ V₂)) := by
  let e := systemFreeProductEquiv S₁ S₂ σ
  let e' : fstInfInl (I.map e.symm.toLinearMap) ≃ₗ[F]
      ↥(I.map (systemFreeProduct S₁ S₂ σ).subtype ⊓ S₁.map (LinearMap.inl F V₁ V₂)) :=
    { toFun := fun ⟨u, hu⟩ ↦
        ⟨(u.1, 0), by
          rw [mem_fstInfInl_iff, Submodule.mem_map] at hu
          rcases hu with ⟨x, hxI, hxEq⟩
          have hx : e (u, 0) = x := (e.symm_apply_eq.mp hxEq).symm
          refine ⟨⟨x, hxI, ?_⟩, ⟨u.1, u.2, rfl⟩⟩
          rw [Submodule.coe_subtype, ← hx]
          dsimp only [e]
          rw [systemFreeProductEquiv_apply]; simp⟩
      invFun := fun ⟨p, hpI, hpS₁⟩ ↦
        ⟨⟨p.1, by rcases hpS₁ with ⟨u, hu, hup⟩; exact (congrArg Prod.fst hup) ▸ hu⟩, by
          rcases hpS₁ with ⟨u, hu, hup⟩
          have hp2 : p.2 = 0 := (congrArg Prod.snd hup).symm
          rcases hpI with ⟨x, hxI, hxp⟩
          rw [Submodule.coe_subtype] at hxp
          rw [mem_fstInfInl_iff, Submodule.mem_map]
          refine ⟨x, hxI, e.injective ?_⟩
          change e (e.symm x) = e _
          rw [e.apply_symm_apply]
          apply Subtype.ext
          dsimp only [e]
          rw [systemFreeProductEquiv_apply, hxp]
          exact Prod.ext (by simp) hp2⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨x, y⟩, _, ⟨u, _, hup⟩⟩ ↦ by
        have hy : 0 = y := congrArg Prod.snd hup
        exact Subtype.ext (Prod.ext rfl hy) }
  exact e'.finrank_eq

private lemma exists_submodule_of_finrank_le {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (V : Submodule F E) {d : ℕ} (hd : d ≤ Module.finrank F V) :
    ∃ I : Submodule F E, I ≤ V ∧ Module.finrank F I = d := by
  let b := Module.finBasis F V
  let emb : Fin d ↪ Fin (Module.finrank F V) := Fin.castLEEmb hd
  refine ⟨Submodule.span F (Set.range (fun i : Fin d ↦ (b (emb i) : E))),
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (b (emb i)).2), ?_⟩
  have hli : LinearIndependent F (fun i : Fin d ↦ (b (emb i) : E)) :=
    (b.linearIndependent.comp emb emb.injective).map' V.subtype (Submodule.ker_subtype V)
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma systemFreeProduct_isEquiv_uniform_of_indep_iff
    [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    {k₁ k₂ n₁ n₂ : ℕ} (hk₁_le : k₁ ≤ n₁)
    {S₁ : Submodule F V₁} {S₂ : Submodule F V₂}
    (hS₁_dim : Module.finrank F S₁ = n₁) (hS₂_dim : Module.finrank F S₂ = n₂)
    (σ : S₂ →ₗ[F] V₁)
    (hiff : ∀ I : Submodule F (systemFreeProduct S₁ S₂ σ),
      systemRank K (I.map (systemFreeProduct S₁ S₂ σ).subtype) = Module.finrank F I ↔
        Module.finrank F I ≤ k₁ + k₂ ∧
          Module.finrank F ↥(I.map (systemFreeProduct S₁ S₂ σ).subtype ⊓
            S₁.map (LinearMap.inl F V₁ V₂)) ≤ k₁) :
    (qSystemQMatroid K (systemFreeProduct S₁ S₂ σ)).IsEquiv
      (freeProduct (QMatroid.uniform F (Fin n₁ → F) k₁)
        (QMatroid.uniform F (Fin n₂ → F) k₂)) := by
  set S := systemFreeProduct S₁ S₂ σ
  let e₁ : S₁ ≃ₗ[F] (Fin n₁ → F) := (Module.finBasisOfFinrankEq F S₁ hS₁_dim).equivFun
  let e₂ : S₂ ≃ₗ[F] (Fin n₂ → F) := (Module.finBasisOfFinrankEq F S₂ hS₂_dim).equivFun
  let eLin : S ≃ₗ[F] ((Fin n₁ → F) × (Fin n₂ → F)) :=
    (systemFreeProductEquiv S₁ S₂ σ).symm.trans (e₁.prodCongr e₂)
  have hU₁_dim : k₁ ≤ Module.finrank F (Fin n₁ → F) := by
    rw [Module.finrank_fin_fun]; exact hk₁_le
  refine (QMatroid.isEquiv_iff_exists_mapEquiv _ _).mpr
    ⟨eLin, qMatroid_eq_of_isIndep_iff fun J ↦ ?_⟩
  set I : Submodule F S := J.map eLin.symm.toLinearMap
  have hIJ : I.map eLin.toLinearMap = J := by
    rw [← Submodule.map_comp,
      show eLin.toLinearMap.comp eLin.symm.toLinearMap = LinearMap.id from
        LinearMap.ext fun x ↦ eLin.apply_symm_apply x, Submodule.map_id]
  have hmap_ind : ((qSystemQMatroid K S).mapEquiv eLin).IsIndep J ↔
      (qSystemQMatroid K S).IsIndep I :=
    hIJ ▸ (QMatroid.mapEquivEquiv (qSystemQMatroid K S) eLin).map_isIndep_iff I
  rw [hmap_ind, qSystemQMatroid_isIndep_iff, hiff I, freeProduct_uniform_isIndep_iff hU₁_dim]
  have hdim_eq : Module.finrank F I = Module.finrank F J := LinearEquiv.finrank_map_eq eLin.symm J
  have hcomp : I.map eLin.toLinearMap =
      (I.map (systemFreeProductEquiv S₁ S₂ σ).symm.toLinearMap).map
        (e₁.prodCongr e₂).toLinearMap :=
    Submodule.map_comp _ _ I
  have hfst_eq : Module.finrank F (fstInfInl J) =
      Module.finrank F ↥(I.map S.subtype ⊓ S₁.map (LinearMap.inl F V₁ V₂)) := by
    rw [← hIJ, hcomp, fstInfInl_map_prodCongr_aux, LinearEquiv.finrank_map_eq,
      finrank_fstInfInl_comap_systemFreeProductEquiv]
  rw [hdim_eq, hfst_eq]

/-- Characterization of when `S₁ □_σ S₂` represents the free product of two uniform $q$-matroids
`U_{k₁, n₁} □ U_{k₂, n₂}` (for `k₁ < n₁` and `1 ≤ k₂`). -/
theorem systemFreeProduct_represents_uniform_iff
    [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    {k₁ k₂ n₁ n₂ : ℕ} (hk₁_lt : k₁ < n₁) (hk₂_pos : 1 ≤ k₂)
    {S₁ : Submodule F V₁} {S₂ : Submodule F V₂}
    (hS₁ : (qSystemQMatroid K S₁).IsEquiv (QMatroid.uniform F (Fin n₁ → F) k₁))
    (hS₂ : (qSystemQMatroid K S₂).IsEquiv (QMatroid.uniform F (Fin n₂ → F) k₂))
    (σ : S₂ →ₗ[F] V₁) :
    let S := systemFreeProduct S₁ S₂ σ
    (qSystemQMatroid K S).IsEquiv
        (freeProduct (QMatroid.uniform F (Fin n₁ → F) k₁)
          (QMatroid.uniform F (Fin n₂ → F) k₂)) ↔
      ∀ I : Submodule F S,
        systemRank K (I.map S.subtype) = Module.finrank F I ↔
          Module.finrank F I ≤ k₁ + k₂ ∧
            Module.finrank F ↥(I.map S.subtype ⊓ S₁.map (LinearMap.inl F V₁ V₂)) ≤ k₁ := by
  intro S
  have hS₁_dim : Module.finrank F S₁ = n₁ := by
    simpa [Module.finrank_fin_fun] using hS₁.finrank_eq
  have hS₂_dim : Module.finrank F S₂ = n₂ := by
    simpa [Module.finrank_fin_fun] using hS₂.finrank_eq
  have hS₁_rk : systemRank K S₁ = k₁ := by
    have h1 := hS₁.rank_eq
    rw [qSystemQMatroid_rank, QMatroid.rank_def, QMatroid.uniform_def, finrank_top,
      Module.finrank_fin_fun, min_eq_left hk₁_lt.le] at h1; exact h1
  set U₁ := QMatroid.uniform F (Fin n₁ → F) k₁
  set U₂ := QMatroid.uniform F (Fin n₂ → F) k₂
  have hU₁_dim : k₁ ≤ Module.finrank F (Fin n₁ → F) := by
    rw [Module.finrank_fin_fun]; exact hk₁_lt.le
  refine ⟨?_, systemFreeProduct_isEquiv_uniform_of_indep_iff hk₁_lt.le hS₁_dim hS₂_dim σ⟩
  rintro ⟨e⟩
  set A : Submodule F S := (S₁.map (LinearMap.inl F V₁ V₂)).comap S.subtype
  have hA_map : A.map S.subtype = S₁.map (LinearMap.inl F V₁ V₂) :=
    Submodule.map_comap_eq_self (by
      rw [Submodule.range_subtype, ← range_phi1_eq_map_inl]
      dsimp only [S]; rw [systemFreeProduct_def]
      exact le_sup_left)
  have hA_dim : Module.finrank F A = n₁ := by
    rw [(Submodule.equivMapOfInjective S.subtype S.injective_subtype A).finrank_eq, hA_map,
      ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective S₁).finrank_eq, hS₁_dim]
  have hA_rk : (qSystemQMatroid K S).rk A = k₁ := by
    rw [qSystemQMatroid_rk_apply, hA_map]
    exact (systemRank_map_injective (LinearMap.inl K V₁ V₂) LinearMap.inl_injective S₁).trans hS₁_rk
  set W : Submodule F ((Fin n₁ → F) × (Fin n₂ → F)) := A.map e.toLinearEquiv.toLinearMap
  have hW_dim : Module.finrank F W = n₁ :=
    (LinearEquiv.finrank_map_eq e.toLinearEquiv A).trans hA_dim
  have hW_rk : (freeProduct U₁ U₂).rk W = k₁ := (e.map_rk A).trans hA_rk
  have hsnd_zero : Module.finrank F (sndProj W) = 0 := by
    by_contra hpos
    rw [freeProduct_rk_eq_min, QMatroid.rank_def, QMatroid.uniform_def, QMatroid.uniform_def,
      QMatroid.uniform_def, finrank_top, Module.finrank_fin_fun, min_eq_left hk₁_lt.le] at hW_rk
    have := finrank_eq_finrank_fstInfInl_add_finrank_sndProj W; omega
  have hW_eq : W = (⊤ : Submodule F (Fin n₁ → F)).prod (⊥ : Submodule F (Fin n₂ → F)) :=
    Submodule.eq_of_le_of_finrank_eq
      (fun ⟨a, b⟩ hab ↦ ⟨trivial, by
        have hb : b ∈ sndProj W := (mem_sndProj_iff W b).mpr ⟨a, hab⟩
        rwa [Submodule.finrank_eq_zero.mp hsnd_zero] at hb⟩)
      (by rw [hW_dim, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top,
        finrank_bot, Module.finrank_fin_fun, add_zero])
  intro I
  rw [← qSystemQMatroid_isIndep_iff, ← e.map_isIndep_iff,
    freeProduct_uniform_isIndep_iff hU₁_dim, LinearEquiv.finrank_map_eq]
  have hrange_inl : LinearMap.range (LinearMap.inl F (Fin n₁ → F) (Fin n₂ → F)) = W := by
    rw [hW_eq]; ext ⟨a, b⟩
    simp only [LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq,
      Submodule.mem_prod, Submodule.mem_top, true_and, Submodule.mem_bot]
    exact ⟨fun ⟨_, _, hb⟩ ↦ hb.symm, fun hb ↦ ⟨a, rfl, hb.symm⟩⟩
  rw [finrank_fstInfInl_eq_inf_range_inl, hrange_inl,
    ← Submodule.map_inf e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective,
    LinearEquiv.finrank_map_eq,
    (Submodule.equivMapOfInjective S.subtype S.injective_subtype (I ⊓ A)).finrank_eq,
    Submodule.map_inf S.subtype S.injective_subtype, hA_map]

/-- Necessary evasivity condition: if `S₁ □_σ S₂` represents `U_{k₁, n₁} □ U_{k₂, n₂}`
(with `k₁ < n₁` and `1 ≤ k₂`), then `S₁ □_σ S₂` is `(Λ_{k₁+k₂-1, k₁}, k₁+k₂-1)`-evasive. -/
theorem isAEvasive_of_represents_freeProduct_uniform
    [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    {k₁ k₂ n₁ n₂ : ℕ} (hk₁_lt : k₁ < n₁) (hk₂_pos : 1 ≤ k₂)
    (hV₁ : Module.finrank K V₁ = k₁)
    {S₁ : Submodule F V₁} {S₂ : Submodule F V₂}
    (hS₁ : (qSystemQMatroid K S₁).IsEquiv (QMatroid.uniform F (Fin n₁ → F) k₁))
    (hS₂ : (qSystemQMatroid K S₂).IsEquiv (QMatroid.uniform F (Fin n₂ → F) k₂))
    (σ : S₂ →ₗ[F] V₁)
    (hrep : (qSystemQMatroid K (systemFreeProduct S₁ S₂ σ)).IsEquiv
      (freeProduct (QMatroid.uniform F (Fin n₁ → F) k₁)
        (QMatroid.uniform F (Fin n₂ → F) k₂))) :
    IsAEvasive
      ((fun H : Submodule K (V₁ × V₂) ↦ H.restrictScalars F) ''
        LambdaAvoidLeft K V₁ V₂ (k₁ + k₂ - 1))
      (k₁ + k₂ - 1) (systemFreeProduct S₁ S₂ σ) := by
  set S := systemFreeProduct S₁ S₂ σ
  have hchar : ∀ I : Submodule F S,
      systemRank K (I.map S.subtype) = Module.finrank F I ↔
        Module.finrank F I ≤ k₁ + k₂ ∧
          Module.finrank F ↥(I.map S.subtype ⊓ S₁.map (LinearMap.inl F V₁ V₂)) ≤ k₁ :=
    (systemFreeProduct_represents_uniform_iff hk₁_lt hk₂_pos hS₁ hS₂ σ).mp hrep
  rintro _ ⟨H, ⟨hHdim, hHnot⟩, rfl⟩
  rw [subspaceWeight_def]
  by_contra hlt; push Not at hlt; dsimp only at hlt
  obtain ⟨I₀, hI₀_le, hI₀_dim⟩ :=
    exists_submodule_of_finrank_le (S ⊓ H.restrictScalars F) (by omega : k₁ + k₂ ≤ _)
  set I : Submodule F S := I₀.comap S.subtype
  have hI_map : I.map S.subtype = I₀ :=
    Submodule.map_comap_eq_self (by simpa using hI₀_le.trans inf_le_left)
  have hI_dim : Module.finrank F I = k₁ + k₂ := by
    rw [(Submodule.equivMapOfInjective S.subtype S.injective_subtype I).finrank_eq, hI_map, hI₀_dim]
  have hI_sr_lt : systemRank K (I.map S.subtype) < k₁ + k₂ := by
    rw [hI_map, systemRank_def]
    have hle := Submodule.finrank_mono
      (Submodule.span_le.mpr (fun v hv ↦ (hI₀_le hv).2) : Submodule.span K (I₀ : Set _) ≤ H)
    omega
  have hA_lt : Module.finrank K ↥(H ⊓ LinearMap.range (LinearMap.inl K V₁ V₂)) < k₁ := by
    have hlt_sub : H ⊓ LinearMap.range (LinearMap.inl K V₁ V₂) <
        LinearMap.range (LinearMap.inl K V₁ V₂) :=
      lt_of_le_of_ne inf_le_right fun hEq ↦ hHnot (hEq ▸ inf_le_left)
    have := Submodule.finrank_lt_finrank_of_lt hlt_sub
    have hrk_inl : Module.finrank K (LinearMap.range (LinearMap.inl K V₁ V₂)) = k₁ := by
      rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, hV₁]
    omega
  have hI_inf_le : Module.finrank F ↥(I.map S.subtype ⊓ S₁.map (LinearMap.inl F V₁ V₂)) ≤ k₁ := by
    by_contra hgt; push Not at hgt
    obtain ⟨U₀, hU₀_le, hU₀_dim⟩ := exists_submodule_of_finrank_le
      (I.map S.subtype ⊓ S₁.map (LinearMap.inl F V₁ V₂)) (by omega : k₁ ≤ _)
    set U₁ : Submodule F S₁ := U₀.comap (phi1 (V₂ := V₂) S₁)
    have hU₁_map : U₁.map (phi1 (V₂ := V₂) S₁) = U₀ :=
      Submodule.map_comap_eq_self (by rw [range_phi1_eq_map_inl]; exact hU₀_le.trans inf_le_right)
    have hU₁_dim : Module.finrank F U₁ = k₁ := by
      rw [(Submodule.equivMapOfInjective _ (phi1_injective (V₂ := V₂) S₁) U₁).finrank_eq,
        hU₁_map, hU₀_dim]
    obtain ⟨e₁⟩ := hS₁
    have hU₁_sr : systemRank K (U₁.map S₁.subtype) = k₁ := by
      have hU₁_ind : (qSystemQMatroid K S₁).IsIndep U₁ := by
        rw [← e₁.map_isIndep_iff, QMatroid.uniform_isIndep_iff, LinearEquiv.finrank_map_eq, hU₁_dim]
      exact ((qSystemQMatroid_isIndep_iff S₁ U₁).mp hU₁_ind).trans hU₁_dim
    have hU₀_sr : systemRank K U₀ = k₁ := by
      rw [← hU₁_map, show U₁.map (phi1 (V₂ := V₂) S₁) =
          (U₁.map S₁.subtype).map ((LinearMap.inl K V₁ V₂).restrictScalars F) by
            rw [phi1_def, ← Submodule.map_comp]; rfl,
        systemRank_map_injective (LinearMap.inl K V₁ V₂) LinearMap.inl_injective]
      exact hU₁_sr
    have hle_fin : k₁ ≤ Module.finrank K ↥(H ⊓ LinearMap.range (LinearMap.inl K V₁ V₂)) := by
      rw [← hU₀_sr, systemRank_def]
      exact Submodule.finrank_mono (Submodule.span_le.mpr fun v hv ↦
        ⟨(hI₀_le (hI_map ▸ (hU₀_le hv).1)).2,
          by rcases (hU₀_le hv).2 with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩⟩)
    omega
  have hI_ind := (hchar I).mpr ⟨hI_dim.le, hI_inf_le⟩
  omega

/-! ### 2. $i$-Clubs on the Projective Line and Rank-One Uniform Free Products -/

theorem isIClub_def (i n : ℕ) (S : Submodule F W) :
    IsIClub K i n S ↔
      Module.finrank F S = n ∧
        ∃ P₀ ∈ Projectivization.linearSet K S,
          Projectivization.linearSetWeight K S P₀ = i ∧
          ∀ Q ∈ Projectivization.linearSet K S, Q ≠ P₀ →
            Projectivization.linearSetWeight K S Q = 1 := by rfl

private lemma systemFreeProduct_linearSetWeight_left
    [FiniteDimensional K V₁] (hV₁ : Module.finrank K V₁ = 1)
    {n₁ : ℕ} (hn₁ : 1 ≤ n₁)
    (S₁ : Submodule F V₁) (hS₁ : Module.finrank F S₁ = n₁)
    (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) :
    ∃ (v₁ : V₁) (hv₁ : (v₁, (0 : V₂)) ≠ 0),
      let P₀ := Projectivization.mk K (v₁, (0 : V₂)) hv₁
      P₀.submodule = LinearMap.range (LinearMap.inl K V₁ V₂) ∧
      P₀ ∈ Projectivization.linearSet K (systemFreeProduct S₁ S₂ σ) ∧
      Projectivization.linearSetWeight K (systemFreeProduct S₁ S₂ σ) P₀ = n₁ := by
  have hS₁_ne : S₁ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hS₁; omega
  obtain ⟨v₁, hv₁S₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS₁_ne
  have hv_ne : (v₁, (0 : V₂)) ≠ 0 := fun h ↦ hv₁0 (congrArg Prod.fst h)
  have hsub : (K ∙ (v₁, (0 : V₂))) = LinearMap.range (LinearMap.inl K V₁ V₂) :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨v₁, rfl⟩)
      (by rw [finrank_span_singleton hv_ne, LinearMap.finrank_range_of_inj LinearMap.inl_injective,
        hV₁])
  refine ⟨v₁, hv_ne, by rw [Projectivization.submodule_mk]; exact hsub,
    ⟨(v₁, 0), (mem_systemFreeProduct_iff S₁ S₂ σ _).mpr ⟨⟨v₁, hv₁S₁⟩, 0, by simp, rfl⟩, hv_ne, rfl⟩,
    ?_⟩
  rw [Projectivization.linearSetWeight_def, Projectivization.submodule_mk, hsub,
    show (LinearMap.range (LinearMap.inl K V₁ V₂)).restrictScalars F =
      LinearMap.range (LinearMap.inl F V₁ V₂) by
        ext ⟨a, b⟩; simp only [Submodule.restrictScalars_mem, LinearMap.mem_range,
          LinearMap.inl_apply, Prod.mk.injEq],
    inf_comm, systemFreeProduct_inf_range_inl,
    ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective S₁).finrank_eq, hS₁]

/-- Elementary collinearity criterion for `IsIClub K n₁ (n₁ + n₂)` on `systemFreeProduct S₁ S₂ σ`
when `dim_K V₁ = 1`: `S` is an `n₁`-club iff any two $K$-proportional vectors in `S` with nonzero
second coordinate are $F$-proportional. -/
theorem isIClub_systemFreeProduct_iff_collinear
    [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    [FiniteDimensional K V₁] (hV₁ : Module.finrank K V₁ = 1)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (S₁ : Submodule F V₁) (hS₁ : Module.finrank F S₁ = n₁)
    (S₂ : Submodule F V₂) (hS₂ : Module.finrank F S₂ = n₂)
    (σ : S₂ →ₗ[F] V₁) :
    let S := systemFreeProduct S₁ S₂ σ
    IsIClub K n₁ (n₁ + n₂) S ↔
      ∀ u ∈ S, ∀ v ∈ S, u.2 ≠ 0 → v.2 ≠ 0 →
        (∃ c : K, c • u = v) → ∃ c : F, c • u = v := by
  intro S
  obtain ⟨v₁, hv₁, hP₀_sub, hP₀_mem, hP₀_wt⟩ :=
    systemFreeProduct_linearSetWeight_left hV₁ hn₁ S₁ hS₁ S₂ σ
  set P₀ := Projectivization.mk K (v₁, (0 : V₂)) hv₁
  change P₀ ∈ Projectivization.linearSet K S at hP₀_mem
  change Projectivization.linearSetWeight K S P₀ = n₁ at hP₀_wt
  have hQ_ne_P₀ : ∀ (u : V₁ × V₂) (hu : u ≠ 0), Projectivization.mk K u hu ≠ P₀ ↔ u.2 ≠ 0 := by
    intro u hu; rw [ne_eq, Projectivization.mk_eq_mk_iff]
    refine ⟨fun hne hu2 ↦ hne ?_, fun hu2 ⟨c, hc⟩ ↦ hu2 ?_⟩
    · have hu1 : u ∈ LinearMap.range (LinearMap.inl K V₁ V₂) := ⟨u.1, Prod.ext rfl hu2.symm⟩
      rw [← hP₀_sub, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hu1
      rcases hu1 with ⟨c, hc⟩
      exact ⟨Units.mk0 c (fun h0 ↦ hu (by rw [← hc, h0, zero_smul])), hc⟩
    · have h2 : (c : K) • (0 : V₂) = u.2 := congrArg Prod.snd hc
      rw [smul_zero] at h2; exact h2.symm
  constructor
  · rintro ⟨_, P₁, _, hP₁_wt, hP₁_other⟩ u huS v hvS hu2 _ ⟨c, rfl⟩
    have hu0 : u ≠ 0 := fun h ↦ hu2 (by simp [h])
    set Q := Projectivization.mk K u hu0
    have hQ_ne : Q ≠ P₀ := (hQ_ne_P₀ u hu0).mpr hu2
    have hQ_wt : Projectivization.linearSetWeight K S Q = 1 := by
      by_cases hQP : Q = P₁
      · subst hQP; have := hP₁_other P₀ hP₀_mem hQ_ne.symm; omega
      · exact hP₁_other Q ⟨u, huS, hu0, rfl⟩ hQP
    rw [Projectivization.linearSetWeight_mk] at hQ_wt
    have hspan_eq : (F ∙ u) = ((K ∙ u).restrictScalars F) ⊓ S :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨Submodule.mem_span_singleton_self u, huS⟩)
        (by rw [finrank_span_singleton hu0, hQ_wt])
    exact Submodule.mem_span_singleton.mp
      (hspan_eq ▸ ⟨Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, hvS⟩)
  · intro hcol
    refine ⟨by rw [finrank_systemFreeProduct, hS₁, hS₂], P₀, hP₀_mem, hP₀_wt,
      fun Q ⟨u, huS, hu0, hQ⟩ hQ_ne ↦ ?_⟩
    subst hQ; have hu2 : u.2 ≠ 0 := (hQ_ne_P₀ u hu0).mp hQ_ne
    rw [Projectivization.linearSetWeight_mk]
    have hsub_eq : ((K ∙ u).restrictScalars F) ⊓ S = (F ∙ u) := by
      refine le_antisymm (fun v ⟨hvK, hvS⟩ ↦ ?_)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨Submodule.mem_span_singleton_self u, huS⟩)
      rcases Submodule.mem_span_singleton.mp hvK with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc; simp
      · rcases hcol u huS (c • u) hvS hu2 (by simp [smul_ne_zero hc hu2]) ⟨c, rfl⟩ with ⟨a, ha⟩
        exact Submodule.mem_span_singleton.mpr ⟨a, ha⟩
    rw [hsub_eq, finrank_span_singleton hu0]

/-- Specialization of evasivity to rank-one uniform $q$-matroids: `S = S₁ □_σ S₂` in `V₁ × V₂`
(with `dim_K V₁ = dim_K V₂ = 1`) represents `U_{1, n₁} □ U_{1, n₂}` if and only if `L_S` is an
`n₁`-club of rank `n₁ + n₂` in `ℙ K (V₁ × V₂)`. -/
theorem systemFreeProduct_represents_uniform_one_iff_isIClub
    [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    (hV₁ : Module.finrank K V₁ = 1) (hV₂ : Module.finrank K V₂ = 1)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    {S₁ : Submodule F V₁} {S₂ : Submodule F V₂}
    (hS₁ : (qSystemQMatroid K S₁).IsEquiv (QMatroid.uniform F (Fin n₁ → F) 1))
    (hS₂ : (qSystemQMatroid K S₂).IsEquiv (QMatroid.uniform F (Fin n₂ → F) 1))
    (σ : S₂ →ₗ[F] V₁) :
    let S := systemFreeProduct S₁ S₂ σ
    (qSystemQMatroid K S).IsEquiv
        (freeProduct (QMatroid.uniform F (Fin n₁ → F) 1)
          (QMatroid.uniform F (Fin n₂ → F) 1)) ↔
      IsIClub K n₁ (n₁ + n₂) S := by
  intro S
  have hS₁_dim : Module.finrank F S₁ = n₁ := by
    simpa [Module.finrank_fin_fun] using hS₁.finrank_eq
  have hS₂_dim : Module.finrank F S₂ = n₂ := by
    simpa [Module.finrank_fin_fun] using hS₂.finrank_eq
  have hV_dim : Module.finrank K (V₁ × V₂) = 2 := by rw [Module.finrank_prod, hV₁, hV₂]
  have hU₁_dim : 1 ≤ Module.finrank F (Fin n₁ → F) := by rw [Module.finrank_fin_fun]; exact hn₁
  obtain ⟨v₁, hv₁, hP₀_sub, hP₀_mem, hP₀_wt⟩ :=
    systemFreeProduct_linearSetWeight_left hV₁ hn₁ S₁ hS₁_dim S₂ σ
  set P₀ := Projectivization.mk K (v₁, (0 : V₂)) hv₁
  change P₀ ∈ Projectivization.linearSet K S at hP₀_mem
  change Projectivization.linearSetWeight K S P₀ = n₁ at hP₀_wt
  constructor
  · intro hrep
    refine ⟨by rw [finrank_systemFreeProduct, hS₁_dim, hS₂_dim], P₀, hP₀_mem, hP₀_wt,
      fun Q hQ_mem hQ_ne ↦ ?_⟩
    have hpos : 1 ≤ Projectivization.linearSetWeight K S Q :=
      (Projectivization.linearSetWeight_pos_iff_mem_linearSet S Q).mpr hQ_mem
    have hQ_dim : Module.finrank K Q.submodule = 1 := by
      induction Q using Projectivization.ind with | h v hv =>
      rw [Projectivization.submodule_mk, finrank_span_singleton hv]
    have hle1 : Projectivization.linearSetWeight K S Q ≤ 1 := by
      by_cases hn₁_gt : 1 < n₁
      · have hev := isAEvasive_of_represents_freeProduct_uniform
          hn₁_gt (le_refl 1) hV₁ hS₁ hS₂ σ hrep
        have hQ_avoid : Q.submodule ∈ LambdaAvoidLeft K V₁ V₂ (1 + 1 - 1) :=
          ⟨hQ_dim, fun hle ↦ hQ_ne (Projectivization.submodule_injective (by
            rw [hP₀_sub]
            exact (Submodule.eq_of_le_of_finrank_eq hle
              (by rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, hV₁, hQ_dim])).symm))⟩
        have hwt := hev (Q.submodule.restrictScalars F) ⟨Q.submodule, hQ_avoid, rfl⟩
        rwa [subspaceWeight_restrictScalars_submodule_eq_linearSetWeight] at hwt
      · have hn₁_eq : n₁ = 1 := by omega
        by_contra hge2; push Not at hge2
        obtain ⟨I₀, hI₀_le, hI₀_dim⟩ :=
          exists_submodule_of_finrank_le ((Q.submodule.restrictScalars F) ⊓ S) hge2
        set I : Submodule F S := I₀.comap S.subtype
        have hI_map : I.map S.subtype = I₀ :=
          Submodule.map_comap_eq_self (by simpa using hI₀_le.trans inf_le_right)
        have hI_dim : Module.finrank F I = 2 := by
          rw [(Submodule.equivMapOfInjective S.subtype S.injective_subtype I).finrank_eq,
            hI_map, hI₀_dim]
        obtain ⟨e⟩ := hrep
        have hI_ind : (qSystemQMatroid K S).IsIndep I := by
          rw [← e.map_isIndep_iff, freeProduct_uniform_isIndep_iff hU₁_dim,
            LinearEquiv.finrank_map_eq, hI_dim]
          refine ⟨le_refl 2, ?_⟩
          have hle_top : Module.finrank F (fstInfInl (I.map e.toLinearEquiv.toLinearMap)) ≤ n₁ := by
            simpa [Module.finrank_fin_fun] using
              Submodule.finrank_le (fstInfInl (I.map e.toLinearEquiv.toLinearMap))
          omega
        rw [qSystemQMatroid_isIndep_iff, hI_map, hI_dim, systemRank_def] at hI_ind
        have := Submodule.finrank_mono
          (Submodule.span_le.mpr fun v hv ↦ (hI₀_le hv).1 : Submodule.span K (I₀ : Set _) ≤ _)
        omega
    omega
  · rintro ⟨_, P₁, _, hP₁_wt, hP₁_other⟩
    have hP₀_other : ∀ Q ∈ Projectivization.linearSet K S, Q ≠ P₀ →
        Projectivization.linearSetWeight K S Q = 1 := fun Q hQ_mem hQ_ne ↦ by
      by_cases hQP : Q = P₁
      · subst hQP; have := hP₁_other P₀ hP₀_mem hQ_ne.symm; omega
      · exact hP₁_other Q hQ_mem hQP
    refine systemFreeProduct_isEquiv_uniform_of_indep_iff hn₁ hS₁_dim hS₂_dim σ fun I ↦ ?_
    set I₀ : Submodule F (V₁ × V₂) := I.map S.subtype
    have hI₀_dim : Module.finrank F I₀ = Module.finrank F I :=
      ((Submodule.equivMapOfInjective S.subtype S.injective_subtype I).finrank_eq).symm
    have hI₀_leS : I₀ ≤ S := Submodule.map_subtype_le S I
    constructor
    · intro hrk
      refine ⟨by
        have : systemRank K I₀ ≤ 2 := by rw [systemRank_def, ← hV_dim]; exact Submodule.finrank_le _
        omega, ?_⟩
      set L₀ : Submodule F (V₁ × V₂) := I₀ ⊓ S₁.map (LinearMap.inl F V₁ V₂)
      set L : Submodule F S := L₀.comap S.subtype
      have hL_map : L.map S.subtype = L₀ :=
        Submodule.map_comap_eq_self (by simpa using inf_le_left.trans hI₀_leS)
      have hL_ind := ((qSystemQMatroid_isIndep_iff S I).mpr hrk).mono
        (show L ≤ I from fun x hx ↦ by
          rcases (hx : x.1 ∈ L₀).1 with ⟨y, hyI, hyx⟩; exact (Subtype.ext hyx) ▸ hyI)
      rw [qSystemQMatroid_isIndep_iff, hL_map] at hL_ind
      have hL_dim : Module.finrank F L = Module.finrank F L₀ := by
        rw [(Submodule.equivMapOfInjective S.subtype S.injective_subtype L).finrank_eq, hL_map]
      have hL_sr_le : systemRank K L₀ ≤ 1 := by
        rw [systemRank_def]
        have hfin := Submodule.finrank_mono (Submodule.span_le.mpr fun _ hv ↦ by
          rcases hv.2 with ⟨a, _, rfl⟩; exact ⟨a, rfl⟩ :
          Submodule.span K (L₀ : Set _) ≤ LinearMap.range (LinearMap.inl K V₁ V₂))
        rwa [LinearMap.finrank_range_of_inj LinearMap.inl_injective, hV₁] at hfin
      omega
    · rintro ⟨hI_le2, hinf_le1⟩
      have hsr_le : systemRank K I₀ ≤ Module.finrank F I :=
        (systemRank_le_finrank I₀).trans hI₀_dim.le
      by_cases hI0 : Module.finrank F I = 0
      · omega
      by_cases hI1 : Module.finrank F I = 1
      · have hI₀_ne : I₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hI₀_dim; omega
        obtain ⟨v, hvI₀, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀_ne
        have h1 : 1 ≤ systemRank K I₀ := by
          rw [systemRank_def, ← finrank_span_singleton (K := K) hv0]
          exact Submodule.finrank_mono
            ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span hvI₀))
        omega
      · have hI2 : Module.finrank F I = 2 := by omega
        by_contra hne
        have hI₀_ne : I₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hI₀_dim; omega
        obtain ⟨v, hvI₀, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀_ne
        have hle_sp : (K ∙ v) ≤ Submodule.span K (I₀ : Set (V₁ × V₂)) :=
          (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span hvI₀)
        have hsr_ge1 : 1 ≤ systemRank K I₀ := by
          rw [systemRank_def, ← finrank_span_singleton (K := K) hv0]
          exact Submodule.finrank_mono hle_sp
        have hsr_eq1 : systemRank K I₀ = 1 := by omega
        set Q := Projectivization.mk K v hv0
        have hQ_sub : Q.submodule = Submodule.span K (I₀ : Set (V₁ × V₂)) := by
          rw [Projectivization.submodule_mk]
          exact Submodule.eq_of_le_of_finrank_eq hle_sp
            (by rw [finrank_span_singleton hv0, ← systemRank_def, hsr_eq1])
        have hI₀_le_Q : I₀ ≤ (Q.submodule.restrictScalars F) ⊓ S :=
          le_inf (fun x hx ↦ hQ_sub.symm ▸ Submodule.subset_span hx) hI₀_leS
        have hQ_wt : 2 ≤ Projectivization.linearSetWeight K S Q := by
          rw [Projectivization.linearSetWeight_def, ← hI2, ← hI₀_dim]
          exact Submodule.finrank_mono hI₀_le_Q
        have hQ_mem : Q ∈ Projectivization.linearSet K S :=
          (Projectivization.linearSetWeight_pos_iff_mem_linearSet S Q).mp (by omega)
        have hQP₀ : Q = P₀ := by
          by_contra hneP; have := hP₀_other Q hQ_mem hneP; omega
        rw [hQP₀] at hI₀_le_Q
        have hI₀_le_S₁ : I₀ ≤ S₁.map (LinearMap.inl F V₁ V₂) := by
          rw [← systemFreeProduct_inf_range_inl S₁ S₂ σ,
            ← show (LinearMap.range (LinearMap.inl K V₁ V₂)).restrictScalars F =
              LinearMap.range (LinearMap.inl F V₁ V₂) by
                ext ⟨a, b⟩; simp only [Submodule.restrictScalars_mem, LinearMap.mem_range,
                  LinearMap.inl_apply, Prod.mk.injEq],
            ← hP₀_sub, inf_comm]
          exact hI₀_le_Q
        rw [inf_eq_left.mpr hI₀_le_S₁, hI₀_dim, hI2] at hinf_le1; omega

end EvasiveAndUniform

end

end

end Papers.arxiv_2412_13025
