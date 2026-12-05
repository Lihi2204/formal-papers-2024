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

public import Papers.arxiv_2412_13025.Defs
public import Papers.arxiv_2412_13025.FreeProduct
public import Papers.arxiv_2412_13025.AlgebraicProps
public import PaperLib.Combinatorics.QMatroid.Representable

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Representability of the Free Product of $q$-Matroids (Section 5.1)

This module formalizes Section 5.1 of Alfarano, Byrne, and Fulcher
(*The Free Product of $q$-Matroids*, `arXiv:2412.13025`), developing the geometric theory of
$q$-systems, block upper triangular matrix representations of free products, and the $q$-system
free product construction $\mathcal{S}_1 \square_X \mathcal{S}_2$.

All proofs use standard Lean axioms only.

## Main declarations

- `IsQSystem`, `QSystemEquiv`, `systemRank`, `qSystemQMatroid`, `matrixSystem`: $q$-systems,
  equivalence, extension-field rank, associated $q$-matroid, and column $q$-system of a matrix.
- `ofMatrixEquivQSystem`, `ofMatrix_isEquiv_qSystem`, `qSystemQMatroid_isIndep_iff`,
  `isRepresentable_iff_exists_isQSystem`: equivalence between $M[G]$ and $(\mathcal{S}_G,
  r_{\mathcal{S}_G})$ and the $q$-system characterization of loopless representable $q$-matroids.
- `exists_blockUpperTriangular_rep_of_freeProduct_representable`,
  `exists_blockUpperTriangular_fin_rep_of_freeProduct_representable`: block upper triangular
  matrix representation of a representable free product with maximal independent-subspace count.
- `phi1`, `phi2`, `systemFreeProduct`, `systemFreeProductEquiv`, `sigmaOfMatrix`,
  `matrixSystemMap`, `matrixSystem_fromBlocks_map_eq_systemFreeProduct`,
  `span_phi1_phi2_le_systemFreeProduct`: the $q$-system free product construction
  $\mathcal{S}_1 \square_X \mathcal{S}_2$.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

/-! ### 1. $q$-Systems and Their $q$-Matroids (Definitions 5.1–5.2, Theorem 5.3, Remark 5.4) -/

/-- An `[n, k]` $q$-system in a `k`-dimensional $K$-vector space `V` is an `n`-dimensional
$F$-subspace `S` whose $K$-linear span is all of `V`. -/
def IsQSystem (F K : Type*) [Field F] [Field K]
    {V : Type*} [AddCommGroup V] [Module F V] [Module K V]
    (n k : ℕ) (S : Submodule F V) : Prop :=
  Module.finrank F S = n ∧ Module.finrank K V = k ∧ Submodule.span K (S : Set V) = ⊤

/-- Two $q$-systems `S` and `S'` in `V` are equivalent if an invertible $K$-linear transformation
maps `S` onto `S'`. -/
def QSystemEquiv (K : Type*) [Field K] {F V : Type*} [Field F] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    (S S' : Submodule F V) : Prop :=
  ∃ τ : V ≃ₗ[K] V, S.map (τ.restrictScalars F).toLinearMap = S'

/-- The $K$-rank `r(U) = finrank K (span K U)` of an $F$-subspace `U` of `V`. -/
def systemRank (K : Type*) [Field K] {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module K V]
    (U : Submodule F V) : ℕ :=
  Module.finrank K (Submodule.span K (U : Set V))

/-- The $q$-matroid `(S, r_S)` associated to an $F$-subspace `S` of a $K$-vector space `V`. -/
def qSystemQMatroid (K : Type*) [Field K] {F V : Type*} [Field F] [Algebra F K]
    [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]
    [FiniteDimensional F V] (S : Submodule F V) : QMatroid F S :=
  QMatroid.ofLinearMap K S.subtype

/-- The $F$-subspace of `κ → K` spanned by the columns of a matrix `G : Matrix κ ν K`. -/
def matrixSystem (F : Type*) [Field F] {K κ ν : Type*} [Field K] [Algebra F K] [Fintype ν]
    (G : Matrix κ ν K) : Submodule F (κ → K) :=
  LinearMap.range (QMatroid.matrixToLinearMap F G)

section QSystems

variable {F K V : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V] [Module F V] [Module K V] [IsScalarTower F K V]

omit [Algebra F K] [IsScalarTower F K V] in
theorem isQSystem_def (n k : ℕ) (S : Submodule F V) :
    IsQSystem F K n k S ↔
      Module.finrank F S = n ∧ Module.finrank K V = k ∧ Submodule.span K (S : Set V) = ⊤ := by
  rfl

theorem isQSystem_fin_iff (n k : ℕ) (S : Submodule F (Fin k → K)) :
    IsQSystem F K n k S ↔
      Module.finrank F S = n ∧ Submodule.span K (S : Set (Fin k → K)) = ⊤ := by
  simp [isQSystem_def]

theorem qSystemEquiv_def (S S' : Submodule F V) :
    QSystemEquiv K S S' ↔
      ∃ τ : V ≃ₗ[K] V, S.map (τ.restrictScalars F).toLinearMap = S' := by
  rfl

theorem qSystemEquiv_refl (S : Submodule F V) : QSystemEquiv K S S :=
  ⟨LinearEquiv.refl K V, by simp⟩

theorem qSystemEquiv_symm {S S' : Submodule F V} (h : QSystemEquiv K S S') :
    QSystemEquiv K S' S := by
  rcases h with ⟨τ, rfl⟩
  refine ⟨τ.symm, ?_⟩
  rw [← Submodule.map_comp,
    show (τ.symm.restrictScalars F).toLinearMap.comp (τ.restrictScalars F).toLinearMap =
      LinearMap.id from LinearMap.ext fun x ↦ τ.symm_apply_apply x, Submodule.map_id]

theorem qSystemEquiv_trans {S₁ S₂ S₃ : Submodule F V}
    (h₁ : QSystemEquiv K S₁ S₂) (h₂ : QSystemEquiv K S₂ S₃) : QSystemEquiv K S₁ S₃ := by
  rcases h₁ with ⟨τ₁, rfl⟩; rcases h₂ with ⟨τ₂, rfl⟩
  exact ⟨τ₁.trans τ₂, by rw [← Submodule.map_comp]; rfl⟩

theorem QSystemEquiv.isQSystem_iff {n k : ℕ} {S S' : Submodule F V}
    (h : QSystemEquiv K S S') : IsQSystem F K n k S ↔ IsQSystem F K n k S' := by
  rcases h with ⟨τ, rfl⟩
  rw [isQSystem_def, isQSystem_def, LinearEquiv.finrank_map_eq (τ.restrictScalars F) S]
  have hspan : Submodule.span K (S.map (τ.restrictScalars F).toLinearMap : Set V) =
      (Submodule.span K (S : Set V)).map τ.toLinearMap := by rw [Submodule.map_span]; rfl
  rw [hspan]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun hEq ↦ by rw [hEq, Submodule.map_top, LinearEquiv.range], fun hEq ↦ ?_⟩
  have hinv := congrArg (Submodule.map τ.symm.toLinearMap) hEq
  rw [Submodule.map_top, LinearEquiv.range, ← Submodule.map_comp,
    show τ.symm.toLinearMap.comp τ.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ τ.symm_apply_apply x, Submodule.map_id] at hinv
  exact hinv

omit [Algebra F K] [IsScalarTower F K V] in
theorem systemRank_def (U : Submodule F V) :
    systemRank K U = Module.finrank K (Submodule.span K (U : Set V)) := by rfl

omit [Algebra F K] [IsScalarTower F K V] in
@[simp]
theorem systemRank_bot : systemRank K (⊥ : Submodule F V) = 0 := by simp [systemRank_def]

omit [Algebra F K] [IsScalarTower F K V] in
theorem systemRank_mono [FiniteDimensional K V] {U₁ U₂ : Submodule F V} (h : U₁ ≤ U₂) :
    systemRank K U₁ ≤ systemRank K U₂ := Submodule.finrank_mono (Submodule.span_mono h)

theorem systemRank_le_finrank [FiniteDimensional F V] (U : Submodule F V) :
    systemRank K U ≤ Module.finrank F U := by
  classical
  rw [systemRank_def]
  let b := Module.finBasis F U
  have hspan : Submodule.span K (U : Set V) =
      Submodule.span K (Set.range (fun i ↦ (b i : V))) := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_)
      (Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ (b i).2))
    have hv' : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : V) := by
      have h1 := congrArg U.subtype (b.sum_repr ⟨v, hv⟩).symm
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using h1
    rw [hv']
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← algebraMap_smul K (b.repr ⟨v, hv⟩ i) (b i : V)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hspan]
  refine (finrank_span_le_card (Set.range (fun i ↦ (b i : V)))).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans (by simp)

theorem systemRank_map_injective {W : Type*} [AddCommGroup W] [Module F W] [Module K W]
    [IsScalarTower F K W] (f : V →ₗ[K] W) (hf : Function.Injective f) (U : Submodule F V) :
    systemRank K (U.map (f.restrictScalars F)) = systemRank K U := by
  rw [systemRank_def, systemRank_def,
    show Submodule.span K (U.map (f.restrictScalars F) : Set W) =
      (Submodule.span K (U : Set V)).map f by rw [Submodule.map_span]; rfl,
    ← (Submodule.equivMapOfInjective f hf _).finrank_eq]

theorem qSystemQMatroid_def [FiniteDimensional F V] (S : Submodule F V) :
    qSystemQMatroid K S = QMatroid.ofLinearMap K S.subtype := by rfl

@[simp]
theorem qSystemQMatroid_rk_apply [FiniteDimensional F V]
    (S : Submodule F V) (I : Submodule F S) :
    (qSystemQMatroid K S).rk I = systemRank K (I.map S.subtype) := by
  rw [qSystemQMatroid_def, QMatroid.ofLinearMap_rk_apply, systemRank_def]; rfl

theorem qSystemQMatroid_rank [FiniteDimensional F V] (S : Submodule F V) :
    (qSystemQMatroid K S).rank = systemRank K S := by
  rw [QMatroid.rank_def, qSystemQMatroid_rk_apply, Submodule.map_top, Submodule.range_subtype]

/-- An $F$-subspace `I` of `S` is independent in `(S, r_S)` iff its $K$-rank equals its
$F$-dimension. -/
theorem qSystemQMatroid_isIndep_iff [FiniteDimensional F V]
    (S : Submodule F V) (I : Submodule F S) :
    (qSystemQMatroid K S).IsIndep I ↔ systemRank K (I.map S.subtype) = Module.finrank F I := by
  rw [QMatroid.isIndep_def, qSystemQMatroid_rk_apply]

theorem qSystemQMatroid_isLoopless [FiniteDimensional F V] (S : Submodule F V) :
    IsLoopless (qSystemQMatroid K S) := by
  rw [isLoopless_def]; intro x hx; rw [isLoop_def] at hx
  have hne : x ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hx; omega
  obtain ⟨v, hvx, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hv_val : (v : V) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have hfin : FiniteDimensional K (Submodule.span K ((x.map S.subtype : Submodule F V) : Set V)) :=
    QMatroid.finiteDimensional_span_image S.subtype x
  have h1 : 1 ≤ (qSystemQMatroid K S).rk x := by
    rw [qSystemQMatroid_rk_apply, systemRank_def, ← finrank_span_singleton (K := K) hv_val]
    exact Submodule.finrank_mono
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨v, hvx, rfl⟩))
  omega

theorem QSystemEquiv.qMatroid_isEquiv [FiniteDimensional F V] {S S' : Submodule F V}
    (h : QSystemEquiv K S S') : (qSystemQMatroid K S).IsEquiv (qSystemQMatroid K S') := by
  rcases h with ⟨τ, rfl⟩
  let e : S ≃ₗ[F] ↥(S.map (τ.restrictScalars F).toLinearMap) :=
    Submodule.equivMapOfInjective (τ.restrictScalars F).toLinearMap τ.injective S
  refine ⟨⟨e, fun I ↦ ?_⟩⟩
  rw [qSystemQMatroid_rk_apply, qSystemQMatroid_rk_apply]
  have hmap : (I.map e.toLinearMap).map (S.map (τ.restrictScalars F).toLinearMap).subtype =
      (I.map S.subtype).map (τ.toLinearMap.restrictScalars F) := by
    ext y; simp only [Submodule.mem_map, Submodule.subtype_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, hxI, rfl⟩, hy⟩
      exact ⟨x.1, ⟨x, hxI, rfl⟩, hy⟩
    · rintro ⟨_, ⟨x, hxI, rfl⟩, hy⟩
      exact ⟨e x, ⟨x, hxI, rfl⟩, hy⟩
  rw [hmap, systemRank_map_injective τ.toLinearMap τ.injective]

theorem matrixSystem_def {κ ν : Type*} [Fintype ν] (G : Matrix κ ν K) :
    matrixSystem F G = LinearMap.range (QMatroid.matrixToLinearMap F G) := by rfl

@[simp]
theorem mem_matrixSystem_iff {κ ν : Type*} [Fintype ν] (G : Matrix κ ν K) (v : κ → K) :
    v ∈ matrixSystem F G ↔ ∃ x : ν → F, QMatroid.matrixToLinearMap F G x = v := by rfl

theorem systemRank_matrixSystem {κ ν : Type*} [Finite κ] [Fintype ν] (G : Matrix κ ν K) :
    systemRank K (matrixSystem F G) = G.rank := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [systemRank_def, matrixSystem_def, ← QMatroid.ofMatrix_rank (F := F) G,
    QMatroid.ofMatrix_def, QMatroid.ofLinearMap_rank]; rfl

private lemma ofLinearMap_rk_span_singleton_eq_zero_iff {E W : Type*}
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup W] [Module F W] [Module K W] [IsScalarTower F K W]
    (φ : E →ₗ[F] W) (x : E) :
    (QMatroid.ofLinearMap K φ).rk (F ∙ x) = 0 ↔ φ x = 0 := by
  rw [QMatroid.ofLinearMap_rk_apply]
  have hfin : FiniteDimensional K (Submodule.span K (φ '' ((F ∙ x : Submodule F E) : Set E))) :=
    QMatroid.finiteDimensional_span_image φ (F ∙ x)
  rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  refine ⟨fun h ↦ h (φ x) ⟨x, Submodule.mem_span_singleton_self x, rfl⟩, ?_⟩
  rintro hx _ ⟨y, hy, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [map_smul, hx, smul_zero]

theorem isLoopless_ofMatrix_iff_injective {κ ν : Type*} [Fintype ν] (G : Matrix κ ν K) :
    IsLoopless (QMatroid.ofMatrix F G) ↔ Function.Injective (QMatroid.matrixToLinearMap F G) := by
  rw [isLoopless_def]
  constructor
  · intro h; rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; by_contra hx0
    apply h (F ∙ x)
    rw [isLoop_def, QMatroid.ofMatrix_def, ofLinearMap_rk_span_singleton_eq_zero_iff]
    exact ⟨finrank_span_singleton hx0, LinearMap.mem_ker.mp hx⟩
  · intro hinj x hx; rw [isLoop_def] at hx
    have hne : x ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hx; omega
    obtain ⟨v, hvx, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hle := (QMatroid.ofMatrix F G).rk_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hvx)
    have h0 : (QMatroid.ofMatrix F G).rk (F ∙ v) = 0 := by omega
    rw [QMatroid.ofMatrix_def, ofLinearMap_rk_span_singleton_eq_zero_iff] at h0
    exact hv0 (hinj (h0.trans (map_zero _).symm))

/-- Bundled equivalence between the matrix $q$-matroid `M[G]` and the $q$-system $q$-matroid
`(S_G, r_{S_G})` whenever `matrixToLinearMap F G` is injective. -/
def ofMatrixEquivQSystem [FiniteDimensional F K] {κ ν : Type*} [Fintype κ] [Fintype ν]
    (G : Matrix κ ν K) (hG : Function.Injective (QMatroid.matrixToLinearMap F G)) :
    (QMatroid.ofMatrix F G).Equiv (qSystemQMatroid K (matrixSystem F G)) where
  toLinearEquiv :=
    (LinearEquiv.ofInjective (QMatroid.matrixToLinearMap F G) hG).trans
      (LinearEquiv.ofEq _ _ (matrixSystem_def G).symm)
  map_rk' V := by
    rw [qSystemQMatroid_rk_apply, systemRank_def, QMatroid.ofMatrix_rk_apply]
    refine congrArg (fun T : Set (κ → K) ↦ Module.finrank K (Submodule.span K T)) ?_
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, Submodule.subtype_apply,
      LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨_, ⟨x, hxV, rfl⟩, hy⟩
      exact ⟨x, hxV, hy⟩
    · rintro ⟨x, hxV, hy⟩
      exact ⟨⟨QMatroid.matrixToLinearMap F G x, (mem_matrixSystem_iff G _).mpr ⟨x, rfl⟩⟩,
        ⟨x, hxV, Subtype.ext rfl⟩, hy⟩

/-- The matrix $q$-matroid `M[G]` is equivalent to `(S_G, r_{S_G})` whenever the columns of `G`
are $F$-linearly independent. -/
theorem ofMatrix_isEquiv_qSystem [FiniteDimensional F K] {κ ν : Type*} [Finite κ] [Fintype ν]
    (G : Matrix κ ν K) (hG : Function.Injective (QMatroid.matrixToLinearMap F G)) :
    (QMatroid.ofMatrix F G).IsEquiv (qSystemQMatroid K (matrixSystem F G)) := by
  have : Fintype κ := Fintype.ofFinite κ
  exact ⟨ofMatrixEquivQSystem G hG⟩

/-- If `matrixSystem F G` is an `[n, k]` $q$-system, then `M[G]` is equivalent to
`(matrixSystem F G, r)`. -/
theorem ofMatrix_isEquiv_qSystem_of_isQSystem [FiniteDimensional F K] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) K) (hS : IsQSystem F K n k (matrixSystem F G)) :
    (QMatroid.ofMatrix F G).IsEquiv (qSystemQMatroid K (matrixSystem F G)) := by
  apply ofMatrix_isEquiv_qSystem
  have hrn := LinearMap.finrank_range_add_finrank_ker (QMatroid.matrixToLinearMap F G)
  have hdom : Module.finrank F (Fin n → F) = n := Module.finrank_fin_fun F
  have hdim : Module.finrank F (LinearMap.range (QMatroid.matrixToLinearMap F G)) = n := by
    rw [← matrixSystem_def]; exact hS.1
  rw [← LinearMap.ker_eq_bot]; exact Submodule.finrank_eq_zero.mp (by omega)

/-- A loopless $q$-matroid of rank `k` on an `n`-dimensional $F$-space is $K$-representable if
and only if it is equivalent to `(S, r_S)` for some `[n, k]` $q$-system `S`. -/
theorem isRepresentable_iff_exists_isQSystem [FiniteDimensional F K]
    {E : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QMatroid F E) (hloop : IsLoopless M) {n k : ℕ}
    (hn : Module.finrank F E = n) (hk : M.rank = k) :
    M.IsRepresentable K ↔
      ∃ S : Submodule F (Fin k → K), IsQSystem F K n k S ∧ M.IsEquiv (qSystemQMatroid K S) := by
  refine ⟨fun hrep ↦ ?_, fun ⟨S, _, heq⟩ ↦
    (QMatroid.isRepresentable_ofLinearMap (K := K) S.subtype).of_isEquiv heq.symm⟩
  obtain ⟨r, φ, rfl⟩ := hrep.exists_ofLinearMap
  set W : Submodule K (Fin r → K) := Submodule.span K (Set.range φ)
  have hWdim : Module.finrank K W = k := by
    rw [← QMatroid.ofLinearMap_rank (K := K) φ]; exact hk
  let eW : W ≃ₗ[K] (Fin k → K) := (Module.finBasisOfFinrankEq K W hWdim).equivFun
  let φW : E →ₗ[F] W :=
    { toFun := fun x ↦ ⟨φ x, Submodule.subset_span ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul φ c x) }
  let ψ : E →ₗ[F] (Fin k → K) := (eW.toLinearMap.restrictScalars F).comp φW
  have hMψ : QMatroid.ofLinearMap K ψ = QMatroid.ofLinearMap K φ := by
    rw [QMatroid.ofLinearMap_postcomp_linearEquiv φW eW,
      ← QMatroid.ofLinearMap_comp_injective φW W.injective_subtype]; rfl
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; by_contra hx0
    rw [isLoopless_def] at hloop; apply hloop (F ∙ x)
    rw [isLoop_def, ← hMψ, ofLinearMap_rk_span_singleton_eq_zero_iff]
    exact ⟨finrank_span_singleton hx0, LinearMap.mem_ker.mp hx⟩
  set S : Submodule F (Fin k → K) := LinearMap.range ψ
  refine ⟨S, (isQSystem_fin_iff n k S).mpr ⟨by
      rw [← hn]; exact (LinearEquiv.ofInjective ψ hψ_inj).symm.finrank_eq,
      Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_fin_fun]
        have hsr : Module.finrank K (Submodule.span K (S : Set (Fin k → K))) =
            (QMatroid.ofLinearMap K ψ).rank := by rw [QMatroid.ofLinearMap_rank]; rfl
        rw [hsr, hMψ, hk])⟩,
    ⟨⟨LinearEquiv.ofInjective ψ hψ_inj, fun V ↦ ?_⟩⟩⟩
  rw [← hMψ, QMatroid.ofLinearMap_rk_apply, qSystemQMatroid_rk_apply, systemRank_def]
  refine congrArg (fun T : Set (Fin k → K) ↦ Module.finrank K (Submodule.span K T)) ?_
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, Submodule.subtype_apply,
    LinearEquiv.coe_coe]
  constructor
  · rintro ⟨_, ⟨x, hxV, rfl⟩, hy⟩
    exact ⟨x, hxV, hy⟩
  · rintro ⟨x, hxV, hy⟩
    exact ⟨⟨ψ x, ⟨x, rfl⟩⟩, ⟨x, hxV, Subtype.ext rfl⟩, hy⟩

end QSystems

/-! ### 2. Block Upper Triangular Representations and Maximality (Proposition 5.5) -/

private def blockLinMap (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K]
    {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (X : Matrix (Fin k₁) (Fin n₂) K)
    (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    ((Fin n₁ → F) × (Fin n₂ → F)) →ₗ[F] ((Fin k₁ → K) × (Fin k₂ → K)) :=
  (QMatroid.matrixToLinearMap F G₁).coprod (QMatroid.matrixToLinearMap F X)
    |>.prod ((QMatroid.matrixToLinearMap F G₂).comp (LinearMap.snd F (Fin n₁ → F) (Fin n₂ → F)))

section BlockUpperTriangular

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma blockLinMap_apply {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (X : Matrix (Fin k₁) (Fin n₂) K)
    (G₂ : Matrix (Fin k₂) (Fin n₂) K) (p : (Fin n₁ → F) × (Fin n₂ → F)) :
    blockLinMap F G₁ X G₂ p =
      (QMatroid.matrixToLinearMap F G₁ p.1 + QMatroid.matrixToLinearMap F X p.2,
        QMatroid.matrixToLinearMap F G₂ p.2) := rfl

private lemma sumArrow_comp_matrixToLinearMap_fromBlocks {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (X : Matrix (Fin k₁) (Fin n₂) K)
    (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    (((LinearEquiv.sumArrowLequivProdArrow (Fin k₁) (Fin k₂) K K).toLinearMap.restrictScalars F)
        |>.comp (QMatroid.matrixToLinearMap F (Matrix.fromBlocks G₁ X 0 G₂))) =
      (blockLinMap F G₁ X G₂).comp
        (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).toLinearMap := by
  apply LinearMap.ext; intro x; ext i
  · simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      blockLinMap_apply, LinearEquiv.sumArrowLequivProdArrow_apply_fst,
      LinearEquiv.sumArrowLequivProdArrow_apply_snd, Pi.add_apply, QMatroid.matrixToLinearMap_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂]
  · simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      blockLinMap_apply, LinearEquiv.sumArrowLequivProdArrow_apply_snd,
      QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add]

private lemma ofMatrix_fromBlocks_upper_eq_comap {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (X : Matrix (Fin k₁) (Fin n₂) K)
    (G₂ : Matrix (Fin k₂) (Fin n₂) K) :
    QMatroid.ofMatrix F (Matrix.fromBlocks G₁ X 0 G₂) =
      (QMatroid.ofLinearMap K (blockLinMap F G₁ X G₂)).comap
        (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F) := by
  rw [QMatroid.ofMatrix_def,
    ← QMatroid.ofLinearMap_postcomp_linearEquiv (QMatroid.matrixToLinearMap F _)
      (LinearEquiv.sumArrowLequivProdArrow (Fin k₁) (Fin k₂) K K),
    sumArrow_comp_matrixToLinearMap_fromBlocks, QMatroid.ofLinearMap_comp_linearEquiv]

private lemma ofLinearMap_blockLinMap_rk_prod_bot {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (X : Matrix (Fin k₁) (Fin n₂) K)
    (G₂ : Matrix (Fin k₂) (Fin n₂) K) (A : Submodule F (Fin n₁ → F)) :
    (QMatroid.ofLinearMap K (blockLinMap F G₁ X G₂)).rk
        (A.prod (⊥ : Submodule F (Fin n₂ → F))) =
      (QMatroid.ofMatrix F G₁).rk A := by
  rw [QMatroid.ofLinearMap_rk_apply, QMatroid.ofMatrix_rk_apply]
  have himg : Submodule.span K
      (blockLinMap F G₁ X G₂ ''
        ((A.prod (⊥ : Submodule F (Fin n₂ → F)) : Submodule F _) : Set _)) =
      (Submodule.span K (QMatroid.matrixToLinearMap F G₁ '' (A : Set _))).map
        (LinearMap.inl K (Fin k₁ → K) (Fin k₂ → K)) := by
    rw [Submodule.map_span]; congr 1; ext ⟨u, v⟩
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_prod, Submodule.mem_bot,
      LinearMap.inl_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hEq⟩
      dsimp only at ha hb; subst hb
      rw [blockLinMap_apply, map_zero, map_zero, add_zero] at hEq
      exact ⟨QMatroid.matrixToLinearMap F G₁ a, ⟨a, ha, rfl⟩, congrArg Prod.fst hEq,
        congrArg Prod.snd hEq⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl, h0⟩
      subst h0
      exact ⟨(a, 0), ⟨ha, rfl⟩, by rw [blockLinMap_apply, map_zero, map_zero, add_zero]⟩
  rw [himg, ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq]

private lemma ofLinearMap_blockLinMap_rk_top_prod {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (hG₁ : G₁.rank = k₁)
    (X : Matrix (Fin k₁) (Fin n₂) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (B : Submodule F (Fin n₂ → F)) :
    (QMatroid.ofLinearMap K (blockLinMap F G₁ X G₂)).rk
        ((⊤ : Submodule F (Fin n₁ → F)).prod B) =
      k₁ + (QMatroid.ofMatrix F G₂).rk B := by
  rw [QMatroid.ofLinearMap_rk_apply, QMatroid.ofMatrix_rk_apply]
  have hG₁_top : Submodule.span K (Set.range (QMatroid.matrixToLinearMap F G₁)) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [Module.finrank_fin_fun, ← QMatroid.ofLinearMap_rank (K := K), ← QMatroid.ofMatrix_def,
      QMatroid.ofMatrix_rank, hG₁]
  set T := Submodule.span K
    (blockLinMap F G₁ X G₂ ''
      (((⊤ : Submodule F (Fin n₁ → F)).prod B : Submodule F _) : Set _))
  have hspan_eq : T = (⊤ : Submodule K (Fin k₁ → K)).prod
      (Submodule.span K (QMatroid.matrixToLinearMap F G₂ '' (B : Set _))) := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨⟨_, b⟩, ⟨_, hb⟩, h⟩ ↦
      h ▸ ⟨trivial, Submodule.subset_span ⟨b, hb, rfl⟩⟩) ?_
    intro ⟨u, v⟩ ⟨_, hv⟩; dsimp only at hv
    have hleft : ∀ w : Fin k₁ → K, (w, (0 : Fin k₂ → K)) ∈ T := fun w ↦ by
      have hw : w ∈ Submodule.span K (Set.range (QMatroid.matrixToLinearMap F G₁)) := by
        rw [hG₁_top]; trivial
      refine Submodule.span_induction ?_ T.zero_mem
        (fun x y _ _ hx hy ↦ by simpa using T.add_mem hx hy)
        (fun c x _ hx ↦ by simpa using T.smul_mem c hx) hw
      rintro _ ⟨a, rfl⟩
      exact Submodule.subset_span ⟨(a, 0), ⟨trivial, B.zero_mem⟩, by
        rw [blockLinMap_apply, map_zero, map_zero, add_zero]⟩
    have hright : ((0 : Fin k₁ → K), v) ∈ T := by
      refine Submodule.span_induction ?_ T.zero_mem
        (fun x y _ _ hx hy ↦ by simpa using T.add_mem hx hy)
        (fun c x _ hx ↦ by simpa using T.smul_mem c hx) hv
      rintro _ ⟨b, hb, rfl⟩
      have h1 : (QMatroid.matrixToLinearMap F X b, QMatroid.matrixToLinearMap F G₂ b) ∈ T :=
        Submodule.subset_span ⟨(0, b), ⟨trivial, hb⟩, by
          rw [blockLinMap_apply, map_zero, zero_add]⟩
      simpa using T.sub_mem h1 (hleft (QMatroid.matrixToLinearMap F X b))
    simpa using T.add_mem (hleft u) hright
  rw [hspan_eq, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod,
    finrank_top, Module.finrank_fin_fun]

private lemma ofLinearMap_blockLinMap_rk_le_freeProduct {k₁ k₂ n₁ n₂ : ℕ}
    {M₁ : QMatroid F (Fin n₁ → F)} {M₂ : QMatroid F (Fin n₂ → F)}
    {G₁ : Matrix (Fin k₁) (Fin n₁) K} {G₂ : Matrix (Fin k₂) (Fin n₂) K}
    (hM₁ : QMatroid.ofMatrix F G₁ = M₁) (hM₂ : QMatroid.ofMatrix F G₂ = M₂)
    (hG₁ : G₁.rank = k₁) (X' : Matrix (Fin k₁) (Fin n₂) K)
    (Z : Submodule F ((Fin n₁ → F) × (Fin n₂ → F))) :
    (QMatroid.ofLinearMap K (blockLinMap F G₁ X' G₂)).rk Z ≤ (freeProduct M₁ M₂).rk Z := by
  set N := QMatroid.ofLinearMap K (blockLinMap F G₁ X' G₂)
  rw [freeProduct_rk_eq_min]
  refine le_min ?_ ?_
  · have hle : (fstInfInl Z).prod (⊥ : Submodule F (Fin n₂ → F)) ≤ Z := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩; dsimp only at ha hb
      rw [SetLike.mem_coe, Submodule.mem_bot] at hb; subst hb
      exact (mem_fstInfInl_iff Z a).mp ha
    have hgap := N.rk_sub_le_rk_sup_add_finrank hle
    have hdim_bot : Module.finrank F ↥((fstInfInl Z).prod (⊥ : Submodule F (Fin n₂ → F))) =
        Module.finrank F (fstInfInl Z) := by
      rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_bot, add_zero]
    have hdim_Z := finrank_eq_finrank_fstInfInl_add_finrank_sndProj Z
    have hrk_bot : N.rk ((fstInfInl Z).prod ⊥) = M₁.rk (fstInfInl Z) := by
      rw [ofLinearMap_blockLinMap_rk_prod_bot, hM₁]
    omega
  · have hmono := N.rk_mono (show Z ≤ (⊤ : Submodule F (Fin n₁ → F)).prod (sndProj Z) from
      fun ⟨a, b⟩ hab ↦ ⟨trivial, (mem_sndProj_iff Z b).mpr ⟨a, hab⟩⟩)
    have hrk_top : N.rk ((⊤ : Submodule F (Fin n₁ → F)).prod (sndProj Z)) =
        M₁.rank + M₂.rk (sndProj Z) := by
      rw [ofLinearMap_blockLinMap_rk_top_prod G₁ hG₁ X' G₂, hM₂, ← hM₁, QMatroid.ofMatrix_rank,
        hG₁]
    omega

private lemma natCard_preimage_submodules_eq [Finite F]
    {E W : Type*} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (f : E →ₗ[F] W) (U : Submodule F W) (hU : U ≤ LinearMap.range f) :
    Nat.card {I : Submodule F E // I.map f = U ∧ Module.finrank F I = Module.finrank F U} =
      Nat.card F ^ (Module.finrank F U * Module.finrank F (LinearMap.ker f)) := by
  have : Fintype F := Fintype.ofFinite F
  let bU := Module.finBasis F U
  choose sVec hsVec using fun i ↦ hU (bU i).2
  let s : U →ₗ[F] E := bU.constr F sVec
  have hfs : ∀ u : U, f (s u) = u.1 := fun u ↦ by
    conv_lhs => rw [← bU.sum_repr u]
    rw [map_sum, map_sum]
    calc ∑ i, f (s (bU.repr u i • bU i))
        = ∑ i, bU.repr u i • (bU i : W) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, map_smul, Module.Basis.constr_basis, hsVec]
      _ = u.1 := by
          have h1 := congrArg U.subtype (bU.sum_repr u)
          simpa only [Submodule.coe_subtype, map_sum, map_smul] using h1
  let toSub : (U →ₗ[F] LinearMap.ker f) →
      {I : Submodule F E // I.map f = U ∧ Module.finrank F I = Module.finrank F U} := fun g ↦
    let h : U →ₗ[F] E := s + (LinearMap.ker f).subtype.comp g
    have hfh : ∀ u : U, f (h u) = u.1 := fun u ↦ by
      simp [h, hfs, LinearMap.mem_ker.mp (g u).2]
    have hinj : Function.Injective h := fun u₁ u₂ hEq ↦
      Subtype.ext (by rw [← hfh u₁, ← hfh u₂, hEq])
    ⟨LinearMap.range h,
      by ext w; simp only [Submodule.mem_map, LinearMap.mem_range]
         exact ⟨fun ⟨_, ⟨u, rfl⟩, hEq⟩ ↦ (hfh u ▸ hEq) ▸ u.2,
           fun hw ↦ ⟨h ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, hfh ⟨w, hw⟩⟩⟩,
      (LinearEquiv.ofInjective h hinj).symm.finrank_eq⟩
  have hbij : Function.Bijective toSub := by
    refine ⟨fun g₁ g₂ hEq ↦ ?_, fun ⟨I, hImap, hIdim⟩ ↦ ?_⟩
    · have hrange : LinearMap.range (s + (LinearMap.ker f).subtype.comp g₁) =
          LinearMap.range (s + (LinearMap.ker f).subtype.comp g₂) := congrArg Subtype.val hEq
      apply LinearMap.ext; intro u
      obtain ⟨u', hu'⟩ : (s + (LinearMap.ker f).subtype.comp g₁) u ∈
          LinearMap.range (s + (LinearMap.ker f).subtype.comp g₂) := hrange ▸ ⟨u, rfl⟩
      have huu' : u' = u := Subtype.ext (by
        have h1 : f ((s + (LinearMap.ker f).subtype.comp g₁) u) = u.1 := by
          simp [hfs, LinearMap.mem_ker.mp (g₁ u).2]
        have h2 : f ((s + (LinearMap.ker f).subtype.comp g₂) u') = u'.1 := by
          simp [hfs, LinearMap.mem_ker.mp (g₂ u').2]
        rw [← h2, hu', h1])
      subst huu'; exact Subtype.ext (add_left_cancel hu').symm
    · let fI : I →ₗ[F] U := (f.comp I.subtype).codRestrict U fun ⟨x, hxI⟩ ↦
        hImap ▸ ⟨x, hxI, rfl⟩
      have hfI_surj : Function.Surjective fI := fun ⟨w, hwU⟩ ↦ by
        rcases (hImap ▸ hwU) with ⟨x, hxI, rfl⟩; exact ⟨⟨x, hxI⟩, rfl⟩
      have hfI_bij : Function.Bijective fI :=
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hIdim).mpr hfI_surj, hfI_surj⟩
      let eI : U ≃ₗ[F] I := (LinearEquiv.ofBijective fI hfI_bij).symm
      have hfeI : ∀ u : U, f (eI u).1 = u.1 := fun u ↦
        congrArg Subtype.val ((LinearEquiv.ofBijective fI hfI_bij).apply_symm_apply u)
      let g : U →ₗ[F] LinearMap.ker f :=
        (I.subtype.comp eI.toLinearMap - s).codRestrict (LinearMap.ker f) fun u ↦ by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearEquiv.coe_coe, map_sub, hfeI u, hfs u, sub_self]
      refine ⟨g, Subtype.ext ?_⟩
      change LinearMap.range (s + (LinearMap.ker f).subtype.comp g) = I
      have hfun : s + (LinearMap.ker f).subtype.comp g = I.subtype.comp eI.toLinearMap :=
        LinearMap.ext fun u ↦ by change s u + ((eI u).1 - s u) = (eI u).1; abel
      rw [hfun]; ext x
      simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (eI u).2, fun hxI ↦ ⟨eI.symm ⟨x, hxI⟩, by simp⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective toSub hbij)]
  let bK := Module.finBasis F (LinearMap.ker f)
  have h1 : Nat.card (U →ₗ[F] LinearMap.ker f) =
      Nat.card (Fin (Module.finrank F U) → LinearMap.ker f) :=
    Nat.card_congr (bU.constr F).symm.toEquiv
  have h2 : Nat.card (LinearMap.ker f) =
      Nat.card (Fin (Module.finrank F (LinearMap.ker f)) → F) :=
    Nat.card_congr bK.equivFun.toEquiv
  rw [h1, Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h2, Nat.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

private lemma card_indep_eq_mul_card_sysIndep [Finite F] [Finite K]
    {κ ν : Type*} [Finite κ] [Fintype ν] (G : Matrix κ ν K) (d : ℕ) :
    Nat.card {I : Submodule F (ν → F) //
        (QMatroid.ofMatrix F G).IsIndep I ∧ Module.finrank F I = d} =
      Nat.card F ^ (d * Module.finrank F (LinearMap.ker (QMatroid.matrixToLinearMap F G))) *
        Nat.card {U : Submodule F (κ → K) //
          U ≤ matrixSystem F G ∧ Module.finrank F U = d ∧ systemRank K U = d} := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  have : Fintype κ := Fintype.ofFinite κ
  set f := QMatroid.matrixToLinearMap F G
  let A := {I : Submodule F (ν → F) // (QMatroid.ofMatrix F G).IsIndep I ∧ Module.finrank F I = d}
  let B := {U : Submodule F (κ → K) //
    U ≤ matrixSystem F G ∧ Module.finrank F U = d ∧ systemRank K U = d}
  have hmap_mem : ∀ a : A, a.1.map f ≤ matrixSystem F G ∧
      Module.finrank F ↥(a.1.map f) = d ∧ systemRank K (a.1.map f) = d := by
    rintro ⟨I, hI, hd⟩; dsimp only
    have hrk : systemRank K (I.map f) = d := by
      have h1 : (QMatroid.ofMatrix F G).rk I = d := hI.rk_eq_finrank.trans hd
      rwa [QMatroid.ofMatrix_rk_apply] at h1
    have hle1 := systemRank_le_finrank (K := K) (I.map f)
    have hle2 : Module.finrank F ↥(I.map f) ≤ d := hd ▸ Submodule.finrank_map_le f I
    exact ⟨fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩, by omega, hrk⟩
  let Φ : A → B := fun a ↦ ⟨a.1.map f, hmap_mem a⟩
  have hfib : ∀ b : B, Nat.card {a : A // Φ a = b} =
      Nat.card F ^ (d * Module.finrank F (LinearMap.ker f)) := by
    rintro ⟨U, hUle, hUdim, hUrk⟩
    let eFib : {a : A // Φ a = ⟨U, hUle, hUdim, hUrk⟩} ≃
        {I : Submodule F (ν → F) // I.map f = U ∧ Module.finrank F I = Module.finrank F U} :=
      { toFun := fun ⟨⟨I, _, hIdim⟩, hΦ⟩ ↦ ⟨I, congrArg Subtype.val hΦ, hIdim.trans hUdim.symm⟩
        invFun := fun ⟨I, hImap, hIdim⟩ ↦
          ⟨⟨I, by
              rw [QMatroid.isIndep_def, QMatroid.ofMatrix_rk_apply]
              change systemRank K (I.map f) = Module.finrank F I
              rw [hImap, hUrk, hIdim, hUdim],
            hIdim.trans hUdim⟩, Subtype.ext hImap⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eFib, natCard_preimage_submodules_eq f U hUle, hUdim]
  change Nat.card A = Nat.card F ^ (d * Module.finrank F (LinearMap.ker f)) * Nat.card B
  rw [Nat.card_eq_fintype_card (α := A), Fintype.card_congr (Equiv.sigmaFiberEquiv Φ).symm,
    Fintype.card_sigma]
  have hsum : ∑ b : B, Fintype.card {a : A // Φ a = b} =
      ∑ b : B, Nat.card F ^ (d * Module.finrank F (LinearMap.ker f)) :=
    Finset.sum_congr rfl fun b _ ↦ (Nat.card_eq_fintype_card).symm.trans (hfib b)
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    ← Nat.card_eq_fintype_card (α := B)]

private lemma card_sysIndep_eq_sum [Finite F] [Finite K]
    {κ ν : Type*} [Finite κ] [Fintype ν] (G : Matrix κ ν K) :
    Nat.card {U : Submodule F (κ → K) //
        U ≤ matrixSystem F G ∧ Module.finrank F U = systemRank K U} =
      ∑ d ∈ Finset.range (Fintype.card ν + 1),
        Nat.card {U : Submodule F (κ → K) //
          U ≤ matrixSystem F G ∧ Module.finrank F U = d ∧ systemRank K U = d} := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  have : Fintype κ := Fintype.ofFinite κ
  let T := {U : Submodule F (κ → K) //
    U ≤ matrixSystem F G ∧ Module.finrank F U = systemRank K U}
  let idx : T → Fin (Fintype.card ν + 1) := fun ⟨U, hUle, _⟩ ↦
    ⟨Module.finrank F U, Nat.lt_succ_of_le (by
      have h1 : Module.finrank F U ≤
          Module.finrank F (LinearMap.range (QMatroid.matrixToLinearMap F G)) := by
        rw [← matrixSystem_def]; exact Submodule.finrank_mono hUle
      have hrn := LinearMap.finrank_range_add_finrank_ker (QMatroid.matrixToLinearMap F G)
      have hdom : Module.finrank F (ν → F) = Fintype.card ν :=
        Module.finrank_fintype_fun_eq_card F
      omega)⟩
  change Nat.card T = _
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.sigmaFiberEquiv idx).symm,
    Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨⟨U, hUle, hUeq⟩, hd⟩ ↦
        ⟨U, hUle, congrArg Fin.val hd, hUeq.symm.trans (congrArg Fin.val hd)⟩
      invFun := fun ⟨U, hUle, hUdim, hUrk⟩ ↦
        ⟨⟨U, hUle, hUdim.trans hUrk.symm⟩, Fin.ext hUdim⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- If the free product `M₁ □ M₂` is $K$-representable, then `M₁` and `M₂` are $K$-representable
and `M₁ □ M₂` admits a block upper triangular matrix representation `Matrix.fromBlocks G₁ X 0 G₂`
whose upper-right block `X` maximizes the number of $K$-independent $F$-subspaces of the
associated $q$-system among all choices of `X'`. -/
theorem exists_blockUpperTriangular_rep_of_freeProduct_representable
    [Finite F] [Finite K] {k₁ k₂ n₁ n₂ : ℕ}
    (M₁ : QMatroid F (Fin n₁ → F)) (M₂ : QMatroid F (Fin n₂ → F))
    (hk₁ : M₁.rank = k₁) (hk₂ : M₂.rank = k₂)
    (hrep : (freeProduct M₁ M₂).IsRepresentable K) :
    M₁.IsRepresentable K ∧ M₂.IsRepresentable K ∧
      ∃ (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
        (X : Matrix (Fin k₁) (Fin n₂) K),
        QMatroid.ofMatrix F G₁ = M₁ ∧ G₁.rank = k₁ ∧
        QMatroid.ofMatrix F G₂ = M₂ ∧ G₂.rank = k₂ ∧
        QMatroid.ofMatrix F (Matrix.fromBlocks G₁ X 0 G₂) =
          (freeProduct M₁ M₂).comap
            (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F) ∧
        ∀ X' : Matrix (Fin k₁) (Fin n₂) K,
          Nat.card {U : Submodule F (Fin k₁ ⊕ Fin k₂ → K) //
              U ≤ matrixSystem F (Matrix.fromBlocks G₁ X' 0 G₂) ∧
                Module.finrank F U = systemRank K U} ≤
            Nat.card {U : Submodule F (Fin k₁ ⊕ Fin k₂ → K) //
              U ≤ matrixSystem F (Matrix.fromBlocks G₁ X 0 G₂) ∧
                Module.finrank F U = systemRank K U} := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Fintype K := Fintype.ofFinite K
  have hrep₁ : M₁.IsRepresentable K :=
    (hrep.restrict (LinearMap.range (LinearMap.inl F (Fin n₁ → F) (Fin n₂ → F)))).of_isEquiv
      ⟨freeProductRestrictInlEquiv M₁ M₂⟩
  have hrep₂ : M₂.IsRepresentable K :=
    (hrep.contract (LinearMap.range (LinearMap.inl F (Fin n₁ → F) (Fin n₂ → F)))).of_isEquiv
      ⟨freeProductContractInlEquiv M₁ M₂⟩
  obtain ⟨r, φ, hφ⟩ := hrep.exists_ofLinearMap
  set A₁ : Submodule F ((Fin n₁ → F) × (Fin n₂ → F)) :=
    LinearMap.range (LinearMap.inl F (Fin n₁ → F) (Fin n₂ → F))
  set W : Submodule K (Fin r → K) := Submodule.span K (Set.range φ)
  set W₁ : Submodule K (Fin r → K) := Submodule.span K (φ '' (A₁ : Set _))
  have hW₁_le : W₁ ≤ W := Submodule.span_mono (Set.image_subset_range _ _)
  have hW₁_dim : Module.finrank K W₁ = k₁ := by
    have h1 : (freeProduct M₁ M₂).rk A₁ = Module.finrank K W₁ := by
      rw [hφ, QMatroid.ofLinearMap_rk_apply]
    have hA₁_eq : A₁ = (⊤ : Submodule F (Fin n₁ → F)).prod (⊥ : Submodule F (Fin n₂ → F)) := by
      ext ⟨a, b⟩
      simp only [A₁, LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq,
        Submodule.mem_prod, Submodule.mem_top, true_and, Submodule.mem_bot]
      exact ⟨fun ⟨_, _, hb⟩ ↦ hb.symm, fun hb ↦ ⟨a, rfl, hb.symm⟩⟩
    rw [← h1, hA₁_eq, freeProduct_rk_prod_bot, QMatroid.rk_top, hk₁]
  have hW_dim : Module.finrank K W = k₁ + k₂ := by
    rw [← QMatroid.ofLinearMap_rank (K := K) φ, ← hφ, freeProduct_rank, hk₁, hk₂]
  set W₁' : Submodule K W := W₁.comap W.subtype
  have hW₁'_dim : Module.finrank K W₁' = k₁ := by
    have hmap : W₁'.map W.subtype = W₁ := Submodule.map_comap_eq_self (by simpa using hW₁_le)
    rw [← hW₁_dim, ← hmap]
    exact (Submodule.equivMapOfInjective W.subtype W.injective_subtype W₁').finrank_eq
  obtain ⟨W₂', hcompl⟩ := Submodule.exists_isCompl W₁'
  have hW₂'_dim : Module.finrank K W₂' = k₂ := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hcompl; omega
  have _ : Module.Free K W₁' := Module.Free.of_divisionRing K W₁'
  have _ : Module.Free K W₂' := Module.Free.of_divisionRing K W₂'
  let e₁ : W₁' ≃ₗ[K] (Fin k₁ → K) := (Module.finBasisOfFinrankEq K W₁' hW₁'_dim).equivFun
  let e₂ : W₂' ≃ₗ[K] (Fin k₂ → K) := (Module.finBasisOfFinrankEq K W₂' hW₂'_dim).equivFun
  let eW : W ≃ₗ[K] ((Fin k₁ → K) × (Fin k₂ → K)) :=
    (Submodule.prodEquivOfIsCompl W₁' W₂' hcompl).symm.trans (e₁.prodCongr e₂)
  have heW_snd : ∀ w : W, w ∈ W₁' → (eW w).2 = 0 := fun w hw ↦ by
    have h2 : (Submodule.prodEquivOfIsCompl W₁' W₂' hcompl).symm w = (⟨w, hw⟩, 0) :=
      (Submodule.prodEquivOfIsCompl W₁' W₂' hcompl).symm_apply_eq.mpr (by change w = w + 0; simp)
    change e₂ ((Submodule.prodEquivOfIsCompl W₁' W₂' hcompl).symm w).2 = 0
    rw [h2, map_zero]
  let φW : ((Fin n₁ → F) × (Fin n₂ → F)) →ₗ[F] W :=
    { toFun := fun x ↦ ⟨φ x, Submodule.subset_span ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (map_add φ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul φ c x) }
  let ψ : ((Fin n₁ → F) × (Fin n₂ → F)) →ₗ[F] ((Fin k₁ → K) × (Fin k₂ → K)) :=
    (eW.toLinearMap.restrictScalars F).comp φW
  have hψ_mat : QMatroid.ofLinearMap K ψ = freeProduct M₁ M₂ := by
    rw [hφ, QMatroid.ofLinearMap_postcomp_linearEquiv φW eW,
      ← QMatroid.ofLinearMap_comp_injective φW W.injective_subtype]; rfl
  have hψ_snd_zero : ∀ v₁ : Fin n₁ → F, (ψ (v₁, 0)).2 = 0 := fun v₁ ↦
    heW_snd _ (Submodule.subset_span ⟨(v₁, 0), ⟨v₁, rfl⟩, rfl⟩)
  let G₁ : Matrix (Fin k₁) (Fin n₁) K := Matrix.of fun i j ↦ (ψ (Pi.single j 1, 0)).1 i
  let X : Matrix (Fin k₁) (Fin n₂) K := Matrix.of fun i j ↦ (ψ (0, Pi.single j 1)).1 i
  let G₂ : Matrix (Fin k₂) (Fin n₂) K := Matrix.of fun i j ↦ (ψ (0, Pi.single j 1)).2 i
  have hψ_eq : ψ = blockLinMap F G₁ X G₂ := by
    apply LinearMap.ext; rintro ⟨v₁, v₂⟩
    have hv₁ : v₁ = ∑ j : Fin n₁, v₁ j • Pi.single j (1 : F) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hv₂ : v₂ = ∑ j : Fin n₂, v₂ j • Pi.single j (1 : F) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hsplit : (v₁, v₂) =
        ∑ j : Fin n₁, v₁ j • (Pi.single j (1 : F), (0 : Fin n₂ → F)) +
        ∑ j : Fin n₂, v₂ j • ((0 : Fin n₁ → F), Pi.single j (1 : F)) := by
      apply Prod.ext
      · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
        simpa only [Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero] using hv₁
      · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
        simpa only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add] using hv₂
    have hψ_eval : ψ (v₁, v₂) =
        ∑ j : Fin n₁, v₁ j • ψ (Pi.single j 1, 0) +
        ∑ j : Fin n₂, v₂ j • ψ (0, Pi.single j 1) := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_sum, map_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ map_smul ψ _ _)
        (Finset.sum_congr rfl fun j _ ↦ map_smul ψ _ _)
    rw [hψ_eval]; ext i
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum, blockLinMap_apply]
      simp only [Pi.add_apply, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply,
        QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, G₁, X, Matrix.of_apply]
      simp only [Algebra.smul_def]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
        (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum, blockLinMap_apply]
      simp only [Pi.add_apply, Finset.sum_apply, Prod.smul_snd, hψ_snd_zero, smul_zero,
        Pi.zero_apply, Finset.sum_const_zero, zero_add, Pi.smul_apply,
        QMatroid.matrixToLinearMap_apply, Matrix.mulVec, dotProduct, G₂, Matrix.of_apply]
      simp only [Algebra.smul_def]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hM_block : QMatroid.ofLinearMap K (blockLinMap F G₁ X G₂) = freeProduct M₁ M₂ := by
    rw [← hψ_eq, hψ_mat]
  have hM₁_eq : QMatroid.ofMatrix F G₁ = M₁ := QMatroid.ext_rk fun A ↦ by
    rw [← ofLinearMap_blockLinMap_rk_prod_bot G₁ X G₂ A, hM_block, freeProduct_rk_prod_bot]
  have hG₁_rk : G₁.rank = k₁ := by rw [← QMatroid.ofMatrix_rank (F := F) G₁, hM₁_eq, hk₁]
  have hM₂_eq : QMatroid.ofMatrix F G₂ = M₂ := QMatroid.ext_rk fun B ↦ by
    have h1 := ofLinearMap_blockLinMap_rk_top_prod G₁ hG₁_rk X G₂ B
    rw [hM_block, freeProduct_rk_top_prod, hk₁] at h1; omega
  have hG₂_rk : G₂.rank = k₂ := by rw [← QMatroid.ofMatrix_rank (F := F) G₂, hM₂_eq, hk₂]
  have hG_eq : QMatroid.ofMatrix F (Matrix.fromBlocks G₁ X 0 G₂) =
      (freeProduct M₁ M₂).comap (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F) := by
    rw [ofMatrix_fromBlocks_upper_eq_comap, hM_block]
  refine ⟨hrep₁, hrep₂, G₁, G₂, X, hM₁_eq, hG₁_rk, hM₂_eq, hG₂_rk, hG_eq, fun X' ↦ ?_⟩
  set GX := Matrix.fromBlocks G₁ X 0 G₂
  set GX' := Matrix.fromBlocks G₁ X' 0 G₂
  have hweak : ∀ I : Submodule F (Fin n₁ ⊕ Fin n₂ → F),
      (QMatroid.ofMatrix F GX').rk I ≤ (QMatroid.ofMatrix F GX).rk I := fun I ↦ by
    rw [ofMatrix_fromBlocks_upper_eq_comap, ofMatrix_fromBlocks_upper_eq_comap,
      QMatroid.comap_rk_apply, QMatroid.comap_rk_apply, hM_block]
    exact ofLinearMap_blockLinMap_rk_le_freeProduct hM₁_eq hM₂_eq hG₁_rk X' _
  have hker_dim := Submodule.finrank_mono (show LinearMap.ker (QMatroid.matrixToLinearMap F GX) ≤
      LinearMap.ker (QMatroid.matrixToLinearMap F GX') from fun x hx ↦ by
    rw [LinearMap.mem_ker, ← ofLinearMap_rk_span_singleton_eq_zero_iff (K := K),
      ← QMatroid.ofMatrix_def] at hx ⊢
    exact Nat.eq_zero_of_le_zero ((hweak (F ∙ x)).trans hx.le))
  rw [card_sysIndep_eq_sum (F := F) GX', card_sysIndep_eq_sum (F := F) GX]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  let emb : {I : Submodule F (Fin n₁ ⊕ Fin n₂ → F) //
        (QMatroid.ofMatrix F GX').IsIndep I ∧ Module.finrank F I = d} →
      {I : Submodule F (Fin n₁ ⊕ Fin n₂ → F) //
        (QMatroid.ofMatrix F GX).IsIndep I ∧ Module.finrank F I = d} :=
    fun x ↦ ⟨x.1, by
      rw [QMatroid.isIndep_def]
      have := hweak x.1; have := (QMatroid.ofMatrix F GX).rk_le_finrank x.1
      have := x.2.1.rk_eq_finrank; omega, x.2.2⟩
  have hind : Nat.card {I : Submodule F (Fin n₁ ⊕ Fin n₂ → F) //
      (QMatroid.ofMatrix F GX').IsIndep I ∧ Module.finrank F I = d} ≤
    Nat.card {I : Submodule F (Fin n₁ ⊕ Fin n₂ → F) //
      (QMatroid.ofMatrix F GX).IsIndep I ∧ Module.finrank F I = d} :=
    Nat.card_le_card_of_injective emb (fun _ _ hEq ↦ by
      have h := congrArg Subtype.val hEq; exact Subtype.ext h)
  have hcardF_pos : 0 < Nat.card F := Nat.card_pos
  have hpow_le := Nat.pow_le_pow_right hcardF_pos (Nat.mul_le_mul_left d hker_dim)
  have hpow_pos :
      0 < Nat.card F ^ (d * Module.finrank F (LinearMap.ker (QMatroid.matrixToLinearMap F GX))) :=
    Nat.pos_of_ne_zero (pow_ne_zero _ hcardF_pos.ne')
  refine Nat.le_of_mul_le_mul_left ?_ hpow_pos
  calc _ ≤ _ := Nat.mul_le_mul_right _ hpow_le
    _ = _ := (card_indep_eq_mul_card_sysIndep (F := F) GX' d).symm
    _ ≤ _ := hind
    _ = _ := card_indep_eq_mul_card_sysIndep (F := F) GX d

/-- Reindexed `(Fin (k₁ + k₂)) × (Fin (n₁ + n₂))` form of the block upper triangular
representation of a representable free product. -/
theorem exists_blockUpperTriangular_fin_rep_of_freeProduct_representable
    [Finite F] [Finite K] {k₁ k₂ n₁ n₂ : ℕ}
    (M₁ : QMatroid F (Fin n₁ → F)) (M₂ : QMatroid F (Fin n₂ → F))
    (hk₁ : M₁.rank = k₁) (hk₂ : M₂.rank = k₂)
    (hrep : (freeProduct M₁ M₂).IsRepresentable K) :
    ∃ (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
      (X : Matrix (Fin k₁) (Fin n₂) K),
      QMatroid.ofMatrix F G₁ = M₁ ∧ QMatroid.ofMatrix F G₂ = M₂ ∧
      (QMatroid.ofMatrix F
          ((Matrix.fromBlocks G₁ X 0 G₂).reindex finSumFinEquiv finSumFinEquiv)).IsEquiv
        (freeProduct M₁ M₂) := by
  obtain ⟨_, _, G₁, G₂, X, hM₁, _, hM₂, _, hG, _⟩ :=
    exists_blockUpperTriangular_rep_of_freeProduct_representable M₁ M₂ hk₁ hk₂ hrep
  exact ⟨G₁, G₂, X, hM₁, hM₂, (QMatroid.ofMatrix_reindex_isEquiv (F := F)
    (Matrix.fromBlocks G₁ X 0 G₂) finSumFinEquiv finSumFinEquiv).trans
    (hG ▸ ⟨QMatroid.comapEquiv (freeProduct M₁ M₂) _⟩)⟩

end BlockUpperTriangular

/-! ### 3. The $q$-System Free Product Construction (Notation 5.6 and Lemma 5.7) -/

/-- The canonical $F$-linear surjection `ψ_G : (ν → F) →ₗ[F] matrixSystem F G`. -/
def matrixSystemMap (F : Type*) [Field F] {K κ ν : Type*} [Field K] [Algebra F K] [Fintype ν]
    (G : Matrix κ ν K) : (ν → F) →ₗ[F] matrixSystem F G :=
  (QMatroid.matrixToLinearMap F G).codRestrict (matrixSystem F G)
    fun v ↦ (mem_matrixSystem_iff G _).mpr ⟨v, rfl⟩

section SystemFreeProduct

variable {F K V₁ V₂ : Type*} [Field F] [Field K] [Algebra F K]
  [AddCommGroup V₁] [Module F V₁] [Module K V₁] [IsScalarTower F K V₁]
  [AddCommGroup V₂] [Module F V₂] [Module K V₂] [IsScalarTower F K V₂]

/-- The first embedding `φ₁ : S₁ →ₗ[F] V₁ × V₂`, sending `u ↦ (u, 0)`. -/
def phi1 (S₁ : Submodule F V₁) : S₁ →ₗ[F] (V₁ × V₂) :=
  (LinearMap.inl F V₁ V₂).comp S₁.subtype

theorem phi1_def (S₁ : Submodule F V₁) :
    phi1 (V₂ := V₂) S₁ = (LinearMap.inl F V₁ V₂).comp S₁.subtype := by rfl

@[simp]
theorem phi1_apply (S₁ : Submodule F V₁) (u : S₁) :
    phi1 (V₂ := V₂) S₁ u = (u.1, 0) := by rfl

theorem phi1_injective (S₁ : Submodule F V₁) :
    Function.Injective (phi1 (V₂ := V₂) S₁) := by
  rw [phi1_def]; exact LinearMap.inl_injective.comp S₁.injective_subtype

/-- The twisted embedding `φ₂^σ : S₂ →ₗ[F] V₁ × V₂`, sending `w ↦ (σ w, w)`. -/
def phi2 (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) : S₂ →ₗ[F] (V₁ × V₂) :=
  σ.prod S₂.subtype

theorem phi2_def (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) :
    phi2 S₂ σ = σ.prod S₂.subtype := by rfl

@[simp]
theorem phi2_apply (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) (w : S₂) :
    phi2 S₂ σ w = (σ w, w.1) := by rfl

/-- The $q$-system `S₁ □_σ S₂ = range (phi1 S₁) ⊔ range (phi2 S₂ σ)` in `V₁ × V₂`. -/
def systemFreeProduct (S₁ : Submodule F V₁) (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) :
    Submodule F (V₁ × V₂) :=
  LinearMap.range (phi1 (V₂ := V₂) S₁) ⊔ LinearMap.range (phi2 S₂ σ)

theorem systemFreeProduct_def (S₁ : Submodule F V₁) (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) :
    systemFreeProduct S₁ S₂ σ =
      LinearMap.range (phi1 (V₂ := V₂) S₁) ⊔ LinearMap.range (phi2 S₂ σ) := by rfl

theorem mem_systemFreeProduct_iff (S₁ : Submodule F V₁) (S₂ : Submodule F V₂)
    (σ : S₂ →ₗ[F] V₁) (p : V₁ × V₂) :
    p ∈ systemFreeProduct S₁ S₂ σ ↔
      ∃ (u : S₁) (w : S₂), u.1 + σ w = p.1 ∧ w.1 = p.2 := by
  rw [systemFreeProduct_def, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, h⟩
    rw [← h]; exact ⟨u, w, by simp, by simp⟩
  · rintro ⟨u, w, h1, h2⟩
    exact ⟨phi1 (V₂ := V₂) S₁ u, ⟨u, rfl⟩, phi2 S₂ σ w, ⟨w, rfl⟩,
      Prod.ext (by simpa using h1) (by simpa using h2)⟩

/-- The canonical $F$-linear isomorphism `S₁ × S₂ ≃ₗ[F] systemFreeProduct S₁ S₂ σ` sending
`(u, w) ↦ (u + σ w, w)`. -/
def systemFreeProductEquiv (S₁ : Submodule F V₁) (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) :
    (S₁ × S₂) ≃ₗ[F] systemFreeProduct S₁ S₂ σ := by
  let f : (S₁ × S₂) →ₗ[F] (V₁ × V₂) := (phi1 (V₂ := V₂) S₁).coprod (phi2 S₂ σ)
  have hrange : LinearMap.range f = systemFreeProduct S₁ S₂ σ := by
    ext p; rw [LinearMap.mem_range, mem_systemFreeProduct_iff]
    refine ⟨fun ⟨⟨u, w⟩, hEq⟩ ↦ ?_, fun ⟨u, w, h1, h2⟩ ↦
      ⟨(u, w), by simp [f, h1, h2]⟩⟩
    simp only [f, LinearMap.coprod_apply, phi1_apply, phi2_apply, Prod.mk_add_mk, zero_add] at hEq
    exact ⟨u, w, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨u, w⟩ h
    simp only [f, LinearMap.mem_ker, LinearMap.coprod_apply, phi1_apply, phi2_apply,
      Prod.mk_add_mk, zero_add, Prod.mk_eq_zero] at h
    have hw : w = 0 := Subtype.ext h.2; subst hw
    exact Prod.ext (Subtype.ext (by simpa using h.1)) rfl
  exact (LinearEquiv.ofInjective f hinj).trans (LinearEquiv.ofEq _ _ hrange)

@[simp]
theorem systemFreeProductEquiv_apply (S₁ : Submodule F V₁) (S₂ : Submodule F V₂)
    (σ : S₂ →ₗ[F] V₁) (p : S₁ × S₂) :
    (systemFreeProductEquiv S₁ S₂ σ p : V₁ × V₂) = (p.1.1 + σ p.2, p.2.1) := by
  change (p.1.1, (0 : V₂)) + (σ p.2, p.2.1) = (p.1.1 + σ p.2, p.2.1); simp

theorem finrank_systemFreeProduct [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    (S₁ : Submodule F V₁) (S₂ : Submodule F V₂) (σ : S₂ →ₗ[F] V₁) :
    Module.finrank F (systemFreeProduct S₁ S₂ σ) = Module.finrank F S₁ + Module.finrank F S₂ := by
  rw [← (systemFreeProductEquiv S₁ S₂ σ).finrank_eq, Module.finrank_prod]

theorem systemFreeProduct_inf_range_inl (S₁ : Submodule F V₁) (S₂ : Submodule F V₂)
    (σ : S₂ →ₗ[F] V₁) :
    systemFreeProduct S₁ S₂ σ ⊓ LinearMap.range (LinearMap.inl F V₁ V₂) =
      S₁.map (LinearMap.inl F V₁ V₂) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_inf, mem_systemFreeProduct_iff, LinearMap.mem_range,
    LinearMap.inl_apply, Prod.mk.injEq, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, w, h1, h2⟩, ⟨_, _, hy⟩⟩
    have hw0 : w = 0 := Subtype.ext (h2.trans hy.symm); subst hw0
    exact ⟨u.1, u.2, by simpa using h1, hy⟩
  · rintro ⟨u, hu, rfl, h0⟩
    subst h0
    exact ⟨⟨⟨u, hu⟩, 0, by simp, rfl⟩, ⟨u, rfl, rfl⟩⟩

theorem range_phi1_eq_map_inl (S₁ : Submodule F V₁) :
    LinearMap.range (phi1 (V₂ := V₂) S₁) = S₁.map (LinearMap.inl F V₁ V₂) := by
  ext ⟨x, y⟩
  simp only [LinearMap.mem_range, phi1_apply, Prod.mk.injEq, Submodule.mem_map,
    LinearMap.inl_apply, Subtype.exists]
  exact ⟨fun ⟨u, hu, h1, h2⟩ ↦ ⟨u, hu, h1, h2⟩, fun ⟨u, hu, h1, h2⟩ ↦ ⟨u, hu, h1, h2⟩⟩

@[simp]
theorem matrixSystemMap_apply {κ ν : Type*} [Fintype ν] (G : Matrix κ ν K) (v : ν → F) :
    (matrixSystemMap F G v : κ → K) = QMatroid.matrixToLinearMap F G v := by rfl

/-- The $F$-linear map `σ_X : matrixSystem F G₂ →ₗ[F] (Fin k₁ → K)` induced by an upper-right
block matrix `X` when `matrixToLinearMap F G₂` is injective. -/
def sigmaOfMatrix {k₁ k₂ n₂ : ℕ} (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (hG₂ : Function.Injective (QMatroid.matrixToLinearMap F G₂))
    (X : Matrix (Fin k₁) (Fin n₂) K) :
    matrixSystem F G₂ →ₗ[F] (Fin k₁ → K) :=
  (QMatroid.matrixToLinearMap F X).comp
    ((LinearEquiv.ofInjective (QMatroid.matrixToLinearMap F G₂) hG₂).trans
      (LinearEquiv.ofEq _ _ (matrixSystem_def G₂).symm)).symm.toLinearMap

@[simp]
theorem sigmaOfMatrix_apply {k₁ k₂ n₂ : ℕ} (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (hG₂ : Function.Injective (QMatroid.matrixToLinearMap F G₂))
    (X : Matrix (Fin k₁) (Fin n₂) K) (v : Fin n₂ → F) :
    sigmaOfMatrix G₂ hG₂ X (matrixSystemMap F G₂ v) = QMatroid.matrixToLinearMap F X v := by
  let e : (Fin n₂ → F) ≃ₗ[F] matrixSystem F G₂ :=
    (LinearEquiv.ofInjective (QMatroid.matrixToLinearMap F G₂) hG₂).trans
      (LinearEquiv.ofEq _ _ (matrixSystem_def G₂).symm)
  have hev : e v = matrixSystemMap F G₂ v := Subtype.ext rfl
  change QMatroid.matrixToLinearMap F X (e.symm (matrixSystemMap F G₂ v)) =
    QMatroid.matrixToLinearMap F X v
  rw [← hev, e.symm_apply_apply]

/-- The $q$-system of a block upper triangular matrix `Matrix.fromBlocks G₁ X 0 G₂`, transported
to `(Fin k₁ → K) × (Fin k₂ → K)`, equals `systemFreeProduct (matrixSystem F G₁) (matrixSystem F G₂)
(sigmaOfMatrix G₂ hG₂ X)`. -/
theorem matrixSystem_fromBlocks_map_eq_systemFreeProduct {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (hG₂ : Function.Injective (QMatroid.matrixToLinearMap F G₂))
    (X : Matrix (Fin k₁) (Fin n₂) K) :
    (matrixSystem F (Matrix.fromBlocks G₁ X 0 G₂)).map
        (((LinearEquiv.sumArrowLequivProdArrow (Fin k₁) (Fin k₂) K K).restrictScalars
          F).toLinearMap) =
      systemFreeProduct (matrixSystem F G₁) (matrixSystem F G₂) (sigmaOfMatrix G₂ hG₂ X) := by
  ext ⟨y₁, y₂⟩; rw [Submodule.mem_map, mem_systemFreeProduct_iff]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hEq⟩
    have hcomm := congrArg (fun f ↦ f x)
      (sumArrow_comp_matrixToLinearMap_fromBlocks (F := F) G₁ X G₂)
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      blockLinMap_apply] at hcomm
    rcases Prod.mk.inj (hcomm.symm.trans hEq) with ⟨h1, h2⟩
    refine ⟨matrixSystemMap F G₁ (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F x).1,
      matrixSystemMap F G₂ (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F x).2, ?_, h2⟩
    rw [sigmaOfMatrix_apply]; exact h1
  · rintro ⟨⟨u, hu⟩, ⟨w, hw⟩, h1, h2⟩
    rcases (mem_matrixSystem_iff G₁ u).mp hu with ⟨v₁, rfl⟩
    rcases (mem_matrixSystem_iff G₂ w).mp hw with ⟨v₂, rfl⟩
    have hw_eq : (⟨QMatroid.matrixToLinearMap F G₂ v₂, hw⟩ : matrixSystem F G₂) =
        matrixSystemMap F G₂ v₂ := Subtype.ext (matrixSystemMap_apply G₂ v₂).symm
    have h1' : QMatroid.matrixToLinearMap F G₁ v₁ + QMatroid.matrixToLinearMap F X v₂ = y₁ := by
      rwa [hw_eq, sigmaOfMatrix_apply] at h1
    let eN := LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F
    refine ⟨QMatroid.matrixToLinearMap F (Matrix.fromBlocks G₁ X 0 G₂) (eN.symm (v₁, v₂)),
      ⟨eN.symm (v₁, v₂), rfl⟩, ?_⟩
    have hcomm := congrArg (fun f ↦ f (eN.symm (v₁, v₂)))
      (sumArrow_comp_matrixToLinearMap_fromBlocks (F := F) G₁ X G₂)
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, blockLinMap_apply, eN] at hcomm
    exact hcomm.trans (Prod.ext h1' h2)

/-- For loopless `M[G₁]` and `M[G₂]`, the matrix $q$-matroid of `Matrix.fromBlocks G₁ X 0 G₂` is
equivalent to the $q$-system $q$-matroid of `systemFreeProduct`. -/
theorem ofMatrix_fromBlocks_isEquiv_systemFreeProduct [FiniteDimensional F K] {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (hG₁ : Function.Injective (QMatroid.matrixToLinearMap F G₁))
    (hG₂ : Function.Injective (QMatroid.matrixToLinearMap F G₂))
    (X : Matrix (Fin k₁) (Fin n₂) K) :
    (QMatroid.ofMatrix F (Matrix.fromBlocks G₁ X 0 G₂)).IsEquiv
      (qSystemQMatroid K
        (systemFreeProduct (matrixSystem F G₁) (matrixSystem F G₂) (sigmaOfMatrix G₂ hG₂ X))) := by
  let eK := LinearEquiv.sumArrowLequivProdArrow (Fin k₁) (Fin k₂) K K
  have hinj : Function.Injective (QMatroid.matrixToLinearMap F (Matrix.fromBlocks G₁ X 0 G₂)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hcomm := congrArg (fun f ↦ f x)
      (sumArrow_comp_matrixToLinearMap_fromBlocks (F := F) G₁ X G₂)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mem_ker.mp hx, map_zero,
      blockLinMap_apply] at hcomm
    have hv2 : (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F x).2 = 0 :=
      hG₂ ((congrArg Prod.snd hcomm).symm.trans (map_zero _).symm)
    have hfst : QMatroid.matrixToLinearMap F G₁
        (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F x).1 = 0 := by
      have h1 := (congrArg Prod.fst hcomm).symm; rwa [hv2, map_zero, add_zero] at h1
    exact (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) F F).injective
      (by rw [map_zero]; exact Prod.ext (hG₁ (hfst.trans (map_zero _).symm)) hv2)
  have hmap := matrixSystem_fromBlocks_map_eq_systemFreeProduct G₁ G₂ hG₂ X
  let eSub : matrixSystem F (Matrix.fromBlocks G₁ X 0 G₂) ≃ₗ[F]
      systemFreeProduct (matrixSystem F G₁) (matrixSystem F G₂) (sigmaOfMatrix G₂ hG₂ X) :=
    (Submodule.equivMapOfInjective (eK.restrictScalars F).toLinearMap eK.injective _).trans
      (LinearEquiv.ofEq _ _ hmap)
  have heSub : ∀ x, (eSub x : (Fin k₁ → K) × (Fin k₂ → K)) = eK x.1 := fun _ ↦ rfl
  refine (ofMatrix_isEquiv_qSystem (Matrix.fromBlocks G₁ X 0 G₂) hinj).trans ⟨⟨eSub, fun I ↦ ?_⟩⟩
  rw [qSystemQMatroid_rk_apply, qSystemQMatroid_rk_apply]
  have hsub : (I.map eSub.toLinearMap).map (systemFreeProduct _ _ _).subtype =
      (I.map (matrixSystem F _).subtype).map (eK.toLinearMap.restrictScalars F) := by
    ext y; simp only [Submodule.mem_map, Submodule.subtype_apply, LinearEquiv.coe_coe]
    refine ⟨fun ⟨_, ⟨x, hxI, rfl⟩, hEq⟩ ↦ ⟨x.1, ⟨x, hxI, rfl⟩, (heSub x).symm.trans hEq⟩,
      fun ⟨_, ⟨x, hxI, rfl⟩, hEq⟩ ↦ ⟨eSub x, ⟨x, hxI, rfl⟩, (heSub x).trans hEq⟩⟩
  rw [hsub, systemRank_map_injective eK.toLinearMap eK.injective]

/-- For any subspaces `A' ≤ S₁` and `B' ≤ S₂`, the join `φ₁(A') ⊔ φ₂^σ(B')` is a subspace of
`S₁ □_σ S₂`. -/
theorem span_phi1_phi2_le_systemFreeProduct (S₁ : Submodule F V₁) (S₂ : Submodule F V₂)
    (σ : S₂ →ₗ[F] V₁) (A' : Submodule F S₁) (B' : Submodule F S₂) :
    A'.map (phi1 (V₂ := V₂) S₁) ⊔ B'.map (phi2 S₂ σ) ≤ systemFreeProduct S₁ S₂ σ :=
  sup_le (fun _ ⟨u, _, h⟩ ↦ Submodule.mem_sup_left ⟨u, h⟩)
    (fun _ ⟨w, _, h⟩ ↦ Submodule.mem_sup_right ⟨w, h⟩)

/-- Matrix form of the join inclusion into `S₁ □_X S₂`. -/
theorem span_phi1_phi2_matrix_le_systemFreeProduct {k₁ k₂ n₁ n₂ : ℕ}
    (G₁ : Matrix (Fin k₁) (Fin n₁) K) (G₂ : Matrix (Fin k₂) (Fin n₂) K)
    (hG₂ : Function.Injective (QMatroid.matrixToLinearMap F G₂))
    (X : Matrix (Fin k₁) (Fin n₂) K)
    (A : Submodule F (Fin n₁ → F)) (B : Submodule F (Fin n₂ → F)) :
    (A.map (matrixSystemMap F G₁)).map (phi1 (V₂ := Fin k₂ → K) (matrixSystem F G₁)) ⊔
        (B.map (matrixSystemMap F G₂)).map
          (phi2 (matrixSystem F G₂) (sigmaOfMatrix G₂ hG₂ X)) ≤
      systemFreeProduct (matrixSystem F G₁) (matrixSystem F G₂) (sigmaOfMatrix G₂ hG₂ X) :=
  span_phi1_phi2_le_systemFreeProduct _ _ _ _ _

end SystemFreeProduct

end

end

end Papers.arxiv_2412_13025
