module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v3), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Papers.arxiv_2404_19710.ClassifyingSpaces
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.AlgebraicTopology.Singular.Torus.Basic

/-!
# Integral and PID Singular Homology Infrastructure for Classifying Spaces

This module extends the field-coefficient rank calculations of
`Papers.arxiv_2404_19710.ClassifyingSpaces` to any principal ideal domain `R` (in particular,
integral coefficients `ℤ` as well as arbitrary fields `K`), yielding explicit `R`-module
isomorphisms `H_i(X, A; R) ≅ (Fin b_i → R)` and `IsZero` vanishing in all other degrees for
Appendix Section 7.4 (Equations (12)–(15) and Tables 1–3) of Beshkov and Einevoll
(`arXiv:2404.19710v3`).

## Main declarations

* `Papers.arxiv_2404_19710.linearEquivProdOfShortExactOfFree`: splitting of a short exact
  sequence over any commutative ring when the quotient module is free.
* `Papers.arxiv_2404_19710.linearEquiv_fin_fun_of_free_finite`: canonical isomorphism
  `M ≃ₗ[R] (Fin b → R)` for any finitely generated free module of rank `b` over a PID `R`.
* `Papers.arxiv_2404_19710.subspaceHomology_union_pid`,
  `Papers.arxiv_2404_19710.subspaceHomology_of_homotopyEquiv_pid`,
  `Papers.arxiv_2404_19710.singularHomology_mayerVietoris_rank_step_pid`: PID/integral versions of
  disjoint-union additivity, homotopy invariance, and the Mayer–Vietoris degree-1 step.
* `Papers.arxiv_2404_19710.circle_relativeHomology_int_of_homological`: integral homology
  isomorphisms $H_1(S^1, \Omega_0; \mathbb{Z}) \cong \mathbb{Z}^n$ and $H_i = 0$ ($i \neq 1$).
* `Papers.arxiv_2404_19710.torus2H1ProjIsoPid`: isomorphism
  $H_1(T^2; R) \simeq_R H_1(S^1; R) \times H_1(S^1; R)$ induced by coordinate projections.
* `Papers.arxiv_2404_19710.torus_relativeHomology_int_of_homological` and its torsion-free
  specializations for $\iota_1^* = 0$, $r_1 = 1$ (inner/outer summand), and $r_1 = 2$ (surjective
  $\iota_1^*$).
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology

/-! ### 1. Exact Sequences and Free Modules over a Principal Ideal Domain -/

section PIDAlgebra

/-- A short exact sequence `0 → A → B → C → 0` of `R`-modules splits as `B ≃ₗ[R] A × C`
whenever `C` is free. -/
noncomputable def linearEquivProdOfShortExactOfFree {R : Type*} [CommRing R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module.Free R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hex : Function.Exact f g) (hg : Function.Surjective g) :
    B ≃ₗ[R] A × C := by
  classical
  let bC := Module.Free.chooseBasis R C
  let sFun : Module.Free.ChooseBasisIndex R C → B := fun i ↦ (hg (bC i)).choose
  let s : C →ₗ[R] B := bC.constr R sFun
  have hgs : ∀ c : C, g (s c) = c := by
    intro c
    have hcomp : g.comp s = LinearMap.id := by
      apply bC.ext
      intro i
      change g (bC.constr R sFun (bC i)) = bC i
      rw [Module.Basis.constr_basis]
      exact (hg (bC i)).choose_spec
    exact congrArg (fun φ : C →ₗ[R] C ↦ φ c) hcomp
  have hex_ker : ∀ b : B, b - s (g b) ∈ LinearMap.range f := by
    intro b
    rw [← hex.linearMap_ker_eq, LinearMap.mem_ker, map_sub, hgs, sub_self]
  let finv : LinearMap.range f →ₗ[R] A := (LinearEquiv.ofInjective f hf).symm.toLinearMap
  let toFun : B →ₗ[R] A × C :=
    { toFun := fun b ↦ (finv ⟨b - s (g b), hex_ker b⟩, g b)
      map_add' := fun b₁ b₂ ↦ by
        ext
        · have hsub : (b₁ + b₂) - s (g (b₁ + b₂)) = (b₁ - s (g b₁)) + (b₂ - s (g b₂)) := by
            simp only [map_add]; abel
          have hpair : (⟨(b₁ + b₂) - s (g (b₁ + b₂)), hex_ker (b₁ + b₂)⟩ : LinearMap.range f) =
              ⟨b₁ - s (g b₁), hex_ker b₁⟩ + ⟨b₂ - s (g b₂), hex_ker b₂⟩ := Subtype.ext hsub
          change finv ⟨(b₁ + b₂) - s (g (b₁ + b₂)), hex_ker (b₁ + b₂)⟩ =
            finv ⟨b₁ - s (g b₁), hex_ker b₁⟩ + finv ⟨b₂ - s (g b₂), hex_ker b₂⟩
          rw [hpair, map_add]
        · simp [map_add]
      map_smul' := fun r b ↦ by
        ext
        · have hsub : r • b - s (g (r • b)) = r • (b - s (g b)) := by
            simp only [map_smul, smul_sub]
          have hpair : (⟨r • b - s (g (r • b)), hex_ker (r • b)⟩ : LinearMap.range f) =
              r • ⟨b - s (g b), hex_ker b⟩ := Subtype.ext hsub
          change finv ⟨r • b - s (g (r • b)), hex_ker (r • b)⟩ =
            r • finv ⟨b - s (g b), hex_ker b⟩
          rw [hpair, map_smul]
        · simp [map_smul] }
  let invFun : A × C →ₗ[R] B :=
    f.comp (LinearMap.fst R A C) + s.comp (LinearMap.snd R A C)
  exact
    { toFun := toFun
      map_add' := toFun.map_add'
      map_smul' := toFun.map_smul'
      invFun := invFun
      left_inv := fun b ↦ by
        dsimp [toFun, invFun, finv]
        have hinv : f ((LinearEquiv.ofInjective f hf).symm ⟨b - s (g b), hex_ker b⟩) =
            b - s (g b) :=
          congrArg Subtype.val
            ((LinearEquiv.ofInjective f hf).right_inv ⟨b - s (g b), hex_ker b⟩)
        rw [hinv, sub_add_cancel]
      right_inv := fun p ↦ by
        ext
        · dsimp [toFun, invFun, finv]
          have hsub : f p.1 + s p.2 - s (g (f p.1 + s p.2)) = f p.1 := by
            rw [map_add, hex.apply_apply_eq_zero, zero_add, hgs, add_sub_cancel_right]
          have hpair : (⟨f p.1 + s p.2 - s (g (f p.1 + s p.2)), hex_ker _⟩ :
              LinearMap.range f) = ⟨f p.1, ⟨p.1, rfl⟩⟩ := Subtype.ext hsub
          rw [hpair]
          exact (LinearEquiv.ofInjective f hf).left_inv p.1
        · dsimp [toFun, invFun]
          rw [map_add, hex.apply_apply_eq_zero, zero_add, hgs] }

/-- In a short exact sequence `0 → A → B → C → 0` over a nontrivial commutative ring `R`, if `A`
and `C` are finitely generated and free, then `B` is finitely generated and free with
`finrank R B = finrank R A + finrank R C`. -/
theorem free_finite_finrank_of_shortExact {R : Type*} [CommRing R] [Nontrivial R]
    {A B C : Type*} [AddCommGroup A] [Module R A] [Module.Free R A] [Module.Finite R A]
    [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [Module.Free R C] [Module.Finite R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C}
    (hf : Function.Injective f) (hex : Function.Exact f g) (hg : Function.Surjective g) :
    Module.Free R B ∧ Module.Finite R B ∧
      Module.finrank R B = Module.finrank R A + Module.finrank R C := by
  let e := linearEquivProdOfShortExactOfFree hf hex hg
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_prod]

/-- Over a principal ideal domain `R`, every submodule `N` of a finitely generated free `R`-module
`M` is finitely generated and free. -/
theorem free_finite_submodule_of_pid {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (N : Submodule R M) :
    Module.Free R N ∧ Module.Finite R N := by
  classical
  let bM := Module.Free.chooseBasis R M
  let _ : Fintype (Module.Free.ChooseBasisIndex R M) := inferInstance
  let ⟨_, bN⟩ := Submodule.basisOfPid bM N
  exact ⟨Module.Free.of_basis bN, Module.Finite.of_basis bN⟩

/-- Over a principal ideal domain `R`, for any linear map `f : M →ₗ[R] P` between finitely
generated free `R`-modules, `LinearMap.range f` and `LinearMap.ker f` are finitely generated and
free, and `finrank R (range f) + finrank R (ker f) = finrank R M`. -/
theorem free_finite_range_ker_of_pid {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M P : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P]
    (f : M →ₗ[R] P) :
    Module.Free R (LinearMap.range f) ∧ Module.Finite R (LinearMap.range f) ∧
      Module.Free R (LinearMap.ker f) ∧ Module.Finite R (LinearMap.ker f) ∧
      Module.finrank R (LinearMap.range f) + Module.finrank R (LinearMap.ker f) =
        Module.finrank R M := by
  rcases free_finite_submodule_of_pid (LinearMap.range f) with ⟨hRfree, hRfin⟩
  rcases free_finite_submodule_of_pid (LinearMap.ker f) with ⟨hKfree, hKfin⟩
  let e : M ≃ₗ[R] LinearMap.ker f × LinearMap.range f :=
    linearEquivProdOfShortExactOfFree (LinearMap.ker f).injective_subtype
      (fun x ↦ by simp [LinearMap.mem_ker, Subtype.ext_iff]) f.surjective_rangeRestrict
  refine ⟨hRfree, hRfin, hKfree, hKfin, ?_⟩
  rw [e.finrank_eq, Module.finrank_prod, add_comm]

/-- Rank-nullity exactness identity over a PID `R`: if `U →ₗ[R] V →ₗ[R] W` is exact and `U, V, W`
are finitely generated and free, then `finrank R V = finrank R (range g) + finrank R (range f)`. -/
theorem finrank_eq_finrank_range_add_finrank_range_of_exact_pid {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {U V W : Type*}
    [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    {f : U →ₗ[R] V} {g : V →ₗ[R] W} (hfg : Function.Exact f g) :
    Module.finrank R V =
      Module.finrank R (LinearMap.range g) + Module.finrank R (LinearMap.range f) := by
  have h := (free_finite_range_ker_of_pid g).2.2.2.2
  rw [hfg.linearMap_ker_eq] at h
  exact h.symm

/-- Any finitely generated free module `M` of rank `b` over a nontrivial commutative ring `R` is
linearly equivalent to `Fin b → R`. -/
theorem linearEquiv_fin_fun_of_free_finite {R : Type*} [CommRing R] [Nontrivial R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {b : ℕ} (hb : Module.finrank R M = b) :
    Nonempty (M ≃ₗ[R] (Fin b → R)) := by
  classical
  let ι := Module.Free.ChooseBasisIndex R M
  let bM : Module.Basis ι R M := Module.Free.chooseBasis R M
  let _ : Fintype ι := inferInstance
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let bFin : Module.Basis (Fin (Fintype.card ι)) R M := bM.reindex e
  let φ : M ≃ₗ[R] (Fin (Fintype.card ι) → R) :=
    bFin.repr.trans (Finsupp.linearEquivFunOnFinite R R (Fin (Fintype.card ι)))
  have hcard : Fintype.card ι = b := by
    have h1 := φ.finrank_eq
    rw [Module.finrank_fin_fun R, hb] at h1
    exact h1.symm
  subst hcard
  exact ⟨φ⟩

/-- Any finitely generated free `R`-module `M` of rank `b` yields an isomorphism
`ModuleCat.of R M ≅ ModuleCat.of R (Fin b → R)`. -/
theorem moduleCatIso_fin_fun_of_free_finite {R : Type*} [CommRing R] [Nontrivial R]
    {M : ModuleCat R} [Module.Free R M] [Module.Finite R M]
    {b : ℕ} (hb : Module.finrank R M = b) :
    Nonempty (M ≅ ModuleCat.of R (Fin b → R)) := by
  obtain ⟨e⟩ := linearEquiv_fin_fun_of_free_finite (R := R) (M := M) hb
  exact ⟨e.toModuleIso⟩

/-- A free `R`-module of rank `0` over a nontrivial commutative ring `R` is a subsingleton (hence
zero in `ModuleCat R`). -/
theorem isZero_of_free_finite_finrank_zero {R : Type*} [CommRing R] [Nontrivial R]
    (M : ModuleCat R) [Module.Free R M] [Module.Finite R M]
    (h0 : Module.finrank R M = 0) : IsZero M := by
  obtain ⟨e⟩ := linearEquiv_fin_fun_of_free_finite (R := R) (M := M) h0
  rw [ModuleCat.isZero_iff_subsingleton]
  exact e.toEquiv.subsingleton

end PIDAlgebra

/-! ### 2. PID Topological Homology Helpers -/

section PIDTopologicalHelpers

universe u

/-- For disjoint closed subsets `A, B ⊆ X` with finitely generated free homology over `R`,
`H_n(A ∪ B; R)` is finitely generated and free of rank `finrank R H_n(A) + finrank R H_n(B)`. -/
theorem subspaceHomology_union_pid
    (R : Type u) [CommRing R] [Nontrivial R] {X : TopCat.{u}} {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (n : ℕ)
    [Module.Free R (subspaceHomology R A n)] [Module.Finite R (subspaceHomology R A n)]
    [Module.Free R (subspaceHomology R B n)] [Module.Finite R (subspaceHomology R B n)] :
    Module.Free R (subspaceHomology R (A ∪ B) n) ∧
      Module.Finite R (subspaceHomology R (A ∪ B) n) ∧
      Module.finrank R (subspaceHomology R (A ∪ B) n) =
        Module.finrank R (subspaceHomology R A n) + Module.finrank R (subspaceHomology R B n) := by
  let iso := subspaceHomologyUnionIsoBiprod R hA hB hAB n ≪≫ ModuleCat.biprodIsoProd _ _
  let e : subspaceHomology R (A ∪ B) n ≃ₗ[R]
      subspaceHomology R A n × subspaceHomology R B n := iso.toLinearEquiv
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, Module.finrank_prod]

/-- Transfer freeness, finite generation, `finrank` in degrees `0, 1`, and higher vanishing along
a homotopy equivalence `A ≃_h Y` over any nontrivial commutative ring `R`. -/
theorem subspaceHomology_of_homotopyEquiv_pid {R : Type u} [CommRing R]
    {Z : TopCat.{u}} {A : Set Z} {Y : Type u} [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv A Y) {b₀ b₁ : ℕ}
    (hY0fr : Module.Free R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of Y)))
    (hY0f : Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of Y)))
    (hY0 : Module.finrank R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.of Y)) = b₀)
    (hY1fr : Module.Free R (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.of Y)))
    (hY1f : Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.of Y)))
    (hY1 : Module.finrank R (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.of Y)) = b₁)
    (hYge2 : ∀ k ≥ 2, IsZero (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).obj (TopCat.of Y))) :
    Module.Free R (subspaceHomology R A 0) ∧
      Module.Finite R (subspaceHomology R A 0) ∧
      Module.finrank R (subspaceHomology R A 0) = b₀ ∧
      Module.Free R (subspaceHomology R A 1) ∧
      Module.Finite R (subspaceHomology R A 1) ∧
      Module.finrank R (subspaceHomology R A 1) = b₁ ∧
      (∀ k ≥ 2, IsZero (subspaceHomology R A k)) := by
  let iso0 := e.singularHomologyIso (ModuleCat.of R R) 0
  let iso1 := e.singularHomologyIso (ModuleCat.of R R) 1
  refine ⟨Module.Free.of_equiv iso0.symm.toLinearEquiv,
    Module.Finite.equiv iso0.symm.toLinearEquiv, ?_,
    Module.Free.of_equiv iso1.symm.toLinearEquiv,
    Module.Finite.equiv iso1.symm.toLinearEquiv, ?_, ?_⟩
  · rw [iso0.toLinearEquiv.finrank_eq, hY0]
  · rw [iso1.toLinearEquiv.finrank_eq, hY1]
  · intro k hk
    exact (hYge2 k hk).of_iso (e.singularHomologyIso (ModuleCat.of R R) k)

/-- Any contractible subspace `A ⊆ X` over a nontrivial commutative ring `R` has `H_0(A; R)` free
of rank `1`, vanishing homology in degrees `k ≥ 1`, and `ι₁^* = 0`. -/
theorem subspaceHomology_of_contractible_pid
    (R : Type u) [CommRing R] [Nontrivial R] {X : TopCat.{u}} (A : Set X)
    [ContractibleSpace A] :
    Module.Free R (subspaceHomology R A 0) ∧
      Module.Finite R (subspaceHomology R A 0) ∧
      Module.finrank R (subspaceHomology R A 0) = 1 ∧
      (∀ k ≥ 1, IsZero (subspaceHomology R A k)) ∧
      subspaceInclusionHomologyMap R A 1 = 0 := by
  let pt := TopCat.of (↥A)
  have hFree : Module.Free R (subspaceHomology R A 0) :=
    ModuleCat.free_singularHomology_of_contractibleSpace (ModuleCat.of R R) pt 0
  have hFin : Module.Finite R (subspaceHomology R A 0) :=
    ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of R R) pt 0
  have hRank : Module.finrank R (subspaceHomology R A 0) = 1 := by
    rw [ModuleCat.finrank_singularHomology_of_contractibleSpace]
    simp [Module.finrank_self]
  have hZ : ∀ k ≥ 1, IsZero (subspaceHomology R A k) := fun k hk ↦
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of R R) pt
      (by omega)
  have hMap : subspaceInclusionHomologyMap R A 1 = 0 := (hZ 1 le_rfl).eq_of_src _ _
  exact ⟨hFree, hFin, hRank, hZ, hMap⟩

/-- Any subspace `A ⊆ X` homeomorphic to `S¹` over a nontrivial commutative ring `R` has `H₀` and
`H₁` free of rank `1` and `H_k = 0` for `k ≥ 2`. -/
theorem subspaceHomology_of_homeomorph_sphere_pid {X : TopCat.{0}} (A : Set X)
    (e : A ≃ₜ TopCat.sphere.{0} 1) (R : Type) [CommRing R] [Nontrivial R] :
    Module.Free R (subspaceHomology R A 0) ∧
      Module.Finite R (subspaceHomology R A 0) ∧
      Module.finrank R (subspaceHomology R A 0) = 1 ∧
      Module.Free R (subspaceHomology R A 1) ∧
      Module.Finite R (subspaceHomology R A 1) ∧
      Module.finrank R (subspaceHomology R A 1) = 1 ∧
      (∀ k ≥ 2, IsZero (subspaceHomology R A k)) := by
  let _ : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.sphere.{0} 1)) :=
    ModuleCat.free_singularHomology_sphere (ModuleCat.of R R) 1 0
  let _ : Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj
      (ModuleCat.of R R)).obj (TopCat.sphere.{0} 1)) :=
    ModuleCat.finite_singularHomology_sphere (ModuleCat.of R R) 1 0
  let _ : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.sphere.{0} 1)) :=
    ModuleCat.free_singularHomology_sphere (ModuleCat.of R R) 1 1
  let _ : Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
      (ModuleCat.of R R)).obj (TopCat.sphere.{0} 1)) :=
    ModuleCat.finite_singularHomology_sphere (ModuleCat.of R R) 1 1
  exact subspaceHomology_of_homotopyEquiv_pid e.toHomotopyEquiv inferInstance inferInstance
    (finrank_singularHomology_circle_zero R) inferInstance inferInstance
    (finrank_singularHomology_circle_one R)
    (fun k hk ↦ by
      have : Module.finrank R (((singularHomologyFunctor (ModuleCat.{0} R) k).obj
          (ModuleCat.of R R)).obj (TopCat.sphere.{0} 1)) = 0 :=
        finrank_singularHomology_circle_of_ge_two R hk
      have _ : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) k).obj
          (ModuleCat.of R R)).obj (TopCat.sphere.{0} 1)) :=
        ModuleCat.free_singularHomology_sphere (ModuleCat.of R R) 1 k
      have _ : Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) k).obj
          (ModuleCat.of R R)).obj (TopCat.sphere.{0} 1)) :=
        ModuleCat.finite_singularHomology_sphere (ModuleCat.of R R) 1 k
      exact isZero_of_free_finite_finrank_zero _ this)

private theorem pair_degree_zero_exact_props_pid
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {X : TopCat.{u}} [PathConnectedSpace X]
    {A : Set X} (hA : A.Nonempty)
    [Module.Free R (subspaceHomology R A 0)] [Module.Finite R (subspaceHomology R A 0)] :
    IsZero ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{u} R)
      (ModuleCat.of R R) 0) ∧
      Function.Surjective (subspaceInclusionHomologyMap R A 0).hom ∧
      1 ≤ Module.finrank R (subspaceHomology R A 0) := by
  let P : TopPair.{u} := TopPair.ofSubset A
  let M : ModuleCat.{u} R := ModuleCat.of R R
  let _ : Nonempty X := ⟨hA.some⟩
  have hXred : IsZero ((TauCeti.reducedSingularHomologyFunctor M 0).obj X) :=
    TauCeti.isZero_reducedSingularHomologyFunctor_zero M X
  have _ : Subsingleton ((TauCeti.reducedSingularHomologyFunctor M 0).obj X) :=
    ModuleCat.isZero_iff_subsingleton.mp hXred
  have _ : Module.Finite R ((TauCeti.reducedSingularHomologyFunctor M 0).obj X) :=
    Module.Finite.of_finite
  have hX0fin : Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj M).obj X) :=
    ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology M 0
  have hX0 :
      Module.finrank R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj M).obj X) = 1 := by
    rw [ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add,
      Module.finrank_zero_of_subsingleton, zero_add, Module.finrank_self]
    simp
  have hA_ne : Nonempty (TopCat.of A) := ⟨⟨hA.some, hA.some_mem⟩⟩
  let a₀ : TopCat.of A := ⟨hA.some, hA.some_mem⟩
  have hEpi₀ : Epi (subspaceInclusionHomologyMap R A 0) := by
    have hnat : TauCeti.singularHomology₀Section M a₀ ≫ subspaceInclusionHomologyMap R A 0 =
        TauCeti.singularHomology₀Section M hA.some :=
      TauCeti.singularHomology₀Section_naturality M
        (TopCat.ofHom (ContinuousMap.subtypeVal A)) a₀
    have hcomp :
        (X.singularHomology₀ε M ≫ TauCeti.singularHomology₀Section M a₀) ≫
            subspaceInclusionHomologyMap R A 0 =
          𝟙 _ := by
      rw [Category.assoc, hnat, TauCeti.singularHomology₀ε_singularHomology₀Section M hA.some]
    exact epi_of_epi_fac hcomp
  have hSurj₀ : Function.Surjective (subspaceInclusionHomologyMap R A 0).hom :=
    (ModuleCat.epi_iff_surjective _).mp hEpi₀
  have hπ0 : P.singularHomologyπ M 0 = 0 := by
    have hcomp : subspaceInclusionHomologyMap R A 0 ≫ P.singularHomologyπ M 0 = 0 :=
      P.homologyMap_comp_singularHomologyπ M 0
    exact (cancel_epi (subspaceInclusionHomologyMap R A 0)).1
      (hcomp.trans Limits.comp_zero.symm)
  have hRel0 : IsZero (P.singularHomology M 0) :=
    (Limits.IsZero.iff_id_eq_zero _).mpr
      ((cancel_epi (P.singularHomologyπ M 0)).1 (by rw [Category.comp_id, comp_zero, hπ0]))
  have hle : 1 ≤ Module.finrank R (subspaceHomology R A 0) := by
    have hr := (free_finite_range_ker_of_pid (subspaceInclusionHomologyMap R A 0).hom).2.2.2.2
    rw [LinearMap.range_eq_top.mpr hSurj₀, finrank_top, hX0] at hr
    omega
  exact ⟨hRel0, hSurj₀, hle⟩

/-- **Mayer–Vietoris degree-1 homology step over any PID `R`**: if `Y` is path-connected and
covered by open sets `U, V ⊆ Y` with `H_{≥1}(U ∩ V; R) = 0`, `H_{≥2}(U; R) = H_{≥2}(V; R) = 0`,
and finitely generated free lower homology, then `H₀(Y; R)` is free of rank `1`, `H₁(Y; R)` is
free of rank `b₁U + b₁V + b₀UV + 1 - (b₀U + b₀V)`, and `H_k(Y; R) = 0` for `k ≥ 2`. -/
theorem singularHomology_mayerVietoris_rank_step_pid
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {Y : TopCat.{u}} [PathConnectedSpace Y]
    {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {b₀UV b₀U b₀V b₁U b₁V : ℕ} (hle : b₀U + b₀V ≤ b₁U + b₁V + b₀UV + 1)
    (h0UVfr : Module.Free R (subspaceHomology R (U ∩ V) 0))
    (h0UVf : Module.Finite R (subspaceHomology R (U ∩ V) 0))
    (h0UV : Module.finrank R (subspaceHomology R (U ∩ V) 0) = b₀UV)
    (hZ_UV : ∀ k ≥ 1, IsZero (subspaceHomology R (U ∩ V) k))
    (h0Ufr : Module.Free R (subspaceHomology R U 0))
    (h0Uf : Module.Finite R (subspaceHomology R U 0))
    (h0U : Module.finrank R (subspaceHomology R U 0) = b₀U)
    (h1Ufr : Module.Free R (subspaceHomology R U 1))
    (h1Uf : Module.Finite R (subspaceHomology R U 1))
    (h1U : Module.finrank R (subspaceHomology R U 1) = b₁U)
    (hZ_U : ∀ k ≥ 2, IsZero (subspaceHomology R U k))
    (h0Vfr : Module.Free R (subspaceHomology R V 0))
    (h0Vf : Module.Finite R (subspaceHomology R V 0))
    (h0V : Module.finrank R (subspaceHomology R V 0) = b₀V)
    (h1Vfr : Module.Free R (subspaceHomology R V 1))
    (h1Vf : Module.Finite R (subspaceHomology R V 1))
    (h1V : Module.finrank R (subspaceHomology R V 1) = b₁V)
    (hZ_V : ∀ k ≥ 2, IsZero (subspaceHomology R V k)) :
    Module.Free R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj
      (ModuleCat.of R R)).obj Y) ∧
      Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R)).obj Y) ∧
      Module.finrank R (((singularHomologyFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R R)).obj Y) = 1 ∧
      Module.Free R (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj
        (ModuleCat.of R R)).obj Y) ∧
      Module.Finite R (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj
        (ModuleCat.of R R)).obj Y) ∧
      Module.finrank R (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj
        (ModuleCat.of R R)).obj Y) = b₁U + b₁V + b₀UV + 1 - (b₀U + b₀V) ∧
      (∀ k ≥ 2, IsZero (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
        (ModuleCat.of R R)).obj Y)) := by
  let M := ModuleCat.of R R
  let F := fun n : ℕ ↦ (singularHomologyFunctor (ModuleCat.{u} R) n).obj M
  have hZ_Y : ∀ k ≥ 2, IsZero ((F k).obj Y) := fun k hk ↦ by
    have hEx := TopCat.mayerVietoris_exact₃ M hU hV hUV k (k - 1) (by omega)
    have hL : IsZero ((TopCat.toSSet.obj (TopCat.of ↥U)).homology M k ⊞
        (TopCat.toSSet.obj (TopCat.of ↥V)).homology M k) := by
      rw [Limits.IsZero.iff_id_eq_zero]
      apply biprod.hom_ext
      · rw [Limits.zero_comp, Category.id_comp]
        exact (hZ_U k hk).eq_of_tgt _ _
      · rw [Limits.zero_comp, Category.id_comp]
        exact (hZ_V k hk).eq_of_tgt _ _
    exact isZero_of_shortComplex_exact_of_isZero hEx hL (hZ_UV (k - 1) (by omega))
  have hZ_red : IsZero ((TauCeti.reducedSingularHomologyFunctor M 0).obj Y) :=
    TauCeti.isZero_reducedSingularHomologyFunctor_zero M Y
  have _ : Subsingleton ((TauCeti.reducedSingularHomologyFunctor M 0).obj Y) :=
    ModuleCat.isZero_iff_subsingleton.mp hZ_red
  have _ : Module.Free R ((TauCeti.reducedSingularHomologyFunctor M 0).obj Y) := inferInstance
  have _ : Module.Finite R ((TauCeti.reducedSingularHomologyFunctor M 0).obj Y) :=
    Module.Finite.of_finite
  have hY0fr : Module.Free R ((F 0).obj Y) :=
    ModuleCat.free_singularHomology_of_free_reducedSingularHomology M 0
  have hY0f : Module.Finite R ((F 0).obj Y) :=
    ModuleCat.finite_singularHomology_of_finite_reducedSingularHomology M 0
  have hY0 : Module.finrank R ((F 0).obj Y) = 1 := by
    rw [ModuleCat.finrank_singularHomology_eq_finrank_reducedSingularHomology_add,
      Module.finrank_zero_of_subsingleton, zero_add, Module.finrank_self]
    simp
  let _ := h0UVfr; let _ := h0UVf
  let _ := h0Ufr; let _ := h0Uf
  let _ := h1Ufr; let _ := h1Uf
  let _ := h0Vfr; let _ := h0Vf
  let _ := h1Vfr; let _ := h1Vf
  let H1U : ModuleCat.{u} R := subspaceHomology R U 1
  let H1V : ModuleCat.{u} R := subspaceHomology R V 1
  let H0U : ModuleCat.{u} R := subspaceHomology R U 0
  let H0V : ModuleCat.{u} R := subspaceHomology R V 0
  let H0UV : ModuleCat.{u} R := subspaceHomology R (U ∩ V) 0
  let e1 : ↥(H1U ⊞ H1V) ≃ₗ[R] H1U × H1V := (ModuleCat.biprodIsoProd H1U H1V).toLinearEquiv
  let e0 : ↥(H0U ⊞ H0V) ≃ₗ[R] H0U × H0V := (ModuleCat.biprodIsoProd H0U H0V).toLinearEquiv
  have h1UVfr : Module.Free R ↥(H1U ⊞ H1V) := Module.Free.of_equiv e1.symm
  have h1UVf : Module.Finite R ↥(H1U ⊞ H1V) := Module.Finite.equiv e1.symm
  have h1UVrk : Module.finrank R ↥(H1U ⊞ H1V) = b₁U + b₁V := by
    rw [e1.finrank_eq, Module.finrank_prod, h1U, h1V]
  have h0UVsumfr : Module.Free R ↥(H0U ⊞ H0V) := Module.Free.of_equiv e0.symm
  have h0UVsumf : Module.Finite R ↥(H0U ⊞ H0V) := Module.Finite.equiv e0.symm
  let _ := h0UVsumfr
  let _ := h0UVsumf
  have h0UVsumrk : Module.finrank R ↥(H0U ⊞ H0V) = b₀U + b₀V := by
    rw [e0.finrank_eq, Module.finrank_prod, h0U, h0V]
  have hEx2 := TopCat.mayerVietoris_exact₂ M hU hV hUV 1
  have hEx3 := TopCat.mayerVietoris_exact₃ M hU hV hUV 1 0 rfl
  have hEx1 := TopCat.mayerVietoris_exact₁ M hU hV hUV 1 0 rfl
  have hEx2_0 := TopCat.mayerVietoris_exact₂ M hU hV hUV 0
  have hEpi0 : Epi (SSet.mayerVietorisFromBiprod M
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 0) :=
    TopCat.epi_mayerVietorisFromBiprod_zero M hUV
  let j1 : H1U ⊞ H1V ⟶ (F 1).obj Y := SSet.mayerVietorisFromBiprod M
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 1
  let δ : (F 1).obj Y ⟶ H0UV := TopCat.mayerVietorisδ M hU hV hUV 1 0 rfl
  let i0 : H0UV ⟶ H0U ⊞ H0V := SSet.mayerVietorisToBiprod M
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := V)))))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := U)))))
      0
  let j0 : H0U ⊞ H0V ⟶ (F 0).obj Y := SSet.mayerVietorisFromBiprod M
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U)))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))) 0
  have hj1_inj : Function.Injective j1.hom :=
    injective_of_shortComplex_exact_of_isZero hEx2 (hZ_UV 1 le_rfl)
  have hj0_surj : Function.Surjective j0.hom :=
    (ModuleCat.epi_iff_surjective j0).mp hEpi0
  have hEx3_fun : Function.Exact j1.hom δ.hom := function_exact_of_shortComplex_exact hEx3
  have hEx1_fun : Function.Exact δ.hom i0.hom := function_exact_of_shortComplex_exact hEx1
  have hEx2_0_fun : Function.Exact i0.hom j0.hom := function_exact_of_shortComplex_exact hEx2_0
  rcases free_finite_range_ker_of_pid j0.hom with ⟨_, _, hK0fr, hK0f, hK0rk⟩
  rw [LinearMap.range_eq_top.mpr hj0_surj, finrank_top, hY0, h0UVsumrk] at hK0rk
  have hker_eq0 : LinearMap.ker j0.hom = LinearMap.range i0.hom :=
    hEx2_0_fun.linearMap_ker_eq
  rcases free_finite_range_ker_of_pid i0.hom with ⟨hR0fr, hR0f, hKδfr, hKδf, hR0rk⟩
  have hrkR0 : Module.finrank R (LinearMap.range i0.hom) =
      Module.finrank R (LinearMap.ker j0.hom) := by rw [hker_eq0]
  rw [h0UV] at hR0rk
  rcases free_finite_submodule_of_pid (LinearMap.range δ.hom) with ⟨hImgδfr, hImgδf⟩
  have hImgδ_eq : LinearMap.range δ.hom = LinearMap.ker i0.hom :=
    hEx1_fun.linearMap_ker_eq.symm
  have hrkImgδ :
      Module.finrank R (LinearMap.range δ.hom) + Module.finrank R (LinearMap.range i0.hom) =
        b₀UV := by
    rw [hImgδ_eq, add_comm]
    exact hR0rk
  have h1 := free_finite_finrank_of_shortExact hj1_inj
    (show Function.Exact j1.hom δ.hom.rangeRestrict from fun x ↦ by
      rw [Subtype.ext_iff]
      exact hEx3_fun x)
    δ.hom.surjective_rangeRestrict
  rcases h1 with ⟨hY1fr, hY1f, hY1rk⟩
  have h01 : 1 ≤ b₀U + b₀V := by omega
  rw [h1UVrk] at hY1rk
  have hY1eq : Module.finrank R ((F 1).obj Y) = b₁U + b₁V + b₀UV + 1 - (b₀U + b₀V) := by
    omega
  exact ⟨hY0fr, hY0f, hY0, hY1fr, hY1f, hY1eq, hZ_Y⟩

end PIDTopologicalHelpers

/-! ### 3. Circle $(S^1, \Omega_0)$ Integral and PID Homology (Eqs. 12–14) -/

section CircleIntegral

/-- Exact-sequence diagram chase for $(S^1, \Omega_0)$ over any PID `R`: if
$0 \to H_1(S^1; R) \xrightarrow{j^*} H_1(S^1, \Omega_0; R) \xrightarrow{\partial^*}
H_0(\Omega_0; R) \xrightarrow{\iota^*} H_0(S^1; R) \to 0$ is exact with $H_1(S^1; R) \cong R$,
$H_0(S^1; R) \cong R$, and $H_0(\Omega_0; R)$ free of finite rank $n \ge 1$, then
$H_1(S^1, \Omega_0; R)$ is free of finite rank $n$ and hence isomorphic to `Fin n → R`. -/
theorem circle_relativeHomology_iso_of_exact_pid
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {H₁S1 H₁Rel H₀Ω H₀S1 : Type*}
    [AddCommGroup H₁S1] [Module R H₁S1] [Module.Free R H₁S1] [Module.Finite R H₁S1]
    [AddCommGroup H₁Rel] [Module R H₁Rel]
    [AddCommGroup H₀Ω] [Module R H₀Ω] [Module.Free R H₀Ω] [Module.Finite R H₀Ω]
    [AddCommGroup H₀S1] [Module R H₀S1] [Module.Free R H₀S1] [Module.Finite R H₀S1]
    (jStar : H₁S1 →ₗ[R] H₁Rel) (dStar : H₁Rel →ₗ[R] H₀Ω) (iStar : H₀Ω →ₗ[R] H₀S1)
    (hj : Function.Injective jStar) (hExact1 : Function.Exact jStar dStar)
    (hExact0 : Function.Exact dStar iStar) (hi : Function.Surjective iStar)
    (hH₁S1 : Module.finrank R H₁S1 = 1) (hH₀S1 : Module.finrank R H₀S1 = 1)
    {n : ℕ} (hn : 1 ≤ n) (hH₀Ω : Module.finrank R H₀Ω = n) :
    Module.Free R H₁Rel ∧ Module.Finite R H₁Rel ∧ Module.finrank R H₁Rel = n ∧
      Nonempty (H₁Rel ≃ₗ[R] (Fin n → R)) := by
  rcases free_finite_range_ker_of_pid iStar with ⟨_, _, hKfr, hKf, hKrk⟩
  rw [LinearMap.range_eq_top.mpr hi, finrank_top, hH₀S1, hH₀Ω] at hKrk
  have hImg_eq : LinearMap.range dStar = LinearMap.ker iStar := hExact0.linearMap_ker_eq.symm
  let _ : Module.Free R (LinearMap.range dStar) := hImg_eq ▸ hKfr
  let _ : Module.Finite R (LinearMap.range dStar) := hImg_eq ▸ hKf
  have h1 := free_finite_finrank_of_shortExact hj
    (show Function.Exact jStar dStar.rangeRestrict from fun x ↦ by
      rw [Subtype.ext_iff]
      exact hExact1 x)
    dStar.surjective_rangeRestrict
  rcases h1 with ⟨hRelFr, hRelFin, hRelRk⟩
  have hrk_d : Module.finrank R (LinearMap.range dStar) = n - 1 := by
    have h := hKrk
    rw [← hImg_eq] at h
    omega
  rw [hH₁S1, hrk_d] at hRelRk
  have hRelN : Module.finrank R H₁Rel = n := by omega
  obtain ⟨e⟩ := linearEquiv_fin_fun_of_free_finite (R := R) (M := H₁Rel) hRelN
  exact ⟨hRelFr, hRelFin, hRelN, ⟨e⟩⟩

/-- **Relative homology of $(S^1, \Omega_0)$ over any PID `R`** (Equation (14)): for any nonempty
subspace $\Omega_0 \subseteq S^1$ with $H_0(\Omega_0; R)$ free of rank $n$ and
$H_k(\Omega_0; R) = 0$ for $k \ge 1$, we have $1 \le n$, $H_1(S^1, \Omega_0; R) \cong R^n$, and
$H_i(S^1, \Omega_0; R) = 0$ for all $i \neq 1$. -/
theorem circle_relativeHomology_pid_of_homological
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (Ω₀ : Set (TopCat.sphere.{0} 1)) (hΩ_ne : Ω₀.Nonempty) {n : ℕ}
    (hH₀fr : Module.Free R (subspaceHomology R Ω₀ 0))
    (hH₀fin : Module.Finite R (subspaceHomology R Ω₀ 0))
    (hH₀ : Module.finrank R (subspaceHomology R Ω₀ 0) = n)
    (hHpos : ∀ k ≥ 1, IsZero (subspaceHomology R Ω₀ k)) :
    1 ≤ n ∧
      Module.Free R ((TopPair.ofSubset Ω₀).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ∧
      Module.Finite R ((TopPair.ofSubset Ω₀).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ∧
      Nonempty (((TopPair.ofSubset Ω₀).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ≃ₗ[R] (Fin n → R)) ∧
      (∀ i ≠ 1, IsZero ((TopPair.ofSubset Ω₀).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) i)) := by
  let P : TopPair.{0} := TopPair.ofSubset Ω₀
  let M : ModuleCat.{0} R := ModuleCat.of R R
  have : PathConnectedSpace (TopCat.sphere.{0} 1) := pathConnectedSpace_circle
  rcases pair_degree_zero_exact_props_pid R hΩ_ne with ⟨hRel0, hi₀, hn⟩
  rw [hH₀] at hn
  let _ : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj
      (TopCat.sphere.{0} 1)) :=
    ModuleCat.free_singularHomology_sphere M 1 1
  let _ : Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj
      (TopCat.sphere.{0} 1)) :=
    ModuleCat.finite_singularHomology_sphere M 1 1
  let _ : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj M).obj
      (TopCat.sphere.{0} 1)) :=
    ModuleCat.free_singularHomology_sphere M 1 0
  let _ : Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) 0).obj M).obj
      (TopCat.sphere.{0} 1)) :=
    ModuleCat.finite_singularHomology_sphere M 1 0
  let jStar : ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj
      (TopCat.sphere.{0} 1) ⟶ P.singularHomology M 1 := P.singularHomologyπ M 1
  let dStar : P.singularHomology M 1 ⟶ subspaceHomology R Ω₀ 0 := P.singularHomologyδ M 1 0
  let iStar : subspaceHomology R Ω₀ 0 ⟶
      ((singularHomologyFunctor (ModuleCat.{0} R) 0).obj M).obj (TopCat.sphere.{0} 1) :=
    subspaceInclusionHomologyMap R Ω₀ 0
  have hExS1 : (ShortComplex.mk (subspaceInclusionHomologyMap R Ω₀ 1) jStar
      (P.homologyMap_comp_singularHomologyπ M 1)).Exact := P.singularHomology_exact_space M 1
  have hExRel1 : (ShortComplex.mk jStar dStar
      (P.singularHomologyπ_comp_singularHomologyδ M 1 0)).Exact :=
    P.singularHomology_exact_relative M 1 0
  have hExSub0 : (ShortComplex.mk dStar iStar
      (P.singularHomologyδ_comp M 1 0)).Exact := P.singularHomology_exact_subspace M 1 0
  have hj : Function.Injective jStar.hom :=
    injective_of_shortComplex_exact_of_isZero hExS1 (hHpos 1 le_rfl)
  rcases circle_relativeHomology_iso_of_exact_pid jStar.hom dStar.hom iStar.hom hj
      (function_exact_of_shortComplex_exact hExRel1)
      (function_exact_of_shortComplex_exact hExSub0) hi₀
      (finrank_singularHomology_circle_one R) (finrank_singularHomology_circle_zero R) hn hH₀ with
    ⟨h1Fr, h1Fin, _, h1Iso⟩
  refine ⟨hn, h1Fr, h1Fin, h1Iso, fun i hi ↦ ?_⟩
  rcases i with _ | _ | k
  · exact hRel0
  · exact absurd rfl hi
  · refine isZero_of_shortComplex_exact_of_isZero
      (P.singularHomology_exact_relative M (k + 2) (k + 1)) ?_ (hHpos (k + 1) (by omega))
    have hrk : Module.finrank R (((singularHomologyFunctor (ModuleCat.{0} R) (k + 2)).obj M).obj
        (TopCat.sphere.{0} 1)) = 0 := finrank_singularHomology_circle_of_ge_two R (by omega)
    have _ : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) (k + 2)).obj M).obj
        (TopCat.sphere.{0} 1)) :=
      ModuleCat.free_singularHomology_sphere M 1 (k + 2)
    have _ : Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) (k + 2)).obj M).obj
        (TopCat.sphere.{0} 1)) :=
      ModuleCat.finite_singularHomology_sphere M 1 (k + 2)
    exact isZero_of_free_finite_finrank_zero
      (((singularHomologyFunctor (ModuleCat.{0} R) (k + 2)).obj M).obj (TopCat.sphere.{0} 1)) hrk

/-- **Integral relative homology of $(S^1, \Omega_0)$** (Equation (14) over $\mathbb{Z}$): for
any nonempty subspace $\Omega_0 \subseteq S^1$ with $H_0(\Omega_0; \mathbb{Z}) \cong \mathbb{Z}^n$
and $H_k(\Omega_0; \mathbb{Z}) = 0$ for $k \ge 1$, we have $1 \le n$,
$H_1(S^1, \Omega_0; \mathbb{Z}) \cong \mathbb{Z}^n$, and $H_i(S^1, \Omega_0; \mathbb{Z}) = 0$ for
$i \neq 1$. -/
theorem circle_relativeHomology_int_of_homological
    (Ω₀ : Set (TopCat.sphere.{0} 1)) (hΩ_ne : Ω₀.Nonempty) {n : ℕ}
    (hH₀fr : Module.Free ℤ (subspaceHomology ℤ Ω₀ 0))
    (hH₀fin : Module.Finite ℤ (subspaceHomology ℤ Ω₀ 0))
    (hH₀ : Module.finrank ℤ (subspaceHomology ℤ Ω₀ 0) = n)
    (hHpos : ∀ k ≥ 1, IsZero (subspaceHomology ℤ Ω₀ k)) :
    1 ≤ n ∧
      Nonempty (((TopPair.ofSubset Ω₀).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin n → ℤ)) ∧
      (∀ i ≠ 1, IsZero ((TopPair.ofSubset Ω₀).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) i)) := by
  rcases circle_relativeHomology_pid_of_homological ℤ Ω₀ hΩ_ne hH₀fr hH₀fin hH₀ hHpos with
    ⟨hn, _, _, hIso, hZ⟩
  exact ⟨hn, hIso, hZ⟩

end CircleIntegral

/-! ### 4. Torus $T^2$ Integral and PID Master Chase & Projection Splitting -/

section TorusIntegral

/-- **Master exact-sequence diagram chase for $(T^2, A)$ over any PID `R`**: assuming
$H_0(A; R)$ is free of rank $c \ge 1$, $H_1(A; R)$ is free of rank $b_1$, and the cokernel
$H_1(T^2; R) / \mathrm{im}(\iota_1^*)$ is torsion-free, exactness produces explicit `R`-module
isomorphisms $H_1(T^2, A; R) \cong R^{c + 1 - r_1}$ and $H_2(T^2, A; R) \cong R^{1 + (b_1 - r_1)}$
with $r_1 \le b_1$ and $r_1 \le 2$. -/
theorem torus_relativeHomology_iso_of_exact_pid
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {H₂T2 H₂Rel H₁A H₁T2 H₁Rel H₀A H₀T2 : Type*}
    [AddCommGroup H₂T2] [Module R H₂T2] [Module.Free R H₂T2] [Module.Finite R H₂T2]
    [AddCommGroup H₂Rel] [Module R H₂Rel]
    [AddCommGroup H₁A] [Module R H₁A] [Module.Free R H₁A] [Module.Finite R H₁A]
    [AddCommGroup H₁T2] [Module R H₁T2] [Module.Free R H₁T2] [Module.Finite R H₁T2]
    [AddCommGroup H₁Rel] [Module R H₁Rel]
    [AddCommGroup H₀A] [Module R H₀A] [Module.Free R H₀A] [Module.Finite R H₀A]
    [AddCommGroup H₀T2] [Module R H₀T2] [Module.Free R H₀T2] [Module.Finite R H₀T2]
    (j₂ : H₂T2 →ₗ[R] H₂Rel) (d₂ : H₂Rel →ₗ[R] H₁A) (i₁ : H₁A →ₗ[R] H₁T2)
    (j₁ : H₁T2 →ₗ[R] H₁Rel) (d₁ : H₁Rel →ₗ[R] H₀A) (i₀ : H₀A →ₗ[R] H₀T2)
    (hj₂ : Function.Injective j₂) (hEx₂Rel : Function.Exact j₂ d₂)
    (hEx₁A : Function.Exact d₂ i₁) (hEx₁T2 : Function.Exact i₁ j₁)
    (hEx₁Rel : Function.Exact j₁ d₁) (hEx₀A : Function.Exact d₁ i₀)
    (hi₀ : Function.Surjective i₀)
    (hH₂T2 : Module.finrank R H₂T2 = 1) (hH₁T2 : Module.finrank R H₁T2 = 2)
    (hH₀T2 : Module.finrank R H₀T2 = 1)
    {c b₁ r₁ : ℕ} (hc : 1 ≤ c) (hH₀A : Module.finrank R H₀A = c)
    (hH₁A : Module.finrank R H₁A = b₁) (hr₁ : Module.finrank R (LinearMap.range i₁) = r₁)
    (hCokerTF : Module.IsTorsionFree R (H₁T2 ⧸ LinearMap.range i₁)) :
    r₁ ≤ b₁ ∧ r₁ ≤ 2 ∧
      Module.Free R H₁Rel ∧ Module.Finite R H₁Rel ∧
      Module.finrank R H₁Rel = c + 1 - r₁ ∧
      Nonempty (H₁Rel ≃ₗ[R] (Fin (c + 1 - r₁) → R)) ∧
      Module.Free R H₂Rel ∧ Module.Finite R H₂Rel ∧
      Module.finrank R H₂Rel = 1 + (b₁ - r₁) ∧
      Nonempty (H₂Rel ≃ₗ[R] (Fin (1 + (b₁ - r₁)) → R)) := by
  have hr₁_le_2 : r₁ ≤ 2 := by
    rw [← hr₁, ← hH₁T2]
    exact Submodule.finrank_le (LinearMap.range i₁)
  rcases free_finite_range_ker_of_pid i₁ with ⟨_, _, hKi₁fr, hKi₁f, hKi₁rk⟩
  rw [hr₁, hH₁A] at hKi₁rk
  have hr₁_le_b₁ : r₁ ≤ b₁ := by omega
  have hImgd₂_eq : LinearMap.range d₂ = LinearMap.ker i₁ := hEx₁A.linearMap_ker_eq.symm
  let _ : Module.Free R (LinearMap.range d₂) := hImgd₂_eq ▸ hKi₁fr
  let _ : Module.Finite R (LinearMap.range d₂) := hImgd₂_eq ▸ hKi₁f
  have h2 := free_finite_finrank_of_shortExact hj₂
    (show Function.Exact j₂ d₂.rangeRestrict from fun x ↦ by
      rw [Subtype.ext_iff]
      exact hEx₂Rel x)
    d₂.surjective_rangeRestrict
  rcases h2 with ⟨h2Fr, h2Fin, h2Rk⟩
  have hrk_d₂ : Module.finrank R (LinearMap.range d₂) = b₁ - r₁ := by
    have h := hKi₁rk
    rw [← hImgd₂_eq] at h
    omega
  rw [hH₂T2, hrk_d₂] at h2Rk
  obtain ⟨e2⟩ := linearEquiv_fin_fun_of_free_finite (R := R) (M := H₂Rel) h2Rk
  rcases free_finite_range_ker_of_pid i₀ with ⟨_, _, hKi₀fr, hKi₀f, hKi₀rk⟩
  rw [LinearMap.range_eq_top.mpr hi₀, finrank_top, hH₀T2, hH₀A] at hKi₀rk
  have hImgd₁_eq : LinearMap.range d₁ = LinearMap.ker i₀ := hEx₀A.linearMap_ker_eq.symm
  let _ : Module.Free R (LinearMap.range d₁) := hImgd₁_eq ▸ hKi₀fr
  let _ : Module.Finite R (LinearMap.range d₁) := hImgd₁_eq ▸ hKi₀f
  let Q := H₁T2 ⧸ LinearMap.range i₁
  let _ : Module.Finite R Q := Module.Finite.quotient R (LinearMap.range i₁)
  let _ : Module.Free R Q := Module.free_of_finite_type_torsion_free'
  let qMap : H₁T2 →ₗ[R] Q := (LinearMap.range i₁).mkQ
  have hker_j₁ : LinearMap.range i₁ ≤ LinearMap.ker j₁ := by
    rw [hEx₁T2.linearMap_ker_eq]
  let jBar : Q →ₗ[R] H₁Rel := Submodule.liftQ (LinearMap.range i₁) j₁ hker_j₁
  have hjBar_inj : Function.Injective jBar := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ]
    rw [hEx₁T2.linearMap_ker_eq, Submodule.mkQ_map_self]
  have hExQ : Function.Exact jBar d₁.rangeRestrict := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := (hEx₁Rel y).mp (congrArg Subtype.val hy)
      exact ⟨qMap x, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
      exact Subtype.ext ((hEx₁Rel (j₁ x)).mpr ⟨x, rfl⟩)
  have h1 := free_finite_finrank_of_shortExact hjBar_inj hExQ d₁.surjective_rangeRestrict
  rcases h1 with ⟨h1Fr, h1Fin, h1Rk⟩
  have hQ_ses := free_finite_finrank_of_shortExact (LinearMap.range i₁).injective_subtype
    (LinearMap.exact_subtype_mkQ (LinearMap.range i₁)) (Submodule.mkQ_surjective _)
  have hQrk : Module.finrank R Q = 2 - r₁ := by
    have h := hQ_ses.2.2
    change Module.finrank R H₁T2 = Module.finrank R (LinearMap.range i₁) + Module.finrank R Q at h
    rw [hH₁T2, hr₁] at h
    omega
  have hrk_d₁ : Module.finrank R (LinearMap.range d₁) = c - 1 := by
    have h := hKi₀rk
    rw [← hImgd₁_eq] at h
    omega
  rw [hQrk, hrk_d₁] at h1Rk
  have h1Rk' : Module.finrank R H₁Rel = c + 1 - r₁ := by omega
  obtain ⟨e1⟩ := linearEquiv_fin_fun_of_free_finite (R := R) (M := H₁Rel) h1Rk'
  exact ⟨hr₁_le_b₁, hr₁_le_2, h1Fr, h1Fin, h1Rk', ⟨e1⟩, h2Fr, h2Fin, h2Rk, ⟨e2⟩⟩

/-- **Relative homology of $(T^2, A)$ over any PID `R`**: for nonempty `A ⊆ T^2` with `H₀(A; R)`
free of rank `c`, `H₁(A; R)` free of rank `b₁`, `H_k(A; R) = 0` for `k ≥ 2`, and torsion-free
cokernel `H₁(T^2; R) ⧸ im(ι₁^*)`, yields `H₁(T^2, A; R) ≅ R^{c + 1 - r₁}`,
`H₂(T^2, A; R) ≅ R^{1 + (b₁ - r₁)}`, and `H_i(T^2, A; R) = 0` for `i = 0` and `i ≥ 3`. -/
theorem torus_relativeHomology_pid_of_homological
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (A : Set torus2) (hA_ne : A.Nonempty) {c b₁ : ℕ}
    (hH₀fr : Module.Free R (subspaceHomology R A 0))
    (hH₀fin : Module.Finite R (subspaceHomology R A 0))
    (hH₀ : Module.finrank R (subspaceHomology R A 0) = c)
    (hH₁fr : Module.Free R (subspaceHomology R A 1))
    (hH₁fin : Module.Finite R (subspaceHomology R A 1))
    (hH₁ : Module.finrank R (subspaceHomology R A 1) = b₁)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology R A k))
    (hCokerTF : Module.IsTorsionFree R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
      (ModuleCat.of R R)).obj torus2 ⧸
        LinearMap.range (subspaceInclusionHomologyMap R A 1).hom)) :
    let r₁ := subspaceH₁ImageRank R A
    1 ≤ c ∧ r₁ ≤ b₁ ∧ r₁ ≤ 2 ∧
      Module.Free R ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ∧
      Module.Finite R ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ∧
      Nonempty (((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ≃ₗ[R] (Fin (c + 1 - r₁) → R)) ∧
      Module.Free R ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 2) ∧
      Module.Finite R ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 2) ∧
      Nonempty (((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 2) ≃ₗ[R] (Fin (1 + (b₁ - r₁)) → R)) ∧
      IsZero ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) i)) := by
  let P : TopPair.{0} := TopPair.ofSubset A
  let M : ModuleCat.{0} R := ModuleCat.of R R
  have : PathConnectedSpace torus2 := pathConnectedSpace_torus2
  rcases pair_degree_zero_exact_props_pid R hA_ne with ⟨hRel0, hi₀, hc⟩
  rw [hH₀] at hc
  let _ := ModuleCat.free_singularHomology_torus M (Fin 2) 2
  let _ := ModuleCat.finite_singularHomology_torus M (Fin 2) 2
  let _ := ModuleCat.free_singularHomology_torus M (Fin 2) 1
  let _ := ModuleCat.finite_singularHomology_torus M (Fin 2) 1
  let _ := ModuleCat.free_singularHomology_torus M (Fin 2) 0
  let _ := ModuleCat.finite_singularHomology_torus M (Fin 2) 0
  let j₂ : ((singularHomologyFunctor (ModuleCat.{0} R) 2).obj M).obj torus2 ⟶
      P.singularHomology M 2 := P.singularHomologyπ M 2
  let d₂ : P.singularHomology M 2 ⟶ subspaceHomology R A 1 := P.singularHomologyδ M 2 1
  let i₁ : subspaceHomology R A 1 ⟶
      ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj torus2 :=
    subspaceInclusionHomologyMap R A 1
  let j₁ : ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj M).obj torus2 ⟶
      P.singularHomology M 1 := P.singularHomologyπ M 1
  let d₁ : P.singularHomology M 1 ⟶ subspaceHomology R A 0 := P.singularHomologyδ M 1 0
  let i₀ : subspaceHomology R A 0 ⟶
      ((singularHomologyFunctor (ModuleCat.{0} R) 0).obj M).obj torus2 :=
    subspaceInclusionHomologyMap R A 0
  have hExS2 : (ShortComplex.mk (subspaceInclusionHomologyMap R A 2) j₂
      (P.homologyMap_comp_singularHomologyπ M 2)).Exact := P.singularHomology_exact_space M 2
  have hExRel2 : (ShortComplex.mk j₂ d₂
      (P.singularHomologyπ_comp_singularHomologyδ M 2 1)).Exact :=
    P.singularHomology_exact_relative M 2 1
  have hExSub1 : (ShortComplex.mk d₂ i₁ (P.singularHomologyδ_comp M 2 1)).Exact :=
    P.singularHomology_exact_subspace M 2 1
  have hExS1 : (ShortComplex.mk i₁ j₁
      (P.homologyMap_comp_singularHomologyπ M 1)).Exact := P.singularHomology_exact_space M 1
  have hExRel1 : (ShortComplex.mk j₁ d₁
      (P.singularHomologyπ_comp_singularHomologyδ M 1 0)).Exact :=
    P.singularHomology_exact_relative M 1 0
  have hExSub0 : (ShortComplex.mk d₁ i₀ (P.singularHomologyδ_comp M 1 0)).Exact :=
    P.singularHomology_exact_subspace M 1 0
  have hj₂ : Function.Injective j₂.hom :=
    injective_of_shortComplex_exact_of_isZero hExS2 (hHge2 2 le_rfl)
  rcases torus_relativeHomology_iso_of_exact_pid j₂.hom d₂.hom i₁.hom j₁.hom d₁.hom i₀.hom hj₂
      (function_exact_of_shortComplex_exact hExRel2)
      (function_exact_of_shortComplex_exact hExSub1)
      (function_exact_of_shortComplex_exact hExS1)
      (function_exact_of_shortComplex_exact hExRel1)
      (function_exact_of_shortComplex_exact hExSub0) hi₀
      (finrank_singularHomology_torus2_two R) (finrank_singularHomology_torus2_one R)
      (finrank_singularHomology_torus2_zero R) hc hH₀ hH₁ rfl hCokerTF with
    ⟨hr₁_le_b₁, hr₁_le_2, h1Fr, h1Fin, _, h1Iso, h2Fr, h2Fin, _, h2Iso⟩
  refine ⟨hc, hr₁_le_b₁, hr₁_le_2, h1Fr, h1Fin, h1Iso, h2Fr, h2Fin, h2Iso, hRel0, fun i hi ↦ ?_⟩
  refine isZero_of_shortComplex_exact_of_isZero
    (P.singularHomology_exact_relative M i (i - 1) (by omega)) ?_ (hHge2 (i - 1) (by omega))
  have _ : Module.Free R (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj torus2) :=
    ModuleCat.free_singularHomology_torus M (Fin 2) i
  have _ : Module.Finite R (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj torus2) :=
    ModuleCat.finite_singularHomology_torus M (Fin 2) i
  exact isZero_of_free_finite_finrank_zero
    (((singularHomologyFunctor (ModuleCat.{0} R) i).obj M).obj torus2)
    (finrank_singularHomology_torus2_of_ge_three R hi)

/-- **Integral relative homology of $(T^2, A)$**: specialization of
`torus_relativeHomology_pid_of_homological` to `R = ℤ`. -/
theorem torus_relativeHomology_int_of_homological
    (A : Set torus2) (hA_ne : A.Nonempty) {c b₁ : ℕ}
    (hH₀fr : Module.Free ℤ (subspaceHomology ℤ A 0))
    (hH₀fin : Module.Finite ℤ (subspaceHomology ℤ A 0))
    (hH₀ : Module.finrank ℤ (subspaceHomology ℤ A 0) = c)
    (hH₁fr : Module.Free ℤ (subspaceHomology ℤ A 1))
    (hH₁fin : Module.Finite ℤ (subspaceHomology ℤ A 1))
    (hH₁ : Module.finrank ℤ (subspaceHomology ℤ A 1) = b₁)
    (hHge2 : ∀ k ≥ 2, IsZero (subspaceHomology ℤ A k))
    (hCokerTF : @Module.IsTorsionFree ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj torus2 ⧸
          LinearMap.range (subspaceInclusionHomologyMap ℤ A 1).hom)
      _ _ (Submodule.Quotient.module _)) :
    let r₁ := subspaceH₁ImageRank ℤ A
    1 ≤ c ∧ r₁ ≤ b₁ ∧ r₁ ≤ 2 ∧
      Nonempty (((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 1) ≃ₗ[ℤ] (Fin (c + 1 - r₁) → ℤ)) ∧
      Nonempty (((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin (1 + (b₁ - r₁)) → ℤ)) ∧
      IsZero ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 0) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset A).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) i)) := by
  rcases torus_relativeHomology_pid_of_homological ℤ A hA_ne hH₀fr hH₀fin hH₀ hH₁fr hH₁fin hH₁
      hHge2 hCokerTF with
    ⟨hc, hb₁, h2, _, _, h1Iso, _, _, h2Iso, h0, hge3⟩
  exact ⟨hc, hb₁, h2, h1Iso, h2Iso, h0, hge3⟩

/-- **Coordinate projection isomorphism $H_1(T^2; R) \simeq_R H_1(S^1; R) \times H_1(S^1; R)$**:
over any PID `R`, the pair of coordinate projection maps `(pr₀_*, pr₁_*)` on `torus2 = S¹ × S¹`
is a linear equivalence. -/
noncomputable def torus2H1ProjIsoPid (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj torus2 ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
          (TopCat.sphere.{0} 1) ×
        ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj
          (TopCat.sphere.{0} 1) := by
  classical
  let M := ModuleCat.of R R
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj M
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  let H1T2 := F.obj torus2
  let pr0 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 0, continuous_apply 0⟩
  let pr1 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 1, continuous_apply 1⟩
  let pmap : H1T2 →ₗ[R] H1S1 × H1S1 := (F.map pr0).hom.prod (F.map pr1).hom
  let y₀ : TopCat.sphere.{0} 1 := ⟨⟨!₂[1, 0], by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖!₂[(1 : ℝ), 0]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))]⟩⟩
  let ein : TopCat.sphere.{0} 1 ⟶ torus2 :=
    TopCat.ofHom ⟨fun x ↦ ![x, y₀],
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]⟩
  let eout : TopCat.sphere.{0} 1 ⟶ torus2 :=
    TopCat.ofHom ⟨fun y ↦ ![y₀, y],
      continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]⟩
  have h0in : ein ≫ pr0 = 𝟙 (TopCat.sphere.{0} 1) := by ext x; rfl
  have h1out : eout ≫ pr1 = 𝟙 (TopCat.sphere.{0} 1) := by ext y; rfl
  let pt := TopCat.of PUnit
  let c1 : TopCat.sphere.{0} 1 ⟶ pt := TopCat.ofHom ⟨fun _ ↦ PUnit.unit, continuous_const⟩
  let c2 : pt ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun _ ↦ y₀, continuous_const⟩
  have hpt : IsZero (F.obj pt) :=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace M pt one_ne_zero
  have h1in : F.map ein ≫ F.map pr1 = 0 := by
    have hfac : ein ≫ pr1 = c1 ≫ c2 := by ext x; rfl
    rw [← F.map_comp, hfac, F.map_comp, hpt.eq_of_tgt (F.map c1) 0, Limits.zero_comp]
  have h0out : F.map eout ≫ F.map pr0 = 0 := by
    have hfac : eout ≫ pr0 = c1 ≫ c2 := by ext y; rfl
    rw [← F.map_comp, hfac, F.map_comp, hpt.eq_of_tgt (F.map c1) 0, Limits.zero_comp]
  have hsurj : Function.Surjective pmap := by
    rintro ⟨u, v⟩
    refine ⟨(F.map ein).hom u + (F.map eout).hom v, ?_⟩
    have hp0a : (F.map pr0).hom ((F.map ein).hom u) = u := by
      have h : F.map ein ≫ F.map pr0 = 𝟙 H1S1 := by rw [← F.map_comp, h0in, F.map_id]
      simpa [ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h
    have hp1a : (F.map pr1).hom ((F.map ein).hom u) = 0 := by
      simpa [ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h1in
    have hp0b : (F.map pr0).hom ((F.map eout).hom v) = 0 := by
      simpa [ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h0out
    have hp1b : (F.map pr1).hom ((F.map eout).hom v) = v := by
      have h : F.map eout ≫ F.map pr1 = 𝟙 H1S1 := by rw [← F.map_comp, h1out, F.map_id]
      simpa [ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h
    ext
    · change (F.map pr0).hom ((F.map ein).hom u + (F.map eout).hom v) = u
      rw [map_add, hp0a, hp0b, add_zero]
    · change (F.map pr1).hom ((F.map ein).hom u + (F.map eout).hom v) = v
      rw [map_add, hp1a, hp1b, zero_add]
  let _ := ModuleCat.free_singularHomology_torus M (Fin 2) 1
  let _ := ModuleCat.finite_singularHomology_torus M (Fin 2) 1
  let _ := ModuleCat.free_singularHomology_sphere M 1 1
  let _ := ModuleCat.finite_singularHomology_sphere M 1 1
  rcases free_finite_range_ker_of_pid pmap with ⟨_, _, hKfr, hKf, hKrk⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
    finrank_singularHomology_circle_one R, finrank_singularHomology_torus2_one R] at hKrk
  have hKer0 : Module.finrank R (LinearMap.ker pmap) = 0 := by omega
  have hKerSub : Subsingleton (LinearMap.ker pmap) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (isZero_of_free_finite_finrank_zero (ModuleCat.of R (LinearMap.ker pmap)) hKer0)
  have hinj : Function.Injective pmap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker pmap) 0)
  exact LinearEquiv.ofBijective pmap ⟨hinj, hsurj⟩

/-- Evaluation formula for `torus2H1ProjIsoPid R` on the two coordinate projections of
`torus2`. -/
theorem torus2H1ProjIsoPid_apply (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R]
    (x : ((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).obj torus2) :
    torus2H1ProjIsoPid R x =
      ((((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨fun f : torus2 ↦ f 0, continuous_apply 0⟩)).hom x,
       (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨fun f : torus2 ↦ f 1, continuous_apply 1⟩)).hom x) := by rfl

/-- When $\iota_1^* : H_1(A; R) \to H_1(T^2; R)$ is zero, its cokernel is torsion-free (free of
rank 2) and $r_1 = 0$. -/
theorem isTorsionFree_coker_of_inclusion_eq_zero (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (A : Set torus2) (hι₁ : subspaceInclusionHomologyMap R A 1 = 0) :
    subspaceH₁ImageRank R A = 0 ∧
      Module.IsTorsionFree R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R)).obj torus2 ⧸
          LinearMap.range (subspaceInclusionHomologyMap R A 1).hom) := by
  have hbot : LinearMap.range (subspaceInclusionHomologyMap R A 1).hom = ⊥ := by
    rw [hι₁]; simp
  refine ⟨?_, ?_⟩
  · change Module.finrank R (LinearMap.range (subspaceInclusionHomologyMap R A 1).hom) = 0
    rw [hbot, finrank_bot]
  let M := ModuleCat.of R R
  let _ := ModuleCat.free_singularHomology_torus M (Fin 2) 1
  let eqBot := Submodule.quotEquivOfEqBot _ hbot
  exact Function.Injective.moduleIsTorsionFree eqBot eqBot.injective (fun r x ↦ eqBot.map_smul r x)

/-- When $\iota_1^* : H_1(A; R) \to H_1(T^2; R)$ is surjective, its cokernel is zero (hence
torsion-free) and $r_1 = 2$. -/
theorem isTorsionFree_coker_of_inclusion_surjective (R : Type) [CommRing R] [IsDomain R]
    (A : Set torus2)
    (hsurj : Function.Surjective (subspaceInclusionHomologyMap R A 1).hom) :
    subspaceH₁ImageRank R A = 2 ∧
      Module.IsTorsionFree R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R)).obj torus2 ⧸
          LinearMap.range (subspaceInclusionHomologyMap R A 1).hom) := by
  have htop : LinearMap.range (subspaceInclusionHomologyMap R A 1).hom = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrk : subspaceH₁ImageRank R A = 2 := by
    change Module.finrank R (LinearMap.range (subspaceInclusionHomologyMap R A 1).hom) = 2
    rw [htop, finrank_top, finrank_singularHomology_torus2_one R]
  have _ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
      (ModuleCat.of R R)).obj torus2 ⧸
        LinearMap.range (subspaceInclusionHomologyMap R A 1).hom) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact ⟨hrk, inferInstance⟩

/-- When `torus2H1ProjIsoPid` maps `range ι₁^*` onto `⊤ × ⊥` (the inner-loop summand),
`r₁ = 1` and the cokernel `H₁(T²; R) ⧸ range ι₁^*` is torsion-free. -/
theorem isTorsionFree_coker_of_range_map_eq_fst (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (A : Set torus2)
    (hrng : (LinearMap.range (subspaceInclusionHomologyMap R A 1).hom).map
        (torus2H1ProjIsoPid R).toLinearMap =
      Submodule.prod ⊤ ⊥) :
    subspaceH₁ImageRank R A = 1 ∧
      Module.IsTorsionFree R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R)).obj torus2 ⧸
          LinearMap.range (subspaceInclusionHomologyMap R A 1).hom) := by
  let e := torus2H1ProjIsoPid R
  let rng := LinearMap.range (subspaceInclusionHomologyMap R A 1).hom
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  have hrng_iff : ∀ x, x ∈ rng ↔ (e x).2 = 0 := fun x ↦ by
    have hmem : x ∈ rng ↔ e x ∈ Submodule.prod (⊤ : Submodule R H1S1) (⊥ : Submodule R H1S1) := by
      rw [← hrng]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
    simpa [Submodule.mem_prod] using hmem
  have hrk : subspaceH₁ImageRank R A = 1 := by
    let φ : rng ≃ₗ[R] H1S1 :=
      { toFun := fun x ↦ (e x.1).1
        invFun := fun u ↦ ⟨e.symm (u, 0), (hrng_iff _).mpr (by simp)⟩
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by simp
        left_inv := fun (x : rng) ↦ Subtype.ext (by
          have hx2 : (e x.1).2 = 0 := (hrng_iff x.1).mp x.2
          apply e.injective
          ext <;> simp [hx2])
        right_inv := fun u ↦ by simp }
    have hr := φ.finrank_eq
    rw [finrank_singularHomology_circle_one R] at hr
    exact hr
  let p2 : F.obj torus2 →ₗ[R] H1S1 := LinearMap.snd R H1S1 H1S1 |>.comp e.toLinearMap
  have hp2_surj : Function.Surjective p2 :=
    Prod.snd_surjective.comp e.surjective
  have hker_eq : rng = LinearMap.ker p2 := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply, p2]
    exact hrng_iff x
  let qIso := (Submodule.quotEquivOfEq rng _ hker_eq).trans
    (LinearMap.quotKerEquivOfSurjective p2 hp2_surj)
  let _ := ModuleCat.free_singularHomology_sphere (ModuleCat.of R R) 1 1
  exact ⟨hrk, Function.Injective.moduleIsTorsionFree qIso qIso.injective
    (fun r x ↦ qIso.map_smul r x)⟩

/-- Symmetric outer-loop summand version of `isTorsionFree_coker_of_range_map_eq_fst`. -/
theorem isTorsionFree_coker_of_range_map_eq_snd (R : Type) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (A : Set torus2)
    (hrng : (LinearMap.range (subspaceInclusionHomologyMap R A 1).hom).map
        (torus2H1ProjIsoPid R).toLinearMap =
      Submodule.prod ⊥ ⊤) :
    subspaceH₁ImageRank R A = 1 ∧
      Module.IsTorsionFree R (((singularHomologyFunctor (ModuleCat.{0} R) 1).obj
        (ModuleCat.of R R)).obj torus2 ⧸
          LinearMap.range (subspaceInclusionHomologyMap R A 1).hom) := by
  let e := torus2H1ProjIsoPid R
  let rng := LinearMap.range (subspaceInclusionHomologyMap R A 1).hom
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj (ModuleCat.of R R)
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  have hrng_iff : ∀ x, x ∈ rng ↔ (e x).1 = 0 := fun x ↦ by
    have hmem : x ∈ rng ↔ e x ∈ Submodule.prod (⊥ : Submodule R H1S1) (⊤ : Submodule R H1S1) := by
      rw [← hrng]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ e.injective hyx ▸ hy⟩
    simpa [Submodule.mem_prod] using hmem
  have hrk : subspaceH₁ImageRank R A = 1 := by
    let φ : rng ≃ₗ[R] H1S1 :=
      { toFun := fun x ↦ (e x.1).2
        invFun := fun v ↦ ⟨e.symm (0, v), (hrng_iff _).mpr (by simp)⟩
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by simp
        left_inv := fun (x : rng) ↦ Subtype.ext (by
          have hx1 : (e x.1).1 = 0 := (hrng_iff x.1).mp x.2
          apply e.injective
          ext <;> simp [hx1])
        right_inv := fun v ↦ by simp }
    have hr := φ.finrank_eq
    rw [finrank_singularHomology_circle_one R] at hr
    exact hr
  let p1 : F.obj torus2 →ₗ[R] H1S1 := LinearMap.fst R H1S1 H1S1 |>.comp e.toLinearMap
  have hp1_surj : Function.Surjective p1 :=
    Prod.fst_surjective.comp e.surjective
  have hker_eq : rng = LinearMap.ker p1 := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.fst_apply, p1]
    exact hrng_iff x
  let qIso := (Submodule.quotEquivOfEq rng _ hker_eq).trans
    (LinearMap.quotKerEquivOfSurjective p1 hp1_surj)
  let _ := ModuleCat.free_singularHomology_sphere (ModuleCat.of R R) 1 1
  exact ⟨hrk, Function.Injective.moduleIsTorsionFree qIso qIso.injective
    (fun r x ↦ qIso.map_smul r x)⟩

end TorusIntegral

end Papers.arxiv_2404_19710
