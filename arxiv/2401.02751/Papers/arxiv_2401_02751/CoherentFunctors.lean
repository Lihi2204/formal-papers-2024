module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tony J. Puthenpurakal,
"A convenient category to study asymptotic primes and related questions",
arXiv:2401.02751 (v1), https://arxiv.org/abs/2401.02751.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Papers.arxiv_2401_02751.CategoryA

/-!
# Coherent Functors and Graded Functor Evaluation (Section 3, Part 1)

This module formalizes the first half of Section 3 of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`):

* `InCatA1.inLModF` and `InCatA.inLModF`: every `X ∈ 𝔄(ℛ)` lies in `^*Mod_f(ℛ)` (Theorem 1.4(1) /
  Theorem 6.1(1)).
* `homFGFunctor`, `IsRepresentableFunctor`, `IsCoherentFunctor` (Definition 3.1) and the Yoneda
  equivalence `homFGNatTransLinearEquiv` (Remark 3.2).
* `ApplyGradedFunctor` and `applyGradedFunctorGrade` (Paragraph 3.3 `\label{setup}`): induced
  `ℤ`-graded `R`-module structure on `⨁_{n ∈ ℤ} F(X_n)` for an `A`-linear functor `F` on `mod(A)`.
* `inGMod_applyGradedFunctor` (Paragraph 3.4 `\label{fg}`): if `X ∈ gmod(ℛ)` and `F` is coherent,
  then `F(X) ∈ gmod(ℛ)`.

Theorem 3.5 (`inCatA_applyGradedFunctor`) and coherent functor instances (`modIdealFGFunctor`,
`extFGFunctor`) are proved in `Papers.«arxiv-2401.02751».CoherentStability`.

## Source correspondence

* `main.tex`:
  * Definition 3.1 (lines 286–293): `homFGFunctor`, `IsRepresentableFunctor`, `IsCoherentFunctor`.
  * Remark 3.2 (lines 294–296): `homFGNatTransLinearEquiv`.
  * Paragraph 3.3 (`\label{setup}`, lines 298–299): `ApplyGradedFunctor`,
    `applyGradedFunctorGrade`.
  * Paragraph 3.4 (`\label{fg}`, lines 301–304): `inGMod_applyGradedFunctor`.
  * Theorem 1.4(1) / Theorem 6.1(1) (lines 162, 603, 616–622): `InCatA.inLModF`.
-/

public section

namespace Papers.arxiv_2401_02751

open CategoryTheory DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Degreewise finiteness and boundedness below (`InCatA.inLModF`) -/

section InLModF

/-- A graded linear map `f : X →ₗ[R] Y` induces an `A`-linear map `𝒳 n →ₗ[A] 𝒴 n` in each degree
`n : ℤ`. -/
def gradedPieceLinearMap {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f) (n : ℤ) : 𝒳 n →ₗ[A] 𝒴 n where
  toFun x := ⟨f x.1, (isGradedHom_iff 𝒳 𝒴 f).mp hf n x.1 x.2⟩
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_smul' a x := Subtype.ext (by
    change f (a • x.1) = a • f x.1
    rw [← algebraMap_smul R a x.1, map_smul, algebraMap_smul])

@[simp]
theorem coe_gradedPieceLinearMap_apply {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f) (n : ℤ) (x : 𝒳 n) :
    (gradedPieceLinearMap hf n x : Y) = f x.1 := by
  rfl

/-- A graded equivalence `e : X ≃ₗ[R] Y` restricts to an `A`-linear equivalence `𝒳 n ≃ₗ[A] 𝒴 n` in
each degree `n : ℤ`. -/
def gradedPieceLinearEquiv {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    {e : X ≃ₗ[R] Y} (he : IsGradedEquiv 𝒳 𝒴 e) (n : ℤ) : 𝒳 n ≃ₗ[A] 𝒴 n :=
  LinearEquiv.ofLinearMap
    (gradedPieceLinearMap he.toGradedHom n)
    (gradedPieceLinearMap he.symm.toGradedHom n)
    (LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y.1))
    (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.1))

/-- Surjectivity of a graded `R`-linear map restricts to surjectivity on each homogeneous piece. -/
theorem surjective_gradedPieceLinearMap {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f) (hsurj : Function.Surjective f) (n : ℤ) :
    Function.Surjective (gradedPieceLinearMap hf n) := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hsurj y
  refine ⟨DirectSum.decompose 𝒳 x n, Subtype.ext ?_⟩
  change f (DirectSum.decompose 𝒳 x n : X) = f x
  rw [← decompose_apply_of_isGradedHom hf x n, DirectSum.decompose_of_mem_same 𝒴 hy]

/-- Injectivity of a graded `R`-linear map restricts to injectivity on each homogeneous piece. -/
theorem injective_gradedPieceLinearMap {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y}
    {f : X →ₗ[R] Y} (hf : IsGradedHom 𝒳 𝒴 f) (hinj : Function.Injective f) (n : ℤ) :
    Function.Injective (gradedPieceLinearMap hf n) :=
  fun _ _ hxy ↦ Subtype.ext (hinj (congrArg Subtype.val hxy))

/-- Exactness of graded `R`-linear maps restricts to exactness on each homogeneous piece. -/
theorem exact_gradedPieceLinearMap {A R X Y Z : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    [AddCommGroup Z] [Module R Z] [Module A Z] [IsScalarTower A R Z]
    {𝒳 : ℤ → Submodule A X} {𝒴 : ℤ → Submodule A Y} {𝒵 : ℤ → Submodule A Z}
    [hX : IsGradedMod ℛ 𝒳] [hY : IsGradedMod ℛ 𝒴]
    {f : X →ₗ[R] Y} {g : Y →ₗ[R] Z}
    (hf : IsGradedHom 𝒳 𝒴 f) (hg : IsGradedHom 𝒴 𝒵 g)
    (hex : Function.Exact f g) (n : ℤ) :
    Function.Exact (gradedPieceLinearMap hf n) (gradedPieceLinearMap hg n) := by
  let _ := hX.decomposition
  let _ := hY.decomposition
  rintro ⟨y, hy⟩
  refine ⟨fun hgy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hgy' : g y = 0 := by
      have h1 := congrArg Subtype.val hgy
      rwa [coe_gradedPieceLinearMap_apply, ZeroMemClass.coe_zero] at h1
    obtain ⟨x, hfx⟩ := (hex y).mp hgy'
    refine ⟨DirectSum.decompose 𝒳 x n, Subtype.ext ?_⟩
    rw [coe_gradedPieceLinearMap_apply, ← decompose_apply_of_isGradedHom hf x n, hfx,
      DirectSum.decompose_of_mem_same 𝒴 hy]
  · apply Subtype.ext
    rw [coe_gradedPieceLinearMap_apply, ZeroMemClass.coe_zero]
    change g y = 0
    have hfx : f x.1 = y := by
      have h1 := congrArg Subtype.val hx
      rwa [coe_gradedPieceLinearMap_apply] at h1
    rw [← hfx]
    exact hex.apply_apply_eq_zero x.1

/-- Every object of `𝔄(ℛ)(1)` belongs to `^*Mod_f(ℛ)`. -/
theorem InCatA1.inLModF {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA1 ℛ 𝒳) : InLModF ℛ 𝒳 := by
  have hModX := hX.isGradedMod
  rcases inCatA1_iff.mp hX with
    ⟨_, S, hCR_S, hAlg_S, 𝒮, hGA_𝒮, hSG_𝒮, φ, _, hφ_gr,
      M, hACG_M, hMod_M, hModA_M, hST_M, ℳ,
      N, hACG_N, hMod_N, hModA_N, hST_N, 𝒩,
      hM, hN, ι, _, hι_gr, e, he⟩
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N := scalarTower_of_algHom φ
  have hModN_S : IsGradedMod 𝒮 𝒩 := hN.isGradedMod
  have hModN_R : IsGradedMod ℛ 𝒩 :=
    ⟨hModN_S.isInternal, ⟨fun m n r x hr hx ↦
      @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ N _ _ _ _ 𝒮 𝒩 hModN_S.graded_smul m n
        (φ r) x (hφ_gr m r hr) hx⟩⟩
  have hHom_range :
      let _ := hModN_R.decomposition
      IsHomogeneousSubmodule 𝒩 (LinearMap.range ι) :=
    let _ := hM.isGradedMod; IsHomogeneousSubmodule.range hι_gr
  have : IsGradedMod ℛ (quotientGrade 𝒩 (LinearMap.range ι)) :=
    isGradedMod_quotientGrade hHom_range
  have hNL := hN.inLModF
  refine inLModF_iff.mpr ⟨hModX, fun n ↦ ?_, ?_⟩
  · have hfn : Module.Finite A (𝒩 n) := hNL.finite_grade n
    have hq_surj : Function.Surjective
        (gradedPieceLinearMap (isGradedHom_mkQ 𝒩 (LinearMap.range ι)) n) :=
      surjective_gradedPieceLinearMap (ℛ := ℛ) (isGradedHom_mkQ 𝒩 (LinearMap.range ι))
        (Submodule.mkQ_surjective _) n
    have hfq : Module.Finite A (quotientGrade 𝒩 (LinearMap.range ι) n) :=
      Module.Finite.of_surjective _ hq_surj
    exact Module.Finite.equiv (gradedPieceLinearEquiv he n)
  · obtain ⟨n₀, hn₀⟩ := hNL.eventually_bot_neg
    refine ⟨n₀, fun n hn ↦ ?_⟩
    rw [eq_bot_iff]
    intro x hx
    have hq_bot : quotientGrade 𝒩 (LinearMap.range ι) n = ⊥ := by
      rw [eq_bot_iff]
      intro q hq
      rcases mem_quotientGrade.mp hq with ⟨v, hv, rfl⟩
      rw [hn₀ n hn, Submodule.mem_bot] at hv
      subst hv; simp
    have hx' : e.symm x ∈ quotientGrade 𝒩 (LinearMap.range ι) n :=
      (isGradedHom_iff _ _ _).mp he.symm.toGradedHom n x hx
    rw [hq_bot, Submodule.mem_bot] at hx'
    simpa using congrArg e hx'

/-- **Theorem 1.4(1) / Theorem 6.1(1)**: Every `X ∈ 𝔄(ℛ)` belongs to `^*Mod_f(ℛ)`. -/
theorem InCatA.inLModF {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳) : InLModF ℛ 𝒳 := by
  have hModX := hX.isGradedMod
  rcases inCatA2_iff.mp (inCatA_iff.mp hX) with
    ⟨_, Y, hACG_Y, hMod_Y, hModA_Y, hST_Y, 𝒴,
      D, hACG_D, hMod_D, hModA_D, hST_D, 𝒟,
      hY, hD, f, g, hf_gr, hg_gr, _, hg_surj, hfg_ex⟩
  have := hY.isGradedMod
  have := hD.isGradedMod
  have hYL := hY.inLModF
  have hDL := hD.inLModF
  refine inLModF_iff.mpr ⟨hModX, fun n ↦ ?_, ?_⟩
  · have hfnY : Module.Finite A (𝒴 n) := hYL.finite_grade n
    have hfnD : Module.Finite A (𝒟 n) := hDL.finite_grade n
    have hgn_surj := surjective_gradedPieceLinearMap (ℛ := ℛ) hg_gr hg_surj n
    have hfn_ex := exact_gradedPieceLinearMap (ℛ := ℛ) hf_gr hg_gr hfg_ex n
    let K_n := LinearMap.ker (gradedPieceLinearMap hg_gr n)
    have hker_eq : K_n = LinearMap.range (gradedPieceLinearMap hf_gr n) :=
      LinearMap.exact_iff.mp hfn_ex
    have hfg_ker : K_n.FG := by
      rw [show K_n = LinearMap.range (gradedPieceLinearMap hf_gr n) from hker_eq,
        LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map (gradedPieceLinearMap hf_gr n)
    have hquot_fin : Module.Finite A (𝒳 n ⧸ K_n) :=
      Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective _ hgn_surj).symm
    have hfg_map : ((⊤ : Submodule A (𝒳 n)).map K_n.mkQ).FG := by
      rw [Submodule.map_top, Submodule.range_mkQ]
      exact Module.Finite.fg_top
    have hfg_inf : ((⊤ : Submodule A (𝒳 n)) ⊓ LinearMap.ker K_n.mkQ).FG := by
      rw [top_inf_eq, Submodule.ker_mkQ]
      exact hfg_ker
    have : Module.Finite A (⊤ : Submodule A (𝒳 n)) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_of_fg_map_of_fg_inf_ker K_n.mkQ hfg_map hfg_inf)
    exact Module.Finite.of_surjective (Submodule.topEquiv (R := A) (M := 𝒳 n)).toLinearMap
      Submodule.topEquiv.surjective
  · obtain ⟨n₁, hn₁⟩ := hYL.eventually_bot_neg
    obtain ⟨n₂, hn₂⟩ := hDL.eventually_bot_neg
    refine ⟨min n₁ n₂, fun n hn ↦ ?_⟩
    rw [eq_bot_iff]
    intro x hx
    have hgx : g x ∈ 𝒟 n := (isGradedHom_iff 𝒳 𝒟 g).mp hg_gr n x hx
    rw [hn₂ n (lt_of_lt_of_le hn (min_le_right _ _)), Submodule.mem_bot] at hgx
    have hfn_ex := exact_gradedPieceLinearMap (ℛ := ℛ) hf_gr hg_gr hfg_ex n
    obtain ⟨y, hy⟩ := (hfn_ex ⟨x, hx⟩).mp (Subtype.ext hgx)
    have hy0 : y.1 = 0 := by
      have hbot : 𝒴 n = ⊥ := hn₁ n (lt_of_lt_of_le hn (min_le_left _ _))
      have hy_bot : y.1 ∈ (⊥ : Submodule A Y) := hbot ▸ y.2
      exact (Submodule.mem_bot A).mp hy_bot
    have hfx : f y.1 = x := by
      have h1 := congrArg Subtype.val hy
      rwa [coe_gradedPieceLinearMap_apply] at h1
    rw [hy0, map_zero] at hfx
    exact (Submodule.mem_bot A).mpr hfx.symm

end InLModF

/-! ### Morphism helpers on `FGModuleCat A` and Definition 3.1 / Remark 3.2 -/

section CoherentDefs

/-- Extract the underlying `A`-linear map from a morphism in `FGModuleCat A`. -/
abbrev fgHomToLinearMap {A : Type u} [CommRing A] {M N : FGModuleCat.{u} A} (f : M ⟶ N) :
    M →ₗ[A] N :=
  f.hom.hom

/-- Package an `A`-linear map between objects of `FGModuleCat A` as a morphism in
`FGModuleCat A`. -/
abbrev fgHomOfLinearMap {A : Type u} [CommRing A] {M N : FGModuleCat.{u} A} (f : M →ₗ[A] N) :
    M ⟶ N :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

@[simp] theorem fgHomToLinearMap_of {A : Type u} [CommRing A] {M N : FGModuleCat.{u} A}
    (f : M →ₗ[A] N) : fgHomToLinearMap (fgHomOfLinearMap f) = f := by rfl

@[simp] theorem fgHomToLinearMap_id {A : Type u} [CommRing A] (M : FGModuleCat.{u} A) :
    fgHomToLinearMap (𝟙 M) = LinearMap.id := by rfl

@[simp] theorem fgHomToLinearMap_comp {A : Type u} [CommRing A] {L M N : FGModuleCat.{u} A}
    (f : L ⟶ M) (g : M ⟶ N) :
    fgHomToLinearMap (f ≫ g) = (fgHomToLinearMap g).comp (fgHomToLinearMap f) := by rfl

@[simp] theorem fgHomToLinearMap_zero {A : Type u} [CommRing A] (M N : FGModuleCat.{u} A) :
    fgHomToLinearMap (0 : M ⟶ N) = 0 := by rfl

@[simp] theorem fgHomToLinearMap_add {A : Type u} [CommRing A] {M N : FGModuleCat.{u} A}
    (f g : M ⟶ N) : fgHomToLinearMap (f + g) = fgHomToLinearMap f + fgHomToLinearMap g := by rfl

@[simp] theorem fgHomToLinearMap_smul {A : Type u} [CommRing A] {M N : FGModuleCat.{u} A}
    (a : A) (f : M ⟶ N) : fgHomToLinearMap (a • f) = a • fgHomToLinearMap f := by rfl

/-- Over a Noetherian ring `A`, `U →ₗ[A] M` is finitely generated whenever `U` and `M` are finitely
generated. -/
instance moduleFinite_linearMap {A : Type u} [CommRing A] [IsNoetherianRing A]
    (U M : Type u) [AddCommGroup U] [Module A U] [Module.Finite A U]
    [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite A (U →ₗ[A] M) := by
  classical
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' A U
  let emb : (U →ₗ[A] M) →ₗ[A] (Fin k → M) :=
    { toFun g i := g (p (Pi.single i 1))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h
    ext u
    obtain ⟨v, rfl⟩ := hp u
    have hv : v = ∑ i : Fin k, v i • Pi.single i 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    exact congrArg (v i • ·) (congrFun h i)
  exact Module.Finite.of_injective emb hemb_inj

/-- The covariant representable `A`-linear functor `h_U = Hom_A(U, -) : mod(A) → mod(A)` for
`U ∈ mod(A)` over a Noetherian ring `A`. -/
noncomputable abbrev homFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (U : FGModuleCat.{u} A) : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A where
  obj M := FGModuleCat.of A (U →ₗ[A] M)
  map {M₁ M₂} f := fgHomOfLinearMap
    { toFun := fun g : U →ₗ[A] M₁ ↦ (fgHomToLinearMap f).comp g
      map_add' := fun g₁ g₂ ↦ by
        apply LinearMap.ext; intro u
        exact map_add (fgHomToLinearMap f) (g₁ u) (g₂ u)
      map_smul' := fun a g ↦ by
        apply LinearMap.ext; intro u
        exact map_smul (fgHomToLinearMap f) a (g u) }
  map_id _ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro g
    apply LinearMap.ext; intro u; rfl
  map_comp _ _ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro g
    apply LinearMap.ext; intro u; rfl

instance instAdditiveHomFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (U : FGModuleCat.{u} A) : (homFGFunctor U).Additive where
  map_add {_ _ _ _} := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro g
    apply LinearMap.ext; intro u; rfl

instance instLinearHomFGFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (U : FGModuleCat.{u} A) : Functor.Linear A (homFGFunctor U) where
  map_smul {_ _ _ _} := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro g
    apply LinearMap.ext; intro u; rfl

/-- The natural transformation `h_U ⟶ h_V` induced by precomposition with `φ : V →ₗ[A] U`. -/
noncomputable abbrev homFGNatTrans {A : Type u} [CommRing A] [IsNoetherianRing A]
    {U V : FGModuleCat.{u} A} (φ : V →ₗ[A] U) : homFGFunctor U ⟶ homFGFunctor V where
  app M := fgHomOfLinearMap
    { toFun := fun g : U →ₗ[A] M ↦ g.comp φ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  naturality _ _ _ := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro g
    apply LinearMap.ext; intro v; rfl

theorem homFGNatTrans_app_apply {A : Type u} [CommRing A] [IsNoetherianRing A]
    {U V M : FGModuleCat.{u} A} (φ : V →ₗ[A] U) (g : U →ₗ[A] M) :
    fgHomToLinearMap ((homFGNatTrans φ).app M) g = g.comp φ := by
  rfl

/-- `A`-module structure on natural transformations `F ⟶ G` between functors into
`FGModuleCat A`. -/
noncomputable instance instModuleNatTransFG {A : Type u} [CommRing A]
    (F G : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) : Module A (F ⟶ G) where
  smul a η :=
    { app M := a • η.app M
      naturality _ _ _ := by simp }
  one_smul _ := by ext M x; exact one_smul A _
  mul_smul a b _ := by ext M x; exact mul_smul a b _
  smul_zero a := by ext M x; exact smul_zero a
  smul_add a _ _ := by ext M x; exact smul_add a _ _
  add_smul a b _ := by ext M x; exact add_smul a b _
  zero_smul _ := by ext M x; exact zero_smul A _

/-- **Remark 3.2**: Yoneda `A`-linear isomorphism `(V →ₗ[A] U) ≃ₗ[A] (h_U ⟶ h_V)`. -/
noncomputable def homFGNatTransLinearEquiv {A : Type u} [CommRing A] [IsNoetherianRing A]
    (U V : FGModuleCat.{u} A) :
    (V →ₗ[A] U) ≃ₗ[A] (homFGFunctor U ⟶ homFGFunctor V) where
  toFun := homFGNatTrans
  invFun η := fgHomToLinearMap (η.app U) (LinearMap.id : U →ₗ[A] U)
  left_inv _ := by apply LinearMap.ext; intro v; rfl
  right_inv η := by
    ext M : 2
    apply FGModuleCat.hom_ext
    apply LinearMap.ext; intro g
    have hnat := η.naturality (fgHomOfLinearMap (M := U) (N := M) g)
    exact (congrArg (fun α ↦ fgHomToLinearMap α (LinearMap.id : U →ₗ[A] U)) hnat).symm
  map_add' f₁ f₂ := by
    ext M : 2; rw [NatTrans.app_add]
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro g
    change g.comp (f₁ + f₂) = fgHomToLinearMap ((homFGNatTrans f₁).app M +
      (homFGNatTrans f₂).app M) g
    rw [fgHomToLinearMap_add, LinearMap.add_apply, homFGNatTrans_app_apply,
      homFGNatTrans_app_apply, LinearMap.comp_add]
  map_smul' a f := by
    ext M : 2
    change (homFGNatTrans (a • f)).app M = a • (homFGNatTrans f).app M
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro g
    change g.comp (a • f) = fgHomToLinearMap (a • (homFGNatTrans f).app M) g
    rw [fgHomToLinearMap_smul, LinearMap.smul_apply, homFGNatTrans_app_apply, LinearMap.comp_smul]

/-- **Definition 3.1 (representable functor)**: An `A`-linear functor `F : mod(A) → mod(A)` is
representable if `F ≅ h_U` for some `U ∈ mod(A)`. -/
def IsRepresentableFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) : Prop :=
  ∃ U : FGModuleCat.{u} A, Nonempty (homFGFunctor U ≅ F)

theorem isRepresentableFunctor_def {A : Type u} [CommRing A] [IsNoetherianRing A]
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) :
    IsRepresentableFunctor F = ∃ U : FGModuleCat.{u} A, Nonempty (homFGFunctor U ≅ F) := by
  rfl

theorem isRepresentableFunctor_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} :
    IsRepresentableFunctor F ↔ ∃ U : FGModuleCat.{u} A, Nonempty (homFGFunctor U ≅ F) := by
  rfl

/-- **Definition 3.1 (coherent functor)**: An `A`-linear functor `F : mod(A) → mod(A)` is coherent
if there exists a pointwise exact presentation `h_U ⟶ h_V ⟶ F ⟶ 0` with `U, V ∈ mod(A)`. -/
def IsCoherentFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) : Prop :=
  ∃ (U V : FGModuleCat.{u} A) (θ : homFGFunctor U ⟶ homFGFunctor V) (η : homFGFunctor V ⟶ F),
    ∀ M : FGModuleCat.{u} A,
      Function.Surjective (fgHomToLinearMap (η.app M)) ∧
        Function.Exact (fgHomToLinearMap (θ.app M)) (fgHomToLinearMap (η.app M))

theorem isCoherentFunctor_def {A : Type u} [CommRing A] [IsNoetherianRing A]
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) :
    IsCoherentFunctor F =
      ∃ (U V : FGModuleCat.{u} A) (θ : homFGFunctor U ⟶ homFGFunctor V) (η : homFGFunctor V ⟶ F),
        ∀ M : FGModuleCat.{u} A,
          Function.Surjective (fgHomToLinearMap (η.app M)) ∧
            Function.Exact (fgHomToLinearMap (θ.app M)) (fgHomToLinearMap (η.app M)) := by
  rfl

theorem isCoherentFunctor_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} :
    IsCoherentFunctor F ↔
      ∃ (U V : FGModuleCat.{u} A) (θ : homFGFunctor U ⟶ homFGFunctor V) (η : homFGFunctor V ⟶ F),
        ∀ M : FGModuleCat.{u} A,
          Function.Surjective (fgHomToLinearMap (η.app M)) ∧
            Function.Exact (fgHomToLinearMap (θ.app M)) (fgHomToLinearMap (η.app M)) := by
  rfl

/-- By Remark 3.2 (`homFGNatTransLinearEquiv`), `F` is coherent iff it has a presentation induced
by an `A`-linear map `φ : V →ₗ[A] U`. -/
theorem isCoherentFunctor_iff_exists_linearMap {A : Type u} [CommRing A] [IsNoetherianRing A]
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} :
    IsCoherentFunctor F ↔
      ∃ (U V : FGModuleCat.{u} A) (φ : V →ₗ[A] U) (η : homFGFunctor V ⟶ F),
        ∀ M : FGModuleCat.{u} A,
          Function.Surjective (fgHomToLinearMap (η.app M)) ∧
            Function.Exact (fgHomToLinearMap ((homFGNatTrans φ).app M))
              (fgHomToLinearMap (η.app M)) := by
  rw [isCoherentFunctor_iff]
  refine ⟨fun ⟨U, V, θ, η, h⟩ ↦ ⟨U, V, (homFGNatTransLinearEquiv U V).symm θ, η, ?_⟩,
    fun ⟨U, V, φ, η, h⟩ ↦ ⟨U, V, homFGNatTrans φ, η, h⟩⟩
  have hθ : homFGNatTrans ((homFGNatTransLinearEquiv U V).symm θ) = θ :=
    (homFGNatTransLinearEquiv U V).apply_symm_apply θ
  rwa [hθ]

/-- Every representable functor `h_U` (and any functor naturally isomorphic to it) is coherent. -/
theorem IsRepresentableFunctor.isCoherentFunctor {A : Type u} [CommRing A] [IsNoetherianRing A]
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} (hF : IsRepresentableFunctor F) :
    IsCoherentFunctor F := by
  obtain ⟨V, ⟨iso⟩⟩ := isRepresentableFunctor_iff.mp hF
  refine isCoherentFunctor_iff.mpr ⟨FGModuleCat.of A PUnit, V, 0, iso.hom, fun M ↦ ⟨?_, ?_⟩⟩
  · exact (FGModuleCat.isoToLinearEquiv (iso.app M)).surjective
  · intro g
    let eqv := FGModuleCat.isoToLinearEquiv (iso.app M)
    refine ⟨fun hg ↦ ⟨0, ?_⟩, fun ⟨_, hx⟩ ↦ ?_⟩
    · have hg0 : g = 0 := eqv.injective (by
        change fgHomToLinearMap (iso.hom.app M) g = eqv 0
        rw [hg, map_zero])
      rw [hg0]
      exact map_zero _
    · have hg0 : g = 0 := by
        rw [← hx]
        rfl
      rw [hg0, map_zero]

/-- Coherence is invariant under natural isomorphism of functors. -/
theorem IsCoherentFunctor.of_iso {A : Type u} [CommRing A] [IsNoetherianRing A]
    {F G : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} (hF : IsCoherentFunctor F) (e : F ≅ G) :
    IsCoherentFunctor G := by
  obtain ⟨U, V, θ, η, h⟩ := isCoherentFunctor_iff.mp hF
  refine isCoherentFunctor_iff.mpr ⟨U, V, θ, η ≫ e.hom, fun M ↦ ?_⟩
  obtain ⟨hsurj, hex⟩ := h M
  let eqv := FGModuleCat.isoToLinearEquiv (e.app M)
  have hcomp : fgHomToLinearMap ((η ≫ e.hom).app M) =
      eqv.toLinearMap.comp (fgHomToLinearMap (η.app M)) := rfl
  rw [hcomp]
  refine ⟨eqv.surjective.comp hsurj, fun g ↦ ?_⟩
  change eqv (fgHomToLinearMap (η.app M) g) = 0 ↔ _
  rw [eqv.map_eq_zero_iff]
  exact hex g

end CoherentDefs

/-! ### Paragraph 3.3 (`\label{setup}`): Action of `F` on `ℤ`-graded modules -/

section ApplyGradedFunctor

/-- Degree-`n` piece of `X` packaged as an object of `FGModuleCat A`. -/
abbrev pieceFGObj {A X : Type u} [CommRing A] [AddCommGroup X] [Module A X]
    (𝒳 : ℤ → Submodule A X) (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n)) (n : ℤ) :
    FGModuleCat.{u} A :=
  @FGModuleCat.of A _ (𝒳 n) _ _ (hfin n)

/-- Homogeneous scalar multiplication `r • - : 𝒳 n →ₗ[A] 𝒳 k` for `(m : ℤ) + n = k`, linear in
`r : ℛ m`. -/
abbrev homogSmulIdx {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [hX : IsGradedMod ℛ 𝒳]
    (m : ℕ) (n k : ℤ) (h : (m : ℤ) + n = k) :
    ℛ m →ₗ[A] (𝒳 n →ₗ[A] 𝒳 k) where
  toFun r :=
    { toFun x := ⟨r.1 • x.1, by
        have hmem : r.1 • x.1 ∈ 𝒳 (m +ᵥ n) := hX.graded_smul.smul_mem r.2 x.2
        rwa [nat_vadd_int, h] at hmem⟩
      map_add' x y := Subtype.ext (smul_add r.1 x.1 y.1)
      map_smul' a x := Subtype.ext (by
        change r.1 • (a • x.1) = a • (r.1 • x.1)
        rw [← algebraMap_smul R a x.1, ← algebraMap_smul R a (r.1 • x.1), smul_comm]) }
  map_add' r s := by ext x; exact add_smul r.1 s.1 x.1
  map_smul' a r := by
    ext x
    change (a • r.1) • x.1 = a • (r.1 • x.1)
    rw [Algebra.smul_def, mul_smul, algebraMap_smul]

/-- **Paragraph 3.3 (`\label{setup}`)**: The graded module `F(X) = ⨁_{n ∈ ℤ} F(X_n)` wrapped in a
dedicated carrier structure to avoid `Module A` / `Module R` instance diamonds on `DirectSum`. -/
@[ext]
structure ApplyGradedFunctor {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) where
  /-- Underlying `ℤ`-indexed direct sum `⨁ n : ℤ, F(X_n)`. -/
  raw : ⨁ n : ℤ, (F.obj (pieceFGObj 𝒳 hfin n) : Type u)

section Instances

variable {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
  (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
  [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
  (𝒳 : ℤ → Submodule A X) [hX : IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
  (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A)

instance : AddCommGroup (ApplyGradedFunctor ℛ 𝒳 hfin F) where
  zero := ⟨0⟩
  add a b := ⟨a.raw + b.raw⟩
  neg a := ⟨-a.raw⟩
  sub a b := ⟨a.raw - b.raw⟩
  nsmul k a := ⟨k • a.raw⟩
  zsmul k a := ⟨k • a.raw⟩
  add_assoc _ _ _ := ApplyGradedFunctor.ext (add_assoc _ _ _)
  zero_add _ := ApplyGradedFunctor.ext (zero_add _)
  add_zero _ := ApplyGradedFunctor.ext (add_zero _)
  nsmul_zero _ := ApplyGradedFunctor.ext (zero_smul ℕ _)
  nsmul_succ _ _ := ApplyGradedFunctor.ext (succ_nsmul _ _)
  zsmul_zero' _ := ApplyGradedFunctor.ext (zero_zsmul _)
  zsmul_succ' _ _ := ApplyGradedFunctor.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ApplyGradedFunctor.ext (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := ApplyGradedFunctor.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := ApplyGradedFunctor.ext (neg_add_cancel _)
  add_comm _ _ := ApplyGradedFunctor.ext (add_comm _ _)

instance : Module A (ApplyGradedFunctor ℛ 𝒳 hfin F) where
  smul a z := ⟨a • z.raw⟩
  one_smul _ := ApplyGradedFunctor.ext (one_smul A _)
  mul_smul _ _ _ := ApplyGradedFunctor.ext (mul_smul _ _ _)
  smul_zero _ := ApplyGradedFunctor.ext (smul_zero _)
  smul_add _ _ _ := ApplyGradedFunctor.ext (smul_add _ _ _)
  add_smul _ _ _ := ApplyGradedFunctor.ext (add_smul _ _ _)
  zero_smul _ := ApplyGradedFunctor.ext (zero_smul A _)

@[simp] theorem ApplyGradedFunctor.raw_zero :
    (0 : ApplyGradedFunctor ℛ 𝒳 hfin F).raw = 0 := by rfl
@[simp] theorem ApplyGradedFunctor.raw_add (x y : ApplyGradedFunctor ℛ 𝒳 hfin F) :
    (x + y).raw = x.raw + y.raw := by rfl
@[simp] theorem ApplyGradedFunctor.raw_neg (x : ApplyGradedFunctor ℛ 𝒳 hfin F) :
    (-x).raw = -x.raw := by rfl
@[simp] theorem ApplyGradedFunctor.raw_sub (x y : ApplyGradedFunctor ℛ 𝒳 hfin F) :
    (x - y).raw = x.raw - y.raw := by rfl
@[simp] theorem ApplyGradedFunctor.raw_smul_base (a : A) (x : ApplyGradedFunctor ℛ 𝒳 hfin F) :
    (a • x).raw = a • x.raw := by rfl

/-- Raw `A`-linear equivalence with `⨁ n : ℤ, F(X_n)`. -/
@[expose]
def applyGradedFunctorRawEquiv :
    ApplyGradedFunctor ℛ 𝒳 hfin F ≃ₗ[A]
      ⨁ n : ℤ, (F.obj (pieceFGObj 𝒳 hfin n) : Type u) where
  toFun := ApplyGradedFunctor.raw
  invFun := ApplyGradedFunctor.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem applyGradedFunctorRawEquiv_apply (z : ApplyGradedFunctor ℛ 𝒳 hfin F) :
    applyGradedFunctorRawEquiv ℛ 𝒳 hfin F z = z.raw := by
  rfl

@[simp]
theorem applyGradedFunctorRawEquiv_symm_apply
    (w : ⨁ n : ℤ, (F.obj (pieceFGObj 𝒳 hfin n) : Type u)) :
    (applyGradedFunctorRawEquiv ℛ 𝒳 hfin F).symm w = ⟨w⟩ := by
  rfl

/-- `ApplyGradedFunctor.raw` commutes with finite sums. -/
theorem raw_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → ApplyGradedFunctor ℛ 𝒳 hfin F) :
    (∑ i ∈ s, g i).raw = ∑ i ∈ s, (g i).raw :=
  map_sum (applyGradedFunctorRawEquiv ℛ 𝒳 hfin F) g s

/-- Canonical `A`-linear inclusion of the `n`-th piece `F(X_n)` into `ApplyGradedFunctor`. -/
@[expose]
noncomputable def applyGradedFunctorLof (n : ℤ) :
    (F.obj (pieceFGObj 𝒳 hfin n) : Type u) →ₗ[A] ApplyGradedFunctor ℛ 𝒳 hfin F :=
  (applyGradedFunctorRawEquiv ℛ 𝒳 hfin F).symm.toLinearMap.comp
    (DirectSum.lof A ℤ (fun k ↦ (F.obj (pieceFGObj 𝒳 hfin k) : Type u)) n)

@[simp]
theorem raw_applyGradedFunctorLof (n : ℤ) (v : F.obj (pieceFGObj 𝒳 hfin n)) :
    (applyGradedFunctorLof ℛ 𝒳 hfin F n v).raw =
      DirectSum.lof A ℤ (fun k ↦ (F.obj (pieceFGObj 𝒳 hfin k) : Type u)) n v := by
  rfl

/-- Evaluating a `DirectSum.toModule` map after `applyGradedFunctorRawEquiv` on
`applyGradedFunctorLof`. -/
@[simp]
theorem toModule_comp_rawEquiv_lof {M : Type*} [AddCommGroup M] [Module A M]
    (φ : ∀ n : ℤ, (F.obj (pieceFGObj 𝒳 hfin n) : Type u) →ₗ[A] M) (n : ℤ)
    (v : F.obj (pieceFGObj 𝒳 hfin n)) :
    ((DirectSum.toModule A ℤ M φ).comp
      (applyGradedFunctorRawEquiv ℛ 𝒳 hfin F).toLinearMap)
        (applyGradedFunctorLof ℛ 𝒳 hfin F n v) = φ n v := by
  change DirectSum.toModule A ℤ M φ
    (DirectSum.lof A ℤ (fun k ↦ (F.obj (pieceFGObj 𝒳 hfin k) : Type u)) n v) = φ n v
  exact DirectSum.toModule_lof A (M := fun k ↦ (F.obj (pieceFGObj 𝒳 hfin k) : Type u)) n v

theorem injective_applyGradedFunctorLof (n : ℤ) :
    Function.Injective (applyGradedFunctorLof ℛ 𝒳 hfin F n) := by
  intro u₁ u₂ h
  have h1 := congrArg (fun z ↦ z.raw n) h
  rw [raw_applyGradedFunctorLof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
    DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_same] at h1
  exact h1

/-- Every element of `ApplyGradedFunctor` is the sum over `z.support` of its degreewise pieces. -/
theorem applyGradedFunctor_eq_sum_support
    [∀ i : ℤ, ∀ x : (F.obj (pieceFGObj 𝒳 hfin i) : Type u), Decidable (x ≠ 0)]
    (z : ⨁ n : ℤ, (F.obj (pieceFGObj 𝒳 hfin n) : Type u)) :
    (⟨z⟩ : ApplyGradedFunctor ℛ 𝒳 hfin F) =
      ∑ k ∈ z.support, applyGradedFunctorLof ℛ 𝒳 hfin F k (z k) := by
  apply ApplyGradedFunctor.ext
  rw [raw_finset_sum]
  ext j
  rw [DFinsupp.finsetSum_apply]
  by_cases hj : j ∈ z.support
  · rw [Finset.sum_eq_single j]
    · rw [raw_applyGradedFunctorLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · intro k _ hkj
      rw [raw_applyGradedFunctorLof, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkj)]
    · intro hnot; exact absurd hj hnot
  · rw [DFinsupp.notMem_support_iff.mp hj]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hjk : j ≠ k := fun h ↦ hj (h ▸ hk)
    rw [raw_applyGradedFunctorLof, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hjk]

/-- Degree-`n` `A`-submodule of `ApplyGradedFunctor`. -/
@[expose]
noncomputable def applyGradedFunctorGrade (n : ℤ) :
    Submodule A (ApplyGradedFunctor ℛ 𝒳 hfin F) :=
  LinearMap.range (applyGradedFunctorLof ℛ 𝒳 hfin F n)

/-- Canonical `A`-linear isomorphism between the `n`-th graded piece of `F(X)` and `F(X_n)`. -/
@[expose]
noncomputable def applyGradedFunctorPieceEquiv (n : ℤ) :
    applyGradedFunctorGrade ℛ 𝒳 hfin F n ≃ₗ[A] (F.obj (pieceFGObj 𝒳 hfin n) : Type u) :=
  (LinearEquiv.ofInjective (applyGradedFunctorLof ℛ 𝒳 hfin F n)
    (injective_applyGradedFunctorLof ℛ 𝒳 hfin F n)).symm

/-- Direct-sum decomposition of `ApplyGradedFunctor ℛ 𝒳 hfin F` into `applyGradedFunctorGrade`. -/
noncomputable instance instDecompositionApplyGradedFunctor :
    DirectSum.Decomposition (applyGradedFunctorGrade ℛ 𝒳 hfin F) := by
  classical
  let G := fun n : ℤ ↦ (F.obj (pieceFGObj 𝒳 hfin n) : Type u)
  let ePiece : ∀ n : ℤ, G n ≃ₗ[A] applyGradedFunctorGrade ℛ 𝒳 hfin F n :=
    fun n ↦ (applyGradedFunctorPieceEquiv ℛ 𝒳 hfin F n).symm
  have hePiece_coe : ∀ (n : ℤ) (v : G n),
      ((ePiece n v : applyGradedFunctorGrade ℛ 𝒳 hfin F n) :
        ApplyGradedFunctor ℛ 𝒳 hfin F) = applyGradedFunctorLof ℛ 𝒳 hfin F n v :=
    fun _ _ ↦ rfl
  let decomp : ApplyGradedFunctor ℛ 𝒳 hfin F →ₗ[A]
      ⨁ n : ℤ, applyGradedFunctorGrade ℛ 𝒳 hfin F n :=
    (DirectSum.toModule A ℤ (⨁ i : ℤ, applyGradedFunctorGrade ℛ 𝒳 hfin F i) fun k ↦
      (DirectSum.lof A ℤ (fun j ↦ applyGradedFunctorGrade ℛ 𝒳 hfin F j) k).comp
        (ePiece k).toLinearMap).comp
      (applyGradedFunctorRawEquiv ℛ 𝒳 hfin F).toLinearMap
  have hdecomp_lof : ∀ (n : ℤ) (v : G n),
      decomp (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
        DirectSum.lof A ℤ (fun k ↦ applyGradedFunctorGrade ℛ 𝒳 hfin F k) n (ePiece n v) :=
    fun n v ↦ toModule_comp_rawEquiv_lof ℛ 𝒳 hfin F
      (fun k ↦ (DirectSum.lof A ℤ (fun j ↦ applyGradedFunctorGrade ℛ 𝒳 hfin F j) k).comp
        (ePiece k).toLinearMap) n v
  have hleft : Function.LeftInverse (DirectSum.coeLinearMap (applyGradedFunctorGrade ℛ 𝒳 hfin F))
      decomp := by
    rintro ⟨z⟩
    induction z using DirectSum.induction_on with
    | zero => exact map_zero ((DirectSum.coeLinearMap _).comp decomp)
    | of n v =>
      have hof_eq : (⟨DirectSum.of G n v⟩ : ApplyGradedFunctor ℛ 𝒳 hfin F) =
          applyGradedFunctorLof ℛ 𝒳 hfin F n v := by
        apply ApplyGradedFunctor.ext
        rw [raw_applyGradedFunctorLof, DirectSum.lof_eq_of]
      rw [hof_eq, hdecomp_lof, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
      exact hePiece_coe n v
    | add x y hx hy =>
      have hadd : (⟨x + y⟩ : ApplyGradedFunctor ℛ 𝒳 hfin F) = ⟨x⟩ + ⟨y⟩ := rfl
      rw [hadd, map_add, map_add, hx, hy]
  have hright : Function.RightInverse (DirectSum.coeLinearMap (applyGradedFunctorGrade ℛ 𝒳 hfin F))
      decomp := by
    intro w
    induction w using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of n u =>
      obtain ⟨v, rfl⟩ := (ePiece n).surjective u
      rw [DirectSum.coeLinearMap_of, hePiece_coe n v, hdecomp_lof, DirectSum.lof_eq_of]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact
    { decompose' := decomp
      left_inv := hleft
      right_inv := hright }

private lemma apply_homogSmulIdx (m : ℕ) (n k : ℤ) (h : (m : ℤ) + n = k) (r : ℛ m)
    (v : F.obj (pieceFGObj 𝒳 hfin n)) :
    applyGradedFunctorLof ℛ 𝒳 hfin F k
      (fgHomToLinearMap (F.map (fgHomOfLinearMap (homogSmulIdx ℛ 𝒳 m n k h r))) v) =
    applyGradedFunctorLof ℛ 𝒳 hfin F ((m : ℤ) + n)
      (fgHomToLinearMap (F.map (fgHomOfLinearMap (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl r))) v) :=
  by cases h; rfl

variable [F.Additive] [Functor.Linear A F]

/-- `A`-linear action of a homogeneous element `r ∈ ℛ m` on `ApplyGradedFunctor`. -/
noncomputable def homogActionEnd (m : ℕ) :
    ℛ m →ₗ[A] (ApplyGradedFunctor ℛ 𝒳 hfin F →ₗ[A] ApplyGradedFunctor ℛ 𝒳 hfin F) := by
  let act : ℛ m → (ApplyGradedFunctor ℛ 𝒳 hfin F →ₗ[A] ApplyGradedFunctor ℛ 𝒳 hfin F) :=
    fun r ↦
      (DirectSum.toModule A ℤ (ApplyGradedFunctor ℛ 𝒳 hfin F) fun n ↦
        (applyGradedFunctorLof ℛ 𝒳 hfin F ((m : ℤ) + n)).comp
          (fgHomToLinearMap (F.map (fgHomOfLinearMap
            (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl r))))).comp
        (applyGradedFunctorRawEquiv ℛ 𝒳 hfin F).toLinearMap
  have hact_of : ∀ (r : ℛ m) (n : ℤ) (v : F.obj (pieceFGObj 𝒳 hfin n)),
      act r (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
        applyGradedFunctorLof ℛ 𝒳 hfin F ((m : ℤ) + n)
          (fgHomToLinearMap (F.map (fgHomOfLinearMap
            (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl r))) v) :=
    fun r n v ↦ toModule_comp_rawEquiv_lof ℛ 𝒳 hfin F _ n v
  exact
    { toFun := act
      map_add' := fun r s ↦ LinearMap.ext fun ⟨z⟩ ↦ by
        induction z using DirectSum.induction_on with
        | zero =>
          change act (r + s) 0 = act r 0 + act s 0
          rw [map_zero, map_zero, map_zero, add_zero]
        | of n v =>
          change act (r + s) (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
            act r (applyGradedFunctorLof ℛ 𝒳 hfin F n v) +
              act s (applyGradedFunctorLof ℛ 𝒳 hfin F n v)
          rw [hact_of, hact_of, hact_of]
          have hmap : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n)
                (N := pieceFGObj 𝒳 hfin ((m : ℤ) + n))
                (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl (r + s)) =
              fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n)
                (N := pieceFGObj 𝒳 hfin ((m : ℤ) + n))
                (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl r) +
                fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n)
                  (N := pieceFGObj 𝒳 hfin ((m : ℤ) + n))
                  (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl s) := by
            apply FGModuleCat.hom_ext
            exact map_add (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl) r s
          rw [hmap, F.map_add, fgHomToLinearMap_add, LinearMap.add_apply, map_add]
        | add x y hx hy =>
          change act (r + s) (⟨x⟩ + ⟨y⟩) = (act r + act s) (⟨x⟩ + ⟨y⟩)
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) hx hy
      map_smul' := fun a r ↦ LinearMap.ext fun ⟨z⟩ ↦ by
        induction z using DirectSum.induction_on with
        | zero =>
          change act (a • r) 0 = (a • act r) 0
          rw [map_zero, map_zero]
        | of n v =>
          change act (a • r) (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
            a • act r (applyGradedFunctorLof ℛ 𝒳 hfin F n v)
          rw [hact_of, hact_of]
          have hmap : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n)
                (N := pieceFGObj 𝒳 hfin ((m : ℤ) + n))
                (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl (a • r)) =
              a • fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n)
                (N := pieceFGObj 𝒳 hfin ((m : ℤ) + n))
                (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl r) := by
            apply FGModuleCat.hom_ext
            exact map_smul (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl) a r
          rw [hmap, Functor.map_smul, fgHomToLinearMap_smul, LinearMap.smul_apply, map_smul]
        | add x y hx hy =>
          change act (a • r) (⟨x⟩ + ⟨y⟩) = (a • act r) (⟨x⟩ + ⟨y⟩)
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) hx hy }

/-- Ring homomorphism `R →+* Module.End A (ApplyGradedFunctor ℛ 𝒳 hfin F)` assembling the graded
`R`-action. -/
noncomputable def gradedActionRingHom :
    R →+* Module.End A (ApplyGradedFunctor ℛ 𝒳 hfin F) := by
  classical
  let L : R →ₗ[A] Module.End A (ApplyGradedFunctor ℛ 𝒳 hfin F) :=
    (DirectSum.toModule A ℕ _ (homogActionEnd ℛ 𝒳 hfin F)).comp
      (DirectSum.decomposeLinearEquiv ℛ).toLinearMap
  have hL_of : ∀ (m : ℕ) (r : R) (hr : r ∈ ℛ m) (n k : ℤ) (h : (m : ℤ) + n = k)
      (v : F.obj (pieceFGObj 𝒳 hfin n)),
      L r (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
        applyGradedFunctorLof ℛ 𝒳 hfin F k
          (fgHomToLinearMap (F.map (fgHomOfLinearMap (homogSmulIdx ℛ 𝒳 m n k h ⟨r, hr⟩))) v) := by
    intro m r hr n k h v
    rw [apply_homogSmulIdx ℛ 𝒳 hfin F m n k h ⟨r, hr⟩ v]
    have hdec : DirectSum.decomposeLinearEquiv ℛ r = DirectSum.lof A ℕ (fun i ↦ ℛ i) m ⟨r, hr⟩ :=
      DirectSum.decompose_of_mem ℛ hr
    change (DirectSum.toModule A ℕ _ (homogActionEnd ℛ 𝒳 hfin F)
      (DirectSum.decomposeLinearEquiv ℛ r)) (applyGradedFunctorLof ℛ 𝒳 hfin F n v) = _
    rw [hdec, DirectSum.toModule_lof]
    exact toModule_comp_rawEquiv_lof ℛ 𝒳 hfin F _ n v
  refine
    { toFun := L
      map_zero' := map_zero L
      map_add' := map_add L
      map_one' := by
        apply LinearMap.ext
        rintro ⟨z⟩
        induction z using DirectSum.induction_on with
        | zero => exact map_zero (L 1)
        | of n v =>
          change L 1 (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
            applyGradedFunctorLof ℛ 𝒳 hfin F n v
          rw [hL_of 0 1 SetLike.GradedOne.one_mem n n (zero_add n) v]
          have hid : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n) (N := pieceFGObj 𝒳 hfin n)
              (homogSmulIdx ℛ 𝒳 0 n n (zero_add n) ⟨1, SetLike.GradedOne.one_mem⟩) =
              𝟙 (pieceFGObj 𝒳 hfin n) := by
            apply FGModuleCat.hom_ext
            apply LinearMap.ext; intro x
            exact Subtype.ext (one_smul R x.1)
          rw [hid, F.map_id, fgHomToLinearMap_id, LinearMap.id_apply]
        | add x y hx hy =>
          change L 1 (⟨x⟩ + ⟨y⟩) = ⟨x⟩ + ⟨y⟩
          rw [map_add]
          exact congrArg₂ (· + ·) hx hy
      map_mul' := by
        have hhom_mul : ∀ (m₁ m₂ : ℕ) (r₁ r₂ : R) (hr₁ : r₁ ∈ ℛ m₁) (hr₂ : r₂ ∈ ℛ m₂),
            L (r₁ * r₂) = L r₁ * L r₂ := by
          intro m₁ m₂ r₁ r₂ hr₁ hr₂
          apply LinearMap.ext
          rintro ⟨z⟩
          induction z using DirectSum.induction_on with
          | zero =>
            change L (r₁ * r₂) 0 = (L r₁ * L r₂) 0
            rw [map_zero, map_zero]
          | of n v =>
            change L (r₁ * r₂) (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
              L r₁ (L r₂ (applyGradedFunctorLof ℛ 𝒳 hfin F n v))
            have hmul_mem : r₁ * r₂ ∈ ℛ (m₁ + m₂) := SetLike.GradedMul.mul_mem hr₁ hr₂
            have hidx : ((m₁ + m₂ : ℕ) : ℤ) + n = (m₁ : ℤ) + ((m₂ : ℤ) + n) := by omega
            rw [hL_of m₂ r₂ hr₂ n ((m₂ : ℤ) + n) rfl v,
              hL_of m₁ r₁ hr₁ ((m₂ : ℤ) + n) ((m₁ : ℤ) + ((m₂ : ℤ) + n)) rfl _,
              hL_of (m₁ + m₂) (r₁ * r₂) hmul_mem n ((m₁ : ℤ) + ((m₂ : ℤ) + n)) hidx v]
            have hcomp : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n)
                  (N := pieceFGObj 𝒳 hfin ((m₁ : ℤ) + ((m₂ : ℤ) + n)))
                  (homogSmulIdx ℛ 𝒳 (m₁ + m₂) n
                    ((m₁ : ℤ) + ((m₂ : ℤ) + n)) hidx ⟨r₁ * r₂, hmul_mem⟩) =
                fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin n)
                  (N := pieceFGObj 𝒳 hfin ((m₂ : ℤ) + n))
                  (homogSmulIdx ℛ 𝒳 m₂ n ((m₂ : ℤ) + n) rfl ⟨r₂, hr₂⟩) ≫
                  fgHomOfLinearMap (M := pieceFGObj 𝒳 hfin ((m₂ : ℤ) + n))
                    (N := pieceFGObj 𝒳 hfin ((m₁ : ℤ) + ((m₂ : ℤ) + n)))
                    (homogSmulIdx ℛ 𝒳 m₁ ((m₂ : ℤ) + n)
                      ((m₁ : ℤ) + ((m₂ : ℤ) + n)) rfl ⟨r₁, hr₁⟩) := by
              apply FGModuleCat.hom_ext
              apply LinearMap.ext; intro x
              exact Subtype.ext (mul_smul r₁ r₂ x.1)
            rw [hcomp, F.map_comp, fgHomToLinearMap_comp, LinearMap.comp_apply]
          | add x y hx hy =>
            change L (r₁ * r₂) (⟨x⟩ + ⟨y⟩) = (L r₁ * L r₂) (⟨x⟩ + ⟨y⟩)
            rw [map_add, map_add, hx, hy]
        intro x y
        rw [← DirectSum.sum_support_decompose ℛ x, ← DirectSum.sum_support_decompose ℛ y,
          Finset.sum_mul_sum, map_sum, map_sum, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        exact hhom_mul m₁ m₂ _ _ (SetLike.coe_mem _) (SetLike.coe_mem _) }

/-- `R`-module structure on `ApplyGradedFunctor ℛ 𝒳 hfin F` from `gradedActionRingHom`. -/
noncomputable instance instModuleRingApplyGradedFunctor :
    Module R (ApplyGradedFunctor ℛ 𝒳 hfin F) :=
  Module.compHom (ApplyGradedFunctor ℛ 𝒳 hfin F) (gradedActionRingHom ℛ 𝒳 hfin F)

theorem applyGradedFunctor_smul_lof (m : ℕ) {r : R} (hr : r ∈ ℛ m) (n k : ℤ)
    (h : (m : ℤ) + n = k) (v : F.obj (pieceFGObj 𝒳 hfin n)) :
    r • applyGradedFunctorLof ℛ 𝒳 hfin F n v =
      applyGradedFunctorLof ℛ 𝒳 hfin F k
        (fgHomToLinearMap (F.map (fgHomOfLinearMap (homogSmulIdx ℛ 𝒳 m n k h ⟨r, hr⟩))) v) := by
  classical
  rw [apply_homogSmulIdx ℛ 𝒳 hfin F m n k h ⟨r, hr⟩ v]
  have hdec : DirectSum.decomposeLinearEquiv ℛ r = DirectSum.lof A ℕ (fun i ↦ ℛ i) m ⟨r, hr⟩ :=
    DirectSum.decompose_of_mem ℛ hr
  change (DirectSum.toModule A ℕ _ (homogActionEnd ℛ 𝒳 hfin F)
    (DirectSum.decomposeLinearEquiv ℛ r)) (applyGradedFunctorLof ℛ 𝒳 hfin F n v) = _
  rw [hdec, DirectSum.toModule_lof]
  exact toModule_comp_rawEquiv_lof ℛ 𝒳 hfin F _ n v

instance instIsScalarTowerApplyGradedFunctor :
    IsScalarTower A R (ApplyGradedFunctor ℛ 𝒳 hfin F) := by
  refine ⟨fun a r z ↦ ?_⟩
  change gradedActionRingHom ℛ 𝒳 hfin F (a • r) z = a • (gradedActionRingHom ℛ 𝒳 hfin F r z)
  have hlin : gradedActionRingHom ℛ 𝒳 hfin F (a • r) =
      a • gradedActionRingHom ℛ 𝒳 hfin F r := by
    classical
    exact map_smul ((DirectSum.toModule A ℕ _ (homogActionEnd ℛ 𝒳 hfin F)).comp
      (DirectSum.decomposeLinearEquiv ℛ).toLinearMap) a r
  rw [hlin, LinearMap.smul_apply]

/-- `ApplyGradedFunctor ℛ 𝒳 hfin F` is a genuine `ℤ`-graded `R`-module (`IsGradedMod ℛ`). -/
noncomputable instance instIsGradedModApplyGradedFunctor :
    IsGradedMod ℛ (applyGradedFunctorGrade ℛ 𝒳 hfin F) where
  isInternal := DirectSum.Decomposition.isInternal (applyGradedFunctorGrade ℛ 𝒳 hfin F)
  graded_smul :=
    { smul_mem := by
        rintro m n r _ hr ⟨v, rfl⟩
        rw [nat_vadd_int, applyGradedFunctor_smul_lof ℛ 𝒳 hfin F m hr n ((m : ℤ) + n) rfl v]
        exact ⟨_, rfl⟩ }

end Instances

end ApplyGradedFunctor

/-! ### Functoriality of `ApplyGradedFunctor` in graded modules and natural transformations -/

section Functoriality

/-- A graded `A`-algebra map `φ : R →ₐ[A] S` (`φ(ℛ m) ⊆ 𝒮 m`) and a graded `R`-linear map
`f : X →ₗ[R] Y` induce a graded `R`-linear map `F(X) →ₗ[R] F(Y)`. -/
noncomputable abbrev mapApplyGradedFunctorAlong {A R S X Y : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮]
    (φ : R →ₐ[A] S) (hφ : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module S Y] [Module A Y] [IsScalarTower A S Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod 𝒮 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F]
    (f : let _ : Module R Y := Module.compHom Y φ.toRingHom; X →ₗ[R] Y)
    (hf : let _ : Module R Y := Module.compHom Y φ.toRingHom; IsGradedHom 𝒳 𝒴 f) :
    let _ : Module R (ApplyGradedFunctor 𝒮 𝒴 hfinY F) :=
      Module.compHom (ApplyGradedFunctor 𝒮 𝒴 hfinY F) φ.toRingHom
    ApplyGradedFunctor ℛ 𝒳 hfinX F →ₗ[R] ApplyGradedFunctor 𝒮 𝒴 hfinY F := by
  classical
  let _ : Module R Y := Module.compHom Y φ.toRingHom
  let _ : IsScalarTower A R Y := scalarTower_of_algHom φ
  let _ : Module R (ApplyGradedFunctor 𝒮 𝒴 hfinY F) :=
    Module.compHom (ApplyGradedFunctor 𝒮 𝒴 hfinY F) φ.toRingHom
  let L : ApplyGradedFunctor ℛ 𝒳 hfinX F →ₗ[A] ApplyGradedFunctor 𝒮 𝒴 hfinY F :=
    (DirectSum.toModule A ℤ (ApplyGradedFunctor 𝒮 𝒴 hfinY F) fun n ↦
      (applyGradedFunctorLof 𝒮 𝒴 hfinY F n).comp
        (fgHomToLinearMap (F.map (fgHomOfLinearMap (gradedPieceLinearMap hf n))))).comp
      (applyGradedFunctorRawEquiv ℛ 𝒳 hfinX F).toLinearMap
  have hL_of : ∀ (n : ℤ) (v : F.obj (pieceFGObj 𝒳 hfinX n)),
      L (applyGradedFunctorLof ℛ 𝒳 hfinX F n v) =
        applyGradedFunctorLof 𝒮 𝒴 hfinY F n
          (fgHomToLinearMap (F.map (fgHomOfLinearMap (gradedPieceLinearMap hf n))) v) :=
    fun n v ↦ toModule_comp_rawEquiv_lof ℛ 𝒳 hfinX F _ n v
  exact
    { toFun := L
      map_add' := map_add L
      map_smul' := fun r z ↦ by
        have hr_eq : r = ∑ m ∈ (DirectSum.decompose ℛ r).support,
            (DirectSum.decompose ℛ r m : R) := (DirectSum.sum_support_decompose ℛ r).symm
        change L (r • z) = φ r • L z
        rw [hr_eq, Finset.sum_smul, map_sum, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rcases z with ⟨w⟩
        induction w using DirectSum.induction_on with
        | zero =>
          change L (_ • (0 : ApplyGradedFunctor ℛ 𝒳 hfinX F)) =
            φ _ • L (0 : ApplyGradedFunctor ℛ 𝒳 hfinX F)
          rw [smul_zero, map_zero, smul_zero]
        | of n v =>
          set rm := (DirectSum.decompose ℛ r m : R)
          have hrm : rm ∈ ℛ m := SetLike.coe_mem _
          have hφrm : φ rm ∈ 𝒮 m := hφ m rm hrm
          change L (rm • applyGradedFunctorLof ℛ 𝒳 hfinX F n v) =
            φ rm • L (applyGradedFunctorLof ℛ 𝒳 hfinX F n v)
          rw [applyGradedFunctor_smul_lof ℛ 𝒳 hfinX F m hrm n ((m : ℤ) + n) rfl v,
            hL_of, hL_of,
            applyGradedFunctor_smul_lof 𝒮 𝒴 hfinY F m hφrm n ((m : ℤ) + n) rfl _]
          have hcomm : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n)
                (N := pieceFGObj 𝒳 hfinX ((m : ℤ) + n))
                (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl ⟨rm, hrm⟩) ≫
              fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX ((m : ℤ) + n))
                (N := pieceFGObj 𝒴 hfinY ((m : ℤ) + n))
                (gradedPieceLinearMap hf ((m : ℤ) + n)) =
              fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
                (gradedPieceLinearMap hf n) ≫
                fgHomOfLinearMap (M := pieceFGObj 𝒴 hfinY n)
                  (N := pieceFGObj 𝒴 hfinY ((m : ℤ) + n))
                  (homogSmulIdx 𝒮 𝒴 m n ((m : ℤ) + n) rfl ⟨φ rm, hφrm⟩) := by
            apply FGModuleCat.hom_ext
            apply LinearMap.ext; intro x
            exact Subtype.ext (map_smul f rm x.1)
          have hcomp_v : fgHomToLinearMap (F.map (fgHomOfLinearMap
                (M := pieceFGObj 𝒳 hfinX ((m : ℤ) + n)) (N := pieceFGObj 𝒴 hfinY ((m : ℤ) + n))
                (gradedPieceLinearMap hf ((m : ℤ) + n))))
              (fgHomToLinearMap (F.map (fgHomOfLinearMap
                (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒳 hfinX ((m : ℤ) + n))
                (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl ⟨rm, hrm⟩))) v) =
              fgHomToLinearMap (F.map (fgHomOfLinearMap
                (M := pieceFGObj 𝒴 hfinY n) (N := pieceFGObj 𝒴 hfinY ((m : ℤ) + n))
                (homogSmulIdx 𝒮 𝒴 m n ((m : ℤ) + n) rfl ⟨φ rm, hφrm⟩)))
                (fgHomToLinearMap (F.map (fgHomOfLinearMap
                  (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
                  (gradedPieceLinearMap hf n))) v) := by
            rw [← LinearMap.comp_apply, ← fgHomToLinearMap_comp, ← F.map_comp, hcomm,
              F.map_comp, fgHomToLinearMap_comp, LinearMap.comp_apply]
          exact congrArg (applyGradedFunctorLof 𝒮 𝒴 hfinY F ((m : ℤ) + n)) hcomp_v
        | add x y hx hy =>
          change L (_ • (⟨x⟩ + ⟨y⟩)) = φ _ • L (⟨x⟩ + ⟨y⟩)
          rw [smul_add, map_add, map_add, smul_add, hx, hy] }

/-- Gradedness of `mapApplyGradedFunctorAlong`. -/
theorem isGradedHom_mapApplyGradedFunctorAlong {A R S X Y : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ]
    {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮]
    (φ : R →ₐ[A] S) (hφ : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module S Y] [Module A Y] [IsScalarTower A S Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod 𝒮 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F]
    (f : let _ : Module R Y := Module.compHom Y φ.toRingHom; X →ₗ[R] Y)
    (hf : let _ : Module R Y := Module.compHom Y φ.toRingHom; IsGradedHom 𝒳 𝒴 f) :
    let _ : Module R (ApplyGradedFunctor 𝒮 𝒴 hfinY F) :=
      Module.compHom (ApplyGradedFunctor 𝒮 𝒴 hfinY F) φ.toRingHom
    IsGradedHom (applyGradedFunctorGrade ℛ 𝒳 hfinX F)
      (applyGradedFunctorGrade 𝒮 𝒴 hfinY F)
      (mapApplyGradedFunctorAlong φ hφ hfinX hfinY F f hf) := by
  let _ : Module R Y := Module.compHom Y φ.toRingHom
  let _ : IsScalarTower A R Y := scalarTower_of_algHom φ
  let _ : Module R (ApplyGradedFunctor 𝒮 𝒴 hfinY F) :=
    Module.compHom (ApplyGradedFunctor 𝒮 𝒴 hfinY F) φ.toRingHom
  rw [isGradedHom_iff]
  rintro n _ ⟨v, rfl⟩
  refine ⟨fgHomToLinearMap (F.map (fgHomOfLinearMap
      (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n) (gradedPieceLinearMap hf n))) v, ?_⟩
  exact (toModule_comp_rawEquiv_lof (M := ApplyGradedFunctor 𝒮 𝒴 hfinY F) ℛ 𝒳 hfinX F
    (fun k ↦ (applyGradedFunctorLof 𝒮 𝒴 hfinY F k).comp
      (fgHomToLinearMap (F.map (fgHomOfLinearMap
        (M := pieceFGObj 𝒳 hfinX k) (N := pieceFGObj 𝒴 hfinY k)
        (gradedPieceLinearMap hf k))))) n v).symm

/-- Graded `R`-linear map `F(X) →ₗ[R] F(Y)` induced by `f : X →ₗ[R] Y` over the same ring `R`. -/
noncomputable abbrev mapApplyGradedFunctor {A R X Y : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod ℛ 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F]
    (f : X →ₗ[R] Y) (hf : IsGradedHom 𝒳 𝒴 f) :
    ApplyGradedFunctor ℛ 𝒳 hfinX F →ₗ[R] ApplyGradedFunctor ℛ 𝒴 hfinY F :=
  mapApplyGradedFunctorAlong (AlgHom.id A R) (fun _ _ hr ↦ hr) hfinX hfinY F f hf

theorem mapApplyGradedFunctor_lof {A R X Y : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod ℛ 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F]
    (f : X →ₗ[R] Y) (hf : IsGradedHom 𝒳 𝒴 f) (n : ℤ)
    (v : F.obj (pieceFGObj 𝒳 hfinX n)) :
    mapApplyGradedFunctor ℛ hfinX hfinY F f hf (applyGradedFunctorLof ℛ 𝒳 hfinX F n v) =
      applyGradedFunctorLof ℛ 𝒴 hfinY F n
        (fgHomToLinearMap (F.map (fgHomOfLinearMap (gradedPieceLinearMap hf n))) v) :=
  toModule_comp_rawEquiv_lof ℛ 𝒳 hfinX F _ n v

theorem isGradedHom_mapApplyGradedFunctor {A R X Y : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod ℛ 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F]
    (f : X →ₗ[R] Y) (hf : IsGradedHom 𝒳 𝒴 f) :
    IsGradedHom (applyGradedFunctorGrade ℛ 𝒳 hfinX F)
      (applyGradedFunctorGrade ℛ 𝒴 hfinY F)
      (mapApplyGradedFunctor ℛ hfinX hfinY F f hf) :=
  isGradedHom_mapApplyGradedFunctorAlong (AlgHom.id A R) (fun _ _ hr ↦ hr) hfinX hfinY F f hf

/-- A graded `R`-linear equivalence `X ≃ₗ[R] Y` induces a graded `R`-linear equivalence
`F(X) ≃ₗ[R] F(Y)`. -/
noncomputable def equivApplyGradedFunctor {A R X Y : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod ℛ 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F]
    (e : X ≃ₗ[R] Y) (he : IsGradedEquiv 𝒳 𝒴 e) :
    ApplyGradedFunctor ℛ 𝒳 hfinX F ≃ₗ[R] ApplyGradedFunctor ℛ 𝒴 hfinY F := by
  let f₁ := mapApplyGradedFunctor ℛ hfinX hfinY F e.toLinearMap he.toGradedHom
  let f₂ := mapApplyGradedFunctor ℛ hfinY hfinX F e.symm.toLinearMap he.symm.toGradedHom
  refine LinearEquiv.ofLinearMap f₁ f₂ (LinearMap.ext fun ⟨z⟩ ↦ ?_) (LinearMap.ext fun ⟨z⟩ ↦ ?_)
  · induction z using DirectSum.induction_on with
    | zero => exact map_zero (f₁.comp f₂)
    | of n v =>
      change f₁ (f₂ (applyGradedFunctorLof ℛ 𝒴 hfinY F n v)) =
        applyGradedFunctorLof ℛ 𝒴 hfinY F n v
      rw [mapApplyGradedFunctor_lof, mapApplyGradedFunctor_lof]
      have hid : fgHomOfLinearMap (M := pieceFGObj 𝒴 hfinY n) (N := pieceFGObj 𝒳 hfinX n)
            (gradedPieceLinearMap he.symm.toGradedHom n) ≫
          fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
            (gradedPieceLinearMap he.toGradedHom n) =
          𝟙 (pieceFGObj 𝒴 hfinY n) := by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext; intro y
        exact Subtype.ext (e.apply_symm_apply y.1)
      have hcomp_v : fgHomToLinearMap (F.map (fgHomOfLinearMap
            (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
            (gradedPieceLinearMap he.toGradedHom n)))
          (fgHomToLinearMap (F.map (fgHomOfLinearMap
            (M := pieceFGObj 𝒴 hfinY n) (N := pieceFGObj 𝒳 hfinX n)
            (gradedPieceLinearMap he.symm.toGradedHom n))) v) = v := by
        rw [← LinearMap.comp_apply, ← fgHomToLinearMap_comp, ← F.map_comp, hid,
          F.map_id, fgHomToLinearMap_id, LinearMap.id_apply]
      exact congrArg (applyGradedFunctorLof ℛ 𝒴 hfinY F n) hcomp_v
    | add x y hx hy =>
      change f₁ (f₂ (⟨x⟩ + ⟨y⟩)) = ⟨x⟩ + ⟨y⟩
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  · induction z using DirectSum.induction_on with
    | zero => exact map_zero (f₂.comp f₁)
    | of n v =>
      change f₂ (f₁ (applyGradedFunctorLof ℛ 𝒳 hfinX F n v)) =
        applyGradedFunctorLof ℛ 𝒳 hfinX F n v
      rw [mapApplyGradedFunctor_lof, mapApplyGradedFunctor_lof]
      have hid : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
            (gradedPieceLinearMap he.toGradedHom n) ≫
          fgHomOfLinearMap (M := pieceFGObj 𝒴 hfinY n) (N := pieceFGObj 𝒳 hfinX n)
            (gradedPieceLinearMap he.symm.toGradedHom n) =
          𝟙 (pieceFGObj 𝒳 hfinX n) := by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext; intro x
        exact Subtype.ext (e.symm_apply_apply x.1)
      have hcomp_v : fgHomToLinearMap (F.map (fgHomOfLinearMap
            (M := pieceFGObj 𝒴 hfinY n) (N := pieceFGObj 𝒳 hfinX n)
            (gradedPieceLinearMap he.symm.toGradedHom n)))
          (fgHomToLinearMap (F.map (fgHomOfLinearMap
            (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
            (gradedPieceLinearMap he.toGradedHom n))) v) = v := by
        rw [← LinearMap.comp_apply, ← fgHomToLinearMap_comp, ← F.map_comp, hid,
          F.map_id, fgHomToLinearMap_id, LinearMap.id_apply]
      exact congrArg (applyGradedFunctorLof ℛ 𝒳 hfinX F n) hcomp_v
    | add x y hx hy =>
      change f₂ (f₁ (⟨x⟩ + ⟨y⟩)) = ⟨x⟩ + ⟨y⟩
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy

/-- A natural transformation `η : F ⟶ G` between `A`-linear functors induces a graded `R`-linear
map `F(X) →ₗ[R] G(X)`. -/
noncomputable def natTransApplyGradedFunctor {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {F G : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A}
    [F.Additive] [Functor.Linear A F] [G.Additive] [Functor.Linear A G]
    (η : F ⟶ G) :
    ApplyGradedFunctor ℛ 𝒳 hfin F →ₗ[R] ApplyGradedFunctor ℛ 𝒳 hfin G := by
  classical
  let L : ApplyGradedFunctor ℛ 𝒳 hfin F →ₗ[A] ApplyGradedFunctor ℛ 𝒳 hfin G :=
    (DirectSum.toModule A ℤ (ApplyGradedFunctor ℛ 𝒳 hfin G) fun n ↦
      (applyGradedFunctorLof ℛ 𝒳 hfin G n).comp
        (fgHomToLinearMap (η.app (pieceFGObj 𝒳 hfin n)))).comp
      (applyGradedFunctorRawEquiv ℛ 𝒳 hfin F).toLinearMap
  have hL_of : ∀ (n : ℤ) (v : F.obj (pieceFGObj 𝒳 hfin n)),
      L (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
        applyGradedFunctorLof ℛ 𝒳 hfin G n
          (fgHomToLinearMap (η.app (pieceFGObj 𝒳 hfin n)) v) :=
    fun n v ↦ toModule_comp_rawEquiv_lof ℛ 𝒳 hfin F _ n v
  exact
    { toFun := L
      map_add' := map_add L
      map_smul' := fun r z ↦ by
        have hr_eq : r = ∑ m ∈ (DirectSum.decompose ℛ r).support,
            (DirectSum.decompose ℛ r m : R) := (DirectSum.sum_support_decompose ℛ r).symm
        change L (r • z) = r • L z
        rw [hr_eq, Finset.sum_smul, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rcases z with ⟨w⟩
        induction w using DirectSum.induction_on with
        | zero =>
          change L (_ • (0 : ApplyGradedFunctor ℛ 𝒳 hfin F)) =
            _ • L (0 : ApplyGradedFunctor ℛ 𝒳 hfin F)
          rw [smul_zero, map_zero, smul_zero]
        | of n v =>
          set rm := (DirectSum.decompose ℛ r m : R)
          have hrm : rm ∈ ℛ m := SetLike.coe_mem _
          change L (rm • applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
            rm • L (applyGradedFunctorLof ℛ 𝒳 hfin F n v)
          rw [applyGradedFunctor_smul_lof ℛ 𝒳 hfin F m hrm n ((m : ℤ) + n) rfl v,
            hL_of, hL_of,
            applyGradedFunctor_smul_lof ℛ 𝒳 hfin G m hrm n ((m : ℤ) + n) rfl _]
          have hnat := η.naturality (fgHomOfLinearMap
            (M := pieceFGObj 𝒳 hfin n) (N := pieceFGObj 𝒳 hfin ((m : ℤ) + n))
            (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl ⟨rm, hrm⟩))
          have heval := congrArg (fun α ↦ fgHomToLinearMap α v) hnat
          exact congrArg (applyGradedFunctorLof ℛ 𝒳 hfin G ((m : ℤ) + n)) heval
        | add x y hx hy =>
          change L (_ • (⟨x⟩ + ⟨y⟩)) = _ • L (⟨x⟩ + ⟨y⟩)
          rw [smul_add, map_add, map_add, smul_add, hx, hy] }

theorem natTransApplyGradedFunctor_lof {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {F G : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A}
    [F.Additive] [Functor.Linear A F] [G.Additive] [Functor.Linear A G]
    (η : F ⟶ G) (n : ℤ) (v : F.obj (pieceFGObj 𝒳 hfin n)) :
    natTransApplyGradedFunctor ℛ 𝒳 hfin η (applyGradedFunctorLof ℛ 𝒳 hfin F n v) =
      applyGradedFunctorLof ℛ 𝒳 hfin G n
        (fgHomToLinearMap (η.app (pieceFGObj 𝒳 hfin n)) v) :=
  toModule_comp_rawEquiv_lof ℛ 𝒳 hfin F _ n v

theorem isGradedHom_natTransApplyGradedFunctor {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {F G : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A}
    [F.Additive] [Functor.Linear A F] [G.Additive] [Functor.Linear A G]
    (η : F ⟶ G) :
    IsGradedHom (applyGradedFunctorGrade ℛ 𝒳 hfin F)
      (applyGradedFunctorGrade ℛ 𝒳 hfin G)
      (natTransApplyGradedFunctor ℛ 𝒳 hfin η) := by
  rw [isGradedHom_iff]
  rintro n _ ⟨v, rfl⟩
  rw [natTransApplyGradedFunctor_lof]
  exact ⟨_, rfl⟩

/-- Pointwise surjectivity of `η : F ⟶ G` lifts to surjectivity of `natTransApplyGradedFunctor`. -/
theorem surjective_natTransApplyGradedFunctor {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {F G : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A}
    [F.Additive] [Functor.Linear A F] [G.Additive] [Functor.Linear A G]
    {η : F ⟶ G}
    (hsurj : ∀ M : FGModuleCat.{u} A, Function.Surjective (fgHomToLinearMap (η.app M))) :
    Function.Surjective (natTransApplyGradedFunctor ℛ 𝒳 hfin η) := by
  rintro ⟨z⟩
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n w =>
    obtain ⟨v, rfl⟩ := hsurj (pieceFGObj 𝒳 hfin n) w
    exact ⟨applyGradedFunctorLof ℛ 𝒳 hfin F n v, natTransApplyGradedFunctor_lof ℛ 𝒳 hfin η n v⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩

/-- Pointwise exactness of `F →^θ G →^η H` lifts to exactness on `ApplyGradedFunctor`. -/
theorem exact_natTransApplyGradedFunctor {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {F G H : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A}
    [F.Additive] [Functor.Linear A F] [G.Additive] [Functor.Linear A G]
    [H.Additive] [Functor.Linear A H]
    {θ : F ⟶ G} {η : G ⟶ H}
    (hex : ∀ M : FGModuleCat.{u} A,
      Function.Exact (fgHomToLinearMap (θ.app M)) (fgHomToLinearMap (η.app M))) :
    Function.Exact (natTransApplyGradedFunctor ℛ 𝒳 hfin θ)
      (natTransApplyGradedFunctor ℛ 𝒳 hfin η) := by
  classical
  rintro ⟨z⟩
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz_comp : ∀ n : ℤ, fgHomToLinearMap (η.app (pieceFGObj 𝒳 hfin n)) (z n) = 0 := by
      intro n
      have hraw : (natTransApplyGradedFunctor ℛ 𝒳 hfin η ⟨z⟩).raw n = 0 := by
        rw [hz]; rfl
      rw [applyGradedFunctor_eq_sum_support ℛ 𝒳 hfin G z, map_sum, raw_finset_sum,
        DFinsupp.finsetSum_apply] at hraw
      by_cases hn : n ∈ z.support
      · rw [Finset.sum_eq_single n] at hraw
        · rwa [natTransApplyGradedFunctor_lof, raw_applyGradedFunctorLof,
            DirectSum.lof_eq_of, DirectSum.of_eq_same] at hraw
        · intro k _ hkn
          rw [natTransApplyGradedFunctor_lof, raw_applyGradedFunctorLof,
            DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]
        · intro hnot; exact absurd hn hnot
      · rw [DFinsupp.notMem_support_iff.mp hn, map_zero]
    choose u_fn hu_fn using fun n : ℤ ↦ (hex (pieceFGObj 𝒳 hfin n) (z n)).mp (hz_comp n)
    refine ⟨∑ n ∈ z.support, applyGradedFunctorLof ℛ 𝒳 hfin F n (u_fn n), ?_⟩
    rw [map_sum, applyGradedFunctor_eq_sum_support ℛ 𝒳 hfin G z]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [natTransApplyGradedFunctor_lof, hu_fn n]
  · rintro ⟨⟨w⟩, hw⟩
    rw [← hw]
    suffices h : ∀ y : ⨁ i : ℤ, (F.obj (pieceFGObj 𝒳 hfin i) : Type u),
        natTransApplyGradedFunctor ℛ 𝒳 hfin η
          (natTransApplyGradedFunctor ℛ 𝒳 hfin θ ⟨y⟩) = 0 from h w
    intro y
    induction y using DirectSum.induction_on with
    | zero =>
      change natTransApplyGradedFunctor ℛ 𝒳 hfin η
          (natTransApplyGradedFunctor ℛ 𝒳 hfin θ 0) = 0
      rw [map_zero, map_zero]
    | of n u =>
      change natTransApplyGradedFunctor ℛ 𝒳 hfin η
          (natTransApplyGradedFunctor ℛ 𝒳 hfin θ
            (applyGradedFunctorLof ℛ 𝒳 hfin F n u)) = 0
      rw [natTransApplyGradedFunctor_lof, natTransApplyGradedFunctor_lof,
        (hex (pieceFGObj 𝒳 hfin n)).apply_apply_eq_zero u, map_zero]
    | add x y hx hy =>
      change natTransApplyGradedFunctor ℛ 𝒳 hfin η
          (natTransApplyGradedFunctor ℛ 𝒳 hfin θ (⟨x⟩ + ⟨y⟩)) = 0
      rw [map_add, map_add, hx, hy, add_zero]

end Functoriality

/-! ### Paragraph 3.4 (`\label{fg}`): `F(X) ∈ gmod(ℛ)` for `X ∈ gmod(ℛ)` -/

section Paragraph34

/-- Canonical injective `R`-linear comparison `h_U(X)_gr →ₗ[R] (U →ₗ[A] X)`. -/
noncomputable def homFGGradedToGlobal {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [hX : IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    (U : FGModuleCat.{u} A) :
    ApplyGradedFunctor ℛ 𝒳 hfin (homFGFunctor U) →ₗ[R] (U →ₗ[A] X) := by
  classical
  let φ_n : ∀ n : ℤ, ((homFGFunctor U).obj (pieceFGObj 𝒳 hfin n) : Type u) →ₗ[A] (U →ₗ[A] X) :=
    fun n ↦
      { toFun := fun g : U →ₗ[A] 𝒳 n ↦ (𝒳 n).subtype.comp g
        map_add' := fun _ _ ↦ by ext u; simp
        map_smul' := fun _ _ ↦ by ext u; simp }
  let L : ApplyGradedFunctor ℛ 𝒳 hfin (homFGFunctor U) →ₗ[A] (U →ₗ[A] X) :=
    (DirectSum.toModule A ℤ (U →ₗ[A] X) φ_n).comp
      (applyGradedFunctorRawEquiv ℛ 𝒳 hfin (homFGFunctor U)).toLinearMap
  have hL_eval : ∀ (k : ℤ) (h : U →ₗ[A] 𝒳 k),
      L (applyGradedFunctorLof ℛ 𝒳 hfin (homFGFunctor U) k h) = (𝒳 k).subtype.comp h :=
    fun k h ↦ toModule_comp_rawEquiv_lof ℛ 𝒳 hfin (homFGFunctor U) φ_n k h
  exact
    { toFun := L, map_add' := map_add L
      map_smul' := fun r z ↦ by
        have hr_eq : r = ∑ m ∈ (DirectSum.decompose ℛ r).support,
            (DirectSum.decompose ℛ r m : R) := (DirectSum.sum_support_decompose ℛ r).symm
        change L (r • z) = r • L z
        rw [hr_eq, Finset.sum_smul, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rcases z with ⟨w⟩
        induction w using DirectSum.induction_on with
        | zero =>
          change L (_ • (0 : ApplyGradedFunctor ℛ 𝒳 hfin (homFGFunctor U))) =
            _ • L (0 : ApplyGradedFunctor ℛ 𝒳 hfin (homFGFunctor U))
          rw [smul_zero, map_zero, smul_zero]
        | of n g =>
          set rm := (DirectSum.decompose ℛ r m : R)
          have hrm : rm ∈ ℛ m := SetLike.coe_mem _
          change L (rm • applyGradedFunctorLof ℛ 𝒳 hfin (homFGFunctor U) n g) =
            rm • L (applyGradedFunctorLof ℛ 𝒳 hfin (homFGFunctor U) n g)
          rw [applyGradedFunctor_smul_lof ℛ 𝒳 hfin (homFGFunctor U) m hrm n ((m : ℤ) + n) rfl g,
            hL_eval, hL_eval]
          apply LinearMap.ext; intro u; rfl
        | add x y hx hy =>
          change L (_ • (⟨x⟩ + ⟨y⟩)) = _ • L (⟨x⟩ + ⟨y⟩)
          rw [smul_add, map_add, map_add, smul_add, hx, hy] }

theorem injective_homFGGradedToGlobal {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    (𝒳 : ℤ → Submodule A X) [hX : IsGradedMod ℛ 𝒳] (hfin : ∀ n : ℤ, Module.Finite A (𝒳 n))
    (U : FGModuleCat.{u} A) :
    Function.Injective (homFGGradedToGlobal ℛ 𝒳 hfin U) := by
  classical
  let _ := hX.decomposition
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨z⟩ hz
  rw [Submodule.mem_bot]
  apply ApplyGradedFunctor.ext
  refine DFinsupp.ext fun n ↦ LinearMap.ext fun u ↦ Subtype.ext ?_
  have heval : homFGGradedToGlobal ℛ 𝒳 hfin U ⟨z⟩ u = 0 := by
    rw [LinearMap.mem_ker.mp hz]; rfl
  have hsum : homFGGradedToGlobal ℛ 𝒳 hfin U ⟨z⟩ =
      ∑ k ∈ z.support, (𝒳 k).subtype.comp (z k : U →ₗ[A] 𝒳 k) := by
    rw [applyGradedFunctor_eq_sum_support ℛ 𝒳 hfin (homFGFunctor U) z, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact toModule_comp_rawEquiv_lof (M := U →ₗ[A] X) ℛ 𝒳 hfin (homFGFunctor U) _ k (z k)
  rw [hsum, LinearMap.sum_apply] at heval
  have hdec := congrArg (fun x : X ↦ (DirectSum.decompose 𝒳 x n : X)) heval
  rw [DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero,
    DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum] at hdec
  by_cases hn : n ∈ z.support
  · rw [Finset.sum_eq_single n] at hdec
    · rw [LinearMap.comp_apply, Submodule.coe_subtype,
        DirectSum.decompose_of_mem_same 𝒳 ((z n : U →ₗ[A] 𝒳 n) u).2] at hdec
      exact hdec
    · intro k _ hkn
      rw [LinearMap.comp_apply, Submodule.coe_subtype]
      exact DirectSum.decompose_of_mem_ne 𝒳 ((z k : U →ₗ[A] 𝒳 k) u).2 hkn
    · intro hnot; exact absurd hn hnot
  · rw [DFinsupp.notMem_support_iff.mp hn]; rfl

/-- **Paragraph 3.4 (`\label{fg}`)**: If `X ∈ gmod(ℛ)` and `F` is a coherent functor on `mod(A)`,
then `F(X) ∈ gmod(ℛ)`. -/
theorem inGMod_applyGradedFunctor {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InGMod ℛ 𝒳)
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} [F.Additive] [Functor.Linear A F]
    (hF : IsCoherentFunctor F) :
    let _ := hX.isGradedMod
    InGMod ℛ (applyGradedFunctorGrade ℛ 𝒳 hX.moduleFinite_grade F) := by
  let _ := hX.isGradedMod
  have : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  have : Module.Finite R X := hX.finite
  obtain ⟨U, V, _, η, hη⟩ := isCoherentFunctor_iff.mp hF
  have hV_fin : Module.Finite R (ApplyGradedFunctor ℛ 𝒳 hX.moduleFinite_grade (homFGFunctor V)) :=
    by
      classical
      obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' A V
      let embR : (V →ₗ[A] X) →ₗ[R] (Fin k → X) :=
        { toFun g i := g (p (Pi.single i 1))
          map_add' _ _ := rfl
          map_smul' _ _ := rfl }
      have hembR_inj : Function.Injective embR := by
        intro g₁ g₂ h
        ext v
        obtain ⟨w, rfl⟩ := hp v
        have hw : w = ∑ i : Fin k, w i • Pi.single i 1 := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hw, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, map_smul, map_smul]
        exact congrArg (w i • ·) (congrFun h i)
      exact Module.Finite.of_injective
        (embR.comp (homFGGradedToGlobal ℛ 𝒳 hX.moduleFinite_grade V))
        (hembR_inj.comp (injective_homFGGradedToGlobal ℛ 𝒳 hX.moduleFinite_grade V))
  exact InGMod.mk inferInstance (Module.Finite.of_surjective
    (natTransApplyGradedFunctor ℛ 𝒳 hX.moduleFinite_grade η)
    (surjective_natTransApplyGradedFunctor ℛ 𝒳 hX.moduleFinite_grade fun M ↦ (hη M).1))

end Paragraph34

end Papers.arxiv_2401_02751
