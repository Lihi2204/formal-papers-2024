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

public import Papers.arxiv_2401_02751.CoherentFunctors

/-!
# Stability of `𝔄(ℛ)` under Coherent Functors (Section 3, Theorem 3.5)

This module proves **Theorem 3.5** (`\label{coh-ar}`) of Tony J. Puthenpurakal,
*"A convenient category to study asymptotic primes and related questions"* (`arXiv:2401.02751`):

* `inCatA_applyGradedFunctor`: if `X ∈ 𝔄(ℛ)` and `F` is a coherent `A`-linear functor on
  `mod(A)`, then `F(X) ∈ 𝔄(ℛ)`.

## Source correspondence

* `main.tex`:
  * Theorem 3.5 (`\label{coh-ar}`, lines 305–425): `inCatA_applyGradedFunctor`.
-/

public section

namespace Papers.arxiv_2401_02751

open CategoryTheory DirectSum Pointwise
open scoped Papers.arxiv_2401_02751

universe u

/-! ### Functoriality identities on `ApplyGradedFunctor` -/

section FunctorialityIdentities

/-- Composition of graded `R`-linear maps commutes with `mapApplyGradedFunctor`. -/
theorem mapApplyGradedFunctor_comp {A R X Y Z : Type u}
    [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    [AddCommGroup Z] [Module R Z] [Module A Z] [IsScalarTower A R Z]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod ℛ 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    {𝒵 : ℤ → Submodule A Z} [IsGradedMod ℛ 𝒵] (hfinZ : ∀ n : ℤ, Module.Finite A (𝒵 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F]
    (f : X →ₗ[R] Y) (hf : IsGradedHom 𝒳 𝒴 f)
    (g : Y →ₗ[R] Z) (hg : IsGradedHom 𝒴 𝒵 g) :
    (mapApplyGradedFunctor ℛ hfinY hfinZ F g hg).comp
      (mapApplyGradedFunctor ℛ hfinX hfinY F f hf) =
      mapApplyGradedFunctor ℛ hfinX hfinZ F (g.comp f) (hg.comp hf) := by
  apply LinearMap.ext
  rintro ⟨z⟩
  let lhs := (mapApplyGradedFunctor ℛ hfinY hfinZ F g hg).comp
    (mapApplyGradedFunctor ℛ hfinX hfinY F f hf)
  let rhs := mapApplyGradedFunctor ℛ hfinX hfinZ F (g.comp f) (hg.comp hf)
  induction z using DirectSum.induction_on with
  | zero => exact (map_zero lhs).trans (map_zero rhs).symm
  | of n v =>
    change lhs (applyGradedFunctorLof ℛ 𝒳 hfinX F n v) =
      rhs (applyGradedFunctorLof ℛ 𝒳 hfinX F n v)
    simp only [lhs, rhs, LinearMap.comp_apply, mapApplyGradedFunctor_lof]
    have hcomp : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
          (gradedPieceLinearMap hf n) ≫
        fgHomOfLinearMap (M := pieceFGObj 𝒴 hfinY n) (N := pieceFGObj 𝒵 hfinZ n)
          (gradedPieceLinearMap hg n) =
        fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒵 hfinZ n)
          (gradedPieceLinearMap (hg.comp hf) n) := by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext; simp
    have hcomp_v : fgHomToLinearMap (F.map (fgHomOfLinearMap
          (M := pieceFGObj 𝒴 hfinY n) (N := pieceFGObj 𝒵 hfinZ n) (gradedPieceLinearMap hg n)))
        (fgHomToLinearMap (F.map (fgHomOfLinearMap
          (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n) (gradedPieceLinearMap hf n))) v) =
        fgHomToLinearMap (F.map (fgHomOfLinearMap
          (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒵 hfinZ n)
          (gradedPieceLinearMap (hg.comp hf) n))) v := by
      rw [← LinearMap.comp_apply, ← fgHomToLinearMap_comp, ← F.map_comp, hcomp]
    exact congrArg (applyGradedFunctorLof ℛ 𝒵 hfinZ F n) hcomp_v
  | add x y hx hy =>
    change lhs (⟨x⟩ + ⟨y⟩) = rhs (⟨x⟩ + ⟨y⟩)
    rw [map_add, map_add, hx, hy]

/-- Identity graded map induces the identity map on `ApplyGradedFunctor`. -/
theorem mapApplyGradedFunctor_id {A R X : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F] :
    mapApplyGradedFunctor ℛ hfinX hfinX F (LinearMap.id : X →ₗ[R] X)
      ((isGradedHom_iff 𝒳 𝒳 LinearMap.id).mpr fun _ _ hx ↦ hx) = LinearMap.id := by
  apply LinearMap.ext; rintro ⟨z⟩
  let fid := mapApplyGradedFunctor ℛ hfinX hfinX F (LinearMap.id : X →ₗ[R] X)
    ((isGradedHom_iff 𝒳 𝒳 LinearMap.id).mpr fun _ _ hx ↦ hx)
  change fid ⟨z⟩ = ⟨z⟩
  induction z using DirectSum.induction_on with
  | zero => exact map_zero fid
  | of n v =>
    change fid (applyGradedFunctorLof ℛ 𝒳 hfinX F n v) = applyGradedFunctorLof ℛ 𝒳 hfinX F n v
    simp only [fid, mapApplyGradedFunctor_lof]
    have hid : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒳 hfinX n)
        (gradedPieceLinearMap ((isGradedHom_iff 𝒳 𝒳 (LinearMap.id : X →ₗ[R] X)).mpr
          fun _ _ hx ↦ hx) n) = 𝟙 (pieceFGObj 𝒳 hfinX n) := by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext; simp
    simp [hid]
  | add x y hx hy =>
    change fid (⟨x⟩ + ⟨y⟩) = ⟨x⟩ + ⟨y⟩
    rw [map_add, hx, hy]

/-- Zero graded map induces the zero map on `ApplyGradedFunctor`. -/
theorem mapApplyGradedFunctor_zero {A R X Y : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod ℛ 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F] :
    mapApplyGradedFunctor ℛ hfinX hfinY F (0 : X →ₗ[R] Y)
      ((isGradedHom_iff 𝒳 𝒴 0).mpr fun n _ _ ↦ (𝒴 n).zero_mem) = 0 := by
  apply LinearMap.ext; rintro ⟨z⟩
  let f₀ := mapApplyGradedFunctor ℛ hfinX hfinY F (0 : X →ₗ[R] Y)
    ((isGradedHom_iff 𝒳 𝒴 0).mpr fun n _ _ ↦ (𝒴 n).zero_mem)
  change f₀ ⟨z⟩ = 0
  induction z using DirectSum.induction_on with
  | zero => exact map_zero f₀
  | of n v =>
    change f₀ (applyGradedFunctorLof ℛ 𝒳 hfinX F n v) = 0
    simp only [f₀, mapApplyGradedFunctor_lof]
    have h0 : fgHomOfLinearMap (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
        (gradedPieceLinearMap
          ((isGradedHom_iff 𝒳 𝒴 (0 : X →ₗ[R] Y)).mpr fun k _ _ ↦ (𝒴 k).zero_mem) n) = 0 := by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext; simp
    rw [h0, F.map_zero, fgHomToLinearMap_zero, LinearMap.zero_apply, map_zero]
  | add x y hx hy =>
    change f₀ (⟨x⟩ + ⟨y⟩) = 0
    rw [map_add, hx, hy, add_zero]

/-- Naturality of `natTransApplyGradedFunctor` with respect to `mapApplyGradedFunctor`. -/
theorem natTransApplyGradedFunctor_naturality {A R X Y : Type u}
    [CommRing A] [CommRing R] [Algebra A R] (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower A R Y]
    {𝒳 : ℤ → Submodule A X} [IsGradedMod ℛ 𝒳] (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {𝒴 : ℤ → Submodule A Y} [IsGradedMod ℛ 𝒴] (hfinY : ∀ n : ℤ, Module.Finite A (𝒴 n))
    {F G : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A}
    [F.Additive] [Functor.Linear A F] [G.Additive] [Functor.Linear A G]
    (η : F ⟶ G) (f : X →ₗ[R] Y) (hf : IsGradedHom 𝒳 𝒴 f) :
    (natTransApplyGradedFunctor ℛ 𝒴 hfinY η).comp
      (mapApplyGradedFunctor ℛ hfinX hfinY F f hf) =
      (mapApplyGradedFunctor ℛ hfinX hfinY G f hf).comp
        (natTransApplyGradedFunctor ℛ 𝒳 hfinX η) := by
  apply LinearMap.ext; rintro ⟨z⟩
  let lhs := (natTransApplyGradedFunctor ℛ 𝒴 hfinY η).comp
    (mapApplyGradedFunctor ℛ hfinX hfinY F f hf)
  let rhs := (mapApplyGradedFunctor ℛ hfinX hfinY G f hf).comp
    (natTransApplyGradedFunctor ℛ 𝒳 hfinX η)
  induction z using DirectSum.induction_on with
  | zero => exact (map_zero lhs).trans (map_zero rhs).symm
  | of n v =>
    change lhs (applyGradedFunctorLof ℛ 𝒳 hfinX F n v) =
      rhs (applyGradedFunctorLof ℛ 𝒳 hfinX F n v)
    simp only [lhs, rhs, LinearMap.comp_apply, mapApplyGradedFunctor_lof,
      natTransApplyGradedFunctor_lof]
    have hnat := η.naturality (fgHomOfLinearMap
      (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n) (gradedPieceLinearMap hf n))
    have hnat_v : fgHomToLinearMap (η.app (pieceFGObj 𝒴 hfinY n))
          (fgHomToLinearMap (F.map (fgHomOfLinearMap
            (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
            (gradedPieceLinearMap hf n))) v) =
        fgHomToLinearMap (G.map (fgHomOfLinearMap
          (M := pieceFGObj 𝒳 hfinX n) (N := pieceFGObj 𝒴 hfinY n)
          (gradedPieceLinearMap hf n)))
          (fgHomToLinearMap (η.app (pieceFGObj 𝒳 hfinX n)) v) := by
      simpa only [fgHomToLinearMap_comp, LinearMap.comp_apply] using
        congrArg (fun α ↦ fgHomToLinearMap α v) hnat
    exact congrArg (applyGradedFunctorLof ℛ 𝒴 hfinY G n) hnat_v
  | add x y hx hy =>
    change lhs (⟨x⟩ + ⟨y⟩) = rhs (⟨x⟩ + ⟨y⟩)
    rw [map_add, map_add, hx, hy]

/-- Restriction of scalars along a graded `A`-algebra map `φ : R →ₐ[A] S` commutes with
`ApplyGradedFunctor` up to a canonical graded `R`-linear isomorphism. -/
noncomputable def restrictApplyGradedFunctorEquiv {A R S N : Type u}
    [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] {𝒮 : ℕ → Submodule A S} [GradedAlgebra 𝒮]
    (φ : R →ₐ[A] S) (hφ : ∀ m : ℕ, ∀ r ∈ ℛ m, φ r ∈ 𝒮 m)
    [AddCommGroup N] [Module S N] [Module A N] [IsScalarTower A S N]
    {𝒩 : ℤ → Submodule A N} [hNS : IsGradedMod 𝒮 𝒩] (hfinN : ∀ n : ℤ, Module.Finite A (𝒩 n))
    (F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A) [F.Additive] [Functor.Linear A F] :
    let _ : Module R N := Module.compHom N φ.toRingHom
    let _ : IsScalarTower A R N := scalarTower_of_algHom φ
    let _ : IsGradedMod ℛ 𝒩 :=
      ⟨hNS.isInternal, ⟨fun m n r x hr hx ↦
        @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ N _ _ _ _ 𝒮 𝒩 hNS.graded_smul m n
          (φ r) x (hφ m r hr) hx⟩⟩
    let _ : Module R (ApplyGradedFunctor 𝒮 𝒩 hfinN F) :=
      Module.compHom (ApplyGradedFunctor 𝒮 𝒩 hfinN F) φ.toRingHom
    ApplyGradedFunctor ℛ 𝒩 hfinN F ≃ₗ[R] ApplyGradedFunctor 𝒮 𝒩 hfinN F := by
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N := scalarTower_of_algHom φ
  let _ : IsGradedMod ℛ 𝒩 :=
    ⟨hNS.isInternal, ⟨fun m n r x hr hx ↦
      @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ N _ _ _ _ 𝒮 𝒩 hNS.graded_smul m n
        (φ r) x (hφ m r hr) hx⟩⟩
  let _ : Module R (ApplyGradedFunctor 𝒮 𝒩 hfinN F) :=
    Module.compHom (ApplyGradedFunctor 𝒮 𝒩 hfinN F) φ.toRingHom
  let hid_gr : IsGradedHom 𝒩 𝒩 (LinearMap.id : N →ₗ[R] N) :=
    (isGradedHom_iff 𝒩 𝒩 LinearMap.id).mpr fun _ _ hx ↦ hx
  let fwd := mapApplyGradedFunctorAlong φ hφ hfinN hfinN F LinearMap.id hid_gr
  have hraw : ∀ z : ApplyGradedFunctor ℛ 𝒩 hfinN F, (fwd z).raw = z.raw := by
    rintro ⟨w⟩
    induction w using DirectSum.induction_on with
    | zero => change (fwd 0).raw = 0; rw [map_zero]; rfl
    | of n v =>
      have hlof : fwd (applyGradedFunctorLof ℛ 𝒩 hfinN F n v) =
          applyGradedFunctorLof 𝒮 𝒩 hfinN F n v := by
        have h1 : fwd (applyGradedFunctorLof ℛ 𝒩 hfinN F n v) =
            applyGradedFunctorLof 𝒮 𝒩 hfinN F n
              (fgHomToLinearMap (F.map (fgHomOfLinearMap
                (M := pieceFGObj 𝒩 hfinN n) (N := pieceFGObj 𝒩 hfinN n)
                (gradedPieceLinearMap hid_gr n))) v) :=
          toModule_comp_rawEquiv_lof (M := ApplyGradedFunctor 𝒮 𝒩 hfinN F) ℛ 𝒩 hfinN F _ n v
        rw [h1]
        have hid : fgHomOfLinearMap (M := pieceFGObj 𝒩 hfinN n) (N := pieceFGObj 𝒩 hfinN n)
            (gradedPieceLinearMap hid_gr n) = 𝟙 (pieceFGObj 𝒩 hfinN n) := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext; simp
        simp [hid]
      exact congrArg ApplyGradedFunctor.raw hlof
    | add x y hx hy =>
      change (fwd (⟨x⟩ + ⟨y⟩)).raw = x + y
      rw [map_add, ApplyGradedFunctor.raw_add, hx, hy]
  have hinv_fwd : ∀ z : ApplyGradedFunctor 𝒮 𝒩 hfinN F, fwd ⟨z.raw⟩ = z :=
    fun z ↦ ApplyGradedFunctor.ext (hraw ⟨z.raw⟩)
  exact LinearEquiv.ofLinearMap fwd
    { toFun z := ⟨z.raw⟩
      map_add' _ _ := rfl
      map_smul' r z := ApplyGradedFunctor.ext (by
        rw [RingHom.id_apply, ← hraw (r • ⟨z.raw⟩), map_smul, hinv_fwd z]) }
    (LinearMap.ext hinv_fwd)
    (LinearMap.ext fun z ↦ ApplyGradedFunctor.ext (hraw z))

end FunctorialityIdentities

/-! ### Left-exactness of `h_U` and cokernel finiteness on graded short exact sequences -/

section HomShortExact

/-- Representable functors `h_U` preserve injectivity and exactness on graded `R`-modules. -/
private lemma homFGFunctor_leftExact {A R M N X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    (ℛ : ℕ → Submodule A R) [GradedAlgebra ℛ]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N} {𝒳 : ℤ → Submodule A X}
    [IsGradedMod ℛ ℳ] [IsGradedMod ℛ 𝒩] [IsGradedMod ℛ 𝒳]
    (hfinM : ∀ n : ℤ, Module.Finite A (ℳ n))
    (hfinN : ∀ n : ℤ, Module.Finite A (𝒩 n))
    (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {ι : M →ₗ[R] N} {π : N →ₗ[R] X}
    (hι_gr : IsGradedHom ℳ 𝒩 ι) (hπ_gr : IsGradedHom 𝒩 𝒳 π)
    (hι_inj : Function.Injective ι) (hex : Function.Exact ι π) (U : FGModuleCat.{u} A) :
    let ιU := mapApplyGradedFunctor ℛ hfinM hfinN (homFGFunctor U) ι hι_gr
    let πU := mapApplyGradedFunctor ℛ hfinN hfinX (homFGFunctor U) π hπ_gr
    Function.Injective ιU ∧ Function.Exact ιU πU := by
  classical
  set ιU := mapApplyGradedFunctor ℛ hfinM hfinN (homFGFunctor U) ι hι_gr
  set πU := mapApplyGradedFunctor ℛ hfinN hfinX (homFGFunctor U) π hπ_gr
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨z⟩ hz
    rw [Submodule.mem_bot]
    apply ApplyGradedFunctor.ext
    refine DFinsupp.ext fun n ↦ LinearMap.ext fun u ↦ ?_
    have hcomp_zero : (ιU ⟨z⟩).raw n = 0 := by rw [LinearMap.mem_ker.mp hz]; rfl
    rw [applyGradedFunctor_eq_sum_support ℛ ℳ hfinM (homFGFunctor U) z, map_sum,
      raw_finset_sum, DFinsupp.finsetSum_apply] at hcomp_zero
    by_cases hn : n ∈ z.support
    · rw [Finset.sum_eq_single n] at hcomp_zero
      · rw [mapApplyGradedFunctor_lof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
          DirectSum.of_eq_same] at hcomp_zero
        have h0 : gradedPieceLinearMap hι_gr n (z n u) = 0 := by
          simpa using congrArg (fun f : U →ₗ[A] 𝒩 n ↦ f u) hcomp_zero
        change z n u = 0
        exact injective_gradedPieceLinearMap hι_gr hι_inj n (by rw [h0, map_zero])
      · intro k _ hkn
        rw [mapApplyGradedFunctor_lof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]
      · intro hnot; exact absurd hn hnot
    · rw [DFinsupp.notMem_support_iff.mp hn]; rfl
  · rintro ⟨z⟩
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hz_n : ∀ n : ℤ, (gradedPieceLinearMap hπ_gr n).comp (z n) = 0 := by
        intro n
        have hcomp_zero : (πU ⟨z⟩).raw n = 0 := by rw [hz]; rfl
        rw [applyGradedFunctor_eq_sum_support ℛ 𝒩 hfinN (homFGFunctor U) z, map_sum,
          raw_finset_sum, DFinsupp.finsetSum_apply] at hcomp_zero
        by_cases hn : n ∈ z.support
        · rw [Finset.sum_eq_single n] at hcomp_zero
          · rwa [mapApplyGradedFunctor_lof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
              DirectSum.of_eq_same] at hcomp_zero
          · intro k _ hkn
            rw [mapApplyGradedFunctor_lof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]
          · intro hnot; exact absurd hn hnot
        · rw [DFinsupp.notMem_support_iff.mp hn]; ext u; simp
      have hlift_n : ∀ n : ℤ, ∃ g_n : U →ₗ[A] ℳ n,
          (gradedPieceLinearMap hι_gr n).comp g_n = z n := by
        intro n
        have hker_le : LinearMap.range (z n) ≤ LinearMap.ker (gradedPieceLinearMap hπ_gr n) := by
          rintro _ ⟨u, rfl⟩; exact LinearMap.congr_fun (hz_n n) u
        have hrange_eq :=
          LinearMap.exact_iff.mp (exact_gradedPieceLinearMap (ℛ := ℛ) hι_gr hπ_gr hex n)
        let eι := LinearEquiv.ofInjective (gradedPieceLinearMap hι_gr n)
          (injective_gradedPieceLinearMap hι_gr hι_inj n)
        let cod : U →ₗ[A] LinearMap.range (gradedPieceLinearMap hι_gr n) :=
          (z n).codRestrict _ fun u ↦ hrange_eq ▸ hker_le ⟨u, rfl⟩
        refine ⟨eι.symm.toLinearMap.comp cod, LinearMap.ext fun u ↦ ?_⟩
        simp [eι, cod]
      choose g_fn hg_fn using hlift_n
      refine ⟨∑ n ∈ z.support, applyGradedFunctorLof ℛ ℳ hfinM (homFGFunctor U) n (g_fn n), ?_⟩
      rw [map_sum, applyGradedFunctor_eq_sum_support ℛ 𝒩 hfinN (homFGFunctor U) z]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mapApplyGradedFunctor_lof]
      exact congrArg (applyGradedFunctorLof ℛ 𝒩 hfinN (homFGFunctor U) n) (hg_fn n)
    · rintro ⟨w, hw⟩
      rw [← hw]
      change (πU.comp ιU) w = 0
      rw [mapApplyGradedFunctor_comp]
      have h0 : π.comp ι = 0 := LinearMap.ext fun m ↦ hex.apply_apply_eq_zero m
      have h0_eq : mapApplyGradedFunctor ℛ hfinM hfinX (homFGFunctor U) (π.comp ι)
          (hπ_gr.comp hι_gr) =
          mapApplyGradedFunctor ℛ hfinM hfinX (homFGFunctor U) 0
            ((isGradedHom_iff ℳ 𝒳 0).mpr fun n _ _ ↦ (𝒳 n).zero_mem) := by
        congr 1
      rw [h0_eq, mapApplyGradedFunctor_zero]
      rfl

/-- When `M ∈ gmod(ℛ)` and `0 → M →^ι N →^π X → 0` is exact, `coker(h_U(π)) ∈ gmod(ℛ)`. -/
private lemma homFGFunctor_shortExact_coker_inGMod {A R M N X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N} {𝒳 : ℤ → Submodule A X}
    (hM : InGMod ℛ ℳ) [IsGradedMod ℛ 𝒩] [IsGradedMod ℛ 𝒳]
    (hfinN : ∀ n : ℤ, Module.Finite A (𝒩 n)) (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {ι : M →ₗ[R] N} {π : N →ₗ[R] X}
    (hι_gr : IsGradedHom ℳ 𝒩 ι) (hπ_gr : IsGradedHom 𝒩 𝒳 π)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hex : Function.Exact ι π) (U : FGModuleCat.{u} A) :
    let _ := hM.isGradedMod
    let πU := mapApplyGradedFunctor ℛ hfinN hfinX (homFGFunctor U) π hπ_gr
    InGMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX (homFGFunctor U))
      (LinearMap.range πU)) := by
  classical
  let _ := hM.isGradedMod
  have : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  let hfinM := hM.moduleFinite_grade
  set πU := mapApplyGradedFunctor ℛ hfinN hfinX (homFGFunctor U) π hπ_gr
  have hπU_gr : IsGradedHom (applyGradedFunctorGrade ℛ 𝒩 hfinN (homFGFunctor U))
      (applyGradedFunctorGrade ℛ 𝒳 hfinX (homFGFunctor U)) πU :=
    isGradedHom_mapApplyGradedFunctor ℛ hfinN hfinX (homFGFunctor U) π hπ_gr
  have hrange_hom := IsHomogeneousSubmodule.range (ℛ := ℛ) hπU_gr
  have : IsGradedMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX (homFGFunctor U))
      (LinearMap.range πU)) :=
    isGradedMod_quotientGrade (ℛ := ℛ) hrange_hom
  obtain ⟨a, ε, hε_surj⟩ := Module.Finite.exists_fin' A U
  let K_sub : Submodule A (Fin a → A) := LinearMap.ker ε
  let K_fg : FGModuleCat.{u} A := FGModuleCat.of A K_sub
  let F_fg : FGModuleCat.{u} A := FGModuleCat.of A (Fin a → A)
  let j_hom : homFGFunctor F_fg ⟶ homFGFunctor K_fg := homFGNatTrans K_sub.subtype
  let jM := natTransApplyGradedFunctor ℛ ℳ hfinM j_hom
  have hKM_gmod : InGMod ℛ (applyGradedFunctorGrade ℛ ℳ hfinM (homFGFunctor K_fg)) :=
    inGMod_applyGradedFunctor hM
      (isRepresentableFunctor_iff.mpr ⟨K_fg, ⟨Iso.refl _⟩⟩).isCoherentFunctor
  let Q_M := ApplyGradedFunctor ℛ ℳ hfinM (homFGFunctor K_fg) ⧸ LinearMap.range jM
  have : Module.Finite R (ApplyGradedFunctor ℛ ℳ hfinM (homFGFunctor K_fg)) := hKM_gmod.finite
  have : Module.Finite R Q_M :=
    Module.Finite.of_surjective (LinearMap.range jM).mkQ (Submodule.mkQ_surjective _)
  let ι_n := fun n : ℤ ↦ gradedPieceLinearMap hι_gr n
  let π_n := fun n : ℤ ↦ gradedPieceLinearMap hπ_gr n
  have hι_n_inj : ∀ n : ℤ, Function.Injective (ι_n n) :=
    fun n ↦ injective_gradedPieceLinearMap hι_gr hι_inj n
  have hπ_n_surj : ∀ n : ℤ, Function.Surjective (π_n n) :=
    fun n ↦ surjective_gradedPieceLinearMap (ℛ := ℛ) hπ_gr hπ_surj n
  have hex_n : ∀ n : ℤ, Function.Exact (ι_n n) (π_n n) :=
    fun n ↦ exact_gradedPieceLinearMap (ℛ := ℛ) hι_gr hπ_gr hex n
  let s_n : ∀ n : ℤ, 𝒳 n → 𝒩 n := fun n ↦ Function.surjInv (hπ_n_surj n)
  have hs_n : ∀ (n : ℤ) (x : 𝒳 n), π_n n (s_n n x) = x :=
    fun n x ↦ Function.surjInv_eq (hπ_n_surj n) x
  let liftFree : ∀ (n : ℤ), (U →ₗ[A] 𝒳 n) → ((Fin a → A) →ₗ[A] 𝒩 n) := fun n g ↦
    { toFun w := ∑ i : Fin a, w i • s_n n (g (ε (Pi.single i 1)))
      map_add' w₁ w₂ := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' c w := by simp [Finset.smul_sum, mul_smul] }
  have hliftFree_spec : ∀ (n : ℤ) (g : U →ₗ[A] 𝒳 n) (w : Fin a → A),
      π_n n (liftFree n g w) = g (ε w) := by
    intro n g w
    have hw : w = ∑ i : Fin a, w i • Pi.single i 1 := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum, map_sum]
    simp only [liftFree, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hs_n]
  let kerLift : ∀ (n : ℤ) (g : U →ₗ[A] 𝒳 n) (L : (Fin a → A) →ₗ[A] 𝒩 n),
      (∀ w, π_n n (L w) = g (ε w)) → (K_sub →ₗ[A] ℳ n) := fun n g L hL ↦
    let eι := LinearEquiv.ofInjective (ι_n n) (hι_n_inj n)
    eι.symm.toLinearMap.comp ((L.comp K_sub.subtype).codRestrict _ fun k ↦ by
      rw [← LinearMap.exact_iff.mp (hex_n n), LinearMap.mem_ker]
      change π_n n (L k.1) = 0
      rw [hL k.1, LinearMap.mem_ker.mp k.2, map_zero])
  have hkerLift_spec : ∀ (n : ℤ) (g : U →ₗ[A] 𝒳 n) (L : (Fin a → A) →ₗ[A] 𝒩 n)
      (hL : ∀ w, π_n n (L w) = g (ε w)) (k : K_sub),
      ι_n n (kerLift n g L hL k) = L k.1 := by
    intro n g L hL k
    simp [kerLift]
  have hδ_indep : ∀ (n : ℤ) (g : U →ₗ[A] 𝒳 n) (L₁ L₂ : (Fin a → A) →ₗ[A] 𝒩 n)
      (hL₁ : ∀ w, π_n n (L₁ w) = g (ε w)) (hL₂ : ∀ w, π_n n (L₂ w) = g (ε w)),
      (LinearMap.range jM).mkQ
        (applyGradedFunctorLof ℛ ℳ hfinM (homFGFunctor K_fg) n (kerLift n g L₁ hL₁)) =
      (LinearMap.range jM).mkQ
        (applyGradedFunctorLof ℛ ℳ hfinM (homFGFunctor K_fg) n (kerLift n g L₂ hL₂)) := by
    intro n g L₁ L₂ hL₁ hL₂
    let eι := LinearEquiv.ofInjective (ι_n n) (hι_n_inj n)
    let cod_sub := (L₁ - L₂).codRestrict (LinearMap.range (ι_n n)) fun w ↦ by
      rw [← LinearMap.exact_iff.mp (hex_n n), LinearMap.mem_ker, LinearMap.sub_apply,
        map_sub, hL₁ w, hL₂ w, sub_self]
    let h : (Fin a → A) →ₗ[A] ℳ n := eι.symm.toLinearMap.comp cod_sub
    have hh : ∀ w : Fin a → A, ι_n n (h w) = L₁ w - L₂ w := fun w ↦ by
      simp [h, eι, cod_sub]
    have hdiff : kerLift n g L₁ hL₁ - kerLift n g L₂ hL₂ = h.comp K_sub.subtype := by
      apply LinearMap.ext; intro k
      apply hι_n_inj n
      change ι_n n (kerLift n g L₁ hL₁ k - kerLift n g L₂ hL₂ k) = ι_n n (h k.1)
      rw [map_sub, hkerLift_spec n g L₁ hL₁ k, hkerLift_spec n g L₂ hL₂ k, hh k.1]
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← LinearMap.map_sub (applyGradedFunctorLof ℛ ℳ hfinM (homFGFunctor K_fg) n), hdiff]
    exact ⟨applyGradedFunctorLof ℛ ℳ hfinM (homFGFunctor F_fg) n h,
      natTransApplyGradedFunctor_lof ℛ ℳ hfinM j_hom n h⟩
  let δ_piece : ∀ n : ℤ, (U →ₗ[A] 𝒳 n) →ₗ[A] Q_M := fun n ↦
    { toFun g := (LinearMap.range jM).mkQ
        (applyGradedFunctorLof ℛ ℳ hfinM (homFGFunctor K_fg) n
          (kerLift n g (liftFree n g) (hliftFree_spec n g)))
      map_add' g₁ g₂ := by
        let L := liftFree n g₁ + liftFree n g₂
        have hL : ∀ w, π_n n (L w) = (g₁ + g₂) (ε w) := fun w ↦ by
          simp [L, hliftFree_spec n g₁ w, hliftFree_spec n g₂ w]
        rw [hδ_indep n (g₁ + g₂) (liftFree n (g₁ + g₂)) L (hliftFree_spec n _) hL]
        have hsum : kerLift n (g₁ + g₂) L hL =
            kerLift n g₁ (liftFree n g₁) (hliftFree_spec n g₁) +
              kerLift n g₂ (liftFree n g₂) (hliftFree_spec n g₂) := by
          apply LinearMap.ext; intro k
          apply hι_n_inj n
          have h1 := hkerLift_spec n (g₁ + g₂) L hL k
          have h2 := hkerLift_spec n g₁ (liftFree n g₁) (hliftFree_spec n g₁) k
          have h3 := hkerLift_spec n g₂ (liftFree n g₂) (hliftFree_spec n g₂) k
          rw [LinearMap.add_apply, map_add]
          exact h1.trans (h2.symm ▸ h3.symm ▸ rfl)
        rw [hsum, map_add, map_add]
      map_smul' c g := by
        let L := c • liftFree n g
        have hL : ∀ w, π_n n (L w) = (c • g) (ε w) := fun w ↦ by
          simp [L, hliftFree_spec n g w]
        rw [hδ_indep n (c • g) (liftFree n (c • g)) L (hliftFree_spec n _) hL]
        have hsmul : kerLift n (c • g) L hL =
            c • kerLift n g (liftFree n g) (hliftFree_spec n g) := by
          apply LinearMap.ext; intro k
          apply hι_n_inj n
          have h1 := hkerLift_spec n (c • g) L hL k
          have h2 := hkerLift_spec n g (liftFree n g) (hliftFree_spec n g) k
          rw [LinearMap.smul_apply, map_smul]
          exact h1.trans (congrArg (c • ·) h2.symm)
        rw [RingHom.id_apply, hsmul, map_smul, ← algebraMap_smul R c,
          ← algebraMap_smul R c ((LinearMap.range jM).mkQ _), map_smul] }
  let δ_A : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U) →ₗ[A] Q_M :=
    (DirectSum.toModule A ℤ Q_M δ_piece).comp
      (applyGradedFunctorRawEquiv ℛ 𝒳 hfinX (homFGFunctor U)).toLinearMap
  have hδ_lof : ∀ (n : ℤ) (g : U →ₗ[A] 𝒳 n),
      δ_A (applyGradedFunctorLof ℛ 𝒳 hfinX (homFGFunctor U) n g) = δ_piece n g :=
    fun n g ↦ toModule_comp_rawEquiv_lof ℛ 𝒳 hfinX (homFGFunctor U) δ_piece n g
  let δ : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U) →ₗ[R] Q_M :=
    { toFun := δ_A
      map_add' := map_add δ_A
      map_smul' := fun r z ↦ by
        have hr_eq : r = ∑ m ∈ (DirectSum.decompose ℛ r).support,
            (DirectSum.decompose ℛ r m : R) := (DirectSum.sum_support_decompose ℛ r).symm
        change δ_A (r • z) = r • δ_A z
        rw [hr_eq, Finset.sum_smul, map_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rcases z with ⟨w⟩
        induction w using DirectSum.induction_on with
        | zero =>
          change δ_A (_ • (0 : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U))) =
            _ • δ_A (0 : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U))
          rw [smul_zero, map_zero, smul_zero]
        | of n g =>
          set rm := (DirectSum.decompose ℛ r m : R)
          have hrm : rm ∈ ℛ m := SetLike.coe_mem _
          change δ_A (rm • applyGradedFunctorLof ℛ 𝒳 hfinX (homFGFunctor U) n g) =
            rm • δ_A (applyGradedFunctorLof ℛ 𝒳 hfinX (homFGFunctor U) n g)
          rw [applyGradedFunctor_smul_lof ℛ 𝒳 hfinX (homFGFunctor U) m hrm n ((m : ℤ) + n) rfl g,
            hδ_lof, hδ_lof]
          let g' : U →ₗ[A] 𝒳 ((m : ℤ) + n) :=
            (homogSmulIdx ℛ 𝒳 m n ((m : ℤ) + n) rfl ⟨rm, hrm⟩).comp g
          let L' : (Fin a → A) →ₗ[A] 𝒩 ((m : ℤ) + n) :=
            (homogSmulIdx ℛ 𝒩 m n ((m : ℤ) + n) rfl ⟨rm, hrm⟩).comp (liftFree n g)
          have hL' : ∀ w, π_n ((m : ℤ) + n) (L' w) = g' (ε w) := by
            intro w
            apply Subtype.ext
            simp only [π_n, coe_gradedPieceLinearMap_apply]
            change π (rm • (liftFree n g w).1) = rm • (g (ε w)).1
            rw [map_smul]
            have hpw : π (liftFree n g w).1 = (g (ε w)).1 := by
              have h0 := congrArg Subtype.val (hliftFree_spec n g w)
              rwa [coe_gradedPieceLinearMap_apply] at h0
            exact congrArg (rm • ·) hpw
          change δ_piece ((m : ℤ) + n) g' = rm • δ_piece n g
          dsimp only [δ_piece, LinearMap.coe_mk, AddHom.coe_mk]
          rw [hδ_indep ((m : ℤ) + n) g' (liftFree ((m : ℤ) + n) g') L'
            (hliftFree_spec _ _) hL', ← map_smul,
            applyGradedFunctor_smul_lof ℛ ℳ hfinM (homFGFunctor K_fg) m hrm n ((m : ℤ) + n) rfl _]
          have hd_eq : kerLift ((m : ℤ) + n) g' L' hL' =
              (homogSmulIdx ℛ ℳ m n ((m : ℤ) + n) rfl ⟨rm, hrm⟩).comp
                (kerLift n g (liftFree n g) (hliftFree_spec n g)) := by
            apply LinearMap.ext; intro k
            apply hι_n_inj ((m : ℤ) + n)
            apply Subtype.ext
            have h1 := congrArg Subtype.val (hkerLift_spec ((m : ℤ) + n) g' L' hL' k)
            have h2 := congrArg Subtype.val
              (hkerLift_spec n g (liftFree n g) (hliftFree_spec n g) k)
            simp only [ι_n, coe_gradedPieceLinearMap_apply] at h1 h2 ⊢
            change ι (kerLift ((m : ℤ) + n) g' L' hL' k).1 =
              ι (rm • (kerLift n g (liftFree n g) (hliftFree_spec n g) k).1)
            rw [map_smul]
            exact h1.trans (congrArg (rm • ·) h2.symm)
          rw [hd_eq]
          rfl
        | add x y hx hy =>
          change δ_A (_ • (⟨x⟩ + ⟨y⟩)) = _ • δ_A (⟨x⟩ + ⟨y⟩)
          rw [smul_add, map_add, map_add, smul_add, hx, hy] }
  have hrange_le_ker : LinearMap.range πU ≤ LinearMap.ker δ := by
    rintro _ ⟨⟨w⟩, rfl⟩
    rw [LinearMap.mem_ker]
    induction w using DirectSum.induction_on with
    | zero => change δ (πU 0) = 0; rw [map_zero, map_zero]
    | of n f =>
      change δ (πU (applyGradedFunctorLof ℛ 𝒩 hfinN (homFGFunctor U) n f)) = 0
      rw [mapApplyGradedFunctor_lof]
      change δ_A (applyGradedFunctorLof ℛ 𝒳 hfinX (homFGFunctor U) n ((π_n n).comp f)) = 0
      rw [hδ_lof]
      dsimp only [δ_piece, LinearMap.coe_mk, AddHom.coe_mk]
      have hLf : ∀ w, π_n n (f (ε w)) = ((π_n n).comp f) (ε w) := fun _ ↦ rfl
      rw [hδ_indep n ((π_n n).comp f) (liftFree n _) (f.comp ε) (hliftFree_spec n _) hLf]
      have hd0 : kerLift n ((π_n n).comp f) (f.comp ε) hLf = 0 := by
        apply LinearMap.ext; intro k
        apply hι_n_inj n
        have h1 := hkerLift_spec n ((π_n n).comp f) (f.comp ε) hLf k
        rw [LinearMap.zero_apply, map_zero]
        refine h1.trans ?_
        change f (ε k.1) = 0
        rw [LinearMap.mem_ker.mp k.2, map_zero]
      rw [hd0, map_zero, map_zero]
    | add x y hx hy =>
      change δ (πU (⟨x⟩ + ⟨y⟩)) = 0
      rw [map_add, map_add, hx, hy, add_zero]
  have hker_le_range : LinearMap.ker δ ≤ LinearMap.range πU := by
    rintro ⟨z⟩ hz
    rw [LinearMap.mem_ker] at hz
    have hsum_eq : δ ⟨z⟩ = (LinearMap.range jM).mkQ
        (∑ n ∈ z.support, applyGradedFunctorLof ℛ ℳ hfinM (homFGFunctor K_fg) n
          (kerLift n (z n) (liftFree n (z n)) (hliftFree_spec n (z n)))) := by
      change δ_A ⟨z⟩ = _
      rw [applyGradedFunctor_eq_sum_support ℛ 𝒳 hfinX (homFGFunctor U) z, map_sum, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ hδ_lof n (z n)
    rw [hsum_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    rcases hz with ⟨⟨w⟩, hw⟩
    have hjM_raw : ∀ n : ℤ, (jM ⟨w⟩).raw n = (w n).comp K_sub.subtype := by
      intro n
      rw [applyGradedFunctor_eq_sum_support ℛ ℳ hfinM (homFGFunctor F_fg) w, map_sum,
        raw_finset_sum, DFinsupp.finsetSum_apply]
      by_cases hn : n ∈ w.support
      · rw [Finset.sum_eq_single n]
        · rw [natTransApplyGradedFunctor_lof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
            DirectSum.of_eq_same]
          rfl
        · intro k _ hkn
          rw [natTransApplyGradedFunctor_lof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]
        · intro hnot; exact absurd hn hnot
      · rw [DFinsupp.notMem_support_iff.mp hn]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).trans (by ext; simp)
        have hnk : n ≠ k := fun h ↦ hn (h ▸ hk)
        rw [natTransApplyGradedFunctor_lof, raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ hnk]
    have hex_f : ∀ n ∈ z.support, ∃ f_n : U →ₗ[A] 𝒩 n, (π_n n).comp f_n = z n := by
      intro n hn
      have hcoord := congrArg (fun u ↦ u.raw n) hw.symm
      rw [raw_finset_sum, DFinsupp.finsetSum_apply, Finset.sum_eq_single n] at hcoord
      · rw [raw_applyGradedFunctorLof, DirectSum.lof_eq_of, DirectSum.of_eq_same,
          hjM_raw n] at hcoord
        let L' : (Fin a → A) →ₗ[A] 𝒩 n := liftFree n (z n) - (ι_n n).comp (w n)
        have hL'_ker : K_sub ≤ LinearMap.ker L' := by
          intro k hk
          rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
          have h1 := hkerLift_spec n (z n) (liftFree n (z n)) (hliftFree_spec n (z n)) ⟨k, hk⟩
          rw [hcoord] at h1
          exact h1.symm
        let eε := LinearEquiv.ofBijective (K_sub.liftQ ε le_rfl)
          ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' K_sub ε rfl),
           fun u ↦ let ⟨v, hv⟩ := hε_surj u; ⟨K_sub.mkQ v, hv⟩⟩
        let f_n : U →ₗ[A] 𝒩 n := (K_sub.liftQ L' hL'_ker).comp eε.symm.toLinearMap
        have hf_ε : ∀ v : Fin a → A, f_n (ε v) = L' v := by
          intro v
          have hv : eε (K_sub.mkQ v) = ε v := rfl
          rw [← hv]
          change K_sub.liftQ L' hL'_ker (eε.symm (eε (K_sub.mkQ v))) = L' v
          rw [eε.symm_apply_apply]
          rfl
        refine ⟨f_n, LinearMap.ext fun u ↦ ?_⟩
        obtain ⟨v, rfl⟩ := hε_surj u
        change π_n n (f_n (ε v)) = z n (ε v)
        rw [hf_ε v, LinearMap.sub_apply, map_sub, hliftFree_spec n (z n) v]
        have h0 : π_n n (ι_n n (w n v)) = 0 := (hex_n n).apply_apply_eq_zero (w n v)
        change z n (ε v) - π_n n (ι_n n (w n v)) = z n (ε v)
        rw [h0, sub_zero]
      · intro k _ hkn
        rw [raw_applyGradedFunctorLof, DirectSum.lof_eq_of,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hkn)]
      · intro hnot; exact absurd hn hnot
    let f_fn : ∀ n : ℤ, U →ₗ[A] 𝒩 n := fun n ↦
      if hn : n ∈ z.support then Classical.choose (hex_f n hn) else 0
    refine ⟨∑ n ∈ z.support, applyGradedFunctorLof ℛ 𝒩 hfinN (homFGFunctor U) n (f_fn n), ?_⟩
    rw [map_sum, applyGradedFunctor_eq_sum_support ℛ 𝒳 hfinX (homFGFunctor U) z]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mapApplyGradedFunctor_lof]
    have hfn_eq : (π_n n).comp (f_fn n) = z n := by
      simp only [f_fn, dite_eq_left hn]
      exact Classical.choose_spec (hex_f n hn)
    exact congrArg (applyGradedFunctorLof ℛ 𝒳 hfinX (homFGFunctor U) n) hfn_eq
  let δ_bar := (LinearMap.range πU).liftQ δ hrange_le_ker
  have hδ_bar_inj : Function.Injective δ_bar := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    exact hker_le_range
  exact InGMod.mk inferInstance (Module.Finite.of_injective δ_bar hδ_bar_inj)

end HomShortExact

/-! ### Theorem 3.5 (`\label{coh-ar}`): Coherent functors preserve `𝔄(ℛ)` -/

section Theorem35

/-- If `0 → M →^ι N →^π X → 0` is exact with `M ∈ gmod(ℛ)` and `F` is coherent, then both
`ker(F(π))` and `coker(F(π))` lie in `gmod(ℛ)`. -/
private lemma coherent_shortExact_left_inGMod {A R M N X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {ℳ : ℤ → Submodule A M} {𝒩 : ℤ → Submodule A N} {𝒳 : ℤ → Submodule A X}
    (hM : InGMod ℛ ℳ) [IsGradedMod ℛ 𝒩] [IsGradedMod ℛ 𝒳]
    (hfinN : ∀ n : ℤ, Module.Finite A (𝒩 n)) (hfinX : ∀ n : ℤ, Module.Finite A (𝒳 n))
    {ι : M →ₗ[R] N} {π : N →ₗ[R] X}
    (hι_gr : IsGradedHom ℳ 𝒩 ι) (hπ_gr : IsGradedHom 𝒩 𝒳 π)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π)
    (hex : Function.Exact ι π)
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} [F.Additive] [Functor.Linear A F]
    (hF : IsCoherentFunctor F) :
    let πF := mapApplyGradedFunctor ℛ hfinN hfinX F π hπ_gr
    InGMod ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒩 hfinN F) (LinearMap.ker πF)) ∧
      InGMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX F) (LinearMap.range πF)) := by
  classical
  let _ := hM.isGradedMod
  have : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  let hfinM := hM.moduleFinite_grade
  obtain ⟨U, V, θ, η, hη⟩ := isCoherentFunctor_iff.mp hF
  set ιU := mapApplyGradedFunctor ℛ hfinM hfinN (homFGFunctor U) ι hι_gr
  set πU := mapApplyGradedFunctor ℛ hfinN hfinX (homFGFunctor U) π hπ_gr
  set ιV := mapApplyGradedFunctor ℛ hfinM hfinN (homFGFunctor V) ι hι_gr
  set πV := mapApplyGradedFunctor ℛ hfinN hfinX (homFGFunctor V) π hπ_gr
  set ιF := mapApplyGradedFunctor ℛ hfinM hfinN F ι hι_gr
  set πF := mapApplyGradedFunctor ℛ hfinN hfinX F π hπ_gr
  set θN := natTransApplyGradedFunctor ℛ 𝒩 hfinN θ
  set θX := natTransApplyGradedFunctor ℛ 𝒳 hfinX θ
  set ηM := natTransApplyGradedFunctor ℛ ℳ hfinM η
  set ηN := natTransApplyGradedFunctor ℛ 𝒩 hfinN η
  set ηX := natTransApplyGradedFunctor ℛ 𝒳 hfinX η
  have hπF_gr := isGradedHom_mapApplyGradedFunctor ℛ hfinN hfinX F π hπ_gr
  have : IsGradedMod ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒩 hfinN F) (LinearMap.ker πF)) :=
    isGradedMod_submoduleGrade (IsHomogeneousSubmodule.ker hπF_gr)
  have : IsGradedMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX F)
      (LinearMap.range πF)) :=
    isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hπF_gr)
  have hηN_surj := surjective_natTransApplyGradedFunctor ℛ 𝒩 hfinN fun B ↦ (hη B).1
  have hηX_surj := surjective_natTransApplyGradedFunctor ℛ 𝒳 hfinX fun B ↦ (hη B).1
  have hθN_ηN_ex := exact_natTransApplyGradedFunctor ℛ 𝒩 hfinN fun B ↦ (hη B).2
  have hθX_ηX_ex := exact_natTransApplyGradedFunctor ℛ 𝒳 hfinX fun B ↦ (hη B).2
  have hV_ex := (homFGFunctor_leftExact ℛ hfinM hfinN hfinX hι_gr hπ_gr hι_inj hex V).2
  have hCU_gmod :=
    homFGFunctor_shortExact_coker_inGMod hM hfinN hfinX hι_gr hπ_gr hι_inj hπ_surj hex U
  have hCV_gmod :=
    homFGFunctor_shortExact_coker_inGMod hM hfinN hfinX hι_gr hπ_gr hι_inj hπ_surj hex V
  have hFM_gmod := inGMod_applyGradedFunctor hM hF
  have hcomm_η_π := natTransApplyGradedFunctor_naturality ℛ hfinN hfinX η π hπ_gr
  have hcomm_η_ι := natTransApplyGradedFunctor_naturality ℛ hfinM hfinN η ι hι_gr
  have hcomm_θ_π := natTransApplyGradedFunctor_naturality ℛ hfinN hfinX θ π hπ_gr
  refine ⟨?_, ?_⟩
  · -- Part 1: `ker(πF) ∈ gmod(ℛ)`
    let K_F := LinearMap.ker πF
    let I_F := LinearMap.range ιF
    have hIF_le_KF : I_F ≤ K_F := by
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker]
      change (πF.comp ιF) z = 0
      rw [mapApplyGradedFunctor_comp]
      have h0 : π.comp ι = 0 := LinearMap.ext fun m ↦ hex.apply_apply_eq_zero m
      have h0_eq : mapApplyGradedFunctor ℛ hfinM hfinX F (π.comp ι) (hπ_gr.comp hι_gr) =
          mapApplyGradedFunctor ℛ hfinM hfinX F 0
            ((isGradedHom_iff ℳ 𝒳 0).mpr fun n _ _ ↦ (𝒳 n).zero_mem) := by congr 1
      rw [h0_eq, mapApplyGradedFunctor_zero]
      rfl
    let I_sub : Submodule R K_F := I_F.comap K_F.subtype
    have : Module.Finite R (ApplyGradedFunctor ℛ ℳ hfinM F) := hFM_gmod.finite
    have hIF_fin : Module.Finite R I_F :=
      Module.Finite.of_surjective ιF.rangeRestrict (LinearMap.surjective_rangeRestrict ιF)
    let W_U : Submodule R (ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U)) :=
      (LinearMap.range πV).comap θX
    have hπU_le_WU : LinearMap.range πU ≤ W_U := by
      rintro _ ⟨uN, rfl⟩
      change θX (πU uN) ∈ LinearMap.range πV
      have heq := LinearMap.congr_fun hcomm_θ_π uN
      exact ⟨θN uN, heq.symm⟩
    let P_sub : Submodule R W_U := (LinearMap.range πU).comap W_U.subtype
    have : Module.Finite R (ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U) ⧸ LinearMap.range πU) :=
      hCU_gmod.finite
    have hW_quot_fin : Module.Finite R (W_U ⧸ P_sub) := by
      let q_emb : (W_U ⧸ P_sub) →ₗ[R]
          (ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U) ⧸ LinearMap.range πU) :=
        P_sub.mapQ (LinearMap.range πU) W_U.subtype le_rfl
      have hq_inj : Function.Injective q_emb := by
        rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
        exact Submodule.mkQ_map_self P_sub
      exact Module.Finite.of_injective q_emb hq_inj
    let lift_πV : ∀ u : W_U, ApplyGradedFunctor ℛ 𝒩 hfinN (homFGFunctor V) :=
      fun u ↦ Classical.choose u.2
    have hlift_πV : ∀ u : W_U, πV (lift_πV u) = θX u.1 :=
      fun u ↦ Classical.choose_spec u.2
    have hηN_mem_KF : ∀ v : ApplyGradedFunctor ℛ 𝒩 hfinN (homFGFunctor V),
        ∀ u : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U),
          πV v = θX u → ηN v ∈ K_F := by
      intro v u hv
      rw [LinearMap.mem_ker]
      have h1 : πF (ηN v) = ηX (πV v) := (LinearMap.congr_fun hcomm_η_π v).symm
      rw [h1, hv]
      exact hθX_ηX_ex.apply_apply_eq_zero u
    have hindep_KF : ∀ (u : W_U) (v₁ v₂ : ApplyGradedFunctor ℛ 𝒩 hfinN (homFGFunctor V))
        (hv₁ : πV v₁ = θX u.1) (hv₂ : πV v₂ = θX u.1),
        I_sub.mkQ ⟨ηN v₁, hηN_mem_KF v₁ u.1 hv₁⟩ =
          I_sub.mkQ ⟨ηN v₂, hηN_mem_KF v₂ u.1 hv₂⟩ := by
      intro u v₁ v₂ hv₁ hv₂
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change ηN v₁ - ηN v₂ ∈ I_F
      have hker : v₁ - v₂ ∈ LinearMap.ker πV := by
        rw [LinearMap.mem_ker, map_sub, hv₁, hv₂, sub_self]
      obtain ⟨vM, hvM⟩ := (hV_ex (v₁ - v₂)).mp hker
      rw [← map_sub, ← hvM]
      exact ⟨ηM vM, (LinearMap.congr_fun hcomm_η_ι vM).symm⟩
    let ψ_raw : W_U →ₗ[R] (K_F ⧸ I_sub) :=
      { toFun u := I_sub.mkQ ⟨ηN (lift_πV u), hηN_mem_KF (lift_πV u) u.1 (hlift_πV u)⟩
        map_add' u₁ u₂ := by
          have h12 : πV (lift_πV u₁ + lift_πV u₂) = θX (u₁ + u₂).1 := by
            rw [map_add, hlift_πV u₁, hlift_πV u₂, ← map_add]; rfl
          rw [hindep_KF (u₁ + u₂) _ (lift_πV u₁ + lift_πV u₂) (hlift_πV _) h12]
          have hadd : (⟨ηN (lift_πV u₁ + lift_πV u₂), hηN_mem_KF _ _ h12⟩ : K_F) =
              ⟨ηN (lift_πV u₁), hηN_mem_KF _ _ (hlift_πV u₁)⟩ +
                ⟨ηN (lift_πV u₂), hηN_mem_KF _ _ (hlift_πV u₂)⟩ :=
            Subtype.ext (map_add ηN _ _)
          rw [hadd, map_add]
        map_smul' r u := by
          have hr : πV (r • lift_πV u) = θX (r • u).1 := by
            rw [map_smul, hlift_πV u, ← map_smul]; rfl
          rw [hindep_KF (r • u) _ (r • lift_πV u) (hlift_πV _) hr]
          have hsmul : (⟨ηN (r • lift_πV u), hηN_mem_KF _ _ hr⟩ : K_F) =
              r • ⟨ηN (lift_πV u), hηN_mem_KF _ _ (hlift_πV u)⟩ :=
            Subtype.ext (map_smul ηN r _)
          rw [hsmul, map_smul]; rfl }
    have hP_le_ker : P_sub ≤ LinearMap.ker ψ_raw := by
      rintro u ⟨uN, huN⟩
      rw [LinearMap.mem_ker]
      have hv : πV (θN uN) = θX u.1 := by
        change πU uN = u.1 at huN
        rw [← huN]
        exact (LinearMap.congr_fun hcomm_θ_π uN).symm
      dsimp only [ψ_raw, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hindep_KF u (lift_πV u) (θN uN) (hlift_πV u) hv]
      have h0 : (⟨ηN (θN uN), hηN_mem_KF (θN uN) u.1 hv⟩ : K_F) = 0 :=
        Subtype.ext (hθN_ηN_ex.apply_apply_eq_zero uN)
      rw [h0, map_zero]
    let ψ := P_sub.liftQ ψ_raw hP_le_ker
    have hψ_surj : Function.Surjective ψ := by
      intro q
      obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective I_sub q
      obtain ⟨v, rfl⟩ := hηN_surj y
      have hker_ηX : πV v ∈ LinearMap.ker ηX := by
        rw [LinearMap.mem_ker]
        have h1 : ηX (πV v) = πF (ηN v) := LinearMap.congr_fun hcomm_η_π v
        rw [h1]; exact hy
      obtain ⟨u, hu⟩ := (hθX_ηX_ex (πV v)).mp hker_ηX
      let uW : W_U := ⟨u, ⟨v, hu.symm⟩⟩
      refine ⟨P_sub.mkQ uW, ?_⟩
      change ψ_raw uW = _
      exact hindep_KF uW (lift_πV uW) v (hlift_πV uW) hu.symm
    have hKF_quot_fin : Module.Finite R (K_F ⧸ I_sub) := Module.Finite.of_surjective ψ hψ_surj
    have hKF_fin : Module.Finite R K_F := by
      have hfg_map : ((⊤ : Submodule R K_F).map I_sub.mkQ).FG := by
        rw [Submodule.map_top, Submodule.range_mkQ]; exact Module.Finite.fg_top
      have hfg_inf : ((⊤ : Submodule R K_F) ⊓ LinearMap.ker I_sub.mkQ).FG := by
        rw [top_inf_eq, Submodule.ker_mkQ]
        let emb : I_sub →ₗ[R] I_F :=
          { toFun x := ⟨x.1.1, x.2⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
        have : Module.Finite R I_sub := Module.Finite.of_injective emb fun _ _ h ↦
          Subtype.ext (Subtype.ext (congrArg (fun z : I_F ↦ z.1) h))
        exact (Submodule.fg_top I_sub).mp Module.Finite.fg_top
      have : Module.Finite R (⊤ : Submodule R K_F) :=
        Module.Finite.iff_fg.mpr (Submodule.fg_of_fg_map_of_fg_inf_ker I_sub.mkQ hfg_map hfg_inf)
      exact Module.Finite.of_surjective (Submodule.topEquiv (R := R) (M := K_F)).toLinearMap
        Submodule.topEquiv.surjective
    exact InGMod.mk inferInstance hKF_fin
  · -- Part 2: `coker(πF) ∈ gmod(ℛ)` via surjection from `C_V = h_V(X) ⧸ range(πV)`
    have : Module.Finite R (ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor V) ⧸ LinearMap.range πV) :=
      hCV_gmod.finite
    have hmap_le : LinearMap.range πV ≤ (LinearMap.range πF).comap ηX := by
      rintro _ ⟨v, rfl⟩
      change ηX (πV v) ∈ LinearMap.range πF
      exact ⟨ηN v, (LinearMap.congr_fun hcomm_η_π v).symm⟩
    let q_map := (LinearMap.range πV).mapQ (LinearMap.range πF) ηX hmap_le
    have hq_surj : Function.Surjective q_map := by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range πF) q
      obtain ⟨v, rfl⟩ := hηX_surj x
      exact ⟨(LinearMap.range πV).mkQ v, rfl⟩
    exact InGMod.mk inferInstance (Module.Finite.of_surjective q_map hq_surj)

/-- Step 1 of Theorem 3.5: if `X ∈ 𝔄(ℛ)(1)` and `F` is coherent, then `F(X) ∈ 𝔄(ℛ)`. -/
theorem InCatA1.applyGradedFunctor {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA1 ℛ 𝒳)
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} [F.Additive] [Functor.Linear A F]
    (hF : IsCoherentFunctor F) :
    let _ := hX.isGradedMod
    InCatA ℛ (applyGradedFunctorGrade ℛ 𝒳 hX.inLModF.finite_grade F) := by
  let _ := hX.isGradedMod
  have : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  rcases inCatA1_iff.mp hX with
    ⟨_, S, hCR_S, hAlg_S, 𝒮, hGA_𝒮, hSG_𝒮, φ, hφ_inj, hφ_gr,
      M, hACG_M, hMod_M, hModA_M, hST_M, ℳ,
      N, hACG_N, hMod_N, hModA_N, hST_N, 𝒩,
      hM, hN, ι, hι_inj, hι_gr, e, he⟩
  let _ : Module R N := Module.compHom N φ.toRingHom
  let _ : IsScalarTower A R N := scalarTower_of_algHom φ
  have hModN_S : IsGradedMod 𝒮 𝒩 := hN.isGradedMod
  have hModN_R : IsGradedMod ℛ 𝒩 :=
    ⟨hModN_S.isInternal, ⟨fun m n r x hr hx ↦
      @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ N _ _ _ _ 𝒮 𝒩 hModN_S.graded_smul m n
        (φ r) x (hφ_gr m r hr) hx⟩⟩
  let _ := hM.isGradedMod
  let Q := N ⧸ LinearMap.range ι
  let 𝒬 := quotientGrade 𝒩 (LinearMap.range ι)
  have : IsGradedMod ℛ 𝒬 := isGradedMod_quotientGrade (ℛ := ℛ) (IsHomogeneousSubmodule.range hι_gr)
  let hfinN := hN.moduleFinite_grade
  have hQ_A1 : InCatA1 ℛ 𝒬 :=
    InCatA1.of_gradedEquiv hX e.symm he.symm
  let hfinQ := hQ_A1.inLModF.finite_grade
  let π : N →ₗ[R] Q := (LinearMap.range ι).mkQ
  have hπ_gr : IsGradedHom 𝒩 𝒬 π := isGradedHom_mkQ 𝒩 (LinearMap.range ι)
  have hπ_surj : Function.Surjective π := Submodule.mkQ_surjective _
  have hex : Function.Exact ι π := LinearMap.exact_iff.mpr (Submodule.ker_mkQ (LinearMap.range ι))
  obtain ⟨hKer_gmod, hCoker_gmod⟩ :=
    coherent_shortExact_left_inGMod hM hfinN hfinQ hι_gr hπ_gr hι_inj hπ_surj hex hF
  set πF := mapApplyGradedFunctor ℛ hfinN hfinQ F π hπ_gr
  have hπF_gr := isGradedHom_mapApplyGradedFunctor ℛ hfinN hfinQ F π hπ_gr
  let Im_πF := LinearMap.range πF
  have hIm_hom := IsHomogeneousSubmodule.range (ℛ := ℛ) hπF_gr
  have : IsGradedMod ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒬 hfinQ F) Im_πF) :=
    isGradedMod_submoduleGrade (ℛ := ℛ) hIm_hom
  have : IsGradedMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒬 hfinQ F) Im_πF) :=
    isGradedMod_quotientGrade (ℛ := ℛ) hIm_hom
  -- Show `Im_πF ∈ InCatA1 ℛ` via `F_𝒮(N) ∈ InGMod 𝒮` and `ker(πF) ∈ InGMod ℛ`
  have hFNS_gmod : InGMod 𝒮 (applyGradedFunctorGrade 𝒮 𝒩 hfinN F) :=
    inGMod_applyGradedFunctor hN hF
  let _ : Module R (ApplyGradedFunctor 𝒮 𝒩 hfinN F) :=
    Module.compHom (ApplyGradedFunctor 𝒮 𝒩 hfinN F) φ.toRingHom
  let _ : IsScalarTower A R (ApplyGradedFunctor 𝒮 𝒩 hfinN F) := scalarTower_of_algHom φ
  have hFNS_R_mod : IsGradedMod ℛ (applyGradedFunctorGrade 𝒮 𝒩 hfinN F) :=
    ⟨(instIsGradedModApplyGradedFunctor 𝒮 𝒩 hfinN F).isInternal,
      ⟨fun m n r x hr hx ↦
        @SetLike.GradedSMul.smul_mem ℕ ℤ _ S _ _ _ _ _ _ 𝒮 _
          (instIsGradedModApplyGradedFunctor 𝒮 𝒩 hfinN F).graded_smul m n
          (φ r) x (hφ_gr m r hr) hx⟩⟩
  let e_RN := restrictApplyGradedFunctorEquiv φ hφ_gr hfinN F
  have he_RN_gr : IsGradedHom (applyGradedFunctorGrade ℛ 𝒩 hfinN F)
      (applyGradedFunctorGrade 𝒮 𝒩 hfinN F) e_RN.toLinearMap :=
    isGradedHom_mapApplyGradedFunctorAlong φ hφ_gr hfinN hfinN F LinearMap.id
      ((isGradedHom_iff 𝒩 𝒩 LinearMap.id).mpr fun _ _ hx ↦ hx)
  let K_F := LinearMap.ker πF
  have : IsGradedMod ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒩 hfinN F) K_F) :=
    hKer_gmod.isGradedMod
  let ι_K : K_F →ₗ[R] ApplyGradedFunctor 𝒮 𝒩 hfinN F := e_RN.toLinearMap.comp K_F.subtype
  have hι_K_inj : Function.Injective ι_K := e_RN.injective.comp (Submodule.injective_subtype K_F)
  have hι_K_gr : IsGradedHom (submoduleGrade (applyGradedFunctorGrade ℛ 𝒩 hfinN F) K_F)
      (applyGradedFunctorGrade 𝒮 𝒩 hfinN F) ι_K :=
    he_RN_gr.comp (isGradedHom_subtype _ K_F)
  have : IsGradedMod ℛ
      (quotientGrade (applyGradedFunctorGrade 𝒮 𝒩 hfinN F) (LinearMap.range ι_K)) :=
    isGradedMod_quotientGrade (ℛ := ℛ) (IsHomogeneousSubmodule.range (ℛ := ℛ) hι_K_gr)
  let πF_S : ApplyGradedFunctor 𝒮 𝒩 hfinN F →ₗ[R] Im_πF :=
    πF.rangeRestrict.comp e_RN.symm.toLinearMap
  have hπF_S_surj : Function.Surjective πF_S :=
    (LinearMap.surjective_rangeRestrict πF).comp e_RN.symm.surjective
  have hker_πF_S : LinearMap.ker πF_S = LinearMap.range ι_K := by
    ext z
    rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.mem_range]
    change πF (e_RN.symm z) = 0 ↔ ∃ k : K_F, e_RN k.1 = z
    refine ⟨fun hz ↦ ⟨⟨e_RN.symm z, hz⟩, e_RN.apply_symm_apply z⟩,
      fun ⟨⟨k, hk⟩, hkz⟩ ↦ ?_⟩
    have hk_eq : e_RN.symm z = k := by
      rw [← hkz]; exact e_RN.symm_apply_apply k
    rw [hk_eq]; exact hk
  let eqv_Im : (ApplyGradedFunctor 𝒮 𝒩 hfinN F ⧸ LinearMap.range ι_K) ≃ₗ[R] Im_πF :=
    (Submodule.quotEquivOfEq _ _ hker_πF_S.symm).trans
      (LinearMap.quotKerEquivOfSurjective πF_S hπF_S_surj)
  have heqv_Im_gr : IsGradedHom
      (quotientGrade (applyGradedFunctorGrade 𝒮 𝒩 hfinN F) (LinearMap.range ι_K))
      (submoduleGrade (applyGradedFunctorGrade ℛ 𝒬 hfinQ F) Im_πF) eqv_Im.toLinearMap := by
    rw [isGradedHom_iff]
    rintro n q hq
    rcases mem_quotientGrade.mp hq with ⟨z, ⟨v, hv⟩, rfl⟩
    rw [mem_submoduleGrade]
    change πF (e_RN.symm z) ∈ applyGradedFunctorGrade ℛ 𝒬 hfinQ F n
    have hz_eq : e_RN.symm z = applyGradedFunctorLof ℛ 𝒩 hfinN F n v :=
      ApplyGradedFunctor.ext (by change z.raw = _; rw [← hv]; simp)
    rw [hz_eq]
    exact (isGradedHom_iff _ _ _).mp hπF_gr n _ ⟨v, rfl⟩
  have hIm_A1 : InCatA1 ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒬 hfinQ F) Im_πF) := by
    rw [inCatA1_iff]
    exact ⟨inferInstance, S, hCR_S, hAlg_S, 𝒮, hGA_𝒮, hSG_𝒮, φ, hφ_inj, hφ_gr,
      K_F, inferInstance, inferInstance, inferInstance, inferInstance,
      submoduleGrade (applyGradedFunctorGrade ℛ 𝒩 hfinN F) K_F,
      ApplyGradedFunctor 𝒮 𝒩 hfinN F, inferInstance, inferInstance, inferInstance, inferInstance,
      applyGradedFunctorGrade 𝒮 𝒩 hfinN F,
      hKer_gmod, hFNS_gmod, ι_K, hι_K_inj, hι_K_gr, eqv_Im,
      IsGradedEquiv.of_linearEquiv (ℛ := ℛ) eqv_Im heqv_Im_gr⟩
  have hFQ_catA : InCatA ℛ (applyGradedFunctorGrade ℛ 𝒬 hfinQ F) := by
    rw [inCatA_iff, inCatA2_iff]
    exact ⟨inferInstance, Im_πF, inferInstance, inferInstance, inferInstance, inferInstance,
      submoduleGrade (applyGradedFunctorGrade ℛ 𝒬 hfinQ F) Im_πF,
      ApplyGradedFunctor ℛ 𝒬 hfinQ F ⧸ Im_πF,
      inferInstance, inferInstance, inferInstance, inferInstance,
      quotientGrade (applyGradedFunctorGrade ℛ 𝒬 hfinQ F) Im_πF,
      hIm_A1, hCoker_gmod, Im_πF.subtype, Im_πF.mkQ,
      isGradedHom_subtype _ Im_πF, isGradedHom_mkQ _ Im_πF,
      Submodule.injective_subtype Im_πF, Submodule.mkQ_surjective Im_πF,
      LinearMap.exact_iff.mpr (by ext z; simp)⟩
  let hfinX := hX.inLModF.finite_grade
  let f_fwd := mapApplyGradedFunctor ℛ hfinQ hfinX F e.toLinearMap he.toGradedHom
  let f_inv := mapApplyGradedFunctor ℛ hfinX hfinQ F e.symm.toLinearMap he.symm.toGradedHom
  have h_lr : f_fwd.comp f_inv = LinearMap.id := by
    rw [mapApplyGradedFunctor_comp]
    have he1 : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext e.apply_symm_apply
    have heq : mapApplyGradedFunctor ℛ hfinX hfinX F (e.toLinearMap.comp e.symm.toLinearMap)
        (he.toGradedHom.comp he.symm.toGradedHom) =
        mapApplyGradedFunctor ℛ hfinX hfinX F LinearMap.id
          ((isGradedHom_iff 𝒳 𝒳 LinearMap.id).mpr fun _ _ hx ↦ hx) := by congr 1
    rw [heq, mapApplyGradedFunctor_id]
  have h_rl : f_inv.comp f_fwd = LinearMap.id := by
    rw [mapApplyGradedFunctor_comp]
    have he2 : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
      LinearMap.ext e.symm_apply_apply
    have heq : mapApplyGradedFunctor ℛ hfinQ hfinQ F (e.symm.toLinearMap.comp e.toLinearMap)
        (he.symm.toGradedHom.comp he.toGradedHom) =
        mapApplyGradedFunctor ℛ hfinQ hfinQ F LinearMap.id
          ((isGradedHom_iff 𝒬 𝒬 LinearMap.id).mpr fun _ _ hx ↦ hx) := by congr 1
    rw [heq, mapApplyGradedFunctor_id]
  let eqv_QX : ApplyGradedFunctor ℛ 𝒬 hfinQ F ≃ₗ[R] ApplyGradedFunctor ℛ 𝒳 hfinX F :=
    { f_fwd with
      invFun := f_inv
      left_inv := fun x ↦ LinearMap.congr_fun h_rl x
      right_inv := fun x ↦ LinearMap.congr_fun h_lr x }
  have heqv_QX_gr : IsGradedEquiv (applyGradedFunctorGrade ℛ 𝒬 hfinQ F)
      (applyGradedFunctorGrade ℛ 𝒳 hfinX F) eqv_QX :=
    IsGradedEquiv.of_linearEquiv (ℛ := ℛ) eqv_QX
      (isGradedHom_mapApplyGradedFunctor ℛ hfinQ hfinX F e.toLinearMap he.toGradedHom)
  exact InCatA.of_gradedEquiv hFQ_catA eqv_QX heqv_QX_gr

/-- **Theorem 3.5 (`\label{coh-ar}`)**: Let `F : mod(A) → mod(A)` be a coherent `A`-linear functor.
If `X ∈ 𝔄(ℛ)`, then `F(X) ∈ 𝔄(ℛ)`. -/
theorem inCatA_applyGradedFunctor {A R X : Type u}
    [CommRing A] [CommRing R] [Algebra A R] [IsNoetherianRing A]
    {ℛ : ℕ → Submodule A R} [GradedAlgebra ℛ] [IsStandardGraded A ℛ]
    [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower A R X]
    {𝒳 : ℤ → Submodule A X} (hX : InCatA ℛ 𝒳)
    {F : FGModuleCat.{u} A ⥤ FGModuleCat.{u} A} [F.Additive] [Functor.Linear A F]
    (hF : IsCoherentFunctor F) :
    let _ := hX.isGradedMod
    InCatA ℛ (applyGradedFunctorGrade ℛ 𝒳 hX.inLModF.finite_grade F) := by
  classical
  let _ := hX.isGradedMod
  have : IsNoetherianRing R := IsStandardGraded.isNoetherianRing ℛ
  let hfinX := hX.inLModF.finite_grade
  rcases inCatA2_iff.mp (inCatA_iff.mp hX) with
    ⟨_, Y, hACG_Y, hMod_Y, hModA_Y, hST_Y, 𝒴,
      D, hACG_D, hMod_D, hModA_D, hST_D, 𝒟,
      hY, hD, α, β, hα_gr, hβ_gr, hα_inj, hβ_surj, hαβ_ex⟩
  let _ := hY.isGradedMod
  let _ := hD.isGradedMod
  let hfinY := hY.inLModF.finite_grade
  let hfinD := hD.moduleFinite_grade
  have hFY_catA : InCatA ℛ (applyGradedFunctorGrade ℛ 𝒴 hfinY F) :=
    hY.applyGradedFunctor hF
  have hFD_gmod : InGMod ℛ (applyGradedFunctorGrade ℛ 𝒟 hfinD F) :=
    inGMod_applyGradedFunctor hD hF
  obtain ⟨U, V, θ, η, hη⟩ := isCoherentFunctor_iff.mp hF
  have hUD_gmod : InGMod ℛ (applyGradedFunctorGrade ℛ 𝒟 hfinD (homFGFunctor U)) :=
    inGMod_applyGradedFunctor hD
      (isRepresentableFunctor_iff.mpr ⟨U, ⟨Iso.refl _⟩⟩).isCoherentFunctor
  set αU := mapApplyGradedFunctor ℛ hfinY hfinX (homFGFunctor U) α hα_gr
  set βU := mapApplyGradedFunctor ℛ hfinX hfinD (homFGFunctor U) β hβ_gr
  set αV := mapApplyGradedFunctor ℛ hfinY hfinX (homFGFunctor V) α hα_gr
  set βV := mapApplyGradedFunctor ℛ hfinX hfinD (homFGFunctor V) β hβ_gr
  set αF := mapApplyGradedFunctor ℛ hfinY hfinX F α hα_gr
  set βF := mapApplyGradedFunctor ℛ hfinX hfinD F β hβ_gr
  set θY := natTransApplyGradedFunctor ℛ 𝒴 hfinY θ
  set θX := natTransApplyGradedFunctor ℛ 𝒳 hfinX θ
  set θD := natTransApplyGradedFunctor ℛ 𝒟 hfinD θ
  set ηY := natTransApplyGradedFunctor ℛ 𝒴 hfinY η
  set ηX := natTransApplyGradedFunctor ℛ 𝒳 hfinX η
  set ηD := natTransApplyGradedFunctor ℛ 𝒟 hfinD η
  have hU_left := homFGFunctor_leftExact ℛ hfinY hfinX hfinD hα_gr hβ_gr hα_inj hαβ_ex U
  have hV_left := homFGFunctor_leftExact ℛ hfinY hfinX hfinD hα_gr hβ_gr hα_inj hαβ_ex V
  have hηY_surj := surjective_natTransApplyGradedFunctor ℛ 𝒴 hfinY fun B ↦ (hη B).1
  have hηX_surj := surjective_natTransApplyGradedFunctor ℛ 𝒳 hfinX fun B ↦ (hη B).1
  have hθY_ηY_ex := exact_natTransApplyGradedFunctor ℛ 𝒴 hfinY fun B ↦ (hη B).2
  have hθX_ηX_ex := exact_natTransApplyGradedFunctor ℛ 𝒳 hfinX fun B ↦ (hη B).2
  have hθD_ηD_ex := exact_natTransApplyGradedFunctor ℛ 𝒟 hfinD fun B ↦ (hη B).2
  have hcomm_η_α := natTransApplyGradedFunctor_naturality ℛ hfinY hfinX η α hα_gr
  have hcomm_η_β := natTransApplyGradedFunctor_naturality ℛ hfinX hfinD η β hβ_gr
  have hcomm_θ_α := natTransApplyGradedFunctor_naturality ℛ hfinY hfinX θ α hα_gr
  have hcomm_θ_β := natTransApplyGradedFunctor_naturality ℛ hfinX hfinD θ β hβ_gr
  have hαF_gr := isGradedHom_mapApplyGradedFunctor ℛ hfinY hfinX F α hα_gr
  have : IsGradedMod ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒴 hfinY F) (LinearMap.ker αF)) :=
    isGradedMod_submoduleGrade (IsHomogeneousSubmodule.ker hαF_gr)
  have : IsGradedMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒴 hfinY F) (LinearMap.ker αF)) :=
    isGradedMod_quotientGrade (IsHomogeneousSubmodule.ker hαF_gr)
  have : IsGradedMod ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX F)
      (LinearMap.range αF)) :=
    isGradedMod_submoduleGrade (IsHomogeneousSubmodule.range hαF_gr)
  have : IsGradedMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX F)
      (LinearMap.range αF)) :=
    isGradedMod_quotientGrade (IsHomogeneousSubmodule.range hαF_gr)
  have : Module.Finite R (ApplyGradedFunctor ℛ 𝒟 hfinD (homFGFunctor U)) := hUD_gmod.finite
  have : Module.Finite R (ApplyGradedFunctor ℛ 𝒟 hfinD F) := hFD_gmod.finite
  -- Step 2a: `ker(αF) ∈ gmod(ℛ)` via surjection from `Z_D = ker(θD) ⊓ range(βU) ≤ h_U(D)`
  have hKer_αF_gmod :
      InGMod ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒴 hfinY F) (LinearMap.ker αF)) := by
    let Z_D : Submodule R (ApplyGradedFunctor ℛ 𝒟 hfinD (homFGFunctor U)) :=
      LinearMap.ker θD ⊓ LinearMap.range βU
    have : Module.Finite R Z_D := inferInstance
    let e_αV := LinearEquiv.ofInjective αV hV_left.1
    let lift_βU : ∀ d : Z_D, ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U) :=
      fun d ↦ Classical.choose d.2.2
    have hlift_βU : ∀ d : Z_D, βU (lift_βU d) = d.1 := fun d ↦ Classical.choose_spec d.2.2
    have hθX_mem_range : ∀ (d : Z_D) (u : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U)),
        βU u = d.1 → θX u ∈ LinearMap.range αV := by
      intro d u hu
      rw [← LinearMap.exact_iff.mp hV_left.2, LinearMap.mem_ker]
      have h1 : βV (θX u) = θD (βU u) := (LinearMap.congr_fun hcomm_θ_β u).symm
      rw [h1, hu]
      exact d.2.1
    have hηY_mem_ker : ∀ (v : ApplyGradedFunctor ℛ 𝒴 hfinY (homFGFunctor V))
        (u : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U)),
        αV v = θX u → ηY v ∈ LinearMap.ker αF := by
      intro v u hv
      rw [LinearMap.mem_ker]
      have h1 : αF (ηY v) = ηX (αV v) := (LinearMap.congr_fun hcomm_η_α v).symm
      rw [h1, hv]
      exact hθX_ηX_ex.apply_apply_eq_zero u
    have hindep_Z : ∀ (d : Z_D) (u₁ u₂ : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor U))
        (hu₁ : βU u₁ = d.1) (hu₂ : βU u₂ = d.1),
        ηY (e_αV.symm ⟨θX u₁, hθX_mem_range d u₁ hu₁⟩) =
          ηY (e_αV.symm ⟨θX u₂, hθX_mem_range d u₂ hu₂⟩) := by
      intro d u₁ u₂ hu₁ hu₂
      have hker : u₁ - u₂ ∈ LinearMap.ker βU := by
        rw [LinearMap.mem_ker, map_sub, hu₁, hu₂, sub_self]
      obtain ⟨w, hw⟩ := (hU_left.2 (u₁ - u₂)).mp hker
      let v₁ := e_αV.symm ⟨θX u₁, hθX_mem_range d u₁ hu₁⟩
      let v₂ := e_αV.symm ⟨θX u₂, hθX_mem_range d u₂ hu₂⟩
      have hv_diff : v₁ - v₂ = θY w := by
        apply hV_left.1
        have h1 : αV v₁ = θX u₁ := by simp [e_αV, v₁]
        have h2 : αV v₂ = θX u₂ := by simp [e_αV, v₂]
        rw [map_sub, h1, h2, ← map_sub, ← hw]
        exact LinearMap.congr_fun hcomm_θ_α w
      rw [← sub_eq_zero, ← map_sub, hv_diff]
      exact hθY_ηY_ex.apply_apply_eq_zero w
    let φ_ker : Z_D →ₗ[R] LinearMap.ker αF :=
      { toFun d :=
          let v := e_αV.symm ⟨θX (lift_βU d), hθX_mem_range d (lift_βU d) (hlift_βU d)⟩
          ⟨ηY v, hηY_mem_ker v (lift_βU d) (by simp [e_αV, v])⟩
        map_add' d₁ d₂ := by
          apply Subtype.ext
          change ηY _ = ηY _ + ηY _
          have h12 : βU (lift_βU d₁ + lift_βU d₂) = (d₁ + d₂).1 := by
            rw [map_add, hlift_βU d₁, hlift_βU d₂]; rfl
          rw [hindep_Z (d₁ + d₂) _ (lift_βU d₁ + lift_βU d₂) (hlift_βU _) h12]
          have hsum : e_αV.symm ⟨θX (lift_βU d₁ + lift_βU d₂), hθX_mem_range _ _ h12⟩ =
              e_αV.symm ⟨θX (lift_βU d₁), hθX_mem_range _ _ (hlift_βU d₁)⟩ +
                e_αV.symm ⟨θX (lift_βU d₂), hθX_mem_range _ _ (hlift_βU d₂)⟩ := by
            apply hV_left.1
            have ha : αV (e_αV.symm ⟨θX (lift_βU d₁ + lift_βU d₂), hθX_mem_range _ _ h12⟩) =
                θX (lift_βU d₁ + lift_βU d₂) := by simp [e_αV]
            have hb : αV (e_αV.symm ⟨θX (lift_βU d₁), hθX_mem_range _ _ (hlift_βU d₁)⟩) =
                θX (lift_βU d₁) := by simp [e_αV]
            have hc : αV (e_αV.symm ⟨θX (lift_βU d₂), hθX_mem_range _ _ (hlift_βU d₂)⟩) =
                θX (lift_βU d₂) := by simp [e_αV]
            rw [LinearMap.map_add αV, ha, hb, hc, map_add]
          rw [hsum, map_add]
        map_smul' r d := by
          apply Subtype.ext
          change ηY _ = r • ηY _
          have hr : βU (r • lift_βU d) = (r • d).1 := by
            rw [map_smul, hlift_βU d]; rfl
          rw [hindep_Z (r • d) _ (r • lift_βU d) (hlift_βU _) hr]
          have hsmul : e_αV.symm ⟨θX (r • lift_βU d), hθX_mem_range _ _ hr⟩ =
              r • e_αV.symm ⟨θX (lift_βU d), hθX_mem_range _ _ (hlift_βU d)⟩ := by
            apply hV_left.1
            have ha : αV (e_αV.symm ⟨θX (r • lift_βU d), hθX_mem_range _ _ hr⟩) =
                θX (r • lift_βU d) := by simp [e_αV]
            have hb : αV (e_αV.symm ⟨θX (lift_βU d), hθX_mem_range _ _ (hlift_βU d)⟩) =
                θX (lift_βU d) := by simp [e_αV]
            rw [LinearMap.map_smul αV, ha, hb, map_smul]
          rw [hsmul, map_smul] }
    have hφ_surj : Function.Surjective φ_ker := by
      rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := hηY_surj y
      have hker_ηX : αV v ∈ LinearMap.ker ηX := by
        rw [LinearMap.mem_ker]
        have h1 : ηX (αV v) = αF (ηY v) := LinearMap.congr_fun hcomm_η_α v
        rw [h1]; exact hy
      obtain ⟨u, hu⟩ := (hθX_ηX_ex (αV v)).mp hker_ηX
      have hθD_zero : βU u ∈ LinearMap.ker θD := by
        rw [LinearMap.mem_ker]
        have h1 : θD (βU u) = βV (θX u) := LinearMap.congr_fun hcomm_θ_β u
        rw [h1, hu]
        exact hV_left.2.apply_apply_eq_zero v
      let d : Z_D := ⟨βU u, hθD_zero, ⟨u, rfl⟩⟩
      refine ⟨d, Subtype.ext ?_⟩
      change ηY (e_αV.symm ⟨θX (lift_βU d), _⟩) = ηY v
      rw [hindep_Z d (lift_βU d) u (hlift_βU d) rfl]
      have hv_eq : e_αV.symm ⟨θX u, hθX_mem_range d u rfl⟩ = v := by
        apply hV_left.1
        have ha : αV (e_αV.symm ⟨θX u, hθX_mem_range d u rfl⟩) = θX u := by simp [e_αV]
        exact ha.trans hu
      rw [hv_eq]
    exact InGMod.mk inferInstance (Module.Finite.of_surjective φ_ker hφ_surj)
  -- Step 2b: `coker(αF) ∈ gmod(ℛ)` via `ker(βF) ⧸ range(αF)` and `range(βF) ≤ F(D)`
  have hCoker_αF_gmod :
      InGMod ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX F) (LinearMap.range αF)) := by
    let K_βF := LinearMap.ker βF
    let I_αF := LinearMap.range αF
    have hI_le_K : I_αF ≤ K_βF := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change (βF.comp αF) y = 0
      rw [mapApplyGradedFunctor_comp]
      have h0 : β.comp α = 0 := LinearMap.ext fun m ↦ hαβ_ex.apply_apply_eq_zero m
      have h0_eq : mapApplyGradedFunctor ℛ hfinY hfinD F (β.comp α) (hβ_gr.comp hα_gr) =
          mapApplyGradedFunctor ℛ hfinY hfinD F 0
            ((isGradedHom_iff 𝒴 𝒟 0).mpr fun n _ _ ↦ (𝒟 n).zero_mem) := by congr 1
      rw [h0_eq, mapApplyGradedFunctor_zero]
      rfl
    let I_sub : Submodule R K_βF := I_αF.comap K_βF.subtype
    let W_D : Submodule R (ApplyGradedFunctor ℛ 𝒟 hfinD (homFGFunctor U)) :=
      (LinearMap.range βV).comap θD
    have : Module.Finite R W_D := inferInstance
    let lift_βV : ∀ u : W_D, ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor V) :=
      fun u ↦ Classical.choose u.2
    have hlift_βV : ∀ u : W_D, βV (lift_βV u) = θD u.1 := fun u ↦ Classical.choose_spec u.2
    have hηX_mem_K : ∀ (v : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor V))
        (u : ApplyGradedFunctor ℛ 𝒟 hfinD (homFGFunctor U)),
        βV v = θD u → ηX v ∈ K_βF := by
      intro v u hv
      rw [LinearMap.mem_ker]
      have h1 : βF (ηX v) = ηD (βV v) := (LinearMap.congr_fun hcomm_η_β v).symm
      rw [h1, hv]
      exact hθD_ηD_ex.apply_apply_eq_zero u
    have hindep_W : ∀ (u : W_D) (v₁ v₂ : ApplyGradedFunctor ℛ 𝒳 hfinX (homFGFunctor V))
        (hv₁ : βV v₁ = θD u.1) (hv₂ : βV v₂ = θD u.1),
        I_sub.mkQ ⟨ηX v₁, hηX_mem_K v₁ u.1 hv₁⟩ =
          I_sub.mkQ ⟨ηX v₂, hηX_mem_K v₂ u.1 hv₂⟩ := by
      intro u v₁ v₂ hv₁ hv₂
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change ηX v₁ - ηX v₂ ∈ I_αF
      have hker : v₁ - v₂ ∈ LinearMap.ker βV := by
        rw [LinearMap.mem_ker, map_sub, hv₁, hv₂, sub_self]
      obtain ⟨vY, hvY⟩ := (hV_left.2 (v₁ - v₂)).mp hker
      rw [← map_sub, ← hvY]
      exact ⟨ηY vY, (LinearMap.congr_fun hcomm_η_α vY).symm⟩
    let ψ_W : W_D →ₗ[R] (K_βF ⧸ I_sub) :=
      { toFun u := I_sub.mkQ ⟨ηX (lift_βV u), hηX_mem_K (lift_βV u) u.1 (hlift_βV u)⟩
        map_add' u₁ u₂ := by
          have h12 : βV (lift_βV u₁ + lift_βV u₂) = θD (u₁ + u₂).1 := by
            rw [map_add, hlift_βV u₁, hlift_βV u₂, ← map_add]; rfl
          rw [hindep_W (u₁ + u₂) _ (lift_βV u₁ + lift_βV u₂) (hlift_βV _) h12]
          have hadd : (⟨ηX (lift_βV u₁ + lift_βV u₂), hηX_mem_K _ _ h12⟩ : K_βF) =
              ⟨ηX (lift_βV u₁), hηX_mem_K _ _ (hlift_βV u₁)⟩ +
                ⟨ηX (lift_βV u₂), hηX_mem_K _ _ (hlift_βV u₂)⟩ :=
            Subtype.ext (map_add ηX _ _)
          rw [hadd, map_add]
        map_smul' r u := by
          have hr : βV (r • lift_βV u) = θD (r • u).1 := by
            rw [map_smul, hlift_βV u, ← map_smul]; rfl
          rw [hindep_W (r • u) _ (r • lift_βV u) (hlift_βV _) hr]
          have hsmul : (⟨ηX (r • lift_βV u), hηX_mem_K _ _ hr⟩ : K_βF) =
              r • ⟨ηX (lift_βV u), hηX_mem_K _ _ (hlift_βV u)⟩ :=
            Subtype.ext (map_smul ηX r _)
          rw [hsmul, map_smul]; rfl }
    have hψ_W_surj : Function.Surjective ψ_W := by
      intro q
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective I_sub q
      obtain ⟨v, rfl⟩ := hηX_surj x
      have hker_ηD : βV v ∈ LinearMap.ker ηD := by
        rw [LinearMap.mem_ker]
        have h1 : ηD (βV v) = βF (ηX v) := LinearMap.congr_fun hcomm_η_β v
        rw [h1]; exact hx
      obtain ⟨u, hu⟩ := (hθD_ηD_ex (βV v)).mp hker_ηD
      let uW : W_D := ⟨u, ⟨v, hu.symm⟩⟩
      exact ⟨uW, hindep_W uW (lift_βV uW) v (hlift_βV uW) hu.symm⟩
    have hmid_fin : Module.Finite R (K_βF ⧸ I_sub) := Module.Finite.of_surjective ψ_W hψ_W_surj
    let β_bar : (ApplyGradedFunctor ℛ 𝒳 hfinX F ⧸ I_αF) →ₗ[R] ApplyGradedFunctor ℛ 𝒟 hfinD F :=
      I_αF.liftQ βF hI_le_K
    have hβ_bar_range_fg : (LinearMap.range β_bar).FG := IsNoetherian.noetherian _
    have hβ_bar_ker_fg : (LinearMap.ker β_bar).FG := by
      let mid_map : (K_βF ⧸ I_sub) →ₗ[R] LinearMap.ker β_bar :=
        (I_sub.mapQ I_αF K_βF.subtype le_rfl).codRestrict (LinearMap.ker β_bar) fun q ↦ by
          obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective I_sub q
          exact hx
      have hmid_surj : Function.Surjective mid_map := by
        rintro ⟨q, hq⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective I_αF q
        exact ⟨I_sub.mkQ ⟨x, hq⟩, rfl⟩
      have : Module.Finite R (LinearMap.ker β_bar) :=
        Module.Finite.of_surjective mid_map hmid_surj
      exact (Submodule.fg_top _).mp Module.Finite.fg_top
    have : Module.Finite R (⊤ : Submodule R (ApplyGradedFunctor ℛ 𝒳 hfinX F ⧸ I_αF)) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_of_fg_map_of_fg_inf_ker β_bar
        (by rwa [Submodule.map_top]) (by rwa [top_inf_eq]))
    exact InGMod.mk inferInstance (Module.Finite.of_surjective
      (Submodule.topEquiv (R := R) (M := ApplyGradedFunctor ℛ 𝒳 hfinX F ⧸ I_αF)).toLinearMap
      Submodule.topEquiv.surjective)
  -- Assemble `Im(αF) ≃ F(Y) ⧸ ker(αF) ∈ 𝔄(ℛ)` + `coker(αF) ∈ gmod(ℛ)` via Lemma 2.1
  have hQuot_FY_catA :
      InCatA ℛ (quotientGrade (applyGradedFunctorGrade ℛ 𝒴 hfinY F) (LinearMap.ker αF)) :=
    inCatA_quotient_gmod hFY_catA (IsHomogeneousSubmodule.ker hαF_gr) hKer_αF_gmod
  let eqv_Im := αF.quotKerEquivRange
  have heqv_Im_gr : IsGradedHom
      (quotientGrade (applyGradedFunctorGrade ℛ 𝒴 hfinY F) (LinearMap.ker αF))
      (submoduleGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX F) (LinearMap.range αF))
      eqv_Im.toLinearMap := by
    rw [isGradedHom_iff]
    rintro n q hq
    rcases mem_quotientGrade.mp hq with ⟨y, hy, rfl⟩
    exact mem_submoduleGrade.mpr ((isGradedHom_iff _ _ _).mp hαF_gr n y hy)
  have hIm_catA :
      InCatA ℛ (submoduleGrade (applyGradedFunctorGrade ℛ 𝒳 hfinX F) (LinearMap.range αF)) :=
    InCatA.of_gradedEquiv hQuot_FY_catA eqv_Im
      (IsGradedEquiv.of_linearEquiv (ℛ := ℛ) eqv_Im heqv_Im_gr)
  exact inCatA_of_shortExact_gmod hIm_catA hCoker_αF_gmod
    (isGradedHom_subtype _ (LinearMap.range αF))
    (isGradedHom_mkQ _ (LinearMap.range αF))
    (Submodule.injective_subtype _)
    (Submodule.mkQ_surjective _)
    (LinearMap.exact_iff.mpr (by ext z; simp))

end Theorem35

end Papers.arxiv_2401_02751
