module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenbang Zuo, Gongxiang Liu, "Quotient
   Category of a Multiring Category", arXiv:2403.06244, https://arxiv.org/abs/2403.06244, DOI:
   https://doi.org/10.1080/00927872.2025.2595312. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Papers.arxiv_2403_06244.Lemma41Counterexample
public import Papers.arxiv_2403_06244.LocallyFiniteQuotient

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Tensor Product on the Gabriel Quotient Category

This module formalizes Section 4 (Lemma 4.1 through Proposition 4.8) of Zhenbang Zuo and
Gongxiang Liu, *Quotient Category of a Multiring Category* (`arXiv:2403.06244`), on canonical
`Mathlib` and `PaperLib` carriers under standard Lean axioms. Counterexamples to the literal
un-hypothesized statement of Lemma 4.1 live in `Papers.arxiv_2403_06244.Lemma41Counterexample`,
and Propositions 4.9 and 4.10 live in `Papers.arxiv_2403_06244.QuotientMultiring`.

## Main declarations

* `Papers.arxiv_2403_06244.kernel_tensorHom_mem_of_leftExact`,
  `Papers.arxiv_2403_06244.cokernel_tensorHom_mem_of_rightExact`,
  `Papers.arxiv_2403_06244.kernel_tensorHom_mem`, and
  `Papers.arxiv_2403_06244.cokernel_tensorHom_mem`: sharp repairs of Lemma 4.1 under left/right
  exactness and biexactness of the tensor product.
* `Papers.arxiv_2403_06244.isoModSerre_tensorHom`: closure of `P.isoModSerre` under tensor
  products.
* `Papers.arxiv_2403_06244.mono_tensorHom_of_biexact`: Lemma 4.2 on tensor products of
  monomorphisms.
* `Papers.arxiv_2403_06244.epi_tensorHom_of_biexact` and
  `Papers.arxiv_2403_06244.tensor_quotient_iso_cokernel_kernel`: Lemma 4.3 on tensor products of
  epimorphisms and quotients.
* `Papers.arxiv_2403_06244.GabrielRoof.tensor` and
  `Papers.arxiv_2403_06244.gabrielRoof_tensor_eval_eq`: Propositions 4.4 and 4.5 constructing the
  tensor product of Gabriel roofs and proving well-definedness in `A / P`.
* `Papers.arxiv_2403_06244.serreQuotTensorHom`,
  `Papers.arxiv_2403_06244.serreQuotMonoidalCategoryStruct`,
  `Papers.arxiv_2403_06244.serreQuotMonoidalCategory`,
  `Papers.arxiv_2403_06244.canonFunctor_map_tensorHom`, and
  `Papers.arxiv_2403_06244.canonFunctorMonoidal`: Definition 4.6 and Proposition 4.8 equipping
  `SerreQuot P` with its canonical monoidal category structure and making `canonFunctor P` a
  strict monoidal functor.
-/

public section

universe w v u v' u'

namespace Papers.arxiv_2403_06244

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.ObjectProperty ZeroObject

section ExactnessOfKernelsAndCokernels

variable {A : Type u} [Category.{v} A] [Abelian A]

private lemma exact_kernel_comp {U V W : A} (u : U ⟶ V) (v : V ⟶ W) :
    let α : kernel u ⟶ kernel (u ≫ v) := kernel.lift (u ≫ v) (kernel.ι u) (by simp)
    let β : kernel (u ≫ v) ⟶ kernel v :=
      kernel.lift v (kernel.ι (u ≫ v) ≫ u) (by simp [Category.assoc])
    (ShortComplex.mk α β (by
      apply (cancel_mono (kernel.ι v)).mp
      simp [α, β, Category.assoc])).Exact := by
  intro α β
  let S := ShortComplex.mk α β (by
    apply (cancel_mono (kernel.ι v)).mp
    simp [α, β, Category.assoc])
  have hα_mono : Mono α := by
    have h : α ≫ kernel.ι (u ≫ v) = kernel.ι u := kernel.lift_ι _ _ _
    exact mono_of_mono_fac h
  refine S.exact_of_f_is_kernel (KernelFork.IsLimit.ofι α S.zero
    (fun {T} z hz ↦ kernel.lift u (z ≫ kernel.ι (u ≫ v)) (by
      have h : z ≫ β ≫ kernel.ι v = 0 := by rw [← Category.assoc, hz, zero_comp]
      simpa [β, Category.assoc] using h))
    (fun {T} z hz ↦ by
      apply (cancel_mono (kernel.ι (u ≫ v))).mp
      simp [α])
    (fun {T} z hz m hm ↦ by
      apply (cancel_mono α).mp
      rw [hm]
      apply (cancel_mono (kernel.ι (u ≫ v))).mp
      simp [α]))

private lemma exact_cokernel_comp {U V W : A} (u : U ⟶ V) (v : V ⟶ W) :
    let α : cokernel u ⟶ cokernel (u ≫ v) :=
      cokernel.desc u (v ≫ cokernel.π (u ≫ v)) (by simp [← Category.assoc])
    let β : cokernel (u ≫ v) ⟶ cokernel v :=
      cokernel.desc (u ≫ v) (cokernel.π v) (by simp [Category.assoc])
    (ShortComplex.mk α β (by
      apply (cancel_epi (cokernel.π u)).mp
      dsimp only [α, β]
      rw [← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc,
        cokernel.condition, comp_zero])).Exact := by
  intro α β
  let S := ShortComplex.mk α β (by
    apply (cancel_epi (cokernel.π u)).mp
    dsimp only [α, β]
    rw [← Category.assoc, cokernel.π_desc, Category.assoc, cokernel.π_desc,
      cokernel.condition, comp_zero])
  have hβ_epi : Epi β := by
    have h : cokernel.π (u ≫ v) ≫ β = cokernel.π v := cokernel.π_desc _ _ _
    exact epi_of_epi_fac h
  refine S.exact_of_g_is_cokernel (CokernelCofork.IsColimit.ofπ β S.zero
    (fun {T} z hz ↦ cokernel.desc v (cokernel.π (u ≫ v) ≫ z) (by
      have hz' : α ≫ z = 0 := hz
      have h : cokernel.π u ≫ α ≫ z = 0 := by rw [hz', comp_zero]
      rw [← Category.assoc] at h
      simpa [α, Category.assoc] using h))
    (fun {T} z hz ↦ by
      apply (cancel_epi (cokernel.π (u ≫ v))).mp
      simp [β])
    (fun {T} z hz m hm ↦ by
      apply (cancel_epi β).mp
      rw [hm]
      apply (cancel_epi (cokernel.π (u ≫ v))).mp
      simp [β]))

end ExactnessOfKernelsAndCokernels

section Lemma41ToProp45

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]

/-- **Lemma 4.1 (sharp kernel repair)**: If `tensorRight X` and `tensorLeft N` preserve finite
limits, `P` is a two-sided Serre tensor-ideal, and `kernel f, kernel g ∈ P`, then
`kernel (f ⊗ₘ g) ∈ P`. -/
theorem kernel_tensorHom_mem_of_leftExact (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {M N X Y : A} (f : M ⟶ N) (g : X ⟶ Y)
    [PreservesFiniteLimits (tensorRight X)] [PreservesFiniteLimits (tensorLeft N)]
    (hf : P (kernel f)) (hg : P (kernel g)) :
    P (kernel (f ⊗ₘ g)) := by
  have h1 : P (kernel (f ▷ X)) := by
    have e : (tensorRight X).obj (kernel f) ≅ kernel (f ▷ X) :=
      PreservesKernel.iso (tensorRight X) f
    exact P.prop_of_iso e (IsTwoSidedTensorIdeal.tensor_right X hf)
  have h2 : P (kernel (N ◁ g)) := by
    have e : (tensorLeft N).obj (kernel g) ≅ kernel (N ◁ g) :=
      PreservesKernel.iso (tensorLeft N) g
    exact P.prop_of_iso e (IsTwoSidedTensorIdeal.tensor_left N hg)
  rw [MonoidalCategory.tensorHom_def]
  exact P.prop_X₂_of_exact (exact_kernel_comp (f ▷ X) (N ◁ g)) h1 h2

/-- **Lemma 4.1 (sharp cokernel repair)**: If `tensorRight X` and `tensorLeft N` preserve finite
colimits, `P` is a two-sided Serre tensor-ideal, and `cokernel f, cokernel g ∈ P`, then
`cokernel (f ⊗ₘ g) ∈ P`. -/
theorem cokernel_tensorHom_mem_of_rightExact (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    {M N X Y : A} (f : M ⟶ N) (g : X ⟶ Y)
    [PreservesFiniteColimits (tensorRight X)] [PreservesFiniteColimits (tensorLeft N)]
    (hf : P (cokernel f)) (hg : P (cokernel g)) :
    P (cokernel (f ⊗ₘ g)) := by
  have h1 : P (cokernel (f ▷ X)) := by
    have e : (tensorRight X).obj (cokernel f) ≅ cokernel (f ▷ X) :=
      PreservesCokernel.iso (tensorRight X) f
    exact P.prop_of_iso e (IsTwoSidedTensorIdeal.tensor_right X hf)
  have h2 : P (cokernel (N ◁ g)) := by
    have e : (tensorLeft N).obj (cokernel g) ≅ cokernel (N ◁ g) :=
      PreservesCokernel.iso (tensorLeft N) g
    exact P.prop_of_iso e (IsTwoSidedTensorIdeal.tensor_left N hg)
  rw [MonoidalCategory.tensorHom_def]
  exact P.prop_X₂_of_exact (exact_cokernel_comp (f ▷ X) (N ◁ g)) h1 h2

/-- **Lemma 4.1 (kernel part, biexact tensor product)**: If `A` has biexact tensor product and `P`
is a two-sided Serre tensor-ideal, then `kernel f, kernel g ∈ P` implies `kernel (f ⊗ₘ g) ∈ P`. -/
theorem kernel_tensorHom_mem (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} (f : M ⟶ N) (g : X ⟶ Y)
    (hf : P (kernel f)) (hg : P (kernel g)) :
    P (kernel (f ⊗ₘ g)) := by
  have : PreservesFiniteLimits (tensorRight X) :=
    IsBiexactMonoidal.preservesFiniteLimits_tensorRight X
  have : PreservesFiniteLimits (tensorLeft N) :=
    IsBiexactMonoidal.preservesFiniteLimits_tensorLeft N
  exact kernel_tensorHom_mem_of_leftExact P f g hf hg

/-- **Lemma 4.1 (cokernel part, biexact tensor product)**: If `A` has biexact tensor product and
`P` is a two-sided Serre tensor-ideal, then `cokernel f, cokernel g ∈ P` implies
`cokernel (f ⊗ₘ g) ∈ P`. -/
theorem cokernel_tensorHom_mem (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} (f : M ⟶ N) (g : X ⟶ Y)
    (hf : P (cokernel f)) (hg : P (cokernel g)) :
    P (cokernel (f ⊗ₘ g)) := by
  have : PreservesFiniteColimits (tensorRight X) :=
    IsBiexactMonoidal.preservesFiniteColimits_tensorRight X
  have : PreservesFiniteColimits (tensorLeft N) :=
    IsBiexactMonoidal.preservesFiniteColimits_tensorLeft N
  exact cokernel_tensorHom_mem_of_rightExact P f g hf hg

/-- The class `P.isoModSerre` is closed under tensor products when `A` has biexact tensor product
and `P` is a two-sided Serre tensor-ideal. -/
theorem isoModSerre_tensorHom (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} {f : M ⟶ N} {g : X ⟶ Y}
    (hf : P.isoModSerre f) (hg : P.isoModSerre g) :
    P.isoModSerre (f ⊗ₘ g) := by
  rw [P.isoModSerre_iff, P.monoModSerre_iff, P.epiModSerre_iff] at hf hg ⊢
  exact ⟨kernel_tensorHom_mem P f g hf.1 hg.1, cokernel_tensorHom_mem P f g hf.2 hg.2⟩

/-- **Lemma 4.2**: In an abelian monoidal category with biexact tensor product, the tensor product
of two monomorphisms is a monomorphism. -/
theorem mono_tensorHom_of_biexact [IsBiexactMonoidal A]
    {M' M X' X : A} (i₁ : M' ⟶ M) (i₂ : X' ⟶ X) [Mono i₁] [Mono i₂] :
    Mono (i₁ ⊗ₘ i₂) := by
  have : PreservesFiniteLimits (tensorRight X') :=
    IsBiexactMonoidal.preservesFiniteLimits_tensorRight X'
  have : PreservesFiniteLimits (tensorLeft M) :=
    IsBiexactMonoidal.preservesFiniteLimits_tensorLeft M
  have : Mono (i₁ ▷ X') := Functor.map_mono (tensorRight X') i₁
  have : Mono (M ◁ i₂) := Functor.map_mono (tensorLeft M) i₂
  rw [MonoidalCategory.tensorHom_def]
  exact mono_comp (i₁ ▷ X') (M ◁ i₂)

/-- **Lemma 4.3 (epimorphism part)**: In an abelian monoidal category with biexact tensor product,
the tensor product of two epimorphisms is an epimorphism. -/
theorem epi_tensorHom_of_biexact [IsBiexactMonoidal A]
    {N Q₁ Y Q₂ : A} (p₁ : N ⟶ Q₁) (p₂ : Y ⟶ Q₂) [Epi p₁] [Epi p₂] :
    Epi (p₁ ⊗ₘ p₂) := by
  have : PreservesFiniteColimits (tensorLeft N) :=
    IsBiexactMonoidal.preservesFiniteColimits_tensorLeft N
  have : PreservesFiniteColimits (tensorRight Q₂) :=
    IsBiexactMonoidal.preservesFiniteColimits_tensorRight Q₂
  have : Epi (N ◁ p₂) := Functor.map_epi (tensorLeft N) p₂
  have : Epi (p₁ ▷ Q₂) := Functor.map_epi (tensorRight Q₂) p₁
  rw [MonoidalCategory.tensorHom_def']
  exact epi_comp (N ◁ p₂) (p₁ ▷ Q₂)

/-- **Lemma 4.3 (quotient isomorphism)**: In an abelian monoidal category with biexact tensor
product, for epimorphisms `p₁ : N ⟶ Q₁` and `p₂ : Y ⟶ Q₂`, there is a canonical isomorphism
`Q₁ ⊗ Q₂ ≅ cokernel (kernel.ι (p₁ ⊗ₘ p₂))`. -/
noncomputable def tensor_quotient_iso_cokernel_kernel [IsBiexactMonoidal A]
    {N Q₁ Y Q₂ : A} (p₁ : N ⟶ Q₁) (p₂ : Y ⟶ Q₂) [Epi p₁] [Epi p₂] :
    Q₁ ⊗ Q₂ ≅ cokernel (kernel.ι (p₁ ⊗ₘ p₂)) := by
  have : Epi (p₁ ⊗ₘ p₂) := epi_tensorHom_of_biexact p₁ p₂
  exact (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι (p₁ ⊗ₘ p₂)) (kernel.condition _))
    (kernelIsKernel (p₁ ⊗ₘ p₂))).coconePointUniqueUpToIso
    (colimit.isColimit (parallelPair (kernel.ι (p₁ ⊗ₘ p₂)) 0))

/-- **Proposition 4.4**: Tensor product of two Gabriel roofs in an abelian monoidal category with
biexact tensor product modulo a two-sided Serre tensor-ideal `P`. -/
@[expose]
def GabrielRoof.tensor {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal] [IsBiexactMonoidal A]
    {M N X Y : A} (r₁ : GabrielRoof P M N) (r₂ : GabrielRoof P X Y) :
    GabrielRoof P (M ⊗ X) (N ⊗ Y) where
  sub := r₁.sub ⊗ r₂.sub
  incl := r₁.incl ⊗ₘ r₂.incl
  mono_incl :=
    have : Mono r₁.incl := r₁.mono_incl
    have : Mono r₂.incl := r₂.mono_incl
    mono_tensorHom_of_biexact r₁.incl r₂.incl
  cokernel_incl_mem := cokernel_tensorHom_mem P r₁.incl r₂.incl
    r₁.cokernel_incl_mem r₂.cokernel_incl_mem
  quot := r₁.quot ⊗ r₂.quot
  proj := r₁.proj ⊗ₘ r₂.proj
  epi_proj :=
    have : Epi r₁.proj := r₁.epi_proj
    have : Epi r₂.proj := r₂.epi_proj
    epi_tensorHom_of_biexact r₁.proj r₂.proj
  kernel_proj_mem := kernel_tensorHom_mem P r₁.proj r₂.proj
    r₁.kernel_proj_mem r₂.kernel_proj_mem
  hom := r₁.hom ⊗ₘ r₂.hom

@[simp]
theorem GabrielRoof.tensor_sub {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} (r₁ : GabrielRoof P M N) (r₂ : GabrielRoof P X Y) :
    (r₁.tensor r₂).sub = r₁.sub ⊗ r₂.sub := rfl

@[simp]
theorem GabrielRoof.tensor_incl {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} (r₁ : GabrielRoof P M N) (r₂ : GabrielRoof P X Y) :
    (r₁.tensor r₂).incl = r₁.incl ⊗ₘ r₂.incl := rfl

@[simp]
theorem GabrielRoof.tensor_quot {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} (r₁ : GabrielRoof P M N) (r₂ : GabrielRoof P X Y) :
    (r₁.tensor r₂).quot = r₁.quot ⊗ r₂.quot := rfl

@[simp]
theorem GabrielRoof.tensor_proj {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} (r₁ : GabrielRoof P M N) (r₂ : GabrielRoof P X Y) :
    (r₁.tensor r₂).proj = r₁.proj ⊗ₘ r₂.proj := rfl

@[simp]
theorem GabrielRoof.tensor_hom {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {M N X Y : A} (r₁ : GabrielRoof P M N) (r₂ : GabrielRoof P X Y) :
    (r₁.tensor r₂).hom = r₁.hom ⊗ₘ r₂.hom := rfl

/-- **Proposition 4.5**: The evaluation `(r₁.tensor r₂).eval T` of a tensor product of Gabriel
roofs in a Serre localization `T : A ⥤ D` depends only on `r₁.eval T` and `r₂.eval T`. -/
theorem gabrielRoof_tensor_eval_eq {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {D : Type u'} [Category.{v'} D] [Preadditive D]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre]
    {M N X Y : A} {r₁ r₁' : GabrielRoof P M N} {r₂ r₂' : GabrielRoof P X Y}
    (h₁ : r₁.eval T = r₁'.eval T) (h₂ : r₂.eval T = r₂'.eval T) :
    (r₁.tensor r₂).eval T = (r₁'.tensor r₂').eval T := by
  obtain ⟨r₁'', α₁, α₁', β₁, β₁', hα₁, hα₁', hβ₁, hβ₁', hf₁, hf₁'⟩ :=
    (gabrielRoof_eq_iff T r₁ r₁').mp h₁
  obtain ⟨r₂'', α₂, α₂', β₂, β₂', hα₂, hα₂', hβ₂, hβ₂', hf₂, hf₂'⟩ :=
    (gabrielRoof_eq_iff T r₂ r₂').mp h₂
  refine (gabrielRoof_eq_iff T (r₁.tensor r₂) (r₁'.tensor r₂')).mpr
    ⟨r₁''.tensor r₂'', α₁ ⊗ₘ α₂, α₁' ⊗ₘ α₂', β₁ ⊗ₘ β₂, β₁' ⊗ₘ β₂', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tensorHom_comp_tensorHom, hα₁, hα₂]
  · simp [tensorHom_comp_tensorHom, hα₁', hα₂']
  · simp [tensorHom_comp_tensorHom, hβ₁, hβ₂]
  · simp [tensorHom_comp_tensorHom, hβ₁', hβ₂']
  · simp [tensorHom_comp_tensorHom, hf₁, hf₂]
  · simp [tensorHom_comp_tensorHom, hf₁', hf₂']

private def trivialRoof (P : ObjectProperty A) [P.IsSerreClass] {M N : A} (f : M ⟶ N) :
    GabrielRoof P M N where
  sub := M
  incl := 𝟙 M
  mono_incl := inferInstance
  cokernel_incl_mem := P.prop_of_isZero (isZero_cokernel_of_epi (𝟙 M))
  quot := N
  proj := 𝟙 N
  epi_proj := inferInstance
  kernel_proj_mem := P.prop_of_isZero (isZero_kernel_of_mono (𝟙 N))
  hom := f

omit [MonoidalCategory A] in
private lemma eval_trivialRoof {P : ObjectProperty A} [P.IsSerreClass]
    {D : Type u'} [Category.{v'} D] (T : A ⥤ D) [T.IsLocalization P.isoModSerre]
    {M N : A} (f : M ⟶ N) :
    (trivialRoof P f).eval T = T.map f := by
  rw [GabrielRoof.eval_def]
  simp [trivialRoof]

/-- Evaluating the tensor product of trivial Gabriel roofs `ofHom P f` and `ofHom P g` yields
`T.map (f ⊗ₘ g)`. -/
@[simp]
theorem GabrielRoof.eval_tensor_ofHom {P : ObjectProperty A} [P.IsTwoSidedSerreTensorIdeal]
    [IsBiexactMonoidal A] {D : Type u'} [Category.{v'} D] [Preadditive D]
    (T : A ⥤ D) [T.Additive] [T.IsLocalization P.isoModSerre]
    {M N X Y : A} (f : M ⟶ N) (g : X ⟶ Y) :
    ((GabrielRoof.ofHom P f).tensor (GabrielRoof.ofHom P g)).eval T = T.map (f ⊗ₘ g) := by
  have h1 : (GabrielRoof.ofHom P f).eval T = (trivialRoof P f).eval T := by
    rw [GabrielRoof.eval_ofHom, eval_trivialRoof]
  have h2 : (GabrielRoof.ofHom P g).eval T = (trivialRoof P g).eval T := by
    rw [GabrielRoof.eval_ofHom, eval_trivialRoof]
  rw [gabrielRoof_tensor_eval_eq T h1 h2, GabrielRoof.eval_def]
  simp [trivialRoof]

end Lemma41ToProp45

section MonoidalQuotient

variable {A : Type u} [Category.{v} A] [Abelian A] [MonoidalCategory A]
  (P : ObjectProperty A) [P.IsTwoSidedSerreTensorIdeal]

private lemma canonFunctor_obj_surjective (X : SerreQuot P) :
    ∃ M : A, (canonFunctor P).obj M = X :=
  (Localization.Construction.objEquiv P.isoModSerre).surjective X

private lemma exists_right_rep {M N : A} (f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N) :
    ∃ (M' : A) (s : M' ⟶ M) (_ : P.isoModSerre s) (a : M' ⟶ N),
      (canonFunctor P).map s ≫ f = (canonFunctor P).map a := by
  obtain ⟨ψ, rfl⟩ :=
    Localization.exists_rightFraction (L := canonFunctor P) (W := P.isoModSerre) f
  exact ⟨ψ.X', ψ.s, ψ.hs, ψ.f,
    MorphismProperty.RightFraction.map_s_comp_map ψ (canonFunctor P)
      (Localization.inverts (canonFunctor P) P.isoModSerre)⟩

private lemma exists_left_rep {M N : A} (f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N) :
    ∃ (N' : A) (t : N ⟶ N') (_ : P.isoModSerre t) (b : M ⟶ N'),
      f ≫ (canonFunctor P).map t = (canonFunctor P).map b := by
  obtain ⟨ψ, rfl⟩ :=
    Localization.exists_leftFraction (L := canonFunctor P) (W := P.isoModSerre) f
  exact ⟨ψ.Y', ψ.s, ψ.hs, ψ.f,
    MorphismProperty.LeftFraction.map_comp_map_s ψ (canonFunctor P)
      (Localization.inverts (canonFunctor P) P.isoModSerre)⟩

variable [IsBiexactMonoidal A]

/-- Tensor product of morphisms between image objects `(canonFunctor P).obj M` in `SerreQuot P`. -/
noncomputable def tensorHomObj {M N X Y : A}
    (f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N)
    (g : (canonFunctor P).obj X ⟶ (canonFunctor P).obj Y) :
    (canonFunctor P).obj (M ⊗ X) ⟶ (canonFunctor P).obj (N ⊗ Y) :=
  let r₁ := (exists_gabrielRoof (P := P) (canonFunctor P) f).choose
  let r₂ := (exists_gabrielRoof (P := P) (canonFunctor P) g).choose
  (r₁.tensor r₂).eval (canonFunctor P)

private lemma tensorHomObj_eq_eval {M N X Y : A}
    (r₁ : GabrielRoof P M N) (r₂ : GabrielRoof P X Y)
    {f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N}
    {g : (canonFunctor P).obj X ⟶ (canonFunctor P).obj Y}
    (hf : r₁.eval (canonFunctor P) = f) (hg : r₂.eval (canonFunctor P) = g) :
    tensorHomObj P f g = (r₁.tensor r₂).eval (canonFunctor P) := by
  unfold tensorHomObj
  exact gabrielRoof_tensor_eval_eq (canonFunctor P)
    ((exists_gabrielRoof (P := P) (canonFunctor P) f).choose_spec.trans hf.symm)
    ((exists_gabrielRoof (P := P) (canonFunctor P) g).choose_spec.trans hg.symm)

private lemma tensorHomObj_map {M N X Y : A} (f : M ⟶ N) (g : X ⟶ Y) :
    tensorHomObj P ((canonFunctor P).map f) ((canonFunctor P).map g) =
      (canonFunctor P).map (f ⊗ₘ g) := by
  rw [tensorHomObj_eq_eval P (GabrielRoof.ofHom P f) (GabrielRoof.ofHom P g)
    (GabrielRoof.eval_ofHom _ f) (GabrielRoof.eval_ofHom _ g)]
  exact GabrielRoof.eval_tensor_ofHom (canonFunctor P) f g

private lemma map_comp_tensorHomObj_comp_map
    {M' M N N' X' X Y Y' : A}
    {u₁ : M' ⟶ M} {v₁ : N ⟶ N'} {u₂ : X' ⟶ X} {v₂ : Y ⟶ Y'}
    {f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N}
    {g : (canonFunctor P).obj X ⟶ (canonFunctor P).obj Y}
    {h₁ : M' ⟶ N'} {h₂ : X' ⟶ Y'}
    (hf : (canonFunctor P).map u₁ ≫ f ≫ (canonFunctor P).map v₁ = (canonFunctor P).map h₁)
    (hg : (canonFunctor P).map u₂ ≫ g ≫ (canonFunctor P).map v₂ = (canonFunctor P).map h₂) :
    (canonFunctor P).map (u₁ ⊗ₘ u₂) ≫ tensorHomObj P f g ≫
      (canonFunctor P).map (v₁ ⊗ₘ v₂) = (canonFunctor P).map (h₁ ⊗ₘ h₂) := by
  obtain ⟨r₁, hr₁⟩ := exists_gabrielRoof (P := P) (canonFunctor P) f
  obtain ⟨r₂, hr₂⟩ := exists_gabrielRoof (P := P) (canonFunctor P) g
  rw [tensorHomObj_eq_eval P r₁ r₂ hr₁ hr₂]
  let p₁ : pullback u₁ r₁.incl ⟶ M' := pullback.fst u₁ r₁.incl
  let q₁ : pullback u₁ r₁.incl ⟶ r₁.sub := pullback.snd u₁ r₁.incl
  have hp₁ : P.isoModSerre p₁ :=
    P.isoModSerre.of_isPullback (IsPullback.of_hasPullback u₁ r₁.incl).flip r₁.isoModSerre_incl
  let a₁ : N' ⟶ pushout v₁ r₁.proj := pushout.inl v₁ r₁.proj
  let b₁ : r₁.quot ⟶ pushout v₁ r₁.proj := pushout.inr v₁ r₁.proj
  have ha₁ : P.isoModSerre a₁ :=
    P.isoModSerre.of_isPushout (IsPushout.of_hasPushout v₁ r₁.proj) r₁.isoModSerre_proj
  let d₁ : pullback u₁ r₁.incl ⟶ pushout v₁ r₁.proj := p₁ ≫ h₁ ≫ a₁
  let e₁ : pullback u₁ r₁.incl ⟶ pushout v₁ r₁.proj := q₁ ≫ r₁.hom ≫ b₁
  have hde₁ : (canonFunctor P).map (d₁ - e₁) = 0 := by
    rw [(canonFunctor P).map_sub, sub_eq_zero]
    have h1 : (canonFunctor P).map d₁ =
        (canonFunctor P).map (p₁ ≫ u₁) ≫ f ≫ (canonFunctor P).map (v₁ ≫ a₁) := by
      dsimp only [d₁]
      rw [Functor.map_comp, Functor.map_comp, ← hf]
      simp [Category.assoc]
    have h2 : (canonFunctor P).map e₁ =
        (canonFunctor P).map (q₁ ≫ r₁.incl) ≫ f ≫ (canonFunctor P).map (r₁.proj ≫ b₁) := by
      dsimp only [e₁]
      rw [← hr₁]
      simp [Category.assoc]
    rw [h1, h2, pullback.condition, pushout.condition]
  let c₁ : pushout v₁ r₁.proj ⟶ cokernel (d₁ - e₁) := cokernel.π (d₁ - e₁)
  have hc₁ : P.isoModSerre c₁ :=
    P.isoModSerre_of_epi c₁
      ((P.monoModSerre_iff c₁).mpr ((map_eq_zero_iff (canonFunctor P) (d₁ - e₁)).mp hde₁))
  have hde₁c : d₁ ≫ c₁ = e₁ ≫ c₁ := by
    have h0 : (d₁ - e₁) ≫ c₁ = 0 := cokernel.condition (d₁ - e₁)
    rw [Preadditive.sub_comp, sub_eq_zero] at h0
    exact h0
  let p₂ : pullback u₂ r₂.incl ⟶ X' := pullback.fst u₂ r₂.incl
  let q₂ : pullback u₂ r₂.incl ⟶ r₂.sub := pullback.snd u₂ r₂.incl
  have hp₂ : P.isoModSerre p₂ :=
    P.isoModSerre.of_isPullback (IsPullback.of_hasPullback u₂ r₂.incl).flip r₂.isoModSerre_incl
  let a₂ : Y' ⟶ pushout v₂ r₂.proj := pushout.inl v₂ r₂.proj
  let b₂ : r₂.quot ⟶ pushout v₂ r₂.proj := pushout.inr v₂ r₂.proj
  have ha₂ : P.isoModSerre a₂ :=
    P.isoModSerre.of_isPushout (IsPushout.of_hasPushout v₂ r₂.proj) r₂.isoModSerre_proj
  let d₂ : pullback u₂ r₂.incl ⟶ pushout v₂ r₂.proj := p₂ ≫ h₂ ≫ a₂
  let e₂ : pullback u₂ r₂.incl ⟶ pushout v₂ r₂.proj := q₂ ≫ r₂.hom ≫ b₂
  have hde₂ : (canonFunctor P).map (d₂ - e₂) = 0 := by
    rw [(canonFunctor P).map_sub, sub_eq_zero]
    have h1 : (canonFunctor P).map d₂ =
        (canonFunctor P).map (p₂ ≫ u₂) ≫ g ≫ (canonFunctor P).map (v₂ ≫ a₂) := by
      dsimp only [d₂]
      rw [Functor.map_comp, Functor.map_comp, ← hg]
      simp [Category.assoc]
    have h2 : (canonFunctor P).map e₂ =
        (canonFunctor P).map (q₂ ≫ r₂.incl) ≫ g ≫ (canonFunctor P).map (r₂.proj ≫ b₂) := by
      dsimp only [e₂]
      rw [← hr₂]
      simp [Category.assoc]
    rw [h1, h2, pullback.condition, pushout.condition]
  let c₂ : pushout v₂ r₂.proj ⟶ cokernel (d₂ - e₂) := cokernel.π (d₂ - e₂)
  have hc₂ : P.isoModSerre c₂ :=
    P.isoModSerre_of_epi c₂
      ((P.monoModSerre_iff c₂).mpr ((map_eq_zero_iff (canonFunctor P) (d₂ - e₂)).mp hde₂))
  have hde₂c : d₂ ≫ c₂ = e₂ ≫ c₂ := by
    have h0 : (d₂ - e₂) ≫ c₂ = 0 := cokernel.condition (d₂ - e₂)
    rw [Preadditive.sub_comp, sub_eq_zero] at h0
    exact h0
  have hp_iso : IsIso ((canonFunctor P).map (p₁ ⊗ₘ p₂)) :=
    Localization.inverts (canonFunctor P) P.isoModSerre _ (isoModSerre_tensorHom P hp₁ hp₂)
  have hac_iso : IsIso ((canonFunctor P).map ((a₁ ≫ c₁) ⊗ₘ (a₂ ≫ c₂))) :=
    Localization.inverts (canonFunctor P) P.isoModSerre _
      (isoModSerre_tensorHom P (P.isoModSerre.comp_mem _ _ ha₁ hc₁)
        (P.isoModSerre.comp_mem _ _ ha₂ hc₂))
  apply (cancel_epi ((canonFunctor P).map (p₁ ⊗ₘ p₂))).mp
  apply (cancel_mono ((canonFunctor P).map ((a₁ ≫ c₁) ⊗ₘ (a₂ ≫ c₂)))).mp
  have hpu : (p₁ ⊗ₘ p₂) ≫ (u₁ ⊗ₘ u₂) = (q₁ ⊗ₘ q₂) ≫ (r₁.incl ⊗ₘ r₂.incl) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      pullback.condition, pullback.condition]
  have hva : (v₁ ⊗ₘ v₂) ≫ ((a₁ ≫ c₁) ⊗ₘ (a₂ ≫ c₂)) =
      (r₁.proj ⊗ₘ r₂.proj) ≫ ((b₁ ≫ c₁) ⊗ₘ (b₂ ≫ c₂)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    congr 1
    · rw [← Category.assoc, pushout.condition, Category.assoc]
    · rw [← Category.assoc, pushout.condition, Category.assoc]
  have heval : (canonFunctor P).map (r₁.incl ⊗ₘ r₂.incl) ≫
      (r₁.tensor r₂).eval (canonFunctor P) ≫ (canonFunctor P).map (r₁.proj ⊗ₘ r₂.proj) =
      (canonFunctor P).map (r₁.hom ⊗ₘ r₂.hom) :=
    GabrielRoof.map_incl_comp_eval_comp_map_proj (canonFunctor P) (r₁.tensor r₂)
  have hL : (canonFunctor P).map (p₁ ⊗ₘ p₂) ≫
      (canonFunctor P).map (u₁ ⊗ₘ u₂) ≫ (r₁.tensor r₂).eval (canonFunctor P) ≫
        (canonFunctor P).map (v₁ ⊗ₘ v₂) ≫
      (canonFunctor P).map ((a₁ ≫ c₁) ⊗ₘ (a₂ ≫ c₂)) =
      (canonFunctor P).map ((e₁ ≫ c₁) ⊗ₘ (e₂ ≫ c₂)) := by
    calc
      (canonFunctor P).map (p₁ ⊗ₘ p₂) ≫
          (canonFunctor P).map (u₁ ⊗ₘ u₂) ≫ (r₁.tensor r₂).eval (canonFunctor P) ≫
            (canonFunctor P).map (v₁ ⊗ₘ v₂) ≫
          (canonFunctor P).map ((a₁ ≫ c₁) ⊗ₘ (a₂ ≫ c₂))
          = (canonFunctor P).map ((p₁ ⊗ₘ p₂) ≫ (u₁ ⊗ₘ u₂)) ≫
              (r₁.tensor r₂).eval (canonFunctor P) ≫
              (canonFunctor P).map ((v₁ ⊗ₘ v₂) ≫ ((a₁ ≫ c₁) ⊗ₘ (a₂ ≫ c₂))) := by
            rw [Functor.map_comp, Functor.map_comp]
            simp only [Category.assoc]
      _ = (canonFunctor P).map (q₁ ⊗ₘ q₂) ≫
            ((canonFunctor P).map (r₁.incl ⊗ₘ r₂.incl) ≫ (r₁.tensor r₂).eval (canonFunctor P) ≫
              (canonFunctor P).map (r₁.proj ⊗ₘ r₂.proj)) ≫
            (canonFunctor P).map ((b₁ ≫ c₁) ⊗ₘ (b₂ ≫ c₂)) := by
            rw [hpu, hva, Functor.map_comp, Functor.map_comp]
            simp only [Category.assoc]
      _ = (canonFunctor P).map (q₁ ⊗ₘ q₂) ≫
            (canonFunctor P).map (r₁.hom ⊗ₘ r₂.hom) ≫
            (canonFunctor P).map ((b₁ ≫ c₁) ⊗ₘ (b₂ ≫ c₂)) := by
            rw [heval]
      _ = (canonFunctor P).map ((e₁ ≫ c₁) ⊗ₘ (e₂ ≫ c₂)) := by
            rw [← Functor.map_comp, ← Functor.map_comp,
              tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
            simp [e₁, e₂, Category.assoc]
  have hR : (canonFunctor P).map (p₁ ⊗ₘ p₂) ≫ (canonFunctor P).map (h₁ ⊗ₘ h₂) ≫
      (canonFunctor P).map ((a₁ ≫ c₁) ⊗ₘ (a₂ ≫ c₂)) =
      (canonFunctor P).map ((d₁ ≫ c₁) ⊗ₘ (d₂ ≫ c₂)) := by
    rw [← Functor.map_comp, ← Functor.map_comp,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [d₁, d₂, Category.assoc]
  simp only [Category.assoc]
  rw [hL, hR, hde₁c, hde₂c]

private lemma map_comp_tensorHomObj
    {M' M N X' X Y : A}
    {u₁ : M' ⟶ M} {u₂ : X' ⟶ X}
    {f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N}
    {g : (canonFunctor P).obj X ⟶ (canonFunctor P).obj Y}
    {h₁ : M' ⟶ N} {h₂ : X' ⟶ Y}
    (hf : (canonFunctor P).map u₁ ≫ f = (canonFunctor P).map h₁)
    (hg : (canonFunctor P).map u₂ ≫ g = (canonFunctor P).map h₂) :
    (canonFunctor P).map (u₁ ⊗ₘ u₂) ≫ tensorHomObj P f g =
      (canonFunctor P).map (h₁ ⊗ₘ h₂) := by
  have h := map_comp_tensorHomObj_comp_map P (v₁ := 𝟙 N) (v₂ := 𝟙 Y)
    (by simpa using hf) (by simpa using hg)
  rw [id_tensorHom_id, (canonFunctor P).map_id, Category.comp_id] at h
  exact h

private lemma tensorHomObj_comp_map
    {M N N' X Y Y' : A}
    {v₁ : N ⟶ N'} {v₂ : Y ⟶ Y'}
    {f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N}
    {g : (canonFunctor P).obj X ⟶ (canonFunctor P).obj Y}
    {h₁ : M ⟶ N'} {h₂ : X ⟶ Y'}
    (hf : f ≫ (canonFunctor P).map v₁ = (canonFunctor P).map h₁)
    (hg : g ≫ (canonFunctor P).map v₂ = (canonFunctor P).map h₂) :
    tensorHomObj P f g ≫ (canonFunctor P).map (v₁ ⊗ₘ v₂) =
      (canonFunctor P).map (h₁ ⊗ₘ h₂) := by
  have h := map_comp_tensorHomObj_comp_map P (u₁ := 𝟙 M) (u₂ := 𝟙 X)
    (by simpa using hf) (by simpa using hg)
  rw [id_tensorHom_id, (canonFunctor P).map_id, Category.id_comp] at h
  exact h

private lemma tensorHomObj_comp_tensorHomObj {M₁ N₁ K₁ M₂ N₂ K₂ : A}
    (f₁ : (canonFunctor P).obj M₁ ⟶ (canonFunctor P).obj N₁)
    (f₂ : (canonFunctor P).obj M₂ ⟶ (canonFunctor P).obj N₂)
    (g₁ : (canonFunctor P).obj N₁ ⟶ (canonFunctor P).obj K₁)
    (g₂ : (canonFunctor P).obj N₂ ⟶ (canonFunctor P).obj K₂) :
    tensorHomObj P f₁ f₂ ≫ tensorHomObj P g₁ g₂ =
      tensorHomObj P (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  obtain ⟨X₁', s₁, hs₁, a₁, hfa₁⟩ := exists_right_rep P f₁
  obtain ⟨X₂', s₂, hs₂, a₂, hfa₂⟩ := exists_right_rep P f₂
  obtain ⟨Z₁', t₁, ht₁, b₁, hgb₁⟩ := exists_left_rep P g₁
  obtain ⟨Z₂', t₂, ht₂, b₂, hgb₂⟩ := exists_left_rep P g₂
  have hs_iso : IsIso ((canonFunctor P).map (s₁ ⊗ₘ s₂)) :=
    Localization.inverts (canonFunctor P) P.isoModSerre _ (isoModSerre_tensorHom P hs₁ hs₂)
  have ht_iso : IsIso ((canonFunctor P).map (t₁ ⊗ₘ t₂)) :=
    Localization.inverts (canonFunctor P) P.isoModSerre _ (isoModSerre_tensorHom P ht₁ ht₂)
  apply (cancel_epi ((canonFunctor P).map (s₁ ⊗ₘ s₂))).mp
  apply (cancel_mono ((canonFunctor P).map (t₁ ⊗ₘ t₂))).mp
  have h1 : (canonFunctor P).map (s₁ ⊗ₘ s₂) ≫ tensorHomObj P f₁ f₂ =
      (canonFunctor P).map (a₁ ⊗ₘ a₂) :=
    map_comp_tensorHomObj P hfa₁ hfa₂
  have h2 : tensorHomObj P g₁ g₂ ≫ (canonFunctor P).map (t₁ ⊗ₘ t₂) =
      (canonFunctor P).map (b₁ ⊗ₘ b₂) :=
    tensorHomObj_comp_map P hgb₁ hgb₂
  have hfg₁ : (canonFunctor P).map s₁ ≫ (f₁ ≫ g₁) ≫ (canonFunctor P).map t₁ =
      (canonFunctor P).map (a₁ ≫ b₁) := by
    rw [← Category.assoc, ← Category.assoc, hfa₁, Category.assoc, hgb₁, ← (canonFunctor P).map_comp]
  have hfg₂ : (canonFunctor P).map s₂ ≫ (f₂ ≫ g₂) ≫ (canonFunctor P).map t₂ =
      (canonFunctor P).map (a₂ ≫ b₂) := by
    rw [← Category.assoc, ← Category.assoc, hfa₂, Category.assoc, hgb₂, ← (canonFunctor P).map_comp]
  have h3 := map_comp_tensorHomObj_comp_map P hfg₁ hfg₂
  simp only [Category.assoc]
  calc
    (canonFunctor P).map (s₁ ⊗ₘ s₂) ≫
        tensorHomObj P f₁ f₂ ≫ tensorHomObj P g₁ g₂ ≫
        (canonFunctor P).map (t₁ ⊗ₘ t₂)
        = ((canonFunctor P).map (s₁ ⊗ₘ s₂) ≫ tensorHomObj P f₁ f₂) ≫
            (tensorHomObj P g₁ g₂ ≫ (canonFunctor P).map (t₁ ⊗ₘ t₂)) := by
          simp only [Category.assoc]
    _ = (canonFunctor P).map (a₁ ⊗ₘ a₂) ≫ (canonFunctor P).map (b₁ ⊗ₘ b₂) := by
          rw [h1, h2]
    _ = (canonFunctor P).map ((a₁ ≫ b₁) ⊗ₘ (a₂ ≫ b₂)) := by
          rw [← Functor.map_comp, tensorHom_comp_tensorHom]
    _ = (canonFunctor P).map (s₁ ⊗ₘ s₂) ≫ tensorHomObj P (f₁ ≫ g₁) (f₂ ≫ g₂) ≫
          (canonFunctor P).map (t₁ ⊗ₘ t₂) := h3.symm

private lemma tensorHomObj_associator_naturality {M₁ M₂ M₃ N₁ N₂ N₃ : A}
    (f₁ : (canonFunctor P).obj M₁ ⟶ (canonFunctor P).obj N₁)
    (f₂ : (canonFunctor P).obj M₂ ⟶ (canonFunctor P).obj N₂)
    (f₃ : (canonFunctor P).obj M₃ ⟶ (canonFunctor P).obj N₃) :
    tensorHomObj P (tensorHomObj P f₁ f₂) f₃ ≫ (canonFunctor P).map (α_ N₁ N₂ N₃).hom =
      (canonFunctor P).map (α_ M₁ M₂ M₃).hom ≫ tensorHomObj P f₁ (tensorHomObj P f₂ f₃) := by
  obtain ⟨X₁', s₁, hs₁, a₁, hfa₁⟩ := exists_right_rep P f₁
  obtain ⟨X₂', s₂, hs₂, a₂, hfa₂⟩ := exists_right_rep P f₂
  obtain ⟨X₃', s₃, hs₃, a₃, hfa₃⟩ := exists_right_rep P f₃
  have hs12 : P.isoModSerre (s₁ ⊗ₘ s₂) := isoModSerre_tensorHom P hs₁ hs₂
  have hs123 : IsIso ((canonFunctor P).map ((s₁ ⊗ₘ s₂) ⊗ₘ s₃)) :=
    Localization.inverts (canonFunctor P) P.isoModSerre _
      (isoModSerre_tensorHom P hs12 hs₃)
  apply (cancel_epi ((canonFunctor P).map ((s₁ ⊗ₘ s₂) ⊗ₘ s₃))).mp
  have h12 : (canonFunctor P).map (s₁ ⊗ₘ s₂) ≫ tensorHomObj P f₁ f₂ =
      (canonFunctor P).map (a₁ ⊗ₘ a₂) :=
    map_comp_tensorHomObj P hfa₁ hfa₂
  have h23 : (canonFunctor P).map (s₂ ⊗ₘ s₃) ≫ tensorHomObj P f₂ f₃ =
      (canonFunctor P).map (a₂ ⊗ₘ a₃) :=
    map_comp_tensorHomObj P hfa₂ hfa₃
  have h123 : (canonFunctor P).map ((s₁ ⊗ₘ s₂) ⊗ₘ s₃) ≫
      tensorHomObj P (tensorHomObj P f₁ f₂) f₃ =
      (canonFunctor P).map ((a₁ ⊗ₘ a₂) ⊗ₘ a₃) :=
    map_comp_tensorHomObj P h12 hfa₃
  have h1_23 : (canonFunctor P).map (s₁ ⊗ₘ (s₂ ⊗ₘ s₃)) ≫
      tensorHomObj P f₁ (tensorHomObj P f₂ f₃) =
      (canonFunctor P).map (a₁ ⊗ₘ (a₂ ⊗ₘ a₃)) :=
    map_comp_tensorHomObj P hfa₁ h23
  rw [← Category.assoc, h123, ← (canonFunctor P).map_comp, associator_naturality,
    ← Category.assoc, ← (canonFunctor P).map_comp, associator_naturality,
    (canonFunctor P).map_comp, (canonFunctor P).map_comp, Category.assoc, h1_23]

private lemma tensorHomObj_leftUnitor_naturality {M N : A}
    (f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N) :
    tensorHomObj P (𝟙 ((canonFunctor P).obj (𝟙_ A))) f ≫ (canonFunctor P).map (λ_ N).hom =
      (canonFunctor P).map (λ_ M).hom ≫ f := by
  obtain ⟨X', s, hs, a, hfa⟩ := exists_right_rep P f
  have hiso : IsIso ((canonFunctor P).map (𝟙 (𝟙_ A) ⊗ₘ s)) :=
    Localization.inverts (canonFunctor P) P.isoModSerre _
      (isoModSerre_tensorHom P (P.isoModSerre.id_mem _) hs)
  apply (cancel_epi ((canonFunctor P).map (𝟙 (𝟙_ A) ⊗ₘ s))).mp
  have hid : (canonFunctor P).map (𝟙 (𝟙_ A)) ≫ 𝟙 ((canonFunctor P).obj (𝟙_ A)) =
      (canonFunctor P).map (𝟙 (𝟙_ A)) := by simp
  have h1 := map_comp_tensorHomObj P hid hfa
  have hnat_s : (𝟙 (𝟙_ A) ⊗ₘ s) ≫ (λ_ M).hom = (λ_ X').hom ≫ s := by
    simp [id_tensorHom]
  have hnat_a : (𝟙 (𝟙_ A) ⊗ₘ a) ≫ (λ_ N).hom = (λ_ X').hom ≫ a := by
    simp [id_tensorHom]
  rw [← Category.assoc, h1, ← (canonFunctor P).map_comp, hnat_a,
    ← Category.assoc, ← (canonFunctor P).map_comp, hnat_s,
    (canonFunctor P).map_comp, (canonFunctor P).map_comp, Category.assoc, hfa]

private lemma tensorHomObj_rightUnitor_naturality {M N : A}
    (f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N) :
    tensorHomObj P f (𝟙 ((canonFunctor P).obj (𝟙_ A))) ≫ (canonFunctor P).map (ρ_ N).hom =
      (canonFunctor P).map (ρ_ M).hom ≫ f := by
  obtain ⟨X', s, hs, a, hfa⟩ := exists_right_rep P f
  have hiso : IsIso ((canonFunctor P).map (s ⊗ₘ 𝟙 (𝟙_ A))) :=
    Localization.inverts (canonFunctor P) P.isoModSerre _
      (isoModSerre_tensorHom P hs (P.isoModSerre.id_mem _))
  apply (cancel_epi ((canonFunctor P).map (s ⊗ₘ 𝟙 (𝟙_ A)))).mp
  have hid : (canonFunctor P).map (𝟙 (𝟙_ A)) ≫ 𝟙 ((canonFunctor P).obj (𝟙_ A)) =
      (canonFunctor P).map (𝟙 (𝟙_ A)) := by simp
  have h1 := map_comp_tensorHomObj P hfa hid
  have hnat_s : (s ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ M).hom = (ρ_ X').hom ≫ s := by
    simp [tensorHom_id]
  have hnat_a : (a ⊗ₘ 𝟙 (𝟙_ A)) ≫ (ρ_ N).hom = (ρ_ X').hom ≫ a := by
    simp [tensorHom_id]
  rw [← Category.assoc, h1, ← (canonFunctor P).map_comp, hnat_a,
    ← Category.assoc, ← (canonFunctor P).map_comp, hnat_s,
    (canonFunctor P).map_comp, (canonFunctor P).map_comp, Category.assoc, hfa]

private lemma tensorHomObj_pentagon (A₁ A₂ A₃ A₄ : A) :
    tensorHomObj P ((canonFunctor P).map (α_ A₁ A₂ A₃).hom) (𝟙 ((canonFunctor P).obj A₄)) ≫
        (canonFunctor P).map (α_ A₁ (A₂ ⊗ A₃) A₄).hom ≫
        tensorHomObj P (𝟙 ((canonFunctor P).obj A₁)) ((canonFunctor P).map (α_ A₂ A₃ A₄).hom) =
      (canonFunctor P).map (α_ (A₁ ⊗ A₂) A₃ A₄).hom ≫
        (canonFunctor P).map (α_ A₁ A₂ (A₃ ⊗ A₄)).hom := by
  rw [← (canonFunctor P).map_id A₄, ← (canonFunctor P).map_id A₁,
    tensorHomObj_map, tensorHomObj_map,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  simp [tensorHom_id, id_tensorHom]

private lemma tensorHomObj_triangle (M N : A) :
    (canonFunctor P).map (α_ M (𝟙_ A) N).hom ≫
        tensorHomObj P (𝟙 ((canonFunctor P).obj M)) ((canonFunctor P).map (λ_ N).hom) =
      tensorHomObj P ((canonFunctor P).map (ρ_ M).hom) (𝟙 ((canonFunctor P).obj N)) := by
  rw [← (canonFunctor P).map_id M, ← (canonFunctor P).map_id N,
    tensorHomObj_map, tensorHomObj_map, ← Functor.map_comp]
  congr 1
  simp [tensorHom_id, id_tensorHom]

/-- The underlying object in `A` corresponding to an object of `SerreQuot P`. -/
abbrev serreQuotObj (X : SerreQuot P) : A :=
  (Localization.Construction.objEquiv P.isoModSerre).symm X

/-- **Definition 4.6**: Tensor product of morphisms in the Gabriel quotient category `SerreQuot P`,
defined by representing each morphism by a Gabriel roof and evaluating their roof tensor product. -/
noncomputable def serreQuotTensorHom {X₁ Y₁ X₂ Y₂ : SerreQuot P}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (canonFunctor P).obj (serreQuotObj P X₁ ⊗ serreQuotObj P X₂) ⟶
      (canonFunctor P).obj (serreQuotObj P Y₁ ⊗ serreQuotObj P Y₂) :=
  tensorHomObj P
    (eqToHom ((Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply X₁) ≫
      f ≫ eqToHom ((Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply Y₁).symm)
    (eqToHom ((Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply X₂) ≫
      g ≫ eqToHom ((Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply Y₂).symm)

private lemma serreQuotTensorHom_obj {M N X Y : A}
    (f : (canonFunctor P).obj M ⟶ (canonFunctor P).obj N)
    (g : (canonFunctor P).obj X ⟶ (canonFunctor P).obj Y) :
    serreQuotTensorHom P f g = tensorHomObj P f g := by
  unfold serreQuotTensorHom
  change tensorHomObj P (𝟙 _ ≫ f ≫ 𝟙 _) (𝟙 _ ≫ g ≫ 𝟙 _) = tensorHomObj P f g
  simp only [Category.id_comp, Category.comp_id]

/-- **Definition 4.6**: The monoidal category structure data on the Gabriel quotient category
`SerreQuot P` induced by a biexact tensor product and a two-sided Serre tensor-ideal `P`. -/
@[expose, instance_reducible]
noncomputable def serreQuotMonoidalCategoryStruct : MonoidalCategoryStruct (SerreQuot P) where
  tensorObj X Y := (canonFunctor P).obj (serreQuotObj P X ⊗ serreQuotObj P Y)
  whiskerLeft X _ _ g := serreQuotTensorHom P (𝟙 X) g
  whiskerRight f Y := serreQuotTensorHom P f (𝟙 Y)
  tensorHom f g := serreQuotTensorHom P f g
  tensorUnit := (canonFunctor P).obj (𝟙_ A)
  associator X Y Z :=
    (canonFunctor P).mapIso (α_ (serreQuotObj P X) (serreQuotObj P Y) (serreQuotObj P Z))
  leftUnitor X :=
    (canonFunctor P).mapIso (λ_ (serreQuotObj P X)) ≪≫
      eqToIso ((Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply X)
  rightUnitor X :=
    (canonFunctor P).mapIso (ρ_ (serreQuotObj P X)) ≪≫
      eqToIso ((Localization.Construction.objEquiv P.isoModSerre).apply_symm_apply X)

/-- **Proposition 4.8**: With the tensor product, associator, and unitors of Definition 4.6, the
Gabriel quotient `SerreQuot P` is a monoidal category. -/
@[expose, instance_reducible]
noncomputable def serreQuotMonoidalCategory : MonoidalCategory (SerreQuot P) where
  toMonoidalCategoryStruct := serreQuotMonoidalCategoryStruct P
  tensorHom_def := fun {X₁ Y₁ X₂ Y₂} f g ↦ by
    obtain ⟨M₁, rfl⟩ := canonFunctor_obj_surjective P X₁
    obtain ⟨N₁, rfl⟩ := canonFunctor_obj_surjective P Y₁
    obtain ⟨M₂, rfl⟩ := canonFunctor_obj_surjective P X₂
    obtain ⟨N₂, rfl⟩ := canonFunctor_obj_surjective P Y₂
    change serreQuotTensorHom P f g =
      serreQuotTensorHom P f (𝟙 ((canonFunctor P).obj M₂)) ≫
        serreQuotTensorHom P (𝟙 ((canonFunctor P).obj N₁)) g
    rw [serreQuotTensorHom_obj, serreQuotTensorHom_obj, serreQuotTensorHom_obj]
    exact (by
      rw [tensorHomObj_comp_tensorHomObj, Category.comp_id, Category.id_comp] :
      tensorHomObj P f g =
        tensorHomObj P f (𝟙 ((canonFunctor P).obj M₂)) ≫
          tensorHomObj P (𝟙 ((canonFunctor P).obj N₁)) g)
  id_tensorHom_id := fun X Y ↦ by
    obtain ⟨M, rfl⟩ := canonFunctor_obj_surjective P X
    obtain ⟨N, rfl⟩ := canonFunctor_obj_surjective P Y
    change serreQuotTensorHom P (𝟙 ((canonFunctor P).obj M)) (𝟙 ((canonFunctor P).obj N)) =
      𝟙 ((canonFunctor P).obj (M ⊗ N))
    rw [serreQuotTensorHom_obj, ← (canonFunctor P).map_id M, ← (canonFunctor P).map_id N,
      tensorHomObj_map, id_tensorHom_id, (canonFunctor P).map_id]
  tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ ↦ by
    obtain ⟨M₁, rfl⟩ := canonFunctor_obj_surjective P X₁
    obtain ⟨N₁, rfl⟩ := canonFunctor_obj_surjective P Y₁
    obtain ⟨K₁, rfl⟩ := canonFunctor_obj_surjective P Z₁
    obtain ⟨M₂, rfl⟩ := canonFunctor_obj_surjective P X₂
    obtain ⟨N₂, rfl⟩ := canonFunctor_obj_surjective P Y₂
    obtain ⟨K₂, rfl⟩ := canonFunctor_obj_surjective P Z₂
    change serreQuotTensorHom P f₁ f₂ ≫ serreQuotTensorHom P g₁ g₂ =
      serreQuotTensorHom P (f₁ ≫ g₁) (f₂ ≫ g₂)
    rw [serreQuotTensorHom_obj, serreQuotTensorHom_obj, serreQuotTensorHom_obj]
    exact tensorHomObj_comp_tensorHomObj P f₁ f₂ g₁ g₂
  whiskerLeft_id := fun X Y ↦ by
    obtain ⟨M, rfl⟩ := canonFunctor_obj_surjective P X
    obtain ⟨N, rfl⟩ := canonFunctor_obj_surjective P Y
    change serreQuotTensorHom P (𝟙 ((canonFunctor P).obj M)) (𝟙 ((canonFunctor P).obj N)) =
      𝟙 ((canonFunctor P).obj (M ⊗ N))
    rw [serreQuotTensorHom_obj, ← (canonFunctor P).map_id M, ← (canonFunctor P).map_id N,
      tensorHomObj_map, id_tensorHom_id, (canonFunctor P).map_id]
  id_whiskerRight := fun X Y ↦ by
    obtain ⟨M, rfl⟩ := canonFunctor_obj_surjective P X
    obtain ⟨N, rfl⟩ := canonFunctor_obj_surjective P Y
    change serreQuotTensorHom P (𝟙 ((canonFunctor P).obj M)) (𝟙 ((canonFunctor P).obj N)) =
      𝟙 ((canonFunctor P).obj (M ⊗ N))
    rw [serreQuotTensorHom_obj, ← (canonFunctor P).map_id M, ← (canonFunctor P).map_id N,
      tensorHomObj_map, id_tensorHom_id, (canonFunctor P).map_id]
  associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ ↦ by
    obtain ⟨M₁, rfl⟩ := canonFunctor_obj_surjective P X₁
    obtain ⟨M₂, rfl⟩ := canonFunctor_obj_surjective P X₂
    obtain ⟨M₃, rfl⟩ := canonFunctor_obj_surjective P X₃
    obtain ⟨N₁, rfl⟩ := canonFunctor_obj_surjective P Y₁
    obtain ⟨N₂, rfl⟩ := canonFunctor_obj_surjective P Y₂
    obtain ⟨N₃, rfl⟩ := canonFunctor_obj_surjective P Y₃
    change serreQuotTensorHom P (serreQuotTensorHom P f₁ f₂) f₃ ≫
        (canonFunctor P).map (α_ N₁ N₂ N₃).hom =
      (canonFunctor P).map (α_ M₁ M₂ M₃).hom ≫
        serreQuotTensorHom P f₁ (serreQuotTensorHom P f₂ f₃)
    rw [serreQuotTensorHom_obj, serreQuotTensorHom_obj, serreQuotTensorHom_obj,
      serreQuotTensorHom_obj]
    exact tensorHomObj_associator_naturality P f₁ f₂ f₃
  leftUnitor_naturality := fun {X Y} f ↦ by
    obtain ⟨M, rfl⟩ := canonFunctor_obj_surjective P X
    obtain ⟨N, rfl⟩ := canonFunctor_obj_surjective P Y
    change serreQuotTensorHom P (𝟙 ((canonFunctor P).obj (𝟙_ A))) f ≫
        ((canonFunctor P).map (λ_ N).hom ≫ 𝟙 ((canonFunctor P).obj N)) =
      ((canonFunctor P).map (λ_ M).hom ≫ 𝟙 ((canonFunctor P).obj M)) ≫ f
    rw [Category.comp_id, Category.comp_id, serreQuotTensorHom_obj]
    exact tensorHomObj_leftUnitor_naturality P f
  rightUnitor_naturality := fun {X Y} f ↦ by
    obtain ⟨M, rfl⟩ := canonFunctor_obj_surjective P X
    obtain ⟨N, rfl⟩ := canonFunctor_obj_surjective P Y
    change serreQuotTensorHom P f (𝟙 ((canonFunctor P).obj (𝟙_ A))) ≫
        ((canonFunctor P).map (ρ_ N).hom ≫ 𝟙 ((canonFunctor P).obj N)) =
      ((canonFunctor P).map (ρ_ M).hom ≫ 𝟙 ((canonFunctor P).obj M)) ≫ f
    rw [Category.comp_id, Category.comp_id, serreQuotTensorHom_obj]
    exact tensorHomObj_rightUnitor_naturality P f
  pentagon := fun W X Y Z ↦ by
    obtain ⟨A₁, rfl⟩ := canonFunctor_obj_surjective P W
    obtain ⟨A₂, rfl⟩ := canonFunctor_obj_surjective P X
    obtain ⟨A₃, rfl⟩ := canonFunctor_obj_surjective P Y
    obtain ⟨A₄, rfl⟩ := canonFunctor_obj_surjective P Z
    change serreQuotTensorHom P ((canonFunctor P).map (α_ A₁ A₂ A₃).hom)
          (𝟙 ((canonFunctor P).obj A₄)) ≫
        (canonFunctor P).map (α_ A₁ (A₂ ⊗ A₃) A₄).hom ≫
        serreQuotTensorHom P (𝟙 ((canonFunctor P).obj A₁))
          ((canonFunctor P).map (α_ A₂ A₃ A₄).hom) =
      (canonFunctor P).map (α_ (A₁ ⊗ A₂) A₃ A₄).hom ≫
        (canonFunctor P).map (α_ A₁ A₂ (A₃ ⊗ A₄)).hom
    rw [serreQuotTensorHom_obj, serreQuotTensorHom_obj]
    exact tensorHomObj_pentagon P A₁ A₂ A₃ A₄
  triangle := fun X Y ↦ by
    obtain ⟨M, rfl⟩ := canonFunctor_obj_surjective P X
    obtain ⟨N, rfl⟩ := canonFunctor_obj_surjective P Y
    change (canonFunctor P).map (α_ M (𝟙_ A) N).hom ≫
        serreQuotTensorHom P (𝟙 ((canonFunctor P).obj M))
          ((canonFunctor P).map (λ_ N).hom ≫ 𝟙 ((canonFunctor P).obj N)) =
      serreQuotTensorHom P ((canonFunctor P).map (ρ_ M).hom ≫ 𝟙 ((canonFunctor P).obj M))
        (𝟙 ((canonFunctor P).obj N))
    rw [Category.comp_id, Category.comp_id, serreQuotTensorHom_obj, serreQuotTensorHom_obj]
    exact tensorHomObj_triangle P M N

/-- Object-level tensor product formula on `SerreQuot P`. -/
theorem serreQuot_tensorObj_obj (X Y : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (canonFunctor P).obj X ⊗ (canonFunctor P).obj Y = (canonFunctor P).obj (X ⊗ Y) :=
  rfl

/-- Tensor unit formula on `SerreQuot P`. -/
theorem serreQuot_tensorUnit :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    𝟙_ (SerreQuot P) = (canonFunctor P).obj (𝟙_ A) :=
  rfl

/-- **Definition 4.6**: `T.map (f ⊗ₘ g) = T.map f ⊗ₘ T.map g` for the canonical localization
functor `T = canonFunctor P`. -/
@[simp]
theorem canonFunctor_map_tensorHom {M N X Y : A} (f : M ⟶ N) (g : X ⟶ Y) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (canonFunctor P).map (f ⊗ₘ g) = (canonFunctor P).map f ⊗ₘ (canonFunctor P).map g := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  change (canonFunctor P).map (f ⊗ₘ g) =
    serreQuotTensorHom P ((canonFunctor P).map f) ((canonFunctor P).map g)
  rw [serreQuotTensorHom_obj, tensorHomObj_map]

/-- `T.map (X ◁ g) = T.obj X ◁ T.map g` for `T = canonFunctor P`. -/
@[simp]
theorem canonFunctor_map_whiskerLeft (X : A) {Y Z : A} (g : Y ⟶ Z) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (canonFunctor P).map (X ◁ g) = (canonFunctor P).obj X ◁ (canonFunctor P).map g := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  change (canonFunctor P).map (X ◁ g) = serreQuotTensorHom P (𝟙 ((canonFunctor P).obj X))
    ((canonFunctor P).map g)
  rw [serreQuotTensorHom_obj, ← (canonFunctor P).map_id X, tensorHomObj_map, id_tensorHom]

/-- `T.map (f ▷ Y) = T.map f ▷ T.obj Y` for `T = canonFunctor P`. -/
@[simp]
theorem canonFunctor_map_whiskerRight {X Y : A} (f : X ⟶ Y) (Z : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (canonFunctor P).map (f ▷ Z) = (canonFunctor P).map f ▷ (canonFunctor P).obj Z := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  change (canonFunctor P).map (f ▷ Z) = serreQuotTensorHom P ((canonFunctor P).map f)
    (𝟙 ((canonFunctor P).obj Z))
  rw [serreQuotTensorHom_obj, ← (canonFunctor P).map_id Z, tensorHomObj_map, tensorHom_id]

/-- Associator formula on `SerreQuot P`. -/
theorem serreQuot_associator_hom (X Y Z : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (α_ ((canonFunctor P).obj X) ((canonFunctor P).obj Y) ((canonFunctor P).obj Z)).hom =
      (canonFunctor P).map (α_ X Y Z).hom :=
  rfl

/-- Inverse associator formula on `SerreQuot P`. -/
theorem serreQuot_associator_inv (X Y Z : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (α_ ((canonFunctor P).obj X) ((canonFunctor P).obj Y) ((canonFunctor P).obj Z)).inv =
      (canonFunctor P).map (α_ X Y Z).inv :=
  rfl

/-- Left unitor formula on `SerreQuot P`. -/
@[simp]
theorem serreQuot_leftUnitor_hom (X : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (λ_ ((canonFunctor P).obj X)).hom = (canonFunctor P).map (λ_ X).hom := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  change (canonFunctor P).map (λ_ X).hom ≫ 𝟙 ((canonFunctor P).obj X) =
    (canonFunctor P).map (λ_ X).hom
  exact Category.comp_id _

/-- Inverse left unitor formula on `SerreQuot P`. -/
@[simp]
theorem serreQuot_leftUnitor_inv (X : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (λ_ ((canonFunctor P).obj X)).inv = (canonFunctor P).map (λ_ X).inv := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  change 𝟙 ((canonFunctor P).obj X) ≫ (canonFunctor P).map (λ_ X).inv =
    (canonFunctor P).map (λ_ X).inv
  exact Category.id_comp _

/-- Right unitor formula on `SerreQuot P`. -/
@[simp]
theorem serreQuot_rightUnitor_hom (X : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (ρ_ ((canonFunctor P).obj X)).hom = (canonFunctor P).map (ρ_ X).hom := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  change (canonFunctor P).map (ρ_ X).hom ≫ 𝟙 ((canonFunctor P).obj X) =
    (canonFunctor P).map (ρ_ X).hom
  exact Category.comp_id _

/-- Inverse right unitor formula on `SerreQuot P`. -/
@[simp]
theorem serreQuot_rightUnitor_inv (X : A) :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (ρ_ ((canonFunctor P).obj X)).inv = (canonFunctor P).map (ρ_ X).inv := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  change 𝟙 ((canonFunctor P).obj X) ≫ (canonFunctor P).map (ρ_ X).inv =
    (canonFunctor P).map (ρ_ X).inv
  exact Category.id_comp _

/-- **Proposition 4.8 (monoidal functor)**: The canonical quotient functor
`canonFunctor P : A ⥤ SerreQuot P` is a strict monoidal functor (with `ε = 𝟙 _` and
`μ X Y = 𝟙 _`). -/
@[instance_reducible]
noncomputable def canonFunctorMonoidal :
    let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
    (canonFunctor P).Monoidal := by
  let : MonoidalCategory (SerreQuot P) := serreQuotMonoidalCategory P
  exact Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (serreQuot_tensorUnit P)
      μIso := fun X Y ↦ eqToIso (serreQuot_tensorObj_obj P X Y)
      μIso_hom_natural_left := fun f X' ↦ by
        change (canonFunctor P).map f ▷ (canonFunctor P).obj X' ≫ 𝟙 _ =
          𝟙 _ ≫ (canonFunctor P).map (f ▷ X')
        rw [Category.comp_id, Category.id_comp, canonFunctor_map_whiskerRight]
      μIso_hom_natural_right := fun X f ↦ by
        change (canonFunctor P).obj X ◁ (canonFunctor P).map f ≫ 𝟙 _ =
          𝟙 _ ≫ (canonFunctor P).map (X ◁ f)
        rw [Category.comp_id, Category.id_comp, canonFunctor_map_whiskerLeft]
      associativity := fun X Y Z ↦ by
        change 𝟙 ((canonFunctor P).obj (X ⊗ Y)) ▷ (canonFunctor P).obj Z ≫
            𝟙 _ ≫ (canonFunctor P).map (α_ X Y Z).hom =
          (canonFunctor P).map (α_ X Y Z).hom ≫
            (canonFunctor P).obj X ◁ 𝟙 ((canonFunctor P).obj (Y ⊗ Z)) ≫ 𝟙 _
        rw [id_whiskerRight, whiskerLeft_id]
        change 𝟙 _ ≫ 𝟙 _ ≫ (canonFunctor P).map (α_ X Y Z).hom =
          (canonFunctor P).map (α_ X Y Z).hom ≫ 𝟙 _ ≫ 𝟙 _
        simp
      left_unitality := fun X ↦ by
        change (λ_ ((canonFunctor P).obj X)).hom =
          𝟙 _ ▷ (canonFunctor P).obj X ≫ 𝟙 _ ≫ (canonFunctor P).map (λ_ X).hom
        rw [id_whiskerRight, serreQuot_leftUnitor_hom, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun X ↦ by
        change (ρ_ ((canonFunctor P).obj X)).hom =
          (canonFunctor P).obj X ◁ 𝟙 _ ≫ 𝟙 _ ≫ (canonFunctor P).map (ρ_ X).hom
        rw [whiskerLeft_id, serreQuot_rightUnitor_hom, Category.id_comp, Category.id_comp]
        rfl }

end MonoidalQuotient

end Papers.arxiv_2403_06244
