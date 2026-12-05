module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2407_00220.DynamicElements
public import Papers.arxiv_2407_00220.FunctionSpace

/-!
# Targets and Limits on the Function Space

This module formalizes Section 2.5 of Matthias Eberl,
*A Reflection Principle for Potential Infinite Models of Type Theory* (`arXiv:2407.00220v1`),
constructing the function-space target `[M →_D N]`, consistent-set and dynamic-element application
`ζ(α)`, the filter application compatibility Condition `(D)`, extensionality of application on
dynamic elements, preservation of maximality, extensionality, and completeness on `[M →_D N]`, and
the resulting factor-limit theorem and equivalence `[EL(M_I) →_D EL(N_J)] ≃ EL([M_I → N_J])`.

## Main declarations

- `filterApp`, `ConditionD`, `atTopPotentialFilter`, `atTopPotentialFilter_conditionD`: filter
  application `H[I']`, stage-filter compatibility Condition `(D)`, and the universal non-vacuity
  witness via `Filter.atTop` on nonempty directed preorders.
- `funTargetPmap`, `funDefinedSet`, `DFun`, `dFunTarget`, `dFunPrefactorTarget`,
  `dFunFactorTarget`: the logical-relation target predecessor relation on `M.carrier → N.carrier`,
  the subtype `[M →_D N]` of functions defined on `D_IJ`-many stages, and its target, prefactor
  target, and factor target structures over `[M_I → N_J]`.
- `consAppCarrier`, `consAppCarrier_pmap`, `consApp`, `elApp`, `appextlem`, `elApp_ext`:
  application `App(ζ, α) = ζ(α)` on consistent sets and dynamic elements, stage-wise predecessor
  compatibility without `ConditionD`, and extensionality of application on `EL([M_I → N_J])`.
- `dFun_isMaximal`, `dFun_isExtensional`, `dFun_isComplete`, `eqcondprop`: preservation of
  maximality, extensionality, and completeness from `N` to `[M →_D N]` under `ConditionD`.
- `dFun_isFactorLimit`, `funTargetPmap_elApp_iff`, `dFunEquivDynamicElement`,
  `pmap_dFunEquivDynamicElement_iff`, `pmap_dFunEquivDynamicElement_symm_iff`,
  `dFunEquivDynamicElement_symm_val_apply`, `elApp_dFunEquivDynamicElement`: `[M →_D N]` is a
  factor limit whenever `N` is a factor limit and `ConditionD` holds, yielding the `pmap`-preserving
  equivalence `[EL(M_I) →_D EL(N_J)] ≃ EL([M_I → N_J])` compatible with `elApp`.

## Source correspondence

- Section 2.5 (`\label{moretlsec}`, lines 626–630): `funTargetPmap`, `funDefinedSet`, `DFun`,
  `dFunTarget`, `dFunPrefactorTarget`, `dFunFactorTarget`.
- Equation `(\ref{appcond})` (`\tag{Appl}`): `consAppCarrier`, `consAppCarrier_pmap`, `consApp`,
  `elApp`.
- Equation `(\ref{Deq})` (`\tag{D}`): `filterApp`, `ConditionD`, `atTopPotentialFilter`,
  `atTopPotentialFilter_conditionD`.
- Lemma `\label{appextlem}`: `appextlem`, `elApp_ext`.
- Proposition `\label{eqcondprop}`: `dFun_isMaximal`, `dFun_isExtensional`, `dFun_isComplete`,
  `eqcondprop`.
- Corollary `\label{limitfuncor}`: `dFun_isFactorLimit`, `funTargetPmap_elApp_iff`,
  `dFunEquivDynamicElement`, `pmap_dFunEquivDynamicElement_iff`,
  `pmap_dFunEquivDynamicElement_symm_iff`, `dFunEquivDynamicElement_symm_val_apply`,
  `elApp_dFunEquivDynamicElement`.

## Formalization Notes

In Proposition `\label{eqcondprop}` (line 662 of `ReflPotInf.tex`, `arXiv:2407.00220v1`), the third
claim states that completeness of `N` over `N_J` alone implies completeness of `[M →_D N]` over
`[M_I → N_J]`. Constructing the candidate limit function `f : M → N` from a consistent set `ζ` via
pointwise limit elements `f(a)` of `β_a := ζ(Ext(a))` only yields `Ext(f(a)) ~ β_a` under
`N.IsComplete`; verifying that `f` belongs to `[M →_D N]` (i.e. `I_f ∈ D(I × J)` via `f ↦ g_{i → j}`
for `g_{i → j} ∈ ζ`) requires `β_a ⊆ Ext(f(a))`, which holds when `N` is also maximal
(`N.toPrefactorTarget.IsMaximal`). Accordingly, `dFun_isComplete` includes the sharp hypothesis
`N.toPrefactorTarget.IsMaximal` alongside `N.toPrefactorTarget.IsComplete` (with a compiling
counterexample without maximality in `ErrataCounterexample.lean`). Corollary `\label{limitfuncor}`
(`dFun_isFactorLimit`) is unaffected because every factor limit is maximal, extensional, and
complete.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe u u₁ u₂ v₁ v₂ w₁ w₂ w₃

/-! ### Filter Application and Condition `(D)` -/

/-- Application `H[I'] := {j ∈ J | ∃ i ∈ I', (i, j) ∈ H}` of a relation `H ⊆ I × J` to a subset
`I' ⊆ I`. -/
def filterApp {I : Type u₁} {J : Type u₂} (H : Set (I × J)) (I' : Set I) : Set J :=
  {j : J | ∃ i ∈ I', (i, j) ∈ H}

@[simp]
theorem mem_filterApp_iff {I : Type u₁} {J : Type u₂} {H : Set (I × J)} {I' : Set I} {j : J} :
    j ∈ filterApp H I' ↔ ∃ i ∈ I', (i, j) ∈ H :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Monotonicity of `filterApp` in both set arguments. -/
theorem filterApp_mono {I : Type u₁} {J : Type u₂} {H₁ H₂ : Set (I × J)} {I₁ I₂ : Set I}
    (hH : H₁ ⊆ H₂) (hI : I₁ ⊆ I₂) : filterApp H₁ I₁ ⊆ filterApp H₂ I₂ :=
  fun _ ⟨i, hi, hp⟩ ↦ ⟨i, hI hi, hH hp⟩

/-- Stage-filter compatibility condition requiring `filterApp H I' ∈ D_J` whenever `H ∈ D_IJ` and
`I' ∈ D_I`. -/
def ConditionD {I : Type u₁} {J : Type u₂} [Preorder I] [Preorder J]
    (D_IJ : PotentialFilter (I × J)) (D_I : PotentialFilter I) (D_J : PotentialFilter J) : Prop :=
  ∀ ⦃H : Set (I × J)⦄ ⦃I' : Set I⦄, H ∈ D_IJ → I' ∈ D_I → filterApp H I' ∈ D_J

theorem conditionD_def {I : Type u₁} {J : Type u₂} [Preorder I] [Preorder J]
    (D_IJ : PotentialFilter (I × J)) (D_I : PotentialFilter I) (D_J : PotentialFilter J) :
    ConditionD D_IJ D_I D_J ↔
      ∀ ⦃H : Set (I × J)⦄ ⦃I' : Set I⦄, H ∈ D_IJ → I' ∈ D_I → filterApp H I' ∈ D_J :=
  Iff.rfl

/-- The canonical `PotentialFilter` generated by `Filter.atTop` on any nonempty directed
preorder. -/
def atTopPotentialFilter (I : Type u) [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)] :
    PotentialFilter I where
  filter := Filter.atTop
  cofinal_of_mem {H} hH i := by
    have _ : (Filter.atTop : Filter I).NeBot := Filter.atTop_neBot
    obtain ⟨j, hjH, hji⟩ := Filter.nonempty_of_mem (Filter.inter_mem hH (Filter.Ici_mem_atTop i))
    exact ⟨j, hjH, hji⟩
  mem_of_nonempty_isUpperSet {S} hS hup := by
    obtain ⟨i, hi⟩ := hS
    exact Filter.mem_of_superset (Filter.Ici_mem_atTop i) fun _ hj ↦ hup hj hi

@[simp]
theorem atTopPotentialFilter_filter (I : Type u) [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] :
    (atTopPotentialFilter I).filter = Filter.atTop :=
  rfl

theorem mem_atTopPotentialFilter_iff {I : Type u} [Preorder I] [Nonempty I]
    [IsDirected I (· ≤ ·)] {H : Set I} :
    H ∈ atTopPotentialFilter I ↔ H ∈ (Filter.atTop : Filter I) :=
  Iff.rfl

/-- For any two nonempty directed preorders `I` and `J`, the `Filter.atTop` potential filters on
`I × J`, `I`, and `J` satisfy `ConditionD`. -/
theorem atTopPotentialFilter_conditionD (I : Type u₁) (J : Type u₂)
    [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    [Preorder J] [Nonempty J] [IsDirected J (· ≤ ·)] :
    ConditionD
      (@atTopPotentialFilter (I × J) _ (funSpaceIndex_nonempty I J) (funSpaceIndex_isDirected I J))
      (atTopPotentialFilter I) (atTopPotentialFilter J) := by
  intro H I' hH hI'
  let _ : IsDirected (I × J) (· ≤ ·) := funSpaceIndex_isDirected I J
  obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := Filter.mem_atTop_sets.mp hH
  obtain ⟨i₁, hi₁, hi₀₁⟩ := (atTopPotentialFilter I).exists_mem_ge hI' i₀
  refine (atTopPotentialFilter J).mem_of_superset ((atTopPotentialFilter J).ici_mem j₀)
    fun j hj ↦ ?_
  exact mem_filterApp_iff.mpr ⟨i₁, hi₁, hp₀ (i₁, j) ⟨hi₀₁, hj⟩⟩

/-! ### Function-Space Target `[M →_D N]` -/

section TargetDefs

variable {I : Type u₁} {J : Type u₂} [Preorder I] [Preorder J]

/-- Logical-relation predecessor predicate `f ↦ f_p` between a function `f : M.carrier → N.carrier`
between targets and a consistency-preserving stage function `f_p` at stage `p : I × J`. -/
def funTargetPmap {M_sys : System.{u₁, v₁} I} {N_sys : System.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : Target.{u₁, v₁, w₁} M_sys D_I) (N : Target.{u₂, v₂, w₂} N_sys D_J)
    (f : M.carrier → N.carrier) (p : I × J)
    (f_p : ConsistentFun M_sys N_sys p.1 p.2) : Prop :=
  ∀ (a : M.carrier) (a_i : M_sys.carrier p.1), M.pmap a p.1 a_i → N.pmap (f a) p.2 (f_p a_i)

theorem funTargetPmap_def {M_sys : System.{u₁, v₁} I} {N_sys : System.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : Target.{u₁, v₁, w₁} M_sys D_I) (N : Target.{u₂, v₂, w₂} N_sys D_J)
    (f : M.carrier → N.carrier) (p : I × J)
    (f_p : ConsistentFun M_sys N_sys p.1 p.2) :
    funTargetPmap M N f p f_p ↔
      ∀ (a : M.carrier) (a_i : M_sys.carrier p.1),
        M.pmap a p.1 a_i → N.pmap (f a) p.2 (f_p a_i) :=
  Iff.rfl

/-- The set `I_f ⊆ I × J` of stages at which `f : M.carrier → N.carrier` admits at least one stage
predecessor `f_p`. -/
def funDefinedSet {M_sys : System.{u₁, v₁} I} {N_sys : System.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : Target.{u₁, v₁, w₁} M_sys D_I) (N : Target.{u₂, v₂, w₂} N_sys D_J)
    (f : M.carrier → N.carrier) : Set (I × J) :=
  {p : I × J | ∃ f_p : ConsistentFun M_sys N_sys p.1 p.2, funTargetPmap M N f p f_p}

@[simp]
theorem mem_funDefinedSet_iff {M_sys : System.{u₁, v₁} I} {N_sys : System.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    {M : Target.{u₁, v₁, w₁} M_sys D_I} {N : Target.{u₂, v₂, w₂} N_sys D_J}
    {f : M.carrier → N.carrier} {p : I × J} :
    p ∈ funDefinedSet M N f ↔
      ∃ f_p : ConsistentFun M_sys N_sys p.1 p.2, funTargetPmap M N f p f_p :=
  Iff.of_eq Set.mem_ofPred_eq

/-- The type `[M →_D N]` of functions `f : M.carrier → N.carrier` whose defined-stage set `I_f`
belongs to `D_IJ`. -/
abbrev DFun {M_sys : System.{u₁, v₁} I} {N_sys : System.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : Target.{u₁, v₁, w₁} M_sys D_I) (N : Target.{u₂, v₂, w₂} N_sys D_J)
    (D_IJ : PotentialFilter (I × J)) : Type (max w₁ w₂) :=
  {f : M.carrier → N.carrier // funDefinedSet M N f ∈ D_IJ}

/-- Pointwise extensionality for elements of `DFun`. -/
theorem DFun.ext {M_sys : System.{u₁, v₁} I} {N_sys : System.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J} {D_IJ : PotentialFilter (I × J)}
    {M : Target.{u₁, v₁, w₁} M_sys D_I} {N : Target.{u₂, v₂, w₂} N_sys D_J}
    {f g : DFun M N D_IJ} (h : ∀ a : M.carrier, f.1 a = g.1 a) : f = g :=
  Subtype.ext (funext h)

/-- The function-space target `[M →_D N]` over `funSpaceSystem M_sys N_sys`. -/
def dFunTarget {M_sys : System.{u₁, v₁} I} {N_sys : PrefactorSystem.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : Target.{u₁, v₁, w₁} M_sys D_I) (N : Target.{u₂, v₂, w₂} N_sys.toSystem D_J)
    (D_IJ : PotentialFilter (I × J)) :
    Target (funSpaceSystem M_sys N_sys) D_IJ where
  carrier := DFun M N D_IJ
  pmap f p f_p := funTargetPmap M N f.1 p f_p
  definedSet_mem f := f.2

@[simp]
theorem dFunTarget_pmap_iff {M_sys : System.{u₁, v₁} I} {N_sys : PrefactorSystem.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : Target.{u₁, v₁, w₁} M_sys D_I) (N : Target.{u₂, v₂, w₂} N_sys.toSystem D_J)
    (D_IJ : PotentialFilter (I × J)) (f : DFun M N D_IJ) (p : I × J)
    (f_p : (funSpaceSystem M_sys N_sys).carrier p) :
    (dFunTarget M N D_IJ).pmap f p f_p ↔ funTargetPmap M N f.1 p f_p :=
  Iff.rfl

/-- The function-space `PrefactorTarget` `[M →_D N]` when `M` is equipped with coherent target
embeddings and `N` is a prefactor target. -/
def dFunPrefactorTarget {M_sys : PrefactorWithEmb.{u₁, v₁} I} {N_sys : PrefactorSystem.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : TargetWithEmb.{u₁, v₁, w₁} M_sys D_I)
    (N : PrefactorTarget.{u₂, v₂, w₂} N_sys D_J)
    (D_IJ : PotentialFilter (I × J)) :
    PrefactorTarget (funSpacePrefactorSystem M_sys N_sys) D_IJ where
  toTarget := dFunTarget M.toTarget N.toTarget D_IJ
  pmap_of_pmap {_ p' p} h {_ _} hf' hf_p a' a_i ha := by
    let a : M.carrier := M.Emb p'.1 a'
    have hma' : M.pmap a p'.1 a' := M.pmap_Emb (le_refl p'.1) (M_sys.pmap_refl p'.1 a')
    have hma : M.pmap a p.1 a_i := M.pmap_Emb h.1 ha
    exact N.pmap_of_pmap h.2 (hf' a a' hma') (hf_p a a_i hma)

private theorem dFunEmb_eq_of_emb {M_sys : FactorSystem.{u₁, v₁} I}
    {N_sys : FactorSystem.{u₂, v₂} J} {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I) (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J)
    {p p' : I × J} (h : p ≤ p') (f_p : (funSpaceFactorSystem M_sys N_sys).carrier p) :
    (fun a : M.carrier ↦ N.Emb p'.2
        (((funSpaceFactorSystem M_sys N_sys).emb.emb h f_p) (M.Proj p'.1 a))) =
      (fun a : M.carrier ↦ N.Emb p.2 (f_p (M.Proj p.1 a))) := by
  funext a
  change N.Emb p'.2 (N_sys.emb.emb h.2 (f_p (M_sys.proj.proj h.1 (M.Proj p'.1 a)))) =
    N.Emb p.2 (f_p (M.Proj p.1 a))
  rw [N.Emb_emb h.2]
  exact N.Emb_consistent (f_p.map_consistent (M.Proj_proj h.1 a))

private theorem dFunEmb_pmap {M_sys : FactorSystem.{u₁, v₁} I} {N_sys : FactorSystem.{u₂, v₂} J}
    {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I) (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J)
    {p' p : I × J} (h : p ≤ p')
    {f' : (funSpaceFactorSystem M_sys N_sys).carrier p'}
    {f_p : (funSpaceFactorSystem M_sys N_sys).carrier p}
    (hp : (funSpaceFactorSystem M_sys N_sys).pmap h f' f_p) :
    funTargetPmap M.toTarget N.toTarget (fun a ↦ N.Emb p'.2 (f' (M.Proj p'.1 a))) p f_p :=
  fun a a_i ha ↦ N.pmap_Emb h.2 (hp (M.Proj p'.1 a) a_i (M.pmap_Proj h.1 ha))

private theorem dFunEmb_definedSet_mem {M_sys : FactorSystem.{u₁, v₁} I}
    {N_sys : FactorSystem.{u₂, v₂} J} {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I) (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J)
    (D_IJ : PotentialFilter (I × J)) (p : I × J)
    (f_p : (funSpaceFactorSystem M_sys N_sys).carrier p) :
    funDefinedSet M.toTarget N.toTarget (fun a ↦ N.Emb p.2 (f_p (M.Proj p.1 a))) ∈ D_IJ :=
  D_IJ.mem_of_superset (D_IJ.ici_mem p) fun p' hp' ↦ by
    let g' := (funSpaceFactorSystem M_sys N_sys).emb.emb hp' f_p
    refine mem_funDefinedSet_iff.mpr ⟨g', ?_⟩
    rw [← dFunEmb_eq_of_emb M N hp' f_p]
    exact dFunEmb_pmap M N (le_refl p') ((funSpaceFactorSystem M_sys N_sys).pmap_refl p' g')

/-- The function-space `FactorTarget` `[M →_D N]` over `funSpaceFactorSystem M_sys N_sys` for two
factor targets `M` and `N`. -/
noncomputable def dFunFactorTarget {M_sys : FactorSystem.{u₁, v₁} I}
    {N_sys : FactorSystem.{u₂, v₂} J} {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I) (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J)
    (D_IJ : PotentialFilter (I × J)) :
    FactorTarget (funSpaceFactorSystem M_sys N_sys) D_IJ where
  toPrefactorTarget := dFunPrefactorTarget M.toTargetWithEmb N.toPrefactorTarget D_IJ
  Emb p f_p :=
    ⟨fun a ↦ N.Emb p.2 (f_p (M.Proj p.1 a)),
      by exact dFunEmb_definedSet_mem M N D_IJ p f_p⟩
  Proj := projOfTarget (M := (funSpaceFactorSystem M_sys N_sys).toPrefactorWithProj)
    (dFunTarget M.toTarget N.toTarget D_IJ)
  Emb_consistent {p f_p g_p} hfg := by
    apply DFun.ext
    intro a
    have hp : (funSpaceFactorSystem M_sys N_sys).pmap (le_refl p) f_p g_p :=
      ((funSpaceFactorSystem M_sys N_sys).consistent_self_iff_pmap f_p g_p).mp hfg
    exact N.Emb_consistent
      (N_sys.consistent_of_pmap (hp (M.Proj p.1 a) (M.Proj p.1 a) (M_sys.pmap_refl _ _)))
  Emb_emb h f_p := by exact Subtype.ext (dFunEmb_eq_of_emb M N h f_p)
  pmap_Emb {_ _} h {_ _} hp := by exact dFunEmb_pmap M N h hp
  Proj_proj {_ _} h f :=
    projOfTarget_proj (M := (funSpaceFactorSystem M_sys N_sys).toPrefactorWithProj)
      (dFunPrefactorTarget M.toTargetWithEmb N.toPrefactorTarget D_IJ) h f
  pmap_Proj {_ _} h {_ _} hp :=
    pmap_projOfTarget (M := (funSpaceFactorSystem M_sys N_sys).toPrefactorWithProj)
      (dFunPrefactorTarget M.toTargetWithEmb N.toPrefactorTarget D_IJ) h hp
  Proj_Emb_pair p f_p := by
    let S := funSpaceFactorSystem M_sys N_sys
    let e_p : DFun M.toTarget N.toTarget D_IJ :=
      ⟨fun a ↦ N.Emb p.2 (f_p (M.Proj p.1 a)), dFunEmb_definedSet_mem M N D_IJ p f_p⟩
    have hp_self : (dFunPrefactorTarget M.toTargetWithEmb N.toPrefactorTarget D_IJ).pmap
        e_p p f_p :=
      dFunEmb_pmap M N (le_refl p) (S.pmap_refl p f_p)
    have hc1 := projOfTarget_consistent (M := S.toPrefactorWithProj)
      (dFunPrefactorTarget M.toTargetWithEmb N.toPrefactorTarget D_IJ) (le_refl p) hp_self
    exact S.consistent_trans_self hc1 (S.proj.proj_refl p f_p)

@[simp]
theorem dFunFactorTarget_pmap_iff {M_sys : FactorSystem.{u₁, v₁} I}
    {N_sys : FactorSystem.{u₂, v₂} J} {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I) (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J)
    (D_IJ : PotentialFilter (I × J)) (f : DFun M.toTarget N.toTarget D_IJ) (p : I × J)
    (f_p : (funSpaceFactorSystem M_sys N_sys).carrier p) :
    (dFunFactorTarget M N D_IJ).pmap f p f_p ↔
      funTargetPmap M.toTarget N.toTarget f.1 p f_p :=
  Iff.rfl

@[simp]
theorem dFunFactorTarget_emb_val_apply {M_sys : FactorSystem.{u₁, v₁} I}
    {N_sys : FactorSystem.{u₂, v₂} J} {D_I : PotentialFilter I} {D_J : PotentialFilter J}
    (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I) (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J)
    (D_IJ : PotentialFilter (I × J)) (p : I × J)
    (f_p : (funSpaceFactorSystem M_sys N_sys).carrier p) (a : M.carrier) :
    ((dFunFactorTarget M N D_IJ).Emb p f_p).1 a = N.Emb p.2 (f_p (M.Proj p.1 a)) :=
  rfl

end TargetDefs

/-! ### Application on Consistent Sets and Extensionality -/

section ConsistentApp

variable {I : Type u₁} {J : Type u₂} [Preorder I] [Preorder J]
  {M_sys : FactorSystem.{u₁, v₁} I} {N_sys : FactorSystem.{u₂, v₂} J}
  {D_I : PotentialFilter I} {D_J : PotentialFilter J} {D_IJ : PotentialFilter (I × J)}

/-- Stage-wise carrier of the application `App(ζ, α) := ζ(α)` of a consistent set `ζ` on
`[M_I → N_J]` to a consistent set `α` on `M_I`. -/
def consAppCarrier (ζ : ConsistentSet (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (α : ConsistentSet M_sys.toSystem D_I) (j : J) : Set (N_sys.carrier j) :=
  {b : N_sys.carrier j |
    ∃ (i : I) (f : (funSpaceFactorSystem M_sys N_sys).carrier (i, j)) (a : M_sys.carrier i),
      f ∈ ζ.carrier (i, j) ∧ a ∈ α.carrier i ∧ f a = b}

@[simp]
theorem mem_consAppCarrier_iff
    {ζ : ConsistentSet (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ}
    {α : ConsistentSet M_sys.toSystem D_I} {j : J} {b : N_sys.carrier j} :
    b ∈ consAppCarrier ζ α j ↔
      ∃ (i : I) (f : (funSpaceFactorSystem M_sys N_sys).carrier (i, j)) (a : M_sys.carrier i),
        f ∈ ζ.carrier (i, j) ∧ a ∈ α.carrier i ∧ f a = b :=
  Iff.of_eq Set.mem_ofPred_eq

/-- Any two stage elements of `consAppCarrier ζ α` at comparable stages `j ≤ j'` satisfy
`N_sys.pmap h b' b`, without requiring `ConditionD`. -/
theorem consAppCarrier_pmap (ζ : ConsistentSet (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (α : ConsistentSet M_sys.toSystem D_I) {j j' : J} (h : j ≤ j')
    {b' : N_sys.carrier j'} {b : N_sys.carrier j}
    (hb' : b' ∈ consAppCarrier ζ α j') (hb : b ∈ consAppCarrier ζ α j) :
    N_sys.pmap h b' b := by
  obtain ⟨i', f', a', hf', ha', rfl⟩ := mem_consAppCarrier_iff.mp hb'
  obtain ⟨i, f, a, hf, ha, rfl⟩ := mem_consAppCarrier_iff.mp hb
  let _ : Nonempty I := ⟨i⟩
  let _ : Nonempty (I × J) := ⟨(i, j)⟩
  obtain ⟨i₀, hi, hi'⟩ := D_I.exists_ge_ge i i'
  obtain ⟨i₁, ⟨a₁, ha₁⟩, hi₀₁⟩ := D_I.exists_mem_ge α.definedSet_mem i₀
  obtain ⟨p'', ⟨g, hg⟩, hp''⟩ := D_IJ.exists_mem_ge ζ.definedSet_mem (i₁, j')
  let c : M_sys.carrier p''.1 := M_sys.emb.emb hp''.1 a₁
  have hca' : M_sys.pmap ((hi'.trans hi₀₁).trans hp''.1) c a' :=
    M_sys.coherent_emb (hi'.trans hi₀₁) hp''.1 a₁ a'
      (α.pmap_of_mem (hi'.trans hi₀₁) a₁ a' ha₁ ha')
  have hca : M_sys.pmap ((hi.trans hi₀₁).trans hp''.1) c a :=
    M_sys.coherent_emb (hi.trans hi₀₁) hp''.1 a₁ a
      (α.pmap_of_mem (hi.trans hi₀₁) a₁ a ha₁ ha)
  have hgf' := ζ.pmap_of_mem (⟨(hi'.trans hi₀₁).trans hp''.1, hp''.2⟩ : (i', j') ≤ p'') g f' hg hf'
  have hgf := ζ.pmap_of_mem
    (⟨(hi.trans hi₀₁).trans hp''.1, h.trans hp''.2⟩ : (i, j) ≤ p'') g f hg hf
  exact (N_sys.consistent_iff_pmap h (f' a') (f a)).mp
    ⟨p''.2, hp''.2, h.trans hp''.2, g c, hgf' c a' hca', hgf c a hca⟩

/-- Consistent-set application `ζ(α)` under `ConditionD`, equipping `consAppCarrier ζ α` with
membership of its defined-stage set in `D_J`. -/
def consApp (hD : ConditionD D_IJ D_I D_J)
    (ζ : ConsistentSet (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (α : ConsistentSet M_sys.toSystem D_I) :
    ConsistentSet N_sys.toSystem D_J where
  carrier := consAppCarrier ζ α
  pmap_of_mem h _ _ hb' hb := consAppCarrier_pmap ζ α h hb' hb
  definedSet_mem :=
    D_J.mem_of_superset (hD ζ.definedSet_mem α.definedSet_mem) fun j hj ↦ by
      obtain ⟨i, ⟨a, ha⟩, f, hf⟩ := mem_filterApp_iff.mp hj
      exact ⟨f a, mem_consAppCarrier_iff.mpr ⟨i, f, a, hf, ha, rfl⟩⟩

@[simp]
theorem consApp_carrier (hD : ConditionD D_IJ D_I D_J)
    (ζ : ConsistentSet (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (α : ConsistentSet M_sys.toSystem D_I) :
    (consApp hD ζ α).carrier = consAppCarrier ζ α :=
  rfl

/-- Application `ζ(α)^m` of a dynamic element `ζ` of `[M_I → N_J]` to a dynamic element `α` of
`M_I`, producing a dynamic element of `N_J`. -/
def elApp (hD : ConditionD D_IJ D_I D_J)
    (ζ : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (α : DynamicElement M_sys.toSystem D_I) :
    DynamicElement N_sys.toSystem D_J :=
  ⟨closure (consApp hD ζ.1 α.1), closure_isDynamicElement _⟩

theorem elApp_val (hD : ConditionD D_IJ D_I D_J)
    (ζ : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (α : DynamicElement M_sys.toSystem D_I) :
    (elApp hD ζ α).1 = closure (consApp hD ζ.1 α.1) :=
  rfl

private theorem subset_of_elApp_le (hD : ConditionD D_IJ D_I D_J)
    {ζ ζ' : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ}
    (h : ∀ α : DynamicElement M_sys.toSystem D_I, elApp hD ζ α = elApp hD ζ' α) (p : I × J) :
    ζ.1.carrier p ⊆ ζ'.1.carrier p := by
  intro f hf
  have hcl : ζ'.1 = closure ζ'.1 := eq_closure_of_isDynamicElement ζ'.2 fun _ _ hx ↦ hx
  rw [hcl, mem_closure_iff]
  intro p' hp f' hf' a' a ha
  let α : DynamicElement M_sys.toSystem D_I := elEmb M_sys D_I p'.1 a'
  have ha' : a' ∈ α.1.carrier p'.1 :=
    (elFactorTarget M_sys D_I).pmap_Emb (le_refl p'.1) (M_sys.pmap_refl p'.1 a')
  have ha_mem : a ∈ α.1.carrier p.1 := (elFactorTarget M_sys D_I).pmap_Emb hp.1 ha
  have hfa : f a ∈ (consApp hD ζ.1 α.1).carrier p.2 :=
    mem_consAppCarrier_iff.mpr ⟨p.1, f, a, hf, ha_mem, rfl⟩
  have hf'a' : f' a' ∈ (consApp hD ζ'.1 α.1).carrier p'.2 :=
    mem_consAppCarrier_iff.mpr ⟨p'.1, f', a', hf', ha', rfl⟩
  have hcl_app : closure (consApp hD ζ'.1 α.1) = closure (consApp hD ζ.1 α.1) :=
    congrArg Subtype.val (h α).symm
  have hcN : N_sys.Consistent (f' a') (f a) :=
    (closure_eq_iff_consistent_all_stages (consApp hD ζ'.1 α.1) (consApp hD ζ.1 α.1)).mp
      hcl_app p'.2 p.2 (f' a') (f a) hf'a' hfa
  exact (N_sys.consistent_iff_pmap hp.2 (f' a') (f a)).mp hcN

/-- Extensionality of dynamic-element application `elApp`: if `elApp hD ζ α = elApp hD ζ' α` for all
dynamic elements `α` of `M_sys`, then `ζ = ζ'`. -/
theorem elApp_ext (hD : ConditionD D_IJ D_I D_J)
    {ζ ζ' : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ}
    (h : ∀ α : DynamicElement M_sys.toSystem D_I, elApp hD ζ α = elApp hD ζ' α) :
    ζ = ζ' :=
  Subtype.ext <| ConsistentSet.ext <| funext fun p ↦ Set.ext fun _ ↦
    ⟨fun hf ↦ subset_of_elApp_le hD h p hf,
     fun hf' ↦ subset_of_elApp_le hD (fun α ↦ (h α).symm) p hf'⟩

/-- Extensionality of consistent-set application on dynamic elements: if
`consApp hD ζ.1 α.1 = consApp hD ζ'.1 α.1` for all dynamic elements `α` of `M_sys`, then
`ζ = ζ'`. -/
theorem appextlem (hD : ConditionD D_IJ D_I D_J)
    {ζ ζ' : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ}
    (h : ∀ α : DynamicElement M_sys.toSystem D_I, consApp hD ζ.1 α.1 = consApp hD ζ'.1 α.1) :
    ζ = ζ' :=
  elApp_ext hD fun α ↦ Subtype.ext (congrArg closure (h α))

/-! ### Preservation of Maximality, Extensionality, and Completeness -/

/-- Under `ConditionD`, if `N` is maximal over `N_sys`, then `dFunFactorTarget M N D_IJ` is maximal
over `funSpaceFactorSystem M_sys N_sys`. -/
theorem dFun_isMaximal (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I)
    (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J) (hD : ConditionD D_IJ D_I D_J)
    (hmax : N.toPrefactorTarget.IsMaximal) :
    (dFunFactorTarget M N D_IJ).toPrefactorTarget.IsMaximal := by
  let S := funSpaceFactorSystem M_sys N_sys
  let T := (dFunFactorTarget M N D_IJ).toPrefactorTarget
  intro f
  have hcl_eq : T.extConsistentSet f = closure (T.extConsistentSet f) := by
    refine ConsistentSet.ext (funext fun p ↦ Set.ext fun g ↦
      ⟨fun hg ↦ subset_closure (T.extConsistentSet f) p hg, fun hg ↦ ?_⟩)
    change funTargetPmap M.toTarget N.toTarget f.1 p g
    intro a a_i ha_i
    have hcl_fa : N.toPrefactorTarget.extConsistentSet (f.1 a) =
        closure (N.toPrefactorTarget.extConsistentSet (f.1 a)) :=
      eq_closure_of_isDynamicElement (hmax (f.1 a)) fun _ _ hx ↦ hx
    change g a_i ∈ (N.toPrefactorTarget.extConsistentSet (f.1 a)).carrier p.2
    rw [hcl_fa, mem_closure_iff_mem_filter]
    have hH : {p' : I × J | ∃ f' ∈ (T.extConsistentSet f).carrier p',
        ∃ hp : p ≤ p', S.pmap hp f' g} ∈ D_IJ :=
      (mem_closure_iff_mem_filter (T.extConsistentSet f) p g).mp hg
    have hI' : M.definedSet a ∩ Set.Ici p.1 ∈ D_I :=
      D_I.inter_mem (M.definedSet_mem a) (D_I.ici_mem p.1)
    refine D_J.mem_of_superset (hD hH hI') fun j' hj' ↦ ?_
    obtain ⟨i', ⟨⟨a', ha'⟩, hi⟩, f', hf', hp, hfg⟩ := mem_filterApp_iff.mp hj'
    have hf'_pmap : funTargetPmap M.toTarget N.toTarget f.1 (i', j') f' :=
      (Target.mem_ext_iff T.toTarget).mp hf'
    exact ⟨f' a', hf'_pmap a a' ha', hp.2, hfg a' a_i (M.pmap_of_pmap hi ha' ha_i)⟩
  rw [hcl_eq]
  exact closure_isDynamicElement (T.extConsistentSet f)

/-- Under `ConditionD`, if `N` is extensional over `N_sys`, then `dFunFactorTarget M N D_IJ` is
extensional over `funSpaceFactorSystem M_sys N_sys`. -/
theorem dFun_isExtensional (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I)
    (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J) (hD : ConditionD D_IJ D_I D_J)
    (hext : N.toPrefactorTarget.IsExtensional) :
    (dFunFactorTarget M N D_IJ).toPrefactorTarget.IsExtensional := by
  let S := funSpaceFactorSystem M_sys N_sys
  let T := (dFunFactorTarget M N D_IJ).toPrefactorTarget
  intro f g hcl
  apply Subtype.ext
  funext a
  apply hext (f.1 a) (g.1 a)
  rw [closure_eq_iff_consistent_same_stage]
  intro j u v hu hv
  let _ : Nonempty J := ⟨j⟩
  have hJ' : filterApp (funDefinedSet M.toTarget N.toTarget f.1 ∩
      funDefinedSet M.toTarget N.toTarget g.1) (M.definedSet a) ∈ D_J :=
    hD (D_IJ.inter_mem f.2 g.2) (M.definedSet_mem a)
  obtain ⟨j', hj', hj⟩ := D_J.exists_mem_ge hJ' j
  obtain ⟨i, ⟨a_i, ha_i⟩, ⟨f_ij, hf_ij⟩, ⟨g_ij, hg_ij⟩⟩ := mem_filterApp_iff.mp hj'
  have hcS : S.Consistent f_ij g_ij :=
    (closure_eq_iff_consistent_same_stage (T.extConsistentSet f) (T.extConsistentSet g)).mp
      hcl (i, j') f_ij g_ij
      ((Target.mem_ext_iff T.toTarget).mpr hf_ij)
      ((Target.mem_ext_iff T.toTarget).mpr hg_ij)
  have hpS : S.pmap (le_refl (i, j')) f_ij g_ij :=
    (S.consistent_self_iff_pmap f_ij g_ij).mp hcS
  have hc_fg : N_sys.Consistent (f_ij a_i) (g_ij a_i) :=
    N_sys.consistent_of_pmap (hpS a_i a_i (M_sys.pmap_refl i a_i))
  have hpu : N_sys.pmap hj (f_ij a_i) u := N.pmap_of_pmap hj (hf_ij a a_i ha_i) hu
  have hpv : N_sys.pmap hj (g_ij a_i) v := N.pmap_of_pmap hj (hg_ij a a_i ha_i) hv
  have hpu' : N_sys.pmap hj (g_ij a_i) u :=
    N_sys.pmap_of_consistent_left (N_sys.consistent_symm hc_fg) hpu
  exact ⟨j', hj, hj, g_ij a_i, hpu', hpv⟩

/-- Under `ConditionD`, if `N` is both maximal and complete over `N_sys`, then
`dFunFactorTarget M N D_IJ` is complete over `funSpaceFactorSystem M_sys N_sys`. -/
theorem dFun_isComplete (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I)
    (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J) (hD : ConditionD D_IJ D_I D_J)
    (hmax : N.toPrefactorTarget.IsMaximal) (hcomp : N.toPrefactorTarget.IsComplete) :
    (dFunFactorTarget M N D_IJ).toPrefactorTarget.IsComplete := by
  let S := funSpaceFactorSystem M_sys N_sys
  let T := (dFunFactorTarget M N D_IJ).toPrefactorTarget
  intro ζ
  classical
  let β : M.carrier → ConsistentSet N_sys.toSystem D_J :=
    fun a ↦ consApp hD ζ (M.toPrefactorTarget.extConsistentSet a)
  let f : M.carrier → N.carrier := fun a ↦ (hcomp (β a)).choose
  have hf_lim : ∀ a : M.carrier,
      closure (N.toPrefactorTarget.extConsistentSet (f a)) = closure (β a) :=
    fun a ↦ (hcomp (β a)).choose_spec
  have hf_pmap_of_mem : ∀ {p : I × J} {g : S.carrier p},
      g ∈ ζ.carrier p → funTargetPmap M.toTarget N.toTarget f p g := by
    intro p g hg a a_i ha_i
    have hcl_fa : N.toPrefactorTarget.extConsistentSet (f a) =
        closure (N.toPrefactorTarget.extConsistentSet (f a)) :=
      eq_closure_of_isDynamicElement (hmax (f a)) fun _ _ hx ↦ hx
    change g a_i ∈ (N.toPrefactorTarget.extConsistentSet (f a)).carrier p.2
    rw [hcl_fa, hf_lim a]
    exact subset_closure (β a) p.2
      (mem_consAppCarrier_iff.mpr
        ⟨p.1, g, a_i, hg, (Target.mem_ext_iff M.toTarget).mpr ha_i, rfl⟩)
  have hf_def : funDefinedSet M.toTarget N.toTarget f ∈ D_IJ :=
    D_IJ.mem_of_superset ζ.definedSet_mem fun p ⟨g, hg⟩ ↦
      mem_funDefinedSet_iff.mpr ⟨g, hf_pmap_of_mem hg⟩
  let f_dfun : DFun M.toTarget N.toTarget D_IJ := ⟨f, hf_def⟩
  refine ⟨f_dfun, ?_⟩
  change closure (T.extConsistentSet f_dfun) = closure ζ
  rw [closure_eq_iff_consistent_same_stage]
  intro p f_p g_p hf_p hg_p
  have hf_p' : funTargetPmap M.toTarget N.toTarget f p f_p :=
    (Target.mem_ext_iff T.toTarget).mp hf_p
  refine (S.consistent_self_iff_pmap f_p g_p).mpr fun b_i a_i hba ↦ ?_
  let a : M.carrier := M.Emb p.1 b_i
  have hb_mem : M.pmap a p.1 b_i := M.pmap_Emb (le_refl p.1) (M_sys.pmap_refl p.1 b_i)
  have ha_mem : M.pmap a p.1 a_i := M.pmap_Emb (le_refl p.1) hba
  have hf_val : f_p b_i ∈ (N.toPrefactorTarget.extConsistentSet (f a)).carrier p.2 :=
    (Target.mem_ext_iff N.toTarget).mpr (hf_p' a b_i hb_mem)
  have hg_val : g_p a_i ∈ (β a).carrier p.2 :=
    mem_consAppCarrier_iff.mpr
      ⟨p.1, g_p, a_i, hg_p, (Target.mem_ext_iff M.toTarget).mpr ha_mem, rfl⟩
  have hcN : N_sys.Consistent (f_p b_i) (g_p a_i) :=
    (closure_eq_iff_consistent_same_stage (N.toPrefactorTarget.extConsistentSet (f a)) (β a)).mp
      (hf_lim a) p.2 (f_p b_i) (g_p a_i) hf_val hg_val
  exact (N_sys.consistent_self_iff_pmap (f_p b_i) (g_p a_i)).mp hcN

/-- Combined preservation of maximality, extensionality, and completeness from `N` to
`dFunFactorTarget M N D_IJ` under `ConditionD`. -/
theorem eqcondprop (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I)
    (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J) (hD : ConditionD D_IJ D_I D_J) :
    (N.toPrefactorTarget.IsMaximal → (dFunFactorTarget M N D_IJ).toPrefactorTarget.IsMaximal) ∧
    (N.toPrefactorTarget.IsExtensional →
      (dFunFactorTarget M N D_IJ).toPrefactorTarget.IsExtensional) ∧
    (N.toPrefactorTarget.IsMaximal → N.toPrefactorTarget.IsComplete →
      (dFunFactorTarget M N D_IJ).toPrefactorTarget.IsComplete) :=
  ⟨dFun_isMaximal M N hD, dFun_isExtensional M N hD, dFun_isComplete M N hD⟩

/-! ### Function-Space Factor Limits and Dynamic-Element Equivalence -/

/-- Under `ConditionD`, if `M` is a factor target over `M_sys` and `N` is a factor limit over
`N_sys`, then `dFunFactorTarget M N D_IJ` is a factor limit over `funSpaceFactorSystem M_sys N_sys`
against factor targets in any universe `w₃`. -/
theorem dFun_isFactorLimit (M : FactorTarget.{u₁, v₁, w₁} M_sys D_I)
    (N : FactorTarget.{u₂, v₂, w₂} N_sys D_J) (hD : ConditionD D_IJ D_I D_J)
    (hN : IsFactorLimit.{u₂, v₂, w₂, max u₂ v₂ w₂} N) :
    IsFactorLimit.{max u₁ u₂, max v₁ v₂, max w₁ w₂, w₃} (dFunFactorTarget M N D_IJ) := by
  obtain ⟨hmax, hext, hcomp⟩ := (isFactorLimit_iff_maximal_extensional_complete N).mp hN
  exact isFactorLimit_of_maximal_extensional_complete (dFunFactorTarget M N D_IJ)
    (dFun_isMaximal M N hD hmax) (dFun_isExtensional M N hD hext)
    (dFun_isComplete M N hD hmax hcomp)

end ConsistentApp

section DynamicEquiv

variable {I : Type u₁} {J : Type u₂} [Preorder I] [Preorder J]
  (M_sys : FactorSystem.{u₁, v₁} I) (N_sys : FactorSystem.{u₂, v₂} J)
  {D_I : PotentialFilter I} {D_J : PotentialFilter J} {D_IJ : PotentialFilter (I × J)}

/-- A stage function `f_p` is a predecessor of `fun α ↦ elApp hD ζ α` at stage `p` iff
`f_p ∈ ζ.1.carrier p`. -/
theorem funTargetPmap_elApp_iff (hD : ConditionD D_IJ D_I D_J)
    (ζ : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (p : I × J) (f_p : (funSpaceFactorSystem M_sys N_sys).carrier p) :
    funTargetPmap (elFactorTarget M_sys D_I).toTarget (elFactorTarget N_sys D_J).toTarget
        (fun α ↦ elApp hD ζ α) p f_p ↔
      f_p ∈ ζ.1.carrier p := by
  refine ⟨fun hfp ↦ ?_, fun hfp α a_i ha_i ↦
    subset_closure (consApp hD ζ.1 α.1) p.2
      (mem_consAppCarrier_iff.mpr ⟨p.1, f_p, a_i, hfp, ha_i, rfl⟩)⟩
  have hcl : ζ.1 = closure ζ.1 := eq_closure_of_isDynamicElement ζ.2 fun _ _ hx ↦ hx
  rw [hcl, mem_closure_iff]
  intro p' hp g' hg' a' a_i ha
  let α : DynamicElement M_sys.toSystem D_I := elEmb M_sys D_I p'.1 a'
  have ha' : a' ∈ α.1.carrier p'.1 :=
    (elFactorTarget M_sys D_I).pmap_Emb (le_refl p'.1) (M_sys.pmap_refl p'.1 a')
  have ha_mem : a_i ∈ α.1.carrier p.1 := (elFactorTarget M_sys D_I).pmap_Emb hp.1 ha
  have hfa : f_p a_i ∈ (closure (consApp hD ζ.1 α.1)).carrier p.2 := hfp α a_i ha_mem
  have hg'a' : g' a' ∈ (consApp hD ζ.1 α.1).carrier p'.2 :=
    mem_consAppCarrier_iff.mpr ⟨p'.1, g', a', hg', ha', rfl⟩
  exact mem_closure_iff.mp hfa p'.2 hp.2 (g' a') hg'a'

/-- Canonical `pmap`-preserving equivalence
`[EL(M_I) →_D EL(N_J)] ≃ EL([M_I → N_J])` under `ConditionD`, whose inverse evaluates dynamic
elements via `elApp`. -/
noncomputable def dFunEquivDynamicElement (hD : ConditionD D_IJ D_I D_J) :
    DFun (elFactorTarget M_sys D_I).toTarget (elFactorTarget N_sys D_J).toTarget D_IJ ≃
      DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ where
  toFun f :=
    ⟨((dFunFactorTarget (elFactorTarget M_sys D_I)
        (elFactorTarget N_sys D_J) D_IJ).toPrefactorTarget).extConsistentSet f,
      dFun_isMaximal (elFactorTarget M_sys D_I) (elFactorTarget N_sys D_J) hD
        ((isFactorLimit_iff_maximal_extensional_complete (elFactorTarget N_sys D_J)).mp
          (el_isFactorLimit N_sys D_J)).1 f⟩
  invFun ζ :=
    ⟨fun α ↦ elApp hD ζ α,
      D_IJ.mem_of_superset ζ.1.definedSet_mem fun p ⟨f_p, hf_p⟩ ↦
        mem_funDefinedSet_iff.mpr
          ⟨f_p, (funTargetPmap_elApp_iff M_sys N_sys hD ζ p f_p).mpr hf_p⟩⟩
  left_inv f := by
    let E_M := elFactorTarget M_sys D_I
    let E_N := elFactorTarget N_sys D_J
    let T := (dFunFactorTarget E_M E_N D_IJ).toPrefactorTarget
    obtain ⟨hmaxN, hextN, _⟩ :=
      (isFactorLimit_iff_maximal_extensional_complete E_N).mp (el_isFactorLimit N_sys D_J)
    apply dFun_isExtensional E_M E_N hD hextN
    apply congrArg closure
    refine ConsistentSet.ext (funext fun p ↦ Set.ext fun f_p ↦ ?_)
    exact (Target.mem_ext_iff T.toTarget).trans <|
      (funTargetPmap_elApp_iff M_sys N_sys hD
        ⟨T.extConsistentSet f, dFun_isMaximal E_M E_N hD hmaxN f⟩ p f_p).trans
        (Target.mem_ext_iff T.toTarget).symm
  right_inv ζ := by
    apply Subtype.ext
    refine ConsistentSet.ext (funext fun p ↦ Set.ext fun f_p ↦ ?_)
    exact (Target.mem_ext_iff
      (dFunFactorTarget (elFactorTarget M_sys D_I) (elFactorTarget N_sys D_J) D_IJ).toTarget).trans
      (funTargetPmap_elApp_iff M_sys N_sys hD ζ p f_p)

/-- `dFunEquivDynamicElement` preserves and reflects stage predecessors `pmap`. -/
@[simp]
theorem pmap_dFunEquivDynamicElement_iff (hD : ConditionD D_IJ D_I D_J)
    (f : DFun (elFactorTarget M_sys D_I).toTarget (elFactorTarget N_sys D_J).toTarget D_IJ)
    (p : I × J) (f_p : (funSpaceFactorSystem M_sys N_sys).carrier p) :
    f_p ∈ (dFunEquivDynamicElement M_sys N_sys hD f).1.carrier p ↔
      funTargetPmap (elFactorTarget M_sys D_I).toTarget
        (elFactorTarget N_sys D_J).toTarget f.1 p f_p :=
  Target.mem_ext_iff
    (dFunFactorTarget (elFactorTarget M_sys D_I) (elFactorTarget N_sys D_J) D_IJ).toTarget

/-- The inverse of `dFunEquivDynamicElement` preserves and reflects stage predecessors `pmap`. -/
@[simp]
theorem pmap_dFunEquivDynamicElement_symm_iff (hD : ConditionD D_IJ D_I D_J)
    (ζ : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (p : I × J) (f_p : (funSpaceFactorSystem M_sys N_sys).carrier p) :
    funTargetPmap (elFactorTarget M_sys D_I).toTarget (elFactorTarget N_sys D_J).toTarget
        ((dFunEquivDynamicElement M_sys N_sys hD).symm ζ).1 p f_p ↔
      f_p ∈ ζ.1.carrier p :=
  funTargetPmap_elApp_iff M_sys N_sys hD ζ p f_p

/-- Evaluating `(dFunEquivDynamicElement M_sys N_sys hD).symm ζ` at a dynamic element `α` agrees
definitionally with `elApp hD ζ α`. -/
@[simp]
theorem dFunEquivDynamicElement_symm_val_apply (hD : ConditionD D_IJ D_I D_J)
    (ζ : DynamicElement (funSpaceFactorSystem M_sys N_sys).toSystem D_IJ)
    (α : DynamicElement M_sys.toSystem D_I) :
    ((dFunEquivDynamicElement M_sys N_sys hD).symm ζ).1 α = elApp hD ζ α :=
  rfl

/-- Applying `dFunEquivDynamicElement M_sys N_sys hD f` via `elApp` recovers `f.1 α`. -/
@[simp]
theorem elApp_dFunEquivDynamicElement (hD : ConditionD D_IJ D_I D_J)
    (f : DFun (elFactorTarget M_sys D_I).toTarget (elFactorTarget N_sys D_J).toTarget D_IJ)
    (α : DynamicElement M_sys.toSystem D_I) :
    elApp hD (dFunEquivDynamicElement M_sys N_sys hD f) α = f.1 α := by
  rw [← dFunEquivDynamicElement_symm_val_apply, Equiv.symm_apply_apply]

end DynamicEquiv

end Papers.arxiv_2407_00220
