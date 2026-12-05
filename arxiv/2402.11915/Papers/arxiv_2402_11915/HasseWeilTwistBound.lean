module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.HasseWeilTwist

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Ramification
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.SeparablyGenerated

/-!
# Two-Sided Bombieri–Weil Bound on Place Trace Sums (`arXiv:2402.11915`)

This module lifts the single-ambient-extension Galois-twist lower bound
(`galois_twist_lower_bound_of_galois`) to arbitrary algebraic function fields $F / \mathbb{F}_q$
with exact constant field $\mathbb{F}_q$, passing to a Galois closure $E / \mathbb{F}_q(x)$ and
combining with Bombieri's upper bound (`placeTraceSum_two_mul_le_bombieri`) to obtain the
two-sided trace-sum bound $|N_{2 d t}(F) - (q^{2 d t} + 1)| \le C q^{d t}$.

## Main results

* `exists_galois_twist_lower_bound`: existence of $d \ge 1$ and $C \ge 0$ such that
  $q^{2 d t} - C q^{d t} \le N_{2 d t}(F / \mathbb{F}_q)$ for all $t \ge 1$.
* `exists_trace_sum_two_sided_bound`: combined two-sided bound
  $|N_{2 d t}(F / \mathbb{F}_q) - (q^{2 d t} + 1)| \le C q^{d t}$ for all $t \ge 1$.
-/

public section

namespace Papers.arxiv_2402_11915

open TauCeti AlgebraicGeometry
open scoped IntermediateField

/-- Polymorphic torsion-freeness for field extensions, avoiding typeclass timeout on nested
`IntermediateField` towers. -/
private lemma isTorsionFree_of_fields {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Module.IsTorsionFree K L :=
  inferInstance

/-- Changing the scalar field along a ring isomorphism compatible with scalar multiplication
preserves `Module.finrank`. -/
private lemma finrank_eq_of_ringEquiv_smul {K₁ K₂ V : Type*} [Field K₁] [Field K₂]
    [AddCommGroup V] [Module K₁ V] [Module K₂ V] [FiniteDimensional K₁ V]
    (e : K₁ ≃+* K₂) (hsmul : ∀ (c : K₁) (v : V), e c • v = c • v) :
    Module.finrank K₂ V = Module.finrank K₁ V := by
  let b := Module.finBasis K₁ V
  have hsmul' : ∀ (c : K₂) (v : V), c • v = e.symm c • v := fun c v ↦ by
    have := hsmul (e.symm c) v
    rwa [e.apply_symm_apply] at this
  have hli : LinearIndependent K₂ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ j, e.symm (g j) • b j = 0 := by
      simpa only [hsmul'] using hg
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ e.symm (g j)) hg' i
    exact e.symm.injective (h0.trans (map_zero _).symm)
  have hspan : ⊤ ≤ Submodule.span K₂ (Set.range b) := by
    intro v _
    have hv : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
    rw [hv]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← hsmul (b.repr v i) (b i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ : Module.Basis (Fin (Module.finrank K₁ V)) K₂ V := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin]

/-- Every finite separable field extension `F / K` embeds over `K` into a finite Galois extension
`E / K` (`(minpoly K α).SplittingField`), staying in the same universe as `K` and `F` and avoiding
`AlgebraicClosure` `whnf` blowup. -/
private lemma exists_splittingField_embedding.{u} {K F : Type u} [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] [Algebra.IsSeparable K F] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (_ : IsGalois K E), Nonempty (F →ₐ[K] E) := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  let p : Polynomial K := minpoly K α
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable K α
  let E : Type u := p.SplittingField
  have hfd_E : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E p
  have hgal_E : IsGalois K E := IsGalois.of_separable_splitting_field hp_sep
  have hspl : (p.map (algebraMap K E)).Splits := Polynomial.SplittingField.splits p
  have hp_deg_ne0 : (p.map (algebraMap K E)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K E).injective]
    exact (minpoly.degree_pos (Algebra.IsIntegral.isIntegral α)).ne'
  obtain ⟨β, hβ⟩ := hspl.exists_eval_eq_zero hp_deg_ne0
  have hβ_eval₂ : p.eval₂ (Algebra.ofId K E) β = 0 := by
    rwa [Polynomial.eval₂_eq_eval_map]
  let e1 : F ≃ₐ[K] K⟮α⟯ :=
    (IntermediateField.topEquiv (F := K) (E := F)).symm.trans
      (IntermediateField.equivOfEq hα.symm)
  let e2 : K⟮α⟯ ≃ₐ[K] AdjoinRoot p :=
    (IntermediateField.adjoinRootEquivAdjoin K (Algebra.IsIntegral.isIntegral α)).symm
  let ι1 : AdjoinRoot p →ₐ[K] E := AdjoinRoot.liftAlgHom p (Algebra.ofId K E) β hβ_eval₂
  exact ⟨E, inferInstance, inferInstance, hfd_E, hgal_E, ⟨(ι1.comp e2.toAlgHom).comp e1.toAlgHom⟩⟩

/-- Normality of `E' / k'⟮x'⟯` descended from a finite Galois extension `E / k_E⟮xE⟯` under
constant extension `E' = E · k'` (isolated to avoid `whnf` blowup). -/
private lemma normal_constExt_adjoin
    {k_E E E' : Type*} [Field k_E] [Field E] [Field E']
    [Algebra k_E E] [Algebra k_E E'] [Algebra E E']
    (k' : IntermediateField k_E E')
    {xE : E} [FiniteDimensional k_E⟮xE⟯ E] [IsGalois k_E⟮xE⟯ E]
    (hcomp_E' : constantCompositum E k' E' = ⊤)
    (hKE_le_K' : (constantCompositum k_E⟮xE⟯ k' E').toSubfield =
      (k'⟮algebraMap E E' xE⟯).toSubfield) :
    Normal k'⟮algebraMap E E' xE⟯ E' := by
  classical
  let K_E := k_E⟮xE⟯
  let K' := k'⟮algebraMap E E' xE⟯
  have : Module.IsTorsionFree K' E' := isTorsionFree_of_fields
  let C_K := constantCompositum K_E k' E'
  let ιK_K' : K_E →+* K' :=
    (algebraMap K_E E').codRestrict K'.toSubfield fun a ↦
      show algebraMap K_E E' a ∈ K'.toSubfield from
        hKE_le_K' ▸ (C_K.algebraMap_mem a)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K_E E
  let q_poly : Polynomial K' := (minpoly K_E β).map ιK_K'
  have hq_ne : q_poly ≠ 0 := by
    intro h0
    exact (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := K_E) β))
      (Polynomial.map_injective _ ιK_K'.injective (h0.trans (Polynomial.map_zero _).symm))
  have hspl_E : ((minpoly K_E β).map (algebraMap K_E E)).Splits :=
    (inferInstance : Normal K_E E).splits β
  have hcomp_eq : (algebraMap K' E').comp ιK_K' = (algebraMap E E').comp (algebraMap K_E E) := by
    ext a; rfl
  have hspl_E' : (q_poly.map (algebraMap K' E')).Splits := by
    rw [Polynomial.map_map, hcomp_eq, ← Polynomial.map_map]
    exact hspl_E.map (algebraMap E E')
  have hgen_E' : Algebra.adjoin K' (q_poly.rootSet E') = ⊤ := by
    have htop_E : IntermediateField.adjoin K' (Set.range (algebraMap E E')) = ⊤ := by
      rw [eq_top_iff]
      have hle : constantCompositum E k' E' ≤
          (IntermediateField.adjoin K'
            (Set.range (algebraMap E E'))).toSubfield.toIntermediateField
            (fun z ↦ IntermediateField.subset_adjoin K' _ ⟨z, rfl⟩) :=
        (constantCompositum_le_iff E k' E').mpr fun c ↦
          (IntermediateField.adjoin K' _).algebraMap_mem (algebraMap k' K' c)
      rw [hcomp_E'] at hle
      exact fun z _ ↦ hle IntermediateField.mem_top
    have hβ_in : algebraMap E E' β ∈ Algebra.adjoin K' (q_poly.rootSet E') := by
      apply Algebra.subset_adjoin
      rw [Polynomial.mem_rootSet_of_ne hq_ne, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp_eq,
        ← Polynomial.eval₂_map]
      have h1 := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K_E E E') β (minpoly K_E β)
      simp only [IsScalarTower.toAlgHom_apply, minpoly.aeval, map_zero] at h1
      rw [← Polynomial.aeval_def]
      simpa only [Polynomial.aeval_map_algebraMap] using h1
    have hE_sub : ∀ z : E, algebraMap E E' z ∈ Algebra.adjoin K' (q_poly.rootSet E') := by
      intro z
      have hz : z ∈ Algebra.adjoin K_E ({β} : Set E) := by
        have h1 : (IntermediateField.adjoin K_E ({β} : Set E)).toSubalgebra =
            Algebra.adjoin K_E ({β} : Set E) :=
          IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
            (fun _ _ ↦ Algebra.IsAlgebraic.isAlgebraic _)
        rw [← h1, hβ]; trivial
      refine Algebra.adjoin_induction
        (p := fun y _ ↦ algebraMap E E' y ∈ Algebra.adjoin K' (q_poly.rootSet E'))
        (fun y hy ↦ by rcases Set.mem_singleton_iff.mp hy with rfl; exact hβ_in)
        (fun r ↦ by
          change algebraMap K' E' (ιK_K' r) ∈ Algebra.adjoin K' (q_poly.rootSet E')
          exact Subalgebra.algebraMap_mem _ _)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) hz
    have halg_r : ∀ y ∈ q_poly.rootSet E', IsAlgebraic K' y := fun y hy ↦
      ⟨q_poly, hq_ne, (Polynomial.mem_rootSet.mp hy).2⟩
    have hsub_eq : (IntermediateField.adjoin K' (q_poly.rootSet E')).toSubalgebra =
        Algebra.adjoin K' (q_poly.rootSet E') :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg_r
    have hle : IntermediateField.adjoin K' (Set.range (algebraMap E E')) ≤
        IntermediateField.adjoin K' (q_poly.rootSet E') :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨z, rfl⟩
        change algebraMap E E' z ∈
          (IntermediateField.adjoin K' (q_poly.rootSet E')).toSubalgebra
        rw [hsub_eq]
        exact hE_sub z)
    rw [htop_E] at hle
    rw [eq_top_iff]
    intro z _
    rw [← hsub_eq]
    exact hle IntermediateField.mem_top
  have : Polynomial.IsSplittingField K' E' q_poly := ⟨hspl_E', hgen_E'⟩
  exact Normal.of_isSplittingField q_poly

/-- After constant extension `E' = E · k'`, the Galois property and degree of `E / k_E⟮xE⟯`
descend to `E' / k'⟮x'⟯` (isolated with abstract `k_E, E, E'` to prevent `whnf` blowup). -/
private lemma isGalois_constExt_adjoin
    {k_E E E' : Type*} [Field k_E] [Field E] [Field E']
    [Algebra k_E E] [Algebra k_E E'] [Algebra E E'] [IsScalarTower k_E E E']
    (k' : IntermediateField k_E E') [FiniteDimensional k_E k']
    [Algebra.IsSeparable k_E k']
    {xE : E} (hxE_tr : Transcendental k_E xE)
    (hE_kE : IsFunctionField k_E E) (hexE : IsIntegrallyClosedIn k_E E)
    [FiniteDimensional k_E⟮xE⟯ E] [IsGalois k_E⟮xE⟯ E]
    (hcomp_E' : constantCompositum E k' E' = ⊤) :
    let x' : E' := algebraMap E E' xE
    ∃ (_ : Transcendental k' x')
      (_ : FiniteDimensional k'⟮x'⟯ E')
      (_ : IsGalois k'⟮x'⟯ E'),
      (constantCompositum k_E⟮xE⟯ k' E').toSubfield = (k'⟮x'⟯).toSubfield ∧
      Module.finrank k'⟮x'⟯ E' = Module.finrank k_E⟮xE⟯ E := by
  classical
  let x' : E' := algebraMap E E' xE
  have hx'_tr : Transcendental k' x' := by
    have hx'_kE : Transcendental k_E x' :=
      (transcendental_algebraMap_iff (algebraMap E E').injective).mpr hxE_tr
    have : Algebra.IsIntegral k_E k' := Algebra.IsIntegral.of_finite k_E k'
    intro halg
    exact hx'_kE (isIntegral_trans (R := k_E) _ halg.isIntegral).isAlgebraic
  let K_E := k_E⟮xE⟯
  let K' := k'⟮x'⟯
  let C_K := constantCompositum K_E k' E'
  have hKE_le_K' : C_K.toSubfield = K'.toSubfield := by
    apply le_antisymm
    · have hle : C_K ≤
          K'.toSubfield.toIntermediateField (fun a ↦ by
            have hle' : IntermediateField.adjoin k_E ({xE} : Set E) ≤
                (K'.restrictScalars k_E).comap (IsScalarTower.toAlgHom k_E E E') :=
              IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
                (IntermediateField.subset_adjoin k' {x'} rfl))
            exact hle' a.2) :=
        (constantCompositum_le_iff K_E k' E').mpr fun c ↦ K'.algebraMap_mem c
      exact fun z hz ↦ hle hz
    · have hle : K' ≤ C_K.toSubfield.toIntermediateField
          (fun c ↦ algebraMap_mem_constantCompositum K_E k' E' c) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ rfl
        have : x' = algebraMap K_E E' (IntermediateField.AdjoinSimple.gen k_E xE) := rfl
        rw [this]
        exact C_K.algebraMap_mem _
      exact fun z hz ↦ hle hz
  have hK'_gen : K' = IntermediateField.adjoin k' (algebraMap E E' '' ({xE} : Set E)) := by
    simp [K', x']
  have : Algebra.IsSeparable K' E' := by
    rw [hK'_gen]
    exact isSeparable_adjoin_image_of_constantCompositum_eq_top (k := k_E) hcomp_E' (S := {xE})
  have hE'_k' : IsFunctionField k' E' := hE_kE.of_constantCompositum_eq_top hcomp_E'
  have hfd_K'E' : FiniteDimensional K' E' := hE'_k'.finiteDimensional_adjoin hx'_tr
  have hfinrank_K'E' : Module.finrank K' E' = Module.finrank K_E E := by
    have : FiniteDimensional E E' :=
      finiteDimensional_of_constantCompositum_eq_top (k := k_E) hcomp_E'
    have : FiniteDimensional K_E E' := FiniteDimensional.trans K_E E E'
    have : FiniteDimensional K_E C_K := FiniteDimensional.left K_E C_K E'
    have : FiniteDimensional C_K E' := FiniteDimensional.right K_E C_K E'
    have h1 := Module.finrank_mul_finrank K_E E E'
    have h2 := Module.finrank_mul_finrank K_E C_K E'
    have hEE' : Module.finrank E E' = Module.finrank k_E k' := by
      have := finrank_constantCompositum_eq_finrank_of_isSeparable E k' E' hexE
      rwa [hcomp_E', IntermediateField.finrank_top'] at this
    have hexKE : IsIntegrallyClosedIn k_E K_E := by
      refine isIntegrallyClosedIn_iff_forall_isAlgebraic.mpr fun z hz ↦ ?_
      obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.mp hexE (z : E)
        (hz.isIntegral.map (IsScalarTower.toAlgHom k_E K_E E)).isAlgebraic
      exact ⟨c, Subtype.ext hc⟩
    have hKK' : Module.finrank K_E C_K = Module.finrank k_E k' :=
      finrank_constantCompositum_eq_finrank_of_isSeparable K_E k' E' hexKE
    have hCK_E' : Module.finrank C_K E' = Module.finrank K_E E := by
      rw [hEE'] at h1; rw [hKK'] at h2
      have hpos : 0 < Module.finrank k_E k' := Module.finrank_pos
      exact mul_left_cancel₀ hpos.ne' (by linarith)
    let eC : C_K ≃+* K' :=
      { toFun := fun z ↦ ⟨z.1, show z.1 ∈ K'.toSubfield from hKE_le_K' ▸ z.2⟩
        invFun := fun z ↦ ⟨z.1, show z.1 ∈ C_K.toSubfield from hKE_le_K'.symm ▸ z.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl
        map_mul' := fun _ _ ↦ Subtype.ext rfl
        map_add' := fun _ _ ↦ Subtype.ext rfl }
    rw [finrank_eq_of_ringEquiv_smul eC (fun _ _ ↦ rfl), hCK_E']
  have : Normal K' E' := normal_constExt_adjoin k' hcomp_E' hKE_le_K'
  exact ⟨hx'_tr, hfd_K'E', ⟨⟩, hKE_le_K', hfinrank_K'E'⟩

/-- Uniform ramification count bound under constant extension `E' = E · k'` (with opaque types). -/
private lemma ramification_ncard_le_of_constExt
    {k_E E E' : Type*} [Field k_E] [Finite k_E] [Field E] [Field E']
    [Algebra k_E E] [Algebra k_E E'] [Algebra E E'] [IsScalarTower k_E E E']
    (k' : IntermediateField k_E E') [FiniteDimensional k_E k']
    [Algebra.IsSeparable k_E k'] [Finite k']
    {xE : E} (hxE_tr : Transcendental k_E xE)
    [FiniteDimensional k_E⟮xE⟯ E] [Algebra.IsSeparable k_E⟮xE⟯ E]
    (hcomp_E' : constantCompositum E k' E' = ⊤)
    (hx'_tr : Transcendental k' (algebraMap E E' xE))
    [FiniteDimensional k'⟮algebraMap E E' xE⟯ E']
    (hKE_le_K' : (constantCompositum k_E⟮xE⟯ k' E').toSubfield =
      (k'⟮algebraMap E E' xE⟯).toSubfield) :
    let _ := Classical.decEq (Place k_E k_E⟮xE⟯)
    let K_E := k_E⟮xE⟯
    let K' := k'⟮algebraMap E E' xE⟯
    let hK_E_ff : IsFunctionField k_E K_E := hxE_tr.isFunctionField_adjoin
    let hfin_ram_E : {Q : Place k_E E | Place.ramificationIdx K_E Q ≠ 1}.Finite :=
      Place.finite_setOf_ramificationIdx_ne_one k_E K_E hK_E_ff
    let Ram_KE : Finset (Place k_E K_E) := hfin_ram_E.toFinset.image (fun Q ↦ Q.restrict k_E K_E)
    {P : Place k' K' | P.degree = 1 ∧
      ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1}.ncard ≤
      ∑ P ∈ Ram_KE, P.degree := by
  classical
  intro _ K_E K' hK_E_ff hfin_ram_E Ram_KE
  let x' : E' := algebraMap E E' xE
  let : Algebra K_E K' :=
    ((algebraMap K_E E').codRestrict K'.toSubfield fun a ↦ by
      show algebraMap K_E E' a ∈ K'.toSubfield
      rw [← hKE_le_K']; exact (constantCompositum K_E k' E').algebraMap_mem a).toAlgebra
  have : IsScalarTower k_E K_E K' := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext (by
    change algebraMap k_E E' c = algebraMap K_E E' (algebraMap k_E K_E c)
    rw [← IsScalarTower.algebraMap_apply k_E K_E E'])
  have : IsScalarTower K_E K' E' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcomp_K' : constantCompositum K_E k' K' = ⊤ := by
    rw [eq_top_iff]; intro z _
    let C_in_E' := (constantCompositum K_E k' K').map (IsScalarTower.toAlgHom K_E K' E')
    have hle : constantCompositum K_E k' E' ≤ C_in_E' :=
      (constantCompositum_le_iff K_E k' E').mpr fun c ↦
        ⟨algebraMap k' K' c, algebraMap_mem_constantCompositum K_E k' K' c, rfl⟩
    have hz : z.1 ∈ (constantCompositum K_E k' E').toSubfield := hKE_le_K'.symm ▸ z.2
    obtain ⟨w, hw, hwz⟩ := hle hz
    obtain rfl : w = z := Subtype.ext hwz
    exact hw
  have : FiniteDimensional K_E K' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k_E) hcomp_K'
  have : Algebra.IsIntegral K_E K' := Algebra.IsIntegral.of_finite K_E K'
  have : FiniteDimensional E E' :=
    finiteDimensional_of_constantCompositum_eq_top (k := k_E) hcomp_E'
  let eKE : RatFunc k_E ≃ₐ[k_E] K_E := RatFunc.algEquivOfTranscendental xE hxE_tr
  let eK' : RatFunc k' ≃ₐ[k'] K' := RatFunc.algEquivOfTranscendental x' hx'_tr
  let : Algebra (RatFunc k_E) E := ((algebraMap K_E E).comp eKE.toRingHom).toAlgebra
  have : IsScalarTower k_E (RatFunc k_E) E := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k_E E c = algebraMap K_E E (eKE (algebraMap k_E (RatFunc k_E) c))
    rw [eKE.commutes]; rfl
  have : Algebra.IsIntegral (RatFunc k_E) E := by
    have : Algebra.IsIntegral K_E E := Algebra.IsIntegral.of_finite K_E E
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨P, hP_m, hP0⟩ := Algebra.IsIntegral.isIntegral (R := K_E) z
    refine ⟨P.map eKE.symm.toRingHom, hP_m.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp_eq :
        (algebraMap (RatFunc k_E) E).comp eKE.symm.toRingHom = algebraMap K_E E := by
      ext a; change algebraMap K_E E (eKE (eKE.symm a)) = algebraMap K_E E a
      rw [eKE.apply_symm_apply]
    rwa [hcomp_eq]
  let : Algebra (RatFunc k') E' := ((algebraMap K' E').comp eK'.toRingHom).toAlgebra
  have : IsScalarTower k' (RatFunc k') E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap k' E' c = algebraMap K' E' (eK' (algebraMap k' (RatFunc k') c))
    rw [eK'.commutes]; rfl
  have : Algebra.IsIntegral (RatFunc k') E' := by
    have : Algebra.IsIntegral K' E' := Algebra.IsIntegral.of_finite K' E'
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨P, hP_m, hP0⟩ := Algebra.IsIntegral.isIntegral (R := K') z
    refine ⟨P.map eK'.symm.toRingHom, hP_m.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp_eq :
        (algebraMap (RatFunc k') E').comp eK'.symm.toRingHom = algebraMap K' E' := by
      ext a; change algebraMap K' E' (eK' (eK'.symm a)) = algebraMap K' E' a
      rw [eK'.apply_symm_apply]
    rwa [hcomp_eq]
  have : Algebra.IsIntegral E E' := Algebra.IsIntegral.of_finite E E'
  have hX_eq : algebraMap E E' (algebraMap (RatFunc k_E) E RatFunc.X) =
      algebraMap (RatFunc k') E' RatFunc.X := by
    change algebraMap E E' (eKE RatFunc.X : E) = (eK' RatFunc.X : E')
    rw [RatFunc.algEquivOfTranscendental_X, RatFunc.algEquivOfTranscendental_X]
  have hram_eq : ∀ Q' : Place k' E',
      Place.ramificationIdx K' Q' = Place.ramificationIdx K_E (Q'.restrict k_E E) := by
    intro Q'
    have h1 : Place.ramificationIdx (RatFunc k') Q' = Place.ramificationIdx K' Q' :=
      Place.ramificationIdx_eq_of_ringEquiv K' Q' eK'.toRingEquiv fun _ ↦ rfl
    have h2 : Place.ramificationIdx (RatFunc k_E) (Q'.restrict k_E E) =
        Place.ramificationIdx K_E (Q'.restrict k_E E) :=
      Place.ramificationIdx_eq_of_ringEquiv K_E (Q'.restrict k_E E) eKE.toRingEquiv fun _ ↦ rfl
    rw [← h1, ← h2]
    exact Place.ramificationIdx_ratFunc_eq_of_constantCompositum_eq_top hcomp_E' hX_eq Q'
  have hfin_bad : {P : Place k' K' | P.degree = 1 ∧
      ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1}.Finite :=
    (finite_places_deg_one hx'_tr.isFunctionField_adjoin).subset fun _ h ↦ h.1
  rw [Set.ncard_eq_toFinset_card _ hfin_bad]
  have hmap_ram : ∀ P ∈ hfin_bad.toFinset, P.restrict k_E K_E ∈ Ram_KE := by
    intro P hP
    obtain ⟨_, Q', hQ'P, hQ'ram⟩ := hfin_bad.mem_toFinset.mp hP
    rw [hram_eq Q'] at hQ'ram
    refine Finset.mem_image.mpr ⟨Q'.restrict k_E E, hfin_ram_E.mem_toFinset.mpr hQ'ram, ?_⟩
    rw [← hQ'P]
    apply (Place.restrict_eq_iff_integers_le k_E K_E _ _).mpr fun f hf ↦ ?_
    have h1 := (Place.mem_integers_restrict_iff k_E K_E (Q'.restrict k' K') f).mp hf
    have h2 := (Place.mem_integers_restrict_iff k' K' Q' (algebraMap K_E K' f)).mp h1
    exact (Place.mem_integers_restrict_iff k_E E Q' (algebraMap K_E E f)).mpr h2
  rw [Finset.card_eq_sum_card_fiberwise hmap_ram]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have hfin_fib :=
    Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hK_E_ff hcomp_K' P
  have hsub :
      hfin_bad.toFinset.filter (fun P' ↦ P'.restrict k_E K_E = P) ⊆ hfin_fib.toFinset := by
    intro P' hP'; exact hfin_fib.mem_toFinset.mpr (Finset.mem_filter.mp hP').2
  calc (hfin_bad.toFinset.filter (fun P' ↦ P'.restrict k_E K_E = P)).card
      ≤ hfin_fib.toFinset.card := Finset.card_le_card hsub
    _ = {P' : Place k' K' | P'.restrict k_E K_E = P}.ncard :=
        (Set.ncard_eq_toFinset_card _ hfin_fib).symm
    _ ≤ P.degree := Place.ncard_setOf_restrict_eq_le_degree_of_constantCompositum_eq_top
        hK_E_ff hcomp_K' P

/-- `numPlacesDegOne` is invariant under a `k'`-algebra isomorphism. -/
private lemma numPlacesDegOne_eq_of_algEquiv {k' L₁ L₂ : Type*} [Field k'] [Field L₁] [Field L₂]
    [Algebra k' L₁] [Algebra k' L₂] (e : L₁ ≃ₐ[k'] L₂) :
    numPlacesDegOne k' L₁ = numPlacesDegOne k' L₂ := by
  rw [numPlacesDegOne_eq_ncard, numPlacesDegOne_eq_ncard]
  have himg : Place.mapEquiv e '' {P : Place k' L₁ | P.degree = 1} =
      {Q : Place k' L₂ | Q.degree = 1} := by
    ext Q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, hP, rfl⟩
      rw [Place.mapEquiv_apply, Place.degree_map]
      exact hP
    · intro hQ
      refine ⟨(Place.mapEquiv e).symm Q, ?_, (Place.mapEquiv e).apply_symm_apply Q⟩
      have h1 := Place.degree_map e ((Place.mapEquiv e).symm Q)
      rw [← Place.mapEquiv_apply, (Place.mapEquiv e).apply_symm_apply] at h1
      exact h1.symm.trans hQ
  rw [← himg, Set.ncard_image_of_injective _ (Place.mapEquiv e).injective]

/-- Apply `galois_twist_lower_bound_of_galois` to the compositum `F · k'` inside `E'` with an
opaque constant field `k'` (avoiding nested `IntermediateField` typeclass timeouts). -/
private lemma galois_twist_trace_bound_of_compositum
    {k k' F E' : Type*} [Field k] [Fintype k] [Field k'] [Fintype k'] [Field F] [Field E']
    [Algebra k F] [Algebra k k'] [Algebra k E'] [Algebra F E'] [Algebra k' E']
    [IsScalarTower k F E'] [IsScalarTower k k' E']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} {x' : E'} (hx'_eq : x' = algebraMap F E' x)
    (hx'_tr : Transcendental k' x')
    [FiniteDimensional k'⟮x'⟯ E'] [IsGalois k'⟮x'⟯ E']
    (hexE' : IsIntegrallyClosedIn k' E')
    {m r R : ℕ} (hm : 1 ≤ m) (hcard_q : Fintype.card k' = Fintype.card k ^ m)
    (hcard_r : Fintype.card k' = r ^ 2)
    (hr : genus k' E' ^ 2 + 3 * genus k' E' + 1 < r)
    (hR : {P : Place k' k'⟮x'⟯ | P.degree = 1 ∧
      ∃ Q : Place k' E', Q.restrict k' k'⟮x'⟯ = P ∧ Place.ramificationIdx k'⟮x'⟯ Q ≠ 1}.ncard ≤
        R) :
    (r ^ 2 : ℝ) - (Module.finrank k'⟮x'⟯ E' * (2 * genus k' E' + 1 + R) : ℝ) * r ≤
      (placeTraceSum k F hF m : ℝ) := by
  classical
  let K' := k'⟮x'⟯
  let F_comp : IntermediateField F E' := constantCompositum F k' E'
  let : Algebra k' F_comp :=
    ((algebraMap k' E').codRestrict F_comp.toSubfield fun c ↦
      algebraMap_mem_constantCompositum F k' E' c).toAlgebra
  have : IsScalarTower k k' F_comp :=
    IsScalarTower.of_algebraMap_eq (R := k) (S := k') (A := F_comp) fun c ↦ Subtype.ext (by
      change algebraMap k E' c = algebraMap k' E' (algebraMap k k' c)
      rw [← IsScalarTower.algebraMap_apply k k' E'])
  have : IsScalarTower k' F_comp E' :=
    IsScalarTower.of_algebraMap_eq (R := k') (S := F_comp) (A := E') fun _ ↦ rfl
  have hcomp_Fcomp : constantCompositum F k' F_comp = ⊤ :=
    (constantCompositum_eq_top_iff F k' E' F_comp).mpr rfl
  have htrace_Fcomp : numPlacesDegOne k' F_comp = placeTraceSum k F hF m :=
    numPlacesDegOne_eq_placeTraceSum_of_constantCompositum hF hex hcomp_Fcomp hm hcard_q
  let F' : IntermediateField K' E' :=
    F_comp.toSubfield.toIntermediateField fun a ↦ by
      have hK'_le : K' ≤ F_comp.toSubfield.toIntermediateField
          (fun c ↦ algebraMap_mem_constantCompositum F k' E' c) := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ rfl
        rw [hx'_eq]
        exact F_comp.algebraMap_mem x
      exact hK'_le a.2
  let eF : F_comp ≃ₐ[k'] F' :=
    { toFun := fun z ↦ ⟨z.1, z.2⟩
      invFun := fun z ↦ ⟨z.1, z.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  have htrace_F' : numPlacesDegOne k' F' = placeTraceSum k F hF m :=
    (numPlacesDegOne_eq_of_algEquiv eF).symm.trans htrace_Fcomp
  have hlow := galois_twist_lower_bound_of_galois hx'_tr hexE' F' hcard_r hr hR
  rwa [htrace_F'] at hlow

/-- Step from an abstract Galois closure `E / k_E⟮xE⟯` containing `F / k` to the lower bound
`q ^ (2 * d * t) - C * q ^ (d * t) ≤ placeTraceSum k F hF (2 * d * t)`. -/
private lemma exists_galois_twist_lower_bound_of_galois_closure
    {k F k_E E : Type*} [Field k] [Fintype k] [Field F] [Field k_E] [Finite k_E] [Field E]
    [Algebra k F] [Algebra k k_E] [Algebra k E] [Algebra F E] [Algebra k_E E]
    [IsScalarTower k F E] [IsScalarTower k k_E E]
    [FiniteDimensional k k_E]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hE_kE : IsFunctionField k_E E) (hexE : IsIntegrallyClosedIn k_E E)
    {x : F} (hxE_tr : Transcendental k_E (algebraMap F E x))
    [FiniteDimensional k_E⟮algebraMap F E x⟯ E] [IsGalois k_E⟮algebraMap F E x⟯ E] :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        (Fintype.card k : ℝ) ^ (2 * d * t) - C * (Fintype.card k : ℝ) ^ (d * t) ≤
          (placeTraceSum k F hF (2 * d * t) : ℝ) := by
  classical
  let : Fintype k_E := Fintype.ofFinite k_E
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let d : ℕ := Module.finrank k k_E
  have hd_pos : 1 ≤ d := Module.finrank_pos
  have hcard_kE : Fintype.card k_E = q ^ d := Module.card_eq_pow_finrank (K := k) (V := k_E)
  let xE : E := algebraMap F E x
  let K_E := k_E⟮xE⟯
  have : Algebra.IsSeparable K_E E := inferInstance
  have hK_E_ff : IsFunctionField k_E K_E := hxE_tr.isFunctionField_adjoin
  have hfin_ram_E : {Q : Place k_E E | Place.ramificationIdx K_E Q ≠ 1}.Finite :=
    Place.finite_setOf_ramificationIdx_ne_one k_E K_E hK_E_ff
  let Ram_KE : Finset (Place k_E K_E) := hfin_ram_E.toFinset.image (fun Q ↦ Q.restrict k_E K_E)
  let R_E : ℕ := ∑ P ∈ Ram_KE, P.degree
  let g_E : ℕ := genus k_E E
  let e_E : ℕ := Module.finrank K_E E
  let t₀ : ℕ := g_E ^ 2 + 3 * g_E + 2
  let C : ℝ := max ((e_E * (2 * g_E + 1 + R_E) : ℕ) : ℝ) ((q : ℝ) ^ (2 * d * t₀))
  have hC_nn : 0 ≤ C := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
  refine ⟨d, C, hd_pos, hC_nn, fun t ht ↦ ?_⟩
  by_cases hsmall : t < t₀
  · have hC_ge : (q : ℝ) ^ (2 * d * t₀) ≤ C := le_max_right _ _
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hpow_le : (q : ℝ) ^ (2 * d * t) ≤ (q : ℝ) ^ (2 * d * t₀) :=
      pow_le_pow_right₀ hq_ge1 (by nlinarith)
    have hdt_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (d * t) := one_le_pow₀ hq_ge1
    have hlhs_le : (q : ℝ) ^ (2 * d * t) - C * (q : ℝ) ^ (d * t) ≤ 0 := by nlinarith
    exact hlhs_le.trans (Nat.cast_nonneg _)
  · push Not at hsmall
    obtain ⟨E', k', hfd_k', hnorm_k', hcomp_E', hexE', hgen_E', hcard_k'_nat, _⟩ :=
      exists_constExt_card_eq_pow hE_kE hexE (m := 2 * t) (by omega)
    have : FiniteDimensional k_E k' := hfd_k'
    have : Normal k_E k' := hnorm_k'
    have : Algebra.IsSeparable k_E k' := inferInstance
    have : Finite k' := Module.finite_of_finite k_E
    let : Fintype k' := Fintype.ofFinite k'
    have hcard_k' : Fintype.card k' = (q ^ (d * t)) ^ 2 := by
      have h1 : Fintype.card k' = Fintype.card k_E ^ (2 * t) := by
        simpa [Nat.card_eq_fintype_card] using hcard_k'_nat
      rw [h1, hcard_kE, ← pow_mul, ← pow_mul]
      congr 1; ring
    have hcard_k'_q : Fintype.card k' = q ^ (2 * d * t) := by
      rw [hcard_k', ← pow_mul]; congr 1; ring
    have hhr : genus k' E' ^ 2 + 3 * genus k' E' + 1 < q ^ (d * t) := by
      rw [hgen_E']
      have h2dt : 2 ^ (d * t) ≤ q ^ (d * t) := Nat.pow_le_pow_left hq2 _
      have hlt : d * t < 2 ^ (d * t) := Nat.lt_two_pow_self
      have : t₀ ≤ d * t := by nlinarith
      dsimp [t₀, g_E] at this ⊢
      omega
    obtain ⟨hx'_tr, hfd_K'E', hgal_K'E', hKE_le_K', hfinrank_K'E'⟩ :=
      isGalois_constExt_adjoin k' hxE_tr hE_kE hexE hcomp_E'
    let x' : E' := algebraMap E E' xE
    let K' := k'⟮x'⟯
    have : FiniteDimensional K' E' := hfd_K'E'
    have : Algebra.IsIntegral K' E' := Algebra.IsIntegral.of_finite K' E'
    have : IsGalois K' E' := hgal_K'E'
    have hR_bound : {P : Place k' K' | P.degree = 1 ∧
        ∃ Q : Place k' E', Q.restrict k' K' = P ∧ Place.ramificationIdx K' Q ≠ 1}.ncard ≤ R_E :=
      ramification_ncard_le_of_constExt k' hxE_tr hcomp_E' hx'_tr hKE_le_K'
    -- Compositum `F_comp = F · k'` inside `E'`, and the identical intermediate field `F' / K'`.
    let : Algebra k k' := ((algebraMap k_E k').comp (algebraMap k k_E)).toAlgebra
    have : IsScalarTower k F E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
      rw [IsScalarTower.algebraMap_apply k E E', IsScalarTower.algebraMap_apply k F E,
        ← IsScalarTower.algebraMap_apply F E E']
    have : IsScalarTower k k' E' := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change algebraMap k E' c = algebraMap k_E E' (algebraMap k k_E c)
      rw [IsScalarTower.algebraMap_apply k E E', IsScalarTower.algebraMap_apply k k_E E,
        ← IsScalarTower.algebraMap_apply k_E E E']
    have hlow := galois_twist_trace_bound_of_compositum hF hex
      (x := x) (x' := x') (by rw [IsScalarTower.algebraMap_apply F E E'])
      hx'_tr hexE' (m := 2 * d * t) (r := q ^ (d * t)) (R := R_E)
      (by nlinarith) hcard_k'_q hcard_k' hhr hR_bound
    rw [hfinrank_K'E', hgen_E'] at hlow
    have hC_ge : ((e_E * (2 * g_E + 1 + R_E) : ℕ) : ℝ) ≤ C := le_max_left _ _
    have hq_dt_nn : (0 : ℝ) ≤ (q : ℝ) ^ (d * t) := pow_nonneg (Nat.cast_nonneg _) _
    have hpow2 : ((q ^ (d * t) : ℕ) : ℝ) ^ 2 = (q : ℝ) ^ (2 * d * t) := by
      push_cast; rw [← pow_mul]; congr 1; ring
    have hpow1 : ((q ^ (d * t) : ℕ) : ℝ) = (q : ℝ) ^ (d * t) := by push_cast; rfl
    rw [hpow2, hpow1] at hlow
    have hC_mul : ((e_E : ℝ) * (2 * (g_E : ℝ) + 1 + (R_E : ℝ))) * (q : ℝ) ^ (d * t) ≤
        C * (q : ℝ) ^ (d * t) := by
      refine mul_le_mul_of_nonneg_right ?_ hq_dt_nn
      exact_mod_cast hC_ge
    dsimp [g_E] at hC_mul hlow ⊢
    linarith

/-- Pass from a finite Galois extension `E / k⟮x⟯` with a `k⟮x⟯`-embedding `ιF : F →ₐ[k⟮x⟯] E` to
its exact constant field `k_E` and invoke `exists_galois_twist_lower_bound_of_galois_closure`. -/
private lemma exists_galois_twist_lower_bound_of_galois_ext
    {k F E : Type*} [Field k] [Fintype k] [Field F] [Field E]
    [Algebra k F] [Algebra k E]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {x : F} (hx_tr : Transcendental k x)
    [Algebra k⟮x⟯ E] [IsScalarTower k k⟮x⟯ E]
    [FiniteDimensional k⟮x⟯ E] [IsGalois k⟮x⟯ E]
    (ιF : F →ₐ[k⟮x⟯] E) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        (Fintype.card k : ℝ) ^ (2 * d * t) - C * (Fintype.card k : ℝ) ^ (d * t) ≤
          (placeTraceSum k F hF (2 * d * t) : ℝ) := by
  classical
  let xE : E := ιF x
  have hιF_k : ∀ c : k, ιF (algebraMap k F c) = algebraMap k E c := fun c ↦ by
    rw [show algebraMap k F c = algebraMap k⟮x⟯ F (algebraMap k k⟮x⟯ c) from rfl,
      ιF.commutes, ← IsScalarTower.algebraMap_apply k k⟮x⟯ E]
  have hx_E : Transcendental k xE := by
    let ιFk : F →ₐ[k] E :=
      { ιF.toRingHom with commutes' := fun c ↦ hιF_k c }
    intro ⟨p, hp, hpe⟩
    apply hx_tr
    refine ⟨p, hp, ?_⟩
    apply ιFk.injective
    rw [map_zero]
    change ιFk (Polynomial.aeval x p) = 0
    rw [← Polynomial.aeval_algHom_apply ιFk x p]
    exact hpe
  have hK_eq : k⟮xE⟯ = (IsScalarTower.toAlgHom k k⟮x⟯ E).fieldRange := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ rfl
      refine ⟨IntermediateField.AdjoinSimple.gen k x, ?_⟩
      change algebraMap k⟮x⟯ E (IntermediateField.AdjoinSimple.gen k x) = ιF x
      rw [← ιF.commutes]; rfl
    · rintro _ ⟨a, rfl⟩
      let ιFk : F →ₐ[k] E := { ιF.toRingHom with commutes' := fun c ↦ hιF_k c }
      have hle : IntermediateField.adjoin k ({x} : Set F) ≤ k⟮xE⟯.comap ιFk :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
          (IntermediateField.subset_adjoin k {xE} rfl))
      have ha := hle a.2
      change algebraMap k⟮x⟯ E a ∈ k⟮xE⟯
      rw [← ιF.commutes]; exact ha
  have hfin_ad : FiniteDimensional k⟮xE⟯ E := by
    obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := k⟮x⟯) (M := E)
    refine Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.range b, Set.finite_range b, ?_⟩)
    rw [eq_top_iff]; intro z _
    have hz : z ∈ Submodule.span k⟮x⟯ (Set.range b) := hb ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy ↦ Submodule.subset_span hy) (zero_mem _)
      (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun a y _ hy ↦ ?_) hz
    have ha : algebraMap k⟮x⟯ E a ∈ k⟮xE⟯ := by rw [hK_eq]; exact ⟨a, rfl⟩
    have hsm : a • y = (⟨algebraMap k⟮x⟯ E a, ha⟩ : k⟮xE⟯) • y := Algebra.smul_def a y
    rw [hsm]
    exact Submodule.smul_mem _ _ hy
  have hE_k : IsFunctionField k E := IsFunctionField.of_finiteDimensional_adjoin hx_E
  let k_E := algebraicClosure k E
  have : FiniteDimensional k k_E := hE_k.finiteDimensional_algebraicClosure
  have : Finite k_E := Module.finite_of_finite k
  have hexE : IsIntegrallyClosedIn k_E E := isIntegrallyClosedIn_algebraicClosure
  have hxE_tr : Transcendental k_E xE := hx_E.algebraicClosure
  let K_E := k_E⟮xE⟯
  have hE_kE : IsFunctionField k_E E := hE_k.algebraicClosure
  have : FiniteDimensional K_E E := hE_kE.finiteDimensional_adjoin hxE_tr
  have hK_le_KE : (IsScalarTower.toAlgHom k k⟮x⟯ E).fieldRange ≤ K_E.restrictScalars k := by
    rw [← hK_eq]
    refine IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ?_)
    exact IntermediateField.subset_adjoin k_E {xE} rfl
  let ιK_KE : k⟮x⟯ →ₐ[k] K_E :=
    { toFun := fun a ↦ ⟨algebraMap k⟮x⟯ E a, hK_le_KE ⟨a, rfl⟩⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext (by
        change algebraMap k⟮x⟯ E (algebraMap k k⟮x⟯ c) = algebraMap k E c
        rw [← IsScalarTower.algebraMap_apply k k⟮x⟯ E]) }
  let : Algebra k⟮x⟯ K_E := ιK_KE.toRingHom.toAlgebra
  have : IsScalarTower k⟮x⟯ K_E E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsGalois K_E E := IsGalois.tower_top_of_isGalois k⟮x⟯ K_E E
  -- Now install `Algebra F E` solely to invoke `exists_galois_twist_lower_bound_of_galois_closure`.
  let : Algebra F E := ιF.toRingHom.toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq fun c ↦ (hιF_k c).symm
  exact exists_galois_twist_lower_bound_of_galois_closure (k_E := k_E) (E := E)
    hF hex hE_kE hexE hxE_tr

/-- **Bombieri–Weil Galois-Twist Lower Bound**: for any algebraic function field `F / k` over a
finite field `k` with exact constant field `k`, there exist `d ≥ 1` and `C ≥ 0` such that
`(Fintype.card k : ℝ) ^ (2 * d * t) - C * (Fintype.card k : ℝ) ^ (d * t) ≤
  placeTraceSum k F hF (2 * d * t)`
for every `t ≥ 1`. -/
theorem exists_galois_twist_lower_bound {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        (Fintype.card k : ℝ) ^ (2 * d * t) - C * (Fintype.card k : ℝ) ^ (d * t) ≤
          (placeTraceSum k F hF (2 * d * t) : ℝ) := by
  classical
  obtain ⟨x, hx_tr, hsep_x⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let K := k⟮x⟯
  have : FiniteDimensional K F := hF.finiteDimensional_adjoin hx_tr
  have : Algebra.IsSeparable K F := hsep_x
  obtain ⟨E, _, _, _, _, ⟨ιF⟩⟩ := exists_splittingField_embedding (K := K) (F := F)
  let : Algebra k E := ((algebraMap K E).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact exists_galois_twist_lower_bound_of_galois_ext (E := E) hF hex hx_tr ιF

/-- **Combined Two-Sided Bombieri–Weil Trace Sum Bound**: for any algebraic function field `F / k`
over a finite field `k` of cardinality `q` with exact constant field `k`, there exist `d ≥ 1` and
`C ≥ 0` such that `|placeTraceSum k F hF (2 * d * t) - (q ^ (2 * d * t) + 1)| ≤ C * q ^ (d * t)`
for all `t ≥ 1`. -/
theorem exists_trace_sum_two_sided_bound {k F : Type*} [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 0 ≤ C ∧
      ∀ t : ℕ, 1 ≤ t →
        |(placeTraceSum k F hF (2 * d * t) : ℝ) -
            ((Fintype.card k : ℝ) ^ (2 * d * t) + 1)| ≤
          C * (Fintype.card k : ℝ) ^ (d * t) := by
  classical
  let q := Fintype.card k
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨d, C₁, hd_pos, hC₁_nn, hlow⟩ := exists_galois_twist_lower_bound hF hex
  let g := genus k F
  let t₀ : ℕ := g ^ 2 + 3 * g + 2
  let M_small : ℕ :=
    (Finset.range t₀).sup fun t ↦ placeTraceSum k F hF (2 * d * t) + q ^ (2 * d * t) + 1
  let C : ℝ := max (max (C₁ + 1) ((2 * g + 1 : ℕ) : ℝ)) (M_small : ℝ)
  refine ⟨d, C, hd_pos, le_trans (Nat.cast_nonneg M_small) (le_max_right _ _), fun t ht ↦ ?_⟩
  by_cases hsmall : t < t₀
  · have hM_le : placeTraceSum k F hF (2 * d * t) + q ^ (2 * d * t) + 1 ≤ M_small :=
      Finset.le_sup (f := fun j ↦ placeTraceSum k F hF (2 * d * j) + q ^ (2 * d * j) + 1)
        (Finset.mem_range.mpr hsmall)
    have hM_r : (placeTraceSum k F hF (2 * d * t) : ℝ) + (q : ℝ) ^ (2 * d * t) + 1 ≤ C :=
      (by exact_mod_cast hM_le :
        (placeTraceSum k F hF (2 * d * t) : ℝ) + (q : ℝ) ^ (2 * d * t) + 1 ≤
          (M_small : ℝ)).trans (le_max_right _ _)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (d * t) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
    have hC_nn : 0 ≤ C := le_trans (Nat.cast_nonneg M_small) (le_max_right _ _)
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (placeTraceSum k F hF (2 * d * t)),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) q) (2 * d * t)]
  · push Not at hsmall
    have hrm : g ^ 2 + 3 * g + 1 < q ^ (d * t) := by
      have h2dt : 2 ^ (d * t) ≤ q ^ (d * t) := Nat.pow_le_pow_left hq2 _
      have hlt : d * t < 2 ^ (d * t) := Nat.lt_two_pow_self
      have : t₀ ≤ d * t := by nlinarith
      dsimp [t₀] at this; omega
    have hup_nat := placeTraceSum_two_mul_le_bombieri hF hex (m := d * t) (by nlinarith) hrm
    have hmul2 : 2 * (d * t) = 2 * d * t := by ring
    rw [hmul2] at hup_nat
    have hup : (placeTraceSum k F hF (2 * d * t) : ℝ) ≤
        (q : ℝ) ^ (2 * d * t) + ((2 * g + 1 : ℕ) : ℝ) * (q : ℝ) ^ (d * t) := by
      exact_mod_cast hup_nat
    have hlo := hlow t ht
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (d * t) :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
    have hC_ge1 : C₁ + 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC_ge2 : ((2 * g + 1 : ℕ) : ℝ) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    rw [abs_le]
    constructor <;> nlinarith

end Papers.arxiv_2402_11915
