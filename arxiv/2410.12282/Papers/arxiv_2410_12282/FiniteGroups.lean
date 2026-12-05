module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Compact.ClassFunction
public import Papers.arxiv_2410_12282.Defs

import PaperLib.RepresentationTheory.Compact.CommutatorIntegral
import TauCeti.RepresentationTheory.Compact.Character.Basis
import TauCeti.RepresentationTheory.Irreducible

/-!
# Frobenius's Commutator Fiber Formula for Finite Groups

Formalization of Section 2 (and the finite-group formula of Section 6) of Garge and Sharma
(`arXiv:2410.12282`):
1. The conjugate character averaging identity `χ(g) χ(h) = (χ(1) / |G|) ∑_{z ∈ G} χ(g z h z⁻¹)`
   for any finite-dimensional complex irreducible representation of a finite group `G`.
2. Class-function invariance of the commutator fiber count `g ↦ |α⁻¹(g)|`.
3. Frobenius's theorem `|{(x, y) ∈ G × G | [x, y] = g}| = |G| ∑_{χ ∈ Irr(G)} χ(g) / χ(1)` and
   its commutator-probability form `Pr_G(g) = |G|⁻¹ ∑_{χ ∈ Irr(G)} χ(g) / χ(1)`.

## Main declarations

* `Papers.«arxiv-2410.12282».character_mul_character_eq_inv_card_sum_conj`:
  Lemma 2.1 (`χ(g) χ(h) = (χ(1) / |G|) ∑_{z ∈ G} χ(g z h z⁻¹)`).
* `Papers.«arxiv-2410.12282».commutatorCount_conj`,
  `Papers.«arxiv-2410.12282».isClassFunction_commutatorCount`:
  conjugation invariance of `commutatorCount G`.
* `Papers.«arxiv-2410.12282».commutatorCount_eq_card_mul_sum_irrepClass`:
  Theorem 2.2 (`|α⁻¹(g)| = |G| ∑_{χ ∈ Irr(G)} χ(g) / χ(1)`).
* `Papers.«arxiv-2410.12282».commutatorProb_finite_eq_inv_card_sum_irrepClass`:
  Section 6 finite-group commutator probability character formula.

## Source correspondence

* `main.tex` (`arXiv:2410.12282`):
  * Section 2, Lemma 2.1 (`lines 145–148`): `character_mul_character_eq_inv_card_sum_conj`.
  * Section 2, proof of Theorem 2.2 (`line 171`): `commutatorCount_conj`,
    `isClassFunction_commutatorCount`.
  * Section 2, Theorem 2.2 (`lines 163–168`): `commutatorCount_eq_card_mul_sum_irrepClass`.
  * Section 6 (`lines 563–564`): `commutatorProb_finite_eq_inv_card_sum_irrepClass`.

-/

public section

namespace Papers.arxiv_2410_12282

open MeasureTheory TauCeti
open scoped InnerProductSpace commutatorElement

section FiniteGroupCharacterIdentity

private noncomputable def congrToRepEquiv {𝕜 G V W : Type*}
    [NontriviallyNormedField 𝕜] [Monoid G]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (e : V ≃L[𝕜] W) (π : ContRepresentation 𝕜 G V) :
    π.toRepresentation.Equiv (ContinuousLinearEquiv.congr e π).toRepresentation :=
  let φ := π.congrEquiv e
  Representation.Equiv.mk φ.toContinuousLinearEquiv.toLinearEquiv fun g ↦
    LinearMap.ext fun v ↦ congr($(φ.isIntertwining g) v)

/-- **Lemma 2.1 (`arXiv:2410.12282`, Section 2):** For a finite group `G`, elements `g, h : G`,
and an irreducible finite-dimensional complex representation `π` of `G`,
`χ_π(g) * χ_π(h) = (χ_π(1) / |G|) * ∑ z : G, χ_π(g * z * h * z⁻¹)`. -/
theorem character_mul_character_eq_inv_card_sum_conj {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ G V) (hirr : π.IsIrreducible)
    (g h : G) :
    π.character g * π.character h =
      (π.character 1 / (Nat.card G : ℂ)) *
        ∑ z : G, π.character (g * z * h * z⁻¹) := by
  let _ : TopologicalSpace G := ⊥
  have _ : DiscreteTopology G := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let d : ℕ := Module.finrank ℂ V
  obtain ⟨e₀⟩ : Nonempty (V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [d])
  let π₀ : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin d)) :=
    .ofMonoidHom
      { toFun := fun x ↦ (e₀.toLinearMap ∘ₗ π x ∘ₗ e₀.symm.toLinearMap).toContinuousLinearMap
        map_one' := ContinuousLinearMap.ext fun v ↦ by simp
        map_mul' := fun x y ↦ ContinuousLinearMap.ext fun v ↦ by simp [map_mul] }
  have heq₀ : π.Equiv π₀.toRepresentation :=
    Representation.Equiv.mk e₀ fun x ↦ LinearMap.ext fun v ↦ by
      simp [π₀]
  obtain ⟨e₁, hu₁⟩ := ContRepresentation.exists_isUnitary_congr π₀ continuous_of_discreteTopology
  let π₁ : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin d)) :=
    ContinuousLinearEquiv.congr e₁ π₀
  have hiso : π.Equiv π₁.toRepresentation := heq₀.trans (congrToRepEquiv e₁ π₀)
  have hchar_eq : ∀ x : G, π.character x =
      ContRepresentation.character π₁ continuous_of_discreteTopology x := fun x ↦ by
    rw [ContRepresentation.coe_character]
    exact congrFun (Representation.char_iso hiso) x
  have hirr₀ : π₀.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv heq₀.toLinearEquiv
      (fun x v ↦ congr($(heq₀.isIntertwining' x) v)) hirr
  have hirr₁ : Representation.IsIrreducible π₁.toRepresentation :=
    ContinuousLinearEquiv.isIrreducible_congr e₁ hirr₀
  have hint := ContRepresentation.integral_character_mul_conj π₁ continuous_of_discreteTopology
    hu₁ hirr₁ g h
  rw [TauCeti.integral_haarProb_eq_inv_mul_sum] at hint
  have h1 : ContRepresentation.character π₁ continuous_of_discreteTopology 1 = (d : ℂ) := by
    rw [ContRepresentation.coe_character, Representation.char_one,
      finrank_euclideanSpace, Fintype.card_fin]
  have hd_ne : (d : ℂ) ≠ 0 := by
    have hpos : 0 < d := Representation.IsIrreducible.finrank_pos hirr
    exact Nat.cast_ne_zero.mpr hpos.ne'
  simp_rw [hchar_eq]
  rw [h1, div_eq_mul_inv, mul_comm (d : ℂ) (Nat.card G : ℂ)⁻¹]
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [hdim] at hint
  have hint' := congrArg (fun z ↦ (d : ℂ) * z) hint.symm
  field_simp [hd_ne] at hint' ⊢
  exact hint'

end FiniteGroupCharacterIdentity

section ClassFunctionAndFrobeniusTheorem

/-- Conjugating `g` by `a` preserves the commutator fiber cardinality `commutatorCount G g`. -/
theorem commutatorCount_conj {G : Type*} [Group G] (a g : G) :
    commutatorCount G (a * g * a⁻¹) = commutatorCount G g := by
  rw [commutatorCount_def, commutatorCount_def]
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨(a⁻¹ * q.1.1 * a, a⁻¹ * q.1.2 * a), by
        have hq : ⁅q.1.1, q.1.2⁆ = a * g * a⁻¹ := by
          simpa only [mem_commutatorFiber_iff] using q.2
        rw [mem_commutatorFiber_iff]
        calc ⁅(a⁻¹ * q.1.1 * a, a⁻¹ * q.1.2 * a).1, (a⁻¹ * q.1.1 * a, a⁻¹ * q.1.2 * a).2⁆
            = a⁻¹ * ⁅q.1.1, q.1.2⁆ * a := by simp only [commutatorElement_def]; group
          _ = a⁻¹ * (a * g * a⁻¹) * a := by rw [hq]
          _ = g := by group⟩
      invFun := fun p ↦ ⟨(a * p.1.1 * a⁻¹, a * p.1.2 * a⁻¹), by
        have hp : ⁅p.1.1, p.1.2⁆ = g := by simpa only [mem_commutatorFiber_iff] using p.2
        rw [mem_commutatorFiber_iff]
        calc ⁅(a * p.1.1 * a⁻¹, a * p.1.2 * a⁻¹).1, (a * p.1.1 * a⁻¹, a * p.1.2 * a⁻¹).2⁆
            = a * ⁅p.1.1, p.1.2⁆ * a⁻¹ := by simp only [commutatorElement_def]; group
          _ = a * g * a⁻¹ := by rw [hp]⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (by group) (by group))
      right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (by group) (by group)) }

/-- The function `g ↦ (commutatorCount G g : ℂ)` is a class function on `G`. -/
theorem isClassFunction_commutatorCount (G : Type*) [Group G] :
    TauCeti.IsClassFunction (fun g : G ↦ (commutatorCount G g : ℂ)) :=
  TauCeti.isClassFunction_iff.mpr fun g a ↦ congrArg Nat.cast (commutatorCount_conj a g)

private lemma sum_commutator_character_eq_sum_count {G : Type*} [Group G] [Fintype G]
    (φ : G → ℂ) :
    ∑ p : G × G, φ ⁅p.1, p.2⁆ = ∑ x : G, (commutatorCount G x : ℂ) * φ x := by
  classical
  have hpart :
      ∑ p : G × G, φ ⁅p.1, p.2⁆ =
        ∑ x : G, ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ ⁅p.1, p.2⁆ = x), φ ⁅p.1, p.2⁆ := by
    rw [← Finset.sum_fiberwise Finset.univ (fun p : G × G ↦ ⁅p.1, p.2⁆) (fun p ↦ φ ⁅p.1, p.2⁆)]
  rw [hpart]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hconst :
      ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ ⁅p.1, p.2⁆ = x), φ ⁅p.1, p.2⁆ =
        ∑ _p ∈ Finset.univ.filter (fun p : G × G ↦ ⁅p.1, p.2⁆ = x), φ x :=
    Finset.sum_congr rfl fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, commutatorCount_def, commutatorFiber_def]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- **Theorem 2.2 (`arXiv:2410.12282`, Section 2):** For a finite group `G` and `g : G`, the
number of pairs `(x, y) ∈ G × G` with `[x, y] = g` is given by Frobenius's formula
`|α⁻¹(g)| = |G| * ∑_{χ ∈ Irr(G)} χ(g) / χ(1)`. -/
theorem commutatorCount_eq_card_mul_sum_irrepClass (G : Type*) [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (g : G) :
    (commutatorCount G g : ℂ) = (Nat.card G : ℂ) * frobeniusCharSum (irrepClassFinset G) g := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have _ : Finite (IrrepClass ℂ G) := TauCeti.finite_irrepClass ℂ G
  have _ : Fintype (IrrepClass ℂ G) := Fintype.ofFinite (IrrepClass ℂ G)
  let F : C(G, ℂ) := ⟨fun x : G ↦ (commutatorCount G x : ℂ), continuous_of_discreteTopology⟩
  let fLp : Lp ℂ 2 (haarProb G) := ContinuousMap.toLp 2 (haarProb G) ℂ F
  have hf_mem : fLp ∈ classFunctionLp ℂ ℂ 2 (haarProb G) :=
    toLp_mem_classFunctionLp 2 F (isClassFunction_iff.mp (isClassFunction_commutatorCount G))
  let f : classFunctionLp ℂ ℂ 2 (haarProb G) := ⟨fLp, hf_mem⟩
  let b := stdCharacterBasis ℂ G
  have hsum : HasSum (fun i : IrrepClass ℂ G ↦ ⟪b i, f⟫_ℂ • b i) f := by
    simpa only [b.repr_apply_apply] using b.hasSum_repr f
  have hrepr : f = ∑ i : IrrepClass ℂ G, ⟪b i, f⟫_ℂ • b i :=
    (hsum.unique (hasSum_fintype _))
  have hcoeff : ∀ i : IrrepClass ℂ G,
      ⟪b i, f⟫_ℂ = (Nat.card G : ℂ) / ((IrrepClass.model i).dim : ℂ) := fun i ↦ by
    let m := IrrepClass.model i
    let χ := ContRepresentation.character m.rep m.continuous_rep
    have hinner_f :
        ⟪b i, f⟫_ℂ =
          (Nat.card G : ℂ)⁻¹ * ∑ x : G, (starRingEnd ℂ) (χ x) * (commutatorCount G x : ℂ) := by
      have hbi : (b i : Lp ℂ 2 (haarProb G)) =
          ContinuousMap.toLp 2 (haarProb G) ℂ χ := by
        rw [coe_stdCharacterBasis, coe_characterFamily, ContRepresentation.characterLp_def]
      rw [Submodule.coe_inner, hbi]
      simpa only [F, ContinuousMap.coe_mk] using inner_toLp_haarProb_eq_inv_mul_sum G χ F
    have hnorm1 : ⟪b i, b i⟫_ℂ = 1 := by
      simpa using orthonormal_iff_ite.mp b.orthonormal i i
    have hnorm_sum : ∑ x : G, m.rep.toRepresentation.character x *
        m.rep.toRepresentation.character x⁻¹ = (Nat.card G : ℂ) := by
      have hbi : (b i : Lp ℂ 2 (haarProb G)) =
          ContinuousMap.toLp 2 (haarProb G) ℂ χ := by
        rw [coe_stdCharacterBasis, coe_characterFamily, ContRepresentation.characterLp_def]
      have hid : ⟪b i, b i⟫_ℂ =
          (Nat.card G : ℂ)⁻¹ * ∑ x : G, (starRingEnd ℂ) (χ x) * χ x := by
        rw [Submodule.coe_inner, hbi]
        exact inner_toLp_haarProb_eq_inv_mul_sum G χ χ
      rw [hnorm1] at hid
      have hG_ne : (Nat.card G : ℂ) ≠ 0 := by
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast Fintype.card_ne_zero (α := G)
      have hsum_eq : ∑ x : G, (starRingEnd ℂ) (χ x) * χ x = (Nat.card G : ℂ) := by
        calc ∑ x : G, (starRingEnd ℂ) (χ x) * χ x
            = (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ x : G, (starRingEnd ℂ) (χ x) * χ x) := by
                field_simp [hG_ne]
          _ = (Nat.card G : ℂ) * 1 := by rw [← hid]
          _ = (Nat.card G : ℂ) := mul_one _
      calc ∑ x : G, m.rep.toRepresentation.character x * m.rep.toRepresentation.character x⁻¹
          = ∑ x : G, χ x * χ x⁻¹ := by simp only [χ, ContRepresentation.coe_character]
        _ = ∑ x : G, χ x * (starRingEnd ℂ) (χ x) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [ContRepresentation.character_apply_inv m.rep m.continuous_rep m.isUnitary x]
        _ = ∑ x : G, (starRingEnd ℂ) (χ x) * χ x :=
            Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
        _ = (Nat.card G : ℂ) := hsum_eq
    have hlem :
        ∑ x : G, m.rep.toRepresentation.character x * m.rep.toRepresentation.character x⁻¹ =
          (m.rep.toRepresentation.character 1 / (Nat.card G : ℂ)) *
            ∑ p : G × G, χ ⁅p.1, p.2⁆ := by
      have h1 : ∀ x : G,
          m.rep.toRepresentation.character x * m.rep.toRepresentation.character x⁻¹ =
            (m.rep.toRepresentation.character 1 / (Nat.card G : ℂ)) *
              ∑ z : G, m.rep.toRepresentation.character (x * z * x⁻¹ * z⁻¹) :=
        fun x ↦ character_mul_character_eq_inv_card_sum_conj
          m.rep.toRepresentation m.isIrreducible x x⁻¹
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ContRepresentation.coe_character]
      rfl
    rw [hnorm_sum, sum_commutator_character_eq_sum_count] at hlem
    have hchar1 : m.rep.toRepresentation.character 1 = (m.dim : ℂ) := by
      rw [← ContRepresentation.coe_character (hπ := m.continuous_rep)]
      exact character_irrepClass_model_one i
    rw [hchar1] at hlem
    have hconj := congrArg (starRingEnd ℂ) hlem
    simp only [map_natCast, map_mul, map_div₀, map_sum] at hconj
    have hd_ne : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.dim_pos.ne'
    have hG_ne : (Nat.card G : ℂ) ≠ 0 := by
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast Fintype.card_ne_zero (α := G)
    have hsum_prod : ∑ x : G, (starRingEnd ℂ) (χ x) * (commutatorCount G x : ℂ) =
        ∑ x : G, (commutatorCount G x : ℂ) * (starRingEnd ℂ) (χ x) :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hinner_f, hsum_prod]
    calc (Nat.card G : ℂ)⁻¹ * ∑ x : G, (commutatorCount G x : ℂ) * (starRingEnd ℂ) (χ x)
        = (Nat.card G : ℂ)⁻¹ * ((Nat.card G : ℂ) * (Nat.card G : ℂ) / (m.dim : ℂ)) := by
            congr 1
            have hconj' : (Nat.card G : ℂ) = ((m.dim : ℂ) / (Nat.card G : ℂ)) *
                ∑ x : G, (commutatorCount G x : ℂ) * (starRingEnd ℂ) (χ x) := hconj
            field_simp [hd_ne, hG_ne] at hconj' ⊢
            linear_combination -hconj'
      _ = (Nat.card G : ℂ) / (m.dim : ℂ) := by field_simp [hG_ne]
  have hf_lp : fLp = ∑ i : IrrepClass ℂ G,
      ((Nat.card G : ℂ) / ((IrrepClass.model i).dim : ℂ)) •
        ContinuousMap.toLp 2 (haarProb G) ℂ
          (ContRepresentation.character (IrrepClass.model i).rep
            (IrrepClass.model i).continuous_rep) := by
    have hcoe := congrArg Subtype.val hrepr
    change fLp = _ at hcoe
    rw [hcoe, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul, hcoeff i, coe_stdCharacterBasis, coe_characterFamily,
      ContRepresentation.characterLp_def]
  let S : C(G, ℂ) := ∑ i : IrrepClass ℂ G,
    ((Nat.card G : ℂ) / ((IrrepClass.model i).dim : ℂ)) •
      ContRepresentation.character (IrrepClass.model i).rep (IrrepClass.model i).continuous_rep
  have hS_toLp : fLp = ContinuousMap.toLp 2 (haarProb G) ℂ S := by
    rw [hf_lp]
    simp only [S, map_sum, map_smul]
  have hfun : (F : G → ℂ) = (S : G → ℂ) := by
    have hF_ae : (F : G → ℂ) =ᵐ[haarProb G] (fLp : G → ℂ) :=
      (ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G) F).symm
    have hS_ae : (fLp : G → ℂ) =ᵐ[haarProb G] (S : G → ℂ) := by
      rw [hS_toLp]
      exact ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) (p := 2) (haarProb G) S
    exact eq_of_ae_eq_haarProb G (hF_ae.trans hS_ae)
  have hg := congrFun hfun g
  change (commutatorCount G g : ℂ) = S g at hg
  have hfin_set : irrepClassFinset G = Finset.univ := Finset.ext fun _ ↦ by simp
  rw [hg, hfin_set, frobeniusCharSum_def, Finset.mul_sum]
  simp only [S, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Section 6 (`arXiv:2410.12282`, line 564):** For a finite discrete group `G` and `g : G`,
`Pr_G(g) = |G|⁻¹ * ∑_{χ ∈ Irr(G)} χ(g) / χ(1)`. -/
theorem commutatorProb_finite_eq_inv_card_sum_irrepClass (G : Type*) [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] [MeasurableSpace G] [BorelSpace G] (g : G) :
    (commutatorProb G g : ℂ) = (Nat.card G : ℂ)⁻¹ * frobeniusCharSum (irrepClassFinset G) g := by
  have _ : Fintype G := Fintype.ofFinite G
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero (α := G)
  rw [commutatorProb_eq_card_div_sq]
  push_cast
  rw [commutatorCount_eq_card_mul_sum_irrepClass G g, sq]
  field_simp [hG_ne]

/-- Concrete witness on `Equiv.Perm (Fin 3)` verifying typeclass inferability of
`commutatorCount_eq_card_mul_sum_irrepClass` and `commutatorProb_finite_eq_inv_card_sum_irrepClass`
without explicit `@` arguments. -/
theorem commutatorCount_and_prob_perm_three (g : Equiv.Perm (Fin 3)) :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
    let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    (commutatorCount (Equiv.Perm (Fin 3)) g : ℂ) =
        (Nat.card (Equiv.Perm (Fin 3)) : ℂ) *
          frobeniusCharSum (irrepClassFinset (Equiv.Perm (Fin 3))) g ∧
      (commutatorProb (Equiv.Perm (Fin 3)) g : ℂ) =
        (Nat.card (Equiv.Perm (Fin 3)) : ℂ)⁻¹ *
          frobeniusCharSum (irrepClassFinset (Equiv.Perm (Fin 3))) g := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  have _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
  have _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  exact ⟨commutatorCount_eq_card_mul_sum_irrepClass (Equiv.Perm (Fin 3)) g,
    commutatorProb_finite_eq_inv_card_sum_irrepClass (Equiv.Perm (Fin 3)) g⟩

end ClassFunctionAndFrobeniusTheorem

end Papers.arxiv_2410_12282
