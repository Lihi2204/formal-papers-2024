module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08354.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Henselian.Basic

/-!
# Igusa's Stationary Phase Formula and Regional Igusa Integral Scaling

This module formalizes Igusa's stationary phase formula from Section 2.1 together with the
regional valuation-shell decomposition and scaling identities used in Section 4 of Quy Thuong Lê
and Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani type functions*
(`arXiv:2412.08354`):

1. Existence and finiteness of residue-field liftings `R ⊆ 𝒪[K]`, clopenness and coset
   decomposition of `preimageResidue K Dbar`, continuity and integrability of the Igusa integrand
   for `0 < s.re`, and product-Haar change-of-variables lemmas (translation, diagonal scaling,
   affine shifts, and `Sum`-product Fubini).
2. Igusa's stationary phase formula (`igusa_stationary_phase`) over any nonarchimedean local field
   `K`, proved via univariate Henselian factorization on the smooth locus together with the
   one-dimensional Tate integral.
3. Regional Igusa zeta integral API (`igusaZetaRegion`): measurability, disjoint finite unions,
   equivalence with `igusaZeta` on `nonnegOrthant`, valuation-shell `tsum` decomposition,
   monomial-scaling translation formulas (including separated `prodRegion` / `thomSebastiani`),
   uniformizer-power factoring, and non-vanishing of denominators `1 - q^{-1-s}` and
   `poleFactor K f g a b s` for `0 < s.re`.

## Main declarations

* `Papers.arxiv_2412_08354.exists_isResidueLift`, `IsResidueLift.finite`,
  `IsResidueLift.finite_coe`, `continuous_normalizedAbsoluteValue`
* `Papers.arxiv_2412_08354.continuous_evalInt`, `continuous_igusaIntegrand`,
  `integrableOn_igusaIntegrand_of_re_pos`, `isAddHaarMeasure_localSpaceHaar`,
  `sigmaFinite_localSpaceHaar`
* `Papers.arxiv_2412_08354.integral_image_add_left`, `integral_image_diagMul`,
  `integral_image_affineShift`, `integral_image_powDiagMul`,
  `measurePreserving_sumPiEquivProdPi_localSpaceHaar`, `setIntegral_sumPi_eq_prod`
* `Papers.arxiv_2412_08354.preimageResidue_subset_integerBox`,
  `preimageResidue_univ_eq_integerBox`, `isOpen_preimageResidue`, `isClosed_preimageResidue`,
  `measurableSet_preimageResidue`, `singularLiftSet_finite`, `igusa_stationary_phase`
* `Papers.arxiv_2412_08354.valuationRegion_subset_integerBox`, `measurableSet_valuationRegion`,
  `valuationRegion_prodRegion`, `igusaZetaRegion_empty`, `igusaZetaRegion_union_disjoint`,
  `igusaZetaRegion_biUnion_finset`, `igusaZetaRegion_nonnegOrthant_eq_igusaZeta`,
  `igusaZetaRegion_singleton_nat`, `igusaZetaRegion_eq_tsum`, `summable_igusaZetaRegion_shell`,
  `igusaZetaRegion_translate_nat`, `igusaZetaSet_C_mul_pow`, `igusaZetaRegion_C_mul_pow`,
  `monomialScale_thomSebastiani`, `igusaZetaRegion_prodRegion_translate_nat`,
  `one_sub_q_pow_neg_one_sub_ne_zero`, `poleFactor_ne_zero`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 2.1 (L154--174): residue liftings, coset decomposition, and Igusa's stationary phase
    formula (`igusa_stationary_phase`).
  - Section 4.1 (L446--472, L504--528): valuation regions `E_A`, regional integrals `Z_A(f; s)`,
    shell expansions, diagonal scaling, and pole-factor non-vanishing.
-/

public section

open Filter MeasureTheory Measure Set ValuativeRel
open scoped ENNReal NNReal Pointwise Polynomial

namespace Papers.arxiv_2412_08354

section ExplicitLocalFieldHelpers

/-- Every nonarchimedean local field admits a lifting `R ⊆ 𝒪[K]` of its residue field `𝓀[K]`. -/
theorem exists_isResidueLift (K : Type*) [Field K] [ValuativeRel K] :
    ∃ R : Set 𝒪[K], IsResidueLift K R := by
  classical
  have hsurj : Function.Surjective (IsLocalRing.residue 𝒪[K]) := Ideal.Quotient.mk_surjective
  let lift : 𝓀[K] → 𝒪[K] := Function.surjInv hsurj
  refine ⟨Set.range lift, (isResidueLift_def K _).mpr ⟨fun _ _ ↦ Set.mem_univ _, ?_,
    fun a _ ↦ ⟨lift a, ⟨a, rfl⟩, Function.surjInv_eq hsurj a⟩⟩⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  rw [Function.surjInv_eq hsurj a, Function.surjInv_eq hsurj b] at hab; rw [hab]

/-- The normalized absolute value `K → ℝ` is continuous for the local-field topology. -/
theorem continuous_normalizedAbsoluteValue (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    Continuous (fun x : K ↦ (TauCeti.normalizedAbsoluteValue K x : ℝ)) := by
  have hcont : @Continuous K ℝ (TauCeti.normalizedNormedFieldTopology K) _
      (fun x : K ↦ (TauCeti.normalizedAbsoluteValue K x : ℝ)) := by
    let _ := TauCeti.normalizedNormedField K; exact continuous_norm
  rwa [TauCeti.normalizedNormedField_topology_eq K] at hcont

end ExplicitLocalFieldHelpers

section MeasureAndResidueHelpers

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Any residue-field lifting `R ⊆ 𝒪[K]` in a nonarchimedean local field is finite. -/
theorem IsResidueLift.finite {R : Set 𝒪[K]} (hR : IsResidueLift K R) : R.Finite := by
  rw [isResidueLift_def] at hR; exact Set.Finite.of_finite_image (Set.toFinite _) hR.injOn

/-- Any residue-field lifting `R ⊆ 𝒪[K]` has a `Finite` subtype. -/
theorem IsResidueLift.finite_coe {R : Set 𝒪[K]} (hR : IsResidueLift K R) : Finite R :=
  hR.finite.to_subtype

/-- Evaluation of an `𝒪[K]`-polynomial is continuous on `ι → K`. -/
theorem continuous_evalInt {ι : Type*} (f : MvPolynomial ι 𝒪[K]) :
    Continuous (fun x : ι → K ↦ evalInt f x) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp_rw [evalInt_C]; exact continuous_const
  | add p q hp hq => simp_rw [evalInt_add]; exact hp.add hq
  | mul_X p i hp => simp_rw [evalInt_mul, evalInt_X]; exact hp.mul (continuous_apply i)

/-- For `0 < s.re`, the Igusa integrand `x ↦ |f(x)|_K^s` is continuous on `ι → K`. -/
theorem continuous_igusaIntegrand {ι : Type*} (f : MvPolynomial ι 𝒪[K]) {s : ℂ}
    (hs : 0 < s.re) : Continuous (igusaIntegrand K f s) := by
  rw [show igusaIntegrand K f s = (fun r : ℝ ↦ (r : ℂ) ^ s) ∘
      (fun y : K ↦ (TauCeti.normalizedAbsoluteValue K y : ℝ)) ∘ (evalInt f) from
    funext fun x ↦ by rw [igusaIntegrand_def]; rfl]
  exact (Complex.continuous_ofReal_cpow_const hs).comp
    ((continuous_normalizedAbsoluteValue K).comp (continuous_evalInt f))

/-- For `0 < s.re`, the Igusa integrand is integrable on any subset of `𝒪[K]^ι`. -/
theorem integrableOn_igusaIntegrand_of_re_pos [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re)
    {D : Set (ι → K)} (hD : D ⊆ TauCeti.integerBox K ι) :
    IntegrableOn (igusaIntegrand K f s) D (localSpaceHaar K ι) :=
  (show IntegrableOn (igusaIntegrand K f s) (TauCeti.integerBox K ι) (localSpaceHaar K ι) by
    rw [localSpaceHaar_def]
    exact (continuous_igusaIntegrand f hs).continuousOn.integrableOn_compact
      TauCeti.isCompact_integerBox).mono_set hD

/-- `localSpaceHaar K ι` is an additive Haar measure on `ι → K`. -/
theorem isAddHaarMeasure_localSpaceHaar [MeasurableSpace K] [BorelSpace K]
    (ι : Type*) [Fintype ι] : (localSpaceHaar K ι).IsAddHaarMeasure := by
  rw [localSpaceHaar_def]; infer_instance

/-- `localSpaceHaar K ι` is `SigmaFinite`. -/
theorem sigmaFinite_localSpaceHaar [MeasurableSpace K] [BorelSpace K]
    (ι : Type*) [Fintype ι] : SigmaFinite (localSpaceHaar K ι) := by
  rw [localSpaceHaar_def]; infer_instance

/-- Left translation invariance of set integrals for `localSpaceHaar K ι`. -/
theorem integral_image_add_left [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] (c : ι → K) (S : Set (ι → K)) (F : (ι → K) → ℂ) :
    ∫ x in (fun y ↦ c + y) '' S, F x ∂(localSpaceHaar K ι) =
      ∫ y in S, F (c + y) ∂(localSpaceHaar K ι) := by
  have hhaar : (localSpaceHaar K ι).IsAddHaarMeasure := isAddHaarMeasure_localSpaceHaar ι
  exact (measurePreserving_add_left (localSpaceHaar K ι) c).setIntegral_image_emb
    (Homeomorph.addLeft c).measurableEmbedding F S

/-- Diagonal scaling formula for set integrals with respect to `localSpaceHaar K ι`. -/
theorem integral_image_diagMul [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {a : ι → K} (ha : ∀ i, a i ≠ 0)
    (S : Set (ι → K)) (F : (ι → K) → ℂ) :
    ∫ x in (fun y i ↦ a i * y i) '' S, F x ∂(localSpaceHaar K ι) =
      (∏ i : ι, (TauCeti.normalizedAbsoluteValue K (a i) : ℂ)) *
        ∫ y in S, F (fun i ↦ a i * y i) ∂(localSpaceHaar K ι) := by
  let e : (ι → K) ≃ᵐ (ι → K) :=
    MeasurableEquiv.piCongrRight fun i ↦ MeasurableEquiv.mulLeft₀ (a i) (ha i)
  let c : ℝ≥0∞ := ∏ i : ι, (TauCeti.normalizedAbsoluteValue K (a i) : ℝ≥0∞)
  have hfactor : ∀ i : ι, Measure.map (fun x : K ↦ (a i)⁻¹ * x) (TauCeti.localAddHaar K) =
        (TauCeti.normalizedAbsoluteValue K (a i) : ℝ≥0) • TauCeti.localAddHaar K := fun i ↦ by
    ext T hT
    rw [Measure.map_apply (measurable_const_mul (a i)⁻¹) hT, smul_apply, ENNReal.smul_def,
      smul_eq_mul, show (fun x : K ↦ (a i)⁻¹ * x) ⁻¹' T = (a i) • T from
        Set.ext fun x ↦ by simp [Set.mem_smul_set_iff_inv_smul_mem₀ (ha i)],
      TauCeti.addHaar_smul_of_isNonarchimedeanLocalField]; rfl
  have hsf : ∀ i : ι, SigmaFinite
      (Measure.map (fun x : K ↦ (a i)⁻¹ * x) (TauCeti.localAddHaar K)) := fun i ↦ by
    rw [hfactor i]; infer_instance
  have hinv_map : Measure.map e.symm (localSpaceHaar K ι) = c • localSpaceHaar K ι := by
    rw [localSpaceHaar_def, show (e.symm : (ι → K) → (ι → K)) = fun x i ↦ (a i)⁻¹ * x i from rfl,
      Measure.pi_map_pi (μ := fun _ : ι ↦ TauCeti.localAddHaar K) (f := fun i x ↦ (a i)⁻¹ * x)
        (fun i ↦ (measurable_const_mul (a i)⁻¹).aemeasurable)]
    refine Measure.pi_eq (μ := fun i : ι ↦
      Measure.map (fun x : K ↦ (a i)⁻¹ * x) (TauCeti.localAddHaar K)) fun s _ ↦ ?_
    simp_rw [smul_apply, smul_eq_mul, Measure.pi_pi, hfactor, smul_apply, ENNReal.smul_def,
      smul_eq_mul, Finset.prod_mul_distrib]; rfl
  have hmap : Measure.map e (c • localSpaceHaar K ι) = localSpaceHaar K ι := by
    rw [← hinv_map, Measure.map_map e.measurable e.symm.measurable]; simp
  have hset := (⟨e.measurable, hmap⟩ :
      MeasurePreserving e (c • localSpaceHaar K ι) (localSpaceHaar K ι)).setIntegral_image_emb
    e.measurableEmbedding F S
  rw [show e '' S = (fun y i ↦ a i * y i) '' S from rfl] at hset
  rw [hset, Measure.restrict_smul, integral_smul_measure, Complex.real_smul,
    show (c.toReal : ℂ) = ∏ i : ι, (TauCeti.normalizedAbsoluteValue K (a i) : ℂ) by
      have h1 : c.toReal = ∏ i : ι, (TauCeti.normalizedAbsoluteValue K (a i) : ℝ) := by
        rw [ENNReal.toReal_prod]
        exact Finset.prod_congr rfl fun i _ ↦ ENNReal.coe_toReal _
      rw [h1]; push_cast; rfl]
  rfl

/-- Affine shift `y ↦ c + π • y` change of variables for `localSpaceHaar K ι`. -/
theorem integral_image_affineShift [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (c : ι → K) (S : Set (ι → K)) (F : (ι → K) → ℂ) :
    ∫ x in (fun y ↦ c + (π : K) • y) '' S, F x ∂(localSpaceHaar K ι) =
      (Nat.card 𝓀[K] : ℂ) ^ (-(Fintype.card ι : ℂ)) *
        ∫ y in S, F (c + (π : K) • y) ∂(localSpaceHaar K ι) := by
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  have himg : (fun y ↦ c + (π : K) • y) '' S =
      (fun z ↦ c + z) '' ((fun y i ↦ (π : K) * y i) '' S) :=
    Set.ext fun x ↦ ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨(π : K) • y, ⟨y, hy, rfl⟩, rfl⟩,
      by rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩⟩
  rw [himg, integral_image_add_left, integral_image_diagMul (fun _ ↦ hπ0)]
  simp only [TauCeti.normalizedAbsoluteValue_irreducible hπ, Finset.prod_const, Finset.card_univ,
    Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rw [inv_pow]; rfl

/-- Monomial diagonal scaling `y ↦ (π^{e i} * y i)` change of variables for `localSpaceHaar`. -/
theorem integral_image_powDiagMul [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (e : ι → ℕ) (S : Set (ι → K)) (F : (ι → K) → ℂ) :
    ∫ x in (fun y i ↦ (π : K) ^ (e i) * y i) '' S, F x ∂(localSpaceHaar K ι) =
      (Nat.card 𝓀[K] : ℂ) ^ (-(∑ i : ι, (e i : ℂ))) *
        ∫ y in S, F (fun i ↦ (π : K) ^ (e i) * y i) ∂(localSpaceHaar K ι) := by
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  rw [integral_image_diagMul (fun i ↦ pow_ne_zero (e i) hπ0)]
  have hterm : ∀ i : ι, (TauCeti.normalizedAbsoluteValue K ((π : K) ^ (e i)) : ℂ) =
      ((Nat.card 𝓀[K] : ℂ) ^ (e i))⁻¹ := fun i ↦ by
    rw [map_pow, TauCeti.normalizedAbsoluteValue_irreducible hπ]; push_cast; rw [inv_pow]
  simp_rw [hterm]
  rw [Finset.prod_inv_distrib, Complex.cpow_neg,
    show (∑ i : ι, (e i : ℂ)) = ((∑ i : ι, e i : ℕ) : ℂ) by push_cast; rfl,
    Complex.cpow_natCast, Finset.prod_pow_eq_pow_sum]

/-- `localSpaceHaar K (ι ⊕ κ)` pushes forward to the product of `localSpaceHaar K ι` and
`localSpaceHaar K κ` under `MeasurableEquiv.sumPiEquivProdPi`. -/
theorem measurePreserving_sumPiEquivProdPi_localSpaceHaar [MeasurableSpace K] [BorelSpace K]
    (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ K))
      (localSpaceHaar K (ι ⊕ κ)) ((localSpaceHaar K ι).prod (localSpaceHaar K κ)) := by
  rw [localSpaceHaar_def, localSpaceHaar_def, localSpaceHaar_def]
  exact MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ TauCeti.localAddHaar K)

/-- Fubini factorization for set integrals over a separated product region in `(ι ⊕ κ) → K`. -/
theorem setIntegral_sumPi_eq_prod [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Set (ι → K)) (T : Set (κ → K)) (F : ((ι ⊕ κ) → K) → ℂ)
    (hF : IntegrableOn (fun p : (ι → K) × (κ → K) ↦ F (Sum.elim p.1 p.2))
      (S ×ˢ T) ((localSpaceHaar K ι).prod (localSpaceHaar K κ))) :
    ∫ z in (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ K)) ⁻¹' (S ×ˢ T),
        F z ∂(localSpaceHaar K (ι ⊕ κ)) =
      ∫ x in S, ∫ y in T, F (Sum.elim x y) ∂(localSpaceHaar K κ) ∂(localSpaceHaar K ι) := by
  have hsf₁ : SigmaFinite (localSpaceHaar K ι) := sigmaFinite_localSpaceHaar ι
  have hsf₂ : SigmaFinite (localSpaceHaar K κ) := sigmaFinite_localSpaceHaar κ
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ K)
  have h := (measurePreserving_sumPiEquivProdPi_localSpaceHaar (K := K) ι κ)
    |>.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : (ι → K) × (κ → K) ↦ F (Sum.elim p.1 p.2)) (S ×ˢ T)
  rw [show ∫ z in e ⁻¹' (S ×ˢ T), F z ∂(localSpaceHaar K (ι ⊕ κ)) =
      ∫ p in S ×ˢ T, F (Sum.elim p.1 p.2) ∂((localSpaceHaar K ι).prod (localSpaceHaar K κ)) by
    rw [← h]; congr 1; ext z; congr 1; ext s; cases s <;> rfl,
    MeasureTheory.setIntegral_prod _ hF]

end MeasureAndResidueHelpers

/-! ### Residue Coset Decomposition and Igusa's Stationary Phase Formula -/

section StationaryPhaseFormula

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every residue preimage `preimageResidue K Dbar` is contained in `𝒪[K]^ι`. -/
theorem preimageResidue_subset_integerBox {ι : Type*} (Dbar : Set (ι → 𝓀[K])) :
    preimageResidue K Dbar ⊆ TauCeti.integerBox K ι := fun _ hx ↦ by
  rw [mem_preimageResidue_iff] at hx
  rcases hx with ⟨y, rfl, _⟩; exact TauCeti.mem_integerBox.mpr fun i ↦ (y i).2

/-- The residue preimage of `Set.univ` is all of `𝒪[K]^ι`. -/
theorem preimageResidue_univ_eq_integerBox {ι : Type*} :
    preimageResidue K (Set.univ : Set (ι → 𝓀[K])) = TauCeti.integerBox K ι :=
  Set.ext fun x ↦ ⟨fun h ↦ preimageResidue_subset_integerBox Set.univ h, fun hx ↦
    (mem_preimageResidue_iff).mpr ⟨fun i ↦ ⟨x i, TauCeti.mem_integerBox.mp hx i⟩, rfl, trivial⟩⟩

private def liftPreimage {ι : Type*} (R : Set 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) : Set (ι → 𝒪[K]) :=
  {P | (∀ i, P i ∈ R) ∧ (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) ∈ Dbar}

private lemma liftPreimage_finite {ι : Type*} [Finite ι] {R : Set 𝒪[K]}
    (hR : IsResidueLift K R) (Dbar : Set (ι → 𝓀[K])) : (liftPreimage R Dbar).Finite :=
  (Set.Finite.pi fun _ ↦ hR.finite).subset fun _ hP i _ ↦ hP.1 i

/-- The set `singularLiftSet R f Dbar` of singular residue lifts is finite. -/
theorem singularLiftSet_finite {ι : Type*} [Finite ι] {R : Set 𝒪[K]}
    (hR : IsResidueLift K R) (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) :
    (singularLiftSet R f Dbar).Finite :=
  (liftPreimage_finite hR Dbar).subset fun _ hP ↦ by
    rw [mem_singularLiftSet_iff] at hP; exact ⟨hP.1, hP.2.1⟩

private lemma bijOn_residue_liftPreimage {ι : Type*} {R : Set 𝒪[K]}
    (hR : IsResidueLift K R) (Dbar : Set (ι → 𝓀[K])) :
    Set.BijOn (fun P : ι → 𝒪[K] ↦ fun i ↦ IsLocalRing.residue 𝒪[K] (P i))
      (liftPreimage R Dbar) Dbar := by
  rw [isResidueLift_def] at hR
  refine ⟨fun _ hP ↦ hP.2, fun P₁ hP₁ P₂ hP₂ heq ↦ funext fun i ↦
      hR.injOn (hP₁.1 i) (hP₂.1 i) (congr_fun heq i), fun Pbar hPbar ↦ ?_⟩
  choose P hPR hPres using fun i ↦ hR.surjOn (Set.mem_univ (Pbar i))
  exact ⟨P, ⟨hPR, (funext hPres).symm ▸ hPbar⟩, funext hPres⟩

private lemma coset_eq_residue_fiber {ι : Type*} {π : 𝒪[K]} (hπ : Irreducible π)
    (P : ι → 𝒪[K]) :
    (fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι =
      {x : ι → K | ∃ y : ι → 𝒪[K], (fun i ↦ (y i : K)) = x ∧
        (fun i ↦ IsLocalRing.residue 𝒪[K] (y i)) =
          fun i ↦ IsLocalRing.residue 𝒪[K] (P i)} := by
  have hπres : IsLocalRing.residue 𝒪[K] π = 0 :=
    (Irreducible.residue_eq_zero_iff_dvd hπ π).mpr dvd_rfl
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i ↦ P i + π * ⟨y i, TauCeti.mem_integerBox.mp hy i⟩, rfl,
      funext fun i ↦ by simp [map_add, map_mul, hπres]⟩
  · rintro ⟨y, rfl, hres⟩
    have hdvd : ∀ i, ∃ w : 𝒪[K], y i - P i = π * w := fun i ↦
      (Irreducible.residue_eq_zero_iff_dvd hπ _).mp (by rw [map_sub, congr_fun hres i, sub_self])
    choose w hw using hdvd
    refine ⟨fun i ↦ (w i : K), TauCeti.mem_integerBox.mpr fun i ↦ (w i).2, funext fun i ↦ ?_⟩
    exact (show (y i : K) = (P i : K) + (π : K) * (w i : K) from
      by exact_mod_cast eq_add_of_sub_eq' (hw i)).symm

private lemma preimageResidue_eq_biUnion_cosets {ι : Type*} [Finite ι]
    {π : 𝒪[K]} (hπ : Irreducible π) {R : Set 𝒪[K]} (hR : IsResidueLift K R)
    (Dbar : Set (ι → 𝓀[K])) :
    preimageResidue K Dbar = ⋃ P ∈ (liftPreimage_finite hR Dbar).toFinset,
      (fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι := by
  have hbij := bijOn_residue_liftPreimage hR Dbar
  ext x; simp only [mem_preimageResidue_iff, Set.mem_iUnion, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨y, rfl, hy⟩; obtain ⟨P, hP, hPres⟩ := hbij.surjOn hy
    exact ⟨P, hP, (coset_eq_residue_fiber hπ P).symm ▸ ⟨y, rfl, hPres.symm⟩⟩
  · rintro ⟨P, hP, hx⟩; rw [coset_eq_residue_fiber hπ P] at hx
    rcases hx with ⟨y, rfl, hres⟩; exact ⟨y, rfl, hres ▸ hP.2⟩

private lemma pairwiseDisjoint_cosets {ι : Type*} {π : 𝒪[K]} (hπ : Irreducible π)
    {R : Set 𝒪[K]} (hR : IsResidueLift K R) (Dbar : Set (ι → 𝓀[K])) :
    (liftPreimage R Dbar).Pairwise (Function.onFun Disjoint fun P : ι → 𝒪[K] ↦
      (fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι) := by
  have hbij := bijOn_residue_liftPreimage hR Dbar
  intro P₁ hP₁ P₂ hP₂ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂
  rw [coset_eq_residue_fiber hπ P₁] at hx₁; rw [coset_eq_residue_fiber hπ P₂] at hx₂
  rcases hx₁ with ⟨y₁, rfl, hy₁⟩; rcases hx₂ with ⟨y₂, heq, hy₂⟩
  have hy : y₁ = y₂ := funext fun i ↦ Subtype.ext (congr_fun heq i).symm
  subst hy; exact hne (hbij.injOn hP₁ hP₂ (hy₁.symm.trans hy₂))

private def affineCosetHomeomorph {ι : Type*} {π : 𝒪[K]} (hπ : Irreducible π) (P : ι → 𝒪[K]) :
    (ι → K) ≃ₜ (ι → K) :=
  (Homeomorph.piCongrRight fun _ : ι ↦
    Homeomorph.mulLeft₀ (π : K) (fun h ↦ hπ.ne_zero (Subtype.ext h))).trans
    (Homeomorph.addLeft (fun i ↦ (P i : K)))

private lemma isOpen_coset {ι : Type*} [Finite ι] {π : 𝒪[K]} (hπ : Irreducible π) (P : ι → 𝒪[K]) :
    IsOpen ((fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι) :=
  (affineCosetHomeomorph hπ P).isOpen_image.mpr TauCeti.isOpen_integerBox

private lemma isClosed_coset {ι : Type*} {π : 𝒪[K]} (hπ : Irreducible π)
    (P : ι → 𝒪[K]) :
    IsClosed ((fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι) :=
  (TauCeti.isCompact_integerBox.image (affineCosetHomeomorph hπ P).continuous).isClosed

/-- Every residue preimage `preimageResidue K Dbar` is open in `ι → K`. -/
theorem isOpen_preimageResidue {ι : Type*} [Finite ι] (Dbar : Set (ι → 𝓀[K])) :
    IsOpen (preimageResidue K Dbar) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨R, hR⟩ := exists_isResidueLift K
  rw [preimageResidue_eq_biUnion_cosets hπ hR Dbar]
  exact isOpen_biUnion fun P _ ↦ isOpen_coset hπ P

/-- Every residue preimage `preimageResidue K Dbar` is closed in `ι → K`. -/
theorem isClosed_preimageResidue {ι : Type*} [Finite ι] (Dbar : Set (ι → 𝓀[K])) :
    IsClosed (preimageResidue K Dbar) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨R, hR⟩ := exists_isResidueLift K
  rw [preimageResidue_eq_biUnion_cosets hπ hR Dbar]
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun P _ ↦ isClosed_coset hπ P

/-- Every residue preimage `preimageResidue K Dbar` is Borel measurable in `ι → K`. -/
theorem measurableSet_preimageResidue [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Finite ι] (Dbar : Set (ι → 𝓀[K])) : MeasurableSet (preimageResidue K Dbar) :=
  (isOpen_preimageResidue Dbar).measurableSet

private lemma residue_aeval_eq_aeval_reducePoly {ι : Type*} (f : MvPolynomial ι 𝒪[K])
    (x : ι → 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] (MvPolynomial.aeval x f) =
      MvPolynomial.aeval (fun i ↦ IsLocalRing.residue 𝒪[K] (x i)) (reducePoly f) := by
  rw [reducePoly_def]
  change IsLocalRing.residue 𝒪[K] (MvPolynomial.eval x f) = MvPolynomial.eval
    (fun i ↦ IsLocalRing.residue 𝒪[K] (x i)) (MvPolynomial.map (IsLocalRing.residue 𝒪[K]) f)
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.hom_eval₂ f (RingHom.id 𝒪[K]) (IsLocalRing.residue 𝒪[K]) x

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma pderiv_reducePoly {ι : Type*} (i : ι) (f : MvPolynomial ι 𝒪[K]) :
    MvPolynomial.pderiv i (reducePoly f) = reducePoly (MvPolynomial.pderiv i f) := by
  rw [reducePoly_def, reducePoly_def, MvPolynomial.pderiv_map]

private lemma cpow_inv_residueCard_pow (c : ℕ) (s : ℂ) :
    (((Nat.card 𝓀[K] : ℝ)⁻¹ ^ c : ℝ) : ℂ) ^ s = (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * s) := by
  have hq : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hpos : (0 : ℝ) < (Nat.card 𝓀[K] : ℝ)⁻¹ ^ c := by positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_log hpos.le,
    show ((Nat.card 𝓀[K] : ℝ)⁻¹ ^ c : ℝ) = (Nat.card 𝓀[K] : ℝ) ^ (-(c : ℝ)) by
      rw [Real.rpow_neg hq.le, Real.rpow_natCast, inv_pow],
    Real.log_rpow hq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.ofReal_log hq.le]
  congr 1; rw [Complex.ofReal_natCast]; ring

private lemma integral_coset_nonvanishing [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (P : ι → 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (s : ℂ)
    (hP : MvPolynomial.aeval (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) (reducePoly f) ≠ 0) :
    ∫ x in (fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι,
        igusaIntegrand K f s x ∂(localSpaceHaar K ι) =
      (Nat.card 𝓀[K] : ℂ) ^ (-(Fintype.card ι : ℂ)) := by
  have hπres : IsLocalRing.residue 𝒪[K] π = 0 :=
    (Irreducible.residue_eq_zero_iff_dvd hπ π).mpr dvd_rfl
  rw [integral_image_affineShift hπ]
  have hconst : ∀ y ∈ TauCeti.integerBox K ι,
      igusaIntegrand K f s ((fun i ↦ (P i : K)) + (π : K) • y) = 1 := fun y hy ↦ by
    let z : ι → 𝒪[K] := fun i ↦ P i + π * ⟨y i, TauCeti.mem_integerBox.mp hy i⟩
    have hunit : IsUnit (MvPolynomial.aeval z f) := by
      rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem; apply hP
      rw [← show (fun i ↦ IsLocalRing.residue 𝒪[K] (z i)) = fun i ↦ IsLocalRing.residue 𝒪[K] (P i)
          from funext fun i ↦ by simp [z, map_add, map_mul, hπres],
        ← residue_aeval_eq_aeval_reducePoly]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    obtain ⟨u, hu⟩ := hunit
    rw [igusaIntegrand_def, show ((fun i ↦ (P i : K)) + (π : K) • y) = fun i ↦ (z i : K) from rfl,
      evalInt_coe, ← hu, TauCeti.normalizedAbsoluteValue_coe_unit u]; simp
  rw [setIntegral_congr_fun TauCeti.isOpen_integerBox.measurableSet hconst, setIntegral_const,
    Measure.real, localSpaceHaar_integerBox, ENNReal.toReal_one, one_smul, mul_one]

private lemma mvPolynomial_taylor_linear {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (π : R) (P : ι → R) (L : ι → Polynomial R) (f : MvPolynomial ι R) :
    ∃ rem : Polynomial R,
      MvPolynomial.aeval (fun j ↦ Polynomial.C (P j) + Polynomial.C π * L j) f =
        Polynomial.C (MvPolynomial.aeval P f) + Polynomial.C π *
            (∑ j : ι, Polynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv j f)) * L j) +
          Polynomial.C (π ^ 2) * rem := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    rcases hp with ⟨rp, hrp⟩; rcases hq with ⟨rq, hrq⟩; refine ⟨rp + rq, ?_⟩
    simp only [map_add, hrp, hrq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p k hp =>
    rcases hp with ⟨rp, hrp⟩
    let Dp := ∑ j : ι, Polynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv j p)) * L j
    refine ⟨Dp * L k + rp * (Polynomial.C (P k) + Polynomial.C π * L k), ?_⟩
    have hsum : ∑ j : ι, Polynomial.C (MvPolynomial.aeval P
          (MvPolynomial.pderiv j (p * MvPolynomial.X k))) * L j =
        Polynomial.C (P k) * Dp + Polynomial.C (MvPolynomial.aeval P p) * L k := by
      have hterm : ∀ j : ι, Polynomial.C (MvPolynomial.aeval P
            (MvPolynomial.pderiv j (p * MvPolynomial.X k))) * L j =
          Polynomial.C (P k) *
              (Polynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv j p)) * L j) +
            if j = k then Polynomial.C (MvPolynomial.aeval P p) * L k else 0 := fun j ↦ by
        rw [MvPolynomial.pderiv_mul]
        by_cases hjk : j = k
        · subst hjk; simp; ring
        · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hjk), hjk]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ k)]; rfl
    rw [map_mul, MvPolynomial.aeval_X, hrp, map_mul, MvPolynomial.aeval_X, hsum, map_pow]
    change (_ + _ + _) * (_ + _ * L k) = _
    rw [map_mul]; ring

private lemma exists_hensel_factor_smooth {ι : Type*} [Finite ι] [DecidableEq ι]
    {π : 𝒪[K]} (hπ : Irreducible π) (P : ι → 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (i₀ : ι)
    (hf0 : MvPolynomial.aeval (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) (reducePoly f) = 0)
    (hdf : MvPolynomial.aeval (fun i ↦ IsLocalRing.residue 𝒪[K] (P i))
      (MvPolynomial.pderiv i₀ (reducePoly f)) ≠ 0)
    (y' : {j // j ≠ i₀} → 𝒪[K]) :
    ∃ (t₀ : 𝒪[K]) (Q : Polynomial 𝒪[K]),
      (∀ t : 𝒪[K], MvPolynomial.aeval ((Equiv.piSplitAt i₀ (fun _ ↦ 𝒪[K])).symm (t, y'))
          (affineShift π P f) = π * (t - t₀) * Q.eval t) ∧ (∀ t : 𝒪[K], IsUnit (Q.eval t)) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hπres : IsLocalRing.residue 𝒪[K] π = 0 :=
    (Irreducible.residue_eq_zero_iff_dvd hπ π).mpr dvd_rfl
  let L : ι → Polynomial 𝒪[K] :=
    fun j ↦ if h : j = i₀ then Polynomial.X else Polynomial.C (y' ⟨j, h⟩)
  have hLeval : ∀ (t : 𝒪[K]) (j : ι),
      (L j).eval t = (Equiv.piSplitAt i₀ (fun _ ↦ 𝒪[K])).symm (t, y') j := fun t j ↦ by
    by_cases h : j = i₀
    · subst h; simp [L, Equiv.piSplitAt_symm_apply]
    · simp [L, Equiv.piSplitAt_symm_apply, h]
  let H : Polynomial 𝒪[K] :=
    MvPolynomial.aeval (fun j ↦ Polynomial.C (P j) + Polynomial.C π * L j) f
  have hHeval : ∀ t : 𝒪[K], H.eval t = MvPolynomial.aeval
      ((Equiv.piSplitAt i₀ (fun _ ↦ 𝒪[K])).symm (t, y')) (affineShift π P f) := fun t ↦ by
    rw [aeval_affineShift]
    have hhom : ∀ g : MvPolynomial ι 𝒪[K],
        (MvPolynomial.aeval (fun j ↦ Polynomial.C (P j) + Polynomial.C π * L j) g).eval t =
          MvPolynomial.aeval (P + π • (Equiv.piSplitAt i₀ (fun _ ↦ 𝒪[K])).symm (t, y')) g := by
      intro g; induction g using MvPolynomial.induction_on with
      | C _ => simp | add _ _ hp hq => simp [hp, hq]
      | mul_X _ j hp => simp [hp, hLeval t j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact hhom f
  obtain ⟨c₀, hc₀⟩ := (Irreducible.residue_eq_zero_iff_dvd hπ _).mp
    ((residue_aeval_eq_aeval_reducePoly f P).symm ▸ hf0)
  obtain ⟨rem, hrem⟩ := mvPolynomial_taylor_linear π P L f
  let G : Polynomial 𝒪[K] := Polynomial.C c₀ +
    (∑ j : ι, Polynomial.C (MvPolynomial.aeval P (MvPolynomial.pderiv j f)) * L j) +
    Polynomial.C π * rem
  have hHG : H = Polynomial.C π * G := by
    change MvPolynomial.aeval (fun j ↦ Polynomial.C (P j) + Polynomial.C π * L j) f = _
    rw [hrem, hc₀, map_mul, map_pow]; simp only [G]; ring
  let b : 𝓀[K] := IsLocalRing.residue 𝒪[K] (MvPolynomial.aeval P (MvPolynomial.pderiv i₀ f))
  have hb0 : b ≠ 0 := by
    change IsLocalRing.residue 𝒪[K] (MvPolynomial.aeval P (MvPolynomial.pderiv i₀ f)) ≠ 0
    rwa [residue_aeval_eq_aeval_reducePoly, ← pderiv_reducePoly]
  let a : 𝓀[K] := IsLocalRing.residue 𝒪[K]
    (c₀ + ∑ j : {j // j ≠ i₀}, MvPolynomial.aeval P (MvPolynomial.pderiv j.1 f) * y' j)
  have hGmap : G.map (IsLocalRing.residue 𝒪[K]) =
      Polynomial.C a + Polynomial.C b * Polynomial.X := by
    simp only [G, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
      hπres, map_zero, zero_mul, add_zero]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀,
      show (L i₀).map (IsLocalRing.residue 𝒪[K]) = Polynomial.X by simp [L]]
    have hLne : ∀ j : {j // j ≠ i₀}, (L j.1).map (IsLocalRing.residue 𝒪[K]) =
        Polynomial.C (IsLocalRing.residue 𝒪[K] (y' j)) := fun j ↦ by simp [L, j.2]
    simp_rw [hLne, ← Polynomial.C_mul, ← _root_.map_sum Polynomial.C]
    simp only [a, b, map_add, _root_.map_sum, map_mul]; ring
  obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (-a * b⁻¹ : 𝓀[K])
  have hGa₀ : G.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval_map_apply, hGmap]
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      show IsLocalRing.residue 𝒪[K] a₀ = -a * b⁻¹ from ha₀]
    rw [mul_left_comm, mul_inv_cancel₀ hb0, mul_one, add_neg_cancel]
  have hGda₀ :
      IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K]) (G.derivative.eval a₀)) := by
    change IsUnit (IsLocalRing.residue 𝒪[K] (G.derivative.eval a₀))
    rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, hGmap]; simp [hb0]
  obtain ⟨t₀, ht₀, _⟩ := Polynomial.exists_isRoot_sub_mem (J := IsLocalRing.maximalIdeal 𝒪[K])
    G hGa₀ hGda₀
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr ht₀
  have hQmap : Q.map (IsLocalRing.residue 𝒪[K]) = Polynomial.C b := by
    let q := Q.map (IsLocalRing.residue 𝒪[K]); let r := IsLocalRing.residue 𝒪[K] t₀
    have hmul :
        (Polynomial.X - Polynomial.C r) * q = Polynomial.C a + Polynomial.C b * Polynomial.X := by
      have h := congr_arg (Polynomial.map (IsLocalRing.residue 𝒪[K])) hQ
      rw [hGmap, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h
      exact h.symm
    have hq_ne : q ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      have hc1 := congr_arg (fun p : Polynomial 𝓀[K] ↦ p.coeff 1) hmul.symm
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_zero] at hc1; exact hb0 (by simpa using hc1)
    have hdeg_lin : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le b Polynomial.X).trans Polynomial.natDegree_X_le))
    have hdeg_mul : ((Polynomial.X - Polynomial.C r) * q).natDegree = 1 + q.natDegree := by
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne,
        Polynomial.natDegree_X_sub_C]
    have hqC : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by rw [hmul] at hdeg_mul; omega)
    change q = Polynomial.C b; rw [hqC] at hmul ⊢
    have hc1 := congr_arg (fun p : Polynomial 𝓀[K] ↦ p.coeff 1) hmul
    simp only [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_X_one,
      Polynomial.coeff_C_succ, sub_zero, one_mul, Polynomial.coeff_add, zero_add,
      Polynomial.coeff_C_mul_X] at hc1
    rw [show q.coeff 0 = b by simpa using hc1]
  refine ⟨t₀, Q, fun t ↦ by rw [← hHeval t, hHG, hQ]; simp [mul_assoc], fun t ↦ ?_⟩
  rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
  have h0 : IsLocalRing.residue 𝒪[K] (Q.eval t) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
  rw [← Polynomial.eval_map_apply, hQmap, Polynomial.eval_C] at h0; exact hb0 h0

private def measurableEquivPiSplitAt [MeasurableSpace K] {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    (ι → K) ≃ᵐ K × ({j // j ≠ i₀} → K) where
  toEquiv := Equiv.piSplitAt i₀ (fun _ ↦ K)
  measurable_toFun :=
    (measurable_pi_apply i₀).prodMk (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := Measurable.of_eval fun j ↦ by
    by_cases h : j = i₀
    · subst h; simpa [Equiv.piSplitAt_symm_apply] using measurable_fst
    · have h' : Measurable (fun p : K × ({k // k ≠ i₀} → K) ↦ p.2 ⟨j, h⟩) :=
        (measurable_pi_apply (⟨j, h⟩ : {k // k ≠ i₀})).comp measurable_snd
      simpa [Equiv.piSplitAt_symm_apply, h] using h'

private lemma integral_1d_sub_cpow [MeasurableSpace K] [BorelSpace K]
    (t₀ : 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in (𝒪[K] : Set K),
        ((TauCeti.normalizedAbsoluteValue K (t - (t₀ : K)) : ℝ) : ℂ) ^ s ∂(TauCeti.localAddHaar K) =
      (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) / (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := by
  have himg : ((t₀ : K) + ·) '' (𝒪[K] : Set K) = (𝒪[K] : Set K) := Set.ext fun x ↦
    ⟨by rintro ⟨u, hu, rfl⟩; exact add_mem t₀.2 hu,
      fun hx ↦ ⟨x - (t₀ : K), sub_mem hx t₀.2, add_sub_cancel _ _⟩⟩
  have h := (measurePreserving_add_left (TauCeti.localAddHaar K) (t₀ : K)).setIntegral_image_emb
    (Homeomorph.addLeft (t₀ : K)).measurableEmbedding
    (fun t : K ↦ ((TauCeti.normalizedAbsoluteValue K (t - (t₀ : K)) : ℝ) : ℂ) ^ s) (𝒪[K] : Set K)
  rw [himg] at h
  have hae : ((𝒪[K] : Set K) : Set K) =ᵐ[TauCeti.localAddHaar K] ((𝒪[K] : Set K) \ {0}) := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (fun x hx ↦ by by_contra hne; exact hx.2 ⟨hx.1, hne⟩)
      (TauCeti.addHaar_singleton_eq_zero_of_isNonarchimedeanLocalField (TauCeti.localAddHaar K) 0),
      by simp⟩
  rw [show ∫ t in (𝒪[K] : Set K),
      ((TauCeti.normalizedAbsoluteValue K (t - (t₀ : K)) : ℝ) : ℂ) ^ s ∂(TauCeti.localAddHaar K) =
      ∫ u in (𝒪[K] : Set K), ((TauCeti.normalizedAbsoluteValue K u : ℝ) : ℂ) ^
        ((s + 1) - 1) ∂(TauCeti.localAddHaar K) by simpa [add_sub_cancel_left] using h,
    MeasureTheory.setIntegral_congr_set hae,
    TauCeti.setIntegral_cpow_sub_one_normalizedAbsoluteValue (K := K) (by simp; linarith),
    TauCeti.localEulerFactor_def, div_eq_mul_inv]
  congr 2; ring

private lemma integral_coset_smooth [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (P : ι → 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re)
    (hP : IsSmoothPoint (reducePoly f) (fun i ↦ IsLocalRing.residue 𝒪[K] (P i))) :
    ∫ x in (fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι,
        igusaIntegrand K f s x ∂(localSpaceHaar K ι) =
      (Nat.card 𝓀[K] : ℂ) ^ (-(Fintype.card ι : ℂ)) *
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
          (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) := by
  classical
  rw [isSmoothPoint_def] at hP
  have hcrit : ¬ IsCriticalPoint (reducePoly f) (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) := hP.2
  rw [isCriticalPoint_def] at hcrit; push Not at hcrit; obtain ⟨i₀, hdf⟩ := hcrit
  rw [integral_image_affineShift hπ]; congr 1
  rw [show (fun y : ι → K ↦ igusaIntegrand K f s ((fun i ↦ (P i : K)) + (π : K) • y)) =
      igusaIntegrand K (affineShift π P f) s from
    funext fun y ↦ by rw [igusaIntegrand_def, igusaIntegrand_def, evalInt_affineShift]; rfl]
  let e := measurableEquivPiSplitAt (K := K) i₀
  have hmp : MeasurePreserving e (localSpaceHaar K ι)
      ((TauCeti.localAddHaar K).prod (localSpaceHaar K {j // j ≠ i₀})) := by
    rw [localSpaceHaar_def, localSpaceHaar_def]
    exact TauCeti.measurePreserving_piSplitAt (fun _ : ι ↦ TauCeti.localAddHaar K) i₀
  have hpre : e ⁻¹' ((𝒪[K] : Set K) ×ˢ TauCeti.integerBox K {j // j ≠ i₀}) =
      TauCeti.integerBox K ι := Set.ext fun y ↦ by
    simp only [Set.mem_preimage, Set.mem_prod, TauCeti.mem_integerBox]
    exact ⟨fun ⟨h0, hr⟩ j ↦ if hj : j = i₀ then hj ▸ h0 else hr ⟨j, hj⟩,
      fun hy ↦ ⟨hy i₀, fun j ↦ hy j.1⟩⟩
  have hint_prod : IntegrableOn (fun p ↦ igusaIntegrand K (affineShift π P f) s (e.symm p))
      ((𝒪[K] : Set K) ×ˢ TauCeti.integerBox K {j // j ≠ i₀})
      ((TauCeti.localAddHaar K).prod (localSpaceHaar K {j // j ≠ i₀})) := by
    have hint0 := integrableOn_igusaIntegrand_of_re_pos (affineShift π P f) hs
      (subset_refl (TauCeti.integerBox K ι))
    rw [← hpre] at hint0
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun p ↦ igusaIntegrand K (affineShift π P f) s (e.symm p))
      (s := (𝒪[K] : Set K) ×ˢ TauCeti.integerBox K {j // j ≠ i₀})).mp
      (by simpa [Function.comp_def] using hint0)
  have hsf : SigmaFinite (localSpaceHaar K {j // j ≠ i₀}) := sigmaFinite_localSpaceHaar _
  rw [show ∫ y in TauCeti.integerBox K ι, igusaIntegrand K (affineShift π P f) s y
        ∂(localSpaceHaar K ι) =
      ∫ p in (𝒪[K] : Set K) ×ˢ TauCeti.integerBox K {j // j ≠ i₀},
        igusaIntegrand K (affineShift π P f) s (e.symm p)
        ∂((TauCeti.localAddHaar K).prod (localSpaceHaar K {j // j ≠ i₀})) by
      rw [← hpre, ← hmp.setIntegral_preimage_emb e.measurableEmbedding]; congr 1; ext y; simp,
    ← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ (by rwa [Measure.prod_restrict])]
  have hinner : ∀ y' ∈ TauCeti.integerBox K {j // j ≠ i₀},
      ∫ t in (𝒪[K] : Set K), igusaIntegrand K (affineShift π P f) s (e.symm (t, y'))
          ∂(TauCeti.localAddHaar K) = (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s)) := fun y' hy' ↦ by
    let y'₀ : {j // j ≠ i₀} → 𝒪[K] := fun j ↦ ⟨y' j, (TauCeti.mem_integerBox.mp hy') j⟩
    obtain ⟨t₀, Q, hfac, hQunit⟩ := exists_hensel_factor_smooth hπ P f i₀ hP.1 hdf y'₀
    have hpt : ∀ t ∈ (𝒪[K] : Set K),
        igusaIntegrand K (affineShift π P f) s (e.symm (t, y')) = (Nat.card 𝓀[K] : ℂ) ^ (-s) *
            ((TauCeti.normalizedAbsoluteValue K (t - (t₀ : K)) : ℝ) : ℂ) ^ s := fun t ht ↦ by
      let t_int : 𝒪[K] := ⟨t, ht⟩
      have hvec : e.symm (t, y') = fun j ↦
          (((Equiv.piSplitAt i₀ (fun _ ↦ 𝒪[K])).symm (t_int, y'₀) j : 𝒪[K]) : K) := funext fun j ↦
        by change (Equiv.piSplitAt i₀ (fun _ ↦ K)).symm (t, y') j = _
           rw [Equiv.piSplitAt_symm_apply, Equiv.piSplitAt_symm_apply]
           by_cases hj : j = i₀
           · subst hj; simp [t_int]
           · simp [hj, y'₀]
      obtain ⟨u, hu⟩ := hQunit t_int
      have hq : TauCeti.normalizedAbsoluteValue K (evalInt (affineShift π P f) (e.symm (t, y'))) =
          (Nat.card 𝓀[K] : ℚ≥0)⁻¹ * TauCeti.normalizedAbsoluteValue K (t - (t₀ : K)) := by
        rw [hvec, evalInt_coe, hfac t_int]; push_cast
        rw [map_mul, map_mul, TauCeti.normalizedAbsoluteValue_irreducible hπ, ← hu,
          TauCeti.normalizedAbsoluteValue_coe_unit u, mul_one]
      let r₁ : ℝ := (Nat.card 𝓀[K] : ℝ)⁻¹
      let r₂ : ℝ := (TauCeti.normalizedAbsoluteValue K (t - (t₀ : K)) : ℝ)
      rw [igusaIntegrand_def, show (TauCeti.normalizedAbsoluteValue K
          (evalInt (affineShift π P f) (e.symm (t, y'))) : ℝ) = r₁ * r₂ by rw [hq]; push_cast; rfl,
        Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (NNRat.cast_nonneg _),
        show (r₁ : ℂ) ^ s = (Nat.card 𝓀[K] : ℂ) ^ (-s) by
          simpa [r₁] using cpow_inv_residueCard_pow (K := K) 1 s]
    rw [setIntegral_congr_fun Valuation.isOpen_integer.measurableSet hpt,
      MeasureTheory.integral_const_mul, integral_1d_sub_cpow t₀ hs]; ring
  rw [setIntegral_congr_fun TauCeti.isOpen_integerBox.measurableSet hinner, setIntegral_const,
    Measure.real, localSpaceHaar_integerBox, ENNReal.toReal_one, one_smul]

private lemma C_pow_mul_stepPoly_eq_affineShift {ι : Type*} {π : 𝒪[K]} (hπ : Irreducible π)
    (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    MvPolynomial.C (π ^ stepExp π f P) * stepPoly π f P = affineShift π P f := by
  classical
  set g := affineShift π P f; set e := stepExp π f P
  by_cases hg : g = 0
  · simp [stepPoly_def, divPowUniformizer_def, g, hg]
  · have hlt_top : minCoeffVal g ≠ ⊤ := by
      obtain ⟨ω, hω⟩ := MvPolynomial.support_nonempty.mpr hg; intro htop
      have hle : minCoeffVal g ≤ IsDiscreteValuationRing.addVal 𝒪[K] (g.coeff ω) := by
        rw [minCoeffVal_def]; exact Finset.inf_le hω
      rw [htop, top_le_iff] at hle
      exact (MvPolynomial.mem_support_iff.mp hω) (IsDiscreteValuationRing.addVal_eq_top_iff.mp hle)
    have he_coe : (e : ℕ∞) = minCoeffVal g := by
      rw [show e = stepExp π f P from rfl, stepExp_def]; exact ENat.natCast_toNat hlt_top
    have hdvd : ∀ ω ∈ g.support, π ^ e ∣ g.coeff ω := fun ω hω ↦ by
      have hle : (e : ℕ∞) ≤ IsDiscreteValuationRing.addVal 𝒪[K] (g.coeff ω) := by
        rw [he_coe, minCoeffVal_def]; exact Finset.inf_le hω
      have hmem := TauCeti.IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_le_addVal.mpr hle
      rwa [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    rw [stepPoly_def, divPowUniformizer_def]
    refine MvPolynomial.ext _ _ fun ω ↦ ?_
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]; simp only [MvPolynomial.coeff_monomial]
    by_cases hω : ω ∈ g.support
    · rw [Finset.sum_eq_single ω]
      · simp only [↓reduceIte]; rw [dite_eq_left (hdvd ω hω)]; exact (hdvd ω hω).choose_spec.symm
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd hω hnot
    · rw [Finset.sum_eq_zero, mul_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hω).symm
      · intro b hb; simp [show b ≠ ω from fun h ↦ hω (h ▸ hb)]

private lemma integral_coset_singular [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (P : ι → 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    ∫ x in (fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι,
        igusaIntegrand K f s x ∂(localSpaceHaar K ι) =
      (Nat.card 𝓀[K] : ℂ) ^ (-(Fintype.card ι : ℂ) - (stepExp π f P : ℂ) * s) *
        igusaZeta K (stepPoly π f P) s := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [integral_image_affineShift hπ, igusaZeta_def, igusaZetaSet_def]
  have hpt : (fun y : ι → K ↦ igusaIntegrand K f s ((fun i ↦ (P i : K)) + (π : K) • y)) =
      fun y ↦ (Nat.card 𝓀[K] : ℂ) ^ (-((stepExp π f P : ℂ) * s)) *
        igusaIntegrand K (stepPoly π f P) s y := funext fun y ↦ by
    let r₁ : ℝ := (Nat.card 𝓀[K] : ℝ)⁻¹ ^ stepExp π f P
    let r₂ : ℝ := (TauCeti.normalizedAbsoluteValue K (evalInt (stepPoly π f P) y) : ℝ)
    have hreal : (TauCeti.normalizedAbsoluteValue K
          (evalInt f ((fun i ↦ (P i : K)) + (π : K) • y)) : ℝ) = r₁ * r₂ := by
      have hy : ((fun i ↦ (P i : K)) + (π : K) • y) = fun i ↦ (P i : K) + (π : K) * y i := rfl
      rw [hy, ← evalInt_affineShift π P f y, ← C_pow_mul_stepPoly_eq_affineShift hπ f P,
        evalInt_mul, evalInt_C, Subring.coe_pow, map_mul, map_pow,
        TauCeti.normalizedAbsoluteValue_irreducible hπ]
      push_cast; rfl
    rw [igusaIntegrand_def, igusaIntegrand_def, hreal, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (NNRat.cast_nonneg _),
      cpow_inv_residueCard_pow (K := K) (stepExp π f P) s, neg_mul]
  rw [hpt, MeasureTheory.integral_const_mul, ← mul_assoc, ← Complex.cpow_add _ _ hq0,
    sub_eq_add_neg]

private lemma card_lift_filter_eq_ncard {ι : Type*} [Finite ι] {R : Set 𝒪[K]}
    (hR : IsResidueLift K R) (Dbar : Set (ι → 𝓀[K])) (Ppred : (ι → 𝓀[K]) → Prop)
    [DecidablePred fun P : ι → 𝒪[K] ↦ Ppred fun i ↦ IsLocalRing.residue 𝒪[K] (P i)] :
    ((liftPreimage_finite hR Dbar).toFinset.filter fun P : ι → 𝒪[K] ↦
        Ppred fun i ↦ IsLocalRing.residue 𝒪[K] (P i)).card =
      Set.ncard {Pbar ∈ Dbar | Ppred Pbar} := by
  let res : (ι → 𝒪[K]) → (ι → 𝓀[K]) := fun P i ↦ IsLocalRing.residue 𝒪[K] (P i)
  let T := (liftPreimage_finite hR Dbar).toFinset.filter fun P ↦ Ppred (res P)
  have hbij := bijOn_residue_liftPreimage hR Dbar
  have himg : res '' (T : Set (ι → 𝒪[K])) = {Pbar ∈ Dbar | Ppred Pbar} := Set.ext fun Pbar ↦ by
    simp only [Set.mem_image, Finset.mem_coe, T, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨P, ⟨hP, hp⟩, rfl⟩; exact ⟨hP.2, hp⟩,
      fun ⟨hD, hp⟩ ↦ by obtain ⟨P, hP, rfl⟩ := hbij.surjOn hD; exact ⟨P, ⟨hP, hp⟩, rfl⟩⟩
  rw [← himg, Set.InjOn.ncard_image (hbij.injOn.mono fun P hP ↦
    (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hP).1), Set.ncard_coe_finset]

/-- **Igusa's Stationary Phase Formula** (`arXiv:2412.08354`, Section 2.1, L171--174):
over any nonarchimedean local field `K`, for `0 < s.re`, the Igusa local zeta integral over a
residue preimage `D = preimageResidue K Dbar` decomposes into the non-vanishing residue count
`ν(f̄, D)`, the smooth-locus contribution `σ(f̄, D) * (1 - q⁻¹) q^{-s} / (1 - q^{-1-s})`, and the
sum of rescaled zeta integrals over lifted singular points `S(f, D)`. -/
theorem igusa_stationary_phase [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    {R : Set 𝒪[K]} (hR : IsResidueLift K R)
    (Dbar : Set (ι → 𝓀[K])) (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaSet K (preimageResidue K Dbar) f s =
      (nuCount K f Dbar : ℂ) +
        (sigmaCount K f Dbar : ℂ) *
          ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
            (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) +
        ∑ P ∈ (singularLiftSet_finite hR f Dbar).toFinset,
          (Nat.card 𝓀[K] : ℂ) ^ (-(Fintype.card ι : ℂ) - (stepExp π f P : ℂ) * s) *
            igusaZeta K (stepPoly π f P) s := by
  classical
  let S : Finset (ι → 𝒪[K]) := (liftPreimage_finite hR Dbar).toFinset
  let coset : (ι → 𝒪[K]) → Set (ι → K) :=
    fun P ↦ (fun y ↦ (fun i ↦ (P i : K)) + (π : K) • y) '' TauCeti.integerBox K ι
  have hcoset_sub : ∀ P, coset P ⊆ TauCeti.integerBox K ι := fun P x hx ↦ by
    dsimp only [coset] at hx; rw [coset_eq_residue_fiber hπ P] at hx
    rcases hx with ⟨y, rfl, _⟩; exact TauCeti.mem_integerBox.mpr fun i ↦ (y i).2
  rw [igusaZetaSet_def, preimageResidue_eq_biUnion_cosets hπ hR Dbar,
    MeasureTheory.integral_biUnion_finset S (fun P _ ↦ (isOpen_coset hπ P).measurableSet)
      (by simpa [S] using pairwiseDisjoint_cosets hπ hR Dbar)
      (fun P _ ↦ integrableOn_igusaIntegrand_of_re_pos f hs (hcoset_sub P))]
  let res : (ι → 𝒪[K]) → (ι → 𝓀[K]) := fun P i ↦ IsLocalRing.residue 𝒪[K] (P i)
  let nv := S.filter (fun P ↦ MvPolynomial.aeval (res P) (reducePoly f) ≠ 0)
  let zeroSet := S.filter (fun P ↦ MvPolynomial.aeval (res P) (reducePoly f) = 0)
  let sm := zeroSet.filter (fun P ↦ ¬ IsCriticalPoint (reducePoly f) (res P))
  let sg := zeroSet.filter (fun P ↦ IsCriticalPoint (reducePoly f) (res P))
  have hsplit1 : ∑ P ∈ S, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι) =
      (∑ P ∈ nv, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι)) +
        ∑ P ∈ zeroSet, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι) := by
    convert (Finset.sum_filter_add_sum_filter_not S (fun P ↦ MvPolynomial.aeval (res P)
      (reducePoly f) ≠ 0) (fun P ↦ ∫ x in coset P, igusaIntegrand K f s x
      ∂(localSpaceHaar K ι))).symm; simp only [not_not]
  have hsplit2 : ∑ P ∈ zeroSet, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι) =
      (∑ P ∈ sm, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι)) +
        ∑ P ∈ sg, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι) := by
    convert (Finset.sum_filter_add_sum_filter_not zeroSet (fun P ↦ ¬ IsCriticalPoint
      (reducePoly f) (res P)) (fun P ↦ ∫ x in coset P, igusaIntegrand K f s x
      ∂(localSpaceHaar K ι))).symm; simp only [not_not]
  rw [hsplit1, hsplit2, ← add_assoc]
  have hqpow : ((Nat.card 𝓀[K] : ℂ) ^ Fintype.card ι)⁻¹ =
      (Nat.card 𝓀[K] : ℂ) ^ (-(Fintype.card ι : ℂ)) := by
    rw [Complex.cpow_neg, Complex.cpow_natCast]
  have hnv_sum : ∑ P ∈ nv, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι) =
      (nuCount K f Dbar : ℂ) := by
    rw [Finset.sum_congr rfl fun P hP ↦
        integral_coset_nonvanishing hπ P f s (Finset.mem_filter.mp hP).2,
      Finset.sum_const, nsmul_eq_mul,
      card_lift_filter_eq_ncard hR Dbar (fun Pbar ↦ MvPolynomial.aeval Pbar (reducePoly f) ≠ 0),
      nuCount_def]
    push_cast; rw [hqpow, mul_comm]
  have hsm_sum : ∑ P ∈ sm, ∫ x in coset P, igusaIntegrand K f s x ∂(localSpaceHaar K ι) =
      (sigmaCount K f Dbar : ℂ) * ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (Nat.card 𝓀[K] : ℂ) ^ (-s) /
        (1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s))) := by
    rw [Finset.sum_congr rfl fun P hP ↦ by
        have h1 := Finset.mem_filter.mp hP; have h2 := Finset.mem_filter.mp h1.1
        exact integral_coset_smooth hπ P f hs ((isSmoothPoint_def _ _).mpr ⟨h2.2, h1.2⟩),
      Finset.sum_const, nsmul_eq_mul, show sm = S.filter (fun P ↦ IsSmoothPoint (reducePoly f)
        (res P)) from by ext P; simp only [sm, zeroSet, Finset.mem_filter, isSmoothPoint_def,
          and_assoc], card_lift_filter_eq_ncard hR Dbar (IsSmoothPoint (reducePoly f)),
      sigmaCount_def]
    push_cast; rw [hqpow]; ring
  have hsg_eq : sg = (singularLiftSet_finite hR f Dbar).toFinset := by
    ext P; simp only [sg, zeroSet, S, Finset.mem_filter, Set.Finite.mem_toFinset,
      mem_singularLiftSet_iff, isSingularPoint_def, liftPreimage, Set.mem_ofPred_eq, res]; tauto
  rw [hnv_sum, hsm_sum, hsg_eq]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun P _ ↦ integral_coset_singular hπ P f s)

end StationaryPhaseFormula

/-! ### Regional Igusa Integral Shell Decomposition and Scaling (Section 4.1) -/

section RegionalZetaScaling

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma mem_valuationSphere_zero_iff {x : K} :
    x ∈ TauCeti.valuationSphere K 0 ↔ ∃ y : 𝒪[K], (y : K) = x ∧ IsLocalRing.residue 𝒪[K] y ≠ 0 := by
  rw [TauCeti.mem_valuationSphere_iff, WithZero.exp_zero]
  constructor
  · intro hx
    let y : 𝒪[K] := ⟨x, (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one x).mpr (by
      rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp
        (TauCeti.mem_valuationSphere_iff.mpr hx), neg_zero, zpow_zero])⟩
    exact ⟨y, rfl, fun h0 ↦ (IsLocalRing.notMem_maximalIdeal.mpr
      (TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mpr hx))
      ((IsLocalRing.residue_eq_zero_iff y).mp h0)⟩
  · rintro ⟨y, rfl, hy⟩
    exact TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one.mp
      (IsLocalRing.notMem_maximalIdeal.mp fun hm ↦ hy ((IsLocalRing.residue_eq_zero_iff y).mpr hm))

private lemma pow_mul_mem_valuationSphere {π : 𝒪[K]} (hπ : Irreducible π) (k : ℕ) {y : K} :
    (π : K) ^ k * y ∈ TauCeti.valuationSphere K (k : ℤ) ↔ y ∈ TauCeti.valuationSphere K 0 := by
  have hq0 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq,
    TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, map_mul, map_pow,
    TauCeti.normalizedAbsoluteValue_irreducible hπ, neg_zero, zpow_zero, zpow_neg, zpow_natCast,
    inv_pow, mul_eq_left₀ (inv_ne_zero (pow_ne_zero k hq0))]

private lemma valuationRegion_eq_iUnion {ι : Type*} (A : Set (ι → ℝ)) :
    valuationRegion K A = ⋃ k : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A},
      Set.univ.pi fun i ↦ TauCeti.valuationSphere K (k.1 i : ℤ) := by
  ext x; simp only [mem_valuationRegion_iff, Set.mem_iUnion, Set.mem_pi, Set.mem_univ,
    forall_true_left, Subtype.exists]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨k, hk, h⟩⟩

private lemma valuationRegion_singleton_nat {ι : Type*} {π : 𝒪[K]} (hπ : Irreducible π)
    (k : ι → ℕ) :
    valuationRegion K {fun i ↦ (k i : ℝ)} =
      (fun y i ↦ (π : K) ^ (k i) * y i) '' preimageResidue K {Pbar | ∀ i, Pbar i ≠ 0} := by
  have hπ0 : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  ext x; simp only [mem_valuationRegion_iff, Set.mem_singleton_iff, Set.mem_image,
    mem_preimageResidue_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k', hk', hxk⟩
    have heq : k' = k := funext fun i ↦ Nat.cast_injective (congr_fun hk' i); subst heq
    have hex : ∀ i, ∃ y : 𝒪[K], (π : K) ^ k' i * (y : K) = x i ∧
        IsLocalRing.residue 𝒪[K] y ≠ 0 := fun i ↦ by
      have hmul : (π : K) ^ k' i * (((π : K) ^ k' i)⁻¹ * x i) = x i := by
        simp [pow_ne_zero (k' i) hπ0]
      obtain ⟨y, hy, hyres⟩ := mem_valuationSphere_zero_iff.mp
        ((pow_mul_mem_valuationSphere hπ (k' i)).mp (hmul.symm ▸ hxk i))
      exact ⟨y, hy.symm ▸ hmul, hyres⟩
    choose y hy_mul hy_res using hex
    exact ⟨fun i ↦ (y i : K), ⟨y, rfl, hy_res⟩, funext hy_mul⟩
  · rintro ⟨y, ⟨z, rfl, hz⟩, rfl⟩
    exact ⟨k, rfl, fun i ↦ (pow_mul_mem_valuationSphere hπ (k i)).mpr
      (mem_valuationSphere_zero_iff.mpr ⟨z i, rfl, hz i⟩)⟩

private lemma valuationSphere_inj_nat {k₁ k₂ : ℕ} {x : K}
    (h1 : x ∈ TauCeti.valuationSphere K (k₁ : ℤ))
    (h2 : x ∈ TauCeti.valuationSphere K (k₂ : ℤ)) : k₁ = k₂ := by
  rw [TauCeti.mem_valuationSphere_iff] at h1 h2
  exact Int.ofNat.inj (WithZero.exp_injective (h1.symm.trans h2))

private lemma disjoint_valuationRegion {ι : Type*} {A B : Set (ι → ℝ)} (hAB : Disjoint A B) :
    Disjoint (valuationRegion K A) (valuationRegion K B) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂; rw [mem_valuationRegion_iff] at hx₁ hx₂
  rcases hx₁ with ⟨k₁, h1, hkx₁⟩; rcases hx₂ with ⟨k₂, h2, hkx₂⟩
  have heq : k₁ = k₂ := funext fun i ↦ valuationSphere_inj_nat (hkx₁ i) (hkx₂ i)
  exact Set.disjoint_left.mp hAB h1 (heq ▸ h2)

private lemma pairwiseDisjoint_valuationShells {ι : Type*} (A : Set (ι → ℝ)) :
    Pairwise (Function.onFun Disjoint fun k : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A} ↦
      Set.univ.pi fun i ↦ TauCeti.valuationSphere K (k.1 i : ℤ)) := fun _ _ hne ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
  exact valuationSphere_inj_nat (Set.mem_univ_pi.mp hx₁ i) (Set.mem_univ_pi.mp hx₂ i)

private lemma measurableSet_valuationSphere_local [MeasurableSpace K] [BorelSpace K] (n : ℤ) :
    MeasurableSet (TauCeti.valuationSphere K n) := by
  have hball : ∀ m : ℤ, IsClosed (TauCeti.valuationBall K m) := fun m ↦ by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    rw [TauCeti.valuationBall_eq_smul_integer (TauCeti.normalizedValuation_irreducible hπ) m]
    exact ((IsNonarchimedeanLocalField.isCompact_closedBall K 1).image
      (continuous_const_smul _)).isClosed
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (hball n).measurableSet.diff (hball (n + 1)).measurableSet

/-- Every valuation region `valuationRegion K A` is contained in `𝒪[K]^ι`. -/
theorem valuationRegion_subset_integerBox {ι : Type*} (A : Set (ι → ℝ)) :
    valuationRegion K A ⊆ TauCeti.integerBox K ι := fun x hx ↦ by
  rw [mem_valuationRegion_iff] at hx; rcases hx with ⟨k, _, hk⟩
  refine TauCeti.mem_integerBox.mpr fun i ↦
    (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one (x i)).mpr ?_
  rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq.mp (hk i),
    zpow_neg, zpow_natCast, inv_le_one₀ (pow_pos (Nat.cast_pos.mpr Nat.card_pos) _)]
  exact one_le_pow₀ (by exact_mod_cast Nat.card_pos)

/-- Every valuation region `valuationRegion K A` is Borel measurable in `ι → K`. -/
theorem measurableSet_valuationRegion [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Finite ι] (A : Set (ι → ℝ)) : MeasurableSet (valuationRegion K A) := by
  have hcnt : Countable {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A} := inferInstance
  have hι : Countable ι := inferInstance
  rw [valuationRegion_eq_iUnion]
  exact MeasurableSet.iUnion fun k ↦
    MeasurableSet.univ_pi fun i ↦ measurableSet_valuationSphere_local (k.1 i : ℤ)

/-- `valuationRegion` on a product region `prodRegion A B` pulls back along
`Equiv.sumPiEquivProdPi` to `valuationRegion K A ×ˢ valuationRegion K B`. -/
theorem valuationRegion_prodRegion {ι κ : Type*} (A : Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    valuationRegion K (prodRegion A B) = (Equiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ K)) ⁻¹'
      (valuationRegion K A ×ˢ valuationRegion K B) := by
  ext z; simp only [mem_valuationRegion_iff, Set.mem_preimage, Set.mem_prod, mem_prodRegion_iff]
  exact ⟨fun ⟨k, ⟨hA, hB⟩, hk⟩ ↦
      ⟨⟨k ∘ Sum.inl, hA, fun i ↦ hk (Sum.inl i)⟩, ⟨k ∘ Sum.inr, hB, fun j ↦ hk (Sum.inr j)⟩⟩,
    fun ⟨⟨k₁, hA, hk₁⟩, ⟨k₂, hB, hk₂⟩⟩ ↦
      ⟨Sum.elim k₁ k₂, ⟨hA, hB⟩, fun s ↦ by cases s <;> [exact hk₁ _; exact hk₂ _]⟩⟩

/-- The regional Igusa zeta integral on the empty set is `0`. -/
@[simp]
theorem igusaZetaRegion_empty [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) (s : ℂ) : igusaZetaRegion K (∅ : Set (ι → ℝ)) f s = 0 := by
  rw [igusaZetaRegion_def, igusaZetaSet_def,
    show valuationRegion K (∅ : Set (ι → ℝ)) = ∅ from Set.ext fun x ↦ by simp,
    MeasureTheory.setIntegral_empty]

/-- Finite additivity of `igusaZetaRegion` on disjoint valuation regions (for `0 < s.re`). -/
theorem igusaZetaRegion_union_disjoint [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {A B : Set (ι → ℝ)} (hAB : Disjoint A B)
    (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K (A ∪ B) f s = igusaZetaRegion K A f s + igusaZetaRegion K B f s := by
  have hreg : valuationRegion K (A ∪ B) = valuationRegion K A ∪ valuationRegion K B :=
    Set.ext fun x ↦ by simp only [mem_valuationRegion_iff, Set.mem_union]; exact
      ⟨fun ⟨k, hk, h⟩ ↦ hk.elim (fun h1 ↦ Or.inl ⟨k, h1, h⟩) (fun h2 ↦ Or.inr ⟨k, h2, h⟩),
        fun h ↦ h.elim (fun ⟨k, h1, h⟩ ↦ ⟨k, Or.inl h1, h⟩) (fun ⟨k, h2, h⟩ ↦ ⟨k, Or.inr h2, h⟩)⟩
  simp_rw [igusaZetaRegion_def, igusaZetaSet_def]; rw [hreg]
  exact MeasureTheory.setIntegral_union (disjoint_valuationRegion hAB)
    (measurableSet_valuationRegion B)
    (integrableOn_igusaIntegrand_of_re_pos f hs (valuationRegion_subset_integerBox A))
    (integrableOn_igusaIntegrand_of_re_pos f hs (valuationRegion_subset_integerBox B))

/-- Finite disjoint union additivity of `igusaZetaRegion` over a `Finset`. -/
theorem igusaZetaRegion_biUnion_finset [MeasurableSpace K] [BorelSpace K]
    {ι α : Type*} [Fintype ι] (t : Finset α) {A : α → Set (ι → ℝ)}
    (hdisj : (t : Set α).Pairwise (Function.onFun Disjoint A))
    (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K (⋃ a ∈ t, A a) f s = ∑ a ∈ t, igusaZetaRegion K (A a) f s := by
  have hreg : valuationRegion K (⋃ a ∈ t, A a) = ⋃ a ∈ t, valuationRegion K (A a) :=
    Set.ext fun x ↦ by
      simp only [mem_valuationRegion_iff, Set.mem_iUnion]
      exact ⟨fun ⟨k, ⟨a, ha, hka⟩, hkx⟩ ↦ ⟨a, ha, k, hka, hkx⟩,
        fun ⟨a, ha, k, hka, hkx⟩ ↦ ⟨k, ⟨a, ha, hka⟩, hkx⟩⟩
  simp_rw [igusaZetaRegion_def, igusaZetaSet_def]; rw [hreg]
  exact MeasureTheory.integral_biUnion_finset t (fun a _ ↦ measurableSet_valuationRegion (A a))
    (fun a ha b hb hab ↦ disjoint_valuationRegion (hdisj ha hb hab))
    fun a _ ↦ integrableOn_igusaIntegrand_of_re_pos f hs (valuationRegion_subset_integerBox _)

/-- The regional zeta integral over `(ℝ⁺)^ι` equals the full Igusa zeta function `igusaZeta`. -/
theorem igusaZetaRegion_nonnegOrthant_eq_igusaZeta [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZetaRegion K (nonnegOrthant ι) f s = igusaZeta K f s := by
  have hae : valuationRegion K (nonnegOrthant ι) =ᵐ[localSpaceHaar K ι] TauCeti.integerBox K ι := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun _ h ↦ h.2 (valuationRegion_subset_integerBox _ h.1))
      measure_empty, ?_⟩
    have hsub : TauCeti.integerBox K ι \ valuationRegion K (nonnegOrthant ι) ⊆
        ⋃ j : ι, TauCeti.integerBox K ι ∩ {x | x j = 0} := fun x ⟨hx, hnot⟩ ↦ by
      by_contra hnone; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, not_exists,
        not_and] at hnone
      have hex : ∀ i : ι, ∃ k : ℕ, x i ∈ TauCeti.valuationSphere K (k : ℤ) := fun i ↦ by
        let u := Units.mk0 (x i) (hnone i hx)
        have hnonneg : 0 ≤ (TauCeti.normalizedValuation K u).toAdd :=
          (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mp
            (by simpa [u] using TauCeti.mem_integerBox.mp hx i)
        refine ⟨(TauCeti.normalizedValuation K u).toAdd.toNat, ?_⟩
        rw [TauCeti.mem_valuationSphere_iff, show TauCeti.normalizedValuationWithZero K (x i) =
          ((TauCeti.normalizedValuation K u : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
            from by simpa [u] using TauCeti.normalizedValuationWithZero_coe u,
          WithZero.exp_eq_coe_ofAdd, Int.toNat_of_nonneg hnonneg, ofAdd_toAdd]
      choose k hk using hex
      exact hnot ((mem_valuationRegion_iff K).mpr
        ⟨k, (mem_nonnegOrthant_iff).mpr fun i ↦ Nat.cast_nonneg _, hk⟩)
    have hhaar : (localSpaceHaar K ι).IsAddHaarMeasure := isAddHaarMeasure_localSpaceHaar ι
    exact measure_mono_null hsub (measure_iUnion_null fun j ↦
      MeasureTheory.Measure.measure_integerBox_inter_coord_eq_zero (localSpaceHaar K ι)
        (by rw [localSpaceHaar_integerBox]; exact ENNReal.one_ne_top) j)
  rw [igusaZetaRegion_def, igusaZetaSet_def, igusaZeta_def, igusaZetaSet_def]
  exact MeasureTheory.setIntegral_congr_set hae

/-- Evaluation of `igusaZetaRegion` at a single natural-number valuation vector `k : ι → ℕ`. -/
theorem igusaZetaRegion_singleton_nat [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (k : ι → ℕ) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZetaRegion K {fun i ↦ (k i : ℝ)} f s = (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight k : ℂ)) *
      igusaZetaSet K (preimageResidue K {Pbar | ∀ i, Pbar i ≠ 0}) (monomialScale π k f) s := by
  rw [igusaZetaRegion_def, igusaZetaSet_def, valuationRegion_singleton_nat hπ k,
    integral_image_powDiagMul hπ, igusaZetaSet_def, vecWeight_def]
  congr 2
  · push_cast; rfl
  · funext y; rw [igusaIntegrand_def, igusaIntegrand_def, evalInt_monomialScale]

private lemma univ_pi_valuationSphere_eq_valuationRegion_singleton {ι : Type*} (k : ι → ℕ) :
    (Set.univ.pi fun i ↦ TauCeti.valuationSphere K (k i : ℤ)) =
      valuationRegion K {fun i ↦ (k i : ℝ)} := by
  ext x; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, mem_valuationRegion_iff,
    Set.mem_singleton_iff]
  exact ⟨fun hx ↦ ⟨k, rfl, hx⟩, fun ⟨k', hk', hx⟩ ↦
    (funext fun i ↦ Nat.cast_injective (congr_fun hk' i) : k' = k) ▸ hx⟩

private lemma hasSum_igusaZetaRegion_shell [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (A : Set (ι → ℝ)) (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A} ↦
        (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight k.1 : ℂ)) *
          igusaZetaSet K (preimageResidue K {Pbar | ∀ i, Pbar i ≠ 0}) (monomialScale π k.1 f) s)
      (igusaZetaRegion K A f s) := by
  have hi : IntegrableOn (igusaIntegrand K f s) (⋃ k : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A},
        Set.univ.pi fun i ↦ TauCeti.valuationSphere K (k.1 i : ℤ)) (localSpaceHaar K ι) := by
    rw [← valuationRegion_eq_iUnion]
    exact integrableOn_igusaIntegrand_of_re_pos f hs (valuationRegion_subset_integerBox A)
  have hcnt : Countable {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A} := inferInstance
  have hsum := MeasureTheory.hasSum_integral_iUnion
    (s := fun k : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A} ↦
      Set.univ.pi fun i ↦ TauCeti.valuationSphere K (k.1 i : ℤ))
    (fun k ↦ MeasurableSet.univ_pi fun i ↦ measurableSet_valuationSphere_local (k.1 i : ℤ))
    (pairwiseDisjoint_valuationShells A) hi
  rw [igusaZetaRegion_def, igusaZetaSet_def, valuationRegion_eq_iUnion]
  exact HasSum.congr_fun hsum fun k ↦ by
    rw [univ_pi_valuationSphere_eq_valuationRegion_singleton, ← igusaZetaSet_def,
      ← igusaZetaRegion_def, igusaZetaRegion_singleton_nat hπ]

/-- Summability of the valuation-shell expansion of `igusaZetaRegion K A f s` for `0 < s.re`. -/
theorem summable_igusaZetaRegion_shell [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (A : Set (ι → ℝ)) (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    Summable fun k : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A} ↦
      (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight k.1 : ℂ)) *
        igusaZetaSet K (preimageResidue K {Pbar | ∀ i, Pbar i ≠ 0}) (monomialScale π k.1 f) s :=
  (hasSum_igusaZetaRegion_shell hπ A f hs).summable

/-- Valuation-shell `tsum` decomposition of `igusaZetaRegion K A f s` for `0 < s.re`. -/
theorem igusaZetaRegion_eq_tsum [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (A : Set (ι → ℝ)) (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K A f s = ∑' k : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A},
      (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight k.1 : ℂ)) *
        igusaZetaSet K (preimageResidue K {Pbar | ∀ i, Pbar i ≠ 0}) (monomialScale π k.1 f) s :=
  (hasSum_igusaZetaRegion_shell hπ A f hs).tsum_eq.symm

/-- Translation of a valuation region by a natural vector `a : ι → ℕ` rescales the integral by
`q^{-|a|}` and replaces `f` by `monomialScale π a f` (for `A ⊆ nonnegOrthant ι`). -/
theorem igusaZetaRegion_translate_nat [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (a : ι → ℕ) {A : Set (ι → ℝ)} (hA : A ⊆ nonnegOrthant ι)
    (f : MvPolynomial ι 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K ((fun y ↦ (fun i ↦ (a i : ℝ)) + y) '' A) f s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(vecWeight a : ℂ)) * igusaZetaRegion K A (monomialScale π a f) s := by
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [igusaZetaRegion_eq_tsum hπ _ f hs, igusaZetaRegion_eq_tsum hπ A (monomialScale π a f) hs,
    ← tsum_mul_left]
  have hle : ∀ {k : ι → ℕ}, (fun i ↦ (k i : ℝ)) ∈ (fun y ↦ (fun i ↦ (a i : ℝ)) + y) '' A →
      ∀ i, a i ≤ k i := fun ⟨_, hy, hyeq⟩ i ↦ Nat.cast_le (α := ℝ).mp
    ((le_add_of_nonneg_right (mem_nonnegOrthant_iff.mp (hA hy) i)).trans_eq (congr_fun hyeq i))
  let e : {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ A} ≃
      {k : ι → ℕ // (fun i ↦ (k i : ℝ)) ∈ (fun y ↦ (fun i ↦ (a i : ℝ)) + y) '' A} :=
    { toFun := fun k ↦ ⟨a + k.1, ⟨fun i ↦ (k.1 i : ℝ), k.2, funext fun i ↦ by simp⟩⟩
      invFun := fun k ↦ ⟨fun i ↦ k.1 i - a i, by
        rcases k.2 with ⟨y, hy, hyeq⟩; convert hy using 1; funext i
        have hi : (a i : ℝ) + y i = (k.1 i : ℝ) := congr_fun hyeq i
        rw [Nat.cast_sub (hle k.2 i)]; linarith⟩
      left_inv := fun k ↦ Subtype.ext (funext fun i ↦ by simp)
      right_inv := fun k ↦ Subtype.ext (funext fun i ↦ by simp [Nat.add_sub_cancel' (hle k.2 i)]) }
  rw [← e.tsum_eq]; refine tsum_congr fun k ↦ ?_
  have hwt : (-(vecWeight (a + k.1) : ℂ)) = -(vecWeight a : ℂ) + -(vecWeight k.1 : ℂ) := by
    simp only [vecWeight_def, Pi.add_apply, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib]
    ring
  rw [show (e k).1 = a + k.1 from rfl, hwt, Complex.cpow_add _ _ hq0, mul_assoc,
    monomialScale_monomialScale]

/-- Factoring out `π^c` from `igusaZetaSet K D (C (π^c) * f) s`. -/
theorem igusaZetaSet_C_mul_pow [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (D : Set (ι → K)) (c : ℕ) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZetaSet K D (MvPolynomial.C (π ^ c) * f) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * s) * igusaZetaSet K D f s := by
  have hpt : (fun x : ι → K ↦ igusaIntegrand K (MvPolynomial.C (π ^ c) * f) s x) =
      fun x ↦ (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * s) * igusaIntegrand K f s x := funext fun x ↦ by
    let r₁ : ℝ := (Nat.card 𝓀[K] : ℝ)⁻¹ ^ c
    let r₂ : ℝ := (TauCeti.normalizedAbsoluteValue K (evalInt f x) : ℝ)
    have hreal : (TauCeti.normalizedAbsoluteValue K
        (evalInt (MvPolynomial.C (π ^ c) * f) x) : ℝ) = r₁ * r₂ := by
      rw [evalInt_mul, evalInt_C, Subring.coe_pow, map_mul, map_pow,
        TauCeti.normalizedAbsoluteValue_irreducible hπ]; push_cast; rfl
    rw [igusaIntegrand_def, igusaIntegrand_def, hreal, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (NNRat.cast_nonneg _),
      cpow_inv_residueCard_pow (K := K) c s]
  rw [igusaZetaSet_def, igusaZetaSet_def, hpt, MeasureTheory.integral_const_mul]

/-- Factoring out `π^c` from `igusaZetaRegion K A (C (π^c) * f) s`. -/
theorem igusaZetaRegion_C_mul_pow [MeasurableSpace K] [BorelSpace K]
    {ι : Type*} [Fintype ι] {π : 𝒪[K]} (hπ : Irreducible π)
    (A : Set (ι → ℝ)) (c : ℕ) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZetaRegion K A (MvPolynomial.C (π ^ c) * f) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-(c : ℂ) * s) * igusaZetaRegion K A f s := by
  rw [igusaZetaRegion_def, igusaZetaRegion_def]; exact igusaZetaSet_C_mul_pow hπ _ c f s

/-- Separated-variable `monomialScale` on a Thom--Sebastiani sum `f ⊕ g`. -/
theorem monomialScale_thomSebastiani {R : Type*} [CommRing R] {ι κ : Type*}
    (π : R) (a : ι → ℕ) (b : κ → ℕ) (f : MvPolynomial ι R) (g : MvPolynomial κ R) :
    monomialScale π (Sum.elim a b) (thomSebastiani f g) =
      thomSebastiani (monomialScale π a f) (monomialScale π b g) := by
  rw [thomSebastiani_def, monomialScale_add, thomSebastiani_def]; congr 1
  · induction f using MvPolynomial.induction_on with
    | C _ => simp | add _ _ hp hq => simp [hp, hq]
    | mul_X _ _ hp => simp [hp, MvPolynomial.rename_X]
  · induction g using MvPolynomial.induction_on with
    | C _ => simp | add _ _ hp hq => simp [hp, hq]
    | mul_X _ _ hp => simp [hp, MvPolynomial.rename_X]

/-- Separated-variable scaling of `igusaZetaRegion` on `prodRegion` for `thomSebastiani f g`. -/
theorem igusaZetaRegion_prodRegion_translate_nat [MeasurableSpace K] [BorelSpace K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {π : 𝒪[K]} (hπ : Irreducible π)
    (a : ι → ℕ) (b : κ → ℕ) {A : Set (ι → ℝ)} {B : Set (κ → ℝ)}
    (hA : A ⊆ nonnegOrthant ι) (hB : B ⊆ nonnegOrthant κ)
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K]) {s : ℂ} (hs : 0 < s.re) :
    igusaZetaRegion K (prodRegion ((fun y ↦ (fun i ↦ (a i : ℝ)) + y) '' A)
          ((fun y ↦ (fun j ↦ (b j : ℝ)) + y) '' B)) (thomSebastiani f g) s =
      (Nat.card 𝓀[K] : ℂ) ^ (-((vecWeight a + vecWeight b : ℕ) : ℂ)) *
        igusaZetaRegion K (prodRegion A B)
          (thomSebastiani (monomialScale π a f) (monomialScale π b g)) s := by
  have hprod : prodRegion ((fun y ↦ (fun i ↦ (a i : ℝ)) + y) '' A)
        ((fun y ↦ (fun j ↦ (b j : ℝ)) + y) '' B) =
      (fun z ↦ (fun u ↦ ((Sum.elim a b u : ℕ) : ℝ)) + z) '' prodRegion A B := by
    ext z; simp only [mem_prodRegion_iff, Set.mem_image]; constructor
    · rintro ⟨⟨y₁, hy₁, hy₁eq⟩, ⟨y₂, hy₂, hy₂eq⟩⟩
      refine ⟨Sum.elim y₁ y₂, ⟨by simpa [Function.comp_def] using hy₁,
          by simpa [Function.comp_def] using hy₂⟩, funext fun u ↦ ?_⟩
      cases u with | inl i => exact congr_fun hy₁eq i | inr j => exact congr_fun hy₂eq j
    · rintro ⟨w, ⟨hwA, hwB⟩, rfl⟩
      exact ⟨⟨fun i ↦ w (Sum.inl i), hwA, rfl⟩, ⟨fun j ↦ w (Sum.inr j), hwB, rfl⟩⟩
  have hAB : prodRegion A B ⊆ nonnegOrthant (ι ⊕ κ) := fun z hz ↦
    (mem_nonnegOrthant_iff).mpr fun u ↦ by
      cases u with
      | inl i => exact mem_nonnegOrthant_iff.mp (hA (mem_prodRegion_iff.mp hz).1) i
      | inr j => exact mem_nonnegOrthant_iff.mp (hB (mem_prodRegion_iff.mp hz).2) j
  rw [hprod, igusaZetaRegion_translate_nat hπ (Sum.elim a b) hAB _ hs, monomialScale_thomSebastiani,
    show vecWeight (Sum.elim a b) = vecWeight a + vecWeight b by
      simp [vecWeight_def, Fintype.sum_sum_type]]

/-- For `0 < s.re`, the stationary-phase denominator `1 - q^{-1 - s}` is nonzero. -/
theorem one_sub_q_pow_neg_one_sub_ne_zero {s : ℂ} (hs : 0 < s.re) :
    1 - (Nat.card 𝓀[K] : ℂ) ^ (-1 - s) ≠ 0 := by
  have hne := TauCeti.localEulerFactor_ne_zero (K := K) (by simp; linarith : 0 < (1 + s).re)
  rw [TauCeti.localEulerFactor_def, ne_eq, inv_eq_zero] at hne
  rwa [show (-1 - s : ℂ) = -(1 + s) by ring]

/-- For `0 < s.re`, every pole-denominator factor `poleFactor K f g a b s` is nonzero. -/
theorem poleFactor_ne_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) {s : ℂ} (hs : 0 < s.re) : poleFactor K f g a b s ≠ 0 := by
  by_cases h0 : supportMinNat f a = 0 ∨ supportMinNat g b = 0
  · rw [poleFactor_eq_one_of_zero K f g a b s h0]; exact one_ne_zero
  · push Not at h0
    have hf : 0 < supportMinNat f a := Nat.pos_of_ne_zero h0.1
    have hg : 0 < supportMinNat g b := Nat.pos_of_ne_zero h0.2
    rw [poleFactor_of_pos K f g a b s hf hg, sub_ne_zero]; intro heq
    have hnorm : ‖(Nat.card 𝓀[K] : ℂ) ^
        (-((Nat.lcm (supportMinNat f a) (supportMinNat g b) : ℂ) * s) -
          ((supportMinNat f a / Nat.gcd (supportMinNat f a) (supportMinNat g b) *
            vecWeight b : ℕ) : ℂ) -
          ((supportMinNat g b / Nat.gcd (supportMinNat f a) (supportMinNat g b) *
            vecWeight a : ℕ) : ℂ))‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos Nat.card_pos]
      refine Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) ?_
      have hl : (0 : ℝ) < Nat.lcm (supportMinNat f a) (supportMinNat g b) :=
        Nat.cast_pos.mpr (Nat.lcm_pos hf hg)
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero]
      linarith [mul_pos hl hs, (Nat.cast_nonneg _ : 0 ≤ ((supportMinNat f a /
        Nat.gcd (supportMinNat f a) (supportMinNat g b) * vecWeight b : ℕ) : ℝ)),
        (Nat.cast_nonneg _ : 0 ≤ ((supportMinNat g b /
          Nat.gcd (supportMinNat f a) (supportMinNat g b) * vecWeight a : ℕ) : ℝ))]
    rw [← heq, norm_one] at hnorm; exact lt_irrefl 1 hnorm

end RegionalZetaScaling

end Papers.arxiv_2412_08354

