module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "On Widmer’s
   criteria for the Northcott property", arXiv:2401.03730v2, https://arxiv.org/abs/2401.03730v2,
   DOI: https://doi.org/10.1090/proc/16926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Galois.Compositum
public import PaperLib.NumberTheory.NumberField.RootDiscriminant
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Northcott
public import TauCeti.NumberTheory.Height.NumberField

import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.LocalField.Monogenic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.RingTheory.DedekindDomain.Different.Derivative
import TauCeti.RingTheory.DedekindDomain.Different.Monogenic

/-!
# Definitions and Discriminant Preliminaries for Widmer's Northcott Criteria

This module formalizes the foundational definitions, Widmer invariants, and Tôyama's relative
discriminant divisibility lemma from `arXiv:2401.03730v2` (Sara Checcoli and Arno Fehm,
*On Widmer's criteria for the Northcott property*), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_03730.HasNorthcottProperty`: the Northcott property on a
  characteristic-zero field $L$, requiring $\{ \alpha \in L \mid h(\alpha) < B \}$ to be finite
  for every $B > 0$, together with `hasNorthcottProperty_iff_northcott`, ring/algebra equivalence
  invariance, and validity for number fields (`hasNorthcottProperty_numberField`).
- `Papers.arxiv_2401_03730.differentIdeal_compositum_dvd_map`,
  `Papers.arxiv_2401_03730.relDiscr_compositum_dvd_mul_pow`: Tôyama's divisibility for the
  different and relative discriminant of a compositum $LL' / K$ of finite extensions of a number
  field $K$.
- `Papers.arxiv_2401_03730.widmerGammaAux`, `Papers.arxiv_2401_03730.widmerGamma`,
  `Papers.arxiv_2401_03730.widmerGammaSub`: Widmer's normalized relative discriminant quantity
  $\gamma_M(F)$ and suprema $\gamma(M / K)$ and $\gamma'(M / K)$, with absolute-discriminant
  quotient identities and upper bounds ensuring `BddAbove`.
- `Papers.arxiv_2401_03730.FiniteSubextension`, `Papers.arxiv_2401_03730.widmerLiminf`,
  `Papers.arxiv_2401_03730.widmerSubLiminf`: the index type of finite subextensions
  $K \subseteq M \subset L$ and the cofinite $\liminf$ invariants in $\overline{\mathbb{R}}$.
-/

public section

namespace Papers.arxiv_2401_03730

open scoped NumberField
open Filter Ideal IntermediateField IsDedekindDomain Module NumberField Polynomial

/-! ### Subfield finiteness helpers and scoped instances -/

private lemma finiteDimensional_of_le_intermediateField {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {E M : IntermediateField K Ω} (hEM : E ≤ M) [FiniteDimensional K M] :
    FiniteDimensional K E :=
  Module.Finite.of_injective (IntermediateField.inclusion hEM).toLinearMap
    (IntermediateField.inclusion hEM).injective

/-- Any `IntermediateField K Ω` that is finite-dimensional over a number field `K` is itself a
`NumberField`. -/
scoped instance instNumberFieldIntermediateField {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [FiniteDimensional K L] :
    NumberField L :=
  NumberField.of_module_finite K L

/-! ### The Northcott property -/

/-- A characteristic-zero field $L$ has the **Northcott property** if for every $B > 0$ there are
only finitely many $\alpha \in L$ of absolute logarithmic Weil height $h(\alpha) < B$. -/
def HasNorthcottProperty (L : Type*) [Field L] [CharZero L] : Prop :=
  ∀ B : ℝ, 0 < B → {α : L | absLogHeight₁ α < B}.Finite

theorem hasNorthcottProperty_def (L : Type*) [Field L] [CharZero L] :
    HasNorthcottProperty L ↔ ∀ B : ℝ, 0 < B → {α : L | absLogHeight₁ α < B}.Finite := by
  rfl

theorem hasNorthcottProperty_iff_forall_le (L : Type*) [Field L] [CharZero L] :
    HasNorthcottProperty L ↔ ∀ B : ℝ, {α : L | absLogHeight₁ α ≤ B}.Finite := by
  rw [hasNorthcottProperty_def]
  constructor
  · intro h B
    by_cases hB : B < 0
    · refine Set.Finite.subset Set.finite_empty fun α hα ↦ ?_
      have h0 : 0 ≤ absLogHeight₁ α := zero_le_absLogHeight₁ α
      have hle : absLogHeight₁ α ≤ B := hα
      linarith
    · have hpos : 0 < B + 1 := by linarith
      refine (h (B + 1) hpos).subset fun α hα ↦ ?_
      have hle : absLogHeight₁ α ≤ B := hα
      change absLogHeight₁ α < B + 1
      linarith
  · intro h B _
    refine (h B).subset fun α hα ↦ ?_
    have hlt : absLogHeight₁ α < B := hα
    exact hlt.le

/-- `HasNorthcottProperty L` is equivalent to `Northcott` for `NumberField.absLogHeight₁`. -/
@[simp]
theorem hasNorthcottProperty_iff_northcott (L : Type*) [Field L] [CharZero L] :
    HasNorthcottProperty L ↔ Northcott (absLogHeight₁ (K := L)) := by
  rw [hasNorthcottProperty_iff_forall_le]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.finite_le⟩

theorem hasNorthcottProperty_iff_absMulHeight₁ (L : Type*) [Field L] [CharZero L] :
    HasNorthcottProperty L ↔ ∀ B : ℝ, {α : L | absMulHeight₁ α ≤ B}.Finite := by
  rw [hasNorthcottProperty_iff_forall_le]
  constructor
  · intro h B
    by_cases hB : B ≤ 0
    · refine Set.Finite.subset Set.finite_empty fun α hα ↦ ?_
      have h1 : 1 ≤ absMulHeight₁ α := one_le_absMulHeight₁ α
      have hle : absMulHeight₁ α ≤ B := hα
      linarith
    · refine (h (Real.log B)).subset fun α hα ↦ ?_
      have hpos : 0 < absMulHeight₁ α := zero_lt_one.trans_le (one_le_absMulHeight₁ α)
      exact Real.log_le_log hpos hα
  · intro h B
    refine (h (Real.exp B)).subset fun α hα ↦ ?_
    have hpos : 0 < absMulHeight₁ α := zero_lt_one.trans_le (one_le_absMulHeight₁ α)
    change absMulHeight₁ α ≤ Real.exp B
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hα

/-- The Northcott property descends along any field homomorphism. -/
theorem HasNorthcottProperty.of_ringHom {L₁ L₂ : Type*} [Field L₁] [CharZero L₁]
    [Field L₂] [CharZero L₂] (f : L₁ →+* L₂) (h : HasNorthcottProperty L₂) :
    HasNorthcottProperty L₁ := by
  rw [hasNorthcottProperty_def] at h ⊢
  intro B hB
  refine Set.Finite.of_finite_image ?_ f.injective.injOn
  refine (h B hB).subset ?_
  rintro _ ⟨α, hα, rfl⟩
  simpa [absLogHeight₁_map] using hα

theorem hasNorthcottProperty_congr_ringEquiv {L₁ L₂ : Type*} [Field L₁] [CharZero L₁]
    [Field L₂] [CharZero L₂] (e : L₁ ≃+* L₂) :
    HasNorthcottProperty L₁ ↔ HasNorthcottProperty L₂ :=
  ⟨fun h ↦ h.of_ringHom e.symm.toRingHom, fun h ↦ h.of_ringHom e.toRingHom⟩

theorem hasNorthcottProperty_congr_algEquiv {R L₁ L₂ : Type*} [CommSemiring R]
    [Field L₁] [CharZero L₁] [Field L₂] [CharZero L₂] [Algebra R L₁] [Algebra R L₂]
    (e : L₁ ≃ₐ[R] L₂) :
    HasNorthcottProperty L₁ ↔ HasNorthcottProperty L₂ :=
  hasNorthcottProperty_congr_ringEquiv e.toRingEquiv

/-- Every algebraic number field has the Northcott property. -/
theorem hasNorthcottProperty_numberField (K : Type*) [Field K] [NumberField K] :
    HasNorthcottProperty K := by
  rw [hasNorthcottProperty_iff_absMulHeight₁]
  intro B
  refine (TauCeti.finite_setOf_absMulHeight₁_le (F := K) (finrank ℚ K) B).subset ?_
  intro α hα
  refine ⟨Algebra.IsAlgebraic.isAlgebraic α, ?_, hα⟩
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α)]
  exact Submodule.finrank_le (IntermediateField.adjoin ℚ {α}).toSubalgebra.toSubmodule

/-! ### Tôyama's divisibility for differents and relative discriminants -/

section Toyama

open scoped AdicCompletionExtension

private lemma ideal_dvd_of_forall_multiplicity_le {K : Type*} [Field K] [NumberField K]
    {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hle : ∀ w : HeightOneSpectrum (𝓞 K),
      multiplicity w.asIdeal I ≤ multiplicity w.asIdeal J) :
    I ∣ J := by
  have hsuppI := FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity I (·)
  have hsuppJ := FinitePlace.hasFiniteMulSupport_fun_pow_multiplicity J (·)
  let g : FinitePlace K → Ideal (𝓞 K) := fun w ↦
    w.maximalIdeal.asIdeal ^
      (multiplicity w.maximalIdeal.asIdeal J - multiplicity w.maximalIdeal.asIdeal I)
  have hsuppG : g.HasFiniteMulSupport := by
    refine hsuppJ.subset fun w hw ↦ ?_
    rw [Function.mem_mulSupport] at hw ⊢
    intro h1
    apply hw
    have hm0 : multiplicity w.maximalIdeal.asIdeal J = 0 := by
      by_contra hm_ne
      have hpos : 1 ≤ w.maximalIdeal.asIdeal.absNorm := by
        have h0 := Ideal.absNorm_eq_zero_iff.not.mpr w.maximalIdeal.ne_bot
        omega
      have hgt1 : 1 < w.maximalIdeal.asIdeal.absNorm := by
        have hne1 := Ideal.absNorm_eq_one_iff.not.mpr w.maximalIdeal.isMaximal.ne_top
        omega
      have hpow : (w.maximalIdeal.asIdeal ^ multiplicity w.maximalIdeal.asIdeal J).absNorm =
          w.maximalIdeal.asIdeal.absNorm ^ multiplicity w.maximalIdeal.asIdeal J :=
        map_pow Ideal.absNorm _ _
      rw [h1, Ideal.one_eq_top, Ideal.absNorm_top] at hpow
      have : 1 < w.maximalIdeal.asIdeal.absNorm ^ multiplicity w.maximalIdeal.asIdeal J :=
        one_lt_pow₀ hgt1 hm_ne
      omega
    have hdiff0 : multiplicity w.maximalIdeal.asIdeal J -
        multiplicity w.maximalIdeal.asIdeal I = 0 := by omega
    simp [g, hdiff0]
  refine ⟨∏ᶠ w : FinitePlace K, g w, ?_⟩
  conv_lhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity hJ]
  conv_rhs => rw [← FinitePlace.finprod_finitePlace_pow_multiplicity hI]
  rw [← finprod_mul_distrib hsuppI hsuppG]
  refine finprod_congr fun w ↦ ?_
  dsimp only [g]
  rw [← pow_add, Nat.add_sub_of_le (hle w.maximalIdeal)]

private lemma differentIdeal_dvd_map_of_tower_gen
    (K L L' M : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Field M] [NumberField M]
    [Algebra K L] [Algebra K L'] [Algebra K M] [Algebra L M] [Algebra L' M]
    [IsScalarTower K L M] [IsScalarTower K L' M]
    (hgen : ∀ E : IntermediateField K M,
      (∀ x : L, algebraMap L M x ∈ E) → (∀ y : L', algebraMap L' M y ∈ E) → E = ⊤) :
    differentIdeal (𝓞 L') (𝓞 M) ∣
      (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) := by
  let I : Ideal (𝓞 M) := differentIdeal (𝓞 L') (𝓞 M)
  let J : Ideal (𝓞 M) := (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M))
  have hI_ne : I ≠ ⊥ := differentIdeal_ne_bot
  have hJ_ne : J ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot differentIdeal_ne_bot
  refine ideal_dvd_of_forall_multiplicity_le hI_ne hJ_ne fun w ↦ ?_
  let u : HeightOneSpectrum (𝓞 L) := w.under (𝓞 L)
  let u' : HeightOneSpectrum (𝓞 L') := w.under (𝓞 L')
  let v : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
  have : w.asIdeal.LiesOver u.asIdeal := ⟨rfl⟩
  have : w.asIdeal.LiesOver u'.asIdeal := ⟨rfl⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hu_v : u.asIdeal.LiesOver v.asIdeal := ⟨by
    change w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) =
      (w.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M))).comap (algebraMap (𝓞 K) (𝓞 L))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]⟩
  have hu'_v : u'.asIdeal.LiesOver v.asIdeal := ⟨by
    change w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 M)) =
      (w.asIdeal.comap (algebraMap (𝓞 L') (𝓞 M))).comap (algebraMap (𝓞 K) (𝓞 L'))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]⟩
  rw [← u'.multiplicity_differentIdeal_adicCompletionIntegers (K := L') (L := M) w,
    ← w.multiplicity_map_adicCompletionIntegers (K := M) J hJ_ne]
  let m_w := IsLocalRing.maximalIdeal (w.adicCompletionIntegers M)
  let D_loc := differentIdeal (u'.adicCompletionIntegers L') (w.adicCompletionIntegers M)
  let J_loc := J.map (algebraMap (𝓞 M) (w.adicCompletionIntegers M))
  have hJ_loc_ne : J_loc ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hJ_ne
  suffices hle_loc : J_loc ≤ D_loc by
    have hdvd : m_w ^ multiplicity m_w D_loc ∣ J_loc :=
      dvd_trans (pow_multiplicity_dvd m_w D_loc) (Ideal.dvd_iff_le.mpr hle_loc)
    have hm_ne : m_w ≠ ⊥ := IsDiscreteValuationRing.not_a_field _
    have hfin := FiniteMultiplicity.of_prime_left
      (Ideal.prime_of_isPrime hm_ne (IsLocalRing.maximalIdeal.isMaximal _).isPrime) hJ_loc_ne
    exact not_lt.mp (hfin.multiplicity_lt_iff_not_dvd.not.mpr (not_not.mpr hdvd))
  obtain ⟨x₀, hx₀⟩ :=
    TauCeti.exists_integerRing_adjoin_eq_top (v.adicCompletion K) (u.adicCompletion L)
  let y : u.adicCompletionIntegers L := u.integerEquivAdicCompletionIntegers (K := L) x₀
  have hy : Algebra.adjoin (v.adicCompletionIntegers K) {y} = ⊤ :=
    v.adjoin_integerEquivAdicCompletionIntegers_eq_top u x₀ hx₀
  have hD_u : (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (u.adicCompletionIntegers L)) =
      Ideal.span {aeval y (derivative (minpoly (v.adicCompletionIntegers K) y))} := by
    rw [← v.differentIdeal_adicCompletionIntegers_eq_map (K := K) (L := L) u,
      TauCeti.differentIdeal_eq_span_aeval_derivative_minpoly
        (v.adicCompletionIntegers K) (v.adicCompletion K) (u.adicCompletion L)
        (u.adicCompletionIntegers L) y hy]
  let φ_LM : u.adicCompletionIntegers L →+* w.adicCompletionIntegers M :=
    u.adicCompletionIntegersExtension L M w
  have : IsScalarTower (𝓞 L) (𝓞 M) M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcomp_OL : (algebraMap (𝓞 M) (w.adicCompletionIntegers M)).comp (algebraMap (𝓞 L) (𝓞 M)) =
      φ_LM.comp (algebraMap (𝓞 L) (u.adicCompletionIntegers L)) :=
    RingHom.ext fun z ↦ (u.adicCompletionIntegersExtension_algebraMap L M w z).symm
  have hJ_loc_eq : J_loc =
      Ideal.span {φ_LM (aeval y (derivative (minpoly (v.adicCompletionIntegers K) y)))} := by
    dsimp only [J_loc, J]
    rw [Ideal.map_map, hcomp_OL, ← Ideal.map_map, hD_u, Ideal.map_span, Set.image_singleton]
  rw [hJ_loc_eq, Ideal.span_le, Set.singleton_subset_iff]
  let y_hat : w.adicCompletionIntegers M := φ_LM y
  let φ_KL' : v.adicCompletionIntegers K →+* u'.adicCompletionIntegers L' :=
    v.adicCompletionIntegersExtension K L' u'
  have hdiamond_field :
      ((u'.completionAlgHom (L := M) w).restrictScalars K).comp
          (v.completionAlgHom (L := L') u') =
        ((u.completionAlgHom (L := M) w).restrictScalars K).comp
          (v.completionAlgHom (L := L) u) := by
    rw [v.completionAlgHom_comp u' w, v.completionAlgHom_comp u w]
  have hdiamond_int :
      (algebraMap (u'.adicCompletionIntegers L') (w.adicCompletionIntegers M)).comp φ_KL' =
        φ_LM.comp (algebraMap (v.adicCompletionIntegers K) (u.adicCompletionIntegers L)) := by
    refine RingHom.ext fun c ↦ Subtype.ext ?_
    have hc := AlgHom.congr_fun hdiamond_field (c : v.adicCompletion K)
    dsimp only [φ_KL', φ_LM, RingHom.comp_apply, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply] at hc ⊢
    simp only [HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
      HeightOneSpectrum.coe_adicCompletionIntegersExtension,
      ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra,
      HeightOneSpectrum.algebraMap_eq_completionAlgHom]
    exact hc
  let p : (u'.adicCompletionIntegers L')[X] :=
    (minpoly (v.adicCompletionIntegers K) y).map φ_KL'
  have hp_zero : aeval y_hat p = 0 := by
    dsimp only [p, y_hat]
    rw [← map_aeval_eq_aeval_map hdiamond_int, minpoly.aeval, map_zero]
  have hp_der : φ_LM (aeval y (derivative (minpoly (v.adicCompletionIntegers K) y))) =
      aeval y_hat (derivative p) := by
    dsimp only [p, y_hat]
    rw [derivative_map, map_aeval_eq_aeval_map hdiamond_int]
  rw [hp_der]
  refine TauCeti.aeval_derivative_mem_differentIdeal_of_aeval_eq_zero
    (K := u'.adicCompletion L') (L := w.adicCompletion M) ?_ hp_zero
  -- Show that y_hat generates M_w over L'_{u'} using semilocal surjectivity.
  let y_M : w.adicCompletion M :=
    algebraMap (w.adicCompletionIntegers M) (w.adicCompletion M) y_hat
  have hy_alg : IsAlgebraic (u'.adicCompletion L') y_M :=
    Algebra.IsAlgebraic.isAlgebraic y_M
  suffices hIF : IntermediateField.adjoin (u'.adicCompletion L') {y_M} = ⊤ by
    have htop := congrArg IntermediateField.toSubalgebra hIF
    rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hy_alg,
      IntermediateField.top_toSubalgebra] at htop
  let F_ext : IntermediateField (u'.adicCompletion L') (w.adicCompletion M) :=
    IntermediateField.adjoin (u'.adicCompletion L') {y_M}
  have hL'_mem : ∀ x' : L', algebraMap M (w.adicCompletion M) (algebraMap L' M x') ∈ F_ext := by
    intro x'
    have heq : algebraMap M (w.adicCompletion M) (algebraMap L' M x') =
        algebraMap (u'.adicCompletion L') (w.adicCompletion M)
          (algebraMap L' (u'.adicCompletion L') x') := by
      rw [HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
      exact (u'.adicCompletionExtension_coe L' M w x').symm
    rw [heq]
    exact F_ext.algebraMap_mem _
  let E_K : IntermediateField K M :=
    (F_ext.toSubfield.comap (algebraMap M (w.adicCompletion M))).toIntermediateField fun k ↦ by
      change algebraMap M (w.adicCompletion M) (algebraMap K M k) ∈ F_ext
      rw [IsScalarTower.algebraMap_apply K L' M k]
      exact hL'_mem (algebraMap K L' k)
  have hL_in : ∀ x : L, algebraMap L M x ∈ E_K := by
    have hOL_in : ∀ z : 𝓞 L, algebraMap L M z ∈ E_K := by
      intro z
      have hz_mem : (algebraMap (𝓞 L) (u.adicCompletionIntegers L) z) ∈
          Algebra.adjoin (v.adicCompletionIntegers K) {y} := by
        rw [hy]; trivial
      change algebraMap M (w.adicCompletion M) (algebraMap L M z) ∈ F_ext
      have hz_coe : algebraMap M (w.adicCompletion M) (algebraMap L M z) =
          ((φ_LM (algebraMap (𝓞 L) (u.adicCompletionIntegers L) z) :
            w.adicCompletionIntegers M) : w.adicCompletion M) := by
        rw [HeightOneSpectrum.coe_adicCompletionIntegersExtension]
        exact (u.adicCompletionExtension_coe L M w z).symm
      rw [hz_coe]
      generalize algebraMap (𝓞 L) (u.adicCompletionIntegers L) z = q at hz_mem ⊢
      induction hz_mem using Algebra.adjoin_induction with
      | mem b hb =>
        rcases Set.mem_singleton_iff.mp hb with rfl
        exact IntermediateField.mem_adjoin_simple_self _ y_M
      | algebraMap r =>
        have hr := congrArg (fun q : w.adicCompletionIntegers M ↦ (q : w.adicCompletion M))
          (RingHom.congr_fun hdiamond_int.symm r)
        dsimp only [RingHom.comp_apply] at hr
        rw [hr, HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra,
          HeightOneSpectrum.coe_adicCompletionIntegersExtension,
          ← HeightOneSpectrum.algebraMap_adicCompletionExtensionAlgebra]
        exact F_ext.algebraMap_mem (φ_KL' r : u'.adicCompletion L')
      | add a b _ _ ha hb =>
        rw [map_add]
        push_cast
        exact add_mem ha hb
      | mul a b _ _ ha hb =>
        rw [map_mul]
        push_cast
        exact mul_mem ha hb
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
    rw [map_div₀]
    exact div_mem (hOL_in a) (hOL_in b)
  have hL'_in : ∀ x' : L', algebraMap L' M x' ∈ E_K := hL'_mem
  have hEK_top : E_K = ⊤ := hgen E_K hL_in hL'_in
  have hM_in_F : ∀ m : M, algebraMap M (w.adicCompletion M) m ∈ F_ext := by
    intro m
    have hm : m ∈ E_K := by rw [hEK_top]; trivial
    exact hm
  have hKv_in_F : ∀ a : v.adicCompletion K,
      algebraMap (v.adicCompletion K) (w.adicCompletion M) a ∈ F_ext := by
    intro a
    have heq : algebraMap (v.adicCompletion K) (w.adicCompletion M) a =
        algebraMap (u'.adicCompletion L') (w.adicCompletion M)
          (v.completionAlgHom (L := L') u' a) := by
      rw [HeightOneSpectrum.algebraMap_eq_completionAlgHom,
        HeightOneSpectrum.algebraMap_eq_completionAlgHom, ← v.completionAlgHom_comp u' w]
      rfl
    rw [heq]
    exact F_ext.algebraMap_mem _
  rw [eq_top_iff]
  intro z _
  classical
  have : Module.Finite (𝓞 K) (𝓞 M) := IsIntegralClosure.finite (𝓞 K) K M (𝓞 M)
  obtain ⟨ξ, hξ⟩ := v.adicCompletionSemilocalHom_surjective (K := K) (B := 𝓞 M) (L := M)
    (fun w' ↦ if h : w'.1 = w then h ▸ z else 0)
  have hz_eq : z = v.adicCompletionSemilocalHom K (𝓞 M) M ξ ⟨w, inferInstance⟩ := by
    have h1 := congrFun hξ ⟨w, inferInstance⟩
    simpa using h1.symm
  rw [hz_eq]
  refine TensorProduct.inductionOn
    (motive := fun ξ ↦ v.adicCompletionSemilocalHom K (𝓞 M) M ξ ⟨w, inferInstance⟩ ∈ F_ext) ξ
    ?_ ?_
  · intro a m
    rw [v.adicCompletionSemilocalHom_tmul]
    exact mul_mem (hKv_in_F a) (hM_in_F m)
  · intro ξ₁ ξ₂ h₁ h₂
    rw [map_add, Pi.add_apply]
    exact add_mem h₁ h₂

private lemma relDiscr_dvd_mul_pow_of_tower_gen
    (K L L' M : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Field M] [NumberField M]
    [Algebra K L] [Algebra K L'] [Algebra K M] [Algebra L M] [Algebra L' M]
    [IsScalarTower K L M] [IsScalarTower K L' M]
    (hgen : ∀ E : IntermediateField K M,
      (∀ x : L, algebraMap L M x ∈ E) → (∀ y : L', algebraMap L' M y ∈ E) → E = ⊤) :
    TauCeti.relDiscr (𝓞 K) (𝓞 M) ∣
      TauCeti.relDiscr (𝓞 K) (𝓞 L) ^ finrank L M *
        TauCeti.relDiscr (𝓞 K) (𝓞 L') ^ finrank L' M := by
  have hdvd_diff : differentIdeal (𝓞 L') (𝓞 M) ∣
      (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) :=
    differentIdeal_dvd_map_of_tower_gen K L L' M hgen
  have : IsScalarTower (𝓞 K) (𝓞 L) (𝓞 M) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      Subtype.ext (IsScalarTower.algebraMap_apply K L M (x : K))
  have : IsScalarTower (𝓞 K) (𝓞 L') (𝓞 M) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      Subtype.ext (IsScalarTower.algebraMap_apply K L' M (x : K))
  have hmul_diff : differentIdeal (𝓞 K) (𝓞 M) =
      differentIdeal (𝓞 L') (𝓞 M) *
        (differentIdeal (𝓞 K) (𝓞 L')).map (algebraMap (𝓞 L') (𝓞 M)) :=
    differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 L') (𝓞 M)
  have hdvd_prod : differentIdeal (𝓞 K) (𝓞 M) ∣
      (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 M)) *
        (differentIdeal (𝓞 K) (𝓞 L')).map (algebraMap (𝓞 L') (𝓞 M)) := by
    rw [hmul_diff]
    exact mul_dvd_mul_right hdvd_diff _
  have hnorm_dvd := map_dvd (Ideal.relNorm (𝓞 K)) hdvd_prod
  rw [← TauCeti.relDiscr_def (A := 𝓞 K) (B := 𝓞 M), map_mul,
    ← Ideal.relNorm_relNorm (𝓞 K) (𝓞 L), Ideal.relNorm_algebraMap (𝓞 M), map_pow,
    ← TauCeti.relDiscr_def (A := 𝓞 K) (B := 𝓞 L),
    ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 M) M,
    ← Ideal.relNorm_relNorm (𝓞 K) (𝓞 L'), Ideal.relNorm_algebraMap (𝓞 M), map_pow,
    ← TauCeti.relDiscr_def (A := 𝓞 K) (B := 𝓞 L'),
    ← IsFractionRing.finrank_eq (𝓞 L') L' (𝓞 M) M] at hnorm_dvd
  exact hnorm_dvd

/-- In any compositum $LL'$ of finite extensions $L / K$ and $L' / K$ of a number field $K$,
the relative different $\delta_{LL'/L'}$ divides the extended different
$\delta_{L/K}\mathcal{O}_{LL'}$. -/
theorem differentIdeal_compositum_dvd_map {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (L L' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K L'] :
    let ML' := IntermediateField.extendScalars (le_sup_right : L' ≤ L ⊔ L')
    differentIdeal (𝓞 L') (𝓞 ML') ∣
      (differentIdeal (𝓞 K) (𝓞 L)).map
        (RingOfIntegers.mapRingHom
          ((IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ L')).toRingHom : L →+* ML')) := by
  intro ML'
  let iL : L →ₐ[K] ML' := IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ L')
  let _ : Algebra L ML' := iL.toRingHom.toAlgebra
  have : IsScalarTower K L ML' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  change differentIdeal (𝓞 L') (𝓞 ML') ∣
    (differentIdeal (𝓞 K) (𝓞 L)).map (algebraMap (𝓞 L) (𝓞 ML'))
  refine differentIdeal_dvd_map_of_tower_gen K L L' ML' fun E hEL hEL' ↦ ?_
  rw [eq_top_iff]
  intro m _
  let E_Ω : IntermediateField K Ω := E.map (L ⊔ L').val
  have hsup : L ⊔ L' ≤ E_Ω := by
    refine sup_le ?_ ?_
    · intro x hx
      exact ⟨algebraMap L ML' ⟨x, hx⟩, hEL ⟨x, hx⟩, rfl⟩
    · intro y hy
      exact ⟨algebraMap L' ML' ⟨y, hy⟩, hEL' ⟨y, hy⟩, rfl⟩
  obtain ⟨e, heE, he_eq⟩ := hsup m.2
  have hm_eq : m = e := Subtype.ext he_eq.symm
  exact hm_eq ▸ heE

/-- **Tôyama's divisibility lemma**: for any number field $K$ and any two finite extensions
$L / K$ and $L' / K$ inside an ambient $K$-field $\Omega$, the relative discriminant of the
compositum $LL' / K$ divides $D_{L/K}^{[LL':L]} \cdot D_{L'/K}^{[LL':L']}$. -/
theorem relDiscr_compositum_dvd_mul_pow {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [Algebra K Ω] (L L' : IntermediateField K Ω)
    [FiniteDimensional K L] [FiniteDimensional K L'] :
    TauCeti.relDiscr (𝓞 K) (𝓞 ↥(L ⊔ L')) ∣
      TauCeti.relDiscr (𝓞 K) (𝓞 L) ^
          finrank L ↥(IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ L')) *
        TauCeti.relDiscr (𝓞 K) (𝓞 L') ^
          finrank L' ↥(IntermediateField.extendScalars (le_sup_right : L' ≤ L ⊔ L')) := by
  let M_K : IntermediateField K Ω := L ⊔ L'
  let iL : L →ₐ[K] M_K := IntermediateField.inclusion le_sup_left
  let iL' : L' →ₐ[K] M_K := IntermediateField.inclusion le_sup_right
  let _ : Algebra L M_K := iL.toRingHom.toAlgebra
  let _ : Algebra L' M_K := iL'.toRingHom.toAlgebra
  have : IsScalarTower K L M_K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L' M_K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine relDiscr_dvd_mul_pow_of_tower_gen K L L' M_K fun E hEL hEL' ↦ ?_
  rw [eq_top_iff]
  intro m _
  let E_Ω : IntermediateField K Ω := E.map (L ⊔ L').val
  have hsup : L ⊔ L' ≤ E_Ω := by
    refine sup_le ?_ ?_
    · intro x hx
      exact ⟨algebraMap L M_K ⟨x, hx⟩, hEL ⟨x, hx⟩, rfl⟩
    · intro y hy
      exact ⟨algebraMap L' M_K ⟨y, hy⟩, hEL' ⟨y, hy⟩, rfl⟩
  obtain ⟨e, heE, he_eq⟩ := hsup m.2
  have hm_eq : m = e := Subtype.ext he_eq.symm
  exact hm_eq ▸ heE

/-- Norm bound deduced from Tôyama's divisibility lemma for extensions $M / E$ and $F / E$ inside
an ambient $\mathbb{Q}$-field $\Omega$. -/
theorem absNorm_relDiscr_compositum_le {Ω : Type*} [Field Ω] [CharZero Ω]
    {E M F : IntermediateField ℚ Ω} (hEM : E ≤ M) (hEF : E ≤ F)
    [FiniteDimensional ℚ E] [FiniteDimensional ℚ M] [FiniteDimensional ℚ F] :
    (Ideal.absNorm
      (TauCeti.relDiscr (𝓞 E)
        (𝓞 ↥(IntermediateField.extendScalars (le_trans hEM le_sup_left : E ≤ M ⊔ F)))) : ℕ) ≤
      Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 ↥(IntermediateField.extendScalars hEM))) ^
          finrank M ↥(IntermediateField.extendScalars (le_sup_left : M ≤ M ⊔ F)) *
        Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 ↥(IntermediateField.extendScalars hEF))) ^
          finrank F ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) := by
  let M_E : IntermediateField E Ω := IntermediateField.extendScalars hEM
  let F_E : IntermediateField E Ω := IntermediateField.extendScalars hEF
  have hsup_eq : IntermediateField.extendScalars (le_trans hEM le_sup_left : E ≤ M ⊔ F) =
      M_E ⊔ F_E :=
    (IntermediateField.extendScalars_sup hEM hEF).symm
  have hdvd := relDiscr_compositum_dvd_mul_pow M_E F_E
  have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  rw [map_mul, map_pow, map_pow] at hnorm_dvd
  have hpos : 0 < Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 M_E)) ^
        finrank M_E ↥(IntermediateField.extendScalars (le_sup_left : M_E ≤ M_E ⊔ F_E)) *
      Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 F_E)) ^
        finrank F_E ↥(IntermediateField.extendScalars (le_sup_right : F_E ≤ M_E ⊔ F_E)) :=
    mul_pos (pow_pos (one_le_absNorm_relDiscr E M_E) _)
      (pow_pos (one_le_absNorm_relDiscr E F_E) _)
  have hle_nat := Nat.le_of_dvd hpos hnorm_dvd
  have htoSub : (M_E ⊔ F_E).toSubfield = (M ⊔ F).toSubfield := by
    rw [← hsup_eq, IntermediateField.extendScalars_toSubfield]
  have hdegM : finrank M_E ↥(IntermediateField.extendScalars (le_sup_left : M_E ≤ M_E ⊔ F_E)) =
      finrank M ↥(IntermediateField.extendScalars (le_sup_left : M ≤ M ⊔ F)) := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le,
      ← IntermediateField.relfinrank_eq_finrank_of_le]
    exact IntermediateField.relfinrank_eq_relfinrank_of_toSubfield_eq
      (IntermediateField.extendScalars_toSubfield hEM) htoSub
  have hdegF : finrank F_E ↥(IntermediateField.extendScalars (le_sup_right : F_E ≤ M_E ⊔ F_E)) =
      finrank F ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le,
      ← IntermediateField.relfinrank_eq_finrank_of_le]
    exact IntermediateField.relfinrank_eq_relfinrank_of_toSubfield_eq
      (IntermediateField.extendScalars_toSubfield hEF) htoSub
  have hlhs : Ideal.absNorm
      (TauCeti.relDiscr (𝓞 E)
        (𝓞 ↥(IntermediateField.extendScalars (le_trans hEM le_sup_left : E ≤ M ⊔ F)))) =
      Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 ↥(M_E ⊔ F_E))) := by
    have haux : ∀ {A B : IntermediateField E Ω} (hAB : A = B)
        [FiniteDimensional E A] [FiniteDimensional E B],
        Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 A)) =
          Ideal.absNorm (TauCeti.relDiscr (𝓞 E) (𝓞 B)) := by
      rintro A _ rfl _ _
      exact rfl
    exact haux hsup_eq
  rw [hlhs, ← hdegM, ← hdegF]
  exact hle_nat

end Toyama

/-! ### Widmer's invariants $\gamma_M(F)$, $\gamma(M / K)$, and $\gamma'(M / K)$ -/

/-- Widmer's normalized relative discriminant quantity
$\gamma_M(F) = \mathrm{N}_{F/\mathbb{Q}}(D_{MF/F})^{1 / ([MF:\mathbb{Q}][MF:F])}$
for finite extensions $M, F$ of $\mathbb{Q}$ in an ambient characteristic-zero field $\Omega$
(defaulting to $1$ if either $M$ or $F$ is infinite over $\mathbb{Q}$). -/
noncomputable def widmerGammaAux {Ω : Type*} [Field Ω] [CharZero Ω]
    (M F : IntermediateField ℚ Ω) : ℝ := by
  classical
  exact if h : FiniteDimensional ℚ M ∧ FiniteDimensional ℚ F then
    have : FiniteDimensional ℚ M := h.1
    have : FiniteDimensional ℚ F := h.2
    let MF := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
    (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 MF)) : ℝ) ^
      (1 / ((finrank ℚ MF * finrank F MF : ℕ) : ℝ))
  else 1

@[simp]
theorem widmerGammaAux_apply {Ω : Type*} [Field Ω] [CharZero Ω]
    (M F : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] [FiniteDimensional ℚ F] :
    widmerGammaAux M F =
      let MF := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
      (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 MF)) : ℝ) ^
        (1 / ((finrank ℚ MF * finrank F MF : ℕ) : ℝ)) := by
  rw [widmerGammaAux]
  split_ifs with h
  · rfl
  · exact (h ⟨‹_›, ‹_›⟩).elim

theorem widmerGammaAux_eq_one_of_not_finiteDimensional {Ω : Type*} [Field Ω] [CharZero Ω]
    {M F : IntermediateField ℚ Ω} (h : ¬ (FiniteDimensional ℚ M ∧ FiniteDimensional ℚ F)) :
    widmerGammaAux M F = 1 := by
  rw [widmerGammaAux]
  split_ifs with h'
  · exact (h h').elim
  · rfl

theorem one_le_widmerGammaAux {Ω : Type*} [Field Ω] [CharZero Ω]
    (M F : IntermediateField ℚ Ω) :
    1 ≤ widmerGammaAux M F := by
  by_cases h : FiniteDimensional ℚ M ∧ FiniteDimensional ℚ F
  · obtain ⟨_, _⟩ := h
    rw [widmerGammaAux_apply]
    let MF := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
    have hnorm : (1 : ℝ) ≤ Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 MF)) := by
      exact_mod_cast one_le_absNorm_relDiscr F MF
    exact Real.one_le_rpow hnorm (by positivity)
  · rw [widmerGammaAux_eq_one_of_not_finiteDimensional h]

theorem widmerGammaAux_pos {Ω : Type*} [Field Ω] [CharZero Ω]
    (M F : IntermediateField ℚ Ω) :
    0 < widmerGammaAux M F :=
  zero_lt_one.trans_le (one_le_widmerGammaAux M F)

/-- Expressing $\gamma_M(F)$ as a quotient of roots of absolute discriminants:
$\gamma_M(F) = |\Delta_{MF}|^{1 / ([MF:\mathbb{Q}][MF:F])} / |\Delta_F|^{1 / [MF:\mathbb{Q}]}$. -/
theorem widmerGammaAux_eq_discr_div {Ω : Type*} [Field Ω] [CharZero Ω]
    (M F : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] [FiniteDimensional ℚ F] :
    let MF := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
    widmerGammaAux M F =
      |(discr ↥(M ⊔ F) : ℝ)| ^ (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) /
        |(discr F : ℝ)| ^ (1 / (finrank ℚ ↥(M ⊔ F) : ℝ)) := by
  intro MF
  rw [widmerGammaAux_apply]
  have htower := abs_discr_eq_pow_mul_absNorm_relDiscr F MF
  have hdiscr_MF : discr MF = discr ↥(M ⊔ F) := rfl
  have hfin_MF : finrank ℚ MF = finrank ℚ ↥(M ⊔ F) := rfl
  rw [hdiscr_MF] at htower
  have hposF : 0 < |(discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hn : (0 : ℝ) < finrank ℚ ↥(M ⊔ F) := Nat.cast_pos.mpr finrank_pos
  have hd : (0 : ℝ) < finrank F MF := Nat.cast_pos.mpr finrank_pos
  rw [eq_div_iff (Real.rpow_pos_of_pos hposF _).ne']
  calc (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 MF)) : ℝ) ^
          (1 / ((finrank ℚ MF * finrank F MF : ℕ) : ℝ)) *
          |(discr F : ℝ)| ^ (1 / (finrank ℚ ↥(M ⊔ F) : ℝ))
      = (Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 MF)) : ℝ) ^
          (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) *
          (|(discr F : ℝ)| ^ finrank F MF) ^
            (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) := by
        rw [hfin_MF]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hposF.le]
        congr 1
        push_cast
        field_simp [hn.ne', hd.ne']
    _ = (|(discr F : ℝ)| ^ finrank F MF *
          Ideal.absNorm (TauCeti.relDiscr (𝓞 F) (𝓞 MF))) ^
          (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) := by
        rw [mul_comm, ← Real.mul_rpow (by positivity) (by positivity)]
    _ = |(discr ↥(M ⊔ F) : ℝ)| ^
          (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) := by
        rw [← htower]

/-- Specialization of `widmerGammaAux_eq_discr_div` to a subfield $E \subseteq M$, where
$ME = M$. -/
theorem widmerGammaAux_eq_discr_div_of_le {Ω : Type*} [Field Ω] [CharZero Ω]
    {M E : IntermediateField ℚ Ω} (hEM : E ≤ M)
    [FiniteDimensional ℚ E] [FiniteDimensional ℚ M] :
    widmerGammaAux M E =
      |(discr M : ℝ)| ^
          (1 / ((finrank ℚ M * finrank E ↥(IntermediateField.extendScalars hEM) : ℕ) : ℝ)) /
        |(discr E : ℝ)| ^ (1 / (finrank ℚ M : ℝ)) := by
  rw [widmerGammaAux_eq_discr_div M E]
  have hsup : M ⊔ E = M := sup_eq_left.mpr hEM
  let e : ↥(M ⊔ E) ≃ₐ[ℚ] M := IntermediateField.equivOfEq hsup
  have hdiscr : discr ↥(M ⊔ E) = discr M :=
    discr_eq_discr_of_algEquiv _ e
  have hfin1 : finrank ℚ ↥(M ⊔ E) = finrank ℚ M := e.toLinearEquiv.finrank_eq
  have hfin2 : finrank E ↥(IntermediateField.extendScalars (le_sup_right : E ≤ M ⊔ E)) =
      finrank E ↥(IntermediateField.extendScalars hEM) := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le,
      ← IntermediateField.relfinrank_eq_finrank_of_le, hsup]
  rw [hdiscr, hfin1, hfin2]

theorem widmerGammaAux_eq_one_of_le {Ω : Type*} [Field Ω] [CharZero Ω]
    {M F : IntermediateField ℚ Ω} (hMF : M ≤ F) :
    widmerGammaAux M F = 1 := by
  by_cases hF : FiniteDimensional ℚ F
  · have : FiniteDimensional ℚ M := finiteDimensional_of_le_intermediateField hMF
    rw [widmerGammaAux_eq_discr_div M F]
    have hsup : M ⊔ F = F := sup_eq_right.mpr hMF
    let e : ↥(M ⊔ F) ≃ₐ[ℚ] F := IntermediateField.equivOfEq hsup
    have hdiscr : discr ↥(M ⊔ F) = discr F :=
      discr_eq_discr_of_algEquiv _ e
    have hfin1 : finrank ℚ ↥(M ⊔ F) = finrank ℚ F := e.toLinearEquiv.finrank_eq
    have hfin2 : finrank F ↥(IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)) = 1 := by
      rw [← IntermediateField.relfinrank_eq_finrank_of_le]
      exact IntermediateField.relfinrank_eq_one_of_le (sup_le hMF le_rfl)
    have hpos_d : 0 < |(discr F : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
    rw [hdiscr, hfin1, hfin2, mul_one]
    exact div_self (Real.rpow_pos_of_pos hpos_d _).ne'
  · exact widmerGammaAux_eq_one_of_not_finiteDimensional fun h ↦ hF h.2

@[simp]
theorem widmerGammaAux_self {Ω : Type*} [Field Ω] [CharZero Ω]
    (M : IntermediateField ℚ Ω) :
    widmerGammaAux M M = 1 :=
  widmerGammaAux_eq_one_of_le le_rfl

/-- Uniform upper bound $\gamma_M(F) \le |\Delta_M|$ valid for every $F$, proved via Tôyama's
divisibility lemma over $\mathbb{Q}$. -/
theorem widmerGammaAux_le_abs_discr {Ω : Type*} [Field Ω] [CharZero Ω]
    (M F : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] :
    widmerGammaAux M F ≤ |(discr M : ℝ)| := by
  have h1_le_M : 1 ≤ |(discr M : ℝ)| := by
    have hne : discr M ≠ 0 := discr_ne_zero M
    exact_mod_cast Int.one_le_abs hne
  by_cases hF : FiniteDimensional ℚ F
  · rw [widmerGammaAux_eq_discr_div M F]
    let MF := IntermediateField.extendScalars (le_sup_right : F ≤ M ⊔ F)
    let MF_M := IntermediateField.extendScalars (le_sup_left : M ≤ M ⊔ F)
    have hdvd := relDiscr_compositum_dvd_mul_pow M F
    have hnorm_dvd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
    rw [map_mul, map_pow, map_pow] at hnorm_dvd
    have habs_MF : |(discr ↥(M ⊔ F) : ℝ)| =
        Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 ↥(M ⊔ F))) := by
      have h := abs_discr_eq_pow_mul_absNorm_relDiscr ℚ ↥(M ⊔ F)
      simpa [Rat.numberField_discr] using h
    have habs_M : |(discr M : ℝ)| =
        Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 M)) := by
      have h := abs_discr_eq_pow_mul_absNorm_relDiscr ℚ M
      simpa [Rat.numberField_discr] using h
    have habs_F : |(discr F : ℝ)| =
        Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) := by
      have h := abs_discr_eq_pow_mul_absNorm_relDiscr ℚ F
      simpa [Rat.numberField_discr] using h
    have hpos_rhs : 0 < Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 M)) ^ finrank M MF_M *
        Ideal.absNorm (TauCeti.relDiscr (𝓞 ℚ) (𝓞 F)) ^ finrank F MF :=
      mul_pos (pow_pos (one_le_absNorm_relDiscr ℚ M) _)
        (pow_pos (one_le_absNorm_relDiscr ℚ F) _)
    have hle_discr : |(discr ↥(M ⊔ F) : ℝ)| ≤
        |(discr M : ℝ)| ^ finrank M MF_M * |(discr F : ℝ)| ^ finrank F MF := by
      rw [habs_MF, habs_M, habs_F]
      exact_mod_cast Nat.le_of_dvd hpos_rhs hnorm_dvd
    have hposF : 0 < |(discr F : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
    have hn_nat : 0 < finrank ℚ ↥(M ⊔ F) := finrank_pos
    have hd_nat : 0 < finrank F MF := finrank_pos
    have hn : (0 : ℝ) < finrank ℚ ↥(M ⊔ F) := Nat.cast_pos.mpr hn_nat
    have hd : (0 : ℝ) < finrank F MF := Nat.cast_pos.mpr hd_nat
    have hprod_pos : (0 : ℝ) < ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (mul_pos hn_nat hd_nat)
    calc |(discr ↥(M ⊔ F) : ℝ)| ^ (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) /
            |(discr F : ℝ)| ^ (1 / (finrank ℚ ↥(M ⊔ F) : ℝ))
        ≤ (|(discr M : ℝ)| ^ finrank M MF_M * |(discr F : ℝ)| ^ finrank F MF) ^
              (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) /
            |(discr F : ℝ)| ^ (1 / (finrank ℚ ↥(M ⊔ F) : ℝ)) := by
          exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hle_discr (by positivity))
            (by positivity)
      _ = |(discr M : ℝ)| ^
            ((finrank M MF_M : ℝ) / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast |(discr M : ℝ)|, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast |(discr F : ℝ)|, ← Real.rpow_mul hposF.le]
          have hexpF : (finrank F MF : ℝ) *
              (1 / ((finrank ℚ ↥(M ⊔ F) * finrank F MF : ℕ) : ℝ)) =
              1 / (finrank ℚ ↥(M ⊔ F) : ℝ) := by
            push_cast; field_simp [hn.ne', hd.ne']
          rw [hexpF, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hposF _).ne', mul_one_div]
      _ ≤ |(discr M : ℝ)| ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le h1_le_M ?_
          rw [div_le_one hprod_pos]
          have hmul : finrank ℚ M * finrank M MF_M = finrank ℚ ↥(M ⊔ F) := by
            dsimp only [MF_M]
            rw [← IntermediateField.relfinrank_eq_finrank_of_le]
            exact IntermediateField.finrank_bot_mul_relfinrank le_sup_left
          have hle1 : finrank M MF_M ≤ finrank ℚ ↥(M ⊔ F) := by
            rw [← hmul]
            exact Nat.le_mul_of_pos_left _ finrank_pos
          have hle2 : finrank ℚ ↥(M ⊔ F) ≤ finrank ℚ ↥(M ⊔ F) * finrank F MF :=
            Nat.le_mul_of_pos_right _ hd_nat
          exact_mod_cast hle1.trans hle2
      _ = |(discr M : ℝ)| := Real.rpow_one _
  · rw [widmerGammaAux_eq_one_of_not_finiteDimensional fun h ↦ hF h.2]
    exact h1_le_M

/-- Widmer's supremum invariant
$\gamma(M / K) = \sup_{F / K\text{ finite}} \gamma_M(F)$ over all finite extensions $F$ of
$\mathbb{Q}$ containing $K$ inside $\Omega$. -/
noncomputable def widmerGamma {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) : ℝ :=
  sSup {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ FiniteDimensional ℚ F ∧
    widmerGammaAux M F = x}

theorem widmerGamma_def {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) :
    widmerGamma K M =
      sSup {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ FiniteDimensional ℚ F ∧
        widmerGammaAux M F = x} := by
  rfl

/-- The restricted supremum invariant
$\gamma'(M / K) = \sup_{K \subseteq F \subseteq M} \gamma_M(F)$ over intermediate fields $F$
between $K$ and $M$. -/
noncomputable def widmerGammaSub {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) : ℝ :=
  sSup {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ F ≤ M ∧ FiniteDimensional ℚ F ∧
    widmerGammaAux M F = x}

theorem widmerGammaSub_def {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) :
    widmerGammaSub K M =
      sSup {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ F ≤ M ∧ FiniteDimensional ℚ F ∧
        widmerGammaAux M F = x} := by
  rfl

theorem bddAbove_widmerGammaSet {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] :
    BddAbove {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ FiniteDimensional ℚ F ∧
      widmerGammaAux M F = x} := by
  refine ⟨|(discr M : ℝ)|, ?_⟩
  rintro _ ⟨F, -, -, rfl⟩
  exact widmerGammaAux_le_abs_discr M F

theorem bddAbove_widmerGammaSubSet {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) [FiniteDimensional ℚ M] :
    BddAbove {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ F ≤ M ∧ FiniteDimensional ℚ F ∧
      widmerGammaAux M F = x} := by
  refine (bddAbove_widmerGammaSet K M).mono ?_
  rintro _ ⟨F, hKF, -, hFD, rfl⟩
  exact ⟨F, hKF, hFD, rfl⟩

theorem nonempty_widmerGammaSet {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) [hK : FiniteDimensional ℚ K] :
    {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ FiniteDimensional ℚ F ∧
      widmerGammaAux M F = x}.Nonempty :=
  ⟨widmerGammaAux M K, K, le_rfl, hK, rfl⟩

theorem nonempty_widmerGammaSubSet {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) [hM : FiniteDimensional ℚ M] :
    {x : ℝ | ∃ F : IntermediateField ℚ Ω, K ≤ F ∧ F ≤ M ∧ FiniteDimensional ℚ F ∧
      widmerGammaAux M F = x}.Nonempty :=
  ⟨widmerGammaAux M M, M, hKM, le_rfl, hM, rfl⟩

theorem le_widmerGamma {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M F : IntermediateField ℚ Ω} (hKF : K ≤ F) [FiniteDimensional ℚ M]
    [hF : FiniteDimensional ℚ F] :
    widmerGammaAux M F ≤ widmerGamma K M :=
  le_csSup (bddAbove_widmerGammaSet K M) ⟨F, hKF, hF, rfl⟩

theorem widmerGamma_le_iff {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [FiniteDimensional ℚ M] {B : ℝ} :
    widmerGamma K M ≤ B ↔
      ∀ F : IntermediateField ℚ Ω, K ≤ F → FiniteDimensional ℚ F → widmerGammaAux M F ≤ B := by
  rw [widmerGamma_def, csSup_le_iff (bddAbove_widmerGammaSet K M) (nonempty_widmerGammaSet K M)]
  constructor
  · intro h F hKF hFD
    exact h _ ⟨F, hKF, hFD, rfl⟩
  · rintro h _ ⟨F, hKF, hFD, rfl⟩
    exact h F hKF hFD

theorem le_widmerGammaSub {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M F : IntermediateField ℚ Ω} (hKF : K ≤ F) (hFM : F ≤ M) [FiniteDimensional ℚ M] :
    widmerGammaAux M F ≤ widmerGammaSub K M := by
  have hF : FiniteDimensional ℚ F := finiteDimensional_of_le_intermediateField hFM
  exact le_csSup (bddAbove_widmerGammaSubSet K M) ⟨F, hKF, hFM, hF, rfl⟩

theorem widmerGammaSub_le_iff {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) [FiniteDimensional ℚ M] {B : ℝ} :
    widmerGammaSub K M ≤ B ↔
      ∀ F : IntermediateField ℚ Ω, K ≤ F → F ≤ M → widmerGammaAux M F ≤ B := by
  rw [widmerGammaSub_def,
    csSup_le_iff (bddAbove_widmerGammaSubSet K M) (nonempty_widmerGammaSubSet hKM)]
  constructor
  · intro h F hKF hFM
    have hFD : FiniteDimensional ℚ F := finiteDimensional_of_le_intermediateField hFM
    exact h _ ⟨F, hKF, hFM, hFD, rfl⟩
  · rintro h _ ⟨F, hKF, hFM, -, rfl⟩
    exact h F hKF hFM

theorem widmerGammaSub_le_widmerGamma {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) [FiniteDimensional ℚ M] :
    widmerGammaSub K M ≤ widmerGamma K M := by
  rw [widmerGammaSub_le_iff hKM]
  intro F hKF hFM
  have : FiniteDimensional ℚ F := finiteDimensional_of_le_intermediateField hFM
  exact le_widmerGamma hKF

theorem one_le_widmerGammaSub {Ω : Type*} [Field Ω] [CharZero Ω]
    {K M : IntermediateField ℚ Ω} (hKM : K ≤ M) [FiniteDimensional ℚ M] :
    1 ≤ widmerGammaSub K M :=
  (one_le_widmerGammaAux M M).trans (le_widmerGammaSub hKM le_rfl)

theorem one_le_widmerGamma {Ω : Type*} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) [FiniteDimensional ℚ K] [FiniteDimensional ℚ M] :
    1 ≤ widmerGamma K M :=
  (one_le_widmerGammaAux M K).trans (le_widmerGamma le_rfl)

/-! ### Finite subextensions and cofinite $\liminf$ invariants -/

/-- The type of number fields $M$ satisfying $K \subseteq M \subseteq L$ inside $\Omega$. When
$L / \mathbb{Q}$ is infinite, every such $M$ satisfies $M \subsetneq L$. -/
abbrev FiniteSubextension {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) : Type _ :=
  {M : IntermediateField ℚ Ω // K ≤ M ∧ M ≤ L ∧ FiniteDimensional ℚ M}

section FiniteSubextension

variable {Ω : Type*} [Field Ω] [CharZero Ω] {K L : IntermediateField ℚ Ω}

theorem FiniteSubextension.le_left (M : FiniteSubextension K L) : K ≤ M.1 := M.2.1

theorem FiniteSubextension.le_right (M : FiniteSubextension K L) : M.1 ≤ L := M.2.2.1

theorem FiniteSubextension.instFiniteDimensional (M : FiniteSubextension K L) :
    FiniteDimensional ℚ M.1 :=
  M.2.2.2

scoped instance instFiniteDimensionalFiniteSubextension (M : FiniteSubextension K L) :
    FiniteDimensional ℚ M.1 :=
  M.2.2.2

theorem FiniteSubextension.lt_right (M : FiniteSubextension K L)
    (hL : ¬ FiniteDimensional ℚ L) : M.1 < L :=
  lt_of_le_of_ne M.le_right fun heq ↦ hL (heq ▸ M.instFiniteDimensional)

end FiniteSubextension

/-- For any number field $K \subseteq L$ and infinite algebraic extension $L / \mathbb{Q}$, there
are infinitely many number fields $M$ with $K \subseteq M \subset L$. -/
theorem infinite_finiteSubextension {Ω : Type*} [Field Ω] [CharZero Ω]
    {K L : IntermediateField ℚ Ω} (hKL : K ≤ L) [FiniteDimensional ℚ K]
    [Algebra.IsAlgebraic ℚ L] (hL_inf : ¬ FiniteDimensional ℚ L) :
    Infinite (FiniteSubextension K L) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  classical
  let _ := Fintype.ofFinite (FiniteSubextension K L)
  have hsup_eq : (Finset.univ.sup fun M : FiniteSubextension K L ↦ M.1) = L := by
    apply le_antisymm
    · exact Finset.sup_le fun M _ ↦ M.le_right
    · intro x hx
      let xL : ↥L := ⟨x, hx⟩
      have hx_alg : IsAlgebraic ℚ xL := Algebra.IsAlgebraic.isAlgebraic xL
      have hx_Ω : IsAlgebraic ℚ x := by
        obtain ⟨p, hp0, hp⟩ := hx_alg
        refine ⟨p, hp0, ?_⟩
        have hmap := congrArg L.val hp
        rwa [← aeval_algHom_apply, map_zero] at hmap
      let F_x : IntermediateField ℚ Ω := K ⊔ IntermediateField.adjoin ℚ {x}
      have hFx_le : F_x ≤ L :=
        sup_le hKL (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx))
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
        IntermediateField.adjoin.finiteDimensional hx_Ω.isIntegral
      have hFx_fd : FiniteDimensional ℚ F_x := inferInstance
      let M_x : FiniteSubextension K L := ⟨F_x, le_sup_left, hFx_le, hFx_fd⟩
      have hx_Mx : x ∈ M_x.1 :=
        (le_sup_right : IntermediateField.adjoin ℚ {x} ≤ F_x)
          (IntermediateField.mem_adjoin_simple_self ℚ x)
      exact (Finset.le_sup (f := fun M : FiniteSubextension K L ↦ M.1)
        (Finset.mem_univ M_x)) hx_Mx
  have hfd_sup : FiniteDimensional ℚ ↥(Finset.univ.sup fun M : FiniteSubextension K L ↦ M.1) := by
    refine Finset.induction_on (Finset.univ : Finset (FiniteSubextension K L)) ?_ ?_
    · rw [Finset.sup_empty]
      infer_instance
    · intro M s _ ih
      rw [Finset.sup_insert]
      exact IntermediateField.finiteDimensional_sup M.1 (s.sup fun N ↦ N.1)
  rw [hsup_eq] at hfd_sup
  exact hL_inf hfd_sup

/-- Widmer's cofinite lower limit $\liminf_{K \subseteq M \subset L} \gamma(M / K)$ in
$\overline{\mathbb{R}}$. -/
noncomputable def widmerLiminf {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) : EReal :=
  Filter.liminf (fun M : FiniteSubextension K L ↦ (widmerGamma K M.1 : EReal)) Filter.cofinite

theorem widmerLiminf_def {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) :
    widmerLiminf K L =
      Filter.liminf (fun M : FiniteSubextension K L ↦ (widmerGamma K M.1 : EReal))
        Filter.cofinite := by
  rfl

/-- The restricted cofinite lower limit $\liminf_{K \subseteq M \subset L} \gamma'(M / K)$ in
$\overline{\mathbb{R}}$. -/
noncomputable def widmerSubLiminf {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) : EReal :=
  Filter.liminf (fun M : FiniteSubextension K L ↦ (widmerGammaSub K M.1 : EReal)) Filter.cofinite

theorem widmerSubLiminf_def {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) :
    widmerSubLiminf K L =
      Filter.liminf (fun M : FiniteSubextension K L ↦ (widmerGammaSub K M.1 : EReal))
        Filter.cofinite := by
  rfl

private lemma ereal_liminf_cofinite_eq_top_iff {ι : Type*} (g : ι → ℝ) :
    Filter.liminf (fun i : ι ↦ (g i : EReal)) Filter.cofinite = ⊤ ↔
      ∀ B : ℝ, {i : ι | g i ≤ B}.Finite := by
  rw [Filter.liminf_eq]
  constructor
  · intro htop B
    have hlt : ((B + 1 : ℝ) : EReal) <
        sSup {a : EReal | ∀ᶠ i in Filter.cofinite, a ≤ (g i : EReal)} := by
      rw [htop]
      exact EReal.coe_lt_top (B + 1)
    obtain ⟨a, ha_ev, hBa⟩ := lt_sSup_iff.mp hlt
    change ∀ᶠ i in Filter.cofinite, a ≤ (g i : EReal) at ha_ev
    rw [Filter.eventually_cofinite] at ha_ev
    refine ha_ev.subset fun i hi ↦ ?_
    intro ha_le
    have hgi : (g i : EReal) ≤ (B : EReal) := EReal.coe_le_coe_iff.mpr hi
    have hlt1 : (B : EReal) < ((B + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    exact not_lt_of_ge ha_le ((hgi.trans_lt hlt1).trans hBa)
  · intro hfin
    rw [eq_top_iff]
    refine le_of_forall_lt fun x hx ↦ ?_
    cases x with
    | bot =>
      have hmem : ((0 : ℝ) : EReal) ∈
          {a : EReal | ∀ᶠ i in Filter.cofinite, a ≤ (g i : EReal)} := by
        change ∀ᶠ i in Filter.cofinite, ((0 : ℝ) : EReal) ≤ (g i : EReal)
        rw [Filter.eventually_cofinite]
        exact (hfin 0).subset fun i hi ↦ le_of_not_ge fun hle ↦ hi (EReal.coe_le_coe_iff.mpr hle)
      exact (EReal.bot_lt_coe 0).trans_le (le_sSup hmem)
    | coe r =>
      have hmem : ((r + 1 : ℝ) : EReal) ∈
          {a : EReal | ∀ᶠ i in Filter.cofinite, a ≤ (g i : EReal)} := by
        change ∀ᶠ i in Filter.cofinite, ((r + 1 : ℝ) : EReal) ≤ (g i : EReal)
        rw [Filter.eventually_cofinite]
        exact (hfin (r + 1)).subset fun i hi ↦
          le_of_not_ge fun hle ↦ hi (EReal.coe_le_coe_iff.mpr hle)
      have hlt1 : (r : EReal) < ((r + 1 : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.mpr (by linarith)
      exact hlt1.trans_le (le_sSup hmem)
    | top => exact (lt_irrefl ⊤ hx).elim

@[simp]
theorem widmerLiminf_eq_top_iff {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) :
    widmerLiminf K L = ⊤ ↔
      ∀ B : ℝ, {M : FiniteSubextension K L | widmerGamma K M.1 ≤ B}.Finite :=
  ereal_liminf_cofinite_eq_top_iff _

@[simp]
theorem widmerSubLiminf_eq_top_iff {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) :
    widmerSubLiminf K L = ⊤ ↔
      ∀ B : ℝ, {M : FiniteSubextension K L | widmerGammaSub K M.1 ≤ B}.Finite :=
  ereal_liminf_cofinite_eq_top_iff _

theorem widmerSubLiminf_le_widmerLiminf {Ω : Type*} [Field Ω] [CharZero Ω]
    (K L : IntermediateField ℚ Ω) :
    widmerSubLiminf K L ≤ widmerLiminf K L := by
  rw [widmerSubLiminf_def, widmerLiminf_def, Filter.liminf_eq, Filter.liminf_eq]
  refine sSup_le_sSup fun a ha ↦ ?_
  change ∀ᶠ M : FiniteSubextension K L in Filter.cofinite,
    a ≤ (widmerGammaSub K M.1 : EReal) at ha
  change ∀ᶠ M : FiniteSubextension K L in Filter.cofinite,
    a ≤ (widmerGamma K M.1 : EReal)
  exact ha.mono fun M hM ↦
    hM.trans (EReal.coe_le_coe_iff.mpr (widmerGammaSub_le_widmerGamma M.le_left))

theorem widmerSubLiminf_le_of_forall_le {Ω : Type*} [Field Ω] [CharZero Ω]
    {K L : IntermediateField ℚ Ω} (hKL : K ≤ L) [FiniteDimensional ℚ K]
    [Algebra.IsAlgebraic ℚ L] (hL_inf : ¬ FiniteDimensional ℚ L) {B : ℝ}
    (hB : ∀ M : FiniteSubextension K L, widmerGammaSub K M.1 ≤ B) :
    widmerSubLiminf K L ≤ (B : EReal) := by
  have : Infinite (FiniteSubextension K L) := infinite_finiteSubextension hKL hL_inf
  rw [widmerSubLiminf_def, Filter.liminf_eq]
  refine sSup_le fun a ha ↦ ?_
  change ∀ᶠ M : FiniteSubextension K L in Filter.cofinite,
    a ≤ (widmerGammaSub K M.1 : EReal) at ha
  obtain ⟨M, hM⟩ := ha.exists
  exact hM.trans (EReal.coe_le_coe_iff.mpr (hB M))

/-! ### Embedding abstract algebraic extensions into $\overline{\mathbb{Q}}$ -/

/-- Any algebraic extension $L / K$ of a number field $K$ embeds compatibly into
`AlgebraicClosure ℚ` as a pair of $\mathbb{Q}$-subfields $K' \subseteq L'$ preserving degree,
algebraicity, and the Northcott property. -/
theorem exists_intermediateField_algebraicClosure_rat
    (K : Type*) [Field K] [NumberField K]
    (L : Type*) [Field L] [CharZero L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ (K' L' : IntermediateField ℚ (AlgebraicClosure ℚ))
      (eK : K ≃+* K') (eL : L ≃+* L'),
      (∀ x : K, (eL (algebraMap K L x) : AlgebraicClosure ℚ) = (eK x : AlgebraicClosure ℚ)) ∧
      K' ≤ L' ∧
      FiniteDimensional ℚ K' ∧
      Algebra.IsAlgebraic ℚ L' ∧
      (FiniteDimensional K L ↔ FiniteDimensional ℚ L') ∧
      (HasNorthcottProperty L ↔ HasNorthcottProperty L') := by
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  let ιL : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let L' : IntermediateField ℚ (AlgebraicClosure ℚ) := ιL.fieldRange
  let ιK : K →ₐ[ℚ] AlgebraicClosure ℚ := ιL.comp (IsScalarTower.toAlgHom ℚ K L)
  let K' : IntermediateField ℚ (AlgebraicClosure ℚ) := ιK.fieldRange
  have hKL' : K' ≤ L' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨algebraMap K L x, rfl⟩
  let eK : K ≃ₐ[ℚ] K' := AlgEquiv.ofInjectiveField ιK
  let eL : L ≃ₐ[ℚ] L' := AlgEquiv.ofInjectiveField ιL
  have hK'_fd : FiniteDimensional ℚ K' := Module.Finite.range ιK.toLinearMap
  have hL'_alg : Algebra.IsAlgebraic ℚ L' := by
    constructor
    intro y
    have hx : IsAlgebraic ℚ (eL.symm y) := Algebra.IsAlgebraic.isAlgebraic _
    obtain ⟨p, hp0, hp⟩ := hx
    refine ⟨p, hp0, ?_⟩
    have hmap := congrArg eL hp
    rwa [← aeval_algHom_apply, eL.apply_symm_apply, map_zero] at hmap
  refine ⟨K', L', eK.toRingEquiv, eL.toRingEquiv, fun _ ↦ rfl, hKL', hK'_fd, hL'_alg, ?_,
    hasNorthcottProperty_congr_algEquiv eL⟩
  constructor
  · intro _
    have : FiniteDimensional ℚ L := Module.Finite.trans K L
    exact Module.Finite.equiv eL.toLinearEquiv
  · intro _
    have : FiniteDimensional ℚ L := Module.Finite.equiv eL.symm.toLinearEquiv
    exact FiniteDimensional.right ℚ K L

end Papers.arxiv_2401_03730
