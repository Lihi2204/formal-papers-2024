module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumajit Dey, Sudip Kumar Acharyya,
   Dhananjoy Mandal, "Structure spaces and allied problems on a class of rings of measurable
   functions", arXiv:2408.00505 (v1), https://arxiv.org/abs/2408.00505v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_00505/README.md.
-/

public import Papers.arxiv_2408_00505.ChiRings

/-!
# $\mathcal{Z}_S$-Ideals and Fifteen-Way Von Neumann Regularity of $\chi$-Rings

This module formalizes Section 4 and the von Neumann regularity consequences from Section 1 of
Soumajit Dey, Sudip Kumar Acharyya, and Dhananjoy Mandal, *Structure spaces and allied problems on
a class of rings of measurable functions* (`arXiv:2408.00505v1`), proved in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2408_00505.IsZSIdeal`, `Papers.arxiv_2408_00505.isZSIdeal_top`,
  `Papers.arxiv_2408_00505.isZSIdeal_sInf`, `Papers.arxiv_2408_00505.isZSIdeal_iInf`,
  `Papers.arxiv_2408_00505.isZSIdeal_inf`: $\mathcal{Z}_S$-ideals in subrings of
  `MeasurableFun X` and intersection closure properties.
- `Papers.arxiv_2408_00505.forall_isMaximal_isZSIdeal_iff_isGelfandRing`,
  `Papers.arxiv_2408_00505.evalIntRingHom`,
  `Papers.arxiv_2408_00505.not_isGelfandRing_finiteIntRangeSubring`,
  `Papers.arxiv_2408_00505.exists_isMaximal_isZIdeal_not_isZSIdeal`: equivalence between the
  Gelfand property of a $\chi$-ring `S` and every maximal ideal of `S` being a
  $\mathcal{Z}_S$-ideal, together with separation from Mason's ring $z$-ideals (`Ideal.IsZIdeal`)
  on `finiteIntRangeSubring X`.
- `Papers.arxiv_2408_00505.isRadical_of_isZSIdeal`,
  `Papers.arxiv_2408_00505.eq_sInf_isPrime_of_isZSIdeal`: radicality and prime-intersection
  representation of every $\mathcal{Z}_S$-ideal.
- `Papers.arxiv_2408_00505.zeroSetImage`, `Papers.arxiv_2408_00505.zeroSetPreimage`,
  `Papers.arxiv_2408_00505.zSubringPreimage`,
  `Papers.arxiv_2408_00505.isVonNeumannRegular_iff_forall_exists_sq_mul`,
  `Papers.arxiv_2408_00505.isVonNeumannRegular_chiRing_tfae`: zero-set image $Z[I]$, zero-set
  preimage $Z^{-1}[F]$, subring preimage $\mathcal{Z}_S^{-1}[F]$, and the fifteen-way equivalence
  characterizing von Neumann regularity of a $\chi$-ring `S`, together with named pairwise
  equivalence theorems and `instIsVonNeumannRegularSimpleSubring`.
- `Papers.arxiv_2408_00505.not_isVonNeumannRegular_finiteIntRangeSubring`,
  `Papers.arxiv_2408_00505.eq_top_of_isIntermediateMeasurableRing_of_isVonNeumannRegular`,
  `Papers.arxiv_2408_00505.not_isVonNeumannRegular_of_isIntermediateMeasurableRing_of_ne_top`,
  `Papers.arxiv_2408_00505.isVonNeumannRegular_iff_eq_top_of_isIntermediateMeasurableRing`,
  `Papers.arxiv_2408_00505.not_isVonNeumannRegular_boundedSubring_real`: non-von Neumann
  regularity of $\mathcal{M}_F(X, \mathcal{A})$ and of every proper intermediate ring of measurable
  functions.

## Source correspondence

- Section 1 (line 101): `not_isVonNeumannRegular_finiteIntRangeSubring`,
  `eq_top_of_isIntermediateMeasurableRing_of_isVonNeumannRegular`,
  `not_isVonNeumannRegular_of_isIntermediateMeasurableRing_of_ne_top`,
  `isVonNeumannRegular_iff_eq_top_of_isIntermediateMeasurableRing`,
  `not_isVonNeumannRegular_boundedSubring_real`, `instIsVonNeumannRegularTop`,
  `instIsVonNeumannRegularSimpleSubring`.
- Definition 4.1 & remarks (lines 246–249): `IsZSIdeal`, `isZSIdeal_def`, `isZSIdeal_iff`,
  `isZSIdeal_top`, `isZSIdeal_sInf`, `isZSIdeal_iInf`, `isZSIdeal_inf`.
- Theorem 4.2 & contrast with Mason's $z$-ideals (lines 249–256):
  `forall_isMaximal_isZSIdeal_iff_isGelfandRing`, `evalIntRingHom`,
  `not_isGelfandRing_finiteIntRangeSubring`, `exists_isMaximal_isZIdeal_not_isZSIdeal`.
- Theorem 4.3 (`\label{intersection of prime ideals}`, lines 258–264):
  `isRadical_of_isZSIdeal`, `eq_sInf_isPrime_of_isZSIdeal`.
- Theorem 4.4 (lines 265–300): `zeroSetImage`, `zeroSetPreimage`, `zSubringPreimage`,
  `isVonNeumannRegular_iff_forall_exists_sq_mul`, `isVonNeumannRegular_chiRing_tfae`,
  `isVonNeumannRegular_iff_prime_isMaximal`, `isVonNeumannRegular_iff_zeroSet_mem_zSet`,
  `isVonNeumannRegular_iff_bijOn_zeroSetImage`,
  `isVonNeumannRegular_iff_span_pair_eq_span_add_sq`,
  `isVonNeumannRegular_iff_dvd_of_zeroSet_subset`, `isVonNeumannRegular_iff_forall_isZSIdeal`,
  `isVonNeumannRegular_iff_forall_exists_isIdempotentElem_span_eq`,
  `isVonNeumannRegular_iff_eq_zSubringPreimage_zIdealSet`,
  `isVonNeumannRegular_iff_forall_isZIdeal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_00505

/-! ### 1. $\mathcal{Z}_S$-Ideals and Radicality -/

section ZSIdeals

variable {X : Type*} [MeasurableSpace X]

/-- An ideal `I` in a subring `S` of `MeasurableFun X` is a *$\mathcal{Z}_S$-ideal* if every
`f : S` satisfying `zSet S f ⊆ zIdealSet S I` belongs to `I`. -/
def IsZSIdeal (S : Subring (MeasurableFun X)) (I : Ideal S) : Prop :=
  ∀ ⦃f : S⦄, zSet S f ⊆ zIdealSet S I → f ∈ I

/-- Definitional unfolding of `IsZSIdeal`. -/
theorem isZSIdeal_def (S : Subring (MeasurableFun X)) (I : Ideal S) :
    IsZSIdeal S I = (∀ ⦃f : S⦄, zSet S f ⊆ zIdealSet S I → f ∈ I) := by rfl

/-- Membership characterization of `IsZSIdeal`. -/
@[grind =]
theorem isZSIdeal_iff {S : Subring (MeasurableFun X)} {I : Ideal S} :
    IsZSIdeal S I ↔ ∀ ⦃f : S⦄, zSet S f ⊆ zIdealSet S I → f ∈ I := by rfl

/-- The improper ideal `⊤` is always a $\mathcal{Z}_S$-ideal. -/
theorem isZSIdeal_top (S : Subring (MeasurableFun X)) : IsZSIdeal S (⊤ : Ideal S) :=
  fun _ _ ↦ Submodule.mem_top

/-- An arbitrary intersection of $\mathcal{Z}_S$-ideals is a $\mathcal{Z}_S$-ideal. -/
theorem isZSIdeal_sInf {S : Subring (MeasurableFun X)} {𝒜 : Set (Ideal S)}
    (h𝒜 : ∀ I ∈ 𝒜, IsZSIdeal S I) : IsZSIdeal S (sInf 𝒜) :=
  isZSIdeal_iff.mpr fun _ hf ↦ Submodule.mem_sInf.mpr fun I hI ↦
    isZSIdeal_iff.mp (h𝒜 I hI) (hf.trans (zIdealSet_mono (sInf_le hI)))

/-- An indexed intersection of $\mathcal{Z}_S$-ideals is a $\mathcal{Z}_S$-ideal. -/
theorem isZSIdeal_iInf {ι : Sort*} {S : Subring (MeasurableFun X)} {I : ι → Ideal S}
    (hI : ∀ i, IsZSIdeal S (I i)) : IsZSIdeal S (⨅ i, I i) :=
  isZSIdeal_sInf fun _ ⟨i, hi⟩ ↦ hi ▸ hI i

/-- The binary intersection of two $\mathcal{Z}_S$-ideals is a $\mathcal{Z}_S$-ideal. -/
theorem isZSIdeal_inf {S : Subring (MeasurableFun X)} {I J : Ideal S}
    (hI : IsZSIdeal S I) (hJ : IsZSIdeal S J) : IsZSIdeal S (I ⊓ J) :=
  isZSIdeal_iff.mpr fun _ hf ↦
    ⟨isZSIdeal_iff.mp hI (hf.trans (zIdealSet_mono inf_le_left)),
      isZSIdeal_iff.mp hJ (hf.trans (zIdealSet_mono inf_le_right))⟩

/-- Every $\mathcal{Z}_S$-ideal in a subring `S` of `MeasurableFun X` is a radical ideal. -/
theorem isRadical_of_isZSIdeal {S : Subring (MeasurableFun X)} {I : Ideal S}
    (hI : IsZSIdeal S I) : I.IsRadical := by
  rintro f ⟨n, hfn⟩
  cases n with
  | zero =>
    rw [pow_zero] at hfn
    simpa using I.mul_mem_left f hfn
  | succ k =>
    have hsub : zSet S f ⊆ zIdealSet S I := by
      rw [← zSet_pow S f (Nat.succ_pos k)]
      exact subset_zIdealSet_of_mem hfn
    exact isZSIdeal_iff.mp hI hsub

/-- Every $\mathcal{Z}_S$-ideal equals the intersection of all prime ideals containing it. -/
theorem eq_sInf_isPrime_of_isZSIdeal {S : Subring (MeasurableFun X)} {I : Ideal S}
    (hI : IsZSIdeal S I) : I = sInf {P : Ideal S | P.IsPrime ∧ I ≤ P} := by
  calc I = I.radical := (isRadical_of_isZSIdeal hI).radical.symm
    _ = sInf {P : Ideal S | I ≤ P ∧ P.IsPrime} := Ideal.radical_eq_sInf I
    _ = sInf {P : Ideal S | P.IsPrime ∧ I ≤ P} := by
        congr 1; ext P; exact and_comm

/-- If `zeroSet f.1` belongs to `zIdealSet S I`, then `f` belongs to the ideal `I`. -/
theorem mem_of_zeroSet_mem_zIdealSet {S : Subring (MeasurableFun X)} {I : Ideal S} {f : S}
    (hz : zeroSet f.1 ∈ zIdealSet S I) : f ∈ I := by
  obtain ⟨g, hgI, _, h, hh⟩ := mem_zIdealSet_iff.mp hz
  have hf_eq : f = g * (h * f) := by
    refine Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
    simp only [subring_mul_apply]
    by_cases hfx : f.1 x = 0
    · simp [hfx]
    · have hx : x ∈ (zeroSet f.1)ᶜ := hfx
      calc f.1 x = 1 * f.1 x := (one_mul _).symm
        _ = (g.1 x * h.1 x) * f.1 x := by rw [hh x hx]
        _ = g.1 x * (h.1 x * f.1 x) := mul_assoc _ _ _
  rw [hf_eq]
  exact I.mul_mem_right (h * f) hgI

end ZSIdeals

/-! ### 2. Maximal $\mathcal{Z}_S$-Ideals, Gelfand $\chi$-Rings, and Contrast with $z$-Ideals -/

section MaximalZSIdealsAndGelfand

variable {X : Type*} [MeasurableSpace X]

/-- In a $\chi$-ring `S`, every maximal ideal of `S` is a $\mathcal{Z}_S$-ideal if and only if `S`
is a Gelfand ring. -/
theorem forall_isMaximal_isZSIdeal_iff_isGelfandRing (S : Subring (MeasurableFun X))
    [IsChiRing S] :
    (∀ M : Ideal S, M.IsMaximal → IsZSIdeal S M) ↔ Ring.IsGelfandRing S := by
  rw [Ring.isGelfandRing_iff]
  refine ⟨fun hZS P M₁ M₂ hP hM₁ hM₂ h₁ h₂ ↦ ?_, fun hG M hM ↦ isZSIdeal_iff.mpr fun f hf ↦ ?_⟩
  · have hz₁ : zIdealSet S P = zIdealSet S M₁ :=
      zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal (Ideal.IsPrime.isPseudoPrimeIdeal hP) hM₁ h₁
    have hz₂ : zIdealSet S P = zIdealSet S M₂ :=
      zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal (Ideal.IsPrime.isPseudoPrimeIdeal hP) hM₂ h₂
    refine hM₁.eq_of_le hM₂.ne_top fun f hf ↦ ?_
    exact isZSIdeal_iff.mp (hZS M₂ hM₂)
      ((subset_zIdealSet_of_mem hf).trans (hz₁.symm.trans hz₂).subset)
  · let U : MeasurableUltrafilter X :=
      zIdealUltrafilter (Ideal.IsPrime.isPseudoPrimeIdeal hM.isPrime)
    have hU : U.sets = zIdealSet S M :=
      zIdealUltrafilter_sets (Ideal.IsPrime.isPseudoPrimeIdeal hM.isPrime)
    let P : Ideal S := (zPreimageIdeal U.toFilter).comap S.subtype
    have hP : P.IsPrime := isPrime_zPreimageIdeal_comap S U
    have hPM : P ≤ M := by
      intro g hgP
      rw [Ideal.mem_comap, Subring.coe_subtype, mem_zPreimageIdeal_iff,
        MeasurableUltrafilter.mem_toFilter_iff, hU] at hgP
      exact mem_of_zeroSet_mem_zIdealSet hgP
    have hne : P ⊔ Ideal.span ({f} : Set S) ≠ ⊤ := by
      intro htop
      have h1 : (1 : S) ∈ P ⊔ Ideal.span ({f} : Set S) := htop ▸ Submodule.mem_top
      obtain ⟨p, hpP, q, hq, hpq⟩ := Submodule.mem_sup.mp h1
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq
      have hcompl_mem : (zeroSet p.1)ᶜ ∈ zSet S f := by
        refine mem_zSet_iff.mpr ⟨(measurableSet_zeroSet p.1).compl, isSetRegular_iff.mpr ⟨s, ?_⟩⟩
        intro x hx
        rw [compl_compl, mem_zeroSet_iff] at hx
        have hval : p.1 x + f.1 x * s.1 x = 1 := by
          simpa using DFunLike.congr_fun (congrArg Subtype.val hpq) x
        rw [hx, zero_add] at hval
        exact hval
      have hcompl_U : (zeroSet p.1)ᶜ ∈ U.sets := by
        rw [hU]; exact hf hcompl_mem
      have hp_U : zeroSet p.1 ∈ U.sets := by
        rwa [Ideal.mem_comap, Subring.coe_subtype, mem_zPreimageIdeal_iff,
          MeasurableUltrafilter.mem_toFilter_iff] at hpP
      exact (MeasurableUltrafilter.compl_mem_sets_iff (measurableSet_zeroSet p.1)).mp hcompl_U hp_U
    obtain ⟨N, hNmax, hPN⟩ := (P ⊔ Ideal.span ({f} : Set S)).exists_le_maximal hne
    have hNM : N = M :=
      hG hP hNmax hM (le_sup_left.trans hPN) hPM
    exact hNM ▸ hPN (Ideal.mem_sup_right (Ideal.subset_span rfl))

private lemma exists_int_eq_apply (x₀ : X) (f : finiteIntRangeSubring X) :
    ∃ z : ℤ, (z : ℝ) = f.1 x₀ := by
  obtain ⟨F, hF⟩ := mem_finiteIntRangeSubring_iff.mp f.2
  obtain ⟨z, _, hz⟩ := hF x₀
  exact ⟨z, hz.symm⟩

/-- Pointwise integer evaluation homomorphism $\mathcal{M}_F(X, \mathcal{A}) \to \mathbb{Z}$ at a
point `x₀ : X`. -/
noncomputable def evalIntRingHom (x₀ : X) : finiteIntRangeSubring X →+* ℤ where
  toFun f := (exists_int_eq_apply x₀ f).choose
  map_one' := Int.cast_injective (α := ℝ) <| by
    rw [(exists_int_eq_apply x₀ 1).choose_spec, subring_one_apply, Int.cast_one]
  map_mul' f g := Int.cast_injective (α := ℝ) <| by
    rw [(exists_int_eq_apply x₀ (f * g)).choose_spec, subring_mul_apply, Int.cast_mul,
      (exists_int_eq_apply x₀ f).choose_spec, (exists_int_eq_apply x₀ g).choose_spec]
  map_zero' := Int.cast_injective (α := ℝ) <| by
    rw [(exists_int_eq_apply x₀ 0).choose_spec, subring_zero_apply, Int.cast_zero]
  map_add' f g := Int.cast_injective (α := ℝ) <| by
    rw [(exists_int_eq_apply x₀ (f + g)).choose_spec, subring_add_apply, Int.cast_add,
      (exists_int_eq_apply x₀ f).choose_spec, (exists_int_eq_apply x₀ g).choose_spec]

/-- Definitional characterization of `evalIntRingHom` via real coercion. -/
@[simp, grind =]
theorem coe_evalIntRingHom_apply (x₀ : X) (f : finiteIntRangeSubring X) :
    ((evalIntRingHom x₀ f : ℤ) : ℝ) = f.1 x₀ := by
  change ((exists_int_eq_apply x₀ f).choose : ℝ) = f.1 x₀
  exact (exists_int_eq_apply x₀ f).choose_spec

/-- Uniqueness characterization of `evalIntRingHom x₀ f`. -/
theorem evalIntRingHom_apply_eq_iff {x₀ : X} {f : finiteIntRangeSubring X} {z : ℤ} :
    evalIntRingHom x₀ f = z ↔ f.1 x₀ = (z : ℝ) := by
  rw [← Int.cast_inj (α := ℝ), coe_evalIntRingHom_apply]

/-- For every `x₀ : X`, `evalIntRingHom x₀` is surjective onto `ℤ`. -/
theorem evalIntRingHom_surjective (x₀ : X) : Function.Surjective (evalIntRingHom x₀) :=
  fun z ↦ ⟨z, map_intCast (evalIntRingHom x₀) z⟩

private lemma isMaximal_comap_of_surjective {R B : Type*} [CommRing R] [CommRing B]
    {φ : R →+* B} (hφ : Function.Surjective φ) {M : Ideal B} (hM : M.IsMaximal) :
    (M.comap φ).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ hM.ne_top (M.eq_top_iff_one.mpr ?_), ?_⟩
  · simpa using Ideal.mem_comap.mp h1
  · intro J x hMJ hxM hxJ
    have hφx : φ x ∉ M := hxM
    obtain ⟨y, m, hmM, hyx⟩ := hM.exists_inv hφx
    obtain ⟨r, rfl⟩ := hφ y
    have hu : 1 - r * x ∈ M.comap φ := by
      rw [Ideal.mem_comap, map_sub, map_one, map_mul]
      have heq : 1 - φ r * φ x = m := by linear_combination -hyx
      rwa [heq]
    have h1 : (1 - r * x) + r * x ∈ J := J.add_mem (hMJ hu) (J.mul_mem_left r hxJ)
    simpa [sub_add_cancel] using h1

private lemma isGelfandRing_of_surjective {R B : Type*} [CommRing R] [CommRing B]
    {φ : R →+* B} (hφ : Function.Surjective φ) (hG : Ring.IsGelfandRing R) :
    Ring.IsGelfandRing B := by
  rw [Ring.isGelfandRing_iff]
  intro P M₁ M₂ hP hM₁ hM₂ h₁ h₂
  have hP' : (P.comap φ).IsPrime := hP.comap φ
  have hM₁' : (M₁.comap φ).IsMaximal := isMaximal_comap_of_surjective hφ hM₁
  have hM₂' : (M₂.comap φ).IsMaximal := isMaximal_comap_of_surjective hφ hM₂
  have hcomap : M₁.comap φ = M₂.comap φ :=
    hG.unique_maximal_of_isPrime hP' hM₁' hM₂' (Ideal.comap_mono h₁) (Ideal.comap_mono h₂)
  ext b
  obtain ⟨r, rfl⟩ := hφ b
  change r ∈ M₁.comap φ ↔ r ∈ M₂.comap φ
  rw [hcomap]

private lemma not_isGelfandRing_finiteIntRangeSubring [Nonempty X] :
    ¬ Ring.IsGelfandRing (finiteIntRangeSubring X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact fun hG ↦ Int.not_isGelfandRing
    (isGelfandRing_of_surjective (evalIntRingHom_surjective x₀) hG)

/-- Over a nonempty measurable space `X`, `finiteIntRangeSubring X` admits a maximal ideal that is
a ring $z$-ideal (`Ideal.IsZIdeal`) yet not a $\mathcal{Z}_S$-ideal (`IsZSIdeal`), witnessing the
divergence between Mason's $z$-ideals and $\mathcal{Z}_S$-ideals. -/
theorem exists_isMaximal_isZIdeal_not_isZSIdeal [Nonempty X] :
    ∃ M : Ideal (finiteIntRangeSubring X),
      M.IsMaximal ∧ M.IsZIdeal ∧ ¬ IsZSIdeal (finiteIntRangeSubring X) M := by
  have hnot : ¬ ∀ M : Ideal (finiteIntRangeSubring X),
      M.IsMaximal → IsZSIdeal (finiteIntRangeSubring X) M :=
    (forall_isMaximal_isZSIdeal_iff_isGelfandRing (finiteIntRangeSubring X)).not.mpr
      not_isGelfandRing_finiteIntRangeSubring
  push Not at hnot
  obtain ⟨M, hM, hnotZS⟩ := hnot
  exact ⟨M, hM, hM.isZIdeal, hnotZS⟩

end MaximalZSIdealsAndGelfand

/-! ### 3. Zero-Set Images, Preimages, and Fifteen-Way Von Neumann Regularity -/

section VonNeumannRegularityTFAE

/-- A commutative ring `R` is von Neumann regular if and only if for every `f : R` there exists
`g : R` such that `f = f ^ 2 * g`. -/
theorem isVonNeumannRegular_iff_forall_exists_sq_mul {R : Type*} [CommRing R] :
    Ring.IsVonNeumannRegular R ↔ ∀ f : R, ∃ g : R, f = f ^ 2 * g := by
  rw [Ring.isVonNeumannRegular_iff]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h f
    exact ⟨g, by linear_combination -hg⟩
  · obtain ⟨g, hg⟩ := h f
    exact ⟨g, by linear_combination -hg⟩

variable {X : Type*} [MeasurableSpace X]

/-- Zero-set image $Z[I] = \{Z(f) \mid f \in I\}$ of an ideal `I` in a subring `S` of
`MeasurableFun X`. -/
def zeroSetImage (S : Subring (MeasurableFun X)) (I : Ideal S) : Set (Set X) :=
  (fun f : S ↦ zeroSet f.1) '' (I : Set S)

/-- Definitional unfolding of `zeroSetImage`. -/
theorem zeroSetImage_def (S : Subring (MeasurableFun X)) (I : Ideal S) :
    zeroSetImage S I = (fun f : S ↦ zeroSet f.1) '' (I : Set S) := by rfl

/-- Membership characterization of `zeroSetImage`. -/
@[simp, grind =]
theorem mem_zeroSetImage_iff {S : Subring (MeasurableFun X)} {I : Ideal S} {E : Set X} :
    E ∈ zeroSetImage S I ↔ ∃ f ∈ I, zeroSet f.1 = E := by
  simp [zeroSetImage_def]

/-- Monotonicity of `zeroSetImage` with respect to ideal inclusion. -/
theorem zeroSetImage_mono {S : Subring (MeasurableFun X)} {I J : Ideal S} (hIJ : I ≤ J) :
    zeroSetImage S I ⊆ zeroSetImage S J :=
  Set.image_mono hIJ

/-- Zero-set preimage $Z^{-1}[F] = \{f \in S \mid Z(f) \in F\}$ in `S` of a family
`F : Set (Set X)`. -/
def zeroSetPreimage (S : Subring (MeasurableFun X)) (F : Set (Set X)) : Set S :=
  {f : S | zeroSet f.1 ∈ F}

/-- Definitional unfolding of `zeroSetPreimage`. -/
theorem zeroSetPreimage_def (S : Subring (MeasurableFun X)) (F : Set (Set X)) :
    zeroSetPreimage S F = {f : S | zeroSet f.1 ∈ F} := by rfl

/-- Membership characterization of `zeroSetPreimage`. -/
@[simp, grind =]
theorem mem_zeroSetPreimage_iff {S : Subring (MeasurableFun X)} {F : Set (Set X)} {f : S} :
    f ∈ zeroSetPreimage S F ↔ zeroSet f.1 ∈ F := by rfl

/-- Monotonicity of `zeroSetPreimage` with respect to set inclusion. -/
theorem zeroSetPreimage_mono {S : Subring (MeasurableFun X)} {F₁ F₂ : Set (Set X)}
    (h : F₁ ⊆ F₂) : zeroSetPreimage S F₁ ⊆ zeroSetPreimage S F₂ :=
  fun _ hf ↦ h hf

/-- Every ideal `I` of `S` is contained in `zeroSetPreimage S (zeroSetImage S I)`. -/
theorem subset_zeroSetPreimage_zeroSetImage (S : Subring (MeasurableFun X)) (I : Ideal S) :
    (I : Set S) ⊆ zeroSetPreimage S (zeroSetImage S I) :=
  fun f hf ↦ mem_zeroSetPreimage_iff.mpr (mem_zeroSetImage_iff.mpr ⟨f, hf, rfl⟩)

/-- In any $\chi$-ring `S`, the zero-set image of `(zPreimageIdeal F).comap S.subtype` recovers
every $\mathcal{A}$-filter `F`. -/
theorem zeroSetImage_zPreimageIdeal_comap (S : Subring (MeasurableFun X)) [IsChiRing S]
    (F : MeasurableFilter X) :
    zeroSetImage S ((zPreimageIdeal F).comap S.subtype) = (F : Set (Set X)) := by
  ext E
  refine ⟨fun hE ↦ ?_, fun hEF ↦ ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_zeroSetImage_iff.mp hE
    rwa [Ideal.mem_comap, Subring.coe_subtype, mem_zPreimageIdeal_iff] at hf
  · have hEm : MeasurableSet E := F.measurableSet_of_mem hEF
    refine mem_zeroSetImage_iff.mpr ⟨chiSubring S Eᶜ hEm.compl, ?_, zeroSet_chi_compl hEm⟩
    rw [Ideal.mem_comap, Subring.coe_subtype, chiSubring_coe, mem_zPreimageIdeal_iff,
      zeroSet_chi_compl hEm]
    exact hEF

/-- Subring preimage $\mathcal{Z}_S^{-1}[F] = \mathcal{Z}_{\mathcal{M}}^{-1}[F] \cap S$ of a
family `F : Set (Set X)`. -/
def zSubringPreimage (S : Subring (MeasurableFun X)) (F : Set (Set X)) : Set S :=
  {f : S | f.1 ∈ zAmbientPreimage F}

/-- Definitional unfolding of `zSubringPreimage`. -/
theorem zSubringPreimage_def (S : Subring (MeasurableFun X)) (F : Set (Set X)) :
    zSubringPreimage S F = {f : S | f.1 ∈ zAmbientPreimage F} := by rfl

/-- Membership characterization of `zSubringPreimage`. -/
@[simp, grind =]
theorem mem_zSubringPreimage_iff {S : Subring (MeasurableFun X)} {F : Set (Set X)} {f : S} :
    f ∈ zSubringPreimage S F ↔ zAmbientSet f.1 ⊆ F := by
  rw [zSubringPreimage_def, Set.mem_ofPred_eq, mem_zAmbientPreimage_iff]

/-- Monotonicity of `zSubringPreimage` with respect to family inclusion. -/
theorem zSubringPreimage_mono {S : Subring (MeasurableFun X)} {F₁ F₂ : Set (Set X)}
    (h : F₁ ⊆ F₂) : zSubringPreimage S F₁ ⊆ zSubringPreimage S F₂ :=
  fun _ hf ↦ (mem_zSubringPreimage_iff.mp hf).trans h

/-- Filter membership bridge for `zSubringPreimage`: for any `F : MeasurableFilter X`,
`f ∈ zSubringPreimage S F` iff `zeroSet f.1 ∈ F`. -/
@[grind =]
theorem mem_zSubringPreimage_filter_iff {S : Subring (MeasurableFun X)} {F : MeasurableFilter X}
    {f : S} :
    f ∈ zSubringPreimage S (F : Set (Set X)) ↔ zeroSet f.1 ∈ F := by
  rw [zSubringPreimage_def, Set.mem_ofPred_eq, mem_zAmbientPreimage_filter_iff]

/-- For every ideal `I` of `S`, `zSubringPreimage S (zIdealSet S I)` is contained in `I`. -/
theorem zSubringPreimage_zIdealSet_subset (S : Subring (MeasurableFun X)) (I : Ideal S) :
    zSubringPreimage S (zIdealSet S I) ⊆ (I : Set S) :=
  fun f hf ↦ mem_of_zeroSet_mem_zIdealSet <|
    mem_zSubringPreimage_iff.mp hf
      (mem_zAmbientSet_iff.mpr ⟨measurableSet_zeroSet f.1, Set.Subset.rfl⟩)

/-- Fifteen-way equivalence characterizing von Neumann regularity of a $\chi$-ring `S`. -/
theorem isVonNeumannRegular_chiRing_tfae (S : Subring (MeasurableFun X)) [IsChiRing S] :
    List.TFAE
      [ ∀ P : Ideal S, P.IsPrime → P.IsMaximal,
        ∀ f : S, ∃ g : S, f = f ^ 2 * g,
        ∀ f : S, zeroSet f.1 ∈ zSet S f,
        ∀ I : Ideal S, I ≠ ⊤ →
          IsMeasurableFilter (zeroSetImage S I) ∧
            zeroSetPreimage S (zeroSetImage S I) = (I : Set S),
        Set.BijOn (zeroSetImage S) {I : Ideal S | I ≠ ⊤}
          {F : Set (Set X) | IsMeasurableFilter F},
        ∀ f g : S, Ideal.span ({f, g} : Set S) = Ideal.span ({f ^ 2 + g ^ 2} : Set S),
        ∀ P : Ideal S, P.IsPrime → ∀ f ∈ P, zeroSet f.1 ∈ zIdealSet S P,
        ∀ M : Ideal S, M.IsMaximal → ∀ f ∈ M, zeroSet f.1 ∈ zIdealSet S M,
        ∀ f g : S, zeroSet f.1 ⊆ zeroSet g.1 → f ∣ g,
        ∀ I : Ideal S, IsZSIdeal S I,
        ∀ f : S, ∃ e : S, IsIdempotentElem e ∧
          Ideal.span ({f} : Set S) = Ideal.span ({e} : Set S),
        ∀ I : Ideal S, I = sInf {P : Ideal S | P.IsPrime ∧ I ≤ P},
        ∀ I : Ideal S, I = sInf {M : Ideal S | M.IsMaximal ∧ I ≤ M},
        ∀ I : Ideal S, (I : Set S) = zSubringPreimage S (zIdealSet S I),
        ∀ I : Ideal S, I.IsZIdeal ] := by
  have hcomm := Ring.isVonNeumannRegular_comm_tfae S
  tfae_have 1 ↔ 2 := by
    rw [← isVonNeumannRegular_iff_forall_exists_sq_mul, (hcomm.out 1 3 :
      Ring.IsVonNeumannRegular S ↔ IsReduced S ∧ Ring.KrullDimLE 0 S)]
    exact ⟨fun h ↦ ⟨inferInstance, Ring.KrullDimLE.mk₀ h⟩,
      fun ⟨_, hdim⟩ P hP ↦ @Ideal.IsPrime.isMaximal' _ _ hdim P hP⟩
  tfae_have 2 ↔ 15 := by
    rw [← isVonNeumannRegular_iff_forall_exists_sq_mul]
    exact hcomm.out 1 4
  tfae_have 2 → 3 := by
    intro h2 f
    obtain ⟨g, hg⟩ := h2 f
    refine mem_zSet_iff.mpr ⟨measurableSet_zeroSet f.1, isSetRegular_iff.mpr ⟨g, fun x hx ↦ ?_⟩⟩
    have hfx : f.1 x ≠ 0 := hx
    have hval : f.1 x = f.1 x ^ 2 * g.1 x :=
      DFunLike.congr_fun (congrArg Subtype.val hg) x
    have hzero : f.1 x * (f.1 x * g.1 x - 1) = 0 := by linear_combination -hval
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hfx)
  tfae_have 3 → 2 := by
    intro h3 f
    obtain ⟨_, g, hg⟩ := mem_zSet_iff.mp (h3 f)
    refine ⟨g, Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_⟩
    simp only [subring_mul_apply, subring_pow_apply]
    by_cases hfx : f.1 x = 0
    · simp [hfx]
    · have hx : x ∈ (zeroSet f.1)ᶜ := hfx
      calc f.1 x = f.1 x * 1 := (mul_one _).symm
        _ = f.1 x * (f.1 x * g.1 x) := by rw [hg x hx]
        _ = f.1 x ^ 2 * g.1 x := by ring
  tfae_have 3 → 9 := by
    intro h3 f g hsub
    obtain ⟨_, h, hh⟩ := mem_zSet_iff.mp (h3 f)
    refine ⟨h * g, Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_⟩
    simp only [subring_mul_apply]
    by_cases hfx : f.1 x = 0
    · have hgx : g.1 x = 0 := hsub hfx
      simp [hfx, hgx]
    · have hx : x ∈ (zeroSet f.1)ᶜ := hfx
      calc g.1 x = 1 * g.1 x := (one_mul _).symm
        _ = (f.1 x * h.1 x) * g.1 x := by rw [hh x hx]
        _ = f.1 x * (h.1 x * g.1 x) := mul_assoc _ _ _
  tfae_have 9 → 2 := by
    intro h9 f
    have hsub : zeroSet (f ^ 2).1 ⊆ zeroSet f.1 := by
      change zeroSet (f.1 ^ 2) ⊆ zeroSet f.1
      rw [zeroSet_pow f.1 (by positivity : 0 < 2)]
    exact h9 (f ^ 2) f hsub
  tfae_have 9 → 6 := by
    intro h9 f g
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      refine ⟨Ideal.mem_span_singleton.mpr (h9 (f ^ 2 + g ^ 2) f ?_),
        Ideal.mem_span_singleton.mpr (h9 (f ^ 2 + g ^ 2) g ?_)⟩
      · change zeroSet (f.1 ^ 2 + g.1 ^ 2) ⊆ zeroSet f.1
        rw [zeroSet_add_sq]
        exact Set.inter_subset_left
      · change zeroSet (f.1 ^ 2 + g.1 ^ 2) ⊆ zeroSet g.1
        rw [zeroSet_add_sq]
        exact Set.inter_subset_right
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hf : f ∈ Ideal.span ({f, g} : Set S) := Ideal.subset_span (by simp)
      have hg : g ∈ Ideal.span ({f, g} : Set S) := Ideal.subset_span (by simp)
      exact Ideal.add_mem _ (by simpa [sq] using Ideal.mul_mem_left _ f hf)
        (by simpa [sq] using Ideal.mul_mem_left _ g hg)
  tfae_have 6 → 2 := by
    intro h6 f
    have hmem : f ∈ Ideal.span ({f, 0} : Set S) := Ideal.subset_span (by simp)
    rw [h6 f 0, sq (0 : S), zero_mul, add_zero] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  tfae_have 9 → 4 := by
    intro h9 I hI
    refine ⟨isMeasurableFilter_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact mem_zeroSetImage_iff.mpr ⟨0, I.zero_mem, zeroSet_zero⟩
    · intro hempty
      obtain ⟨f, hfI, hzf⟩ := mem_zeroSetImage_iff.mp hempty
      have hdvd : f ∣ 1 := h9 f 1 (by rw [hzf]; exact Set.empty_subset _)
      exact hI (I.eq_top_of_isUnit_mem hfI (isUnit_of_dvd_one hdvd))
    · rintro _ ⟨f, _, rfl⟩
      exact measurableSet_zeroSet f.1
    · rintro _ _ ⟨f, hfI, rfl⟩ ⟨g, hgI, rfl⟩
      refine mem_zeroSetImage_iff.mpr ⟨f ^ 2 + g ^ 2,
        I.add_mem (by simpa [sq] using I.mul_mem_left f hfI)
          (by simpa [sq] using I.mul_mem_left g hgI), ?_⟩
      exact zeroSet_add_sq f.1 g.1
    · rintro _ B ⟨f, hfI, rfl⟩ hBm hAB
      refine mem_zeroSetImage_iff.mpr
        ⟨f * chiSubring S Bᶜ hBm.compl, I.mul_mem_right _ hfI, ?_⟩
      change zeroSet (f.1 * chi Bᶜ hBm.compl) = B
      rw [zeroSet_mul, zeroSet_chi_compl hBm]
      exact Set.union_eq_self_of_subset_left hAB
    · refine Set.Subset.antisymm (fun f hf ↦ ?_) (subset_zeroSetPreimage_zeroSetImage S I)
      obtain ⟨g, hgI, hgf⟩ := mem_zeroSetImage_iff.mp (mem_zeroSetPreimage_iff.mp hf)
      obtain ⟨k, rfl⟩ := h9 g f hgf.subset
      exact I.mul_mem_right k hgI
  tfae_have 4 → 5 := by
    intro h4
    refine ⟨fun I hI ↦ (h4 I hI).1, fun I₁ hI₁ I₂ hI₂ heq ↦ ?_, fun F hF ↦ ?_⟩
    · apply SetLike.coe_injective
      rw [← (h4 I₁ hI₁).2, ← (h4 I₂ hI₂).2, heq]
    · let Fb : MeasurableFilter X := ⟨F, hF⟩
      exact ⟨(zPreimageIdeal Fb).comap S.subtype, zPreimageIdeal_comap_ne_top S Fb,
        zeroSetImage_zPreimageIdeal_comap S Fb⟩
  tfae_have 5 → 4 := by
    intro h5 I hI
    have hF : IsMeasurableFilter (zeroSetImage S I) := h5.mapsTo hI
    refine ⟨hF, ?_⟩
    let Fb : MeasurableFilter X := ⟨zeroSetImage S I, hF⟩
    let J : Ideal S := (zPreimageIdeal Fb).comap S.subtype
    have hJne : J ≠ ⊤ := zPreimageIdeal_comap_ne_top S Fb
    have hJI : J = I := h5.injOn hJne hI (zeroSetImage_zPreimageIdeal_comap S Fb)
    have hmem : ∀ f : S, f ∈ J ↔ f ∈ zeroSetPreimage S (zeroSetImage S I) := fun f ↦ by
      rw [Ideal.mem_comap, Subring.coe_subtype, mem_zPreimageIdeal_iff, mem_zeroSetPreimage_iff]
      rfl
    ext f
    exact ⟨fun hf ↦ hJI ▸ (hmem f).mpr hf, fun hf ↦ (hmem f).mp (hJI.symm ▸ hf)⟩
  tfae_have 4 → 2 := by
    intro h4 f
    let I : Ideal S := Ideal.span ({f ^ 2} : Set S)
    by_cases hI : I = ⊤
    · have hfI : f ∈ I := hI ▸ Submodule.mem_top
      exact Ideal.mem_span_singleton.mp hfI
    · have hzf : zeroSet f.1 ∈ zeroSetImage S I := by
        refine mem_zeroSetImage_iff.mpr ⟨f ^ 2, Ideal.subset_span rfl, ?_⟩
        change zeroSet (f.1 ^ 2) = zeroSet f.1
        exact zeroSet_pow f.1 (by positivity : 0 < 2)
      have hfI : f ∈ I := by
        change f ∈ (I : Set S)
        rw [← (h4 I hI).2]
        exact mem_zeroSetPreimage_iff.mpr hzf
      exact Ideal.mem_span_singleton.mp hfI
  tfae_have 3 → 7 := fun h3 P _ f hf ↦ subset_zIdealSet_of_mem hf (h3 f)
  tfae_have 7 → 8 := fun h7 M hM ↦ h7 M hM.isPrime
  tfae_have 8 → 1 := by
    intro h8 P hP
    obtain ⟨M, hMmax, hPM⟩ := P.exists_le_maximal hP.ne_top
    have hMP : M ≤ P := by
      intro f hfM
      have hzfP : zeroSet f.1 ∈ zIdealSet S P := by
        rw [zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal
          (Ideal.IsPrime.isPseudoPrimeIdeal hP) hMmax hPM]
        exact h8 M hMmax f hfM
      have hchiP : chiSubring S (zeroSet f.1)ᶜ (measurableSet_zeroSet f.1).compl ∈ P :=
        (chiSubring_compl_mem_iff_mem_zIdealSet (Ideal.IsPrime.isPseudoPrimeIdeal hP)
          (measurableSet_zeroSet f.1)).mpr hzfP
      have hf_eq : f = f * chiSubring S (zeroSet f.1)ᶜ (measurableSet_zeroSet f.1).compl := by
        refine Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
        simp only [subring_mul_apply, chiSubring_coe]
        by_cases hfx : f.1 x = 0
        · simp [hfx]
        · have hx : x ∈ (zeroSet f.1)ᶜ := hfx
          rw [chi_apply_of_mem (measurableSet_zeroSet f.1).compl hx, mul_one]
      rw [hf_eq]
      exact P.mul_mem_left f hchiP
    exact le_antisymm hPM hMP ▸ hMmax
  tfae_have 3 → 10 :=
    fun h3 I ↦ isZSIdeal_iff.mpr fun f hf ↦ mem_of_zeroSet_mem_zIdealSet (hf (h3 f))
  tfae_have 10 → 12 := fun h10 I ↦ eq_sInf_isPrime_of_isZSIdeal (h10 I)
  tfae_have 12 → 2 := by
    intro h12 f
    have hmem : f ∈ Ideal.span ({f ^ 2} : Set S) := by
      rw [h12 (Ideal.span ({f ^ 2} : Set S))]
      refine Submodule.mem_sInf.mpr fun P ⟨hP, hspan⟩ ↦ ?_
      exact hP.mem_of_pow_mem 2 (hspan (Ideal.subset_span rfl))
    exact Ideal.mem_span_singleton.mp hmem
  tfae_have 12 → 13 := by
    intro h12
    have hrad : ∀ I : Ideal S, I.IsRadical := by
      intro I
      have hIeq : I.radical = I := by
        calc I.radical = sInf {P : Ideal S | I ≤ P ∧ P.IsPrime} := Ideal.radical_eq_sInf I
          _ = sInf {P : Ideal S | P.IsPrime ∧ I ≤ P} := by congr 1; ext P; exact and_comm
          _ = I := (h12 I).symm
      exact hIeq ▸ Ideal.radical_isRadical I
    have hdim : Ring.KrullDimLE 0 S :=
      ((hcomm.out 2 3 :
        (∀ I : Ideal S, I.IsRadical) ↔ IsReduced S ∧ Ring.KrullDimLE 0 S).mp hrad).2
    intro I
    refine (h12 I).trans ?_
    congr 1; ext P
    exact ⟨fun ⟨hP, hIP⟩ ↦ ⟨@Ideal.IsPrime.isMaximal' _ _ hdim P hP, hIP⟩,
      fun ⟨hM, hIM⟩ ↦ ⟨hM.isPrime, hIM⟩⟩
  tfae_have 13 → 12 := by
    intro h13 I
    refine le_antisymm (le_sInf fun P hP ↦ hP.2) ?_
    calc sInf {P : Ideal S | P.IsPrime ∧ I ≤ P}
        ≤ sInf {M : Ideal S | M.IsMaximal ∧ I ≤ M} :=
          sInf_le_sInf fun M ⟨hM, hIM⟩ ↦ ⟨hM.isPrime, hIM⟩
      _ = I := (h13 I).symm
  tfae_have 2 → 11 := by
    intro h2 f
    obtain ⟨h, hh⟩ := h2 f
    refine ⟨f * h, ?_, le_antisymm ?_ ?_⟩
    · change (f * h) * (f * h) = f * h
      calc (f * h) * (f * h) = (f ^ 2 * h) * h := by ring
        _ = f * h := by rw [← hh]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton.mpr ⟨f, by linear_combination hh⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_span_singleton.mpr ⟨h, rfl⟩
  tfae_have 11 → 2 := by
    intro h11 f
    obtain ⟨e, he, hspan⟩ := h11 f
    have he2 : e * e = e := he
    have hf_mem : f ∈ Ideal.span ({e} : Set S) := hspan ▸ Ideal.subset_span rfl
    have he_mem : e ∈ Ideal.span ({f} : Set S) := hspan.symm ▸ Ideal.subset_span rfl
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hf_mem
    obtain ⟨l, hl⟩ := Ideal.mem_span_singleton.mp he_mem
    refine ⟨l ^ 2 * k, ?_⟩
    calc f = e * k := hk
      _ = (e * e) * k := by rw [he2]
      _ = (f * l) * (f * l) * k := by rw [hl]
      _ = f ^ 2 * (l ^ 2 * k) := by ring
  tfae_have 3 → 14 := by
    intro h3 I
    refine Set.Subset.antisymm (fun f hf ↦ mem_zSubringPreimage_iff.mpr fun E hE ↦ ?_)
      (zSubringPreimage_zIdealSet_subset S I)
    obtain ⟨hEm, hsub⟩ := mem_zAmbientSet_iff.mp hE
    obtain ⟨_, hreg⟩ := mem_zSet_iff.mp (h3 f)
    exact subset_zIdealSet_of_mem hf
      (mem_zSet_iff.mpr ⟨hEm, hreg.mono (Set.compl_subset_compl.mpr hsub)⟩)
  tfae_have 14 → 1 := by
    intro h14 P hP
    obtain ⟨M, hMmax, hPM⟩ := P.exists_le_maximal hP.ne_top
    have hPM_eq : P = M := by
      apply SetLike.coe_injective
      rw [h14 P, h14 M,
        zIdealSet_eq_of_isPseudoPrimeIdeal_le_isMaximal
          (Ideal.IsPrime.isPseudoPrimeIdeal hP) hMmax hPM]
    exact hPM_eq ▸ hMmax
  tfae_finish

/-! ### 4. Ergonomic Pairwise Equivalences and Canonical Regularity Instances -/

/-- A $\chi$-ring `S` is von Neumann regular iff every prime ideal of `S` is maximal. -/
theorem isVonNeumannRegular_iff_prime_isMaximal (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔ ∀ P : Ideal S, P.IsPrime → P.IsMaximal :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 1)

/-- A $\chi$-ring `S` is von Neumann regular iff `zeroSet f.1 ∈ zSet S f` for every `f : S`. -/
theorem isVonNeumannRegular_iff_zeroSet_mem_zSet (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔ ∀ f : S, zeroSet f.1 ∈ zSet S f :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 3)

/-- A $\chi$-ring `S` is von Neumann regular iff `zeroSetImage S` restricts to a bijection from
proper ideals of `S` onto $\mathcal{A}$-filters on `X`. -/
theorem isVonNeumannRegular_iff_bijOn_zeroSetImage (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔
      Set.BijOn (zeroSetImage S) {I : Ideal S | I ≠ ⊤}
        {F : Set (Set X) | IsMeasurableFilter F} :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 5)

/-- A $\chi$-ring `S` is von Neumann regular iff every two-generator ideal `<f, g>` coincides with
`<f ^ 2 + g ^ 2>`. -/
theorem isVonNeumannRegular_iff_span_pair_eq_span_add_sq (S : Subring (MeasurableFun X))
    [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔
      ∀ f g : S, Ideal.span ({f, g} : Set S) = Ideal.span ({f ^ 2 + g ^ 2} : Set S) :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 6)

/-- A $\chi$-ring `S` is von Neumann regular iff zero-set inclusion `zeroSet f.1 ⊆ zeroSet g.1`
implies divisibility `f ∣ g` in `S`. -/
theorem isVonNeumannRegular_iff_dvd_of_zeroSet_subset (S : Subring (MeasurableFun X))
    [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔ ∀ f g : S, zeroSet f.1 ⊆ zeroSet g.1 → f ∣ g :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 9)

/-- A $\chi$-ring `S` is von Neumann regular iff every ideal of `S` is a $\mathcal{Z}_S$-ideal. -/
theorem isVonNeumannRegular_iff_forall_isZSIdeal (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔ ∀ I : Ideal S, IsZSIdeal S I :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 10)

/-- A $\chi$-ring `S` is von Neumann regular iff every principal ideal of `S` is generated by an
idempotent element. -/
theorem isVonNeumannRegular_iff_forall_exists_isIdempotentElem_span_eq
    (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔
      ∀ f : S, ∃ e : S, IsIdempotentElem e ∧
        Ideal.span ({f} : Set S) = Ideal.span ({e} : Set S) :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 11)

/-- A $\chi$-ring `S` is von Neumann regular iff `(I : Set S) = zSubringPreimage S (zIdealSet S I)`
for every ideal `I` of `S`. -/
theorem isVonNeumannRegular_iff_eq_zSubringPreimage_zIdealSet (S : Subring (MeasurableFun X))
    [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔
      ∀ I : Ideal S, (I : Set S) = zSubringPreimage S (zIdealSet S I) :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 14)

/-- A $\chi$-ring `S` is von Neumann regular iff every ideal of `S` is a ring $z$-ideal. -/
theorem isVonNeumannRegular_iff_forall_isZIdeal (S : Subring (MeasurableFun X)) [IsChiRing S] :
    Ring.IsVonNeumannRegular S ↔ ∀ I : Ideal S, I.IsZIdeal :=
  isVonNeumannRegular_iff_forall_exists_sq_mul.trans
    ((isVonNeumannRegular_chiRing_tfae S).out 2 15)

/-- In a von Neumann regular $\chi$-ring `S`, an element `f : S` is a unit iff `zeroSet f.1 = ∅`. -/
theorem isUnit_iff_zeroSet_eq_empty_of_isVonNeumannRegular {S : Subring (MeasurableFun X)}
    [IsChiRing S] [Ring.IsVonNeumannRegular S] {f : S} :
    IsUnit f ↔ zeroSet f.1 = ∅ := by
  refine ⟨fun hf ↦ isUnit_measurableFun_iff_zeroSet_eq_empty.mp (S.subtype.isUnit_map hf),
    fun h0 ↦ empty_mem_zSet_iff_isUnit.mp ?_⟩
  rw [← h0]
  exact (isVonNeumannRegular_iff_zeroSet_mem_zSet S).mp inferInstance f

/-- The top subring `⊤ : Subring (MeasurableFun X)` is von Neumann regular. -/
instance instIsVonNeumannRegularTop :
    Ring.IsVonNeumannRegular (⊤ : Subring (MeasurableFun X)) :=
  (RingEquiv.isVonNeumannRegular_iff Subring.topEquiv).mpr inferInstance

/-- The $\chi$-ring `simpleSubring X` of simple measurable functions is von Neumann regular on
every measurable space `X` (providing a proper von Neumann regular $\chi$-ring whenever the
$\sigma$-algebra on `X` is infinite, e.g. on Borel `[0, 1]`). -/
instance instIsVonNeumannRegularSimpleSubring :
    Ring.IsVonNeumannRegular (simpleSubring X) := by
  refine Ring.isVonNeumannRegular_iff.mpr fun f ↦ ?_
  have hinv : pointwiseInv f.1 ∈ simpleSubring X :=
    mem_simpleSubring_iff.mpr <|
      ((mem_simpleSubring_iff.mp f.2).image Inv.inv).subset <| by
        rintro _ ⟨x, rfl⟩
        exact ⟨f.1 x, ⟨x, rfl⟩, rfl⟩
  exact ⟨⟨pointwiseInv f.1, hinv⟩, Subtype.ext (mul_pointwiseInv_mul_self f.1)⟩

end VonNeumannRegularityTFAE

/-! ### 5. Non-Von Neumann Regularity of $\mathcal{M}_F$ and Proper Intermediate Rings -/

section NonVonNeumannRegularity

variable {X : Type*} [MeasurableSpace X]

/-- Over a nonempty measurable space `X`, `finiteIntRangeSubring X` is not von Neumann regular. -/
theorem not_isVonNeumannRegular_finiteIntRangeSubring [Nonempty X] :
    ¬ Ring.IsVonNeumannRegular (finiteIntRangeSubring X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  intro hvnr
  obtain ⟨g, hg⟩ := Ring.isVonNeumannRegular_iff.mp hvnr 2
  have hval := congrArg (evalIntRingHom x₀) hg
  simp only [map_mul, map_ofNat] at hval
  omega

/-- Every von Neumann regular intermediate ring of measurable functions coincides with the full
ambient ring `⊤ : Subring (MeasurableFun X)`. -/
theorem eq_top_of_isIntermediateMeasurableRing_of_isVonNeumannRegular
    (S : Subring (MeasurableFun X)) [IsIntermediateMeasurableRing S]
    [Ring.IsVonNeumannRegular S] :
    S = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  let u : MeasurableFun X :=
    ⟨fun x ↦ (1 + g x ^ 2)⁻¹, (measurable_const.add (g.measurable.pow_const 2)).inv⟩
  let w : MeasurableFun X :=
    ⟨fun x ↦ g x * (1 + g x ^ 2)⁻¹, g.measurable.mul u.measurable⟩
  have hu_mem : u ∈ boundedSubring X := by
    refine mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩
    change |(1 + g x ^ 2)⁻¹| ≤ 1
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (g x)])
  have hw_mem : w ∈ boundedSubring X := by
    refine mem_boundedSubring_iff.mpr ⟨1, fun x ↦ ?_⟩
    change |g x * (1 + g x ^ 2)⁻¹| ≤ 1
    have hinv_pos : (0 : ℝ) < (1 + g x ^ 2)⁻¹ := by positivity
    rw [abs_mul, abs_of_pos hinv_pos]
    have hle : |g x| ≤ 1 + g x ^ 2 := by
      rcases abs_cases (g x) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
        nlinarith [sq_nonneg (g x - 1), sq_nonneg (g x + 1)]
    calc |g x| * (1 + g x ^ 2)⁻¹
        ≤ (1 + g x ^ 2) * (1 + g x ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hle hinv_pos.le
      _ = 1 := mul_inv_cancel₀ (by positivity)
  let uS : S := ⟨u, IsIntermediateMeasurableRing.bounded_le hu_mem⟩
  let wS : S := ⟨w, IsIntermediateMeasurableRing.bounded_le hw_mem⟩
  have hzu : zeroSet uS.1 ⊆ zeroSet (1 : S).1 := by
    intro x hx
    have hpos : (0 : ℝ) < (1 + g x ^ 2)⁻¹ := by positivity
    exact False.elim (hpos.ne' (mem_zeroSet_iff.mp hx))
  obtain ⟨vS, hvS⟩ :=
    (isVonNeumannRegular_iff_dvd_of_zeroSet_subset S).mp inferInstance uS 1 hzu
  have hg_eq : g = (wS * vS).1 := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    have hvx : u x * vS.1 x = 1 := by
      simpa using (DFunLike.congr_fun (congrArg Subtype.val hvS) x).symm
    calc g x = g x * (u x * vS.1 x) := by rw [hvx, mul_one]
      _ = w x * vS.1 x := by
          change g x * ((1 + g x ^ 2)⁻¹ * vS.1 x) = (g x * (1 + g x ^ 2)⁻¹) * vS.1 x
          ring
      _ = (wS * vS).1 x := rfl
  rw [hg_eq]
  exact (wS * vS).2

/-- No proper intermediate ring of measurable functions (`S ≠ ⊤`) is von Neumann regular. -/
theorem not_isVonNeumannRegular_of_isIntermediateMeasurableRing_of_ne_top
    (S : Subring (MeasurableFun X)) [IsIntermediateMeasurableRing S] (hne : S ≠ ⊤) :
    ¬ Ring.IsVonNeumannRegular S :=
  fun h ↦ hne (@eq_top_of_isIntermediateMeasurableRing_of_isVonNeumannRegular X _ S _ h)

/-- An intermediate ring `S` of measurable functions is von Neumann regular if and only if
`S = ⊤`. -/
theorem isVonNeumannRegular_iff_eq_top_of_isIntermediateMeasurableRing
    (S : Subring (MeasurableFun X)) [IsIntermediateMeasurableRing S] :
    Ring.IsVonNeumannRegular S ↔ S = ⊤ :=
  ⟨fun h ↦ @eq_top_of_isIntermediateMeasurableRing_of_isVonNeumannRegular X _ S _ h,
    fun h ↦ h ▸ inferInstance⟩

/-- On the Borel measurable space `ℝ`, `boundedSubring ℝ` is strictly smaller than `⊤`. -/
theorem boundedSubring_real_ne_top : boundedSubring ℝ ≠ ⊤ := by
  intro htop
  let idFun : MeasurableFun ℝ := ⟨id, measurable_id⟩
  have hid : idFun ∈ boundedSubring ℝ := htop.symm ▸ Subring.mem_top idFun
  obtain ⟨C, hC⟩ := mem_boundedSubring_iff.mp hid
  have hle : |max C 0 + 1| ≤ C := hC (max C 0 + 1)
  rw [abs_of_pos (by positivity)] at hle
  linarith [le_max_left C 0]

/-- Concrete witness: the bounded Borel measurable function ring `boundedSubring ℝ` is not von
Neumann regular. -/
theorem not_isVonNeumannRegular_boundedSubring_real :
    ¬ Ring.IsVonNeumannRegular (boundedSubring ℝ) :=
  not_isVonNeumannRegular_of_isIntermediateMeasurableRing_of_ne_top
    (boundedSubring ℝ) boundedSubring_real_ne_top

end NonVonNeumannRegularity

end Papers.arxiv_2408_00505
