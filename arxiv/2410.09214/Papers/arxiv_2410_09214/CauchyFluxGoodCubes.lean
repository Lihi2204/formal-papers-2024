module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxGlobalRecovery
public import Papers.arxiv_2410_09214.CauchyFluxUniqueness
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# Local Recovery on Almost All Cubes and Countable Good Cube Collections

This module formalizes Section 9.1, Equation (9.5) and Lemmas 9.2 and 9.3
(`\label{eq:flux_hyperplane_equality}`, `\label{lem:local_cube_recovery}`, and
`\label{lem:good_cube_collection}`, lines 3820–3939) of Gui-Qiang G. Chen, Christopher Irving, and
Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), under standard Lean axioms.

## Main declarations & source correspondence

- **Scaled dominating measure and exterior normal-trace measure**:
  `domScale`, `variation_constructedFluxField_le_domScale`,
  `isCauchyFlux_normalTrace_constructedFluxField`,
  `existsUnique_hasNormalTraceMeasure_constructedFluxField`, `exteriorNormalTraceMeasure`.
- **Equation (9.5) (`\label{eq:flux_hyperplane_equality}`, lines 3838–3843)**:
  `ae_extendedCauchyFluxMeasure_eq_of_constructedFluxCoordMeasure_eq`,
  `ae_extendedCauchyFluxMeasure_constructedFluxField_eq`.
- **Lemma 9.2 (`\label{lem:local_cube_recovery}`, `\label{eq:cube_localrecovery}`, lines
  3822–3863)**: `ae_translate_local_cube_recovery`.
- **Lemma 9.3 (`\label{lem:good_cube_collection}`, items (i)–(vi), lines 3870–3939)**:
  `IsGoodCubeShift`, `ae_isGoodCubeShift`, `exists_isGoodCubeShift`, `goodCubeCollection`,
  `countable_goodCubeCollection`, `isGoodCubeShift_cube_props`, `inter_mem_goodCubeCollection`,
  `open_eq_biUnion_goodCubeCollection`, `exists_good_cube_collection`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open ContinuousLinearMap Filter Function MeasureTheory MeasureTheory.Measure Metric Set
  TopologicalSpace
open scoped CompactlySupported ContDiff ENNReal MeasureTheory NNReal RealInnerProductSpace Topology

local notation "Euc" => EuclideanSpace ℝ
local notation "VecM" n => VectorMeasure (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))
local notation "mulRR" => ContinuousLinearMap.mul ℝ ℝ

/-! ### 1. Positive-scalar dominating measure and exterior normal-trace measure -/

section DomScaleAndNormalTraceFlux

variable {n : ℕ}

/-- Positive finite dimension-dependent scaling factor $\max(1, n) \in \mathbb{R}_{\ge 0}^\infty$
ensuring $|\mathbf{F}| \le \mathrm{domScale}\,n \cdot \mu$ for all $n \ge 0$ while preserving
`adaptedOpenClass` and `strongAdaptedOpenClass`. -/
def domScale (n : ℕ) : ℝ≥0∞ := max 1 (n : ℝ≥0∞)

theorem domScale_ne_zero (n : ℕ) : domScale n ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (le_max_left 1 (n : ℝ≥0∞)))

theorem domScale_ne_top (n : ℕ) : domScale n ≠ ⊤ := by
  simp [domScale]

theorem nat_le_domScale (n : ℕ) : (n : ℝ≥0∞) ≤ domScale n :=
  le_max_right 1 (n : ℝ≥0∞)

instance isFiniteMeasure_domScale_smul (n : ℕ) (μ : Measure (Euc (Fin n))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (domScale n • μ) :=
  ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (domScale_ne_top n).lt_top (measure_lt_top μ univ)⟩

theorem isMeasureConcentratedOn_domScale_smul (n : ℕ) {Ω : Set (Euc (Fin n))}
    {μ : Measure (Euc (Fin n))} (hμ : IsMeasureConcentratedOn μ Ω) :
    IsMeasureConcentratedOn (domScale n • μ) Ω := by
  rw [isMeasureConcentratedOn_iff, smul_apply, smul_eq_mul, isMeasureConcentratedOn_iff.mp hμ,
    mul_zero]

theorem variation_constructedFluxField_le_domScale {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    (constructedFluxField Ω σ μ ℱ).variation ≤ domScale n • μ :=
  (variation_constructedFluxField_le hℱ).trans <|
    Measure.le_intro fun B _ _ ↦ by
      simp only [smul_apply, nsmul_eq_mul, smul_eq_mul]
      gcongr; exact nat_le_domScale n

/-- The normal-trace functional of `constructedFluxField Ω σ μ ℱ` is a Cauchy flux on `Ω` with
source `σ` and dominating measure `domScale n • μ` (which has the same adapted classes as `μ`). -/
theorem isCauchyFlux_normalTrace_constructedFluxField {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    IsCauchyFlux Ω σ (domScale n • μ)
      (normalTraceCauchyFlux ⟨Ω, hℱ.isOpen_domain⟩ (constructedFluxField Ω σ μ ℱ)) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hF := isExtendedDivMeasure_constructedFluxField hℱ
  have hℱ_F := isCauchyFlux_normalTraceCauchyFlux ⟨Ω, hℱ.isOpen_domain⟩ hF
    (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
    (variation_constructedFluxField_le_domScale hℱ)
  change IsCauchyFlux Ω (-divMeasure Ω (constructedFluxField Ω σ μ ℱ)) (domScale n • μ)
    (normalTraceCauchyFlux ⟨Ω, hℱ.isOpen_domain⟩ (constructedFluxField Ω σ μ ℱ)) at hℱ_F
  rwa [neg_divMeasure_constructedFluxField hℱ] at hℱ_F

/-- On every `U ∈ adaptedOpenClass Ω μ`, `constructedFluxField Ω σ μ ℱ` admits a unique normal
trace measure `ν`, coinciding with `cauchyFluxMeasure` of `normalTraceCauchyFlux`. -/
theorem existsUnique_hasNormalTraceMeasure_constructedFluxField {Ω U : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (hU : U ∈ adaptedOpenClass Ω μ) :
    ∃! ν : SignM n, HasNormalTraceMeasure Ω (constructedFluxField Ω σ μ ℱ) U ν := by
  have hU' : U ∈ adaptedOpenClass Ω (domScale n • μ) := by
    rwa [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
  exact existsUnique_hasNormalTraceMeasure_of_mem_adaptedOpenClass ⟨Ω, hℱ.isOpen_domain⟩
    (isExtendedDivMeasure_constructedFluxField hℱ) (variation_constructedFluxField_le_domScale hℱ)
    hU'

/-- Exterior normal-trace signed Borel measure
$(\mathbf{F} \cdot \nu)_{\partial \overline{V}^{\mathrm{c}}}$ on $\partial V$ defined via Remark 7.7
(`complementCauchyFluxMeasure`) applied to `normalTraceCauchyFlux Ω F`. -/
noncomputable def exteriorNormalTraceMeasure (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (V : Set (Euc (Fin n))) : SignM n :=
  complementCauchyFluxMeasure (Ω : Set (Euc (Fin n))) (normalTraceCauchyFlux Ω F) V

theorem exteriorNormalTraceMeasure_def (Ω : Opens (Euc (Fin n))) (F : VecM n)
    (V : Set (Euc (Fin n))) :
    exteriorNormalTraceMeasure Ω F V =
      complementCauchyFluxMeasure (Ω : Set (Euc (Fin n))) (normalTraceCauchyFlux Ω F) V := (rfl)

end DomScaleAndNormalTraceFlux

/-! ### 2. Equation (9.5) and Lemma 9.2: Local cube recovery almost everywhere -/

section LocalCubeRecovery

variable {n : ℕ}

private lemma ae_eq_zero_of_forall_setIntegral_Ioo_rat_eq_zero_local {h : ℝ → ℝ}
    (hh : Integrable h volume) (hIoo : ∀ q₁ q₂ : ℚ, ∫ t in Ioo (q₁ : ℝ) (q₂ : ℝ), h t = 0) :
    h =ᵐ[volume] 0 := by
  let h' : ℝ → ℝ := hh.1.mk h
  have hh_ae : h =ᵐ[volume] h' := hh.1.ae_eq_mk
  have hh'_m : Measurable h' := hh.1.measurable_mk
  have hh'_int : Integrable h' volume := hh.congr hh_ae
  let hp : ℝ → ℝ := fun t ↦ max (h' t) 0
  let hn : ℝ → ℝ := fun t ↦ max (-h' t) 0
  have hhp_m : Measurable hp := hh'_m.max measurable_const
  have hhn_m : Measurable hn := hh'_m.neg.max measurable_const
  have hhp_int : Integrable hp volume := hh'_int.pos_part
  have hhn_int : Integrable hn volume := hh'_int.neg.pos_part
  let νp : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (hp t))
  let νn : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (hn t))
  have hνp_fin : νp univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_eNorm hp).trans_lt hhp_int.hasFiniteIntegral
  have hνn_fin : νn univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_ofReal_le_lintegral_eNorm hn).trans_lt hhn_int.hasFiniteIntegral
  let 𝒜 : Set (Set ℝ) := {A | ∃ q₁ q₂ : ℚ, q₁ < q₂ ∧ A = Ioo (q₁ : ℝ) (q₂ : ℝ)}
  have hpi : IsPiSystem 𝒜 := by
    rintro A ⟨q₁, q₂, _, rfl⟩ B ⟨r₁, r₂, _, rfl⟩ hne
    rw [Ioo_inter_Ioo, ← Rat.cast_max, ← Rat.cast_min] at hne ⊢
    obtain ⟨z, hz1, hz2⟩ := hne
    have hlt : max q₁ r₁ < min q₂ r₂ := by
      exact_mod_cast (hz1.trans hz2 : ((max q₁ r₁ : ℚ) : ℝ) < ((min q₂ r₂ : ℚ) : ℝ))
    exact ⟨max q₁ r₁, min q₂ r₂, hlt, rfl⟩
  have hgen : MeasurableSpace.generateFrom 𝒜 = (inferInstance : MeasurableSpace ℝ) := by
    rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Ioo_rat]
    congr 1; ext A; simp [𝒜]
  have hexh : ∃ B : ℕ → Set ℝ, (∀ k, B k ∈ 𝒜 ∧ νp (B k) ≠ ⊤) ∧ (⋃ k, B k) = univ := by
    refine ⟨fun k ↦ Ioo (-((k : ℝ) + 1)) ((k : ℝ) + 1),
      fun k ↦ ⟨⟨-(k + 1), k + 1, by linarith [Nat.cast_nonneg (α := ℚ) k], by push_cast; rfl⟩,
      ((measure_mono (subset_univ _)).trans_lt hνp_fin).ne⟩, eq_univ_of_forall fun t ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_gt |t|
    exact mem_iUnion.mpr ⟨k, by
      have habs := abs_lt.mp (hk.trans (lt_add_one (k : ℝ)))
      exact ⟨by linarith, by linarith⟩⟩
  have heq_𝒜 : ∀ A ∈ 𝒜, νp A = νn A := by
    rintro _ ⟨q₁, q₂, _, rfl⟩
    let I := Ioo (q₁ : ℝ) (q₂ : ℝ)
    have hdiff : ∫ t in I, (hp t - hn t) ∂volume = 0 := by
      have hpt (t : ℝ) : hp t - hn t = h' t := max_zero_sub_max_neg_zero_eq_self (h' t)
      simp_rw [hpt]
      rw [← setIntegral_congr_ae measurableSet_Ioo (hh_ae.mono fun _ h _ ↦ h)]
      exact hIoo q₁ q₂
    rw [integral_sub hhp_int.integrableOn hhn_int.integrableOn, sub_eq_zero] at hdiff
    have hp_eq : (νp I).toReal = ∫ t in I, hp t ∂volume := by
      rw [withDensity_apply _ measurableSet_Ioo]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
        hhp_m.aestronglyMeasurable.restrict).symm
    have hn_eq : (νn I).toReal = ∫ t in I, hn t ∂volume := by
      rw [withDensity_apply _ measurableSet_Ioo]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ le_max_right _ _)
        hhn_m.aestronglyMeasurable.restrict).symm
    exact (ENNReal.toReal_eq_toReal_iff' ((measure_mono (subset_univ _)).trans_lt hνp_fin).ne
      ((measure_mono (subset_univ _)).trans_lt hνn_fin).ne).mp (by linarith)
  have hν_eq : νp = νn := measure_eq_of_eq_on_piSystem_exhausting hpi hgen hexh heq_𝒜
  have hae_enn := withDensity_eq_iff_of_sigmaFinite hhp_m.ennreal_ofReal.aemeasurable
    hhn_m.ennreal_ofReal.aemeasurable |>.mp hν_eq
  filter_upwards [hh_ae, hae_enn] with t ht henn
  rw [ht, Pi.zero_apply]
  have htr : hp t = hn t := by
    have := congrArg ENNReal.toReal henn
    rwa [ENNReal.toReal_ofReal (le_max_right _ _),
      ENNReal.toReal_ofReal (le_max_right _ _)] at this
  linarith [max_zero_sub_max_neg_zero_eq_self (h' t), htr]

/-- If two Cauchy fluxes on `Ω` construct the same `j`-th coordinate signed measure, then their
extended hyperplane Cauchy flux measures on `coordHalfSpacePos j t` agree for a.e. `t ∈ ℝ`. -/
theorem ae_extendedCauchyFluxMeasure_eq_of_constructedFluxCoordMeasure_eq {Ω : Set (Euc (Fin n))}
    {σ₁ σ₂ : SignM n} {μ₁ μ₂ : Measure (Euc (Fin n))}
    {ℱ₁ ℱ₂ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ₁ : IsCauchyFlux Ω σ₁ μ₁ ℱ₁) (hℱ₂ : IsCauchyFlux Ω σ₂ μ₂ ℱ₂) (j : Fin n)
    (heq : constructedFluxCoordMeasure Ω σ₁ μ₁ ℱ₁ j =
      constructedFluxCoordMeasure Ω σ₂ μ₂ ℱ₂ j) :
    ∀ᵐ t : ℝ ∂volume, extendedCauchyFluxMeasure Ω ℱ₁ (coordHalfSpacePos j t) =
      extendedCauchyFluxMeasure Ω ℱ₂ (coordHalfSpacePos j t) := by
  let _ := hℱ₁.isFiniteMeasure_mu
  let _ := hℱ₂.isFiniteMeasure_mu
  obtain ⟨gSeq, hgSeq⟩ := MeasureTheory.exists_isInductiveLimitDenseSeq (Euc (Fin n)) ℝ
  let τ₁ : ℝ → SignM n := hyperplaneFluxSliceMeasure Ω σ₁ μ₁ ℱ₁ j
  let τ₂ : ℝ → SignM n := hyperplaneFluxSliceMeasure Ω σ₂ μ₂ ℱ₂ j
  have hae_k (k : ℕ) : ∀ᵐ t : ℝ ∂volume,
      ∫ᵛ x, gSeq k x ∂[mulRR; τ₁ t] = ∫ᵛ x, gSeq k x ∂[mulRR; τ₂ t] := by
    obtain ⟨Mk, hMk⟩ := (gSeq k).continuous.norm.bddAbove_range_of_hasCompactSupport
      (gSeq k).hasCompactSupport.norm
    have hgk_bdd (x : Euc (Fin n)) : |gSeq k x| ≤ max Mk 0 :=
      (Real.norm_eq_abs _).symm.trans_le ((hMk ⟨x, rfl⟩).trans (le_max_left _ _))
    have hint1 := (integral_constructedFluxCoordMeasure_eq hℱ₁ j
      (g := fun x ↦ (gSeq k : Euc (Fin n) → ℝ) x) (gSeq k).continuous.measurable hgk_bdd).1
    have hint2 := (integral_constructedFluxCoordMeasure_eq hℱ₂ j
      (g := fun x ↦ (gSeq k : Euc (Fin n) → ℝ) x) (gSeq k).continuous.measurable hgk_bdd).1
    have hdiff_zero : (fun t : ℝ ↦ (∫ᵛ x, gSeq k x ∂[mulRR; τ₁ t]) -
        (∫ᵛ x, gSeq k x ∂[mulRR; τ₂ t])) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_forall_setIntegral_Ioo_rat_eq_zero_local (hint1.sub hint2)
        fun q₁ q₂ ↦ ?_
      let I := Ioo (q₁ : ℝ) (q₂ : ℝ)
      let φ : Euc (Fin n) → ℝ := fun x ↦ I.indicator 1 (x.ofLp j) * gSeq k x
      have hφ_m : Measurable φ :=
        ((measurable_const.indicator measurableSet_Ioo).comp
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable).mul
          (gSeq k).continuous.measurable
      have hφ_bdd (x : Euc (Fin n)) : |φ x| ≤ max Mk 0 := by
        dsimp [φ]; rw [abs_mul]
        have hi : |I.indicator (1 : ℝ → ℝ) (x.ofLp j)| ≤ 1 := by
          by_cases h : x.ofLp j ∈ I <;> simp [h]
        exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans (hgk_bdd x)
      have heq1 := (integral_constructedFluxCoordMeasure_eq hℱ₁ j hφ_m hφ_bdd).2
      have heq2 := (integral_constructedFluxCoordMeasure_eq hℱ₂ j hφ_m hφ_bdd).2
      rw [heq] at heq1
      have hslice (τ : ℝ → SignM n)
          (hconc_all : ∀ t, IsConcentratedOn (τ t) (coordHyperplane j t)) (t : ℝ) :
          ∫ᵛ x, φ x ∂[mulRR; τ t] =
            I.indicator (fun s ↦ ∫ᵛ x, gSeq k x ∂[mulRR; τ s]) t := by
        have hae : φ =ᵐ[(τ t).variation] fun x ↦ I.indicator 1 t * gSeq k x := by
          filter_upwards [measure_eq_zero_iff_ae_notMem.mp
            (isConcentratedOn_iff.mp (hconc_all t))] with x hx
          have hxj : x.ofLp j = t := by simpa [mem_coordHyperplane] using hx
          simp [φ, hxj]
        rw [VectorMeasure.integral_congr_ae hae]
        by_cases ht : t ∈ I <;> simp [ht]
      have hconc1 (t : ℝ) :=
        (isConcentratedOn_hyperplaneFluxSliceMeasure Ω σ₁ μ₁ ℱ₁ j t).mono inter_subset_right
      have hconc2 (t : ℝ) :=
        (isConcentratedOn_hyperplaneFluxSliceMeasure Ω σ₂ μ₂ ℱ₂ j t).mono inter_subset_right
      simp_rw [hslice (hyperplaneFluxSliceMeasure Ω σ₁ μ₁ ℱ₁ j) hconc1] at heq1
      simp_rw [hslice (hyperplaneFluxSliceMeasure Ω σ₂ μ₂ ℱ₂ j) hconc2] at heq2
      rw [integral_indicator measurableSet_Ioo] at heq1 heq2
      dsimp only [τ₁, τ₂]
      rw [integral_sub hint1.integrableOn hint2.integrableOn]; linarith
    exact hdiff_zero.mono fun _ ht ↦ sub_eq_zero.mp ht
  have hbad1 := volume_badHyperplaneSetK hℱ₁.isOpen_domain σ₁ hℱ₁.isMeasureConcentratedOn_mu j
  have hbad2 := volume_badHyperplaneSetK hℱ₂.isOpen_domain σ₂ hℱ₂.isMeasureConcentratedOn_mu j
  have hmul_norm : ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by simp
  filter_upwards [ae_all_iff.mpr hae_k, measure_eq_zero_iff_ae_notMem.mp hbad1,
    measure_eq_zero_iff_ae_notMem.mp hbad2] with t htk htK1 htK2
  have hτ_eq : τ₁ t = τ₂ t := by
    rw [← sub_eq_zero]
    refine VectorMeasure.eq_zero_of_integral_eq_zero_on_compactlySupported (τ₁ t - τ₂ t) fun f ↦ ?_
    obtain ⟨_, _, happrox⟩ := hgSeq.exists_tsupport_subset_and_forall_norm_sub_lt f
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    let d := τ₁ t - τ₂ t
    let M : ℝ := d.variation.real univ + 1
    have hM : 0 < M := by linarith [@measureReal_nonneg _ _ d.variation univ]
    obtain ⟨i, -, hi_err⟩ := happrox (ε / M) (div_pos hε hM)
    have hi0 : ∫ᵛ x, (gSeq i : Euc (Fin n) → ℝ) x ∂[mulRR; d] = 0 := by
      rw [VectorMeasure.integral_sub_vectorMeasure (f := fun x ↦ (gSeq i : Euc (Fin n) → ℝ) x)
        ((gSeq i).continuous.integrable_of_hasCompactSupport (gSeq i).hasCompactSupport)
        ((gSeq i).continuous.integrable_of_hasCompactSupport (gSeq i).hasCompactSupport),
        htk i, sub_self]
    have hsub : ∫ᵛ x, (f : Euc (Fin n) → ℝ) x ∂[mulRR; d] =
        ∫ᵛ x, ((f : Euc (Fin n) → ℝ) x - gSeq i x) ∂[mulRR; d] := by
      rw [VectorMeasure.integral_fun_sub (f := fun x ↦ (f : Euc (Fin n) → ℝ) x)
        (g := fun x ↦ (gSeq i : Euc (Fin n) → ℝ) x)
        (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
        ((gSeq i).continuous.integrable_of_hasCompactSupport (gSeq i).hasCompactSupport),
        hi0, sub_zero]
    change ‖∫ᵛ x, (f : Euc (Fin n) → ℝ) x ∂[mulRR; d]‖ ≤ ε
    rw [hsub]
    calc ‖∫ᵛ x, ((f : Euc (Fin n) → ℝ) x - gSeq i x) ∂[mulRR; d]‖
        ≤ (ε / M) * ‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * d.variation.real univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const
            (ae_of_all _ fun x ↦ by rw [norm_sub_rev]; exact (hi_err x).le)
      _ = (ε / M) * (‖(mulRR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * d.variation.real univ) := mul_assoc _ _ _
      _ ≤ (ε / M) * M := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left (@measureReal_nonneg _ _ d.variation univ) hmul_norm).trans
            (by dsimp [M]; linarith))
          (div_nonneg hε.le hM.le)
      _ = ε := div_mul_cancel₀ ε hM.ne'
  dsimp only [τ₁, τ₂] at hτ_eq
  rwa [hyperplaneFluxSliceMeasure_def, hyperplaneFluxSliceMeasure_def,
    ite_eq_right htK1, ite_eq_right htK2] at hτ_eq

/-- **Equation (9.5) (`\label{eq:flux_hyperplane_equality}`, `main.tex` lines 3838–3843)**:
for a.e. $t \in \mathbb{R}$, the hyperplane slice measure of `normalTraceCauchyFlux` of the
constructed field $\mathbf{F}$ coincides with $\mathcal{F}_{H_{j,+}^t}$. -/
theorem ae_extendedCauchyFluxMeasure_constructedFluxField_eq {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) :
    ∀ᵐ t : ℝ ∂volume,
      extendedCauchyFluxMeasure Ω
        (normalTraceCauchyFlux ⟨Ω, hℱ.isOpen_domain⟩ (constructedFluxField Ω σ μ ℱ))
        (coordHalfSpacePos j t) =
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) := by
  let _ := hℱ.isFiniteMeasure_mu
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
  let F := constructedFluxField Ω σ μ ℱ
  have hF : IsExtendedDivMeasure Ω F := isExtendedDivMeasure_constructedFluxField hℱ
  have hℱ_F := isCauchyFlux_normalTrace_constructedFluxField hℱ
  have hℱ_F_var : IsCauchyFlux Ω (-divMeasure Ω F) F.variation (normalTraceCauchyFlux Ω₀ F) :=
    isCauchyFlux_normalTraceCauchyFlux Ω₀ hF
      (isConcentratedOn_iff_isMeasureConcentratedOn_variation.mp hF.isConcentratedOn) le_rfl
  have hcoord_same :
      constructedFluxCoordMeasure Ω σ (domScale n • μ) (normalTraceCauchyFlux Ω₀ F) j =
        constructedFluxCoordMeasure Ω σ μ ℱ j := by
    have h1 : constructedFluxCoordMeasure Ω σ (domScale n • μ) (normalTraceCauchyFlux Ω₀ F) j =
        constructedFluxCoordMeasure Ω (-divMeasure Ω F) F.variation
          (normalTraceCauchyFlux Ω₀ F) j := by
      ext S hS
      rw [constructedFluxCoordMeasure_apply hℱ_F j hS,
        constructedFluxCoordMeasure_apply hℱ_F_var j hS]
    have h2 : coordSignedMeasure F j =
        constructedFluxCoordMeasure Ω (-divMeasure Ω F) F.variation
          (normalTraceCauchyFlux Ω₀ F) j :=
      coordSignedMeasure_eq_constructedFluxCoordMeasure Ω₀ hF j
    rw [h1, ← h2, coordSignedMeasure_constructedFluxField]
  exact ae_extendedCauchyFluxMeasure_eq_of_constructedFluxCoordMeasure_eq hℱ_F hℱ j hcoord_same

/-- **Lemma 9.2 (`\label{lem:local_cube_recovery}`, `\label{eq:cube_localrecovery}`, `main.tex`
lines 3822–3863)**: for any cube $Q(a,b)$ and $\mathcal{L}^n$-a.e. $x \in \mathbb{R}^n$, if
$Q_x = x + Q(a,b) \Subset \Omega$, then
$\mathcal{F}_{Q_x} = (\mathbf{F} \cdot \nu)_{\partial Q_x} =
-\mathcal{F}_{\overline{Q_x}^{\mathrm{c}}} =
-(\mathbf{F} \cdot \nu)_{\partial \overline{Q_x}^{\mathrm{c}}}$ as measures and on all Borel
$S \subseteq \partial Q_x$. -/
theorem ae_translate_local_cube_recovery {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    ∀ᵐ x : Euc (Fin n) ∂volume,
      let ax := fun i : Fin n ↦ x.ofLp i + a i
      let bx := fun i : Fin n ↦ x.ofLp i + b i
      let Qx := openCube ax bx
      let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
      let F := constructedFluxField Ω σ μ ℱ
      IsCompactlyContained Qx Ω →
        Qx ∈ strongAdaptedOpenClass Ω μ ∧
        (closure Qx)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧
        (∃! ν : SignM n, HasNormalTraceMeasure Ω F Qx ν) ∧
        (∀ ν : SignM n, HasNormalTraceMeasure Ω F Qx ν →
          cauchyFluxMeasure Ω ℱ Qx = ν ∧
          ν = -complementCauchyFluxMeasure Ω ℱ Qx ∧
          -complementCauchyFluxMeasure Ω ℱ Qx = -exteriorNormalTraceMeasure Ω₀ F Qx ∧
          ∀ S, MeasurableSet S → S ⊆ frontier Qx →
            ℱ Qx S = ν S ∧
            ν S = -complementCauchyFluxMeasure Ω ℱ Qx S ∧
            -complementCauchyFluxMeasure Ω ℱ Qx S = -exteriorNormalTraceMeasure Ω₀ F Qx S) := by
  let _ := hℱ.isFiniteMeasure_mu
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
  let F := constructedFluxField Ω σ μ ℱ
  let ℱ_F := normalTraceCauchyFlux Ω₀ F
  have hℱ_F := isCauchyFlux_normalTrace_constructedFluxField hℱ
  have hae_hyp : ∀ᵐ x : Euc (Fin n) ∂volume, ∀ i : Fin n,
      extendedCauchyFluxMeasure Ω ℱ_F (coordHalfSpacePos i (x.ofLp i + a i)) =
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (x.ofLp i + a i)) ∧
      extendedCauchyFluxMeasure Ω ℱ_F (coordHalfSpacePos i (x.ofLp i + b i)) =
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (x.ofLp i + b i)) := by
    rw [ae_all_iff]; intro i
    have hnull : volume {t : ℝ |
        extendedCauchyFluxMeasure Ω ℱ_F (coordHalfSpacePos i t) ≠
          extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t)} = 0 :=
      ae_iff.mp (ae_extendedCauchyFluxMeasure_constructedFluxField_eq hℱ i)
    exact (ae_iff.mpr (measure_mono_null (fun x hx ↦ hx)
          (volume_preimage_proj_add_eq_zero i (a i) hnull))).and
      (ae_iff.mpr (measure_mono_null (fun x hx ↦ hx)
          (volume_preimage_proj_add_eq_zero i (b i) hnull)))
  filter_upwards [ae_translate_cauchyFlux_openCube_eq_sum_pos_faces hℱ hab,
    ae_translate_cauchyFlux_openCube_eq_sum_pos_faces hℱ_F hab, hae_hyp] with x h1 h2 hslice
  dsimp only at h1 h2 ⊢
  obtain ⟨hxK, _, hloc⟩ := h1
  obtain ⟨_, _, hloc_F⟩ := h2
  intro hQx_Ω
  let ax := fun i : Fin n ↦ x.ofLp i + a i
  let bx := fun i : Fin n ↦ x.ofLp i + b i
  let Qx := openCube ax bx
  have habx : ∀ i : Fin n, ax i < bx i := fun i ↦ by dsimp [ax, bx]; linarith [hab i]
  have hgoodMu : ∀ i : Fin n, ax i ∉ badHyperplaneSetMu Ω μ i ∧ bx i ∉ badHyperplaneSetMu Ω μ i :=
    fun i ↦ ⟨fun hm ↦ (hxK i).1
        (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ i (Or.inl hm)),
      fun hm ↦ (hxK i).2
        (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ i (Or.inl hm))⟩
  have hQx_str : Qx ∈ strongAdaptedOpenClass Ω μ :=
    openCube_mem_strongAdaptedOpenClass hℱ.isOpen_domain hQx_Ω hgoodMu
  have hQx_ad : Qx ∈ adaptedOpenClass Ω μ :=
    strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hQx_str
  have hQx_ad' : Qx ∈ adaptedOpenClass Ω (domScale n • μ) := by
    rwa [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
  have hQxc_str : (closure Qx)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ :=
    compl_closure_openCube_mem_globalStrongAdaptedOpenClass hℱ.isOpen_domain habx hQx_Ω hgoodMu
  have hex_ν := existsUnique_hasNormalTraceMeasure_constructedFluxField hℱ hQx_ad
  obtain ⟨hm_eq, hm_neg, _⟩ := hloc hQx_Ω
  obtain ⟨hm_F_eq, hm_F_neg, _⟩ := hloc_F hQx_Ω
  have hmeas_eq_F : cauchyFluxMeasure Ω ℱ Qx = cauchyFluxMeasure Ω ℱ_F Qx := by
    rw [hm_eq, hm_F_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hslice i).1, (hslice i).2]
  refine ⟨hQx_str, hQxc_str, hex_ν, fun ν hν ↦ ?_⟩
  have hℱF_ν : cauchyFluxMeasure Ω ℱ_F Qx = ν :=
    cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ (isExtendedDivMeasure_constructedFluxField hℱ)
      (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
      (variation_constructedFluxField_le_domScale hℱ) hQx_ad' hν
  have h1 : cauchyFluxMeasure Ω ℱ Qx = ν := hmeas_eq_F.trans hℱF_ν
  have h2 : ν = -complementCauchyFluxMeasure Ω ℱ Qx := h1.symm.trans hm_neg
  have h3 : -complementCauchyFluxMeasure Ω ℱ Qx = -exteriorNormalTraceMeasure Ω₀ F Qx := by
    change -complementCauchyFluxMeasure Ω ℱ Qx = -complementCauchyFluxMeasure Ω ℱ_F Qx
    rw [← hm_neg, ← hm_F_neg, hmeas_eq_F]
  refine ⟨h1, h2, h3, fun S hS hSQx ↦ ?_⟩
  rw [← cauchyFluxMeasure_apply hℱ hQx_ad hS hSQx]
  exact ⟨congrArg (fun τ : SignM n ↦ τ S) h1,
    congrArg (fun τ : SignM n ↦ τ S) h2,
    congrArg (fun τ : SignM n ↦ τ S) h3⟩

end LocalCubeRecovery

/-! ### 3. Lemma 9.3: Countable collection of good cubes -/

section GoodCubeCollection

variable {n : ℕ}

/-- Shift $x_0 \in \mathbb{R}^n$ for which every rational coordinate hyperplane $x_{0,i} + q$ avoids
both `badHyperplaneSetK` sets and satisfies Equation (9.5), and every shifted rational cube has
vanishing $2$-skeleton collar mass for both $\mu$ and $\mathrm{domScale}\,n \cdot \mu$. -/
def IsGoodCubeShift (Ω : Set (Euc (Fin n))) (σ : SignM n) (μ : Measure (Euc (Fin n)))
    (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ) (x₀ : Euc (Fin n)) : Prop :=
  (∀ (q : ℚ) (i : Fin n),
    let t := x₀.ofLp i + (q : ℝ)
    t ∉ badHyperplaneSetK Ω σ μ i ∧
    t ∉ badHyperplaneSetK Ω σ (domScale n • μ) i ∧
    extendedCauchyFluxMeasure Ω
      (normalTraceCauchyFlux ⟨interior Ω, isOpen_interior⟩ (constructedFluxField Ω σ μ ℱ))
      (coordHalfSpacePos i t) =
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t)) ∧
  ∀ q₁ q₂ : Fin n → ℚ,
    let a := fun i : Fin n ↦ x₀.ofLp i + (q₁ i : ℝ)
    let b := fun i : Fin n ↦ x₀.ofLp i + (q₂ i : ℝ)
    HasNullCubeTwoSkeleton Ω μ a b ∧ HasNullCubeTwoSkeleton Ω (domScale n • μ) a b

theorem isGoodCubeShift_iff {Ω : Set (Euc (Fin n))} {σ : SignM n} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} {x₀ : Euc (Fin n)} :
    IsGoodCubeShift Ω σ μ ℱ x₀ ↔
      (∀ (q : ℚ) (i : Fin n),
        let t := x₀.ofLp i + (q : ℝ)
        t ∉ badHyperplaneSetK Ω σ μ i ∧
        t ∉ badHyperplaneSetK Ω σ (domScale n • μ) i ∧
        extendedCauchyFluxMeasure Ω
          (normalTraceCauchyFlux ⟨interior Ω, isOpen_interior⟩ (constructedFluxField Ω σ μ ℱ))
          (coordHalfSpacePos i t) =
          extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t)) ∧
      ∀ q₁ q₂ : Fin n → ℚ,
        let a := fun i : Fin n ↦ x₀.ofLp i + (q₁ i : ℝ)
        let b := fun i : Fin n ↦ x₀.ofLp i + (q₂ i : ℝ)
        HasNullCubeTwoSkeleton Ω μ a b ∧ HasNullCubeTwoSkeleton Ω (domScale n • μ) a b := Iff.rfl

theorem ae_isGoodCubeShift {Ω : Set (Euc (Fin n))} {σ : SignM n} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    ∀ᵐ x₀ : Euc (Fin n) ∂volume, IsGoodCubeShift Ω σ μ ℱ x₀ := by
  let _ := hℱ.isFiniteMeasure_mu
  have hΩ_eq : (⟨interior Ω, isOpen_interior⟩ : Opens (Euc (Fin n))) = ⟨Ω, hℱ.isOpen_domain⟩ :=
    Opens.ext hℱ.isOpen_domain.interior_eq
  have hae1 : ∀ᵐ x₀ : Euc (Fin n) ∂volume, ∀ (q : ℚ) (i : Fin n),
      let t := x₀.ofLp i + (q : ℝ)
      t ∉ badHyperplaneSetK Ω σ μ i ∧
      t ∉ badHyperplaneSetK Ω σ (domScale n • μ) i ∧
      extendedCauchyFluxMeasure Ω
        (normalTraceCauchyFlux ⟨interior Ω, isOpen_interior⟩ (constructedFluxField Ω σ μ ℱ))
        (coordHalfSpacePos i t) =
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i t) := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro i
    have hK1 := volume_badHyperplaneSetK hℱ.isOpen_domain σ hℱ.isMeasureConcentratedOn_mu i
    have hK2 := volume_badHyperplaneSetK hℱ.isOpen_domain σ
      (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu) i
    have hEq := ae_iff.mp (hΩ_eq ▸ ae_extendedCauchyFluxMeasure_constructedFluxField_eq hℱ i)
    exact (((ae_iff.mpr (measure_mono_null (fun x hx ↦ not_not.mp hx)
            (volume_preimage_proj_add_eq_zero i (q : ℝ) hK1))).and
        (ae_iff.mpr (measure_mono_null (fun x hx ↦ not_not.mp hx)
            (volume_preimage_proj_add_eq_zero i (q : ℝ) hK2)))).and
      (ae_iff.mpr (measure_mono_null (fun x hx ↦ hx)
          (volume_preimage_proj_add_eq_zero i (q : ℝ) hEq)))).mono fun x ⟨⟨ha, hb⟩, hc⟩ ↦
      ⟨ha, hb, hc⟩
  have hae2 : ∀ᵐ x₀ : Euc (Fin n) ∂volume, ∀ q₁ q₂ : Fin n → ℚ,
      let a := fun i : Fin n ↦ x₀.ofLp i + (q₁ i : ℝ)
      let b := fun i : Fin n ↦ x₀.ofLp i + (q₂ i : ℝ)
      HasNullCubeTwoSkeleton Ω μ a b ∧ HasNullCubeTwoSkeleton Ω (domScale n • μ) a b := by
    rw [ae_all_iff]; intro q₁; rw [ae_all_iff]; intro q₂
    filter_upwards [ae_translate_hasNullCubeTwoSkeleton hℱ.isOpen_domain
        hℱ.isMeasureConcentratedOn_mu (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ)),
      ae_translate_hasNullCubeTwoSkeleton hℱ.isOpen_domain
        (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
        (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ))] with x₀ h₁ h₂
    exact ⟨h₁.2, h₂.2⟩
  exact hae1.and hae2

theorem exists_isGoodCubeShift {Ω : Set (Euc (Fin n))} {σ : SignM n} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ} (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    ∃ x₀ : Euc (Fin n), IsGoodCubeShift Ω σ μ ℱ x₀ :=
  (ae_isGoodCubeShift hℱ).exists

/-- **Good cube collection $\mathcal{Q}_\Omega(x_0)$** (`\label{lem:good_cube_collection}`,
Equation (9.10), `main.tex` lines 3932–3935): all compactly contained shifted rational open cubes
$x_0 + Q(q_1, q_2) \Subset \Omega$ with $q_{1,i} < q_{2,i}$. -/
def goodCubeCollection (Ω : Set (Euc (Fin n))) (x₀ : Euc (Fin n)) : Set (Set (Euc (Fin n))) :=
  {Q | ∃ (q₁ q₂ : Fin n → ℚ), (∀ i : Fin n, q₁ i < q₂ i) ∧
    IsCompactlyContained
      (openCube (fun i ↦ x₀.ofLp i + (q₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂ i : ℝ))) Ω ∧
    Q = openCube (fun i ↦ x₀.ofLp i + (q₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂ i : ℝ))}

theorem mem_goodCubeCollection {Ω Q : Set (Euc (Fin n))} {x₀ : Euc (Fin n)} :
    Q ∈ goodCubeCollection Ω x₀ ↔ ∃ (q₁ q₂ : Fin n → ℚ), (∀ i : Fin n, q₁ i < q₂ i) ∧
      IsCompactlyContained
        (openCube (fun i ↦ x₀.ofLp i + (q₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂ i : ℝ))) Ω ∧
      Q = openCube (fun i ↦ x₀.ofLp i + (q₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂ i : ℝ)) := Iff.rfl

theorem countable_goodCubeCollection (Ω : Set (Euc (Fin n))) (x₀ : Euc (Fin n)) :
    (goodCubeCollection Ω x₀).Countable := by
  let f : (Fin n → ℚ) × (Fin n → ℚ) → Set (Euc (Fin n)) := fun p ↦
    openCube (fun i ↦ x₀.ofLp i + (p.1 i : ℝ)) (fun i ↦ x₀.ofLp i + (p.2 i : ℝ))
  refine (Set.countable_univ.image f).mono ?_
  rintro Q ⟨q₁, q₂, -, -, rfl⟩
  exact ⟨(q₁, q₂), mem_univ _, rfl⟩

theorem mu_frontier_openCube_eq_zero {Ω : Set (Euc (Fin n))} {μ : Measure (Euc (Fin n))}
    {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i) :
    μ (frontier (openCube a b)) = 0 := by
  have hfr_Ω : frontier (openCube a b) ⊆ Ω := frontier_subset_closure.trans hQΩ.closure_subset
  have hsub : frontier (openCube a b) ⊆
      ⋃ i : Fin n, ((Ω ∩ coordHyperplane i (a i)) ∪ (Ω ∩ coordHyperplane i (b i))) := by
    intro x hx
    have hxΩ := hfr_Ω hx
    rw [frontier_openCube_eq_iUnion_faces hab, mem_iUnion] at hx
    obtain ⟨i, hxa | hxb⟩ := hx
    · exact mem_iUnion.mpr ⟨i, Or.inl ⟨hxΩ, hxa.2⟩⟩
    · exact mem_iUnion.mpr ⟨i, Or.inr ⟨hxΩ, hxb.2⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_union_null ?_ ?_)
  · exact (notMem_badHyperplaneSetMu_iff.mp (hgood i).1).1
  · exact (notMem_badHyperplaneSetMu_iff.mp (hgood i).2).1

/-- Properties of an individual shifted rational cube under `IsGoodCubeShift`. -/
theorem isGoodCubeShift_cube_props {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {x₀ : Euc (Fin n)} (hx₀ : IsGoodCubeShift Ω σ μ ℱ x₀)
    {q₁ q₂ : Fin n → ℚ} (hq : ∀ i : Fin n, q₁ i < q₂ i)
    (hQΩ : IsCompactlyContained
      (openCube (fun i ↦ x₀.ofLp i + (q₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂ i : ℝ))) Ω) :
    let a := fun i : Fin n ↦ x₀.ofLp i + (q₁ i : ℝ)
    let b := fun i : Fin n ↦ x₀.ofLp i + (q₂ i : ℝ)
    let Q := openCube a b
    let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
    let F := constructedFluxField Ω σ μ ℱ
    Q ∈ strongAdaptedOpenClass Ω μ ∧
    (closure Q)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧
    μ (frontier Q) = 0 ∧
    cubeCollarLimit Ω μ a b (cubeTwoSkeleton a b) = 0 ∧
    TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ Q) (cubeCollarLimit Ω μ a b) ∧
    TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ (closure Q)ᶜ)
      (cubeCollarLimit Ω μ a b) ∧
    cauchyFluxMeasure Ω ℱ Q = ∑ i : Fin n,
      ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))).restrict
          (frontier Q ∩ coordHyperplane i (a i)) -
        (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (b i))).restrict
          (frontier Q ∩ coordHyperplane i (b i))) ∧
    cauchyFluxMeasure Ω ℱ Q = -complementCauchyFluxMeasure Ω ℱ Q ∧
    (∃! ν : SignM n, HasNormalTraceMeasure Ω F Q ν) ∧
    (∀ ν : SignM n, HasNormalTraceMeasure Ω F Q ν →
      cauchyFluxMeasure Ω ℱ Q = ν ∧
      ν = -complementCauchyFluxMeasure Ω ℱ Q ∧
      -complementCauchyFluxMeasure Ω ℱ Q = -exteriorNormalTraceMeasure Ω₀ F Q ∧
      ∀ S, MeasurableSet S → S ⊆ frontier Q →
        ℱ Q S = ν S ∧
        ν S = -complementCauchyFluxMeasure Ω ℱ Q S ∧
        -complementCauchyFluxMeasure Ω ℱ Q S = -exteriorNormalTraceMeasure Ω₀ F Q S) := by
  let _ := hℱ.isFiniteMeasure_mu
  let a := fun i : Fin n ↦ x₀.ofLp i + (q₁ i : ℝ)
  let b := fun i : Fin n ↦ x₀.ofLp i + (q₂ i : ℝ)
  let Q := openCube a b
  let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
  let F := constructedFluxField Ω σ μ ℱ
  let ℱ_F := normalTraceCauchyFlux Ω₀ F
  have hΩ_eq : (⟨interior Ω, isOpen_interior⟩ : Opens (Euc (Fin n))) = Ω₀ :=
    Opens.ext hℱ.isOpen_domain.interior_eq
  have hab : ∀ i : Fin n, a i < b i := fun i ↦ by
    dsimp [a, b]; linarith [show (q₁ i : ℝ) < (q₂ i : ℝ) by exact_mod_cast hq i]
  have hgoodK : ∀ i : Fin n, a i ∉ badHyperplaneSetK Ω σ μ i ∧ b i ∉ badHyperplaneSetK Ω σ μ i :=
    fun i ↦ ⟨(hx₀.1 (q₁ i) i).1, (hx₀.1 (q₂ i) i).1⟩
  have hgoodK_F : ∀ i : Fin n,
      a i ∉ badHyperplaneSetK Ω σ (domScale n • μ) i ∧
      b i ∉ badHyperplaneSetK Ω σ (domScale n • μ) i :=
    fun i ↦ ⟨(hx₀.1 (q₁ i) i).2.1, (hx₀.1 (q₂ i) i).2.1⟩
  have hgoodMu : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i :=
    fun i ↦ ⟨fun hm ↦ (hgoodK i).1
        (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ i (Or.inl hm)),
      fun hm ↦ (hgoodK i).2
        (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ i (Or.inl hm))⟩
  obtain ⟨hskel, hskel_F⟩ := hx₀.2 q₁ q₂
  have hQ_str : Q ∈ strongAdaptedOpenClass Ω μ :=
    openCube_mem_strongAdaptedOpenClass hℱ.isOpen_domain hQΩ hgoodMu
  have hQ_ad : Q ∈ adaptedOpenClass Ω μ :=
    strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ hQ_str
  have hQ_ad' : Q ∈ adaptedOpenClass Ω (domScale n • μ) := by
    rwa [adaptedOpenClass_smul Ω (domScale_ne_zero n) (domScale_ne_top n) μ]
  have hQc_str : (closure Q)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ :=
    compl_closure_openCube_mem_globalStrongAdaptedOpenClass hℱ.isOpen_domain hab hQΩ hgoodMu
  have hℱ_F := isCauchyFlux_normalTrace_constructedFluxField hℱ
  have hm_eq := cauchyFluxMeasure_openCube_eq_sum_pos_faces hℱ hab hQΩ hgoodK hskel
  have hm_neg := cauchyFluxMeasure_openCube_eq_neg_complement hℱ hab hQΩ hgoodK hskel
  have hm_F_eq := cauchyFluxMeasure_openCube_eq_sum_pos_faces hℱ_F hab hQΩ hgoodK_F hskel_F
  have hm_F_neg := cauchyFluxMeasure_openCube_eq_neg_complement hℱ_F hab hQΩ hgoodK_F hskel_F
  have hmeas_eq_F : cauchyFluxMeasure Ω ℱ Q = cauchyFluxMeasure Ω ℱ_F Q := by
    rw [hm_eq, hm_F_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have ha_eq : extendedCauchyFluxMeasure Ω ℱ_F (coordHalfSpacePos i (a i)) =
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i)) := by
      simpa [ℱ_F, hΩ_eq] using (hx₀.1 (q₁ i) i).2.2
    have hb_eq : extendedCauchyFluxMeasure Ω ℱ_F (coordHalfSpacePos i (b i)) =
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (b i)) := by
      simpa [ℱ_F, hΩ_eq] using (hx₀.1 (q₂ i) i).2.2
    rw [ha_eq, hb_eq]
  have hex_ν := existsUnique_hasNormalTraceMeasure_constructedFluxField hℱ hQ_ad
  refine ⟨hQ_str, hQc_str, mu_frontier_openCube_eq_zero hab hQΩ hgoodMu,
    cubeCollarLimit_cubeTwoSkeleton hskel,
    tendstoWeakStarOn_openCube hℱ.isOpen_domain hab hQΩ hgoodMu hskel,
    tendstoWeakStarOn_compl_closure_openCube hℱ.isOpen_domain hab hQΩ hgoodMu hskel,
    hm_eq, hm_neg, hex_ν, fun ν hν ↦ ?_⟩
  have hℱF_ν : cauchyFluxMeasure Ω ℱ_F Q = ν :=
    cauchyFluxMeasure_normalTraceCauchyFlux Ω₀ (isExtendedDivMeasure_constructedFluxField hℱ)
      (isMeasureConcentratedOn_domScale_smul n hℱ.isMeasureConcentratedOn_mu)
      (variation_constructedFluxField_le_domScale hℱ) hQ_ad' hν
  have h1 : cauchyFluxMeasure Ω ℱ Q = ν := hmeas_eq_F.trans hℱF_ν
  have h2 : ν = -complementCauchyFluxMeasure Ω ℱ Q := h1.symm.trans hm_neg
  have h3 : -complementCauchyFluxMeasure Ω ℱ Q = -exteriorNormalTraceMeasure Ω₀ F Q := by
    change -complementCauchyFluxMeasure Ω ℱ Q = -complementCauchyFluxMeasure Ω ℱ_F Q
    rw [← hm_neg, ← hm_F_neg, hmeas_eq_F]
  refine ⟨h1, h2, h3, fun S hS hSQ ↦ ?_⟩
  rw [← cauchyFluxMeasure_apply hℱ hQ_ad hS hSQ]
  exact ⟨congrArg (fun τ : SignM n ↦ τ S) h1,
    congrArg (fun τ : SignM n ↦ τ S) h2,
    congrArg (fun τ : SignM n ↦ τ S) h3⟩

/-- Intersection closure (ii) of `goodCubeCollection Ω x₀`: if
$Q_1, Q_2 \in \mathcal{Q}_\Omega(x_0)$ intersect nontrivially, then
$Q_1 \cap Q_2 \in \mathcal{Q}_\Omega(x_0)$. -/
theorem inter_mem_goodCubeCollection {Ω : Set (Euc (Fin n))} {x₀ : Euc (Fin n)}
    {Q₁ Q₂ : Set (Euc (Fin n))} (hQ₁ : Q₁ ∈ goodCubeCollection Ω x₀)
    (hQ₂ : Q₂ ∈ goodCubeCollection Ω x₀) (hne : (Q₁ ∩ Q₂).Nonempty) :
    Q₁ ∩ Q₂ ∈ goodCubeCollection Ω x₀ := by
  obtain ⟨q₁₁, q₁₂, _, hQ₁Ω, rfl⟩ := hQ₁
  obtain ⟨q₂₁, q₂₂, _, _, rfl⟩ := hQ₂
  let r₁ : Fin n → ℚ := fun i ↦ max (q₁₁ i) (q₂₁ i)
  let r₂ : Fin n → ℚ := fun i ↦ min (q₁₂ i) (q₂₂ i)
  have hinter : openCube (fun i ↦ x₀.ofLp i + (q₁₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₁₂ i : ℝ)) ∩
      openCube (fun i ↦ x₀.ofLp i + (q₂₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂₂ i : ℝ)) =
      openCube (fun i ↦ x₀.ofLp i + (r₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (r₂ i : ℝ)) := by
    rw [openCube_inter_openCube]
    congr 1 <;> ext i <;> simp [r₁, r₂, add_max, add_min]
  rw [hinter] at hne
  obtain ⟨z, hz⟩ := hne
  rw [mem_openCube] at hz
  have hr : ∀ i : Fin n, r₁ i < r₂ i := fun i ↦ by
    have hlt : (r₁ i : ℝ) < (r₂ i : ℝ) := by linarith [(hz i).1, (hz i).2]
    exact_mod_cast hlt
  refine ⟨r₁, r₂, hr, ?_, hinter⟩
  rw [← hinter]
  exact hQ₁Ω.mono_left inter_subset_left

/-- Exhaustion property (iii) of `goodCubeCollection Ω x₀`: every open set $U \Subset \Omega$ is the
union of cubes $Q \in \mathcal{Q}_\Omega(x_0)$ with $\overline{Q} \subseteq U$ (and hence also of
all $Q \in \mathcal{Q}_\Omega(x_0)$ with $Q \subseteq U$). -/
theorem open_eq_biUnion_goodCubeCollection {Ω U : Set (Euc (Fin n))} (x₀ : Euc (Fin n))
    (hU : IsOpen U) (hUΩ : IsCompactlyContained U Ω) :
    U = (⋃ Q ∈ {Q ∈ goodCubeCollection Ω x₀ | closure Q ⊆ U}, Q) ∧
    U = ⋃ Q ∈ {Q ∈ goodCubeCollection Ω x₀ | Q ⊆ U}, Q := by
  have h1 : U = ⋃ Q ∈ {Q ∈ goodCubeCollection Ω x₀ | closure Q ⊆ U}, Q := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun Q hQ ↦ subset_closure.trans hQ.2)
    have hcov := open_eq_iUnion_shifted_rat_openCube_closedCube_subset x₀ hU
    have hx' : x ∈ ⋃ (q₁ : Fin n → ℚ) (q₂ : Fin n → ℚ) (_ : ∀ i, q₁ i < q₂ i)
        (_ : closedCube (fun i ↦ x₀.ofLp i + (q₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂ i : ℝ)) ⊆ U),
        openCube (fun i ↦ x₀.ofLp i + (q₁ i : ℝ)) (fun i ↦ x₀.ofLp i + (q₂ i : ℝ)) := by
      rwa [← hcov]
    simp only [mem_iUnion] at hx'
    obtain ⟨q₁, q₂, hq, hcl_sub, hxQ⟩ := hx'
    let a := fun i : Fin n ↦ x₀.ofLp i + (q₁ i : ℝ)
    let b := fun i : Fin n ↦ x₀.ofLp i + (q₂ i : ℝ)
    have hab : ∀ i : Fin n, a i < b i := fun i ↦ by
      dsimp [a, b]; linarith [show (q₁ i : ℝ) < (q₂ i : ℝ) by exact_mod_cast hq i]
    have hQ_sub_U : openCube a b ⊆ U := (openCube_subset_closedCube a b).trans hcl_sub
    have hQ_mem : openCube a b ∈ goodCubeCollection Ω x₀ :=
      ⟨q₁, q₂, hq, hUΩ.mono_left hQ_sub_U, rfl⟩
    have hcl_eq : closure (openCube a b) ⊆ U := (closure_openCube hab).trans_subset hcl_sub
    exact mem_biUnion ⟨hQ_mem, hcl_eq⟩ hxQ
  refine ⟨h1, Subset.antisymm ?_ (iUnion₂_subset fun Q hQ ↦ hQ.2)⟩
  conv_lhs => rw [h1]
  exact iUnion₂_subset fun Q hQ ↦
    subset_biUnion_of_mem (u := fun Q ↦ Q)
      (show Q ∈ {Q ∈ goodCubeCollection Ω x₀ | Q ⊆ U} from ⟨hQ.1, subset_closure.trans hQ.2⟩)

/-- **Lemma 9.3 (`\label{lem:good_cube_collection}`, `main.tex` lines 3870–3939)**: existence of a
countable collection $\mathcal{Q}_\Omega$ of cubes satisfying properties (i)–(vi). -/
theorem exists_good_cube_collection {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) :
    ∃ x₀ : Euc (Fin n),
      let 𝒬 := goodCubeCollection Ω x₀
      let Ω₀ : Opens (Euc (Fin n)) := ⟨Ω, hℱ.isOpen_domain⟩
      let F := constructedFluxField Ω σ μ ℱ
      IsGoodCubeShift Ω σ μ ℱ x₀ ∧
      𝒬.Countable ∧
      (∀ Q ∈ 𝒬, Q ∈ strongAdaptedOpenClass Ω μ ∧
        (closure Q)ᶜ ∈ globalStrongAdaptedOpenClass Ω μ ∧ IsCompactlyContained Q Ω) ∧
      (∀ Q₁ ∈ 𝒬, ∀ Q₂ ∈ 𝒬, (Q₁ ∩ Q₂).Nonempty → Q₁ ∩ Q₂ ∈ 𝒬) ∧
      (∀ U, IsOpen U → IsCompactlyContained U Ω →
        U = (⋃ Q ∈ {Q ∈ 𝒬 | closure Q ⊆ U}, Q) ∧ U = ⋃ Q ∈ {Q ∈ 𝒬 | Q ⊆ U}, Q) ∧
      (∀ Q ∈ 𝒬, (∃! ν : SignM n, HasNormalTraceMeasure Ω F Q ν) ∧
        ∀ ν : SignM n, HasNormalTraceMeasure Ω F Q ν →
          cauchyFluxMeasure Ω ℱ Q = ν ∧
          ν = -complementCauchyFluxMeasure Ω ℱ Q ∧
          -complementCauchyFluxMeasure Ω ℱ Q = -exteriorNormalTraceMeasure Ω₀ F Q ∧
          ∀ S, MeasurableSet S → S ⊆ frontier Q →
            ℱ Q S = ν S ∧
            ν S = -complementCauchyFluxMeasure Ω ℱ Q S ∧
            -complementCauchyFluxMeasure Ω ℱ Q S = -exteriorNormalTraceMeasure Ω₀ F Q S) ∧
      (∀ Q ∈ 𝒬, μ (frontier Q) = 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_isGoodCubeShift hℱ
  refine ⟨x₀, hx₀, countable_goodCubeCollection Ω x₀, ?_, ?_, ?_, ?_, ?_⟩
  · rintro Q ⟨q₁, q₂, hq, hQΩ, rfl⟩
    have hp := isGoodCubeShift_cube_props hℱ hx₀ hq hQΩ
    exact ⟨hp.1, hp.2.1, hQΩ⟩
  · exact fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ inter_mem_goodCubeCollection hQ₁ hQ₂ hne
  · exact fun U hU hUΩ ↦ open_eq_biUnion_goodCubeCollection x₀ hU hUΩ
  · rintro Q ⟨q₁, q₂, hq, hQΩ, rfl⟩
    have hp := isGoodCubeShift_cube_props hℱ hx₀ hq hQΩ
    exact ⟨hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2⟩
  · rintro Q ⟨q₁, q₂, hq, hQΩ, rfl⟩
    exact (isGoodCubeShift_cube_props hℱ hx₀ hq hQΩ).2.2.1

end GoodCubeCollection

end Papers.arxiv_2410_09214
