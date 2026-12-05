module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibaut Mastrolia, Tianrui Xu, "Clearing
   time randomization and transaction fees for auction market design", arXiv:2405.09764 (v1),
   https://arxiv.org/abs/2405.09764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09764.MarketModel
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.MeasureTheory.Measure.NNReal

import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Canonical Auction Sample Space, Intensities, and Market Calibrations

Concrete probabilistic constructions, intensity measures, belief transformations, empirical
calibration estimators, and stock parameterizations for the periodic auction market model.

## Main declarations

* `CanonicalAuctionOmega`, `canonicalAuctionSpace`, `canonicalAuctionMeasure`,
  `isAuctionLaw_canonical` — canonical product sample space and probability measure realizing
  `IsAuctionLaw` for any locally finite intensity measure `Λ` on `ℝ≥0`.
* `homogeneousIntensity`, `isLocallyFiniteMeasure_homogeneousIntensity`,
  `homogeneousIntensity_Ioc`, `isAuctionLaw_homogeneous` — constant-rate arrival intensity
  `λ · dt` and its canonical law witness.
* `feeIntensity`, `feeIntensity_zero`, `feeIntensity_mono`,
  `isLocallyFiniteMeasure_feeIntensity_of_bddBelow`,
  `isLocallyFiniteMeasure_feeIntensity_of_continuous`,
  `isLocallyFiniteMeasure_feeIntensity_of_nonneg`, `feeIntensity_Ioc_le_of_nonneg`,
  `expected_arrivals_eq`, `isAuctionLaw_feeIntensity` — fee-modulated arrival intensity
  `exp (-ξ(t)) dt` and its integrability and law witnesses.
* `beliefParams`, `lowerConjectureParams`, `upperConjectureParams` — strategic trader belief
  transformations under lower and upper drift misconceptions.
* `dayPrice`, `sampleVariance`, `abdiRanaldoDaySpread`, `abdiRanaldoSpread`,
  `AuctionCalibration`, `appleCalibration`, `alphabetCalibration` — empirical estimators and
  calibrated parameter witnesses for Apple and Alphabet with explicit `IsAuctionLaw` instances.

## Source correspondence

Formalizes concrete model specifications from
`main-final-arxiv.tex` (`arXiv:2405.09764v1`):
* Section 2.1 (`\label{sec:define}`): homogeneous Poisson arrival intensity `\lambda` and
  subjective drift beliefs `\mu_g^*, \mu_g^{mm}`.
* Section 2.4 (`\label{sec;data}`): daily price formula, return sample variance, lower/upper
  conjecture scenarios, and calibrated Apple and Alphabet parameters (`T = 10`, `K = 10`,
  `\lambda = 1`).
* Section 2.6 (`\label{sec;inefficiency}`): imperfect-information belief shifts
  `\mu^* \pm \sigma` and `\mu^{mm} \pm \sigma`.
* Section 3 (`\label{sec;bilevel}`), Section 3.1: fee-modulated Poisson intensity
  `e^{-\xi(t)}`, Abdi–Ranaldo bid-ask spread estimator `\gamma`, and calibrated spreads for Apple
  and Alphabet.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09764

/-! ### Canonical Sample Space and Product Law -/

/-- Canonical measurable sample space carrying the arrival measure, market-maker limit prices,
efficient price, and strategic pricing noise. -/
abbrev CanonicalAuctionOmega : Type := Measure ℝ≥0 × (ℕ → ℝ) × ℝ × ℝ

private noncomputable def canonicalM (ω : CanonicalAuctionOmega) : Measure ℝ≥0 :=
  @ite _ (∀ k : ℕ, ω.1 (Ioc 0 (k : ℝ≥0)) < ⊤) (Classical.propDecidable _) ω.1 0

private lemma measurable_canonicalM : Measurable canonicalM := by
  let S : Set CanonicalAuctionOmega := {ω | ∀ k : ℕ, ω.1 (Ioc 0 (k : ℝ≥0)) < ⊤}
  have hS : MeasurableSet S := by
    have hEq : S = ⋂ k : ℕ, {ω : CanonicalAuctionOmega | ω.1 (Ioc 0 (k : ℝ≥0)) < ⊤} := by
      ext ω
      simp [S]
    rw [hEq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact measurableSet_lt ((Measure.measurable_coe measurableSet_Ioc).comp measurable_fst)
      measurable_const
  have hc : canonicalM = fun ω ↦ @ite _ (ω ∈ S) (Classical.propDecidable _) ω.1 0 := by
    funext ω
    dsimp only [canonicalM, S, Set.mem_ofPred_eq]
  rw [hc]
  exact Measurable.ite hS measurable_fst measurable_const

private lemma canonicalM_lt_top : ∀ ω (t : ℝ≥0), canonicalM ω (Ioc 0 t) < ⊤ := by
  intro ω t
  dsimp only [canonicalM]
  split_ifs with h
  · exact (measure_mono (Ioc_subset_Ioc_right (Nat.le_ceil t))).trans_lt (h ⌈t⌉₊)
  · simp

/-- Canonical auction measurable space whose observables are the coordinate projections on
`CanonicalAuctionOmega`, with `M` truncated to `0` on realizations of infinite bounded mass. -/
def canonicalAuctionSpace : AuctionSpace CanonicalAuctionOmega where
  M := canonicalM
  measurable_M := measurable_canonicalM
  M_lt_top := canonicalM_lt_top
  P := fun i ω ↦ ω.2.1 i
  measurable_P := fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  PStar := fun ω ↦ ω.2.2.1
  measurable_PStar := measurable_fst.comp (measurable_snd.comp measurable_snd)
  Z := fun ω ↦ ω.2.2.2
  measurable_Z := measurable_snd.comp (measurable_snd.comp measurable_snd)

@[simp] theorem canonicalAuctionSpace_P (i : ℕ) (ω : CanonicalAuctionOmega) :
    canonicalAuctionSpace.P i ω = ω.2.1 i := by rfl

@[simp] theorem canonicalAuctionSpace_PStar (ω : CanonicalAuctionOmega) :
    canonicalAuctionSpace.PStar ω = ω.2.2.1 := by rfl

@[simp] theorem canonicalAuctionSpace_Z (ω : CanonicalAuctionOmega) :
    canonicalAuctionSpace.Z ω = ω.2.2.2 := by rfl

theorem canonicalAuctionSpace_M_eq {ω : CanonicalAuctionOmega}
    (h : ∀ k : ℕ, ω.1 (Ioc 0 (k : ℝ≥0)) < ⊤) :
    canonicalAuctionSpace.M ω = ω.1 := by
  change canonicalM ω = ω.1
  dsimp only [canonicalM]
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

/-- Canonical product probability measure on `CanonicalAuctionOmega` coupling a Poisson random
measure law of `σ`-finite intensity `Λ` with independent Gaussian prices and noise. -/
def canonicalAuctionMeasure (Λ : Measure ℝ≥0) [SigmaFinite Λ] (muStar muMM sigma : ℝ) :
    Measure CanonicalAuctionOmega :=
  Λ.poissonLaw.prod
    ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muMM (sigmaSq sigma))).prod
      ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma))))

theorem canonicalAuctionMeasure_def (Λ : Measure ℝ≥0) [SigmaFinite Λ] (muStar muMM sigma : ℝ) :
    canonicalAuctionMeasure Λ muStar muMM sigma =
      Λ.poissonLaw.prod
        ((Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muMM (sigmaSq sigma))).prod
          ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))) := by
  rfl

/-- The canonical auction measure is a probability measure. -/
instance isProbabilityMeasure_canonicalAuctionMeasure (Λ : Measure ℝ≥0) [SigmaFinite Λ]
    (muStar muMM sigma : ℝ) :
    IsProbabilityMeasure (canonicalAuctionMeasure Λ muStar muMM sigma) := by
  rw [canonicalAuctionMeasure_def]
  infer_instance

/-- Under any locally finite intensity measure `Λ` on `ℝ≥0`, the canonical sample space and
product probability measure satisfy `IsAuctionLaw`. -/
theorem isAuctionLaw_canonical (Λ : Measure ℝ≥0) [IsLocallyFiniteMeasure Λ]
    (muStar muMM sigma : ℝ) :
    IsAuctionLaw (canonicalAuctionMeasure Λ muStar muMM sigma)
      canonicalAuctionSpace Λ muStar muMM sigma := by
  let P := canonicalAuctionMeasure Λ muStar muMM sigma
  let μrest : Measure ((ℕ → ℝ) × ℝ × ℝ) :=
    (Measure.infinitePi (fun _ : ℕ ↦ gaussianReal muMM (sigmaSq sigma))).prod
      ((gaussianReal muStar (sigmaSq sigma)).prod (gaussianReal 0 (sigmaSq sigma)))
  have hProb : IsProbabilityMeasure P :=
    isProbabilityMeasure_canonicalAuctionMeasure Λ muStar muMM sigma
  have hLap : ∀ f : ℝ≥0 → ℝ≥0∞, Measurable f →
      Λ.poissonLaw.laplaceFunctional id f =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ) : ℝ≥0∞) :=
    fun f hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf
  have hPRM_id : TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id hLap
  have hMP : MeasurePreserving Prod.fst P Λ.poissonLaw := by
    change MeasurePreserving Prod.fst (Λ.poissonLaw.prod μrest) Λ.poissonLaw
    exact measurePreserving_fst
  have hIdent : IdentDistrib id Prod.fst Λ.poissonLaw P :=
    ⟨aemeasurable_id, measurable_fst.aemeasurable, by rw [Measure.map_id, hMP.map_eq]⟩
  have hPRM_fst : TauCeti.Probability.IsPoissonRandomMeasure P Prod.fst Λ :=
    hPRM_id.of_identDistrib measurable_fst hIdent
  have hAe_all : ∀ᵐ ω ∂P, ∀ k : ℕ, ω.1 (Ioc 0 (k : ℝ≥0)) < ⊤ :=
    ae_all_iff.mpr fun k ↦ hPRM_fst.ae_lt_top measurableSet_Ioc measure_Ioc_lt_top
  have hAe_M : (Prod.fst : CanonicalAuctionOmega → Measure ℝ≥0) =ᵐ[P] canonicalAuctionSpace.M := by
    filter_upwards [hAe_all] with ω hω
    exact (canonicalAuctionSpace_M_eq hω).symm
  have hPRM_M : TauCeti.Probability.IsPoissonRandomMeasure P canonicalAuctionSpace.M Λ :=
    hPRM_fst.congr canonicalAuctionSpace.measurable_M hAe_M
  have hAe_tuple :
      (fun ω : CanonicalAuctionOmega ↦ (canonicalAuctionSpace.M ω,
        (fun i ↦ canonicalAuctionSpace.P i ω),
        canonicalAuctionSpace.PStar ω, canonicalAuctionSpace.Z ω)) =ᵐ[P] id := by
    filter_upwards [hAe_M] with ω hω
    exact Prod.ext hω.symm rfl
  have hJoint :
      P.map (fun ω ↦ (canonicalAuctionSpace.M ω, (fun i ↦ canonicalAuctionSpace.P i ω),
        canonicalAuctionSpace.PStar ω, canonicalAuctionSpace.Z ω)) =
        (P.map canonicalAuctionSpace.M).prod μrest := by
    rw [Measure.map_congr hAe_tuple, Measure.map_id, Measure.map_congr hAe_M.symm, hMP.map_eq]
    rfl
  exact ⟨hProb, hPRM_M, hJoint⟩

/-! ### Homogeneous and Fee-Modulated Arrival Intensities -/

/-- Constant-rate Poisson arrival intensity measure `λ · dt` on `ℝ≥0`. -/
def homogeneousIntensity (lam : ℝ≥0) : Measure ℝ≥0 :=
  (lam : ℝ≥0∞) • TauCeti.nnvolume

theorem homogeneousIntensity_def (lam : ℝ≥0) :
    homogeneousIntensity lam = (lam : ℝ≥0∞) • TauCeti.nnvolume := by rfl

/-- The homogeneous intensity measure is locally finite on `ℝ≥0`. -/
instance isLocallyFiniteMeasure_homogeneousIntensity (lam : ℝ≥0) :
    IsLocallyFiniteMeasure (homogeneousIntensity lam) := by
  rw [homogeneousIntensity_def]
  exact TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top

@[simp] theorem homogeneousIntensity_Ioc (lam s t : ℝ≥0) :
    homogeneousIntensity lam (Ioc s t) = ((lam * (t - s) : ℝ≥0) : ℝ≥0∞) := by
  rw [homogeneousIntensity_def]
  exact TauCeti.smul_nnvolume_Ioc lam s t

/-- Canonical auction law witness under a homogeneous Poisson arrival intensity. -/
theorem isAuctionLaw_homogeneous (lam : ℝ≥0) (muStar muMM sigma : ℝ) :
    IsAuctionLaw (canonicalAuctionMeasure (homogeneousIntensity lam) muStar muMM sigma)
      canonicalAuctionSpace (homogeneousIntensity lam) muStar muMM sigma :=
  isAuctionLaw_canonical (homogeneousIntensity lam) muStar muMM sigma

/-- Transaction-fee-modulated arrival intensity measure with density `t ↦ exp (-ξ(t))` with
respect to half-line Lebesgue measure. -/
def feeIntensity (ξ : ℝ≥0 → ℝ) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-ξ t)))

theorem feeIntensity_def (ξ : ℝ≥0 → ℝ) :
    feeIntensity ξ =
      TauCeti.nnvolume.withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-ξ t))) := by rfl

/-- Zero transaction fees recover unit-rate homogeneous arrival intensity. -/
@[simp] theorem feeIntensity_zero : feeIntensity 0 = homogeneousIntensity 1 := by
  rw [feeIntensity_def, homogeneousIntensity_def, ENNReal.coe_one, one_smul]
  simp

/-- Larger transaction fees yield a pointwise smaller arrival intensity measure. -/
theorem feeIntensity_mono {ξ₁ ξ₂ : ℝ≥0 → ℝ} (h : ξ₁ ≤ ξ₂) :
    feeIntensity ξ₂ ≤ feeIntensity ξ₁ := by
  rw [feeIntensity_def, feeIntensity_def]
  refine withDensity_mono (Filter.Eventually.of_forall fun t ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (h t)))

/-- A fee schedule bounded below on every bounded prefix induces a locally finite arrival
intensity measure. -/
theorem isLocallyFiniteMeasure_feeIntensity_of_bddBelow {ξ : ℝ≥0 → ℝ}
    (hbdd : ∀ R : ℝ≥0, ∃ B : ℝ, ∀ t ≤ R, B ≤ ξ t) :
    IsLocallyFiniteMeasure (feeIntensity ξ) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbdd (x + 1)
  refine ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), ?_⟩
  have hle : feeIntensity ξ (Iio (x + 1)) ≤
      ENNReal.ofReal (Real.exp (-B)) * TauCeti.nnvolume (Iio (x + 1)) := by
    rw [feeIntensity_def, withDensity_apply _ isOpen_Iio.measurableSet,
      ← setLIntegral_const (Iio (x + 1)) (ENNReal.ofReal (Real.exp (-B)))]
    refine setLIntegral_mono_ae' isOpen_Iio.measurableSet ?_
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (hB t (le_of_lt ht))))
  have hvol : TauCeti.nnvolume (Iio (x + 1)) < ⊤ :=
    (measure_mono Iio_subset_Iic_self).trans_lt (by simp)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol)

/-- Every continuous transaction fee schedule induces a locally finite arrival intensity. -/
theorem isLocallyFiniteMeasure_feeIntensity_of_continuous {ξ : ℝ≥0 → ℝ} (hξ : Continuous ξ) :
    IsLocallyFiniteMeasure (feeIntensity ξ) := by
  rw [feeIntensity_def]
  exact IsLocallyFiniteMeasure.withDensity_ofReal (Real.continuous_exp.comp hξ.neg)

/-- Every nonnegative transaction fee schedule induces a locally finite arrival intensity. -/
theorem isLocallyFiniteMeasure_feeIntensity_of_nonneg {ξ : ℝ≥0 → ℝ} (hξ : 0 ≤ ξ) :
    IsLocallyFiniteMeasure (feeIntensity ξ) :=
  isLocallyFiniteMeasure_feeIntensity_of_bddBelow fun _ ↦ ⟨0, fun t _ ↦ hξ t⟩

/-- Under nonnegative transaction fees, the arrival intensity of `(s, t]` is bounded above by
`t - s`. -/
theorem feeIntensity_Ioc_le_of_nonneg {ξ : ℝ≥0 → ℝ} (hξ : 0 ≤ ξ) (s t : ℝ≥0) :
    feeIntensity ξ (Ioc s t) ≤ ((t - s : ℝ≥0) : ℝ≥0∞) := by
  calc
    feeIntensity ξ (Ioc s t) ≤ feeIntensity 0 (Ioc s t) := feeIntensity_mono hξ (Ioc s t)
    _ = ((t - s : ℝ≥0) : ℝ≥0∞) := by simp

theorem feeIntensity_Ioc_eq {ξ : ℝ≥0 → ℝ} (s t : ℝ≥0) :
    feeIntensity ξ (Ioc s t) =
      ∫⁻ u in Ioc s t, ENNReal.ofReal (Real.exp (-ξ u)) ∂TauCeti.nnvolume :=
  withDensity_apply _ measurableSet_Ioc

/-- Expected arrival count over `(0, t]` under a measurable fee schedule bounded below on
bounded prefixes equals the real integral of `exp (-ξ(u))`. -/
theorem expected_arrivals_eq {ξ : ℝ≥0 → ℝ} (hξ : Measurable ξ)
    (hbdd : ∀ R : ℝ≥0, ∃ B : ℝ, ∀ u ≤ R, B ≤ ξ u) (t : ℝ≥0) :
    (feeIntensity ξ (Ioc 0 t)).toReal =
      ∫ u in Ioc 0 t, Real.exp (-ξ u) ∂TauCeti.nnvolume := by
  obtain ⟨B, hB⟩ := hbdd t
  have hint : IntegrableOn (fun u ↦ Real.exp (-ξ u)) (Ioc 0 t) TauCeti.nnvolume := by
    have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ Real.exp (-B)) (Ioc 0 t) TauCeti.nnvolume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' (Real.continuous_exp.measurable.comp hξ.neg).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (neg_le_neg (hB u hu.2))
  have hof :
      ENNReal.ofReal (∫ u in Ioc 0 t, Real.exp (-ξ u) ∂TauCeti.nnvolume) =
        feeIntensity ξ (Ioc 0 t) := by
    rw [feeIntensity_Ioc_eq]
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
  rw [← hof, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun u _ ↦
    (Real.exp_pos _).le)]

/-- Expected arrival count over `(0, t]` under a continuous fee schedule equals the real
integral of `exp (-ξ(u))`. -/
theorem expected_arrivals_eq_of_continuous {ξ : ℝ≥0 → ℝ} (hξ : Continuous ξ) (t : ℝ≥0) :
    (feeIntensity ξ (Ioc 0 t)).toReal =
      ∫ u in Ioc 0 t, Real.exp (-ξ u) ∂TauCeti.nnvolume := by
  refine expected_arrivals_eq hξ.measurable (fun R ↦ ?_) t
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hξ).bddBelow
  exact ⟨B, fun u hu ↦ hB ⟨u, ⟨zero_le, hu⟩, rfl⟩⟩

/-- Expected arrival count over `(0, t]` under a measurable nonnegative fee schedule equals the
real integral of `exp (-ξ(u))`. -/
theorem expected_arrivals_eq_of_nonneg {ξ : ℝ≥0 → ℝ} (hξ : Measurable ξ) (hnonneg : 0 ≤ ξ)
    (t : ℝ≥0) :
    (feeIntensity ξ (Ioc 0 t)).toReal =
      ∫ u in Ioc 0 t, Real.exp (-ξ u) ∂TauCeti.nnvolume :=
  expected_arrivals_eq hξ (fun _ ↦ ⟨0, fun u _ ↦ hnonneg u⟩) t

/-- Under any `IsAuctionLaw` with locally finite fee-modulated intensity `feeIntensity ξ`, the
expected net arrival count `N_t - 1` equals the real integral of `exp (-ξ(u))`. -/
theorem integral_N_sub_one_eq_feeIntensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝒜 : AuctionSpace Ω} {ξ : ℝ≥0 → ℝ} (hξ : Measurable ξ)
    (hbdd : ∀ R : ℝ≥0, ∃ B : ℝ, ∀ u ≤ R, B ≤ ξ u) {muStar muMM sigma : ℝ}
    (hLaw : IsAuctionLaw P 𝒜 (feeIntensity ξ) muStar muMM sigma) (t : ℝ≥0) :
    ∫ ω, ((𝒜.N t ω - 1 : ℕ) : ℝ) ∂P =
      ∫ u in Ioc 0 t, Real.exp (-ξ u) ∂TauCeti.nnvolume := by
  have hLF : IsLocallyFiniteMeasure (feeIntensity ξ) :=
    isLocallyFiniteMeasure_feeIntensity_of_bddBelow hbdd
  have hPois := hLaw.hasLaw_N_sub_one_poisson t
  have hCast : HasLaw (fun ω ↦ ((𝒜.N t ω - 1 : ℕ) : ℝ))
      ((poissonMeasure (feeIntensity ξ (Ioc 0 t)).toNNReal).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map (P := poissonMeasure (feeIntensity ξ (Ioc 0 t)).toNNReal)
      (X := (Nat.cast : ℕ → ℝ)) Measurable.of_discrete.aemeasurable).comp hPois
  rw [hCast.integral_eq, integral_map (by fun_prop) (by fun_prop)]
  simp only [TauCeti.Probability.integral_natCast_poissonMeasure]
  exact expected_arrivals_eq hξ hbdd t

/-- Canonical auction law witness under a locally finite fee-modulated intensity. -/
theorem isAuctionLaw_feeIntensity {ξ : ℝ≥0 → ℝ} [IsLocallyFiniteMeasure (feeIntensity ξ)]
    (muStar muMM sigma : ℝ) :
    IsAuctionLaw (canonicalAuctionMeasure (feeIntensity ξ) muStar muMM sigma)
      canonicalAuctionSpace (feeIntensity ξ) muStar muMM sigma :=
  isAuctionLaw_canonical (feeIntensity ξ) muStar muMM sigma

/-- Canonical auction law witness under a continuous fee schedule. -/
theorem isAuctionLaw_feeIntensity_of_continuous {ξ : ℝ≥0 → ℝ} (hξ : Continuous ξ)
    (muStar muMM sigma : ℝ) :
    let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
      isLocallyFiniteMeasure_feeIntensity_of_continuous hξ
    IsAuctionLaw (canonicalAuctionMeasure (feeIntensity ξ) muStar muMM sigma)
      canonicalAuctionSpace (feeIntensity ξ) muStar muMM sigma := by
  let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
    isLocallyFiniteMeasure_feeIntensity_of_continuous hξ
  exact isAuctionLaw_canonical (feeIntensity ξ) muStar muMM sigma

/-- Canonical auction law witness under a nonnegative fee schedule. -/
theorem isAuctionLaw_feeIntensity_of_nonneg {ξ : ℝ≥0 → ℝ} (hξ : 0 ≤ ξ)
    (muStar muMM sigma : ℝ) :
    let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
      isLocallyFiniteMeasure_feeIntensity_of_nonneg hξ
    IsAuctionLaw (canonicalAuctionMeasure (feeIntensity ξ) muStar muMM sigma)
      canonicalAuctionSpace (feeIntensity ξ) muStar muMM sigma := by
  let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
    isLocallyFiniteMeasure_feeIntensity_of_nonneg hξ
  exact isAuctionLaw_canonical (feeIntensity ξ) muStar muMM sigma

/-! ### Subjective Belief Shifts, Estimators, and Empirical Calibrations -/

/-- Replace the objective mean parameters of `p` with the strategic trader's subjective
estimates `muGStar` and `muGMM`. -/
def beliefParams (p : AuctionParams) (muGStar muGMM : ℝ) : AuctionParams :=
  { p with muStar := muGStar, muMM := muGMM }

@[simp] theorem beliefParams_T (p : AuctionParams) (muGStar muGMM : ℝ) :
    (beliefParams p muGStar muGMM).T = p.T := by rfl

@[simp] theorem beliefParams_K (p : AuctionParams) (muGStar muGMM : ℝ) :
    (beliefParams p muGStar muGMM).K = p.K := by rfl

@[simp] theorem beliefParams_muStar (p : AuctionParams) (muGStar muGMM : ℝ) :
    (beliefParams p muGStar muGMM).muStar = muGStar := by rfl

@[simp] theorem beliefParams_muMM (p : AuctionParams) (muGStar muGMM : ℝ) :
    (beliefParams p muGStar muGMM).muMM = muGMM := by rfl

@[simp] theorem beliefParams_sigma (p : AuctionParams) (muGStar muGMM : ℝ) :
    (beliefParams p muGStar muGMM).sigma = p.sigma := by rfl

/-- Under-estimation belief scenario shifting both `muStar` and `muMM` down by `sigma`. -/
def lowerConjectureParams (p : AuctionParams) : AuctionParams :=
  beliefParams p (p.muStar - p.sigma) (p.muMM - p.sigma)

/-- Over-estimation belief scenario shifting both `muStar` and `muMM` up by `sigma`. -/
def upperConjectureParams (p : AuctionParams) : AuctionParams :=
  beliefParams p (p.muStar + p.sigma) (p.muMM + p.sigma)

/-- Daily representative asset price computed as the arithmetic mean of open, close, high, and
low prices. -/
def dayPrice (openP closeP highP lowP : ℝ) : ℝ :=
  (openP + closeP + highP + lowP) / 4

theorem dayPrice_def (openP closeP highP lowP : ℝ) :
    dayPrice openP closeP highP lowP = (openP + closeP + highP + lowP) / 4 := by rfl

/-- Sample variance estimator over `n` consecutive daily differences `(S (k + 1) - S k)^2`. -/
def sampleVariance (n : ℕ) (S : ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, (S (k + 1) - S k) ^ 2) / n

theorem sampleVariance_def (n : ℕ) (S : ℕ → ℝ) :
    sampleVariance n S = (∑ k ∈ Finset.range n, (S (k + 1) - S k) ^ 2) / n := by rfl

/-- The sample variance estimator is always nonnegative. -/
theorem sampleVariance_nonneg (n : ℕ) (S : ℕ → ℝ) : 0 ≤ sampleVariance n S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Daily Abdi–Ranaldo bid-ask spread component computed from close log-price `c0` and
consecutive daily low/high log-price midpoints `(l0 + h0) / 2` and `(l1 + h1) / 2`. -/
def abdiRanaldoDaySpread (c0 l0 h0 l1 h1 : ℝ) : ℝ :=
  Real.sqrt (max (4 * (c0 - (l0 + h0) / 2) * (c0 - (l1 + h1) / 2)) 0)

theorem abdiRanaldoDaySpread_def (c0 l0 h0 l1 h1 : ℝ) :
    abdiRanaldoDaySpread c0 l0 h0 l1 h1 =
      Real.sqrt (max (4 * (c0 - (l0 + h0) / 2) * (c0 - (l1 + h1) / 2)) 0) := by rfl

/-- Each daily Abdi–Ranaldo bid-ask spread component is nonnegative. -/
theorem abdiRanaldoDaySpread_nonneg (c0 l0 h0 l1 h1 : ℝ) :
    0 ≤ abdiRanaldoDaySpread c0 l0 h0 l1 h1 :=
  Real.sqrt_nonneg _

/-- Multi-day Abdi–Ranaldo average bid-ask spread estimator across `n` days. -/
def abdiRanaldoSpread (n : ℕ) (c l h : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range n,
    abdiRanaldoDaySpread (c i) (l i) (h i) (l (i + 1)) (h (i + 1))) / n

theorem abdiRanaldoSpread_def (n : ℕ) (c l h : ℕ → ℝ) :
    abdiRanaldoSpread n c l h =
      (∑ i ∈ Finset.range n,
        abdiRanaldoDaySpread (c i) (l i) (h i) (l (i + 1)) (h (i + 1))) / n := by rfl

/-- The Abdi–Ranaldo bid-ask spread estimator is always nonnegative. -/
theorem abdiRanaldoSpread_nonneg (n : ℕ) (c l h : ℕ → ℝ) : 0 ≤ abdiRanaldoSpread n c l h :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abdiRanaldoDaySpread_nonneg _ _ _ _ _)
    (Nat.cast_nonneg n)

/-- On constant daily close, low, and high log-prices, the Abdi–Ranaldo spread vanishes. -/
@[simp] theorem abdiRanaldoSpread_const (n : ℕ) (p : ℝ) :
    abdiRanaldoSpread n (fun _ ↦ p) (fun _ ↦ p) (fun _ ↦ p) = 0 := by
  simp [abdiRanaldoSpread_def, abdiRanaldoDaySpread_def]

/-- Complete empirical auction calibration combining structural market parameters, positive
baseline arrival intensity `lam`, and nonnegative bid-ask spread `gamma`. -/
@[ext]
structure AuctionCalibration where
  /-- Market structural parameters (`T`, `K`, `muStar`, `muMM`, `sigma`). -/
  params : AuctionParams
  /-- Positive baseline Poisson arrival intensity. -/
  lam : ℝ≥0
  hlam : 0 < lam
  /-- Nonnegative empirical bid-ask spread used in the participation constraint. -/
  gamma : ℝ
  hgamma : 0 ≤ gamma

/-- Calibrated auction market parameters for Apple (AAPL). -/
def appleCalibration : AuctionCalibration where
  params :=
    { T := 10
      hT := by norm_num
      K := 10
      hK := by norm_num
      muStar := 184.39
      muMM := 184.39
      sigma := 1.76
      hsigma := by norm_num }
  lam := 1
  hlam := by norm_num
  gamma := 0.0039
  hgamma := by norm_num

/-- Calibrated auction market parameters for Alphabet (GOOG/GOOGL). -/
def alphabetCalibration : AuctionCalibration where
  params :=
    { T := 10
      hT := by norm_num
      K := 10
      hK := by norm_num
      muStar := 134.24
      muMM := 134.24
      sigma := 2.11
      hsigma := by norm_num }
  lam := 1
  hlam := by norm_num
  gamma := 0.0065
  hgamma := by norm_num

/-- Explicit `IsAuctionLaw` witness for `appleCalibration` under the true homogeneous law. -/
theorem isAuctionLaw_apple :
    IsAuctionLaw
      (canonicalAuctionMeasure (homogeneousIntensity appleCalibration.lam)
        appleCalibration.params.muStar appleCalibration.params.muMM appleCalibration.params.sigma)
      canonicalAuctionSpace (homogeneousIntensity appleCalibration.lam)
      appleCalibration.params.muStar appleCalibration.params.muMM appleCalibration.params.sigma :=
  isAuctionLaw_homogeneous appleCalibration.lam
    appleCalibration.params.muStar appleCalibration.params.muMM appleCalibration.params.sigma

/-- Explicit `IsAuctionLaw` witness for `appleCalibration` under the lower conjecture belief. -/
theorem isAuctionLaw_apple_lower :
    IsAuctionLaw
      (canonicalAuctionMeasure (homogeneousIntensity appleCalibration.lam)
        (lowerConjectureParams appleCalibration.params).muStar
        (lowerConjectureParams appleCalibration.params).muMM
        (lowerConjectureParams appleCalibration.params).sigma)
      canonicalAuctionSpace (homogeneousIntensity appleCalibration.lam)
      (lowerConjectureParams appleCalibration.params).muStar
      (lowerConjectureParams appleCalibration.params).muMM
      (lowerConjectureParams appleCalibration.params).sigma :=
  isAuctionLaw_homogeneous appleCalibration.lam
    (lowerConjectureParams appleCalibration.params).muStar
    (lowerConjectureParams appleCalibration.params).muMM
    (lowerConjectureParams appleCalibration.params).sigma

/-- Explicit `IsAuctionLaw` witness for `appleCalibration` under the upper conjecture belief. -/
theorem isAuctionLaw_apple_upper :
    IsAuctionLaw
      (canonicalAuctionMeasure (homogeneousIntensity appleCalibration.lam)
        (upperConjectureParams appleCalibration.params).muStar
        (upperConjectureParams appleCalibration.params).muMM
        (upperConjectureParams appleCalibration.params).sigma)
      canonicalAuctionSpace (homogeneousIntensity appleCalibration.lam)
      (upperConjectureParams appleCalibration.params).muStar
      (upperConjectureParams appleCalibration.params).muMM
      (upperConjectureParams appleCalibration.params).sigma :=
  isAuctionLaw_homogeneous appleCalibration.lam
    (upperConjectureParams appleCalibration.params).muStar
    (upperConjectureParams appleCalibration.params).muMM
    (upperConjectureParams appleCalibration.params).sigma

/-- Explicit `IsAuctionLaw` and intensity-bound witness for `appleCalibration` under any
nonnegative continuous fee schedule `ξ`. -/
theorem isAuctionLaw_apple_fee {ξ : ℝ≥0 → ℝ} (hξ_cont : Continuous ξ) (hξ_nonneg : 0 ≤ ξ)
    (t : ℝ≥0) :
    let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
      isLocallyFiniteMeasure_feeIntensity_of_continuous hξ_cont
    IsAuctionLaw
      (canonicalAuctionMeasure (feeIntensity ξ)
        appleCalibration.params.muStar appleCalibration.params.muMM appleCalibration.params.sigma)
      canonicalAuctionSpace (feeIntensity ξ)
      appleCalibration.params.muStar appleCalibration.params.muMM appleCalibration.params.sigma ∧
      feeIntensity ξ (Ioc 0 t) ≤ (t : ℝ≥0∞) ∧
      (feeIntensity ξ (Ioc 0 t)).toReal =
        ∫ u in Ioc 0 t, Real.exp (-ξ u) ∂TauCeti.nnvolume := by
  let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
    isLocallyFiniteMeasure_feeIntensity_of_continuous hξ_cont
  refine ⟨isAuctionLaw_canonical (feeIntensity ξ) _ _ _, ?_, ?_⟩
  · simpa using feeIntensity_Ioc_le_of_nonneg hξ_nonneg 0 t
  · exact expected_arrivals_eq_of_continuous hξ_cont t

/-- Explicit `IsAuctionLaw` witness for `alphabetCalibration` under the true homogeneous law. -/
theorem isAuctionLaw_alphabet :
    IsAuctionLaw
      (canonicalAuctionMeasure (homogeneousIntensity alphabetCalibration.lam)
        alphabetCalibration.params.muStar alphabetCalibration.params.muMM
        alphabetCalibration.params.sigma)
      canonicalAuctionSpace (homogeneousIntensity alphabetCalibration.lam)
      alphabetCalibration.params.muStar alphabetCalibration.params.muMM
      alphabetCalibration.params.sigma :=
  isAuctionLaw_homogeneous alphabetCalibration.lam
    alphabetCalibration.params.muStar alphabetCalibration.params.muMM
    alphabetCalibration.params.sigma

/-- Explicit `IsAuctionLaw` witness for `alphabetCalibration` under the lower conjecture
belief. -/
theorem isAuctionLaw_alphabet_lower :
    IsAuctionLaw
      (canonicalAuctionMeasure (homogeneousIntensity alphabetCalibration.lam)
        (lowerConjectureParams alphabetCalibration.params).muStar
        (lowerConjectureParams alphabetCalibration.params).muMM
        (lowerConjectureParams alphabetCalibration.params).sigma)
      canonicalAuctionSpace (homogeneousIntensity alphabetCalibration.lam)
      (lowerConjectureParams alphabetCalibration.params).muStar
      (lowerConjectureParams alphabetCalibration.params).muMM
      (lowerConjectureParams alphabetCalibration.params).sigma :=
  isAuctionLaw_homogeneous alphabetCalibration.lam
    (lowerConjectureParams alphabetCalibration.params).muStar
    (lowerConjectureParams alphabetCalibration.params).muMM
    (lowerConjectureParams alphabetCalibration.params).sigma

/-- Explicit `IsAuctionLaw` witness for `alphabetCalibration` under the upper conjecture
belief. -/
theorem isAuctionLaw_alphabet_upper :
    IsAuctionLaw
      (canonicalAuctionMeasure (homogeneousIntensity alphabetCalibration.lam)
        (upperConjectureParams alphabetCalibration.params).muStar
        (upperConjectureParams alphabetCalibration.params).muMM
        (upperConjectureParams alphabetCalibration.params).sigma)
      canonicalAuctionSpace (homogeneousIntensity alphabetCalibration.lam)
      (upperConjectureParams alphabetCalibration.params).muStar
      (upperConjectureParams alphabetCalibration.params).muMM
      (upperConjectureParams alphabetCalibration.params).sigma :=
  isAuctionLaw_homogeneous alphabetCalibration.lam
    (upperConjectureParams alphabetCalibration.params).muStar
    (upperConjectureParams alphabetCalibration.params).muMM
    (upperConjectureParams alphabetCalibration.params).sigma

/-- Explicit `IsAuctionLaw` and intensity-bound witness for `alphabetCalibration` under any
nonnegative continuous fee schedule `ξ`. -/
theorem isAuctionLaw_alphabet_fee {ξ : ℝ≥0 → ℝ} (hξ_cont : Continuous ξ) (hξ_nonneg : 0 ≤ ξ)
    (t : ℝ≥0) :
    let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
      isLocallyFiniteMeasure_feeIntensity_of_continuous hξ_cont
    IsAuctionLaw
      (canonicalAuctionMeasure (feeIntensity ξ)
        alphabetCalibration.params.muStar alphabetCalibration.params.muMM
        alphabetCalibration.params.sigma)
      canonicalAuctionSpace (feeIntensity ξ)
      alphabetCalibration.params.muStar alphabetCalibration.params.muMM
      alphabetCalibration.params.sigma ∧
      feeIntensity ξ (Ioc 0 t) ≤ (t : ℝ≥0∞) ∧
      (feeIntensity ξ (Ioc 0 t)).toReal =
        ∫ u in Ioc 0 t, Real.exp (-ξ u) ∂TauCeti.nnvolume := by
  let _ : IsLocallyFiniteMeasure (feeIntensity ξ) :=
    isLocallyFiniteMeasure_feeIntensity_of_continuous hξ_cont
  refine ⟨isAuctionLaw_canonical (feeIntensity ξ) _ _ _, ?_, ?_⟩
  · simpa using feeIntensity_Ioc_le_of_nonneg hξ_nonneg 0 t
  · exact expected_arrivals_eq_of_continuous hξ_cont t

end Papers.arxiv_2405_09764

end
