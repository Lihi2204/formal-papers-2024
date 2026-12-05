module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Lin, Daniel Zhuoyu Long, Viet Anh
   Nguyen, Jin Qi, "Asymptotically Optimal Distributionally Robust Solutions through Forecasting
   and Operations Decentralization", arXiv:2412.17257, https://arxiv.org/abs/2412.17257.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17257.Defs
public import PaperLib.Optimization.ChanceConstrained.WassersteinDualNorm
public import TauCeti.Probability.Moments.Covariance

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import PaperLib.Optimization.LinearProgramming.StrongDuality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

/-!
# Wasserstein Ambiguity Sets, Scaling, Outer Approximation, and Lower Bound (`arXiv:2412.17257`)

This module formalizes the Section 5 and Appendix A.2 setup for two-stage distributionally
robust optimization under a 2-Wasserstein ambiguity ball:

* Assumption 4 (`ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd)`),
  second-moment membership equivalence, and self-membership
  (`mem_wassersteinAmbiguityBall_iff_secondMoment`,
  `mem_wassersteinAmbiguityBall_eq_secondMoment`, `self_mem_wassersteinAmbiguityBall_of_nonneg`).
* The Wasserstein scaling scheme `IsWassersteinScaling`, the canonical affine scaling family
  `affineWassersteinNominal`, and the outer-approximation standard-deviation vector
  `wassSigmaHat`.
* Proposition 5 (`wassersteinAmbiguityBall_subset_outerMeanVarianceSet`, `prop:outer-approx`),
  proved from the Gelbrich bound (`MeasureTheory.gelbrich_le_wassersteinEDist_toReal_sq`) and the
  matrix AM-GM / Bures nuclear-norm bridge without semidefinite duality.
* Proposition 7 (`expectationLPVal_le_droOpt_wass`, `prop:lower-wass`), proved via LP strong
  duality (`secondStageCost_expectation_le_integral`).
* The slope-norm constant `L` (`wassSlopeBound`, Eq. `L`), its nonnegativity, finiteness, and
  attainment on the compact TLDR slope polytope (`exists_wassSlopeBound_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix MatrixOrder Topology ENNReal

namespace Papers.arxiv_2412_17257

variable {K Nx Ny Nd : ℕ}

private theorem continuous_finset_sum_fun {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Coordinate expectations and nonnegative-support means -/

private theorem integral_coord_eq_of_memLp {P : Measure (DemandVec Nd)} [IsFiniteMeasure P]
    (hP : MemLp id 2 P) (i : Fin Nd) : (∫ d, d ∂P) i = ∫ d, d i ∂P := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hP.integrable one_le_two)).symm

/-- If a finite-second-moment probability measure `P` is concentrated on `nonnegDemandSet Nd`,
then its mean vector lies in `nonnegDemandSet Nd`. -/
theorem integral_mem_nonnegDemandSet_of_supp {P : Measure (DemandVec Nd)}
    (hP : IsFiniteSecondMomentProb P) (hP_supp : P (nonnegDemandSet Nd)ᶜ = 0) :
    (∫ d, d ∂P) ∈ nonnegDemandSet Nd := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  rw [mem_nonnegDemandSet_iff]
  intro i
  rw [integral_coord_eq_of_memLp hP.memLp_id i]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_iff.mpr hP_supp] with d hd
  exact (mem_nonnegDemandSet_iff.mp hd) i

/-! ### Wasserstein ambiguity ball (Assumption 4, Eq. `wass-set`) -/

/-- Every member of the 2-Wasserstein ball centered at a finite-second-moment probability measure
has finite second moment. -/
theorem isFiniteSecondMomentProb_of_mem_wassersteinAmbiguityBall
    {Phat P : Measure (DemandVec Nd)} (hPhat : IsFiniteSecondMomentProb Phat) {ε : ℝ}
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε) :
    IsFiniteSecondMomentProb P := by
  rw [ChanceConstrained.mem_wassersteinAmbiguityBall_iff] at hP
  obtain ⟨hprob, _, hW⟩ := hP
  have : IsProbabilityMeasure Phat := hPhat.isProbabilityMeasure
  have hW_ne : TauCeti.wassersteinEDist 2 P Phat ≠ ∞ :=
    (hW.trans_lt ENNReal.ofReal_lt_top).ne
  rw [TauCeti.wassersteinEDist_comm measurable_edist] at hW_ne
  exact ⟨hprob,
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      hPhat.hasFiniteMoment).mpr hW_ne⟩

/-- Membership characterization for `ChanceConstrained.wassersteinAmbiguityBall` around a
finite-second-moment nominal distribution when `0 ≤ ε`. -/
theorem mem_wassersteinAmbiguityBall_iff_secondMoment {Phat P : Measure (DemandVec Nd)}
    (hPhat : IsFiniteSecondMomentProb Phat) {ε : ℝ} (hε : 0 ≤ ε) :
    P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε ↔
      IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0 ∧
        (TauCeti.wassersteinEDist 2 P Phat).toReal ≤ ε := by
  constructor
  · intro hP
    have hP2 := isFiniteSecondMomentProb_of_mem_wassersteinAmbiguityBall hPhat hP
    rw [ChanceConstrained.mem_wassersteinAmbiguityBall_iff] at hP
    exact ⟨hP2, hP.2.1, ENNReal.toReal_le_of_le_ofReal hε hP.2.2⟩
  · rintro ⟨hP2, hsupp, hW⟩
    have hprobP : IsProbabilityMeasure P := hP2.isProbabilityMeasure
    have hprobPhat : IsProbabilityMeasure Phat := hPhat.isProbabilityMeasure
    have hW_ne : TauCeti.wassersteinEDist 2 P Phat ≠ ∞ :=
      MeasureTheory.wassersteinEDist_two_ne_top_of_memLp hP2.memLp_id hPhat.memLp_id
    rw [ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
    refine ⟨hprobP, hsupp, ?_⟩
    rw [← ENNReal.ofReal_toReal hW_ne]
    exact ENNReal.ofReal_le_ofReal hW

/-- Forward projection from membership in the 2-Wasserstein ambiguity ball to finite second
moment, nonnegative support, and bounded `W₂` distance. -/
theorem mem_wassersteinAmbiguityBall_eq_secondMoment {Phat P : Measure (DemandVec Nd)}
    (hPhat : IsFiniteSecondMomentProb Phat) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε) :
    IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0 ∧
      (TauCeti.wassersteinEDist 2 P Phat).toReal ≤ ε :=
  (mem_wassersteinAmbiguityBall_iff_secondMoment hPhat hε).mp hP

/-- Any member of `ChanceConstrained.wassersteinAmbiguityBall` around a finite-second-moment
nominal law satisfies `IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0`. -/
theorem isFiniteSecondMomentProb_and_supp_of_mem_wassersteinAmbiguityBall
    {Phat : Measure (DemandVec Nd)} (hPhat : IsFiniteSecondMomentProb Phat) (ε : ℝ) :
    ∀ P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε,
      IsFiniteSecondMomentProb P ∧ P (nonnegDemandSet Nd)ᶜ = 0 := fun _ hP ↦
  ⟨isFiniteSecondMomentProb_of_mem_wassersteinAmbiguityBall hPhat hP,
    (ChanceConstrained.mem_wassersteinAmbiguityBall_iff.mp hP).2.1⟩

/-- The nominal distribution itself belongs to the 2-Wasserstein ambiguity ball whenever it is
concentrated on `nonnegDemandSet Nd`. -/
theorem self_mem_wassersteinAmbiguityBall_of_nonneg {Phat : Measure (DemandVec Nd)}
    (hPhat : IsFiniteSecondMomentProb Phat) (hPhat_supp : Phat (nonnegDemandSet Nd)ᶜ = 0)
    (ε : ℝ) :
    Phat ∈ ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε := by
  have : IsProbabilityMeasure Phat := hPhat.isProbabilityMeasure
  exact ChanceConstrained.self_mem_wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε
    hPhat_supp

/-! ### Wasserstein scaling scheme (`eq:wass-scaling`) and `wassSigmaHat` -/

/-- The Section 5 Wasserstein scaling scheme (`eq:wass-scaling`): `s ∈ [1, 2)`, `0 ≤ ε`, a base
nominal distribution `Phat1 ∈ M₂` supported on `ℝ₊^{Nd}`, and scaled nominal distributions
`Phat k ∈ M₂` supported on `ℝ₊^{Nd}` with mean `k • μhat` and covariance
`Cov(Phat k) ⪯ k ^ s • Cov(Phat1)` for all `1 ≤ k`. -/
structure IsWassersteinScaling {Nd : ℕ} (Phat1 : Measure (DemandVec Nd))
    (Phat : ℝ → Measure (DemandVec Nd)) (ε s : ℝ) : Prop where
  s_mem : s ∈ Set.Ico (1 : ℝ) 2
  eps_nonneg : 0 ≤ ε
  base_prob : IsFiniteSecondMomentProb Phat1
  base_supp : Phat1 (nonnegDemandSet Nd)ᶜ = 0
  scaled_prob : ∀ k : ℝ, 1 ≤ k → IsFiniteSecondMomentProb (Phat k)
  scaled_supp : ∀ k : ℝ, 1 ≤ k → (Phat k) (nonnegDemandSet Nd)ᶜ = 0
  scaled_mean : ∀ k : ℝ, 1 ≤ k → ∫ d, d ∂(Phat k) = k • (∫ d, d ∂Phat1)
  scaled_cov : ∀ k : ℝ, 1 ≤ k →
    ((k ^ s) • TauCeti.covMatrix Phat1 - TauCeti.covMatrix (Phat k)).PosSemidef

theorem isWassersteinScaling_iff {Nd : ℕ} {Phat1 : Measure (DemandVec Nd)}
    {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ} :
    IsWassersteinScaling Phat1 Phat ε s ↔
      s ∈ Set.Ico (1 : ℝ) 2 ∧ 0 ≤ ε ∧ IsFiniteSecondMomentProb Phat1 ∧
        Phat1 (nonnegDemandSet Nd)ᶜ = 0 ∧
        (∀ k : ℝ, 1 ≤ k → IsFiniteSecondMomentProb (Phat k)) ∧
        (∀ k : ℝ, 1 ≤ k → (Phat k) (nonnegDemandSet Nd)ᶜ = 0) ∧
        (∀ k : ℝ, 1 ≤ k → ∫ d, d ∂(Phat k) = k • (∫ d, d ∂Phat1)) ∧
        ∀ k : ℝ, 1 ≤ k →
          ((k ^ s) • TauCeti.covMatrix Phat1 - TauCeti.covMatrix (Phat k)).PosSemidef :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

theorem isWassersteinScaling_def {Nd : ℕ} (Phat1 : Measure (DemandVec Nd))
    (Phat : ℝ → Measure (DemandVec Nd)) (ε s : ℝ) :
    IsWassersteinScaling Phat1 Phat ε s =
      (s ∈ Set.Ico (1 : ℝ) 2 ∧ 0 ≤ ε ∧ IsFiniteSecondMomentProb Phat1 ∧
        Phat1 (nonnegDemandSet Nd)ᶜ = 0 ∧
        (∀ k : ℝ, 1 ≤ k → IsFiniteSecondMomentProb (Phat k)) ∧
        (∀ k : ℝ, 1 ≤ k → (Phat k) (nonnegDemandSet Nd)ᶜ = 0) ∧
        (∀ k : ℝ, 1 ≤ k → ∫ d, d ∂(Phat k) = k • (∫ d, d ∂Phat1)) ∧
        ∀ k : ℝ, 1 ≤ k →
          ((k ^ s) • TauCeti.covMatrix Phat1 - TauCeti.covMatrix (Phat k)).PosSemidef) :=
  propext isWassersteinScaling_iff

namespace IsWassersteinScaling

theorem s_ge_one {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (h : IsWassersteinScaling Phat1 Phat ε s) : 1 ≤ s := h.s_mem.1

theorem s_lt_two {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ}
    (h : IsWassersteinScaling Phat1 Phat ε s) : s < 2 := h.s_mem.2

theorem base_mean_mem_nonnegDemandSet {Phat1 : Measure (DemandVec Nd)}
    {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ} (h : IsWassersteinScaling Phat1 Phat ε s) :
    (∫ d, d ∂Phat1) ∈ nonnegDemandSet Nd :=
  integral_mem_nonnegDemandSet_of_supp h.base_prob h.base_supp

theorem scaled_eps_nonneg {Phat1 : Measure (DemandVec Nd)}
    {Phat : ℝ → Measure (DemandVec Nd)} {ε s : ℝ} (h : IsWassersteinScaling Phat1 Phat ε s)
    {k : ℝ} (hk : 1 ≤ k) : 0 ≤ k ^ (s / 2) * ε :=
  mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hk) _) h.eps_nonneg

end IsWassersteinScaling

/-- Canonical affine scaling family `d ↦ k^(s/2) • (d - μhat) + k • μhat` pushed forward from
`Phat1`, witnessing non-vacuity of `IsWassersteinScaling` for any base distribution `Phat1`. -/
noncomputable def affineWassersteinNominal (Phat1 : Measure (DemandVec Nd)) (s k : ℝ) :
    Measure (DemandVec Nd) :=
  Phat1.map (fun d ↦ (k ^ (s / 2)) • (d - ∫ x, x ∂Phat1) + k • (∫ x, x ∂Phat1))

theorem affineWassersteinNominal_def (Phat1 : Measure (DemandVec Nd)) (s k : ℝ) :
    affineWassersteinNominal Phat1 s k =
      Phat1.map (fun d ↦ (k ^ (s / 2)) • (d - ∫ x, x ∂Phat1) + k • (∫ x, x ∂Phat1)) :=
  rfl

theorem affineWassersteinNominal_one (Phat1 : Measure (DemandVec Nd)) (s : ℝ) :
    affineWassersteinNominal Phat1 s 1 = Phat1 := by
  rw [affineWassersteinNominal_def]
  simp only [Real.one_rpow, one_smul, sub_add_cancel]
  exact Measure.map_id

/-- The canonical affine pushforward `affineWassersteinNominal Phat1 s` satisfies
`IsWassersteinScaling` whenever `s ∈ [1, 2)`, `0 ≤ ε`, and `Phat1 ∈ M₂` is concentrated on
`nonnegDemandSet Nd`. -/
theorem isWassersteinScaling_affineWassersteinNominal {Phat1 : Measure (DemandVec Nd)}
    (hPhat1 : IsFiniteSecondMomentProb Phat1) (hPhat1_supp : Phat1 (nonnegDemandSet Nd)ᶜ = 0)
    {ε s : ℝ} (hs : s ∈ Set.Ico (1 : ℝ) 2) (hε : 0 ≤ ε) :
    IsWassersteinScaling Phat1 (affineWassersteinNominal Phat1 s) ε s := by
  have : IsProbabilityMeasure Phat1 := hPhat1.isProbabilityMeasure
  set μ := ∫ x, x ∂Phat1
  have hμ_mem : μ ∈ nonnegDemandSet Nd := integral_mem_nonnegDemandSet_of_supp hPhat1 hPhat1_supp
  refine ⟨hs, hε, hPhat1, hPhat1_supp, ?_, ?_, ?_, ?_⟩
  · intro k _
    let T : DemandVec Nd → DemandVec Nd := fun d ↦ (k ^ (s / 2)) • (d - μ) + k • μ
    have hT_cont : Continuous T := by fun_prop
    have hprob : IsProbabilityMeasure (Phat1.map T) :=
      (Measure.isProbabilityMeasure_map_iff hT_cont.measurable.aemeasurable).mpr this
    have hT_lp : MemLp T 2 Phat1 :=
      ((hPhat1.memLp_id.sub (memLp_const μ)).const_smul (k ^ (s / 2))).add (memLp_const (k • μ))
    have hid_lp : MemLp id 2 (Phat1.map T) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hT_cont.measurable.aemeasurable).mpr hT_lp
    exact (isFiniteSecondMomentProb_iff_memLp_id (Phat1.map T)).mpr ⟨hprob, hid_lp⟩
  · intro k hk
    let T : DemandVec Nd → DemandVec Nd := fun d ↦ (k ^ (s / 2)) • (d - μ) + k • μ
    have hT_cont : Continuous T := by fun_prop
    rw [affineWassersteinNominal_def,
      Measure.map_apply hT_cont.measurable (measurableSet_nonnegDemandSet Nd).compl]
    have hsub : T ⁻¹' (nonnegDemandSet Nd)ᶜ ⊆ (nonnegDemandSet Nd)ᶜ := by
      intro d hd hmem
      apply hd
      rw [mem_nonnegDemandSet_iff]
      intro i
      have hpow_le : k ^ (s / 2) ≤ k := by
        calc k ^ (s / 2) ≤ k ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hk (by linarith [hs.2])
          _ = k := Real.rpow_one k
      have hpow_nn : 0 ≤ k ^ (s / 2) := Real.rpow_nonneg (zero_le_one.trans hk) _
      have hcoord : T d i = k ^ (s / 2) * d i + (k - k ^ (s / 2)) * μ i := by
        simp only [T, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      rw [hcoord]
      exact add_nonneg (mul_nonneg hpow_nn ((mem_nonnegDemandSet_iff.mp hmem) i))
        (mul_nonneg (sub_nonneg.mpr hpow_le) ((mem_nonnegDemandSet_iff.mp hμ_mem) i))
    exact measure_mono_null hsub hPhat1_supp
  · intro k _
    let T : DemandVec Nd → DemandVec Nd := fun d ↦ (k ^ (s / 2)) • (d - μ) + k • μ
    have hT_cont : Continuous T := by fun_prop
    rw [affineWassersteinNominal_def]
    change ∫ d, id d ∂(Phat1.map T) = k • ∫ d, d ∂Phat1
    rw [integral_map hT_cont.measurable.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq, T]
    have hsub_int : Integrable (fun d ↦ d - μ) Phat1 :=
      (hPhat1.memLp_id.integrable one_le_two).sub (integrable_const μ)
    have hsmul_int : Integrable (fun d ↦ (k ^ (s / 2)) • (d - μ)) Phat1 :=
      Integrable.smul (k ^ (s / 2)) hsub_int
    rw [integral_add hsmul_int (integrable_const (k • μ)), integral_smul,
      integral_sub (f := fun a : DemandVec Nd ↦ a) (hPhat1.memLp_id.integrable one_le_two)
        (integrable_const μ),
      integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul]
    simp only [μ, sub_self, smul_zero, zero_add]
  · intro k hk
    let T : DemandVec Nd → DemandVec Nd := fun d ↦ (k ^ (s / 2)) • (d - μ) + k • μ
    have hT_cont : Continuous T := by fun_prop
    have hcov_eq : TauCeti.covMatrix (affineWassersteinNominal Phat1 s k) =
        (k ^ s) • TauCeti.covMatrix Phat1 := by
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
        affineWassersteinNominal_def]
      change cov[fun z : DemandVec Nd ↦ z i, fun z : DemandVec Nd ↦ z j; Phat1.map T] =
        k ^ s * cov[fun z : DemandVec Nd ↦ z i, fun z : DemandVec Nd ↦ z j; Phat1]
      rw [covariance_map_fun (X := fun z : DemandVec Nd ↦ z i)
        (Y := fun z : DemandVec Nd ↦ z j) (by fun_prop) (by fun_prop)
        hT_cont.measurable.aemeasurable]
      have hcoord : ∀ idx (d : DemandVec Nd),
          T d idx = k ^ (s / 2) * d idx + (k - k ^ (s / 2)) * μ idx := fun idx d ↦ by
        simp only [T, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        ring
      simp_rw [hcoord]
      have hint : ∀ idx, Integrable (fun d : DemandVec Nd ↦ k ^ (s / 2) * d idx) Phat1 :=
        fun idx ↦ (hPhat1.integrable_coord idx).const_mul _
      rw [covariance_add_const_left (hint i), covariance_add_const_right (hint j),
        covariance_const_mul_left, covariance_const_mul_right, ← mul_assoc,
        ← Real.rpow_add (zero_lt_one.trans_le hk)]
      ring_nf
    rw [hcov_eq, sub_self]
    exact Matrix.PosSemidef.zero

/-- Outer-approximation marginal standard deviation vector `σ̂` (`main.tex:497,532`):
`σ̂_i = √(2 * tr(Σ̂) + 2 * ε²)`. -/
noncomputable def wassSigmaHat (Phat : Measure (DemandVec Nd)) (ε : ℝ) : DemandVec Nd :=
  WithLp.toLp 2 (fun _ : Fin Nd ↦ Real.sqrt (2 * (TauCeti.covMatrix Phat).trace + 2 * ε ^ 2))

theorem wassSigmaHat_def (Phat : Measure (DemandVec Nd)) (ε : ℝ) :
    wassSigmaHat Phat ε =
      WithLp.toLp 2
        (fun _ : Fin Nd ↦ Real.sqrt (2 * (TauCeti.covMatrix Phat).trace + 2 * ε ^ 2)) :=
  rfl

@[simp, grind =]
theorem wassSigmaHat_apply (Phat : Measure (DemandVec Nd)) (ε : ℝ) (i : Fin Nd) :
    wassSigmaHat Phat ε i = Real.sqrt (2 * (TauCeti.covMatrix Phat).trace + 2 * ε ^ 2) :=
  rfl

theorem wassSigmaHat_nonneg (Phat : Measure (DemandVec Nd)) (ε : ℝ) (i : Fin Nd) :
    0 ≤ wassSigmaHat Phat ε i :=
  Real.sqrt_nonneg _

theorem wassSigmaHat_mem_nonnegDemandSet (Phat : Measure (DemandVec Nd)) (ε : ℝ) :
    wassSigmaHat Phat ε ∈ nonnegDemandSet Nd :=
  fun i ↦ wassSigmaHat_nonneg Phat ε i

/-! ### Matrix PSD trace helpers and outer approximation (`prop:outer-approx`) -/

private theorem posSemidef_diag_nonneg {S : Matrix (Fin Nd) (Fin Nd) ℝ} (hS : S.PosSemidef)
    (i : Fin Nd) : 0 ≤ S i i := by
  classical
  have h := hS.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa using h

private theorem posSemidef_diag_le_trace {S : Matrix (Fin Nd) (Fin Nd) ℝ} (hS : S.PosSemidef)
    (i : Fin Nd) : S i i ≤ S.trace :=
  Finset.single_le_sum (fun j _ ↦ posSemidef_diag_nonneg hS j) (Finset.mem_univ i)

private theorem posSemidef_trace_nonneg {S : Matrix (Fin Nd) (Fin Nd) ℝ} (hS : S.PosSemidef) :
    0 ≤ S.trace :=
  Finset.sum_nonneg fun j _ ↦ posSemidef_diag_nonneg hS j

theorem trace_covMatrix_nonneg {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P) :
    0 ≤ (TauCeti.covMatrix P).trace :=
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  posSemidef_trace_nonneg (TauCeti.posSemidef_covMatrix P hP.memLp_id)

theorem wassSigmaHat_apply_sq {Phat : Measure (DemandVec Nd)}
    (hPhat : IsFiniteSecondMomentProb Phat) (ε : ℝ) (i : Fin Nd) :
    wassSigmaHat Phat ε i ^ 2 = 2 * (TauCeti.covMatrix Phat).trace + 2 * ε ^ 2 := by
  rw [wassSigmaHat_apply]
  exact Real.sq_sqrt (by linarith [trace_covMatrix_nonneg hPhat, sq_nonneg ε])

private theorem sqrt_transpose_eq {S : Matrix (Fin Nd) (Fin Nd) ℝ} :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private theorem sqrt_mul_transpose_self {S : Matrix (Fin Nd) (Fin Nd) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
  rw [sqrt_transpose_eq]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg

private theorem half_trace_sub_trace_le_gaussianWassersteinSq
    {A B : Matrix (Fin Nd) (Fin Nd) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (1 / 2 : ℝ) * A.trace - B.trace ≤ TauCeti.gaussianWassersteinSq 0 0 A B := by
  open scoped Matrix.Norms.Frobenius in
  let L : Matrix (Fin Nd) (Fin Nd) ℝ := (1 / Real.sqrt 2) • CFC.sqrt A
  let M : Matrix (Fin Nd) (Fin Nd) ℝ := Real.sqrt 2 • CFC.sqrt B
  have hL_mul : L * Lᵀ = (1 / 2 : ℝ) • A := by
    calc L * Lᵀ
        = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) • (CFC.sqrt A * (CFC.sqrt A)ᵀ) := by
            simp only [L, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (1 / 2 : ℝ) • A := by
            rw [sqrt_mul_transpose_self hA]
            congr 1
            rw [one_div, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hM_mul : M * Mᵀ = (2 : ℝ) • B := by
    calc M * Mᵀ
        = (Real.sqrt 2 * Real.sqrt 2) • (CFC.sqrt B * (CFC.sqrt B)ᵀ) := by
            simp only [M, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (2 : ℝ) • B := by
            rw [sqrt_mul_transpose_self hB, Real.mul_self_sqrt (by norm_num)]
  have hLM : Lᵀ * M = (CFC.sqrt A)ᵀ * CFC.sqrt B := by
    calc Lᵀ * M
        = ((1 / Real.sqrt 2) * Real.sqrt 2) • ((CFC.sqrt A)ᵀ * CFC.sqrt B) := by
            simp only [L, M, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            rw [mul_comm]
      _ = (CFC.sqrt A)ᵀ * CFC.sqrt B := by
            rw [one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)), one_smul]
  have hnuc_eq :
      (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A)).trace = Matrix.nuclearNorm (Lᵀ * M) := by
    have hbr :=
      Matrix.trace_sqrt_sqrt_mul_transpose_mul_self_eq_nuclearNorm (CFC.sqrt A) (CFC.sqrt B)
    rw [sqrt_mul_transpose_self hA, sqrt_mul_transpose_self hB, ← hLM] at hbr
    exact hbr
  have hL_frob : ‖L‖ ^ 2 = (1 / 2 : ℝ) * A.trace := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self L, Matrix.trace_mul_comm Lᵀ L,
      hL_mul, Matrix.trace_smul, smul_eq_mul]
  have hM_frob : ‖M‖ ^ 2 = 2 * B.trace := by
    rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self M, Matrix.trace_mul_comm Mᵀ M,
      hM_mul, Matrix.trace_smul, smul_eq_mul]
  have hamgm := Matrix.two_mul_nuclearNorm_transpose_mul_le_sq_add_sq L M
  rw [← hnuc_eq, hL_frob, hM_frob] at hamgm
  rw [TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
  linarith

/-- Moment outer-approximation set `R(μ₀, σ₀, ε)` (`prop:outer-approx`, `main.tex:534-540`). -/
def outerMeanVarianceSet {Nd : ℕ} (μ₀ σ₀ : DemandVec Nd) (ε : ℝ) :
    Set (Measure (DemandVec Nd)) :=
  {P | IsFiniteSecondMomentProb P ∧ ‖(∫ d, d ∂P) - μ₀‖ ≤ ε ∧
    ∀ i : Fin Nd, ∫ d, (d i - (∫ d', d' i ∂P)) ^ 2 ∂P ≤ σ₀ i ^ 2}

theorem outerMeanVarianceSet_def {Nd : ℕ} (μ₀ σ₀ : DemandVec Nd) (ε : ℝ) :
    outerMeanVarianceSet μ₀ σ₀ ε =
      {P | IsFiniteSecondMomentProb P ∧ ‖(∫ d, d ∂P) - μ₀‖ ≤ ε ∧
        ∀ i : Fin Nd, ∫ d, (d i - (∫ d', d' i ∂P)) ^ 2 ∂P ≤ σ₀ i ^ 2} :=
  rfl

@[simp, grind =]
theorem mem_outerMeanVarianceSet_iff {Nd : ℕ} {μ₀ σ₀ : DemandVec Nd} {ε : ℝ}
    {P : Measure (DemandVec Nd)} :
    P ∈ outerMeanVarianceSet μ₀ σ₀ ε ↔
      IsFiniteSecondMomentProb P ∧ ‖(∫ d, d ∂P) - μ₀‖ ≤ ε ∧
        ∀ i : Fin Nd, ∫ d, (d i - (∫ d', d' i ∂P)) ^ 2 ∂P ≤ σ₀ i ^ 2 :=
  Iff.rfl

namespace outerMeanVarianceSet

theorem isFiniteSecondMomentProb {μ₀ σ₀ : DemandVec Nd} {ε : ℝ} {P : Measure (DemandVec Nd)}
    (hP : P ∈ outerMeanVarianceSet μ₀ σ₀ ε) : IsFiniteSecondMomentProb P := hP.1

theorem mean_dist_le {μ₀ σ₀ : DemandVec Nd} {ε : ℝ} {P : Measure (DemandVec Nd)}
    (hP : P ∈ outerMeanVarianceSet μ₀ σ₀ ε) : ‖(∫ d, d ∂P) - μ₀‖ ≤ ε := hP.2.1

theorem variance_coord_le {μ₀ σ₀ : DemandVec Nd} {ε : ℝ} {P : Measure (DemandVec Nd)}
    (hP : P ∈ outerMeanVarianceSet μ₀ σ₀ ε) (i : Fin Nd) :
    ∫ d, (d i - (∫ d', d' i ∂P)) ^ 2 ∂P ≤ σ₀ i ^ 2 := hP.2.2 i

end outerMeanVarianceSet

/-- Single-step Gelbrich moment-variance bound for any member of a 2-Wasserstein ball centered
at a finite-second-moment nominal distribution `Phat` with radius `0 ≤ ε`. -/
theorem gelbrich_mean_and_var_le_of_mem_wassersteinAmbiguityBall
    {Phat P : Measure (DemandVec Nd)} (hPhat : IsFiniteSecondMomentProb Phat)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hP : P ∈ ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat ε) :
    ‖(∫ d, d ∂P) - (∫ d, d ∂Phat)‖ ≤ ε ∧
      ∀ i : Fin Nd, ∫ d, (d i - (∫ d', d' i ∂P)) ^ 2 ∂P ≤
        2 * (TauCeti.covMatrix Phat).trace + 2 * ε ^ 2 := by
  obtain ⟨hP2, _, hW⟩ := mem_wassersteinAmbiguityBall_eq_secondMoment hPhat hε hP
  have : IsProbabilityMeasure P := hP2.isProbabilityMeasure
  have : IsProbabilityMeasure Phat := hPhat.isProbabilityMeasure
  have hgel := MeasureTheory.gelbrich_le_wassersteinEDist_toReal_sq hP2.memLp_id hPhat.memLp_id
  have hW_sq : (TauCeti.wassersteinEDist 2 P Phat).toReal ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hW 2
  have hsplit : TauCeti.gaussianWassersteinSq (∫ d, d ∂P) (∫ d, d ∂Phat)
        (TauCeti.covMatrix P) (TauCeti.covMatrix Phat) =
      ‖(∫ d, d ∂P) - (∫ d, d ∂Phat)‖ ^ 2 +
        TauCeti.gaussianWassersteinSq 0 0 (TauCeti.covMatrix P) (TauCeti.covMatrix Phat) := by
    rw [TauCeti.gaussianWassersteinSq_def, TauCeti.gaussianWassersteinSq_def, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add]
    ring
  have hcovP : (TauCeti.covMatrix P).PosSemidef := TauCeti.posSemidef_covMatrix P hP2.memLp_id
  have hcovPhat : (TauCeti.covMatrix Phat).PosSemidef :=
    TauCeti.posSemidef_covMatrix Phat hPhat.memLp_id
  have hgw_nn :
      0 ≤ TauCeti.gaussianWassersteinSq 0 0 (TauCeti.covMatrix P) (TauCeti.covMatrix Phat) :=
    MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef hcovP hcovPhat 0 0
  have hmean_sq : ‖(∫ d, d ∂P) - (∫ d, d ∂Phat)‖ ^ 2 ≤ ε ^ 2 := by linarith
  have hmean : ‖(∫ d, d ∂P) - (∫ d, d ∂Phat)‖ ≤ ε := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε]
    exact Real.sqrt_le_sqrt hmean_sq
  have hgw_le : TauCeti.gaussianWassersteinSq 0 0 (TauCeti.covMatrix P) (TauCeti.covMatrix Phat) ≤
      ε ^ 2 := by
    linarith [sq_nonneg ‖(∫ d, d ∂P) - (∫ d, d ∂Phat)‖]
  have htr_le : (TauCeti.covMatrix P).trace ≤ 2 * (TauCeti.covMatrix Phat).trace + 2 * ε ^ 2 := by
    linarith [half_trace_sub_trace_le_gaussianWassersteinSq hcovP hcovPhat]
  refine ⟨hmean, fun i ↦ ?_⟩
  have hvar_eq : ∫ d, (d i - (∫ d', d' i ∂P)) ^ 2 ∂P = TauCeti.covMatrix P i i := by
    rw [TauCeti.covMatrix_apply, covariance_self (hP2.memLp_coord i).aemeasurable,
      variance_eq_integral (hP2.memLp_coord i).aemeasurable]
  rw [hvar_eq]
  exact (posSemidef_diag_le_trace hcovP i).trans htr_le

/-- Proposition 5 (`prop:outer-approx`, `main.tex:531-541`): under the Wasserstein scaling scheme,
the 2-Wasserstein ambiguity ball `A(θ^{(k)})` is contained in the moment outer approximation
`R(k μ̂, k^{s/2} σ̂, k^{s/2} ε)`. -/
theorem wassersteinAmbiguityBall_subset_outerMeanVarianceSet
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s k : ℝ}
    (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k) :
    ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
        (k ^ (s / 2) * ε) ⊆
      outerMeanVarianceSet (k • (∫ d, d ∂Phat1)) ((k ^ (s / 2)) • wassSigmaHat Phat1 ε)
        (k ^ (s / 2) * ε) := by
  intro P hP
  have hk0 : 0 ≤ k := zero_le_one.trans hk
  have hPhat_k := hscale.scaled_prob k hk
  have hε_k : 0 ≤ k ^ (s / 2) * ε := hscale.scaled_eps_nonneg hk
  obtain ⟨hP2, _, _⟩ := mem_wassersteinAmbiguityBall_eq_secondMoment hPhat_k hε_k hP
  obtain ⟨hmean, hvar⟩ := gelbrich_mean_and_var_le_of_mem_wassersteinAmbiguityBall hPhat_k hε_k hP
  rw [hscale.scaled_mean k hk] at hmean
  have htr_diff : 0 ≤ ((k ^ s) • TauCeti.covMatrix Phat1 - TauCeti.covMatrix (Phat k)).trace :=
    posSemidef_trace_nonneg (hscale.scaled_cov k hk)
  have htr_le : (TauCeti.covMatrix (Phat k)).trace ≤ k ^ s * (TauCeti.covMatrix Phat1).trace := by
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr_diff
    linarith
  have hpow_sq : (k ^ (s / 2)) ^ 2 = k ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk0]
    norm_num
  refine ⟨hP2, hmean, fun i ↦ ?_⟩
  have hvar_i := hvar i
  have hsq_rhs : (k ^ (s / 2) * ε) ^ 2 = k ^ s * ε ^ 2 := by
    rw [mul_pow, hpow_sq]
  have hsigma_sq : ((k ^ (s / 2) • wassSigmaHat Phat1 ε) i) ^ 2 =
      k ^ s * (2 * (TauCeti.covMatrix Phat1).trace + 2 * ε ^ 2) := by
    rw [PiLp.smul_apply, smul_eq_mul, mul_pow, hpow_sq,
      wassSigmaHat_apply_sq hscale.base_prob ε i]
  linarith

/-! ### Proposition 7 (`prop:lower-wass`, `main.tex:1133-1155`) via LP Strong Duality -/

/-- Jensen's inequality for the second-stage cost `g(x, ·)` over any finite-second-moment
probability measure concentrated on `nonnegDemandSet Nd`, proved via LP strong duality. -/
theorem secondStageCost_expectation_le_integral (p : Fin Ny → ℝ) (A : Matrix (Fin Nx) (Fin Ny) ℝ)
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hp : ∀ j, 0 ≤ p j) {x : Fin Nx → ℝ} (hx : ∀ i, 0 ≤ x i)
    {P : Measure (DemandVec Nd)} (hP : IsFiniteSecondMomentProb P)
    (hP_supp : P (nonnegDemandSet Nd)ᶜ = 0) :
    secondStageCost p A H x (∫ d, d ∂P) ≤ ∫ d, secondStageCost p A H x d ∂P := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  set μ : DemandVec Nd := ∫ d, d ∂P
  have hμ_mem : μ ∈ nonnegDemandSet Nd := integral_mem_nonnegDemandSet_of_supp hP hP_supp
  let M : Matrix (Fin Nx ⊕ Fin Nd) (Fin Ny) ℝ :=
    Matrix.of fun r j ↦ match r with | .inl i => -A i j | .inr k => -H k j
  let rhs : DemandVec Nd → Fin Nx ⊕ Fin Nd → ℝ := fun d ↦ Sum.elim (-x) (fun k ↦ -(d k))
  have hfeas_iff : ∀ (d : DemandVec Nd) (y : Fin Ny → ℝ),
      LinearProgramming.IsIneqPrimalFeasible M (rhs d) y ↔ y ∈ secondStageFeasible A H x d := by
    intro d y
    rw [LinearProgramming.isIneqPrimalFeasible_iff, mem_secondStageFeasible_iff, Sum.forall]
    refine ⟨fun ⟨⟨hx', hd'⟩, hy0⟩ ↦ ⟨hy0, fun i ↦ ?_, fun k ↦ ?_⟩,
      fun ⟨hy0, hAx, hHd⟩ ↦ ⟨⟨fun i ↦ ?_, fun k ↦ ?_⟩, hy0⟩⟩
    · simpa only [rhs, Sum.elim_inl, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, Pi.neg_apply, neg_le_neg_iff] using hx' i
    · simpa only [rhs, Sum.elim_inr, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, neg_le_neg_iff] using hd' k
    · simpa only [rhs, Sum.elim_inl, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, Pi.neg_apply, neg_le_neg_iff] using hAx i
    · simpa only [rhs, Sum.elim_inr, M, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, neg_le_neg_iff] using hHd k
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := exists_secondStageOpt A hH hHcol hp hx hμ_mem
  have hy₀_opt : LinearProgramming.IsIneqPrimalOptimal M (rhs μ) (-p) y₀ := by
    refine ⟨(hfeas_iff μ y₀).mpr hy₀_mem, fun y' hy' ↦ ?_⟩
    have hle := secondStageCost_le_neg_dotProduct hH hHcol hp ((hfeas_iff μ y').mp hy')
    simpa only [neg_dotProduct, hy₀_eq] using hle
  obtain ⟨uw, huw_feas, huw_eq⟩ :=
    LinearProgramming.exists_isIneqDualFeasible_of_isIneqPrimalOptimal hy₀_opt
  let u : Fin Nx → ℝ := uw ∘ Sum.inl
  let w : Fin Nd → ℝ := uw ∘ Sum.inr
  have hdot_eq : ∀ d : DemandVec Nd, rhs d ⬝ᵥ uw = -(x ⬝ᵥ u + ∑ k : Fin Nd, w k * d k) :=
    fun d ↦ by
      simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, u, w,
        Function.comp_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      have hcomm : ∑ k : Fin Nd, d k * uw (.inr k) = ∑ k : Fin Nd, uw (.inr k) * d k :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hcomm]; ring
  have hμ_dual : secondStageCost p A H x μ = -(x ⬝ᵥ u + ∑ k : Fin Nd, w k * μ k) := by
    rw [← hy₀_eq, ← neg_dotProduct, ← huw_eq, hdot_eq μ]
  have hpoint : ∀ d ∈ nonnegDemandSet Nd,
      -(x ⬝ᵥ u + ∑ k : Fin Nd, w k * d k) ≤ secondStageCost p A H x d := by
    intro d hd
    obtain ⟨yd, hyd_mem, hyd_eq⟩ := exists_secondStageOpt A hH hHcol hp hx hd
    have hweak := LinearProgramming.ineq_weak_duality ((hfeas_iff d yd).mpr hyd_mem) huw_feas
    rw [hdot_eq d, neg_dotProduct, hyd_eq] at hweak
    exact hweak
  have hint_sum : Integrable (fun d : DemandVec Nd ↦ ∑ k : Fin Nd, w k * d k) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hP.integrable_coord k).const_mul (w k)
  have hint_lhs : Integrable (fun d : DemandVec Nd ↦ -(x ⬝ᵥ u + ∑ k : Fin Nd, w k * d k)) P :=
    ((integrable_const (x ⬝ᵥ u)).add hint_sum).neg
  have hint_rhs : Integrable (secondStageCost p A H x) P :=
    (memLp_secondStageCost p A hH hHcol hp hx hP hP_supp).integrable one_le_two
  have hint_lhs_val : ∫ d, -(x ⬝ᵥ u + ∑ k : Fin Nd, w k * d k) ∂P =
      -(x ⬝ᵥ u + ∑ k : Fin Nd, w k * μ k) := by
    rw [integral_neg, integral_add (integrable_const (x ⬝ᵥ u)) hint_sum, integral_const,
      probReal_univ, one_smul, integral_finsetSum _ fun k _ ↦
        (hP.integrable_coord k).const_mul (w k)]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_coord_eq_of_memLp hP.memLp_id k]
  rw [hμ_dual, ← hint_lhs_val]
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [ae_iff.mpr hP_supp] with d hd
  exact hpoint d hd

private theorem expectationLPVal_le_droObj_wass {G : Matrix (Fin K) (Fin Nx) ℝ}
    {b_k : Fin K → ℝ} {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    {Phat_k : Measure (DemandVec Nd)} (hPhat : IsFiniteSecondMomentProb Phat_k)
    (hPhat_supp : Phat_k (nonnegDemandSet Nd)ᶜ = 0) (ε_k : ℝ)
    {x : Fin Nx → ℝ} (hx : x ∈ firstStageSet G b_k) :
    expectationLPVal G b_k c p A H (∫ d, d ∂Phat_k) ≤
      droObj c p A H ρ
        (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat_k ε_k) x := by
  set μ_k : DemandVec Nd := ∫ d, d ∂Phat_k
  have hμ_mem : μ_k ∈ nonnegDemandSet Nd := integral_mem_nonnegDemandSet_of_supp hPhat hPhat_supp
  have hx_nn : ∀ i, 0 ≤ x i := (mem_firstStageSet_iff.mp hx).1
  obtain ⟨y, hy_mem, hy_eq⟩ := exists_secondStageOpt A hH hHcol hp hx_nn hμ_mem
  obtain ⟨xy₀, hxy₀⟩ := exists_expectationLPMin A ⟨x, hx⟩ hH hHcol hc hp hμ_mem
  have hV0_le : expectationLPVal G b_k c p A H μ_k ≤ c ⬝ᵥ x + secondStageCost p A H x μ_k := by
    calc expectationLPVal G b_k c p A H μ_k
        = c ⬝ᵥ xy₀.1 - p ⬝ᵥ xy₀.2 := hxy₀.obj_eq_val.symm
      _ ≤ c ⬝ᵥ x - p ⬝ᵥ y :=
          hxy₀.le_obj
            ((mem_expectationLPFeasible_iff_secondStage (xy := (x, y))).mpr ⟨hx, hy_mem⟩)
      _ = c ⬝ᵥ x + secondStageCost p A H x μ_k := by rw [← hy_eq]; ring
  have hjensen : secondStageCost p A H x μ_k ≤ ∫ d, secondStageCost p A H x d ∂Phat_k :=
    secondStageCost_expectation_le_integral p A hH hHcol hp hx_nn hPhat hPhat_supp
  have hrisk_ge : ∫ d, secondStageCost p A H x d ∂Phat_k ≤ ρ Phat_k (secondStageCost p A H x) :=
    hge Phat_k hPhat (secondStageCost p A H x)
      (measurable_secondStageCost p A hH hHcol hp hx_nn)
      (memLp_secondStageCost p A hH hHcol hp hx_nn hPhat hPhat_supp)
  have hbdd : BddAbove ((fun P ↦ ρ P (secondStageCost p A H x)) ''
      ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat_k ε_k) :=
    bddAbove_droObj_riskSet p A hH hHcol hp hρ
      (isFiniteSecondMomentProb_and_supp_of_mem_wassersteinAmbiguityBall hPhat ε_k) hx_nn
  have hdro : c ⬝ᵥ x + ρ Phat_k (secondStageCost p A H x) ≤
      droObj c p A H ρ
        (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat_k ε_k) x :=
    le_droObj_of_mem c p A H ρ hbdd
      (self_mem_wassersteinAmbiguityBall_of_nonneg hPhat hPhat_supp ε_k)
  linarith

/-- Lower boundedness of the Wasserstein DRO objective over `firstStageSet G b_k` under
`ρ ≥ 𝔼`. -/
theorem bddBelow_droObj_wass {G : Matrix (Fin K) (Fin Nx) ℝ} {b_k : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j)
    {Phat_k : Measure (DemandVec Nd)} (hPhat : IsFiniteSecondMomentProb Phat_k)
    (hPhat_supp : Phat_k (nonnegDemandSet Nd)ᶜ = 0) (ε_k : ℝ) :
    BddBelow ((droObj c p A H ρ
      (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat_k ε_k)) ''
        firstStageSet G b_k) := by
  refine ⟨expectationLPVal G b_k c p A H (∫ d, d ∂Phat_k), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact expectationLPVal_le_droObj_wass hρ hge hH hHcol hc hp hPhat hPhat_supp ε_k hx

/-- Proposition 7 (`prop:lower-wass`, `main.tex:1133-1155`): when `ρ ≥ 𝔼` on `M₂`, the
expectation linear program `V₀` lower-bounds the Wasserstein DRO optimal value `OPT`. -/
theorem expectationLPVal_le_droOpt_wass {G : Matrix (Fin K) (Fin Nx) ℝ} {b_k : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b_k k')
    {Phat_k : Measure (DemandVec Nd)} (hPhat : IsFiniteSecondMomentProb Phat_k)
    (hPhat_supp : Phat_k (nonnegDemandSet Nd)ᶜ = 0) (ε_k : ℝ) :
    expectationLPVal G b_k c p A H (∫ d, d ∂Phat_k) ≤
      droOpt G b_k c p A H ρ
        (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) Phat_k ε_k) :=
  le_droOpt_of_forall c p A H ρ _ ⟨0, zero_mem_firstStageSet G hb⟩ fun _ hx ↦
    expectationLPVal_le_droObj_wass hρ hge hH hHcol hc hp hPhat hPhat_supp ε_k hx

/-- Scaled form of Proposition 7 (`prop:lower-wass`) under `IsWassersteinScaling`. -/
theorem expectationLPVal_le_droOpt_wass_scaling {G : Matrix (Fin K) (Fin Nx) ℝ} {b : Fin K → ℝ}
    {c : Fin Nx → ℝ} {p : Fin Ny → ℝ} {A : Matrix (Fin Nx) (Fin Ny) ℝ}
    {H : Matrix (Fin Nd) (Fin Ny) ℝ} {ρ : RiskFamily Nd} (hρ : RiskMeasureAssumption ρ)
    (hge : ∀ P : Measure (DemandVec Nd), IsFiniteSecondMomentProb P →
      ∀ Z : DemandVec Nd → ℝ, Measurable Z → MemLp Z 2 P → ∫ d, Z d ∂P ≤ ρ P Z)
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H)
    (hc : ∀ i, 0 ≤ c i) (hp : ∀ j, 0 ≤ p j) (hb : ∀ k', 0 ≤ b k')
    {Phat1 : Measure (DemandVec Nd)} {Phat : ℝ → Measure (DemandVec Nd)} {ε s k : ℝ}
    (hscale : IsWassersteinScaling Phat1 Phat ε s) (hk : 1 ≤ k) :
    expectationLPVal G (k • b) c p A H (k • ∫ d, d ∂Phat1) ≤
      droOpt G (k • b) c p A H ρ
        (ChanceConstrained.wassersteinAmbiguityBall 2 (nonnegDemandSet Nd) (Phat k)
          (k ^ (s / 2) * ε)) := by
  rw [← hscale.scaled_mean k hk]
  exact expectationLPVal_le_droOpt_wass hρ hge hH hHcol hc hp
    (fun k' ↦ mul_nonneg (zero_le_one.trans hk) (hb k'))
    (hscale.scaled_prob k hk) (hscale.scaled_supp k hk) (k ^ (s / 2) * ε)

/-! ### Slope-norm constant `L` (`eq:L`, `main.tex:1314-1316`) -/

/-- Set of objective values `∑ j, p j * ‖U j‖` over feasible TLDR slope matrices
`U ≥ 0` with `H * U ≤ 1`. -/
def wassSlopeSet (p : Fin Ny → ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ) : Set ℝ :=
  { r : ℝ | ∃ U : Matrix (Fin Ny) (Fin Nd) ℝ,
    (∀ j k, 0 ≤ U j k) ∧
    (∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k') ∧
    r = ∑ j : Fin Ny, p j * ‖WithLp.toLp 2 (U j)‖ }

theorem wassSlopeSet_def (p : Fin Ny → ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ) :
    wassSlopeSet p H = { r : ℝ | ∃ U : Matrix (Fin Ny) (Fin Nd) ℝ,
      (∀ j k, 0 ≤ U j k) ∧
      (∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k') ∧
      r = ∑ j : Fin Ny, p j * ‖WithLp.toLp 2 (U j)‖ } :=
  rfl

@[simp, grind =]
theorem mem_wassSlopeSet_iff {p : Fin Ny → ℝ} {H : Matrix (Fin Nd) (Fin Ny) ℝ} {r : ℝ} :
    r ∈ wassSlopeSet p H ↔ ∃ U : Matrix (Fin Ny) (Fin Nd) ℝ,
      (∀ j k, 0 ≤ U j k) ∧
      (∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k') ∧
      r = ∑ j : Fin Ny, p j * ‖WithLp.toLp 2 (U j)‖ :=
  Iff.rfl

/-- Constant `L` (`eq:L`, `main.tex:1314`): supremum of `∑ j, p j * ‖U_j‖` over all
nonnegative slope matrices `U` satisfying `H * U ≤ I`. -/
noncomputable def wassSlopeBound (p : Fin Ny → ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ) : ℝ :=
  sSup (wassSlopeSet p H)

theorem wassSlopeBound_def (p : Fin Ny → ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ) :
    wassSlopeBound p H = sSup (wassSlopeSet p H) := rfl

theorem zero_mem_wassSlopeSet (p : Fin Ny → ℝ) (H : Matrix (Fin Nd) (Fin Ny) ℝ) :
    (0 : ℝ) ∈ wassSlopeSet p H := by
  refine ⟨0, fun _ _ ↦ le_rfl, fun k k' ↦ ?_, ?_⟩
  · rw [Matrix.mul_zero, Matrix.zero_apply]
    by_cases hkk : k = k'
    · subst hkk; simp
    · simp [Matrix.one_apply_ne hkk]
  · have hzero : ∀ j : Fin Ny, (0 : Matrix (Fin Ny) (Fin Nd) ℝ) j = 0 := fun _ ↦ rfl
    simp [hzero]

theorem bddAbove_wassSlopeSet {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j)
    (hHcol : HasNoZeroCol H) (p : Fin Ny → ℝ) : BddAbove (wassSlopeSet p H) := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_mulVec_le_identity hH hHcol
  refine ⟨∑ j : Fin Ny, max (p j) 0 * B, ?_⟩
  rintro r ⟨U, hU, hHU, rfl⟩
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc p j * ‖WithLp.toLp 2 (U j)‖
      ≤ max (p j) 0 * ‖WithLp.toLp 2 (U j)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max (p j) 0 * B := mul_le_mul_of_nonneg_left (hB U hU hHU j) (le_max_right _ _)

theorem wassSlopeBound_nonneg {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j)
    (hHcol : HasNoZeroCol H) (p : Fin Ny → ℝ) : 0 ≤ wassSlopeBound p H :=
  le_csSup (bddAbove_wassSlopeSet hH hHcol p) (zero_mem_wassSlopeSet p H)

theorem sum_mul_rowNorm_le_wassSlopeBound {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j)
    (hHcol : HasNoZeroCol H) (p : Fin Ny → ℝ) {U : Matrix (Fin Ny) (Fin Nd) ℝ}
    (hU : ∀ j k, 0 ≤ U j k) (hHU : ∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k') :
    ∑ j : Fin Ny, p j * ‖WithLp.toLp 2 (U j)‖ ≤ wassSlopeBound p H :=
  le_csSup (bddAbove_wassSlopeSet hH hHcol p) ⟨U, hU, hHU, rfl⟩

/-- Compactness of the feasible set of slope matrices `{U ≥ 0 | H * U ≤ I}` and attainment of
`wassSlopeBound p H` (`main.tex:1316`). -/
theorem exists_wassSlopeBound_eq {H : Matrix (Fin Nd) (Fin Ny) ℝ} (hH : ∀ k j, 0 ≤ H k j)
    (hHcol : HasNoZeroCol H) (p : Fin Ny → ℝ) :
    ∃ U : Matrix (Fin Ny) (Fin Nd) ℝ, (∀ j k, 0 ≤ U j k) ∧
      (∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k') ∧
      ∑ j : Fin Ny, p j * ‖WithLp.toLp 2 (U j)‖ = wassSlopeBound p H := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_of_mulVec_le_identity hH hHcol
  let feas : Set (Matrix (Fin Ny) (Fin Nd) ℝ) :=
    {U | (∀ j k, 0 ≤ U j k) ∧ ∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k'}
  let box : Set (Matrix (Fin Ny) (Fin Nd) ℝ) :=
    Set.pi Set.univ fun _ : Fin Ny ↦ Set.pi Set.univ fun _ : Fin Nd ↦ Set.Icc (0 : ℝ) B
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hfeas_closed : IsClosed feas := by
    have hset : feas =
        (⋂ j : Fin Ny, ⋂ k : Fin Nd, {U : Matrix (Fin Ny) (Fin Nd) ℝ | 0 ≤ U j k}) ∩
          ⋂ k : Fin Nd, ⋂ k' : Fin Nd,
            {U : Matrix (Fin Ny) (Fin Nd) ℝ |
              (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k'} := by
      ext U; simp [feas]
    rw [hset]
    refine IsClosed.inter
      (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
        isClosed_le continuous_const ((continuous_apply k).comp (continuous_apply j)))
      (isClosed_iInter fun k ↦ isClosed_iInter fun k' ↦ isClosed_le ?_ continuous_const)
    have hmul : (fun U : Matrix (Fin Ny) (Fin Nd) ℝ ↦ (H * U) k k') =
        fun U ↦ ∑ j : Fin Ny, H k j * U j k' := by
      ext U; rw [Matrix.mul_apply]
    rw [hmul]
    exact continuous_finset_sum_fun Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply k').comp (continuous_apply j))
  have hfeas_sub : feas ⊆ box := fun U ⟨hU, hHU⟩ j _ k _ ↦ ⟨hU j k, by
    have hk_le : |U j k| ≤ B := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (WithLp.toLp 2 (U j)) k).trans
        (hB U hU hHU j)
    exact (le_abs_self (U j k)).trans hk_le⟩
  have hfeas_cpt : IsCompact feas := hbox.of_isClosed_subset hfeas_closed hfeas_sub
  have hfeas_ne : feas.Nonempty := ⟨0, fun _ _ ↦ le_rfl, fun k k' ↦ by
    rw [Matrix.mul_zero, Matrix.zero_apply]
    by_cases hkk : k = k'
    · subst hkk; simp
    · simp [Matrix.one_apply_ne hkk]⟩
  let obj : Matrix (Fin Ny) (Fin Nd) ℝ → ℝ := fun U ↦ ∑ j : Fin Ny, p j * ‖WithLp.toLp 2 (U j)‖
  have hobj_cont : Continuous obj := by
    refine continuous_finset_sum_fun Finset.univ fun j _ ↦ continuous_const.mul ?_
    have hrow : Continuous (fun U : Matrix (Fin Ny) (Fin Nd) ℝ ↦ WithLp.toLp 2 (U j)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin Nd ↦ ℝ)).comp (continuous_apply j)
    exact hrow.norm
  obtain ⟨U, hU_mem, hU_max⟩ := hfeas_cpt.exists_isMaxOn hfeas_ne hobj_cont.continuousOn
  refine ⟨U, hU_mem.1, hU_mem.2, ?_⟩
  rw [wassSlopeBound_def]
  exact le_antisymm (sum_mul_rowNorm_le_wassSlopeBound hH hHcol p hU_mem.1 hU_mem.2)
    (csSup_le ⟨0, zero_mem_wassSlopeSet p H⟩ <| by
      rintro _ ⟨U', hU', hHU', rfl⟩; exact hU_max ⟨hU', hHU'⟩)

/-- Cauchy–Schwarz bound for a feasible slope matrix `U`: for any `v : DemandVec Nd` and
`p ≥ 0`, `∑ j, p j * |(U *ᵥ v) j| ≤ wassSlopeBound p H * ‖v‖`. -/
theorem sum_mul_abs_mulVec_le_wassSlopeBound_mul_norm {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H) {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j)
    {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j k, 0 ≤ U j k)
    (hHU : ∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k')
    (v : DemandVec Nd) :
    ∑ j : Fin Ny, p j * |(U *ᵥ v) j| ≤ wassSlopeBound p H * ‖v‖ := by
  calc ∑ j : Fin Ny, p j * |(U *ᵥ v) j|
      ≤ ∑ j : Fin Ny, p j * (‖WithLp.toLp 2 (U j)‖ * ‖v‖) := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp j)
        have hinner : (U *ᵥ v) j = @inner ℝ (DemandVec Nd) _ (WithLp.toLp 2 (U j)) v := by
          rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial, mul_comm]
        rw [hinner]
        exact abs_real_inner_le_norm (WithLp.toLp 2 (U j)) v
    _ = (∑ j : Fin Ny, p j * ‖WithLp.toLp 2 (U j)‖) * ‖v‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ wassSlopeBound p H * ‖v‖ :=
        mul_le_mul_of_nonneg_right (sum_mul_rowNorm_le_wassSlopeBound hH hHcol p hU hHU)
          (norm_nonneg v)

/-- Dot-product variant of `sum_mul_abs_mulVec_le_wassSlopeBound_mul_norm`. -/
theorem dotProduct_mulVec_le_wassSlopeBound_mul_norm {H : Matrix (Fin Nd) (Fin Ny) ℝ}
    (hH : ∀ k j, 0 ≤ H k j) (hHcol : HasNoZeroCol H) {p : Fin Ny → ℝ} (hp : ∀ j, 0 ≤ p j)
    {U : Matrix (Fin Ny) (Fin Nd) ℝ} (hU : ∀ j k, 0 ≤ U j k)
    (hHU : ∀ k k', (H * U) k k' ≤ (1 : Matrix (Fin Nd) (Fin Nd) ℝ) k k')
    (v : DemandVec Nd) :
    p ⬝ᵥ (U *ᵥ v) ≤ wassSlopeBound p H * ‖v‖ := by
  calc p ⬝ᵥ (U *ᵥ v)
      = ∑ j : Fin Ny, p j * (U *ᵥ v) j := rfl
    _ ≤ ∑ j : Fin Ny, p j * |(U *ᵥ v) j| :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hp j)
    _ ≤ wassSlopeBound p H * ‖v‖ :=
        sum_mul_abs_mulVec_le_wassSlopeBound_mul_norm hH hHcol hp hU hHU v

end Papers.arxiv_2412_17257
