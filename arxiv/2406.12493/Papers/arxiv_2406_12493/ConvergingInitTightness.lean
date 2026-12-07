module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.PdmpTightnessTail

import Papers.arxiv_2406_12493.PdmpRateGoodness
import Papers.arxiv_2406_12493.PdmpTightness
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Data.EReal.Operations

/-!
# Ambient Path Space and Exponential Tightness for Converging Initial Conditions

Formalizes the $N$-dependent converging deterministic initial condition setup of Section 1
(`Large-Deviations-Calcium-Channels-Final--3.tex`, lines 335–342) and establishes good-rate
compactness, closedness under converging initial conditions, and unconditional exponential
tightness on the ambient path space `PdmpAmbientPath M d m`:

1. **Ambient path space `PdmpAmbientPath M d m` and rate `pdmpAmbientRate`**:
   Hausdorff, second-countable, metrizable, Borel space housing trajectories with $N$-dependent
   initial conditions $(\hat{x}_0^N, \hat{u}_0^N)$ alongside the limiting trajectory space
   $\Upsilon$, with `pdmpAmbientRate sys` extending `pdmpRate sys` by `⊤` outside $\Upsilon$
   (`isGoodRateFunction_pdmpAmbientRate`).
2. **Cross-system stability and closedness under converging initial conditions**:
   `pdmpTrajectory_conc_sup_bound_cross`, `pdmpTrajectory_slow_gronwall_bound_cross`, and
   `isClosed_range_ofTraj_of_tendsto_init`.
3. **Unconditional exponential tightness**:
   `isCompact_closure_goodAmbientSet`, `isExponentiallyTight_pdmpAmbientLaw`, and
   `lemma_exponential_tightness_of_tendsto_init`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators Interval Uniformity ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Ambient Path Space, Probability Law, and Rate Goodness -/

section AmbientSetup

private theorem t2Space_of_isInducing_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Topology.IsInducing f) (hinj : Function.Injective f) : T2Space X := by
  rw [t2_iff_nhds]
  intro x y hne
  exact hinj (eq_of_nhds_neBot ((hne.map f).mono
    (Filter.map_inf_le.trans (inf_le_inf hf.continuous.continuousAt hf.continuous.continuousAt))))

/-- Ambient product path space
$\tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)^M \times \mathcal{D}([0, \infty), \mathbb{R}^d)
\times C(\mathbb{R}_{\ge 0}, \mathbb{R}^m)$ housing trajectories with $N$-dependent initial
conditions $(\hat{x}_0^N, \hat{u}_0^N)$ as well as the limiting trajectory space $\Upsilon$. -/
@[ext]
structure PdmpAmbientPath (M d m : ℕ) : Type where
  /-- Integrated reaction fluxes $z = (z_\alpha)_{\alpha \in \mathscr{R}}$. -/
  flux : Fin M → MonotoneCadlagHalfLine
  /-- Species concentration path $x \in \mathcal{D}([0, \infty), \mathbb{R}^d)$. -/
  conc : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ)
  /-- Continuous slow variable path $u \in C([0, \infty), \mathbb{R}^m)$. -/
  slow : C(ℝ≥0, Fin m → ℝ)

namespace PdmpAmbientPath

/-- Underlying product-space tuple of `PdmpAmbientPath M d m`. -/
def toTuple {M d m : ℕ} (p : PdmpAmbientPath M d m) :
    (Fin M → MonotoneCadlagHalfLine) ×
      ProbabilityTheory.SkorokhodSpace (Fin d → ℝ) × C(ℝ≥0, Fin m → ℝ) :=
  (p.flux, p.conc, p.slow)

/-- Definitional expansion of `PdmpAmbientPath.toTuple`. -/
theorem toTuple_def {M d m : ℕ} (p : PdmpAmbientPath M d m) :
    p.toTuple = (p.flux, p.conc, p.slow) := by rfl

theorem toTuple_injective {M d m : ℕ} :
    Function.Injective (toTuple (M := M) (d := d) (m := m)) := by
  intro p q h
  cases p; cases q
  simp only [toTuple, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

instance instTopologicalSpace {M d m : ℕ} : TopologicalSpace (PdmpAmbientPath M d m) :=
  TopologicalSpace.induced toTuple inferInstance

theorem isInducing_toTuple {M d m : ℕ} :
    Topology.IsInducing (toTuple (M := M) (d := d) (m := m)) :=
  ⟨rfl⟩

theorem isEmbedding_toTuple {M d m : ℕ} :
    Topology.IsEmbedding (toTuple (M := M) (d := d) (m := m)) :=
  ⟨isInducing_toTuple, toTuple_injective⟩

theorem continuous_flux {M d m : ℕ} :
    Continuous (fun p : PdmpAmbientPath M d m ↦ p.flux) :=
  continuous_fst.comp isInducing_toTuple.continuous

theorem continuous_conc {M d m : ℕ} :
    Continuous (fun p : PdmpAmbientPath M d m ↦ p.conc) :=
  (continuous_fst.comp continuous_snd).comp isInducing_toTuple.continuous

theorem continuous_slow {M d m : ℕ} :
    Continuous (fun p : PdmpAmbientPath M d m ↦ p.slow) :=
  (continuous_snd.comp continuous_snd).comp isInducing_toTuple.continuous

instance instT2Space {M d m : ℕ} : T2Space (PdmpAmbientPath M d m) :=
  t2Space_of_isInducing_injective isInducing_toTuple toTuple_injective

instance instSecondCountableTopology {M d m : ℕ} :
    SecondCountableTopology (PdmpAmbientPath M d m) :=
  isInducing_toTuple.secondCountableTopology

instance instMeasurableSpace {M d m : ℕ} : MeasurableSpace (PdmpAmbientPath M d m) :=
  borel (PdmpAmbientPath M d m)

instance instBorelSpace {M d m : ℕ} : BorelSpace (PdmpAmbientPath M d m) :=
  ⟨rfl⟩

instance instMetrizableSpace {M d m : ℕ} :
    TopologicalSpace.MetrizableSpace (PdmpAmbientPath M d m) := by
  have : TopologicalSpace.PseudoMetrizableSpace MonotoneCadlagHalfLine :=
    MonotoneCadlagHalfLine.isInducing_toSkorokhod.pseudoMetrizableSpace
  obtain ⟨_, hV⟩ := (𝓤 (Fin m → ℝ)).exists_antitone_basis
  have : (𝓤 C(ℝ≥0, Fin m → ℝ)).IsCountablyGenerated :=
    ((CompactExhaustion.choice ℝ≥0).hasAntitoneBasis_compactConvergenceUniformity
      hV).isCountablyGenerated
  have : TopologicalSpace.PseudoMetrizableSpace C(ℝ≥0, Fin m → ℝ) :=
    UniformSpace.pseudoMetrizableSpace
  have : TopologicalSpace.PseudoMetrizableSpace (PdmpAmbientPath M d m) :=
    isInducing_toTuple.pseudoMetrizableSpace
  exact TopologicalSpace.PseudoMetrizableSpace.toMetrizableSpace

/-- Canonical embedding of a `PdmpTrajectory sys` into `PdmpAmbientPath M d m`. -/
def ofTraj {M d m : ℕ} {sys : PdmpSystem M d m} (ω : PdmpTrajectory sys) :
    PdmpAmbientPath M d m :=
  ⟨ω.flux, ω.conc, ω.slow⟩

@[simp]
theorem ofTraj_flux {M d m : ℕ} {sys : PdmpSystem M d m} (ω : PdmpTrajectory sys) :
    (ofTraj ω).flux = ω.flux := by rfl

@[simp]
theorem ofTraj_conc {M d m : ℕ} {sys : PdmpSystem M d m} (ω : PdmpTrajectory sys) :
    (ofTraj ω).conc = ω.conc := by rfl

@[simp]
theorem ofTraj_slow {M d m : ℕ} {sys : PdmpSystem M d m} (ω : PdmpTrajectory sys) :
    (ofTraj ω).slow = ω.slow := by rfl

@[simp]
theorem toTuple_ofTraj {M d m : ℕ} {sys : PdmpSystem M d m} (ω : PdmpTrajectory sys) :
    (ofTraj ω).toTuple = ω.embed := by rfl

theorem ofTraj_injective {M d m : ℕ} {sys : PdmpSystem M d m} :
    Function.Injective (ofTraj (sys := sys)) := fun ω₁ ω₂ h ↦
  PdmpTrajectory.embed_injective (by simpa only [← toTuple_ofTraj] using congrArg toTuple h)

theorem continuous_ofTraj {M d m : ℕ} {sys : PdmpSystem M d m} :
    Continuous (ofTraj (sys := sys)) := by
  rw [isInducing_toTuple.continuous_iff]
  change Continuous fun ω : PdmpTrajectory sys ↦ (ofTraj ω).toTuple
  simpa only [toTuple_ofTraj] using PdmpTrajectory.isInducing_embed.continuous

theorem isInducing_ofTraj {M d m : ℕ} {sys : PdmpSystem M d m} :
    Topology.IsInducing (ofTraj (sys := sys)) := by
  refine Topology.IsInducing.of_comp continuous_ofTraj isInducing_toTuple.continuous ?_
  simpa only [Function.comp_def, toTuple_ofTraj] using PdmpTrajectory.isInducing_embed

theorem isClosed_range_ofTraj {M d m : ℕ} (sys : PdmpSystem M d m) :
    IsClosed (Set.range (ofTraj (sys := sys))) := by
  have heq : Set.range (ofTraj (sys := sys)) =
      toTuple ⁻¹' Set.range (PdmpTrajectory.embed (sys := sys)) := by
    ext p
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨ω, rfl⟩; exact ⟨ω, rfl⟩
    · rintro ⟨ω, hω⟩; exact ⟨ω, toTuple_injective hω⟩
  rw [heq]
  exact (isClosed_range_pdmpTrajectory_embed sys).preimage isInducing_toTuple.continuous

end PdmpAmbientPath

/-- Ambient rate functional extending `pdmpRate sys` from `PdmpTrajectory sys` to
`PdmpAmbientPath M d m`, taking value `⊤` outside the limiting trajectory space $\Upsilon$. -/
def pdmpAmbientRate {M d m : ℕ} (sys : PdmpSystem M d m)
    (p : PdmpAmbientPath M d m) : ℝ≥0∞ := by
  classical
  exact if h : ∃ ω : PdmpTrajectory sys, PdmpAmbientPath.ofTraj ω = p then
    pdmpRate sys h.choose
  else ⊤

/-- Evaluation of `pdmpAmbientRate sys` on `PdmpAmbientPath.ofTraj ω`. -/
@[simp]
theorem pdmpAmbientRate_ofTraj {M d m : ℕ} (sys : PdmpSystem M d m) (ω : PdmpTrajectory sys) :
    pdmpAmbientRate sys (PdmpAmbientPath.ofTraj ω) = pdmpRate sys ω := by
  classical
  have hex : ∃ ω' : PdmpTrajectory sys, PdmpAmbientPath.ofTraj ω' = PdmpAmbientPath.ofTraj ω :=
    ⟨ω, rfl⟩
  rw [pdmpAmbientRate, dite_eq_left hex, PdmpAmbientPath.ofTraj_injective hex.choose_spec]

/-- Outside `Set.range (PdmpAmbientPath.ofTraj (sys := sys))`, `pdmpAmbientRate sys` equals `⊤`. -/
theorem pdmpAmbientRate_of_not_mem {M d m : ℕ} (sys : PdmpSystem M d m)
    {p : PdmpAmbientPath M d m} (hp : p ∉ Set.range (PdmpAmbientPath.ofTraj (sys := sys))) :
    pdmpAmbientRate sys p = ⊤ := by
  classical
  rw [pdmpAmbientRate, dite_eq_right (fun ⟨ω, hω⟩ ↦ hp ⟨ω, hω⟩)]

/-- Any point with finite `pdmpAmbientRate sys p < ⊤` lies in the embedded limiting space
$\Upsilon$. -/
theorem mem_range_ofTraj_of_pdmpAmbientRate_lt_top {M d m : ℕ} (sys : PdmpSystem M d m)
    {p : PdmpAmbientPath M d m} (hp : pdmpAmbientRate sys p < ⊤) :
    p ∈ Set.range (PdmpAmbientPath.ofTraj (sys := sys)) := by
  by_contra hnot
  rw [pdmpAmbientRate_of_not_mem sys hnot] at hp
  exact lt_irrefl (⊤ : ℝ≥0∞) hp

/-- Path-space probability law of the $N$-scaled PDMP with $N$-dependent deterministic initial
conditions $(\hat{x}_0^N, \hat{u}_0^N)$ pushed forward into `PdmpAmbientPath M d m`. -/
def pdmpAmbientLaw {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConcSeq : ℕ → Fin d → ℝ) (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (initSlowSeq : ℕ → Fin m → ℝ) (N : ℕ) : Measure (PdmpAmbientPath M d m) :=
  (pdmpLaw (sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)) N).map
    PdmpAmbientPath.ofTraj

/-- Definitional expansion of `pdmpAmbientLaw`. -/
theorem pdmpAmbientLaw_def {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConcSeq : ℕ → Fin d → ℝ) (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (initSlowSeq : ℕ → Fin m → ℝ) (N : ℕ) :
    pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N =
      (pdmpLaw (sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)) N).map
        PdmpAmbientPath.ofTraj := by
  let _ := sys.rateBound
  rw [pdmpAmbientLaw]

/-- **Goodness of `pdmpAmbientRate sys`** on `PdmpAmbientPath M d m`: `pdmpAmbientRate sys` is
lower semicontinuous with compact sublevel sets. -/
theorem isGoodRateFunction_pdmpAmbientRate {M d m : ℕ} (sys : PdmpSystem M d m) :
    TauCeti.Probability.IsGoodRateFunction (pdmpAmbientRate sys) := by
  have hcomp : ∀ α : ℝ≥0∞, α ≠ ⊤ →
      IsCompact { p : PdmpAmbientPath M d m | pdmpAmbientRate sys p ≤ α } := by
    intro α hα
    have heq : { p : PdmpAmbientPath M d m | pdmpAmbientRate sys p ≤ α } =
        PdmpAmbientPath.ofTraj '' { ω : PdmpTrajectory sys | pdmpRate sys ω ≤ α } := by
      ext p
      constructor
      · intro hp
        have hlt : pdmpAmbientRate sys p < ⊤ := hp.trans_lt (lt_top_iff_ne_top.mpr hα)
        obtain ⟨ω, rfl⟩ := mem_range_ofTraj_of_pdmpAmbientRate_lt_top sys hlt
        exact ⟨ω, by simpa using hp, rfl⟩
      · rintro ⟨ω, hω, rfl⟩
        simpa using hω
    rw [heq]
    exact ((isGoodRateFunction_pdmpRate sys).isCompact_sublevel α hα).image
      PdmpAmbientPath.continuous_ofTraj
  refine ⟨lowerSemicontinuous_iff_isClosed_preimage.mpr fun α ↦ ?_, hcomp⟩
  rcases eq_or_ne α ⊤ with rfl | hα
  · simp
  · exact (hcomp α hα).isClosed

end AmbientSetup

/-! ### 2. Cross-System Stability and Closedness Under Converging Initial Conditions -/

section CrossStability

/-- Cross-system sup-norm concentration bound for trajectories sharing stoichiometry. -/
theorem pdmpTrajectory_conc_sup_bound_cross {M d m : ℕ} {sys₁ sys₂ : PdmpSystem M d m}
    (hstoich : sys₁.stoich = sys₂.stoich)
    (ω₁ : PdmpTrajectory sys₁) (ω₂ : PdmpTrajectory sys₂)
    {T δ : ℝ} (hδ : 0 ≤ δ)
    (hflux : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T → |ω₁.flux α s - ω₂.flux α s| ≤ δ)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ T) :
    ‖ω₁.conc s - ω₂.conc s‖ ≤ ‖sys₁.initConc - sys₂.initConc‖ + stoichNormConst sys₁ * δ := by
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg (stoichNormConst_nonneg sys₁) hδ))]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, ω₁.conc_eq s i, ω₂.conc_eq s i, ← hstoich]
  have hdiff : (sys₁.initConc i + ∑ α : Fin M, ω₁.flux α s * sys₁.stoich α i) -
      (sys₂.initConc i + ∑ α : Fin M, ω₂.flux α s * sys₁.stoich α i) =
      (sys₁.initConc i - sys₂.initConc i) +
        ∑ α : Fin M, (ω₁.flux α s - ω₂.flux α s) * sys₁.stoich α i := by
    calc (sys₁.initConc i + ∑ α : Fin M, ω₁.flux α s * sys₁.stoich α i) -
          (sys₂.initConc i + ∑ α : Fin M, ω₂.flux α s * sys₁.stoich α i)
        = (sys₁.initConc i - sys₂.initConc i) +
            (∑ α : Fin M, ω₁.flux α s * sys₁.stoich α i -
              ∑ α : Fin M, ω₂.flux α s * sys₁.stoich α i) := by ring
      _ = (sys₁.initConc i - sys₂.initConc i) +
            ∑ α : Fin M, (ω₁.flux α s - ω₂.flux α s) * sys₁.stoich α i := by
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun α _ ↦ (sub_mul _ _ _).symm
  rw [hdiff]
  have hinit : |sys₁.initConc i - sys₂.initConc i| ≤ ‖sys₁.initConc - sys₂.initConc‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys₁.initConc - sys₂.initConc) i
  have hsum : |∑ α : Fin M, (ω₁.flux α s - ω₂.flux α s) * sys₁.stoich α i| ≤
      stoichNormConst sys₁ * δ := by
    calc |∑ α : Fin M, (ω₁.flux α s - ω₂.flux α s) * sys₁.stoich α i|
        ≤ ∑ α : Fin M, |(ω₁.flux α s - ω₂.flux α s) * sys₁.stoich α i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α : Fin M, |ω₁.flux α s - ω₂.flux α s| * |sys₁.stoich α i| :=
          Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ α : Fin M, δ * ‖sys₁.stoich α‖ := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have h2 : |sys₁.stoich α i| ≤ ‖sys₁.stoich α‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys₁.stoich α) i
          exact mul_le_mul (hflux α s hs) h2 (abs_nonneg _) hδ
      _ = stoichNormConst sys₁ * δ := by
          rw [stoichNormConst_def, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact (abs_add_le _ _).trans (add_le_add hinit hsum)

private lemma hasDerivWithinAt_pi_of_coord_cross {ι : Type*} [Finite ι]
    {f : ℝ → ι → ℝ} {f' : ι → ℝ} {s : Set ℝ} {x : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun r ↦ f r i) (f' i) s x) :
    HasDerivWithinAt f f' s x := by
  have := Fintype.ofFinite ι
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hpi : HasFDerivWithinAt (fun r i ↦ f r i)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) s x :=
    hasFDerivWithinAt_pi.mpr fun i ↦ (h i).hasFDerivWithinAt
  convert hpi using 1
  ext y
  simp

/-- Cross-system Gronwall bound for slow trajectories sharing stoichiometry and drift. -/
theorem pdmpTrajectory_slow_gronwall_bound_cross {M d m : ℕ} {sys₁ sys₂ : PdmpSystem M d m}
    (hstoich : sys₁.stoich = sys₂.stoich) (hdrift : sys₁.drift = sys₂.drift)
    (ω₁ : PdmpTrajectory sys₁) (ω₂ : PdmpTrajectory sys₂)
    {T δ : ℝ} (hδ : 0 ≤ δ)
    (hflux : ∀ α (s : ℝ≥0), (s : ℝ) ≤ T → |ω₁.flux α s - ω₂.flux α s| ≤ δ)
    {s : ℝ≥0} (hs : (s : ℝ) ≤ T) :
    ‖ω₁.slow s - ω₂.slow s‖ ≤
      gronwallBound ‖sys₁.initSlow - sys₂.initSlow‖ sys₁.lipschitzConst
        (sys₁.lipschitzConst * (‖sys₁.initConc - sys₂.initConc‖ + stoichNormConst sys₁ * δ))
        (s : ℝ) := by
  let f : ℝ → Fin m → ℝ := fun r ↦ ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r)
  let f' : ℝ → Fin m → ℝ := fun r ↦
    sys₁.drift (ω₁.slow (Real.toNNReal r)) (ω₁.conc (Real.toNNReal r)) -
      sys₁.drift (ω₂.slow (Real.toNNReal r)) (ω₂.conc (Real.toNNReal r))
  have hf_cont : ContinuousOn f (Set.Icc 0 T) :=
    ((ω₁.slow.continuous.comp continuous_real_toNNReal).sub
      (ω₂.slow.continuous.comp continuous_real_toNNReal)).continuousOn
  have hf_deriv : ∀ r ∈ Set.Ico (0 : ℝ) T, HasDerivWithinAt f (f' r) (Set.Ici r) r := by
    intro r hr
    let rn : ℝ≥0 := ⟨r, hr.1⟩
    have hrn_coe : (rn : ℝ) = r := rfl
    have hrn_eq : Real.toNNReal r = rn := Real.toNNReal_of_nonneg hr.1
    refine hasDerivWithinAt_pi_of_coord_cross fun j ↦ ?_
    have h1 : HasDerivWithinAt (fun u : ℝ ↦ ω₁.slow (Real.toNNReal u) j)
        (sys₁.drift (ω₁.slow rn) (ω₁.conc rn) j) (Set.Ici r) r := by
      simpa only [hrn_coe] using pdmpTrajectory_hasDerivWithinAt_slow_coord sys₁ ω₁ rn j
    have h2 : HasDerivWithinAt (fun u : ℝ ↦ ω₂.slow (Real.toNNReal u) j)
        (sys₁.drift (ω₂.slow rn) (ω₂.conc rn) j) (Set.Ici r) r := by
      simpa only [hdrift, hrn_coe] using pdmpTrajectory_hasDerivWithinAt_slow_coord sys₂ ω₂ rn j
    have hsub : HasDerivWithinAt
        (fun u : ℝ ↦ ω₁.slow (Real.toNNReal u) j - ω₂.slow (Real.toNNReal u) j)
        (sys₁.drift (ω₁.slow rn) (ω₁.conc rn) j - sys₁.drift (ω₂.slow rn) (ω₂.conc rn) j)
        (Set.Ici r) r := h1.sub h2
    simpa [f, f', rn, hrn_eq] using hsub
  have hf0 : ‖f 0‖ ≤ ‖sys₁.initSlow - sys₂.initSlow‖ := by
    have h0 : f 0 = sys₁.initSlow - sys₂.initSlow := by
      ext j
      simp only [f, Pi.sub_apply, Real.toNNReal_zero]
      have h1 := ω₁.slow_eq 0 j; have h2 := ω₂.slow_eq 0 j
      simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h1 h2
      linarith
    rw [h0]
  have hbound : ∀ r ∈ Set.Ico (0 : ℝ) T,
      ‖f' r‖ ≤ sys₁.lipschitzConst * ‖f r‖ +
        sys₁.lipschitzConst * (‖sys₁.initConc - sys₂.initConc‖ + stoichNormConst sys₁ * δ) := by
    intro r hr
    let rn : ℝ≥0 := ⟨r, hr.1⟩
    have hrn_eq : Real.toNNReal r = rn := Real.toNNReal_of_nonneg hr.1
    have hconc := pdmpTrajectory_conc_sup_bound_cross hstoich ω₁ ω₂ hδ hflux (s := rn) hr.2.le
    rw [← hrn_eq] at hconc
    calc ‖f' r‖
        ≤ sys₁.lipschitzConst *
            (‖ω₁.slow (Real.toNNReal r) - ω₂.slow (Real.toNNReal r)‖ +
              ‖ω₁.conc (Real.toNNReal r) - ω₂.conc (Real.toNNReal r)‖) :=
          sys₁.drift_lipschitz _ _ _ _
      _ ≤ sys₁.lipschitzConst *
            (‖f r‖ + (‖sys₁.initConc - sys₂.initConc‖ + stoichNormConst sys₁ * δ)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hconc) sys₁.lipschitzConst_nonneg
      _ = sys₁.lipschitzConst * ‖f r‖ +
            sys₁.lipschitzConst * (‖sys₁.initConc - sys₂.initConc‖ + stoichNormConst sys₁ * δ) := by
          ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont hf_deriv hf0 hbound
    (s : ℝ) ⟨NNReal.coe_nonneg s, hs⟩
  simpa [f, Real.toNNReal_coe] using hgron

theorem gronwallBound_cross_le_exp {δ₀ C ε s T : ℝ} (hδ₀ : 0 ≤ δ₀) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hsT : s ≤ T) :
    gronwallBound δ₀ C (C * ε) s ≤ (δ₀ + ε) * Real.exp (C * T) := by
  by_cases hC0 : C = 0
  · subst hC0
    simp only [gronwallBound_ε0, zero_mul, Real.exp_zero, mul_one]
    linarith
  · have hC_pos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    rw [gronwallBound]; simp only [hC0, ↓reduceIte]
    have hexp_ge : 1 ≤ Real.exp (C * s) := Real.one_le_exp (mul_nonneg hC hs)
    have hmul_le : Real.exp (C * s) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsT hC)
    have hcalc : δ₀ * Real.exp (C * s) + C * ε / C * (Real.exp (C * s) - 1) =
        (δ₀ + ε) * Real.exp (C * s) - ε := by
      field_simp [hC_pos.ne']; ring
    rw [hcalc]
    have h1 : (δ₀ + ε) * Real.exp (C * s) ≤ (δ₀ + ε) * Real.exp (C * T) :=
      mul_le_mul_of_nonneg_left hmul_le (add_nonneg hδ₀ hε)
    linarith

/-- **Closedness under converging initial conditions**: if $N_k \to \infty$,
$\omega_k \in \Upsilon(\hat{x}_0^{N_k}, \hat{u}_0^{N_k})$, $(\hat{x}_0^N, \hat{u}_0^N) \to
(\hat{x}_0, \hat{u}_0)$, and `PdmpAmbientPath.ofTraj (ω k) → p` in `PdmpAmbientPath M d m`,
then $p$ lies in `Set.range (PdmpAmbientPath.ofTraj (sys := sys))`. -/
theorem isClosed_range_ofTraj_of_tendsto_init {M d m : ℕ}
    (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop)
    {ω : ∀ k : ℕ,
      PdmpTrajectory (sys.withInit (initConcSeq (N k)) (hConcNonneg (N k)) (initSlowSeq (N k)))}
    {p : PdmpAmbientPath M d m}
    (hp : Tendsto (fun k ↦ PdmpAmbientPath.ofTraj (ω k)) atTop (𝓝 p)) :
    p ∈ Set.range (PdmpAmbientPath.ofTraj (sys := sys)) := by
  rcases p with ⟨z, x, u⟩
  have hz_lim : ∀ α : Fin M,
      Tendsto (fun k ↦ ((ω k).flux α).toSkorokhod) atTop (𝓝 (z α).toSkorokhod) := by
    intro α
    have h1 := PdmpAmbientPath.continuous_flux.continuousAt.tendsto.comp hp
    have h2 := (continuous_apply α).continuousAt.tendsto.comp h1
    exact MonotoneCadlagHalfLine.isInducing_toSkorokhod.continuous.continuousAt.tendsto.comp h2
  have hx_lim : Tendsto (fun k ↦ (ω k).conc) atTop (𝓝 x) :=
    PdmpAmbientPath.continuous_conc.continuousAt.tendsto.comp hp
  have hu_lim : Tendsto (fun k ↦ (ω k).slow) atTop (𝓝 u) :=
    PdmpAmbientPath.continuous_slow.continuousAt.tendsto.comp hp
  let D : Set ℝ≥0 := { t : ℝ≥0 | ContinuousAt x t ∧ ∀ α : Fin M, ContinuousAt (z α) t }
  have hDc : Dᶜ.Countable := by
    have heq : Dᶜ = { t : ℝ≥0 | ¬ ContinuousAt x t } ∪
        ⋃ α : Fin M, { t : ℝ≥0 | ¬ ContinuousAt (z α) t } := by
      ext t; simp [D]; tauto
    rw [heq]
    exact (countable_not_continuousAt_of_isCadlag x.isCadlag).union
      (Set.countable_iUnion fun α ↦
        countable_not_continuousAt_of_isCadlag (z α).toSkorokhod.isCadlag)
  have hD_dense_right : ∀ t : ℝ≥0, ∃ seq : ℕ → ℝ≥0,
      (∀ k, seq k ∈ D ∧ t ≤ seq k) ∧ Tendsto seq atTop (𝓝 t) := by
    intro t
    have hmem : ∀ k : ℕ, (Set.Ioo t (t + 1 / ((k : ℝ≥0) + 1)) \ Dᶜ).Nonempty := by
      intro k
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hsub_real : Set.Ioo (t : ℝ) ((t : ℝ) + 1 / ((k : ℝ) + 1)) ⊆
          (fun r : ℝ≥0 ↦ (r : ℝ)) '' Dᶜ := by
        rintro r ⟨hr1, hr2⟩
        have hr0 : 0 ≤ r := (NNReal.coe_nonneg t).trans hr1.le
        refine ⟨Real.toNNReal r, hempty ⟨?_, ?_⟩, Real.coe_toNNReal r hr0⟩
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]; exact hr1
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0]; push_cast; exact hr2
      have hvol0 : volume (Set.Ioo (t : ℝ) ((t : ℝ) + 1 / ((k : ℝ) + 1))) = 0 :=
        measure_mono_null hsub_real ((hDc.image _).measure_zero volume)
      rw [Real.volume_Ioo] at hvol0
      simp only [add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hvol0
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    choose seq hseq using hmem
    refine ⟨seq, fun k ↦ ⟨by simpa using (hseq k).2, (hseq k).1.1.le⟩, ?_⟩
    rw [← NNReal.tendsto_coe]
    have hlim0 : Tendsto (fun k : ℕ ↦ (t : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 ((t : ℝ) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun k ↦ NNReal.coe_le_coe.mpr (hseq k).1.1.le) (fun k ↦ ?_)
    have hlt := NNReal.coe_lt_coe.mpr (hseq k).1.2
    push_cast at hlt; exact hlt.le
  have hconc_D : ∀ t ∈ D, ∀ i : Fin d,
      x t i = sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i := by
    intro t ht i
    have hx_t : Tendsto (fun k ↦ (ω k).conc t i) atTop (𝓝 (x t i)) :=
      (continuous_apply i).continuousAt.tendsto.comp
        (tendsto_apply_of_tendsto_skorokhod hx_lim ht.1)
    have hx0_k : Tendsto (fun k ↦ initConcSeq (N k) i) atTop (𝓝 (sys.initConc i)) :=
      (continuous_apply i).continuousAt.tendsto.comp (hConcLim.comp hN_top)
    have hflux_pi : Tendsto (fun k (α : Fin M) ↦ (ω k).flux α t) atTop (𝓝 fun α ↦ z α t) :=
      tendsto_pi_nhds.mpr fun α ↦ tendsto_apply_of_tendsto_skorokhod (hz_lim α) (ht.2 α)
    have hcont_lin : Continuous fun q : ℝ × (Fin M → ℝ) ↦
        q.1 + ∑ α : Fin M, q.2 α * sys.stoich α i := by fun_prop
    have hsum_t : Tendsto (fun k ↦ initConcSeq (N k) i +
        ∑ α : Fin M, (ω k).flux α t * sys.stoich α i) atTop
        (𝓝 (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i)) :=
      hcont_lin.continuousAt.tendsto.comp (hx0_k.prodMk_nhds hflux_pi)
    have heq_k : (fun k ↦ (ω k).conc t i) =
        (fun k ↦ initConcSeq (N k) i + ∑ α : Fin M, (ω k).flux α t * sys.stoich α i) :=
      funext fun k ↦ (ω k).conc_eq t i
    rw [heq_k] at hx_t
    exact tendsto_nhds_unique hx_t hsum_t
  have hconc : ∀ (t : ℝ≥0) (i : Fin d),
      x t i = sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i := by
    intro t i
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := hD_dense_right t
    have hnhds : Tendsto seq atTop (𝓝[Set.Ici t] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun k ↦ (hseq_mem k).2)
    have h1 : Tendsto (fun k ↦ x (seq k) i) atTop (𝓝 (x t i)) :=
      ((continuous_apply i).continuousAt.comp_continuousWithinAt
        (continuousWithinAt_Ioi_iff_Ici.mp (x.isRightContinuous t))).tendsto.comp hnhds
    have hz_pi : Tendsto (fun k (α : Fin M) ↦ z α (seq k)) atTop (𝓝 fun α ↦ z α t) :=
      tendsto_pi_nhds.mpr fun α ↦
        (continuousWithinAt_Ioi_iff_Ici.mp
          ((z α).toSkorokhod.isRightContinuous t)).tendsto.comp hnhds
    have hcont_lin : Continuous fun w : Fin M → ℝ ↦
        sys.initConc i + ∑ α : Fin M, w α * sys.stoich α i := by fun_prop
    have h2 : Tendsto (fun k ↦ sys.initConc i + ∑ α : Fin M, z α (seq k) * sys.stoich α i)
        atTop (𝓝 (sys.initConc i + ∑ α : Fin M, z α t * sys.stoich α i)) :=
      hcont_lin.continuousAt.tendsto.comp hz_pi
    have heq_k : (fun k ↦ x (seq k) i) =
        (fun k ↦ sys.initConc i + ∑ α : Fin M, z α (seq k) * sys.stoich α i) :=
      funext fun k ↦ hconc_D (seq k) (hseq_mem k).1 i
    rw [heq_k] at h1
    exact tendsto_nhds_unique h1 h2
  have hslow : ∀ (t : ℝ≥0) (j : Fin m),
      u t j = sys.initSlow j +
        ∫ s in (0 : ℝ)..(t : ℝ), sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j := by
    intro t j
    have heval_cont : ∀ r : ℝ≥0, Continuous fun f : C(ℝ≥0, Fin m → ℝ) ↦ f r := fun r ↦
      continuous_eval.comp (continuous_id.prodMk continuous_const)
    have hu_t : Tendsto (fun k ↦ (ω k).slow t j) atTop (𝓝 (u t j)) :=
      (continuous_apply j).continuousAt.tendsto.comp
        ((heval_cont t).continuousAt.tendsto.comp hu_lim)
    obtain ⟨seq, hseq_mem, _⟩ := hD_dense_right t
    let t' : ℝ≥0 := seq 0
    have htt' : t ≤ t' := (hseq_mem 0).2
    have hflux_bdd : ∀ α : Fin M, ∃ Bα : ℝ, 0 ≤ Bα ∧ ∀ k, (ω k).flux α t' ≤ Bα := by
      intro α
      have hconv := Metric.tendsto_nhds.mp
        (tendsto_apply_of_tendsto_skorokhod (hz_lim α) ((hseq_mem 0).1.2 α)) 1 zero_lt_one
      rw [Filter.eventually_atTop] at hconv
      obtain ⟨K₀, hK₀⟩ := hconv
      let F : Finset ℕ := Finset.range (K₀ + 1)
      let B0 : ℝ := F.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K₀)⟩ fun k ↦ (ω k).flux α t'
      refine ⟨max (max B0 (z α t' + 1)) 0, le_max_right _ _, fun k ↦ ?_⟩
      by_cases hk : k ≤ K₀
      · exact ((Finset.le_sup' (f := fun n ↦ (ω n).flux α t')
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)).trans
          (le_max_left _ _)
      · push Not at hk
        have hdist := hK₀ k hk.le
        rw [Real.dist_eq, abs_lt] at hdist
        change -1 < (ω k).flux α t' - z α t' ∧ (ω k).flux α t' - z α t' < 1 at hdist
        exact (by linarith : (ω k).flux α t' ≤ z α t' + 1).trans
          ((le_max_right _ _).trans (le_max_left _ _))
    choose Bα hBα_nn hBα_le using hflux_bdd
    have hinit_bdd : ∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ k, ‖initConcSeq (N k)‖ ≤ Bx := by
      have hconv := Metric.tendsto_nhds.mp (hConcLim.comp hN_top) 1 zero_lt_one
      rw [Filter.eventually_atTop] at hconv
      obtain ⟨K₀, hK₀⟩ := hconv
      let F : Finset ℕ := Finset.range (K₀ + 1)
      let B0 : ℝ := F.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K₀)⟩
        fun k ↦ ‖initConcSeq (N k)‖
      refine ⟨max (max B0 (‖sys.initConc‖ + 1)) 0, le_max_right _ _, fun k ↦ ?_⟩
      by_cases hk : k ≤ K₀
      · exact ((Finset.le_sup' (f := fun n ↦ ‖initConcSeq (N n)‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_max_left _ _)).trans
          (le_max_left _ _)
      · push Not at hk
        have hdist := hK₀ k hk.le
        dsimp only [Function.comp_apply] at hdist
        rw [dist_eq_norm] at hdist
        have htri : ‖initConcSeq (N k)‖ ≤ ‖sys.initConc‖ + ‖initConcSeq (N k) - sys.initConc‖ :=
          norm_le_insert' _ _
        exact (by linarith : ‖initConcSeq (N k)‖ ≤ ‖sys.initConc‖ + 1).trans
          ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨Bx, hBx_nn, hBx_le⟩ := hinit_bdd
    let Mx : ℝ := Bx + ∑ α : Fin M, Bα α * ∑ i : Fin d, |sys.stoich α i|
    have hMx_nn : 0 ≤ Mx := add_nonneg hBx_nn (Finset.sum_nonneg fun α _ ↦
      mul_nonneg (hBα_nn α) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hx_unif : ∀ k (s : ℝ≥0), s ≤ t → ‖(ω k).conc s‖ ≤ Mx := by
      intro k s hs
      rw [pi_norm_le_iff_of_nonneg hMx_nn]
      intro i
      rw [Real.norm_eq_abs, (ω k).conc_eq s i]
      have hflux_s : ∀ α, |(ω k).flux α s| ≤ Bα α := fun α ↦ by
        rw [abs_of_nonneg (((ω k).flux α).nonneg s)]
        exact (((ω k).flux α).monotone (hs.trans htt')).trans (hBα_le α k)
      have hinit_i : |initConcSeq (N k) i| ≤ Bx := by
        have h_pi := norm_le_pi_norm (initConcSeq (N k)) i
        rw [Real.norm_eq_abs] at h_pi
        exact h_pi.trans (hBx_le k)
      calc |initConcSeq (N k) i + ∑ α : Fin M, (ω k).flux α s * sys.stoich α i|
          ≤ |initConcSeq (N k) i| + ∑ α : Fin M, |(ω k).flux α s| * |sys.stoich α i| :=
            (abs_add_le _ _).trans (add_le_add le_rfl
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun α _ ↦ abs_mul _ _)))
        _ ≤ Bx + ∑ α : Fin M, Bα α * ∑ i' : Fin d, |sys.stoich α i'| :=
            add_le_add hinit_i (Finset.sum_le_sum fun α _ ↦ mul_le_mul (hflux_s α)
              (Finset.single_le_sum (fun i' _ ↦ abs_nonneg (sys.stoich α i')) (Finset.mem_univ i))
              (abs_nonneg _) (hBα_nn α))
    have hu_unif : ∃ Mu : ℝ, 0 ≤ Mu ∧ ∀ k (s : ℝ≥0), s ≤ t → ‖(ω k).slow s‖ ≤ Mu := by
      have hunif_pt : ∀ r ∈ Set.Icc (0 : ℝ≥0) t, ∃ K₀ : ℕ, ∃ δ > 0,
          ∀ k ≥ K₀, ∀ s ∈ Metric.ball r δ, dist ((ω k).slow s) (u r) < 1 / 2 := by
        intro r _
        have hcont_pair : ContinuousAt
            (fun q : C(ℝ≥0, Fin m → ℝ) × ℝ≥0 ↦ q.1 q.2) (u, r) :=
          continuous_eval.continuousAt
        have hW_nhds : { q : C(ℝ≥0, Fin m → ℝ) × ℝ≥0 | dist (q.1 q.2) (u r) < 1 / 2 } ∈
            𝓝 (u, r) :=
          Metric.tendsto_nhds.mp hcont_pair.tendsto (1 / 2) (by norm_num)
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
        obtain ⟨U, hU, V, hV, hUV⟩ := hW_nhds
        obtain ⟨δ, hδ, hV_ball⟩ := Metric.mem_nhds_iff.mp hV
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hu_lim.eventually hU)
        exact ⟨K₀, δ, hδ, fun k hk s hs ↦ hUV (Set.mk_mem_prod (hK₀ k hk) (hV_ball hs))⟩
      choose Nr δr hδr_pos hNr using hunif_pt
      obtain ⟨F_cov, hF_sub, hF_cov⟩ := IsCompact.elim_nhds_subcover isCompact_Icc
        (fun r ↦ Metric.ball r (if hr : r ∈ Set.Icc (0 : ℝ≥0) t then δr r hr else 1))
        (fun r hr ↦ by
          rw [dite_eq_left_of_eq_true (eq_true hr)]
          exact Metric.ball_mem_nhds r (hδr_pos r hr))
      let K₀ : ℕ := F_cov.sup fun r ↦ if hr : r ∈ Set.Icc (0 : ℝ≥0) t then Nr r hr else 0
      obtain ⟨Mu0, hMu0⟩ := IsCompact.bddAbove_image isCompact_Icc
        (continuous_norm.comp u.continuous).continuousOn
      let F : Finset ℕ := Finset.range (K₀ + 1)
      have hFn : ∀ k : ℕ, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ s ≤ t, ‖(ω k).slow s‖ ≤ Mk := fun k ↦ by
        obtain ⟨Mk0, hMk0⟩ := IsCompact.bddAbove_image isCompact_Icc
          (continuous_norm.comp (ω k).slow.continuous).continuousOn
        exact ⟨max Mk0 0, le_max_right _ _, fun s hs ↦
          (hMk0 ⟨s, ⟨zero_le (a := s), hs⟩, rfl⟩).trans (le_max_left _ _)⟩
      choose Mk hMk_nn hMk_le using hFn
      let Bfin : ℝ := F.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K₀)⟩ Mk
      refine ⟨max (max Bfin (max Mu0 0 + 1)) 0, le_max_right _ _, fun k s hs ↦ ?_⟩
      by_cases hk : k ≤ K₀
      · exact ((hMk_le k s hs).trans
          ((Finset.le_sup' (f := Mk) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
            (le_max_left _ _))).trans (le_max_left _ _)
      · push Not at hk
        have hs_mem := hF_cov ⟨zero_le (a := s), hs⟩
        rw [Set.mem_iUnion] at hs_mem; obtain ⟨r, hs_mem⟩ := hs_mem
        rw [Set.mem_iUnion] at hs_mem; obtain ⟨hr_cov, hs_ball⟩ := hs_mem
        have hr_Icc : r ∈ Set.Icc (0 : ℝ≥0) t := hF_sub r hr_cov
        rw [dite_eq_left_of_eq_true (eq_true hr_Icc)] at hs_ball
        have hk_ge : Nr r hr_Icc ≤ k := by
          have hleN : (if hx : r ∈ Set.Icc (0 : ℝ≥0) t then Nr r hx else 0) ≤ K₀ :=
            Finset.le_sup (f := fun y ↦ if hy : y ∈ Set.Icc (0 : ℝ≥0) t then Nr y hy else 0) hr_cov
          rw [dite_eq_left_of_eq_true (eq_true hr_Icc)] at hleN
          exact hleN.trans hk.le
        have hd1 := hNr r hr_Icc k hk_ge s hs_ball
        have hu_r : ‖u r‖ ≤ max Mu0 0 := (hMu0 ⟨r, hr_Icc, rfl⟩).trans (le_max_left _ _)
        have htri : ‖(ω k).slow s‖ ≤ ‖u r‖ + ‖(ω k).slow s - u r‖ :=
          norm_le_insert' ((ω k).slow s) (u r)
        rw [dist_eq_norm] at hd1
        exact (by linarith : ‖(ω k).slow s‖ ≤ max Mu0 0 + 1).trans
          ((le_max_right _ _).trans (le_max_left _ _))
    obtain ⟨Mu, hMu_nn, hu_unif⟩ := hu_unif
    have hint_lim : Tendsto
        (fun k ↦ ∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift ((ω k).slow (Real.toNNReal s)) ((ω k).conc (Real.toNNReal s)) j)
        atTop
        (𝓝 (∫ s in (0 : ℝ)..(t : ℝ),
          sys.drift (u (Real.toNNReal s)) (x (Real.toNNReal s)) j)) := by
      simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : ℝ ↦ sys.growthBound * (1 + Mu + Mx))
        (fun k ↦ (intervalIntegrable_drift_comp sys (ω k).conc
          (ω k).slow j 0 (t : ℝ)).1.aestronglyMeasurable)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun k ↦ ?_) ?_
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs_le : Real.toNNReal s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have hcomp := (norm_le_pi_norm
          (sys.drift ((ω k).slow (Real.toNNReal s)) ((ω k).conc (Real.toNNReal s))) j).trans
          (sys.drift_growth _ _)
        calc ‖sys.drift ((ω k).slow (Real.toNNReal s)) ((ω k).conc (Real.toNNReal s)) j‖
            ≤ sys.growthBound *
                (1 + ‖(ω k).slow (Real.toNNReal s)‖ + ‖(ω k).conc (Real.toNNReal s)‖) := hcomp
          _ ≤ sys.growthBound * (1 + Mu + Mx) :=
              mul_le_mul_of_nonneg_left
                (by linarith [hu_unif k _ hs_le, hx_unif k _ hs_le]) sys.growthBound_pos.le
      · have hnull :
            volume { s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | ¬ ContinuousAt x (Real.toNNReal s) } = 0 := by
          have hpre : { s ∈ Set.Ioc (0 : ℝ) (t : ℝ) | ¬ ContinuousAt x (Real.toNNReal s) } ⊆
              (fun r : ℝ≥0 ↦ (r : ℝ)) '' { r : ℝ≥0 | ¬ ContinuousAt x r } := by
            rintro s ⟨hs_ioc, hs_disc⟩
            exact ⟨Real.toNNReal s, hs_disc, Real.coe_toNNReal s hs_ioc.1.le⟩
          exact measure_mono_null hpre
            (((countable_not_continuousAt_of_isCadlag x.isCadlag).image _).measure_zero volume)
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_not hs_ioc
        have hs_cont : ContinuousAt x (Real.toNNReal s) := by
          by_contra hdisc; exact hs_not ⟨hs_ioc, hdisc⟩
        have hx_s := tendsto_apply_of_tendsto_skorokhod hx_lim hs_cont
        have hu_s := (heval_cont (Real.toNNReal s)).continuousAt.tendsto.comp hu_lim
        exact ((continuous_apply j).comp (continuous_drift_prod sys)).continuousAt.tendsto.comp
          (hu_s.prodMk_nhds hx_s)
    have hu0_k : Tendsto (fun k ↦ initSlowSeq (N k) j) atTop (𝓝 (sys.initSlow j)) :=
      (continuous_apply j).continuousAt.tendsto.comp (hSlowLim.comp hN_top)
    have heq_u : (fun k ↦ (ω k).slow t j) =
        (fun k ↦ initSlowSeq (N k) j +
          ∫ s in (0 : ℝ)..(t : ℝ),
            sys.drift ((ω k).slow (Real.toNNReal s)) ((ω k).conc (Real.toNNReal s)) j) :=
      funext fun k ↦ (ω k).slow_eq t j
    rw [heq_u] at hu_t
    exact tendsto_nhds_unique hu_t (hu0_k.add hint_lim)
  exact ⟨⟨z, x, u, hconc, hslow⟩, rfl⟩

end CrossStability

/-! ### 3. Unconditional Exponential Tightness on `PdmpAmbientPath` -/

section AmbientTightness

private def ambRatGrid (a b : ℕ) : ℝ≥0 :=
  (a : ℝ≥0) / ((b : ℝ≥0) + 1)

private lemma ambRatGrid_coe (a b : ℕ) :
    (ambRatGrid a b : ℝ) = (a : ℝ) / ((b : ℝ) + 1) := by
  simp [ambRatGrid]

private lemma ambRatGrid_le_nat (a b : ℕ) : ambRatGrid a b ≤ (a : ℝ≥0) := by
  simpa [ambRatGrid] using div_le_self (zero_le (a := (a : ℝ≥0)))
    (by exact_mod_cast Nat.succ_pos b : (1 : ℝ≥0) ≤ (b : ℝ≥0) + 1)

private lemma exists_subseq_tendsto_atTop_amb {N : ℕ → ℕ} (h : ¬ BddAbove (Set.range N)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (N ∘ φ) atTop atTop := by
  have hstep : ∀ k m : ℕ, ∃ i : ℕ, m < i ∧ k < N i := fun k m ↦ by
    let B : ℕ := max k ((Finset.range (m + 1)).sup N)
    have hnot : ¬ ∀ i : ℕ, N i ≤ B := fun hall ↦
      h ⟨B, by rintro _ ⟨i, rfl⟩; exact hall i⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    refine ⟨i, ?_, lt_of_le_of_lt (le_max_left _ _) hi⟩
    by_contra! him
    have hle : N i ≤ B := (Finset.le_sup (f := N)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le him))).trans (le_max_right _ _)
    omega
  choose next hnext_gt hnext_val using hstep
  let φ : ℕ → ℕ := Nat.rec 0 fun k prev ↦ next k prev
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ hnext_gt k (φ k)
  refine ⟨φ, hφ_mono, tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun n hn ↦ ?_⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h1 : k < N (φ (k + 1)) := hnext_val k (φ k)
  change b ≤ N (φ (k + 1))
  omega

private lemma exists_const_subseq_of_bddAbove_amb {N : ℕ → ℕ} (h : BddAbove (Set.range N)) :
    ∃ (Nstar : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ i, N (φ i) = Nstar := by
  obtain ⟨B, hB⟩ := h
  let f : ℕ → Fin (B + 1) := fun i ↦ ⟨N i, Nat.lt_succ_of_le (hB ⟨i, rfl⟩)⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  have hinf : {i : ℕ | N i = c.1}.Infinite :=
    (Set.infinite_coe_iff.mp hc).mono fun i hi ↦ congrArg Fin.val hi
  have hstep : ∀ m : ℕ, ∃ i : ℕ, m < i ∧ N i = c.1 := fun m ↦ by
    obtain ⟨i, hi_mem, hi_gt⟩ := hinf.exists_gt m
    exact ⟨i, hi_gt, hi_mem⟩
  obtain ⟨i₀, hi₀⟩ := hinf.nonempty
  choose next hnext_gt hnext_eq using hstep
  let φ : ℕ → ℕ := Nat.rec i₀ fun _ prev ↦ next prev
  refine ⟨c.1, φ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (φ k), fun i ↦ ?_⟩
  cases i with
  | zero => exact hi₀
  | succ k => exact hnext_eq (φ k)

private lemma exists_tendsto_of_unbounded_N_amb {M d m : ℕ} (sys : PdmpSystem M d m) {L : ℝ}
    (hL : 0 < L) (initConcSeq : ℕ → Fin d → ℝ) (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    (initSlowSeq : ℕ → Fin m → ℝ) (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {N : ℕ → ℕ} {ω : ℕ → PoissonOmega M}
    (hN : ∀ i, 1 ≤ N i)
    (hω : ∀ i, ω i ∈ goodEvent (sys.withInit (initConcSeq (N i)) (hConcNonneg (N i))
      (initSlowSeq (N i))) L (N i))
    (hunbdd : ¬ BddAbove (Set.range N)) :
    ∃ (pLim : PdmpAmbientPath M d m) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun i ↦ PdmpAmbientPath.ofTraj (pdmpSamplePath
        (sys.withInit (initConcSeq (N (φ i))) (hConcNonneg (N (φ i))) (initSlowSeq (N (φ i))))
        (N (φ i)) (ω (φ i)))) atTop (𝓝 pLim) := by
  obtain ⟨φ₀, hφ₀_mono, hN_top⟩ := exists_subseq_tendsto_atTop_amb hunbdd
  let N' : ℕ → ℕ := N ∘ φ₀
  let ω' : ℕ → PoissonOmega M := ω ∘ φ₀
  let sys' : ℕ → PdmpSystem M d m := fun i ↦
    sys.withInit (initConcSeq (N' i)) (hConcNonneg (N' i)) (initSlowSeq (N' i))
  let traj : ∀ i, PdmpTrajectory (sys' i) := fun i ↦ pdmpSamplePath (sys' i) (N' i) (ω' i)
  have hN' : ∀ i, 1 ≤ N' i := fun i ↦ hN (φ₀ i)
  have hω' : ∀ i, ω' i ∈ goodEvent (sys' i) L (N' i) := fun i ↦ hω (φ₀ i)
  let I : Fin M × ℕ × ℕ → Type := fun p ↦ Set.Icc (0 : ℝ) (fluxGrowthBound sys L p.2.1)
  have : ∀ p, CompactSpace (I p) := fun p ↦ isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → ∀ p : Fin M × ℕ × ℕ, I p := fun i p ↦
    ⟨(traj i).flux p.1 (ambRatGrid p.2.1 p.2.2),
      ((traj i).flux p.1).nonneg _, by
        have hle := goodEvent_flux_le (sys' i) (hN' i) (hω' i) p.2.1 p.1
          (ambRatGrid_le_nat p.2.1 p.2.2)
        simpa only [sys', fluxGrowthBound_withInit] using hle⟩
  obtain ⟨g_sub, -, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (∀ p : Fin M × ℕ × ℕ, I p))).isSeqCompact
      (fun _ ↦ Set.mem_univ _) (x := F)
  let g : Fin M → ℕ → ℕ → ℝ := fun α a b ↦ (g_sub (α, a, b)).1
  have hg_lim : ∀ (α : Fin M) (a b : ℕ),
      Tendsto (fun i ↦ (traj (ψ i)).flux α (ambRatGrid a b)) atTop (𝓝 (g α a b)) := fun α a b ↦ by
    have h1 := (tendsto_pi_nhds.mp hψ_lim) (α, a, b)
    exact continuous_subtype_val.continuousAt.tendsto.comp h1
  have hg_nonneg : ∀ α a b, 0 ≤ g α a b := fun α a b ↦ (g_sub (α, a, b)).2.1
  have hg_mono : ∀ (α : Fin M) {a₁ b₁ a₂ b₂ : ℕ}, ambRatGrid a₁ b₁ ≤ ambRatGrid a₂ b₂ →
      g α a₁ b₁ ≤ g α a₂ b₂ := fun α {a₁ b₁ a₂ b₂} hle ↦
    le_of_tendsto_of_tendsto (hg_lim α a₁ b₁) (hg_lim α a₂ b₂)
      (Eventually.of_forall fun i ↦ ((traj (ψ i)).flux α).monotone hle)
  have hg_zero : ∀ α : Fin M, g α 0 0 = 0 := fun α ↦ by
    have h0 : (fun i ↦ (traj (ψ i)).flux α (ambRatGrid 0 0)) = fun _ ↦ 0 := funext fun i ↦ by
      have : ambRatGrid 0 0 = 0 := by simp [ambRatGrid]
      rw [this, MonotoneCadlagHalfLine.map_zero]
    have hlim := hg_lim α 0 0
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hNψ_top : Tendsto (N' ∘ ψ) atTop atTop := hN_top.comp hψ_mono.tendsto_atTop
  have hg_osc : ∀ (T k : ℕ) (α : Fin M) {a₁ b₁ a₂ b₂ : ℕ},
      ambRatGrid a₁ b₁ ≤ ambRatGrid a₂ b₂ → ambRatGrid a₂ b₂ ≤ (T : ℝ≥0) →
      (ambRatGrid a₂ b₂ : ℝ) - (ambRatGrid a₁ b₁ : ℝ) ≤ modStep sys L k →
      g α a₂ b₂ - g α a₁ b₁ ≤ 1 / ((k : ℝ) + 1) :=
    fun T k α {a₁ b₁ a₂ b₂} h12 h2T hdiff ↦ by
    have hev : ∀ᶠ i in atTop, modThreshold sys L T k ≤ N' (ψ i) :=
      hNψ_top.eventually (eventually_ge_atTop (modThreshold sys L T k))
    refine le_of_tendsto ((hg_lim α a₂ b₂).sub (hg_lim α a₁ b₁)) (hev.mono fun i hi ↦ ?_)
    have hi' : modThreshold (sys' (ψ i)) L T k ≤ N' (ψ i) := by
      simpa only [sys', modThreshold_withInit] using hi
    have hdiff' : (ambRatGrid a₂ b₂ : ℝ) - (ambRatGrid a₁ b₁ : ℝ) ≤ modStep (sys' (ψ i)) L k := by
      simpa only [sys', modStep_withInit] using hdiff
    exact (goodEvent_flux_osc_lt (sys' (ψ i)) hL (hN' (ψ i)) (hω' (ψ i)) hi' α
      h12 h2T hdiff').le
  let z_fun : Fin M → ℝ≥0 → ℝ := fun α t ↦
    sInf {r : ℝ | ∃ (a b : ℕ), t ≤ ambRatGrid a b ∧ g α a b = r}
  have hset_ne : ∀ (α : Fin M) (t : ℝ≥0),
      {r : ℝ | ∃ (a b : ℕ), t ≤ ambRatGrid a b ∧ g α a b = r}.Nonempty := fun α t ↦
    ⟨g α (Nat.ceil (t : ℝ)) 0, Nat.ceil (t : ℝ), 0, by
      rw [← NNReal.coe_le_coe, ambRatGrid_coe]; simp [Nat.le_ceil], rfl⟩
  have hset_bdd : ∀ (α : Fin M) (t : ℝ≥0),
      BddBelow {r : ℝ | ∃ (a b : ℕ), t ≤ ambRatGrid a b ∧ g α a b = r} := fun α t ↦
    ⟨0, by rintro r ⟨a, b, _, rfl⟩; exact hg_nonneg α a b⟩
  have hz_le_grid : ∀ (α : Fin M) (t : ℝ≥0) (a b : ℕ), t ≤ ambRatGrid a b →
      z_fun α t ≤ g α a b := fun α t a b hle ↦
    csInf_le (hset_bdd α t) ⟨a, b, hle, rfl⟩
  have hgrid_le_z : ∀ (α : Fin M) (t : ℝ≥0) (a b : ℕ), ambRatGrid a b ≤ t →
      g α a b ≤ z_fun α t := fun α t a b hle ↦
    le_csInf (hset_ne α t) fun r ⟨a', b', ht', hr⟩ ↦ hr ▸ hg_mono α (hle.trans ht')
  have hz_at_grid : ∀ (α : Fin M) (a b : ℕ), z_fun α (ambRatGrid a b) = g α a b := fun α a b ↦
    le_antisymm (hz_le_grid α _ a b le_rfl) (hgrid_le_z α _ a b le_rfl)
  have hz_zero : ∀ α : Fin M, z_fun α 0 = 0 := fun α ↦ by
    have h0 : ambRatGrid 0 0 = 0 := by simp [ambRatGrid]
    rw [← h0, hz_at_grid, hg_zero]
  have hz_mono : ∀ α : Fin M, Monotone (z_fun α) := fun α s t hst ↦
    le_csInf (hset_ne α t) fun r ⟨a, b, ht, hr⟩ ↦ hr ▸ hz_le_grid α s a b (hst.trans ht)
  have hz_osc : ∀ (T k : ℕ) (α : Fin M) {s t : ℝ≥0}, s ≤ t → t ≤ (T : ℝ≥0) →
      (t : ℝ) - (s : ℝ) ≤ modStep sys L k / 2 →
      z_fun α t - z_fun α s ≤ 1 / ((k : ℝ) + 1) := fun T k α {s t} hst ht hdiff ↦ by
    have hδ : 0 < modStep sys L k := modStep_pos sys hL k
    obtain ⟨m₀, hm⟩ := exists_nat_one_div_lt (show 0 < modStep sys L k / 4 by positivity)
    let j₁ : ℕ := Nat.floor ((s : ℝ) * ((m₀ : ℝ) + 1))
    let j₂ : ℕ := Nat.floor ((t : ℝ) * ((m₀ : ℝ) + 1)) + 1
    have hm1_pos : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
    have hj₁_le : ambRatGrid j₁ m₀ ≤ s := by
      rw [← NNReal.coe_le_coe, ambRatGrid_coe, div_le_iff₀ hm1_pos]
      exact Nat.floor_le (by positivity)
    have ht_le_j₂ : t ≤ ambRatGrid j₂ m₀ := by
      rw [← NNReal.coe_le_coe, ambRatGrid_coe, le_div_iff₀ hm1_pos]
      dsimp only [j₂]; push_cast
      exact (Nat.lt_floor_add_one _).le
    have hs_sub : (s : ℝ) - (ambRatGrid j₁ m₀ : ℝ) ≤ 1 / ((m₀ : ℝ) + 1) := by
      rw [ambRatGrid_coe]
      have h1 := (Nat.lt_floor_add_one ((s : ℝ) * ((m₀ : ℝ) + 1))).le
      have h2 : (s : ℝ) ≤ ((j₁ : ℝ) + 1) / ((m₀ : ℝ) + 1) := (le_div_iff₀ hm1_pos).mpr h1
      rw [add_div] at h2; linarith
    have ht_sub : (ambRatGrid j₂ m₀ : ℝ) - (t : ℝ) ≤ 1 / ((m₀ : ℝ) + 1) := by
      rw [ambRatGrid_coe]
      have h1 : (Nat.floor ((t : ℝ) * ((m₀ : ℝ) + 1)) : ℝ) ≤ (t : ℝ) * ((m₀ : ℝ) + 1) :=
        Nat.floor_le (by positivity)
      dsimp only [j₂]; push_cast
      rw [add_div]
      have h2 : (Nat.floor ((t : ℝ) * ((m₀ : ℝ) + 1)) : ℝ) / ((m₀ : ℝ) + 1) ≤ (t : ℝ) :=
        (div_le_iff₀ hm1_pos).mpr h1
      linarith
    have hj₂_le_T : ambRatGrid j₂ m₀ ≤ ((T + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ambRatGrid_coe, NNReal.coe_natCast, div_le_iff₀ hm1_pos]
      have h1 : (Nat.floor ((t : ℝ) * ((m₀ : ℝ) + 1)) : ℝ) ≤ (T : ℝ) * ((m₀ : ℝ) + 1) :=
        (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hm1_pos.le)
      dsimp only [j₂]; push_cast; linarith
    have hj_diff : (ambRatGrid j₂ m₀ : ℝ) - (ambRatGrid j₁ m₀ : ℝ) ≤ modStep sys L k := by linarith
    have hosc_g := hg_osc (T + 1) k α (hj₁_le.trans (hst.trans ht_le_j₂)) hj₂_le_T hj_diff
    linarith [hgrid_le_z α s j₁ m₀ hj₁_le, hz_le_grid α t j₂ m₀ ht_le_j₂]
  have hz_cont : ∀ α : Fin M, Continuous (z_fun α) := fun α ↦ by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let T : ℕ := Nat.ceil (t₀ : ℝ) + 1
    let δ : ℝ := min 1 (modStep sys L k / 2)
    have hδ : 0 < δ := lt_min zero_lt_one (half_pos (modStep_pos sys hL k))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    rw [NNReal.dist_eq] at ht
    have ht₀_le : t₀ ≤ (T : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; dsimp only [T]; push_cast
      linarith [Nat.le_ceil (t₀ : ℝ)]
    have ht_le : t ≤ (T : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; dsimp only [T]; push_cast
      linarith [Nat.le_ceil (t₀ : ℝ), (abs_lt.mp ht).2, min_le_left 1 (modStep sys L k / 2)]
    have hdiff_le : |(t : ℝ) - (t₀ : ℝ)| ≤ modStep sys L k / 2 :=
      ht.le.trans (min_le_right 1 (modStep sys L k / 2))
    rw [Real.dist_eq]
    rcases le_total t t₀ with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hz_mono α hle))]
      have hd : (t₀ : ℝ) - (t : ℝ) ≤ modStep sys L k / 2 := by
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))] at hdiff_le
      exact (hz_osc T k α hle ht₀_le hd).trans_lt hk
    · rw [abs_of_nonneg (sub_nonneg.mpr (hz_mono α hle))]
      have hd : (t : ℝ) - (t₀ : ℝ) ≤ modStep sys L k / 2 := by
        rwa [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))] at hdiff_le
      exact (hz_osc T k α hle ht_le hd).trans_lt hk
  let zLim : Fin M → MonotoneCadlagHalfLine := fun α ↦
    ⟨⟨z_fun α, (hz_cont α).isCadlag⟩, hz_zero α, hz_mono α⟩
  have hz_unif : ∀ (T : ℝ≥0) (α : Fin M), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ s ≤ T, |(traj (ψ i)).flux α s - zLim α s| < ε := by
    intro T α ε hε
    let T' : ℕ := Nat.ceil (T : ℝ)
    have hTT' : T ≤ (T' : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact Nat.le_ceil (T : ℝ)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
    obtain ⟨m₀, hm⟩ := exists_nat_one_div_lt (show 0 < modStep sys L k / 2 by
      exact half_pos (modStep_pos sys hL k))
    have hm1_pos : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
    let P : ℕ := T' * (m₀ + 1) + 1
    have hgrid_ev : ∀ᶠ i in atTop,
        modThreshold sys L (T' + 1) k ≤ N' (ψ i) ∧
        ∀ j : Fin (P + 1), |(traj (ψ i)).flux α (ambRatGrid j.1 m₀) - g α j.1 m₀| < ε / 4 := by
      refine (hNψ_top.eventually (eventually_ge_atTop (modThreshold sys L (T' + 1) k))).and ?_
      rw [eventually_all]
      intro j
      have hlim := Metric.tendsto_nhds.mp (hg_lim α j.1 m₀) (ε / 4) (by positivity)
      exact hlim.mono fun i hi ↦ by simpa [Real.dist_eq] using hi
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp hgrid_ev
    refine ⟨I₀, fun i hi s hs ↦ ?_⟩
    obtain ⟨hNi, hgrid_i⟩ := hI₀ i hi
    have hsT' : s ≤ (T' : ℝ≥0) := hs.trans hTT'
    let j : ℕ := Nat.floor ((s : ℝ) * ((m₀ : ℝ) + 1))
    have hj_lt_P : j < P := by
      have h1 : (j : ℝ) ≤ (T' : ℝ) * ((m₀ : ℝ) + 1) :=
        (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT') hm1_pos.le)
      have h2 : j ≤ T' * (m₀ + 1) := by
        exact_mod_cast (by push_cast; exact h1 : (j : ℝ) ≤ (T' * (m₀ + 1) : ℕ))
      dsimp only [P]; omega
    have hj_le_s : ambRatGrid j m₀ ≤ s := by
      rw [← NNReal.coe_le_coe, ambRatGrid_coe, div_le_iff₀ hm1_pos]
      exact Nat.floor_le (by positivity)
    have hs_le_j1 : s ≤ ambRatGrid (j + 1) m₀ := by
      rw [← NNReal.coe_le_coe, ambRatGrid_coe, le_div_iff₀ hm1_pos]
      push_cast; exact (Nat.lt_floor_add_one _).le
    have hj1_le_T'1 : ambRatGrid (j + 1) m₀ ≤ ((T' + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, ambRatGrid_coe, NNReal.coe_natCast, div_le_iff₀ hm1_pos]
      have h1 : (j : ℝ) ≤ (T' : ℝ) * ((m₀ : ℝ) + 1) :=
        (Nat.floor_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hsT') hm1_pos.le)
      push_cast; linarith
    have hstep_eq : (ambRatGrid (j + 1) m₀ : ℝ) - (ambRatGrid j m₀ : ℝ) = 1 / ((m₀ : ℝ) + 1) := by
      rw [ambRatGrid_coe, ambRatGrid_coe]; push_cast; ring
    have hosc1 : (traj (ψ i)).flux α s - (traj (ψ i)).flux α (ambRatGrid j m₀) < ε / 4 := by
      have h1 := ((traj (ψ i)).flux α).monotone hs_le_j1
      have hNi' : modThreshold (sys' (ψ i)) L (T' + 1) k ≤ N' (ψ i) := by
        simpa only [sys', modThreshold_withInit] using hNi
      have hstep' : (ambRatGrid (j + 1) m₀ : ℝ) - (ambRatGrid j m₀ : ℝ) ≤
          modStep (sys' (ψ i)) L k := by
        rw [modStep_withInit]
        linarith [modStep_pos sys hL k]
      have h2 := goodEvent_flux_osc_lt (sys' (ψ i)) hL (hN' (ψ i)) (hω' (ψ i)) hNi' α
        (hj_le_s.trans hs_le_j1) hj1_le_T'1 hstep'
      linarith
    have hosc2 : zLim α s - zLim α (ambRatGrid j m₀) < ε / 4 := by
      have h1 : z_fun α s ≤ z_fun α (ambRatGrid (j + 1) m₀) := hz_mono α hs_le_j1
      have h2 := hz_osc (T' + 1) k α (hj_le_s.trans hs_le_j1) hj1_le_T'1 (by linarith [hstep_eq])
      change z_fun α s - z_fun α (ambRatGrid j m₀) < ε / 4
      linarith
    have hnn1 : 0 ≤ (traj (ψ i)).flux α s - (traj (ψ i)).flux α (ambRatGrid j m₀) :=
      sub_nonneg.mpr (((traj (ψ i)).flux α).monotone hj_le_s)
    have hnn2 : 0 ≤ zLim α s - zLim α (ambRatGrid j m₀) :=
      sub_nonneg.mpr (hz_mono α hj_le_s)
    have hpt : |(traj (ψ i)).flux α (ambRatGrid j m₀) - zLim α (ambRatGrid j m₀)| < ε / 4 := by
      change |(traj (ψ i)).flux α (ambRatGrid j m₀) - z_fun α (ambRatGrid j m₀)| < ε / 4
      rw [hz_at_grid]
      exact hgrid_i ⟨j, Nat.lt_succ_of_lt hj_lt_P⟩
    have htri : |(traj (ψ i)).flux α s - zLim α s| ≤
        |(traj (ψ i)).flux α s - (traj (ψ i)).flux α (ambRatGrid j m₀)| +
        |(traj (ψ i)).flux α (ambRatGrid j m₀) - zLim α (ambRatGrid j m₀)| +
        |zLim α (ambRatGrid j m₀) - zLim α s| := by
      linarith [abs_sub_le ((traj (ψ i)).flux α s) ((traj (ψ i)).flux α (ambRatGrid j m₀))
          (zLim α s),
        abs_sub_le ((traj (ψ i)).flux α (ambRatGrid j m₀)) (zLim α (ambRatGrid j m₀)) (zLim α s)]
    rw [abs_of_nonneg hnn1, abs_sub_comm (zLim α (ambRatGrid j m₀)), abs_of_nonneg hnn2] at htri
    linarith
  let x_fun : ℝ≥0 → Fin d → ℝ := fun t j ↦
    sys.initConc j + ∑ α : Fin M, zLim α t * sys.stoich α j
  have hx_cont : Continuous x_fun := by
    refine continuous_pi fun j ↦ continuous_const.add ?_
    change Continuous fun t ↦ ∑ α ∈ (Finset.univ : Finset (Fin M)), z_fun α t * sys.stoich α j
    refine Finset.induction_on (Finset.univ : Finset (Fin M)) continuous_const fun α s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((hz_cont α).mul continuous_const).add ih
  let xLim : ProbabilityTheory.SkorokhodSpace (Fin d → ℝ) := ⟨x_fun, hx_cont.isCadlag⟩
  have hx0_lim : Tendsto (fun i ↦ initConcSeq (N' (ψ i))) atTop (𝓝 sys.initConc) :=
    hConcLim.comp hNψ_top
  have hu0_lim : Tendsto (fun i ↦ initSlowSeq (N' (ψ i))) atTop (𝓝 sys.initSlow) :=
    hSlowLim.comp hNψ_top
  have hx_unif : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ s ≤ T, ‖(traj (ψ i)).conc s - xLim s‖ < ε := by
    intro T ε hε
    let Cξ : ℝ := stoichNormConst sys + 1
    have hCξ : 0 < Cξ := by linarith [stoichNormConst_nonneg sys]
    let η : ℝ := ε / (2 * Cξ)
    have hη : 0 < η := div_pos hε (by positivity)
    have hev_init : ∀ᶠ i in atTop, ‖initConcSeq (N' (ψ i)) - sys.initConc‖ < ε / 2 :=
      (Metric.tendsto_nhds.mp hx0_lim (ε / 2) (half_pos hε)).mono fun i hi ↦ by
        rwa [← dist_eq_norm]
    have hev_flux : ∀ᶠ i in atTop, ∀ α : Fin M, ∀ s ≤ T,
        |(traj (ψ i)).flux α s - zLim α s| < η := by
      rw [eventually_all]
      intro α
      obtain ⟨Iα, hIα⟩ := hz_unif T α η hη
      exact eventually_atTop.mpr ⟨Iα, hIα⟩
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (hev_init.and hev_flux)
    refine ⟨I₀, fun i hi s hs ↦ ?_⟩
    obtain ⟨hi_init, hi_flux⟩ := hI₀ i hi
    rw [pi_norm_lt_iff hε]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs, (traj (ψ i)).conc_eq s j]
    change |(initConcSeq (N' (ψ i)) j + ∑ α : Fin M, (traj (ψ i)).flux α s * sys.stoich α j) -
      (sys.initConc j + ∑ α : Fin M, zLim α s * sys.stoich α j)| < ε
    have hdiff : (initConcSeq (N' (ψ i)) j +
          ∑ α : Fin M, (traj (ψ i)).flux α s * sys.stoich α j) -
        (sys.initConc j + ∑ α : Fin M, zLim α s * sys.stoich α j) =
        (initConcSeq (N' (ψ i)) j - sys.initConc j) +
          ∑ α : Fin M, ((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j := by
      calc (initConcSeq (N' (ψ i)) j + ∑ α : Fin M, (traj (ψ i)).flux α s * sys.stoich α j) -
            (sys.initConc j + ∑ α : Fin M, zLim α s * sys.stoich α j)
          = (initConcSeq (N' (ψ i)) j - sys.initConc j) +
              (∑ α : Fin M, (traj (ψ i)).flux α s * sys.stoich α j -
                ∑ α : Fin M, zLim α s * sys.stoich α j) := by ring
        _ = (initConcSeq (N' (ψ i)) j - sys.initConc j) +
              ∑ α : Fin M, ((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j := by
            rw [← Finset.sum_sub_distrib]
            congr 1
            exact Finset.sum_congr rfl fun α _ ↦ (sub_mul _ _ _).symm
    rw [hdiff]
    have h1 : |initConcSeq (N' (ψ i)) j - sys.initConc j| < ε / 2 := by
      have hle : |initConcSeq (N' (ψ i)) j - sys.initConc j| ≤
          ‖initConcSeq (N' (ψ i)) - sys.initConc‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (initConcSeq (N' (ψ i)) - sys.initConc) j
      exact hle.trans_lt hi_init
    have h2 : |∑ α : Fin M, ((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j| < ε / 2 := by
      calc |∑ α : Fin M, ((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j|
          ≤ ∑ α : Fin M, |((traj (ψ i)).flux α s - zLim α s) * sys.stoich α j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ α : Fin M, |(traj (ψ i)).flux α s - zLim α s| * |sys.stoich α j| :=
            Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
        _ ≤ ∑ α : Fin M, η * ‖sys.stoich α‖ := by
            refine Finset.sum_le_sum fun α _ ↦ ?_
            have hle : |sys.stoich α j| ≤ ‖sys.stoich α‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (sys.stoich α) j
            exact mul_le_mul (hi_flux α s hs).le hle (abs_nonneg _) hη.le
        _ = stoichNormConst sys * η := by
            rw [stoichNormConst_def, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ < Cξ * η := mul_lt_mul_of_pos_right (by linarith) hη
        _ = ε / 2 := by dsimp only [η]; field_simp [hCξ.ne']
    exact ((abs_add_le _ _).trans_lt (add_lt_add h1 h2)).trans_eq (add_halves ε)
  have hu_cauchy : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i₁ ≥ I₀, ∀ i₂ ≥ I₀, ∀ s ≤ T,
        ‖(traj (ψ i₁)).slow s - (traj (ψ i₂)).slow s‖ < ε := by
    intro T ε hε
    let E : ℝ := Real.exp (sys.lipschitzConst * (T : ℝ))
    have hE : 0 < E := Real.exp_pos _
    let Cξ : ℝ := stoichNormConst sys + 1
    have hCξ : 0 < Cξ := by linarith [stoichNormConst_nonneg sys]
    let δ : ℝ := ε / (4 * E * Cξ)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hc_cauchy : CauchySeq fun i ↦ initConcSeq (N' (ψ i)) := hx0_lim.cauchySeq
    have hs_cauchy : CauchySeq fun i ↦ initSlowSeq (N' (ψ i)) := hu0_lim.cauchySeq
    obtain ⟨Ic, hIc⟩ := Metric.cauchySeq_iff.mp hc_cauchy (ε / (4 * E)) (by positivity)
    obtain ⟨Is, hIs⟩ := Metric.cauchySeq_iff.mp hs_cauchy (ε / (4 * E)) (by positivity)
    have hev : ∀ᶠ i in atTop, ∀ α : Fin M, ∀ s ≤ T,
        |(traj (ψ i)).flux α s - zLim α s| < δ / 2 := by
      rw [eventually_all]
      intro α
      obtain ⟨Iα, hIα⟩ := hz_unif T α (δ / 2) (half_pos hδ)
      exact eventually_atTop.mpr ⟨Iα, hIα⟩
    obtain ⟨If, hIf⟩ := eventually_atTop.mp hev
    refine ⟨max (max Ic Is) If, fun i₁ hi₁ i₂ hi₂ s hs ↦ ?_⟩
    have hi₁c : Ic ≤ i₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hi₁)
    have hi₂c : Ic ≤ i₂ := (le_max_left _ _).trans ((le_max_left _ _).trans hi₂)
    have hi₁s : Is ≤ i₁ := (le_max_right _ _).trans ((le_max_left _ _).trans hi₁)
    have hi₂s : Is ≤ i₂ := (le_max_right _ _).trans ((le_max_left _ _).trans hi₂)
    have hi₁f : If ≤ i₁ := (le_max_right _ _).trans hi₁
    have hi₂f : If ≤ i₂ := (le_max_right _ _).trans hi₂
    have hflux12 : ∀ α (r : ℝ≥0), (r : ℝ) ≤ (T : ℝ) →
        |(traj (ψ i₁)).flux α r - (traj (ψ i₂)).flux α r| ≤ δ := fun α r hr ↦ by
      have hr' : r ≤ T := NNReal.coe_le_coe.mp hr
      have h1 := hIf i₁ hi₁f α r hr'
      have h2 := hIf i₂ hi₂f α r hr'
      linarith [abs_sub_le ((traj (ψ i₁)).flux α r) (zLim α r) ((traj (ψ i₂)).flux α r),
        abs_sub_comm (zLim α r) ((traj (ψ i₂)).flux α r)]
    have hgr := pdmpTrajectory_slow_gronwall_bound_cross (sys₁ := sys' (ψ i₁)) (sys₂ := sys' (ψ i₂))
      rfl rfl (traj (ψ i₁)) (traj (ψ i₂)) hδ.le hflux12 (NNReal.coe_le_coe.mpr hs)
    have hstoich_eq : stoichNormConst (sys' (ψ i₁)) = stoichNormConst sys := by
      simp [stoichNormConst_def, sys']
    simp only [sys', PdmpSystem.withInit_initSlow, PdmpSystem.withInit_initConc,
      PdmpSystem.withInit_lipschitzConst] at hgr
    rw [hstoich_eq] at hgr
    have hinit_c : ‖initConcSeq (N' (ψ i₁)) - initConcSeq (N' (ψ i₂))‖ < ε / (4 * E) := by
      rw [← dist_eq_norm]; exact hIc i₁ hi₁c i₂ hi₂c
    have hinit_s : ‖initSlowSeq (N' (ψ i₁)) - initSlowSeq (N' (ψ i₂))‖ < ε / (4 * E) := by
      rw [← dist_eq_norm]; exact hIs i₁ hi₁s i₂ hi₂s
    have hle := gronwallBound_cross_le_exp
      (norm_nonneg (initSlowSeq (N' (ψ i₁)) - initSlowSeq (N' (ψ i₂))))
      sys.lipschitzConst_nonneg
      (add_nonneg (norm_nonneg (initConcSeq (N' (ψ i₁)) - initConcSeq (N' (ψ i₂))))
        (mul_nonneg (stoichNormConst_nonneg sys) hδ.le))
      (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hs)
    have hstoich_lt : stoichNormConst sys * δ < ε / (4 * E) := by
      calc stoichNormConst sys * δ < Cξ * δ := mul_lt_mul_of_pos_right (by linarith) hδ
        _ = ε / (4 * E) := by dsimp only [δ]; field_simp [hE.ne', hCξ.ne']
    have hsum_lt : ‖initSlowSeq (N' (ψ i₁)) - initSlowSeq (N' (ψ i₂))‖ +
        (‖initConcSeq (N' (ψ i₁)) - initConcSeq (N' (ψ i₂))‖ + stoichNormConst sys * δ) <
        ε / E := by
      have h34 : 3 * (ε / (4 * E)) < ε / E := by
        have hpos : 0 < ε / (4 * E) := by positivity
        linarith [show ε / E = 4 * (ε / (4 * E)) by ring]
      linarith
    have hmul_lt : (‖initSlowSeq (N' (ψ i₁)) - initSlowSeq (N' (ψ i₂))‖ +
        (‖initConcSeq (N' (ψ i₁)) - initConcSeq (N' (ψ i₂))‖ + stoichNormConst sys * δ)) * E <
        ε := by
      calc _ < (ε / E) * E := mul_lt_mul_of_pos_right hsum_lt hE
        _ = ε := div_mul_cancel₀ ε hE.ne'
    exact hgr.trans_lt (hle.trans_lt hmul_lt)
  have hu_pt_lim : ∀ s : ℝ≥0, ∃ v : Fin m → ℝ,
      Tendsto (fun i ↦ (traj (ψ i)).slow s) atTop (𝓝 v) := fun s ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨I₀, hI₀⟩ := hu_cauchy s ε hε
    exact ⟨I₀, fun i₁ hi₁ i₂ hi₂ ↦ by rw [dist_eq_norm]; exact hI₀ i₁ hi₁ i₂ hi₂ s le_rfl⟩
  choose u_fun hu_lim using hu_pt_lim
  have hu_unif : ∀ (T : ℝ≥0), ∀ ε > 0,
      ∃ I₀ : ℕ, ∀ i ≥ I₀, ∀ s ≤ T, ‖(traj (ψ i)).slow s - u_fun s‖ < ε := by
    intro T ε hε
    obtain ⟨I₀, hI₀⟩ := hu_cauchy T (ε / 2) (half_pos hε)
    refine ⟨I₀, fun i hi s hs ↦ ?_⟩
    have hle : ‖(traj (ψ i)).slow s - u_fun s‖ ≤ ε / 2 := by
      have htend : Tendsto (fun j ↦ ‖(traj (ψ i)).slow s - (traj (ψ j)).slow s‖) atTop
          (𝓝 ‖(traj (ψ i)).slow s - u_fun s‖) :=
        (tendsto_const_nhds.sub (hu_lim s)).norm
      exact le_of_tendsto htend (eventually_atTop.mpr ⟨I₀, fun j hj ↦ (hI₀ i hi j hj s hs).le⟩)
    linarith
  have hu_cont : Continuous u_fun := by
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    obtain ⟨I₀, hI₀⟩ := hu_unif (t₀ + 1) (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp (traj (ψ I₀)).slow.continuous t₀ (ε / 3)
      (by positivity)
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
    have ht1 : t ≤ t₀ + 1 := NNReal.coe_le_coe.mp (by
      rw [NNReal.dist_eq] at ht; rw [NNReal.coe_add, NNReal.coe_one]
      linarith [(abs_lt.mp (ht.trans_le (min_le_right δ 1))).2])
    have ht01 : t₀ ≤ t₀ + 1 := le_add_right le_rfl
    have h1 : dist (u_fun t) ((traj (ψ I₀)).slow t) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]; exact hI₀ I₀ le_rfl t ht1
    have h2 : dist ((traj (ψ I₀)).slow t) ((traj (ψ I₀)).slow t₀) < ε / 3 :=
      hball t (ht.trans_le (min_le_left δ 1))
    have h3 : dist ((traj (ψ I₀)).slow t₀) (u_fun t₀) < ε / 3 := by
      rw [dist_eq_norm]; exact hI₀ I₀ le_rfl t₀ ht01
    linarith [dist_triangle (u_fun t) ((traj (ψ I₀)).slow t) (u_fun t₀),
      dist_triangle ((traj (ψ I₀)).slow t) ((traj (ψ I₀)).slow t₀) (u_fun t₀)]
  let uLim : C(ℝ≥0, Fin m → ℝ) := ⟨u_fun, hu_cont⟩
  refine ⟨⟨zLim, xLim, uLim⟩, φ₀ ∘ ψ, hφ₀_mono.comp hψ_mono, ?_⟩
  rw [PdmpAmbientPath.isInducing_toTuple.tendsto_nhds_iff]
  change Tendsto (fun i ↦ ((traj (ψ i)).flux, (traj (ψ i)).conc, (traj (ψ i)).slow))
    atTop (𝓝 (zLim, xLim, uLim))
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun α ↦ ?_) (Tendsto.prodMk_nhds ?_ ?_)
  · rw [MonotoneCadlagHalfLine.isInducing_toSkorokhod.tendsto_nhds_iff]
    refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
    obtain ⟨I₀, hI₀⟩ := hz_unif T α ε hε
    exact eventually_atTop.mpr ⟨I₀, fun i hi t ht ↦ hI₀ i hi t ht⟩
  · refine ProbabilityTheory.SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
    obtain ⟨I₀, hI₀⟩ := hx_unif T ε hε
    exact eventually_atTop.mpr ⟨I₀, fun i hi t ht ↦ by rw [dist_eq_norm]; exact hI₀ i hi t ht⟩
  · rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K_cpt hK_cpt; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    rcases K_cpt.eq_empty_or_nonempty with rfl | _
    · simp
    · obtain ⟨T, hT⟩ := hK_cpt.bddAbove
      obtain ⟨I₀, hI₀⟩ := hu_unif T ε hε
      exact eventually_atTop.mpr ⟨I₀, fun i hi t ht ↦ by
        rw [dist_comm, dist_eq_norm]; exact hI₀ i hi t (hT ht)⟩

lemma isCompact_closure_goodAmbientSet {M d m : ℕ} (sys : PdmpSystem M d m)
    (initConcSeq : ℕ → Fin d → ℝ) (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    (initSlowSeq : ℕ → Fin m → ℝ) (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {L : ℝ} (hL : 0 < L) :
    IsCompact (closure (⋃ (N : ℕ) (_ : 1 ≤ N),
      (fun ω ↦ PdmpAmbientPath.ofTraj (pdmpSamplePath
        (sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)) N ω)) ''
        goodEvent (sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)) L N)) := by
  let _ : MetricSpace (PdmpAmbientPath M d m) :=
    TopologicalSpace.metrizableSpaceMetric (PdmpAmbientPath M d m)
  let sysSeq : ℕ → PdmpSystem M d m := fun N ↦
    sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)
  let S : Set (PdmpAmbientPath M d m) :=
    ⋃ (N : ℕ) (_ : 1 ≤ N),
      (fun ω ↦ PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω)) ''
        goodEvent (sysSeq N) L N
  rw [isCompact_iff_isSeqCompact]
  intro v hv
  have hex : ∀ i : ℕ, ∃ u ∈ S, dist (v i) u < 1 / ((i : ℝ) + 1) := fun i ↦
    Metric.mem_closure_iff.mp (hv i) (1 / ((i : ℝ) + 1)) (by positivity)
  choose u hu_mem hu_dist using hex
  have hdecomp : ∀ i : ℕ, ∃ (N : ℕ) (ω : PoissonOmega M),
      1 ≤ N ∧ ω ∈ goodEvent (sysSeq N) L N ∧
      PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω) = u i := fun i ↦ by
    obtain ⟨N, hN_mem⟩ := mem_iUnion.mp (hu_mem i)
    obtain ⟨hN1, ω, hω, heq⟩ := mem_iUnion.mp hN_mem
    exact ⟨N, ω, hN1, hω, heq⟩
  choose N ω hN hω hpath using hdecomp
  have hex_sub : ∃ (pLim : PdmpAmbientPath M d m) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 pLim) := by
    rcases em (BddAbove (Set.range N)) with hbdd | hunbdd
    · obtain ⟨Nstar, φ₀, hφ₀_mono, hN_eq⟩ := exists_const_subseq_of_bddAbove_amb hbdd
      have hNstar : 1 ≤ Nstar := hN_eq 0 ▸ hN (φ₀ 0)
      let Sstar : Set (PdmpTrajectory (sysSeq Nstar)) :=
        ⋃ (N' : ℕ) (_ : 1 ≤ N'), pdmpSamplePath (sysSeq Nstar) N' '' goodEvent (sysSeq Nstar) L N'
      let y : ℕ → PdmpTrajectory (sysSeq Nstar) := fun i ↦
        pdmpSamplePath (sysSeq Nstar) Nstar (ω (φ₀ i))
      have hy_mem : ∀ i, y i ∈ closure Sstar := fun i ↦ subset_closure
        (mem_iUnion.mpr ⟨Nstar, mem_iUnion.mpr ⟨hNstar, ⟨ω (φ₀ i),
          by simpa only [hN_eq i] using hω (φ₀ i), rfl⟩⟩⟩)
      obtain ⟨ωLim, _, ψ, hψ_mono, hψ_lim⟩ :=
        (isCompact_closure_goodTrajectorySet (sysSeq Nstar) hL).isSeqCompact hy_mem
      refine ⟨PdmpAmbientPath.ofTraj ωLim, φ₀ ∘ ψ, hφ₀_mono.comp hψ_mono, ?_⟩
      refine (PdmpAmbientPath.continuous_ofTraj.continuousAt.tendsto.comp hψ_lim).congr fun i ↦ ?_
      change PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq Nstar) Nstar (ω (φ₀ (ψ i)))) =
        u (φ₀ (ψ i))
      have hNi : N (φ₀ (ψ i)) = Nstar := hN_eq (ψ i)
      rw [← hpath (φ₀ (ψ i)), hNi]
    · obtain ⟨pLim, φ, hφ, hlim⟩ := exists_tendsto_of_unbounded_N_amb sys hL initConcSeq
        hConcNonneg hConcLim initSlowSeq hSlowLim hN hω hunbdd
      exact ⟨pLim, φ, hφ, hlim.congr fun i ↦ hpath (φ i)⟩
  obtain ⟨pLim, φ, hφ, hu_lim⟩ := hex_sub
  have hv_lim : Tendsto (v ∘ φ) atTop (𝓝 pLim) := by
    rw [Metric.tendsto_nhds] at hu_lim ⊢
    intro ε hε
    have h1 : ∀ᶠ i in atTop, dist (u (φ i)) pLim < ε / 2 := hu_lim (ε / 2) (half_pos hε)
    obtain ⟨I₁, hI₁⟩ := exists_nat_one_div_lt (half_pos hε)
    have h2 : ∀ᶠ i in atTop, dist (v (φ i)) (u (φ i)) < ε / 2 := by
      refine eventually_atTop.mpr ⟨I₁, fun i hi ↦ ?_⟩
      have hφi : I₁ ≤ φ i := hi.trans (hφ.id_le i)
      have hdiv : 1 / ((φ i : ℝ) + 1) ≤ 1 / ((I₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hφi 1)
      exact (hu_dist (φ i)).trans_le (hdiv.trans hI₁.le)
    filter_upwards [h1, h2] with i h1i h2i
    exact (dist_triangle (v (φ i)) (u (φ i)) pLim).trans_lt (by linarith)
  exact ⟨pLim, isClosed_closure.mem_of_tendsto hv_lim (Eventually.of_forall fun i ↦ hv (φ i)),
    φ, hφ, hv_lim⟩

/-- **Unconditional exponential tightness for converging initial conditions** (`arXiv:2406.12493v1`,
Section 1 lines 335–342 & Section 4): whenever $\hat{x}_0^N \to \hat{x}_0$ and
$\hat{u}_0^N \to \hat{u}_0$, the laws `pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq` are
exponentially tight on `PdmpAmbientPath M d m` at inverse speed `invSpeedReal (N : ℝ)`. -/
theorem isExponentiallyTight_pdmpAmbientLaw {M d m : ℕ} (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow)) :
    IsExponentiallyTight atTop (fun N : ℕ ↦ invSpeedReal (N : ℝ))
      (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq) := by
  rw [isExponentiallyTight_def]
  intro B
  let L : ℝ := (B : ℝ) + 1
  have hL : 0 < L := by dsimp only [L]; linarith [B.coe_nonneg]
  let sysSeq : ℕ → PdmpSystem M d m := fun N ↦
    sys.withInit (initConcSeq N) (hConcNonneg N) (initSlowSeq N)
  let S : Set (PdmpAmbientPath M d m) :=
    ⋃ (N : ℕ) (_ : 1 ≤ N),
      (fun ω ↦ PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω)) ''
        goodEvent (sysSeq N) L N
  refine ⟨closure S, isCompact_closure_goodAmbientSet sys initConcSeq hConcNonneg hConcLim
    initSlowSeq hSlowLim hL, ?_⟩
  have htail : ∀ᶠ N : ℕ in atTop,
      ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N (closure S)ᶜ) ≤
        ((-L : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hpre : (fun ω ↦ PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω)) ⁻¹'
        (closure S)ᶜ ⊆ (goodEvent (sysSeq N) L N)ᶜ := by
      intro ω hω hgood
      exact hω (subset_closure (mem_iUnion.mpr ⟨N, mem_iUnion.mpr ⟨hN1, ⟨ω, hgood, rfl⟩⟩⟩))
    have hmeas_comp :
        Measurable fun ω ↦ PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω) :=
      PdmpAmbientPath.continuous_ofTraj.measurable.comp (measurable_pdmpSamplePath (sysSeq N) N)
    have hmap_eq : pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N =
        (poissonProductMeasure M).map
          (fun ω ↦ PdmpAmbientPath.ofTraj (pdmpSamplePath (sysSeq N) N ω)) := by
      rw [pdmpAmbientLaw_def, pdmpLaw_def,
        Measure.map_map PdmpAmbientPath.continuous_ofTraj.measurable
          (measurable_pdmpSamplePath (sysSeq N) N)]
      rfl
    have hmeas_le : pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N (closure S)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(N : ℝ) * L)) := by
      rw [hmap_eq, Measure.map_apply hmeas_comp isClosed_closure.isOpen_compl.measurableSet]
      exact (measure_mono hpre).trans
        (poissonProductMeasure_goodEvent_compl_le (sysSeq N) hL hN1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [invSpeedReal_mul_log_eq_of_pos hN_pos]
    have hlog := ENNReal.log_monotone hmeas_le
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (EReal.coe_nonneg.mpr (by positivity))).trans_eq ?_
    rw [← EReal.coe_mul]
    congr 1
    field_simp [hN_pos.ne']
  refine (limsup_le_of_le (by isBoundedDefault) htail).trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
  dsimp only [L]
  linarith

/-- **`Lemma Exponential Tightness` (with $N$-dependent converging initial conditions)**:
for any $L > 0$, there exists a compact set
$\mathcal{K}_L \subseteq \mathrm{PdmpAmbientPath}\;M\;d\;m$ such that
$\limsup_{N \to \infty} N^{-1} \log \mathbb{P}((z, x, u) \notin \mathcal{K}_L) \le -L$. -/
theorem lemma_exponential_tightness_of_tendsto_init {M d m : ℕ} (sys : PdmpSystem M d m)
    {initConcSeq : ℕ → Fin d → ℝ} (hConcNonneg : ∀ N i, 0 ≤ initConcSeq N i)
    (hConcLim : Tendsto initConcSeq atTop (𝓝 sys.initConc))
    {initSlowSeq : ℕ → Fin m → ℝ}
    (hSlowLim : Tendsto initSlowSeq atTop (𝓝 sys.initSlow))
    {L : ℝ} (hL : 0 < L) :
    ∃ K : Set (PdmpAmbientPath M d m), IsCompact K ∧
      limsup (fun N : ℕ ↦
        ((invSpeedReal (N : ℝ) : ℝ) : EReal) *
          ENNReal.log (pdmpAmbientLaw sys initConcSeq hConcNonneg initSlowSeq N Kᶜ)) atTop ≤
        ((-L : ℝ) : EReal) := by
  have htight := isExponentiallyTight_pdmpAmbientLaw sys hConcNonneg hConcLim hSlowLim
  rw [isExponentiallyTight_def] at htight
  obtain ⟨K, hK, hlim⟩ := htight ⟨L, hL.le⟩
  refine ⟨K, hK, hlim.le.trans_eq ?_⟩
  rw [← EReal.coe_neg]; rfl

end AmbientTightness

end Papers.arxiv_2406_12493
