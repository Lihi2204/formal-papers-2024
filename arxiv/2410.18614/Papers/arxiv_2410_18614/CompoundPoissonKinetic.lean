module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.LevyKineticProcess

import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.PartialSums
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Càdlàg Compound Poisson Process and Cube-Event Series Representation

Canonical construction of the compound Poisson process $H_t = S_{N_t}^\xi$ on the product space
$(\mathbb{R}_{\ge 0})^{\mathbb{N}} \times (\mathbb{R}^d)^{\mathbb{N}}$ of independent exponential
interarrival times and i.i.d. jumps, its càdlàg regularity and characteristic exponent, its exact
arrival-time integral formula on $[0, 1]$, and the simplex-to-cube symmetrized series representation
for $\mathbb{P}(Z_1^{(1)} \in Q_r(z))$ in Step 1 of Lemma 2.3 of
Haojie Hou and Xicheng Zhang, *"Heat kernel estimates for nonlocal kinetic operators"*
(`arXiv:2410.18614`), proved in Lean with standard Lean axioms.

## Main declarations

* **Probability space and path definitions**: `CompoundPoissonSpace`, `compoundPoissonLaw`,
  `isProbabilityMeasure_compoundPoissonLaw`, `poissonArrivalTime`, `poissonPartialJump`,
  `poissonCount`, `compoundPoissonPath`.
* **Càdlàg regularity, marginal law, and characteristic exponent**:
  `isCadlag_compoundPoissonPath`, `ae_tendsto_poissonArrivalTime_atTop`,
  `hasLaw_compoundPoissonPath`, `hasCharExponent_compoundPoissonPath`.
* **Arrival-time integral on $[0, 1]$ and cube-event series**:
  `integral_compoundPoissonPath_zero_one`,
  `integral_compoundPoissonPath_zero_one_of_poissonCount_eq`,
  `prob_kineticPath_compoundPoisson_mem_phaseCube`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.3 & Section 2: compound Poisson jump process $H_t = S_{N_t}^\xi$, arrival-time
    integral $\int_0^1 H_s\,\mathrm{d}s$, and Step 1 of Lemma 2.3.
-/

public section
noncomputable section
open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2410_18614
section CompoundPoissonDef
variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Canonical sample space $(\mathbb{R}_{\ge 0})^{\mathbb{N}} \times (\mathbb{R}^d)^{\mathbb{N}}$
carrying interarrival times $\tau_0, \tau_1, \dots$ and jump vectors $\xi_0, \xi_1, \dots$. -/
abbrev CompoundPoissonSpace (d : ℕ) :=
  (ℕ → ℝ≥0) × (ℕ → EuclideanSpace ℝ (Fin d))

/-- Canonical compound Poisson product law with exponential interarrival rate
$\lambda = \mu_{\mathrm{fin}}(\mathbb{R}^d)$ and normalized jump law
$\mu = \lambda^{-1} \mu_{\mathrm{fin}}$. -/
@[expose] def compoundPoissonLaw (μ_fin : Measure Ed) : Measure (CompoundPoissonSpace d) :=
  (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (μ_fin.real univ)).prod
    (Measure.infinitePi fun _ : ℕ ↦ (ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin)

theorem compoundPoissonLaw_def (μ_fin : Measure Ed) :
    compoundPoissonLaw μ_fin =
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (μ_fin.real univ)).prod
        (Measure.infinitePi fun _ : ℕ ↦ (ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin) := rfl

private lemma normalizedJumpMeasure_eq_cond (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) :
    (ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin = ProbabilityTheory.cond μ_fin univ := by
  have hne : μ_fin univ ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hμ
  rw [ProbabilityTheory.cond, Measure.restrict_univ, measureReal_def,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hne (measure_ne_top μ_fin univ)),
    ENNReal.ofReal_toReal (measure_ne_top μ_fin univ)]

private lemma isProbabilityMeasure_normalizedJumpMeasure (μ_fin : Measure Ed)
    [IsFiniteMeasure μ_fin] (hμ : 0 < μ_fin.real univ) :
    IsProbabilityMeasure ((ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin) := by
  rw [normalizedJumpMeasure_eq_cond μ_fin hμ]
  exact cond_isProbabilityMeasure fun h0 ↦ by simp [measureReal_def, h0] at hμ

/-- For any finite nonzero jump measure `μ_fin`, `compoundPoissonLaw μ_fin` is a probability
measure. -/
theorem isProbabilityMeasure_compoundPoissonLaw (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) :
    IsProbabilityMeasure (compoundPoissonLaw μ_fin) := by
  let _ := isProbabilityMeasure_nnrealExpMeasure hμ
  let _ := isProbabilityMeasure_normalizedJumpMeasure μ_fin hμ
  rw [compoundPoissonLaw_def]; infer_instance

/-- The $n$-th arrival time $S_n^\tau = \sum_{k < n} \tau_k$ ($S_0^\tau = 0$). -/
@[expose] def poissonArrivalTime (n : ℕ) (ω : CompoundPoissonSpace d) : ℝ :=
  ∑ k ∈ Finset.range n, (ω.1 k : ℝ)

theorem poissonArrivalTime_def (n : ℕ) (ω : CompoundPoissonSpace d) :
    poissonArrivalTime n ω = ∑ k ∈ Finset.range n, (ω.1 k : ℝ) := rfl

@[simp, grind =] theorem poissonArrivalTime_zero (ω : CompoundPoissonSpace d) :
    poissonArrivalTime 0 ω = 0 := by simp [poissonArrivalTime_def]

@[simp, grind =] theorem poissonArrivalTime_succ (n : ℕ) (ω : CompoundPoissonSpace d) :
    poissonArrivalTime (n + 1) ω = poissonArrivalTime n ω + (ω.1 n : ℝ) := by
  simp [poissonArrivalTime_def, Finset.sum_range_succ]

theorem poissonArrivalTime_nonneg (n : ℕ) (ω : CompoundPoissonSpace d) :
    0 ≤ poissonArrivalTime n ω := Finset.sum_nonneg fun k _ ↦ (ω.1 k).coe_nonneg

theorem monotone_poissonArrivalTime (ω : CompoundPoissonSpace d) :
    Monotone fun n ↦ poissonArrivalTime n ω := by
  intro m n hmn
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by simp [poissonArrivalTime_succ, (ω.1 _).coe_nonneg])

private lemma poissonArrivalTime_eq_coe_arrival (n : ℕ) (ω : CompoundPoissonSpace d) :
    poissonArrivalTime n ω =
      (arrival (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) n ω : ℝ) := by
  simp [poissonArrivalTime_def, arrival_def]

/-- The $n$-th partial jump sum $S_n^\xi = \sum_{k < n} \xi_k$ ($S_0^\xi = 0$). -/
@[expose] def poissonPartialJump (n : ℕ) (ω : CompoundPoissonSpace d) : Ed :=
  ∑ k ∈ Finset.range n, ω.2 k

theorem poissonPartialJump_def (n : ℕ) (ω : CompoundPoissonSpace d) :
    poissonPartialJump n ω = ∑ k ∈ Finset.range n, ω.2 k := rfl

@[simp, grind =] theorem poissonPartialJump_zero (ω : CompoundPoissonSpace d) :
    poissonPartialJump 0 ω = 0 := by simp [poissonPartialJump_def]

@[simp, grind =] theorem poissonPartialJump_succ (n : ℕ) (ω : CompoundPoissonSpace d) :
    poissonPartialJump (n + 1) ω = poissonPartialJump n ω + ω.2 n := by
  simp [poissonPartialJump_def, Finset.sum_range_succ]

/-- The renewal counting process $N_t = \max\{n : S_n^\tau \le t\}$ for $t \ge 0$ (and $0$ for
$t < 0$ or explosive interarrival paths). -/
@[expose] def poissonCount (t : ℝ) (ω : CompoundPoissonSpace d) : ℕ :=
  if t < 0 then 0 else
    renewalCountNat (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) (Real.toNNReal t) ω

theorem poissonCount_def (t : ℝ) (ω : CompoundPoissonSpace d) :
    poissonCount t ω = if t < 0 then 0 else
      renewalCountNat (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) (Real.toNNReal t) ω := rfl

theorem poissonCount_of_neg {t : ℝ} (ht : t < 0) (ω : CompoundPoissonSpace d) :
    poissonCount t ω = 0 := by simp [poissonCount_def, ht]

theorem poissonCount_of_nonneg {t : ℝ} (ht : 0 ≤ t) (ω : CompoundPoissonSpace d) :
    poissonCount t ω =
      renewalCountNat (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) (Real.toNNReal t) ω := by
  simp [poissonCount_def, not_lt.2 ht]

private lemma tendsto_arrival_iff_poissonArrivalTime {ω : CompoundPoissonSpace d} :
    Tendsto (fun n ↦ arrival (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) n ω) atTop atTop ↔
      Tendsto (fun n ↦ poissonArrivalTime n ω) atTop atTop := by
  simp_rw [poissonArrivalTime_eq_coe_arrival]
  exact ⟨fun h ↦ NNReal.tendsto_coe_atTop.2 h, fun h ↦ NNReal.tendsto_coe_atTop.1 h⟩

/-- On nonexplosive paths, $N_t = n$ holds if and only if $S_n^\tau \le t < S_{n+1}^\tau$. -/
theorem poissonCount_eq_iff {ω : CompoundPoissonSpace d}
    (hω : Tendsto (fun n ↦ poissonArrivalTime n ω) atTop atTop) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} :
    poissonCount t ω = n ↔ poissonArrivalTime n ω ≤ t ∧ t < poissonArrivalTime (n + 1) ω := by
  rw [poissonCount_of_nonneg ht,
    renewalCountNat_eq_iff (tendsto_arrival_iff_poissonArrivalTime.2 hω)]
  simp only [poissonArrivalTime_eq_coe_arrival]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · exact_mod_cast (show (arrival (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) n ω : ℝ) ≤
        (Real.toNNReal t : ℝ) from NNReal.coe_le_coe.2 h1) |>.trans_eq (Real.coe_toNNReal t ht)
    · rw [← Real.coe_toNNReal t ht]
      exact NNReal.coe_lt_coe.2 h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht]; exact h1
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal t ht]; exact h2

/-- The canonical compound Poisson process $H_t(\omega) = S_{N_t(\omega)}^\xi(\omega)$. -/
@[expose] def compoundPoissonPath (t : ℝ) (ω : CompoundPoissonSpace d) : Ed :=
  poissonPartialJump (poissonCount t ω) ω

theorem compoundPoissonPath_def (t : ℝ) (ω : CompoundPoissonSpace d) :
    compoundPoissonPath t ω = poissonPartialJump (poissonCount t ω) ω := rfl

@[grind =] theorem compoundPoissonPath_apply (t : ℝ) (ω : CompoundPoissonSpace d) :
    compoundPoissonPath t ω = poissonPartialJump (poissonCount t ω) ω := rfl

theorem compoundPoissonPath_of_neg {t : ℝ} (ht : t < 0) (ω : CompoundPoissonSpace d) :
    compoundPoissonPath t ω = 0 := by
  simp [compoundPoissonPath_def, poissonCount_of_neg ht]

theorem compoundPoissonPath_eq_of_mem_Ico {ω : CompoundPoissonSpace d}
    (hω : Tendsto (fun n ↦ poissonArrivalTime n ω) atTop atTop) {n : ℕ} {s : ℝ}
    (hs1 : poissonArrivalTime n ω ≤ s) (hs2 : s < poissonArrivalTime (n + 1) ω) :
    compoundPoissonPath s ω = poissonPartialJump n ω := by
  have hs0 : 0 ≤ s := (poissonArrivalTime_nonneg n ω).trans hs1
  rw [compoundPoissonPath_def, (poissonCount_eq_iff hω hs0).2 ⟨hs1, hs2⟩]

end CompoundPoissonDef

/-! ### Càdlàg regularity, marginal law, and characteristic exponent -/

section CadlagAndCharExponent

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

private lemma rightContinuous_poissonCount_nnreal (ω : CompoundPoissonSpace d) :
    IsRightContinuous fun t : ℝ≥0 ↦ poissonCount (t : ℝ) ω := by
  intro t
  rw [continuousWithinAt_Ioi_iff_Ici,
    show (fun s : ℝ≥0 ↦ poissonCount (s : ℝ) ω) =
      fun s : ℝ≥0 ↦ renewalCountNat (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) s ω from
      funext fun s ↦ by rw [poissonCount_of_nonneg s.coe_nonneg, Real.toNNReal_coe]]
  exact continuousWithinAt_renewalCountNat_Ici _ t ω

private lemma monotone_poissonCount_nnreal (ω : CompoundPoissonSpace d) :
    Monotone fun t : ℝ≥0 ↦ poissonCount (t : ℝ) ω := by
  intro s t hst
  dsimp only
  rw [poissonCount_of_nonneg s.coe_nonneg, poissonCount_of_nonneg t.coe_nonneg,
    Real.toNNReal_coe, Real.toNNReal_coe]
  exact monotone_renewalCountNat _ ω hst

/-- Every sample path $t \mapsto H_t(\omega)$ of `compoundPoissonPath` is càdlàg on
$\mathbb{R}_{\ge 0}$. -/
theorem isCadlag_compoundPoissonPath (ω : CompoundPoissonSpace d) :
    IsCadlag fun t : ℝ≥0 ↦ compoundPoissonPath (t : ℝ) ω := by
  have hcount : IsCadlag fun t : ℝ≥0 ↦ poissonCount (t : ℝ) ω := by
    refine ⟨rightContinuous_poissonCount_nnreal ω, fun t ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht
    · refine ⟨0, ?_⟩
      rw [nhdsWithin, show Iio (0 : ℝ≥0) = ∅ by simp, Filter.principal_empty, inf_bot_eq]
      exact tendsto_bot
    · let f : ℝ≥0 → ℕ := fun s ↦ poissonCount (s : ℝ) ω
      have h0lt : (0 : ℝ≥0) < t := lt_of_le_of_ne zero_le ht.symm
      have hne : (f '' Iio t).Nonempty := ⟨f 0, 0, h0lt, rfl⟩
      have hfin : (f '' Iio t).Finite :=
        (finite_Iic (f t)).subset (by
          rintro _ ⟨s, hs, rfl⟩
          exact monotone_poissonCount_nnreal ω hs.le)
      let S : Finset ℕ := hfin.toFinset
      have hSne : S.Nonempty := by simpa only [S, Finite.toFinset_nonempty] using hne
      obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := (hfin.mem_toFinset).mp (Finset.max'_mem S hSne)
      refine ⟨f s₀, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
      have hle : f s ≤ f s₀ := by
        rw [hs₀_eq]
        exact Finset.le_max' S (f s) (hfin.mem_toFinset.mpr ⟨s, hs.2, rfl⟩)
      exact (le_antisymm hle (monotone_poissonCount_nnreal ω hs.1.le)).symm
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · exact (continuous_of_discreteTopology
      (f := fun k ↦ poissonPartialJump k ω)).continuousAt.comp_continuousWithinAt (hcount.1 t)
  · obtain ⟨l, hl⟩ := hcount.2 t
    exact ⟨poissonPartialJump l ω,
      (continuous_of_discreteTopology
        (f := fun k ↦ poissonPartialJump k ω)).continuousAt.tendsto.comp hl⟩

private lemma iIndepFun_interarrival (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) :
    iIndepFun (fun k (ω : CompoundPoissonSpace d) ↦ ω.1 k) (compoundPoissonLaw μ_fin) := by
  let _ := isProbabilityMeasure_nnrealExpMeasure hμ
  let _ := isProbabilityMeasure_normalizedJumpMeasure μ_fin hμ
  let P₁ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (μ_fin.real univ)
  have h1 : iIndepFun (fun k (w : ℕ → ℝ≥0) ↦ w k) P₁ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure (μ_fin.real univ))
  have hmp : MeasurePreserving (Prod.fst : CompoundPoissonSpace d → ℕ → ℝ≥0)
      (compoundPoissonLaw μ_fin) P₁ := by
    rw [compoundPoissonLaw_def]
    exact measurePreserving_fst
  rw [iIndepFun_iff] at h1 ⊢
  intro s f hf
  have hex : ∀ i : ℕ, ∃ E : Set ℝ≥0,
      MeasurableSet E ∧
        (if i ∈ s then f i else univ) = (fun ω : CompoundPoissonSpace d ↦ ω.1 i) ⁻¹' E := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨E, hE, hEq⟩ := hf i hi
      exact ⟨E, hE, by simp [hi, hEq]⟩
    · exact ⟨univ, MeasurableSet.univ, by simp [hi]⟩
  choose E hE hE_eq using hex
  have hf_eq : ∀ i ∈ s, f i = (fun ω : CompoundPoissonSpace d ↦ ω.1 i) ⁻¹' E i := fun i hi ↦ by
    simpa [hi] using hE_eq i
  have hpre : (⋂ i ∈ s, f i) = Prod.fst ⁻¹' (⋂ i ∈ s, (fun w : ℕ → ℝ≥0 ↦ w i) ⁻¹' E i) := by
    ext ω
    simp only [mem_iInter, mem_preimage]
    refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
    · have hi' := h i hi; rw [hf_eq i hi] at hi'; exact hi'
    · rw [hf_eq i hi]; exact h i hi
  have hmeas_pre : MeasurableSet (⋂ i ∈ s, (fun w : ℕ → ℝ≥0 ↦ w i) ⁻¹' E i) :=
    MeasurableSet.biInter s.countable_toSet fun i _ ↦ (hE i).preimage (measurable_pi_apply i)
  rw [hpre, hmp.measure_preimage hmeas_pre.nullMeasurableSet,
    h1 s (fun i _ ↦ ⟨E i, hE i, rfl⟩)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpre_i : f i = Prod.fst ⁻¹' ((fun w : ℕ → ℝ≥0 ↦ w i) ⁻¹' E i) := hf_eq i hi
  rw [hpre_i, hmp.measure_preimage ((hE i).preimage (measurable_pi_apply i)).nullMeasurableSet]

private lemma hasLaw_interarrival_coe (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) (k : ℕ) :
    HasLaw (fun ω : CompoundPoissonSpace d ↦ (ω.1 k : ℝ))
      (expMeasure (μ_fin.real univ)) (compoundPoissonLaw μ_fin) := by
  let _ := isProbabilityMeasure_nnrealExpMeasure hμ
  let _ := isProbabilityMeasure_normalizedJumpMeasure μ_fin hμ
  let _ := isProbabilityMeasure_expMeasure hμ
  let P₁ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (μ_fin.real univ)
  have hfst : MeasurePreserving (Prod.fst : CompoundPoissonSpace d → ℕ → ℝ≥0)
      (compoundPoissonLaw μ_fin) P₁ := by
    rw [compoundPoissonLaw_def]; exact measurePreserving_fst
  have heval : HasLaw (fun w : ℕ → ℝ≥0 ↦ w k) (nnrealExpMeasure (μ_fin.real univ)) P₁ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure (μ_fin.real univ)) k).hasLaw
  have hmap : (nnrealExpMeasure (μ_fin.real univ)).map NNReal.toReal =
      expMeasure (μ_fin.real univ) := by
    rw [nnrealExpMeasure_def, Measure.map_map (by fun_prop) measurable_real_toNNReal]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_pos_expMeasure (μ_fin.real univ)] with x hx
    exact Real.coe_toNNReal x hx.le
  have hcomp : HasLaw (fun ω : CompoundPoissonSpace d ↦ (ω.1 k : ℝ))
      ((nnrealExpMeasure (μ_fin.real univ)).map NNReal.toReal) (compoundPoissonLaw μ_fin) :=
    (hasLaw_map (P := nnrealExpMeasure (μ_fin.real univ)) (X := NNReal.toReal)
      (by fun_prop)).fun_comp (heval.comp hfst.hasLaw)
  rwa [hmap] at hcomp

/-- Under `compoundPoissonLaw μ_fin` with `0 < μ_fin.real univ`, arrival times diverge to $+\infty$
almost surely. -/
theorem ae_tendsto_poissonArrivalTime_atTop (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) :
    ∀ᵐ ω ∂compoundPoissonLaw μ_fin, Tendsto (fun n ↦ poissonArrivalTime n ω) atTop atTop := by
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure
    (r := ⟨μ_fin.real univ, hμ.le⟩) (iIndepFun_interarrival μ_fin hμ)
    (hasLaw_interarrival_coe μ_fin hμ)] with ω hω
  exact tendsto_arrival_iff_poissonArrivalTime.1 hω

@[fun_prop] theorem measurable_poissonArrivalTime (n : ℕ) :
    Measurable (poissonArrivalTime (d := d) n) :=
  Finset.measurable_fun_sum _ fun k _ ↦
    NNReal.continuous_coe.measurable.comp ((measurable_pi_apply k).comp measurable_fst)

@[fun_prop] theorem measurable_poissonPartialJump (n : ℕ) :
    Measurable (poissonPartialJump (d := d) n) :=
  Finset.measurable_fun_sum _ fun k _ ↦ (measurable_pi_apply k).comp measurable_snd

@[fun_prop] theorem measurable_poissonCount (t : ℝ) :
    Measurable (poissonCount (d := d) t) := by
  by_cases ht : t < 0
  · have hfun : poissonCount (d := d) t = fun _ ↦ 0 := funext fun ω ↦ poissonCount_of_neg ht ω
    rw [hfun]
    exact measurable_const
  · have hfun : poissonCount (d := d) t =
        renewalCountNat (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) (Real.toNNReal t) :=
      funext fun ω ↦ poissonCount_of_nonneg (not_lt.1 ht) ω
    rw [hfun]
    exact measurable_renewalCountNat
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst) (Real.toNNReal t)

@[fun_prop] theorem measurable_compoundPoissonPath (t : ℝ) :
    Measurable (compoundPoissonPath (d := d) t) := by
  intro s hs
  have hpre : compoundPoissonPath (d := d) t ⁻¹' s =
      ⋃ n : ℕ, (poissonCount (d := d) t ⁻¹' {n}) ∩ (poissonPartialJump (d := d) n ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, compoundPoissonPath_def, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦
    ((measurable_poissonCount t) (measurableSet_singleton n)).inter
      ((measurable_poissonPartialJump n) hs)

private lemma hasLaw_poissonCount_of_nonneg (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (poissonCount (d := d) t)
      (poissonMeasure (⟨μ_fin.real univ, hμ.le⟩ * Real.toNNReal t))
      (compoundPoissonLaw μ_fin) := by
  have hfun : poissonCount (d := d) t =
      renewalCountNat (fun k (w : CompoundPoissonSpace d) ↦ w.1 k) (Real.toNNReal t) := by
    ext ω; exact poissonCount_of_nonneg ht ω
  rw [hfun]
  exact hasLaw_renewalCountNat_poissonMeasure
    (iIndepFun_interarrival μ_fin hμ) (hasLaw_interarrival_coe μ_fin hμ) (Real.toNNReal t)

private lemma hasLaw_poissonPartialJump (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) (n : ℕ) :
    HasLaw (fun w : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w k)
      (((ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin).convolutionPower n)
      (Measure.infinitePi fun _ : ℕ ↦ (ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin) := by
  let μ := (ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin
  let _ := isProbabilityMeasure_normalizedJumpMeasure μ_fin hμ
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ μ
  induction n with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Measure.convolutionPower_zero]
      exact ⟨aemeasurable_const, by simp⟩
  | succ n ih =>
      have hind_pi : iIndepFun (fun i : Fin (n + 1) ↦ fun w : ℕ → Ed ↦ w i.1) P₂ :=
        (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ).precomp Fin.val_injective
      have hlaw_pi : ∀ i : Fin (n + 1), HasLaw (fun w : ℕ → Ed ↦ w i.1) μ P₂ := fun i ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1).hasLaw
      have hpi : HasLaw (fun w : ℕ → Ed ↦ fun i : Fin (n + 1) ↦ w i.1)
          (Measure.pi fun _ : Fin (n + 1) ↦ μ) P₂ :=
        hind_pi.hasLaw_pi hlaw_pi
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Ed) (Fin.last n)
      have he_mp : MeasurePreserving e
          (Measure.pi fun _ : Fin (n + 1) ↦ μ)
          (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)
      have hprod_meas : Measurable (fun w : ℕ → Ed ↦ (w n, fun i : Fin n ↦ w i.1)) :=
        (measurable_pi_apply n).prodMk (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
      have hprod_law : HasLaw (fun w : ℕ → Ed ↦ (w n, fun i : Fin n ↦ w i.1))
          (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) P₂ := by
        have hcomp_eq : e ∘ (fun w : ℕ → Ed ↦ fun i : Fin (n + 1) ↦ w i.1) =
            fun w : ℕ → Ed ↦ (w n, fun i : Fin n ↦ w i.1) := by
          funext w
          refine Prod.ext rfl (funext fun i ↦ ?_)
          simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
        simpa only [hcomp_eq] using he_mp.hasLaw.comp hpi
      have hind_w : IndepFun (fun w : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w k)
          (fun w : ℕ → Ed ↦ w n) P₂ := by
        rw [indepFun_iff_map_prod_eq_prod_map_map
          (Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k).aemeasurable
          (measurable_pi_apply n).aemeasurable]
        let sumFin : (Fin n → Ed) → Ed := fun g ↦ ∑ i : Fin n, g i
        have hsumFin_meas : Measurable sumFin :=
          Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i
        have hpair_eq : (fun w : ℕ → Ed ↦ (∑ k ∈ Finset.range n, w k, w n)) =
            (Prod.swap ∘ Prod.map id sumFin) ∘ (fun w : ℕ → Ed ↦ (w n, fun i : Fin n ↦ w i.1)) := by
          funext w
          simp [sumFin, Fin.sum_univ_eq_sum_range]
        have hsum_map : P₂.map (fun w : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w k) =
            (Measure.pi fun _ : Fin n ↦ μ).map sumFin := by
          have hcomp_s : (fun w : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w k) =
              (sumFin ∘ Prod.snd) ∘ (fun w : ℕ → Ed ↦ (w n, fun i : Fin n ↦ w i.1)) := by
            funext w; simp [sumFin, Fin.sum_univ_eq_sum_range]
          rw [hcomp_s, ← Measure.map_map (hsumFin_meas.comp measurable_snd) hprod_meas,
            hprod_law.map_eq, ← Measure.map_map hsumFin_meas measurable_snd, Measure.map_snd_prod]
          simp
        have hmp_prod : (μ.prod (Measure.pi fun _ : Fin n ↦ μ)).map (Prod.map id sumFin) =
            (μ.map id).prod ((Measure.pi fun _ : Fin n ↦ μ).map sumFin) :=
          (Measure.map_prod_map μ (Measure.pi fun _ : Fin n ↦ μ) measurable_id hsumFin_meas).symm
        rw [hpair_eq, ← Measure.map_map (measurable_swap.comp (measurable_id.prodMap hsumFin_meas))
          hprod_meas, hprod_law.map_eq,
          ← Measure.map_map measurable_swap (measurable_id.prodMap hsumFin_meas),
          hmp_prod, Measure.map_id, Measure.prod_swap, hsum_map,
          ← (hlaw_pi (Fin.last n)).map_eq]
        rfl
      have hadd := hind_w.hasLaw_add ih (hlaw_pi (Fin.last n))
      rw [Measure.convolutionPower_succ]
      refine hadd.congr (ae_of_all _ fun w ↦ ?_)
      simp [Finset.sum_range_succ]

/-- For every $t \ge 0$, `compoundPoissonPath t` has marginal law
`compoundPoissonSemigroup μ_fin (Real.toNNReal t)` under `compoundPoissonLaw μ_fin`. -/
theorem hasLaw_compoundPoissonPath (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (compoundPoissonPath (d := d) t)
      (compoundPoissonSemigroup μ_fin (Real.toNNReal t))
      (compoundPoissonLaw μ_fin) := by
  let _ := isProbabilityMeasure_nnrealExpMeasure hμ
  let _ := isProbabilityMeasure_normalizedJumpMeasure μ_fin hμ
  let _ := isProbabilityMeasure_compoundPoissonLaw μ_fin hμ
  refine ⟨(measurable_compoundPoissonPath t).aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_compoundPoissonPath t) hs,
    compoundPoissonSemigroup_apply_eq_tsum, ← normalizedJumpMeasure_eq_cond μ_fin hμ]
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (μ_fin.real univ)
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ (ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin
  let N : (ℕ → ℝ≥0) → ℕ := fun w₁ ↦
    if t < 0 then 0 else renewalCountNat (fun k (u : ℕ → ℝ≥0) ↦ u k) (Real.toNNReal t) w₁
  have hN_eq : ∀ (w₁ : ℕ → ℝ≥0) (w₂ : ℕ → Ed), poissonCount (d := d) t (w₁, w₂) = N w₁ := by
    intro w₁ w₂
    by_cases hneg : t < 0
    · simp [poissonCount_def, N, hneg]
    · simp only [poissonCount_def, N, hneg, ↓reduceIte]
      exact TauCeti.Probability.renewalCountNat_comp
        (fun k (u : ℕ → ℝ≥0) ↦ u k) Prod.fst (Real.toNNReal t) (w₁, w₂)
  have hN_meas : Measurable N := by
    by_cases hneg : t < 0
    · simp [N, hneg]
    · simp only [N, hneg, ↓reduceIte]
      exact measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) (Real.toNNReal t)
  have hpre : compoundPoissonPath (d := d) t ⁻¹' s =
      ⋃ n : ℕ, (N ⁻¹' {n}) ×ˢ ((fun w₂ : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w₂ k) ⁻¹' s) := by
    ext ⟨w₁, w₂⟩
    simp only [mem_preimage, compoundPoissonPath_def, hN_eq, poissonPartialJump_def,
      mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦
      (N ⁻¹' {n}) ×ˢ ((fun w₂ : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w₂ k) ⁻¹' s)) := by
    intro m n hmn
    refine disjoint_left.2 fun ω hm hn ↦ hmn ?_
    exact hm.1.symm.trans hn.1
  have hmeas_n : ∀ n : ℕ, MeasurableSet
      ((N ⁻¹' {n}) ×ˢ ((fun w₂ : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w₂ k) ⁻¹' s)) := fun n ↦
    (hN_meas (measurableSet_singleton n)).prod
      ((Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k) hs)
  rw [hpre, measure_iUnion hdisj hmeas_n]
  refine tsum_congr fun n ↦ ?_
  rw [compoundPoissonLaw_def, Measure.prod_prod]
  have hN_law : HasLaw N (poissonMeasure (⟨μ_fin.real univ, hμ.le⟩ * Real.toNNReal t)) P₁ := by
    have hcomp : N ∘ (Prod.fst : CompoundPoissonSpace d → ℕ → ℝ≥0) = poissonCount t :=
      funext fun ⟨w₁, w₂⟩ ↦ (hN_eq w₁ w₂).symm
    have hcnt := hasLaw_poissonCount_of_nonneg μ_fin hμ ht
    rw [← hcomp] at hcnt
    refine ⟨hN_meas.aemeasurable, ?_⟩
    have hfst : MeasurePreserving (Prod.fst : CompoundPoissonSpace d → ℕ → ℝ≥0)
        (compoundPoissonLaw μ_fin) P₁ := by
      rw [compoundPoissonLaw_def]; exact measurePreserving_fst
    rw [← hfst.map_eq, Measure.map_map hN_meas measurable_fst, hcnt.map_eq]
  have hP1 : P₁ (N ⁻¹' {n}) = ENNReal.ofReal
      (Real.exp (-(μ_fin.real univ * (Real.toNNReal t : ℝ))) *
        (μ_fin.real univ * (Real.toNNReal t : ℝ)) ^ n / (n.factorial : ℝ)) := by
    rw [← Measure.map_apply hN_meas (measurableSet_singleton n), hN_law.map_eq,
      poissonMeasure_singleton]
    have hrate : ((⟨μ_fin.real univ, hμ.le⟩ * Real.toNNReal t : ℝ≥0) : ℝ) =
        μ_fin.real univ * t := by
      change μ_fin.real univ * (Real.toNNReal t : ℝ) = μ_fin.real univ * t
      rw [Real.coe_toNNReal t ht]
    rw [hrate, Real.coe_toNNReal t ht]
  have hP2 : P₂ ((fun w₂ : ℕ → Ed ↦ ∑ k ∈ Finset.range n, w₂ k) ⁻¹' s) =
      (((ENNReal.ofReal (μ_fin.real univ)⁻¹) • μ_fin).convolutionPower n) s := by
    rw [← Measure.map_apply (Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k) hs,
      (hasLaw_poissonPartialJump μ_fin hμ n).map_eq]
  rw [hP1, hP2]

/-- The canonical compound Poisson process `compoundPoissonPath` has characteristic exponent
$\psi(\xi) = \int_{\mathbb{R}^d} (1 - e^{i\langle \xi, y \rangle})\,\mu_{\mathrm{fin}}(\mathrm{d}y)$
under `compoundPoissonLaw μ_fin`. -/
theorem hasCharExponent_compoundPoissonPath (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) :
    HasCharExponent (compoundPoissonLaw μ_fin)
      (fun t ω ↦ compoundPoissonPath t ω)
      (fun ξ ↦ ∫ y, (1 - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) ∂μ_fin) := by
  refine ⟨isProbabilityMeasure_compoundPoissonLaw μ_fin hμ, fun {t} ht ξ ↦ ?_⟩
  have hlaw := hasLaw_compoundPoissonPath μ_fin hμ ht
  have hint_const : Integrable (fun _ : Ed ↦ (1 : ℂ)) μ_fin := integrable_const 1
  have hint_exp : Integrable (fun y : Ed ↦ Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) μ_fin :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
  have hchar : ∫ ω, Complex.exp (Complex.I * (⟪ξ, compoundPoissonPath t ω⟫ : ℂ))
      ∂compoundPoissonLaw μ_fin =
      charFun (compoundPoissonSemigroup μ_fin (Real.toNNReal t)) ξ := by
    rw [charFun_apply, ← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [real_inner_comm _ ξ, mul_comm Complex.I]
  rw [hchar, charFun_compoundPoissonSemigroup, Real.coe_toNNReal t ht]
  congr 1
  have hint_symm : (∫ z, (Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) - 1) ∂μ_fin) =
      ∫ y, (Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ)) - 1) ∂μ_fin := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [real_inner_comm ξ y, mul_comm Complex.I]
  change (t : ℂ) * ∫ z, (Complex.exp ((⟪z, ξ⟫ : ℂ) * Complex.I) - 1) ∂μ_fin =
    -(t : ℂ) * ∫ y, (1 - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) ∂μ_fin
  rw [hint_symm, integral_sub hint_exp hint_const, integral_sub hint_const hint_exp]
  ring
end CadlagAndCharExponent
/-! ### Exact arrival-time integral formula on $[0, 1]$ and cube-event series -/
section ArrivalIntegralAndCubeSeries
variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

private lemma abel_sum_partialJump (n : ℕ) (ω : CompoundPoissonSpace d) :
    ∑ j ∈ Finset.range n, (1 - poissonArrivalTime (j + 1) ω) • ω.2 j =
      (∑ k ∈ Finset.range (n - 1), (ω.1 (k + 1) : ℝ) • poissonPartialJump (k + 1) ω) +
        if n = 0 then 0 else (1 - poissonArrivalTime n ω) • poissonPartialJump n ω := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte]
      rcases eq_or_ne m 0 with rfl | hm
      · simp [poissonArrivalTime_succ, poissonPartialJump_succ]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte]
        have hsum_rhs : ∑ j ∈ Finset.range (k + 1),
            (ω.1 (j + 1) : ℝ) • poissonPartialJump (j + 1) ω =
            (∑ j ∈ Finset.range k, (ω.1 (j + 1) : ℝ) • poissonPartialJump (j + 1) ω) +
              (ω.1 (k + 1) : ℝ) • poissonPartialJump (k + 1) ω :=
          Finset.sum_range_succ _ k
        have h1 : poissonArrivalTime k.succ ω = poissonArrivalTime (k + 1) ω := rfl
        have h2 : poissonPartialJump k.succ ω = poissonPartialJump (k + 1) ω := rfl
        rw [h1, h2, hsum_rhs]
        simp only [poissonArrivalTime_succ, poissonPartialJump_succ, add_assoc]
        module

/-- Exact finite-sum formula for $\int_0^1 H_s(\omega)\,\mathrm{d}s$ on the event $\{N_1 = n\}$. -/
theorem integral_compoundPoissonPath_zero_one_of_poissonCount_eq {ω : CompoundPoissonSpace d}
    (hω : Tendsto (fun n ↦ poissonArrivalTime n ω) atTop atTop) {n : ℕ}
    (hn : poissonCount 1 ω = n) :
    ∫ s in (0 : ℝ)..1, compoundPoissonPath s ω =
      ∑ j ∈ Finset.range n, (1 - poissonArrivalTime (j + 1) ω) • ω.2 j := by
  have hn_bounds := (poissonCount_eq_iff hω zero_le_one).1 hn
  have hsplit : ∫ s in (0 : ℝ)..1, compoundPoissonPath s ω =
      (∑ j ∈ Finset.range n,
        ∫ s in (poissonArrivalTime j ω)..(poissonArrivalTime (j + 1) ω),
          compoundPoissonPath s ω) +
      ∫ s in (poissonArrivalTime n ω)..1, compoundPoissonPath s ω := by
    have h0 : poissonArrivalTime 0 ω = 0 := poissonArrivalTime_zero ω
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j ↦ poissonArrivalTime j ω) (f := fun s ↦ compoundPoissonPath s ω)
      (n := n) (fun j _ ↦ IntervalIntegrable.congr_ae
        ((intervalIntegrable_of_isCadlag (isCadlag_compoundPoissonPath ω)
          (poissonArrivalTime_nonneg (j + 1) ω)).mono_set (by
            rw [uIcc_of_le (monotone_poissonArrivalTime ω (Nat.le_succ j)),
              uIcc_of_le (poissonArrivalTime_nonneg (j + 1) ω)]
            exact Icc_subset_Icc_left (poissonArrivalTime_nonneg j ω)))
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [uIoc_of_le (monotone_poissonArrivalTime ω (Nat.le_succ j))] at hs
          have hs0 : 0 ≤ s := (poissonArrivalTime_nonneg j ω).trans hs.1.le
          dsimp only; congr 1; exact Real.coe_toNNReal s hs0))
    rw [h0] at hsum
    have hint0 : IntervalIntegrable (fun s ↦ compoundPoissonPath s ω) volume
        0 (poissonArrivalTime n ω) :=
      IntervalIntegrable.congr_ae
        (intervalIntegrable_of_isCadlag (isCadlag_compoundPoissonPath ω)
          (poissonArrivalTime_nonneg n ω))
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [uIoc_of_le (poissonArrivalTime_nonneg n ω)] at hs
          simp [Real.coe_toNNReal s hs.1.le])
    have hint1 : IntervalIntegrable (fun s ↦ compoundPoissonPath s ω) volume
        (poissonArrivalTime n ω) 1 :=
      IntervalIntegrable.congr_ae
        ((intervalIntegrable_of_isCadlag (isCadlag_compoundPoissonPath ω) zero_le_one).mono_set (by
          rw [uIcc_of_le hn_bounds.1, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left (poissonArrivalTime_nonneg n ω)))
        (ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ by
          rw [uIoc_of_le hn_bounds.1] at hs
          have hs0 : 0 ≤ s := (poissonArrivalTime_nonneg n ω).trans hs.1.le
          dsimp only; congr 1; exact Real.coe_toNNReal s hs0)
    have hrest := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
    rw [← hrest, hsum]
  have hpiece : ∀ j ∈ Finset.range n,
      ∫ s in (poissonArrivalTime j ω)..(poissonArrivalTime (j + 1) ω),
        compoundPoissonPath s ω = (ω.1 j : ℝ) • poissonPartialJump j ω := by
    intro j _
    have hle : poissonArrivalTime j ω ≤ poissonArrivalTime (j + 1) ω :=
      monotone_poissonArrivalTime ω (Nat.le_succ j)
    rw [intervalIntegral.integral_of_le hle]
    have hcongr : EqOn (fun s ↦ compoundPoissonPath s ω)
        (fun _ ↦ poissonPartialJump j ω)
        (Ioo (poissonArrivalTime j ω) (poissonArrivalTime (j + 1) ω)) := fun s hs ↦
      compoundPoissonPath_eq_of_mem_Ico hω hs.1.le hs.2
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hcongr,
      setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.2 hle), poissonArrivalTime_succ, add_sub_cancel_left]
  have htail : ∫ s in (poissonArrivalTime n ω)..1, compoundPoissonPath s ω =
      (1 - poissonArrivalTime n ω) • poissonPartialJump n ω := by
    rw [intervalIntegral.integral_of_le hn_bounds.1]
    have hcongr : EqOn (fun s ↦ compoundPoissonPath s ω)
        (fun _ ↦ poissonPartialJump n ω)
        (Ioc (poissonArrivalTime n ω) 1) := fun s hs ↦
      compoundPoissonPath_eq_of_mem_Ico hω hs.1.le (hs.2.trans_lt hn_bounds.2)
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, measureReal_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hn_bounds.1)]
  have hsum_piece : (∑ j ∈ Finset.range n,
      ∫ s in (poissonArrivalTime j ω)..(poissonArrivalTime (j + 1) ω),
        compoundPoissonPath s ω) =
      ∑ j ∈ Finset.range n, (ω.1 j : ℝ) • poissonPartialJump j ω :=
    Finset.sum_congr rfl hpiece
  calc ∫ s in (0 : ℝ)..1, compoundPoissonPath s ω
      = (∑ j ∈ Finset.range n,
          ∫ s in (poissonArrivalTime j ω)..(poissonArrivalTime (j + 1) ω),
            compoundPoissonPath s ω) +
        ∫ s in (poissonArrivalTime n ω)..1, compoundPoissonPath s ω := hsplit
    _ = (∑ j ∈ Finset.range n, (ω.1 j : ℝ) • poissonPartialJump j ω) +
        (1 - poissonArrivalTime n ω) • poissonPartialJump n ω := by
          rw [hsum_piece, htail]
    _ = ∑ j ∈ Finset.range n, (1 - poissonArrivalTime (j + 1) ω) • ω.2 j := by
          rw [abel_sum_partialJump]
          rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
              Nat.succ_sub_one, Finset.sum_range_succ']
            simp

/-- Exact arrival-time series representation for $\int_0^1 H_s(\omega)\,\mathrm{d}s$ on every
nonexplosive sample path (`\label{eq18}` setup). -/
theorem integral_compoundPoissonPath_zero_one {ω : CompoundPoissonSpace d}
    (hω : Tendsto (fun n ↦ poissonArrivalTime n ω) atTop atTop) :
    ∫ s in (0 : ℝ)..1, compoundPoissonPath s ω =
      ∑' k : ℕ,
        if poissonArrivalTime (k + 2) ω ≤ 1 then
          (ω.1 (k + 1) : ℝ) • poissonPartialJump (k + 1) ω
        else if poissonArrivalTime (k + 1) ω ≤ 1 then
          (1 - poissonArrivalTime (k + 1) ω) • poissonPartialJump (k + 1) ω
        else 0 := by
  set n := poissonCount 1 ω with hn_def
  have hn_bounds := (poissonCount_eq_iff hω zero_le_one).1 hn_def.symm
  rw [integral_compoundPoissonPath_zero_one_of_poissonCount_eq hω hn_def.symm,
    abel_sum_partialJump]
  have htsum : (∑' k : ℕ,
      if poissonArrivalTime (k + 2) ω ≤ 1 then
        (ω.1 (k + 1) : ℝ) • poissonPartialJump (k + 1) ω
      else if poissonArrivalTime (k + 1) ω ≤ 1 then
        (1 - poissonArrivalTime (k + 1) ω) • poissonPartialJump (k + 1) ω
      else 0) =
      ∑ k ∈ Finset.range n,
        if poissonArrivalTime (k + 2) ω ≤ 1 then
          (ω.1 (k + 1) : ℝ) • poissonPartialJump (k + 1) ω
        else if poissonArrivalTime (k + 1) ω ≤ 1 then
          (1 - poissonArrivalTime (k + 1) ω) • poissonPartialJump (k + 1) ω
        else 0 := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hgt1 : 1 < poissonArrivalTime (k + 1) ω :=
      hn_bounds.2.trans_le (monotone_poissonArrivalTime ω (Nat.add_le_add_right hk 1))
    have hgt2 : 1 < poissonArrivalTime (k + 2) ω :=
      hgt1.trans_le (monotone_poissonArrivalTime ω (Nat.le_succ _))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hgt2),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hgt1)]
  rw [htsum]
  by_cases hn0 : n = 0
  · rw [hn0]; simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hm] at hn_bounds
    rw [hm, Finset.sum_range_succ]
    simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte]
    have hlast : (if poissonArrivalTime (m + 2) ω ≤ 1 then
        (ω.1 (m + 1) : ℝ) • poissonPartialJump (m + 1) ω
      else if poissonArrivalTime (m + 1) ω ≤ 1 then
        (1 - poissonArrivalTime (m + 1) ω) • poissonPartialJump (m + 1) ω
      else 0) = (1 - poissonArrivalTime (m + 1) ω) • poissonPartialJump (m + 1) ω := by
      have h1 : poissonArrivalTime (m + 1) ω ≤ 1 := hn_bounds.1
      have h2 : ¬ poissonArrivalTime (m + 2) ω ≤ 1 :=
        not_le.2 (by simpa [Nat.add_assoc] using hn_bounds.2)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m := Finset.mem_range.1 hk
    have hle : poissonArrivalTime (k + 2) ω ≤ 1 :=
      (monotone_poissonArrivalTime ω (by omega)).trans hn_bounds.1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]

private def cubeJumpIndicator (r : ℝ) (z : PhaseSpace d) (n : ℕ)
    (s : Fin n → ℝ) (y : Fin n → Ed) : ℝ :=
  ({q : (Fin n → ℝ) × (Fin n → Ed) |
    ∑ j, q.1 j • q.2 j ∈ closedBall (phasePos z) r ∧
    ∑ j, q.2 j ∈ closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) (s, y)

private lemma measurable_cubeJumpIndicator (r : ℝ) (z : PhaseSpace d) (n : ℕ) :
    Measurable (Function.uncurry (cubeJumpIndicator r z n)) := by
  refine measurable_const.indicator ?_
  have h1 : Measurable fun p : (Fin n → ℝ) × (Fin n → Ed) ↦ ∑ j : Fin n, p.1 j • p.2 j :=
    Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp measurable_fst).smul
        ((measurable_pi_apply j).comp measurable_snd)
  have h2 : Measurable fun p : (Fin n → ℝ) × (Fin n → Ed) ↦ ∑ j : Fin n, p.2 j :=
    Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd
  exact (h1 isClosed_closedBall.measurableSet).inter (h2 isClosed_closedBall.measurableSet)

private def cubeJumpMarginal (μ : Measure Ed) (r : ℝ) (z : PhaseSpace d) (n : ℕ)
    (s : Fin n → ℝ) : ℝ :=
  ∫ y : Fin n → Ed, cubeJumpIndicator r z n s y ∂(Measure.pi fun _ ↦ μ)

private lemma measurable_cubeJumpMarginal (μ : Measure Ed) [IsProbabilityMeasure μ]
    (r : ℝ) (z : PhaseSpace d) (n : ℕ) :
    Measurable (cubeJumpMarginal μ r z n) :=
  (measurable_cubeJumpIndicator r z n).stronglyMeasurable.integral_prod_right'.measurable

private lemma cubeJumpMarginal_nonneg (μ : Measure Ed) (r : ℝ) (z : PhaseSpace d) (n : ℕ)
    (s : Fin n → ℝ) :
    0 ≤ cubeJumpMarginal μ r z n s :=
  integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (s, y)

private lemma cubeJumpMarginal_le_one (μ : Measure Ed) [IsProbabilityMeasure μ]
    (r : ℝ) (z : PhaseSpace d) (n : ℕ) (s : Fin n → ℝ) :
    cubeJumpMarginal μ r z n s ≤ 1 := by
  calc cubeJumpMarginal μ r z n s
      ≤ ∫ _ : Fin n → Ed, (1 : ℝ) ∂(Measure.pi fun _ ↦ μ) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (s, y))
          (integrable_const 1)
          (ae_of_all _ fun _ ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
    _ = 1 := by simp

private lemma cubeJumpMarginal_comp_perm (μ : Measure Ed) [IsProbabilityMeasure μ]
    (r : ℝ) (z : PhaseSpace d) (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) :
    cubeJumpMarginal μ r z n (s ∘ σ) = cubeJumpMarginal μ r z n s := by
  let P := Measure.pi fun _ : Fin n ↦ μ
  have hperm_meas : Measurable (fun y : Fin n → Ed ↦ y ∘ σ.symm) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ.symm i)
  have hmp : MeasurePreserving (fun y : Fin n → Ed ↦ y ∘ σ.symm) P P := by
    refine ⟨hperm_meas, (Measure.pi_eq fun E hE ↦ ?_).symm⟩
    rw [Measure.map_apply hperm_meas (MeasurableSet.univ_pi hE)]
    have hpre : (fun y : Fin n → Ed ↦ y ∘ σ.symm) ⁻¹' (univ.pi E) = univ.pi fun j ↦ E (σ j) := by
      ext y
      simp only [mem_preimage, Set.mem_pi, mem_univ, comp_apply, forall_true_left]
      exact ⟨fun h j ↦ by simpa using h (σ j), fun h i ↦ by simpa using h (σ.symm i)⟩
    rw [hpre, Measure.pi_pi]
    exact Fintype.prod_equiv σ (fun j ↦ μ (E (σ j))) (fun j ↦ μ (E j)) (fun _ ↦ rfl)
  have hmeas_s : Measurable (cubeJumpIndicator r z n s) :=
    (measurable_cubeJumpIndicator r z n).of_uncurry_left
  have hpt : ∀ y : Fin n → Ed,
      cubeJumpIndicator r z n (s ∘ σ) y = cubeJumpIndicator r z n s (y ∘ σ.symm) := by
    intro y
    classical
    have hs1 : ∑ j : Fin n, (s ∘ σ) j • y j = ∑ i : Fin n, s i • (y ∘ σ.symm) i := by
      calc ∑ j : Fin n, (s ∘ σ) j • y j
          = ∑ j : Fin n, s (σ j) • (y ∘ σ.symm) (σ j) :=
            Finset.sum_congr rfl fun j _ ↦ by simp only [comp_apply, Equiv.symm_apply_apply]
        _ = ∑ i : Fin n, s i • (y ∘ σ.symm) i :=
            Equiv.sum_comp σ fun i ↦ s i • (y ∘ σ.symm) i
    have hs2 : ∑ j : Fin n, y j = ∑ i : Fin n, (y ∘ σ.symm) i :=
      (Equiv.sum_comp σ.symm fun j ↦ y j).symm
    unfold cubeJumpIndicator
    by_cases h : ∑ j, (s ∘ σ) j • y j ∈ closedBall (phasePos z) r ∧
        ∑ j, y j ∈ closedBall (phaseVel z) r
    · have h' : ∑ i, s i • (y ∘ σ.symm) i ∈ closedBall (phasePos z) r ∧
          ∑ i, (y ∘ σ.symm) i ∈ closedBall (phaseVel z) r := ⟨hs1 ▸ h.1, hs2 ▸ h.2⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : ¬ (∑ i, s i • (y ∘ σ.symm) i ∈ closedBall (phasePos z) r ∧
          ∑ i, (y ∘ σ.symm) i ∈ closedBall (phaseVel z) r) :=
        fun h' ↦ h ⟨hs1.symm ▸ h'.1, hs2.symm ▸ h'.2⟩
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  change ∫ y : Fin n → Ed, cubeJumpIndicator r z n (s ∘ σ) y ∂P =
    ∫ y : Fin n → Ed, cubeJumpIndicator r z n s y ∂P
  simp_rw [hpt]
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable hmeas_s.aestronglyMeasurable).symm

private lemma fin_partialSum_succ_eq_filter (n : ℕ) (t : Fin n → ℝ) (j : Fin n) :
    Fin.partialSum t j.succ = ∑ i ∈ Finset.univ.filter (· ≤ j), t i := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m =>
      induction j using Fin.induction with
      | zero =>
          rw [Fin.partialSum_succ, Fin.castSucc_zero, Fin.partialSum_zero, zero_add]
          have hfilt : Finset.univ.filter (· ≤ (0 : Fin (m + 1))) = {0} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.le_def, Fin.val_zero]
            exact ⟨fun hk ↦ Fin.ext (Nat.eq_zero_of_le_zero hk), by rintro rfl; exact le_rfl⟩
          rw [hfilt, Finset.sum_singleton]
      | succ k ihk =>
          rw [Fin.partialSum_succ, Fin.castSucc_succ, ihk]
          have hsub : Finset.univ.filter (· ≤ k.castSucc) ⊆ Finset.univ.filter (· ≤ k.succ) :=
            fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (Finset.mem_filter.1 hi).2.trans (Fin.castSucc_le_succ k)⟩
          have hdiff : (Finset.univ.filter (· ≤ k.succ)) \
              (Finset.univ.filter (· ≤ k.castSucc)) = {k.succ} := by
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.le_def]
            have hk_succ : (k.succ : ℕ) = k.1 + 1 := Fin.val_succ k
            have hk_cast : (k.castSucc : ℕ) = k.1 := Fin.val_castSucc k
            constructor
            · rintro ⟨h1, h2⟩; ext; omega
            · rintro rfl; exact ⟨le_rfl, by omega⟩
          rw [← Finset.sum_sdiff hsub, hdiff, Finset.sum_singleton, add_comm]

private lemma simplex_integral_eq_symm_cube (n : ℕ) {F : (Fin n → ℝ) → ℝ}
    (hF_meas : Measurable F) (hF_symm : ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ), F (s ∘ σ) = F s)
    (hF_nonneg : ∀ s, 0 ≤ F s) (hF_le : ∀ s, F s ≤ 1) :
    ∫ t in {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1},
      F (fun j ↦ 1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i) =
    (1 / (n.factorial : ℝ)) * ∫ s in Icc (0 : Fin n → ℝ) 1, F s := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun t j ↦ 1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i
  let Φ_equiv : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.trans
      (TauCeti.partialSumsLinearEquiv ℝ n).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      ((Homeomorph.neg (Fin n → ℝ)).toMeasurableEquiv.trans
        (Homeomorph.addLeft (fun _ : Fin n ↦ (1 : ℝ))).toMeasurableEquiv)
  have hΦ_coe : (Φ_equiv : (Fin n → ℝ) → (Fin n → ℝ)) = Φ := by
    ext t j
    simp [Φ_equiv, Φ, TauCeti.partialSumsLinearEquiv_apply, fin_partialSum_succ_eq_filter,
      sub_eq_add_neg]
  have hΦ_mp : MeasurePreserving Φ volume volume := by
    rw [← hΦ_coe]
    exact ((measurePreserving_add_left volume (fun _ : Fin n ↦ (1 : ℝ))).comp
      (Measure.measurePreserving_neg volume)).comp
      (TauCeti.measurePreserving_partialSumsLinearEquiv n)
  let A : Set (Fin n → ℝ) := {u : Fin n → ℝ | Antitone u ∧ ∀ j, u j ∈ Icc (0 : ℝ) 1}
  have hA_meas : MeasurableSet A := by
    have hanti : MeasurableSet {u : Fin n → ℝ | Antitone u} := by
      have heq : {u : Fin n → ℝ | Antitone u} =
          ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {u : Fin n → ℝ | u j ≤ u i} := by
        ext u; simp [Antitone]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (isClosed_le (continuous_apply j) (continuous_apply i)).measurableSet
    have hbox : MeasurableSet {u : Fin n → ℝ | ∀ j, u j ∈ Icc (0 : ℝ) 1} := by
      have heq : {u : Fin n → ℝ | ∀ j, u j ∈ Icc (0 : ℝ) 1} = univ.pi fun _ ↦ Icc (0 : ℝ) 1 := by
        ext u; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Icc, forall_true_left]
      rw [heq]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
    exact hanti.inter hbox
  have hpre_A : Φ ⁻¹' A = {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1} := by
    ext t
    simp only [mem_preimage, A, mem_ofPred_eq, Φ]
    constructor
    · rintro ⟨hanti, hbox⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · let zeroFin : Fin n := ⟨0, lt_of_le_of_lt (Nat.zero_le _) i.2⟩
          have hi_eq : i = zeroFin := Fin.ext hi0
          rw [hi_eq]
          have hle1 := (hbox zeroFin).2
          have hfilt : Finset.univ.filter (· ≤ zeroFin) = {zeroFin} := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.le_def, zeroFin]
            exact ⟨fun hk ↦ Fin.ext (Nat.eq_zero_of_le_zero hk), by rintro rfl; exact le_rfl⟩
          rw [hfilt, Finset.sum_singleton] at hle1
          linarith
        · let prev : Fin n := ⟨i.1 - 1, by omega⟩
          have hprev_le : prev ≤ i := Nat.sub_le _ _
          have hstep := hanti hprev_le
          have hdiff : (Finset.univ.filter (· ≤ i)) \ (Finset.univ.filter (· ≤ prev)) = {i} := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, Fin.le_def, prev]
            exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), by rintro rfl; exact ⟨le_rfl, by omega⟩⟩
          have hsub_sdiff : Finset.univ.filter (· ≤ prev) ⊆ Finset.univ.filter (· ≤ i) := fun k hk ↦
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2.trans hprev_le⟩
          have hsum_eq : ∑ k ∈ Finset.univ.filter (· ≤ i), t k =
              (∑ k ∈ Finset.univ.filter (· ≤ prev), t k) + t i := by
            rw [← Finset.sum_sdiff hsub_sdiff, hdiff, Finset.sum_singleton, add_comm]
          linarith
      · rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · simp
        · let last : Fin n := ⟨n - 1, by omega⟩
          have h0 := (hbox last).1
          have hfilt : Finset.univ.filter (· ≤ last) = Finset.univ := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, last]
            omega
          rw [hfilt] at h0
          linarith
    · rintro ⟨ht_nonneg, ht_sum⟩
      refine ⟨fun i j hij ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
      · have hsub : Finset.univ.filter (· ≤ i) ⊆ Finset.univ.filter (· ≤ j) := fun k hk ↦
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2.trans hij⟩
        have hsum_le : ∑ k ∈ Finset.univ.filter (· ≤ i), t k ≤
            ∑ k ∈ Finset.univ.filter (· ≤ j), t k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ ht_nonneg k
        linarith
      · have hsum_le : ∑ k ∈ Finset.univ.filter (· ≤ j), t k ≤ ∑ k : Fin n, t k :=
          Finset.sum_le_univ_sum_of_nonneg ht_nonneg
        linarith
      · have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), t k :=
          Finset.sum_nonneg fun k _ ↦ ht_nonneg k
        linarith
  have h1 : ∫ t in {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}, F (Φ t) =
      ∫ u in A, F u := by
    have hΦ_emb : MeasurableEmbedding Φ := by rw [← hΦ_coe]; exact Φ_equiv.measurableEmbedding
    rw [← hpre_A, ← hΦ_mp.setIntegral_preimage_emb hΦ_emb F]
  let U : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1
  have hU_eq : U = volume.restrict (Icc (0 : Fin n → ℝ) 1) := by
    have hunit : uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
      rw [uniformMeasure_eq_smul]; norm_num; exact restrict_Ioc_eq_restrict_Icc
    have hpi_set : Icc (0 : Fin n → ℝ) 1 = univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1 := by
      ext u; simp [Pi.le_def]
    simp_rw [U, hunit, hpi_set]
    exact (Measure.restrict_pi_pi _ _).symm
  have hF_order : ∀ u : Fin n → ℝ, F (fun i ↦ TauCeti.orderStatistic i u) = F u := fun u ↦ by
    have heq : (fun i ↦ TauCeti.orderStatistic i u) = u ∘ Tuple.sort u :=
      funext fun i ↦ TauCeti.orderStatistic_def i u
    rw [heq]; exact hF_symm (Tuple.sort u) u
  have hord_meas : Measurable (fun u : Fin n → ℝ ↦ fun i ↦ TauCeti.orderStatistic i u) := by
    fun_prop
  have hord_int : ∫ u, F u ∂U = (n.factorial : ℝ) *
      ∫ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}, F y := by
    calc ∫ u, F u ∂U
        = ∫ u, F (fun i ↦ TauCeti.orderStatistic i u) ∂U :=
            integral_congr_ae (ae_of_all _ fun u ↦ (hF_order u).symm)
      _ = ∫ y, F y ∂(U.map fun u i ↦ TauCeti.orderStatistic i u) :=
            (integral_map hord_meas.aemeasurable hF_meas.aestronglyMeasurable).symm
      _ = ∫ y, F y ∂(volume.withDensity
            ({y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}.indicator
              fun _ ↦ (n.factorial : ℝ≥0∞))) := by
            rw [TauCeti.Probability.map_orderStatistics_pi_uniformMeasure]
      _ = (n.factorial : ℝ) *
            ∫ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}, F y := by
            rw [withDensity_indicator (TauCeti.measurableSet_strictMono_mem_Ioo n 0 1),
              withDensity_const, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  let rev_equiv : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm).symm
  have hrev_coe : (rev_equiv : (Fin n → ℝ) → (Fin n → ℝ)) = fun u ↦ u ∘ Fin.revPerm := by
    ext u i; simp [rev_equiv, MeasurableEquiv.piCongrLeft]
  have hrev_mp : MeasurePreserving rev_equiv volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) Fin.revPerm).symm
  let B : Set (Fin n → ℝ) := {u : Fin n → ℝ | StrictAnti u ∧ ∀ i, u i ∈ Ioo (0 : ℝ) 1}
  have hB_pre : rev_equiv ⁻¹' {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1} = B := by
    ext u
    simp only [B, mem_preimage, hrev_coe, mem_ofPred_eq, comp_apply, Fin.revPerm_apply]
    refine ⟨fun ⟨hmono, hmem⟩ ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩,
      fun ⟨hanti, hmem⟩ ↦ ⟨fun i j hij ↦ hanti (Fin.rev_lt_rev.2 hij), fun i ↦ hmem _⟩⟩
    · have h1 : u j.rev.rev < u i.rev.rev := hmono (Fin.rev_lt_rev.2 hij)
      simpa only [Fin.rev_rev] using h1
    · simpa only [Fin.rev_rev] using hmem i.rev
  have hB_meas : MeasurableSet B := by
    rw [← hB_pre]
    exact (TauCeti.measurableSet_strictMono_mem_Ioo n 0 1).preimage rev_equiv.measurable
  have hB_eq : ∫ y in {y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}, F y =
      ∫ u in B, F u := by
    rw [← hrev_mp.setIntegral_preimage_emb rev_equiv.measurableEmbedding F, hB_pre]
    refine setIntegral_congr_fun hB_meas fun u _ ↦ ?_
    rw [hrev_coe]; exact hF_symm Fin.revPerm u
  have hBA_ae : (B : Set (Fin n → ℝ)) =ᵐ[volume] A := by
    have hdiff : A \ B ⊆
        (⋃ i : Fin n, {u : Fin n → ℝ | u i = 0}) ∪
        (⋃ i : Fin n, {u : Fin n → ℝ | u i = 1}) ∪
        (⋃ (i : Fin n) (j : Fin n) (_ : i < j), {u : Fin n → ℝ | u i = u j}) := by
      intro u ⟨huA, huB⟩
      simp only [A, B, mem_ofPred_eq, not_and_or, not_forall] at huA huB
      rcases huB with hnot_anti | ⟨i, hnot_ioo⟩
      · right
        simp only [StrictAnti, not_forall, not_lt] at hnot_anti
        obtain ⟨i, j, hij, hle⟩ := hnot_anti
        exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, le_antisymm hle (huA.1 hij.le)⟩⟩⟩
      · left
        have hmem := huA.2 i
        simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at hmem hnot_ioo
        rcases hnot_ioo with h0 | h1
        · left; exact mem_iUnion.2 ⟨i, le_antisymm h0 hmem.1⟩
        · right; exact mem_iUnion.2 ⟨i, le_antisymm hmem.2 h1⟩
    have hsub : B ⊆ A := fun u ⟨hanti, hmem⟩ ↦
      ⟨hanti.antitone, fun i ↦ Ioo_subset_Icc_self (hmem i)⟩
    have hnull_coord : ∀ (c : ℝ) (i : Fin n), volume {u : Fin n → ℝ | u i = c} = 0 := by
      intro c i
      have hpi_eq : {u : Fin n → ℝ | u i = c} =
          univ.pi fun k : Fin n ↦ if k = i then ({c} : Set ℝ) else univ := by
        ext u; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left]
        exact ⟨fun h k ↦ by split_ifs with hk <;> simp [hk, h],
          fun h ↦ by simpa using h i⟩
      rw [hpi_eq, volume_pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hnull : volume (A \ B) = 0 := by
      refine measure_mono_null hdiff (measure_union_null (measure_union_null
        (measure_iUnion_null (hnull_coord 0)) (measure_iUnion_null (hnull_coord 1))) ?_)
      refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
        measure_iUnion_null fun hij ↦ ?_
      revert i j hij
      cases n with
      | zero => intro i; exact Fin.elim0 i
      | succ m =>
        intro i j hij
        have hne : i ≠ j := hij.ne
        let p : Fin m := ⟨i.1, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)⟩
        have hp_eq : p.castSucc = i := Fin.ext rfl
        have hmeas_eq : MeasurableSet {u : Fin (m + 1) → ℝ | u i = u j} :=
          (isClosed_eq (continuous_apply i) (continuous_apply j)).measurableSet
        rw [← lintegral_indicator_one hmeas_eq]
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
        have he_mp : MeasurePreserving e volume
            ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i
        have hpre_eq : {u : Fin (m + 1) → ℝ | u i = u j} =
            e ⁻¹' {q : ℝ × (Fin m → ℝ) | q.1 = q.2 (p.predAbove j)} := by
          ext u
          simp only [e, mem_ofPred_eq, mem_preimage, MeasurableEquiv.piFinSuccAbove_apply]
          have hj_eq : j = i.succAbove (p.predAbove j) := by
            rw [← hp_eq]
            exact (Fin.succAbove_predAbove (hp_eq ▸ hne.symm)).symm
          conv_lhs => rw [hj_eq]
          rfl
        have hset_meas : MeasurableSet
            {q : ℝ × (Fin m → ℝ) | q.1 = q.2 (p.predAbove j)} :=
          (isClosed_eq (continuous_fst : Continuous fun q : ℝ × (Fin m → ℝ) ↦ q.1)
            ((continuous_apply (p.predAbove j)).comp
              (continuous_snd : Continuous fun q : ℝ × (Fin m → ℝ) ↦ q.2))).measurableSet
        have h1_eq : (e ⁻¹' {q : ℝ × (Fin m → ℝ) | q.1 = q.2 (p.predAbove j)}).indicator
            (1 : (Fin (m + 1) → ℝ) → ℝ≥0∞) =
            fun u ↦ ({q : ℝ × (Fin m → ℝ) | q.1 = q.2 (p.predAbove j)}.indicator
              (fun _ ↦ (1 : ℝ≥0∞))) (e u) := rfl
        rw [hpre_eq, h1_eq, ← lintegral_map (measurable_const.indicator hset_meas) e.measurable,
          he_mp.map_eq, lintegral_prod _ (measurable_const.indicator hset_meas).aemeasurable,
          lintegral_congr fun x ↦ ?_, lintegral_const, zero_mul]
        have hfn : (fun y : Fin m → ℝ ↦ ({q : ℝ × (Fin m → ℝ) | q.1 = q.2 (p.predAbove j)}.indicator
            (fun _ ↦ (1 : ℝ≥0∞))) (x, y)) =
            ((fun y : Fin m → ℝ ↦ y (p.predAbove j)) ⁻¹' {x}).indicator 1 := by
          ext y
          by_cases hy : y (p.predAbove j) = x
          · simp [hy, mem_ofPred_eq]
          · simp [hy, Ne.symm hy, mem_ofPred_eq]
        have hpre_pi : ((fun y : Fin m → ℝ ↦ y (p.predAbove j)) ⁻¹' {x}) =
            univ.pi (Function.update (fun _ : Fin m ↦ (univ : Set ℝ)) (p.predAbove j) {x}) := by
          ext y
          simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, forall_true_left,
            Function.update_apply]
          exact ⟨fun hy k ↦ by split_ifs with hk <;> simp [hk, hy],
            fun h ↦ by simpa using h (p.predAbove j)⟩
        rw [hfn, lintegral_indicator_one ((measurable_pi_apply _) (measurableSet_singleton _)),
          hpre_pi, MeasureTheory.volume_pi, Measure.pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ (p.predAbove j)) (by simp [measure_singleton])
    exact ae_eq_set.2 ⟨by simp [Set.sdiff_eq_empty.2 hsub], hnull⟩
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.2 (Nat.factorial_pos n)
  rw [h1, ← setIntegral_congr_set hBA_ae, ← hB_eq,
    ← (show ∫ u, F u ∂U = ∫ s in Icc (0 : Fin n → ℝ) 1, F s by rw [hU_eq]),
    hord_int, one_div, inv_mul_cancel_left₀ hfac_pos.ne']

/-- **Step 1 of Lemma 2.3**: exact Poisson-mixture simplex/cube
series representation for the probability that the kinetic compound Poisson trajectory
$Z_1^{(1)} = (\int_0^1 H_s\,\mathrm{d}s, H_1)$ lies in the phase-space cube $Q_r(z)$. -/
theorem prob_kineticPath_compoundPoisson_mem_phaseCube (μ_fin : Measure Ed)
    [IsFiniteMeasure μ_fin] (hμ : 0 < μ_fin.real univ) (r : ℝ) (z : PhaseSpace d) :
    let lam := μ_fin.real univ
    let μ := (ENNReal.ofReal lam⁻¹) • μ_fin
    (compoundPoissonLaw μ_fin).real
        {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube r z} =
      ∑' n : ℕ, if n = 0 then (phaseCube r z).indicator (fun _ ↦ Real.exp (-lam)) 0
        else (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
          ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
            ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
                ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ) := by
  intro lam μ
  classical
  let P := compoundPoissonLaw μ_fin
  let _ := isProbabilityMeasure_compoundPoissonLaw μ_fin hμ
  let _ := isProbabilityMeasure_normalizedJumpMeasure μ_fin hμ
  let _ := isProbabilityMeasure_expMeasure hμ
  let _ := isProbabilityMeasure_nnrealExpMeasure hμ
  let E : ℕ → Set (CompoundPoissonSpace d) := fun n ↦
    {ω | poissonArrivalTime n ω ≤ 1 ∧ 1 < poissonArrivalTime (n + 1) ω ∧
      phaseVec (∑ j ∈ Finset.range n, (1 - poissonArrivalTime (j + 1) ω) • ω.2 j)
        (∑ j ∈ Finset.range n, ω.2 j) ∈ phaseCube r z}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
    (measurableSet_le (measurable_poissonArrivalTime n) measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_poissonArrivalTime (n + 1))).inter
        ((Measurable.phaseVec
          (Finset.measurable_fun_sum _ fun j _ ↦
            (measurable_const.sub (measurable_poissonArrivalTime (j + 1))).smul
              ((measurable_pi_apply j).comp measurable_snd))
          (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
          (measurableSet_phaseCube r z)))
  have hE_disj : Pairwise (Disjoint on E) := by
    intro m n hmn
    refine disjoint_left.2 fun ω hm hn ↦ ?_
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle := monotone_poissonArrivalTime ω (Nat.succ_le_of_lt hlt); linarith [hm.2.1, hn.1]
    · have hle := monotone_poissonArrivalTime ω (Nat.succ_le_of_lt hgt); linarith [hn.2.1, hm.1]
  have hae_eq : {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube r z} =ᵐ[P]
      ⋃ n : ℕ, E n := by
    filter_upwards [ae_tendsto_poissonArrivalTime_atTop μ_fin hμ] with ω hω
    simp only [mem_ofPred_eq, mem_iUnion, E]
    constructor
    · intro hkin
      refine ⟨poissonCount 1 ω, ((poissonCount_eq_iff hω zero_le_one).1 rfl).1,
        ((poissonCount_eq_iff hω zero_le_one).1 rfl).2, ?_⟩
      have hint := integral_compoundPoissonPath_zero_one_of_poissonCount_eq hω rfl
      have hvel : compoundPoissonPath 1 ω = ∑ j ∈ Finset.range (poissonCount 1 ω), ω.2 j := rfl
      simpa only [kineticPath_def, hint, hvel] using hkin
    · rintro ⟨n, h1, h2, hcube⟩
      have hcnt : poissonCount 1 ω = n := (poissonCount_eq_iff hω zero_le_one).2 ⟨h1, h2⟩
      have hint := integral_compoundPoissonPath_zero_one_of_poissonCount_eq hω hcnt
      have hvel : compoundPoissonPath 1 ω = ∑ j ∈ Finset.range n, ω.2 j := by
        rw [compoundPoissonPath_def, hcnt]; rfl
      simpa only [kineticPath_def, hint, hvel] using hcube
  have hprob_sum : P.real {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube r z} =
      ∑' n : ℕ, P.real (E n) := by
    rw [measureReal_def, measure_congr hae_eq, measure_iUnion hE_disj hE_meas,
      ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top P (E n))]
    rfl
  rw [hprob_sum]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero =>
      simp only [↓reduceIte]
      by_cases h0 : (0 : PhaseSpace d) ∈ phaseCube r z
      · rw [Set.indicator_of_mem h0]
        have hE0 : E 0 = (fun ω : CompoundPoissonSpace d ↦ (ω.1 0 : ℝ)) ⁻¹' Ioi 1 := by
          ext ω
          simp only [E, mem_ofPred_eq, mem_preimage, mem_Ioi, poissonArrivalTime_zero,
            zero_le_one, true_and, poissonArrivalTime_succ, zero_add, Finset.range_zero,
            Finset.sum_empty, phaseVec_zero_zero]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0⟩⟩
        have hmeas0 : Measurable (fun ω : CompoundPoissonSpace d ↦ (ω.1 0 : ℝ)) :=
          NNReal.continuous_coe.measurable.comp ((measurable_pi_apply 0).comp measurable_fst)
        rw [hE0, measureReal_def, ← Measure.map_apply hmeas0 measurableSet_Ioi,
          (hasLaw_interarrival_coe μ_fin hμ 0).map_eq, ← measureReal_def,
          measureReal_Ioi_expMeasure hμ 1]
        simp [lam]
      · rw [Set.indicator_of_notMem h0]
        have h0' : ¬ (‖phasePos z‖ ≤ r ∧ ‖phaseVel z‖ ≤ r) := by simpa [mem_phaseCube] using h0
        have hE0 : E 0 = ∅ := by ext ω; simp [E, h0']
        simp [hE0]
  | succ m =>
      let n := m + 1
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      let proj : CompoundPoissonSpace d → (Fin n → ℝ) × ℝ × (Fin n → Ed) := fun ω ↦
        (fun i : Fin n ↦ (ω.1 i.1 : ℝ), (ω.1 n : ℝ), fun i : Fin n ↦ ω.2 i.1)
      have hproj_meas : Measurable proj :=
        (measurable_pi_iff.2 fun i ↦ NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply i.1).comp measurable_fst)).prodMk
          ((NNReal.continuous_coe.measurable.comp
            ((measurable_pi_apply n).comp measurable_fst)).prodMk
            (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.1).comp measurable_snd))
      have hproj_law : HasLaw proj
          ((Measure.pi fun _ : Fin n ↦ expMeasure lam).prod
            ((expMeasure lam).prod (Measure.pi fun _ : Fin n ↦ μ))) P := by
        refine ⟨hproj_meas.aemeasurable, ?_⟩
        let P₁ := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure lam
        let P₂ := Measure.infinitePi fun _ : ℕ ↦ μ
        have hind_τ : iIndepFun
            (fun i : Fin (n + 1) ↦ fun ω : CompoundPoissonSpace d ↦ (ω.1 i.1 : ℝ)) P :=
          ((iIndepFun_interarrival μ_fin hμ).comp (fun _ (x : ℝ≥0) ↦ (x : ℝ))
            (fun _ ↦ NNReal.continuous_coe.measurable)).precomp Fin.val_injective
        have hpi_τ : HasLaw (fun ω : CompoundPoissonSpace d ↦ fun i : Fin (n + 1) ↦ (ω.1 i.1 : ℝ))
            (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure lam) P :=
          hind_τ.hasLaw_pi fun i ↦ hasLaw_interarrival_coe μ_fin hμ i.1
        have hsplit_τ : HasLaw (fun ω : CompoundPoissonSpace d ↦
            (fun i : Fin n ↦ (ω.1 i.1 : ℝ), (ω.1 n : ℝ)))
            ((Measure.pi fun _ : Fin n ↦ expMeasure lam).prod (expMeasure lam)) P := by
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
          have hsplit_mp : MeasurePreserving (Prod.swap ∘ (e : (Fin (n + 1) → ℝ) → _))
              (Measure.pi fun _ : Fin (n + 1) ↦ expMeasure lam)
              ((Measure.pi fun _ : Fin n ↦ expMeasure lam).prod (expMeasure lam)) :=
            Measure.measurePreserving_swap.comp
              (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ expMeasure lam) (Fin.last n))
          have hcomp_eq : (Prod.swap ∘ (e : (Fin (n + 1) → ℝ) → _)) ∘
              (fun ω : CompoundPoissonSpace d ↦ fun i : Fin (n + 1) ↦ (ω.1 i.1 : ℝ)) =
              fun ω : CompoundPoissonSpace d ↦ (fun i : Fin n ↦ (ω.1 i.1 : ℝ), (ω.1 n : ℝ)) := by
            funext ω
            refine Prod.ext (funext fun i ↦ ?_) ?_
            · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init]
            · simp [e, MeasurableEquiv.piFinSuccAbove]
          simpa only [hcomp_eq] using hsplit_mp.hasLaw.comp hpi_τ
        have hpi_ξ : HasLaw (fun w₂ : ℕ → Ed ↦ fun i : Fin n ↦ w₂ i.1)
            (Measure.pi fun _ : Fin n ↦ μ) P₂ :=
          ((TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ μ).precomp
            Fin.val_injective).hasLaw_pi fun i ↦
              (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i.1).hasLaw
        let f₁ : (ℕ → ℝ≥0) → (Fin n → ℝ) × ℝ := fun w₁ ↦
          (fun i : Fin n ↦ (w₁ i.1 : ℝ), (w₁ n : ℝ))
        let f₂ : (ℕ → Ed) → (Fin n → Ed) := fun w₂ ↦ fun i : Fin n ↦ w₂ i.1
        have hf₁_meas : Measurable f₁ :=
          (measurable_pi_iff.2 fun i ↦ NNReal.continuous_coe.measurable.comp
            (measurable_pi_apply i.1)).prodMk
            (NNReal.continuous_coe.measurable.comp (measurable_pi_apply n))
        have hf₂_meas : Measurable f₂ := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
        have hf₁_map : P₁.map f₁ =
            (Measure.pi fun _ : Fin n ↦ expMeasure lam).prod (expMeasure lam) := by
          have hP_eq : P = P₁.prod P₂ := rfl
          have hfst_map : P.map (f₁ ∘ Prod.fst) = P₁.map f₁ := by
            rw [hP_eq, ← Measure.map_map hf₁_meas measurable_fst, Measure.map_fst_prod]; simp
          rw [← hfst_map]; exact hsplit_τ.map_eq
        have hmap_prod : P.map (Prod.map f₁ f₂) =
            ((Measure.pi fun _ : Fin n ↦ expMeasure lam).prod (expMeasure lam)).prod
              (Measure.pi fun _ : Fin n ↦ μ) := by
          have hP_eq : P = P₁.prod P₂ := rfl
          rw [hP_eq, ← Measure.map_prod_map P₁ P₂ hf₁_meas hf₂_meas, hf₁_map, hpi_ξ.map_eq]
        let assoc : ((Fin n → ℝ) × ℝ) × (Fin n → Ed) → (Fin n → ℝ) × ℝ × (Fin n → Ed) :=
          fun p ↦ (p.1.1, p.1.2, p.2)
        have hassoc_meas : Measurable assoc :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        have hproj_eq : proj = assoc ∘ Prod.map f₁ f₂ := by ext ω <;> rfl
        have hassoc_map :
            (((Measure.pi fun _ : Fin n ↦ expMeasure lam).prod (expMeasure lam)).prod
              (Measure.pi fun _ : Fin n ↦ μ)).map assoc =
            (Measure.pi fun _ : Fin n ↦ expMeasure lam).prod
              ((expMeasure lam).prod (Measure.pi fun _ : Fin n ↦ μ)) := by
          refine Measure.ext_prod fun {s t} hs ht ↦ ?_
          rw [Measure.map_apply hassoc_meas (hs.prod ht), Measure.prod_prod]
          have hpre_rect : assoc ⁻¹' (s ×ˢ t) =
              {p : ((Fin n → ℝ) × ℝ) × (Fin n → Ed) | p.1.1 ∈ s ∧ (p.1.2, p.2) ∈ t} := by
            ext p; rfl
          have hset_meas : MeasurableSet
              {p : ((Fin n → ℝ) × ℝ) × (Fin n → Ed) | p.1.1 ∈ s ∧ (p.1.2, p.2) ∈ t} :=
            hpre_rect ▸ hassoc_meas (hs.prod ht)
          rw [hpre_rect, Measure.prod_apply hset_meas, Measure.prod_apply ht]
          have hmeas_fn : Measurable fun q : (Fin n → ℝ) × ℝ ↦
              (Measure.pi fun _ : Fin n ↦ μ) (Prod.mk q ⁻¹'
                {p : ((Fin n → ℝ) × ℝ) × (Fin n → Ed) | p.1.1 ∈ s ∧ (p.1.2, p.2) ∈ t}) :=
            measurable_measure_prodMk_left hset_meas
          rw [lintegral_prod _ hmeas_fn.aemeasurable]
          have hinner : ∀ u : Fin n → ℝ,
              ∫⁻ r : ℝ, (Measure.pi fun _ : Fin n ↦ μ) (Prod.mk (u, r) ⁻¹'
                {p : ((Fin n → ℝ) × ℝ) × (Fin n → Ed) | p.1.1 ∈ s ∧ (p.1.2, p.2) ∈ t})
                ∂expMeasure lam =
              s.indicator (fun _ ↦ ∫⁻ r : ℝ,
                (Measure.pi fun _ : Fin n ↦ μ) (Prod.mk r ⁻¹' t) ∂expMeasure lam) u := by
            intro u
            by_cases hu : u ∈ s
            · have hset_eq : ∀ r : ℝ, (Prod.mk (u, r) ⁻¹'
                  {p : ((Fin n → ℝ) × ℝ) × (Fin n → Ed) | p.1.1 ∈ s ∧ (p.1.2, p.2) ∈ t}) =
                  Prod.mk r ⁻¹' t := fun r ↦ by ext y; simp [hu]
              simp [hu, hset_eq]
            · have hset_eq : ∀ r : ℝ, (Prod.mk (u, r) ⁻¹'
                  {p : ((Fin n → ℝ) × ℝ) × (Fin n → Ed) | p.1.1 ∈ s ∧ (p.1.2, p.2) ∈ t}) = ∅ :=
                fun r ↦ by ext y; simp [hu]
              simp [hu, hset_eq]
          simp_rw [hinner]
          rw [lintegral_indicator hs, setLIntegral_const, mul_comm]
        rw [hproj_eq, ← Measure.map_map hassoc_meas (hf₁_meas.prodMap hf₂_meas), hmap_prod,
          hassoc_map]
      let B_set : Set ((Fin n → ℝ) × ℝ × (Fin n → Ed)) :=
        {p | (∑ i : Fin n, p.1 i) ≤ 1 ∧ 1 < (∑ i : Fin n, p.1 i) + p.2.1 ∧
          phaseVec (∑ j : Fin n, (1 - ∑ i ∈ Finset.univ.filter (· ≤ j), p.1 i) • p.2.2 j)
            (∑ j : Fin n, p.2.2 j) ∈ phaseCube r z}
      have hB_meas : MeasurableSet B_set := by
        have hm1 : MeasurableSet {p : (Fin n → ℝ) × ℝ × (Fin n → Ed) | (∑ i : Fin n, p.1 i) ≤ 1} :=
          measurableSet_le (Finset.measurable_fun_sum _ fun i _ ↦
            (measurable_pi_apply i).comp measurable_fst) measurable_const
        have hm2 : MeasurableSet {p : (Fin n → ℝ) × ℝ × (Fin n → Ed) |
            1 < (∑ i : Fin n, p.1 i) + p.2.1} :=
          measurableSet_lt measurable_const ((Finset.measurable_fun_sum _ fun i _ ↦
            (measurable_pi_apply i).comp measurable_fst).add (measurable_fst.comp measurable_snd))
        have hm3 : Measurable fun p : (Fin n → ℝ) × ℝ × (Fin n → Ed) ↦
            phaseVec (∑ j : Fin n, (1 - ∑ i ∈ Finset.univ.filter (· ≤ j), p.1 i) • p.2.2 j)
              (∑ j : Fin n, p.2.2 j) :=
          Measurable.phaseVec
            (Finset.measurable_fun_sum _ fun j _ ↦
              (measurable_const.sub (Finset.measurable_fun_sum _ fun i _ ↦
                (measurable_pi_apply i).comp measurable_fst)).smul
                ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
            (Finset.measurable_fun_sum _ fun j _ ↦
              (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
        exact hm1.inter (hm2.inter (hm3 (measurableSet_phaseCube r z)))
      have hEn_pre : E n = proj ⁻¹' B_set := by
        ext ω
        have hsum_n : poissonArrivalTime n ω = ∑ i : Fin n, (ω.1 i.1 : ℝ) := by
          rw [poissonArrivalTime_def, ← Fin.sum_univ_eq_sum_range]
        have hsum_j : ∀ j : Fin n,
            poissonArrivalTime (j.1 + 1) ω =
              ∑ i ∈ Finset.univ.filter (· ≤ j), (ω.1 i.1 : ℝ) := by
          intro j
          rw [poissonArrivalTime_def]
          refine (Finset.sum_nbij (fun i : Fin n ↦ i.1) ?_ ?_ ?_ ?_).symm
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
            exact Finset.mem_range.2 (Nat.lt_succ_of_le hi)
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro k hk
            have hk_lt : k < n := (Finset.mem_range.1 hk).trans_le (Nat.succ_le_of_lt j.2)
            refine ⟨⟨k, hk_lt⟩, ?_, rfl⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
            exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          · intro _ _; rfl
        have hjump_n : ∑ j ∈ Finset.range n, ω.2 j = ∑ j : Fin n, ω.2 j.1 :=
          (Fin.sum_univ_eq_sum_range (fun j ↦ ω.2 j) n).symm
        have hpos_n : ∑ j ∈ Finset.range n, (1 - poissonArrivalTime (j + 1) ω) • ω.2 j =
            ∑ j : Fin n, (1 - ∑ i ∈ Finset.univ.filter (· ≤ j), (ω.1 i.1 : ℝ)) • ω.2 j.1 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hsum_j j]
        simp only [E, B_set, proj, mem_preimage, mem_ofPred_eq, hjump_n]
        rw [poissonArrivalTime_succ n ω, hsum_n, hpos_n]
      let Q_law : Measure ((Fin n → ℝ) × ℝ × (Fin n → Ed)) :=
        (Measure.pi fun _ : Fin n ↦ expMeasure lam).prod
          ((expMeasure lam).prod (Measure.pi fun _ : Fin n ↦ μ))
      have hreal_B : P.real (E n) = ∫ p, B_set.indicator (fun _ ↦ (1 : ℝ)) p ∂Q_law := by
        rw [hEn_pre, measureReal_def, ← Measure.map_apply hproj_meas hB_meas, hproj_law.map_eq,
          integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      rw [hreal_B]
      have hint_B : Integrable (B_set.indicator (fun _ ↦ (1 : ℝ))) Q_law :=
        (integrable_const (1 : ℝ)).indicator hB_meas
      rw [integral_prod _ hint_B]
      have hinner_eval : ∀ t : Fin n → ℝ,
          (∫ q : ℝ × (Fin n → Ed), B_set.indicator (fun _ ↦ (1 : ℝ)) (t, q)
            ∂((expMeasure lam).prod (Measure.pi fun _ : Fin n ↦ μ))) =
          (if (∑ i : Fin n, t i) ≤ 1 then Real.exp (-(lam * (1 - ∑ i : Fin n, t i))) else 0) *
            cubeJumpMarginal μ r z n (fun j ↦ 1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i) := by
        intro t
        have hint_q : Integrable
            (fun q : ℝ × (Fin n → Ed) ↦ B_set.indicator (fun _ ↦ (1 : ℝ)) (t, q))
            ((expMeasure lam).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
          (integrable_const (1 : ℝ)).indicator
            (hB_meas.preimage (measurable_const.prodMk measurable_id))
        rw [integral_prod _ hint_q]
        by_cases ht_sum : (∑ i : Fin n, t i) ≤ 1
        · simp only [ht_sum, ↓reduceIte]
          have hfactor : ∀ t_last : ℝ,
              (∫ y : Fin n → Ed, B_set.indicator (fun _ ↦ (1 : ℝ)) (t, t_last, y)
                ∂(Measure.pi fun _ : Fin n ↦ μ)) =
              (if 1 - ∑ i : Fin n, t i < t_last then (1 : ℝ) else 0) *
                cubeJumpMarginal μ r z n (fun j ↦ 1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i) := by
            intro t_last
            by_cases hlast : 1 - ∑ i : Fin n, t i < t_last
            · simp only [hlast, ↓reduceIte, one_mul]
              dsimp [cubeJumpMarginal, cubeJumpIndicator]
              refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              dsimp only
              have hcond : (t, t_last, y) ∈ B_set ↔
                  (∑ j : Fin n, (1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i) • y j) ∈
                    closedBall (phasePos z) r ∧
                  (∑ j : Fin n, y j) ∈ closedBall (phaseVel z) r := by
                simp only [B_set, mem_ofPred_eq, ht_sum, true_and, mem_phaseCube, phasePos_phaseVec,
                  phaseVel_phaseVec, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
                exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by linarith, h⟩⟩
              by_cases hc : (∑ j : Fin n, (1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i) • y j) ∈
                    closedBall (phasePos z) r ∧
                  (∑ j : Fin n, y j) ∈ closedBall (phaseVel z) r
              · rw [Set.indicator_of_mem (hcond.2 hc), Set.indicator_of_mem hc]
              · rw [Set.indicator_of_notMem (fun h ↦ hc (hcond.1 h)), Set.indicator_of_notMem hc]
            · simp only [hlast, ↓reduceIte, zero_mul]
              have hnot_all : ∀ y : Fin n → Ed, (t, t_last, y) ∉ B_set := fun y h ↦
                hlast (by simp only [B_set, mem_ofPred_eq] at h; linarith [h.2.1])
              simp [hnot_all]
          simp_rw [hfactor, integral_mul_const]
          have hIoi_int : (∫ t_last : ℝ, if 1 - ∑ i : Fin n, t i < t_last then (1 : ℝ) else 0
              ∂(expMeasure lam)) = Real.exp (-(lam * (1 - ∑ i : Fin n, t i))) := by
            have heq_ind : (fun t_last : ℝ ↦ if 1 - ∑ i : Fin n, t i < t_last then (1 : ℝ) else 0) =
                (Ioi (1 - ∑ i : Fin n, t i)).indicator (fun _ ↦ (1 : ℝ)) := by
              ext t_last; simp [Set.indicator]
            rw [heq_ind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
              mul_one]
            change (expMeasure (μ_fin.real univ)).real (Ioi (1 - ∑ i : Fin n, t i)) = _
            rw [measureReal_Ioi_expMeasure hμ (1 - ∑ i : Fin n, t i),
              ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonneg.2 ht_sum) h]
          rw [hIoi_int]
        · simp only [ht_sum, ↓reduceIte, zero_mul]
          refine integral_eq_zero_of_ae (ae_of_all _ fun t_last ↦ ?_)
          have hnot_all : ∀ y : Fin n → Ed, (t, t_last, y) ∉ B_set := fun y h ↦
            ht_sum (by simp only [B_set, mem_ofPred_eq] at h; exact h.1)
          simp [hnot_all]
      simp_rw [hinner_eval]
      have hpi_exp : (Measure.pi fun _ : Fin n ↦ expMeasure lam) =
          (volume : Measure (Fin n → ℝ)).withDensity
            (fun t ↦ ∏ i : Fin n, exponentialPDF lam (t i)) := by
        rw [show (fun _ : Fin n ↦ expMeasure lam) =
          fun _ : Fin n ↦ (volume : Measure ℝ).withDensity (exponentialPDF lam) from
          funext fun _ ↦ expMeasure_eq_withDensity lam]
        exact @TauCeti.pi_withDensity _ _ _ _ (fun _ : Fin n ↦ (volume : Measure ℝ)) _ _
          (fun _ ↦ (measurable_exponentialPDFReal lam).ennreal_ofReal)
          (fun _ ↦ by rw [← expMeasure_eq_withDensity lam]; infer_instance)
      have hmeas_prod_pdf :
          Measurable (fun t : Fin n → ℝ ↦ ∏ i : Fin n, exponentialPDF lam (t i)) :=
        Finset.measurable_prod _ fun i _ ↦
          ((measurable_exponentialPDFReal lam).ennreal_ofReal).comp (measurable_pi_apply i)
      rw [hpi_exp, integral_withDensity_eq_integral_toReal_smul hmeas_prod_pdf
        (ae_of_all _ fun t ↦ ENNReal.prod_lt_top fun i _ ↦ ENNReal.ofReal_lt_top)]
      let S_simp : Set (Fin n → ℝ) := {t : Fin n → ℝ | (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1}
      have hS_meas : MeasurableSet S_simp := by
        change MeasurableSet ({t : Fin n → ℝ | ∀ i, 0 ≤ t i} ∩ {t : Fin n → ℝ | ∑ i, t i ≤ 1})
        rw [show {t : Fin n → ℝ | ∀ i, 0 ≤ t i} =
          ⋂ i : Fin n, {t : Fin n → ℝ | 0 ≤ t i} by ext t; simp [mem_ofPred_eq]]
        exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const
          (measurable_pi_apply i)).inter
          (measurableSet_le (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i)
            measurable_const)
      have hintegrand_eq : (fun t : Fin n → ℝ ↦
          (∏ i : Fin n, exponentialPDF lam (t i)).toReal •
            ((if (∑ i : Fin n, t i) ≤ 1 then Real.exp (-(lam * (1 - ∑ i : Fin n, t i))) else 0) *
              cubeJumpMarginal μ r z n (fun j ↦ 1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i))) =
          S_simp.indicator fun t ↦
            (lam ^ n * Real.exp (-lam)) *
              cubeJumpMarginal μ r z n (fun j ↦ 1 - ∑ i ∈ Finset.univ.filter (· ≤ j), t i) := by
        ext t
        by_cases ht : t ∈ S_simp
        · rw [Set.indicator_of_mem ht]
          rcases ht with ⟨ht_nonneg, ht_sum⟩
          have hpdf : (∏ i : Fin n, exponentialPDF lam (t i)).toReal =
              lam ^ n * Real.exp (-(lam * ∑ i : Fin n, t i)) := by
            rw [ENNReal.toReal_prod]
            have hterm : ∀ i : Fin n, (exponentialPDF lam (t i)).toReal =
                lam * Real.exp (-(lam * t i)) := fun i ↦ by
              rw [exponentialPDF_of_nonneg (ht_nonneg i), ENNReal.toReal_ofReal (by positivity)]
            simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
          rw [smul_eq_mul, hpdf, ite_eq_left_iff.mpr fun h ↦ absurd ht_sum h, ← mul_assoc,
            mul_assoc (lam ^ n), ← Real.exp_add]
          congr 3; ring
        · rw [Set.indicator_of_notMem ht]
          simp only [S_simp, mem_ofPred_eq, not_and_or, not_forall, not_le] at ht
          rcases ht with ⟨i, hi⟩ | hsum_gt
          · have h0 : (exponentialPDF lam (t i)).toReal = 0 := by simp [exponentialPDF_of_neg hi]
            simp [Finset.prod_eq_zero (f := fun j ↦ (exponentialPDF lam (t j)).toReal)
              (Finset.mem_univ i) h0]
          · simp [not_le.2 hsum_gt]
      have hset_ind : ∀ (s : Fin n → ℝ) (y : Fin n → Ed),
          cubeJumpIndicator r z n s y =
            ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
              ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) y :=
        fun s y ↦ by simp [cubeJumpIndicator, Set.indicator_apply]
      rw [hintegrand_eq, integral_indicator hS_meas, integral_const_mul,
        simplex_integral_eq_symm_cube n (measurable_cubeJumpMarginal μ r z n)
          (cubeJumpMarginal_comp_perm μ r z n) (cubeJumpMarginal_nonneg μ r z n)
          (cubeJumpMarginal_le_one μ r z n)]
      simp_rw [cubeJumpMarginal, hset_ind]; ring
end ArrivalIntegralAndCubeSeries
end Papers.arxiv_2410_18614
