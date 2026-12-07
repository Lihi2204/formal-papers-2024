module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v2), https://arxiv.org/abs/2412.14777v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import TauCeti.Probability.Process.HittingTime

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimIto
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.Stopping

/-!
# Hitting-Time Helpers and Finite-Time Boundary Absorption via Binary Entropy

General hitting-time invariance, monotonicity, pathwise stopping bounds, and finite-time
boundary absorption in expected time $\le 2 \log 2$ (via Mathlib's binary Shannon entropy
`Real.binEntropy` as a Lyapunov function on $[0, 1]$) for continuous $[0, 1]$-valued
zero-drift Brownian local Itô diffusions with variance rate
$d\langle Y \rangle_t = Y_t (1 - Y_t)\, dt$ on $(0, 1)$.

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14777.hittingAfter_ae_eq_of_indist`,
  `Papers.arxiv_2412_14777.stoppedValue_hittingAfter_ae_eq_of_indist`,
  `Papers.arxiv_2412_14777.hittingAfter_anti_set`: indistinguishability invariance and
  antitonicity of `MeasureTheory.hittingAfter`.
* `Papers.arxiv_2412_14777.isClosed_Iic_union_Ici`,
  `Papers.arxiv_2412_14777.isClosed_pair_zero_one`,
  `Papers.arxiv_2412_14777.mem_Icc_of_le_hittingAfter_Iic_union_Ici`,
  `Papers.arxiv_2412_14777.stoppedProcess_mem_Icc_of_hittingAfter_of_continuous`: closedness
  of exit sets and interval trapping for continuous paths up to exit from
  $(\varepsilon, 1 - \varepsilon)$.
* `Papers.arxiv_2412_14777.withTopNNRealToENNReal`,
  `Papers.arxiv_2412_14777.lintegral_hittingAfter_exit_le_of_multiLocalIto`,
  `Papers.arxiv_2412_14777.ae_ne_top_hittingAfter_boundary_of_multiLocalIto`: expected exit-time
  bound $\le 2 \log 2$ and almost-sure finite-time absorption at $\{0, 1\}$ using
  `Real.binEntropy`.
-/

public section

namespace Papers.arxiv_2412_14777

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### Section 1: Hitting-time indistinguishability, monotonicity, and exit trapping -/

section HittingTimeHelpers

/-- Indistinguishable processes have almost-surely equal `hittingAfter` times. -/
theorem hittingAfter_ae_eq_of_indist {ι Ω β : Type*} [Preorder ι] [InfSet ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → β}
    (hXY : X ≡ᵐ[P] Y) (s : Set β) (a : ι) :
    hittingAfter X s a =ᵐ[P] hittingAfter Y s a :=
  hXY.mono fun ω hω ↦ by
    simp only [hittingAfter_def]
    have hset : {i | a ≤ i ∧ X i ω ∈ s} = {i | a ≤ i ∧ Y i ω ∈ s} := by
      ext i; simp only [Set.mem_ofPred_eq, hω i]
    have hex : (∃ j, a ≤ j ∧ X j ω ∈ s) ↔ (∃ j, a ≤ j ∧ Y j ω ∈ s) :=
      exists_congr fun j ↦ by rw [hω j]
    split_ifs with h1 h2 h2
    · rw [hset]
    · exact (h2 (hex.mp h1)).elim
    · exact (h1 (hex.mpr h2)).elim
    · rfl

/-- Indistinguishable processes have almost-surely equal `stoppedValue` at `hittingAfter`. -/
theorem stoppedValue_hittingAfter_ae_eq_of_indist {ι Ω β : Type*} [Preorder ι] [InfSet ι]
    [Nonempty ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : ι → Ω → β}
    (hXY : X ≡ᵐ[P] Y) (s : Set β) (a : ι) :
    stoppedValue X (hittingAfter X s a) =ᵐ[P] stoppedValue Y (hittingAfter Y s a) := by
  filter_upwards [hXY] with ω hω
  have hhit : hittingAfter X s a ω = hittingAfter Y s a ω := by
    simp only [hittingAfter_def]
    have hset : {i | a ≤ i ∧ X i ω ∈ s} = {i | a ≤ i ∧ Y i ω ∈ s} := by
      ext i; simp only [Set.mem_ofPred_eq, hω i]
    have hex : (∃ j, a ≤ j ∧ X j ω ∈ s) ↔ (∃ j, a ≤ j ∧ Y j ω ∈ s) :=
      exists_congr fun j ↦ by rw [hω j]
    split_ifs with h1 h2 h2
    · rw [hset]
    · exact (h2 (hex.mp h1)).elim
    · exact (h1 (hex.mpr h2)).elim
    · rfl
  simp only [stoppedValue, hhit, hω]

/-- `hittingAfter` is antitone with respect to the target set. -/
theorem hittingAfter_anti_set {ι Ω β : Type*} [ConditionallyCompleteLinearOrder ι]
    {X : ι → Ω → β} {s₁ s₂ : Set β} (h : s₁ ⊆ s₂) {a : ι} {ω : Ω} :
    hittingAfter X s₂ a ω ≤ hittingAfter X s₁ a ω :=
  hittingAfter_anti X a h ω

/-- The union `Set.Iic a ∪ Set.Ici b` is closed in `ℝ`. -/
theorem isClosed_Iic_union_Ici (a b : ℝ) : IsClosed (Set.Iic a ∪ Set.Ici b) :=
  isClosed_Iic.union isClosed_Ici

/-- The two-point boundary `{(0 : ℝ), 1}` is closed in `ℝ`. -/
theorem isClosed_pair_zero_one : IsClosed ({(0 : ℝ), 1} : Set ℝ) :=
  ((Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)).isClosed

/-- A continuous path starting in `(ε, 1 - ε)` remains in `[ε, 1 - ε]` up to and including its
first hit of `(-∞, ε] ∪ [1 - ε, ∞)`. -/
theorem mem_Icc_of_le_hittingAfter_Iic_union_Ici {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {ε : ℝ} (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω ∈ Set.Ioo ε (1 - ε))
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ hittingAfter X (Set.Iic ε ∪ Set.Ici (1 - ε)) 0 ω) :
    X u ω ∈ Set.Icc ε (1 - ε) := by
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨v, hv, hv_eq⟩ := intermediate_value_Icc' (zero_le : 0 ≤ u) hc.continuousOn
      ⟨hlt.le, h0.1.le⟩
    have hv_val : X v ω = ε := hv_eq
    have hvu : v < u := lt_of_le_of_ne hv.2 fun hvu_eq ↦ by
      rw [← hvu_eq, hv_val] at hlt
      exact lt_irrefl ε hlt
    have hhit : hittingAfter X (Set.Iic ε ∪ Set.Ici (1 - ε)) 0 ω ≤ v :=
      hittingAfter_le_of_mem hv.1 (Or.inl (hv_val ▸ le_rfl))
    exact (WithTop.coe_lt_coe.mpr hvu).not_ge (hu.trans hhit)
  · by_contra hgt
    rw [not_le] at hgt
    obtain ⟨v, hv, hv_eq⟩ := intermediate_value_Icc (zero_le : 0 ≤ u) hc.continuousOn
      ⟨h0.2.le, hgt.le⟩
    have hv_val : X v ω = 1 - ε := hv_eq
    have hvu : v < u := lt_of_le_of_ne hv.2 fun hvu_eq ↦ by
      rw [← hvu_eq, hv_val] at hgt
      exact lt_irrefl (1 - ε) hgt
    have hhit : hittingAfter X (Set.Iic ε ∪ Set.Ici (1 - ε)) 0 ω ≤ v :=
      hittingAfter_le_of_mem hv.1 (Or.inr (hv_val ▸ le_rfl))
    exact (WithTop.coe_lt_coe.mpr hvu).not_ge (hu.trans hhit)

/-- Stopping a continuous path starting in `(ε, 1 - ε)` at its first hit of
`(-∞, ε] ∪ [1 - ε, ∞)` keeps the stopped process inside `[ε, 1 - ε]` at all times. -/
theorem stoppedProcess_mem_Icc_of_hittingAfter_of_continuous {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {ω : Ω} {ε : ℝ} (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω ∈ Set.Ioo ε (1 - ε))
    (t : ℝ≥0) :
    stoppedProcess X (hittingAfter X (Set.Iic ε ∪ Set.Ici (1 - ε)) 0) t ω ∈
      Set.Icc ε (1 - ε) := by
  let τ := hittingAfter X (Set.Iic ε ∪ Set.Ici (1 - ε)) 0
  by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le ht]
    exact mem_Icc_of_le_hittingAfter_Iic_union_Ici hc h0 ht
  · have hfin : τ ω ≠ ⊤ := ne_top_of_lt (lt_of_not_ge ht)
    obtain ⟨u, hu_eq, _, _⟩ := (isClosed_Iic_union_Ici ε (1 - ε)).exists_hittingAfter_eq hc hfin
    have hτ_eq : τ ω = u := hu_eq
    rw [stoppedProcess_eq_of_ge (le_of_not_ge ht), hτ_eq]
    exact mem_Icc_of_le_hittingAfter_Iic_union_Ici hc h0 (le_of_eq hu_eq.symm)

end HittingTimeHelpers

/-! ### Section 2: `WithTop ℝ≥0 → ℝ≥0∞` conversion and finite-time boundary absorption -/

section BoundaryAbsorption

/-- Canonical conversion from `WithTop ℝ≥0` to `ℝ≥0∞`. -/
def withTopNNRealToENNReal (t : WithTop ℝ≥0) : ℝ≥0∞ :=
  WithTop.recTopCoe ⊤ (fun s : ℝ≥0 ↦ (s : ℝ≥0∞)) t

@[simp]
theorem withTopNNRealToENNReal_top : withTopNNRealToENNReal ⊤ = ⊤ := by
  unfold withTopNNRealToENNReal
  rfl

@[norm_cast]
theorem withTopNNRealToENNReal_coe (s : ℝ≥0) :
    withTopNNRealToENNReal (s : WithTop ℝ≥0) = (s : ℝ≥0∞) := by
  unfold withTopNNRealToENNReal
  rfl

@[simp]
theorem withTopNNRealToENNReal_eq_top_iff {t : WithTop ℝ≥0} :
    withTopNNRealToENNReal t = ⊤ ↔ t = ⊤ := by
  rcases eq_or_ne t ⊤ with rfl | ht
  · simp
  · obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp ht
    simp only [withTopNNRealToENNReal_coe, ENNReal.coe_ne_top, WithTop.coe_ne_top]

/-- `withTopNNRealToENNReal` is monotone. -/
@[gcongr]
theorem withTopNNRealToENNReal_mono : Monotone withTopNNRealToENNReal := by
  intro a b hab
  cases a with
  | top =>
    rw [top_le_iff.mp hab]
  | coe sa =>
    cases b with
    | top => simp
    | coe sb =>
      simp only [withTopNNRealToENNReal_coe, ENNReal.coe_le_coe]
      exact WithTop.coe_le_coe.mp hab

/-- `withTopNNRealToENNReal` is measurable. -/
@[fun_prop]
theorem measurable_withTopNNRealToENNReal : Measurable withTopNNRealToENNReal :=
  WithTop.measurable_of_measurable_comp_coe ENNReal.continuous_coe.measurable

private lemma contDiffOn_binEntropy : ContDiffOn ℝ 2 Real.binEntropy (Set.Ioo 0 1) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub', Real.negMulLog_def]
  have hlog1 : ContDiffOn ℝ 2 (fun y : ℝ ↦ Real.log y) (Set.Ioo 0 1) :=
    contDiffOn_id.log fun y hy ↦ hy.1.ne'
  have hlog2 : ContDiffOn ℝ 2 (fun y : ℝ ↦ Real.log (1 - y)) (Set.Ioo 0 1) :=
    (contDiffOn_const.sub contDiffOn_id).log fun y hy ↦ sub_ne_zero.mpr hy.2.ne'
  exact (contDiffOn_id.neg.mul hlog1).add ((contDiffOn_const.sub contDiffOn_id).neg.mul hlog2)

private lemma binEntropy_pi_fderiv {x : Unit → ℝ} (hx : x () ∈ Set.Ioo 0 1) (v : Unit → ℝ) :
    fderiv ℝ (fun z : Unit → ℝ ↦ Real.binEntropy (z ())) x v =
      deriv Real.binEntropy (x ()) * v () := by
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have hd := (Real.hasDerivAt_binEntropy hx.1.ne' hx.2.ne).comp_hasFDerivAt x p.hasFDerivAt
  change fderiv ℝ (Real.binEntropy ∘ p) x v = _
  rw [hd.fderiv]
  simp [p, smul_eq_mul, Real.deriv_binEntropy]

private lemma binEntropy_pi_fderiv2 {x : Unit → ℝ} (hx : x () ∈ Set.Ioo 0 1)
    (v w : Unit → ℝ) :
    fderiv ℝ (fderiv ℝ (fun z : Unit → ℝ ↦ Real.binEntropy (z ()))) x v w =
      deriv (deriv Real.binEntropy) (x ()) * v () * w () := by
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  let F : (Unit → ℝ) → ℝ := fun z ↦ Real.binEntropy (z ())
  let g : (Unit → ℝ) → ((Unit → ℝ) →L[ℝ] ℝ) := fun z ↦ (deriv Real.binEntropy (z ())) • p
  have hev : fderiv ℝ F =ᶠ[𝓝 x] g := by
    have hopen : IsOpen {z : Unit → ℝ | z () ∈ Set.Ioo 0 1} :=
      isOpen_Ioo.preimage (continuous_apply ())
    refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz ↦ ?_
    ext u
    simp only [g, smul_apply, smul_eq_mul, p, ContinuousLinearMap.proj_apply]
    exact binEntropy_pi_fderiv hz u
  have h1mx : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) (x ()) :=
    (hasDerivAt_const (x ()) 1).sub (hasDerivAt_id (x ()))
  have hderiv_at : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t) - Real.log t)
      ((0 - 1) / (1 - x ()) - (x ())⁻¹) (x ()) :=
    (h1mx.log (sub_ne_zero.mpr hx.2.ne')).sub (Real.hasDerivAt_log hx.1.ne')
  have hder_bin : HasDerivAt (deriv Real.binEntropy) (deriv (deriv Real.binEntropy) (x ()))
      (x ()) := by
    have hd2 : deriv (deriv Real.binEntropy) (x ()) = -1 / (x () * (1 - x ())) := by
      change deriv^[2] Real.binEntropy (x ()) = _
      exact Real.deriv2_binEntropy
    rw [hd2, show deriv Real.binEntropy = fun t : ℝ ↦ Real.log (1 - t) - Real.log t from
      funext Real.deriv_binEntropy]
    convert hderiv_at using 1
    have hx0 : x () ≠ 0 := hx.1.ne'
    have hx1 : 1 - x () ≠ 0 := sub_ne_zero.mpr hx.2.ne'
    field_simp
    ring
  have hcomp : HasFDerivAt (deriv Real.binEntropy ∘ p)
      ((deriv (deriv Real.binEntropy) (x ())) • p) x :=
    HasDerivAt.comp_hasFDerivAt x hder_bin p.hasFDerivAt
  have hg : HasFDerivAt g (((deriv (deriv Real.binEntropy) (x ())) • p).smulRight p) x :=
    hcomp.smul_const p
  rw [hev.fderiv_eq, hg.fderiv]
  simp [p, smul_eq_mul]

private lemma ae_min_top_eq_ofReal_untopA {Ω : Type*} (τ : Ω → WithTop ℝ≥0) (N : ℕ) (ω : Ω) :
    ENNReal.ofReal ((min ((N : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA : ℝ) =
      min (N : ℝ≥0∞) (withTopNNRealToENNReal (τ ω)) := by
  cases h : τ ω with
  | top =>
    have hcoe : ((min ((N : ℝ≥0) : WithTop ℝ≥0) ⊤).untopA : ℝ) = (N : ℝ) := by
      rw [min_top_right]
      rfl
    rw [hcoe, ENNReal.ofReal_natCast, withTopNNRealToENNReal_top, min_top_right]
  | coe u =>
    have hcoe : ((min ((N : ℝ≥0) : WithTop ℝ≥0) (u : WithTop ℝ≥0)).untopA : ℝ) =
        ((min (N : ℝ≥0) u : ℝ≥0) : ℝ) := by
      rw [← WithTop.coe_min]
      rfl
    rw [hcoe, ENNReal.ofReal_coe_nnreal, withTopNNRealToENNReal_coe]
    rcases le_total (N : ℝ≥0) u with hNu | huN
    · rw [min_eq_left hNu, ENNReal.coe_natCast, min_eq_left (by exact_mod_cast hNu)]
    · rw [min_eq_right huN, min_eq_right (by exact_mod_cast huN)]

private lemma brownianIntegrable_of_isStronglyPredictable_ae_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyPredictable ℱ F)
    (C : ℝ) (hC : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |F t ω| ≤ C) :
    BrownianIntegrable ℱ P F := by
  refine ⟨hF, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound (hF.mono ℱ.predictable_le_prod).aestronglyMeasurable C ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hC] with p hp
  rw [Real.norm_eq_abs]
  exact hp p.1

private lemma lintegral_hittingAfter_exit_bound_aux
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Y : ℝ≥0 → Ω → ℝ} (hY_ad : Adapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    {σ : ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hY_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = Y 0 ω + multiLocalItoIntegral hB σ t ω)
    (hσ_sq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      Y s ω ∈ Set.Ioo (0 : ℝ) 1 → ∑ i : ι, (σ i s ω) ^ 2 = Y s ω * (1 - Y s ω))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hτ : IsStoppingTime ℱ (hittingAfter Y (Set.Iic ε ∪ Set.Ici (1 - ε)) 0))
    (T : ℝ≥0) :
    ∫ ω, ((min (T : WithTop ℝ≥0)
      (hittingAfter Y (Set.Iic ε ∪ Set.Ici (1 - ε)) 0 ω)).untopA : ℝ) ∂P ≤
      2 * Real.log 2 := by
  have := hB.isProbabilityMeasure
  let τ := hittingAfter Y (Set.Iic ε ∪ Set.Ici (1 - ε)) 0
  let A : Set Ω := {ω | Y 0 ω ∈ Set.Ioo ε (1 - ε)}
  have hA_meas : MeasurableSet[ℱ 0] A := (hY_ad 0) isOpen_Ioo.measurableSet
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ A then stoppedProcess Y τ t ω else (1 / 2 : ℝ)
  let σ_cut : ι → ℝ≥0 → Ω → ℝ :=
    fun i s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then σ i s ω else 0
  let σZ : ι → ℝ≥0 → Ω → ℝ :=
    fun i s ω ↦ if ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω then σ i s ω else 0
  have hZ_cont : ∀ ω, Continuous (fun t ↦ Z t ω) := fun ω ↦ by
    by_cases hω : ω ∈ A
    · simpa [Z, hω] using continuous_stoppedProcess (hY_cont ω) τ
    · simpa [Z, hω] using continuous_const
  have hZ_sa : StronglyAdapted ℱ Z := by
    have hstop_sa : StronglyAdapted ℱ (stoppedProcess Y τ) :=
      hY_ad.stronglyAdapted.stoppedProcess hY_cont hτ
    intro t
    have hAt : MeasurableSet[ℱ t] A := ℱ.mono (bot_le : 0 ≤ t) A hA_meas
    exact (hstop_sa t).ite hAt stronglyMeasurable_const
  have hZ_pred : IsStronglyPredictable ℱ Z := hZ_sa.isStronglyPredictable_of_continuous hZ_cont
  have hZ_mem_Icc : ∀ ω (t : ℝ≥0), Z t ω ∈ Set.Icc ε (1 - ε) := fun ω t ↦ by
    by_cases hω : ω ∈ A
    · simpa [Z, hω] using stoppedProcess_mem_Icc_of_hittingAfter_of_continuous (hY_cont ω) hω t
    · simp only [Z, hω, ↓reduceIte, Set.mem_Icc]
      constructor <;> linarith
  have hIcc_sub_V : Set.Icc ε (1 - ε) ⊆ Set.Ioo (ε / 2) (1 - ε / 2) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV_sub_01 : Set.Ioo (ε / 2) (1 - ε / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let V : Set (Unit → ℝ) := {x | x () ∈ Set.Ioo (ε / 2) (1 - ε / 2)}
  have hV_open : IsOpen V := isOpen_Ioo.preimage (continuous_apply ())
  let F : (Unit → ℝ) → ℝ := fun x ↦ Real.binEntropy (x ())
  have hF_c2 : ContDiffOn ℝ 2 F V :=
    (contDiffOn_binEntropy.mono hV_sub_01).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).contDiff.contDiffOn
      fun _ hx ↦ hx
  have hσ_cut_loc (i : ι) : LocallyBrownianIntegrable ℱ P (σ_cut i) := (hσ i).ite_le hτ
  have hA_prod_pred : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | p.2 ∈ A} := by
    have heq : {p : ℝ≥0 × Ω | p.2 ∈ A} = ({0} ×ˢ A) ∪ (Set.Ioi 0 ×ˢ A) := by
      ext ⟨s, ω⟩
      simp only [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi]
      exact ⟨fun h ↦ (bot_le : (0 : ℝ≥0) ≤ s).eq_or_lt.elim (fun hs ↦ Or.inl ⟨hs.symm, h⟩)
        (fun hs ↦ Or.inr ⟨hs, h⟩), fun h ↦ h.elim And.right And.right⟩
    rw [heq]
    exact (measurableSet_predictable_singleton_bot_prod hA_meas).union
      (measurableSet_predictable_Ioi_prod hA_meas)
  have hσZ_loc (i : ι) : LocallyBrownianIntegrable ℱ P (σZ i) := by
    have heq : σZ i = fun s ω ↦
        {p : ℝ≥0 × Ω | p.2 ∈ A}.indicator (Function.uncurry (σ_cut i)) (s, ω) := by
      ext s ω
      by_cases hω : ω ∈ A <;> by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω <;>
        dsimp only [σZ, σ_cut] <;> split_ifs <;> simp_all
    rw [heq]
    exact (hσ_cut_loc i).indicator hA_prod_pred
  have hM_eq : multiLocalItoIntegral hB σZ ≡ᵐ[P]
      fun t ω ↦ if ω ∈ A then stoppedProcess (multiLocalItoIntegral hB σ) τ t ω else 0 := by
    have hstop := hB.stoppedProcess_multiLocalItoIntegral_indist hcB hσ hτ
    have hcont_rhs : ∀ᵐ ω ∂P, Continuous (fun t ↦
        if ω ∈ A then stoppedProcess (multiLocalItoIntegral hB σ) τ t ω else 0) := by
      filter_upwards [hB.ae_continuous_multiLocalItoIntegral hcB hσ] with ω hω
      by_cases hωA : ω ∈ A
      · simpa [hωA] using continuous_stoppedProcess hω τ
      · simpa [hωA] using continuous_const
    refine (indist_iff_forall_ae_eq (hB.ae_continuous_multiLocalItoIntegral hcB hσZ_loc)
      hcont_rhs).mpr fun t ↦ ?_
    have hcoord (i : ι) :
        (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σZ i) t =ᵐ[P]
          fun ω ↦ if ω ∈ A then
            (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ_cut i) t ω else 0 := by
      have hBi := hB.coord_isFilteredPreBrownianReal i
      filter_upwards [hBi.localItoIntegral_eq_zero_on_event_ae (hcB i) (hσZ_loc i) t,
        hBi.localItoIntegral_eq_zero_on_event_ae (hcB i) ((hσZ_loc i).sub (hσ_cut_loc i)) t,
        (hBi.localItoIntegral_sub_indist (hcB i) (hσZ_loc i) (hσ_cut_loc i)).ae_eq_eval t]
        with ω hz_off hz_diff hsub
      by_cases hωA : ω ∈ A
      · have h0 : hBi.localItoIntegral (σZ i - σ_cut i) t ω = 0 :=
          hz_diff fun s _ ↦ by
            dsimp only [Pi.sub_apply, σZ, σ_cut]
            split_ifs <;> simp_all
        dsimp only [Pi.sub_apply] at hsub
        rw [ite_eq_left_iff.mpr fun h ↦ (h hωA).elim]
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ (hωA h).elim]
        exact hz_off fun s _ ↦ by
          dsimp only [σZ]
          exact ite_eq_right_iff.mpr fun h ↦ (hωA h.1).elim
    filter_upwards [ae_all_iff.mpr hcoord, hstop.ae_eq_eval t] with ω hcω hst_ω
    rw [multiLocalItoIntegral_apply]
    have hsum : (∑ i : ι, (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σZ i) t ω) =
        ∑ i : ι, if ω ∈ A then
          (hB.coord_isFilteredPreBrownianReal i).localItoIntegral (σ_cut i) t ω else 0 :=
      Finset.sum_congr rfl fun i _ ↦ hcω i
    rw [hsum]
    by_cases hωA : ω ∈ A
    · simp only [hωA, ↓reduceIte]
      have hst' : stoppedProcess (multiLocalItoIntegral hB σ) τ t ω =
          multiLocalItoIntegral hB σ_cut t ω := hst_ω
      rw [hst', multiLocalItoIntegral_apply]
    · simp [hωA]
  have hZ_eq : ∀ᵐ ω ∂P, ∀ t ≤ T, Z t ω = Z 0 ω + multiLocalItoIntegral hB σZ t ω +
      ∫ _ in Set.Iic t, (0 : ℝ) ∂nnvolume := by
    filter_upwards [hY_eq, hM_eq] with ω hYω hMω t _
    rw [integral_zero, add_zero, hMω]
    by_cases hωA : ω ∈ A
    · simp only [Z, hωA, ↓reduceIte]
      have h0 : stoppedProcess Y τ 0 ω = Y 0 ω := stoppedProcess_eq_of_le bot_le
      rw [h0]
      rcases le_or_gt (t : WithTop ℝ≥0) (τ ω) with ht | ht
      · rw [stoppedProcess_eq_of_le ht, stoppedProcess_eq_of_le ht]
        exact hYω t
      · have hfin : τ ω ≠ ⊤ := ne_top_of_lt ht
        obtain ⟨u, hu, _, _⟩ := (isClosed_Iic_union_Ici ε (1 - ε)).exists_hittingAfter_eq
          (hY_cont ω) hfin
        have hτu : τ ω = u := hu
        rw [stoppedProcess_eq_of_ge ht.le, stoppedProcess_eq_of_ge ht.le, hτu]
        exact hYω _
    · simp [Z, hωA]
  have hito := hB.ito_formula_contDiffOn_pi_predictable hcB hV_open hF_c2 (T := T)
    (X := fun _ ↦ Z) (b := fun _ _ _ ↦ (0 : ℝ)) (σ := fun _ ↦ σZ)
    (fun _ ↦ hZ_pred) (fun _ ↦ .of_forall hZ_cont)
    (.of_forall fun ω t _ ↦ hIcc_sub_V (hZ_mem_Icc ω t))
    (fun _ i ↦ hσZ_loc i) (fun _ ↦ .of_forall fun _ ↦ integrableOn_zero) (fun _ ↦ hZ_eq)
  let H_M : ι → ℝ≥0 → Ω → ℝ := fun i s ω' ↦ (Set.Iic T).indicator (fun _ ↦
    V.indicator (fderiv ℝ F) (fun _ ↦ Z s ω') (fun _ ↦ σZ i s ω')) s
  have hHM_loc (i : ι) : LocallyBrownianIntegrable ℱ P (H_M i) :=
    locallyBrownianIntegrable_fderiv_pi_comp_on_predictable hV_open hF_c2
      (fun _ ↦ hZ_pred) (fun _ ↦ .of_forall hZ_cont)
      (.of_forall fun ω t _ ↦ hIcc_sub_V (hZ_mem_Icc ω t)) (fun _ ↦ hσZ_loc i)
  have hlogε_nn : 0 ≤ -Real.log ε :=
    neg_nonneg.mpr (Real.log_nonpos hε0.le (by linarith))
  have hHM_bi (i : ι) : BrownianIntegrable ℱ P (H_M i) := by
    refine brownianIntegrable_of_isStronglyPredictable_ae_bound (hHM_loc i).isStronglyPredictable
      (-Real.log ε) ?_
    filter_upwards [hσ_sq] with ω hsq s
    by_cases hsT : s ≤ T
    · by_cases hcond : ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω
      · have hZs : Z s ω = Y s ω := by
          simp only [Z, hcond.1, ↓reduceIte]
          exact stoppedProcess_eq_of_le hcond.2
        have hYs_icc : Y s ω ∈ Set.Icc ε (1 - ε) := hZs ▸ hZ_mem_Icc ω s
        have hYs_01 : Y s ω ∈ Set.Ioo (0 : ℝ) 1 := hV_sub_01 (hIcc_sub_V hYs_icc)
        have hZV : (fun _ : Unit ↦ Z s ω) ∈ V := hIcc_sub_V (hZ_mem_Icc ω s)
        have hHM_val : H_M i s ω = deriv Real.binEntropy (Z s ω) * σ i s ω := by
          simp only [H_M, Set.indicator_of_mem (show s ∈ Set.Iic T from hsT),
            Set.indicator_of_mem hZV]
          rw [binEntropy_pi_fderiv (hV_sub_01 hZV)]
          dsimp only [σZ]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
        have hder_bd : |deriv Real.binEntropy (Z s ω)| ≤ -Real.log ε := by
          rw [hZs, Real.deriv_binEntropy, abs_le]
          have hl1 : Real.log ε ≤ Real.log (Y s ω) := Real.log_le_log hε0 hYs_icc.1
          have hl2 : Real.log (Y s ω) ≤ 0 := Real.log_nonpos hYs_01.1.le hYs_01.2.le
          have hl3 : Real.log ε ≤ Real.log (1 - Y s ω) :=
            Real.log_le_log hε0 (by linarith [hYs_icc.2])
          have hl4 : Real.log (1 - Y s ω) ≤ 0 :=
            Real.log_nonpos (by linarith [hYs_01.2]) (by linarith [hYs_01.1])
          constructor <;> linarith
        have hσ_bd : |σ i s ω| ≤ 1 := by
          have hsum_le : (σ i s ω) ^ 2 ≤ Y s ω * (1 - Y s ω) := by
            rw [← hsq s hYs_01]
            exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (σ j s ω)) (Finset.mem_univ i)
          have hprod_le : Y s ω * (1 - Y s ω) ≤ 1 := by nlinarith [hYs_01.1, hYs_01.2]
          exact (sq_le_one_iff_abs_le_one (σ i s ω)).mp (hsum_le.trans hprod_le)
        rw [hHM_val, abs_mul]
        simpa only [mul_one] using mul_le_mul hder_bd hσ_bd (abs_nonneg _) hlogε_nn
      · have hσ0 : (fun _ : Unit ↦ σZ i s ω) = 0 := by
          ext _
          dsimp only [σZ]
          rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
          rfl
        have hHM0 : H_M i s ω = 0 := by
          simp only [H_M, Set.indicator_of_mem (show s ∈ Set.Iic T from hsT)]
          by_cases hZV : (fun _ : Unit ↦ Z s ω) ∈ V
          · rw [Set.indicator_of_mem hZV, hσ0, map_zero]
          · simp [Set.indicator_of_notMem hZV]
        rw [hHM0, abs_zero]
        exact hlogε_nn
    · have hHM0 : H_M i s ω = 0 := by
        simp [H_M, Set.indicator_of_notMem (show s ∉ Set.Iic T from hsT)]
      rw [hHM0, abs_zero]
      exact hlogε_nn
  have hM_int_zero : ∫ ω, multiLocalItoIntegral hB H_M T ω ∂P = 0 := by
    have hloc_eq := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hHM_bi).ae_eq_eval T
    rw [integral_congr_ae hloc_eq]
    exact hB.integral_indepMultiIto_eq_zero hcB hHM_bi T
  have hM_int : Integrable (fun ω ↦ multiLocalItoIntegral hB H_M T ω) P := by
    have hloc_eq := (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hHM_bi).ae_eq_eval T
    exact ((hB.memLp_indepMultiIto hcB hHM_bi T).integrable one_le_two).congr hloc_eq.symm
  have hdrift_ae : ∀ᵐ ω ∂P,
      Real.binEntropy (Z T ω) - Real.binEntropy (Z 0 ω) =
        multiLocalItoIntegral hB H_M T ω -
          (1 / 2 : ℝ) * ((min (T : WithTop ℝ≥0) (τ ω)).untopA : ℝ) := by
    filter_upwards [hito, hY_mem, hσ_sq] with ω hitoω hmemω hsqω
    have hT_eq := hitoω T le_rfl
    have hdrift_fun : (fun s : ℝ≥0 ↦
        fderiv ℝ F (fun _ : Unit ↦ Z s ω) (fun _ : Unit ↦ (0 : ℝ)) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (fun _ : Unit ↦ Z s ω)
            (fun _ : Unit ↦ σZ i s ω) (fun _ : Unit ↦ σZ i s ω)) =
        fun s : ℝ≥0 ↦ if ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω then -(1 / 2 : ℝ) else 0 := by
      ext s
      have hz0 : fderiv ℝ F (fun _ : Unit ↦ Z s ω) (fun _ : Unit ↦ (0 : ℝ)) = 0 := map_zero _
      rw [hz0, zero_add]
      have hZs_01 : Z s ω ∈ Set.Ioo (0 : ℝ) 1 := hV_sub_01 (hIcc_sub_V (hZ_mem_Icc ω s))
      have hfd2 (i : ι) : fderiv ℝ (fderiv ℝ F) (fun _ : Unit ↦ Z s ω)
          (fun _ : Unit ↦ σZ i s ω) (fun _ : Unit ↦ σZ i s ω) =
          -(Z s ω * (1 - Z s ω))⁻¹ * (σZ i s ω) ^ 2 := by
        rw [binEntropy_pi_fderiv2 hZs_01]
        have hd2 : deriv (deriv Real.binEntropy) (Z s ω) = -1 / (Z s ω * (1 - Z s ω)) := by
          change deriv^[2] Real.binEntropy (Z s ω) = _
          exact Real.deriv2_binEntropy
        rw [hd2]
        ring
      simp_rw [hfd2]
      by_cases hcond : ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, ← Finset.mul_sum]
        have hZs : Z s ω = Y s ω := by
          simp only [Z, hcond.1, ↓reduceIte]
          exact stoppedProcess_eq_of_le hcond.2
        have hσZ_eq : (∑ i : ι, (σZ i s ω) ^ 2) = Y s ω * (1 - Y s ω) := by
          have hsum : (∑ i : ι, (σZ i s ω) ^ 2) = ∑ i : ι, (σ i s ω) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              dsimp only [σZ]
              rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
          rw [hsum]
          exact hsqω s (hZs ▸ hZs_01)
        rw [hσZ_eq, ← hZs]
        have hnz : Z s ω * (1 - Z s ω) ≠ 0 :=
          mul_ne_zero hZs_01.1.ne' (sub_ne_zero.mpr hZs_01.2.ne')
        field_simp
        rw [div_self hnz]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
        have hsum0 : (∑ i : ι, -(Z s ω * (1 - Z s ω))⁻¹ * (σZ i s ω) ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            dsimp only [σZ]
            rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim]
            simp
        rw [hsum0, mul_zero]
    have hτ_out : ω ∉ A → τ ω = 0 := fun hnot ↦ by
      have hY0_mem : Y 0 ω ∈ Set.Iic ε ∪ Set.Ici (1 - ε) := by
        by_contra hno
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hno
        exact hnot hno
      exact le_antisymm (hittingAfter_le_of_mem le_rfl hY0_mem) (le_hittingAfter ω)
    have hint_drift :
        ∫ s in Set.Iic T,
          (if ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω then -(1 / 2 : ℝ) else 0) ∂nnvolume =
          -((1 / 2 : ℝ) * ((min (T : WithTop ℝ≥0) (τ ω)).untopA : ℝ)) := by
      by_cases hωA : ω ∈ A
      · by_cases hTτ : (T : WithTop ℝ≥0) ≤ τ ω
        · have heq_on : ∀ s ∈ Set.Iic T,
              (if ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω then -(1 / 2 : ℝ) else 0) =
                -(1 / 2 : ℝ) := fun s hs ↦
            ite_eq_left_iff.mpr fun h ↦
              (h ⟨hωA, (WithTop.coe_le_coe.mpr (Set.mem_Iic.mp hs)).trans hTτ⟩).elim
          rw [setIntegral_congr_fun measurableSet_Iic heq_on, setIntegral_const, smul_eq_mul,
            Measure.real_def, nnvolume_Iic, ENNReal.coe_toReal, min_eq_left hTτ]
          have hTu : (T : WithTop ℝ≥0).untopA = T := rfl
          rw [hTu]
          ring
        · have hlt : τ ω < (T : WithTop ℝ≥0) := lt_of_not_ge hTτ
          have hfin : τ ω ≠ ⊤ := ne_top_of_lt hlt
          obtain ⟨u, hu_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
          have huT : u ≤ T := WithTop.coe_le_coe.mp (hu_eq ▸ hlt.le)
          have heq_ind : (fun s : ℝ≥0 ↦
              if ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω then -(1 / 2 : ℝ) else 0) =
              (Set.Iic u).indicator (fun _ ↦ -(1 / 2 : ℝ)) := by
            ext s
            by_cases hsu : s ≤ u
            · have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := by rw [← hu_eq]; exact_mod_cast hsu
              rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hωA, hsτ⟩).elim, Set.indicator_of_mem hsu]
            · have hsτ : ¬ (s : WithTop ℝ≥0) ≤ τ ω := by rw [← hu_eq]; exact_mod_cast hsu
              rw [ite_eq_right_iff.mpr fun h ↦ (hsτ h.2).elim, Set.indicator_of_notMem hsu]
          rw [heq_ind, setIntegral_indicator measurableSet_Iic,
            Set.inter_eq_self_of_subset_right (Set.Iic_subset_Iic.mpr huT),
            setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Iic, ENNReal.coe_toReal,
            min_eq_right hlt.le, ← hu_eq]
          have huu : (u : WithTop ℝ≥0).untopA = u := rfl
          rw [huu]
          ring
      · have heq0 : (fun s : ℝ≥0 ↦
            if ω ∈ A ∧ (s : WithTop ℝ≥0) ≤ τ ω then -(1 / 2 : ℝ) else 0) =
            fun _ ↦ (0 : ℝ) := by
          ext s
          exact ite_eq_right_iff.mpr fun h ↦ (hωA h.1).elim
        have h0_le : (0 : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
          exact_mod_cast (bot_le : (0 : ℝ≥0) ≤ T)
        rw [heq0, integral_zero, hτ_out hωA, min_eq_right h0_le]
        have h0u : (0 : WithTop ℝ≥0).untopA = (0 : ℝ≥0) := rfl
        rw [h0u, NNReal.coe_zero, mul_zero, neg_zero]
    change Real.binEntropy (Z T ω) - Real.binEntropy (Z 0 ω) = _ at hT_eq
    rw [hdrift_fun, hint_drift] at hT_eq
    simpa [H_M, sub_eq_add_neg] using hT_eq
  have hZ_int (t : ℝ≥0) : Integrable (fun ω ↦ Real.binEntropy (Z t ω)) P := by
    have hm : StronglyMeasurable (fun ω ↦ Real.binEntropy (Z t ω)) :=
      (Real.binEntropy_continuous.measurable.comp
        ((hZ_sa t).mono (ℱ.le t)).measurable).stronglyMeasurable
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.log 2) (.of_forall fun ω ↦ ?_)
    have hmem01 : Z t ω ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(hZ_mem_Icc ω t).1], by linarith [(hZ_mem_Icc ω t).2]⟩
    rw [Real.norm_of_nonneg (Real.binEntropy_nonneg hmem01.1 hmem01.2)]
    exact Real.binEntropy_le_log_two
  let fT : Ω → ℝ := fun ω ↦ ((min (T : WithTop ℝ≥0) (τ ω)).untopA : ℝ)
  have hfT_eq : fT =ᵐ[P] fun ω ↦
      2 * (Real.binEntropy (Z 0 ω) - Real.binEntropy (Z T ω) + multiLocalItoIntegral hB H_M T ω) :=
    hdrift_ae.mono fun ω hω ↦ by dsimp only [fT]; linarith
  have hsub_int : Integrable (fun ω ↦ Real.binEntropy (Z 0 ω) - Real.binEntropy (Z T ω)) P :=
    (hZ_int 0).sub (hZ_int T)
  have hfT_int : Integrable fT P :=
    (hsub_int.add hM_int).const_mul 2 |>.congr hfT_eq.symm
  rw [integral_congr_ae hfT_eq, integral_const_mul,
    integral_add hsub_int hM_int, hM_int_zero, add_zero,
    integral_sub (hZ_int 0) (hZ_int T)]
  have hE0 : ∫ ω, Real.binEntropy (Z 0 ω) ∂P ≤ Real.log 2 := by
    have hle : ∀ ω, Real.binEntropy (Z 0 ω) ≤ Real.log 2 := fun _ ↦ Real.binEntropy_le_log_two
    simpa using integral_mono (hZ_int 0) (integrable_const (Real.log 2)) hle
  have hET : 0 ≤ ∫ ω, Real.binEntropy (Z T ω) ∂P :=
    integral_nonneg fun ω ↦ Real.binEntropy_nonneg
      (by linarith [(hZ_mem_Icc ω T).1]) (by linarith [(hZ_mem_Icc ω T).2])
  linarith

/-- For a continuous $[0, 1]$-valued zero-drift local Itô diffusion $Y$ with quadratic variation
rate $Y(1 - Y)$ on $(0, 1)$, the first exit from $(\varepsilon, 1 - \varepsilon)$ is a stopping
time with expected duration at most $2 \log 2$. -/
theorem lintegral_hittingAfter_exit_le_of_multiLocalIto
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Y : ℝ≥0 → Ω → ℝ} (hY_ad : Adapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    {σ : ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hY_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = Y 0 ω + multiLocalItoIntegral hB σ t ω)
    (hσ_sq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      Y s ω ∈ Set.Ioo (0 : ℝ) 1 → ∑ i : ι, (σ i s ω) ^ 2 = Y s ω * (1 - Y s ω))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsStoppingTime ℱ (hittingAfter Y (Set.Iic ε ∪ Set.Ici (1 - ε)) 0) ∧
      ∫⁻ ω, withTopNNRealToENNReal
        (hittingAfter Y (Set.Iic ε ∪ Set.Ici (1 - ε)) 0 ω) ∂P ≤
        ENNReal.ofReal (2 * Real.log 2) := by
  let τ := hittingAfter Y (Set.Iic ε ∪ Set.Ici (1 - ε)) 0
  have hτ : IsStoppingTime ℱ τ :=
    hY_ad.isStoppingTime_hittingAfter_of_isClosed hY_cont (isClosed_Iic_union_Ici ε (1 - ε)) 0
  refine ⟨hτ, ?_⟩
  let g : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ min (N : ℝ≥0∞) (withTopNNRealToENNReal (τ ω))
  have hg_meas (N : ℕ) : Measurable (g N) :=
    measurable_const.min (measurable_withTopNNRealToENNReal.comp hτ.measurable')
  have hg_mono : ∀ᵐ ω ∂P, Monotone (fun N ↦ g N ω) := .of_forall fun ω N M hNM ↦
    min_le_min_right _ (Nat.cast_le.mpr hNM)
  have hg_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N ↦ g N ω) atTop (𝓝 (withTopNNRealToENNReal (τ ω))) := by
    refine .of_forall fun ω ↦ ?_
    cases h : τ ω with
    | top =>
      simp only [g, h, withTopNNRealToENNReal_top, min_top_right]
      exact ENNReal.tendsto_nat_nhds_top
    | coe u =>
      simp only [g, h, withTopNNRealToENNReal_coe]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil (u : ℝ))] with N hN
      have huN : (u : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
        exact_mod_cast (NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)))
      exact (min_eq_right huN).symm
  have hlim := lintegral_tendsto_of_tendsto_of_monotone (fun N ↦ (hg_meas N).aemeasurable)
    hg_mono hg_tendsto
  refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
  let fN : Ω → ℝ := fun ω ↦ ((min ((N : ℝ≥0) : WithTop ℝ≥0) (τ ω)).untopA : ℝ)
  have hfN_meas : Measurable fN :=
    NNReal.continuous_coe.measurable.comp <| by
      simpa only [min_comm] using (hτ.min_const (N : ℝ≥0)).measurable'.untopA
  have hfN_eq (ω : Ω) : g N ω = ENNReal.ofReal (fN ω) :=
    (ae_min_top_eq_ofReal_untopA τ N ω).symm
  have hfN_bd : ∀ ω, fN ω ≤ (N : ℝ) := fun ω ↦ by
    dsimp only [fN]
    exact_mod_cast WithTop.untopA_le (min_le_left _ _)
  have hfN_int : Integrable fN P :=
    have := hB.isProbabilityMeasure
    Integrable.of_bound hfN_meas.aestronglyMeasurable (N : ℝ) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact hfN_bd ω)
  have h_lint_eq : ∫⁻ ω, g N ω ∂P = ENNReal.ofReal (∫ ω, fN ω ∂P) := by
    simp_rw [hfN_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hfN_int
      (.of_forall fun ω ↦ NNReal.coe_nonneg _)).symm
  rw [h_lint_eq]
  exact ENNReal.ofReal_le_ofReal
    (lintegral_hittingAfter_exit_bound_aux hB hcB hY_ad hY_cont hY_mem hσ hY_eq hσ_sq hε0 hε1
      hτ (N : ℝ≥0))

/-- For a continuous $[0, 1]$-valued zero-drift local Itô diffusion $Y$ with quadratic variation
rate $Y(1 - Y)$ on $(0, 1)$, the boundary hitting time $\tau_{\{0, 1\}}$ is a stopping time that
is almost surely finite and has expected duration at most $2 \log 2$. -/
theorem ae_ne_top_hittingAfter_boundary_of_multiLocalIto
    {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Y : ℝ≥0 → Ω → ℝ} (hY_ad : Adapted ℱ Y) (hY_cont : ∀ ω, Continuous (fun t ↦ Y t ω))
    (hY_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω ∈ Set.Icc (0 : ℝ) 1)
    {σ : ι → ℝ≥0 → Ω → ℝ} (hσ : ∀ i, LocallyBrownianIntegrable ℱ P (σ i))
    (hY_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = Y 0 ω + multiLocalItoIntegral hB σ t ω)
    (hσ_sq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      Y s ω ∈ Set.Ioo (0 : ℝ) 1 → ∑ i : ι, (σ i s ω) ^ 2 = Y s ω * (1 - Y s ω)) :
    IsStoppingTime ℱ (hittingAfter Y ({(0 : ℝ), 1} : Set ℝ) 0) ∧
      (∀ᵐ ω ∂P, hittingAfter Y ({(0 : ℝ), 1} : Set ℝ) 0 ω ≠ ⊤) ∧
      ∫⁻ ω, withTopNNRealToENNReal (hittingAfter Y ({(0 : ℝ), 1} : Set ℝ) 0 ω) ∂P ≤
        ENNReal.ofReal (2 * Real.log 2) := by
  let τ₀₁ := hittingAfter Y ({(0 : ℝ), 1} : Set ℝ) 0
  have hτ₀₁ : IsStoppingTime ℱ τ₀₁ :=
    hY_ad.isStoppingTime_hittingAfter_of_isClosed hY_cont isClosed_pair_zero_one 0
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_half (n : ℕ) : ε n < 1 / 2 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let τ : ℕ → Ω → WithTop ℝ≥0 :=
    fun n ↦ hittingAfter Y (Set.Iic (ε n) ∪ Set.Ici (1 - ε n)) 0
  have hτ_res (n : ℕ) :=
    lintegral_hittingAfter_exit_le_of_multiLocalIto hB hcB hY_ad hY_cont hY_mem hσ hY_eq hσ_sq
      (hε_pos n) (hε_half n)
  have hτ_stop (n : ℕ) : IsStoppingTime ℱ (τ n) := (hτ_res n).1
  have hτ_le (n : ℕ) : ∫⁻ ω, withTopNNRealToENNReal (τ n ω) ∂P ≤
      ENNReal.ofReal (2 * Real.log 2) := (hτ_res n).2
  have hε_anti : Antitone ε := fun m n hmn ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 3)
  have hτ_mono : Monotone (fun n ω ↦ withTopNNRealToENNReal (τ n ω)) := by
    intro m n hmn ω
    refine withTopNNRealToENNReal_mono (hittingAfter_anti_set fun x hx ↦ ?_)
    rcases hx with hx | hx
    · exact Or.inl (hx.trans (hε_anti hmn))
    · exact Or.inr (le_trans (by linarith [hε_anti hmn]) hx)
  have hsup_le : ∫⁻ ω, ⨆ n, withTopNNRealToENNReal (τ n ω) ∂P ≤
      ENNReal.ofReal (2 * Real.log 2) := by
    have hm (n : ℕ) : Measurable (fun ω ↦ withTopNNRealToENNReal (τ n ω)) :=
      measurable_withTopNNRealToENNReal.comp (hτ_stop n).measurable'
    rw [lintegral_iSup hm hτ_mono]
    exact iSup_le hτ_le
  have hae_sup_lt : ∀ᵐ ω ∂P, (⨆ n, withTopNNRealToENNReal (τ n ω)) < ⊤ :=
    ae_lt_top (Measurable.iSup fun n ↦
      measurable_withTopNNRealToENNReal.comp (hτ_stop n).measurable')
      (ne_of_lt (hsup_le.trans_lt ENNReal.ofReal_lt_top))
  have hae_le_sup : ∀ᵐ ω ∂P,
      τ₀₁ ω ≠ ⊤ ∧ withTopNNRealToENNReal (τ₀₁ ω) ≤ ⨆ n, withTopNNRealToENNReal (τ n ω) := by
    filter_upwards [hY_mem, hae_sup_lt] with ω hmemω hsup_lt
    have hτn_fin (n : ℕ) : τ n ω ≠ ⊤ := by
      rw [ne_eq, ← withTopNNRealToENNReal_eq_top_iff]
      exact ne_of_lt ((le_iSup (fun k ↦ withTopNNRealToENNReal (τ k ω)) n).trans_lt hsup_lt)
    let u : ℕ → ℝ≥0 := fun n ↦ (τ n ω).untopA
    have hu_eq (n : ℕ) : τ n ω = (u n : WithTop ℝ≥0) := by
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hτn_fin n)
      dsimp [u]
      rw [← ht]
      rfl
    have hu_mono : Monotone u := fun m n hmn ↦ by
      have hle : (u m : WithTop ℝ≥0) ≤ (u n : WithTop ℝ≥0) := by
        rw [← hu_eq m, ← hu_eq n]
        refine hittingAfter_anti_set fun x hx ↦ ?_
        rcases hx with hx | hx
        · exact Or.inl (hx.trans (hε_anti hmn))
        · exact Or.inr (le_trans (by linarith [hε_anti hmn]) hx)
      exact WithTop.coe_le_coe.mp hle
    let U : ℝ≥0 := (⨆ n, withTopNNRealToENNReal (τ n ω)).toNNReal
    have hU_coe : (U : ℝ≥0∞) = ⨆ n, withTopNNRealToENNReal (τ n ω) :=
      ENNReal.coe_toNNReal hsup_lt.ne
    have hu_le_U (n : ℕ) : u n ≤ U := by
      rw [← ENNReal.coe_le_coe, hU_coe, ← withTopNNRealToENNReal_coe, ← hu_eq n]
      exact le_iSup (fun k ↦ withTopNNRealToENNReal (τ k ω)) n
    have hU_bdd : BddAbove (Set.range u) := ⟨U, Set.forall_mem_range.mpr hu_le_U⟩
    have hU_eq_iSup : U = ⨆ n, u n := by
      refine le_antisymm ?_ (ciSup_le hu_le_U)
      rw [← ENNReal.coe_le_coe, hU_coe]
      refine iSup_le fun n ↦ ?_
      rw [hu_eq n, withTopNNRealToENNReal_coe, ENNReal.coe_le_coe]
      exact le_ciSup hU_bdd n
    have hu_tendsto : Tendsto u atTop (𝓝 U) := by
      rw [hU_eq_iSup]
      exact tendsto_atTop_ciSup hu_mono hU_bdd
    have hY_tendsto : Tendsto (fun n ↦ Y (u n) ω) atTop (𝓝 (Y U ω)) :=
      (hY_cont ω).continuousAt.tendsto.comp hu_tendsto
    have hY_mem_hit (n : ℕ) : Y (u n) ω ∈ Set.Iic (ε n) ∪ Set.Ici (1 - ε n) := by
      obtain ⟨v, hv_eq, _, hv_mem⟩ :=
        (isClosed_Iic_union_Ici (ε n) (1 - ε n)).exists_hittingAfter_eq
        (hY_cont ω) (hτn_fin n)
      have hvu : u n = v := by
        apply WithTop.coe_injective
        have h1 : (u n : WithTop ℝ≥0) = τ n ω := (hu_eq n).symm
        have h2 : τ n ω = (v : WithTop ℝ≥0) := hv_eq
        exact h1.trans h2
      rwa [hvu]
    have hmin_le (n : ℕ) : min (Y (u n) ω) (1 - Y (u n) ω) ≤ ε n := by
      rcases hY_mem_hit n with hle | hge
      · exact (min_le_left _ _).trans hle
      · exact (min_le_right _ _).trans (by linarith [Set.mem_Ici.mp hge])
    have hmin_tendsto : Tendsto (fun n ↦ min (Y (u n) ω) (1 - Y (u n) ω)) atTop
        (𝓝 (min (Y U ω) (1 - Y U ω))) :=
      hY_tendsto.min (tendsto_const_nhds.sub hY_tendsto)
    have hε_tendsto : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
      have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h3.comp (tendsto_add_atTop_nat 2) |>.congr fun n ↦ by
        dsimp [ε]
        push_cast
        ring_nf
    have hmin_le_zero : min (Y U ω) (1 - Y U ω) ≤ 0 :=
      le_of_tendsto_of_tendsto' hmin_tendsto hε_tendsto hmin_le
    have hmin_nonneg : 0 ≤ min (Y U ω) (1 - Y U ω) :=
      le_min (hmemω U).1 (sub_nonneg.mpr (hmemω U).2)
    have hmin_zero : min (Y U ω) (1 - Y U ω) = 0 := le_antisymm hmin_le_zero hmin_nonneg
    have hYU_mem : Y U ω ∈ ({(0 : ℝ), 1} : Set ℝ) := by
      rcases min_eq_iff.mp hmin_zero with ⟨h0, _⟩ | ⟨h1, _⟩
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1).symm
    have hhit_le : τ₀₁ ω ≤ (U : WithTop ℝ≥0) :=
      hittingAfter_le_of_mem (bot_le : (0 : ℝ≥0) ≤ U) hYU_mem
    refine ⟨ne_top_of_le_ne_top WithTop.coe_ne_top hhit_le, ?_⟩
    rw [← hU_coe, ← withTopNNRealToENNReal_coe]
    exact withTopNNRealToENNReal_mono hhit_le
  refine ⟨hτ₀₁, hae_le_sup.mono fun _ h ↦ h.1, ?_⟩
  exact (lintegral_mono_ae (hae_le_sup.mono fun _ h ↦ h.2)).trans hsup_le

end BoundaryAbsorption

end

end Papers.arxiv_2412_14777
