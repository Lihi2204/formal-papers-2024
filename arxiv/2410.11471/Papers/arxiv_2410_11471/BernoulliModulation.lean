module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471v1, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.DoubleBPA

/-!
# Bernoulli Cost Modulation and Horvitz–Thompson Unbiasedness for Double BPA

Formalization of Section 3.1.3 (`main.tex:415-483`) of Badolle–Gupta–Khammash
(`arXiv:2410.11471v1`, `main.tex`) under standard Lean axioms:

1. **Jump-interval weights and clipped-integral helpers**: `exists_range_jumpTime_lt`,
   `jumpIntervalLen`, `jumpIntervalLen_nonneg`, `tsum_jumpTime_lt_le_integral`,
   `tsum_jumpTime_lt_eq_integral`, `firstOrderWeight`, `secondOrderPairWeight`.
2. **First-order Bernoulli modulation**:
   `firstOrderBernoulliParam`, `firstOrderCostNorm`, `bernoulli_firstTerm_unbiased`,
   `expected_firstOrderBernoulli_le`.
3. **Second-order Bernoulli modulation, literal `C₂` counterexample, and
   repaired `C₂` bound**: `secondOrderBernoulliParam`, `bernoulli_secondTerm_unbiased`,
   `literalSecondOrderCostNorm`, `repairedSecondOrderCostNorm`, `expectedSecondOrderPairCount`,
   `literal_c2_bound_counterexample`, and `expected_secondOrderBernoulli_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

private local instance instSigmaFiniteSrnSplitCouplingLaw' {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SigmaFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instIsProbabilityMeasureSrnSplitCouplingLaw net θ x₁ x₂
  exact @IsFiniteMeasure.toSigmaFinite _ _ _ inferInstance

private local instance instSFiniteSrnSplitCouplingLaw' {N M d : ℕ}
    (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₁ x₂ : Fin N → ℕ) :
    SFinite (net.srnSplitCouplingLaw θ x₁ x₂) := by
  have := instSigmaFiniteSrnSplitCouplingLaw' net θ x₁ x₂
  exact inferInstance

/-! ### Bernoulli Cost Modulation (`main.tex:415-483`), Literal Eq. (31) Refutation & Repair -/

section BernoulliModulation

variable {N M d : ℕ}

/-- Finite cutoff index `K` beyond which all jump times `σ_p` satisfy `¬ (σ_p < T)` whenever
`jumpCountAt ω T < ⊤`. -/
theorem exists_range_jumpTime_lt {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0}
    (hfin : jumpCountAt ω T < ⊤) :
    ∃ K : ℕ, ∀ p ∉ Finset.range (K + 1), ¬ jumpTime ω p < (T : ℝ≥0∞) := by
  obtain ⟨K, hK⟩ := exists_jumpCountAt_eq_natCast hfin.ne
  obtain ⟨_, hK_gt⟩ := jumpCountAt_eq_natCast_iff.mp hK
  exact ⟨K, fun p hp ↦ not_lt.mpr (hK_gt.le.trans (monotone_jumpTime ω
    (not_lt.mp (Finset.mem_range.not.mp hp))))⟩

private lemma aestronglyMeasurable_tsum_jumpTime_lt {S : Type*} [MeasurableSpace S]
    {P : Measure (ℕ → S × ℝ≥0∞)} {T : ℝ≥0} (hfin : ∀ᵐ ω ∂P, jumpCountAt ω T < ⊤)
    {g : (ℕ → S × ℝ≥0∞) → ℕ → ℝ} (hg : ∀ p : ℕ, Measurable (fun ω ↦ g ω p)) :
    AEStronglyMeasurable (fun ω ↦ ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then g ω p else 0) P := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (f := fun n ω ↦ ∑ p ∈ Finset.range n, if jumpTime ω p < (T : ℝ≥0∞) then g ω p else 0)
    (fun n ↦ (Finset.measurable_sum _ fun p _ ↦ Measurable.ite
      (measurableSet_lt (measurable_jumpTime p) measurable_const)
      (hg p) measurable_const).aestronglyMeasurable) ?_
  filter_upwards [hfin] with ω hω
  obtain ⟨K, hK⟩ := exists_range_jumpTime_lt hω
  have hsp : ∀ p ∉ Finset.range (K + 1), (if jumpTime ω p < (T : ℝ≥0∞) then g ω p else 0) = 0 :=
    fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hK p hp)
  rw [tsum_eq_sum hsp]
  exact tendsto_atTop_of_eventually_const fun n hn ↦ by
    rw [← Finset.sum_subset (Finset.range_mono hn) fun p _ hp ↦ hsp p hp]

/-- Clipped jump-interval length `(min (σ_{l+1}) T - min (σ_l) T).toReal`. -/
def jumpIntervalLen {S : Type*} (ω : ℕ → S × ℝ≥0∞) (T : ℝ≥0∞) (l : ℕ) : ℝ :=
  (min (jumpTime ω (l + 1)) T - min (jumpTime ω l) T).toReal

theorem jumpIntervalLen_def {S : Type*} (ω : ℕ → S × ℝ≥0∞) (T : ℝ≥0∞) (l : ℕ) :
    jumpIntervalLen ω T l = (min (jumpTime ω (l + 1)) T - min (jumpTime ω l) T).toReal := by rfl

theorem jumpIntervalLen_nonneg {S : Type*} (ω : ℕ → S × ℝ≥0∞) (T : ℝ≥0∞) (l : ℕ) :
    0 ≤ jumpIntervalLen ω T l := ENNReal.toReal_nonneg

private lemma jumpIntervalLen_eq_sub {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0} {l : ℕ}
    (hl : jumpTime ω l < (T : ℝ≥0∞)) :
    jumpIntervalLen ω T l = (min (jumpTime ω (l + 1)) T).toReal - (jumpTime ω l).toReal := by
  rw [jumpIntervalLen, min_eq_left hl.le, ENNReal.toReal_sub_of_le
    (le_min (monotone_jumpTime ω (Nat.le_succ l)) hl.le)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ (T : ℝ≥0∞)))]

private lemma jumpIntervalLen_eq_zero_of_sub {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0} {l : ℕ}
    (hl : jumpTime ω l < (T : ℝ≥0∞)) (h0 : jumpIntervalLen ω T l = 0) :
    (min (jumpTime ω (l + 1)) (T : ℝ≥0∞)).toReal = (jumpTime ω l).toReal := by
  have hsub0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right
    (ENNReal.sub_ne_top (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)))
  rw [le_antisymm (tsub_eq_zero_iff_le.mp hsub0)
    (min_le_min_right _ (monotone_jumpTime ω (Nat.le_succ l))), min_eq_left hl.le]

lemma measurable_jumpIntervalLen {S : Type*} [MeasurableSpace S] (T : ℝ≥0∞) (l : ℕ) :
    Measurable (fun ω : ℕ → S × ℝ≥0∞ ↦ jumpIntervalLen ω T l) :=
  ENNReal.measurable_toReal.comp (((measurable_jumpTime (l + 1)).min measurable_const).sub
    ((measurable_jumpTime l).min measurable_const))

/-- Upper bound for a jump-interval sum `∑'_{p : σ_p < T} g p` by `c * ∫_0^T w(X(s)) ds`. -/
theorem tsum_jumpTime_lt_le_integral {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0}
    (hfin : jumpCountAt ω T < ⊤) {g : ℕ → ℝ} {w : S → ℝ} {c : ℝ}
    (hg : ∀ p, jumpTime ω p < (T : ℝ≥0∞) → g p ≤ c * (jumpIntervalLen ω T p * w (ω p).1)) :
    (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then g p else 0) ≤
      c * ∫ s in (0 : ℝ)..(T : ℝ), w (jumpProcess ω s.toNNReal) := by
  rw [integral_jumpProcess_interval_eq_tsum hfin (H :=
    fun y _ ↦ w y) fun _ ↦ intervalIntegrable_const,
    ← tsum_mul_left]
  obtain ⟨K₀, hK₀⟩ := exists_range_jumpTime_lt hfin
  rw [tsum_eq_sum fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hK₀ p hp),
    tsum_eq_sum fun p hp ↦ by simp [hK₀ p hp] ]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
  · simp only [hp, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul,
    ← jumpIntervalLen_eq_sub hp]
    exact hg p hp
  · simp [hp]

/-- Exact identity for a jump-interval sum `∑'_{p : σ_p < T} g p = c * ∫_0^T w(X(s)) ds`. -/
theorem tsum_jumpTime_lt_eq_integral {S : Type*} {ω : ℕ → S × ℝ≥0∞} {T : ℝ≥0}
    (hfin : jumpCountAt ω T < ⊤) {g : ℕ → ℝ} {w : S → ℝ} {c : ℝ}
    (hg : ∀ p, jumpTime ω p < (T : ℝ≥0∞) → g p = c * (jumpIntervalLen ω T p * w (ω p).1)) :
    (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then g p else 0) =
      c * ∫ s in (0 : ℝ)..(T : ℝ), w (jumpProcess ω s.toNNReal) := by
  rw [integral_jumpProcess_interval_eq_tsum hfin (H :=
    fun y _ ↦ w y) fun _ ↦ intervalIntegrable_const,
    ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  by_cases hp : jumpTime ω p < (T : ℝ≥0∞)
  · simp only [hp, ↓reduceIte, intervalIntegral.integral_const, smul_eq_mul,
    ← jumpIntervalLen_eq_sub hp]
    exact hg p hp
  · simp [hp]

/-- First-order modulation weight for reaction `k` at state `x`: sum of `2 |∂_i λ_k|` and
`∂_{i,j}^2 λ_k`. -/
def firstOrderWeight (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (k : Fin M)
    (x : Fin N → ℕ) : ℝ :=
  ∑ i : Fin d, 2 * |partialDeriv i (net.propensity k x) θ| +
    ∑ i : Fin d, ∑ j : Fin d, |partialDeriv2 i j (net.propensity k x) θ|

theorem firstOrderWeight_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (k : Fin M)
    (x : Fin N → ℕ) :
    firstOrderWeight net θ k x =
      ∑ i : Fin d, 2 * |partialDeriv i (net.propensity k x) θ| +
        ∑ i : Fin d, ∑ j : Fin d, |partialDeriv2 i j (net.propensity k x) θ| := by rfl

/-- Second-order modulation weight for coupled pair `(x₁, x₂)`: sum of `|∂_j λ_ℓ|` over both
components. -/
def secondOrderPairWeight (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) : ℝ :=
  ∑ ℓ : Fin M, ∑ j : Fin d,
    (|partialDeriv j (net.propensity ℓ p.1) θ| + |partialDeriv j (net.propensity ℓ p.2) θ|)

theorem secondOrderPairWeight_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (p : (Fin N → ℕ) × (Fin N → ℕ)) :
    secondOrderPairWeight net θ p =
      ∑ ℓ : Fin M, ∑ j : Fin d,
        (|partialDeriv j (net.propensity ℓ p.1) θ| +
          |partialDeriv j (net.propensity ℓ p.2) θ|) := by rfl

/-- First-order Bernoulli modulation probability `γ_{pk}` (Eq. (26), `main.tex:437`). -/
def firstOrderBernoulliParam (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₁ : ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ) (k : Fin M) : ℝ :=
  min 1 ((jumpIntervalLen ω T p / C₁) * firstOrderWeight net θ k (ω p).1)

theorem firstOrderBernoulliParam_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₁ : ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ) (k : Fin M) :
    firstOrderBernoulliParam net θ C₁ T ω p k =
      min 1 ((jumpIntervalLen ω T p / C₁) * firstOrderWeight net θ k (ω p).1) := by rfl

theorem firstOrderBernoulliParam_nonneg (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ) (k : Fin M) :
    0 ≤ firstOrderBernoulliParam net θ C₁ T ω p k := by
  rw [firstOrderBernoulliParam_def net]
  exact le_min zero_le_one (mul_nonneg (div_nonneg (jumpIntervalLen_nonneg _ _ _) hC₁)
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))

theorem firstOrderBernoulliParam_le_one (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₁ : ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ) (k : Fin M) :
    firstOrderBernoulliParam net θ C₁ T ω p k ≤ 1 := by
  rw [firstOrderBernoulliParam_def net]
  exact min_le_left _ _

private lemma measurable_firstOrderBernoulliParam (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (C₁ : ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) :
    Measurable (fun ω ↦ firstOrderBernoulliParam net θ C₁ T ω p k) :=
  measurable_const.min (((measurable_jumpIntervalLen T p).div_const C₁).mul
    ((measurable_of_countable (firstOrderWeight net θ k)).comp
      (measurable_fst.comp (measurable_pi_apply p))))

/-- First-order normalization constant `C₁` (Eq. (28), `main.tex:449`). -/
def firstOrderCostNorm (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (μ₁ : ℝ) : ℝ :=
  (1 / μ₁) * ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
    ∑ k : Fin M, firstOrderWeight net θ k (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀

theorem firstOrderCostNorm_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (μ₁ : ℝ) :
    firstOrderCostNorm net θ x₀ T μ₁ =
      (1 / μ₁) * ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ),
        ∑ k : Fin M, firstOrderWeight net θ k (jumpProcess ω s.toNNReal)) ∂net.srnLaw θ x₀ := by rfl

theorem firstOrderCostNorm_nonneg (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) :
    0 ≤ firstOrderCostNorm net θ x₀ T μ₁ := by
  rw [firstOrderCostNorm_def net]
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦
    intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Horvitz–Thompson Bernoulli thinning unbiasedness for the first term
(Eq. (24), `main.tex:420`) and the unmodulated `γ = 1` case. -/
theorem bernoulli_firstTerm_unbiased (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) {C₁ : ℝ} (hC₁ : 0 < C₁) (T : ℝ≥0)
    (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ) (k : Fin M) (hp : jumpTime ω p < (T : ℝ≥0∞))
    (g : ℝ → ℝ) :
    let γ := firstOrderBernoulliParam net θ C₁ T ω p k
    let v := partialDeriv2 i j (net.propensity k (ω p).1) θ *
      ∫ s in ((T : ℝ) - (min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)..
        ((T : ℝ) - (jumpTime ω p).toReal), g s
    ∫ b, (if b then v / γ else 0) ∂(bernoulliThinPMF γ).toMeasure = v ∧
      ∫ b, (if b then v / (1 : ℝ) else 0) ∂(bernoulliThinPMF 1).toMeasure = v := by
  intro γ v
  refine ⟨integral_bernoulliThinPMF_div_of_nonneg
    (firstOrderBernoulliParam_nonneg net θ hC₁.le T ω p k)
    (firstOrderBernoulliParam_le_one net θ C₁ T ω p k) fun hγ0 ↦ ?_,
    by simpa using integral_bernoulliThinPMF_div zero_lt_one le_rfl v⟩
  rcases min_eq_iff.mp hγ0 with ⟨h1, _⟩ | ⟨hprod, _⟩
  · linarith
  · rcases mul_eq_zero.mp hprod with hdiv | hsum
    · simp [v, jumpIntervalLen_eq_zero_of_sub hp (div_eq_zero_iff.mp hdiv |>.resolve_right hC₁.ne')]
    · have ha : 0 ≤ ∑ i' : Fin d, 2 * |partialDeriv i' (net.propensity k (ω p).1) θ| :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hb_nn : 0 ≤ ∑ i' : Fin d, ∑ j' : Fin d,
          |partialDeriv2 i' j' (net.propensity k (ω p).1) θ| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hb0 : ∑ i' : Fin d, ∑ j' : Fin d,
          |partialDeriv2 i' j' (net.propensity k (ω p).1) θ| = 0 := by
        dsimp only [firstOrderWeight] at hsum
        linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hb0 i (Finset.mem_univ i)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hi0
        j (Finset.mem_univ j)
      dsimp only [v]; rw [abs_eq_zero.mp hij0, zero_mul]

theorem firstOrderWeight_sum_polyGrowth (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)}
    (hpoly1 : ∀ i : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    (hpoly2 : ∀ i j : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {θ : Fin d → ℝ} (hθ : θ ∈ U) :
    HasPolyGrowth (fun y ↦ ∑ k : Fin M, firstOrderWeight net θ k y) := by
  have h1 (i : Fin d) : ∃ K ≥ (0 : ℝ), ∃ m : ℕ,
      ∀ k x, |partialDeriv i (net.propensity k x) θ| ≤ K * popLyapunov m x := by
    obtain ⟨K, hK, m, hbd⟩ := exists_uniform_nat_pow_bound (hpoly1 i)
    exact ⟨K, hK, m, fun k x ↦ hbd k x θ hθ⟩
  have h2 (i j : Fin d) : ∃ K ≥ (0 : ℝ), ∃ m : ℕ,
      ∀ k x, |partialDeriv2 i j (net.propensity k x) θ| ≤ K * popLyapunov m x := by
    obtain ⟨K, hK, m, hbd⟩ := exists_uniform_nat_pow_bound (hpoly2 i j)
    exact ⟨K, hK, m, fun k x ↦ hbd k x θ hθ⟩
  choose K1 hK1 m1 hm1 using h1; choose K2 hK2 m2 hm2 using h2
  let mMax := max (Finset.univ.sup m1) (Finset.univ.sup fun p : Fin d × Fin d ↦ m2 p.1 p.2)
  let Ktot := (M : ℝ) * (∑ i : Fin d, 2 * K1 i + ∑ i : Fin d, ∑ j : Fin d, K2 i j)
  refine (hasPolyGrowth_iff_nat_pow _).mpr ⟨Ktot, mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg zero_le_two (hK1 i))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hK2 i j)), mMax, fun y ↦ ?_⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))]
  calc (∑ k : Fin M, firstOrderWeight net θ k y)
      ≤ ∑ _k : Fin M, ((∑ i : Fin d, 2 * K1 i + ∑ i : Fin d, ∑ j : Fin d, K2 i j) *
          popLyapunov mMax y) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [firstOrderWeight, add_mul, Finset.sum_mul, Finset.sum_mul]
          refine add_le_add (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ?_)
            (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum (s := Finset.univ) fun j _ ↦
                (hm2 i j k y).trans (mul_le_mul_of_nonneg_left (popLyapunov_mono_degree
                  ((Finset.le_sup (f := fun p : Fin d × Fin d ↦ m2 p.1 p.2)
                    (Finset.mem_univ (i, j))).trans (le_max_right _ _)) y) (hK2 i j)))
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((hm1 i k y).trans
            (mul_le_mul_of_nonneg_left (popLyapunov_mono_degree
              ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)) y) (hK1 i))) zero_le_two
    _ = Ktot * (1 + (stateNorm y : ℝ)) ^ mMax := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, popLyapunov_apply]; dsimp [Ktot]; ring

private lemma expected_firstOrderBernoulli_integrable_and_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hpoly1 : ∀ i : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    (hpoly2 : ∀ i j : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) :
    let C₁ := firstOrderCostNorm net θ x₀ T μ₁
    Integrable (fun ω ↦ ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M, ∫ b, (if b then (1 : ℝ) else 0)
        ∂(bernoulliThinPMF (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure
      else 0) (net.srnLaw θ x₀) ∧
    ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M, ∫ b, (if b then (1 : ℝ) else 0)
        ∂(bernoulliThinPMF (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure
      else 0) ∂net.srnLaw θ x₀ ≤ μ₁ := by
  intro C₁; have hC₁_nn : 0 ≤ C₁ := firstOrderCostNorm_nonneg net θ x₀ T hμ₁
  have hcongr : ∀ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M, ∫ b, (if b then (1 : ℝ) else 0)
        ∂(bernoulliThinPMF (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure else 0) =
      ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k else 0 := fun ω ↦
    tsum_congr fun p ↦ by
      split_ifs
      · exact Finset.sum_congr rfl fun k _ ↦ integral_bernoulliThinPMF_indicator_one
          (firstOrderBernoulliParam_nonneg net θ hC₁_nn T ω p k)
          (firstOrderBernoulliParam_le_one net θ C₁ T ω p k)
      · rfl
  simp_rw [hcongr]
  rcases eq_or_lt_of_le hC₁_nn with hC0 | hCpos
  · simp [firstOrderBernoulliParam_def, ← hC0, hμ₁.le]
  · let w : (Fin N → ℕ) → ℝ := fun y ↦ ∑ k : Fin M, firstOrderWeight net θ k y
    obtain ⟨K, hK, m, hbd⟩ := hasPolyGrowth_le_mul_popLyapunov
      (firstOrderWeight_sum_polyGrowth net hpoly1 hpoly2 hθ)
    obtain ⟨cM, hcM, hmomM⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn m
    have hrhs_int : Integrable (fun ω ↦ (1 / C₁) * ∫ s in (0 : ℝ)..(T : ℝ),
        w (jumpProcess ω s.toNNReal)) (net.srnLaw θ x₀) :=
      ((ReactionNetwork.trajectory_integral_fubini_of_lyapunov (t := T) (G := fun _ y ↦ w y)
        (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ m · x₀)
        (hmomM θ hθ · x₀) hcM (fun _ ↦ measurable_const) hK fun _ _ y ↦ hbd y).2.1).const_mul _
    have hae_le : ∀ᵐ ω ∂net.srnLaw θ x₀,
        (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
          ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k else 0) ≤
        (1 / C₁) * ∫ s in (0 : ℝ)..(T : ℝ), w (jumpProcess ω s.toNNReal) := by
      filter_upwards [net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀] with ω hfin
      refine tsum_jumpTime_lt_le_integral (hfin T) fun p _ ↦ ?_
      have heq : (1 / C₁) * (jumpIntervalLen ω T p * w (ω p).1) =
          ∑ k : Fin M, (jumpIntervalLen ω T p / C₁) * firstOrderWeight net θ k (ω p).1 := by
        dsimp only [w]; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq]; exact Finset.sum_le_sum fun k _ ↦ min_le_right _ _
    have hlhs_int := Integrable.mono' hrhs_int (aestronglyMeasurable_tsum_jumpTime_lt
      (net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀ |>.mono fun _ h ↦ h T)
      fun p ↦ Finset.measurable_sum _ fun k _ ↦ measurable_firstOrderBernoulliParam net θ C₁ T p k)
      (hae_le.mono fun ω hle ↦ by
        rw [Real.norm_of_nonneg (tsum_nonneg fun p ↦ by
          split_ifs
          · exact Finset.sum_nonneg fun k _ ↦ firstOrderBernoulliParam_nonneg net θ hC₁_nn T ω p k
          · exact le_rfl)]
        exact hle)
    have hC_eq : μ₁ * C₁ = ∫ ω, (∫ s in (0 : ℝ)..(T : ℝ), w (jumpProcess ω s.toNNReal))
        ∂net.srnLaw θ x₀ := by dsimp [C₁, firstOrderCostNorm, w]; field_simp [hμ₁.ne']
    refine ⟨hlhs_int, ?_⟩
    calc ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
            ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k else 0) ∂net.srnLaw θ x₀
        ≤ ∫ ω, (1 / C₁) * (∫ s in (0 : ℝ)..(T : ℝ), w (jumpProcess ω s.toNNReal))
            ∂net.srnLaw θ x₀ := integral_mono_ae hlhs_int hrhs_int hae_le
      _ = μ₁ := by rw [integral_const_mul, ← hC_eq]; field_simp [hCpos.ne']

/-- Integrability of the expected first-order Bernoulli pair count on `net.srnLaw θ x₀`. -/
theorem integrable_expectedFirstOrderBernoulli (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hpoly1 : ∀ i : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    (hpoly2 : ∀ i j : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) :
    let C₁ := firstOrderCostNorm net θ x₀ T μ₁
    Integrable (fun ω ↦ ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M, ∫ b, (if b then (1 : ℝ) else 0)
        ∂(bernoulliThinPMF (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure
      else 0) (net.srnLaw θ x₀) :=
  (expected_firstOrderBernoulli_integrable_and_le net hdyn hpoly1 hpoly2 hθ x₀ T hμ₁).1

/-- First-order Bernoulli modulation cost bound (Eq. (29), `main.tex:455`):
`𝔼[∑_{p:σ_p < T} ∑_k β_{pk}] ≤ μ₁`. -/
theorem expected_firstOrderBernoulli_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hpoly1 : ∀ i : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    (hpoly2 : ∀ i j : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ : ℝ} (hμ₁ : 0 < μ₁) :
    let C₁ := firstOrderCostNorm net θ x₀ T μ₁
    ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M, ∫ b, (if b then (1 : ℝ) else 0)
        ∂(bernoulliThinPMF (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure
      else 0) ∂net.srnLaw θ x₀ ≤ μ₁ :=
  (expected_firstOrderBernoulli_integrable_and_le net hdyn hpoly1 hpoly2 hθ x₀ T hμ₁).2

/-- Second-order Bernoulli modulation probability `γ_{pkx q ℓ}` (Eq. (30), `main.tex:461-464`). -/
def secondOrderBernoulliParam (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₂ : ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ)
    (ω₁ : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) (q : ℕ) (ℓ : Fin M)
    (fstSide : Bool) : ℝ :=
  let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
  let x := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
  min 1 ((jumpIntervalLen ω T p * jumpIntervalLen ω₁ rem q / C₂) *
    ∑ j : Fin d, |partialDeriv j (net.propensity ℓ x) θ|)

theorem secondOrderBernoulliParam_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₂ : ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ)
    (ω₁ : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) (q : ℕ) (ℓ : Fin M)
    (fstSide : Bool) :
    secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ fstSide =
      min 1 ((jumpIntervalLen ω T p *
        jumpIntervalLen ω₁ (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) q / C₂) *
        ∑ j : Fin d,
          |partialDeriv j
            (net.propensity ℓ (if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2)) θ|) := by rfl

theorem secondOrderBernoulliParam_nonneg (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ)
    (ω₁ : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) (q : ℕ) (ℓ : Fin M)
    (fstSide : Bool) :
    0 ≤ secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ fstSide := by
  rw [secondOrderBernoulliParam_def net]
  exact le_min zero_le_one (mul_nonneg (div_nonneg (mul_nonneg (jumpIntervalLen_nonneg _ _ _)
    (jumpIntervalLen_nonneg _ _ _)) hC₂) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

theorem secondOrderBernoulliParam_le_one (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (C₂ : ℝ)
    (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ)
    (ω₁ : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) (q : ℕ) (ℓ : Fin M)
    (fstSide : Bool) :
    secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ fstSide ≤ 1 := by
  rw [secondOrderBernoulliParam_def net]
  exact min_le_left _ _

/-- Horvitz–Thompson Bernoulli thinning unbiasedness for the second term
(Eq. (25), `main.tex:428`) and the `γ = 1` specialization. -/
theorem bernoulli_secondTerm_unbiased (net : ReactionNetwork N M d) (j : Fin d)
    (θ : Fin d → ℝ) {C₂ : ℝ} (hC₂ : 0 < C₂) (T : ℝ≥0)
    (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) (p : ℕ)
    (ω₁ : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) (q : ℕ) (ℓ : Fin M)
    (fstSide : Bool) (hp : jumpTime ω p < (T : ℝ≥0∞))
    (hq : jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞))
    (g : ℝ → ℝ → ℝ) :
    let γ₂ := secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ fstSide
    let x := if fstSide then (ω₁ q).1.1 else (ω₁ q).1.2
    let rem : ℝ≥0∞ := (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
    let v := partialDeriv j (net.propensity ℓ x) θ *
      ∫ u in (jumpTime ω₁ q).toReal..(min (jumpTime ω₁ (q + 1)) rem).toReal,
        ∫ s in (jumpTime ω p).toReal..min ((min (jumpTime ω (p +
          1)) (T : ℝ≥0∞)).toReal) ((T : ℝ) - u),
          g u s
    ∫ b, (if b then v / γ₂ else 0) ∂(bernoulliThinPMF γ₂).toMeasure = v ∧
      ∫ b, (if b then v / (1 : ℝ) else 0) ∂(bernoulliThinPMF 1).toMeasure = v := by
  intro γ₂ x rem v
  refine ⟨integral_bernoulliThinPMF_div_of_nonneg
    (secondOrderBernoulliParam_nonneg net θ hC₂.le T ω p ω₁ q ℓ fstSide)
    (secondOrderBernoulliParam_le_one net θ C₂ T ω p ω₁ q ℓ fstSide) fun hγ0 ↦ ?_,
    by simpa using integral_bernoulliThinPMF_div zero_lt_one le_rfl v⟩
  rcases min_eq_iff.mp hγ0 with ⟨h1, _⟩ | ⟨hprod, _⟩
  · linarith
  · rcases mul_eq_zero.mp hprod with hdiv | hsum
    · rcases mul_eq_zero.mp (div_eq_zero_iff.mp hdiv |>.resolve_right hC₂.ne') with hδp | hδq
      · have heq := jumpIntervalLen_eq_zero_of_sub hp hδp
        have hs0 : ∀ u ∈ Set.uIcc (jumpTime ω₁ q).toReal (min (jumpTime ω₁ (q + 1)) rem).toReal,
            ∫ s in (jumpTime ω p).toReal..min ((min (jumpTime ω (p + 1)) (T : ℝ≥0∞)).toReal)
              ((T : ℝ) - u), g u s = 0 := fun u hu ↦ by
          have hab := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top
            (min_le_right _ _)) (le_min (monotone_jumpTime ω₁ (Nat.le_succ q)) hq.le)
          rw [Set.uIcc_of_le hab] at hu
          have hrem_nn : 0 ≤ (T : ℝ) - (jumpTime ω p).toReal :=
            sub_nonneg.mpr
              ((ENNReal.toReal_mono ENNReal.coe_ne_top hp.le).trans_eq (ENNReal.coe_toReal T))
          have hrem_le : (min (jumpTime ω₁ (q + 1)) rem).toReal ≤ (T : ℝ) - (jumpTime ω p).toReal :=
            (ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ rem)).trans_eq
              (by simpa only [rem, ENNReal.coe_toReal] using Real.coe_toNNReal _ hrem_nn)
          rw [heq, min_eq_left (by linarith [hu.2, hrem_le]), intervalIntegral.integral_same]
        simp [v, intervalIntegral.integral_congr hs0]
      · dsimp only [v]
        rw [jumpIntervalLen_eq_zero_of_sub hq hδq, intervalIntegral.integral_same, mul_zero]
    · have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum
        j (Finset.mem_univ j)
      dsimp only [v, x]; rw [abs_eq_zero.mp hj0, zero_mul]

/-- Literal second-order normalization constant `C₂` from Eq. (31) (`main.tex:470`),
weighting by `1_{γ_{pk} = 1}` instead of `γ_{pk}`. -/
def literalSecondOrderCostNorm (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (μ₁ μ₂ : ℝ) : ℝ :=
  let C₁ := firstOrderCostNorm net θ x₀ T μ₁
  (1 / μ₂) * ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
    ∑ k : Fin M, (if firstOrderBernoulliParam net θ C₁ T ω p k = 1 then (1 : ℝ) else 0) *
      jumpIntervalLen ω T p *
      ∫ ω₁, (∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
        secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
        ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
  else 0) ∂net.srnLaw θ x₀

/-- ## Formalization note (Eqs. (31)–(32), `main.tex:470-483`)

Repaired second-order normalization constant `C₂^{\mathrm{rep}}` replacing `1_{γ_{pk} = 1}`
by `γ_{pk} = 𝔼[β_{pk} | ℱ]` (`main.tex:470`). -/
def repairedSecondOrderCostNorm (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (μ₁ μ₂ : ℝ) : ℝ :=
  let C₁ := firstOrderCostNorm net θ x₀ T μ₁
  (1 / μ₂) * ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
    ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k *
      jumpIntervalLen ω T p *
      ∫ ω₁, (∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
        secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
        ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
  else 0) ∂net.srnLaw θ x₀

theorem repairedSecondOrderCostNorm_nonneg (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 ≤ repairedSecondOrderCostNorm net θ x₀ T μ₁ μ₂ := by
  refine mul_nonneg (by positivity) (integral_nonneg fun ω ↦ tsum_nonneg fun p ↦ ?_)
  split_ifs with hp
  · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg
      (firstOrderBernoulliParam_nonneg net θ (firstOrderCostNorm_nonneg net θ x₀ T hμ₁) T ω p k)
      (jumpIntervalLen_nonneg _ _ _)) (integral_nonneg fun ω₁ ↦
      intervalIntegral.integral_nonneg (sub_nonneg.mpr
        ((ENNReal.toReal_mono ENNReal.coe_ne_top hp.le).trans_eq (ENNReal.coe_toReal T)))
        fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          add_nonneg (abs_nonneg _) (abs_nonneg _))
  · exact le_rfl

/-- True expected number of second-order auxiliary process pairs generated by the
Bernoulli-modulated Double BPA (`β_{pk}`, `β_{pk1qℓ}`, `β_{pk2qℓ}`) with constants `C₁, C₂`. -/
def expectedSecondOrderPairCount (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (C₁ C₂ : ℝ) : ℝ :=
  ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
    ∑ k : Fin M,
      (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
        (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure) *
      ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
        then ∑ ℓ : Fin M,
          ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
            (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true)).toMeasure) +
           (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
            (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false)).toMeasure))
        else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
  else 0) ∂net.srnLaw θ x₀

theorem expectedSecondOrderPairCount_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) (T : ℝ≥0) (C₁ C₂ : ℝ) :
    expectedSecondOrderPairCount net θ x₀ T C₁ C₂ =
      ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M,
          (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
            (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure) *
          ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
            then ∑ ℓ : Fin M,
              ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
                (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true)).toMeasure) +
               (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
                (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false)).toMeasure))
            else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) ∂net.srnLaw θ x₀ := by rfl

/-- ## Mathematical note (Eqs. (31)–(32), `main.tex:470-483`)

Counterexample refuting the literal Eq. (32) bound (`main.tex:470-483`) for Eq. (31). -/
theorem literal_c2_bound_counterexample :
    let net : ReactionNetwork 1 2 1 :=
      { stoich := fun _ _ ↦ 0
        propensity := fun k _ θ ↦ if k = 0 then 3 * θ 0 else θ 0 }
    let U : Set (Fin 1 → ℝ) := {ξ | 0 < ξ 0}
    let θ : Fin 1 → ℝ := fun _ ↦ 1 / 100
    let x₀ : Fin 1 → ℕ := fun _ ↦ 0
    ∃ μ₁ > (0 : ℝ), ∃ μ₂ > (0 : ℝ),
      IsOpen U ∧ θ ∈ U ∧
      net.SatisfiesPropensityDynkinOn U ∧ net.SatisfiesPropensityRegularityOn U 0 0 ∧
      0 < literalSecondOrderCostNorm net θ x₀ 1 μ₁ μ₂ ∧
      μ₂ < expectedSecondOrderPairCount net θ x₀ 1 (firstOrderCostNorm net θ x₀ 1 μ₁)
        (literalSecondOrderCostNorm net θ x₀ 1 μ₁ μ₂) := by
  let net : ReactionNetwork 1 2 1 :=
    { stoich := fun _ _ ↦ 0, propensity := fun k _ θ ↦ if k = 0 then 3 * θ 0 else θ 0 }
  let U : Set (Fin 1 → ℝ) := {ξ | 0 < ξ 0}; let θ : Fin 1 → ℝ := fun _ ↦ 1 / 100
  let x₀ : Fin 1 → ℕ := fun _ ↦ 0
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hθ : θ ∈ U := by simp [U, θ]
  have hdyn : net.SatisfiesPropensityDynkinOn U := by
    rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
    refine ⟨fun k x ξ hξ ↦ by fin_cases k <;> simp [net] <;> linarith [show 0 < ξ 0 from hξ],
      fun k x ξ _ _ ↦ by simp [net], 1, zero_lt_one, fun x ξ _ ↦ ?_⟩
    have h0 : positiveDriftSet net.stoich = ∅ := by rw [positiveDriftSet_def]; ext k; simp [net]
    rw [h0, Finset.sum_empty]; exact mul_nonneg zero_le_one (by positivity)
  have hd_k (k : Fin 2) (x : Fin 1 → ℕ) (ξ : Fin 1 → ℝ) :
      partialDeriv 0 (net.propensity k x) ξ = if k = 0 then 3 else 1 := by
    rw [partialDeriv_apply]; fin_cases k
    · have hf : (fun t : ℝ ↦ net.propensity ⟨0, by omega⟩ x (ξ + t • Pi.single 0 (1 : ℝ))) =
          fun t : ℝ ↦ 3 * (ξ 0 + t) := funext fun t ↦ by simp [net]
      rw [hf]
      simp
    · have hf : (fun t : ℝ ↦ net.propensity ⟨1, by omega⟩ x (ξ + t • Pi.single 0 (1 : ℝ))) =
          fun t : ℝ ↦ ξ 0 + t := funext fun t ↦ by simp [net]
      rw [hf]
      simp
  have hd2 (k : Fin 2) (x : Fin 1 → ℕ) (ξ : Fin 1 → ℝ) :
      partialDeriv2 0 0 (net.propensity k x) ξ = 0 := by
    rw [partialDeriv2_apply, partialDeriv_apply]
    have hf : (fun t : ℝ ↦ partialDeriv 0 (net.propensity k x) (ξ + t • Pi.single 0 (1 : ℝ))) =
        fun _ ↦ if k = 0 then (3 : ℝ) else 1 := funext fun _ ↦ hd_k k x _
    rw [hf, deriv_const]
  have hreg : net.SatisfiesPropensityRegularityOn U 0 0 := by
    rw [ReactionNetwork.satisfiesPropensityRegularityOn_def]
    refine ⟨fun k x ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k
      · exact (((contDiff_const (c := (3 : ℝ))).mul (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff : ContDiff ℝ 3 _).contDiffOn).congr
          fun ξ _ ↦ by simp [net, ContinuousLinearMap.proj_apply]
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
          0).contDiff.contDiffOn : ContDiffOn ℝ 3 _ U).congr
          fun ξ _ ↦ by simp [net, ContinuousLinearMap.proj_apply]
    · exact ⟨3, by norm_num, 0, le_rfl, fun x ξ _ ↦ by
        rw [hd_k]; fin_cases k <;> simp; norm_num⟩
    · exact ⟨3, by norm_num, 0, le_rfl, fun x ξ _ ↦ by
        rw [hd_k]; fin_cases k <;> simp; norm_num⟩
    · exact ⟨0, le_rfl, 0, le_rfl, fun x ξ _ ↦ by rw [hd2]; norm_num⟩
  have hC₁ : firstOrderCostNorm net θ x₀ 1 2 = 4 := by
    rw [firstOrderCostNorm_def]
    have hconst : ∀ (ω : ℕ → (Fin 1 → ℕ) × ℝ≥0∞) (s : ℝ),
        (∑ k : Fin 2, firstOrderWeight net θ k (jumpProcess ω s.toNNReal)) = 8 :=
      fun ω s ↦ by
        dsimp only [firstOrderWeight]
        simp only [Fin.sum_univ_two, Fin.sum_univ_one]
        rw [hd_k 0, hd_k 1, hd2 0, hd2 1]
        norm_num
    simp_rw [hconst]
    simp
    norm_num
  have hw2_eq (p : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : secondOrderPairWeight net θ p = 8 := by
    simp only [secondOrderPairWeight, Fin.sum_univ_two, Fin.sum_univ_one, hd_k]; norm_num
  let fLit : (ℕ → (Fin 1 → ℕ) × ℝ≥0∞) → ℝ := fun ω ↦ ∑' p : ℕ, if jumpTime ω p < 1 then
    ∑ k : Fin 2, (if firstOrderBernoulliParam net θ 4 1 ω p k = 1 then (1 : ℝ) else 0) *
      jumpIntervalLen ω 1 p * (8 * ((1 : ℝ) - (jumpTime ω p).toReal)) else 0
  let fRep : (ℕ → (Fin 1 → ℕ) × ℝ≥0∞) → ℝ := fun ω ↦ ∑' p : ℕ, if jumpTime ω p < 1 then
    ∑ k : Fin 2, firstOrderBernoulliParam net θ 4 1 ω p k *
      jumpIntervalLen ω 1 p * (8 * ((1 : ℝ) - (jumpTime ω p).toReal)) else 0
  let P := net.srnLaw θ x₀; let E : Set (ℕ → (Fin 1 → ℕ) × ℝ≥0∞) := {ω | (1 : ℝ≥0∞) < (ω 1).2}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_snd.comp (measurable_pi_apply 1))
  have hE_pos : 0 < P.real E := by
    have hgt := jumpChainLaw_waiting_gt_real net.srnJumpMap (net.srnRate θ) (totalJumpRate_nonneg
      fun k ↦ by rw [ReactionNetwork.srnRate_apply]; exact
        ((ReactionNetwork.satisfiesPropensityDynkinOn_def net U).mp hdyn).1 k x₀ θ hθ) zero_le_one
    rw [show P = net.srnLaw θ x₀ from rfl, ReactionNetwork.srnLaw_def]
    have hE_eq : E = {ω | ENNReal.ofReal 1 < (ω 1).2} := by ext ω; simp [E]
    rw [hE_eq, hgt]
    exact Real.exp_pos _
  have hE_val (ω : ℕ → (Fin 1 → ℕ) × ℝ≥0∞) (hω : ω ∈ E) : fLit ω = 8 ∧ fRep ω = 12 := by
    have h1 : (1 : ℝ≥0∞) < jumpTime ω 1 := by simpa [E, jumpTime_def] using hω
    have hsp (g : ℕ → ℝ) (p : ℕ) (hp : p ∉ Finset.range 1) :
        (if jumpTime ω p < 1 then g p else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (h1.le.trans (monotone_jumpTime ω
        (Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hz ↦
          (Finset.mem_range.not.mp hp) (hz ▸ zero_lt_one))))))
    have hδ0 : jumpIntervalLen ω (1 : ℝ≥0∞) 0 = 1 := by
      simp [jumpIntervalLen, jumpTime_zero, min_eq_right h1.le]
    have hg0 : firstOrderBernoulliParam net θ 4 1 ω 0 0 = 1 := by
      rw [firstOrderBernoulliParam_def, ENNReal.coe_one, hδ0]
      dsimp only [firstOrderWeight]
      simp only [Fin.sum_univ_one]
      rw [hd_k 0, hd2 0]
      norm_num
    have hg1 : firstOrderBernoulliParam net θ 4 1 ω 0 1 = 1 / 2 := by
      rw [firstOrderBernoulliParam_def, ENNReal.coe_one, hδ0]
      dsimp only [firstOrderWeight]
      simp only [Fin.sum_univ_one]
      rw [hd_k 1, hd2 1]
      norm_num
    dsimp only [fLit, fRep]
    rw [tsum_eq_sum (hsp _), tsum_eq_sum (hsp _), Finset.sum_range_one, Finset.sum_range_one]
    simp only [jumpTime_zero, ENNReal.toReal_zero, Fin.sum_univ_two, hδ0, hg0, hg1]
    norm_num
  have hfin1 : ∀ᵐ ω ∂P, jumpCountAt ω 1 < ⊤ :=
    net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀ |>.mono fun _ h ↦ h 1
  have hbd_ae : ∀ᵐ ω ∂P, 0 ≤ fLit ω ∧ fLit ω ≤ fRep ω ∧ fRep ω ≤ 16 := by
    filter_upwards [hfin1] with ω hfin1
    obtain ⟨K₀, hK₀⟩ := exists_range_jumpTime_lt hfin1
    have hsp (g : ℕ → ℝ) (p : ℕ) (hp : p ∉ Finset.range (K₀ + 1)) :
        (if jumpTime ω p < (1 : ℝ≥0∞) then g p else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ False.elim (hK₀ p hp (by simpa only [ENNReal.coe_one] using h))
    have hrem_nn {p} (hp : jumpTime ω p < (1 : ℝ≥0∞)) : 0 ≤ (1 : ℝ) - (jumpTime ω p).toReal :=
      sub_nonneg.mpr ((ENNReal.toReal_mono ENNReal.one_ne_top hp.le).trans_eq ENNReal.toReal_one)
    refine ⟨tsum_nonneg fun p ↦ by
      split_ifs with hp
      · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (by split_ifs <;> norm_num)
          (jumpIntervalLen_nonneg _ _ _)) (mul_nonneg (by norm_num) (hrem_nn hp))
      · exact le_rfl, ?_, ?_⟩
    · dsimp only [fLit, fRep]; rw [tsum_eq_sum (hsp _), tsum_eq_sum (hsp _)]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      split_ifs with hp
      · exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by split_ifs with h1 <;> [exact h1.ge;
            exact firstOrderBernoulliParam_nonneg net θ (by norm_num) 1 ω p k])
          (jumpIntervalLen_nonneg _ _ _)) (mul_nonneg (by norm_num) (hrem_nn hp))
      · exact le_rfl
    · have hle := tsum_jumpTime_lt_le_integral hfin1 (w := fun _ ↦ (16 : ℝ)) (c := 1) fun p hp ↦ by
        simp only [one_mul, ENNReal.coe_one] at hp ⊢
        calc ∑ k : Fin 2, firstOrderBernoulliParam net θ 4 1 ω p k * jumpIntervalLen ω 1 p *
                (8 * ((1 : ℝ) - (jumpTime ω p).toReal))
            ≤ ∑ _k : Fin 2, 1 * (jumpIntervalLen ω 1 p * 8) :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [mul_assoc (firstOrderBernoulliParam net θ 4 1 ω p k)]
                exact mul_le_mul (firstOrderBernoulliParam_le_one net θ 4 1 ω p k)
                  (mul_le_mul_of_nonneg_left
                  (by linarith [ENNReal.toReal_nonneg (a := jumpTime ω p)])
                  (jumpIntervalLen_nonneg _ _ _)) (mul_nonneg (jumpIntervalLen_nonneg _ _ _)
                  (by linarith [hrem_nn hp])) zero_le_one
          _ = jumpIntervalLen ω (1 : ℝ≥0) p * 16 := by simp; ring
      simpa only [fRep, ENNReal.coe_one, NNReal.coe_one, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, one_mul, mul_one] using hle
  have hmeas_rem (p : ℕ) : Measurable (fun ω : ℕ → (Fin 1 → ℕ) × ℝ≥0∞ ↦
      8 * ((1 : ℝ) - (jumpTime ω p).toReal)) :=
    measurable_const.mul
      (measurable_const.sub (ENNReal.measurable_toReal.comp (measurable_jumpTime p)))
  have hfLit_int : Integrable fLit P := Integrable.mono' (integrable_const (16 : ℝ))
    (aestronglyMeasurable_tsum_jumpTime_lt hfin1 fun p ↦ Finset.measurable_sum _ fun k _ ↦
      ((Measurable.ite ((measurableSet_singleton 1).preimage
          (measurable_firstOrderBernoulliParam net θ 4 1 p k))
          measurable_const measurable_const).mul
        (measurable_jumpIntervalLen 1 p)).mul (hmeas_rem p))
    (hbd_ae.mono fun ω ⟨h0, h1, h2⟩ ↦ by rw [Real.norm_of_nonneg h0]; linarith)
  have hfRep_int : Integrable fRep P := Integrable.mono' (integrable_const (16 : ℝ))
    (aestronglyMeasurable_tsum_jumpTime_lt hfin1 fun p ↦ Finset.measurable_sum _ fun k _ ↦
      ((measurable_firstOrderBernoulliParam net θ 4 1 p k).mul
        (measurable_jumpIntervalLen 1 p)).mul (hmeas_rem p))
    (hbd_ae.mono fun ω ⟨h0, h1, h2⟩ ↦ by rw [Real.norm_of_nonneg (h0.trans h1)]; exact h2)
  let A_lit := ∫ ω, fLit ω ∂P; let A_rep := ∫ ω, fRep ω ∂P
  have hA_lit_pos : 0 < A_lit := by
    have h1 : (8 : ℝ) * P.real E = ∫ ω in E, fLit ω ∂P := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (μ := P) (s := E)]
      exact setIntegral_congr_fun (μ := P) hE_meas fun ω hω ↦ (hE_val ω hω).1.symm
    linarith [setIntegral_le_integral (s := E) hfLit_int (hbd_ae.mono fun ω ⟨h0, _⟩ ↦ h0),
      mul_pos (by norm_num : (0 : ℝ) < 8) hE_pos]
  have hA_lt : A_lit < A_rep := by
    have h1 : (4 : ℝ) * P.real E = ∫ ω in E, (fRep ω - fLit ω) ∂P := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (μ := P) (s := E)]
      exact setIntegral_congr_fun (μ := P) hE_meas fun ω hω ↦ by
        rw [(hE_val ω hω).1, (hE_val ω hω).2]; norm_num
    have h2 : ∫ ω in E, (fRep ω - fLit ω) ∂P ≤ A_rep - A_lit := by
      rw [← integral_sub hfRep_int hfLit_int]
      exact setIntegral_le_integral (s := E) (hfRep_int.sub hfLit_int)
        (hbd_ae.mono fun ω ⟨_, h1, _⟩ ↦ sub_nonneg.mpr h1)
    linarith [mul_pos (by norm_num : (0 : ℝ) < 4) hE_pos]
  let μ₂ : ℝ := min 1 (A_lit / 8)
  have hμ₂ : 0 < μ₂ := lt_min zero_lt_one (div_pos hA_lit_pos (by norm_num))
  have hC₂_eq : literalSecondOrderCostNorm net θ x₀ 1 2 μ₂ = (1 / μ₂) * A_lit := by
    rw [literalSecondOrderCostNorm, hC₁]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ tsum_congr fun p ↦ ?_)
    simp only [ENNReal.coe_one, NNReal.coe_one]; split_ifs
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      simp_rw [hw2_eq, intervalIntegral.integral_const, smul_eq_mul, integral_const,
        smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_zero,
        mul_comm _ (8 : ℝ)]
    · rfl
  have hC₂_ge : 8 ≤ literalSecondOrderCostNorm net θ x₀ 1 2 μ₂ := by
    rw [hC₂_eq, one_div_mul_eq_div, le_div_iff₀ hμ₂]; linarith [min_le_right (1 : ℝ) (A_lit / 8)]
  have hpair_eq : expectedSecondOrderPairCount net θ x₀ 1 4
      (literalSecondOrderCostNorm net θ x₀ 1 2 μ₂) =
      (1 / literalSecondOrderCostNorm net θ x₀ 1 2 μ₂) * A_rep := by
    let C₂ := literalSecondOrderCostNorm net θ x₀ 1 2 μ₂
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by norm_num) hC₂_ge
    rw [expectedSecondOrderPairCount_def, ← integral_const_mul (1 / C₂)]
    refine integral_congr_ae ?_
    filter_upwards [hfin1] with ω _; rw [← tsum_mul_left]; refine tsum_congr fun p ↦ ?_
    by_cases hp : jumpTime ω p < (1 : ℝ≥0∞)
    · have hp' : jumpTime ω p < ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hp
      simp only [hp, ↓reduceIte, ENNReal.coe_one, NNReal.coe_one]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_bernoulliThinPMF_indicator_one
        (firstOrderBernoulliParam_nonneg net θ (by norm_num) 1 ω p k)
        (firstOrderBernoulliParam_le_one net θ 4 1 ω p k)]
      let remNN : ℝ≥0 := ((1 : ℝ) - (jumpTime ω p).toReal).toNNReal
      let rem : ℝ≥0∞ := (remNN : ℝ≥0∞)
      have hremNN : (remNN : ℝ) = (1 : ℝ) - (jumpTime ω p).toReal :=
        Real.coe_toNNReal _ (sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.one_ne_top hp.le))
      have hcongr_ω₁ : ∀ᵐ ω₁ ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1),
          (∑' q : ℕ, if jumpTime ω₁ q < rem then ∑ ℓ : Fin 2,
            ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ true)).toMeasure) +
             (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ false)).toMeasure))
            else 0) =
          (jumpIntervalLen ω 1 p / C₂) * (8 * ((1 : ℝ) - (jumpTime ω p).toReal)) := by
        filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (ω p).1
          (net.srnJumpMap k (ω p).1)] with ω₁ hfin₁
        have hδp_le : jumpIntervalLen ω 1 p ≤ 1 := by
          have hp1 : jumpTime ω p < ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hp
          change jumpIntervalLen ω ((1 : ℝ≥0) : ℝ≥0∞) p ≤ 1
          rw [jumpIntervalLen_eq_sub hp1]
          have hmin : (min (jumpTime ω (p + 1)) ((1 : ℝ≥0) : ℝ≥0∞)).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.coe_ne_top
              (min_le_right (jumpTime ω (p + 1)) ((1 : ℝ≥0) : ℝ≥0∞))
          linarith [ENNReal.toReal_nonneg (a := jumpTime ω p)]
        have hδq_le (q : ℕ) : jumpIntervalLen ω₁ rem q ≤ 1 := by
          rw [jumpIntervalLen]
          have h2 : rem.toReal ≤ 1 := by
            rw [show rem = (remNN : ℝ≥0∞) from rfl, ENNReal.coe_toReal, hremNN]
            linarith [ENNReal.toReal_nonneg (a := jumpTime ω p)]
          exact (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
            tsub_le_self).trans
            ((ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_right _ _)).trans h2)
        have hts := tsum_jumpTime_lt_eq_integral (hfin₁ remNN)
          (g := fun q ↦ ∑ ℓ : Fin 2,
            ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ true)).toMeasure) +
             (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ false)).toMeasure)))
          (w := fun _ ↦ (8 : ℝ)) (c := jumpIntervalLen ω 1 p / C₂) fun q hq ↦ by
          have hle1 (ℓ : Fin 2) (side : Bool) :
              (jumpIntervalLen ω 1 p * jumpIntervalLen ω₁ rem q / C₂) *
                ∑ j : Fin 1, |partialDeriv j (net.propensity ℓ
                  (if side then (ω₁ q).1.1 else (ω₁ q).1.2)) θ| ≤ 1 := by
            have hs : ∑ j : Fin 1, |partialDeriv j (net.propensity ℓ
                (if side then (ω₁ q).1.1 else (ω₁ q).1.2)) θ| ≤ 3 := by
              simp only [Fin.sum_univ_one, hd_k]; fin_cases ℓ <;> norm_num
            calc (jumpIntervalLen ω 1 p * jumpIntervalLen ω₁ rem q / C₂) * _
                ≤ (1 * 1 / 8) * 3 := mul_le_mul (div_le_div₀ (by positivity)
                    (mul_le_mul hδp_le (hδq_le q) (jumpIntervalLen_nonneg _ _ _) zero_le_one)
                    (by norm_num) hC₂_ge) hs (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                      (by norm_num)
              _ ≤ 1 := by norm_num
          have hterm (ℓ : Fin 2) :
              (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
                (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ true)).toMeasure) +
              (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
                (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ false)).toMeasure) =
              (jumpIntervalLen ω 1 p * jumpIntervalLen ω₁ rem q / C₂) *
                (∑ j : Fin 1, (|partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ| +
                  |partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ|)) := by
            rw [integral_bernoulliThinPMF_indicator_one
              (secondOrderBernoulliParam_nonneg net θ hC₂_pos.le 1 ω p ω₁ q ℓ true)
              (secondOrderBernoulliParam_le_one net θ C₂ 1 ω p ω₁ q ℓ true),
              integral_bernoulliThinPMF_indicator_one
              (secondOrderBernoulliParam_nonneg net θ hC₂_pos.le 1 ω p ω₁ q ℓ false)
              (secondOrderBernoulliParam_le_one net θ C₂ 1 ω p ω₁ q ℓ false)]
            dsimp only [secondOrderBernoulliParam]
            simp only [ENNReal.coe_one, NNReal.coe_one, ↓reduceIte, Bool.false_eq_true]
            have hrem_eq : (((1 : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) = rem := rfl
            rw [hrem_eq]
            conv_lhs =>
              arg 1
              rw [min_eq_right (hle1 ℓ true)]
            conv_lhs =>
              arg 2
              rw [min_eq_right (hle1 ℓ false)]
            rw [Finset.sum_add_distrib]
            ring
          simp_rw [hterm]
          rw [← Finset.mul_sum]
          have hw : (∑ ℓ : Fin 2, ∑ j : Fin 1, (|partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ| +
              |partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ|)) = 8 := by
            simp only [Fin.sum_univ_two, Fin.sum_univ_one]
            rw [hd_k 0, hd_k 1]
            norm_num
          rw [hw]; ring
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hremNN,
          mul_comm _ (8 : ℝ)] at hts
        exact hts
      have hrem_eq' : rem = (((1 : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) := rfl
      rw [hrem_eq'] at hcongr_ω₁
      change firstOrderBernoulliParam net θ 4 1 ω p k * ∫ ω₁, (∑' q : ℕ,
        if jumpTime ω₁ q < (((1 : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) then ∑ ℓ : Fin 2,
          ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
            (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ true)).toMeasure) +
           (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
            (secondOrderBernoulliParam net θ C₂ 1 ω p ω₁ q ℓ false)).toMeasure))
          else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) = _
      rw [integral_congr_ae hcongr_ω₁, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul]; ring
    · simp only [hp, ↓reduceIte, ENNReal.coe_one, mul_zero]
  refine ⟨2, zero_lt_two, μ₂, hμ₂, hU, hθ, hdyn, hreg, lt_of_lt_of_le (by norm_num) hC₂_ge, ?_⟩
  rw [hC₁, hpair_eq, hC₂_eq]
  have hC₂_pos : 0 < (1 / μ₂) * A_lit := mul_pos (one_div_pos.mpr hμ₂) hA_lit_pos
  calc μ₂ = (1 / ((1 / μ₂) * A_lit)) * A_lit := by field_simp [hμ₂.ne', hA_lit_pos.ne']
    _ < (1 / ((1 / μ₂) * A_lit)) * A_rep := mul_lt_mul_of_pos_left hA_lt (one_div_pos.mpr hC₂_pos)

private lemma measurable_rem_jumpIntervalLen (T : ℝ≥0) (q : ℕ) :
    Measurable (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × ℝ ↦
      jumpIntervalLen p.1 (((T : ℝ) - p.2).toNNReal : ℝ≥0∞) q) := by
  have hrem : Measurable (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × ℝ ↦
      (((T : ℝ) - p.2).toNNReal : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp
      (measurable_real_toNNReal.comp (measurable_const.sub measurable_snd))
  exact ENNReal.measurable_toReal.comp (((measurable_jumpTime (q + 1)).comp measurable_fst |>.min
    hrem).sub ((measurable_jumpTime q).comp measurable_fst |>.min hrem))

private lemma measurable_min_one {α : Type*} [MeasurableSpace α] {g : α → ℝ}
    (hg : Measurable g) : Measurable (fun x ↦ min (1 : ℝ) (g x)) := by
  have heq : (fun x ↦ min (1 : ℝ) (g x)) = fun x ↦ if (1 : ℝ) ≤ g x then 1 else g x :=
    funext fun x ↦ min_def 1 (g x)
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const hg) measurable_const hg

private lemma measurable_secondOrderBernoulli_summand
    (f : Fin M → (Fin N → ℕ) → ℝ) (C₂ : ℝ) (T : ℝ≥0) (q : ℕ) :
    Measurable (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦
      if jumpTime p.1 q < (((T : ℝ) - p.2.2).toNNReal : ℝ≥0∞) then ∑ ℓ : Fin M,
        (min 1 ((p.2.1 * jumpIntervalLen p.1 (((T : ℝ) - p.2.2).toNNReal : ℝ≥0∞) q / C₂) *
            f ℓ (p.1 q).1.1) +
         min 1 ((p.2.1 * jumpIntervalLen p.1 (((T : ℝ) - p.2.2).toNNReal : ℝ≥0∞) q / C₂) *
            f ℓ (p.1 q).1.2)) else 0) := by
  have hrem : Measurable
      (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦
        (((T : ℝ) - p.2.2).toNNReal : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp
      (measurable_const.sub (measurable_snd.comp measurable_snd)))
  have hlen0 : Measurable
      (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  have hlen : Measurable
      (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦
        jumpIntervalLen p.1 (((T : ℝ) - p.2.2).toNNReal : ℝ≥0∞) q) :=
    ENNReal.measurable_toReal.comp (((measurable_jumpTime (q + 1)).comp measurable_fst |>.min
      hrem).sub ((measurable_jumpTime q).comp measurable_fst |>.min hrem))
  have h1 : ∀ ℓ : Fin M, Measurable
      (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦ f ℓ (p.1 q).1.1) :=
    fun ℓ ↦ (measurable_of_countable (f ℓ)).comp
      (measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply q).comp measurable_fst)))
  have h2 : ∀ ℓ : Fin M, Measurable
      (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦ f ℓ (p.1 q).1.2) :=
    fun ℓ ↦ (measurable_of_countable (f ℓ)).comp
      (measurable_snd.comp (measurable_fst.comp ((measurable_pi_apply q).comp measurable_fst)))
  have hjt : Measurable
      (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦ jumpTime p.1 q) :=
    (measurable_jumpTime (S := (Fin N → ℕ) × (Fin N → ℕ)) q).comp measurable_fst
  have hterm : ∀ ℓ : Fin M, Measurable
      (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × (ℝ × ℝ) ↦
        min 1 ((p.2.1 * jumpIntervalLen p.1 (((T : ℝ) - p.2.2).toNNReal : ℝ≥0∞) q / C₂) *
            f ℓ (p.1 q).1.1) +
          min 1 ((p.2.1 * jumpIntervalLen p.1 (((T : ℝ) - p.2.2).toNNReal : ℝ≥0∞) q / C₂) *
            f ℓ (p.1 q).1.2)) := fun ℓ ↦
    (measurable_min_one (((hlen0.mul hlen).div_const C₂).mul (h1 ℓ))).add
      (measurable_min_one (((hlen0.mul hlen).div_const C₂).mul (h2 ℓ)))
  exact Measurable.ite (measurableSet_lt hjt hrem)
    (Finset.measurable_sum Finset.univ fun ℓ _ ↦ hterm ℓ) measurable_const

private lemma secondOrderBernoulli_meas_inner1 (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (C₂ : ℝ) (T : ℝ≥0) (p : ℕ) (k : Fin M) :
    Measurable (fun ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ ↦
      ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
        then ∑ ℓ : Fin M, (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true +
          secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false) else 0)
        ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) := by
  let f : Fin M → (Fin N → ℕ) → ℝ := fun ℓ x ↦
    ∑ j : Fin d, |partialDeriv j (net.propensity ℓ x) θ|
  let φ : (Fin N → ℕ) → (ℝ × ℝ) → ℝ := fun x z ↦
    ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - z.2).toNNReal : ℝ≥0∞) then ∑ ℓ : Fin M,
      (min 1 ((z.1 * jumpIntervalLen ω₁ (((T : ℝ) - z.2).toNNReal : ℝ≥0∞) q / C₂) *
          f ℓ (ω₁ q).1.1) +
       min 1 ((z.1 * jumpIntervalLen ω₁ (((T : ℝ) - z.2).toNNReal : ℝ≥0∞) q / C₂) *
          f ℓ (ω₁ q).1.2)) else 0)
      ∂net.srnSplitCouplingLaw θ x (net.srnJumpMap k x)
  have hφ_meas (x : Fin N → ℕ) : Measurable (φ x) := by
    let Gx : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) → (ℝ × ℝ) → ℝ := fun ω₁ z ↦
      ∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - z.2).toNNReal : ℝ≥0∞) then ∑ ℓ : Fin M,
        (min 1 ((z.1 * jumpIntervalLen ω₁ (((T : ℝ) - z.2).toNNReal : ℝ≥0∞) q / C₂) *
            f ℓ (ω₁ q).1.1) +
         min 1 ((z.1 * jumpIntervalLen ω₁ (((T : ℝ) - z.2).toNNReal : ℝ≥0∞) q / C₂) *
            f ℓ (ω₁ q).1.2)) else 0
    have hGx_meas : Measurable (Function.uncurry Gx) :=
      Measurable.tsum fun q ↦ measurable_secondOrderBernoulli_summand f C₂ T q
    have := instSFiniteSrnSplitCouplingLaw' net θ x (net.srnJumpMap k x)
    exact (hGx_meas.stronglyMeasurable.integral_prod_left
      (μ := net.srnSplitCouplingLaw θ x (net.srnJumpMap k x))).measurable
  exact (measurable_prod_countable_snd hφ_meas).comp (((measurable_jumpIntervalLen T p).prodMk
    (ENNReal.measurable_toReal.comp (measurable_jumpTime p))).prodMk
    (measurable_fst.comp (measurable_pi_apply p)))

private lemma secondOrderPairWeight_meas_inner2 (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (T : ℝ≥0) (p : ℕ) (k : Fin M) :
    Measurable (fun ω : ℕ → (Fin N → ℕ) × ℝ≥0∞ ↦
      ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
        then jumpIntervalLen ω₁ (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) q *
          secondOrderPairWeight net θ (ω₁ q).1 else 0)
        ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) := by
  let φ : (Fin N → ℕ) → ℝ → ℝ := fun x tp ↦
    ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - tp).toNNReal : ℝ≥0∞) then
      jumpIntervalLen ω₁ (((T : ℝ) - tp).toNNReal : ℝ≥0∞) q *
        secondOrderPairWeight net θ (ω₁ q).1 else 0)
      ∂net.srnSplitCouplingLaw θ x (net.srnJumpMap k x)
  have hφ_meas (x : Fin N → ℕ) : Measurable (φ x) := by
    let Gx : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) → ℝ → ℝ := fun ω₁ tp ↦
      ∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - tp).toNNReal : ℝ≥0∞) then
        jumpIntervalLen ω₁ (((T : ℝ) - tp).toNNReal : ℝ≥0∞) q *
          secondOrderPairWeight net θ (ω₁ q).1 else 0
    have hGx_meas : Measurable (Function.uncurry Gx) := Measurable.tsum fun q ↦ by
      have hrem : Measurable (fun p : (ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞) × ℝ ↦
          (((T : ℝ) - p.2).toNNReal : ℝ≥0∞)) :=
        measurable_coe_nnreal_ennreal.comp
          (measurable_real_toNNReal.comp (measurable_const.sub measurable_snd))
      refine Measurable.ite (measurableSet_lt ((measurable_jumpTime q).comp measurable_fst) hrem)
        ((measurable_rem_jumpIntervalLen T q).mul
          ((measurable_of_countable (secondOrderPairWeight net θ)).comp
            (measurable_fst.comp ((measurable_pi_apply q).comp measurable_fst)))) measurable_const
    have := instSFiniteSrnSplitCouplingLaw' net θ x (net.srnJumpMap k x)
    exact (hGx_meas.stronglyMeasurable.integral_prod_left
      (μ := net.srnSplitCouplingLaw θ x (net.srnJumpMap k x))).measurable
  exact (measurable_prod_countable_snd hφ_meas).comp
    ((ENNReal.measurable_toReal.comp (measurable_jumpTime p)).prodMk
      (measurable_fst.comp (measurable_pi_apply p)))

theorem secondOrderPairWeight_splitCoupling_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U) {θ : Fin d → ℝ} (hθ : θ ∈ U)
    (T : ℝ≥0) {Kw cT : ℝ} (hKw : 0 ≤ Kw) (hcT : 0 ≤ cT) {mw : ℕ}
    (hmom_T : ∀ ξ ∈ U, ∀ (t : ℝ≥0) (x₀ : Fin N → ℕ),
      ∫ ω, popLyapunov mw (jumpProcess ω t) ∂net.srnLaw ξ x₀ ≤
        Real.exp (cT * (t : ℝ)) * popLyapunov mw x₀)
    (hw_bd : ∀ y, ∑ ℓ : Fin M, ∑ j : Fin d, |partialDeriv j (net.propensity ℓ y) θ| ≤
      Kw * popLyapunov mw y)
    (x₁ x₂ : Fin N → ℕ) {L : ℝ≥0} (hLT : (L : ℝ) ≤ (T : ℝ)) :
    Integrable (fun ω₁ ↦ ∫ u in (0 : ℝ)..(L : ℝ),
        secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
      (net.srnSplitCouplingLaw θ x₁ x₂) ∧
    ∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
        ∂net.srnSplitCouplingLaw θ x₁ x₂ ≤
      Kw * (T : ℝ) * Real.exp (cT * (T : ℝ)) * (popLyapunov mw x₁ + popLyapunov mw x₂) := by
  let wSide : (Fin N → ℕ) → ℝ := fun y ↦
    ∑ ℓ : Fin M, ∑ j : Fin d, |partialDeriv j (net.propensity ℓ y) θ|
  have hwSide_bd (y : Fin N → ℕ) : |wSide y| ≤ Kw * popLyapunov mw y := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact hw_bd y
  have hw2_split (p : (Fin N → ℕ) × (Fin N → ℕ)) :
      secondOrderPairWeight net θ p = wSide p.1 + wSide p.2 := by
    simp [secondOrderPairWeight, wSide, Finset.sum_add_distrib]
  have hside₁ := srnSplitCoupling_trajectory_fubini_fst net hdyn hθ x₁ x₂ (L := L)
    (G := fun _ y ↦ wSide y) (fun _ ↦ measurable_const) hKw fun _ _ y ↦ hwSide_bd y
  have hside₂ := srnSplitCoupling_trajectory_fubini_snd net hdyn hθ x₁ x₂ (L := L)
    (G := fun _ y ↦ wSide y) (fun _ ↦ measurable_const) hKw fun _ _ y ↦ hwSide_bd y
  have hinner_eq : ∀ᵐ ω₁ ∂net.srnSplitCouplingLaw θ x₁ x₂,
      (∫ u in (0 : ℝ)..(L : ℝ), wSide (jumpProcess ω₁ u.toNNReal).1) +
      (∫ u in (0 : ℝ)..(L : ℝ), wSide (jumpProcess ω₁ u.toNNReal).2) =
      ∫ u in (0 : ℝ)..(L : ℝ), secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal) := by
    filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ x₁ x₂] with ω₁ hfin₁
    have hi1 := intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top
      (S := (Fin N → ℕ) × (Fin N → ℕ)) (hfin₁ L) (H := fun p _ ↦ wSide p.1)
      fun _ ↦ intervalIntegrable_const
    have hi2 := intervalIntegrable_jumpProcess_of_jumpCountAt_lt_top
      (S := (Fin N → ℕ) × (Fin N → ℕ)) (hfin₁ L) (H := fun p _ ↦ wSide p.2)
      fun _ ↦ intervalIntegrable_const
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun u _ ↦ (hw2_split _).symm
  refine ⟨(hside₁.1.add hside₂.1).congr hinner_eq, ?_⟩
  have hsub_bd (x : Fin N → ℕ) :
      ∫ ω', (∫ u in (0 : ℝ)..(L : ℝ), wSide (jumpProcess ω' u.toNNReal)) ∂net.srnLaw θ x ≤
        Kw * (T : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov mw x := by
    have hfub := ReactionNetwork.trajectory_integral_fubini_of_lyapunov (t := L)
      (G := fun _ y ↦ wSide y) (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ mw · x)
      (hmom_T θ hθ · x) hcT (fun _ ↦ measurable_const) hKw fun _ _ y ↦ hwSide_bd y
    rw [← hfub.2.2]
    calc ∫ u in (0 : ℝ)..(L : ℝ), ∫ ω', wSide (jumpProcess ω' u.toNNReal) ∂net.srnLaw θ x
        ≤ ∫ _u in (0 : ℝ)..(L : ℝ), Kw * Real.exp (cT * (T : ℝ)) * popLyapunov mw x :=
          intervalIntegral.integral_mono_on L.coe_nonneg hfub.1 intervalIntegrable_const
            fun u hu ↦ by
              have hint_w := Integrable.mono' ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn
                  hdyn hθ mw u.toNNReal x).const_mul Kw) ((measurable_of_countable wSide).comp
                  (measurable_jumpProcess u.toNNReal)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun ω' ↦ (Real.norm_eq_abs _).trans_le (hwSide_bd _))
              have hle1 : ∫ ω', wSide (jumpProcess ω' u.toNNReal) ∂net.srnLaw θ x ≤
                  Kw * ∫ ω', popLyapunov mw (jumpProcess ω' u.toNNReal) ∂net.srnLaw θ x := by
                rw [← integral_const_mul]
                exact integral_mono hint_w ((net.integrable_popLyapunov_jumpProcess_of_dynkinOn
                  hdyn hθ mw u.toNNReal x).const_mul Kw)
                  fun ω' ↦ (le_abs_self _).trans (hwSide_bd _)
              have hexp : Real.exp (cT * (u.toNNReal : ℝ)) ≤ Real.exp (cT * (T : ℝ)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                  (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2.trans hLT) hcT)
              exact hle1.trans ((mul_le_mul_of_nonneg_left ((hmom_T θ hθ u.toNNReal x).trans
                (mul_le_mul_of_nonneg_right hexp (popLyapunov_nonneg _ _))) hKw).trans_eq (by ring))
      _ = Kw * (L : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov mw x := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ Kw * (T : ℝ) * Real.exp (cT * (T : ℝ)) * popLyapunov mw x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            hLT hKw) (Real.exp_pos _).le) (popLyapunov_nonneg _ _)
  have hae_sum : ∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ),
      secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
      ∂net.srnSplitCouplingLaw θ x₁ x₂ =
      (∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), wSide (jumpProcess ω₁ u.toNNReal).1)
        ∂net.srnSplitCouplingLaw θ x₁ x₂) +
      (∫ ω₁, (∫ u in (0 : ℝ)..(L : ℝ), wSide (jumpProcess ω₁ u.toNNReal).2)
        ∂net.srnSplitCouplingLaw θ x₁ x₂) := by
    rw [← integral_add hside₁.1 hside₂.1]
    exact integral_congr_ae (Filter.EventuallyEq.symm hinner_eq)
  rw [hae_sum, hside₁.2, hside₂.2]; linarith [hsub_bd x₁, hsub_bd x₂]

private lemma expected_secondOrderBernoulli_integrable_and_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hpoly1 : ∀ i : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    (_hpoly2 : ∀ i j : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    let C₁ := firstOrderCostNorm net θ x₀ T μ₁
    let C₂ := repairedSecondOrderCostNorm net θ x₀ T μ₁ μ₂
    Integrable (fun ω ↦ ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M,
        (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
          (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure) *
        ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
          then ∑ ℓ : Fin M,
            ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true)).toMeasure) +
             (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false)).toMeasure))
          else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) (net.srnLaw θ x₀) ∧
    expectedSecondOrderPairCount net θ x₀ T C₁ C₂ ≤ μ₂ := by
  intro C₁ C₂
  have hC₁_nn : 0 ≤ C₁ := firstOrderCostNorm_nonneg net θ x₀ T hμ₁
  have hC₂_nn : 0 ≤ C₂ := repairedSecondOrderCostNorm_nonneg net θ x₀ T hμ₁ hμ₂
  let lhsSum : (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun ω ↦
    ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k *
        ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
          then ∑ ℓ : Fin M, (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true +
            secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false) else 0)
          ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) else 0
  have hfun_eq : (fun ω ↦ ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M,
        (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
          (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure) *
        ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
          then ∑ ℓ : Fin M,
            ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true)).toMeasure) +
             (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false)).toMeasure))
          else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) = lhsSum := by
    funext ω; refine tsum_congr fun p ↦ ?_
    split_ifs
    · refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ (· * ·)
        (integral_bernoulliThinPMF_indicator_one
          (firstOrderBernoulliParam_nonneg net θ hC₁_nn T ω p k)
          (firstOrderBernoulliParam_le_one net θ C₁ T ω p k))
        (integral_congr_ae (Filter.Eventually.of_forall fun ω₁ ↦ tsum_congr fun q ↦ by
          split_ifs
          · exact Finset.sum_congr rfl fun ℓ _ ↦ congrArg₂ (· + ·)
              (integral_bernoulliThinPMF_indicator_one
                (secondOrderBernoulliParam_nonneg net θ hC₂_nn T ω p ω₁ q ℓ true)
                (secondOrderBernoulliParam_le_one net θ C₂ T ω p ω₁ q ℓ true))
              (integral_bernoulliThinPMF_indicator_one
                (secondOrderBernoulliParam_nonneg net θ hC₂_nn T ω p ω₁ q ℓ false)
                (secondOrderBernoulliParam_le_one net θ C₂ T ω p ω₁ q ℓ false))
          · rfl))
    · rfl
  rw [expectedSecondOrderPairCount_def, hfun_eq]
  rcases eq_or_lt_of_le hC₂_nn with hC2_0 | hC2_pos
  · simp [lhsSum, secondOrderBernoulliParam, ← hC2_0, hμ₂.le]
  · have h1 (j : Fin d) : ∃ K ≥ (0 : ℝ), ∃ m : ℕ,
        ∀ ℓ x, |partialDeriv j (net.propensity ℓ x) θ| ≤ K * popLyapunov m x := by
      obtain ⟨K, hK, m, hbd⟩ := exists_uniform_nat_pow_bound (hpoly1 j)
      exact ⟨K, hK, m, fun ℓ x ↦ hbd ℓ x θ hθ⟩
    choose K1 hK1 m1 hm1 using h1
    let mw := Finset.univ.sup m1; let Kw := (M : ℝ) * ∑ j : Fin d, K1 j
    have hKw : 0 ≤ Kw := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ ↦ hK1 j)
    have hw_bd (y : Fin N → ℕ) :
        ∑ ℓ : Fin M, ∑ j : Fin d, |partialDeriv j (net.propensity ℓ y) θ| ≤ Kw * popLyapunov mw y :=
      calc _ ≤ ∑ _ℓ : Fin M, ∑ j : Fin d, K1 j * popLyapunov mw y :=
            Finset.sum_le_sum fun ℓ _ ↦ Finset.sum_le_sum fun j _ ↦ (hm1 j ℓ y).trans
              (mul_le_mul_of_nonneg_left (popLyapunov_mono_degree
                (Finset.le_sup (Finset.mem_univ j)) y) (hK1 j))
        _ = Kw * popLyapunov mw y := by
            dsimp only [Kw]
            simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    obtain ⟨cT, hcT, hmom_T⟩ := net.integral_popLyapunov_jumpProcess_le_of_dynkinOn hdyn mw
    have hinner := fun x₁ x₂ {L : ℝ≥0} (hLT : (L : ℝ) ≤ (T : ℝ)) ↦
      secondOrderPairWeight_splitCoupling_le net hdyn hθ T hKw hcT hmom_T hw_bd x₁ x₂ hLT
    have hjumpMap_lyap (k : Fin M) (y : Fin N → ℕ) :
        popLyapunov mw y + popLyapunov mw (net.srnJumpMap k y) ≤
          ((1 + (net.maxStoichNorm : ℝ)) ^ mw + 3) * popLyapunov mw y := by
      have hdiff := net.abs_stateDiff_le_of_popLyapunov (ψ := popLyapunov mw) zero_le_one
        (fun z ↦ by rw [one_mul, abs_of_nonneg (popLyapunov_nonneg mw z)]) k y
      have hjm : popLyapunov mw (net.srnJumpMap k y) =
          stateDiff (net.stoich k) (popLyapunov mw) y + popLyapunov mw y := by
        simp [stateDiff_apply, ReactionNetwork.srnJumpMap_apply]
      have := (le_abs_self _).trans hdiff; rw [one_mul] at this; linarith
    let C_outer : ℝ := (1 / C₂) * (M : ℝ) *
      (Kw * (T : ℝ) * Real.exp (cT * (T : ℝ)) * ((1 + (net.maxStoichNorm : ℝ)) ^ mw + 3))
    have hC_outer : 0 ≤ C_outer := by positivity
    let outerRHS : (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun ω ↦
      (1 / C₂) * ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k * jumpIntervalLen ω T p *
          ∫ ω₁, (∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
            secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
            ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) else 0
    have hae_le_outer : ∀ᵐ ω ∂net.srnLaw θ x₀, lhsSum ω ≤ outerRHS ω ∧
        outerRHS ω ≤ C_outer * ∫ s in (0 : ℝ)..(T : ℝ),
          popLyapunov mw (jumpProcess ω s.toNNReal) := by
      filter_upwards [net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀] with ω hfin
      have hfinT : jumpCountAt ω T < ⊤ := hfin T
      obtain ⟨K₀, hK₀⟩ := exists_range_jumpTime_lt hfinT
      have hterm_le (p : ℕ) (hp : jumpTime ω p < (T : ℝ≥0∞)) (k : Fin M) :
          ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
            then ∑ ℓ : Fin M, (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true +
              secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false) else 0)
            ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) ≤
          (1 / C₂) * jumpIntervalLen ω T p *
            ∫ ω₁, (∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
              secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
              ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) := by
        let remNN : ℝ≥0 := ((T : ℝ) - (jumpTime ω p).toReal).toNNReal
        let rem : ℝ≥0∞ := (remNN : ℝ≥0∞)
        have hremNN : (remNN : ℝ) = (T : ℝ) - (jumpTime ω p).toReal :=
          Real.coe_toNNReal _ (sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top hp.le))
        have hrem_le : (remNN : ℝ) ≤ (T : ℝ) := by
          rw [hremNN]; linarith [ENNReal.toReal_nonneg (a := jumpTime ω p)]
        have hae1 : ∀ᵐ ω₁ ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1),
            (∑' q : ℕ, if jumpTime ω₁ q < rem then ∑ ℓ : Fin M,
              (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true +
               secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false) else 0) ≤
            (jumpIntervalLen ω T p / C₂) *
              ∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
                secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal) := by
          filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (ω p).1
            (net.srnJumpMap k (ω p).1)] with ω₁ hfin₁
          have hle := tsum_jumpTime_lt_le_integral (hfin₁ remNN)
            (w := secondOrderPairWeight net θ) (c := jumpIntervalLen ω T p / C₂) fun q _ ↦ by
            have hsub (ℓ : Fin M) : secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true +
                secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false ≤
                (jumpIntervalLen ω T p / C₂) * (jumpIntervalLen ω₁ remNN q *
                  ∑ j : Fin d, (|partialDeriv j (net.propensity ℓ (ω₁ q).1.1) θ| +
                    |partialDeriv j (net.propensity ℓ (ω₁ q).1.2) θ|)) := by
              dsimp only [secondOrderBernoulliParam]
              simp only [show (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) = rem from rfl,
                ↓reduceIte, Bool.false_eq_true]
              refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq ?_
              rw [Finset.sum_add_distrib]; ring
            calc ∑ ℓ : Fin M, _ ≤ ∑ ℓ : Fin M, _ := Finset.sum_le_sum fun ℓ _ ↦ hsub ℓ
              _ = _ := by simp only [← Finset.mul_sum, secondOrderPairWeight]
          simpa only [hremNN] using hle
        have hmeas1 := aestronglyMeasurable_tsum_jumpTime_lt
          (ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (ω p).1
            (net.srnJumpMap k (ω p).1) |>.mono fun _ h ↦ h remNN)
          fun q ↦ Finset.measurable_sum Finset.univ fun ℓ _ ↦
            (Measurable.min (measurable_const : Measurable
              (fun _ : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞ ↦ (1 : ℝ)))
              ((((measurable_jumpIntervalLen rem q).const_mul (jumpIntervalLen ω T p)).div_const
                C₂).mul
                ((measurable_of_countable fun x : Fin N → ℕ ↦
                  ∑ j : Fin d, |partialDeriv j (net.propensity ℓ x) θ|).comp
                  (measurable_fst.comp (measurable_fst.comp (measurable_pi_apply q)))))).add
            (Measurable.min (measurable_const : Measurable
              (fun _ : ℕ → ((Fin N → ℕ) × (Fin N → ℕ)) × ℝ≥0∞ ↦ (1 : ℝ)))
              ((((measurable_jumpIntervalLen rem q).const_mul (jumpIntervalLen ω T p)).div_const
                C₂).mul
                ((measurable_of_countable fun x : Fin N → ℕ ↦
                  ∑ j : Fin d, |partialDeriv j (net.propensity ℓ x) θ|).comp
                  (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply q))))))
        have hint_rhs1 : Integrable (fun ω₁ ↦ (jumpIntervalLen ω T p / C₂) *
            ∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
              secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
            (net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)) := by
          rw [← hremNN]; exact (hinner _ _ hrem_le).1.const_mul _
        have hint_lhs1 := Integrable.mono' hint_rhs1 hmeas1 (hae1.mono fun ω₁ hle ↦ by
          rw [Real.norm_of_nonneg (tsum_nonneg fun q ↦ by
            split_ifs
            · exact Finset.sum_nonneg fun ℓ _ ↦ add_nonneg
                (secondOrderBernoulliParam_nonneg net θ hC2_pos.le T ω p ω₁ q ℓ true)
                (secondOrderBernoulliParam_nonneg net θ hC2_pos.le T ω p ω₁ q ℓ false)
            · exact le_rfl)]
          exact hle)
        exact (integral_mono_ae hint_lhs1 hint_rhs1 hae1).trans_eq
          (by rw [integral_const_mul]; ring)
      refine ⟨?_, ?_⟩
      · dsimp only [lhsSum, outerRHS]
        rw [← tsum_mul_left,
          tsum_eq_sum fun p hp ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hK₀ p hp),
          tsum_eq_sum fun p hp ↦ by simp [hK₀ p hp] ]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs with hp
        · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
          exact (mul_le_mul_of_nonneg_left (hterm_le p hp k)
            (firstOrderBernoulliParam_nonneg net θ hC₁_nn T ω p k)).trans_eq (by ring)
        · simp
      · dsimp only [outerRHS]
        let term : ℕ → ℝ := fun p ↦ ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k *
          jumpIntervalLen ω T p * ∫ ω₁, (∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
            secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
            ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
        have hbd_sum := tsum_jumpTime_lt_le_integral hfinT (g := term) (w := popLyapunov mw)
          (c := C_outer * C₂) fun p hp ↦ by
          let remNN : ℝ≥0 := ((T : ℝ) - (jumpTime ω p).toReal).toNNReal
          have hremNN : (remNN : ℝ) = (T : ℝ) - (jumpTime ω p).toReal :=
            Real.coe_toNNReal _ (sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top hp.le))
          have hrem_le : (remNN : ℝ) ≤ (T : ℝ) := by
            rw [hremNN]; linarith [ENNReal.toReal_nonneg (a := jumpTime ω p)]
          have hsub_le (k : Fin M) :
              ∫ ω₁, (∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
                secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
                ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) ≤
              Kw * (T : ℝ) * Real.exp (cT * (T : ℝ)) *
                (((1 + (net.maxStoichNorm : ℝ)) ^ mw + 3) * popLyapunov mw (ω p).1) := by
            rw [← hremNN]
            exact (hinner _ _ hrem_le).2.trans
              (mul_le_mul_of_nonneg_left (hjumpMap_lyap k (ω p).1) (by positivity))
          calc term p ≤ ∑ _k : Fin M, 1 * jumpIntervalLen ω T p * (Kw * (T : ℝ) *
                  Real.exp (cT * (T : ℝ)) * (((1 + (net.maxStoichNorm : ℝ)) ^ mw + 3) *
                    popLyapunov mw (ω p).1)) :=
                Finset.sum_le_sum fun k _ ↦ mul_le_mul
                  (mul_le_mul_of_nonneg_right (firstOrderBernoulliParam_le_one net θ C₁ T ω p k)
                    (jumpIntervalLen_nonneg _ _ _)) (hsub_le k)
                  (integral_nonneg fun _ ↦
                    intervalIntegral.integral_nonneg (hremNN ▸ remNN.coe_nonneg)
                      fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                        add_nonneg (abs_nonneg _) (abs_nonneg _))
                  (mul_nonneg zero_le_one (jumpIntervalLen_nonneg _ _ _))
            _ = C_outer * C₂ * (jumpIntervalLen ω T p * popLyapunov mw (ω p).1) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp [C_outer]
                field_simp [hC2_pos.ne']
        exact (mul_le_mul_of_nonneg_left hbd_sum (by positivity)).trans_eq
          (by field_simp [hC2_pos.ne'])
    have hK_tsum : Integrable (fun ω ↦ C_outer * ∫ s in (0 : ℝ)..(T : ℝ),
        popLyapunov mw (jumpProcess ω s.toNNReal)) (net.srnLaw θ x₀) :=
      ((ReactionNetwork.trajectory_integral_fubini_of_lyapunov (t := T) (G :=
        fun _ y ↦ popLyapunov mw y)
        (net.integrable_popLyapunov_jumpProcess_of_dynkinOn hdyn hθ mw · x₀)
        (hmom_T θ hθ · x₀) hcT (fun _ ↦ measurable_const) zero_le_one fun _ _ y ↦ by
          rw [one_mul, abs_of_nonneg (popLyapunov_nonneg mw y)]).2.1).const_mul C_outer
    let outerRHS' : (ℕ → (Fin N → ℕ) × ℝ≥0∞) → ℝ := fun ω ↦
      (1 / C₂) * ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k * jumpIntervalLen ω T p *
          ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
            then jumpIntervalLen ω₁ (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞) q *
              secondOrderPairWeight net θ (ω₁ q).1 else 0)
            ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1) else 0
    have houterRHS_eq : outerRHS = outerRHS' := funext fun ω ↦ by
      dsimp only [outerRHS, outerRHS']; congr 1; refine tsum_congr fun p ↦ ?_
      split_ifs with hp
      · refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (integral_congr_ae ?_)
        filter_upwards [ae_jumpCountAt_lt_top_srnSplitCoupling hdyn hθ (ω p).1
          (net.srnJumpMap k (ω p).1)] with ω₁ hfin₁
        let remNN : ℝ≥0 := ((T : ℝ) - (jumpTime ω p).toReal).toNNReal
        have hremNN : (remNN : ℝ) = (T : ℝ) - (jumpTime ω p).toReal :=
          Real.coe_toNNReal _ (sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top hp.le))
        have hts := tsum_jumpTime_lt_eq_integral (hfin₁ remNN) (w := secondOrderPairWeight net θ)
          (c := 1) fun q _ ↦ one_mul _
        simpa only [one_mul, hremNN] using hts.symm
      · rfl
    have hfinT_ae : ∀ᵐ ω ∂net.srnLaw θ x₀, jumpCountAt ω T < ⊤ :=
      net.ae_jumpCountAt_lt_top_of_dynkinOn hdyn hθ x₀ |>.mono fun _ h ↦ h T
    have hrhs_int := Integrable.mono' (f := outerRHS) hK_tsum (by
      rw [houterRHS_eq]
      exact (aestronglyMeasurable_tsum_jumpTime_lt hfinT_ae fun p ↦
        Finset.measurable_sum _ fun k _ ↦ ((measurable_firstOrderBernoulliParam net θ C₁ T p k).mul
          (measurable_jumpIntervalLen T p)).mul
          (secondOrderPairWeight_meas_inner2 net θ T p k)).const_mul _)
      (hae_le_outer.mono fun ω ⟨_, h2⟩ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun p ↦ by
          split_ifs with hp
          · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg
              (firstOrderBernoulliParam_nonneg net θ hC₁_nn T ω p k) (jumpIntervalLen_nonneg _ _ _))
              (integral_nonneg fun _ ↦ intervalIntegral.integral_nonneg
                (sub_nonneg.mpr (ENNReal.toReal_mono ENNReal.coe_ne_top hp.le))
                fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  add_nonneg (abs_nonneg _) (abs_nonneg _))
          · exact le_rfl))]
        exact h2)
    have hlhs_int := Integrable.mono' hrhs_int
      (aestronglyMeasurable_tsum_jumpTime_lt hfinT_ae fun p ↦ Finset.measurable_sum _ fun k _ ↦
        (measurable_firstOrderBernoulliParam net θ C₁ T p k).mul
          (secondOrderBernoulli_meas_inner1 net θ C₂ T p k))
      (hae_le_outer.mono fun ω ⟨h1, _⟩ ↦ by
        rw [Real.norm_of_nonneg (tsum_nonneg fun p ↦ by
          split_ifs
          · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg
              (firstOrderBernoulliParam_nonneg net θ hC₁_nn T ω p k) (integral_nonneg fun _ ↦
                tsum_nonneg fun q ↦ by
                  split_ifs
                  · exact Finset.sum_nonneg fun ℓ _ ↦ add_nonneg
                      (secondOrderBernoulliParam_nonneg net θ hC2_pos.le T ω p _ q ℓ true)
                      (secondOrderBernoulliParam_nonneg net θ hC2_pos.le T ω p _ q ℓ false)
                  · exact le_rfl)
          · exact le_rfl)]
        exact h1)
    have hC2_eq : μ₂ * C₂ = ∫ ω, (∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
        ∑ k : Fin M, firstOrderBernoulliParam net θ C₁ T ω p k * jumpIntervalLen ω T p *
          ∫ ω₁, (∫ u in (0 : ℝ)..((T : ℝ) - (jumpTime ω p).toReal),
            secondOrderPairWeight net θ (jumpProcess ω₁ u.toNNReal))
            ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
        else 0) ∂net.srnLaw θ x₀ := by
      dsimp only [C₂, repairedSecondOrderCostNorm, C₁]; field_simp [hμ₂.ne']
    refine ⟨hlhs_int, ?_⟩
    calc ∫ ω, lhsSum ω ∂net.srnLaw θ x₀
        ≤ ∫ ω, outerRHS ω ∂net.srnLaw θ x₀ :=
          integral_mono_ae hlhs_int hrhs_int (hae_le_outer.mono fun _ h ↦ h.1)
      _ = μ₂ := by dsimp only [outerRHS]; rw [integral_const_mul,
        ← hC2_eq]; field_simp [hC2_pos.ne']

/-- Integrability of the expected second-order Bernoulli pair count on `net.srnLaw θ x₀`. -/
theorem integrable_expectedSecondOrderBernoulli (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hpoly1 : ∀ i : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    (hpoly2 : ∀ i j : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    let C₁ := firstOrderCostNorm net θ x₀ T μ₁
    let C₂ := repairedSecondOrderCostNorm net θ x₀ T μ₁ μ₂
    Integrable (fun ω ↦ ∑' p : ℕ, if jumpTime ω p < (T : ℝ≥0∞) then
      ∑ k : Fin M,
        (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
          (firstOrderBernoulliParam net θ C₁ T ω p k)).toMeasure) *
        ∫ ω₁, (∑' q : ℕ, if jumpTime ω₁ q < (((T : ℝ) - (jumpTime ω p).toReal).toNNReal : ℝ≥0∞)
          then ∑ ℓ : Fin M,
            ((∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ true)).toMeasure) +
             (∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF
              (secondOrderBernoulliParam net θ C₂ T ω p ω₁ q ℓ false)).toMeasure))
          else 0) ∂net.srnSplitCouplingLaw θ (ω p).1 (net.srnJumpMap k (ω p).1)
      else 0) (net.srnLaw θ x₀) :=
  (expected_secondOrderBernoulli_integrable_and_le net hdyn hpoly1 hpoly2 hθ x₀ T hμ₁ hμ₂).1

/-- Repaired second-order Bernoulli modulation cost bound (`main.tex:472, 477`):
using `repairedSecondOrderCostNorm`, the true expected number of second-order auxiliary process
pairs is at most `μ₂`. -/
theorem expected_secondOrderBernoulli_le (net : ReactionNetwork N M d)
    {U : Set (Fin d → ℝ)} (hdyn : net.SatisfiesPropensityDynkinOn U)
    (hpoly1 : ∀ i : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    (hpoly2 : ∀ i j : Fin d, ∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
      ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))
    {θ : Fin d → ℝ} (hθ : θ ∈ U) (x₀ : Fin N → ℕ) (T : ℝ≥0) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    expectedSecondOrderPairCount net θ x₀ T (firstOrderCostNorm net θ x₀ T μ₁)
      (repairedSecondOrderCostNorm net θ x₀ T μ₁ μ₂) ≤ μ₂ :=
  (expected_secondOrderBernoulli_integrable_and_le net hdyn hpoly1 hpoly2 hθ x₀ T hμ₁ hμ₂).2

end BernoulliModulation

end Papers.arxiv_2410_11471

end
