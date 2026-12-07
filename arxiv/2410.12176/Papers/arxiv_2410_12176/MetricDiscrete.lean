module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Rocío Díaz Martín, Yikun Bai,
   Ashkan Shahbazi, Matthew Thorpe, Akram Aldroubi, Soheil Kolouri, "Expected Sliced Transport
   Plans", arXiv:2410.12176 (v2), https://arxiv.org/abs/2410.12176. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Papers.arxiv_2410_12176.RationalMetric

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Real.Irrational

/-!
# Total Variation Approximation, Finite Discrete Metric Space, and Full-Support Counterexample

Formalizes Total Variation stability of Expected Sliced Transport (EST), the `MetricSpace`
structure on finite discrete probability measures in $\mathbb{R}^d$, and the 2D counterexample for
atomic full-support slicing measures from Liu et al., *Expected Sliced Transport Plans*
(`arXiv:2410.12176v2`):

1. **Finite-support Total Variation & rational-weight approximation**:
   `tvDist_eq_sum_abs_of_measure_compl_eq_zero`, `tendsto_tvDist_zero_iff_forall_singleton`,
   `tendsto_probabilityMeasure_iff_tendsto_tvDist_zero`, and
   `exists_rational_weight_tvDist_tendsto`.
2. **Total Variation stability on fixed finite supports**:
   `tendsto_tvDist_oneDimOptPlan`, `tendsto_liftedWeight_ratio`, `tendsto_tvDist_liftedPlan`,
   `tendsto_tvDist_estPlan`, `abs_estDist_rpow_sub_le_max_mul_tvDist`, and
   `tendsto_estDist_of_same_support`.
3. **Metric space structure on finite discrete probability measures**:
   `estDist_triangle`, `FiniteDiscreteProbMeasure`, `finiteDiscreteMetricSpace`,
   `finiteDiscreteUniformMetricSpace`, `finiteDiscreteTempMetricSpace`, and
   `exists_irrational_finiteDiscreteProbMeasure_metric_witness`.
4. **Full-support slicing counterexample in dimension $d = 2$**:
   `exists_full_support_slicingMeasure_estDist_self_pos`.

## Main declarations

- `Papers.arxiv_2410_12176.tvDist_eq_sum_abs_of_measure_compl_eq_zero`,
  `Papers.arxiv_2410_12176.exists_rational_weight_tvDist_tendsto`.
- `Papers.arxiv_2410_12176.tendsto_tvDist_oneDimOptPlan`,
  `Papers.arxiv_2410_12176.tendsto_tvDist_liftedPlan`,
  `Papers.arxiv_2410_12176.tendsto_tvDist_estPlan`,
  `Papers.arxiv_2410_12176.abs_estDist_rpow_sub_le_max_mul_tvDist`,
  `Papers.arxiv_2410_12176.tendsto_estDist_of_same_support`.
- `Papers.arxiv_2410_12176.estDist_triangle`,
  `Papers.arxiv_2410_12176.FiniteDiscreteProbMeasure`,
  `Papers.arxiv_2410_12176.finiteDiscreteMetricSpace`,
  `Papers.arxiv_2410_12176.finiteDiscreteUniformMetricSpace`,
  `Papers.arxiv_2410_12176.finiteDiscreteTempMetricSpace`,
  `Papers.arxiv_2410_12176.exists_irrational_finiteDiscreteProbMeasure_metric_witness`,
  `Papers.arxiv_2410_12176.exists_full_support_slicingMeasure_estDist_self_pos`.

## Source correspondence

- `ExpST.tex` (`arXiv:2410.12176v2`):
  - Appendix A.4 rational approximation (`lines 843–859`):
    `tvDist_eq_sum_abs_of_measure_compl_eq_zero`, `tendsto_tvDist_zero_iff_forall_singleton`,
    `tendsto_probabilityMeasure_iff_tendsto_tvDist_zero`, `exists_rational_weight_tvDist_tendsto`.
  - Appendix A.4 Lemmas A.8–A.11 (`\label{lemma: conv Lambda discrete}`, `lines 861–928`, Eq. (20)
    `\label{eq: aux weights discrete general case}`, Eqs. (21)–(22), and Eq. (23)
    `\label{eq: aux: d lim}`): `tendsto_tvDist_oneDimOptPlan`, `tendsto_liftedWeight_ratio`,
    `tendsto_tvDist_liftedPlan`, `tendsto_tvDist_estPlan`, `abs_estDist_rpow_sub_le_max_mul_tvDist`,
    `tendsto_estDist_of_same_support`.
  - Section 2.3 Theorem 2.10 (`\label{thm: metric discrete}`, `lines 372–404`) & Appendix A.4
    Theorem A.12 (`lines 930–986`): `estDist_triangle`, `FiniteDiscreteProbMeasure`,
    `finiteDiscreteMetricSpace`, `finiteDiscreteUniformMetricSpace`,
    `finiteDiscreteTempMetricSpace`, `exists_irrational_finiteDiscreteProbMeasure_metric_witness`.

## Formalization Notes

- Section 2.3 Definition 2.6 (`line 335`), Theorem 2.10 (`lines 372–375`), and Appendix A.4 Theorem
  A.12 (`lines 930–944`): in dimension $d \ge 2$, full topological support
  $\mathrm{supp}(\sigma) = \mathbb{S}^{d-1}$ does not prevent $\sigma$ from assigning positive atom
  mass to an overlap direction $\theta_0 \in S_\mu$, where the lifted self-plan of Eq. (9)
  (`lines 273–281`) splits fiber mass off-diagonally and yields $\mathcal{D}_p(\mu, \mu) > 0$
  (`exists_full_support_slicingMeasure_estDist_self_pos`). Replacing $\mathrm{supp}(\sigma) =
  \mathbb{S}^{d-1}$ by $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$ (as assumed in Appendix A.5 and
  Appendix B) gives the `MetricSpace` structure for all $d \ge 1$ and $1 \le p < \infty$. See
  `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12176

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction

private lemma nontrivial_euclideanVec_metric {d : ℕ} [NeZero d] : Nontrivial (EuclideanVec d) := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩; infer_instance

/-! ### 1. Finite-support Total Variation, weak* equivalence, and rational approximation -/

/-- Exact finite-support formula for `tvDist`: if finite measures $\mu, \nu$ vanish outside $F$,
then `tvDist μ ν = ∑ x ∈ F, |μ.real {x} - ν.real {x}|`. -/
theorem tvDist_eq_sum_abs_of_measure_compl_eq_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Finset X} {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (F : Set X)ᶜ = 0) (hν : ν (F : Set X)ᶜ = 0) :
    tvDist μ ν = ∑ x ∈ F, |μ.real {x} - ν.real {x}| := by classical
  induction F using Finset.induction_on generalizing μ ν with
  | empty =>
      simp [Measure.measure_univ_eq_zero.1 (by simpa using hμ),
        Measure.measure_univ_eq_zero.1 (by simpa using hν)]
  | @insert a s ha ih =>
      rw [← tvDist_restrict_add_compl (μ := μ) (ν := ν) (measurableSet_singleton a),
        Finset.sum_insert ha]
      have hrestr : ∀ m : Measure X, m.restrict {a} = m {a} • Measure.dirac a := fun m ↦ by
        ext B hB; rw [Measure.restrict_apply hB, smul_apply, Measure.dirac_apply' _ hB, smul_eq_mul]
        by_cases haB : a ∈ B
        · rw [inter_eq_right.2 (singleton_subset_iff.2 haB), indicator_of_mem haB,
            Pi.one_apply, mul_one]
        · have hemp : B ∩ {a} = ∅ := eq_empty_iff_forall_notMem.2 fun z hz ↦ haB (hz.2 ▸ hz.1)
          rw [hemp, measure_empty, indicator_of_notMem haB, mul_zero]
      have huniv : ∀ m : Measure X, (m.restrict {a}).real univ = m.real {a} := fun m ↦ by
        simp [Measure.real]
      have hsing : tvDist (μ.restrict {a}) (ν.restrict {a}) = |μ.real {a} - ν.real {a}| := by
        rcases le_total (μ {a}) (ν {a}) with hle | hle
        · have hm : μ.restrict {a} ≤ ν.restrict {a} := fun B ↦ by
            simp only [hrestr, smul_apply, smul_eq_mul]; gcongr
          have hleR : μ.real {a} ≤ ν.real {a} := ENNReal.toReal_mono (measure_ne_top _ _) hle
          rw [tvDist_of_le hm, huniv, huniv, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hleR)]
        · have hm : ν.restrict {a} ≤ μ.restrict {a} := fun B ↦ by
            simp only [hrestr, smul_apply, smul_eq_mul]; gcongr
          have hleR : ν.real {a} ≤ μ.real {a} := ENNReal.toReal_mono (measure_ne_top _ _) hle
          rw [tvDist_of_ge hm, huniv, huniv, abs_of_nonneg (sub_nonneg.2 hleR)]
      have hcompl : ∀ m : Measure X, m ((insert a s : Finset X) : Set X)ᶜ = 0 →
          (m.restrict {a}ᶜ) (s : Set X)ᶜ = 0 := fun m hm ↦ by
        rw [Measure.restrict_apply (Finset.measurableSet s).compl]
        exact measure_mono_null (fun z hz ↦ by
          rw [Finset.coe_insert, mem_compl_iff, mem_insert_iff, not_or]; exact ⟨hz.2, hz.1⟩) hm
      rw [hsing, ih (hcompl μ hμ) (hcompl ν hν)]; congr 1
      refine Finset.sum_congr rfl fun x hxs ↦ ?_
      have hsub : ({x} : Set X) ⊆ {a}ᶜ := singleton_subset_iff.2 fun h ↦ ha (h ▸ hxs)
      simp only [Measure.real, Measure.restrict_apply (measurableSet_singleton x),
        inter_eq_left.2 hsub]

/-- For finite measures $\mu, \nu$, the singleton mass difference $|\mu(\{x\}) - \nu(\{x\})|$ is at
most `tvDist μ ν`. -/
theorem abs_measureReal_singleton_sub_le_tvDist {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (x : X) : |μ.real {x} - ν.real {x}| ≤ tvDist μ ν := by
  rw [← tvDist_restrict_add_compl (μ := μ) (ν := ν) (measurableSet_singleton x)]
  have h0 : ∀ m : Measure X, (m.restrict {x}) (({x} : Finset X) : Set X)ᶜ = 0 := fun m ↦ by
    rw [Finset.coe_singleton, Measure.restrict_apply (measurableSet_singleton x).compl]; simp
  have heq := tvDist_eq_sum_abs_of_measure_compl_eq_zero (h0 μ) (h0 ν)
  simp only [Finset.sum_singleton, Measure.real,
    Measure.restrict_apply (measurableSet_singleton x), inter_self] at heq ⊢
  linarith [tvDist_nonneg (μ := μ.restrict {x}ᶜ) (ν := ν.restrict {x}ᶜ)]

private lemma tendsto_singleton_of_tvDist {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {μs : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (μs n)]
    [IsFiniteMeasure μ] (htv : Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0)) (x : X) :
    Tendsto (fun n ↦ (μs n).real {x}) atTop (𝓝 (μ.real {x})) :=
  tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ abs_nonneg _)
    (fun n ↦ abs_measureReal_singleton_sub_le_tvDist (μs n) μ x) htv

/-- Pointwise singleton convergence on a common finite support $F$ is equivalent to Total Variation
convergence `tvDist (μs n) μ → 0`. -/
theorem tendsto_tvDist_zero_iff_forall_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Finset X} {μs : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ]
    (hμs : ∀ n, μs n (F : Set X)ᶜ = 0) (hμ : μ (F : Set X)ᶜ = 0) :
    Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0) ↔
      ∀ x ∈ F, Tendsto (fun n ↦ (μs n).real {x}) atTop (𝓝 (μ.real {x})) := by
  refine ⟨fun htv x _ ↦ tendsto_singleton_of_tvDist htv x, fun hpt ↦ ?_⟩
  rw [show (fun n ↦ tvDist (μs n) μ) = fun n ↦ ∑ x ∈ F, |(μs n).real {x} - μ.real {x}| from
    funext fun n ↦ tvDist_eq_sum_abs_of_measure_compl_eq_zero (hμs n) hμ]
  simpa using tendsto_finsetSum F fun x hx ↦ tendsto_iff_norm_sub_tendsto_zero.1 (hpt x hx)

private lemma integral_eq_sum_of_measure_compl_eq_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {F : Finset X} {ν : Measure X} [IsFiniteMeasure ν]
    (hν : ν (F : Set X)ᶜ = 0) (f : X → ℝ) : ∫ ω, f ω ∂ν = ∑ x ∈ F, ν.real {x} * f x := by classical
  conv_lhs => rw [Measure.ae_mem_finset_iff.1 (mem_ae_iff.2 hν)]
  rw [integral_finsetSum_measure (fun x _ ↦
    (integrable_dirac (eNorm_lt_top)).smul_measure (measure_ne_top ν {x}))]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [integral_smul_measure, integral_dirac, Measure.real, smul_eq_mul]

/-- Equivalence of weak* convergence in `ProbabilityMeasure X` and pointwise singleton convergence
when all measures vanish outside a fixed finite subset $F \subseteq X$. -/
theorem tendsto_probabilityMeasure_iff_forall_singleton {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Finset X} {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμs : ∀ n, (μs n : Measure X) (F : Set X)ᶜ = 0)
    (hμ : (μ : Measure X) (F : Set X)ᶜ = 0) :
    Tendsto μs atTop (𝓝 μ) ↔ ∀ x ∈ F,
      Tendsto (fun n ↦ (μs n : Measure X).real {x}) atTop (𝓝 ((μ : Measure X).real {x})) := by
  classical
  refine ⟨fun hconv x hxF ↦ ?_, fun hpt ↦ ?_⟩
  · let S : Finset ℝ := insert 1 ((F.erase x).image (fun y ↦ dist y x))
    let δ : ℝ := S.min' (Finset.insert_nonempty 1 _)
    have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).2 fun r hr ↦ by
      rcases Finset.mem_insert.1 hr with rfl | hr'
      · exact zero_lt_one
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr'; exact dist_pos.2 (Finset.ne_of_mem_erase hy)
    let g : X → ℝ := fun y ↦ max 0 (min 1 (1 - dist y x / δ))
    have hg_cont : Continuous g := continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_id.dist continuous_const).div_const δ)))
    let fb : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont 1 fun y ↦ by
      rw [Real.norm_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (min_le_left _ _)
    have hint_eq : ∀ (ν : Measure X) [IsFiniteMeasure ν], ν (F : Set X)ᶜ = 0 →
        ∫ ω, fb ω ∂ν = ν.real {x} := fun ν _ hν ↦ by
      rw [integral_eq_sum_of_measure_compl_eq_zero hν fb, Finset.sum_eq_single x]
      · have hgx : fb x = 1 := by change max 0 (min 1 (1 - dist x x / δ)) = 1; simp
        rw [hgx, mul_one]
      · intro y hyF hyx
        have hle : δ ≤ dist y x := Finset.min'_le S _
          (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨y, Finset.mem_erase.2 ⟨hyx, hyF⟩, rfl⟩))
        have h1 : 1 ≤ dist y x / δ := (le_div_iff₀ hδ_pos).2 (by simpa using hle)
        rw [show fb y = 0 from max_eq_left ((min_le_right 1 _).trans (sub_nonpos.2 h1)), mul_zero]
      · exact fun hnot ↦ False.elim (hnot hxF)
    simpa [hint_eq (μs _ : Measure X) (hμs _), hint_eq (μ : Measure X) hμ] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv) fb
  · refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
    simp_rw [integral_eq_sum_of_measure_compl_eq_zero (hμs _) f,
      integral_eq_sum_of_measure_compl_eq_zero hμ f]
    exact tendsto_finsetSum F fun x hx ↦ (hpt x hx).mul_const (f x)

/-- Equivalence of weak* convergence and Total Variation convergence on a fixed finite support $F$.
-/
theorem tendsto_probabilityMeasure_iff_tendsto_tvDist_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Finset X} {μs : ℕ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (hμs : ∀ n, (μs n : Measure X) (F : Set X)ᶜ = 0)
    (hμ : (μ : Measure X) (F : Set X)ᶜ = 0) :
    Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ tvDist (μs n : Measure X) (μ : Measure X)) atTop (𝓝 0) :=
  (tendsto_probabilityMeasure_iff_forall_singleton hμs hμ).trans
    (tendsto_tvDist_zero_iff_forall_singleton hμs hμ).symm

private lemma finiteProbMeasure_real_singleton {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq X] (x : ι → X) {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (a : X) : (finiteProbMeasure x u).real {a} = ∑ i ∈ Finset.univ.filter (x · = a), u i := by
  rw [Measure.real, finiteProbMeasure_apply_of_measurableSingletonClass,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (by by_cases h : x i = a <;> simp [h]), Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : x i = a <;> simp [h, ENNReal.toReal_ofReal (hu i)]

/-- Weightwise convergence $w_n(i) \to w(i)$ implies Total Variation convergence of
`finiteProbMeasure x (ws n)` to `finiteProbMeasure x w`. -/
theorem tendsto_tvDist_finiteProbMeasure {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    [MeasurableSingletonClass X] (x : ι → X) {ws : ℕ → ι → ℝ} {w : ι → ℝ}
    (hws0 : ∀ n i, 0 ≤ ws n i) (hw0 : ∀ i, 0 ≤ w i)
    (hconv : ∀ i, Tendsto (fun n ↦ ws n i) atTop (𝓝 (w i))) :
    Tendsto (fun n ↦ tvDist (finiteProbMeasure x (ws n)) (finiteProbMeasure x w))
      atTop (𝓝 0) := by classical
  have hnull : ∀ u : ι → ℝ, finiteProbMeasure x u (Finset.univ.image x : Set X)ᶜ = 0 := fun u ↦
    mem_ae_iff.1 (finiteProbMeasure_ae_mem_image x u)
  refine (tendsto_tvDist_zero_iff_forall_singleton (fun n ↦ hnull (ws n)) (hnull w)).2 fun a _ ↦ ?_
  simp_rw [finiteProbMeasure_real_singleton x (hws0 _) a, finiteProbMeasure_real_singleton x hw0 a]
  exact tendsto_finsetSum _ fun i _ ↦ hconv i

/-- Any finite discrete probability measure `finiteProbMeasure x w` ($m \ge 1$) can be approximated
in Total Variation by rational probability weights supported on the same points `x`. -/
theorem exists_rational_weight_tvDist_tendsto {d m : ℕ} [NeZero m]
    (x : Fin m → EuclideanVec d) {w : Fin m → ℝ} (hw : IsWeightVec w) :
    ∃ q : ℕ → Fin m → ℚ, (∀ n i, 0 ≤ q n i) ∧ (∀ n, ∑ i, q n i = 1) ∧
      (∀ n, IsRationalDiscreteProbMeasure (finiteProbMeasure x (fun i ↦ (q n i : ℝ)))) ∧
      (∀ i, Tendsto (fun n ↦ (q n i : ℝ)) atTop (𝓝 (w i))) ∧
      Tendsto (fun n ↦ tvDist (finiteProbMeasure x (fun i ↦ (q n i : ℝ)))
        (finiteProbMeasure x w)) atTop (𝓝 0) := by classical
  let i₀ : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
  let δ : ℕ → ℝ := fun n ↦ (m : ℝ)⁻¹ * ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by
    have : 0 < (m : ℝ) := Nat.cast_pos.2 (NeZero.pos m); positivity
  let q_init : ℕ → Fin m → ℚ := fun n i ↦
    if hwi : 0 < w i then Classical.choose (exists_rat_btwn
      (max_lt hwi (sub_lt_self (w i) (hδ_pos n)) : max 0 (w i - δ n) < w i)) else 0
  have hqi : ∀ n i, 0 ≤ q_init n i ∧ (q_init n i : ℝ) ≤ w i ∧ w i - δ n ≤ (q_init n i : ℝ) := by
    intro n i; dsimp only [q_init]; split_ifs with hwi
    · have hs := Classical.choose_spec (exists_rat_btwn
        (max_lt hwi (sub_lt_self (w i) (hδ_pos n)) : max 0 (w i - δ n) < w i))
      exact ⟨Rat.cast_nonneg.1 ((le_max_left 0 _).trans_lt hs.1).le, hs.2.le,
        (le_max_right 0 _).trans hs.1.le⟩
    · rw [le_antisymm (not_lt.1 hwi) (hw.nonneg i)]
      exact ⟨le_rfl, by simp, by simp; linarith [hδ_pos n]⟩
  let q : ℕ → Fin m → ℚ := fun n i ↦
    if i = i₀ then 1 - ∑ j ∈ Finset.univ.erase i₀, q_init n j else q_init n i
  have hq_sum : ∀ n, ∑ i : Fin m, q n i = 1 := fun n ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have he : ∑ j ∈ Finset.univ.erase i₀, q n j = ∑ j ∈ Finset.univ.erase i₀, q_init n j :=
      Finset.sum_congr rfl fun j hj ↦ by simp [q, Finset.ne_of_mem_erase hj]
    have hi₀ : q n i₀ = 1 - ∑ j ∈ Finset.univ.erase i₀, q_init n j := by simp [q]
    rw [hi₀, he]; ring
  have hw_i₀ : w i₀ = 1 - ∑ j ∈ Finset.univ.erase i₀, w j := by
    linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i₀), hw.sum_eq_one]
  have hq_nonneg : ∀ n i, 0 ≤ q n i := fun n i ↦ by
    dsimp only [q]; split_ifs with hi
    · refine (Rat.cast_nonneg (K := ℝ)).1 ?_; rw [Rat.cast_sub, Rat.cast_one, Rat.cast_sum]
      have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i₀) ↦ (hqi n j).2.1
      linarith [hle, hw.nonneg i₀, hw_i₀]
    · exact (hqi n i).1
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (m : ℝ)⁻¹
  have hqi_tend : ∀ i, Tendsto (fun n ↦ (q_init n i : ℝ)) atTop (𝓝 (w i)) := fun i ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hδ0)
      tendsto_const_nhds (fun n ↦ (hqi n i).2.2) (fun n ↦ (hqi n i).2.1)
  have hq_tend : ∀ i, Tendsto (fun n ↦ (q n i : ℝ)) atTop (𝓝 (w i)) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; rw [show (fun n ↦ (q n i₀ : ℝ)) =
        fun n ↦ 1 - ∑ j ∈ Finset.univ.erase i₀, (q_init n j : ℝ) by funext n; simp [q], hw_i₀]
      exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ ↦ hqi_tend j)
    · simpa [q, hi] using hqi_tend i
  exact ⟨q, hq_nonneg, hq_sum, fun n ↦ (isRationalDiscreteProbMeasure_iff _).2
      ⟨m, inferInstance, x, q n, hq_nonneg n, hq_sum n, rfl⟩, hq_tend,
    tendsto_tvDist_finiteProbMeasure x (fun n i ↦ Rat.cast_nonneg.2 (hq_nonneg n i))
      hw.nonneg hq_tend⟩

/-! ### 2. Total Variation stability of 1D, lifted, and expected sliced plans -/

private lemma isDiscrete_of_compl_null {d : ℕ} {F : Finset (EuclideanVec d)}
    {μ : Measure (EuclideanVec d)} [IsProbabilityMeasure μ]
    (h : μ (F : Set (EuclideanVec d))ᶜ = 0) : IsDiscreteProbMeasure μ :=
  (isFiniteDiscreteProbMeasure_iff _ |>.2 ⟨inferInstance, F, h⟩).isDiscreteProbMeasure

private lemma isCoupling_measure_compl_prod_eq_zero {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {F₁ : Finset X} {F₂ : Finset Y} {π : Measure (X × Y)} {μ : Measure X} {ν : Measure Y}
    (hπ : TauCeti.IsCoupling π μ ν) (h₁ : μ (F₁ : Set X)ᶜ = 0) (h₂ : ν (F₂ : Set Y)ᶜ = 0) :
    π ((F₁ ×ˢ F₂ : Finset (X × Y)) : Set (X × Y))ᶜ = 0 := by
  have hsub : ((F₁ ×ˢ F₂ : Finset (X × Y)) : Set (X × Y))ᶜ ⊆
      (F₁ : Set X)ᶜ ×ˢ univ ∪ univ ×ˢ (F₂ : Set Y)ᶜ := fun ⟨a, b⟩ hab ↦ by
    simp only [Finset.coe_product, mem_compl_iff, mem_prod, not_and_or] at hab
    exact hab.imp (fun ha ↦ ⟨ha, trivial⟩) (fun hb ↦ ⟨trivial, hb⟩)
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [hπ.measure_prod_univ (Finset.measurableSet F₁).compl]; exact h₁
  · rw [hπ.measure_univ_prod (Finset.measurableSet F₂).compl]; exact h₂

private lemma thetaSlice_measure_compl_image_eq_zero {d : ℕ} [DecidableEq ℝ] (θ : UnitSphere d)
    {F : Finset (EuclideanVec d)} {μ : Measure (EuclideanVec d)}
    (hμ : μ (F : Set (EuclideanVec d))ᶜ = 0) :
    thetaSlice θ μ ((F.image (sliceProj θ) : Finset ℝ) : Set ℝ)ᶜ = 0 := by
  rw [thetaSlice_apply θ μ (Finset.measurableSet _).compl]
  have hsub : sliceProj θ ⁻¹' ((F.image (sliceProj θ) : Finset ℝ) : Set ℝ)ᶜ ⊆ (F : Set _)ᶜ :=
    fun x hx hxF ↦ hx (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hxF)))
  exact measure_mono_null hsub hμ

private def sliceProbM {d : ℕ} (θ : UnitSphere d) (ν : Measure (EuclideanVec d))
    [IsProbabilityMeasure ν] : ProbabilityMeasure ℝ := ⟨thetaSlice θ ν, inferInstance⟩

private lemma tendsto_sliceProbM_of_tvDist {d : ℕ} (θ : UnitSphere d)
    {F : Finset (EuclideanVec d)} {μs : ℕ → Measure (EuclideanVec d)}
    {μ : Measure (EuclideanVec d)} [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    (hμs : ∀ n, μs n (F : Set (EuclideanVec d))ᶜ = 0) (hμ : μ (F : Set (EuclideanVec d))ᶜ = 0)
    (htv : Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ sliceProbM θ (μs n)) atTop (𝓝 (sliceProbM θ μ)) := by classical
  refine (tendsto_probabilityMeasure_iff_forall_singleton (F := F.image (sliceProj θ))
    (μs := fun n ↦ sliceProbM θ (μs n)) (μ := sliceProbM θ μ)
    (fun n ↦ thetaSlice_measure_compl_image_eq_zero θ (hμs n))
    (thetaSlice_measure_compl_image_eq_zero θ hμ)).2 fun u _ ↦ ?_
  have hsing : ∀ (ν : Measure (EuclideanVec d)) [IsFiniteMeasure ν],
      ν (F : Set _)ᶜ = 0 → (thetaSlice θ ν).real {u} =
        ∑ a ∈ F.filter (sliceProj θ · = u), ν.real {a} := fun ν _ hν ↦ by
    have hms := (measurableSet_singleton u).preimage (measurable_sliceProj θ)
    rw [thetaSlice_def, map_measureReal_apply (measurable_sliceProj θ) (measurableSet_singleton u)]
    have h1 : ν.real (sliceProj θ ⁻¹' {u}) =
        ∫ x, (sliceProj θ ⁻¹' {u}).indicator (fun _ ↦ (1 : ℝ)) x ∂ν := by
      rw [integral_indicator_const _ hms, smul_eq_mul, mul_one]
    rw [h1, integral_eq_sum_of_measure_compl_eq_zero hν, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs with hau
    · have hm : a ∈ sliceProj θ ⁻¹' {u} := hau; rw [indicator_of_mem hm, mul_one]
    · have hm : a ∉ sliceProj θ ⁻¹' {u} := hau; rw [indicator_of_notMem hm, mul_zero]
  simp_rw [sliceProbM, ProbabilityMeasure.coe_mk, hsing (μs _) (hμs _), hsing μ hμ]
  exact tendsto_finsetSum _ fun a _ ↦ tendsto_singleton_of_tvDist htv a

private lemma tendsto_fiberMass_of_tvDist {d : ℕ} (θ : UnitSphere d)
    {F : Finset (EuclideanVec d)} {μs : ℕ → Measure (EuclideanVec d)}
    {μ : Measure (EuclideanVec d)} [∀ n, IsProbabilityMeasure (μs n)] [IsProbabilityMeasure μ]
    (hμs : ∀ n, μs n (F : Set (EuclideanVec d))ᶜ = 0) (hμ : μ (F : Set (EuclideanVec d))ᶜ = 0)
    (htv : Tendsto (fun n ↦ tvDist (μs n) μ) atTop (𝓝 0)) (a : EuclideanVec d) :
    Tendsto (fun n ↦ fiberMass θ (μs n) a) atTop (𝓝 (fiberMass θ μ a)) := by classical
  let F' : Finset (EuclideanVec d) := insert a F
  have hsub := compl_subset_compl.2 (Finset.coe_subset.2 (Finset.subset_insert a F))
  have h1 : ∀ n, μs n (F' : Set _)ᶜ = 0 := fun n ↦ measure_mono_null hsub (hμs n)
  have h2 : μ (F' : Set _)ᶜ = 0 := measure_mono_null hsub hμ
  have hsing := (tendsto_probabilityMeasure_iff_forall_singleton (F := F'.image (sliceProj θ))
    (μs := fun n ↦ sliceProbM θ (μs n)) (μ := sliceProbM θ μ)
    (fun n ↦ thetaSlice_measure_compl_image_eq_zero θ (h1 n))
    (thetaSlice_measure_compl_image_eq_zero θ h2)).1
    (tendsto_sliceProbM_of_tvDist θ h1 h2 htv) (sliceProj θ a)
    (Finset.mem_image_of_mem _ (Finset.mem_insert_self a F))
  simpa only [sliceProbM, ProbabilityMeasure.coe_mk,
    ← (isDiscrete_of_compl_null (hμs _)).fiberMass_eq_thetaSlice_real θ a,
    ← (isDiscrete_of_compl_null hμ).fiberMass_eq_thetaSlice_real θ a] using hsing

section SameSupportStability

variable {d : ℕ} {F₁ F₂ : Finset (EuclideanVec d)}
  {μ₁s μ₂s : ℕ → Measure (EuclideanVec d)} {μ₁ μ₂ : Measure (EuclideanVec d)}
  [∀ n, IsProbabilityMeasure (μ₁s n)] [∀ n, IsProbabilityMeasure (μ₂s n)]
  [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]

/-- Total Variation convergence of probability measures on fixed finite supports $F_1, F_2$ implies
Total Variation convergence $\Lambda_\theta^{\mu_n^1, \mu_n^2} \to \Lambda_\theta^{\mu^1, \mu^2}$.
-/
theorem tendsto_tvDist_oneDimOptPlan (θ : UnitSphere d) (hμ₁s : ∀ n, μ₁s n (F₁ : Set _)ᶜ = 0)
    (hμ₂s : ∀ n, μ₂s n (F₂ : Set _)ᶜ = 0) (hμ₁ : μ₁ (F₁ : Set _)ᶜ = 0) (hμ₂ : μ₂ (F₂ : Set _)ᶜ = 0)
    (htv₁ : Tendsto (fun n ↦ tvDist (μ₁s n) μ₁) atTop (𝓝 0))
    (htv₂ : Tendsto (fun n ↦ tvDist (μ₂s n) μ₂) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (oneDimOptPlan θ (μ₁s n) (μ₂s n)) (oneDimOptPlan θ μ₁ μ₂))
      atTop (𝓝 0) := by classical
  let U₁ : Finset ℝ := F₁.image (sliceProj θ); let U₂ : Finset ℝ := F₂.image (sliceProj θ)
  let Ω : Finset ℝ := U₁ ∪ U₂
  have hΩ₁ : ∀ m : Measure (EuclideanVec d), m (F₁ : Set _)ᶜ = 0 →
      thetaSlice θ m (Ω : Set ℝ)ᶜ = 0 := fun m hm ↦
    measure_mono_null (compl_subset_compl.2 (Finset.coe_subset.2 Finset.subset_union_left))
      (thetaSlice_measure_compl_image_eq_zero θ hm)
  have hΩ₂ : ∀ m : Measure (EuclideanVec d), m (F₂ : Set _)ᶜ = 0 →
      thetaSlice θ m (Ω : Set ℝ)ᶜ = 0 := fun m hm ↦
    measure_mono_null (compl_subset_compl.2 (Finset.coe_subset.2 Finset.subset_union_right))
      (thetaSlice_measure_compl_image_eq_zero θ hm)
  let γs : ℕ → ProbabilityMeasure (ℝ × ℝ) :=
    fun n ↦ ⟨oneDimOptPlan θ (μ₁s n) (μ₂s n), inferInstance⟩
  let γ₀ : ProbabilityMeasure (ℝ × ℝ) := ⟨oneDimOptPlan θ μ₁ μ₂, inferInstance⟩
  have hopt_n : ∀ n, TauCeti.IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (γs n).toMeasure (sliceProbM θ (μ₁s n)).toMeasure (sliceProbM θ (μ₂s n)).toMeasure := by
    intro n; change TauCeti.IsOptimalCoupling _ (oneDimOptPlan θ (μ₁s n) (μ₂s n)) _ _
    rw [oneDimOptPlan_def]; exact Measure.isOptimalCoupling_quantileCoupling _ _ one_le_two
  have huniq := (existsUnique_isOptimalCoupling_thetaSlice θ one_lt_two μ₁ μ₂
    ((isFiniteDiscreteProbMeasure_iff _ |>.2 ⟨inferInstance, F₁, hμ₁⟩).hasFiniteMoment _)
    ((isFiniteDiscreteProbMeasure_iff _ |>.2 ⟨inferInstance, F₂, hμ₂⟩).hasFiniteMoment _)).2
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨γ, φ, _, hγ_conv, hγ_opt, _⟩ :=
    exists_subseq_tendsto_isOptimalCoupling_of_isCompact Ω.finite_toSet.isCompact one_le_two
      ((tendsto_sliceProbM_of_tvDist θ hμ₁s hμ₁ htv₁).comp hns)
      ((tendsto_sliceProbM_of_tvDist θ hμ₂s hμ₂ htv₂).comp hns)
      (fun k ↦ hΩ₁ _ (hμ₁s (ns k))) (fun k ↦ hΩ₂ _ (hμ₂s (ns k)))
      (hΩ₁ _ hμ₁) (hΩ₂ _ hμ₂) (fun k ↦ hopt_n (ns k))
  rw [show γ = γ₀ from Subtype.ext (huniq γ.toMeasure hγ_opt)] at hγ_conv
  refine ⟨φ, (tendsto_probabilityMeasure_iff_tendsto_tvDist_zero (F := U₁ ×ˢ U₂)
    (μs := fun k ↦ γs (ns (φ k))) (μ := γ₀)
    (fun k ↦ isCoupling_measure_compl_prod_eq_zero (isCoupling_oneDimOptPlan θ _ _)
      (thetaSlice_measure_compl_image_eq_zero θ (hμ₁s (ns (φ k))))
      (thetaSlice_measure_compl_image_eq_zero θ (hμ₂s (ns (φ k)))))
    (isCoupling_measure_compl_prod_eq_zero (isCoupling_oneDimOptPlan θ μ₁ μ₂)
      (thetaSlice_measure_compl_image_eq_zero θ hμ₁)
      (thetaSlice_measure_compl_image_eq_zero θ hμ₂))).1 hγ_conv⟩

/-- Convergence of fiber-normalized atom-weight ratios under Total Variation convergence on fixed
finite supports whenever the limiting fiber masses $P(\bar a^\theta)$ and $Q(\bar b^\theta)$ are
nonzero. -/
theorem tendsto_liftedWeight_ratio (θ : UnitSphere d) (hμ₁s : ∀ n, μ₁s n (F₁ : Set _)ᶜ = 0)
    (hμ₂s : ∀ n, μ₂s n (F₂ : Set _)ᶜ = 0) (hμ₁ : μ₁ (F₁ : Set _)ᶜ = 0) (hμ₂ : μ₂ (F₂ : Set _)ᶜ = 0)
    (htv₁ : Tendsto (fun n ↦ tvDist (μ₁s n) μ₁) atTop (𝓝 0))
    (htv₂ : Tendsto (fun n ↦ tvDist (μ₂s n) μ₂) atTop (𝓝 0))
    {a b : EuclideanVec d} (hP : fiberMass θ μ₁ a ≠ 0) (hQ : fiberMass θ μ₂ b ≠ 0) :
    Tendsto (fun n ↦ (atomMass (μ₁s n) a * atomMass (μ₂s n) b) /
      (fiberMass θ (μ₁s n) a * fiberMass θ (μ₂s n) b))
      atTop (𝓝 ((atomMass μ₁ a * atomMass μ₂ b) / (fiberMass θ μ₁ a * fiberMass θ μ₂ b))) := by
  have hatom₁ : Tendsto (fun n ↦ atomMass (μ₁s n) a) atTop (𝓝 (atomMass μ₁ a)) := by
    simp_rw [atomMass_def]; exact tendsto_singleton_of_tvDist htv₁ a
  have hatom₂ : Tendsto (fun n ↦ atomMass (μ₂s n) b) atTop (𝓝 (atomMass μ₂ b)) := by
    simp_rw [atomMass_def]; exact tendsto_singleton_of_tvDist htv₂ b
  exact (hatom₁.mul hatom₂).div ((tendsto_fiberMass_of_tvDist θ hμ₁s hμ₁ htv₁ a).mul
    (tendsto_fiberMass_of_tvDist θ hμ₂s hμ₂ htv₂ b)) (mul_ne_zero hP hQ)

/-- Total Variation convergence of probability measures on fixed finite supports implies Total
Variation convergence of their lifted $\theta$-plans $\gamma_\theta^{\mu_n^1, \mu_n^2} \to
\gamma_\theta^{\mu^1, \mu^2}$. -/
theorem tendsto_tvDist_liftedPlan (θ : UnitSphere d) (hμ₁s : ∀ n, μ₁s n (F₁ : Set _)ᶜ = 0)
    (hμ₂s : ∀ n, μ₂s n (F₂ : Set _)ᶜ = 0) (hμ₁ : μ₁ (F₁ : Set _)ᶜ = 0) (hμ₂ : μ₂ (F₂ : Set _)ᶜ = 0)
    (htv₁ : Tendsto (fun n ↦ tvDist (μ₁s n) μ₁) atTop (𝓝 0))
    (htv₂ : Tendsto (fun n ↦ tvDist (μ₂s n) μ₂) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (liftedPlan θ (μ₁s n) (μ₂s n)) (liftedPlan θ μ₁ μ₂)) atTop (𝓝 0) := by
  have hd₁ := isDiscrete_of_compl_null hμ₁; have hd₂ := isDiscrete_of_compl_null hμ₂
  have hc_s := fun n ↦
    isCoupling_liftedPlan θ (isDiscrete_of_compl_null (hμ₁s n)) (isDiscrete_of_compl_null (hμ₂s n))
  have hc := isCoupling_liftedPlan θ hd₁ hd₂
  have _ := fun n ↦ (hc_s n).isProbabilityMeasure; have _ := hc.isProbabilityMeasure
  have h1d := tendsto_tvDist_oneDimOptPlan θ hμ₁s hμ₂s hμ₁ hμ₂ htv₁ htv₂
  refine (tendsto_tvDist_zero_iff_forall_singleton
    (fun n ↦ isCoupling_measure_compl_prod_eq_zero (hc_s n) (hμ₁s n) (hμ₂s n))
    (isCoupling_measure_compl_prod_eq_zero hc hμ₁ hμ₂)).2 fun ⟨a, b⟩ _ ↦ ?_
  simp_rw [liftedPlan_real_singleton]
  by_cases hab : atomMass μ₁ a ≠ 0 ∧ atomMass μ₂ b ≠ 0
  · have hP := (hd₁.fiberMass_pos_of_atomMass_ne_zero θ hab.1).ne'
    have hQ := (hd₂.fiberMass_pos_of_atomMass_ne_zero θ hab.2).ne'
    have hrat := tendsto_liftedWeight_ratio θ hμ₁s hμ₂s hμ₁ hμ₂ htv₁ htv₂ hP hQ
    have hplan := tendsto_singleton_of_tvDist h1d (sliceProj θ a, sliceProj θ b)
    have hrew : ∀ ν₁ ν₂ : Measure (EuclideanVec d), liftedWeight θ ν₁ ν₂ a b =
        (atomMass ν₁ a * atomMass ν₂ b) / (fiberMass θ ν₁ a * fiberMass θ ν₂ b) *
          (oneDimOptPlan θ ν₁ ν₂).real {(sliceProj θ a, sliceProj θ b)} := fun ν₁ ν₂ ↦ by
      rw [liftedWeight_eq_uncond, div_mul_div_comm]
    rw [hrew μ₁ μ₂]
    exact (hrat.mul hplan).congr' (Eventually.of_forall fun n ↦ (hrew (μ₁s n) (μ₂s n)).symm)
  · rw [(by simp [liftedWeight_def, hab] : liftedWeight θ μ₁ μ₂ a b = 0)]
    rcases not_and_or.1 hab with ha0 | hb0
    · push Not at ha0
      have hatom : Tendsto (fun n ↦ (μ₁s n).real {a}) atTop (𝓝 0) := by
        simpa [(atomMass_def μ₁ a).symm.trans ha0] using tendsto_singleton_of_tvDist htv₁ a
      refine squeeze_zero (fun n ↦ liftedWeight_nonneg θ (μ₁s n) (μ₂s n) a b) (fun n ↦ ?_) hatom
      have hle : (liftedPlan θ (μ₁s n) (μ₂s n)).real {(a, b)} ≤
          (liftedPlan θ (μ₁s n) (μ₂s n)).real (({a} : Set _) ×ˢ univ) :=
        measureReal_mono fun z hz ↦ ⟨(Prod.mk.inj (mem_singleton_iff.1 hz)).1, trivial⟩
      have hm : (liftedPlan θ (μ₁s n) (μ₂s n)).real (({a} : Set _) ×ˢ univ) = (μ₁s n).real {a} := by
        simp only [Measure.real, (hc_s n).measure_prod_univ (measurableSet_singleton a)]
      rwa [liftedPlan_real_singleton, hm] at hle
    · push Not at hb0
      have hatom : Tendsto (fun n ↦ (μ₂s n).real {b}) atTop (𝓝 0) := by
        simpa [(atomMass_def μ₂ b).symm.trans hb0] using tendsto_singleton_of_tvDist htv₂ b
      refine squeeze_zero (fun n ↦ liftedWeight_nonneg θ (μ₁s n) (μ₂s n) a b) (fun n ↦ ?_) hatom
      have hle : (liftedPlan θ (μ₁s n) (μ₂s n)).real {(a, b)} ≤
          (liftedPlan θ (μ₁s n) (μ₂s n)).real (univ ×ˢ ({b} : Set _)) :=
        measureReal_mono fun z hz ↦ ⟨trivial, (Prod.mk.inj (mem_singleton_iff.1 hz)).2⟩
      have hm : (liftedPlan θ (μ₁s n) (μ₂s n)).real (univ ×ˢ ({b} : Set _)) = (μ₂s n).real {b} := by
        simp only [Measure.real, (hc_s n).measure_univ_prod (measurableSet_singleton b)]
      rwa [liftedPlan_real_singleton, hm] at hle

/-- Total Variation convergence of probability measures on fixed finite supports implies Total
Variation convergence of their expected sliced transport plans $\bar\gamma^{\mu_n^1, \mu_n^2} \to
\bar\gamma^{\mu^1, \mu^2}$ for any slicing probability measure $\sigma$. -/
theorem tendsto_tvDist_estPlan (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    (hμ₁s : ∀ n, μ₁s n (F₁ : Set _)ᶜ = 0) (hμ₂s : ∀ n, μ₂s n (F₂ : Set _)ᶜ = 0)
    (hμ₁ : μ₁ (F₁ : Set _)ᶜ = 0) (hμ₂ : μ₂ (F₂ : Set _)ᶜ = 0)
    (htv₁ : Tendsto (fun n ↦ tvDist (μ₁s n) μ₁) atTop (𝓝 0))
    (htv₂ : Tendsto (fun n ↦ tvDist (μ₂s n) μ₂) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (estPlan σ (μ₁s n) (μ₂s n)) (estPlan σ μ₁ μ₂)) atTop (𝓝 0) := by
  have hd₁_s := fun n ↦ isDiscrete_of_compl_null (hμ₁s n)
  have hd₂_s := fun n ↦ isDiscrete_of_compl_null (hμ₂s n)
  have hc_s := fun n ↦ isCoupling_estPlan σ (hd₁_s n) (hd₂_s n)
  have hc := isCoupling_estPlan σ (isDiscrete_of_compl_null hμ₁) (isDiscrete_of_compl_null hμ₂)
  have _ := fun n ↦ (hc_s n).isProbabilityMeasure; have _ := hc.isProbabilityMeasure
  refine (tendsto_tvDist_zero_iff_forall_singleton
    (fun n ↦ isCoupling_measure_compl_prod_eq_zero (hc_s n) (hμ₁s n) (hμ₂s n))
    (isCoupling_measure_compl_prod_eq_zero hc hμ₁ hμ₂)).2 fun ⟨a, b⟩ _ ↦ ?_
  simp_rw [estPlan_real_singleton, liftedPlan_real_singleton]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_liftedWeight (hd₁_s n) (hd₂_s n) a b).aestronglyMeasurable)
    (integrable_const 1) (fun n ↦ Eventually.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (liftedWeight_nonneg θ (μ₁s n) (μ₂s n) a b)]
      exact (hd₁_s n).liftedWeight_le_one θ (hd₂_s n) a b) (Eventually.of_forall fun θ ↦ ?_)
  have _ := fun n ↦ (isCoupling_liftedPlan θ (hd₁_s n) (hd₂_s n)).isProbabilityMeasure
  have _ := (isCoupling_liftedPlan θ
    (isDiscrete_of_compl_null hμ₁) (isDiscrete_of_compl_null hμ₂)).isProbabilityMeasure
  simpa only [liftedPlan_real_singleton] using
    tendsto_singleton_of_tvDist (tendsto_tvDist_liftedPlan θ hμ₁s hμ₂s hμ₁ hμ₂ htv₁ htv₂) (a, b)

private lemma estDist_rpow_eq_sum_finset {p : ℝ} (hp : 0 < p) (σ : Measure (UnitSphere d))
    [IsProbabilityMeasure σ] (hF₁ : μ₁ (F₁ : Set _)ᶜ = 0) (hF₂ : μ₂ (F₂ : Set _)ᶜ = 0) :
    estDist p σ μ₁ μ₂ ^ p = ∑ z ∈ F₁ ×ˢ F₂, ‖z.1 - z.2‖ ^ p * (estPlan σ μ₁ μ₂).real {z} := by
  classical
  have hc := isCoupling_estPlan σ (isDiscrete_of_compl_null hF₁) (isDiscrete_of_compl_null hF₂)
  have _ := hc.isProbabilityMeasure
  rw [estDist_def, ENNReal.toReal_rpow, estEDist_rpow hp]
  conv_lhs => rw [Measure.ae_mem_finset_iff.1
    (mem_ae_iff.2 (isCoupling_measure_compl_prod_eq_zero hc hF₁ hF₂))]
  rw [lintegral_finsetSum_measure, ENNReal.toReal_sum fun z _ ↦ by
    rw [lintegral_smul_measure, lintegral_dirac]
    exact ENNReal.mul_ne_top (measure_ne_top _ _)
      (ENNReal.rpow_ne_top_of_nonneg hp.le (edist_ne_top z.1 z.2))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, ENNReal.toReal_mul, Measure.real,
    edist_dist, dist_eq_norm, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg _),
    mul_comm]

/-- Total Variation convergence of probability measures on fixed finite supports implies
convergence $\lim_{n \to \infty} \mathcal{D}_p(\mu_n^1, \mu_n^2) = \mathcal{D}_p(\mu^1, \mu^2)$
for every $p > 0$ and slicing probability measure $\sigma$. -/
theorem tendsto_estDist_of_same_support {p : ℝ} (hp : 0 < p) (σ : Measure (UnitSphere d))
    [IsProbabilityMeasure σ] (hμ₁s : ∀ n, μ₁s n (F₁ : Set _)ᶜ = 0)
    (hμ₂s : ∀ n, μ₂s n (F₂ : Set _)ᶜ = 0) (hμ₁ : μ₁ (F₁ : Set _)ᶜ = 0)
    (hμ₂ : μ₂ (F₂ : Set _)ᶜ = 0) (htv₁ : Tendsto (fun n ↦ tvDist (μ₁s n) μ₁) atTop (𝓝 0))
    (htv₂ : Tendsto (fun n ↦ tvDist (μ₂s n) μ₂) atTop (𝓝 0)) :
    Tendsto (fun n ↦ estDist p σ (μ₁s n) (μ₂s n)) atTop (𝓝 (estDist p σ μ₁ μ₂)) := by
  have _ := fun n ↦ (isCoupling_estPlan σ
    (isDiscrete_of_compl_null (hμ₁s n)) (isDiscrete_of_compl_null (hμ₂s n))).isProbabilityMeasure
  have _ := (isCoupling_estPlan σ
    (isDiscrete_of_compl_null hμ₁) (isDiscrete_of_compl_null hμ₂)).isProbabilityMeasure
  have hest := tendsto_tvDist_estPlan σ hμ₁s hμ₂s hμ₁ hμ₂ htv₁ htv₂
  have hrpow : Tendsto (fun n ↦ estDist p σ (μ₁s n) (μ₂s n) ^ p)
      atTop (𝓝 (estDist p σ μ₁ μ₂ ^ p)) := by
    simp_rw [estDist_rpow_eq_sum_finset hp σ (hμ₁s _) (hμ₂s _),
      estDist_rpow_eq_sum_finset hp σ hμ₁ hμ₂]
    exact tendsto_finsetSum _ fun z _ ↦ (tendsto_singleton_of_tvDist hest z).const_mul _
  have hcomp := ((Real.continuous_rpow_const (one_div_nonneg.2 hp.le)).tendsto _).comp hrpow
  have hcancel : ∀ ν₁ ν₂ : Measure (EuclideanVec d),
      (estDist p σ ν₁ ν₂ ^ p) ^ (1 / p) = estDist p σ ν₁ ν₂ := fun ν₁ ν₂ ↦ by
    rw [← Real.rpow_mul (estDist_nonneg p σ ν₁ ν₂), mul_one_div_cancel hp.ne', Real.rpow_one]
  simpa only [Function.comp_def, hcancel] using hcomp

end SameSupportStability

/-- Quantitative Lipschitz bound for $\mathcal{D}_p^p$ against the Total Variation distance of the
expected sliced transport plans on fixed finite particle tuples. -/
theorem abs_estDist_rpow_sub_le_max_mul_tvDist {d m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {p : ℝ} (hp : 0 < p) (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    (x : Fin m₁ → EuclideanVec d) (y : Fin m₂ → EuclideanVec d)
    {w₁ w₁' : Fin m₁ → ℝ} {w₂ w₂' : Fin m₂ → ℝ} (hw₁ : IsWeightVec w₁) (hw₁' : IsWeightVec w₁')
    (hw₂ : IsWeightVec w₂) (hw₂' : IsWeightVec w₂') :
    let μ₁ := finiteProbMeasure x w₁; let μ₁' := finiteProbMeasure x w₁'
    let μ₂ := finiteProbMeasure y w₂; let μ₂' := finiteProbMeasure y w₂'
    let hne : (Finset.univ ×ˢ Finset.univ : Finset (Fin m₁ × Fin m₂)).Nonempty :=
      ⟨(⟨0, NeZero.pos m₁⟩, ⟨0, NeZero.pos m₂⟩), Finset.mem_univ _⟩
    |estDist p σ μ₁ μ₂ ^ p - estDist p σ μ₁' μ₂' ^ p| ≤
      ((Finset.univ ×ˢ Finset.univ).sup' hne fun ij : Fin m₁ × Fin m₂ ↦ ‖x ij.1 - y ij.2‖ ^ p) *
        tvDist (estPlan σ μ₁ μ₂) (estPlan σ μ₁' μ₂') := by classical
  intro μ₁ μ₁' μ₂ μ₂' hne
  have _ := isProbabilityMeasure_finiteProbMeasure x hw₁
  have _ := isProbabilityMeasure_finiteProbMeasure x hw₁'
  have _ := isProbabilityMeasure_finiteProbMeasure y hw₂
  have _ := isProbabilityMeasure_finiteProbMeasure y hw₂'
  let F₁ : Finset (EuclideanVec d) := Finset.univ.image x
  let F₂ : Finset (EuclideanVec d) := Finset.univ.image y
  have hF₁ : μ₁ (F₁ : Set _)ᶜ = 0 := mem_ae_iff.1 (finiteProbMeasure_ae_mem_image x w₁)
  have hF₁' : μ₁' (F₁ : Set _)ᶜ = 0 := mem_ae_iff.1 (finiteProbMeasure_ae_mem_image x w₁')
  have hF₂ : μ₂ (F₂ : Set _)ᶜ = 0 := mem_ae_iff.1 (finiteProbMeasure_ae_mem_image y w₂)
  have hF₂' : μ₂' (F₂ : Set _)ᶜ = 0 := mem_ae_iff.1 (finiteProbMeasure_ae_mem_image y w₂')
  have hc := isCoupling_estPlan σ (isDiscrete_of_compl_null hF₁) (isDiscrete_of_compl_null hF₂)
  have hc' := isCoupling_estPlan σ (isDiscrete_of_compl_null hF₁') (isDiscrete_of_compl_null hF₂')
  have _ := hc.isProbabilityMeasure; have _ := hc'.isProbabilityMeasure
  rw [estDist_rpow_eq_sum_finset hp σ hF₁ hF₂, estDist_rpow_eq_sum_finset hp σ hF₁' hF₂',
    ← Finset.sum_sub_distrib, tvDist_eq_sum_abs_of_measure_compl_eq_zero
      (isCoupling_measure_compl_prod_eq_zero hc hF₁ hF₂)
      (isCoupling_measure_compl_prod_eq_zero hc' hF₁' hF₂'), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ⟨a, b⟩ hab ↦ ?_)
  rcases Finset.mem_product.1 hab with ⟨ha, hb⟩
  rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 hb with ⟨j, _, rfl⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact mul_le_mul_of_nonneg_right
    (Finset.le_sup' (fun ij : Fin m₁ × Fin m₂ ↦ ‖x ij.1 - y ij.2‖ ^ p) (Finset.mem_univ (i, j)))
    (abs_nonneg _)

/-! ### 3. Metric space structure on finite discrete probability measures -/

/-- Triangle inequality for the Expected Sliced Transport discrepancy $\mathcal{D}_p$ ($1 \le p$,
$\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$) on finite discrete probability measures in
$\mathbb{R}^d$. -/
theorem estDist_triangle {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {σ : Measure (UnitSphere d)}
    [IsProbabilityMeasure σ] (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    {μ₁ μ₂ μ₃ : Measure (EuclideanVec d)} (h₁ : IsFiniteDiscreteProbMeasure μ₁)
    (h₂ : IsFiniteDiscreteProbMeasure μ₂) (h₃ : IsFiniteDiscreteProbMeasure μ₃) :
    estDist p σ μ₁ μ₃ ≤ estDist p σ μ₁ μ₂ + estDist p σ μ₂ μ₃ := by classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨m₁, _, x₁, w₁, hw₁, rfl⟩ := h₁.exists_finiteProbMeasure
  obtain ⟨m₂, _, x₂, w₂, hw₂, rfl⟩ := h₂.exists_finiteProbMeasure
  obtain ⟨m₃, _, x₃, w₃, hw₃, rfl⟩ := h₃.exists_finiteProbMeasure
  obtain ⟨q₁, _, _, hrat₁, _, htv₁⟩ := exists_rational_weight_tvDist_tendsto x₁ hw₁
  obtain ⟨q₂, _, _, hrat₂, _, htv₂⟩ := exists_rational_weight_tvDist_tendsto x₂ hw₂
  obtain ⟨q₃, _, _, hrat₃, _, htv₃⟩ := exists_rational_weight_tvDist_tendsto x₃ hw₃
  have _ := fun n ↦ (hrat₁ n).isFiniteDiscreteProbMeasure.isProbabilityMeasure
  have _ := fun n ↦ (hrat₂ n).isFiniteDiscreteProbMeasure.isProbabilityMeasure
  have _ := fun n ↦ (hrat₃ n).isFiniteDiscreteProbMeasure.isProbabilityMeasure
  have _ := isProbabilityMeasure_finiteProbMeasure x₁ hw₁
  have _ := isProbabilityMeasure_finiteProbMeasure x₂ hw₂
  have _ := isProbabilityMeasure_finiteProbMeasure x₃ hw₃
  have hs : ∀ {m : ℕ} (z : Fin m → EuclideanVec d) (u : Fin m → ℝ),
      finiteProbMeasure z u (Finset.univ.image z : Set _)ᶜ = 0 :=
    fun z u ↦ mem_ae_iff.1 (finiteProbMeasure_ae_mem_image z u)
  exact le_of_tendsto_of_tendsto
    (tendsto_estDist_of_same_support hp0 σ (fun _ ↦ hs x₁ _) (fun _ ↦ hs x₃ _) (hs x₁ _) (hs x₃ _)
      htv₁ htv₃) ((tendsto_estDist_of_same_support hp0 σ (fun _ ↦ hs x₁ _) (fun _ ↦ hs x₂ _)
        (hs x₁ _) (hs x₂ _) htv₁ htv₂).add
      (tendsto_estDist_of_same_support hp0 σ (fun _ ↦ hs x₂ _) (fun _ ↦ hs x₃ _) (hs x₂ _)
        (hs x₃ _) htv₂ htv₃)) (Eventually.of_forall fun n ↦
      estDist_triangle_of_isRationalDiscreteProbMeasure hp hσ (hrat₁ n) (hrat₂ n) (hrat₃ n))

/-- The subtype of finite discrete Borel probability measures on $\mathbb{R}^d$. -/
abbrev FiniteDiscreteProbMeasure (d : ℕ) : Type :=
  {μ : Measure (EuclideanVec d) // IsFiniteDiscreteProbMeasure μ}

theorem FiniteDiscreteProbMeasure.ext {d : ℕ} {μ₁ μ₂ : FiniteDiscreteProbMeasure d}
    (h : μ₁.1 = μ₂.1) : μ₁ = μ₂ := Subtype.ext h

/-- Metric space structure on `FiniteDiscreteProbMeasure d` induced by $\mathcal{D}_p$ for $1 \le p$
and any slicing probability measure $\sigma \ll \mathcal{U}(\mathbb{S}^{d-1})$. -/
@[instance_reducible]
def finiteDiscreteMetricSpace {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (σ : Measure (UnitSphere d))
    [IsProbabilityMeasure σ] (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)) :
    MetricSpace (FiniteDiscreteProbMeasure d) where
  dist μ₁ μ₂ := estDist p σ μ₁.1 μ₂.1
  dist_self μ := estDist_self_of_absolutelyContinuous (zero_lt_one.trans_le hp) hσ
    μ.2.isDiscreteProbMeasure
  dist_comm μ₁ μ₂ := estDist_comm p σ μ₁.1 μ₂.1
  dist_triangle μ₁ μ₂ μ₃ := estDist_triangle hp hσ μ₁.2 μ₂.2 μ₃.2
  eq_of_dist_eq_zero {μ₁ μ₂} h0 := FiniteDiscreteProbMeasure.ext <|
    (estDist_eq_zero_iff (zero_lt_one.trans_le hp) hσ μ₁.2.isDiscreteProbMeasure
      μ₂.2.isDiscreteProbMeasure (μ₁.2.hasFiniteMoment _) (μ₂.2.hasFiniteMoment _)).1 h0

@[simp] theorem finiteDiscreteMetricSpace_dist {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (σ : Measure (UnitSphere d)) [IsProbabilityMeasure σ]
    (hσ : σ ≪ TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    (μ₁ μ₂ : FiniteDiscreteProbMeasure d) :
    (finiteDiscreteMetricSpace hp σ hσ).dist μ₁ μ₂ = estDist p σ μ₁.1 μ₂.1 := by
  unfold finiteDiscreteMetricSpace; rfl

/-- Metric space structure on `FiniteDiscreteProbMeasure d` induced by $\mathcal{D}_p$ for $1 \le p$
and the uniform slicing probability measure $\mathcal{U}(\mathbb{S}^{d-1})$. -/
@[instance_reducible]
def finiteDiscreteUniformMetricSpace {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 ≤ p) :
    MetricSpace (FiniteDiscreteProbMeasure d) :=
  have := nontrivial_euclideanVec_metric (d := d)
  finiteDiscreteMetricSpace hp (TauCeti.Probability.uniformSphereMeasure (EuclideanVec d))
    Measure.AbsolutelyContinuous.rfl

@[simp] theorem finiteDiscreteUniformMetricSpace_dist {d : ℕ} [NeZero d] {p : ℝ} (hp : 1 ≤ p)
    (μ₁ μ₂ : FiniteDiscreteProbMeasure d) : (finiteDiscreteUniformMetricSpace hp).dist μ₁ μ₂ =
      estDist p (TauCeti.Probability.uniformSphereMeasure (EuclideanVec d)) μ₁.1 μ₂.1 := by
  unfold finiteDiscreteUniformMetricSpace finiteDiscreteMetricSpace; rfl

/-- Metric space structure on `FiniteDiscreteProbMeasure d` induced by the Gibbs temperature-sliced
measure $\sigma_\tau$ ($\tau \ge 0$) associated to discrete reference laws $\nu_1, \nu_2$. -/
@[instance_reducible]
def finiteDiscreteTempMetricSpace {d : ℕ} [NeZero d] {p τ : ℝ} (hp : 1 ≤ p) (hτ : 0 ≤ τ)
    {ν₁ ν₂ : Measure (EuclideanVec d)} (hν₁ : IsDiscreteProbMeasure ν₁)
    (hν₂ : IsDiscreteProbMeasure ν₂) : MetricSpace (FiniteDiscreteProbMeasure d) :=
  have := isProbabilityMeasure_tempSlicingMeasure p hτ hν₁ hν₂
  finiteDiscreteMetricSpace hp (tempSlicingMeasure p τ ν₁ ν₂)
    (absolutelyContinuous_tempSlicingMeasure p τ ν₁ ν₂)

/-- Concrete irrational-weight finite discrete probability measures in $\mathbb{R}^2$ separated by
positive distance and satisfying the triangle inequality in `finiteDiscreteUniformMetricSpace`. -/
theorem exists_irrational_finiteDiscreteProbMeasure_metric_witness :
    let M := finiteDiscreteUniformMetricSpace (d := 2) (p := 2) one_le_two
    ∃ μ₁ μ₂ μ₃ : FiniteDiscreteProbMeasure 2, ¬ IsRationalDiscreteProbMeasure μ₁.1 ∧
      0 < M.dist μ₁ μ₂ ∧ M.dist μ₁ μ₃ ≤ M.dist μ₁ μ₂ + M.dist μ₂ μ₃ := by classical
  let e₀ : EuclideanVec 2 := EuclideanSpace.single 0 1
  let e₁ : EuclideanVec 2 := EuclideanSpace.single 1 1
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hsqrt_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' zero_lt_two]; norm_num
  let w₁ : Fin 2 → ℝ := ![Real.sqrt 2 / 2, 1 - Real.sqrt 2 / 2]
  let w₂ : Fin 2 → ℝ := ![Real.sqrt 2 / 4, 1 - Real.sqrt 2 / 4]
  have hw₁ : IsWeightVec w₁ := ⟨fun i ↦ by fin_cases i <;> dsimp [w₁] <;> linarith,
    by simp [w₁, Fin.sum_univ_two]⟩
  have hw₂ : IsWeightVec w₂ := ⟨fun i ↦ by fin_cases i <;> dsimp [w₂] <;> linarith,
    by simp [w₂, Fin.sum_univ_two]⟩
  let μ₁ : FiniteDiscreteProbMeasure 2 :=
    ⟨finiteProbMeasure ![0, e₀] w₁, isFiniteDiscreteProbMeasure_finiteProbMeasure _ hw₁⟩
  let μ₂ : FiniteDiscreteProbMeasure 2 :=
    ⟨finiteProbMeasure ![0, e₁] w₂, isFiniteDiscreteProbMeasure_finiteProbMeasure _ hw₂⟩
  let μ₃ : FiniteDiscreteProbMeasure 2 :=
    ⟨finiteProbMeasure ![e₀, e₁] w₁, isFiniteDiscreteProbMeasure_finiteProbMeasure _ hw₁⟩
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congrArg (fun v : EuclideanVec 2 ↦ v 0) h0
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simpa [e₁] using congrArg (fun v : EuclideanVec 2 ↦ v 1) h0
  have hμ₁_0 : μ₁.1.real {0} = Real.sqrt 2 / 2 := by
    rw [finiteProbMeasure_real_singleton ![0, e₀] hw₁.nonneg 0, Finset.sum_filter,
      Fin.sum_univ_two]; simp [w₁, he₀_ne]
  have hnot_rat : ¬ IsRationalDiscreteProbMeasure μ₁.1 := by
    rw [isRationalDiscreteProbMeasure_iff]; rintro ⟨m, _, z, q, hq0, _, heq⟩
    have hrational : μ₁.1.real {0} = ((∑ i ∈ Finset.univ.filter (z · = 0), q i : ℚ) : ℝ) := by
      rw [heq, finiteProbMeasure_real_singleton z (fun i ↦ Rat.cast_nonneg.2 (hq0 i)) 0,
        Rat.cast_sum]
    set r : ℚ := ∑ i ∈ Finset.univ.filter (z · = 0), q i
    exact irrational_sqrt_two ⟨2 * r, by
      rw [Rat.cast_mul, Rat.cast_ofNat]; linarith [hμ₁_0.symm.trans hrational]⟩
  have hμ₁_ne_μ₂ : μ₁ ≠ μ₂ := fun heq ↦ by
    have hval := congrArg (fun m : FiniteDiscreteProbMeasure 2 ↦ m.1.real {0}) heq
    have hμ₂_0 : μ₂.1.real {0} = Real.sqrt 2 / 4 := by
      rw [finiteProbMeasure_real_singleton ![0, e₁] hw₂.nonneg 0, Finset.sum_filter,
        Fin.sum_univ_two]; simp [w₂, he₁_ne]
    rw [hμ₁_0, hμ₂_0] at hval; linarith
  let M := finiteDiscreteUniformMetricSpace (d := 2) (p := 2) one_le_two
  exact ⟨μ₁, μ₂, μ₃, hnot_rat, (@dist_pos _ M μ₁ μ₂).2 hμ₁_ne_μ₂, M.dist_triangle μ₁ μ₂ μ₃⟩

/-! ### 4. Full-support slicing measure with positive self-distance in dimension 2 -/

/-- Existence of a full-support probability measure $\sigma = \frac{1}{2}\mathcal{U}(\mathbb{S}^1) +
\frac{1}{2}\delta_{e_1}$ on $\mathbb{S}^1$ and a two-atom finite discrete probability measure $\mu$
on $\mathbb{R}^2$ such that $\gamma_{\theta_0}^{\mu, \mu} \neq (\mathrm{id} \times \mathrm{id})_\#
\mu$ and $\mathcal{D}_2(\mu, \mu) > 0$. -/
theorem exists_full_support_slicingMeasure_estDist_self_pos :
    ∃ (σ : Measure (UnitSphere 2)) (θ₀ : UnitSphere 2) (μ : Measure (EuclideanVec 2)),
      IsProbabilityMeasure σ ∧ Measure.support σ = Set.univ ∧ IsFiniteDiscreteProbMeasure μ ∧
        liftedPlan θ₀ μ μ ≠ μ.map (fun x ↦ (x, x)) ∧ 0 < estDist 2 σ μ μ := by classical
  have := nontrivial_euclideanVec_metric (d := 2)
  let e₀ : EuclideanVec 2 := EuclideanSpace.single 0 1
  let e₁ : EuclideanVec 2 := EuclideanSpace.single 1 1
  let θ₀ : UnitSphere 2 := ⟨e₀, by simp [e₀]⟩
  let U := TauCeti.Probability.uniformSphereMeasure (EuclideanVec 2)
  let σ : Measure (UnitSphere 2) := (2⁻¹ : ℝ≥0∞) • U + (2⁻¹ : ℝ≥0∞) • Measure.dirac θ₀
  let pts : Fin 2 → EuclideanVec 2 := ![0, e₁]; let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let μ : Measure (EuclideanVec 2) := finiteProbMeasure pts w
  have hw : IsWeightVec w := ⟨fun i ↦ by fin_cases i <;> norm_num [w],
    by simp [w, Fin.sum_univ_two]; norm_num⟩
  have hμ_fin := isFiniteDiscreteProbMeasure_finiteProbMeasure pts hw
  have hμ_disc := hμ_fin.isDiscreteProbMeasure; have _ := hμ_fin.isProbabilityMeasure
  have hσ_prob : IsProbabilityMeasure σ := ⟨by
    simp only [σ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hσ_supp : Measure.support σ = Set.univ := by
    have hU_supp : U.support = Set.univ := TauCeti.Probability.support_uniformSphereMeasure
    rw [Measure.support_eq_forall_isOpen]; ext θ
    simp only [Set.mem_ofPred_eq, mem_univ, iff_true]; intro V hθV hVopen
    have hmem : θ ∈ U.support := by rw [hU_supp]; trivial
    rw [Measure.support_eq_forall_isOpen (μ := U), Set.mem_ofPred_eq] at hmem
    exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
      (hmem V hθV hVopen).ne').trans_le
      (by simp only [σ, add_apply, smul_apply, smul_eq_mul]; exact le_self_add)
  have he₁_ne : (0 : EuclideanVec 2) ≠ e₁ := fun h0 ↦ by
    simpa [e₁] using congrArg (fun v : EuclideanVec 2 ↦ v 1) h0
  have hproj_0 : sliceProj θ₀ 0 = 0 := by simp
  have hproj_1 : sliceProj θ₀ e₁ = 0 := by
    rw [sliceProj_apply]; change ⟪e₀, e₁⟫ = 0; simp [e₀, e₁, EuclideanSpace.inner_single_right]
  have hatom_0 : atomMass μ 0 = 1 / 2 := by
    rw [atomMass_def, finiteProbMeasure_real_singleton pts hw.nonneg 0, Finset.sum_filter,
      Fin.sum_univ_two]; simp [pts, w, he₁_ne.symm]
  have hatom_1 : atomMass μ e₁ = 1 / 2 := by
    rw [atomMass_def, finiteProbMeasure_real_singleton pts hw.nonneg e₁, Finset.sum_filter,
      Fin.sum_univ_two]; simp [pts, w, he₁_ne]
  have hslice_0 : (thetaSlice θ₀ μ).real {0} = 1 := by
    rw [thetaSlice_def, map_finiteProbMeasure pts w (measurable_sliceProj θ₀),
      finiteProbMeasure_real_singleton _ hw.nonneg 0, Finset.sum_filter, Fin.sum_univ_two]
    simp only [Function.comp_apply, pts, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hproj_0, hproj_1, ↓reduceIte]; norm_num
  have hplan_00 : (oneDimOptPlan θ₀ μ μ).real {(0, 0)} = 1 := by
    have hΔ : Measurable (fun t : ℝ ↦ (t, t)) := by fun_prop
    rw [oneDimOptPlan_self θ₀ μ, map_measureReal_apply hΔ (measurableSet_singleton _),
      show (fun t : ℝ ↦ (t, t)) ⁻¹' {(0, 0)} = {(0 : ℝ)} by ext t; simp, hslice_0]
  have hlw : liftedWeight θ₀ μ μ 0 e₁ = 1 / 4 := by
    rw [liftedWeight_eq_uncond, hatom_0, hatom_1, hμ_disc.fiberMass_eq_thetaSlice_real θ₀ 0,
      hμ_disc.fiberMass_eq_thetaSlice_real θ₀ e₁, hproj_0, hproj_1, hslice_0, hplan_00]; norm_num
  have hplan_ne : liftedPlan θ₀ μ μ ≠ μ.map (fun x ↦ (x, x)) := fun heq ↦ by
    have hval := congrArg (fun m : Measure (EuclideanVec 2 × EuclideanVec 2) ↦ m.real {(0, e₁)}) heq
    have hΔ : Measurable (fun x : EuclideanVec 2 ↦ (x, x)) := by fun_prop
    have hpre : (fun x : EuclideanVec 2 ↦ (x, x)) ⁻¹' {(0, e₁)} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj (mem_singleton_iff.1 hx); exact he₁_ne (h1.symm.trans h2)
    change (liftedPlan θ₀ μ μ).real {(0, e₁)} = (μ.map (fun x ↦ (x, x))).real {(0, e₁)} at hval
    rw [liftedPlan_real_singleton, hlw, map_measureReal_apply hΔ (measurableSet_singleton _),
      hpre, measureReal_empty] at hval; norm_num at hval
  have hest_pos : 0 < estDist 2 σ μ μ := by
    have hfin := estEDist_ne_top_of_hasFiniteMoment two_pos σ hμ_disc hμ_disc
      (hμ_fin.hasFiniteMoment _) (hμ_fin.hasFiniteMoment _)
    have hsing_pos : 0 < estPlan σ μ μ {(0, e₁)} := by
      rw [estPlan_apply σ hμ_disc hμ_disc (measurableSet_singleton (0, e₁))]
      have hle : (2⁻¹ : ℝ≥0∞) * liftedPlan θ₀ μ μ {(0, e₁)} ≤
          ∫⁻ θ, liftedPlan θ μ μ {(0, e₁)} ∂σ := by
        simp only [σ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
        exact le_add_self
      rw [liftedPlan_singleton, hlw] at hle
      exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
        (ENNReal.ofReal_pos.2 (by norm_num)).ne').trans_le hle
    have hrpow_pos : 0 < estEDist 2 σ μ μ ^ (2 : ℝ) := by
      rw [estEDist_rpow two_pos]
      have hed : 0 < edist (0 : EuclideanVec 2) e₁ ^ (2 : ℝ) :=
        ENNReal.rpow_pos (edist_pos.2 he₁_ne) (edist_ne_top 0 e₁)
      exact (ENNReal.mul_pos hed.ne' hsing_pos.ne').trans_le <|
        (lintegral_singleton (fun z : EuclideanVec 2 × EuclideanVec 2 ↦ edist z.1 z.2 ^ (2 : ℝ))
          (0, e₁)).symm.trans_le (setLIntegral_le_lintegral _ _)
    rw [estDist_def]
    exact ENNReal.toReal_pos (fun h0 ↦
      lt_irrefl (0 : ℝ≥0∞) (by rwa [h0, ENNReal.zero_rpow_of_pos two_pos] at hrpow_pos)) hfin
  exact ⟨σ, θ₀, μ, hσ_prob, hσ_supp, hμ_fin, hplan_ne, hest_pos⟩

end Papers.arxiv_2410_12176
