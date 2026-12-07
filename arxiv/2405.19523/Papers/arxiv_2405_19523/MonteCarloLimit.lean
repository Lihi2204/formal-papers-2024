module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v3), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.GibbsModels
public import Papers.arxiv_2405_19523.PPLExpectation
public import Papers.arxiv_2405_19523.ConvergenceInProb
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

import PaperLib.Probability.Moments.ConditionalCovariance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Monte-Carlo Cross-Validation Limit (Theorem 2 and Corollary 1)

Formalization of Section 3 Theorem 2 (`\label{thm:TF}`) and Corollary 1
(`\label{cor:ConditionsThm}`) of Jansson–Cronie (`arXiv:2405.19523v3`), proving convergence in
probability of scaled Monte-Carlo CV errors (`p_k = 1 / √k`) to the Takacs–Fiksel innovation
error, plus the Poisson–Bernoulli witness `bernoulliThinningCV` and Gibbs/hard-core bounds.

## Main declarations

- `mcRetentionProb`, `thinConfigByMarks`, `bernoulliThinningLaw`, `IsMonteCarloCV`,
  `measurable_train_of_isCVSplit`, `measurable_eraseSet_pair`, `measurable_configWindowSum_prod`
- `mcAvgPredError`, `tendstoInMeasure_mcAvgPredError_innovationError` (Theorem 2)
- `bernoulliThinningCV`, `gibbsCondIntensity_bounded_and_pos`, `gibbs_quotInt_and_zero`,
  `powerTestFun_pplCompensator_bounded_of_lower`, `tendstoInMeasure_mcAvgPredError_gibbs`,
  `hardCoreCondIntensity_powerTestFun_unbounded`, `truncatedTestFun` (Witness & Corollary 1)

## Source correspondence & errata

- `main.tex` (`arXiv:2405.19523v3`), Section 3 (`\label{thm:TF}`,
  `\label{cor:ConditionsThm}`) and Appendix A.1.1 (`\label{s:proofTF}`, `\label{s:proofCor}`).
- Theorem 2 (`main.tex:714-730`) requires `X` finite a.s. (used implicitly at `2061-2065`);
  Corollary 1 (`main.tex:763-770, 3322-3328`) needs a uniform positive lower bound on the
  test-function denominator (or $\alpha = 0$) because $p_k = 1/\sqrt{k} \to 0$.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 1. Measurability bridges, Bernoulli thinning law, and Monte-Carlo CV predicate -/

section MonteCarloSetup

/-- Thinning a point configuration `x` by Boolean marks `b : x.pts → Bool`, retaining points with
`b ⟨u, h⟩ = true`. -/
def thinConfigByMarks {S : Type*} [Bornology S] (x : PointConfig S) (b : x.pts → Bool) :
    PointConfig S := x.window {u | ∃ h : u ∈ x.pts, b ⟨u, h⟩ = true}

/-- Defining equation for `thinConfigByMarks`. -/
theorem thinConfigByMarks_def {S : Type*} [Bornology S] (x : PointConfig S) (b : x.pts → Bool) :
    thinConfigByMarks x b = x.window {u | ∃ h : u ∈ x.pts, b ⟨u, h⟩ = true} := (rfl)

/-- Underlying point set of `thinConfigByMarks x b`. -/
@[simp, grind =]
theorem pts_thinConfigByMarks {S : Type*} [Bornology S] (x : PointConfig S) (b : x.pts → Bool) :
    (thinConfigByMarks x b).pts = {u | ∃ h : u ∈ x.pts, b ⟨u, h⟩ = true} := by
  rw [thinConfigByMarks_def, PointConfig.pts_window]; ext u
  simp only [mem_inter_iff, mem_ofPred_eq]; exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h, hb⟩ ↦ ⟨h, h, hb⟩⟩

/-- Membership characterization for `thinConfigByMarks x b`. -/
@[grind =]
theorem mem_pts_thinConfigByMarks {S : Type*} [Bornology S] (x : PointConfig S)
    (b : x.pts → Bool) {u : S} :
    u ∈ (thinConfigByMarks x b).pts ↔ ∃ h : u ∈ x.pts, b ⟨u, h⟩ = true := by
  rw [pts_thinConfigByMarks, mem_ofPred_eq]

/-- Every thinned configuration `thinConfigByMarks x b` is contained in `x.pts`. -/
theorem pts_thinConfigByMarks_subset {S : Type*} [Bornology S] (x : PointConfig S)
    (b : x.pts → Bool) : (thinConfigByMarks x b).pts ⊆ x.pts :=
  fun _ hu ↦ ((mem_pts_thinConfigByMarks x b).mp hu).1

/-- Independent Bernoulli($p$) thinning law on `PointConfig S` given configuration `x`: when
`x.pts` is finite, pushes forward `Measure.pi (fun _ : x.pts ↦ bernoulliMeasure true false p)`
along `thinConfigByMarks x`; otherwise returns `Measure.dirac PointConfig.empty`. -/
def bernoulliThinningLaw {S : Type*} [Bornology S] [MeasurableSpace S] (x : PointConfig S)
    (p : unitInterval) : Measure (PointConfig S) := by
  classical
  exact if hx : x.pts.Finite then let _ : Fintype x.pts := hx.fintype
    (Measure.pi fun _ : x.pts ↦ bernoulliMeasure true false p).map (thinConfigByMarks x)
  else Measure.dirac PointConfig.empty

/-- Defining equation for `bernoulliThinningLaw`. -/
theorem bernoulliThinningLaw_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (x : PointConfig S) (p : unitInterval) : bernoulliThinningLaw x p = by
      classical
      exact if hx : x.pts.Finite then let _ : Fintype x.pts := hx.fintype
        (Measure.pi fun _ : x.pts ↦ bernoulliMeasure true false p).map (thinConfigByMarks x)
      else Measure.dirac PointConfig.empty := (rfl)

/-- For finite `x.pts` with any `[Fintype x.pts]`, `bernoulliThinningLaw x p` is the pushforward
of `Measure.pi (fun _ : x.pts ↦ bernoulliMeasure true false p)` along `thinConfigByMarks x`. -/
theorem bernoulliThinningLaw_of_finite {S : Type*} [Bornology S] [MeasurableSpace S]
    (x : PointConfig S) (p : unitInterval) (hx : x.pts.Finite) [I : Fintype x.pts] :
    bernoulliThinningLaw x p =
      (Measure.pi fun _ : x.pts ↦ bernoulliMeasure true false p).map (thinConfigByMarks x) := by
  classical
  rw [bernoulliThinningLaw_def]; split_ifs; cases Subsingleton.elim hx.fintype I; rfl

private lemma measurableSingletonClass_pi_of_finite {ι α : Type*} [Finite ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) :=
  ⟨fun b ↦ (show ({b} : Set (ι → α)) = Set.univ.pi fun i ↦ {b i} by ext c; simp [funext_iff]) ▸
    MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _⟩

private lemma measurable_thinConfigByMarks_of_finite {S : Type*} [Bornology S]
    [MeasurableSpace S] {x : PointConfig S} (hx : x.pts.Finite) :
    Measurable (thinConfigByMarks x) := by
  have _ : Finite x.pts := hx.to_subtype
  have _ : MeasurableSingletonClass (x.pts → Bool) := measurableSingletonClass_pi_of_finite
  exact fun _ _ ↦ (Set.toFinite _).measurableSet

/-- `bernoulliThinningLaw x p` is always a probability measure on `PointConfig S`. -/
instance instIsProbabilityMeasureBernoulliThinningLaw {S : Type*} [Bornology S]
    [MeasurableSpace S] (x : PointConfig S) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliThinningLaw x p) := by
  classical
  by_cases hx : x.pts.Finite
  · let _ : Fintype x.pts := hx.fintype; rw [bernoulliThinningLaw_of_finite x p hx]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_thinConfigByMarks_of_finite hx).aemeasurable).mpr inferInstance
  · rw [bernoulliThinningLaw_def]; split_ifs; infer_instance

/-- **Monte-Carlo cross-validation predicate** (`\label{thm:TF}`): for every fold count `k` and
index `i : Fin k`, `(X_T k i, X_V k i)` is a valid CV split of `X`, `X_V k i` is measurable, and
conditionally on `X`, the validation folds `(X_V k 0, ..., X_V k (k - 1))` have law equal to `k`
independent `bernoulliThinningLaw (X ω) (p k)` thinnings. -/
def IsMonteCarloCV {Ω S : Type*} [MeasurableSpace Ω] [Bornology S] [MeasurableSpace S]
    (P : Measure Ω) (X : Ω → PointConfig S) (p : ℕ → unitInterval)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S) : Prop :=
  (∀ k (i : Fin k) ω, IsCVSplit (X ω) ⟨X_T k i ω, X_V k i ω⟩) ∧
  (∀ k i, Measurable (X_V k i)) ∧
  ∀ k (g : PointConfig S → (Fin k → PointConfig S) → ℝ),
    Measurable (Function.uncurry g) → (∃ C, ∀ x v, |g x v| ≤ C) →
    P[fun ω ↦ g (X ω) (fun i ↦ X_V k i ω) | trainSigma X] =ᵐ[P]
      fun ω ↦ ∫ v, g (X ω) v ∂(Measure.pi fun _ : Fin k ↦ bernoulliThinningLaw (X ω) (p k))

/-- Defining equation for `IsMonteCarloCV`. -/
theorem isMonteCarloCV_def {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] (P : Measure Ω) (X : Ω → PointConfig S) (p : ℕ → unitInterval)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S) : IsMonteCarloCV P X p X_T X_V =
      ((∀ k (i : Fin k) ω, IsCVSplit (X ω) ⟨X_T k i ω, X_V k i ω⟩) ∧
      (∀ k i, Measurable (X_V k i)) ∧ ∀ k (g : PointConfig S → (Fin k → PointConfig S) → ℝ),
        Measurable (Function.uncurry g) → (∃ C, ∀ x v, |g x v| ≤ C) →
        P[fun ω ↦ g (X ω) (fun i ↦ X_V k i ω) | trainSigma X] =ᵐ[P] fun ω ↦
          ∫ v, g (X ω) v ∂(Measure.pi fun _ : Fin k ↦ bernoulliThinningLaw (X ω) (p k))) := (rfl)

/-- Unfolding equivalence for `IsMonteCarloCV`. -/
@[simp, grind =]
theorem isMonteCarloCV_iff {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] {P : Measure Ω} {X : Ω → PointConfig S} {p : ℕ → unitInterval}
    {X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S} : IsMonteCarloCV P X p X_T X_V ↔
      (∀ k (i : Fin k) ω, IsCVSplit (X ω) ⟨X_T k i ω, X_V k i ω⟩) ∧
      (∀ k i, Measurable (X_V k i)) ∧ ∀ k (g : PointConfig S → (Fin k → PointConfig S) → ℝ),
        Measurable (Function.uncurry g) → (∃ C, ∀ x v, |g x v| ≤ C) →
        P[fun ω ↦ g (X ω) (fun i ↦ X_V k i ω) | trainSigma X] =ᵐ[P] fun ω ↦
          ∫ v, g (X ω) v ∂(Measure.pi fun _ : Fin k ↦ bernoulliThinningLaw (X ω) (p k)) := Iff.rfl

/-- Any cross-validation training configuration `X_T` paired with measurable `(X, X_V)` via
`IsCVSplit` is measurable. -/
theorem measurable_train_of_isCVSplit {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] {X X_T X_V : Ω → PointConfig S} (hX : Measurable X)
    (hXV : Measurable X_V) (hSplit : ∀ ω, IsCVSplit (X ω) ⟨X_T ω, X_V ω⟩) :
    Measurable X_T := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  rw [show (fun ω ↦ ((X_T ω).pts ∩ Λ).ncard) =
      fun ω ↦ ((X ω).pts ∩ Λ).ncard - ((X_V ω).pts ∩ Λ).ncard from funext fun ω ↦ by
    obtain ⟨hsub, htr⟩ := (isCVSplit_iff).mp (hSplit ω); dsimp only at hsub htr
    rw [show (X_T ω).pts ∩ Λ = ((X ω).pts ∩ Λ) \ ((X_V ω).pts ∩ Λ) from by
      rw [htr, PointConfig.pts_eraseSet]; ext u; simp only [mem_inter_iff, Set.mem_sdiff]; tauto]
    exact Set.ncard_sdiff' (inter_subset_inter_left Λ hsub) ((X ω).finite_inter hΛb)]
  exact ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp hX).sub
    ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp hXV)

private lemma measurable_ncard_inter_pred {X S : Type*} [MeasurableSpace X] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {D : Set S} (hDb : IsBounded D) (hDm : MeasurableSet D)
    {P : Set (X × S)} (hPm : MeasurableSet P) :
    Measurable fun q : X × PointConfig S ↦ ((q.2.pts ∩ D) ∩ {u | (q.1, u) ∈ P}).ncard := by
  rw [show (fun q : X × PointConfig S ↦ ((q.2.pts ∩ D) ∩ {u | (q.1, u) ∈ P}).ncard) =
      fun q ↦ ⌊(∑' y : ↑(q.2.pts ∩ D), P.indicator (1 : X × S → ℝ≥0∞) (q.1, y.1)).toNNReal⌋₊
      from by
    ext ⟨a, x⟩; classical
    have _ : Fintype ↑(x.pts ∩ D) := (x.finite_inter hDb).fintype
    let fs : Finset ↑(x.pts ∩ D) := Finset.univ.filter fun y ↦ (a, y.1) ∈ P
    have hset : (x.pts ∩ D) ∩ {u | (a, u) ∈ P} = Subtype.val '' (fs : Set ↑(x.pts ∩ D)) := by
      ext u; simp only [fs, mem_inter_iff, mem_ofPred_eq, mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun ⟨hu, hp⟩ ↦ ⟨u, hu, hp, rfl⟩, fun ⟨v, hv, hp, hvu⟩ ↦ hvu ▸ ⟨hv, hp⟩⟩
    have hsum : (∑ y : ↑(x.pts ∩ D), P.indicator (1 : X × S → ℝ≥0∞) (a, y.1)) =
        ((∑ y : ↑(x.pts ∩ D), if (a, y.1) ∈ P then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) := by
      push_cast; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : (a, y.1) ∈ P <;> simp [hy]
    rw [tsum_fintype, hset, Subtype.val_injective.injOn.ncard_image, Set.ncard_coe_finset,
      Finset.card_filter, hsum, ENNReal.toNNReal_natCast, Nat.floor_natCast]]
  exact (Nat.measurable_floor.comp ENNReal.measurable_toNNReal).comp
    (measurable_tsum_window_prod hDb hDm (measurable_one.indicator hPm))

/-- Set subtraction `(p.1, p.2) ↦ p.1.eraseSet p.2.pts` is jointly measurable on
`PointConfig S × PointConfig S`. -/
theorem measurable_eraseSet_pair {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable fun p : PointConfig S × PointConfig S ↦ p.1.eraseSet p.2.pts := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  let E : Set (PointConfig S × S) := {q | q.2 ∉ q.1.pts}
  rw [show (fun p : PointConfig S × PointConfig S ↦ ((p.1.eraseSet p.2.pts).pts ∩ Λ).ncard) =
      (fun q : PointConfig S × PointConfig S ↦ ((q.2.pts ∩ Λ) ∩ {u | (q.1, u) ∈ E}).ncard) ∘
        Prod.swap from by
    ext ⟨x, y⟩; congr 1; ext u; simp [E, PointConfig.pts_eraseSet, mem_inter_iff, Set.mem_sdiff]
    tauto]
  exact (measurable_ncard_inter_pred hΛb hΛm
    ((measurableSet_mem_pts.preimage measurable_swap).compl)).comp measurable_swap

/-- Joint measurability of bounded-window configuration sums
`(a, z) ↦ configWindowSum A z (fun u ↦ F (a, u))` on `X × PointConfig S`. -/
theorem measurable_configWindowSum_prod {X S : Type*} [MeasurableSpace X] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    {F : X × S → ℝ} (hF : Measurable F) :
    Measurable fun p : X × PointConfig S ↦ configWindowSum A p.2 (fun u ↦ F (p.1, u)) := by
  rw [show (fun p : X × PointConfig S ↦ configWindowSum A p.2 (fun u ↦ F (p.1, u))) =
      fun p ↦ (∑' y : ↑(p.2.pts ∩ A), ENNReal.ofReal (F (p.1, y.1))).toReal -
        (∑' y : ↑(p.2.pts ∩ A), ENNReal.ofReal (-F (p.1, y.1))).toReal from by
    ext ⟨a, z⟩; have _ : Fintype ↑(z.pts ∩ A) := (z.finite_inter hAb).fintype
    rw [configWindowSum_def, tsum_fintype, tsum_fintype, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      exact (max_zero_sub_max_neg_zero_eq_self (F (a, y.1))).symm]
  exact (ENNReal.measurable_toReal.comp
      (measurable_tsum_window_prod hAb hAm (ENNReal.measurable_ofReal.comp hF))).sub
    (ENNReal.measurable_toReal.comp
      (measurable_tsum_window_prod hAb hAm (ENNReal.measurable_ofReal.comp hF.neg)))

end MonteCarloSetup

/-! ### 2. Monte-Carlo Cross-Validation Limit (Theorem 2, `\label{thm:TF}`) -/

section MonteCarloLimitTheorem

private lemma tendsto_mcRetentionProb_zero :
    Tendsto (fun k : ℕ ↦ (mcRetentionProb k : ℝ)) atTop (𝓝 0) :=
  (by simpa [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) :
    Tendsto (fun k : ℕ ↦ 1 / Real.sqrt k) atTop (𝓝 0)).congr'
    (by filter_upwards [eventually_ge_atTop 1] with k hk; exact (mcRetentionProb_coe k hk).symm)

private lemma tendstoInMeasure_of_sub_decomp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {f Δ₁ Δ₂ : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (heq : ∀ k, 1 ≤ k → ∀ ω, f k ω - g ω = Δ₁ k ω - Δ₂ k ω)
    (h1 : TendstoInMeasure P Δ₁ atTop (fun _ ↦ (0 : ℝ)))
    (h2 : TendstoInMeasure P Δ₂ atTop (fun _ ↦ (0 : ℝ))) : TendstoInMeasure P f atTop g := by
  rw [tendstoInMeasure_iff_dist] at h1 h2 ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (h1 (ε / 2) (half_pos hε)).add (h2 (ε / 2) (half_pos hε)))
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  rw [mem_ofPred_eq, Real.dist_eq, heq k hk ω] at hω; by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot
  linarith [abs_sub (Δ₁ k ω) (Δ₂ k ω)]

private lemma tendstoInMeasure_zero_of_tendsto_integral_min_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : ℕ → Ω → ℝ)
    (hf : ∀ k, AEStronglyMeasurable (f k) P)
    (hlim : Tendsto (fun k ↦ ∫ ω, min 1 |f k ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop (fun _ ↦ (0 : ℝ)) := by
  let f' : ℕ → Ω → ℝ := fun k ω ↦ min 1 |f k ω|
  have hf' : ∀ k, AEStronglyMeasurable (f' k) P :=
    fun k ↦ (continuous_const.min continuous_abs).comp_aestronglyMeasurable (hf k)
  have hm := tendstoInMeasure_of_tendsto_integral_abs (g := fun _ ↦ (0 : ℝ))
    (Eventually.of_forall fun k ↦ (Integrable.of_bound (hf' k) 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
      exact min_le_left _ _)).sub (integrable_const 0))
    (hlim.congr fun k ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [f']; rw [sub_zero]
      exact (abs_of_nonneg (le_min zero_le_one (abs_nonneg (f k ω)))).symm))
  rw [tendstoInMeasure_iff_dist] at hm ⊢; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hm (min 1 ε) (lt_min zero_lt_one hε)) (Eventually.of_forall fun _ ↦ bot_le)
    (Eventually.of_forall fun k ↦ measure_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, f'] at hω ⊢
  rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg (f k ω)))]
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans hω)

private lemma integral_abs_le_sqrt_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf1 : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    ∫ x, |f x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  let c : ℝ := ∫ x, |f x| ∂μ
  have hnonneg : 0 ≤ ∫ x, (|f x| - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin : Integrable (fun x ↦ 2 * c * |f x|) μ := hf1.abs.const_mul _
  have hsub_int : Integrable (fun x ↦ f x ^ 2 - 2 * c * |f x|) μ := hf2.sub hlin
  rw [show (fun x ↦ (|f x| - c) ^ 2) = fun x ↦ (f x ^ 2 - 2 * c * |f x|) + c ^ 2 from
      funext fun x ↦ by rw [sub_sq, sq_abs]; ring,
    integral_add hsub_int (integrable_const _), integral_sub hf2 hlin,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnonneg
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma measurable_of_finite {α β : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma integrable_of_finite_space {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {μ : Measure α} [IsFiniteMeasure μ] (f : α → ℝ) :
    Integrable f μ := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  by_cases hne : Nonempty α
  · exact Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun a ↦ |f a|)
      (Eventually.of_forall fun a ↦ Finset.le_sup' (fun b ↦ |f b|) (Finset.mem_univ a))
  · exact Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable 0
      (Eventually.of_forall fun a ↦ False.elim (hne ⟨a⟩))

private def delta1Fun {S : Type*} [Bornology S] (h : S → PointConfig S → ℝ)
    (p : ℕ → unitInterval) (A : Set S) (k : ℕ) (x : PointConfig S)
    (v : Fin k → PointConfig S) : ℝ :=
  (p k : ℝ) * ∑ i : Fin k, configWindowSum A (v i) (fun u ↦ h u (x.eraseSet (v i).pts)) -
    configWindowSum A x (fun u ↦ h u (x.erasePt u))

private lemma measurable_delta1Fun {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {h : S → PointConfig S → ℝ}
    (hHMeas : Measurable (Function.uncurry h)) {A : Set S} (hAb : IsBounded A)
    (hAm : MeasurableSet A) (p : ℕ → unitInterval) (k : ℕ) :
    Measurable (Function.uncurry (delta1Fun h p A k)) :=
  ((Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_configWindowSum_prod hAb hAm (hHMeas.comp measurable_swap)).comp
      ((measurable_eraseSet_pair.comp (measurable_fst.prodMk
        ((measurable_pi_apply i).comp measurable_snd))).prodMk
        ((measurable_pi_apply i).comp measurable_snd))).const_mul _).sub
    ((measurable_configWindowSum_prod hAb hAm
      (hHMeas.comp (measurable_snd.prodMk (measurable_erasePt_pair.comp measurable_swap)))).comp
      (measurable_fst.prodMk measurable_fst))

private lemma delta1_bernoulli_integral_le {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {h : S → PointConfig S → ℝ}
    (hHMeas : Measurable (Function.uncurry h)) (M_h : ℝ) (hHBdd : ∀ u y, |h u y| ≤ M_h)
    {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    {x : PointConfig S} (hx : x.pts.Finite) {k : ℕ} (hk : 1 ≤ k) :
    ∫ v, min 1 |delta1Fun h mcRetentionProb A k x v|
        ∂(Measure.pi fun _ : Fin k ↦ bernoulliThinningLaw x (mcRetentionProb k)) ≤
      (max M_h 0) * (x.pts.ncard : ℝ) * Real.sqrt (mcRetentionProb k : ℝ) +
        2 * (max M_h 0) * (x.pts.ncard : ℝ) ^ 2 * (mcRetentionProb k : ℝ) := by
  classical
  let _ : Fintype x.pts := hx.fintype
  have _ : MeasurableSingletonClass (x.pts → Bool) := measurableSingletonClass_pi_of_finite
  have _ : MeasurableSingletonClass (Fin k → x.pts → Bool) :=
    measurableSingletonClass_pi_of_finite
  let p : ℝ := (mcRetentionProb k : ℝ); let M : ℝ := max M_h 0
  have hp0 : 0 ≤ p := unitInterval.nonneg _; have hM0 : 0 ≤ M := le_max_right M_h 0
  have hH' : ∀ u y, |h u y| ≤ M := fun u y ↦ (hHBdd u y).trans (le_max_left M_h 0)
  let νb : Measure (x.pts → Bool) :=
    Measure.pi fun _ : x.pts ↦ bernoulliMeasure true false (mcRetentionProb k)
  let μb : Measure (Fin k → x.pts → Bool) := Measure.pi fun _ : Fin k ↦ νb
  let φ : (Fin k → x.pts → Bool) → (Fin k → PointConfig S) := fun b i ↦ thinConfigByMarks x (b i)
  have hlaw : (Measure.pi fun _ : Fin k ↦ bernoulliThinningLaw x (mcRetentionProb k)) =
      μb.map φ := by
    simp_rw [bernoulliThinningLaw_of_finite x (mcRetentionProb k) hx]
    have _ : ∀ _ : Fin k, SigmaFinite (νb.map (thinConfigByMarks x)) := fun _ ↦ inferInstance
    exact (Measure.pi_map_pi (f := fun _ : Fin k ↦ thinConfigByMarks x)
      fun _ ↦ (measurable_thinConfigByMarks_of_finite hx).aemeasurable).symm
  have hφ_meas : Measurable φ := Measurable.of_eval fun i ↦
    (measurable_thinConfigByMarks_of_finite hx).comp (measurable_pi_apply i)
  have hf_meas : Measurable fun v ↦ min (1 : ℝ) |delta1Fun h mcRetentionProb A k x v| :=
    measurable_const.min (continuous_abs.measurable.comp ((measurable_delta1Fun hHMeas hAb hAm
      mcRetentionProb k).comp (measurable_const.prodMk measurable_id)))
  rw [hlaw, integral_map hφ_meas.aemeasurable hf_meas.aestronglyMeasurable]
  let U_A : Finset x.pts := Finset.univ.filter fun u ↦ u.1 ∈ A
  have hnc : Fintype.card x.pts = x.pts.ncard :=
    (Nat.card_eq_fintype_card (α := x.pts)).symm.trans (Nat.card_coe_set_eq x.pts)
  have hUA_card : (U_A.card : ℝ) ≤ (x.pts.ncard : ℝ) :=
    by exact_mod_cast (Finset.card_le_univ U_A).trans_eq hnc
  have hsum_x (F : S → ℝ) : configWindowSum A x F = ∑ u ∈ U_A, F u.1 := by
    rw [configWindowSum_eq_sum_windowFinset hAb, show x.windowFinset hAb = U_A.image Subtype.val
      from by
        ext z; simp only [PointConfig.mem_windowFinset, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Subtype.exists, U_A]
        exact ⟨fun ⟨hzx, hzA⟩ ↦ ⟨z, hzx, hzA, rfl⟩, fun ⟨u, hu, huA, huz⟩ ↦ huz ▸ ⟨hu, huA⟩⟩,
      Finset.sum_image (fun a _ c _ hac ↦ Subtype.ext hac)]
  have hsum_thin (b : Fin k → x.pts → Bool) (i : Fin k) (F : S → ℝ) :
      configWindowSum A (thinConfigByMarks x (b i)) F = ∑ u ∈ U_A, if b i u = true then F u.1
        else 0 := by
    rw [configWindowSum_eq_sum_windowFinset hAb, show (thinConfigByMarks x (b i)).windowFinset
        hAb = (U_A.filter fun u ↦ b i u = true).image Subtype.val from by
      ext z; simp only [PointConfig.mem_windowFinset, mem_pts_thinConfigByMarks, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists, U_A]
      exact ⟨fun ⟨⟨hzx, hbz⟩, hzA⟩ ↦ ⟨z, hzx, ⟨hzA, hbz⟩, rfl⟩,
        fun ⟨u, hu, ⟨huA, hbu⟩, huz⟩ ↦ huz ▸ ⟨⟨hu, hbu⟩, huA⟩⟩,
      Finset.sum_image (fun a _ c _ hac ↦ Subtype.ext hac), Finset.sum_filter]
  let ind : (Fin k → x.pts → Bool) → Fin k → x.pts → ℝ :=
    fun b i u ↦ if b i u = true then 1 else 0
  let A_term : (Fin k → x.pts → Bool) → ℝ := fun b ↦
    ∑ u ∈ U_A, (p * (∑ i : Fin k, ind b i u) - 1) * h u.1 (x.erasePt u.1)
  let B_term : (Fin k → x.pts → Bool) → ℝ := fun b ↦
    ∑ u ∈ U_A, p * ∑ i : Fin k, if b i u = true then
      h u.1 (x.eraseSet (thinConfigByMarks x (b i)).pts) - h u.1 (x.erasePt u.1) else 0
  have hsplit (b : Fin k → x.pts → Bool) :
      delta1Fun h mcRetentionProb A k x (φ b) = A_term b + B_term b := by
    simp only [delta1Fun, φ, hsum_x, hsum_thin, A_term, B_term, ind]
    rw [show (mcRetentionProb k : ℝ) = p from rfl, Finset.sum_comm]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show (∑ i : Fin k, p * if b i u = true then
          h u.1 (x.eraseSet (thinConfigByMarks x (b i)).pts) else 0) =
        (∑ i : Fin k, p * if b i u = true then (1 : ℝ) else 0) * h u.1 (x.erasePt u.1) +
        ∑ i : Fin k, p * if b i u = true then
          h u.1 (x.eraseSet (thinConfigByMarks x (b i)).pts) - h u.1 (x.erasePt u.1) else 0
        from by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hbu : b i u = true <;> simp [hbu, mul_sub, mul_one]]
    ring
  have hstep1 : ∫ b, min 1 |delta1Fun h mcRetentionProb A k x (φ b)| ∂μb ≤
      (∫ b, |A_term b| ∂μb) + (∫ b, |B_term b| ∂μb) := by
    rw [← integral_add (integrable_of_finite_space _) (integrable_of_finite_space _)]
    exact integral_mono (integrable_of_finite_space _) ((integrable_of_finite_space _).add
      (integrable_of_finite_space _))
      fun b ↦ (min_le_right (1 : ℝ) _).trans ((congrArg abs (hsplit b)).trans_le (abs_add_le _ _))
  have hbern (u : x.pts) (f : Bool → ℝ) :
      ∫ m : x.pts → Bool, f (m u) ∂νb = p * f true + (1 - p) * f false := by
    rw [integral_comp_eval (μ := fun _ : x.pts ↦ bernoulliMeasure true false (mcRetentionProb k))
      (i := u) (measurable_of_finite f).aestronglyMeasurable, integral_bernoulliMeasure]
    simp [smul_eq_mul, p]
  have hA_bound : ∫ b, |A_term b| ∂μb ≤ M * (x.pts.ncard : ℝ) * Real.sqrt p := by
    have hsum_int : ∫ b, |A_term b| ∂μb ≤
        ∑ u ∈ U_A, M * ∫ b, |p * (∑ i : Fin k, ind b i u) - 1| ∂μb := by
      have hpt (b : Fin k → x.pts → Bool) :
          |A_term b| ≤ ∑ u ∈ U_A, M * |p * (∑ i : Fin k, ind b i u) - 1| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ by
          rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hH' u.1 _) (abs_nonneg _))
      refine (integral_mono (integrable_of_finite_space _)
        (integrable_finsetSum U_A fun _ _ ↦ integrable_of_finite_space _) hpt).trans_eq ?_
      rw [integral_finsetSum U_A fun _ _ ↦ integrable_of_finite_space _]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul M _
    have h_u_bound (u : x.pts) : ∫ b, |p * (∑ i : Fin k, ind b i u) - 1| ∂μb ≤ Real.sqrt p := by
      let wBool : Bool → ℝ := fun z ↦ (if z = true then (1 : ℝ) else 0) - p
      let W : Fin k → (Fin k → x.pts → Bool) → ℝ := fun i b ↦ wBool (b i u)
      have hW_eq (b) : p * (∑ i : Fin k, ind b i u) - 1 = p * ∑ i : Fin k, W i b := by
        simp only [W, wBool, ind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]; linarith [(show p * ((k : ℝ) * p) = (k : ℝ) * (mcRetentionProb k : ℝ) ^ 2
          by dsimp [p]; ring).trans (mul_sq_mcRetentionProb k hk)]
      have hmean (i : Fin k) : ∫ b, W i b ∂μb = 0 := by
        dsimp only [μb, W]; rw [integral_comp_eval (μ := fun _ : Fin k ↦ νb) (i := i)
          (measurable_of_finite fun m ↦ wBool (m u)).aestronglyMeasurable, hbern u wBool]
        simp [wBool]; ring
      have hvar (i : Fin k) : ∫ b, W i b * W i b ∂μb = p * (1 - p) := by
        dsimp only [μb, W]; rw [integral_comp_eval (μ := fun _ : Fin k ↦ νb) (i := i)
          (measurable_of_finite fun m ↦ wBool (m u) * wBool (m u)).aestronglyMeasurable,
          hbern u fun z ↦ wBool z * wBool z]; simp [wBool]; ring
      have hindep : iIndepFun W μb := iIndepFun_pi (X := fun _ m ↦ wBool (m u))
        (μ := fun _ : Fin k ↦ νb) fun _ ↦ (measurable_of_finite _).aemeasurable
      have hL2 : ∫ b, (p * (∑ i : Fin k, ind b i u) - 1) ^ 2 ∂μb ≤ p := by
        simp_rw [hW_eq, fun b ↦ show (p * ∑ i : Fin k, W i b) ^ 2 =
            p ^ 2 * ∑ i : Fin k, ∑ j : Fin k, W i b * W j b from by
          rw [mul_pow]; congr 1; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦
          integrable_of_finite_space _]
        have hinner (i : Fin k) : ∫ b, (∑ j : Fin k, W i b * W j b) ∂μb = p * (1 - p) := by
          rw [integral_finsetSum Finset.univ (fun _ _ ↦ integrable_of_finite_space _),
            Finset.sum_eq_single i (fun j _ hji ↦ by
              rw [(hindep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
                (measurable_of_finite _).aestronglyMeasurable
                (measurable_of_finite _).aestronglyMeasurable, hmean i, hmean j, mul_zero])
              (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; exact hvar i
        rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        exact (show p ^ 2 * ((k : ℝ) * (p * (1 - p))) = ((k : ℝ) * (mcRetentionProb k : ℝ) ^ 2) *
            (p * (1 - p)) by dsimp [p]; ring).trans_le (by
          rw [mul_sq_mcRetentionProb k hk, one_mul]
          exact mul_le_of_le_one_right hp0 (by linarith))
      exact (integral_abs_le_sqrt_integral_sq (μ := μb) (integrable_of_finite_space _)
        (integrable_of_finite_space _)).trans (Real.sqrt_le_sqrt hL2)
    exact (hsum_int.trans (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (h_u_bound u)
      hM0)).trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact (show (U_A.card : ℝ) *
      (M * Real.sqrt p) = M * (U_A.card : ℝ) * Real.sqrt p by ring).trans_le (by gcongr))
  have hB_bound : ∫ b, |B_term b| ∂μb ≤ 2 * M * (x.pts.ncard : ℝ) ^ 2 * p := by
    let pairInd : (Fin k → x.pts → Bool) → Fin k → x.pts → x.pts → ℝ := fun b i u y ↦
      (if b i u = true then (1 : ℝ) else 0) * (if b i y = true then (1 : ℝ) else 0)
    have hpt_inner (b : Fin k → x.pts → Bool) (u : x.pts) (i : Fin k) :
        |if b i u = true then h u.1 (x.eraseSet (thinConfigByMarks x (b i)).pts) -
          h u.1 (x.erasePt u.1) else 0| ≤
          (2 * M) * ∑ y ∈ Finset.univ.erase u, pairInd b i u y := by
      have hrhs0 : 0 ≤ (2 * M) * ∑ y ∈ Finset.univ.erase u, pairInd b i u y :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ by dsimp [pairInd]; positivity)
      by_cases hbu : b i u = true
      · by_cases hother : ∃ y : x.pts, y ≠ u ∧ b i y = true
        · obtain ⟨y₀, hy₀_ne, hy₀_b⟩ := hother
          have hdiff : |h u.1 (x.eraseSet (thinConfigByMarks x (b i)).pts) -
              h u.1 (x.erasePt u.1)| ≤ 2 * M :=
            (abs_sub _ _).trans ((add_le_add (hH' _ _) (hH' _ _)).trans_eq (two_mul M).symm)
          have hsum_ge : 1 ≤ ∑ y ∈ Finset.univ.erase u, pairInd b i u y :=
            (by simp [pairInd, hbu, hy₀_b] : (1 : ℝ) = pairInd b i u y₀).trans_le
              (Finset.single_le_sum (fun y _ ↦ by dsimp only [pairInd]; positivity)
                (Finset.mem_erase.mpr ⟨hy₀_ne, Finset.mem_univ _⟩))
          simpa [hbu] using hdiff.trans (le_mul_of_one_le_right (by positivity) hsum_ge)
        · push Not at hother
          have hset_eq : (thinConfigByMarks x (b i)).pts = {u.1} := by
            ext z; simp only [mem_pts_thinConfigByMarks, mem_singleton_iff]
            exact ⟨fun ⟨hz, hbz⟩ ↦ by_contra fun hne ↦ absurd hbz
              (hother ⟨z, hz⟩ fun hc ↦ hne (congrArg Subtype.val hc)), fun hzu ↦ hzu ▸ ⟨u.2, hbu⟩⟩
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hbu hc, hset_eq,
            PointConfig.eraseSet_singleton, sub_self, abs_zero]; exact hrhs0
      · simpa [hbu] using hrhs0
    have hpair_int (i : Fin k) {u y : x.pts} (hyu : y ≠ u) :
        ∫ b, pairInd b i u y ∂μb = p ^ 2 := by
      have hcoord_indep : iIndepFun (fun (v : x.pts) (m : x.pts → Bool) ↦
          if m v = true then (1 : ℝ) else 0) νb := iIndepFun_pi
        (X := fun _ z ↦ if z = true then (1 : ℝ) else 0) (μ := fun _ : x.pts ↦ bernoulliMeasure
          true false (mcRetentionProb k)) fun _ ↦ (measurable_of_finite _).aemeasurable
      have h_single (v : x.pts) : ∫ m : x.pts → Bool, (if m v = true then (1 : ℝ) else 0) ∂νb =
          p := by rw [hbern v (fun z : Bool ↦ if z = true then (1 : ℝ) else 0)]; simp
      rw [integral_comp_eval (μ := fun _ : Fin k ↦ νb) (i := i) (measurable_of_finite fun m ↦
          (if m u = true then (1 : ℝ) else 0) * (if m y = true then (1 : ℝ) else 0)
        ).aestronglyMeasurable, (hcoord_indep.indepFun hyu.symm).integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable, h_single u, h_single y, ← sq]
    have hsum_int : ∫ b, |B_term b| ∂μb ≤ ∑ u ∈ U_A, p * ∑ i : Fin k,
        (2 * M) * ∑ y ∈ Finset.univ.erase u, ∫ b, pairInd b i u y ∂μb := by
      have hpt (b : Fin k → x.pts → Bool) : |B_term b| ≤
          ∑ u ∈ U_A, p * ∑ i : Fin k, (2 * M) * ∑ y ∈ Finset.univ.erase u, pairInd b i u y :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ by
          rw [abs_mul, abs_of_nonneg hp0]
          exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ hpt_inner b u i)) hp0)
      refine (integral_mono (integrable_of_finite_space _)
        (integrable_finsetSum U_A fun _ _ ↦ integrable_of_finite_space _) hpt).trans_eq ?_
      rw [integral_finsetSum U_A fun _ _ ↦ integrable_of_finite_space _]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun _ _ ↦ integrable_of_finite_space _]
      refine congrArg (p * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [integral_const_mul,
        integral_finsetSum (Finset.univ.erase u) fun _ _ ↦ integrable_of_finite_space _]
    have hinner_b (u : x.pts) (i : Fin k) : (2 * M) * ∑ y ∈ Finset.univ.erase u,
        ∫ b, pairInd b i u y ∂μb ≤ 2 * M * (x.pts.ncard : ℝ) * p ^ 2 := by
      rw [Finset.sum_congr rfl fun y hy ↦ hpair_int i (Finset.ne_of_mem_erase hy),
        Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      gcongr; exact_mod_cast ((Finset.card_erase_le).trans (by simp)).trans_eq hnc
    refine (hsum_int.trans (Finset.sum_le_sum fun u _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hinner_b u i) hp0)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [(show p * ((k : ℝ) * (2 * M * (x.pts.ncard : ℝ) * p ^ 2)) =
          ((k : ℝ) * (mcRetentionProb k : ℝ) ^ 2) * (2 * M * (x.pts.ncard : ℝ) * p) by
        dsimp [p]; ring), mul_sq_mcRetentionProb k hk, one_mul]
    exact (mul_le_mul_of_nonneg_right hUA_card (by positivity)).trans_eq (by ring)
  exact hstep1.trans (add_le_add hA_bound hB_bound)

private lemma tendstoInMeasure_mcDelta1 {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → PointConfig S) (hX : Measurable X) (hXfin : ∀ᵐ ω ∂P, (X ω).pts.Finite)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S)
    (hMC : IsMonteCarloCV P X mcRetentionProb X_T X_V)
    (h : S → PointConfig S → ℝ) (hHMeas : Measurable (Function.uncurry h))
    (M_h : ℝ) (hHBdd : ∀ u x, |h u x| ≤ M_h) (A : Set S) (hAb : IsBounded A)
    (hAm : MeasurableSet A) :
    TendstoInMeasure P
      (fun k ω ↦ (mcRetentionProb k : ℝ) *
        ∑ i : Fin k, configWindowSum A (X_V k i ω) (fun u ↦ h u (X_T k i ω)) -
        configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u)))
      atTop (fun _ ↦ (0 : ℝ)) := by
  let Δ₁ : ℕ → Ω → ℝ := fun k ω ↦ (mcRetentionProb k : ℝ) *
      ∑ i : Fin k, configWindowSum A (X_V k i ω) (fun u ↦ h u (X_T k i ω)) -
    configWindowSum A (X ω) (fun u ↦ h u ((X ω).erasePt u))
  have hΔ₁_meas : ∀ k, AEStronglyMeasurable (Δ₁ k) P := fun k ↦
    (((Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_configWindowSum_prod hAb hAm (hHMeas.comp measurable_swap)).comp
        ((measurable_train_of_isCVSplit hX (hMC.2.1 k i) (hMC.1 k i)).prodMk
          (hMC.2.1 k i))).const_mul _).sub
      ((measurable_configWindowSum_prod hAb hAm
        (hHMeas.comp (measurable_snd.prodMk (measurable_erasePt_pair.comp measurable_swap)))).comp
        (hX.prodMk hX))).aestronglyMeasurable
  let g : (k : ℕ) → PointConfig S → (Fin k → PointConfig S) → ℝ :=
    fun k x v ↦ min 1 |delta1Fun h mcRetentionProb A k x v|
  let F : ℕ → Ω → ℝ := fun k ω ↦
    ∫ v, g k (X ω) v ∂(Measure.pi fun _ : Fin k ↦ bernoulliThinningLaw (X ω) (mcRetentionProb k))
  have hg_meas : ∀ k, Measurable (Function.uncurry (g k)) := fun k ↦ measurable_const.min
    (continuous_abs.measurable.comp (measurable_delta1Fun hHMeas hAb hAm mcRetentionProb k))
  have hcond_ae : ∀ k, P[fun ω ↦ g k (X ω) (fun i ↦ X_V k i ω) | trainSigma X] =ᵐ[P] F k :=
    fun k ↦ hMC.2.2 k (g k) (hg_meas k) ⟨1, fun _ _ ↦ by
      rw [abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _⟩
  have hΔ₁_eq (k : ℕ) (ω : Ω) : min 1 |Δ₁ k ω| = g k (X ω) (fun i ↦ X_V k i ω) := by
    dsimp only [g, delta1Fun, Δ₁]; congr 2; congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have htr := ((isCVSplit_iff).mp (hMC.1 k i ω)).2; dsimp only at htr; rw [htr]
  have hint_eq (k : ℕ) : ∫ ω, min 1 |Δ₁ k ω| ∂P = ∫ ω, F k ω ∂P := by
    simp_rw [hΔ₁_eq k]; rw [← integral_condExp (trainSigma_le hX)]
    exact integral_congr_ae (hcond_ae k)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) P := fun k ↦
    (stronglyMeasurable_condExp.mono (trainSigma_le hX)).aestronglyMeasurable.congr (hcond_ae k)
  have hF_bound : ∀ k, ∀ᵐ ω ∂P, ‖F k ω‖ ≤ (1 : ℝ) := fun k ↦ Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    exact (integral_mono (Integrable.of_bound
      ((hg_meas k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]
        exact min_le_left _ _))
      (integrable_const (1 : ℝ)) (fun _ ↦ min_le_left _ _)).trans_eq (by simp [integral_const])
  have hF_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 0) := by
    filter_upwards [hXfin] with ω hω
    have hsq : Tendsto (fun k ↦ Real.sqrt (mcRetentionProb k : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp tendsto_mcRetentionProb_zero
    have hupper : Tendsto (fun k ↦ max M_h 0 * ((X ω).pts.ncard : ℝ) *
        Real.sqrt (mcRetentionProb k : ℝ) +
        2 * max M_h 0 * ((X ω).pts.ncard : ℝ) ^ 2 * (mcRetentionProb k : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := max M_h 0 * ((X ω).pts.ncard : ℝ))).mul hsq).add
        ((tendsto_const_nhds (x := 2 * max M_h 0 * ((X ω).pts.ncard : ℝ) ^ 2)).mul
          tendsto_mcRetentionProb_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa [F, g, mul_assoc] using delta1_bernoulli_integral_le hHMeas M_h hHBdd hAb hAm hω hk
  refine tendstoInMeasure_zero_of_tendsto_integral_min_one Δ₁ hΔ₁_meas ?_
  simpa [hint_eq] using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
    (integrable_const (1 : ℝ)) hF_bound hF_tendsto

private lemma measurableSet_nonempty_pts {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] : MeasurableSet {x : PointConfig S | x.pts.Nonempty} := by
  rw [show {x : PointConfig S | x.pts.Nonempty} = {x : PointConfig S | x.pts ∩ univ = ∅}ᶜ from by
    ext x; simp [Set.nonempty_iff_ne_empty]]
  exact (measurableSet_pts_inter_eq_empty MeasurableSet.univ).compl

private lemma bernoulliThinningLaw_nonempty_integral {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {x : PointConfig S} (hx : x.pts.Finite)
    (p : unitInterval) :
    ∫ v : PointConfig S, {z : PointConfig S | z.pts.Nonempty}.indicator (fun _ ↦ (1 : ℝ)) v
        ∂bernoulliThinningLaw x p = 1 - (1 - (p : ℝ)) ^ x.pts.ncard := by
  classical
  let _ : Fintype x.pts := hx.fintype
  have _ : MeasurableSingletonClass (x.pts → Bool) := measurableSingletonClass_pi_of_finite
  rw [bernoulliThinningLaw_of_finite x p hx]
  let νb : Measure (x.pts → Bool) := Measure.pi fun _ : x.pts ↦ bernoulliMeasure true false p
  let E_ne : Set (PointConfig S) := {v | v.pts.Nonempty}
  rw [integral_map (measurable_thinConfigByMarks_of_finite hx).aemeasurable
    (measurable_const.indicator measurableSet_nonempty_pts).aestronglyMeasurable,
    show (fun b : x.pts → Bool ↦ E_ne.indicator (fun _ ↦ (1 : ℝ)) (thinConfigByMarks x b)) =
      fun b ↦ 1 - ∏ u : x.pts, (if b u = false then (1 : ℝ) else 0) from by
        ext b; by_cases hne : (thinConfigByMarks x b).pts.Nonempty
        · obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨hu₀x, hbu₀⟩ := (mem_pts_thinConfigByMarks x b).mp hu₀
          rw [Set.indicator_of_mem (show thinConfigByMarks x b ∈ E_ne from ⟨u₀, hu₀⟩),
            Finset.prod_eq_zero (Finset.mem_univ (⟨u₀, hu₀x⟩ : x.pts)) (by simp [hbu₀]), sub_zero]
        · have hall : ∀ u : x.pts, b u = false := fun u ↦ by_contra fun htrue ↦ hne
            ⟨u.1, (mem_pts_thinConfigByMarks x b).mpr ⟨u.2, Bool.eq_true_of_not_eq_false htrue⟩⟩
          rw [Set.indicator_of_notMem (show thinConfigByMarks x b ∉ E_ne from hne),
            Finset.prod_eq_one (fun u _ ↦ by simp [hall u]), sub_self],
    integral_sub (integrable_const _) (integrable_of_finite_space _), integral_const,
    probReal_univ, smul_eq_mul, mul_one]
  have heach : ∫ z : Bool, (if z = false then (1 : ℝ) else 0) ∂bernoulliMeasure true false p =
      1 - (p : ℝ) := by rw [integral_bernoulliMeasure]; simp [smul_eq_mul]
  change 1 - ∫ b : x.pts → Bool, ∏ u : x.pts, (if b u = false then (1 : ℝ) else 0) ∂νb = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun (_ : x.pts) (z : Bool) ↦ if z = false then (1 : ℝ) else 0),
    Finset.prod_congr rfl fun _ _ ↦ heach, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma setIntegral_mul_memLp_two {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [IsLocallyFiniteMeasure μ] (X₁ X₂ : Ω → PointConfig S)
    (hX₁ : Measurable X₁) (hX₂ : Measurable X₂) (f g : S → PointConfig S → ℝ)
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g))
    (M_f M_g : ℝ) (hfB : ∀ u x, |f u x| ≤ M_f) (hgB : ∀ u x, |g u x| ≤ M_g)
    (A : Set S) (hAb : IsBounded A) :
    let F : Ω → ℝ := fun ω ↦ ∫ u in A, f u (X₁ ω) * g u (X₂ ω) ∂μ
    StronglyMeasurable F ∧ (∀ ω, |F ω| ≤ μ.real A * max M_f 0 * max M_g 0) ∧ MemLp F 2 P := by
  intro F; have _ : Fact (μ A < ∞) := ⟨hAb.measure_lt_top⟩
  have hsm : StronglyMeasurable F :=
    ((hf.comp (measurable_snd.prodMk (hX₁.comp measurable_fst))).mul
      (hg.comp (measurable_snd.prodMk (hX₂.comp measurable_fst)))
      ).stronglyMeasurable.integral_prod_right'
  have hbdd : ∀ ω, |F ω| ≤ μ.real A * max M_f 0 * max M_g 0 := fun ω ↦
    (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const (max M_f 0 * max M_g 0))
      (Eventually.of_forall fun u ↦ (abs_mul _ _).trans_le (mul_le_mul
        ((hfB u _).trans (le_max_left _ 0)) ((hgB u _).trans (le_max_left _ 0))
        (abs_nonneg _) (le_max_right _ 0)))).trans_eq (by simp [smul_eq_mul, mul_assoc]))
  exact ⟨hsm, hbdd, MemLp.of_bound hsm.aestronglyMeasurable _
    (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbdd ω)⟩

private lemma mcDelta2_single_fold_sq_le {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (X : Ω → PointConfig S) (hX : Measurable X) (X_T X_V : Ω → PointConfig S)
    (hXV : Measurable X_V) (hSplit : ∀ ω, IsCVSplit (X ω) ⟨X_T ω, X_V ω⟩)
    (lam h ξ : S → PointConfig S → ℝ) (hLamMeas : Measurable (Function.uncurry lam))
    (hHMeas : Measurable (Function.uncurry h)) (hξMeas : Measurable (Function.uncurry ξ))
    (M_lam M_h : ℝ) (hLamBdd : ∀ u x, |lam u x| ≤ M_lam) (hHBdd : ∀ u x, |h u x| ≤ M_h)
    {p : ℝ} (hp : 0 < p) (hξ_eq : ∀ u, (fun ω ↦ ξ u (X_T ω)) =ᵐ[P]
      fun ω ↦ pplCompensator P lam (fun _ ↦ p) X_T X_V u ω)
    (hQuotInt : ∀ u, Integrable (fun ω ↦ lam u (X ω) / lam u (X_T ω)) P)
    (hzero : ∀ u ω, lam u (X_T ω) = 0 → lam u (X ω) = 0)
    (A : Set S) (hAb : IsBounded A) :
    let Z : Ω → ℝ := fun ω ↦ ∫ u in A, p⁻¹ * (h u (X_T ω) * ξ u (X_T ω)) ∂μ
    let I_lam : Ω → ℝ := fun ω ↦ ∫ u in A, h u (X ω) * lam u (X ω) ∂μ
    Integrable (fun ω ↦ (Z ω - I_lam ω) ^ 2) P ∧
      ∫ ω, (Z ω - I_lam ω) ^ 2 ∂P ≤
        4 * (2 * (μ.real A * (max M_h 0) * (max M_lam 0))) ^ 2 *
          P.real {ω | (X_V ω).pts.Nonempty} := by
  intro Z I_lam
  let M_lam' : ℝ := max M_lam 0; let M_h' : ℝ := max M_h 0
  let C_int : ℝ := μ.real A * M_h' * M_lam'
  have hL' : ∀ u x, |lam u x| ≤ M_lam' := fun u x ↦ (hLamBdd u x).trans (le_max_left M_lam 0)
  have hH' : ∀ u x, |h u x| ≤ M_h' := fun u x ↦ (hHBdd u x).trans (le_max_left M_h 0)
  have hXT : Measurable X_T := measurable_train_of_isCVSplit hX hXV hSplit
  have _ : Fact (μ A < ∞) := ⟨hAb.measure_lt_top⟩
  have hlam_u (u : S) : Measurable (lam u) :=
    hLamMeas.comp (measurable_const.prodMk measurable_id)
  have hlam_int (u : S) : Integrable (fun ω ↦ lam u (X ω)) P := Integrable.of_bound
    ((hlam_u u).comp hX).aestronglyMeasurable M_lam' (Eventually.of_forall fun ω ↦ hL' u (X ω))
  have hcomp_eq (u : S) : (fun ω ↦ ξ u (X_T ω)) =ᵐ[P]
      fun ω ↦ p * P[fun ω' ↦ lam u (X ω') | trainSigma X_T] ω := by
    have hun : (fun ω ↦ lam u ((X_T ω).union (X_V ω))) = fun ω ↦ lam u (X ω) :=
      funext fun ω ↦ by rw [(hSplit ω).train_union_val]
    have hce := pplCompensator_ae_eq_condExp P lam (fun _ ↦ p) X_T X_V u (hlam_u u)
      ((funext fun ω ↦ by rw [(hSplit ω).train_union_val] :
        (fun ω ↦ lam u ((X_T ω).union (X_V ω)) / lam u (X_T ω)) =
          fun ω ↦ lam u (X ω) / lam u (X_T ω)) ▸ hQuotInt u)
      (hun ▸ hlam_int u) (fun ω h0 ↦ by rw [(hSplit ω).train_union_val]; exact hzero u ω h0)
    filter_upwards [hξ_eq u, hce] with ω h1 h2; rw [h1, h2, hun]
  have hξ_u_bdd (u : S) : ∀ᵐ ω ∂P, |ξ u (X_T ω)| ≤ p * M_lam' := by
    have hhi := condExp_mono (m := trainSigma X_T) (hlam_int u) (integrable_const M_lam')
      (Eventually.of_forall fun ω' ↦ (abs_le.mp (hL' u (X ω'))).2)
    have hlo := condExp_mono (m := trainSigma X_T) (integrable_const (-M_lam')) (hlam_int u)
      (Eventually.of_forall fun ω' ↦ (abs_le.mp (hL' u (X ω'))).1)
    rw [condExp_const (trainSigma_le hXT)] at hhi hlo
    filter_upwards [hcomp_eq u, hhi, hlo] with ω hω h1 h2
    rw [hω, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h2, h1⟩) hp.le
  let E_bad : Set (Ω × S) := {q | ¬ |ξ q.2 (X_T q.1)| ≤ p * M_lam'}
  have hξ_joint : Measurable fun q : Ω × S ↦ ξ q.2 (X_T q.1) :=
    hξMeas.comp (measurable_snd.prodMk (hXT.comp measurable_fst))
  have hE_meas : MeasurableSet E_bad :=
    (measurableSet_le (continuous_abs.measurable.comp hξ_joint) measurable_const).compl
  have hξ_prod_bdd : ∀ᵐ q ∂(P.prod (μ.restrict A)), |ξ q.2 (X_T q.1)| ≤ p * M_lam' := by
    rw [ae_iff]; change (P.prod (μ.restrict A)) E_bad = 0
    rw [← lintegral_indicator_one hE_meas,
      lintegral_prod_symm _ (measurable_one.indicator hE_meas).aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun u ↦ ?_)
    change ∫⁻ ω, E_bad.indicator 1 (ω, u) ∂P = 0
    rw [show (fun ω ↦ E_bad.indicator (1 : Ω × S → ℝ≥0∞) (ω, u)) =
        ((fun ω ↦ (ω, u)) ⁻¹' E_bad).indicator 1 from by
          ext ω; by_cases hω : (ω, u) ∈ E_bad <;> simp [hω],
      lintegral_indicator_one (hE_meas.preimage measurable_prodMk_right)]
    exact ae_iff.mp (hξ_u_bdd u)
  let F_lhs : Ω × S → ℝ := fun q ↦ p⁻¹ * (h q.2 (X_T q.1) * ξ q.2 (X_T q.1))
  have hF_lhs_int : Integrable F_lhs (P.prod (μ.restrict A)) := by
    refine Integrable.of_bound ((measurable_const.mul ((hHMeas.comp (measurable_snd.prodMk
      (hXT.comp measurable_fst))).mul hξ_joint)).aestronglyMeasurable) (M_h' * M_lam') ?_
    filter_upwards [hξ_prod_bdd] with q hq; dsimp only [F_lhs]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (hH' q.2 _) hq (abs_nonneg _)
      (le_max_right M_h 0)) (inv_nonneg.mpr hp.le)).trans_eq (by field_simp [hp.ne'])
  have hZ_sm : StronglyMeasurable[trainSigma X_T] Z := by
    rw [trainSigma_def]; exact ((measurable_const.mul ((hHMeas.comp measurable_swap).mul
      (hξMeas.comp measurable_swap))).stronglyMeasurable.integral_prod_right').comp_measurable
      (Measurable.of_comap_le le_rfl)
  let I_T_lam : Ω → ℝ := fun ω ↦ ∫ u in A, h u (X_T ω) * lam u (X ω) ∂μ
  let Y : Ω → ℝ := fun ω ↦ ∫ u in A, h u (X_T ω) * lam u (X_T ω) ∂μ
  have hIT_joint_int : Integrable (fun q : Ω × S ↦ h q.2 (X_T q.1) * lam q.2 (X q.1))
      (P.prod (μ.restrict A)) := Integrable.of_bound ((hHMeas.comp (measurable_snd.prodMk
    (hXT.comp measurable_fst))).mul (hLamMeas.comp (measurable_snd.prodMk
    (hX.comp measurable_fst)))).aestronglyMeasurable (M_h' * M_lam') (Eventually.of_forall fun q ↦
      (abs_mul _ _).trans_le (mul_le_mul (hH' q.2 _) (hL' q.2 _) (abs_nonneg _)
        (le_max_right M_h 0)))
  obtain ⟨_, hIT_bdd, hIT_L2⟩ := setIntegral_mul_memLp_two P μ X_T X hXT hX h lam hHMeas hLamMeas
    M_h M_lam hHBdd hLamBdd A hAb
  obtain ⟨_, hIlam_bdd, hIlam_L2⟩ := setIntegral_mul_memLp_two P μ X X hX hX h lam hHMeas hLamMeas
    M_h M_lam hHBdd hLamBdd A hAb
  obtain ⟨_, hY_bdd, hY_L2⟩ := setIntegral_mul_memLp_two P μ X_T X_T hXT hXT h lam hHMeas hLamMeas
    M_h M_lam hHBdd hLamBdd A hAb
  have hY_sm : StronglyMeasurable[trainSigma X_T] Y := by
    rw [trainSigma_def]; exact (((hHMeas.comp measurable_swap).mul
      (hLamMeas.comp measurable_swap)).stronglyMeasurable.integral_prod_right').comp_measurable
      (Measurable.of_comap_le le_rfl)
  have hZ_ae_eq : Z =ᵐ[P] P[I_T_lam | trainSigma X_T] := by
    have hZ_int : Integrable Z P := by simpa [Z, F_lhs] using hF_lhs_int.integral_prod_left
    refine ae_eq_condExp_of_forall_setIntegral_eq (trainSigma_le hXT)
      (hIT_L2.integrable one_le_two) (fun _ _ _ ↦ hZ_int.integrableOn) (fun s hs _ ↦ ?_)
      hZ_sm.aestronglyMeasurable
    rw [integral_integral_swap (hF_lhs_int.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl))]
    conv_rhs => rw [integral_integral_swap (hIT_joint_int.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl))]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hhu_sm : StronglyMeasurable[trainSigma X_T] (fun ω ↦ h u (X_T ω)) :=
      stronglyMeasurable_trainSigma_comp X_T (hHMeas.comp (measurable_const.prodMk measurable_id))
    have hmul_int : Integrable (fun ω ↦ h u (X_T ω) * lam u (X ω)) P := Integrable.of_bound
      ((hhu_sm.mono (trainSigma_le hXT)).aestronglyMeasurable.mul
        ((hlam_u u).comp hX).aestronglyMeasurable) (M_h' * M_lam') (Eventually.of_forall fun ω ↦
          (abs_mul _ _).trans_le (mul_le_mul (hH' u _) (hL' u _) (abs_nonneg _)
            (le_max_right M_h 0)))
    have hpt_ae : (fun ω ↦ F_lhs (ω, u)) =ᵐ[P]
        P[fun ω' ↦ h u (X_T ω') * lam u (X ω') | trainSigma X_T] := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) hhu_sm hmul_int (hlam_int u)
      filter_upwards [hcomp_eq u, hpull] with ω h1 h2; dsimp only [F_lhs]; rw [h1]
      rw [show p⁻¹ * (h u (X_T ω) * (p * P[fun ω' ↦ lam u (X ω') | trainSigma X_T] ω)) =
        h u (X_T ω) * P[fun ω' ↦ lam u (X ω') | trainSigma X_T] ω by field_simp [hp.ne']]
      exact h2.symm
    dsimp only; rw [integral_congr_ae (ae_restrict_of_ae hpt_ae),
      setIntegral_condExp (trainSigma_le hXT) hmul_int hs]
  have hZ_L2 : MemLp Z 2 P := MemLp.of_bound
    (hZ_sm.mono (trainSigma_le hXT)).aestronglyMeasurable C_int (by
      filter_upwards [Measure.ae_ae_of_ae_prod hξ_prod_bdd] with ω hω
      rw [Real.norm_eq_abs]; refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const (M_h' * M_lam')) (by
          filter_upwards [hω] with u hu
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul (hH' u _) hu (abs_nonneg _)
            (le_max_right M_h 0)) (inv_nonneg.mpr hp.le)).trans_eq
            (by field_simp [hp.ne']))).trans_eq (by simp [C_int, smul_eq_mul, mul_assoc])))
  refine ⟨(hZ_L2.sub hIlam_L2).integrable_sq, ?_⟩
  have hce_diff : (fun ω ↦ (Z ω - I_lam ω) ^ 2) =ᵐ[P] fun ω ↦
      (P[I_T_lam - I_lam | trainSigma X_T] ω + (P[I_lam | trainSigma X_T] ω - I_lam ω)) ^ 2 := by
    filter_upwards [hZ_ae_eq, condExp_sub (hIT_L2.integrable one_le_two)
      (hIlam_L2.integrable one_le_two) (trainSigma X_T)] with ω h1 h2
    dsimp only [I_T_lam, I_lam] at h1 ⊢; rw [h1]; simp only [Pi.sub_apply] at h2; rw [h2]; ring
  have hL2_1 : Integrable (fun ω ↦ 2 * (P[I_T_lam - I_lam | trainSigma X_T] ω) ^ 2) P :=
    (((hIT_L2.sub hIlam_L2).condExp one_le_two).integrable_sq).const_mul 2
  have hL2_2 : Integrable (fun ω ↦ 2 * (I_lam ω - P[I_lam | trainSigma X_T] ω) ^ 2) P :=
    ((hIlam_L2.sub (hIlam_L2.condExp one_le_two)).integrable_sq).const_mul 2
  have h_proj_step : ∫ ω, (Z ω - I_lam ω) ^ 2 ∂P ≤
      2 * ∫ ω, (P[I_T_lam - I_lam | trainSigma X_T] ω) ^ 2 ∂P +
        2 * ∫ ω, (I_lam ω - P[I_lam | trainSigma X_T] ω) ^ 2 ∂P := by
    rw [integral_congr_ae hce_diff, ← integral_const_mul, ← integral_const_mul,
      ← integral_add hL2_1 hL2_2]
    refine integral_mono (((hIT_L2.sub hIlam_L2).condExp one_le_two).add
      ((hIlam_L2.condExp one_le_two).sub hIlam_L2)).integrable_sq (hL2_1.add hL2_2) fun ω ↦ ?_
    nlinarith [sq_nonneg (P[I_T_lam - I_lam | trainSigma X_T] ω -
      (P[I_lam | trainSigma X_T] ω - I_lam ω))]
  have h_contract1 : ∫ ω, (P[I_T_lam - I_lam | trainSigma X_T] ω) ^ 2 ∂P ≤
      ∫ ω, (I_T_lam ω - I_lam ω) ^ 2 ∂P := by
    have hpy := integral_sub_sq_eq_add_sub_condExp_sq (trainSigma_le hXT)
      (hIT_L2.sub hIlam_L2) (memLp_const (0 : ℝ)) stronglyMeasurable_const.aestronglyMeasurable
    simp only [sub_zero, Pi.sub_apply] at hpy; linarith [integral_nonneg (μ := P) fun ω ↦
      sq_nonneg ((I_T_lam ω - I_lam ω) - P[I_T_lam - I_lam | trainSigma X_T] ω)]
  have h_contract2 := integral_sub_condExp_sq_le (trainSigma_le hXT) hIlam_L2 hY_L2
    hY_sm.aestronglyMeasurable
  let E_ne : Set Ω := {ω | (X_V ω).pts.Nonempty}
  have hE_ne_meas : MeasurableSet E_ne := measurableSet_nonempty_pts.preimage hXV
  have h_ind_bound (f g : Ω → ℝ) (hf_int : Integrable (fun ω ↦ (f ω - g ω) ^ 2) P)
      (hf_bdd : ∀ ω, |f ω| ≤ C_int) (hg_bdd : ∀ ω, |g ω| ≤ C_int)
      (hagree : ∀ ω, X_T ω = X ω → f ω = g ω) :
      ∫ ω, (f ω - g ω) ^ 2 ∂P ≤ (2 * C_int) ^ 2 * P.real E_ne := by
    refine (integral_mono hf_int (((integrable_const (1 : ℝ)).indicator hE_ne_meas).const_mul _)
      fun ω ↦ ?_).trans_eq (by rw [integral_const_mul, integral_indicator hE_ne_meas,
        setIntegral_const, smul_eq_mul, mul_one])
    by_cases heq : X_T ω = X ω
    · rw [hagree ω heq, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    · have hmem : ω ∈ E_ne := by_contra fun hnot ↦ by
        have htr := ((isCVSplit_iff).mp (hSplit ω)).2; dsimp only at htr; exact heq (by
          rw [htr, Set.not_nonempty_iff_eq_empty.mp hnot, PointConfig.eraseSet_empty_set])
      rw [Set.indicator_of_mem hmem, mul_one]; simpa [sq_abs] using pow_le_pow_left₀
        (abs_nonneg _) ((abs_sub _ _).trans ((add_le_add (hf_bdd ω) (hg_bdd ω)).trans_eq
          (two_mul C_int).symm)) 2
  linarith [h_ind_bound I_T_lam I_lam ((hIT_L2.sub hIlam_L2).integrable_sq) hIT_bdd hIlam_bdd
      (fun ω hω ↦ by dsimp only [I_T_lam, I_lam]; simp_rw [hω]),
    h_ind_bound I_lam Y ((hIlam_L2.sub hY_L2).integrable_sq) hIlam_bdd hY_bdd
      (fun ω hω ↦ by dsimp only [I_lam, Y]; simp_rw [hω])]

private lemma tendstoInMeasure_mcDelta2 {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (X : Ω → PointConfig S) (hX : Measurable X) (hXfin : ∀ᵐ ω ∂P, (X ω).pts.Finite)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S)
    (hMC : IsMonteCarloCV P X mcRetentionProb X_T X_V)
    (lam h : S → PointConfig S → ℝ) (hLamMeas : Measurable (Function.uncurry lam))
    (hHMeas : Measurable (Function.uncurry h))
    (M_lam M_h : ℝ) (hLamBdd : ∀ u x, |lam u x| ≤ M_lam) (hHBdd : ∀ u x, |h u x| ≤ M_h)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k i, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k, 2 ≤ k → ∀ (i : Fin k) u, (fun ω ↦ ξ k i u (X_T k i ω)) =ᵐ[P]
      fun ω ↦ pplCompensator P lam (fun _ ↦ (mcRetentionProb k : ℝ))
        (X_T k i) (X_V k i) u ω)
    (hQuotInt : ∀ k, 2 ≤ k → ∀ (i : Fin k) u,
      Integrable (fun ω ↦ lam u (X ω) / lam u (X_T k i ω)) P)
    (hzero : ∀ k, 2 ≤ k → ∀ (i : Fin k) u ω, lam u (X_T k i ω) = 0 → lam u (X ω) = 0)
    (A : Set S) (hAb : IsBounded A) :
    TendstoInMeasure P
      (fun k ω ↦ (mcRetentionProb k : ℝ) *
        ∑ i : Fin k, (∫ u in A, h u (X_T k i ω) * ξ k i u (X_T k i ω) ∂μ) -
        ∫ u in A, h u (X ω) * lam u (X ω) ∂μ)
      atTop (fun _ ↦ (0 : ℝ)) := by
  let Δ₂ : ℕ → Ω → ℝ := fun k ω ↦ (mcRetentionProb k : ℝ) *
      ∑ i : Fin k, (∫ u in A, h u (X_T k i ω) * ξ k i u (X_T k i ω) ∂μ) -
    ∫ u in A, h u (X ω) * lam u (X ω) ∂μ
  have _ : Fact (μ A < ∞) := ⟨hAb.measure_lt_top⟩
  have hΔ₂_meas : ∀ k, AEStronglyMeasurable (Δ₂ k) P := fun k ↦
    (((Finset.measurable_sum Finset.univ fun i _ ↦ by
      have hXT := measurable_train_of_isCVSplit hX (hMC.2.1 k i) (hMC.1 k i)
      exact ((hHMeas.comp (measurable_snd.prodMk (hXT.comp measurable_fst))).mul
        ((hξMeas k i).comp (measurable_snd.prodMk (hXT.comp measurable_fst)))
        ).stronglyMeasurable.integral_prod_right'.measurable).const_mul _).stronglyMeasurable.sub
      (((hHMeas.comp (measurable_snd.prodMk (hX.comp measurable_fst))).mul (hLamMeas.comp
        (measurable_snd.prodMk (hX.comp measurable_fst)))
        ).stronglyMeasurable.integral_prod_right')).aestronglyMeasurable
  let E_ne_cfg : Set (PointConfig S) := {x | x.pts.Nonempty}
  let ind_ne : PointConfig S → ℝ := E_ne_cfg.indicator (fun _ ↦ (1 : ℝ))
  have hf_ne_meas : Measurable ind_ne := measurable_const.indicator measurableSet_nonempty_pts
  have hind01 (z : PointConfig S) : 0 ≤ ind_ne z ∧ ind_ne z ≤ 1 := by
    by_cases hz : z ∈ E_ne_cfg <;> simp [ind_ne, hz]
  let psi : ℕ → Ω → ℝ := fun k ω ↦
    ∫ v : PointConfig S, ind_ne v ∂bernoulliThinningLaw (X ω) (mcRetentionProb k)
  have hpsi_ae {k : ℕ} (i : Fin k) :
      P[fun ω ↦ ind_ne (X_V k i ω) | trainSigma X] =ᵐ[P] psi k :=
    (hMC.2.2 k (fun _ v ↦ ind_ne (v i)) (hf_ne_meas.comp ((measurable_pi_apply i).comp
      measurable_snd)) ⟨1, fun _ v ↦ abs_le.mpr ⟨by linarith [(hind01 (v i)).1],
        (hind01 (v i)).2⟩⟩).mono fun ω hω ↦ hω.trans (integral_comp_eval (μ := fun _ : Fin k ↦
      bernoulliThinningLaw (X ω) (mcRetentionProb k)) (i := i) hf_ne_meas.aestronglyMeasurable)
  have hprob_ne {k : ℕ} (i : Fin k) :
      P.real {ω | (X_V k i ω).pts.Nonempty} = ∫ ω, psi k ω ∂P := by
    rw [show {ω | (X_V k i ω).pts.Nonempty} = X_V k i ⁻¹' E_ne_cfg from rfl,
      ← integral_indicator_one (measurableSet_nonempty_pts.preimage (hMC.2.1 k i))]
    change ∫ ω, ind_ne (X_V k i ω) ∂P = _
    rw [← integral_condExp (trainSigma_le hX)]; exact integral_congr_ae (hpsi_ae i)
  let psi' : ℕ → Ω → ℝ := fun k ω ↦ if 1 ≤ k then psi k ω else 0
  have hpsi'_meas : ∀ k, AEStronglyMeasurable (psi' k) P := fun k ↦ by
    by_cases hk : 1 ≤ k
    · simpa [psi', hk] using (stronglyMeasurable_condExp.mono
        (trainSigma_le hX)).aestronglyMeasurable.congr (hpsi_ae ⟨0, hk⟩)
    · simp [psi', hk, aestronglyMeasurable_const]
  have hpsi'_bound : ∀ k, ∀ᵐ ω ∂P, ‖psi' k ω‖ ≤ (1 : ℝ) := fun k ↦ Eventually.of_forall fun ω ↦ by
    by_cases hk : 1 ≤ k
    · have h0 : 0 ≤ psi k ω := integral_nonneg fun z ↦ (hind01 z).1
      simp only [psi', hk, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg h0]
      exact (integral_mono (Integrable.of_bound hf_ne_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hind01 v).1]; exact (hind01 v).2))
        (integrable_const (1 : ℝ)) (fun v ↦ (hind01 v).2)).trans_eq (by simp [integral_const])
    · simp [psi', hk]
  have hpsi'_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k ↦ psi' k ω) atTop (𝓝 0) := by
    filter_upwards [hXfin] with ω hω
    have hpow : Tendsto (fun k ↦ 1 - (1 - (mcRetentionProb k : ℝ)) ^ (X ω).pts.ncard) atTop
        (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_mcRetentionProb_zero).pow
          (X ω).pts.ncard)
    refine hpow.congr' ?_; filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [psi', hk, ↓reduceIte]
    exact (bernoulliThinningLaw_nonempty_integral hω (mcRetentionProb k)).symm
  have hpsi'_lim : Tendsto (fun k ↦ ∫ ω, psi' k ω ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hpsi'_meas
      (integrable_const (1 : ℝ)) hpsi'_bound hpsi'_tendsto
  let K : ℝ := 4 * (2 * (μ.real A * (max M_h 0) * (max M_lam 0))) ^ 2
  have hΔ₂_sq_bound : ∀ k, 2 ≤ k →
      Integrable (fun ω ↦ (Δ₂ k ω) ^ 2) P ∧ ∫ ω, (Δ₂ k ω) ^ 2 ∂P ≤ K * ∫ ω, psi' k ω ∂P := by
    intro k hk; have hk1 : 1 ≤ k := by omega
    have hp := mcRetentionProb_pos k hk1; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    let p_k : ℝ := (mcRetentionProb k : ℝ)
    let Z : Fin k → Ω → ℝ := fun i ω ↦
      ∫ u in A, p_k⁻¹ * (h u (X_T k i ω) * ξ k i u (X_T k i ω)) ∂μ
    let I_lam : Ω → ℝ := fun ω ↦ ∫ u in A, h u (X ω) * lam u (X ω) ∂μ
    have hfold (i : Fin k) := mcDelta2_single_fold_sq_le P μ X hX (X_T k i) (X_V k i)
      (hMC.2.1 k i) (hMC.1 k i) lam h (ξ k i) hLamMeas hHMeas (hξMeas k i)
      M_lam M_h hLamBdd hHBdd hp (hξ_eq k hk i) (hQuotInt k hk i) (hzero k hk i) A hAb
    have hΔ₂_eq (ω : Ω) : Δ₂ k ω = (k : ℝ)⁻¹ * ∑ i : Fin k, (Z i ω - I_lam ω) := by
      have hmul_p : (k : ℝ)⁻¹ * p_k⁻¹ = p_k :=
        (show (k : ℝ)⁻¹ * p_k⁻¹ = (k : ℝ)⁻¹ * (p_k⁻¹ * ((k : ℝ) * p_k ^ 2)) by
          rw [mul_sq_mcRetentionProb k hk1, mul_one]).trans (by field_simp [hk_pos.ne', hp.ne'])
      have hpull (i : Fin k) :
          Z i ω = p_k⁻¹ * ∫ u in A, h u (X_T k i ω) * ξ k i u (X_T k i ω) ∂μ :=
        integral_const_mul p_k⁻¹ _
      simp only [Δ₂, hpull, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_sub, ← mul_assoc, hmul_p,
        inv_mul_cancel₀ hk_pos.ne', one_mul]; rfl
    have hsq_pt (ω : Ω) : (Δ₂ k ω) ^ 2 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, (Z i ω - I_lam ω) ^ 2 := by
      rw [hΔ₂_eq ω, mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
        (f := fun i ↦ Z i ω - I_lam ω)
      simp only [Finset.card_univ, Fintype.card_fin] at hcs
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hk_pos.ne'])
    have hrhs_int : Integrable (fun ω ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, (Z i ω - I_lam ω) ^ 2) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦ (hfold i).1).const_mul _
    have hΔ₂_sq_int : Integrable (fun ω ↦ (Δ₂ k ω) ^ 2) P := hrhs_int.mono'
      ((continuous_pow 2).comp_aestronglyMeasurable (hΔ₂_meas k)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_pt ω)
    refine ⟨hΔ₂_sq_int, (integral_mono hΔ₂_sq_int hrhs_int hsq_pt).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hfold i).1]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (by
      have hi := (hfold i).2
      rw [hprob_ne i, show psi k = psi' k from by ext ω; simp [psi', hk1]] at hi
      exact hi : ∫ ω, (Z i ω - I_lam ω) ^ 2 ∂P ≤ K * ∫ ω, psi' k ω ∂P))
      (inv_nonneg.mpr hk_pos.le)).trans_eq (by simp [hk_pos.ne'])
  exact tendstoInMeasure_of_tendsto_integral_sq (f := Δ₂) (g := fun _ ↦ (0 : ℝ))
    (by filter_upwards [eventually_ge_atTop 2] with k hk
        exact (memLp_two_iff_integrable_sq ((hΔ₂_meas k).sub aestronglyMeasurable_const)).mpr
          (by simpa using (hΔ₂_sq_bound k hk).1))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := K)).mul hpsi'_lim)
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (by filter_upwards [eventually_ge_atTop 2] with k hk; simpa using (hΔ₂_sq_bound k hk).2))

/-- **Theorem 2 (`\label{thm:TF}`, Monte-Carlo Cross-Validation Limit)**: under `IsMonteCarloCV`
with retention probability $p_k = \min(1, 1 / \sqrt{k})$, bounded measurable $(\lambda, h)$,
almost surely finite point process `X`, and PPL compensator $\xi_{k,i}$, the scaled Monte-Carlo
cross-validation error `mcAvgPredError` converges in `P`-probability to `innovationError`. -/
theorem tendstoInMeasure_mcAvgPredError_innovationError {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (X : Ω → PointConfig S) (hX : Measurable X) (hXfin : ∀ᵐ ω ∂P, (X ω).pts.Finite)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S)
    (hMC : IsMonteCarloCV P X mcRetentionProb X_T X_V)
    (lam h : S → PointConfig S → ℝ) (hLamMeas : Measurable (Function.uncurry lam))
    (hHMeas : Measurable (Function.uncurry h))
    (M_lam M_h : ℝ) (hLamBdd : ∀ u x, |lam u x| ≤ M_lam) (hHBdd : ∀ u x, |h u x| ≤ M_h)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k i, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k, 2 ≤ k → ∀ (i : Fin k) u, (fun ω ↦ ξ k i u (X_T k i ω)) =ᵐ[P]
      fun ω ↦ pplCompensator P lam (fun _ ↦ (mcRetentionProb k : ℝ)) (X_T k i) (X_V k i) u ω)
    (hQuotInt : ∀ k, 2 ≤ k → ∀ (i : Fin k) u,
      Integrable (fun ω ↦ lam u (X ω) / lam u (X_T k i ω)) P)
    (hzero : ∀ k, 2 ≤ k → ∀ (i : Fin k) u ω, lam u (X_T k i ω) = 0 → lam u (X ω) = 0)
    (A : Set S) (hAb : IsBounded A) (hAm : MeasurableSet A) :
    TendstoInMeasure P (fun k ω ↦ mcAvgPredError μ h ξ X_T X_V mcRetentionProb A k ω)
      atTop (fun ω ↦ innovationError μ lam h A (X ω)) := by
  refine tendstoInMeasure_of_sub_decomp P (fun k _ ω ↦ ?_)
    (tendstoInMeasure_mcDelta1 P X hX hXfin X_T X_V hMC h hHMeas M_h hHBdd A hAb hAm)
    (tendstoInMeasure_mcDelta2 P μ X hX hXfin X_T X_V hMC lam h hLamMeas hHMeas
      M_lam M_h hLamBdd hHBdd ξ hξMeas hξ_eq hQuotInt hzero A hAb)
  rw [mcAvgPredError_def, innovationError_def, predictionError_def]
  have hpred (i : Fin k) : predictionError μ (ξ k i) h A (X_V k i ω) (X_T k i ω) =
      configWindowSum A (X_V k i ω) (fun u ↦ h u (X_T k i ω)) -
        ∫ u in A, h u (X_T k i ω) * ξ k i u (X_T k i ω) ∂μ :=
    predictionError_of_disjoint μ (ξ k i) h A (hMC.1 k i ω).disjoint_train_val.symm
  simp_rw [hpred, Finset.sum_sub_distrib]; ring

end MonteCarloLimitTheorem

/-! ### 3. Concrete Poisson–Bernoulli witness (`bernoulliThinningCV`) and Corollary 1 -/

section WitnessAndCorollary

/-- Independent Bernoulli($p_k$) mark law on `Fin k → ℕ → Bool`. -/
def mcMarkLaw (k : ℕ) : Measure (Fin k → ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ Measure.infinitePi fun _ ↦
    bernoulliMeasure true false (mcRetentionProb k)

/-- Defining equation for `mcMarkLaw`. -/
theorem mcMarkLaw_def (k : ℕ) : mcMarkLaw k = Measure.infinitePi fun _ ↦
    Measure.infinitePi fun _ ↦ bernoulliMeasure true false (mcRetentionProb k) := (rfl)

/-- `mcMarkLaw k` is a probability measure. -/
instance instIsProbabilityMeasureMcMarkLaw (k : ℕ) :
    IsProbabilityMeasure (mcMarkLaw k) := by rw [mcMarkLaw_def]; infer_instance

/-- Joint product probability space of a unit-rate Poisson point process on `[0, 1]` and
independent fold/point-rank Bernoulli($p_k$) retention marks. -/
def mcThinMeasure : Measure (PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool)) :=
  (windowPoissonConfigMeasure 1 volume (Icc (0 : ℝ) 1)).prod (Measure.infinitePi mcMarkLaw)

/-- Defining equation for `mcThinMeasure`. -/
theorem mcThinMeasure_def : mcThinMeasure = (windowPoissonConfigMeasure 1 volume
    (Icc (0 : ℝ) 1)).prod (Measure.infinitePi mcMarkLaw) := (rfl)

/-- `mcThinMeasure` is a probability measure. -/
instance instIsProbabilityMeasureMcThinMeasure :
    IsProbabilityMeasure mcThinMeasure := by rw [mcThinMeasure_def]; infer_instance

/-- Left-count rank $\mathrm{rank}(x, u) = \#(x \cap [0, u))$ indexing points of `x ∩ [0, 1]`. -/
def mcPointRank (x : PointConfig ℝ) (u : ℝ) : ℕ := (x.pts ∩ Ico 0 u).ncard

/-- Defining equation for `mcPointRank`. -/
theorem mcPointRank_def (x : PointConfig ℝ) (u : ℝ) :
    mcPointRank x u = (x.pts ∩ Ico 0 u).ncard := (rfl)

/-- On any configuration `x` supported in `[0, 1]`, `mcPointRank x` is strictly monotone on
`x.pts` (hence injective on `x.pts`). -/
theorem mcPointRank_strictMonoOn {x : PointConfig ℝ} (hx : x.pts ⊆ Icc (0 : ℝ) 1) :
    StrictMonoOn (mcPointRank x) x.pts := fun u hu v _ huv ↦
  Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset
    (Set.inter_subset_inter_right x.pts (Ico_subset_Ico_right huv.le))).mpr
    ⟨u, ⟨hu, (hx hu).1, huv⟩, fun h ↦ lt_irrefl u h.2.2⟩)
    (x.finite_inter (Metric.isBounded_Ico 0 v))

/-- Validation configuration obtained by thinning `ω.1` on `[0, 1]` via the rank-indexed
Bernoulli marks `ω.2 k i`. -/
def mcThinVal (k : ℕ) (i : Fin k)
    (ω : PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool)) : PointConfig ℝ :=
  ω.1.window {u | u ∈ Icc (0 : ℝ) 1 ∧ ω.2 k i (mcPointRank ω.1 u) = true}

/-- Defining equation for `mcThinVal`. -/
theorem mcThinVal_def (k : ℕ) (i : Fin k)
    (ω : PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool)) : mcThinVal k i ω =
      ω.1.window {u | u ∈ Icc (0 : ℝ) 1 ∧ ω.2 k i (mcPointRank ω.1 u) = true} := (rfl)

/-- Training configuration `ω.1 \ mcThinVal k i ω` paired with `mcThinVal k i`. -/
def mcThinTrain (k : ℕ) (i : Fin k)
    (ω : PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool)) : PointConfig ℝ :=
  ω.1.eraseSet (mcThinVal k i ω).pts

/-- Defining equation for `mcThinTrain`. -/
theorem mcThinTrain_def (k : ℕ) (i : Fin k)
    (ω : PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool)) :
    mcThinTrain k i ω = ω.1.eraseSet (mcThinVal k i ω).pts := (rfl)

private lemma measurable_mcThinVal (k : ℕ) (i : Fin k) : Measurable (mcThinVal k i) := by
  let rankUnit : PointConfig ℝ → ℝ → ℕ := fun x u ↦ (x.pts ∩ (Icc (0 : ℝ) 1 ∩ Iio u)).ncard
  have hrank_eq {x : PointConfig ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      rankUnit x u = mcPointRank x u := congrArg Set.ncard <| Set.ext fun z ↦ by
    simp only [mem_inter_iff, mem_Icc, mem_Iio, mem_Ico]
    exact ⟨fun ⟨hx, ⟨hz0, _⟩, hzu⟩ ↦ ⟨hx, hz0, hzu⟩,
      fun ⟨hx, hz0, hzu⟩ ↦ ⟨hx, ⟨hz0, hzu.le.trans hu.2⟩, hzu⟩⟩
  have hrank_meas : Measurable fun p : PointConfig ℝ × ℝ ↦ rankUnit p.1 p.2 := by
    rw [show (fun p : PointConfig ℝ × ℝ ↦ rankUnit p.1 p.2) = (fun q : ℝ × PointConfig ℝ ↦
          ((q.2.pts ∩ Icc (0 : ℝ) 1) ∩ {y | (q.1, y) ∈ {q : ℝ × ℝ | q.2 < q.1}}).ncard) ∘
        Prod.swap from by
      ext ⟨x, u⟩; exact congrArg Set.ncard (Set.ext fun z ↦ by simp [mem_inter_iff, and_assoc])]
    exact (measurable_ncard_inter_pred (Metric.isBounded_Icc 0 1) measurableSet_Icc
      (measurableSet_lt measurable_snd measurable_fst)).comp measurable_swap
  have hmark_eval : Measurable fun q : ((k : ℕ) → Fin k → ℕ → Bool) × ℕ ↦ q.1 k i q.2 := by
    intro s _; rw [show (fun q : ((k : ℕ) → Fin k → ℕ → Bool) × ℕ ↦ q.1 k i q.2) ⁻¹' s =
        ⋃ n : ℕ, {q | q.2 = n} ∩ {q | q.1 k i n ∈ s} from by ext ⟨m, r⟩; simp]
    refine MeasurableSet.iUnion fun n ↦ (measurable_snd (measurableSet_singleton n)).inter ?_
    have hmn : Measurable fun q : ((k : ℕ) → Fin k → ℕ → Bool) × ℕ ↦ q.1 k i n :=
      (measurable_pi_apply n).comp ((measurable_pi_apply i).comp
        ((measurable_pi_apply k).comp measurable_fst))
    exact hmn s.toFinite.measurableSet
  let M_space := PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool)
  let P_val : Set (M_space × ℝ) := {q | q.1.2 k i (rankUnit q.1.1 q.2) = true}
  have hP_val : MeasurableSet P_val :=
    (hmark_eval.comp ((measurable_snd.comp measurable_fst).prodMk
      (hrank_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      (measurableSet_singleton true)
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  rw [show (fun ω : M_space ↦ ((mcThinVal k i ω).pts ∩ Λ).ncard) =
      (fun q : M_space × PointConfig ℝ ↦
        ((q.2.pts ∩ (Λ ∩ Icc (0 : ℝ) 1)) ∩ {u | (q.1, u) ∈ P_val}).ncard) ∘
        fun ω ↦ (ω, ω.1) from by
    ext ω; refine congrArg Set.ncard (Set.ext fun u ↦ ?_)
    simp only [mcThinVal_def, PointConfig.pts_window, mem_inter_iff, mem_ofPred_eq, P_val]
    exact ⟨fun ⟨⟨hux, huI, hub⟩, huΛ⟩ ↦ ⟨⟨hux, huΛ, huI⟩, by rwa [hrank_eq huI]⟩,
      fun ⟨⟨hux, huΛ, huI⟩, hub⟩ ↦ ⟨⟨hux, huI, by rwa [← hrank_eq huI]⟩, huΛ⟩⟩]
  exact (measurable_ncard_inter_pred ((Metric.isBounded_Icc 0 1).subset inter_subset_right)
    (hΛm.inter measurableSet_Icc) hP_val).comp (measurable_id.prodMk measurable_fst)

private lemma ae_window_Icc_mcThinMeasure :
    ∀ᵐ ω ∂mcThinMeasure, ω.1.window (Icc (0 : ℝ) 1) = ω.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_iff.mpr ((prob_compl_eq_zero_iff
    (measurableSet_eq_fun (measurable_window_of_measurableSet measurableSet_Icc)
      measurable_id)).mpr (windowPoissonConfigMeasure_window_eq_self 1 volume measurableSet_Icc)))

/-- `mcThinVal` and `mcThinTrain` satisfy `IsMonteCarloCV mcThinMeasure Prod.fst
mcRetentionProb`. -/
theorem isMonteCarloCV_mcThinVal :
    IsMonteCarloCV mcThinMeasure Prod.fst mcRetentionProb mcThinTrain mcThinVal := by
  rw [isMonteCarloCV_iff]
  refine ⟨fun k i ω ↦ ?_, measurable_mcThinVal, fun k g hg ⟨C, hC⟩ ↦ ?_⟩
  · rw [isCVSplit_iff]; refine ⟨?_, rfl⟩
    rw [mcThinVal_def, PointConfig.pts_window]; exact inter_subset_left
  · let M₀ : Measure ((k : ℕ) → Fin k → ℕ → Bool) := Measure.infinitePi mcMarkLaw
    let F₀ : PointConfig ℝ → ℝ := fun x ↦ ∫ m, g x (fun i ↦ mcThinVal k i (x, m)) ∂M₀
    have hg_joint : Measurable fun q : PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool) ↦
        g q.1 (fun i ↦ mcThinVal k i q) :=
      hg.comp (measurable_fst.prodMk (Measurable.of_eval fun i ↦ measurable_mcThinVal k i))
    have hF₀_sm : StronglyMeasurable F₀ := hg_joint.stronglyMeasurable.integral_prod_right'
    have hg_int : Integrable (fun ω ↦ g ω.1 (fun i ↦ mcThinVal k i ω)) mcThinMeasure :=
      Integrable.of_bound hg_joint.aestronglyMeasurable (max C 0) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hC _ _).trans (le_max_left C 0))
    have hF₀_int : Integrable (fun ω ↦ F₀ ω.1) mcThinMeasure := Integrable.of_bound
      (hF₀_sm.measurable.comp measurable_fst).aestronglyMeasurable (max C 0)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
          (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const (max C 0))
          (Eventually.of_forall fun m ↦ (hC _ _).trans (le_max_left C 0))).trans_eq
          (by simp [integral_const])))
    have hce : mcThinMeasure[fun ω ↦ g ω.1 (fun i ↦ mcThinVal k i ω) | trainSigma Prod.fst] =ᵐ[
        mcThinMeasure] fun ω ↦ F₀ ω.1 := by
      refine (ae_eq_condExp_of_forall_setIntegral_eq (trainSigma_le measurable_fst) hg_int
        (fun _ _ _ ↦ hF₀_int.integrableOn) (fun s hs _ ↦ ?_)
        (stronglyMeasurable_trainSigma_comp Prod.fst hF₀_sm.measurable).aestronglyMeasurable
        ).symm
      rw [trainSigma_def] at hs; rcases hs with ⟨s₀, hs₀, rfl⟩
      rw [show (Prod.fst ⁻¹' s₀ : Set (PointConfig ℝ × ((k : ℕ) → Fin k → ℕ → Bool))) =
          s₀ ×ˢ Set.univ from by ext; simp, mcThinMeasure_def]
      rw [MeasureTheory.setIntegral_prod _ (mcThinMeasure_def ▸ hF₀_int.integrableOn),
        MeasureTheory.setIntegral_prod _ (mcThinMeasure_def ▸ hg_int.integrableOn)]
      refine setIntegral_congr_fun hs₀ fun x _ ↦ ?_
      simp only [Measure.restrict_univ, integral_const, probReal_univ, smul_eq_mul, one_mul]; rfl
    refine hce.trans ?_; filter_upwards [ae_window_Icc_mcThinMeasure] with ω hxw
    have hxsub : ω.1.pts ⊆ Icc (0 : ℝ) 1 := by
      rw [← hxw, PointConfig.pts_window]; exact inter_subset_right
    have hxfin : ω.1.pts.Finite :=
      (ω.1.finite_inter (Metric.isBounded_Icc 0 1)).subset (Set.subset_inter Subset.rfl hxsub)
    classical
    let _ : Fintype ω.1.pts := hxfin.fintype
    let ψ₁ : ((k : ℕ) → Fin k → ℕ → Bool) → (Fin k → ℕ → Bool) := fun m ↦ m k
    let ψ₂ : (Fin k → ℕ → Bool) → (Fin k → ω.1.pts → Bool) :=
      fun b i u ↦ b i (mcPointRank ω.1 u.1)
    let ψ₃ : (Fin k → ω.1.pts → Bool) → (Fin k → PointConfig ℝ) :=
      fun b i ↦ thinConfigByMarks ω.1 (b i)
    have hψ₁ : Measurable ψ₁ := measurable_pi_apply k
    have hψ₂ : Measurable ψ₂ := Measurable.of_eval fun i ↦
      Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp (measurable_pi_apply i)
    have hψ₃ : Measurable ψ₃ := Measurable.of_eval fun i ↦
      (measurable_thinConfigByMarks_of_finite hxfin).comp (measurable_pi_apply i)
    have hcomp_eq (m : (k : ℕ) → Fin k → ℕ → Bool) :
        (fun i ↦ mcThinVal k i (ω.1, m)) = ψ₃ (ψ₂ (ψ₁ m)) := by
      ext i u; simp only [mcThinVal_def, ψ₃, ψ₂, ψ₁, PointConfig.pts_window,
        mem_pts_thinConfigByMarks, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨hux, _, hm⟩ ↦ ⟨hux, hm⟩, fun ⟨hux, hm⟩ ↦ ⟨hux, hxsub hux, hm⟩⟩
    have hmap₂ : (mcMarkLaw k).map ψ₂ = Measure.pi fun _ : Fin k ↦
        Measure.pi fun _ : ω.1.pts ↦ bernoulliMeasure true false (mcRetentionProb k) := by
      let φx : (ℕ → Bool) → (ω.1.pts → Bool) := fun c u ↦ c (mcPointRank ω.1 u.1)
      have hφx_meas : Measurable φx := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hmap_inner : (Measure.infinitePi fun _ : ℕ ↦
            bernoulliMeasure true false (mcRetentionProb k)).map φx =
          Measure.pi fun _ : ω.1.pts ↦ bernoulliMeasure true false (mcRetentionProb k) := by
        rw [← Measure.infinitePi_eq_pi _]
        exact Measure.map_infinitePi_infinitePi_of_inj fun u v huv ↦
          Subtype.ext ((mcPointRank_strictMonoOn hxsub).injOn u.2 v.2 huv)
      change (Measure.infinitePi fun _ : Fin k ↦ Measure.infinitePi fun _ : ℕ ↦
          bernoulliMeasure true false (mcRetentionProb k)).map (fun b i ↦ φx (b i)) = _
      rw [Measure.infinitePi_map_pi _ fun _ ↦ hφx_meas]; simp_rw [hmap_inner]
      exact Measure.infinitePi_eq_pi _
    have hmap₃ : (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : ω.1.pts ↦
          bernoulliMeasure true false (mcRetentionProb k)).map ψ₃ =
        Measure.pi fun _ : Fin k ↦ bernoulliThinningLaw ω.1 (mcRetentionProb k) := by
      simp_rw [bernoulliThinningLaw_of_finite ω.1 (mcRetentionProb k) hxfin]
      exact Measure.pi_map_pi (μ := fun _ : Fin k ↦ Measure.pi fun _ : ω.1.pts ↦
          bernoulliMeasure true false (mcRetentionProb k))
        (f := fun _ : Fin k ↦ thinConfigByMarks ω.1)
        fun _ ↦ (measurable_thinConfigByMarks_of_finite hxfin).aemeasurable
    have hg_x_meas : Measurable (g ω.1) := hg.comp (measurable_const.prodMk measurable_id)
    dsimp only [F₀]; simp_rw [hcomp_eq]
    rw [show (fun m ↦ g ω.1 (ψ₃ (ψ₂ (ψ₁ m)))) = fun m ↦ g ω.1 ((ψ₃ ∘ ψ₂ ∘ ψ₁) m) from rfl,
      ← integral_map (hψ₃.comp (hψ₂.comp hψ₁)).aemeasurable hg_x_meas.aestronglyMeasurable,
      ← Measure.map_map hψ₃ (hψ₂.comp hψ₁), ← Measure.map_map hψ₂ hψ₁,
      Measure.infinitePi_map_eval mcMarkLaw k, hmap₂, hmap₃]

/-- **Non-vacuity concrete witness (`bernoulliThinningCV`)**: Theorem 2's hypotheses are jointly
inhabited on the canonical unit-interval Poisson point process with independent Bernoulli($p_k$)
cross-validation marks, yielding convergence in probability of `mcAvgPredError` to
`innovationError`. -/
theorem bernoulliThinningCV :
    TendstoInMeasure mcThinMeasure
      (fun k ω ↦ mcAvgPredError (volume : Measure ℝ) (fun _ _ ↦ 1)
        (fun k _ _ _ ↦ (mcRetentionProb k : ℝ)) mcThinTrain mcThinVal mcRetentionProb
        (Icc (0 : ℝ) 1) k ω)
      atTop (fun ω ↦ innovationError (volume : Measure ℝ) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
        (Icc (0 : ℝ) 1) ω.1) := by
  have hMC := isMonteCarloCV_mcThinVal
  have hXfin : ∀ᵐ ω ∂mcThinMeasure, ω.1.pts.Finite := by
    filter_upwards [ae_window_Icc_mcThinMeasure] with ω hxw
    exact (ω.1.finite_inter (Metric.isBounded_Icc 0 1)).subset (Set.subset_inter Subset.rfl
      (by rw [← hxw, PointConfig.pts_window]; exact inter_subset_right))
  refine tendstoInMeasure_mcAvgPredError_innovationError mcThinMeasure (volume : Measure ℝ)
    Prod.fst measurable_fst hXfin mcThinTrain mcThinVal hMC (fun _ _ ↦ 1) (fun _ _ ↦ 1)
    measurable_const measurable_const 1 1 (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun k _ _ _ ↦ (mcRetentionProb k : ℝ)) (fun _ _ ↦ measurable_const)
    (fun k _ i u ↦ Eventually.of_forall fun ω ↦ by
      dsimp only; rw [pplCompensator_def, congrFun (pplWeight_eq_of_const_condIntensity
        mcThinMeasure (ρ := fun _ ↦ (1 : ℝ)) (fun _ ↦ (mcRetentionProb k : ℝ))
        (measurable_train_of_isCVSplit measurable_fst (hMC.2.1 k i) (hMC.1 k i))
        (mcThinVal k i) (u := u) one_ne_zero) ω, mul_one])
    (fun _ _ _ _ ↦ integrable_const _) (fun _ _ _ _ _ h0 ↦ absurd h0 one_ne_zero)
    (Icc (0 : ℝ) 1) (Metric.isBounded_Icc 0 1) measurableSet_Icc

/-- **Corollary 1 (`\label{cor:ConditionsThm}`, part 1)**: uniform two-sided exponential bounds
on a Gibbs conditional intensity $\lambda_\theta(u \mid \mathbf{x}) =
\exp(\Phi_1(u;\theta) + \Phi_2(u,\mathbf{x};\theta))$ from uniform bounds on $\Phi_1, \Phi_2$. -/
theorem gibbsCondIntensity_bounded_and_pos {Θ S : Type*} [Bornology S]
    (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ)
    {B₁ B₂ : ℝ} (hΦ₁ : ∀ u, |Φ₁ u θ| ≤ B₁) (hΦ₂ : ∀ u x, |Φ₂ u x θ| ≤ B₂)
    (u : S) (x : PointConfig S) :
    Real.exp (-B₁ - B₂) ≤ gibbsCondIntensity Φ₁ Φ₂ θ u x ∧
      gibbsCondIntensity Φ₁ Φ₂ θ u x ≤ Real.exp (B₁ + B₂) := by
  have h1 := abs_le.mp (hΦ₁ u); have h2 := abs_le.mp (hΦ₂ u x); rw [gibbsCondIntensity_def]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- **Corollary 1 (`\label{cor:ConditionsThm}`, part 2)**: for any Gibbs conditional intensity
with uniformly bounded interaction potential $\Phi_2$, the ratio integrability condition
`hQuotInt` and absolute-continuity condition `hzero` of Theorem 2 hold automatically. -/
theorem gibbs_quotInt_and_zero {Ω Θ S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] (P : Measure Ω) [IsFiniteMeasure P]
    (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ)
    (hΦ₂Meas : Measurable fun p : S × PointConfig S ↦ Φ₂ p.1 p.2 θ)
    {B₂ : ℝ} (hΦ₂Bdd : ∀ u x, |Φ₂ u x θ| ≤ B₂)
    {X X_T : Ω → PointConfig S} (hX : Measurable X) (hXT : Measurable X_T) (u : S) :
    Integrable (fun ω ↦
        gibbsCondIntensity Φ₁ Φ₂ θ u (X ω) / gibbsCondIntensity Φ₁ Φ₂ θ u (X_T ω)) P ∧
      ∀ ω, gibbsCondIntensity Φ₁ Φ₂ θ u (X_T ω) = 0 →
        gibbsCondIntensity Φ₁ Φ₂ θ u (X ω) = 0 := by
  refine ⟨?_, fun ω h0 ↦ absurd h0 (gibbsCondIntensity_ne_zero Φ₁ Φ₂ θ u (X_T ω))⟩
  have hmeas_u : Measurable fun x : PointConfig S ↦ Φ₂ u x θ :=
    hΦ₂Meas.comp (measurable_const.prodMk measurable_id)
  rw [show (fun ω ↦ gibbsCondIntensity Φ₁ Φ₂ θ u (X ω) / gibbsCondIntensity Φ₁ Φ₂ θ u (X_T ω)) =
      fun ω ↦ Real.exp (Φ₂ u (X ω) θ - Φ₂ u (X_T ω) θ) from funext fun ω ↦ by
        rw [gibbsCondIntensity_def, gibbsCondIntensity_def, ← Real.exp_sub]; congr 1; ring]
  refine Integrable.of_bound (Real.continuous_exp.measurable.comp
    ((hmeas_u.comp hX).sub (hmeas_u.comp hXT))).aestronglyMeasurable (Real.exp (2 * B₂))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    (by linarith [(abs_le.mp (hΦ₂Bdd u (X ω))).2, (abs_le.mp (hΦ₂Bdd u (X_T ω))).1])

/-- **Corollary 1 (`\label{cor:ConditionsThm}`, part 3a)**: uniform boundedness of
`powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)` for $\alpha \ge 0$. -/
theorem powerTestFun_gibbsCondIntensity_bounded {Θ S : Type*} [Bornology S]
    (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ)
    {B₁ B₂ α : ℝ} (hα : 0 ≤ α) (hΦ₁ : ∀ u, |Φ₁ u θ| ≤ B₁) (hΦ₂ : ∀ u x, |Φ₂ u x θ| ≤ B₂)
    (u : S) (x : PointConfig S) :
    |powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ) u x| ≤ (Real.exp (-B₁ - B₂)) ^ (-α) := by
  have hp := gibbsCondIntensity_pos Φ₁ Φ₂ θ u x
  rw [powerTestFun_def, one_div, ← Real.rpow_neg hp.le, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _)
    (gibbsCondIntensity_bounded_and_pos Φ₁ Φ₂ θ hΦ₁ hΦ₂ u x).1 (neg_nonpos.mpr hα)

/-- **Corollary 1 (`\label{cor:ConditionsThm}`, part 3b, repaired)**: when the weight factor
`V u x` admits a uniform positive lower bound `0 < c₀ ≤ V u x` (or $\alpha = 0$), the power test
function `powerTestFun α (fun u x ↦ V u x * gibbsCondIntensity Φ₁ Φ₂ θ u x)` is uniformly
bounded. -/
theorem powerTestFun_pplCompensator_bounded_of_lower {Θ S : Type*} [Bornology S]
    (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ)
    (V : S → PointConfig S → ℝ) {B₁ B₂ α c₀ : ℝ} (hα : 0 ≤ α) (hc₀ : 0 < c₀)
    (hV : ∀ u x, c₀ ≤ V u x) (hΦ₁ : ∀ u, |Φ₁ u θ| ≤ B₁) (hΦ₂ : ∀ u x, |Φ₂ u x θ| ≤ B₂)
    (u : S) (x : PointConfig S) :
    |powerTestFun α (fun u x ↦ V u x * gibbsCondIntensity Φ₁ Φ₂ θ u x) u x| ≤
      (c₀ * Real.exp (-B₁ - B₂)) ^ (-α) := by
  have hp : 0 < V u x * gibbsCondIntensity Φ₁ Φ₂ θ u x :=
    mul_pos (hc₀.trans_le (hV u x)) (gibbsCondIntensity_pos Φ₁ Φ₂ θ u x)
  rw [powerTestFun_def, one_div, ← Real.rpow_neg hp.le, abs_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ (Real.exp_pos _))
    (mul_le_mul (hV u x) (gibbsCondIntensity_bounded_and_pos Φ₁ Φ₂ θ hΦ₁ hΦ₂ u x).1
      (Real.exp_pos _).le (hc₀.trans_le (hV u x)).le) (neg_nonpos.mpr hα)

/-- **Corollary 1 (`\label{cor:ConditionsThm}`, main convergence link)**: under bounded Gibbs
potentials and a uniformly positive-bounded weight factor `V u x ≥ c₀ > 0` (covering e.g.
$\alpha = 0$ `rawTestFun` via `V = 1, c₀ = 1`), `mcAvgPredError` with `powerTestFun` converges in
probability to the Gibbs innovation error via Theorem 2. -/
theorem tendstoInMeasure_mcAvgPredError_gibbs {Ω Θ S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (X : Ω → PointConfig S) (hX : Measurable X)
    (hXfin : ∀ᵐ ω ∂P, (X ω).pts.Finite)
    (X_T X_V : (k : ℕ) → Fin k → Ω → PointConfig S)
    (hMC : IsMonteCarloCV P X mcRetentionProb X_T X_V)
    (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ)
    (hΦ₁Meas : Measurable fun u : S ↦ Φ₁ u θ)
    (hΦ₂Meas : Measurable fun p : S × PointConfig S ↦ Φ₂ p.1 p.2 θ)
    {B₁ B₂ α c₀ : ℝ} (hα : 0 ≤ α) (hc₀ : 0 < c₀)
    (hΦ₁Bdd : ∀ u, |Φ₁ u θ| ≤ B₁) (hΦ₂Bdd : ∀ u x, |Φ₂ u x θ| ≤ B₂)
    (V : S → PointConfig S → ℝ) (hVMeas : Measurable (Function.uncurry V))
    (hV : ∀ u x, c₀ ≤ V u x)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k i, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k, 2 ≤ k → ∀ (i : Fin k) u, (fun ω ↦ ξ k i u (X_T k i ω)) =ᵐ[P]
      fun ω ↦ pplCompensator P (gibbsCondIntensity Φ₁ Φ₂ θ) (fun _ ↦ (mcRetentionProb k : ℝ))
        (X_T k i) (X_V k i) u ω)
    (A : Set S) (hAb : IsBounded A) (hAm : MeasurableSet A) :
    TendstoInMeasure P
      (fun k ω ↦ mcAvgPredError μ
        (powerTestFun α (fun u x ↦ V u x * gibbsCondIntensity Φ₁ Φ₂ θ u x))
        ξ X_T X_V mcRetentionProb A k ω)
      atTop
      (fun ω ↦ innovationError μ (gibbsCondIntensity Φ₁ Φ₂ θ)
        (powerTestFun α (fun u x ↦ V u x * gibbsCondIntensity Φ₁ Φ₂ θ u x)) A (X ω)) := by
  have hLamMeas : Measurable (Function.uncurry (gibbsCondIntensity Φ₁ Φ₂ θ)) := by
    rw [show Function.uncurry (gibbsCondIntensity Φ₁ Φ₂ θ) = fun p ↦
      Real.exp (Φ₁ p.1 θ + Φ₂ p.1 p.2 θ) from funext fun _ ↦ gibbsCondIntensity_def _ _ _ _ _]
    exact Real.continuous_exp.measurable.comp ((hΦ₁Meas.comp measurable_fst).add hΦ₂Meas)
  have hHMeas : Measurable (Function.uncurry
      (powerTestFun α (fun u x ↦ V u x * gibbsCondIntensity Φ₁ Φ₂ θ u x))) := by
    rw [show Function.uncurry (powerTestFun α (fun u x ↦ V u x * gibbsCondIntensity Φ₁ Φ₂ θ u x))
        = fun p ↦ 1 / (V p.1 p.2 * gibbsCondIntensity Φ₁ Φ₂ θ p.1 p.2) ^ α from
      funext fun _ ↦ powerTestFun_def _ _ _ _]
    exact measurable_const.div ((hVMeas.mul hLamMeas).pow measurable_const)
  refine tendstoInMeasure_mcAvgPredError_innovationError P μ X hX hXfin X_T X_V hMC
    (gibbsCondIntensity Φ₁ Φ₂ θ) _ hLamMeas hHMeas (Real.exp (B₁ + B₂))
    ((c₀ * Real.exp (-B₁ - B₂)) ^ (-α))
    (fun u x ↦ by rw [abs_of_pos (gibbsCondIntensity_pos Φ₁ Φ₂ θ u x)]; exact
      (gibbsCondIntensity_bounded_and_pos Φ₁ Φ₂ θ hΦ₁Bdd hΦ₂Bdd u x).2)
    (powerTestFun_pplCompensator_bounded_of_lower Φ₁ Φ₂ θ V hα hc₀ hV hΦ₁Bdd hΦ₂Bdd)
    ξ hξMeas hξ_eq (fun k _ i u ↦ (gibbs_quotInt_and_zero P Φ₁ Φ₂ θ hΦ₂Meas hΦ₂Bdd hX
      (measurable_train_of_isCVSplit hX (hMC.2.1 k i) (hMC.1 k i)) u).1)
    (fun _ _ _ _ _ h0 ↦ absurd h0 (gibbsCondIntensity_ne_zero Φ₁ Φ₂ θ _ _)) A hAb hAm

/-- At $u \in b(y, R)$ ($y \in \mathbf{x}$), `hardCoreCondIntensity β R u x` vanishes. -/
theorem hardCoreCondIntensity_eq_zero_of_mem_closedBall {S : Type*} [MetricSpace S] (β R : ℝ)
    {u y : S} {x : PointConfig S} (hy : y ∈ x.pts) (hu : u ∈ Metric.closedBall y R) :
    hardCoreCondIntensity β R u x = 0 := by
  rw [hardCoreCondIntensity_def]
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_iUnion₂.mpr ⟨y, hy, hu⟩)) _

/-- **Hard-core unboundedness obstruction** (`main.tex:776-780`): for any $y \in \mathbf{x}$ and
$u \in b(y, R)$, the extended power-test denominator `(ENNReal.ofReal (hardCoreCondIntensity β R u
x)) ^ α` vanishes for $\alpha > 0$, making
`1 / (ENNReal.ofReal (hardCoreCondIntensity β R u x)) ^ α = ⊤` unless truncated. -/
theorem hardCoreCondIntensity_powerTestFun_unbounded {S : Type*} [MetricSpace S] (β R : ℝ)
    {α : ℝ} (hα : 0 < α) {u y : S} {x : PointConfig S} (hy : y ∈ x.pts)
    (hu : u ∈ Metric.closedBall y R) :
    (1 : ℝ≥0∞) / (ENNReal.ofReal (hardCoreCondIntensity β R u x)) ^ α = ⊤ := by
  rw [hardCoreCondIntensity_eq_zero_of_mem_closedBall β R hy hu, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_pos hα]; simp

/-- **Upper-truncated test function** `min (h u x) C` ensuring uniform boundedness for
nonnegative test functions (`main.tex:778-780`). -/
def truncatedTestFun {S : Type*} [Bornology S] (h : S → PointConfig S → ℝ) (C : ℝ) (u : S)
    (x : PointConfig S) : ℝ := min (h u x) C

/-- Defining equation for `truncatedTestFun`. -/
theorem truncatedTestFun_def {S : Type*} [Bornology S] (h : S → PointConfig S → ℝ) (C : ℝ) (u : S)
    (x : PointConfig S) : truncatedTestFun h C u x = min (h u x) C := (rfl)

/-- Measurability of `truncatedTestFun h C` from measurability of `h`. -/
theorem measurable_truncatedTestFun {S : Type*} [Bornology S] [MeasurableSpace S]
    {h : S → PointConfig S → ℝ} (hh : Measurable (Function.uncurry h)) (C : ℝ) :
    Measurable (Function.uncurry (truncatedTestFun h C)) := hh.min measurable_const

/-- Uniform bound `|truncatedTestFun h C u x| ≤ C` whenever `0 ≤ h u x` and `0 ≤ C`. -/
theorem abs_truncatedTestFun_le {S : Type*} [Bornology S] {h : S → PointConfig S → ℝ}
    (hh0 : ∀ u x, 0 ≤ h u x) {C : ℝ} (hC : 0 ≤ C) (u : S) (x : PointConfig S) :
    |truncatedTestFun h C u x| ≤ C := by
  rw [truncatedTestFun_def, abs_of_nonneg (le_min (hh0 u x) hC)]; exact min_le_right _ _

end WitnessAndCorollary

end Papers.arxiv_2405_19523
