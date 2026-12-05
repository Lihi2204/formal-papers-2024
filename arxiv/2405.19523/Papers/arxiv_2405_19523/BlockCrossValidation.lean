module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v1), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.PPLExpectation
public import Papers.arxiv_2405_19523.ConvergenceInProb
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.Moments.ConditionalCovariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.Convergence

/-!
# Block Cross-Validation Convergence to Takacs–Fiksel Estimation

Formalization of Section 3 Theorem 3 (`\label{thm:TF_Block}`) and the block cross-validation
specialization of Corollary 1 (`\label{cor:ConditionsThm}`) from Jansson and Cronie
(`arXiv:2405.19523v1`), establishing convergence in probability of the sum of block
cross-validation prediction errors to the Takacs–Fiksel innovation on `X ∩ A`.

## Main declarations

- `blockSumPredError`, `blockCell`, `sum_configWindowSum_blockCVSplit`: block CV sum and helpers.
- `tendstoInMeasure_blockDelta2`: shared compensator $L^2$-convergence via $L^2$-Minkowski and
  Lévy's upward theorem (`MemLp.tendsto_eLpNorm_condExp`).
- `tendstoInMeasure_blockSumPredError_diam`, `tendstoInMeasure_blockSumPredError_measure`:
  Theorem 3a (metric diameter refinement + diffuse singletons) and Theorem 3b (cell-measure
  refinement + null-set avoidance + pair-intensity bound).
- `nullAvoidance_of_isPapangelouGNZ`, `pairBound_of_isPapangelouGNZ`,
  `tendstoInMeasure_blockSumPredError_of_isPapangelouGNZ`: automatic derivation from GNZ.
- `dyadicSplitPartition`, `tendstoInMeasure_blockSumPredError_dyadicPoisson`: concrete dyadic
  partition on $[0, 1) \subseteq \mathbb{R}$ and Poisson witness for Theorem 3a.
- `cor_conditionsThm_block`, `cor_conditionsThm_block_measure`: Corollary 1 for bounded Gibbs.

## Source correspondence and errata

- `main.tex` (`arXiv:2405.19523v1`), Section 3 Theorem 3
  (`\label{thm:TF_Block}`), Corollary 1 (`\label{cor:ConditionsThm}`), Appendix A.1.2.
- `main.tex:741` writes $A_{ik} \subseteq A_{j(k+1)}$; formalized as nested refinement
  $A_{j, k+1} \subseteq A_{i, k}$, and repaired from $\max_i |A_{ik}| \to 0$ to either metric
  diameters $\to 0$ with diffuse singletons (3a) or null avoidance + quadratic pair bound (3b).
- For block retention $p_{ik}(u) = \mathbf{1}\{u \in A_{ik}\}$, Corollary 1 for `powerTestFun`
  ($\alpha \ge 0$) applies to bounded Gibbs intensities and positive-lower-bounded $\xi$.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 1. Block cross-validation definitions and partition helpers -/

/-- Sum of block cross-validation prediction errors over `{A_part k i}` of `A`:
$\sum_{i=1}^k \mathcal{I}_{\xi_{k,i}}^{h}(A; X_{k,i}^V, X_{k,i}^T)$. -/
def blockSumPredError {Ω S : Type*} [Bornology S] [MeasurableSpace S] (μ : Measure S)
    (h : S → PointConfig S → ℝ) (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (A_part : (k : ℕ) → Fin k → Set S) (X : Ω → PointConfig S) (A : Set S) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin k, predictionError μ (ξ k i) h A (blockCVSplit (A_part k i) ((X ω).window A)).val
    (blockCVSplit (A_part k i) ((X ω).window A)).train

/-- Defining equation for `blockSumPredError`. -/
theorem blockSumPredError_def {Ω S : Type*} [Bornology S] [MeasurableSpace S] (μ : Measure S)
    (h : S → PointConfig S → ℝ) (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (A_part : (k : ℕ) → Fin k → Set S) (X : Ω → PointConfig S) (A : Set S) (k : ℕ) (ω : Ω) :
    blockSumPredError μ h ξ A_part X A k ω = ∑ i : Fin k, predictionError μ (ξ k i) h A
      (blockCVSplit (A_part k i) ((X ω).window A)).val
      (blockCVSplit (A_part k i) ((X ω).window A)).train := (rfl)

/-- Unique partition cell $A_k(u)$ containing $u$ (or $\emptyset$ if $u$ lies in no cell). -/
def blockCell {S : Type*} (A_part : (k : ℕ) → Fin k → Set S) (k : ℕ) (u : S) : Set S := by
  classical exact if h : ∃ i : Fin k, u ∈ A_part k i then A_part k h.choose else ∅

/-- Defining equation for `blockCell`. -/
theorem blockCell_def {S : Type*} (A_part : (k : ℕ) → Fin k → Set S) (k : ℕ) (u : S) :
    blockCell A_part k u =
      by classical exact if h : ∃ i : Fin k, u ∈ A_part k i then A_part k h.choose else ∅ :=
  (rfl)

/-- When `{A_part k i}` are pairwise disjoint and `u ∈ A_part k i`, `blockCell A_part k u` equals
`A_part k i`. -/
theorem blockCell_eq_of_mem {S : Type*} {A_part : (k : ℕ) → Fin k → Set S} {k : ℕ}
    (hDisj : Pairwise (Disjoint on A_part k)) {i : Fin k} {u : S} (hu : u ∈ A_part k i) :
    blockCell A_part k u = A_part k i := by
  classical
  rw [blockCell_def]; split_ifs with hex
  · rw [show hex.choose = i by by_contra hne; exact (hDisj hne).le_bot ⟨hex.choose_spec, hu⟩]
  · exact False.elim (hex ⟨i, hu⟩)

/-- When `u` belongs to no cell `A_part k i`, `blockCell A_part k u = ∅`. -/
theorem blockCell_eq_empty_of_notMem {S : Type*} {A_part : (k : ℕ) → Fin k → Set S} {k : ℕ}
    {u : S} (hu : ∀ i : Fin k, u ∉ A_part k i) : blockCell A_part k u = ∅ := by
  classical
  rw [blockCell_def]; split_ifs with hex
  exacts [False.elim (hu hex.choose hex.choose_spec), rfl]

/-- If `u ∈ ⋃ i, A_part k i`, then `u ∈ blockCell A_part k u`. -/
theorem mem_blockCell_of_mem {S : Type*} {A_part : (k : ℕ) → Fin k → Set S} {k : ℕ} {u : S}
    (hu : u ∈ ⋃ i : Fin k, A_part k i) : u ∈ blockCell A_part k u := by
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.mp hu; rw [blockCell_def]
  split_ifs with hex; exacts [hex.choose_spec, False.elim (hex ⟨i, hi⟩)]

/-- Measurability of `blockCell A_part k u` when every cell `A_part k i` is measurable. -/
theorem measurableSet_blockCell {S : Type*} [MeasurableSpace S]
    {A_part : (k : ℕ) → Fin k → Set S} {k : ℕ}
    (hMeas : ∀ i : Fin k, MeasurableSet (A_part k i)) (u : S) :
    MeasurableSet (blockCell A_part k u) := by
  classical
  rw [blockCell_def]; split_ifs with hex; exacts [hMeas hex.choose, MeasurableSet.empty]

/-- Containment `blockCell A_part k u ⊆ A` whenever every cell `A_part k i ⊆ A`. -/
theorem blockCell_subset {S : Type*} {A_part : (k : ℕ) → Fin k → Set S} {k : ℕ} {A : Set S}
    (hSub : ∀ i : Fin k, A_part k i ⊆ A) (u : S) : blockCell A_part k u ⊆ A := by
  classical
  rw [blockCell_def]; split_ifs with hex; exacts [hSub hex.choose, empty_subset A]

/-- For `Si ⊆ A`, the training set of `blockCVSplit Si (x.window A)` is `x.window (A \ Si)`. -/
theorem train_blockCVSplit_window_sdiff {S : Type*} [Bornology S] {Si A : Set S}
    (x : PointConfig S) : (blockCVSplit Si (x.window A)).train = x.window (A \ Si) := by
  rw [train_blockCVSplit, PointConfig.window_window]; rfl

/-- For `Si ⊆ A`, the validation set of `blockCVSplit Si (x.window A)` is `x.window Si`. -/
theorem val_blockCVSplit_window {S : Type*} [Bornology S] {Si A : Set S} (hSi : Si ⊆ A)
    (x : PointConfig S) : (blockCVSplit Si (x.window A)).val = x.window Si := by
  rw [val_blockCVSplit, PointConfig.window_window, inter_eq_right.mpr hSi]

/-- Partition-sum localization identity: for a disjoint cover `{A_part k i}` of a bounded set `A`,
summing `configWindowSum A (x.window (A_part k i)) (fun u ↦ h u (x.window (A \ A_part k i)))`
over `i : Fin k` collapses to
`configWindowSum A (x.window A) (fun u ↦ h u (x.window (A \ blockCell A_part k u)))`. -/
theorem sum_configWindowSum_blockCVSplit {S : Type*} [Bornology S]
    {A_part : (k : ℕ) → Fin k → Set S} {k : ℕ} {A : Set S} (hAb : IsBounded A)
    (hDisj : Pairwise (Disjoint on A_part k)) (hUnion : (⋃ i : Fin k, A_part k i) = A)
    (x : PointConfig S) (h : S → PointConfig S → ℝ) :
    ∑ i : Fin k, configWindowSum A (x.window (A_part k i))
        (fun u ↦ h u (x.window (A \ A_part k i))) =
      configWindowSum A (x.window A) (fun u ↦ h u (x.window (A \ blockCell A_part k u))) := by
  classical
  rw [configWindowSum_eq_sum_windowFinset hAb, ← show (Finset.univ : Finset (Fin k)).biUnion
      (fun i ↦ (x.window (A_part k i)).windowFinset hAb) = (x.window A).windowFinset hAb from by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, PointConfig.mem_windowFinset,
      PointConfig.pts_window, mem_inter_iff, true_and]
    exact ⟨fun ⟨i, ⟨hx, _⟩, huA⟩ ↦ ⟨⟨hx, huA⟩, huA⟩, fun ⟨⟨hx, huA⟩, _⟩ ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hUnion ▸ huA)
      exact ⟨i, ⟨⟨hx, hi⟩, (hUnion ▸ subset_iUnion _ i) hi⟩⟩⟩,
    Finset.sum_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun u hui huj ↦ by
      simp only [PointConfig.mem_windowFinset, PointConfig.pts_window] at hui huj
      exact (hDisj hij).le_bot ⟨hui.1.2, huj.1.2⟩]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [configWindowSum_eq_sum_windowFinset hAb]; refine Finset.sum_congr rfl fun u hu ↦ ?_
  have h1 := (PointConfig.mem_windowFinset (x.window (A_part k i)) hAb).mp hu
  rw [PointConfig.pts_window] at h1; rw [blockCell_eq_of_mem hDisj h1.1.2]

/-- Uniform smallness of cell quantities from convergence of `⨆ i : Fin k, f k i` to `0`. -/
theorem tendsto_ciSup_lt_of_tendsto_zero {f : (k : ℕ) → Fin k → ℝ}
    (hlim : Tendsto (fun k ↦ ⨆ i : Fin k, f k i) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, f k i < ε := fun ε hε ↦ by
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with k hk i
  exact (le_ciSup (Finite.bddAbove_range (f k)) i).trans_lt hk

/-! ### 2. Shared $\Delta_2$ convergence via $L^2$-Minkowski and Lévy's upward theorem -/

private lemma configWindowSum_const {S : Type*} [Bornology S] {A : Set S} (hAb : IsBounded A)
    (z : PointConfig S) (c : ℝ) :
    configWindowSum A z (fun _ ↦ c) = ((z.pts ∩ A).ncard : ℝ) * c := by
  rw [configWindowSum_eq_sum_windowFinset hAb, Finset.sum_const, nsmul_eq_mul,
    PointConfig.card_windowFinset_eq_ncard, mul_comm]

private lemma tendstoInMeasure_of_shift {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [PseudoEMetricSpace E] {f : ℕ → Ω → E} {g : Ω → E} (m : ℕ)
    (hf : TendstoInMeasure P (fun n ↦ f (n + m)) atTop g) : TendstoInMeasure P f atTop g :=
  fun ε hε ↦ (tendsto_add_atTop_iff_nat m).mp (hf ε hε)

private lemma tendstoInMeasure_sub_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : TendstoInMeasure P f atTop (0 : Ω → ℝ))
    (hg : TendstoInMeasure P g atTop (0 : Ω → ℝ)) :
    TendstoInMeasure P (fun k ω ↦ f k ω - g k ω) atTop (0 : Ω → ℝ) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢; intro ε hε
  have hsum := (hf (ε / 2) (half_pos hε)).add (hg (ε / 2) (half_pos hε)); rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ by positivity) fun k ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, Pi.zero_apply, Real.dist_eq, sub_zero, mem_union] at hω ⊢
  by_contra hnot; push Not at hnot; linarith [abs_sub (f k ω) (g k ω)]

private lemma pts_window_subset {S : Type*} [Bornology S] {A B : Set S} (hBA : B ⊆ A)
    (x : PointConfig S) : (x.window B).pts ⊆ A :=
  (PointConfig.pts_window B x).symm ▸ inter_subset_right.trans hBA

private lemma measurableSet_pts_inter_nonempty {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] (X : Ω → PointConfig S)
    (hX : Measurable X) {C : Set S} (hCm : MeasurableSet C) :
    MeasurableSet {ω | ((X ω).pts ∩ C).Nonempty} := by
  rw [← compl_compl {ω | ((X ω).pts ∩ C).Nonempty}, show {ω | ((X ω).pts ∩ C).Nonempty}ᶜ =
    X ⁻¹' {z : PointConfig S | z.pts ∩ C = ∅} by ext ω; simp [Set.nonempty_iff_ne_empty]]
  exact (hX (measurableSet_pts_inter_eq_empty hCm)).compl

private lemma measurable_configWindowSum_comp {α S : Type*} [MeasurableSpace α] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    {Z : α → PointConfig S} (hZ : Measurable Z) {Φ : α → S → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun a ↦ configWindowSum A (Z a) (Φ a) := by
  let mk (s : α → S → ℝ) (hs : Measurable (Function.uncurry s)) : Measurable fun a ↦
      (∑' y : ↑((Z a).pts ∩ A), ENNReal.ofReal (max (s a y.1) 0)).toReal :=
    (ENNReal.measurable_toReal.comp (measurable_tsum_window_prod hAb hAm
      (ENNReal.measurable_ofReal.comp (hs.max measurable_const)))).comp (measurable_id.prodMk hZ)
  rw [show (fun a ↦ configWindowSum A (Z a) (Φ a)) = fun a ↦
      (∑' y : ↑((Z a).pts ∩ A), ENNReal.ofReal (max (Φ a y.1) 0)).toReal -
        (∑' y : ↑((Z a).pts ∩ A), ENNReal.ofReal (max ((-Φ) a y.1) 0)).toReal from
      funext fun a ↦ by
        have : Fintype ↑((Z a).pts ∩ A) := ((Z a).finite_inter hAb).fintype
        simp only [configWindowSum_def, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
          ENNReal.toReal_ofReal (le_max_right _ _), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ (max_zero_sub_max_neg_zero_eq_self (Φ a x.1)).symm]
  exact (mk Φ hΦ).sub (mk (-Φ) hΦ.neg)

private lemma window_sdiff_union_window {S : Type*} [Bornology S] {A B : Set S} (hBA : B ⊆ A)
    (x : PointConfig S) : (x.window (A \ B)).union (x.window B) = x.window A := by
  ext u; simp only [PointConfig.pts_union, PointConfig.pts_window, mem_union, mem_inter_iff,
    Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun ⟨hx, hu, _⟩ ↦ ⟨hx, hu⟩) (fun ⟨hx, hu⟩ ↦ ⟨hx, hBA hu⟩),
    fun ⟨hx, hu⟩ ↦ by by_cases huB : u ∈ B <;> tauto⟩

private lemma blockCell_antitone_of_refine {S : Type*} {A_part : (k : ℕ) → Fin k → Set S}
    {A : Set S} (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRefine : ∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, A_part (k + 1) j ⊆ A_part k i)
    {u : S} (hu : u ∈ A) : Antitone (fun n : ℕ ↦ blockCell A_part (n + 2) u) :=
  antitone_nat_of_succ_le fun n ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hPartUnion (n + 3) (by omega) ▸ hu)
    obtain ⟨i, hij⟩ := hRefine (n + 2) (by omega) j
    rw [blockCell_eq_of_mem (hPartDisj (n + 3) (by omega)) hj,
      blockCell_eq_of_mem (hPartDisj (n + 2) (by omega)) (hij hj)]; exact hij

private lemma exists_nat_of_antitone_inter_disjoint {S : Type*} (C : ℕ → Set S)
    (hCAnti : Antitone C) {F : Set S} (hF : F.Finite) (hDisj : Disjoint F (⋂ n : ℕ, C n)) :
    ∃ M : ℕ, Disjoint F (C M) := by
  classical
  let idx (x : S) : ℕ := if hx : ∃ n, x ∉ C n then Nat.find hx else 0
  refine ⟨hF.toFinset.sup idx, disjoint_left.mpr fun x hxF hxC ↦ ?_⟩
  have hex : ∃ n, x ∉ C n := not_forall.mp (mt mem_iInter.mpr (disjoint_left.mp hDisj hxF))
  exact (by dsimp only [idx]; split_ifs; exact Nat.find_spec hex : x ∉ C (idx x))
    (hCAnti (Finset.le_sup (hF.mem_toFinset.mpr hxF)) hxC)

private lemma measurableSet_preimage_stabilized {Ω : Type*} [mSup : MeasurableSpace Ω]
    (ℱ : ℕ → MeasurableSpace Ω) (hle : ∀ n, ℱ n ≤ mSup) (g : ℕ → Ω → ℕ) (f : Ω → ℕ)
    (hg : ∀ n, Measurable[ℱ n] (g n)) (hstab : ∀ ω, ∃ M : ℕ, ∀ n ≥ M, g n ω = f ω)
    (s : Set ℕ) : MeasurableSet (f ⁻¹' s) := by
  rw [show f ⁻¹' s = ⋃ k : ℕ, ⋃ (_ : k ∈ s), ⋃ M : ℕ, ⋂ (n : ℕ) (_ : M ≤ n), {ω | g n ω = k} by
    ext ω; simp only [mem_preimage, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
    obtain ⟨M₁, hM₁⟩ := hstab ω
    refine ⟨fun hs ↦ ⟨f ω, hs, M₁, fun n hn ↦ hM₁ n hn⟩, fun ⟨_, hk, M₂, hM₂⟩ ↦ ?_⟩
    rwa [(hM₁ (max M₁ M₂) (le_max_left _ _)).symm.trans (hM₂ (max M₁ M₂) (le_max_right _ _))]]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      hle n _ (hg n (measurableSet_singleton _))

private lemma measurable_window_sdiff_iInter {Ω S : Type*} [Bornology S]
    [MeasurableSpace S] (X : Ω → PointConfig S) {A : Set S} (hAb : IsBounded A) (C : ℕ → Set S)
    (hCAnti : Antitone C) :
    let ℱ : ℕ → MeasurableSpace Ω := fun n ↦ trainSigma (fun ω ↦ (X ω).window (A \ C n))
    @Measurable Ω (PointConfig S) (⨆ n, ℱ n) inferInstance
      (fun ω ↦ (X ω).window (A \ ⋂ n, C n)) := by
  intro ℱ; rw [@measurable_pointConfig_iff Ω S (⨆ n, ℱ n)]; intro Λ hΛb hΛm s _
  refine @measurableSet_preimage_stabilized Ω (⨆ n, ℱ n) ℱ (fun n ↦ le_iSup ℱ n)
    (fun n ω ↦ (((X ω).window (A \ C n)).pts ∩ Λ).ncard)
    (fun ω ↦ (((X ω).window (A \ ⋂ n, C n)).pts ∩ Λ).ncard)
    (fun n ↦ (measurable_ncard_inter_of_isBounded hΛb hΛm).comp
      (Measurable.of_comap_le (trainSigma_def (fun ω ↦ (X ω).window (A \ C n))).ge))
    (fun ω ↦ by
      have hFin : (((X ω).window (A \ ⋂ n, C n)).pts ∩ Λ).Finite :=
        ((X ω).finite_inter hAb).subset fun x hx ↦ by
          rw [PointConfig.pts_window] at hx; exact ⟨hx.1.1, hx.1.2.1⟩
      obtain ⟨M, hM⟩ := exists_nat_of_antitone_inter_disjoint C hCAnti hFin
        (disjoint_left.mpr fun x hx ↦ by rw [PointConfig.pts_window] at hx; exact hx.1.2.2)
      refine ⟨M, fun n hn ↦ congrArg Set.ncard <| Set.ext fun x ↦ ?_⟩
      simp only [PointConfig.pts_window, mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨hxω, hxA, hxCn⟩, hxΛ⟩ ↦
          ⟨⟨hxω, hxA, fun hN ↦ hxCn (mem_iInter.mp hN n)⟩, hxΛ⟩,
        fun ⟨⟨hxω, hxA, hN⟩, hxΛ⟩ ↦ ⟨⟨hxω, hxA, fun hCn ↦
          disjoint_left.mp hM (by rw [PointConfig.pts_window]; exact ⟨⟨hxω, hxA, hN⟩, hxΛ⟩)
            (hCAnti hn hCn)⟩, hxΛ⟩⟩) s

private lemma tendsto_measure_pts_inter_blockCell {Ω S : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] {P : Measure Ω}
    [IsFiniteMeasure P] (X : Ω → PointConfig S) (hX : Measurable X) {A : Set S}
    (hAb : IsBounded A) (C : ℕ → Set S) (hCAnti : Antitone C) (hCSub : ∀ n, C n ⊆ A)
    (hCMeas : ∀ n, MeasurableSet (C n))
    (hNuNull : P {ω | ((X ω).pts ∩ (⋂ n : ℕ, C n)).Nonempty} = 0) :
    Tendsto (fun n ↦ P.real {ω | ((X ω).pts ∩ C n).Nonempty}) atTop (𝓝 0) := by
  have hEiInter : (⋂ n : ℕ, {ω | ((X ω).pts ∩ C n).Nonempty}) =
      {ω | ((X ω).pts ∩ (⋂ n : ℕ, C n)).Nonempty} := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun hne ↦ by_contra fun hnone ↦ ?_,
      fun ⟨x, hxω, hxC⟩ n ↦ ⟨x, hxω, mem_iInter.mp hxC n⟩⟩
    obtain ⟨M, hM⟩ := exists_nat_of_antitone_inter_disjoint C hCAnti ((X ω).finite_inter hAb)
      (disjoint_left.mpr fun x ⟨hxω, _⟩ hxN ↦ hnone ⟨x, hxω, hxN⟩)
    obtain ⟨x, hxω, hxC⟩ := hne M; exact disjoint_left.mp hM ⟨hxω, hCSub M hxC⟩ hxC
  have htend := tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_pts_inter_nonempty X hX (hCMeas n)).nullMeasurableSet)
    (fun _ _ hmn _ hω ↦ hω.mono (inter_subset_inter_right _ (hCAnti hmn))) ⟨0, measure_ne_top P _⟩
  rw [hEiInter, hNuNull] at htend
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend

private lemma eLpNorm_two_eq_ofReal_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp only [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.norm_eq_abs, one_div, Real.sqrt_eq_rpow]
  congr 3; ext ω; rw [Real.rpow_two, sq_abs]

private lemma block_pplCompensator_ae_eq_and_bdd {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → PointConfig S) (hX : Measurable X) {A B : Set S} (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hBA : B ⊆ A) (lam : S → PointConfig S → ℝ)
    (hLamMeas : Measurable (Function.uncurry lam)) {M_lam : ℝ}
    (hLamBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |lam u x| ≤ M_lam)
    (ξ_B : S → PointConfig S → ℝ) {u : S} (hu : u ∈ A)
    (hξ_eq : (fun ω ↦ ξ_B u ((X ω).window (A \ B))) =ᵐ[P] fun ω ↦ pplCompensator P lam
      (fun v ↦ B.indicator (fun _ ↦ (1 : ℝ)) v) (fun ω' ↦ (X ω').window (A \ B))
      (fun ω' ↦ (X ω').window B) u ω)
    (hQuotInt : Integrable (fun ω ↦ lam u (((X ω).window (A \ B)).union ((X ω).window B)) /
      lam u ((X ω).window (A \ B))) P)
    (hzero : ∀ ω, lam u ((X ω).window (A \ B)) = 0 →
      lam u (((X ω).window (A \ B)).union ((X ω).window B)) = 0) :
    ((fun ω ↦ ξ_B u ((X ω).window (A \ B))) =ᵐ[P] fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) u *
      P[fun ω' ↦ lam u ((X ω').window A) | trainSigma (fun ω' ↦ (X ω').window (A \ B))] ω) ∧
    (∀ᵐ ω ∂P, |ξ_B u ((X ω).window (A \ B))| ≤
      B.indicator (fun _ ↦ (1 : ℝ)) u * max M_lam 0) := by
  let X_T : Ω → PointConfig S := fun ω ↦ (X ω).window (A \ B)
  have hXT : Measurable X_T := (measurable_window_of_measurableSet (hAm.diff hBm)).comp hX
  have hLam_u := hLamMeas.comp ((measurable_const (a := u)).prodMk measurable_id)
  have hlam_bdd : ∀ ω, |lam u ((X ω).window A)| ≤ max M_lam 0 := fun ω ↦
    (hLamBdd u hu _ (pts_window_subset le_rfl _)).trans (le_max_left M_lam 0)
  have hlam_int : Integrable (fun ω ↦ lam u ((X ω).window A)) P := Integrable.of_bound
    (hLam_u.comp ((measurable_window_of_measurableSet hAm).comp hX)).aestronglyMeasurable
    (max M_lam 0) (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hlam_bdd ω)
  have hae : (fun ω ↦ ξ_B u (X_T ω)) =ᵐ[P] fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) u *
      P[fun ω' ↦ lam u ((X ω').window A) | trainSigma X_T] ω := by
    filter_upwards [hξ_eq, pplCompensator_ae_eq_condExp P lam
      (fun v ↦ B.indicator (fun _ ↦ (1 : ℝ)) v) X_T (fun ω' ↦ (X ω').window B) u hLam_u hQuotInt
      (by simpa only [X_T, window_sdiff_union_window hBA] using hlam_int) hzero] with ω h1 h2
    simpa only [X_T, window_sdiff_union_window hBA] using h1.trans h2
  have hce_hi := condExp_mono (m := trainSigma X_T) hlam_int (integrable_const (max M_lam 0))
    (Eventually.of_forall fun ω ↦ (le_abs_self _).trans (hlam_bdd ω))
  have hce_lo := condExp_mono (m := trainSigma X_T) (integrable_const (-max M_lam 0)) hlam_int
    (Eventually.of_forall fun ω ↦ neg_le_of_abs_le (hlam_bdd ω))
  rw [condExp_const (trainSigma_le hXT)] at hce_hi hce_lo; refine ⟨hae, ?_⟩
  filter_upwards [hae, hce_hi, hce_lo] with ω h1 h3 h4
  rw [h1, abs_mul, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) u)]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h4, h3⟩)
    (indicator_nonneg (fun _ _ ↦ zero_le_one) u)

/-- **Shared $\Delta_2$ compensator convergence** (Theorem 3, second term): via $L^2$-Minkowski
(`integral_setIntegral_sq_le_sq_setIntegral`), Bounded Convergence over `μ.restrict A`, and Lévy's
upward theorem (`MemLp.tendsto_eLpNorm_condExp`), the compensator difference $\Delta_2(k)$
converges to `0` in probability whenever the shrinking cell intersections avoid `X` a.s. -/
theorem tendstoInMeasure_blockDelta2 {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [IsLocallyFiniteMeasure μ] (X : Ω → PointConfig S)
    (hX : Measurable X) {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    (A_part : (k : ℕ) → Fin k → Set S)
    (hPartMeas : ∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (A_part k i))
    (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRefine : ∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, A_part (k + 1) j ⊆ A_part k i)
    (lam h : S → PointConfig S → ℝ) (hLamMeas : Measurable (Function.uncurry lam))
    (hHMeas : Measurable (Function.uncurry h)) {M_lam M_h : ℝ}
    (hLamBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |lam u x| ≤ M_lam)
    (hHBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |h u x| ≤ M_h)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k ≥ 2, ∀ i : Fin k, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, (fun ω ↦ ξ k i u ((X ω).window (A \ A_part k i)))
      =ᵐ[P] fun ω ↦ pplCompensator P lam (fun v ↦ (A_part k i).indicator (fun _ ↦ (1 : ℝ)) v)
      (fun ω' ↦ (X ω').window (A \ A_part k i)) (fun ω' ↦ (X ω').window (A_part k i)) u ω)
    (hQuotInt : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, Integrable (fun ω ↦ lam u
      (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) /
        lam u ((X ω).window (A \ A_part k i))) P)
    (hzero : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, ∀ ω, lam u ((X ω).window (A \ A_part k i)) = 0 →
      lam u (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) = 0)
    (hCellNull : ∀ᵐ u ∂μ.restrict A,
      P {ω | ((X ω).pts ∩ (⋂ n : ℕ, blockCell A_part (n + 2) u)).Nonempty} = 0) :
    TendstoInMeasure P (fun k ω ↦ (∑ i : Fin k, ∫ u in A,
      h u ((X ω).window (A \ A_part k i)) * ξ k i u ((X ω).window (A \ A_part k i)) ∂μ) -
      ∫ u in A, h u ((X ω).window A) * lam u ((X ω).window A) ∂μ) atTop 0 := by
  refine tendstoInMeasure_of_shift 2 ?_
  have : IsFiniteMeasure (μ.restrict A) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hAb.measure_lt_top⟩
  let M_lam' := max M_lam 0; let M_h' := max M_h 0
  have hMlam0 : 0 ≤ M_lam' := le_max_right _ _; have hMh0 : 0 ≤ M_h' := le_max_right _ _
  let X_A := fun ω ↦ (X ω).window A; let full : Ω → S → ℝ := fun ω u ↦ h u (X_A ω) * lam u (X_A ω)
  let term : (n : ℕ) → Fin (n + 2) → Ω → S → ℝ := fun n i ω u ↦ h u
    ((X ω).window (A \ A_part (n + 2) i)) * ξ (n + 2) i u ((X ω).window (A \ A_part (n + 2) i))
  let F : ℕ → Ω → S → ℝ := fun n ω u ↦ (∑ i : Fin (n + 2), term n i ω u) - full ω u
  have hXA_meas : Measurable X_A := (measurable_window_of_measurableSet hAm).comp hX
  have hXT_meas (n : ℕ) (i : Fin (n + 2)) :
      Measurable fun ω ↦ (X ω).window (A \ A_part (n + 2) i) :=
    (measurable_window_of_measurableSet (hAm.diff (hPartMeas (n + 2) (by omega) i))).comp hX
  have hm_term (n : ℕ) (i : Fin (n + 2)) : Measurable (Function.uncurry (term n i)) :=
    (hHMeas.comp (measurable_snd.prodMk ((hXT_meas n i).comp measurable_fst))).mul
      ((hξMeas (n + 2) (by omega) i).comp
        (measurable_snd.prodMk ((hXT_meas n i).comp measurable_fst)))
  have hm_full : Measurable (Function.uncurry full) :=
    (hHMeas.comp (measurable_snd.prodMk (hXA_meas.comp measurable_fst))).mul
      (hLamMeas.comp (measurable_snd.prodMk (hXA_meas.comp measurable_fst)))
  have hF_meas (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ hm_term n i).sub hm_full
  have hPartSub (n : ℕ) (i : Fin (n + 2)) : A_part (n + 2) i ⊆ A :=
    hPartUnion (n + 2) (by omega) ▸ subset_iUnion _ i
  have hterm_bdd (n : ℕ) (i : Fin (n + 2)) : ∀ᵐ p ∂(P.prod (μ.restrict A)), |term n i p.1 p.2| ≤
      M_h' * ((A_part (n + 2) i).indicator (fun _ ↦ (1 : ℝ)) p.2 * M_lam') := by
    have hm_set : MeasurableSet {p : Ω × S | |ξ (n + 2) i p.2
        ((X p.1).window (A \ A_part (n + 2) i))| ≤
        (A_part (n + 2) i).indicator (fun _ ↦ (1 : ℝ)) p.2 * M_lam'} :=
      measurableSet_le (continuous_abs.measurable.comp ((hξMeas (n + 2) (by omega) i).comp
        (measurable_snd.prodMk ((hXT_meas n i).comp measurable_fst))))
        (((measurable_const.indicator (hPartMeas (n + 2) (by omega) i)).mul_const M_lam').comp
          measurable_snd)
    have hξ_bdd : ∀ᵐ p ∂(P.prod (μ.restrict A)), |ξ (n + 2) i p.2
        ((X p.1).window (A \ A_part (n + 2) i))| ≤
        (A_part (n + 2) i).indicator (fun _ ↦ (1 : ℝ)) p.2 * M_lam' := by
      rw [Measure.ae_prod_iff_ae_ae hm_set, Measure.ae_ae_comm hm_set]
      exact (ae_restrict_mem hAm).mono fun u hu ↦ (block_pplCompensator_ae_eq_and_bdd P X hX hAm
        (hPartMeas (n + 2) (by omega) i) (hPartSub n i) lam hLamMeas hLamBdd (ξ (n + 2) i) hu
        (hξ_eq (n + 2) (by omega) i u hu) (hQuotInt (n + 2) (by omega) i u hu)
        (hzero (n + 2) (by omega) i u hu)).2
    filter_upwards [hξ_bdd, Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hAm)] with
      ⟨ω, u⟩ hξp huA
    rw [abs_mul]; exact mul_le_mul ((hHBdd u huA _ (pts_window_subset sdiff_subset _)).trans
      (le_max_left _ _)) hξp (abs_nonneg _) hMh0
  have hF_bdd (n : ℕ) : ∀ᵐ p ∂(P.prod (μ.restrict A)), |F n p.1 p.2| ≤ 2 * M_h' * M_lam' := by
    filter_upwards [ae_all_iff.mpr (hterm_bdd n),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hAm)] with ⟨ω, u⟩ htb huA
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hPartUnion (n + 2) (by omega) ▸ huA)
    refine (abs_sub _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ htb i)) ((abs_mul _ _).le.trans (mul_le_mul
      ((hHBdd u huA (X_A ω) (pts_window_subset le_rfl _)).trans (le_max_left M_h 0))
      ((hLamBdd u huA (X_A ω) (pts_window_subset le_rfl _)).trans (le_max_left M_lam 0))
      (abs_nonneg _) hMh0))).trans_eq ?_)
    rw [Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ by
      rw [indicator_of_notMem (fun hi ↦ (hPartDisj (n + 2) (by omega) hii₀).le_bot ⟨hi, hi₀⟩),
        zero_mul, mul_zero]) (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀))),
      indicator_of_mem hi₀, one_mul]; ring
  have hF_memLp (n : ℕ) : MemLp (Function.uncurry (F n)) 2 (P.prod (μ.restrict A)) :=
    MemLp.of_bound (hF_meas n).aestronglyMeasurable (2 * M_h' * M_lam')
      ((hF_bdd n).mono fun p hp ↦ by simpa [Function.uncurry, Real.norm_eq_abs] using hp)
  let Δ₂ : ℕ → Ω → ℝ := fun n ω ↦
    (∑ i : Fin (n + 2), ∫ u in A, term n i ω u ∂μ) - ∫ u in A, full ω u ∂μ
  have hΔ₂_ae (n : ℕ) : Δ₂ n =ᵐ[P] fun ω ↦ ∫ u in A, F n ω u ∂μ := by
    have hterm_int (i : Fin (n + 2)) : Integrable (Function.uncurry (term n i))
        (P.prod (μ.restrict A)) := Integrable.of_bound
      (hm_term n i).aestronglyMeasurable (M_h' * M_lam') ((hterm_bdd n i).mono fun p hle ↦ by
        rw [Real.norm_eq_abs]; change |term n i p.1 p.2| ≤ M_h' * M_lam'
        exact hle.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (show (A_part (n + 2) i).indicator (fun _ ↦ (1 : ℝ)) p.2 ≤ 1 from
            Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one))
          hMlam0) hMh0).trans_eq (by rw [one_mul])))
    filter_upwards [ae_all_iff.mpr fun i ↦ (hterm_int i).prod_right_ae] with ω hω
    dsimp only [Function.uncurry] at hω; dsimp only [Δ₂, F]; symm
    have hfull_int : Integrable (full ω) (μ.restrict A) := Integrable.of_bound
      ((hHMeas.comp (measurable_id.prodMk (measurable_const (a := X_A ω)))).mul
        (hLamMeas.comp (measurable_id.prodMk (measurable_const (a := X_A ω))))
        ).aestronglyMeasurable (M_h' * M_lam') ((ae_restrict_mem hAm).mono fun u huA ↦ by
        change |h u (X_A ω) * lam u (X_A ω)| ≤ M_h' * M_lam'; rw [abs_mul]
        exact mul_le_mul ((hHBdd u huA (X_A ω) (pts_window_subset le_rfl _)).trans
          (le_max_left M_h 0)) ((hLamBdd u huA (X_A ω) (pts_window_subset le_rfl _)).trans
          (le_max_left M_lam 0)) (abs_nonneg _) hMh0)
    rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hω i) hfull_int,
      integral_finsetSum _ fun i _ ↦ hω i]
  have hPointwise {u : S} (hu : u ∈ A)
      (hNuNull : P {ω | ((X ω).pts ∩ (⋂ n : ℕ, blockCell A_part (n + 2) u)).Nonempty} = 0) :
      Tendsto (fun n ↦ ∫ ω, (F n ω u) ^ 2 ∂P) atTop (𝓝 0) := by
    let C : ℕ → Set S := fun n ↦ blockCell A_part (n + 2) u; let N_u := ⋂ n : ℕ, C n
    let X_T_u : ℕ → Ω → PointConfig S := fun n ω ↦ (X ω).window (A \ C n)
    have hCMeas (n : ℕ) : MeasurableSet (C n) :=
      measurableSet_blockCell (hPartMeas (n + 2) (by omega)) u
    have hCAnti := blockCell_antitone_of_refine hPartDisj hPartUnion hRefine hu
    have hXTu_meas (n : ℕ) : Measurable (X_T_u n) :=
      (measurable_window_of_measurableSet (hAm.diff (hCMeas n))).comp hX
    have hℱ_mono : Monotone (fun n ↦ trainSigma (X_T_u n)) := fun m n hmn ↦ by
      have hcomp : PointConfig.window (A \ C m) ∘ X_T_u n = X_T_u m := funext fun ω ↦
        PointConfig.ext <| by
          simp only [Function.comp_apply, X_T_u, PointConfig.pts_window, inter_assoc]
          rw [inter_eq_right.mpr (sdiff_subset_sdiff_right (hCAnti hmn))]
      dsimp only; rw [trainSigma_def, trainSigma_def, ← hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_window_of_measurableSet (hAm.diff (hCMeas m))).comap_le
    let ℱ : Filtration ℕ inferInstance :=
      ⟨fun n ↦ trainSigma (X_T_u n), hℱ_mono, fun n ↦ trainSigma_le (hXTu_meas n)⟩
    have hLam_u := hLamMeas.comp ((measurable_const (a := u)).prodMk measurable_id)
    have hH_u := hHMeas.comp ((measurable_const (a := u)).prodMk measurable_id)
    let f_full : Ω → ℝ := fun ω ↦ h u (X_A ω) * lam u (X_A ω)
    let f_n : ℕ → Ω → ℝ := fun n ω ↦ h u (X_T_u n ω) * lam u (X_A ω)
    have hb_mul {B : Set S} (hBA : B ⊆ A) (ω : Ω) :
        |h u ((X ω).window B) * lam u (X_A ω)| ≤ M_h' * M_lam' := by
      rw [abs_mul]; exact mul_le_mul ((hHBdd u hu _ (pts_window_subset hBA _)).trans
        (le_max_left _ _)) ((hLamBdd u hu _ (pts_window_subset le_rfl _)).trans
        (le_max_left _ _)) (abs_nonneg _) hMh0
    have hmem {B : Set S} (hBm : MeasurableSet B) (hBA : B ⊆ A) :
        MemLp (fun ω ↦ h u ((X ω).window B) * lam u (X_A ω)) 2 P :=
      MemLp.of_bound ((hH_u.comp ((measurable_window_of_measurableSet hBm).comp hX)).mul
        (hLam_u.comp hXA_meas)).aestronglyMeasurable (M_h' * M_lam')
        (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hb_mul hBA ω)
    have hf_full := hmem hAm le_rfl
    have hfn_memLp (n : ℕ) : MemLp (f_n n) 2 P := hmem (hAm.diff (hCMeas n)) sdiff_subset
    have hwin_eq (ω : Ω) {D : Set S} (h0 : (X ω).pts ∩ D = ∅) : (X ω).window (A \ D) = X_A ω :=
      PointConfig.ext <| Set.ext fun x ↦ by
        simp only [X_A, PointConfig.pts_window, mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨hx1, hxA, _⟩ ↦ ⟨hx1, hxA⟩,
          fun ⟨hx1, hxA⟩ ↦ ⟨hx1, hxA, fun hxD ↦ eq_empty_iff_forall_notMem.mp h0 x ⟨hx1, hxD⟩⟩⟩
    have hNu_ae : ∀ᵐ ω ∂P, (X ω).pts ∩ N_u = ∅ := ae_iff.mpr <| by
      rw [show {ω | ¬ (X ω).pts ∩ N_u = ∅} = {ω | ((X ω).pts ∩ N_u).Nonempty} from by
        ext ω; simp [Set.nonempty_iff_ne_empty]]; exact hNuNull
    have hf_inf_ae : (fun ω ↦ h u ((X ω).window (A \ N_u)) * lam u ((X ω).window (A \ N_u))) =ᵐ[P]
        f_full := hNu_ae.mono fun ω hω ↦ by simp only [f_full, hwin_eq ω hω]
    have hLevy : Tendsto (fun n ↦ eLpNorm (P[f_full | ℱ n] - f_full) 2 P) atTop (𝓝 0) := by
      have h2 : P[fun ω ↦ h u ((X ω).window (A \ N_u)) *
            lam u ((X ω).window (A \ N_u)) | ⨆ n, ℱ n] =
          fun ω ↦ h u ((X ω).window (A \ N_u)) * lam u ((X ω).window (A \ N_u)) :=
        condExp_of_stronglyMeasurable (iSup_le fun n ↦ ℱ.le' n)
          (((hH_u.comp (measurable_window_sdiff_iInter X hAb C hCAnti)).mul
            (hLam_u.comp (measurable_window_sdiff_iInter X hAb C hCAnti))).stronglyMeasurable)
          ((hf_full.ae_eq hf_inf_ae.symm).integrable one_le_two)
      refine (hf_full.tendsto_eLpNorm_condExp (ℱ := ℱ) (p := 2) (by simp)).congr fun n ↦
        eLpNorm_congr_ae ?_
      filter_upwards [condExp_congr_ae (m := ⨆ n, ℱ n) hf_inf_ae.symm, hf_inf_ae]
        with ω h1 h2ω
      simp only [Pi.sub_apply]; rw [h1, h2]; dsimp only; rw [h2ω]
    have hfn_cond_diff : Tendsto (fun n ↦ eLpNorm (P[f_n n | ℱ n] - P[f_full | ℱ n]) 2 P)
        atTop (𝓝 0) := by
      have hlim_zero : Tendsto (fun n ↦ (2 * M_h' * M_lam') ^ 2 *
          P.real {ω | ((X ω).pts ∩ C n).Nonempty}) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 * M_h' * M_lam') ^ 2)).mul
          (tendsto_measure_pts_inter_blockCell X hX hAb C hCAnti
            (fun n ↦ blockCell_subset (hPartSub n) u) hCMeas hNuNull)
      have hdiff_sq : Tendsto (fun n ↦ ∫ ω, (f_n n ω - f_full ω) ^ 2 ∂P) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun n ↦ by
          have hEm := measurableSet_pts_inter_nonempty X hX (hCMeas n)
          refine (integral_mono ((hfn_memLp n).sub hf_full).integrable_sq
            ((integrable_const ((2 * M_h' * M_lam') ^ 2)).indicator hEm) fun ω ↦ ?_).trans_eq
            (by rw [integral_indicator_const _ hEm, smul_eq_mul, mul_comm])
          by_cases hω : ω ∈ {ω | ((X ω).pts ∩ C n).Nonempty}
          · rw [indicator_of_mem hω, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
              ((add_le_add (hb_mul sdiff_subset ω) (hb_mul le_rfl ω)).trans_eq (by ring))) 2
          · rw [indicator_of_notMem hω]
            have hw0 : (X ω).pts ∩ C n = ∅ := by simpa [Set.nonempty_iff_ne_empty] using hω
            change (f_n n ω - f_full ω) ^ 2 ≤ 0
            dsimp only [f_n, f_full, X_T_u]; rw [hwin_eq ω hw0, sub_self]; norm_num) hlim_zero
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
          simp_rw [fun n ↦ eLpNorm_two_eq_ofReal_sqrt ((hfn_memLp n).sub hf_full)]
          simpa using ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp hdiff_sq))
        (fun _ ↦ by positivity) fun n ↦ (eLpNorm_congr_ae (condExp_sub
          ((hfn_memLp n).integrable one_le_two) (hf_full.integrable one_le_two)
          (ℱ n)).symm).le.trans (eLpNorm_condExp_le_eLpNorm _ (by norm_num))
    have hF_eq (n : ℕ) : (fun ω ↦ F n ω u) =ᵐ[P] (P[f_n n | ℱ n] - f_full) := by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hPartUnion (n + 2) (by omega) ▸ hu)
      have hCell_eq := blockCell_eq_of_mem (hPartDisj (n + 2) (by omega)) hi₀
      have hcomp_ae (i : Fin (n + 2)) : ∀ᵐ ω ∂P,
          ξ (n + 2) i u ((X ω).window (A \ A_part (n + 2) i)) =
            if i = i₀ then P[fun ω' ↦ lam u (X_A ω') | ℱ n] ω else 0 :=
        (block_pplCompensator_ae_eq_and_bdd P X hX hAm (hPartMeas (n + 2) (by omega) i)
          (hPartSub n i) lam hLamMeas hLamBdd (ξ (n + 2) i) hu
          (hξ_eq (n + 2) (by omega) i u hu) (hQuotInt (n + 2) (by omega) i u hu)
          (hzero (n + 2) (by omega) i u hu)).1.mono fun ω hω1 ↦ by
            dsimp only at hω1; rw [hω1]; split_ifs with hii₀
            · rw [hii₀, indicator_of_mem hi₀, one_mul]
              simp only [show (fun ω' : Ω ↦ (X ω').window (A \ A_part (n + 2) i₀)) = X_T_u n from
                funext fun ω' ↦ by simp [X_T_u, C, hCell_eq], ℱ]; rfl
            · rw [indicator_of_notMem fun hi ↦
                (hPartDisj (n + 2) (by omega) hii₀).le_bot ⟨hi, hi₀⟩, zero_mul]
      filter_upwards [ae_all_iff.mpr hcomp_ae, (condExp_mul_of_stronglyMeasurable_left (μ := P)
        (stronglyMeasurable_trainSigma_comp (X_T_u n) hH_u) ((hfn_memLp n).integrable one_le_two)
        (Integrable.of_bound (hLam_u.comp hXA_meas).aestronglyMeasurable M_lam'
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact
            (hLamBdd u hu _ (pts_window_subset le_rfl _)).trans (le_max_left M_lam 0)))).symm]
        with ω hω hω_pull
      dsimp only [Function.uncurry, Function.comp_def, id, Pi.mul_apply] at hω_pull
      simp only [F, term, full, Pi.sub_apply]
      rw [Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ by simp [hω i, hii₀])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀))), hω i₀,
        ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne),
        show (X ω).window (A \ A_part (n + 2) i₀) = X_T_u n ω by simp [X_T_u, C, hCell_eq],
        hω_pull]; rfl
    have hF_eLp : Tendsto (fun n ↦ eLpNorm (fun ω ↦ F n ω u) 2 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hfn_cond_diff.add hLevy) (fun _ ↦ by positivity) fun n ↦ by
          rw [eLpNorm_congr_ae (hF_eq n), show P[f_n n | ℱ n] - f_full =
            (P[f_n n | ℱ n] - P[f_full | ℱ n]) + (P[f_full | ℱ n] - f_full) by ext ω; simp]
          exact eLpNorm_add_le one_le_two
    have hF_sq : Tendsto (fun n ↦ (eLpNorm (fun ω ↦ F n ω u) 2 P).toReal ^ 2) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hF_eLp).pow 2
    refine hF_sq.congr fun n ↦ ?_
    rw [eLpNorm_two_eq_ofReal_sqrt (((hfn_memLp n).condExp one_le_two |>.sub
      hf_full).ae_eq (hF_eq n).symm), ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hOuter : Tendsto (fun n ↦ ∫ u in A, Real.sqrt (∫ ω, (F n ω u) ^ 2 ∂P) ∂μ) atTop (𝓝 0) :=
    (tendsto_integral_of_dominated_convergence (F := fun n u ↦ Real.sqrt (∫ ω, (F n ω u) ^ 2 ∂P))
      (f := 0) (fun _ ↦ 2 * M_h' * M_lam') (fun n ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
        ((show StronglyMeasurable (Function.uncurry fun ω u ↦ (F n ω u) ^ 2) from
          ((continuous_pow 2).measurable.comp (hF_meas n)).stronglyMeasurable
          ).integral_prod_left.aestronglyMeasurable)) (integrable_const _) (fun n ↦ by
        filter_upwards [Measure.ae_ae_of_ae_prod
          (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (hF_bdd n)),
          (hF_memLp n).integrable_sq.prod_left_ae] with u hu_bdd hu_sq
        dsimp only [Function.uncurry] at hu_sq
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (Real.sqrt_le_sqrt ((integral_mono_ae hu_sq
          (integrable_const ((2 * M_h' * M_lam') ^ 2)) (hu_bdd.mono fun ω hω ↦ by
            dsimp only; rw [← sq_abs (F n ω u)]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
          ).trans_eq (by simp))).trans_eq (Real.sqrt_sq (by positivity)))
      (by filter_upwards [hCellNull, ae_restrict_mem hAm] with u huNull huA
          simpa [Real.sqrt_zero, Function.comp_def] using
            (Real.continuous_sqrt.tendsto 0).comp (hPointwise huA huNull))).trans (by simp)
  have hMink (n : ℕ) :
      ∫ ω, (Δ₂ n ω) ^ 2 ∂P ≤ (∫ u in A, Real.sqrt (∫ ω, (F n ω u) ^ 2 ∂P) ∂μ) ^ 2 := by
    rw [integral_congr_ae ((hΔ₂_ae n).mono fun ω hω ↦ congrArg (· ^ 2) hω)]
    exact integral_setIntegral_sq_le_sq_setIntegral (hF_meas n).aestronglyMeasurable
      ⟨2 * M_h' * M_lam', hF_bdd n⟩ hAb.measure_lt_top.ne
  have hL2 : Tendsto (fun n ↦ ∫ ω, (Δ₂ n ω) ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hMink
      (by simpa using hOuter.pow 2)
  have hmem (n : ℕ) : MemLp (fun ω ↦ Δ₂ n ω - 0) 2 P :=
    (MemLp.of_bound (hF_meas n).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (μ.real A * (2 * M_h' * M_lam')) (by
        filter_upwards [Measure.ae_ae_of_ae_prod (hF_bdd n),
          ((hF_memLp n).integrable one_le_two).prod_right_ae] with ω hω_bdd hω_int
        rw [Real.norm_eq_abs]
        exact (abs_integral_le_integral_abs.trans (integral_mono_ae hω_int.abs
          (integrable_const (2 * M_h' * M_lam')) hω_bdd)).trans_eq (by simp))).ae_eq
      ((hΔ₂_ae n).mono fun ω hω ↦ by simp [hω])
  exact tendstoInMeasure_of_tendsto_integral_sq (g := 0) (Eventually.of_forall hmem)
    (hL2.congr fun n ↦ by simp only [Pi.zero_apply, sub_zero]; rfl)

/-! ### 3. Theorem 3a (diameter refinement) and Theorem 3b (diffuse measure + pair bound) -/

private lemma blockSumPredError_sub_innovation_eq {Ω S : Type*} [Bornology S] [MeasurableSpace S]
    (μ : Measure S) (h : S → PointConfig S → ℝ) (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (A_part : (k : ℕ) → Fin k → Set S) (X : Ω → PointConfig S) (A : Set S)
    (lam : S → PointConfig S → ℝ) {k : ℕ} (hDisj : Pairwise (Disjoint on A_part k))
    (hUnion : (⋃ i : Fin k, A_part k i) = A) (hAb : IsBounded A) (ω : Ω) :
    blockSumPredError μ h ξ A_part X A k ω - innovationError μ lam h A ((X ω).window A) =
      (configWindowSum A ((X ω).window A)
          (fun u ↦ h u ((X ω).window (A \ blockCell A_part k u))) -
        configWindowSum A ((X ω).window A) (fun u ↦ h u (((X ω).window A).erasePt u))) -
      ((∑ i : Fin k, ∫ u in A, h u ((X ω).window (A \ A_part k i)) *
          ξ k i u ((X ω).window (A \ A_part k i)) ∂μ) -
        ∫ u in A, h u ((X ω).window A) * lam u ((X ω).window A) ∂μ) := by
  have hd_i (i : Fin k) :
      Disjoint ((X ω).window (A_part k i)).pts ((X ω).window (A \ A_part k i)).pts := by
    rw [PointConfig.pts_window, PointConfig.pts_window, disjoint_left]
    rintro u ⟨_, hu⟩ ⟨_, _, hnot⟩; exact hnot hu
  rw [blockSumPredError_def]
  simp_rw [fun i ↦ val_blockCVSplit_window (hUnion ▸ subset_iUnion _ i),
    train_blockCVSplit_window_sdiff, fun i ↦ predictionError_of_disjoint μ (ξ k i) h A (hd_i i)]
  rw [Finset.sum_sub_distrib, sum_configWindowSum_blockCVSplit hAb hDisj hUnion (X ω) h,
    innovationError_def, predictionError_def]; ring

private lemma delta1_measurable {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (X : Ω → PointConfig S) (hX : Measurable X) {A : Set S}
    (hAb : IsBounded A) (hAm : MeasurableSet A) (A_part : (k : ℕ) → Fin k → Set S)
    (hPartMeas : ∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (A_part k i))
    (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A) (h : S → PointConfig S → ℝ)
    (hHMeas : Measurable (Function.uncurry h)) {k : ℕ} (hk : 2 ≤ k) :
    Measurable fun ω ↦ configWindowSum A ((X ω).window A)
        (fun u ↦ h u ((X ω).window (A \ blockCell A_part k u))) -
      configWindowSum A ((X ω).window A) (fun u ↦ h u (((X ω).window A).erasePt u)) := by
  have hXA : Measurable fun ω ↦ (X ω).window A := (measurable_window_of_measurableSet hAm).comp hX
  rw [show (fun ω ↦ configWindowSum A ((X ω).window A) (fun u ↦ h u ((X ω).window
        (A \ blockCell A_part k u))) - configWindowSum A ((X ω).window A)
        (fun u ↦ h u (((X ω).window A).erasePt u))) = fun ω ↦ (∑ i : Fin k, configWindowSum A
        ((X ω).window (A_part k i)) (fun u ↦ h u ((X ω).window (A \ A_part k i)))) -
        configWindowSum A ((X ω).window A) (fun u ↦ h u (((X ω).window A).erasePt u)) from
    funext fun ω ↦ by
      rw [← sum_configWindowSum_blockCVSplit hAb (hPartDisj k hk) (hPartUnion k hk) (X ω) h]]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_configWindowSum_comp hAb hAm
    ((measurable_window_of_measurableSet (hPartMeas k hk i)).comp hX)
    (Φ := fun ω u ↦ h u ((X ω).window (A \ A_part k i)))
    (hHMeas.comp (measurable_snd.prodMk (((measurable_window_of_measurableSet
      (hAm.diff (hPartMeas k hk i))).comp hX).comp measurable_fst)))).sub
    (measurable_configWindowSum_comp hAb hAm hXA
      (Φ := fun ω u ↦ h u (((X ω).window A).erasePt u)) (hHMeas.comp (measurable_snd.prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (hXA.comp measurable_fst))))))

private lemma ncard_mul_sub_one_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
  rcases m with _ | k <;> [simp; (rw [Nat.cast_succ, add_sub_cancel_right]; positivity)]

private lemma integrable_ncard_inter_of_sq {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] {P : Measure Ω} (X : Ω → PointConfig S)
    (hX : Measurable X) {A B : Set S} (hAb : IsBounded A) (hBA : B ⊆ A) (hBm : MeasurableSet B)
    (hSqInt : Integrable (fun ω ↦ (((X ω).pts ∩ A).ncard : ℝ) ^ 2) P) :
    Integrable (fun ω ↦ (((X ω).pts ∩ B).ncard : ℝ)) P := by
  refine hSqInt.mono (measurable_from_top.comp
    ((measurable_ncard_inter_of_isBounded (hAb.subset hBA) hBm).comp hX)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  exact_mod_cast (Set.ncard_le_ncard (inter_subset_inter_right _ hBA)
    ((X ω).finite_inter hAb)).trans (Nat.le_self_pow (by omega : 2 ≠ 0) _)

private lemma integrable_ncard_pair_of_sq {Ω S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] {P : Measure Ω} (X : Ω → PointConfig S)
    (hX : Measurable X) {A B : Set S} (hAb : IsBounded A) (hBA : B ⊆ A) (hBm : MeasurableSet B)
    (hSqInt : Integrable (fun ω ↦ (((X ω).pts ∩ A).ncard : ℝ) ^ 2) P) :
    Integrable (fun ω ↦ (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1)) P := by
  have hnc := (measurable_ncard_inter_of_isBounded (hAb.subset hBA) hBm).comp hX
  refine hSqInt.mono ((measurable_from_top.comp hnc).mul
    ((measurable_from_top.comp hnc).sub measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hleR : (((X ω).pts ∩ B).ncard : ℝ) ≤ (((X ω).pts ∩ A).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (inter_subset_inter_right _ hBA) ((X ω).finite_inter hAb)
  rw [Real.norm_of_nonneg (ncard_mul_sub_one_nonneg _), Real.norm_of_nonneg (sq_nonneg _), sq]
  nlinarith [Nat.cast_nonneg (α := ℝ) ((X ω).pts ∩ B).ncard]

/-- **Theorem 3a (Block cross-validation convergence under metric-diameter refinement)**:
assuming bounded $\lambda$ and $h$, shrinking partition cell diameters
$\max_i \mathrm{diam}(A_{k,i}) \to 0$, nested refinement $A_{k+1, j} \subseteq A_{k, i}$, and
diffuse singletons $\mathbb{P}(u \in X) = 0$ on $A$, the sum of block cross-validation prediction
errors converges in probability to the Takacs–Fiksel innovation on $X \cap A$. -/
theorem tendstoInMeasure_blockSumPredError_diam {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [IsLocallyFiniteMeasure μ] (X : Ω → PointConfig S)
    (hX : Measurable X) {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    (A_part : (k : ℕ) → Fin k → Set S)
    (hPartMeas : ∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (A_part k i))
    (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRefine : ∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, A_part (k + 1) j ⊆ A_part k i)
    (hDiam : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, Metric.diam (A_part k i) < ε)
    (hDiffuse : ∀ u ∈ A, P {ω | u ∈ (X ω).pts} = 0) (lam h : S → PointConfig S → ℝ)
    (hLamMeas : Measurable (Function.uncurry lam)) (hHMeas : Measurable (Function.uncurry h))
    {M_lam M_h : ℝ} (hLamBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |lam u x| ≤ M_lam)
    (hHBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |h u x| ≤ M_h)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k ≥ 2, ∀ i : Fin k, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A,
      (fun ω ↦ ξ k i u ((X ω).window (A \ A_part k i))) =ᵐ[P] fun ω ↦ pplCompensator P lam
        (fun v ↦ (A_part k i).indicator (fun _ ↦ (1 : ℝ)) v)
        (fun ω' ↦ (X ω').window (A \ A_part k i)) (fun ω' ↦ (X ω').window (A_part k i)) u ω)
    (hQuotInt : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, Integrable (fun ω ↦ lam u
      (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) /
        lam u ((X ω).window (A \ A_part k i))) P)
    (hzero : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, ∀ ω, lam u ((X ω).window (A \ A_part k i)) = 0 →
      lam u (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) = 0) :
    TendstoInMeasure P (fun k ω ↦ blockSumPredError μ h ξ A_part X A k ω -
      innovationError μ lam h A ((X ω).window A)) atTop 0 := by
  have hCellNull : ∀ᵐ u ∂μ.restrict A,
      P {ω | ((X ω).pts ∩ (⋂ n : ℕ, blockCell A_part (n + 2) u)).Nonempty} = 0 :=
    (ae_restrict_mem hAm).mono fun u hu ↦ measure_mono_null (fun ω ⟨y, hyω, hyN⟩ ↦ by
      suffices y = u by exact this ▸ hyω
      by_contra hne
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hDiam (dist y u) (dist_pos.mpr hne))
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hPartUnion (N + 2) (by omega) ▸ hu)
      exact ((Metric.dist_le_diam_of_mem (hAb.subset (hPartUnion (N + 2) (by omega) ▸
        subset_iUnion _ i₀)) (blockCell_eq_of_mem (hPartDisj (N + 2) (by omega)) hi₀ ▸
        mem_iInter.mp hyN N) hi₀).trans_lt (hN (N + 2) (by omega) i₀)).false) (hDiffuse u hu)
  have hDelta1_ev (ω : Ω) : ∀ᶠ k in atTop, configWindowSum A ((X ω).window A)
      (fun u ↦ h u ((X ω).window (A \ blockCell A_part k u))) -
      configWindowSum A ((X ω).window A) (fun u ↦ h u (((X ω).window A).erasePt u)) = 0 := by
    let s := ((X ω).window A).windowFinset hAb
    let δ : ℝ := if hne : s.offDiag.Nonempty then s.offDiag.inf' hne (fun p ↦ dist p.1 p.2)
      else 1
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs with hne
      exacts [(Finset.lt_inf'_iff (H := hne)).mpr fun _ hp ↦
        dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2, zero_lt_one]
    filter_upwards [hDiam δ hδ, eventually_ge_atTop 2] with k hkDiam hk2
    rw [sub_eq_zero]; refine configWindowSum_congr fun u hu ↦ ?_
    rw [PointConfig.pts_window] at hu
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hPartUnion k hk2 ▸ hu.2)
    have hcell := blockCell_eq_of_mem (hPartDisj k hk2) hi₀
    have hmem {w : S} (hw : w ∈ (X ω).pts ∩ A) : w ∈ s :=
      (PointConfig.mem_windowFinset _ hAb).mpr (by rw [PointConfig.pts_window]; exact ⟨hw, hw.2⟩)
    rw [show (X ω).window (A \ blockCell A_part k u) = ((X ω).window A).erasePt u from
      PointConfig.ext <| Set.ext fun v ↦ by
        simp only [PointConfig.pts_window, PointConfig.pts_erasePt, mem_inter_iff,
          Set.mem_sdiff, mem_singleton_iff]
        refine ⟨fun ⟨hv, hvA, hvC⟩ ↦ ⟨⟨hv, hvA⟩, fun hvu ↦ hvC (by rw [hvu, hcell]; exact hi₀)⟩,
          fun ⟨⟨hv, hvA⟩, hvne⟩ ↦ ⟨hv, hvA, fun hvC ↦ ?_⟩⟩
        have huv : (u, v) ∈ s.offDiag :=
          Finset.mem_offDiag.mpr ⟨hmem hu.1, hmem ⟨hv, hvA⟩, Ne.symm hvne⟩
        have hδ_le : δ ≤ dist u v := by
          dsimp only [δ]; split_ifs with hne
          exacts [Finset.inf'_le (fun p ↦ dist p.1 p.2) huv, absurd ⟨(u, v), huv⟩ hne]
        exact (hδ_le.trans (Metric.dist_le_diam_of_mem (hAb.subset (hPartUnion k hk2 ▸
          subset_iUnion _ i₀)) hi₀ (hcell ▸ hvC)) |>.trans_lt (hkDiam i₀)).false]
  refine tendstoInMeasure_of_shift 2 <| (tendstoInMeasure_sub_zero
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (delta1_measurable X hX hAb hAm A_part hPartMeas
      hPartDisj hPartUnion h hHMeas (by omega : 2 ≤ n + 2)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦
        tendsto_nhds_of_eventually_eq ((tendsto_add_atTop_nat 2).eventually (hDelta1_ev ω))))
    (fun ε hε ↦ (tendsto_add_atTop_iff_nat 2).mpr (tendstoInMeasure_blockDelta2 P μ X hX hAb
      hAm A_part hPartMeas hPartDisj hPartUnion hRefine lam h hLamMeas hHMeas hLamBdd hHBdd ξ
      hξMeas hξ_eq hQuotInt hzero hCellNull ε hε))).congr
    (fun n ↦ Eventually.of_forall fun ω ↦ (blockSumPredError_sub_innovation_eq μ h ξ A_part X A
      lam (hPartDisj (n + 2) (by omega)) (hPartUnion (n + 2) (by omega)) hAb ω).symm)
    EventuallyEq.rfl

/-- **Theorem 3b (Block cross-validation convergence under measure refinement and pair bound)**:
assuming bounded $\lambda$ and $h$, shrinking partition cell measures
$\max_i \mu.\mathrm{real}(A_{k,i}) \to 0$, nested refinement $A_{k+1, j} \subseteq A_{k, i}$,
null-set avoidance for measurable $\mu$-null subsets of $A$, and a quadratic pair-intensity bound
on $A$, the sum of block cross-validation prediction errors converges in probability to the
Takacs–Fiksel innovation on $X \cap A$. -/
theorem tendstoInMeasure_blockSumPredError_measure {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    (X : Ω → PointConfig S) (hX : Measurable X) {A : Set S} (hAb : IsBounded A)
    (hAm : MeasurableSet A) (A_part : (k : ℕ) → Fin k → Set S)
    (hPartMeas : ∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (A_part k i))
    (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRefine : ∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, A_part (k + 1) j ⊆ A_part k i)
    (hSize : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, μ.real (A_part k i) < ε)
    (hNull : ∀ N ⊆ A, MeasurableSet N → μ N = 0 → P {ω | ((X ω).pts ∩ N).Nonempty} = 0)
    (hNcardSqInt : Integrable (fun ω ↦ (((X ω).pts ∩ A).ncard : ℝ) ^ 2) P)
    (hPair : ∃ M₂ : ℝ, ∀ B ⊆ A, MeasurableSet B →
      ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) ∂P ≤ M₂ * (μ.real B) ^ 2)
    (lam h : S → PointConfig S → ℝ) (hLamMeas : Measurable (Function.uncurry lam))
    (hHMeas : Measurable (Function.uncurry h)) {M_lam M_h : ℝ}
    (hLamBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |lam u x| ≤ M_lam)
    (hHBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |h u x| ≤ M_h)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k ≥ 2, ∀ i : Fin k, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A,
      (fun ω ↦ ξ k i u ((X ω).window (A \ A_part k i))) =ᵐ[P] fun ω ↦ pplCompensator P lam
        (fun v ↦ (A_part k i).indicator (fun _ ↦ (1 : ℝ)) v)
        (fun ω' ↦ (X ω').window (A \ A_part k i)) (fun ω' ↦ (X ω').window (A_part k i)) u ω)
    (hQuotInt : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, Integrable (fun ω ↦ lam u
      (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) /
        lam u ((X ω).window (A \ A_part k i))) P)
    (hzero : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, ∀ ω, lam u ((X ω).window (A \ A_part k i)) = 0 →
      lam u (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) = 0) :
    TendstoInMeasure P (fun k ω ↦ blockSumPredError μ h ξ A_part X A k ω -
      innovationError μ lam h A ((X ω).window A)) atTop 0 := by
  let M_h' := max M_h 0
  have hPartSub : ∀ k ≥ 2, ∀ i : Fin k, A_part k i ⊆ A := fun k hk i ↦
    hPartUnion k hk ▸ subset_iUnion _ i
  have hCellNull : ∀ᵐ u ∂μ.restrict A,
      P {ω | ((X ω).pts ∩ (⋂ n : ℕ, blockCell A_part (n + 2) u)).Nonempty} = 0 := by
    filter_upwards [ae_restrict_mem hAm] with u hu
    let N_u := ⋂ n : ℕ, blockCell A_part (n + 2) u
    have hNu_sub : N_u ⊆ A :=
      (iInter_subset _ 0).trans (blockCell_subset (hPartSub 2 (by omega)) u)
    have hNu_real0 : μ.real N_u = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]; obtain ⟨N, hN⟩ := eventually_atTop.mp (hSize ε hε)
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hPartUnion (N + 2) (by omega) ▸ hu)
      exact (measureReal_mono ((iInter_subset _ N).trans
          (blockCell_eq_of_mem (hPartDisj (N + 2) (by omega)) hi₀).le)
          ((measure_mono (hPartSub (N + 2) (by omega) i₀)).trans_lt hAb.measure_lt_top).ne).trans
        (hN (N + 2) (by omega) i₀).le) measureReal_nonneg
    exact hNull N_u hNu_sub
      (MeasurableSet.iInter fun n ↦ measurableSet_blockCell (hPartMeas (n + 2) (by omega)) u)
      (by rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left ((measure_mono hNu_sub).trans_lt hAb.measure_lt_top).ne] at hNu_real0)
  let Δ₁ : ℕ → Ω → ℝ := fun k ω ↦ configWindowSum A ((X ω).window A)
      (fun u ↦ h u ((X ω).window (A \ blockCell A_part k u))) -
    configWindowSum A ((X ω).window A) (fun u ↦ h u (((X ω).window A).erasePt u))
  have hDelta1_meas (n : ℕ) : Measurable (Δ₁ (n + 2)) := delta1_measurable X hX hAb hAm A_part
    hPartMeas hPartDisj hPartUnion h hHMeas (by omega : 2 ≤ n + 2)
  obtain ⟨M₂, hM₂⟩ := hPair; let M₂' := max M₂ 0; have hM₂0 : 0 ≤ M₂' := le_max_right _ _
  have hPair_int (B : Set S) (hBA : B ⊆ A) (hBm : MeasurableSet B) :=
    integrable_ncard_pair_of_sq X hX hAb hBA hBm hNcardSqInt
  have hΔ₁_bound (n : ℕ) (ω : Ω) : |Δ₁ (n + 2) ω| ≤ 2 * M_h' * ∑ i : Fin (n + 2),
      (((X ω).pts ∩ A_part (n + 2) i).ncard : ℝ) *
        (((X ω).pts ∩ A_part (n + 2) i).ncard - 1) := by
    have hk2 : 2 ≤ n + 2 := by omega
    rw [show Δ₁ (n + 2) ω = ∑ i : Fin (n + 2), configWindowSum A ((X ω).window (A_part (n + 2) i))
        (fun u ↦ h u ((X ω).window (A \ A_part (n + 2) i)) -
          h u (((X ω).window A).erasePt u)) by
      dsimp only [Δ₁]; rw [← sum_configWindowSum_blockCVSplit hAb (hPartDisj (n + 2) hk2)
        (hPartUnion (n + 2) hk2) (X ω) h, ← sum_configWindowSum_blockCVSplit hAb
        (hPartDisj (n + 2) hk2) (hPartUnion (n + 2) hk2) (X ω)
        (fun u _ ↦ h u (((X ω).window A).erasePt u)), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (configWindowSum_sub hAb _ _ _).symm, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hSi_eq : ((X ω).window (A_part (n + 2) i)).pts ∩ A = (X ω).pts ∩ A_part (n + 2) i :=
      Set.ext fun u ↦ by simp only [PointConfig.pts_window, mem_inter_iff]; exact
        ⟨fun ⟨⟨hx, hi⟩, _⟩ ↦ ⟨hx, hi⟩, fun ⟨hx, hi⟩ ↦ ⟨⟨hx, hi⟩, hPartSub (n + 2) hk2 i hi⟩⟩
    by_cases hcard : ((X ω).pts ∩ A_part (n + 2) i).ncard ≤ 1
    · rw [configWindowSum_congr (g := fun _ ↦ 0) fun u hu ↦ ?_, configWindowSum_zero, abs_zero]
      · exact mul_nonneg (by positivity) (ncard_mul_sub_one_nonneg _)
      · have hu_mem : u ∈ (X ω).pts ∩ A_part (n + 2) i := hSi_eq ▸ hu
        have hss := (Set.ncard_le_one ((X ω).finite_inter
          (hAb.subset (hPartSub (n + 2) hk2 i)))).mp hcard
        rw [show (X ω).window (A \ A_part (n + 2) i) = ((X ω).window A).erasePt u from
          PointConfig.ext <| Set.ext fun v ↦ by
            simp only [PointConfig.pts_window, PointConfig.pts_erasePt, mem_inter_iff,
              Set.mem_sdiff, mem_singleton_iff]
            exact ⟨fun ⟨hv, hvA, hvC⟩ ↦ ⟨⟨hv, hvA⟩, fun hvu ↦ hvC (hvu.symm ▸ hu_mem.2)⟩,
              fun ⟨⟨hv, hvA⟩, hvne⟩ ↦ ⟨hv, hvA, fun hvC ↦ hvne (hss v ⟨hv, hvC⟩ u hu_mem)⟩⟩,
          sub_self]
    · have h2 : (2 : ℝ) ≤ (((X ω).pts ∩ A_part (n + 2) i).ncard : ℝ) := by
        exact_mod_cast Nat.lt_of_not_ge hcard
      refine ((abs_configWindowSum_le hAb _ _).trans ?_).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) (by positivity))
      rw [← mul_comm (((X ω).pts ∩ A_part (n + 2) i).ncard : ℝ), ← hSi_eq,
        ← configWindowSum_const hAb]
      refine configWindowSum_mono hAb _ fun u hu ↦ ?_
      have huA : u ∈ A := hPartSub (n + 2) hk2 i (hSi_eq ▸ hu).2
      have hpt_er : (((X ω).window A).erasePt u).pts ⊆ A := by
        rw [PointConfig.pts_erasePt]; exact sdiff_subset.trans (pts_window_subset le_rfl _)
      exact (abs_sub _ _).trans ((add_le_add ((hHBdd u huA _
        (pts_window_subset sdiff_subset _)).trans (le_max_left _ _))
        ((hHBdd u huA _ hpt_er).trans (le_max_left _ _))).trans_eq (by ring))
  have hsum_int (n : ℕ) : Integrable (fun ω ↦ 2 * M_h' * ∑ i : Fin (n + 2),
      (((X ω).pts ∩ A_part (n + 2) i).ncard : ℝ) *
        (((X ω).pts ∩ A_part (n + 2) i).ncard - 1)) P :=
    (integrable_finsetSum _ fun i _ ↦ hPair_int (A_part (n + 2) i)
      (hPartSub (n + 2) (by omega) i) (hPartMeas (n + 2) (by omega) i)).const_mul _
  have hΔ₁_int (n : ℕ) : Integrable (Δ₁ (n + 2)) P := (hsum_int n).mono
    (hDelta1_meas n).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ ncard_mul_sub_one_nonneg _))]; exact hΔ₁_bound n ω)
  have hΔ₁_L1 : Tendsto (fun n ↦ ∫ ω, |Δ₁ (n + 2) ω - 0| ∂P) atTop (𝓝 0) := by
    simp_rw [sub_zero]; rw [Metric.tendsto_atTop]; intro δ hδ
    let C₀ : ℝ := 2 * M_h' * M₂' * μ.real A + 1; have hC₀ : 0 < C₀ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hSize (δ / (2 * C₀)) (div_pos hδ (by positivity)))
    refine ⟨N, fun n hn ↦ ?_⟩; have hk2 : 2 ≤ n + 2 := by omega
    have h1 := integral_mono (hΔ₁_int n).abs (hsum_int n) (hΔ₁_bound n)
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hPair_int (A_part (n + 2) i)
      (hPartSub (n + 2) hk2 i) (hPartMeas (n + 2) hk2 i)] at h1
    have h2 : (∑ i : Fin (n + 2), ∫ ω, (((X ω).pts ∩ A_part (n + 2) i).ncard : ℝ) *
          (((X ω).pts ∩ A_part (n + 2) i).ncard - 1) ∂P) ≤ M₂' * (δ / (2 * C₀)) * μ.real A := by
      rw [← hPartUnion (n + 2) hk2, measureReal_iUnion_fintype (hPartDisj (n + 2) hk2)
        (hPartMeas (n + 2) hk2) (fun i ↦ ((measure_mono (hPartSub (n + 2) hk2 i)).trans_lt
          hAb.measure_lt_top).ne), Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ (hM₂ _ (hPartSub (n + 2) hk2 i)
        (hPartMeas (n + 2) hk2 i)).trans <| (mul_le_mul_of_nonneg_right (le_max_left M₂ 0)
        (sq_nonneg _)).trans <| by
          rw [sq]; refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (hN (n + 2) (by omega) i).le measureReal_nonneg) hM₂0).trans_eq (by ring)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    have hbound : ∫ ω, |Δ₁ (n + 2) ω| ∂P ≤ (2 * M_h' * M₂' * μ.real A) * (δ / (2 * C₀)) :=
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
    refine hbound.trans_lt ((mul_le_mul_of_nonneg_right (show 2 * M_h' * M₂' * μ.real A ≤ C₀ by
      dsimp only [C₀]; linarith) (div_nonneg hδ.le (by positivity))).trans_lt ?_)
    rw [show C₀ * (δ / (2 * C₀)) = δ / 2 by field_simp [hC₀.ne']]; exact half_lt_self hδ
  refine tendstoInMeasure_of_shift 2 <| (tendstoInMeasure_sub_zero
    (tendstoInMeasure_of_tendsto_integral_abs (g := 0) (Eventually.of_forall fun n ↦
      (hΔ₁_int n).sub (integrable_zero _ _ _)) hΔ₁_L1)
    (fun ε hε ↦ (tendsto_add_atTop_iff_nat 2).mpr (tendstoInMeasure_blockDelta2 P μ X hX hAb
      hAm A_part hPartMeas hPartDisj hPartUnion hRefine lam h hLamMeas hHMeas hLamBdd hHBdd ξ
      hξMeas hξ_eq hQuotInt hzero hCellNull ε hε))).congr
    (fun n ↦ Eventually.of_forall fun ω ↦ (blockSumPredError_sub_innovation_eq μ h ξ A_part X A
      lam (hPartDisj (n + 2) (by omega)) (hPartUnion (n + 2) (by omega)) hAb ω).symm)
    EventuallyEq.rfl

/-! ### 4. Automatic GNZ specialization for null-avoidance and pair-intensity bounds -/

/-- Under `IsPapangelouGNZ` with diffuse reference measure `[NullSingletonClass μ]` and
integrable window count on `A`, `X` avoids every measurable $\mu$-null set $N \subseteq A$ almost
surely (and in particular avoids every singleton $u \in A$ almost surely). -/
theorem nullAvoidance_of_isPapangelouGNZ {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [NullSingletonClass μ] (X : Ω → PointConfig S)
    (hX : Measurable X) (lam₀ : S → PointConfig S → ℝ) (hGNZ : IsPapangelouGNZ P μ X lam₀)
    {A : Set S} (hAb : IsBounded A)
    (hCountInt : Integrable (fun ω ↦ (((X ω).pts ∩ A).ncard : ℝ)) P) :
    (∀ N ⊆ A, MeasurableSet N → μ N = 0 → P {ω | ((X ω).pts ∩ N).Nonempty} = 0) ∧
    (∀ u ∈ A, P {ω | u ∈ (X ω).pts} = 0) := by
  have hNull : ∀ N ⊆ A, MeasurableSet N → μ N = 0 → P {ω | ((X ω).pts ∩ N).Nonempty} = 0 :=
    fun N hNA hNm hN0 ↦ by
      have hNb := hAb.subset hNA
      have hnc_int : Integrable (fun ω ↦ (((X ω).pts ∩ N).ncard : ℝ)) P := hCountInt.mono
        (measurable_from_top.comp
          ((measurable_ncard_inter_of_isBounded hNb hNm).comp hX)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast Set.ncard_le_ncard (inter_subset_inter_right _ hNA)
            ((X ω).finite_inter hAb))
      have hsum := funext fun ω ↦ (configWindowSum_const hNb (X ω) (1 : ℝ)).trans (mul_one _)
      have hgnz := (isPapangelouGNZ_iff.mp hGNZ) hNb hNm (h := fun _ _ ↦ (1 : ℝ)) measurable_const
        (by rwa [hsum]) (by simpa only [abs_one, hsum] using hnc_int)
        (by simp [Measure.restrict_eq_zero.mpr hN0]) (by simp [Measure.restrict_eq_zero.mpr hN0])
      simp only [hsum, Measure.restrict_eq_zero.mpr hN0, integral_zero_measure, integral_const,
        smul_eq_mul, mul_zero] at hgnz
      rw [show {ω | ((X ω).pts ∩ N).Nonempty} = {ω | ¬ ((((X ω).pts ∩ N).ncard : ℝ) = 0)} by
        ext ω; simp [Set.nonempty_iff_ne_empty, (X ω).finite_inter hNb],
        ← ae_iff]
      exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
        hnc_int).mp hgnz
  exact ⟨hNull, fun u hu ↦ by
    simpa using hNull {u} (singleton_subset_iff.mpr hu)
      (measurableSet_singleton u) (measure_singleton u)⟩

/-- Two applications of `IsPapangelouGNZ` for a nonnegative bounded Papangelou intensity
`0 ≤ lam₀ ≤ M₀` yield the quadratic pair-intensity bound
$\mathbb{E}[N_B(X)(N_B(X) - 1)] \le M_0^2 \mu(B)^2$ for every measurable $B \subseteq A$. -/
theorem pairBound_of_isPapangelouGNZ {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [IsLocallyFiniteMeasure μ] (X : Ω → PointConfig S) (hX : Measurable X)
    (lam₀ : S → PointConfig S → ℝ) (hLamMeas : Measurable (Function.uncurry lam₀))
    (hGNZ : IsPapangelouGNZ P μ X lam₀) {A : Set S} (hAb : IsBounded A) {M₀ : ℝ}
    (hLamNonneg : ∀ u ∈ A, ∀ x : PointConfig S, 0 ≤ lam₀ u x)
    (hLamBdd : ∀ u ∈ A, ∀ x : PointConfig S, lam₀ u x ≤ M₀)
    (hSqInt : Integrable (fun ω ↦ (((X ω).pts ∩ A).ncard : ℝ) ^ 2) P) :
    ∀ B ⊆ A, MeasurableSet B →
      ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) ∂P ≤
        M₀ ^ 2 * (μ.real B) ^ 2 := by
  intro B hBA hBm; have hBb := hAb.subset hBA
  let M₀' := max M₀ 0; have hM₀' : 0 ≤ M₀' := le_max_right _ _
  have hCountB_meas : Measurable fun ω ↦ (((X ω).pts ∩ B).ncard : ℝ) :=
    measurable_from_top.comp ((measurable_ncard_inter_of_isBounded hBb hBm).comp hX)
  have hCountB_int := integrable_ncard_inter_of_sq X hX hAb hBA hBm hSqInt
  have hlam_int_meas : Measurable fun ω ↦ ∫ u in B, lam₀ u (X ω) ∂μ :=
    (show Measurable (Function.uncurry fun ω u ↦ lam₀ u (X ω)) from
      hLamMeas.comp (measurable_snd.prodMk (hX.comp measurable_fst))
      ).stronglyMeasurable.integral_prod_right.measurable
  have hlam_int_bdd : ∀ ω, 0 ≤ (∫ u in B, lam₀ u (X ω) ∂μ) ∧
      (∫ u in B, lam₀ u (X ω) ∂μ) ≤ M₀' * μ.real B := fun ω ↦ by
    have : IsFiniteMeasure (μ.restrict B) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hBb.measure_lt_top⟩
    have hint : Integrable (fun u ↦ lam₀ u (X ω)) (μ.restrict B) := Integrable.of_bound
      (hLamMeas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable M₀'
      (ae_restrict_mem hBm |>.mono fun u huB ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hLamNonneg u (hBA huB) (X ω))]
        exact (hLamBdd u (hBA huB) (X ω)).trans (le_max_left _ _))
    exact ⟨setIntegral_nonneg hBm fun u huB ↦ hLamNonneg u (hBA huB) (X ω),
      (integral_mono_ae hint (integrable_const M₀') (ae_restrict_mem hBm |>.mono fun u huB ↦
        (hLamBdd u (hBA huB) (X ω)).trans (le_max_left _ _))).trans_eq (by simp [mul_comm])⟩
  have hgnz_step (h_i : S → PointConfig S → ℝ) (hm : Measurable (Function.uncurry h_i))
      (hnn : ∀ u ∈ B, ∀ x, 0 ≤ h_i u x) {lhs c : Ω → ℝ}
      (hl_eq : (fun ω ↦ configWindowSum B (X ω) (fun u ↦ h_i u ((X ω).erasePt u))) = lhs)
      (hl_int : Integrable lhs P)
      (hr_eq : ∀ ω, (∫ u in B, h_i u (X ω) * lam₀ u (X ω) ∂μ) =
        c ω * ∫ u in B, lam₀ u (X ω) ∂μ)
      (hc_meas : Measurable c) (hc_nn : ∀ ω, 0 ≤ c ω) (hc_int : Integrable c P) :
      ∫ ω, lhs ω ∂P ≤ M₀' * μ.real B * ∫ ω, c ω ∂P := by
    have hr_int : Integrable (fun ω ↦ ∫ u in B, h_i u (X ω) * lam₀ u (X ω) ∂μ) P := by
      rw [funext hr_eq]; refine (hc_int.const_mul (M₀' * μ.real B)).mono
        (hc_meas.mul hlam_int_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hc_nn ω) (hlam_int_bdd ω).1),
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM₀' measureReal_nonneg) (hc_nn ω))]
      exact (mul_le_mul_of_nonneg_left (hlam_int_bdd ω).2 (hc_nn ω)).trans_eq (by ring)
    have hgnz := (isPapangelouGNZ_iff.mp hGNZ) hBb hBm hm (hl_eq ▸ hl_int)
      (by rwa [show (fun ω ↦ configWindowSum B (X ω) (fun u ↦ |h_i u ((X ω).erasePt u)|)) =
        lhs from hl_eq ▸ funext fun _ ↦ configWindowSum_congr fun u hu ↦
          abs_of_nonneg (hnn u hu.2 _)])
      hr_int (by rwa [show (fun ω ↦ ∫ u in B, |h_i u (X ω) * lam₀ u (X ω)| ∂μ) = _ from
        funext fun _ ↦ setIntegral_congr_fun hBm fun u huB ↦ abs_of_nonneg
          (mul_nonneg (hnn u huB _) (hLamNonneg u (hBA huB) _))])
    rw [hl_eq, funext hr_eq] at hgnz; rw [hgnz, ← integral_const_mul]
    exact integral_mono (by rwa [← funext hr_eq]) (hc_int.const_mul _) fun ω ↦
      (mul_le_mul_of_nonneg_left (hlam_int_bdd ω).2 (hc_nn ω)).trans_eq (by ring)
  let h₁ : S → PointConfig S → ℝ := fun _ y ↦ (((y.pts ∩ B).ncard : ℝ))
  have hsum₁ : (fun ω ↦ configWindowSum B (X ω) (fun u ↦ h₁ u ((X ω).erasePt u))) =
      fun ω ↦ (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) := funext fun ω ↦ by
    rw [configWindowSum_congr (g := fun _ ↦ (((X ω).pts ∩ B).ncard : ℝ) - 1) fun u hu ↦ by
      have hset : ((X ω).erasePt u).pts ∩ B = ((X ω).pts ∩ B) \ {u} := by
        ext v; simp only [PointConfig.pts_erasePt, mem_inter_iff, Set.mem_sdiff]; tauto
      simp only [h₁, hset, Set.ncard_sdiff_singleton_of_mem hu,
        Nat.cast_sub ((Set.ncard_pos ((X ω).finite_inter hBb)).mpr ⟨u, hu⟩), Nat.cast_one],
      configWindowSum_const hBb]
  have hstep1 := hgnz_step h₁ ((measurable_from_top.comp
      (measurable_ncard_inter_of_isBounded hBb hBm)).comp measurable_snd)
    (fun _ _ _ ↦ Nat.cast_nonneg _) hsum₁ (integrable_ncard_pair_of_sq X hX hAb hBA hBm hSqInt)
    (fun _ ↦ integral_const_mul _ _) hCountB_meas (fun _ ↦ Nat.cast_nonneg _) hCountB_int
  have hsum₂ := funext fun ω ↦ (configWindowSum_const hBb (X ω) (1 : ℝ)).trans (mul_one _)
  have hstep2 : ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) ∂P ≤ M₀' * μ.real B :=
    (hgnz_step (fun _ _ ↦ (1 : ℝ)) measurable_const (fun _ _ _ ↦ zero_le_one) hsum₂ hCountB_int
      (fun _ ↦ integral_const_mul _ _) measurable_const (fun _ ↦ zero_le_one)
      (integrable_const 1)).trans_eq (by simp)
  refine (hstep1.trans (mul_le_mul_of_nonneg_left hstep2
    (mul_nonneg hM₀' measureReal_nonneg))).trans_eq ?_
  by_cases hBne : B.Nonempty
  · obtain ⟨u, huB⟩ := hBne
    rw [show M₀' = M₀ from max_eq_left ((hLamNonneg u (hBA huB) PointConfig.empty).trans
      (hLamBdd u (hBA huB) PointConfig.empty))]; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hBne]; simp

/-- **Theorem 3b derived automatically from `IsPapangelouGNZ`**: under `[NullSingletonClass μ]`,
if `X` has a nonnegative bounded true Papangelou conditional intensity `lam₀ ≤ M₀` on `A` and
square-integrable point count `#(X ∩ A) ∈ L²(P)`, then both null-set avoidance and the
quadratic pair-intensity bound hold automatically, yielding Theorem 3b convergence. -/
theorem tendstoInMeasure_blockSumPredError_of_isPapangelouGNZ {Ω S : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure S) [IsLocallyFiniteMeasure μ]
    [NullSingletonClass μ] (X : Ω → PointConfig S) (hX : Measurable X) {A : Set S}
    (hAb : IsBounded A) (hAm : MeasurableSet A) (A_part : (k : ℕ) → Fin k → Set S)
    (hPartMeas : ∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (A_part k i))
    (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRefine : ∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, A_part (k + 1) j ⊆ A_part k i)
    (hSize : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, μ.real (A_part k i) < ε)
    (lam₀ : S → PointConfig S → ℝ) (hLam₀Meas : Measurable (Function.uncurry lam₀))
    (hGNZ : IsPapangelouGNZ P μ X lam₀) {M₀ : ℝ}
    (hLam₀Nonneg : ∀ u ∈ A, ∀ x : PointConfig S, 0 ≤ lam₀ u x)
    (hLam₀Bdd : ∀ u ∈ A, ∀ x : PointConfig S, lam₀ u x ≤ M₀)
    (hSqInt : Integrable (fun ω ↦ (((X ω).pts ∩ A).ncard : ℝ) ^ 2) P)
    (lam h : S → PointConfig S → ℝ) (hLamMeas : Measurable (Function.uncurry lam))
    (hHMeas : Measurable (Function.uncurry h)) {M_lam M_h : ℝ}
    (hLamBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |lam u x| ≤ M_lam)
    (hHBdd : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |h u x| ≤ M_h)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k ≥ 2, ∀ i : Fin k, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A,
      (fun ω ↦ ξ k i u ((X ω).window (A \ A_part k i))) =ᵐ[P] fun ω ↦ pplCompensator P lam
        (fun v ↦ (A_part k i).indicator (fun _ ↦ (1 : ℝ)) v)
        (fun ω' ↦ (X ω').window (A \ A_part k i)) (fun ω' ↦ (X ω').window (A_part k i)) u ω)
    (hQuotInt : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, Integrable (fun ω ↦ lam u
      (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) /
        lam u ((X ω).window (A \ A_part k i))) P)
    (hzero : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, ∀ ω, lam u ((X ω).window (A \ A_part k i)) = 0 →
      lam u (((X ω).window (A \ A_part k i)).union ((X ω).window (A_part k i))) = 0) :
    TendstoInMeasure P (fun k ω ↦ blockSumPredError μ h ξ A_part X A k ω -
      innovationError μ lam h A ((X ω).window A)) atTop 0 :=
  tendstoInMeasure_blockSumPredError_measure P μ X hX hAb hAm A_part hPartMeas hPartDisj
    hPartUnion hRefine hSize (nullAvoidance_of_isPapangelouGNZ P μ X hX lam₀ hGNZ hAb
      (integrable_ncard_inter_of_sq X hX hAb le_rfl hAm hSqInt)).1 hSqInt
    ⟨M₀ ^ 2, pairBound_of_isPapangelouGNZ P μ X hX lam₀ hLam₀Meas hGNZ hAb hLam₀Nonneg
      hLam₀Bdd hSqInt⟩ lam h hLamMeas hHMeas hLamBdd hHBdd ξ hξMeas hξ_eq hQuotInt hzero

/-! ### 5. Concrete dyadic-split non-vacuity witness and Block Corollary 1 -/

/-- Breakpoint `b k j` for the `k`-cell dyadic-splitting partition of `[0, 1)`. -/
def dyadicSplitPoint (k j : ℕ) : ℝ :=
  let m := Nat.log 2 k; let r := k - 2 ^ m
  if j ≤ 2 * r then (j : ℝ) / (2 : ℝ) ^ (m + 1) else ((j - r : ℕ) : ℝ) / (2 : ℝ) ^ m

/-- Defining equation for `dyadicSplitPoint`. -/
theorem dyadicSplitPoint_def (k j : ℕ) : dyadicSplitPoint k j =
    let m := Nat.log 2 k; let r := k - 2 ^ m
    if j ≤ 2 * r then (j : ℝ) / (2 : ℝ) ^ (m + 1) else ((j - r : ℕ) : ℝ) / (2 : ℝ) ^ m := (rfl)

/-- Concrete nested dyadic-splitting partition `[b k i, b k (i + 1))` of `[0, 1) ⊆ ℝ`. -/
def dyadicSplitPartition (k : ℕ) (i : Fin k) : Set ℝ :=
  Set.Ico (dyadicSplitPoint k i.1) (dyadicSplitPoint k (i.1 + 1))

/-- Defining equation for `dyadicSplitPartition`. -/
theorem dyadicSplitPartition_def (k : ℕ) (i : Fin k) : dyadicSplitPartition k i =
    Set.Ico (dyadicSplitPoint k i.1) (dyadicSplitPoint k (i.1 + 1)) := (rfl)

private lemma dyadicSplitPoint_of_le {k j : ℕ} (hj : j ≤ 2 * (k - 2 ^ Nat.log 2 k)) :
    dyadicSplitPoint k j = (j : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) := by
  dsimp only [dyadicSplitPoint]; split_ifs; rfl

private lemma dyadicSplitPoint_of_ge {k j : ℕ} (hj : 2 * (k - 2 ^ Nat.log 2 k) ≤ j) :
    dyadicSplitPoint k j = ((j - (k - 2 ^ Nat.log 2 k) : ℕ) : ℝ) / (2 : ℝ) ^ Nat.log 2 k := by
  dsimp only [dyadicSplitPoint]; split_ifs with h
  · rw [le_antisymm h hj, show 2 * (k - 2 ^ Nat.log 2 k) - (k - 2 ^ Nat.log 2 k) =
      k - 2 ^ Nat.log 2 k by omega, pow_succ]; push_cast; field_simp
  · rfl

private lemma dyadicSplitPoint_self {k : ℕ} (hk : 1 ≤ k) : dyadicSplitPoint k k = 1 := by
  have h1 := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  rw [dyadicSplitPoint_of_ge (by rw [pow_succ] at h2; omega),
    show k - (k - 2 ^ Nat.log 2 k) = 2 ^ Nat.log 2 k by omega, Nat.cast_pow, Nat.cast_ofNat,
    div_self (by positivity)]

private lemma dyadicSplitPoint_mono (k : ℕ) : Monotone (dyadicSplitPoint k) :=
  monotone_nat_of_le_succ fun n ↦ by
    by_cases hn : n < 2 * (k - 2 ^ Nat.log 2 k)
    · rw [dyadicSplitPoint_of_le hn.le, dyadicSplitPoint_of_le hn]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by positivity)
    · rw [dyadicSplitPoint_of_ge (Nat.not_lt.mp hn),
        dyadicSplitPoint_of_ge ((Nat.not_lt.mp hn).trans (Nat.le_succ n))]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right (Nat.le_succ n) _)
        (by positivity)

/-- Every cell of `dyadicSplitPartition` is measurable. -/
theorem measurableSet_dyadicSplitPartition (k : ℕ) (i : Fin k) :
    MeasurableSet (dyadicSplitPartition k i) := measurableSet_Ico

/-- Cells of `dyadicSplitPartition k` are pairwise disjoint. -/
theorem pairwise_disjoint_dyadicSplitPartition (k : ℕ) :
    Pairwise (Disjoint on dyadicSplitPartition k) := fun i j hij ↦ by
  rw [Function.onFun, dyadicSplitPartition_def, dyadicSplitPartition_def, Set.disjoint_left]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hlt
  · exact fun _ h1 h2 ↦ (h2.1.trans_lt (h1.2.trans_le (dyadicSplitPoint_mono k (by omega)))).false
  · exact absurd (Fin.ext heq) hij
  · exact fun _ h1 h2 ↦ (h1.1.trans_lt (h2.2.trans_le (dyadicSplitPoint_mono k (by omega)))).false

/-- The union of `dyadicSplitPartition k` over `i : Fin k` equals `Set.Ico 0 1` for every
`k ≥ 1`. -/
theorem iUnion_dyadicSplitPartition {k : ℕ} (hk : 1 ≤ k) :
    (⋃ i : Fin k, dyadicSplitPartition k i) = Set.Ico 0 1 := by
  classical
  have h0 : dyadicSplitPoint k 0 = 0 := by simp [dyadicSplitPoint_def]
  ext x; simp only [mem_iUnion, dyadicSplitPartition_def, mem_Ico]
  refine ⟨fun ⟨i, h1, h2⟩ ↦ ⟨(h0 ▸ dyadicSplitPoint_mono k (Nat.zero_le i.1)).trans h1,
      h2.trans_le (dyadicSplitPoint_self hk ▸ dyadicSplitPoint_mono k i.isLt)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  let s : Finset (Fin k) := Finset.univ.filter fun i ↦ x < dyadicSplitPoint k (i.1 + 1)
  have hne : s.Nonempty := ⟨⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [Nat.sub_add_cancel hk, dyadicSplitPoint_self hk] using h2⟩⟩
  refine ⟨s.min' hne, ?_, (Finset.mem_filter.mp (Finset.min'_mem s hne)).2⟩
  by_cases h0i : (s.min' hne).1 = 0
  · rw [h0i, h0]; exact h1
  · by_contra hnot
    have := Finset.min'_le s ⟨(s.min' hne).1 - 1, lt_of_le_of_lt (Nat.sub_le _ _)
      (s.min' hne).isLt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0i)]; exact lt_of_not_ge hnot⟩)
    change (s.min' hne).1 ≤ (s.min' hne).1 - 1 at this; omega

private lemma dyadicSplitPoint_succ_of_le {k q : ℕ} (hk : 1 ≤ k)
    (hq : q ≤ 2 * (k - 2 ^ Nat.log 2 k + 1)) :
    dyadicSplitPoint (k + 1) q = (q : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) := by
  have h1 := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  by_cases hpow : k + 1 < 2 ^ (Nat.log 2 k + 1)
  · have hm : Nat.log 2 (k + 1) = Nat.log 2 k :=
      (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, hpow⟩
    rw [dyadicSplitPoint_of_le (by rw [hm]; omega), hm]
  · have hpe : k + 1 = 2 ^ (Nat.log 2 k + 1) := by omega
    have hm : Nat.log 2 (k + 1) = Nat.log 2 k + 1 := hpe ▸ Nat.log_pow (by norm_num) _
    rw [dyadicSplitPoint_of_ge (by rw [hm, hpe, Nat.sub_self]; omega), hm, hpe, Nat.sub_self,
      Nat.sub_zero]

/-- Nested refinement of `dyadicSplitPartition`: for `k ≥ 1`, every cell of level `k + 1` lies
inside a cell of level `k`. -/
theorem dyadicSplitPartition_refine {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    ∃ i : Fin k, dyadicSplitPartition (k + 1) j ⊆ dyadicSplitPartition k i := by
  have h1 := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have hr : k - 2 ^ Nat.log 2 k < 2 ^ Nat.log 2 k := by rw [pow_succ] at h2; omega
  by_cases ha : j.1 < 2 * (k - 2 ^ Nat.log 2 k)
  · refine ⟨⟨j.1, by omega⟩, Set.Ico_subset_Ico ?_ ?_⟩ <;> dsimp only
    · rw [dyadicSplitPoint_of_le (k := k) ha.le, dyadicSplitPoint_succ_of_le hk (by omega)]
    · rw [dyadicSplitPoint_succ_of_le hk (by omega), dyadicSplitPoint_of_le (k := k) ha]
  · by_cases hb : j.1 ≤ 2 * (k - 2 ^ Nat.log 2 k) + 1
    · refine ⟨⟨2 * (k - 2 ^ Nat.log 2 k), by omega⟩, Set.Ico_subset_Ico ?_ ?_⟩ <;> dsimp only
      · rw [dyadicSplitPoint_of_le (k := k) le_rfl, dyadicSplitPoint_succ_of_le hk (by omega)]
        exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
          2 * (k - 2 ^ Nat.log 2 k) ≤ j.1)) (by positivity)
      · rw [dyadicSplitPoint_succ_of_le hk (by omega), dyadicSplitPoint_of_ge (k := k) (by omega),
          show 2 * (k - 2 ^ Nat.log 2 k) + 1 - (k - 2 ^ Nat.log 2 k) =
            k - 2 ^ Nat.log 2 k + 1 by omega,
          div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
        have : ((j.1 + 1 : ℕ) : ℝ) ≤ 2 * ((k - 2 ^ Nat.log 2 k + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j.1 + 1 ≤ 2 * (k - 2 ^ Nat.log 2 k + 1))
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 k by positivity]
    · have hp : k + 1 < 2 ^ (Nat.log 2 k + 1) := by have := j.isLt; rw [pow_succ'] at *; omega
      have hm : Nat.log 2 (k + 1) = Nat.log 2 k :=
        (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, hp⟩
      have hr' : k + 1 - 2 ^ Nat.log 2 (k + 1) = k - 2 ^ Nat.log 2 k + 1 := by rw [hm]; omega
      refine ⟨⟨j.1 - 1, by omega⟩, Set.Ico_subset_Ico ?_ ?_⟩ <;> dsimp only <;>
        (rw [dyadicSplitPoint_of_ge (k := k) (by omega),
          dyadicSplitPoint_of_ge (k := k + 1) (by rw [hr']; omega), hr', hm];
         exact le_of_eq (by congr 2; omega))

/-- Diameter bound `Metric.diam (dyadicSplitPartition k i) ≤ 2 / k`. -/
theorem diam_dyadicSplitPartition_le {k : ℕ} (i : Fin k) :
    Metric.diam (dyadicSplitPartition k i) ≤ 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr i.pos
  have hlt_pow : k < 2 * 2 ^ Nat.log 2 k := by
    simpa [pow_succ'] using Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have hstep : dyadicSplitPoint k (i.1 + 1) - dyadicSplitPoint k i.1 ≤
      1 / (2 : ℝ) ^ Nat.log 2 k := by
    by_cases hi : i.1 + 1 ≤ 2 * (k - 2 ^ Nat.log 2 k)
    · rw [dyadicSplitPoint_of_le (j := i.1 + 1) hi, dyadicSplitPoint_of_le (j := i.1) (by omega),
        pow_succ, ← sub_div, show ((i.1 + 1 : ℕ) : ℝ) - (i.1 : ℝ) = 1 by push_cast; ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 k by positivity]
    · rw [dyadicSplitPoint_of_ge (by omega : 2 * (k - 2 ^ Nat.log 2 k) ≤ i.1),
        dyadicSplitPoint_of_ge (by omega : 2 * (k - 2 ^ Nat.log 2 k) ≤ i.1 + 1), ← sub_div,
        show i.1 + 1 - (k - 2 ^ Nat.log 2 k) = (i.1 - (k - 2 ^ Nat.log 2 k)) + 1 by omega]
      push_cast; ring_nf; exact le_rfl
  refine (Metric.diam_le_of_forall_dist_le
    (sub_nonneg.mpr (dyadicSplitPoint_mono k (Nat.le_succ _))) fun x hx y hy ↦ ?_).trans
    (hstep.trans ?_)
  · rw [dyadicSplitPartition_def, mem_Ico] at hx hy; rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast hlt_pow.le

/-- **Concrete Theorem 3a non-vacuity witness**: unit-intensity Poisson point process
`windowPoissonConfigMeasure 1 volume (Set.Ico 0 1)` on `[0, 1) ⊆ ℝ` with the dyadic-splitting
partition `dyadicSplitPartition` and constant `lam = 1`, `h = 1`. -/
theorem tendstoInMeasure_blockSumPredError_dyadicPoisson :
    let P := windowPoissonConfigMeasure 1 (volume : Measure ℝ) (Set.Ico 0 1)
    let ξ : (k : ℕ) → Fin k → ℝ → PointConfig ℝ → ℝ :=
      fun k i u _ ↦ (dyadicSplitPartition k i).indicator (fun _ ↦ (1 : ℝ)) u
    TendstoInMeasure P (fun k ω ↦
      blockSumPredError volume (fun _ _ ↦ 1) ξ dyadicSplitPartition id (Set.Ico 0 1) k ω -
        innovationError volume (fun _ _ ↦ 1) (fun _ _ ↦ 1) (Set.Ico 0 1)
          (ω.window (Set.Ico 0 1))) atTop 0 := by
  intro P ξ
  refine tendstoInMeasure_blockSumPredError_diam P volume id measurable_id
    (Metric.isBounded_Ico 0 1) measurableSet_Ico dyadicSplitPartition
    (fun k _ ↦ measurableSet_dyadicSplitPartition k)
    (fun k _ ↦ pairwise_disjoint_dyadicSplitPartition k)
    (fun k _ ↦ iUnion_dyadicSplitPartition (by omega))
    (fun k _ ↦ dyadicSplitPartition_refine (by omega)) (fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      refine eventually_atTop.mpr ⟨max N 1, fun k hk i ↦
        (diam_dyadicSplitPartition_le i).trans_lt ?_⟩
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm]
      exact (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hk))))
    (fun u _ ↦ by
      dsimp only [P]
      rw [windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict 1 volume measurableSet_Ico]
      exact poissonConfigMeasure_mem_pts 1 (volume.restrict (Set.Ico (0 : ℝ) 1)) u)
    (fun _ _ ↦ 1) (fun _ _ ↦ 1) measurable_const measurable_const (M_lam := 1) (M_h := 1)
    (fun _ _ _ _ ↦ by norm_num) (fun _ _ _ _ ↦ by norm_num) ξ
    (fun k _ i ↦ (measurable_const.indicator (measurableSet_dyadicSplitPartition k i)).comp
      measurable_fst)
    (fun k _ i u _ ↦ Eventually.of_forall fun ω ↦ by
      have hW := pplWeight_eq_of_const_condIntensity P (ρ := fun _ ↦ (1 : ℝ))
        (fun v ↦ (dyadicSplitPartition k i).indicator (fun _ ↦ (1 : ℝ)) v)
        (X_T := fun ω' ↦ (id ω').window (Set.Ico (0 : ℝ) 1 \ dyadicSplitPartition k i))
        (measurable_window_of_measurableSet ((measurableSet_Ico (a := (0 : ℝ)) (b := 1)).diff
          (measurableSet_dyadicSplitPartition k i)))
        (fun ω' ↦ (id ω').window (dyadicSplitPartition k i)) (u := u) one_ne_zero
      dsimp only [ξ]; rw [pplCompensator_def, congrFun hW ω, mul_one])
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ h0 ↦ absurd h0 one_ne_zero)

private lemma measurable_gibbsCondIntensity {Θ S : Type*} [Bornology S] [MeasurableSpace S]
    (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ)
    (hΦ₁Meas : Measurable fun u ↦ Φ₁ u θ)
    (hΦ₂Meas : Measurable (Function.uncurry fun u (x : PointConfig S) ↦ Φ₂ u x θ)) :
    Measurable (Function.uncurry (gibbsCondIntensity Φ₁ Φ₂ θ)) := by
  rw [show Function.uncurry (gibbsCondIntensity Φ₁ Φ₂ θ) = fun p : S × PointConfig S ↦
      Real.exp (Φ₁ p.1 θ + Φ₂ p.1 p.2 θ) from funext fun p ↦ gibbsCondIntensity_def ..]
  exact Real.continuous_exp.measurable.comp ((hΦ₁Meas.comp measurable_fst).add hΦ₂Meas)

private lemma measurable_powerTestFun_gibbs {Θ S : Type*} [Bornology S] [MeasurableSpace S]
    (Φ₁ : S → Θ → ℝ) (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (α : ℝ)
    (hlamMeas : Measurable (Function.uncurry (gibbsCondIntensity Φ₁ Φ₂ θ))) :
    Measurable (Function.uncurry (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ))) := by
  rw [show Function.uncurry (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)) = fun p ↦
      1 / (gibbsCondIntensity Φ₁ Φ₂ θ p.1 p.2) ^ α from funext fun p ↦ powerTestFun_def ..]
  exact measurable_const.div (hlamMeas.pow_const α)

/-- Boundedness of `gibbsCondIntensity Φ₁ Φ₂ θ` whenever `|Φ₁ u θ| ≤ C₁` and `|Φ₂ u x θ| ≤ C₂`
on `u ∈ A, x.pts ⊆ A`. -/
theorem gibbsCondIntensity_bounds_of_bounded {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) {A : Set S} {C₁ C₂ : ℝ}
    (hΦ₁ : ∀ u ∈ A, |Φ₁ u θ| ≤ C₁)
    (hΦ₂ : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |Φ₂ u x θ| ≤ C₂)
    {u : S} (hu : u ∈ A) {x : PointConfig S} (hx : x.pts ⊆ A) :
    Real.exp (-(C₁ + C₂)) ≤ gibbsCondIntensity Φ₁ Φ₂ θ u x ∧
      |gibbsCondIntensity Φ₁ Φ₂ θ u x| ≤ Real.exp (C₁ + C₂) := by
  have h1 := abs_le.mp (hΦ₁ u hu); have h2 := abs_le.mp (hΦ₂ u hu x hx)
  rw [gibbsCondIntensity_def, abs_of_pos (Real.exp_pos _)]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- Integrability of the conditional-intensity quotient for a bounded Gibbs model on `B ⊆ A`. -/
theorem gibbsCondIntensity_quot_integrable {Ω Θ S : Type*} [MeasurableSpace Ω] [Bornology S]
    [MeasurableSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → PointConfig S) (hX : Measurable X) (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (hΦ₁Meas : Measurable fun u ↦ Φ₁ u θ)
    (hΦ₂Meas : Measurable (Function.uncurry fun u (x : PointConfig S) ↦ Φ₂ u x θ)) {A B : Set S}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hBA : B ⊆ A) {C₂ : ℝ}
    (hΦ₂ : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |Φ₂ u x θ| ≤ C₂) {u : S} (hu : u ∈ A) :
    Integrable (fun ω ↦ gibbsCondIntensity Φ₁ Φ₂ θ u
        (((X ω).window (A \ B)).union ((X ω).window B)) /
      gibbsCondIntensity Φ₁ Φ₂ θ u ((X ω).window (A \ B))) P := by
  have hlam_u := (measurable_gibbsCondIntensity Φ₁ Φ₂ θ hΦ₁Meas hΦ₂Meas).comp
    ((measurable_const (a := u)).prodMk measurable_id)
  simp_rw [window_sdiff_union_window hBA]
  refine Integrable.of_bound ((hlam_u.comp ((measurable_window_of_measurableSet hAm).comp hX)).div
    (hlam_u.comp ((measurable_window_of_measurableSet (hAm.diff hBm)).comp hX))
    ).aestronglyMeasurable (Real.exp (2 * C₂)) (Eventually.of_forall fun ω ↦ ?_)
  have hb1 := abs_le.mp (hΦ₂ u hu ((X ω).window A) (pts_window_subset le_rfl (X ω)))
  have hb2 := abs_le.mp (hΦ₂ u hu _ (pts_window_subset (sdiff_subset (t := B)) (X ω)))
  rw [gibbsCondIntensity_def, gibbsCondIntensity_def, ← Real.exp_sub, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Boundedness of `powerTestFun α ξ₀` (`α ≥ 0`) whenever `0 < c ≤ ξ₀ u x` on
`u ∈ A, x.pts ⊆ A`. -/
theorem powerTestFun_bounded_of_lowerBound {S : Type*} [Bornology S] (ξ₀ : S → PointConfig S → ℝ)
    {A : Set S} {c α : ℝ} (hc : 0 < c) (hα : 0 ≤ α)
    (hLow : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → c ≤ ξ₀ u x)
    {u : S} (hu : u ∈ A) {x : PointConfig S} (hx : x.pts ⊆ A) :
    |powerTestFun α ξ₀ u x| ≤ c ^ (-α) := by
  have hpos : 0 < ξ₀ u x := hc.trans_le (hLow u hu x hx)
  rw [powerTestFun_def, abs_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hpos.le α)),
    one_div, ← Real.rpow_neg hpos.le]
  exact Real.rpow_le_rpow_of_nonpos hc (hLow u hu x hx) (neg_nonpos.mpr hα)

/-- Boundedness of `powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)` (`α ≥ 0`, covering `rawTestFun`
at `α = 0` and `stoyanGrabarnikTestFun` at `α = 1`) for bounded Gibbs potentials. -/
theorem powerTestFun_gibbsCondIntensity_bounded_on {Θ S : Type*} [Bornology S] (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) {A : Set S} {C₁ C₂ α : ℝ} (hα : 0 ≤ α)
    (hΦ₁ : ∀ u ∈ A, |Φ₁ u θ| ≤ C₁)
    (hΦ₂ : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |Φ₂ u x θ| ≤ C₂)
    {u : S} (hu : u ∈ A) {x : PointConfig S} (hx : x.pts ⊆ A) :
    |powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ) u x| ≤ Real.exp (α * (C₁ + C₂)) := by
  have h := powerTestFun_bounded_of_lowerBound (gibbsCondIntensity Φ₁ Φ₂ θ) (Real.exp_pos _) hα
    (fun _ hv _ hy ↦ (gibbsCondIntensity_bounds_of_bounded Φ₁ Φ₂ θ hΦ₁ hΦ₂ hv hy).1) hu hx
  refine h.trans_eq ?_; rw [← Real.exp_mul]; congr 1; ring

/-- **Block Corollary 1 (`cor:ConditionsThm`, diameter form)**: for any bounded Gibbs model
`gibbsCondIntensity Φ₁ Φ₂ θ` with measurable bounded potentials `|Φ₁| ≤ C₁`, `|Φ₂| ≤ C₂` on `A`
and `powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)` (`α ≥ 0`), all boundedness and quotient
integrability conditions of Theorem 3a hold automatically. -/
theorem cor_conditionsThm_block {Ω Θ S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [IsLocallyFiniteMeasure μ] (X : Ω → PointConfig S)
    (hX : Measurable X) {A : Set S} (hAb : IsBounded A) (hAm : MeasurableSet A)
    (A_part : (k : ℕ) → Fin k → Set S)
    (hPartMeas : ∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (A_part k i))
    (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRefine : ∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, A_part (k + 1) j ⊆ A_part k i)
    (hDiam : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, Metric.diam (A_part k i) < ε)
    (hDiffuse : ∀ u ∈ A, P {ω | u ∈ (X ω).pts} = 0) (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (hΦ₁Meas : Measurable fun u ↦ Φ₁ u θ)
    (hΦ₂Meas : Measurable (Function.uncurry fun u (x : PointConfig S) ↦ Φ₂ u x θ))
    {C₁ C₂ α : ℝ} (hα : 0 ≤ α) (hΦ₁ : ∀ u ∈ A, |Φ₁ u θ| ≤ C₁)
    (hΦ₂ : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |Φ₂ u x θ| ≤ C₂)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k ≥ 2, ∀ i : Fin k, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A,
      (fun ω ↦ ξ k i u ((X ω).window (A \ A_part k i))) =ᵐ[P] fun ω ↦ pplCompensator P
        (gibbsCondIntensity Φ₁ Φ₂ θ) (fun v ↦ (A_part k i).indicator (fun _ ↦ (1 : ℝ)) v)
        (fun ω' ↦ (X ω').window (A \ A_part k i)) (fun ω' ↦ (X ω').window (A_part k i)) u ω) :
    TendstoInMeasure P (fun k ω ↦ blockSumPredError μ
      (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)) ξ A_part X A k ω - innovationError μ
      (gibbsCondIntensity Φ₁ Φ₂ θ) (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)) A
      ((X ω).window A)) atTop 0 :=
  have hlm := measurable_gibbsCondIntensity Φ₁ Φ₂ θ hΦ₁Meas hΦ₂Meas
  tendstoInMeasure_blockSumPredError_diam P μ X hX hAb hAm A_part hPartMeas hPartDisj hPartUnion
    hRefine hDiam hDiffuse (gibbsCondIntensity Φ₁ Φ₂ θ)
    (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)) hlm (measurable_powerTestFun_gibbs _ _ _ α hlm)
    (M_lam := Real.exp (C₁ + C₂)) (M_h := Real.exp (α * (C₁ + C₂)))
    (fun _ hu _ hx ↦ (gibbsCondIntensity_bounds_of_bounded Φ₁ Φ₂ θ hΦ₁ hΦ₂ hu hx).2)
    (fun _ hu _ hx ↦ powerTestFun_gibbsCondIntensity_bounded_on Φ₁ Φ₂ θ hα hΦ₁ hΦ₂ hu hx)
    ξ hξMeas hξ_eq (fun k hk i _ hu ↦ gibbsCondIntensity_quot_integrable P X hX Φ₁ Φ₂ θ
      hΦ₁Meas hΦ₂Meas hAm (hPartMeas k hk i) (hPartUnion k hk ▸ subset_iUnion _ i) hΦ₂ hu)
    (fun _ _ _ _ _ _ h0 ↦ False.elim (gibbsCondIntensity_ne_zero Φ₁ Φ₂ θ _ _ h0))

/-- **Block Corollary 1 (`cor:ConditionsThm`, GNZ/measure form)**: for any bounded Gibbs model
`gibbsCondIntensity Φ₁ Φ₂ θ` with `powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)` (`α ≥ 0`) or
`rawTestFun` (`α = 0`) and a process `X` satisfying `IsPapangelouGNZ` with bounded intensity and
`L²` window count, Theorem 3b holds automatically. -/
theorem cor_conditionsThm_block_measure {Ω Θ S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure S) [IsLocallyFiniteMeasure μ] [NullSingletonClass μ]
    (X : Ω → PointConfig S) (hX : Measurable X) {A : Set S} (hAb : IsBounded A)
    (hAm : MeasurableSet A) (A_part : (k : ℕ) → Fin k → Set S)
    (hPartMeas : ∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (A_part k i))
    (hPartDisj : ∀ k ≥ 2, Pairwise (Disjoint on A_part k))
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRefine : ∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, A_part (k + 1) j ⊆ A_part k i)
    (hSize : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, μ.real (A_part k i) < ε)
    (lam₀ : S → PointConfig S → ℝ) (hLam₀Meas : Measurable (Function.uncurry lam₀))
    (hGNZ : IsPapangelouGNZ P μ X lam₀) {M₀ : ℝ}
    (hLam₀Nonneg : ∀ u ∈ A, ∀ x : PointConfig S, 0 ≤ lam₀ u x)
    (hLam₀Bdd : ∀ u ∈ A, ∀ x : PointConfig S, lam₀ u x ≤ M₀)
    (hSqInt : Integrable (fun ω ↦ (((X ω).pts ∩ A).ncard : ℝ) ^ 2) P) (Φ₁ : S → Θ → ℝ)
    (Φ₂ : S → PointConfig S → Θ → ℝ) (θ : Θ) (hΦ₁Meas : Measurable fun u ↦ Φ₁ u θ)
    (hΦ₂Meas : Measurable (Function.uncurry fun u (x : PointConfig S) ↦ Φ₂ u x θ))
    {C₁ C₂ α : ℝ} (hα : 0 ≤ α) (hΦ₁ : ∀ u ∈ A, |Φ₁ u θ| ≤ C₁)
    (hΦ₂ : ∀ u ∈ A, ∀ x : PointConfig S, x.pts ⊆ A → |Φ₂ u x θ| ≤ C₂)
    (ξ : (k : ℕ) → Fin k → S → PointConfig S → ℝ)
    (hξMeas : ∀ k ≥ 2, ∀ i : Fin k, Measurable (Function.uncurry (ξ k i)))
    (hξ_eq : ∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A,
      (fun ω ↦ ξ k i u ((X ω).window (A \ A_part k i))) =ᵐ[P] fun ω ↦ pplCompensator P
        (gibbsCondIntensity Φ₁ Φ₂ θ) (fun v ↦ (A_part k i).indicator (fun _ ↦ (1 : ℝ)) v)
        (fun ω' ↦ (X ω').window (A \ A_part k i)) (fun ω' ↦ (X ω').window (A_part k i)) u ω) :
    TendstoInMeasure P (fun k ω ↦ blockSumPredError μ
      (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)) ξ A_part X A k ω - innovationError μ
      (gibbsCondIntensity Φ₁ Φ₂ θ) (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)) A
      ((X ω).window A)) atTop 0 :=
  have hlm := measurable_gibbsCondIntensity Φ₁ Φ₂ θ hΦ₁Meas hΦ₂Meas
  tendstoInMeasure_blockSumPredError_of_isPapangelouGNZ P μ X hX hAb hAm A_part hPartMeas
    hPartDisj hPartUnion hRefine hSize lam₀ hLam₀Meas hGNZ hLam₀Nonneg hLam₀Bdd hSqInt
    (gibbsCondIntensity Φ₁ Φ₂ θ) (powerTestFun α (gibbsCondIntensity Φ₁ Φ₂ θ)) hlm
    (measurable_powerTestFun_gibbs _ _ _ α hlm)
    (M_lam := Real.exp (C₁ + C₂)) (M_h := Real.exp (α * (C₁ + C₂)))
    (fun _ hu _ hx ↦ (gibbsCondIntensity_bounds_of_bounded Φ₁ Φ₂ θ hΦ₁ hΦ₂ hu hx).2)
    (fun _ hu _ hx ↦ powerTestFun_gibbsCondIntensity_bounded_on Φ₁ Φ₂ θ hα hΦ₁ hΦ₂ hu hx)
    ξ hξMeas hξ_eq (fun k hk i _ hu ↦ gibbsCondIntensity_quot_integrable P X hX Φ₁ Φ₂ θ
      hΦ₁Meas hΦ₂Meas hAm (hPartMeas k hk i) (hPartUnion k hk ▸ subset_iUnion _ i) hΦ₂ hu)
    (fun _ _ _ _ _ _ h0 ↦ False.elim (gibbsCondIntensity_ne_zero Φ₁ Φ₂ θ _ _ h0))
end Papers.arxiv_2405_19523
