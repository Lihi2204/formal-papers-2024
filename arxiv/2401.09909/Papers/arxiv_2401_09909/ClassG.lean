module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Voutilainen, "One-to-one
   correspondences between discrete multivariate stationary, self-similar and stationary
   increment fields", arXiv:2401.09909 (v1), https://arxiv.org/abs/2401.09909v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2401_09909.Increments
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Class $\mathcal{G}_\Theta$, Self-Similar Limits, and Permutation Invariance

This module formalizes the stationary-increment field class $\mathcal{G}_\Theta$ and its
coordinate-hyperplane-vanishing subclass $\mathcal{G}_{\Theta, 0}$, $N$-fold iterated and permuted
convergence in probability of weighted unit-cube increment sums, $\Theta$-self-similarity of the
limiting field, and equivalence of joint and permuted iterated limits, proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2401_09909.weightedIncrementSum`:
  finite-box weighted increment sum $\sum_{j \in [-M, t]} e^{j \ast \Theta} \Delta_j G$.
* `Papers.arxiv_2401_09909.HasIteratedLimitInProb`,
  `Papers.arxiv_2401_09909.HasPermutedIteratedLimitInProb`:
  $N$-fold iterated and coordinate-permuted iterated convergence in probability.
* `Papers.arxiv_2401_09909.MemClassG`, `Papers.arxiv_2401_09909.weightedIncrementLimit`,
  `Papers.arxiv_2401_09909.VanishesOnCoordHyperplanes`,
  `Papers.arxiv_2401_09909.VanishesOnCoordHyperplanesAE`,
  `Papers.arxiv_2401_09909.MemClassGZero`:
  the class $\mathcal{G}_\Theta$, the infinite-series limit
  $\sum_{j=-\infty}^t e^{j \ast \Theta} \Delta_j G$, and the subclass $\mathcal{G}_{\Theta, 0}$.
* `Papers.arxiv_2401_09909.MemClassG.unitCubeIncrement_weightedIncrementLimit_ae_eq`,
  `Papers.arxiv_2401_09909.MemClassG.isThetaSelfSimilar_weightedIncrementLimit`:
  unit-cube increment recovery $\Delta_t Y = e^{t \ast \Theta} \Delta_t G$ and
  $\Theta$-self-similarity of $Y_{e^t} = \sum_{j=-\infty}^t e^{j \ast \Theta} \Delta_j G$.
* `Papers.arxiv_2401_09909.IsThetaSelfSimilar.tendstoInMeasure_weightedIncrementSum`,
  `Papers.arxiv_2401_09909.IsThetaSelfSimilar.hasPermutedIteratedLimitInProb_weightedSum`,
  `Papers.arxiv_2401_09909.IsThetaSelfSimilar.memClassG_of_unitCubeIncrement_ae_eq`,
  `Papers.arxiv_2401_09909.MemClassG.tendstoInMeasure_weightedIncrementSum`,
  `Papers.arxiv_2401_09909.MemClassG.hasPermutedIteratedLimitInProb_weightedIncrementLimit`,
  `Papers.arxiv_2401_09909.memClassG_of_hasPermutedIteratedLimitInProb`:
  joint and permuted iterated convergence in probability of weighted increment sums from
  $\Theta$-self-similarity and permutation invariance of $\mathcal{G}_\Theta$.

## Source correspondence

* Subsection 2.2 (`\label{sec:results}`, lines 272–349): Definition `\label{defi:class}`
  (`weightedIncrementSum`, `HasIteratedLimitInProb`, `MemClassG`, `weightedIncrementLimit`,
  `MemClassGZero`), Remark `\label{rem:permutations}` (`HasPermutedIteratedLimitInProb`,
  `memClassG_of_hasPermutedIteratedLimitInProb`), Lemma `\label{lemma:selfsimilar}`
  (`MemClassG.unitCubeIncrement_weightedIncrementLimit_ae_eq`,
  `MemClassG.isThetaSelfSimilar_weightedIncrementLimit`), Lemma `\label{lemma:stationaryincrements}`
  (`IsThetaSelfSimilar.tendstoInMeasure_weightedIncrementSum`,
  `IsThetaSelfSimilar.hasPermutedIteratedLimitInProb_weightedSum`,
  `IsThetaSelfSimilar.memClassG_of_unitCubeIncrement_ae_eq`), and Corollary
  `\label{kor:permutations}` (`MemClassG.tendstoInMeasure_weightedIncrementSum`,
  `MemClassG.hasPermutedIteratedLimitInProb_weightedIncrementLimit`).
* Section 3 (`\label{sec:proofs}`, lines 626–708): proofs of Lemmas `\label{lemma:selfsimilar}`
  and `\label{lemma:stationaryincrements}`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Matrix Matrix.Norms.L2Operator ENNReal Topology

namespace Papers.arxiv_2401_09909

/-! ### Convergence-in-measure algebraic helpers -/

private theorem tendstoInMeasure_const {Ω ι E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    (P : Measure Ω) (l : Filter ι) (g : Ω → E) :
    TendstoInMeasure P (fun _ ↦ g) l g := by
  intro ε hε
  have hemp : {ω : Ω | ε ≤ edist (g ω) (g ω)} = ∅ := by
    ext ω
    simp [edist_self, hε.not_ge]
  simpa only [hemp, measure_empty] using tendsto_const_nhds

private theorem tendstoInMeasure_add {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {l : Filter ι}
    {f f' : ι → Ω → E} {g g' : Ω → E}
    (hf : TendstoInMeasure P f l g) (hf' : TendstoInMeasure P f' l g') :
    TendstoInMeasure P (fun i ω ↦ f i ω + f' i ω) l (fun ω ↦ g ω + g' ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hf' ⊢
  intro ε hε
  have h0 : Tendsto
      (fun i ↦ P {ω | ε / 2 ≤ ‖f i ω - g ω‖} + P {ω | ε / 2 ≤ ‖f' i ω - g' ω‖}) l (𝓝 0) := by
    simpa using (hf (ε / 2) (half_pos hε)).add (hf' (ε / 2) (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ zero_le) fun i ↦ ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hlt
  have htri : ‖(f i ω + f' i ω) - (g ω + g' ω)‖ ≤ ‖f i ω - g ω‖ + ‖f' i ω - g' ω‖ := by
    rw [add_sub_add_comm]
    exact norm_add_le _ _
  linarith [hlt.1, hlt.2]

private theorem tendstoInMeasure_zsmul {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (c : ℤ) (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ c • f i ω) l (fun ω ↦ c • g ω) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hK : 0 < (‖c‖ : ℝ) + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hf (ε / (‖c‖ + 1)) (div_pos hε hK)) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [div_le_iff₀ hK]
  calc ε ≤ ‖c • f i ω - c • g ω‖ := hω
    _ = ‖c • (f i ω - g ω)‖ := by rw [← smul_sub]
    _ ≤ ‖c‖ * ‖f i ω - g ω‖ := norm_zsmul_le _ _
    _ ≤ ‖f i ω - g ω‖ * (‖c‖ + 1) := by nlinarith [norm_nonneg (f i ω - g ω), norm_nonneg c]

private theorem tendstoInMeasure_neg {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ -f i ω) l (fun ω ↦ -g ω) := by
  simpa only [neg_one_smul] using tendstoInMeasure_zsmul (-1) hf

private theorem tendstoInMeasure_sub {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {l : Filter ι}
    {f f' : ι → Ω → E} {g g' : Ω → E}
    (hf : TendstoInMeasure P f l g) (hf' : TendstoInMeasure P f' l g') :
    TendstoInMeasure P (fun i ω ↦ f i ω - f' i ω) l (fun ω ↦ g ω - g' ω) := by
  simpa [sub_eq_add_neg] using tendstoInMeasure_add hf (tendstoInMeasure_neg hf')

private theorem tendstoInMeasure_clm_comp {Ω ι E F : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (T : E →L[ℝ] F) (hf : TendstoInMeasure P f l g) :
    TendstoInMeasure P (fun i ω ↦ T (f i ω)) l (fun ω ↦ T (g ω)) := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hK : 0 < ‖T‖ + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hf (ε / (‖T‖ + 1)) (div_pos hε hK)) (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [div_le_iff₀ hK]
  calc ε ≤ ‖T (f i ω) - T (g ω)‖ := hω
    _ = ‖T (f i ω - g ω)‖ := by rw [← map_sub]
    _ ≤ ‖T‖ * ‖f i ω - g ω‖ := T.le_opNorm _
    _ ≤ ‖f i ω - g ω‖ * (‖T‖ + 1) := by nlinarith [norm_nonneg (f i ω - g ω), norm_nonneg T]

private theorem tendstoInMeasure_finset_sum {Ω ι α E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {l : Filter ι}
    (s : Finset α) {f : α → ι → Ω → E} {g : α → Ω → E}
    (hf : ∀ a ∈ s, TendstoInMeasure P (f a) l (g a)) :
    TendstoInMeasure P (fun i ω ↦ ∑ a ∈ s, f a i ω) l (fun ω ↦ ∑ a ∈ s, g a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using tendstoInMeasure_const P l (fun _ : Ω ↦ (0 : E))
  | @insert a s ha ih =>
    have hsum := tendstoInMeasure_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha] using hsum

private theorem tendsto_ennreal_finset_sum_zero {ι α : Type*} {l : Filter ι}
    (s : Finset α) {u : α → ι → ℝ≥0∞} (hu : ∀ a ∈ s, Tendsto (u a) l (𝓝 0)) :
    Tendsto (fun i ↦ ∑ a ∈ s, u a i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | @insert a s ha ih =>
    have hsum := (hu a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hu b (Finset.mem_insert_of_mem hb))
    simpa [Finset.sum_insert ha] using hsum

private theorem tendstoInMeasure_pi_iff {Ω ι E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {k : ℕ} {P : Measure Ω} {l : Filter ι}
    {F : Fin k → ι → Ω → E} {L : Fin k → Ω → E} :
    TendstoInMeasure P (fun i ω r ↦ F r i ω) l (fun ω r ↦ L r ω) ↔
      ∀ r : Fin k, TendstoInMeasure P (F r) l (L r) := by
  simp_rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h r ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) fun i ↦ measure_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (norm_le_pi_norm (fun q ↦ F q i ω - L q ω) r)
  · intro h ε hε
    have h0 : Tendsto (fun i ↦ ∑ r : Fin k, P {ω | ε / 2 ≤ ‖F r i ω - L r ω‖}) l (𝓝 0) :=
      tendsto_ennreal_finset_sum_zero Finset.univ fun r _ ↦ h r (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ zero_le) fun i ↦ ?_
    refine (measure_mono ?_).trans (measure_iUnion_fintype_le P _)
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hlt
    have hle : ‖fun r : Fin k ↦ F r i ω - L r ω‖ ≤ ε / 2 :=
      (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun r ↦ (hlt r).le
    have heq : (fun r ↦ F r i ω) - (fun r ↦ L r ω) = fun r ↦ F r i ω - L r ω := rfl
    rw [heq] at hω
    linarith

private theorem tendstoInMeasure_int_shift {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {f : ℤ → Ω → E} {g : Ω → E} (a : ℤ) :
    TendstoInMeasure P (fun m : ℤ ↦ f (m + a)) atTop g ↔ TendstoInMeasure P f atTop g := by
  have hshift (b : ℤ) : Tendsto (fun m : ℤ ↦ m + b) atTop atTop :=
    tendsto_atTop.mpr fun M₀ ↦ eventually_atTop.mpr ⟨M₀ - b, fun m hm ↦ by omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp (hshift a)⟩
  have hcomp := h.comp (hshift (-a))
  simpa [Function.comp_def, sub_add_cancel] using hcomp

/-! ### Finite-box weighted increment sums and iterated convergence in probability -/

/-- Finite-box weighted unit-cube increment sum
$\sum_{j \in [-M, t]} e^{j \ast \Theta} \Delta_j G(\omega)$ on $\mathbb{Z}^N$. -/
noncomputable def weightedIncrementSum {N n : ℕ} {Ω : Type*}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (M t : Fin N → ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  ∑ j ∈ Finset.Icc (-M) t,
    (NormedSpace.exp (intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement G j ω)

theorem weightedIncrementSum_def {N n : ℕ} {Ω : Type*}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (M t : Fin N → ℤ) (ω : Ω) :
    weightedIncrementSum Θ G M t ω =
      ∑ j ∈ Finset.Icc (-M) t,
        (NormedSpace.exp (intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement G j ω) := by
  rfl

@[simp]
theorem weightedIncrementSum_apply {N n : ℕ} {Ω : Type*}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (M t : Fin N → ℤ) (ω : Ω) :
    weightedIncrementSum Θ G M t ω =
      ∑ j ∈ Finset.Icc (-M) t,
        (NormedSpace.exp (intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement G j ω) := by
  rfl

theorem weightedIncrementSum_congr_unitCubeIncrement {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {G G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (h : ∀ j, unitCubeIncrement G j =ᵐ[P] unitCubeIncrement G' j) (M t : Fin N → ℤ) :
    weightedIncrementSum Θ G M t =ᵐ[P] weightedIncrementSum Θ G' M t := by
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]

theorem aemeasurable_weightedIncrementSum {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hG : ∀ j, AEMeasurable (unitCubeIncrement G j) P) (M t : Fin N → ℤ) :
    AEMeasurable (weightedIncrementSum Θ G M t) P := by
  have hsum : AEMeasurable (∑ j ∈ Finset.Icc (-M) t, fun ω ↦
      (NormedSpace.exp (intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement G j ω)) P :=
    Finset.aemeasurable_sum (Finset.Icc (-M) t) fun j _ ↦
      (toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp (intTupleMatrixOp j Θ))).continuous.measurable.comp_aemeasurable (hG j)
  have heq : (∑ j ∈ Finset.Icc (-M) t, fun ω ↦
      (NormedSpace.exp (intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement G j ω)) =
      weightedIncrementSum Θ G M t := by
    funext ω; rw [Finset.sum_apply, weightedIncrementSum_def]
  rwa [heq] at hsum

/-- $N$-fold iterated convergence in probability
$\lim_{M_1 \to \infty} \cdots \lim_{M_N \to \infty} F(M) = L$ with respect to $P$, defined by
recursion on $N$ so that `M 0` is the outermost limit and `M (N - 1)` is the innermost limit. -/
def HasIteratedLimitInProb {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E] :
    {N : ℕ} → Measure Ω → ((Fin N → ℤ) → Ω → E) → (Ω → E) → Prop
  | 0, P, F, L => F ![] =ᵐ[P] L
  | _ + 1, P, F, L =>
      ∃ L₁ : ℤ → Ω → E,
        (∀ m : ℤ, HasIteratedLimitInProb P (fun tail ↦ F (Fin.cons m tail)) (L₁ m)) ∧
        TendstoInMeasure P L₁ atTop L

@[simp, grind =]
theorem hasIteratedLimitInProb_zero_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {P : Measure Ω} {F : (Fin 0 → ℤ) → Ω → E} {L : Ω → E} :
    HasIteratedLimitInProb P F L ↔ F ![] =ᵐ[P] L := Iff.rfl

@[simp, grind =]
theorem hasIteratedLimitInProb_succ_iff {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {F : (Fin (N + 1) → ℤ) → Ω → E} {L : Ω → E} :
    HasIteratedLimitInProb P F L ↔
      ∃ L₁ : ℤ → Ω → E,
        (∀ m : ℤ, HasIteratedLimitInProb P (fun tail ↦ F (Fin.cons m tail)) (L₁ m)) ∧
        TendstoInMeasure P L₁ atTop L := Iff.rfl

/-- In dimension $N = 1$, `HasIteratedLimitInProb` reduces to `TendstoInMeasure` along `atTop`. -/
theorem hasIteratedLimitInProb_one_iff {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E]
    {P : Measure Ω} {F : (Fin 1 → ℤ) → Ω → E} {L : Ω → E} :
    HasIteratedLimitInProb P F L ↔ TendstoInMeasure P (fun m : ℤ ↦ F (fun _ ↦ m)) atTop L := by
  rw [hasIteratedLimitInProb_succ_iff]
  have hcons (m : ℤ) : (Fin.cons m ![] : Fin 1 → ℤ) = fun _ ↦ m := by
    funext i; fin_cases i; rfl
  constructor
  · rintro ⟨L₁, hL₁, hlim⟩
    refine hlim.congr_left fun m ↦ ?_
    simpa [hcons m] using (hL₁ m).symm
  · intro hlim
    refine ⟨fun m ↦ F (fun _ ↦ m), fun m ↦ ?_, hlim⟩
    simp [hcons m]

/-- Iterated convergence in probability of $F(M)$ along the coordinate permutation $\sigma \in S_N$:
the $r$-th outermost limit sends $M_{\sigma(r)} \to \infty$. -/
def HasPermutedIteratedLimitInProb {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] (P : Measure Ω) (σ : Equiv.Perm (Fin N))
    (F : (Fin N → ℤ) → Ω → E) (L : Ω → E) : Prop :=
  HasIteratedLimitInProb P (fun M ↦ F (M ∘ σ.symm)) L

theorem hasPermutedIteratedLimitInProb_def {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] (P : Measure Ω) (σ : Equiv.Perm (Fin N))
    (F : (Fin N → ℤ) → Ω → E) (L : Ω → E) :
    HasPermutedIteratedLimitInProb P σ F L =
      HasIteratedLimitInProb P (fun M ↦ F (M ∘ σ.symm)) L := by rfl

@[simp, grind =]
theorem hasPermutedIteratedLimitInProb_iff {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {σ : Equiv.Perm (Fin N)}
    {F : (Fin N → ℤ) → Ω → E} {L : Ω → E} :
    HasPermutedIteratedLimitInProb P σ F L ↔
      HasIteratedLimitInProb P (fun M ↦ F (M ∘ σ.symm)) L := Iff.rfl

theorem hasPermutedIteratedLimitInProb_refl {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E} :
    HasPermutedIteratedLimitInProb P (Equiv.refl (Fin N)) F L ↔
      HasIteratedLimitInProb P F L := Iff.rfl

theorem HasIteratedLimitInProb.const {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] (P : Measure Ω) (C : Ω → E) :
    HasIteratedLimitInProb (N := N) P (fun _ ↦ C) C := by
  induction N with
  | zero => exact EventuallyEq.rfl
  | succ d ih => exact ⟨fun _ ↦ C, fun _ ↦ ih, tendstoInMeasure_const P atTop C⟩

theorem HasIteratedLimitInProb.congr {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {F F' : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (hF : ∀ M, F M =ᵐ[P] F' M) (hL : L =ᵐ[P] L') (h : HasIteratedLimitInProb P F L) :
    HasIteratedLimitInProb P F' L' := by
  induction N generalizing L L' with
  | zero => exact (hF ![]).symm.trans (h.trans hL)
  | succ d ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    exact ⟨L₁, fun m ↦ ih (fun tail ↦ hF (Fin.cons m tail)) EventuallyEq.rfl (hstep m),
      hlim.congr_right hL⟩

theorem HasIteratedLimitInProb.congr_left {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {F F' : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (hF : ∀ M, F M =ᵐ[P] F' M) (h : HasIteratedLimitInProb P F L) :
    HasIteratedLimitInProb P F' L :=
  h.congr hF EventuallyEq.rfl

theorem HasIteratedLimitInProb.congr_right {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (hL : L =ᵐ[P] L') (h : HasIteratedLimitInProb P F L) :
    HasIteratedLimitInProb P F L' :=
  h.congr (fun _ ↦ EventuallyEq.rfl) hL

theorem HasIteratedLimitInProb.unique_of_eventually_eq {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [EMetricSpace E] {P : Measure Ω}
    {F F' : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (h : HasIteratedLimitInProb P F L) (h' : HasIteratedLimitInProb P F' L')
    (hev : ∃ M₀ : Fin N → ℤ, ∀ M, M₀ ≤ M → F M =ᵐ[P] F' M) :
    L =ᵐ[P] L' := by
  induction N generalizing L L' with
  | zero =>
    obtain ⟨M₀, hM₀⟩ := hev
    exact h.symm.trans ((hM₀ ![] fun i ↦ i.elim0).trans h')
  | succ d ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    rcases h' with ⟨L₁', hstep', hlim'⟩
    obtain ⟨M₀, hM₀⟩ := hev
    have hL₁_eq : ∀ᶠ m : ℤ in atTop, L₁ m =ᵐ[P] L₁' m := by
      filter_upwards [eventually_ge_atTop (M₀ 0)] with m hm
      refine ih (hstep m) (hstep' m) ⟨Fin.tail M₀, fun tail htail ↦ hM₀ (Fin.cons m tail) ?_⟩
      intro i
      refine Fin.cases hm (fun j ↦ htail j) i
    exact tendstoInMeasure_ae_unique (hlim.congr' hL₁_eq EventuallyEq.rfl) hlim'

/-- The $N$-fold iterated limit in probability is almost-everywhere unique. -/
theorem HasIteratedLimitInProb.unique {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [EMetricSpace E]
    {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (h : HasIteratedLimitInProb P F L) (h' : HasIteratedLimitInProb P F L') :
    L =ᵐ[P] L' :=
  h.unique_of_eventually_eq h' ⟨0, fun _ _ ↦ EventuallyEq.rfl⟩

theorem HasIteratedLimitInProb.ae_eq_of_eventually_const {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [EMetricSpace E] {P : Measure Ω}
    {F : (Fin N → ℤ) → Ω → E} {L C : Ω → E}
    (h : HasIteratedLimitInProb P F L)
    (hev : ∃ M₀ : Fin N → ℤ, ∀ M, M₀ ≤ M → F M =ᵐ[P] C) :
    L =ᵐ[P] C :=
  h.unique_of_eventually_eq (HasIteratedLimitInProb.const P C) hev

theorem HasIteratedLimitInProb.aemeasurable {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (hF : ∀ M, AEMeasurable (F M) P) (h : HasIteratedLimitInProb P F L) :
    AEMeasurable L P := by
  induction N generalizing L with
  | zero => exact (hF ![]).congr h
  | succ d ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    exact hlim.aemeasurable fun m ↦ ih (fun tail ↦ hF (Fin.cons m tail)) (hstep m)

theorem HasIteratedLimitInProb.add {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω}
    {F F' : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (h : HasIteratedLimitInProb P F L) (h' : HasIteratedLimitInProb P F' L') :
    HasIteratedLimitInProb P (fun M ω ↦ F M ω + F' M ω) (fun ω ↦ L ω + L' ω) := by
  induction N generalizing L L' with
  | zero => exact EventuallyEq.add h h'
  | succ d ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    rcases h' with ⟨L₁', hstep', hlim'⟩
    exact ⟨fun m ω ↦ L₁ m ω + L₁' m ω,
      fun m ↦ ih (F := fun tail ↦ F (Fin.cons m tail)) (F' := fun tail ↦ F' (Fin.cons m tail))
        (hstep m) (hstep' m),
      tendstoInMeasure_add hlim hlim'⟩

theorem HasIteratedLimitInProb.neg {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (h : HasIteratedLimitInProb P F L) :
    HasIteratedLimitInProb P (fun M ω ↦ -F M ω) (fun ω ↦ -L ω) := by
  induction N generalizing L with
  | zero => exact EventuallyEq.neg h
  | succ d ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    exact ⟨fun m ω ↦ -L₁ m ω,
      fun m ↦ ih (F := fun tail ↦ F (Fin.cons m tail)) (hstep m),
      tendstoInMeasure_neg hlim⟩

theorem HasIteratedLimitInProb.sub {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω}
    {F F' : (Fin N → ℤ) → Ω → E} {L L' : Ω → E}
    (h : HasIteratedLimitInProb P F L) (h' : HasIteratedLimitInProb P F' L') :
    HasIteratedLimitInProb P (fun M ω ↦ F M ω - F' M ω) (fun ω ↦ L ω - L' ω) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem HasIteratedLimitInProb.zsmul {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (c : ℤ) (h : HasIteratedLimitInProb P F L) :
    HasIteratedLimitInProb P (fun M ω ↦ c • F M ω) (fun ω ↦ c • L ω) := by
  induction N generalizing L with
  | zero =>
    filter_upwards [h] with ω hω
    exact congrArg (c • ·) hω
  | succ d ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    exact ⟨fun m ω ↦ c • L₁ m ω,
      fun m ↦ ih (F := fun tail ↦ F (Fin.cons m tail)) (hstep m),
      tendstoInMeasure_zsmul c hlim⟩

theorem HasIteratedLimitInProb.finset_sum {N : ℕ} {Ω α E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω} (s : Finset α)
    {F : α → (Fin N → ℤ) → Ω → E} {L : α → Ω → E}
    (h : ∀ a ∈ s, HasIteratedLimitInProb P (F a) (L a)) :
    HasIteratedLimitInProb P (fun M ω ↦ ∑ a ∈ s, F a M ω) (fun ω ↦ ∑ a ∈ s, L a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using HasIteratedLimitInProb.const P (fun _ : Ω ↦ (0 : E))
  | @insert a s ha ih =>
    have hsum := (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha] using hsum

theorem HasIteratedLimitInProb.clm_comp {N : ℕ} {Ω E E' : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup E'] [NormedSpace ℝ E']
    {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (T : E →L[ℝ] E') (h : HasIteratedLimitInProb P F L) :
    HasIteratedLimitInProb P (fun M ω ↦ T (F M ω)) (fun ω ↦ T (L ω)) := by
  induction N generalizing L with
  | zero =>
    filter_upwards [h] with ω hω
    exact congrArg T hω
  | succ d ih =>
    rcases h with ⟨L₁, hstep, hlim⟩
    exact ⟨fun m ω ↦ T (L₁ m ω),
      fun m ↦ ih (F := fun tail ↦ F (Fin.cons m tail)) (hstep m),
      tendstoInMeasure_clm_comp T hlim⟩

/-- Translation invariance of $N$-fold iterated limits in probability: shifting $M \mapsto M + s$
does not alter existence or the value of the iterated limit. -/
theorem HasIteratedLimitInProb.shift {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoEMetricSpace E] {P : Measure Ω} {F : (Fin N → ℤ) → Ω → E} {L : Ω → E}
    (s : Fin N → ℤ) :
    HasIteratedLimitInProb P (fun M ↦ F (M + s)) L ↔ HasIteratedLimitInProb P F L := by
  induction N generalizing L with
  | zero =>
    have heq : (fun M : Fin 0 → ℤ ↦ F (M + s)) = F := by
      funext M; congr 1; exact Subsingleton.elim _ _
    rw [heq]
  | succ d ih =>
    rw [hasIteratedLimitInProb_succ_iff, hasIteratedLimitInProb_succ_iff]
    have hcons (m : ℤ) (tail : Fin d → ℤ) :
        Fin.cons m tail + s = Fin.cons (m + s 0) (tail + Fin.tail s) := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp [Fin.tail]
    constructor
    · rintro ⟨L₁, hstep, hlim⟩
      refine ⟨fun m ↦ L₁ (m - s 0), fun m ↦ ?_, ?_⟩
      · have hm := hstep (m - s 0)
        simp_rw [hcons (m - s 0), sub_add_cancel] at hm
        exact (ih (F := fun tail ↦ F (Fin.cons m tail)) (Fin.tail s)).mp hm
      · exact (tendstoInMeasure_int_shift (-s 0)).mpr hlim
    · rintro ⟨L₁, hstep, hlim⟩
      refine ⟨fun m ↦ L₁ (m + s 0), fun m ↦ ?_, (tendstoInMeasure_int_shift (s 0)).mpr hlim⟩
      simp_rw [hcons m]
      exact (ih (F := fun tail ↦ F (Fin.cons (m + s 0) tail)) (Fin.tail s)).mpr
        (hstep (m + s 0))

/-- Coordinatewise characterization of $N$-fold iterated convergence in probability in finite
product spaces `Fin k → E`. -/
theorem HasIteratedLimitInProb.pi_iff {N k : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {P : Measure Ω}
    {F : Fin k → (Fin N → ℤ) → Ω → E} {L : Fin k → Ω → E} :
    HasIteratedLimitInProb P (fun M ω r ↦ F r M ω) (fun ω r ↦ L r ω) ↔
      ∀ r : Fin k, HasIteratedLimitInProb P (F r) (L r) := by
  induction N generalizing L with
  | zero =>
    simp only [hasIteratedLimitInProb_zero_iff]
    constructor
    · intro h r
      filter_upwards [h] with ω hω
      exact congrFun hω r
    · intro h
      filter_upwards [ae_all_iff.mpr h] with ω hω
      exact funext hω
  | succ d ih =>
    rw [hasIteratedLimitInProb_succ_iff]
    constructor
    · rintro ⟨L₁, hstep, hlim⟩ r
      have hcoord : ∀ m : ℤ,
          HasIteratedLimitInProb P (fun tail ↦ F r (Fin.cons m tail)) (fun ω ↦ L₁ m ω r) :=
        fun m ↦ (ih (F := fun q tail ↦ F q (Fin.cons m tail))
          (L := fun q ω ↦ L₁ m ω q)).mp (hstep m) r
      exact ⟨fun m ω ↦ L₁ m ω r, hcoord, tendstoInMeasure_pi_iff.mp hlim r⟩
    · intro h
      choose L₁ hstep hlim using fun r ↦ hasIteratedLimitInProb_succ_iff.mp (h r)
      refine ⟨fun m ω r ↦ L₁ r m ω, fun m ↦ ?_, tendstoInMeasure_pi_iff.mpr hlim⟩
      exact (ih (F := fun r tail ↦ F r (Fin.cons m tail))
        (L := fun r ω ↦ L₁ r m ω)).mpr fun r ↦ hstep r m

/-- Preservation of `IdentDistrib` under $N$-fold iterated limits in probability. -/
theorem HasIteratedLimitInProb.identDistrib_of_forall {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F₁ F₂ : (Fin N → ℤ) → Ω → E} {L₁ L₂ : Ω → E}
    (hid : ∀ M : Fin N → ℤ, IdentDistrib (F₁ M) (F₂ M) P P)
    (h₁ : HasIteratedLimitInProb P F₁ L₁) (h₂ : HasIteratedLimitInProb P F₂ L₂) :
    IdentDistrib L₁ L₂ P P := by
  induction N generalizing L₁ L₂ with
  | zero =>
    have h0 := hid ![]
    exact (IdentDistrib.of_ae_eq h0.aemeasurable_fst h₁).symm.trans
      (h0.trans (IdentDistrib.of_ae_eq h0.aemeasurable_snd h₂))
  | succ d ih =>
    rcases h₁ with ⟨G₁, hstep₁, hlim₁⟩
    rcases h₂ with ⟨G₂, hstep₂, hlim₂⟩
    have hid_G : ∀ m : ℤ, IdentDistrib (G₁ m) (G₂ m) P P := fun m ↦
      ih (fun tail ↦ hid (Fin.cons m tail)) (hstep₁ m) (hstep₂ m)
    have hd₁ : TendstoInDistribution G₁ atTop L₁ (fun _ ↦ P) P :=
      hlim₁.tendstoInDistribution fun m ↦ (hid_G m).aemeasurable_fst
    have hd₂ : TendstoInDistribution G₂ atTop L₂ (fun _ ↦ P) P :=
      hlim₂.tendstoInDistribution fun m ↦ (hid_G m).aemeasurable_snd
    have hseq : (fun m : ℤ ↦ (⟨P.map (G₁ m), inferInstance⟩ : ProbabilityMeasure E)) =
        fun m : ℤ ↦ ⟨P.map (G₂ m), inferInstance⟩ :=
      funext fun m ↦ Subtype.ext (hid_G m).map_eq
    have ht₁ := hd₁.tendsto
    rw [hseq] at ht₁
    have hd₁' : TendstoInDistribution G₂ atTop L₁ (fun _ ↦ P) P :=
      ⟨fun m ↦ (hid_G m).aemeasurable_snd, hd₁.aemeasurable_limit, ht₁⟩
    exact ⟨hd₁.aemeasurable_limit, hd₂.aemeasurable_limit,
      tendstoInDistribution_unique G₂ hd₁' hd₂⟩

/-! ### Class $\mathcal{G}_\Theta$ and coordinate-hyperplane subclass $\mathcal{G}_{\Theta, 0}$ -/

/-- Membership in the class $\mathcal{G}_\Theta$: $\Theta \in (S_+^n)^N_c$, $G$ is a stationary
increment field under $P$, and the $N$-fold iterated weighted increment limit exists in
probability for every $t \in \mathbb{Z}^N$. -/
def MemClassG {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsCommPosDefTuple Θ ∧ HasStationaryIncrements G P ∧
    ∀ t : Fin N → ℤ, ∃ L : Ω → EuclideanSpace ℝ (Fin n),
      HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L

theorem memClassG_def {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    MemClassG P Θ G =
      (IsCommPosDefTuple Θ ∧ HasStationaryIncrements G P ∧
        ∀ t : Fin N → ℤ, ∃ L : Ω → EuclideanSpace ℝ (Fin n),
          HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L) := by rfl

@[simp, grind =]
theorem memClassG_iff {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} :
    MemClassG P Θ G ↔
      IsCommPosDefTuple Θ ∧ HasStationaryIncrements G P ∧
        ∀ t : Fin N → ℤ, ∃ L : Ω → EuclideanSpace ℝ (Fin n),
          HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L := Iff.rfl

theorem MemClassG.isCommPosDefTuple {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassG P Θ G) :
    IsCommPosDefTuple Θ := h.1

theorem MemClassG.hasStationaryIncrements {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassG P Θ G) :
    HasStationaryIncrements G P := h.2.1

theorem MemClassG.exists_hasIteratedLimitInProb {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassG P Θ G) (t : Fin N → ℤ) :
    ∃ L : Ω → EuclideanSpace ℝ (Fin n),
      HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L := h.2.2 t

theorem MemClassG.congr_increment {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hinc : ∀ t, unitCubeIncrement G t =ᵐ[P] unitCubeIncrement G' t)
    (h : MemClassG P Θ G) : MemClassG P Θ G' := by
  refine ⟨h.1, h.2.1.congr_unitCubeIncrement hinc, fun t ↦ ?_⟩
  obtain ⟨L, hL⟩ := h.2.2 t
  exact ⟨L, hL.congr_left fun M ↦ weightedIncrementSum_congr_unitCubeIncrement Θ hinc M t⟩

theorem MemClassG.congr {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hGG' : ∀ t, G t =ᵐ[P] G' t) (h : MemClassG P Θ G) : MemClassG P Θ G' :=
  h.congr_increment fun t ↦ unitCubeIncrement_ae_eq hGG' t

/-- The infinite-series weighted increment limit
$\sum_{j=-\infty}^t e^{j \ast \Theta} \Delta_j G$, defined as the $N$-fold iterated limit in
probability of `weightedIncrementSum Θ G M t` when it exists (and $0$ otherwise). -/
noncomputable def weightedIncrementLimit {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    (t : Fin N → ℤ) : Ω → EuclideanSpace ℝ (Fin n) :=
  let _ := Classical.propDecidable
  if h : ∃ L : Ω → EuclideanSpace ℝ (Fin n),
      HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L then
    h.choose
  else
    0

theorem weightedIncrementLimit_def {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (t : Fin N → ℤ) :
    weightedIncrementLimit P Θ G t =
      let _ := Classical.propDecidable
      if h : ∃ L : Ω → EuclideanSpace ℝ (Fin n),
          HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L then
        h.choose
      else 0 := by rfl

theorem weightedIncrementLimit_spec {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {t : Fin N → ℤ}
    (h : ∃ L : Ω → EuclideanSpace ℝ (Fin n),
      HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L) :
    HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t)
      (weightedIncrementLimit P Θ G t) := by
  classical
  rw [weightedIncrementLimit_def]
  split_ifs
  exact h.choose_spec

theorem MemClassG.hasIteratedLimitInProb_weightedIncrementLimit {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassG P Θ G) (t : Fin N → ℤ) :
    HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t)
      (weightedIncrementLimit P Θ G t) :=
  weightedIncrementLimit_spec (h.exists_hasIteratedLimitInProb t)

theorem MemClassG.weightedIncrementLimit_ae_eq_of_hasIteratedLimitInProb {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} {t : Fin N → ℤ}
    {L : Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassG P Θ G)
    (hL : HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) L) :
    weightedIncrementLimit P Θ G t =ᵐ[P] L :=
  (h.hasIteratedLimitInProb_weightedIncrementLimit t).unique hL

theorem MemClassG.aemeasurable_weightedIncrementLimit {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassG P Θ G) (t : Fin N → ℤ) :
    AEMeasurable (weightedIncrementLimit P Θ G t) P :=
  (h.hasIteratedLimitInProb_weightedIncrementLimit t).aemeasurable fun M ↦
    aemeasurable_weightedIncrementSum Θ h.hasStationaryIncrements.aemeasurable_unitCubeIncrement M t

theorem MemClassG.weightedIncrementLimit_congr_increment {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hinc : ∀ t, unitCubeIncrement G t =ᵐ[P] unitCubeIncrement G' t)
    (h : MemClassG P Θ G) (t : Fin N → ℤ) :
    weightedIncrementLimit P Θ G t =ᵐ[P] weightedIncrementLimit P Θ G' t := by
  have h' : MemClassG P Θ G' := h.congr_increment hinc
  have hlim : HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G' M t)
      (weightedIncrementLimit P Θ G t) :=
    (h.hasIteratedLimitInProb_weightedIncrementLimit t).congr_left fun M ↦
      weightedIncrementSum_congr_unitCubeIncrement Θ hinc M t
  exact (h'.weightedIncrementLimit_ae_eq_of_hasIteratedLimitInProb hlim).symm

/-- Pointwise vanishing on the coordinate hyperplanes
$\{t \in \mathbb{Z}^N : \exists l, t_l = 0\}$. -/
def VanishesOnCoordHyperplanes {N : ℕ} {Ω E : Type*} [Zero E]
    (G : (Fin N → ℤ) → Ω → E) : Prop :=
  ∀ t : Fin N → ℤ, (∃ l : Fin N, t l = 0) → ∀ ω : Ω, G t ω = 0

theorem vanishesOnCoordHyperplanes_def {N : ℕ} {Ω E : Type*} [Zero E]
    (G : (Fin N → ℤ) → Ω → E) :
    VanishesOnCoordHyperplanes G =
      ∀ t : Fin N → ℤ, (∃ l : Fin N, t l = 0) → ∀ ω : Ω, G t ω = 0 := by rfl

@[simp, grind =]
theorem vanishesOnCoordHyperplanes_iff {N : ℕ} {Ω E : Type*} [Zero E]
    {G : (Fin N → ℤ) → Ω → E} :
    VanishesOnCoordHyperplanes G ↔
      ∀ t : Fin N → ℤ, (∃ l : Fin N, t l = 0) → ∀ ω : Ω, G t ω = 0 := Iff.rfl

/-- Almost-everywhere vanishing on the coordinate hyperplanes:
$G_t = 0$ $P$-almost everywhere whenever $t_l = 0$ for some $l \in \{1, \dots, N\}$. -/
def VanishesOnCoordHyperplanesAE {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Zero E]
    (P : Measure Ω) (G : (Fin N → ℤ) → Ω → E) : Prop :=
  ∀ t : Fin N → ℤ, (∃ l : Fin N, t l = 0) → G t =ᵐ[P] 0

theorem vanishesOnCoordHyperplanesAE_def {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Zero E]
    (P : Measure Ω) (G : (Fin N → ℤ) → Ω → E) :
    VanishesOnCoordHyperplanesAE P G =
      ∀ t : Fin N → ℤ, (∃ l : Fin N, t l = 0) → G t =ᵐ[P] 0 := by rfl

@[simp, grind =]
theorem vanishesOnCoordHyperplanesAE_iff {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Zero E]
    {P : Measure Ω} {G : (Fin N → ℤ) → Ω → E} :
    VanishesOnCoordHyperplanesAE P G ↔
      ∀ t : Fin N → ℤ, (∃ l : Fin N, t l = 0) → G t =ᵐ[P] 0 := Iff.rfl

theorem VanishesOnCoordHyperplanes.ae {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Zero E]
    {G : (Fin N → ℤ) → Ω → E} (h : VanishesOnCoordHyperplanes G) (P : Measure Ω) :
    VanishesOnCoordHyperplanesAE P G :=
  fun t ht ↦ Eventually.of_forall (h t ht)

theorem VanishesOnCoordHyperplanesAE.congr {N : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [Zero E]
    {P : Measure Ω} {G G' : (Fin N → ℤ) → Ω → E}
    (hGG' : ∀ t, G t =ᵐ[P] G' t) (h : VanishesOnCoordHyperplanesAE P G) :
    VanishesOnCoordHyperplanesAE P G' :=
  fun t ht ↦ (hGG' t).symm.trans (h t ht)

private theorem VanishesOnCoordHyperplanesAE.eventually_forall_coord_zero {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [Zero E] {P : Measure Ω} {G : (Fin N → ℤ) → Ω → E}
    (h : VanishesOnCoordHyperplanesAE P G) :
    ∀ᵐ ω ∂P, ∀ u : Fin N → ℤ, (∃ l : Fin N, u l = 0) → G u ω = 0 := by
  rw [ae_all_iff]
  intro u
  by_cases hu : ∃ l : Fin N, u l = 0
  · filter_upwards [h u hu] with ω hω _
    exact hω
  · exact Eventually.of_forall fun _ hcontra ↦ absurd hcontra hu

/-- When $G$ vanishes $P$-a.e. on coordinate hyperplanes, $\Delta_{\mathbf{1}} G = G_{\mathbf{1}}$
$P$-almost everywhere. -/
theorem VanishesOnCoordHyperplanesAE.unitCubeIncrement_one_ae_eq {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [AddCommGroup E] {P : Measure Ω} {G : (Fin N → ℤ) → Ω → E}
    (h : VanishesOnCoordHyperplanesAE P G) :
    unitCubeIncrement G 1 =ᵐ[P] G 1 := by
  filter_upwards [h.eventually_forall_coord_zero] with ω hω
  exact unitCubeIncrement_one_of_coord_zero hω

/-- When $G$ vanishes $P$-a.e. on coordinate hyperplanes, $\Delta_{\mathbf{0}, t} G = G_t$
$P$-almost everywhere for every $t \in \mathbb{Z}^N$. -/
theorem VanishesOnCoordHyperplanesAE.rectIncrement_zero_left_ae_eq {N : ℕ} {Ω E : Type*}
    [MeasurableSpace Ω] [AddCommGroup E] {P : Measure Ω} {G : (Fin N → ℤ) → Ω → E}
    (h : VanishesOnCoordHyperplanesAE P G) (t : Fin N → ℤ) :
    rectIncrement G 0 t =ᵐ[P] G t := by
  filter_upwards [h.eventually_forall_coord_zero] with ω hω
  exact rectIncrement_zero_left_of_coord_zero hω t

/-- Membership in the subclass $\mathcal{G}_{\Theta, 0} \subset \mathcal{G}_\Theta$:
$G \in \mathcal{G}_\Theta$ and $G_t = 0$ $P$-almost everywhere whenever $t_l = 0$ for some $l$. -/
def MemClassGZero {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemClassG P Θ G ∧ VanishesOnCoordHyperplanesAE P G

theorem memClassGZero_def {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) :
    MemClassGZero P Θ G = (MemClassG P Θ G ∧ VanishesOnCoordHyperplanesAE P G) := by rfl

@[simp, grind =]
theorem memClassGZero_iff {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} :
    MemClassGZero P Θ G ↔ MemClassG P Θ G ∧ VanishesOnCoordHyperplanesAE P G := Iff.rfl

theorem MemClassGZero.memClassG {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassGZero P Θ G) :
    MemClassG P Θ G := h.1

theorem MemClassGZero.vanishesOnCoordHyperplanesAE {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (h : MemClassGZero P Θ G) :
    VanishesOnCoordHyperplanesAE P G := h.2

theorem MemClassGZero.congr {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hGG' : ∀ t, G t =ᵐ[P] G' t) (h : MemClassGZero P Θ G) : MemClassGZero P Θ G' :=
  ⟨h.1.congr hGG', h.2.congr hGG'⟩

/-! ### $\Theta$-self-similarity and increment identity of the weighted increment limit -/

/-- Exact finite-box alternating sum identity: whenever $-M \le t$, the unit-cube alternating sum
of `weightedIncrementSum Θ G M (t - i)` equals $e^{t \ast \Theta} \Delta_t G$ identically, without
commutativity, positivity, or probabilistic assumptions. -/
theorem alternating_sum_weightedIncrementSum_eq {N n : ℕ} {Ω : Type*}
    (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n))
    {M t : Fin N → ℤ} (hMt : -M ≤ t) (ω : Ω) :
    (∑ i : Fin N → Fin 2,
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) •
        weightedIncrementSum Θ G M (fun l ↦ t l - (i l : ℤ)) ω) =
      (NormedSpace.exp (intTupleMatrixOp t Θ)).toEuclideanLin (unitCubeIncrement G t ω) := by
  classical
  let A : (Fin N → ℤ) → EuclideanSpace ℝ (Fin n) := fun j ↦
    (NormedSpace.exp (intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement G j ω)
  have hexpand : ∀ i : Fin N → Fin 2,
      (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) •
          weightedIncrementSum Θ G M (fun l ↦ t l - (i l : ℤ)) ω =
        ∑ j ∈ Finset.Icc (-M) t,
          (if ∀ l : Fin N, j l = t l → i l = 0 then
            (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) else 0) • A j := by
    intro i
    rw [weightedIncrementSum_def, Finset.smul_sum]
    have hsub : Finset.Icc (-M) (fun l ↦ t l - (i l : ℤ)) =
        (Finset.Icc (-M) t).filter fun j ↦ ∀ l : Fin N, j l = t l → i l = 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨hlo, fun l ↦ (hhi l).trans (sub_le_self _ (Nat.cast_nonneg _))⟩,
        fun l hjt ↦ ?_⟩, fun ⟨⟨hlo, hhi⟩, hcond⟩ ↦ ⟨hlo, fun l ↦ ?_⟩⟩
      · have h : j l ≤ t l - ((i l : ℕ) : ℤ) := hhi l
        exact Fin.ext (by omega)
      · change j l ≤ t l - ((i l : ℕ) : ℤ)
        by_cases hjt : j l = t l
        · have hi0 : (i l : ℕ) = 0 := congrArg Fin.val (hcond l hjt); omega
        · have hjlt : j l < t l := lt_of_le_of_ne (hhi l) hjt; have hilt := (i l).isLt; omega
    rw [hsub, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [A]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.Icc (-M) t,
      (∑ i : Fin N → Fin 2,
        (if ∀ l : Fin N, j l = t l → i l = 0 then
          (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) else 0) • A j) =
      if j = t then A t else 0 := by
    intro j _
    rw [← Finset.sum_smul, ← Finset.sum_filter]
    let fixed0 : Finset (Fin N) := Finset.univ.filter fun l ↦ j l = t l
    have hfilt : (Finset.univ.filter fun i : Fin N → Fin 2 ↦ ∀ l : Fin N, j l = t l → i l = 0) =
        Finset.univ.filter fun i : Fin N → Fin 2 ↦
          (∀ l ∈ fixed0, i l = 0) ∧ (∀ l ∈ (∅ : Finset (Fin N)), i l = 1) := by
      ext i; simp [fixed0]
    rw [hfilt, sum_alternating_hypercube_of_fixed fixed0 ∅ (Finset.disjoint_empty_right fixed0)]
    have huniv_iff : fixed0 ∪ ∅ = Finset.univ ↔ j = t := by
      rw [Finset.union_empty]
      refine ⟨fun hu ↦ funext fun l ↦ ?_, fun h ↦ by subst h; ext l; simp [fixed0]⟩
      have hl : l ∈ fixed0 := by rw [hu]; exact Finset.mem_univ l
      exact (Finset.mem_filter.mp hl).2
    by_cases hjt : j = t
    · subst hjt; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (huniv_iff.mpr rfl) hnot]; simp
    · rw [ite_eq_right_iff.mpr fun hu ↦ absurd (huniv_iff.mp hu) hjt]; simp [hjt]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have ht_mem : t ∈ Finset.Icc (-M) t := Finset.mem_Icc.mpr ⟨hMt, le_rfl⟩
  simp [ht_mem, A]

/-- For $G \in \mathcal{G}_\Theta$ and $Y_{e^t} = \sum_{j=-\infty}^t e^{j \ast \Theta} \Delta_j G$,
the unit-cube increment satisfies $\Delta_t Y = e^{t \ast \Theta} \Delta_t G$ $P$-almost surely for
every $t \in \mathbb{Z}^N$. -/
theorem MemClassG.unitCubeIncrement_weightedIncrementLimit_ae_eq {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G) (t : Fin N → ℤ) :
    unitCubeIncrement (weightedIncrementLimit P Θ G) t =ᵐ[P]
      fun ω ↦ (NormedSpace.exp (intTupleMatrixOp t Θ)).toEuclideanLin
        (unitCubeIncrement G t ω) := by
  have hsum : HasIteratedLimitInProb P
      (fun M ω ↦ ∑ i : Fin N → Fin 2,
        (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) •
          weightedIncrementSum Θ G M (fun l ↦ t l - (i l : ℤ)) ω)
      (unitCubeIncrement (weightedIncrementLimit P Θ G) t) := by
    have h := HasIteratedLimitInProb.finset_sum (Finset.univ : Finset (Fin N → Fin 2))
      fun i _ ↦ (hG.hasIteratedLimitInProb_weightedIncrementLimit
        (fun l ↦ t l - (i l : ℤ))).zsmul ((-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)))
    exact h.congr_right (Eventually.of_forall fun ω ↦ (unitCubeIncrement_def _ _ _).symm)
  refine hsum.ae_eq_of_eventually_const ⟨-t, fun M hM ↦ Eventually.of_forall fun ω ↦ ?_⟩
  have hMt : -M ≤ t := fun l ↦ by have hl : -t l ≤ M l := hM l; change -M l ≤ t l; omega
  exact alternating_sum_weightedIncrementSum_eq Θ G hMt ω

/-- Equivalent inverted form $\Delta_t G = e^{-t \ast \Theta} \Delta_t Y$ $P$-almost surely for
$G \in \mathcal{G}_\Theta$ and $Y = \mathrm{weightedIncrementLimit}\ P\ \Theta\ G$. -/
theorem MemClassG.unitCubeIncrement_ae_eq_exp_neg_weightedIncrementLimit {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G) (t : Fin N → ℤ) :
    unitCubeIncrement G t =ᵐ[P]
      fun ω ↦ (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin
        (unitCubeIncrement (weightedIncrementLimit P Θ G) t ω) := by
  filter_upwards [hG.unitCubeIncrement_weightedIncrementLimit_ae_eq t] with ω hω
  rw [hω, toEuclideanLin_exp_neg_apply_exp]

/-- If $G \in \mathcal{G}_\Theta$ on a probability space, then the limiting field
$Y_{e^t} = \sum_{j=-\infty}^t e^{j \ast \Theta} \Delta_j G$ is $\Theta$-self-similar. -/
theorem MemClassG.isThetaSelfSimilar_weightedIncrementLimit {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G) :
    IsThetaSelfSimilar Θ (weightedIncrementLimit P Θ G) P := by
  classical
  rw [isThetaSelfSimilar_iff]; intro s; rw [eqFiniteDimDist_iff]; intro k u
  let F₁ : (Fin N → ℤ) → Ω → (Fin k → EuclideanSpace ℝ (Fin n)) :=
    fun M ω r ↦ weightedIncrementSum Θ G (M + (-s)) (u r + s) ω
  let F₂ : (Fin N → ℤ) → Ω → (Fin k → EuclideanSpace ℝ (Fin n)) :=
    fun M ω r ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin
      (weightedIncrementSum Θ G M (u r) ω)
  have hlim₁ : HasIteratedLimitInProb P F₁
      (fun ω r ↦ weightedIncrementLimit P Θ G (u r + s) ω) :=
    HasIteratedLimitInProb.pi_iff.mpr fun r ↦
      (HasIteratedLimitInProb.shift (-s)).mpr
        (hG.hasIteratedLimitInProb_weightedIncrementLimit (u r + s))
  have hlim₂ : HasIteratedLimitInProb P F₂
      (fun ω r ↦ (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin
        (weightedIncrementLimit P Θ G (u r) ω)) :=
    HasIteratedLimitInProb.pi_iff.mpr fun r ↦
      (hG.hasIteratedLimitInProb_weightedIncrementLimit (u r)).clm_comp
        (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp s Θ)))
  refine HasIteratedLimitInProb.identDistrib_of_forall (fun M ↦ ?_) hlim₁ hlim₂
  let box : Fin k → Finset (Fin N → ℤ) := fun r ↦ Finset.Icc (-M) (u r)
  let φ : ∀ r : Fin k, (↥(box r) → EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun r z ↦ ∑ j : ↥(box r),
      (NormedSpace.exp (intTupleMatrixOp (j.1 + s) Θ)).toEuclideanLin (z j)
  have hφ : ∀ r : Fin k, Measurable (φ r) := fun r ↦
    (continuous_finsetSum Finset.univ fun j _ ↦
      (toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (intTupleMatrixOp (j.1 + s) Θ))).continuous.comp
        (continuous_apply j)).measurable
  have hsten := ((hasStationaryIncrements_iff.mp hG.hasStationaryIncrements s).comp_stencil
    (fun r ↦ ↥(box r)) (fun _ j ↦ j.1) φ hφ) k id
  have hlhs : (fun ω (r : Fin k) ↦ φ r (fun j ↦ unitCubeIncrement G (j.1 + s) ω)) = F₁ M := by
    funext ω r; dsimp only [φ, F₁, id_eq]
    rw [weightedIncrementSum_def, Finset.sum_coe_sort (box r)
      (fun j ↦ (NormedSpace.exp (intTupleMatrixOp (j + s) Θ)).toEuclideanLin
        (unitCubeIncrement G (j + s) ω))]
    refine Finset.sum_bij (fun j _ ↦ j + s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢
      refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
      · have h1 : -M l ≤ j l := hj.1 l; change -(M l + -s l) ≤ j l + s l; omega
      · have h2 : j l ≤ u r l := hj.2 l; change j l + s l ≤ u r l + s l; omega
    · intro j₁ _ j₂ _ heq; exact add_right_cancel heq
    · intro j' hj'; refine ⟨j' - s, ?_, sub_add_cancel j' s⟩
      rw [Finset.mem_Icc] at hj' ⊢
      refine ⟨fun l ↦ ?_, fun l ↦ ?_⟩
      · have h1 : -(M l + -s l) ≤ j' l := hj'.1 l; change -M l ≤ j' l - s l; omega
      · have h2 : j' l ≤ u r l + s l := hj'.2 l; change j' l - s l ≤ u r l; omega
  have hrhs : (fun ω (r : Fin k) ↦ φ r (fun j ↦ unitCubeIncrement G j.1 ω)) = F₂ M := by
    funext ω r; dsimp only [φ, F₂, id_eq]
    rw [weightedIncrementSum_def, map_sum, Finset.sum_coe_sort (box r)
      (fun j ↦ (NormedSpace.exp (intTupleMatrixOp (j + s) Θ)).toEuclideanLin
        (unitCubeIncrement G j ω))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hG.isCommPosDefTuple.exp_intTupleMatrixOp_add j s, toEuclideanLin, toLpLin_mul_same,
      LinearMap.comp_apply]
  simpa [hlhs, hrhs] using hsten

/-! ### Joint and permuted iterated limits from $\Theta$-self-similarity -/

private theorem sum_Icc_unitCubeIncrement_eq_rectIncrement_min {N : ℕ} {Ω E : Type*}
    [AddCommGroup E] (Z : (Fin N → ℤ) → Ω → E) (M t : Fin N → ℤ) (ω : Ω) :
    ∑ j ∈ Finset.Icc (-M) t, unitCubeIncrement Z j ω =
      rectIncrement Z (fun l ↦ min (-M l - 1) (t l)) t ω := by
  by_cases hle : ∀ l : Fin N, -M l ≤ t l
  · have hs : (fun l : Fin N ↦ min (-M l - 1) (t l)) + 1 = -M := funext fun l ↦ by
      have h1 : -M l - 1 ≤ t l := by have := hle l; omega
      change min (-M l - 1) (t l) + 1 = -M l; rw [min_eq_left h1]; omega
    simpa only [hs] using
      sum_Icc_unitCubeIncrement_eq_rectIncrement Z (fun l ↦ min_le_right (-M l - 1) (t l)) ω
  · push Not at hle; obtain ⟨l₀, hl₀⟩ := hle
    have hemp : Finset.Icc (-M) t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have h1 : -M l₀ ≤ j l₀ := hj.1 l₀; have h2 : j l₀ ≤ t l₀ := hj.2 l₀; omega
    have hmin : t l₀ = min (-M l₀ - 1) (t l₀) := (min_eq_right (by omega)).symm
    rw [hemp, Finset.sum_empty, rectIncrement_eq_zero_of_eq Z ⟨l₀, hmin⟩ ω]

private theorem tendstoInMeasure_matrix_toEuclideanLin_zero {n : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {Z : Ω → EuclideanSpace ℝ (Fin n)} (hZ : AEMeasurable Z P)
    {A : ι → Matrix (Fin n) (Fin n) ℝ} (hA : Tendsto (fun i ↦ ‖A i‖) l (𝓝 0)) :
    TendstoInMeasure P (fun i ω ↦ (A i).toEuclideanLin (Z ω)) l 0 := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε; rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  let S : ℕ → Set Ω := fun K ↦ {ω | (K : ℝ) < ‖Z ω‖}
  have hS_null : ∀ K : ℕ, NullMeasurableSet (S K) P := fun K ↦
    hZ.nullMeasurable (measurableSet_Ioi.preimage continuous_norm.measurable)
  have hS_anti : Antitone S := fun K₁ K₂ hK ω (hω : (K₂ : ℝ) < ‖Z ω‖) ↦
    lt_of_le_of_lt (Nat.cast_le.mpr hK) hω
  have hS_inter : (⋂ K : ℕ, S K) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, S,
      Set.mem_ofPred_eq, not_lt]; exact ⟨⌈‖Z ω‖⌉₊, Nat.le_ceil _⟩
  have hS_tendsto : Tendsto (P ∘ S) atTop (𝓝 0) := by
    simpa only [hS_inter, measure_empty] using
      tendsto_measure_iInter_atTop hS_null hS_anti ⟨0, measure_ne_top P _⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp hS_tendsto δ hδ)
  have hKpos : 0 < ((K + 1 : ℕ) : ℝ) := by positivity
  filter_upwards [hA.eventually (gt_mem_nhds (div_pos hε hKpos))] with i hi
  refine (measure_mono fun ω hω ↦ ?_).trans (hK (K + 1) (Nat.le_succ K))
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, S] at hω ⊢
  by_contra! hle
  have hop : ‖(A i).toEuclideanLin (Z ω)‖ ≤ ‖A i‖ * ‖Z ω‖ := by
    have h1 := (toEuclideanCLM (𝕜 := ℝ) (A i)).le_opNorm (Z ω)
    rwa [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] at h1
  have hlt : ‖A i‖ * ‖Z ω‖ < ε := calc
    ‖A i‖ * ‖Z ω‖ ≤ ‖A i‖ * ((K + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ < (ε / ((K + 1 : ℕ) : ℝ)) * ((K + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right hi hKpos
    _ = ε := div_mul_cancel₀ ε hKpos.ne'
  linarith

private theorem tendstoInMeasure_zero_of_identDistrib_matrix {n : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {X : ι → Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin n)}
    {A : ι → Matrix (Fin n) (Fin n) ℝ}
    (hid : ∀ i, IdentDistrib (X i) (fun ω ↦ (A i).toEuclideanLin (Z ω)) P P)
    (hZ : AEMeasurable Z P) (hA : Tendsto (fun i ↦ ‖A i‖) l (𝓝 0)) :
    TendstoInMeasure P X l 0 := by
  have hAZ := tendstoInMeasure_matrix_toEuclideanLin_zero hZ hA
  rw [tendstoInMeasure_iff_norm] at hAZ ⊢
  intro ε hε
  have heq : ∀ i, P {ω | ε ≤ ‖X i ω - (0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖} =
      P {ω | ε ≤ ‖(A i).toEuclideanLin (Z ω) - (0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖} := fun i ↦ by
    have hm := (hid i).measure_mem_eq (s := {v : EuclideanSpace ℝ (Fin n) | ε ≤ ‖v‖})
      (measurableSet_Ici.preimage continuous_norm.measurable)
    simpa only [Set.preimage_ofPred_eq, Pi.zero_apply, sub_zero] using hm
  simp_rw [heq]
  exact hAZ ε hε

/-- Joint $N$-fold convergence in probability: if $\Theta \in (S_+^n)^N$, $Y$ is
$\Theta$-self-similar, and $\Delta_t G = e^{-t \ast \Theta} \Delta_t Y$ $P$-a.e. for all $t$,
then $\sum_{j \in [-M, t]} e^{j \ast \Theta} \Delta_j G \to Y_{e^t}$ in probability along the
product filter `atTop` on $\mathbb{Z}^N$. -/
theorem IsThetaSelfSimilar.tendstoInMeasure_weightedIncrementSum {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ)
    {Y G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (hGY : ∀ j : Fin N → ℤ, unitCubeIncrement G j =ᵐ[P]
      fun ω ↦ (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω))
    (t : Fin N → ℤ) :
    TendstoInMeasure P (fun M : Fin N → ℤ ↦ weightedIncrementSum Θ G M t) atTop (Y t) := by
  classical
  have hrect_ae : ∀ᶠ M : Fin N → ℤ in atTop,
      rectIncrement Y (-M - 1) t =ᵐ[P] weightedIncrementSum Θ G M t := by
    filter_upwards [eventually_ge_atTop (-t - 1)] with M hM
    filter_upwards [ae_all_iff.mpr hGY] with ω hω
    have hsum : weightedIncrementSum Θ G M t ω =
        ∑ j ∈ Finset.Icc (-M) t, unitCubeIncrement Y j ω :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hω j, toEuclideanLin_exp_apply_exp_neg]
    have hmin : (fun l : Fin N ↦ min (-M l - 1) (t l)) = -M - 1 := funext fun l ↦ by
      have hl : -t l - 1 ≤ M l := hM l
      exact min_eq_left (by omega)
    rw [hsum, sum_Icc_unitCubeIncrement_eq_rectIncrement_min, hmin]
  refine TendstoInMeasure.congr' hrect_ae EventuallyEq.rfl ?_
  let term : (Fin N → Fin 2) → (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) :=
    fun i M ω ↦ (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) •
      Y (fun l ↦ t l - (i l : ℤ) * (t l - (-M - 1) l)) ω
  let limTerm : (Fin N → Fin 2) → Ω → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ if i = 0 then Y t else 0
  have hterm : ∀ i : Fin N → Fin 2, TendstoInMeasure P (term i) atTop (limTerm i) := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have heq : term 0 = fun _ ↦ Y t := by funext M ω; simp [term]
      simpa [heq, limTerm] using tendstoInMeasure_const P atTop (Y t)
    · obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hi0
      have hi_one : ((i l₀ : ℕ) : ℤ) = 1 := by
        have hlt := (i l₀).isLt; have hne : (i l₀ : ℕ) ≠ 0 := fun h0 ↦ hl₀ (Fin.ext h0); omega
      let sVec : (Fin N → ℤ) → Fin N → ℤ := fun M l ↦ -(i l : ℤ) * (t l + M l + 1)
      have harg (M : Fin N → ℤ) :
          (fun l ↦ t l - (i l : ℤ) * (t l - (-M - 1) l)) = t + sVec M := by
        funext l; simp only [Pi.sub_apply, Pi.neg_apply, Pi.one_apply, Pi.add_apply, sVec]; ring
      have hzero : TendstoInMeasure P (fun M ↦ Y (t + sVec M)) atTop 0 := by
        refine tendstoInMeasure_zero_of_identDistrib_matrix
          (fun M ↦ hY.identDistrib_add t (sVec M)) (hY.aemeasurable t) ?_
        have hupper : Tendsto (fun M : Fin N → ℤ ↦
            Real.exp (-(((t l₀ + M l₀ + 1 : ℤ) : ℝ) * tupleMinEigenvalue hΘ))) atTop (𝓝 0) := by
          have hcoord : Tendsto (fun M : Fin N → ℤ ↦ ((t l₀ + M l₀ + 1 : ℤ) : ℝ)) atTop atTop :=
            tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr
              ⟨Function.update (-t - 1) l₀ (⌈B⌉ - t l₀), fun M hM ↦ by
                have hMl : ⌈B⌉ - t l₀ ≤ M l₀ := by simpa using hM l₀
                have hceil : B ≤ (⌈B⌉ : ℝ) := Int.le_ceil B
                push_cast
                linarith [show (⌈B⌉ : ℝ) ≤ (t l₀ : ℝ) + (M l₀ : ℝ) by exact_mod_cast (by omega)]⟩
          exact Real.tendsto_exp_atBot.comp <| Filter.tendsto_neg_atTop_atBot.comp
            (Tendsto.atTop_mul_const (tupleMinEigenvalue_pos hΘ) hcoord)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        filter_upwards [eventually_ge_atTop (-t - 1)] with M hM
        let c : Fin N → ℝ := fun l ↦ ((i l : ℕ) : ℝ) * ((t l + M l + 1 : ℤ) : ℝ)
        have hc : ∀ l, 0 ≤ c l := fun l ↦ mul_nonneg (Nat.cast_nonneg _) <| by
          have hl : -t l - 1 ≤ M l := hM l
          have hnn : (0 : ℤ) ≤ t l + M l + 1 := by omega
          exact_mod_cast hnn
        have hop : intTupleMatrixOp (sVec M) Θ = -∑ l : Fin N, c l • Θ l := by
          rw [intTupleMatrixOp_eq_sum_real_smul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ by
            dsimp only [sVec, c]; push_cast; rw [neg_mul, neg_smul]
        have hcl₀ : c l₀ = ((t l₀ + M l₀ + 1 : ℤ) : ℝ) := by
          dsimp only [c]; rw [show ((i l₀ : ℕ) : ℝ) = 1 from by exact_mod_cast hi_one, one_mul]
        rw [hop, ← hcl₀]
        exact norm_exp_neg_sum_smul_le hΘ hc l₀
      have hz := tendstoInMeasure_zsmul ((-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ))) hzero
      have hterm_eq : term i = fun M ω ↦
          (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • Y (t + sVec M) ω := by
        funext M ω; simp only [term, harg]
      have hlim_i : limTerm i = fun ω ↦
          (-1 : ℤ) ^ (∑ l : Fin N, (i l : ℕ)) • (0 : Ω → EuclideanSpace ℝ (Fin n)) ω := by
        funext ω; simp [limTerm, hi0]
      rwa [hterm_eq, hlim_i]
  have hsum := tendstoInMeasure_finset_sum (Finset.univ : Finset (Fin N → Fin 2))
    fun i _ ↦ hterm i
  have hrect_eq : (fun M ω ↦ ∑ i : Fin N → Fin 2, term i M ω) =
      fun M ↦ rectIncrement Y (-M - 1) t := by
    funext M ω; exact (rectIncrement_def Y (-M - 1) t ω).symm
  have hlim_eq : (fun ω ↦ ∑ i : Fin N → Fin 2, limTerm i ω) = Y t := by
    funext ω
    rw [Fintype.sum_eq_single (0 : Fin N → Fin 2)]
    · simp [limTerm]
    · intro i hi; simp [limTerm, hi]
  rwa [hrect_eq, hlim_eq] at hsum

private theorem isThetaSelfSimilar_slice {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Θ : Fin (d + 1) → Matrix (Fin n) (Fin n) ℝ}
    {Y : (Fin (d + 1) → ℤ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsThetaSelfSimilar Θ Y P) (a : ℤ) :
    IsThetaSelfSimilar (Θ ∘ Fin.succ) (fun tail ↦ Y (Fin.cons a tail)) P := by
  rw [isThetaSelfSimilar_iff]
  intro s_tail
  have hpull := (isThetaSelfSimilar_iff.mp hY (Fin.cons 0 s_tail)).comp_index (Fin.cons a)
  have hcons_add (tail : Fin d → ℤ) :
      Fin.cons (α := fun _ ↦ ℤ) a tail + Fin.cons (α := fun _ ↦ ℤ) 0 s_tail =
        Fin.cons (α := fun _ ↦ ℤ) a (tail + s_tail) := by
    ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  have hop : intTupleMatrixOp (Fin.cons (α := fun _ ↦ ℤ) 0 s_tail) Θ =
      intTupleMatrixOp s_tail (Θ ∘ Fin.succ) := by
    rw [intTupleMatrixOp_def, intTupleMatrixOp_def, Fin.sum_univ_succ]; simp
  simpa only [hcons_add, hop] using hpull

private theorem rectIncrement_cons {d : ℕ} {Ω E : Type*} [AddCommGroup E]
    (Y : (Fin (d + 1) → ℤ) → Ω → E) (s₀ t₀ : ℤ) (s_tail t_tail : Fin d → ℤ) (ω : Ω) :
    rectIncrement Y (Fin.cons s₀ s_tail) (Fin.cons t₀ t_tail) ω =
      rectIncrement (fun tail ↦ Y (Fin.cons t₀ tail)) s_tail t_tail ω -
        rectIncrement (fun tail ↦ Y (Fin.cons s₀ tail)) s_tail t_tail ω := by
  let e : (Fin 2 × (Fin d → Fin 2)) ≃ (Fin (d + 1) → Fin 2) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun i ↦ (i 0, Fin.tail i)
      left_inv := fun p ↦ by ext <;> simp [Fin.tail]
      right_inv := fun i ↦ Fin.cons_self_tail i }
  rw [rectIncrement_def, rectIncrement_def, rectIncrement_def, ← Equiv.sum_comp e,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 (i_tail : Fin d → Fin 2) :
      (fun l : Fin (d + 1) ↦ Fin.cons (α := fun _ ↦ ℤ) t₀ t_tail l -
        (e (0, i_tail) l : ℤ) *
          (Fin.cons (α := fun _ ↦ ℤ) t₀ t_tail l - Fin.cons (α := fun _ ↦ ℤ) s₀ s_tail l)) =
      Fin.cons (α := fun _ ↦ ℤ) t₀
        (fun j ↦ t_tail j - (i_tail j : ℤ) * (t_tail j - s_tail j)) := by
    ext l; refine Fin.cases (by simp [e]) (fun j ↦ by simp [e]) l
  have h1 (i_tail : Fin d → Fin 2) :
      (fun l : Fin (d + 1) ↦ Fin.cons (α := fun _ ↦ ℤ) t₀ t_tail l -
        (e (1, i_tail) l : ℤ) *
          (Fin.cons (α := fun _ ↦ ℤ) t₀ t_tail l - Fin.cons (α := fun _ ↦ ℤ) s₀ s_tail l)) =
      Fin.cons (α := fun _ ↦ ℤ) s₀
        (fun j ↦ t_tail j - (i_tail j : ℤ) * (t_tail j - s_tail j)) := by
    ext l; refine Fin.cases (by simp [e]) (fun j ↦ by simp [e]) l
  have hsum0 (i_tail : Fin d → Fin 2) :
      (∑ l : Fin (d + 1), (e (0, i_tail) l : ℕ)) = ∑ j : Fin d, (i_tail j : ℕ) := by
    rw [Fin.sum_univ_succ]; simp [e]
  have hsum1 (i_tail : Fin d → Fin 2) :
      (∑ l : Fin (d + 1), (e (1, i_tail) l : ℕ)) = 1 + ∑ j : Fin d, (i_tail j : ℕ) := by
    rw [Fin.sum_univ_succ]; simp [e]
  simp_rw [h0, h1, hsum0, hsum1, pow_add, pow_one, neg_one_mul, neg_smul, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg]

private theorem hasIteratedLimitInProb_rectIncrement_min {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ)
    {Y : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (t : Fin N → ℤ) :
    HasIteratedLimitInProb P
      (fun M ↦ rectIncrement Y (fun l ↦ min (-M l - 1) (t l)) t) (Y t) := by
  induction N with
  | zero =>
    rw [hasIteratedLimitInProb_zero_iff]
    refine Eventually.of_forall fun ω ↦ ?_
    rw [rectIncrement_def, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_smul]
    exact congrFun (congrArg Y (Subsingleton.elim _ _)) ω
  | succ d ih =>
    rw [hasIteratedLimitInProb_succ_iff]
    let t₀ : ℤ := t 0
    let t_tail : Fin d → ℤ := Fin.tail t
    have ht_cons : Fin.cons t₀ t_tail = t := Fin.cons_self_tail t
    let hΘ_tail : IsPosDefTuple (Θ ∘ Fin.succ) := fun j ↦ hΘ.posDef j.succ
    let L₁ : ℤ → Ω → EuclideanSpace ℝ (Fin n) :=
      fun m ω ↦ Y t ω - Y (Fin.cons (min (-m - 1) t₀) t_tail) ω
    refine ⟨L₁, fun m ↦ ?_, ?_⟩
    · have hsub := (ih hΘ_tail (isThetaSelfSimilar_slice hY t₀) t_tail).sub
        (ih hΘ_tail (isThetaSelfSimilar_slice hY (min (-m - 1) t₀)) t_tail)
      refine (hsub.congr_left fun tail ↦ Eventually.of_forall fun ω ↦ ?_).congr_right
        (Eventually.of_forall fun ω ↦ by simp [L₁, ht_cons])
      have hmin_cons : (fun l : Fin (d + 1) ↦ min (-(Fin.cons m tail l) - 1) (t l)) =
          Fin.cons (min (-m - 1) t₀) (fun j ↦ min (-tail j - 1) (t_tail j)) := by
        ext l; refine Fin.cases (by simp [t₀]) (fun j ↦ by simp [t_tail, Fin.tail]) l
      rw [hmin_cons]
      conv_rhs => rw [← ht_cons]
      exact (rectIncrement_cons Y (min (-m - 1) t₀) t₀
        (fun j ↦ min (-tail j - 1) (t_tail j)) t_tail ω).symm
    · have hrem : TendstoInMeasure P (fun m : ℤ ↦ Y (Fin.cons (min (-m - 1) t₀) t_tail))
          atTop 0 := by
        have hupd (m : ℤ) : Fin.cons (min (-m - 1) t₀) t_tail =
            t + Pi.single 0 (min (-m - 1) t₀ - t₀) := by
          ext l; refine Fin.cases (by simp [t₀]) (fun j ↦ by simp [t_tail, Fin.tail]) l
        simp_rw [hupd]
        refine tendstoInMeasure_zero_of_identDistrib_matrix
          (fun m ↦ hY.identDistrib_add t (Pi.single 0 (min (-m - 1) t₀ - t₀)))
          (hY.aemeasurable t) ?_
        have hbot : Tendsto (fun m : ℤ ↦ min (-m - 1) t₀ - t₀) atTop atBot :=
          tendsto_atBot.mpr fun B ↦ eventually_atTop.mpr
            ⟨max (-t₀ - 1) (-B - t₀ - 1), fun m hm ↦ by
              have h1 := le_of_max_le_left hm
              have h2 := le_of_max_le_right hm
              rw [min_eq_left (by omega)]; omega⟩
        have hexp :=
          (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_exp_zsmul_atBot_zero hΘ 0)).comp hbot
        simpa only [Function.comp_def, intTupleMatrixOp_single] using hexp
      simpa only [L₁, Pi.zero_apply, sub_zero] using
        tendstoInMeasure_sub (tendstoInMeasure_const P atTop (Y t)) hrem

private theorem intTupleMatrixOp_comp_perm {N n : ℕ} (σ : Equiv.Perm (Fin N))
    (t : Fin N → ℤ) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    intTupleMatrixOp (t ∘ σ.symm) Θ = intTupleMatrixOp t (Θ ∘ σ) := by
  rw [intTupleMatrixOp_def, intTupleMatrixOp_def, ← Equiv.sum_comp σ]; simp

private theorem unitCubeIncrement_comp_perm {N : ℕ} {Ω E : Type*} [AddCommGroup E]
    (σ : Equiv.Perm (Fin N)) (X : (Fin N → ℤ) → Ω → E) (t : Fin N → ℤ) (ω : Ω) :
    unitCubeIncrement (fun u ↦ X (u ∘ σ.symm)) t ω = unitCubeIncrement X (t ∘ σ.symm) ω := by
  let e : (Fin N → Fin 2) ≃ (Fin N → Fin 2) :=
    { toFun := (· ∘ σ)
      invFun := (· ∘ σ.symm)
      left_inv := fun i ↦ by funext l; simp
      right_inv := fun i ↦ by funext l; simp }
  rw [unitCubeIncrement_def, unitCubeIncrement_def, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : (∑ l : Fin N, (e i l : ℕ)) = ∑ l : Fin N, (i l : ℕ) := by
    rw [← Equiv.sum_comp σ.symm]; exact Finset.sum_congr rfl fun l _ ↦ by simp [e]
  have harg : ((fun l ↦ t l - (e i l : ℤ)) ∘ σ.symm) =
      fun l ↦ (t ∘ σ.symm) l - (i l : ℤ) := by funext l; simp [e]
  rw [hsum, harg]

private theorem weightedIncrementSum_comp_perm {N n : ℕ} {Ω : Type*}
    (σ : Equiv.Perm (Fin N)) (Θ : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)) (M t : Fin N → ℤ) (ω : Ω) :
    weightedIncrementSum (Θ ∘ σ) (fun u ↦ G (u ∘ σ.symm)) M t ω =
      weightedIncrementSum Θ G (M ∘ σ.symm) (t ∘ σ.symm) ω := by
  rw [weightedIncrementSum_def, weightedIncrementSum_def]
  refine Finset.sum_bij (fun j _ ↦ j ∘ σ.symm) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢
    exact ⟨fun l ↦ hj.1 (σ.symm l), fun l ↦ hj.2 (σ.symm l)⟩
  · intro j₁ _ j₂ _ heq; funext r; simpa using congrFun heq (σ r)
  · intro j' hj'; refine ⟨j' ∘ σ, ?_, by funext l; simp⟩
    rw [Finset.mem_Icc] at hj' ⊢
    exact ⟨fun r ↦ by simpa using hj'.1 (σ r), fun r ↦ by simpa using hj'.2 (σ r)⟩
  · intro j _; rw [intTupleMatrixOp_comp_perm, unitCubeIncrement_comp_perm]

/-- Permuted $N$-fold iterated convergence in probability: if $\Theta \in (S_+^n)^N$, $Y$ is
$\Theta$-self-similar, and $\Delta_t G = e^{-t \ast \Theta} \Delta_t Y$ $P$-a.e., then for every
coordinate permutation $\sigma \in S_N$ and every $t \in \mathbb{Z}^N$, the $\sigma$-permuted
iterated limit of `weightedIncrementSum Θ G M t` equals $Y_{e^t}$. -/
theorem IsThetaSelfSimilar.hasPermutedIteratedLimitInProb_weightedSum {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ)
    {Y G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (hGY : ∀ j : Fin N → ℤ, unitCubeIncrement G j =ᵐ[P]
      fun ω ↦ (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω))
    (σ : Equiv.Perm (Fin N)) (t : Fin N → ℤ) :
    HasPermutedIteratedLimitInProb P σ (fun M ↦ weightedIncrementSum Θ G M t) (Y t) := by
  let Θ' : Fin N → Matrix (Fin n) (Fin n) ℝ := Θ ∘ σ
  let Y' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) := fun u ↦ Y (u ∘ σ.symm)
  let G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) := fun u ↦ G (u ∘ σ.symm)
  have hΘ' : IsPosDefTuple Θ' := fun r ↦ hΘ.posDef (σ r)
  have hY' : IsThetaSelfSimilar Θ' Y' P := by
    rw [isThetaSelfSimilar_iff]
    intro s
    have hpull := (isThetaSelfSimilar_iff.mp hY (s ∘ σ.symm)).comp_index (· ∘ σ.symm)
    have hlhs : (fun u ω ↦ Y ((u ∘ σ.symm) + (s ∘ σ.symm)) ω) = fun u ω ↦ Y' (u + s) ω := rfl
    have hrhs : (fun u ω ↦
        (NormedSpace.exp (intTupleMatrixOp (s ∘ σ.symm) Θ)).toEuclideanLin (Y (u ∘ σ.symm) ω)) =
        fun u ω ↦ (NormedSpace.exp (intTupleMatrixOp s Θ')).toEuclideanLin (Y' u ω) := by
      funext u ω; rw [intTupleMatrixOp_comp_perm]
    rwa [hlhs, hrhs] at hpull
  have hrect_std := hasIteratedLimitInProb_rectIncrement_min hΘ' hY' (t ∘ σ)
  have hY'_eq : Y' (t ∘ σ) = Y t := by
    change Y ((t ∘ σ) ∘ σ.symm) = Y t; congr 1; funext l; simp
  rw [hasPermutedIteratedLimitInProb_iff, ← hY'_eq]
  refine hrect_std.congr_left fun M ↦ ?_
  filter_upwards [ae_all_iff.mpr hGY] with ω hω
  have hsum : weightedIncrementSum Θ' G' M (t ∘ σ) ω =
      ∑ j ∈ Finset.Icc (-M) (t ∘ σ), unitCubeIncrement Y' j ω := by
    rw [weightedIncrementSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← intTupleMatrixOp_comp_perm σ j Θ, unitCubeIncrement_comp_perm σ G j ω,
      hω (j ∘ σ.symm), toEuclideanLin_exp_apply_exp_neg, ← unitCubeIncrement_comp_perm σ Y j ω]
  have hcomp : weightedIncrementSum Θ' G' M (t ∘ σ) ω =
      weightedIncrementSum Θ G (M ∘ σ.symm) t ω := by
    have hw := weightedIncrementSum_comp_perm σ Θ G M (t ∘ σ) ω
    have ht : (t ∘ σ) ∘ σ.symm = t := by funext l; simp
    rwa [ht] at hw
  rw [← sum_Icc_unitCubeIncrement_eq_rectIncrement_min Y' M (t ∘ σ) ω, ← hsum, hcomp]

/-- Standard-order specialization ($\sigma = \mathrm{id}$) of
`IsThetaSelfSimilar.hasPermutedIteratedLimitInProb_weightedSum`. -/
theorem IsThetaSelfSimilar.hasIteratedLimitInProb_weightedIncrementSum {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsPosDefTuple Θ)
    {Y G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (hGY : ∀ j : Fin N → ℤ, unitCubeIncrement G j =ᵐ[P]
      fun ω ↦ (NormedSpace.exp (-intTupleMatrixOp j Θ)).toEuclideanLin (unitCubeIncrement Y j ω))
    (t : Fin N → ℤ) :
    HasIteratedLimitInProb P (fun M ↦ weightedIncrementSum Θ G M t) (Y t) :=
  hY.hasPermutedIteratedLimitInProb_weightedSum hΘ hGY (Equiv.refl (Fin N)) t

/-- If $\Theta \in (S_+^n)^N_c$, $Y$ is $\Theta$-self-similar, and
$\Delta_t G = e^{-t \ast \Theta} \Delta_t Y$ $P$-a.e., then $G$ has stationary increments. -/
theorem IsThetaSelfSimilar.hasStationaryIncrements_of_unitCubeIncrement_ae_eq {N n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {Y G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (hGY : ∀ t : Fin N → ℤ, unitCubeIncrement G t =ᵐ[P]
      fun ω ↦ (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (unitCubeIncrement Y t ω)) :
    HasStationaryIncrements G P := by
  rw [hasStationaryIncrements_iff]
  intro s
  have hcomp := (isThetaSelfSimilar_iff.mp hY s).unitCubeIncrement.comp_pointwise
    (fun t ↦ ⇑(toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (-intTupleMatrixOp (t + s) Θ))))
    fun t ↦ (toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp (-intTupleMatrixOp (t + s) Θ))).continuous.measurable
  refine hcomp.congr (fun t ↦ ?_) (fun t ↦ ?_)
  · filter_upwards [hGY (t + s)] with ω hω
    simpa only [toEuclideanCLM_apply, congrFun (unitCubeIncrement_translate Y s t) ω] using
      hω.symm
  · filter_upwards [hGY t] with ω hω
    have hlin := (toEuclideanLin_unitCubeIncrement
      (NormedSpace.exp (intTupleMatrixOp s Θ)) Y t ω).symm
    change (NormedSpace.exp (-intTupleMatrixOp (t + s) Θ)).toEuclideanLin
        (unitCubeIncrement (fun u ω' ↦
          (NormedSpace.exp (intTupleMatrixOp s Θ)).toEuclideanLin (Y u ω')) t ω) =
      unitCubeIncrement G t ω
    rw [hlin, hΘ.exp_neg_intTupleMatrixOp_add t s, toEuclideanLin, ← LinearMap.comp_apply,
      ← toLpLin_mul_same, Matrix.mul_assoc, exp_neg_intTupleMatrixOp_mul_exp, Matrix.mul_one, hω]

/-- If $\Theta \in (S_+^n)^N_c$, $Y$ is $\Theta$-self-similar on a probability space, and
$\Delta_t G = e^{-t \ast \Theta} \Delta_t Y$ $P$-a.e., then $G \in \mathcal{G}_\Theta$ and
$\sum_{j=-\infty}^t e^{j \ast \Theta} \Delta_j G = Y_{e^t}$ $P$-almost surely. -/
theorem IsThetaSelfSimilar.memClassG_of_unitCubeIncrement_ae_eq {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {Y G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (hGY : ∀ t : Fin N → ℤ, unitCubeIncrement G t =ᵐ[P]
      fun ω ↦ (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (unitCubeIncrement Y t ω)) :
    MemClassG P Θ G ∧ ∀ t : Fin N → ℤ, weightedIncrementLimit P Θ G t =ᵐ[P] Y t := by
  have hlim := hY.hasIteratedLimitInProb_weightedIncrementSum hΘ.isPosDefTuple hGY
  have hmem : MemClassG P Θ G :=
    ⟨hΘ, hY.hasStationaryIncrements_of_unitCubeIncrement_ae_eq hΘ hGY, fun t ↦ ⟨Y t, hlim t⟩⟩
  exact ⟨hmem, fun t ↦ hmem.weightedIncrementLimit_ae_eq_of_hasIteratedLimitInProb (hlim t)⟩

/-- Pointwise-equality specialization of
`IsThetaSelfSimilar.memClassG_of_unitCubeIncrement_ae_eq`. -/
theorem IsThetaSelfSimilar.memClassG_of_unitCubeIncrement_eq {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {Y G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hY : IsThetaSelfSimilar Θ Y P)
    (hGY : ∀ (t : Fin N → ℤ) (ω : Ω), unitCubeIncrement G t ω =
      (NormedSpace.exp (-intTupleMatrixOp t Θ)).toEuclideanLin (unitCubeIncrement Y t ω)) :
    MemClassG P Θ G ∧ ∀ t : Fin N → ℤ, weightedIncrementLimit P Θ G t =ᵐ[P] Y t :=
  hY.memClassG_of_unitCubeIncrement_ae_eq hΘ fun t ↦ Eventually.of_forall (hGY t)

/-- Joint $N$-fold convergence in probability for every $G \in \mathcal{G}_\Theta$:
`weightedIncrementSum Θ G M t` converges in probability along `atTop` on $\mathbb{Z}^N$ to
`weightedIncrementLimit P Θ G t`. -/
theorem MemClassG.tendstoInMeasure_weightedIncrementSum {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G) (t : Fin N → ℤ) :
    TendstoInMeasure P (fun M : Fin N → ℤ ↦ weightedIncrementSum Θ G M t)
      atTop (weightedIncrementLimit P Θ G t) :=
  hG.isThetaSelfSimilar_weightedIncrementLimit.tendstoInMeasure_weightedIncrementSum
    hG.isCommPosDefTuple.isPosDefTuple hG.unitCubeIncrement_ae_eq_exp_neg_weightedIncrementLimit t

/-- Permutation invariance of iterated limits for $G \in \mathcal{G}_\Theta$: every coordinate
permutation $\sigma \in S_N$ yields the same iterated limit in probability
`weightedIncrementLimit P Θ G t`. -/
theorem MemClassG.hasPermutedIteratedLimitInProb_weightedIncrementLimit {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : MemClassG P Θ G)
    (σ : Equiv.Perm (Fin N)) (t : Fin N → ℤ) :
    HasPermutedIteratedLimitInProb P σ (fun M ↦ weightedIncrementSum Θ G M t)
      (weightedIncrementLimit P Θ G t) :=
  hG.isThetaSelfSimilar_weightedIncrementLimit.hasPermutedIteratedLimitInProb_weightedSum
    hG.isCommPosDefTuple.isPosDefTuple hG.unitCubeIncrement_ae_eq_exp_neg_weightedIncrementLimit σ t

/-- Converse permutation invariance: if $\Theta \in (S_+^n)^N_c$, $G$ has stationary increments,
and the $\sigma$-permuted iterated weighted increment limit exists in probability for *some*
permutation $\sigma \in S_N$ and all $t \in \mathbb{Z}^N$, then $G \in \mathcal{G}_\Theta$. -/
theorem memClassG_of_hasPermutedIteratedLimitInProb {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} (hΘ : IsCommPosDefTuple Θ)
    {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} (hG : HasStationaryIncrements G P)
    (σ : Equiv.Perm (Fin N))
    (hlim : ∀ t : Fin N → ℤ, ∃ L : Ω → EuclideanSpace ℝ (Fin n),
      HasPermutedIteratedLimitInProb P σ (fun M ↦ weightedIncrementSum Θ G M t) L) :
    MemClassG P Θ G := by
  let Θ' : Fin N → Matrix (Fin n) (Fin n) ℝ := Θ ∘ σ
  let G' : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n) := fun u ↦ G (u ∘ σ.symm)
  have hΘ' : IsCommPosDefTuple Θ' :=
    ⟨fun r ↦ hΘ.isPosDefTuple.posDef (σ r), fun r₁ r₂ _ ↦ hΘ.commute (σ r₁) (σ r₂)⟩
  have hG' : HasStationaryIncrements G' P := by
    rw [hasStationaryIncrements_iff]; intro s
    have hpull := (hasStationaryIncrements_iff.mp hG (s ∘ σ.symm)).comp_index (· ∘ σ.symm)
    refine hpull.congr
      (fun t ↦ Eventually.of_forall fun ω ↦ (unitCubeIncrement_comp_perm σ G (t + s) ω).symm)
      (fun t ↦ Eventually.of_forall fun ω ↦ (unitCubeIncrement_comp_perm σ G t ω).symm)
  have hmem' : MemClassG P Θ' G' := ⟨hΘ', hG', fun t' ↦ by
    obtain ⟨L, hL⟩ := hlim (t' ∘ σ.symm)
    exact ⟨L, (hasPermutedIteratedLimitInProb_iff.mp hL).congr_left fun M ↦
      Eventually.of_forall fun ω ↦ (weightedIncrementSum_comp_perm σ Θ G M t' ω).symm⟩⟩
  refine ⟨hΘ, hG, fun t ↦ ⟨weightedIncrementLimit P Θ' G' (t ∘ σ), ?_⟩⟩
  have hperm := hasPermutedIteratedLimitInProb_iff.mp
    (hmem'.hasPermutedIteratedLimitInProb_weightedIncrementLimit σ.symm (t ∘ σ))
  refine hperm.congr_left fun M ↦ Eventually.of_forall fun ω ↦ ?_
  have hw := weightedIncrementSum_comp_perm σ Θ G (M ∘ σ) (t ∘ σ) ω
  have hM : (M ∘ σ) ∘ σ.symm = M := by funext l; simp
  have ht : (t ∘ σ) ∘ σ.symm = t := by funext l; simp
  rwa [hM, ht] at hw

/-- Equivalence between $G \in \mathcal{G}_\Theta$ and existence of the $\sigma$-permuted iterated
weighted increment limit in probability for *some* permutation $\sigma \in S_N$. -/
theorem memClassG_iff_exists_hasPermutedIteratedLimitInProb {N n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Θ : Fin N → Matrix (Fin n) (Fin n) ℝ} {G : (Fin N → ℤ) → Ω → EuclideanSpace ℝ (Fin n)} :
    MemClassG P Θ G ↔
      IsCommPosDefTuple Θ ∧ HasStationaryIncrements G P ∧
        ∃ σ : Equiv.Perm (Fin N), ∀ t : Fin N → ℤ, ∃ L : Ω → EuclideanSpace ℝ (Fin n),
          HasPermutedIteratedLimitInProb P σ (fun M ↦ weightedIncrementSum Θ G M t) L :=
  ⟨fun h ↦ ⟨h.isCommPosDefTuple, h.hasStationaryIncrements, Equiv.refl (Fin N),
      fun t ↦ ⟨weightedIncrementLimit P Θ G t, h.hasIteratedLimitInProb_weightedIncrementLimit t⟩⟩,
   fun ⟨hΘ, hG, σ, hlim⟩ ↦ memClassG_of_hasPermutedIteratedLimitInProb hΘ hG σ hlim⟩

end Papers.arxiv_2401_09909
