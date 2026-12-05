module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Semialgebraic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2403_11687.BilevelDeterministic
public import Papers.arxiv_2403_11687.StochasticAlgorithm

/-!
# Nonsmooth Semialgebraic and Stochastic Non-Vacuity Witnesses

Constructs concrete, non-degenerate semialgebraic and stochastic domain witnesses in dimension
$d = 2$, $m = 2$ over `Real.semialgebraicOMinimalStructure` and an infinite fair-coin product
probability space, jointly instantiating the deterministic and stochastic assumptions and main
convergence theorems of `arXiv:2403.11687v1`.

## Main declarations

- `Papers.arxiv_2403_11687.fairCoinMeasure`, `Papers.arxiv_2403_11687.fairCoinSpace`,
  `Papers.arxiv_2403_11687.coinEval`, `Papers.arxiv_2403_11687.coinSign`: fair-coin probability
  measure on `Bool`, infinite product probability measure on `ℕ → Bool`, coordinate projections,
  and Rademacher $\pm 1$ signs with independence and expectation lemmas.
- `Papers.arxiv_2403_11687.reluSampleG`, `Papers.arxiv_2403_11687.sampleAssLipsel`,
  `Papers.arxiv_2403_11687.sampleAssContlip`, `Papers.arxiv_2403_11687.sampleAssElipGradsel`,
  `Papers.arxiv_2403_11687.sampleAssVariance`: two-dimensional piecewise-linear ReLU contraction
  and upper-level objective with active kinks at the fixed point $w(0) = 0$, paired with a positive
  variance stochastic estimator.
- `Papers.arxiv_2403_11687.nonvacuity_itd_and_aidfp_rates`,
  `Papers.arxiv_2403_11687.nonvacuity_baidfp_and_bitd_rates`,
  `Papers.arxiv_2403_11687.nonvacuity_nsid_alg_rate`: joint non-vacuity instantiations of
  Theorems `th:itdaidrates`, `th:aiditdhgrates`, and `cor:nsidrate` under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Assumptions `ass:lipsel`, `ass:contlip`, `ass:variance`, and `ass:elipgradsel`:
    `sampleAssLipsel`, `sampleAssContlip`, `sampleAssVariance`, and `sampleAssElipGradsel`.
  - Theorems `th:itdaidrates`, `th:aiditdhgrates`, and `cor:nsidrate`:
    `nonvacuity_itd_and_aidfp_rates`, `nonvacuity_baidfp_and_bitd_rates`, and
    `nonvacuity_nsid_alg_rate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Topology
open Real.OMinimalStructure
open scoped RealInnerProductSpace ENNReal

/-! ### Reusable Fair-Coin Infinite Product Probability Space -/

/-- Fair-coin probability measure $\frac{1}{2}\delta_{\mathrm{true}} +
\frac{1}{2}\delta_{\mathrm{false}}$ on `Bool`. -/
noncomputable def fairCoinMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

lemma fairCoinMeasure_def : fairCoinMeasure =
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false := by rfl

instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure where
  measure_univ := by simpa [fairCoinMeasure_def, one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private lemma stronglyMeasurable_bool {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (f : Bool → E) : StronglyMeasurable f := by
  have hfg : f = ({true} : Set Bool).indicator (fun _ ↦ f true) +
      ({false} : Set Bool).indicator (fun _ ↦ f false) := by ext b; cases b <;> simp
  rw [hfg]
  exact (stronglyMeasurable_const.indicator MeasurableSet.of_discrete).add
    (stronglyMeasurable_const.indicator MeasurableSet.of_discrete)

/-- Exact Bochner integral evaluation against `fairCoinMeasure`. -/
theorem integral_fairCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂fairCoinMeasure = (2 : ℝ)⁻¹ • f true + (2 : ℝ)⁻¹ • f false := by
  have h1 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable f ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [fairCoinMeasure_def, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp

/-- Infinite product fair-coin probability measure on `ℕ → Bool`. -/
noncomputable def fairCoinSpace : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure)

lemma fairCoinSpace_def : fairCoinSpace = Measure.infinitePi (fun _ : ℕ ↦ fairCoinMeasure) := by rfl

instance instIsProbabilityMeasureFairCoinSpace : IsProbabilityMeasure fairCoinSpace := by
  rw [fairCoinSpace_def]; infer_instance

/-- Coordinate coin evaluation $\omega \mapsto \omega(n)$ on `ℕ → Bool`. -/
def coinEval (n : ℕ) (ω : ℕ → Bool) : Bool := ω n
lemma coinEval_def (n : ℕ) : coinEval n = fun ω : ℕ → Bool ↦ ω n := by rfl
@[simp] lemma coinEval_apply (n : ℕ) (ω : ℕ → Bool) : coinEval n ω = ω n := by rfl

/-- Rademacher sign $\pm 1$ associated to a Boolean coin outcome. -/
def coinSign (b : Bool) : ℝ := if b then 1 else -1
lemma coinSign_def : coinSign = fun b : Bool ↦ if b then (1 : ℝ) else -1 := by rfl
@[simp] lemma coinSign_true : coinSign true = 1 := by rfl
@[simp] lemma coinSign_false : coinSign false = -1 := by rfl
@[simp] lemma coinSign_sq (b : Bool) : (coinSign b) ^ 2 = 1 := by
  cases b <;> norm_num [coinSign_def]
@[simp] lemma abs_coinSign (b : Bool) : |coinSign b| = 1 := by
  cases b <;> norm_num [coinSign_def]

/-- Each coordinate evaluation `coinEval n` is measurable. -/
theorem measurable_coinEval (n : ℕ) : Measurable (coinEval n) := measurable_pi_apply n

/-- The coordinate evaluations `coinEval n` are mutually independent under `fairCoinSpace`. -/
theorem iIndepFun_coinEval : iIndepFun coinEval fairCoinSpace := by
  rw [fairCoinSpace_def]
  exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ fairCoinMeasure)
    (X := fun _ : ℕ ↦ id) (fun _ ↦ measurable_id)

/-- Each coordinate `coinEval n` has law `fairCoinMeasure` under `fairCoinSpace`. -/
theorem map_coinEval (n : ℕ) : fairCoinSpace.map (coinEval n) = fairCoinMeasure := by
  rw [fairCoinSpace_def, coinEval_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ fairCoinMeasure) n

/-- Bochner expectation of `f (coinEval n ω)` under `fairCoinSpace` reduces to `fairCoinMeasure`. -/
theorem integral_coinEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : Bool → E) :
    ∫ ω, f (coinEval n ω) ∂fairCoinSpace = ∫ b, f b ∂fairCoinMeasure := by
  rw [← map_coinEval n, integral_map (measurable_coinEval n).aemeasurable
    (stronglyMeasurable_bool f).aestronglyMeasurable]

/-- Rademacher sign `coinSign` is centered under `fairCoinMeasure`. -/
theorem integral_coinSign : ∫ b, coinSign b ∂fairCoinMeasure = 0 := by
  rw [integral_fairCoinMeasure]; norm_num

/-- Rademacher sign `coinSign` has unit second moment under `fairCoinMeasure`. -/
theorem integral_coinSign_sq : ∫ b, (coinSign b) ^ 2 ∂fairCoinMeasure = 1 := by
  rw [integral_fairCoinMeasure]; norm_num

/-- Disjoint index blocks of `coinEval` generate independent $\sigma$-algebras. -/
theorem indep_blockSigma_coinEval {S₁ S₂ : Set ℕ} (hdisj : Disjoint S₁ S₂) :
    Indep (TauCeti.Probability.blockSigma coinEval S₁)
      (TauCeti.Probability.blockSigma coinEval S₂) fairCoinSpace :=
  TauCeti.Probability.indep_blockSigma_of_disjoint iIndepFun_coinEval measurable_coinEval hdisj

/-- Functions measurable with respect to disjoint index blocks of `coinEval` are independent. -/
theorem indepFun_of_blockSigma_coinEval {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S₁ S₂ : Set ℕ} (hdisj : Disjoint S₁ S₂) {f₁ : (ℕ → Bool) → α} {f₂ : (ℕ → Bool) → β}
    (hf₁ : Measurable[TauCeti.Probability.blockSigma coinEval S₁] f₁)
    (hf₂ : Measurable[TauCeti.Probability.blockSigma coinEval S₂] f₂) :
    IndepFun f₁ f₂ fairCoinSpace :=
  indep_of_indep_of_le (indep_blockSigma_coinEval hdisj) hf₁.comap_le hf₂.comap_le

/-- Distinctly indexed subfamilies of `coinEval` remain mutually independent. -/
theorem iIndepFun_coinEval_comp {ι : Type*} {φ : ι → ℕ} (hφ : Function.Injective φ) :
    iIndepFun (fun i ↦ coinEval (φ i)) fairCoinSpace :=
  iIndepFun_coinEval.precomp hφ

private lemma measurable_pi_blockSigma_coinEval {ι : Type*} {S : Set ℕ} {φ : ι → ℕ}
    (hφ : ∀ i : ι, φ i ∈ S) :
    Measurable[TauCeti.Probability.blockSigma coinEval S] (fun ω i ↦ coinEval (φ i) ω) :=
  (@measurable_pi_iff (ℕ → Bool) ι (fun _ ↦ Bool)
    (TauCeti.Probability.blockSigma coinEval S) _ _).mpr fun i ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := coinEval) (S := S) (hφ i)

/-! ### Semialgebraic Parameter Box and Nonsmooth ReLU Contraction (`d = 2, m = 2`) -/

/-- Compact convex parameter box $[-1, 1]^2 \subset \mathbb{R}^2$. -/
def sampleLambda : Set (Euc 2) :=
  (eucEquiv 2) ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)
lemma sampleLambda_def :
    sampleLambda = (eucEquiv 2) ⁻¹' (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by rfl
@[simp] lemma mem_sampleLambda_iff {l : Euc 2} :
    l ∈ sampleLambda ↔ ∀ i : Fin 2, -1 ≤ l i ∧ l i ≤ 1 := by
  simp only [sampleLambda_def, mem_preimage, mem_univ_pi, mem_Icc]; rfl

theorem zero_mem_sampleLambda : (0 : Euc 2) ∈ sampleLambda := by simp
theorem nonempty_sampleLambda : sampleLambda.Nonempty := ⟨0, zero_mem_sampleLambda⟩
theorem isClosed_sampleLambda : IsClosed sampleLambda :=
  (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (eucEquiv 2).continuous
theorem isCompact_sampleLambda : IsCompact sampleLambda :=
  (eucEquiv 2).toHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc)
theorem convex_sampleLambda : Convex ℝ sampleLambda :=
  (convex_pi fun _ _ ↦ convex_Icc (-1 : ℝ) 1).linear_preimage (eucEquiv 2).toLinearMap

private lemma isDefinableFun_max_zero {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) :
    D.IsDefinableFun Set.univ (fun x ↦ max (f x) 0) :=
  ((IsDefinableFun.const (IsDefinable.univ D n) (2 : ℝ)⁻¹).mul (hf.add hf.abs)).congr fun x _ ↦ by
    dsimp only; rcases le_total 0 (f x) with ht | ht
    · rw [max_eq_left ht, abs_of_nonneg ht]; ring
    · rw [max_eq_right ht, abs_of_nonpos ht]; ring

private lemma isDefinableEucSumMap_univ {D : Real.OMinimalStructure} {p : ℕ}
    {F : EucSum 2 2 → Euc p} (hcoord : ∀ k : Fin p, D.IsDefinableFun Set.univ
      (fun x : Fin 4 → ℝ ↦ F ((eucSumEquiv 2 2).symm ((eucEquiv 4).symm x)) k)) :
    IsDefinableEucSumMap D (snd2 2 2 ⁻¹' (Set.univ : Set (Euc 2))) F := by
  rw [isDefinableEucSumMap_def, isDefinableEucMap_def]
  have h1 : (eucSumEquiv 2 2) '' (snd2 2 2 ⁻¹' (Set.univ : Set (Euc 2))) = Set.univ := by
    rw [preimage_univ, image_univ]; exact (eucSumEquiv 2 2).surjective.range_eq
  have h2 : (eucEquiv 4) '' (Set.univ : Set (Euc 4)) = Set.univ := by
    rw [image_univ]; exact (eucEquiv 4).surjective.range_eq
  rw [h1, h2, isDefinableMap_iff]
  exact ⟨IsDefinable.univ D 4, fun k ↦ (hcoord k).congr fun _ _ ↦ rfl⟩

@[simp] private lemma eucSum4_fst_apply (x : Fin 4 → ℝ) (i : Fin 2) :
    ((eucSumEquiv 2 2).symm ((eucEquiv 4).symm x)).fst i = x (Fin.castAdd 2 i) := rfl
@[simp] private lemma eucSum4_snd_apply (x : Fin 4 → ℝ) (j : Fin 2) :
    ((eucSumEquiv 2 2).symm ((eucEquiv 4).symm x)).snd j = x (Fin.natAdd 2 j) := rfl

private lemma p4 (D : Real.OMinimalStructure) (i : Fin 4) :
    D.IsDefinableFun Set.univ (fun x : Fin 4 → ℝ ↦ x i) :=
  IsDefinableFun.proj (IsDefinable.univ D 4) i
private lemma c4 (D : Real.OMinimalStructure) (r : ℝ) :
    D.IsDefinableFun Set.univ (fun _ : Fin 4 → ℝ ↦ r) :=
  IsDefinableFun.const (IsDefinable.univ D 4) r

private lemma definable_fst2 (D : Real.OMinimalStructure) :
    IsDefinableEucSumMap D (snd2 2 2 ⁻¹' (Set.univ : Set (Euc 2))) (fst2 2 2) :=
  isDefinableEucSumMap_univ fun k ↦ by
    fin_cases k
    · exact (p4 D 0).congr fun x _ ↦ by simp
    · exact (p4 D 1).congr fun x _ ↦ by simp

private def coordCLM {p : ℕ} (i : Fin p) : Euc p →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (eucEquiv p).toContinuousLinearMap
@[simp] private lemma coordCLM_apply {p : ℕ} (i : Fin p) (u : Euc p) : coordCLM i u = u i := rfl
private lemma abs_coord_le_norm {p : ℕ} (u : Euc p) (i : Fin p) : |u i| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
private lemma norm_single_one {p : ℕ} (i : Fin p) :
    ‖(EuclideanSpace.single i (1 : ℝ) : Euc p)‖ = 1 := by simp

private lemma setSupNorm_selectionDeriv_block₁_le {r p : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (seq : Fin r → EucSum 2 2 → Euc p) (dseq : Fin r → EucSum 2 2 →L[ℝ] Euc p)
    (f : EucSum 2 2 → Euc p) (z : EucSum 2 2)
    (hgen : ∀ (i : Fin r) (u : Euc 2), ‖dseq i (inl2 2 2 u)‖ ≤ q * ‖u‖) :
    setSupNorm (block₁ '' selectionDeriv seq (fun i _ ↦ dseq i) f z) ≤ q := by
  have hconv : Convex ℝ {A : EucSum 2 2 →L[ℝ] Euc p | ‖block₁ A‖ ≤ q} := by
    intro A hA B hB a b ha hb hab
    have hlin : block₁ (a • A + b • B) = a • block₁ A + b • block₁ B := by ext x; simp
    change ‖block₁ (a • A + b • B)‖ ≤ q; rw [hlin]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hA ha)
      (mul_le_mul_of_nonneg_left hB hb)).trans_eq (by rw [← add_mul, hab, one_mul])
  refine setSupNorm_le hq ?_; rintro _ ⟨M, hM, rfl⟩; refine convexHull_min ?_ hconv hM
  rintro _ ⟨i, _, rfl⟩; exact ContinuousLinearMap.opNorm_le_bound _ hq (hgen i)

/-- The two linear selection pieces of `reluSampleG` on `EucSum 2 2`. -/
noncomputable def reluPieceCLM : Fin 2 → EucSum 2 2 →L[ℝ] Euc 2
  | ⟨0, _⟩ => ((2 : ℝ)⁻¹ • ((coordCLM 1).comp (fst2 2 2 + snd2 2 2))).smulRight
      (EuclideanSpace.single 1 1)
  | ⟨1, _⟩ => (2 : ℝ)⁻¹ • (fst2 2 2 + snd2 2 2)

@[simp] lemma reluPieceCLM_zero_apply (z : EucSum 2 2) :
    reluPieceCLM 0 z = ((2 : ℝ)⁻¹ * (z.fst 1 + z.snd 1)) • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i
  · simp [reluPieceCLM]
  · simp [reluPieceCLM]; ring
@[simp] lemma reluPieceCLM_one_apply (z : EucSum 2 2) :
    reluPieceCLM 1 z = (2 : ℝ)⁻¹ • (z.fst + z.snd) := by rfl

/-- The two linear pieces of `reluSampleG` have distinct derivatives. -/
theorem reluPieceCLM_zero_ne_one : reluPieceCLM 0 ≠ reluPieceCLM 1 := fun h ↦ by
  have happ := congrArg (fun L : EucSum 2 2 →L[ℝ] Euc 2 ↦
    L (inl2 2 2 (EuclideanSpace.single 0 1)) 0) h
  norm_num [reluPieceCLM] at happ

/-- Nonsmooth piecewise-linear ReLU contraction
$G(u, \lambda) = (\frac{1}{2}\max(u_0 + \lambda_0, 0), \frac{1}{2}(u_1 + \lambda_1))$. -/
noncomputable def reluSampleG (z : EucSum 2 2) : Euc 2 :=
  ((2 : ℝ)⁻¹ * max (z.fst 0 + z.snd 0) 0) • EuclideanSpace.single 0 1 +
    ((2 : ℝ)⁻¹ * (z.fst 1 + z.snd 1)) • EuclideanSpace.single 1 1

lemma reluSampleG_def : reluSampleG = fun z : EucSum 2 2 ↦
    ((2 : ℝ)⁻¹ * max (z.fst 0 + z.snd 0) 0) • EuclideanSpace.single 0 1 +
      ((2 : ℝ)⁻¹ * (z.fst 1 + z.snd 1)) • EuclideanSpace.single 1 1 := by rfl
@[simp] lemma reluSampleG_apply (z : EucSum 2 2) : reluSampleG z =
    ((2 : ℝ)⁻¹ * max (z.fst 0 + z.snd 0) 0) • EuclideanSpace.single 0 1 +
      ((2 : ℝ)⁻¹ * (z.fst 1 + z.snd 1)) • EuclideanSpace.single 1 1 := by rfl

private lemma reluSampleG_eq_piece_zero {z : EucSum 2 2} (h : z.fst 0 + z.snd 0 ≤ 0) :
    reluPieceCLM 0 z = reluSampleG z := by
  rw [reluSampleG_apply, reluPieceCLM_zero_apply, max_eq_right h, mul_zero, zero_smul, zero_add]

private lemma reluSampleG_eq_piece_one {z : EucSum 2 2} (h : 0 ≤ z.fst 0 + z.snd 0) :
    reluPieceCLM 1 z = reluSampleG z := by
  ext i; fin_cases i
  · simp [reluSampleG_apply, max_eq_left h]; ring
  · simp; ring

/-- Both pieces `0` and `1` of `reluSampleG` are simultaneously active at the origin `0`. -/
theorem activeIndices_reluSampleG_zero :
    activeIndices (fun i z ↦ reluPieceCLM i z) reluSampleG 0 = Finset.univ := by
  ext i; fin_cases i
  · simp [reluSampleG_eq_piece_zero (by simp : (0 : EucSum 2 2).fst 0 + (0 : EucSum 2 2).snd 0 ≤ 0)]
  · simp [reluSampleG_eq_piece_one (by simp : 0 ≤ (0 : EucSum 2 2).fst 0 + (0 : EucSum 2 2).snd 0)]

private lemma isSelection_reluSampleG :
    IsContinuousSelection (snd2 2 2 ⁻¹' (Set.univ : Set (Euc 2)))
      (fun i z ↦ reluPieceCLM i z) reluSampleG := by
  refine ⟨?_, fun z _ ↦ (le_total (z.fst 0 + z.snd 0) 0).elim
    (fun h ↦ ⟨0, reluSampleG_eq_piece_zero h⟩) (fun h ↦ ⟨1, reluSampleG_eq_piece_one h⟩)⟩
  rw [reluSampleG_def]
  have hc0 := ((coordCLM 0).comp (fst2 2 2)).continuous.add
    ((coordCLM 0).comp (snd2 2 2)).continuous
  have hc1 := ((coordCLM 1).comp (fst2 2 2)).continuous.add
    ((coordCLM 1).comp (snd2 2 2)).continuous
  exact (((continuous_const.mul (hc0.max continuous_const)).smul continuous_const).add
    ((continuous_const.mul hc1).smul continuous_const)).continuousOn

private lemma definable_reluSampleG (D : Real.OMinimalStructure) :
    IsDefinableEucSumMap D (snd2 2 2 ⁻¹' (Set.univ : Set (Euc 2))) reluSampleG :=
  isDefinableEucSumMap_univ fun k ↦ by
    fin_cases k
    · exact ((c4 D 2⁻¹).mul (isDefinableFun_max_zero ((p4 D 0).add (p4 D 2)))).congr
        fun x _ ↦ by simp [reluSampleG_apply]
    · exact ((c4 D 2⁻¹).mul ((p4 D 1).add (p4 D 3))).congr fun x _ ↦ by simp [reluSampleG_apply]

private lemma definable_reluPieceCLM (D : Real.OMinimalStructure) (i : Fin 2) :
    IsDefinableEucSumMap D (snd2 2 2 ⁻¹' (Set.univ : Set (Euc 2))) (fun z ↦ reluPieceCLM i z) := by
  fin_cases i <;> refine isDefinableEucSumMap_univ fun k ↦ ?_ <;> fin_cases k
  · exact (c4 D 0).congr fun x _ ↦ by simp
  · exact ((c4 D 2⁻¹).mul ((p4 D 1).add (p4 D 3))).congr fun x _ ↦ by simp
  · exact ((c4 D 2⁻¹).mul ((p4 D 0).add (p4 D 2))).congr fun x _ ↦ by simp; ring
  · exact ((c4 D 2⁻¹).mul ((p4 D 1).add (p4 D 3))).congr fun x _ ↦ by simp; ring

private lemma contractive_reluSampleG (u l : Euc 2) :
    setSupNorm (block₁ '' selectionDeriv (fun i z ↦ reluPieceCLM i z)
      (fun i _ ↦ reluPieceCLM i) reluSampleG (pair2 u l)) ≤ (2 : ℝ)⁻¹ :=
  setSupNorm_selectionDeriv_block₁_le (by positivity) _ _ _ _ fun i x ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, inl2_apply, reluPieceCLM_zero_apply, WithLp.toLp_fst,
        WithLp.toLp_snd, PiLp.zero_apply, add_zero, norm_smul, norm_single_one, mul_one,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
      exact mul_le_mul_of_nonneg_left (abs_coord_le_norm x 1) (by positivity)
    · simp only [Fin.mk_one, inl2_apply, reluPieceCLM_one_apply, WithLp.toLp_fst, WithLp.toLp_snd,
        add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
        le_refl]

private noncomputable def reluDerivSel (z : EucSum 2 2) : EucSum 2 2 →L[ℝ] Euc 2 :=
  if z.fst 0 + z.snd 0 ≤ 0 then reluPieceCLM 0 else reluPieceCLM 1

private lemma reluDerivSel_mem (z : EucSum 2 2) :
    reluDerivSel z ∈ selectionDeriv (fun i w ↦ reluPieceCLM i w)
      (fun i _ ↦ reluPieceCLM i) reluSampleG z := by
  dsimp only [reluDerivSel]; split_ifs with h
  · exact mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr (reluSampleG_eq_piece_zero h))
  · exact mem_selectionDeriv_of_mem (i := 1)
      (mem_activeIndices.mpr (reluSampleG_eq_piece_one (le_of_not_ge h)))

private lemma measurable_reluDerivSel_pair2 :
    Measurable (fun p : Euc 2 × Euc 2 ↦ reluDerivSel (pair2 p.1 p.2)) :=
  Measurable.ite (isClosed_le (((coordCLM 0).continuous.comp continuous_fst).add
    ((coordCLM 0).continuous.comp continuous_snd)) continuous_const).measurableSet
    measurable_const measurable_const

/-! ### Semialgebraic Contraction, Bilevel Objective, and Stochastic Variance Witnesses -/

/-- Genuine 2D nonsmooth semialgebraic contraction witness (`AssLipsel`) with contraction factor
$q = 1/2$ and active ReLU kink at the fixed point $w(0) = 0$. -/
@[expose] noncomputable def sampleAssLipsel :
    AssLipsel Real.semialgebraicOMinimalStructure 2 2 2 :=
  { openLambda := Set.univ, Λ := sampleLambda, isOpen_O := isOpen_univ, subset_O := subset_univ _,
    nonempty_Λ := nonempty_sampleLambda, isClosed_Λ := isClosed_sampleLambda,
    convex_Λ := convex_sampleLambda, phiSeq := fun i z ↦ reluPieceCLM i z,
    phiDerivSeq := fun i _ ↦ reluPieceCLM i, phi := reluSampleG, L := 0, q := (2 : ℝ)⁻¹,
    L_nonneg := le_rfl, q_nonneg := by positivity, q_lt_one := by norm_num,
    definable_Φ := by exact definable_reluSampleG _,
    definable_Φ_seq := by exact definable_reluPieceCLM _,
    isSelection := by exact isSelection_reluSampleG,
    hasFDerivAt := fun i _ _ ↦ (reluPieceCLM i).hasFDerivAt,
    lip_deriv := fun _ _ _ _ _ ↦ by simp,
    contractive := fun u l _ ↦ by exact contractive_reluSampleG u l }

/-- Fixed point of `sampleAssLipsel` at $\lambda = 0$ is $w(0) = 0$. -/
@[simp] theorem sampleAssLipsel_fixedPointSol_zero : sampleAssLipsel.fixedPointSol 0 = 0 :=
  sampleAssLipsel.fixedPointSol_eq_of_eq (l := 0) (u := 0) (mem_univ 0) (by
    ext i; fin_cases i <;> simp [sampleAssLipsel, reluSampleG_apply])

/-- At $\lambda = 0$, the fixed point $w(0) = 0$ sits directly on the nonsmooth kink of
`sampleAssLipsel` with both distinct pieces active. -/
theorem card_activeIndices_sampleAssLipsel_zero :
    (activeIndices sampleAssLipsel.phiSeq sampleAssLipsel.phi
      (pair2 (sampleAssLipsel.fixedPointSol 0) 0)).card = 2 := by
  have hp : pair2 (sampleAssLipsel.fixedPointSol 0) 0 = (0 : EucSum 2 2) := by
    rw [sampleAssLipsel_fixedPointSol_zero]; exact WithLp.ofLp_injective 2 rfl
  rw [hp]; change (activeIndices (fun i z ↦ reluPieceCLM i z) reluSampleG 0).card = 2
  rw [activeIndices_reluSampleG_zero]; simp

/-- Genuine 2D composite nonsmooth semialgebraic contraction witness (`AssContlip`) with
$T(u, \lambda) = u$, $G = \mathrm{reluSampleG}$, $q_T = 1$, $q_G = 1/2$, and $q = 1/2$. -/
noncomputable def sampleAssContlip :
    AssContlip Real.semialgebraicOMinimalStructure 2 2 1 2 :=
  { openLambda := Set.univ, Λ := sampleLambda, isOpen_O := isOpen_univ, subset_O := subset_univ _,
    nonempty_Λ := nonempty_sampleLambda, isClosed_Λ := isClosed_sampleLambda,
    convex_Λ := convex_sampleLambda, tSeq := fun _ ↦ fst2 2 2, tDerivSeq := fun _ _ ↦ fst2 2 2,
    tMap := fst2 2 2, tDerivSel := fun _ ↦ fst2 2 2, gSeq := fun i z ↦ reluPieceCLM i z,
    gDerivSeq := fun i _ ↦ reluPieceCLM i, gMap := reluSampleG, gDerivSel := reluDerivSel,
    lipT := 0, lipG := 0, contrT := 1, contrG := (2 : ℝ)⁻¹, lipT_nonneg := le_rfl,
    lipG_nonneg := le_rfl, contrT_nonneg := zero_le_one, contrG_nonneg := by positivity,
    contrT_le_one := le_rfl, contrG_le_one := by norm_num, contr_strict := Or.inr (by norm_num),
    definable_T := definable_fst2 _, definable_tSeq := fun _ ↦ definable_fst2 _,
    isSelection_T := ⟨(fst2 2 2).continuous.continuousOn, fun _ _ ↦ ⟨0, rfl⟩⟩,
    hasFDerivAt_T := fun _ _ _ ↦ (fst2 2 2).hasFDerivAt, lip_deriv_T := fun _ _ _ _ _ ↦ by simp,
    tDerivSel_mem := fun _ _ ↦ mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr rfl),
    measurable_tDerivSel := measurable_const, definable_G := definable_reluSampleG _,
    definable_gSeq := definable_reluPieceCLM _, isSelection_G := isSelection_reluSampleG,
    hasFDerivAt_G := fun i _ _ ↦ (reluPieceCLM i).hasFDerivAt,
    lip_deriv_G := fun _ _ _ _ _ ↦ by simp, gDerivSel_mem := fun z _ ↦ reluDerivSel_mem z,
    measurable_gDerivSel := measurable_reluDerivSel_pair2,
    contractive_T := fun _ _ _ ↦ setSupNorm_selectionDeriv_block₁_le zero_le_one _ _ _ _
      fun _ x ↦ by simp,
    contractive_G := fun u l _ ↦ contractive_reluSampleG u l }

@[simp] theorem sampleAssContlip_openLambda : sampleAssContlip.openLambda = Set.univ := by rfl
@[simp] theorem sampleAssContlip_Λ : sampleAssContlip.Λ = sampleLambda := by rfl
@[simp] theorem sampleAssContlip_q : sampleAssContlip.q = (2 : ℝ)⁻¹ := by
  simp [AssContlip.q_def, sampleAssContlip]
@[simp] theorem sampleAssContlip_fixedPointSol_zero : sampleAssContlip.fixedPointSol 0 = 0 :=
  sampleAssContlip.fixedPointSol_eq_of_eq (l := 0) (u := 0) (by simp) (by
    ext i; fin_cases i <;> simp [AssContlip.phi_def, sampleAssContlip, reluSampleG_apply])

private noncomputable def sampleEPieceCLM : Fin 2 → EucSum 2 2 →L[ℝ] Euc 1
  | ⟨0, _⟩ => ((2 : ℝ)⁻¹ • (coordCLM 1).comp (fst2 2 2) + (coordCLM 0).comp (snd2 2 2)).smulRight
      (EuclideanSpace.single 0 1)
  | ⟨1, _⟩ => ((coordCLM 0).comp (fst2 2 2) + (2 : ℝ)⁻¹ • (coordCLM 1).comp (fst2 2 2) +
      (coordCLM 0).comp (snd2 2 2)).smulRight (EuclideanSpace.single 0 1)

@[simp] private lemma sampleEPieceCLM_zero_apply (z : EucSum 2 2) :
    sampleEPieceCLM 0 z = ((2 : ℝ)⁻¹ * z.fst 1 + z.snd 0) • EuclideanSpace.single 0 1 := by
  ext k; fin_cases k; simp [sampleEPieceCLM]
@[simp] private lemma sampleEPieceCLM_one_apply (z : EucSum 2 2) : sampleEPieceCLM 1 z =
    (z.fst 0 + (2 : ℝ)⁻¹ * z.fst 1 + z.snd 0) • EuclideanSpace.single 0 1 := by
  ext k; fin_cases k; simp [sampleEPieceCLM]

private noncomputable def sampleEMap (z : EucSum 2 2) : Euc 1 :=
  (max (z.fst 0) 0 + (2 : ℝ)⁻¹ * z.fst 1 + z.snd 0) • EuclideanSpace.single 0 1
private lemma sampleEMap_eq_piece_zero {z : EucSum 2 2} (h : z.fst 0 ≤ 0) :
    sampleEPieceCLM 0 z = sampleEMap z := by simp [sampleEMap, max_eq_right h]
private lemma sampleEMap_eq_piece_one {z : EucSum 2 2} (h : 0 ≤ z.fst 0) :
    sampleEPieceCLM 1 z = sampleEMap z := by simp [sampleEMap, max_eq_left h]

/-- Genuine 2-piece ReLU upper-level objective witness (`AssElipGradsel`) with
$E(w, \lambda) = (\max(w_0, 0) + \frac{1}{2} w_1 + \lambda_0) e_0$ and active kink at $w_0 = 0$. -/
noncomputable def sampleAssElipGradsel :
    AssElipGradsel Real.semialgebraicOMinimalStructure 2 2 2 Set.univ where
  eSeq i z := sampleEPieceCLM i z
  eDerivSeq i _ := sampleEPieceCLM i
  eMap := sampleEMap
  lipE := 0
  lipE_nonneg := le_rfl
  definable_E := isDefinableEucSumMap_univ fun k ↦ by
    fin_cases k
    exact (((isDefinableFun_max_zero (p4 _ 0)).add ((c4 _ 2⁻¹).mul (p4 _ 1))).add (p4 _ 2)).congr
      fun x _ ↦ by simp [sampleEMap]
  definable_E_seq i := by
    fin_cases i <;> refine isDefinableEucSumMap_univ fun k ↦ ?_ <;> fin_cases k
    · exact (((c4 _ 2⁻¹).mul (p4 _ 1)).add (p4 _ 2)).congr fun x _ ↦ by simp
    · exact (((p4 _ 0).add ((c4 _ 2⁻¹).mul (p4 _ 1))).add (p4 _ 2)).congr fun x _ ↦ by simp
  isSelection := ⟨(((((coordCLM 0).comp (fst2 2 2)).continuous.max continuous_const).add
      (continuous_const.mul ((coordCLM 1).comp (fst2 2 2)).continuous)).add
      ((coordCLM 0).comp (snd2 2 2)).continuous).smul continuous_const |>.continuousOn,
    fun z _ ↦ (le_total (z.fst 0) 0).elim (fun h ↦ ⟨0, sampleEMap_eq_piece_zero h⟩)
      (fun h ↦ ⟨1, sampleEMap_eq_piece_one h⟩)⟩
  hasFDerivAt i _ _ := (sampleEPieceCLM i).hasFDerivAt
  lip_deriv _ _ _ _ _ := by simp

@[simp] theorem sampleAssElipGradsel_eMap_apply (z : EucSum 2 2) :
    sampleAssElipGradsel.eMap z =
      (max (z.fst 0) 0 + (2 : ℝ)⁻¹ * z.fst 1 + z.snd 0) • EuclideanSpace.single 0 1 := by rfl

/-- Both upper-level ReLU pieces are active at $(w(0), 0) = (0, 0)$. -/
theorem card_activeIndices_sampleAssElipGradsel_zero :
    (activeIndices sampleAssElipGradsel.eSeq sampleAssElipGradsel.eMap 0).card = 2 := by
  have huniv : activeIndices sampleAssElipGradsel.eSeq sampleAssElipGradsel.eMap 0 =
      Finset.univ := by
    ext i; fin_cases i
    · simp [sampleAssElipGradsel, sampleEMap_eq_piece_zero (by simp : (0 : EucSum 2 2).fst 0 ≤ 0)]
    · simp [sampleAssElipGradsel, sampleEMap_eq_piece_one (by simp : 0 ≤ (0 : EucSum 2 2).fst 0)]
  rw [huniv]; simp

/-- Uniform bound $\lVert \D{E,1}(w, \lambda) \rVert_{\sup} \le 3/2$ across all $w, \lambda$. -/
theorem setSupNorm_sampleAssElipGradsel_DE₁_le (w l : Euc 2) :
    setSupNorm (sampleAssElipGradsel.DE₁ w l) ≤ 3 / 2 := by
  change setSupNorm (block₁ '' sampleAssElipGradsel.DE w l) ≤ 3 / 2; rw [AssElipGradsel.DE_def]
  exact setSupNorm_selectionDeriv_block₁_le (dseq := sampleEPieceCLM) (by positivity) _ _ _
    fun i u ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, inl2_apply, sampleEPieceCLM_zero_apply, WithLp.toLp_fst,
          WithLp.toLp_snd, PiLp.zero_apply, add_zero, norm_smul, norm_single_one, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
        linarith [abs_coord_le_norm u 1, norm_nonneg u]
      · simp only [Fin.mk_one, inl2_apply, sampleEPieceCLM_one_apply, WithLp.toLp_fst,
          WithLp.toLp_snd, PiLp.zero_apply, add_zero, norm_smul, norm_single_one, mul_one,
          Real.norm_eq_abs]
        calc |u 0 + 2⁻¹ * u 1|
            ≤ |u 0| + |2⁻¹ * u 1| := abs_add_le _ _
          _ = |u 0| + 2⁻¹ * |u 1| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
          _ ≤ ‖u‖ + 2⁻¹ * ‖u‖ := add_le_add (abs_coord_le_norm u 0)
              (mul_le_mul_of_nonneg_left (abs_coord_le_norm u 1) (by positivity))
          _ = 3 / 2 * ‖u‖ := by ring

/-- Measurable conservative-derivative selection for `sampleAssElipGradsel`. -/
noncomputable def sampleEDerivSel (z : EucSum 2 2) : EucSum 2 2 →L[ℝ] Euc 1 :=
  if z.fst 0 ≤ 0 then sampleEPieceCLM 0 else sampleEPieceCLM 1

theorem sampleEDerivSel_mem (u l : Euc 2) :
    sampleEDerivSel (pair2 u l) ∈ sampleAssElipGradsel.DE u l := by
  rw [AssElipGradsel.DE_def]; dsimp only [sampleEDerivSel, sampleAssElipGradsel]; split_ifs with h
  · exact mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr (sampleEMap_eq_piece_zero h))
  · exact mem_selectionDeriv_of_mem (i := 1)
      (mem_activeIndices.mpr (sampleEMap_eq_piece_one (le_of_not_ge h)))

theorem measurable_sampleEDerivSel_pair2 :
    Measurable (fun p : Euc 2 × Euc 2 ↦ sampleEDerivSel (pair2 p.1 p.2)) :=
  Measurable.ite
    (isClosed_le ((coordCLM 0).continuous.comp continuous_fst) continuous_const).measurableSet
    measurable_const measurable_const

private noncomputable def sampleTHat (b : Bool) (z : EucSum 2 2) : Euc 2 :=
  z.fst + coinSign b • EuclideanSpace.single 0 1

private lemma unbiased_sampleTHat (u l : Euc 2) :
    ∫ ω, sampleTHat (coinEval 0 ω) (pair2 u l) ∂fairCoinSpace = u := by
  rw [integral_coinEval 0 (fun b ↦ sampleTHat b (pair2 u l)), integral_fairCoinMeasure]
  ext i; simp [sampleTHat]; ring

private lemma vecVar_sampleTHat_eq_one (u l : Euc 2) :
    vecVar fairCoinSpace (fun ω ↦ sampleTHat (coinEval 0 ω) (pair2 u l)) = 1 := by
  rw [vecVar_def, unbiased_sampleTHat]
  have hnorm : ∀ ω : ℕ → Bool,
      ‖sampleTHat (coinEval 0 ω) (pair2 u l) - u‖ ^ 2 = (1 : ℝ) := fun ω ↦ by
    simp [sampleTHat, norm_smul, Real.norm_eq_abs]
  simp_rw [hnorm]; simp [probReal_univ]

/-- Genuine positive-variance stochastic estimator witness (`AssVariance`) on `fairCoinSpace`
with $\hat{T}_b(u, \lambda) = u + \mathrm{sign}(b) e_0$. -/
noncomputable def sampleAssVariance :
    AssVariance sampleAssContlip fairCoinSpace (coinEval 0) :=
  { tHat := sampleTHat,
    DT_hat := fun b ↦ selectionDeriv (fun _ : Fin 1 ↦ sampleTHat b)
      (fun _ _ ↦ fst2 2 2) (sampleTHat b),
    tHatDeriv := fun _ _ ↦ fst2 2 2,
    isConservativeDeriv_tHat := fun b ↦
      isConservativeDeriv_selectionDeriv (isOpen_snd2_preimage sampleAssContlip.isOpen_O)
        ⟨((fst2 2 2).continuous.add continuous_const).continuousOn, fun _ _ ↦ ⟨0, rfl⟩⟩
        (fun _ _ _ ↦ (fst2 2 2).hasFDerivAt.add_const
          (coinSign b • (EuclideanSpace.single 0 1 : Euc 2)))
        (fun _ ↦ continuousOn_const),
    tHatDeriv_mem := fun _ _ _ ↦ mem_selectionDeriv_of_mem (i := 0) (mem_activeIndices.mpr rfl),
    sigma1 := 1, sigma2 := 0, sigmaDeriv1 := 0, sigmaDeriv2 := 0,
    sigma1_nonneg := zero_le_one, sigma2_nonneg := le_rfl,
    sigmaDeriv1_nonneg := le_rfl, sigmaDeriv2_nonneg := le_rfl,
    measurable_ξ := measurable_coinEval 0,
    measurable_tHat := (measurable_fst.comp measurable_snd).add
      (((Measurable.of_discrete (f := coinSign)).comp measurable_fst).smul_const _),
    measurable_tHatDeriv := measurable_const,
    memLp_tHat := fun u _ ↦
      MemLp.of_bound (measurable_const.add (((Measurable.of_discrete (f := coinSign)).comp
        (measurable_coinEval 0)).smul_const _)).aestronglyMeasurable (‖u‖ + 1)
        (ae_of_all _ fun ω ↦ (norm_add_le _ _).trans_eq (by simp [norm_smul, Real.norm_eq_abs])),
    memLp_tHatDeriv := fun _ _ ↦ memLp_const _,
    unbiased_tHat := fun u l _ ↦ by simpa [sampleAssContlip] using unbiased_sampleTHat u l,
    unbiased_tHatDeriv := fun _ _ _ ↦ by simp [sampleAssContlip, probReal_univ],
    var_tHat := fun u l _ ↦ by rw [vecVar_sampleTHat_eq_one]; simp,
    var_tHatDeriv₁ := fun _ _ _ ↦ by simp [vecVar_def, probReal_univ],
    var_tHatDeriv₂ := fun _ _ _ ↦ by simp [vecVar_def, probReal_univ] }

/-- Strictly positive estimator variance $\mathrm{Var}[\hat{T}_{\xi_0}(0, 0)] = 1 > 0$. -/
theorem vecVar_sampleAssVariance_zero :
    vecVar fairCoinSpace (fun ω ↦ sampleAssVariance.tHat (coinEval 0 ω) (pair2 0 0)) = 1 :=
  vecVar_sampleTHat_eq_one 0 0

/-! ### Joint Non-Vacuity Instantiation Theorems -/

/-- **Non-Vacuity of Theorem `th:itdaidrates`**: Joint instantiation of
`AssLipsel.itd_and_aidfp_rates` on `sampleAssLipsel` at $\lambda = 0 \in \Lambda$ and initial
iterate $w_0 = e_0$ with nonzero initial error $\lVert w_0 - w(0)\rVert = 1$ and active nonsmooth
kink $|I_\Phi(w(0), 0)| = 2$. -/
theorem nonvacuity_itd_and_aidfp_rates :
    let P := sampleAssLipsel
    let l : Euc 2 := 0
    let w₀ : Euc 2 := EuclideanSpace.single 0 1
    let wStar := P.fixedPointSol l
    let B_l := setSupNorm (P.DPhi₂ wStar l)
    let M_l := localJumpConstant P.phiSeq P.phiDerivSeq P.phi (pair2 wStar l)
    let Δ : ℕ → ℝ := fun i ↦ ‖P.itdIterate w₀ l i - wStar‖
    l ∈ P.Λ ∧ ‖w₀ - wStar‖ = 1 ∧ (activeIndices P.phiSeq P.phi (pair2 wStar l)).card = 2 ∧
    ∃ R_l > 0,
      (∀ t : ℕ,
        let δBar : ℝ := (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, (if R_l < Δ i then (1 : ℝ) else 0)
        excess (P.itdDeriv w₀ l t) (P.fixConservativeDeriv l) ≤
          (B_l / (1 - P.q)) * P.q ^ t + ((B_l + 1) / (1 - P.q)) *
            (P.L + (M_l / R_l) * δBar) * Δ 0 * (t : ℝ) * P.q ^ (t - 1)) ∧
      (∀ (wSeq : ℕ → Euc 2) (t k : ℕ),
        let Δ_t := ‖wSeq t - wStar‖
        excess (P.aidfpDeriv (wSeq t) l k) (P.fixConservativeDeriv l) ≤
          (B_l / (1 - P.q)) * P.q ^ k + ((B_l + 1) / (1 - P.q)) *
            (P.L + (M_l / R_l) * (if R_l < Δ_t then 1 else 0)) *
            ((1 - P.q ^ k) / (1 - P.q)) * Δ_t) ∧
      ((∀ t : ℕ, Δ (t + 1) ≤ P.q * Δ t) ∧ (∀ t : ℕ, Δ t ≤ P.q ^ t * Δ 0) ∧
       ∃ τ : ℕ, (∀ t : ℕ, (if R_l < Δ t then (1 : ℝ) else 0) = if t < τ then 1 else 0) ∧
         (∀ t : ℕ, (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, (if R_l < Δ i then (1 : ℝ) else 0) ≤ 1) ∧
         (∀ t ≥ 1, (if R_l < Δ t then (1 : ℝ) else 0) ≤
           (t : ℝ)⁻¹ * ∑ i ∈ Finset.range t, (if R_l < Δ i then (1 : ℝ) else 0))) := by
  dsimp only; have hlΛ : (0 : Euc 2) ∈ sampleAssLipsel.Λ := zero_mem_sampleLambda
  obtain ⟨R_l, hR_pos, hitd, haid, hthr⟩ :=
    sampleAssLipsel.itd_and_aidfp_rates (sampleAssLipsel.subset_O hlΛ)
  refine ⟨hlΛ, ?_, card_activeIndices_sampleAssLipsel_zero, R_l, hR_pos,
    fun t ↦ hitd (EuclideanSpace.single 0 1) t, haid, hthr (EuclideanSpace.single 0 1)⟩
  rw [sampleAssLipsel_fixedPointSol_zero, sub_zero, norm_single_one]

/-- **Non-Vacuity of Theorem `th:aiditdhgrates`**: Joint instantiation of
`baidfp_and_bitd_rates` on `sampleAssLipsel` and `sampleAssElipGradsel` at $\lambda = 0 \in \Lambda$
and $w_0 = e_0$, where both lower- and upper-level kinks are active at $(w(0), 0)$. -/
theorem nonvacuity_baidfp_and_bitd_rates :
    let l : Euc 2 := 0
    let w₀ : Euc 2 := EuclideanSpace.single 0 1
    let wStar := sampleAssLipsel.fixedPointSol l
    let κ := (1 - sampleAssLipsel.q)⁻¹
    l ∈ sampleAssLipsel.Λ ∧ ‖w₀ - wStar‖ = 1 ∧
    (activeIndices sampleAssElipGradsel.eSeq sampleAssElipGradsel.eMap (pair2 wStar l)).card = 2 ∧
    (∃ M₁ ≥ 0, ∀ t k : ℕ,
      let Δ_t := ‖sampleAssLipsel.itdIterate w₀ l t - wStar‖
      excess (baidfpDeriv sampleAssLipsel sampleAssElipGradsel
          (sampleAssLipsel.itdIterate w₀ l t) l k)
        (bilevelFixDeriv sampleAssLipsel sampleAssElipGradsel l) ≤
        M₁ * (κ * Real.exp (-(k : ℝ) / κ) + κ ^ 2 * Δ_t)) ∧
    (∃ M₂ ≥ 0, ∀ t ≥ 1,
      excess (bitdDeriv sampleAssLipsel sampleAssElipGradsel w₀ l t)
        (bilevelFixDeriv sampleAssLipsel sampleAssElipGradsel l) ≤
        M₂ * (κ * (t : ℝ) * Real.exp (-(t : ℝ) / κ))) := by
  dsimp only; have hlΛ : (0 : Euc 2) ∈ sampleAssLipsel.Λ := zero_mem_sampleLambda
  obtain ⟨hbaid, _, hbitd⟩ :=
    baidfp_and_bitd_rates sampleAssLipsel sampleAssElipGradsel (sampleAssLipsel.subset_O hlΛ)
      (EuclideanSpace.single 0 1)
  have hnorm : ‖(EuclideanSpace.single 0 1 : Euc 2) - sampleAssLipsel.fixedPointSol 0‖ = 1 := by
    rw [sampleAssLipsel_fixedPointSol_zero, sub_zero, norm_single_one]
  have hp : pair2 (sampleAssLipsel.fixedPointSol 0) 0 = (0 : EucSum 2 2) := by
    rw [sampleAssLipsel_fixedPointSol_zero]; exact WithLp.ofLp_injective 2 rfl
  exact ⟨hlΛ, hnorm, hp ▸ card_activeIndices_sampleAssElipGradsel_zero, hbaid, hbitd⟩

/-- **Non-Vacuity of Theorem `cor:nsidrate`**: Joint instantiation of `nsid_alg_rate` on
`sampleAssVariance` over `fairCoinSpace` at $\lambda = 0 \in \Lambda$, with positive estimator
variance, genuinely random inner sequence $w_t(\omega) = (t + 1)^{-1/2}\mathrm{sign}(\omega(4t+4))
e_0$, nonzero target $y \equiv e_0$, and disjoint coin streams $\xi^{(1)}, \xi^{(2)}$, yielding an
explicit sample budget achieving MSE at most $\varepsilon$ for all $\varepsilon > 0$. -/
theorem nonvacuity_nsid_alg_rate :
    let l : Euc 2 := 0
    let wSeq : ℕ → (ℕ → Bool) → Euc 2 := fun t ω ↦
      (((t : ℝ) + 1)⁻¹).sqrt • (coinSign (coinEval (4 * t + 4) ω) • EuclideanSpace.single 0 1)
    let y : (ℕ → Bool) → Euc 2 := fun _ ↦ EuclideanSpace.single 0 1
    let β : ℝ := 2 / (1 - sampleAssContlip.q ^ 2)
    let γ : ℝ := 2 * (1 + 2 * sampleAssVariance.sigmaDeriv1 / (1 - sampleAssContlip.q) ^ 2) /
      (1 - sampleAssContlip.q ^ 2)
    let η : ℕ → ℝ := fun j ↦ β / (γ + j)
    let ξ₁ : ∀ J : ℕ, Fin J → (ℕ → Bool) → Bool := fun _ j ω ↦ coinEval (4 * j.1 + 2) ω
    let ξ₂ : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ coinEval (4 * i + 3) ω
    l ∈ sampleAssContlip.Λ ∧
    vecVar fairCoinSpace (fun ω ↦ sampleAssVariance.tHat (coinEval 0 ω) (pair2 0 0)) = 1 ∧
    (∀ t : ℕ, ∫ ω, ‖wSeq t ω - sampleAssContlip.fixedPointSol l‖ ^ 2 ∂fairCoinSpace =
      ((t : ℝ) + 1)⁻¹) ∧
    ∀ {ε : ℝ}, 0 < ε → ∃ t ≥ 1,
      let est := fun ω ↦ nsidOutput sampleAssContlip sampleAssVariance.tHat
        sampleAssVariance.tHatDeriv l (wSeq t ω) (y ω) η
        (fun j ↦ ξ₁ t j ω) (fun i ↦ ξ₂ i ω) t
      Integrable (fun ω ↦ excess ({est ω} : Set (Euc 2))
        ((fun X : Euc 2 →L[ℝ] Euc 2 ↦ X.adjoint (y ω)) ''
          sampleAssContlip.impConservativeDeriv l) ^ 2) fairCoinSpace ∧
      ∫ ω, excess ({est ω} : Set (Euc 2))
        ((fun X : Euc 2 →L[ℝ] Euc 2 ↦ X.adjoint (y ω)) ''
          sampleAssContlip.impConservativeDeriv l) ^ 2 ∂fairCoinSpace ≤ ε := by
  dsimp only
  let wSeq : ℕ → (ℕ → Bool) → Euc 2 := fun t ω ↦
    (((t : ℝ) + 1)⁻¹).sqrt • (coinSign (coinEval (4 * t + 4) ω) • EuclideanSpace.single 0 1)
  let y : (ℕ → Bool) → Euc 2 := fun _ ↦ EuclideanSpace.single 0 1
  have hlΛ : (0 : Euc 2) ∈ sampleAssContlip.Λ := by simp
  have hrho_rate : ∀ t : ℕ, 1 ≤ t →
      ((t : ℝ) + 1)⁻¹ ≤ 1 * (1 - sampleAssContlip.q)⁻¹ ^ (1 : ℝ) / t := fun t ht ↦ by
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [sampleAssContlip_q]; norm_num
    exact (inv_anti₀ ht_pos (by linarith)).trans
      ((one_div (t : ℝ)).symm.trans_le (div_le_div_of_nonneg_right (by norm_num) ht_pos.le))
  have hw_meas : ∀ t : ℕ, Measurable (wSeq t) := fun t ↦
    Measurable.const_smul (Measurable.smul_const
      ((Measurable.of_discrete (f := coinSign)).comp (measurable_coinEval (4 * t + 4)))
      (EuclideanSpace.single 0 1 : Euc 2)) (((t : ℝ) + 1)⁻¹).sqrt
  have hw_norm_sq : ∀ (t : ℕ) (ω : ℕ → Bool),
      ‖wSeq t ω - sampleAssContlip.fixedPointSol 0‖ ^ 2 = ((t : ℝ) + 1)⁻¹ := fun t ω ↦ by
    dsimp only [wSeq]; rw [sampleAssContlip_fixedPointSol_zero, sub_zero, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, abs_coinSign, norm_single_one,
      mul_one, mul_one, Real.sq_sqrt (by positivity)]
  have hw_memLp : ∀ t : ℕ, MemLp (wSeq t) 2 fairCoinSpace := fun t ↦
    MemLp.of_bound (hw_meas t).aestronglyMeasurable ((((t : ℝ) + 1)⁻¹).sqrt) (ae_of_all _ fun ω ↦
      by simp [wSeq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
  have hw_mse_eq : ∀ t : ℕ,
      ∫ ω, ‖wSeq t ω - sampleAssContlip.fixedPointSol 0‖ ^ 2 ∂fairCoinSpace =
        ((t : ℝ) + 1)⁻¹ := fun t ↦ by simp_rw [hw_norm_sq t]; simp [probReal_univ]
  have hy_cond : ∀ t : ℕ,
      fairCoinSpace[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap (wSeq t) inferInstance] ≤ᵐ[
        fairCoinSpace] fun _ ↦ (1 : ℝ) ^ 2 := fun t ↦ by
    have heq : (fun ω : ℕ → Bool ↦ ‖y ω‖ ^ 2) = fun _ ↦ (1 : ℝ) ^ 2 := by ext ω; simp [y]
    rw [heq, condExp_const (hw_meas t).comap_le ((1 : ℝ) ^ 2)]
  let rho : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
  obtain ⟨_, hbudget⟩ := nsid_alg_rate (rho := rho) sampleAssVariance hlΛ (fun _ ↦ by positivity)
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    zero_lt_one zero_le_one hrho_rate wSeq hw_meas hw_memLp (fun t ↦ (hw_mse_eq t).le)
    y measurable_const (memLp_const _) zero_le_one hy_cond
  obtain ⟨K, _, hK⟩ := hbudget (c₁ := 1) (c₂ := 1) (C₁ := 1) (C₂ := 1) zero_lt_one zero_lt_one
  refine ⟨hlΛ, vecVar_sampleAssVariance_zero, hw_mse_eq, fun {ε} hε ↦ ?_⟩
  let κ : ℝ := (1 - sampleAssContlip.q)⁻¹
  let t : ℕ := max 1 ⌈K * κ ^ (5 + (1 : ℝ)) / ε⌉₊
  have ht1 : 1 ≤ t := le_max_left 1 _
  have ht_thresh : K * κ ^ (5 + (1 : ℝ)) / ε ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let S₀ : Set ℕ := {n | n % 4 = 0}
  let S₁ : Set ℕ := {n | n % 4 = 2}
  let S₂ : Set ℕ := {n | n % 4 = 3}
  have hw_S₀ : Measurable[TauCeti.Probability.blockSigma coinEval S₀] (wSeq t) :=
    Measurable.const_smul (Measurable.smul_const ((Measurable.of_discrete (f := coinSign)).comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := coinEval) (S := S₀)
        (by change (4 * t + 4) % 4 = 0; omega)))
      (EuclideanSpace.single 0 1 : Euc 2)) (((t : ℝ) + 1)⁻¹).sqrt
  have hξ₁_S₁ := measurable_pi_blockSigma_coinEval (S := S₁) (φ := fun j : Fin t ↦ 4 * j.1 + 2)
    fun j ↦ by change (4 * j.1 + 2) % 4 = 2; omega
  have hξ₂_S₂ := measurable_pi_blockSigma_coinEval (S := S₂) (φ := fun i : ℕ ↦ 4 * i + 3)
    fun i ↦ by change (4 * i + 3) % 4 = 3; omega
  have hind₁ := indepFun_of_blockSigma_coinEval
    (Set.disjoint_left.mpr fun n h0 h1 ↦ by change n % 4 = 0 at h0; change n % 4 = 2 at h1; omega)
    (hw_S₀.prodMk (measurable_const (a := (EuclideanSpace.single 0 1 : Euc 2)))) hξ₁_S₁
  have hw_S₀₁ := hw_S₀.mono (TauCeti.Probability.blockSigma_mono (T := S₀ ∪ S₁)
    Set.subset_union_left) le_rfl
  have hξ₁_S₀₁ := hξ₁_S₁.mono (TauCeti.Probability.blockSigma_mono (T := S₀ ∪ S₁)
    Set.subset_union_right) le_rfl
  have hind₂ := indepFun_of_blockSigma_coinEval
    (Set.disjoint_left.mpr fun n h01 h2 ↦ by
      change n % 4 = 0 ∨ n % 4 = 2 at h01; change n % 4 = 3 at h2; omega)
    (hw_S₀₁.prodMk ((measurable_const (a := (EuclideanSpace.single 0 1 : Euc 2))).prodMk hξ₁_S₀₁))
    hξ₂_S₂
  obtain ⟨hint, hmse, _⟩ := hK hε ht1 ht1 ht1 (by simp) (by simp) (by simp) (by simp) ht_thresh
    (fun j ω ↦ coinEval (4 * j.1 + 2) ω) (fun i ω ↦ coinEval (4 * i + 3) ω)
    (fun _ ↦ measurable_coinEval _) (iIndepFun_coinEval_comp fun _ _ h ↦ Fin.ext (by omega))
    (fun _ ↦ by rw [map_coinEval, map_coinEval]) (fun _ ↦ measurable_coinEval _)
    (iIndepFun_coinEval_comp fun _ _ h ↦ by omega) (fun _ ↦ by rw [map_coinEval, map_coinEval])
    hind₁ hind₂
  exact ⟨t, ht1, hint, hmse⟩

end Papers.arxiv_2403_11687
