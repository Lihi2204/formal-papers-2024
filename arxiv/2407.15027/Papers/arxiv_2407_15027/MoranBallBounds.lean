module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.MoranTree

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Moran Riesz Tree Measures and Bowen-Ball Upper Bounds (`\label{lem 3.14}`–`\label{lem 3.20}`)

This module constructs under standard Lean axioms the Riesz product probability measures on the
Moran-like fractal `moranFractal` and proves their normalization, full-measure cluster-point
support, restricted branching, and Bowen-ball limsup upper bounds:
1. Riesz cluster/tree weights (`moranStageWeight`, `moranWordClusterWeight`,
   `moranWordTreeWeight`), normalization identity `\label{lem 3.14}` (`sum_moranWordTreeWeight`),
   probability measures `moranTreeProbMeasure`, and cluster-point full measure on `moranFractal`
   `\label{lem 3.15}` (`measure_moranFractal_eq_one_of_mapClusterPt`).
2. Uniqueness of ancestor prefixes and initial stage-`(k + 1)` letters inside any
   `(len, ε₀ / 2)`-Bowen ball `\label{lem 3.16}` (`moranTreeWord_eq_of_mem_bowenBall`),
   descendant probability mass bound `\label{lem 3.18}` (`moranTreeProbMeasure_bowenBall_le`),
   nonnegative-potential orbit bound `\label{lem 3.17}` (`moranTree_witness_weight_le`),
   denominator lower bound `\label{lem 3.19}` (`moranTreeNorm_mul_pow_ge`), and the Bowen-ball
   limsup bound `\label{lem 3.20}` (`limsup_moranTreeProbMeasure_bowenBall_le`).

## Main declarations

- `Papers.arxiv_2407_15027.moranStageWeight`,
  `Papers.arxiv_2407_15027.moranWordClusterWeight`,
  `Papers.arxiv_2407_15027.moranWordTreeWeight`,
  `Papers.arxiv_2407_15027.moranTreeNorm`,
  `Papers.arxiv_2407_15027.sum_moranWordTreeWeight`,
  `Papers.arxiv_2407_15027.moranTreeProbMeasure`,
  `Papers.arxiv_2407_15027.measure_moranFractal_eq_one_of_mapClusterPt`.
- `Papers.arxiv_2407_15027.moranTreeWord_eq_of_mem_bowenBall`,
  `Papers.arxiv_2407_15027.moranTreeProbMeasure_bowenBall_le`,
  `Papers.arxiv_2407_15027.moranTree_witness_weight_le`,
  `Papers.arxiv_2407_15027.moranTreeNorm_mul_pow_ge`,
  `Papers.arxiv_2407_15027.limsup_moranTreeProbMeasure_bowenBall_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`), §3, lines
946–1089:
- Riesz measures and `\label{lem 3.14}`–`\label{lem 3.15}` (`main.tex` lines 946–970).
- Restricted branching and ball estimates `\label{lem 3.16}`–`\label{lem 3.20}` (`main.tex`
  lines 972–1089).

## Formalization Notes

- In `main.tex` line 1076, the `Var(ψ, ε₀)` oscillation remainder in `\label{lem 3.20}` omits the
  factor `log(1 / (5 ε₀))` (counterexample formalized in `OscillationCounterexamples.lean`).
  `limsup_moranTreeProbMeasure_bowenBall_le` retains the exact factor
  `potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀))`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Function Topology Bornology ENNReal MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory Topology

section PrivateHelpers

private lemma log_one_div_pos_mb {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) : 0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma isOpen_bowenBall_mb {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (hf : Continuous f) (n : ℕ) (x : X) (r : ℝ) : IsOpen (Dynamics.bowenBall f n x r) := by
  have heq : Dynamics.bowenBall f n x r =
      ⋂ k ∈ Finset.range n, f^[k] ⁻¹' Metric.ball (f^[k] x) r := by
    ext y; simp [Dynamics.mem_bowenBall_iff, Metric.mem_ball]
  rw [heq]
  exact isOpen_biInter_finset fun k _ ↦ (hf.iterate k).isOpen_preimage _ Metric.isOpen_ball

end PrivateHelpers

/-! ## Section 1: Riesz Tree Weights and Measures -/

section RieszTreeMeasures

/-- Single-stage potential weight $\exp(S_{n_k}\psi(x) \log(1 / (5 \varepsilon_0)))$. -/
noncomputable def moranStageWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ) (n_k : ℕ)
    (x : X) : ℝ :=
  Real.exp (birkhoffSum f ψ n_k x * Real.log (1 / (5 * ε₀)))

lemma moranStageWeight_def {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ) (n_k : ℕ) (x : X) :
    moranStageWeight f ψ ε₀ n_k x =
      Real.exp (birkhoffSum f ψ n_k x * Real.log (1 / (5 * ε₀))) := by
  unfold moranStageWeight; rfl

/-- Positivity of `moranStageWeight`. -/
theorem moranStageWeight_pos {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ) (n_k : ℕ) (x : X) :
    0 < moranStageWeight f ψ ε₀ n_k x :=
  Real.exp_pos _

/-- Cluster-word Riesz weight $\mathcal{L}(u) = \prod_{l=0}^{N_i - 1} w_i(u_l)$. -/
noncomputable def moranWordClusterWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) {S : ℕ → Finset X} {N : ℕ → ℕ} (i : ℕ) (u : MoranClusterWord S N i) : ℝ :=
  ∏ l : Fin (N i), moranStageWeight f ψ ε₀ (n i) (u l : X)

lemma moranWordClusterWeight_def {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) {S : ℕ → Finset X} {N : ℕ → ℕ} (i : ℕ) (u : MoranClusterWord S N i) :
    moranWordClusterWeight f ψ ε₀ n i u =
      ∏ l : Fin (N i), moranStageWeight f ψ ε₀ (n i) (u l : X) := by
  unfold moranWordClusterWeight; rfl

/-- Positivity of `moranWordClusterWeight`. -/
theorem moranWordClusterWeight_pos {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) {S : ℕ → Finset X} {N : ℕ → ℕ} (i : ℕ) (u : MoranClusterWord S N i) :
    0 < moranWordClusterWeight f ψ ε₀ n i u :=
  Finset.prod_pos fun _ _ ↦ moranStageWeight_pos _ _ _ _ _

/-- Level-`k` tree-word Riesz weight $\mathcal{L}(w) = \prod_{i=0}^{k} \mathcal{L}(w_i)$. -/
noncomputable def moranWordTreeWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) {S : ℕ → Finset X} {N : ℕ → ℕ} (k : ℕ) (w : MoranTreeWord S N k) : ℝ :=
  ∏ i : Fin (k + 1), moranWordClusterWeight f ψ ε₀ n i.1 (w i)

lemma moranWordTreeWeight_def {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) {S : ℕ → Finset X} {N : ℕ → ℕ} (k : ℕ) (w : MoranTreeWord S N k) :
    moranWordTreeWeight f ψ ε₀ n k w =
      ∏ i : Fin (k + 1), moranWordClusterWeight f ψ ε₀ n i.1 (w i) := by
  unfold moranWordTreeWeight; rfl

/-- Positivity of `moranWordTreeWeight`. -/
theorem moranWordTreeWeight_pos {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) {S : ℕ → Finset X} {N : ℕ → ℕ} (k : ℕ) (w : MoranTreeWord S N k) :
    0 < moranWordTreeWeight f ψ ε₀ n k w :=
  Finset.prod_pos fun _ _ ↦ moranWordClusterWeight_pos _ _ _ _ _ _

/-- Level-`k` normalization constant $\kappa_k = \prod_{i=0}^{k} M_i^{N_i}$. -/
noncomputable def moranTreeNorm {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) (S : ℕ → Finset X) (N : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (k + 1), (moranStagePartSum f ψ ε₀ (n i) (S i)) ^ N i

lemma moranTreeNorm_def {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) (S : ℕ → Finset X) (N : ℕ → ℕ) (k : ℕ) :
    moranTreeNorm f ψ ε₀ n S N k =
      ∏ i ∈ Finset.range (k + 1), (moranStagePartSum f ψ ε₀ (n i) (S i)) ^ N i := by
  unfold moranTreeNorm; rfl

/-- Recursive step `moranTreeNorm ... (k + 1) = moranTreeNorm ... k * M_{k+1}^{N_{k+1}}`. -/
theorem moranTreeNorm_succ {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) (S : ℕ → Finset X) (N : ℕ → ℕ) (k : ℕ) :
    moranTreeNorm f ψ ε₀ n S N (k + 1) =
      moranTreeNorm f ψ ε₀ n S N k * (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^
        N (k + 1) := by
  rw [moranTreeNorm_def, moranTreeNorm_def, Finset.prod_range_succ]

/-- Positivity of `moranTreeNorm` when every `S i` is nonempty. -/
theorem moranTreeNorm_pos {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) {S : ℕ → Finset X} (hS : ∀ i, (S i).Nonempty) (N : ℕ → ℕ) (k : ℕ) :
    0 < moranTreeNorm f ψ ε₀ n S N k := by
  rw [moranTreeNorm_def]
  exact Finset.prod_pos fun i _ ↦ pow_pos (moranStagePartSum_pos f ψ ε₀ (n i) (hS i)) _

private lemma sum_moranWordClusterWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) (S : ℕ → Finset X) (N : ℕ → ℕ) (i : ℕ) :
    (∑ u : MoranClusterWord S N i, moranWordClusterWeight f ψ ε₀ n i u) =
      (moranStagePartSum f ψ ε₀ (n i) (S i)) ^ N i := by
  classical
  simp only [moranWordClusterWeight_def]
  have hps := (Fintype.prod_sum (fun (_ : Fin (N i)) (x : S i) ↦
    moranStageWeight f ψ ε₀ (n i) (x : X))).symm
  refine hps.trans ?_
  have hterm : (∑ x : S i, moranStageWeight f ψ ε₀ (n i) (x : X)) =
      moranStagePartSum f ψ ε₀ (n i) (S i) := by
    rw [moranStagePartSum_apply]
    simp_rw [moranStageWeight_def]
    exact Finset.sum_coe_sort (S i) fun x ↦
      Real.exp (birkhoffSum f ψ (n i) x * Real.log (1 / (5 * ε₀)))
  exact (Finset.prod_congr rfl fun _ _ ↦ hterm).trans (by simp)

/-- **Lemma 3.14**: the sum of all level-`k` tree-word Riesz weights equals
`κ_k = ∏ i ∈ range (k + 1), M_i ^ N_i`. -/
theorem sum_moranWordTreeWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) (S : ℕ → Finset X) (N : ℕ → ℕ) (k : ℕ) :
    (∑ w : MoranTreeWord S N k, moranWordTreeWeight f ψ ε₀ n k w) =
      moranTreeNorm f ψ ε₀ n S N k := by
  classical
  simp only [moranWordTreeWeight_def, moranTreeNorm_def]
  have hps := (Fintype.prod_sum (fun (i : Fin (k + 1)) (u : MoranClusterWord S N i.1) ↦
    moranWordClusterWeight f ψ ε₀ n i.1 u)).symm
  refine hps.trans ?_
  simp_rw [sum_moranWordClusterWeight]
  exact Fin.prod_univ_eq_prod_range
    (fun i ↦ (moranStagePartSum f ψ ε₀ (n i) (S i)) ^ N i) (k + 1)

/-- Normalized discrete probability measure `μ_k = κ_k⁻¹ ν_k` supported on `moranTreeSet k`. -/
noncomputable def moranTreeMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → X} (ψ : X → ℝ) {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (k : ℕ) : Measure X := by
  classical
  exact ∑ w : MoranTreeWord S N k,
    ENNReal.ofReal (moranWordTreeWeight f ψ ε₀ n k w / moranTreeNorm f ψ ε₀ n S N k) •
      Measure.dirac (moranTreeMap hn hN hgap hε₀ k w)

/-- `moranTreeMeasure` is a probability measure whenever every `S i` is nonempty. -/
theorem isProbabilityMeasure_moranTreeMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → X} (ψ : X → ℝ) {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty) (k : ℕ) :
    IsProbabilityMeasure (moranTreeMeasure (S := S) ψ hn hN hgap hε₀ k) := ⟨by
  classical
  simp only [moranTreeMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
      div_nonneg (moranWordTreeWeight_pos f ψ ε₀ n k w).le
        (moranTreeNorm_pos f ψ ε₀ n hS_ne N k).le,
    ← Finset.sum_div, sum_moranWordTreeWeight,
    div_self (moranTreeNorm_pos f ψ ε₀ n hS_ne N k).ne', ENNReal.ofReal_one]⟩

/-- Normalized `ProbabilityMeasure X` version of `moranTreeMeasure`. -/
noncomputable def moranTreeProbMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → X} (ψ : X → ℝ) {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty) (k : ℕ) : ProbabilityMeasure X :=
  ⟨moranTreeMeasure (S := S) ψ hn hN hgap hε₀ k,
    isProbabilityMeasure_moranTreeMeasure ψ hn hN hgap hε₀ hS_ne k⟩

/-- Exact formula for `(moranTreeProbMeasure ... k : Measure X) B` on any measurable set `B`. -/
theorem moranTreeProbMeasure_apply_measurable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → X} (ψ : X → ℝ) {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty) (k : ℕ) {B : Set X}
    [DecidablePred (fun w : MoranTreeWord S N k ↦ moranTreeMap hn hN hgap hε₀ k w ∈ B)]
    (hB : MeasurableSet B) :
    (moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne k : Measure X) B =
      ∑ w ∈ (Finset.univ : Finset (MoranTreeWord S N k)).filter
          (fun w ↦ moranTreeMap hn hN hgap hε₀ k w ∈ B),
        ENNReal.ofReal (moranWordTreeWeight f ψ ε₀ n k w / moranTreeNorm f ψ ε₀ n S N k) := by
  change (moranTreeMeasure (S := S) ψ hn hN hgap hε₀ k) B = _
  simp only [moranTreeMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB, Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]

/-- For every `l ≤ k`, `moranTreeProbMeasure ... k` assigns probability `1` to
`moranLevelCompact l`. -/
theorem moranTreeProbMeasure_moranLevelCompact_eq_one {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → X} (hf : Continuous f) (ψ : X → ℝ)
    {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty) {l k : ℕ} (hlk : l ≤ k) :
    (moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne k : Measure X)
      (moranLevelCompact (S := S) hn hN hgap hε₀ l) = 1 := by
  classical
  have hmeas : MeasurableSet (moranLevelCompact (S := S) hn hN hgap hε₀ l) :=
    (isClosed_moranLevelCompact hf hn hN hgap hε₀ l).measurableSet
  rw [moranTreeProbMeasure_apply_measurable ψ hn hN hgap hε₀ hS_ne k hmeas]
  have hall : ∀ w : MoranTreeWord S N k,
      moranTreeMap hn hN hgap hε₀ k w ∈ moranLevelCompact (S := S) hn hN hgap hε₀ l := fun w ↦ by
    refine moranLevelCompact_antitone hn hN hgap hε₀ hlk ?_
    refine (mem_moranLevelCompact_iff hn hN hgap hε₀ k _).mpr ⟨w, ?_⟩
    rw [Dynamics.mem_bowenClosedBall_iff, Dynamics.bowenDist_self]
    positivity
  rw [Finset.filter_true_of_mem fun w _ ↦ hall w,
    ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
      div_nonneg (moranWordTreeWeight_pos f ψ ε₀ n k w).le
        (moranTreeNorm_pos f ψ ε₀ n hS_ne N k).le,
    ← Finset.sum_div, sum_moranWordTreeWeight,
    div_self (moranTreeNorm_pos f ψ ε₀ n hS_ne N k).ne', ENNReal.ofReal_one]

/-- **Lemma 3.15**: every weak* cluster point `ν` of
`moranTreeProbMeasure` assigns full measure `1` to `moranFractal`. -/
theorem measure_moranFractal_eq_one_of_mapClusterPt {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → X} (hf : Continuous f) (ψ : X → ℝ)
    {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty) {ν : ProbabilityMeasure X}
    (hcluster : MapClusterPt ν atTop (moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne)) :
    (ν : Measure X) (moranFractal (S := S) hn hN hgap hε₀) = 1 := by
  obtain ⟨ℱ, hℱ_le, hℱ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hl_compl0 : ∀ l : ℕ,
      (ν : Measure X) (moranLevelCompact (S := S) hn hN hgap hε₀ l)ᶜ = 0 := fun l ↦ by
    have hclosed := isClosed_moranLevelCompact hf (S := S) hn hN hgap hε₀ l
    have hopen : IsOpen (moranLevelCompact (S := S) hn hN hgap hε₀ l)ᶜ := hclosed.isOpen_compl
    have hev0 : ∀ᶠ k in ℱ,
        (moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne k : Measure X)
          (moranLevelCompact (S := S) hn hN hgap hε₀ l)ᶜ = 0 := by
      filter_upwards [hℱ_le (eventually_ge_atTop l)] with k hk
      rw [measure_compl hclosed.measurableSet (measure_ne_top _ _),
        moranTreeProbMeasure_moranLevelCompact_eq_one hf ψ hn hN hgap hε₀ hS_ne hk,
        measure_univ, tsub_self]
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hℱ_lim hopen
    rw [liminf_congr hev0, liminf_const] at hport
    exact nonpos_iff_eq_zero.mp hport
  have hcompl0 : (ν : Measure X) (moranFractal (S := S) hn hN hgap hε₀)ᶜ = 0 := by
    have heq : (moranFractal (S := S) hn hN hgap hε₀)ᶜ =
        ⋃ l : ℕ, (moranLevelCompact (S := S) hn hN hgap hε₀ l)ᶜ := by
      rw [moranFractal_def, compl_iInter]
    rw [heq]
    exact nonpos_iff_eq_zero.mp ((measure_iUnion_le _).trans_eq (by simp [hl_compl0]))
  have hmeasF : MeasurableSet (moranFractal (S := S) hn hN hgap hε₀) :=
    (isClosed_moranFractal hf hn hN hgap hε₀).measurableSet
  have hsum : (ν : Measure X) (moranFractal (S := S) hn hN hgap hε₀) +
      (ν : Measure X) (moranFractal (S := S) hn hN hgap hε₀)ᶜ = 1 := by
    rw [prob_compl_eq_one_sub hmeasF, add_tsub_cancel_of_le (prob_le_one (μ := (ν : Measure X)))]
  rwa [hcompl0, add_zero] at hsum

end RieszTreeMeasures

/-! ## Section 2: Restricted Tree Branching and Ball Bounds (`\label{lem 3.16}`–`3.20`) -/

section BallUpperBounds

private lemma moranTreeMap_subword_eq_cluster_lt_half {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    {i r : ℕ} (hir : i ≤ r) (w : MoranTreeWord S N r) (l : Fin (N i)) :
    Dynamics.bowenDist f (n i)
        (f^[moranSubwordStart n m N i l.1] (moranTreeMap hn hN hgap hε₀ r w))
        (w ⟨i, Nat.lt_succ_of_le hir⟩ l : X) < ε₀ / 2 := by
  have h1 := moranTreeMap_subword_bowenDist_lt_dyadic hn hN hgap hε₀ hir w l
  have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (i + 6) := by
    have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (i + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at this; exact this
  have h2 : 3 * ε₀ / (2 : ℝ) ^ (i + 6) ≤ 3 * ε₀ / 64 :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) hpow
  linarith

/-- **Lemma 3.16**: any two level-`r` words (`r ≥ k + 1`) whose `moranTreeMap`
images both enter `Dynamics.bowenBall f len q (ε₀ / 2)` agree on all levels `i ≤ k` and on the
first `j` stage-`(k + 1)` letters whenever `t_k + j * (n (k + 1) + m (k + 1)) ≤ len`. -/
theorem moranTreeWord_eq_of_mem_bowenBall {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ}
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    {k j len r : ℕ} (hkr : k + 1 ≤ r)
    (hdecomp_le : moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len)
    {q : X} {w₁ w₂ : MoranTreeWord S N r}
    (hw₁ : moranTreeMap hn hN hgap hε₀ r w₁ ∈ Dynamics.bowenBall f len q (ε₀ / 2))
    (hw₂ : moranTreeMap hn hN hgap hε₀ r w₂ ∈ Dynamics.bowenBall f len q (ε₀ / 2)) :
    (∀ i : Fin (k + 1), w₁ ⟨i.1, by omega⟩ = w₂ ⟨i.1, by omega⟩) ∧
      (∀ l : Fin (N (k + 1)), l.1 < j →
        w₁ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l = w₂ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l) := by
  let z₁ : X := moranTreeMap hn hN hgap hε₀ r w₁
  let z₂ : X := moranTreeMap hn hN hgap hε₀ r w₂
  have hlen_pos : 1 ≤ len :=
    (one_le_moranTreeTime hn hN k).trans ((Nat.le_add_right _ _).trans hdecomp_le)
  have hdzq₁ : Dynamics.bowenDist f len z₁ q < ε₀ / 2 :=
    (Dynamics.mem_bowenBall_iff_bowenDist_lt hlen_pos).mp hw₁
  have hdzq₂ : Dynamics.bowenDist f len z₂ q < ε₀ / 2 :=
    (Dynamics.mem_bowenBall_iff_bowenDist_lt hlen_pos).mp hw₂
  have hdz12 : Dynamics.bowenDist f len z₁ z₂ < ε₀ := by
    have htri := Dynamics.bowenDist_triangle f len z₁ q z₂
    rw [Dynamics.bowenDist_comm f len q z₂] at htri
    linarith
  have htk_le : moranTreeTime n m N k ≤ len := (Nat.le_add_right _ _).trans hdecomp_le
  have htrunc_eq : moranWordTrunc (by omega : k ≤ r) w₁ = moranWordTrunc (by omega : k ≤ r) w₂ := by
    by_contra hne
    have hsep := moranTreeMap_separated hn hN hgap hε₀ hS_sep hne
    have ha₁ := moranTreeMap_ancestor_bowenDist_lt hn hN hgap hε₀ (by omega : k ≤ r) w₁
    have ha₂ := moranTreeMap_ancestor_bowenDist_lt hn hN hgap hε₀ (by omega : k ≤ r) w₂
    have hpow : (64 : ℝ) ≤ (2 : ℝ) ^ (k + 6) := by
      have : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (k + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have heps_le : ε₀ / (2 : ℝ) ^ (k + 6) ≤ ε₀ / 64 :=
      div_le_div_of_nonneg_left hε₀.le (by positivity) hpow
    have hdt_z12 : Dynamics.bowenDist f (moranTreeTime n m N k) z₁ z₂ < ε₀ :=
      (bowenDist_iterate_le_of_add_le f (a := 0) (by simpa using htk_le) z₁ z₂).trans_lt hdz12
    have htri1 := Dynamics.bowenDist_triangle f (moranTreeTime n m N k)
      (moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (by omega : k ≤ r) w₁)) z₁
      (moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (by omega : k ≤ r) w₂))
    have htri2 := Dynamics.bowenDist_triangle f (moranTreeTime n m N k)
      z₁ z₂ (moranTreeMap hn hN hgap hε₀ k (moranWordTrunc (by omega : k ≤ r) w₂))
    rw [Dynamics.bowenDist_comm f (moranTreeTime n m N k) _ z₁] at htri1
    linarith
  refine ⟨fun i ↦ ?_, fun l hl ↦ ?_⟩
  · have h := congrArg (fun u ↦ u i) htrunc_eq
    rw [moranWordTrunc_apply, moranWordTrunc_apply] at h
    exact h
  · by_contra hne
    have hval_ne : (w₁ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l : X) ≠
        (w₂ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l : X) := Subtype.coe_ne_coe.mpr hne
    have hsep := hS_sep (k + 1) _ (w₁ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l).2
      _ (w₂ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l).2 hval_ne
    let st := moranSubwordStart n m N (k + 1) l.1
    have hst_le : st + n (k + 1) ≤ len := by
      have h1 : st + n (k + 1) ≤ moranTreeTime n m N k + (l.1 + 1) * (n (k + 1) + m (k + 1)) := by
        dsimp only [st]; rw [moranSubwordStart_succ]; ring_nf; omega
      have h2 : (l.1 + 1) * (n (k + 1) + m (k + 1)) ≤ j * (n (k + 1) + m (k + 1)) :=
        Nat.mul_le_mul_right _ hl
      omega
    have hdist_sub : Dynamics.bowenDist f (n (k + 1)) (f^[st] z₁) (f^[st] z₂) < ε₀ :=
      (bowenDist_iterate_le_of_add_le f hst_le z₁ z₂).trans_lt hdz12
    have hd1 := moranTreeMap_subword_bowenDist_lt_dyadic hn hN hgap hε₀ hkr w₁ l
    have hd2 := moranTreeMap_subword_bowenDist_lt_dyadic hn hN hgap hε₀ hkr w₂ l
    have hpow : (128 : ℝ) ≤ (2 : ℝ) ^ (k + 1 + 6) := by
      have : (2 : ℝ) ^ 7 ≤ (2 : ℝ) ^ (k + 1 + 6) := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; exact this
    have hd1' : Dynamics.bowenDist f (n (k + 1))
          (f^[st] z₁) (w₁ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l : X) < 3 * ε₀ / 128 :=
      hd1.trans_le (div_le_div_of_nonneg_left (by linarith) (by positivity) hpow)
    have hd2' : Dynamics.bowenDist f (n (k + 1))
          (f^[st] z₂) (w₂ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l : X) < 3 * ε₀ / 128 :=
      hd2.trans_le (div_le_div_of_nonneg_left (by linarith) (by positivity) hpow)
    have htri1 := Dynamics.bowenDist_triangle f (n (k + 1))
      (w₁ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l : X) (f^[st] z₁)
      (w₂ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l : X)
    have htri2 := Dynamics.bowenDist_triangle f (n (k + 1))
      (f^[st] z₁) (f^[st] z₂) (w₂ ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l : X)
    rw [Dynamics.bowenDist_comm f (n (k + 1)) _ (f^[st] z₁)] at htri1
    linarith

private lemma moranTreeNorm_split_eq {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) (S : ℕ → Finset X) (N : ℕ → ℕ) {k j r : ℕ} (hj : j ≤ N (k + 1)) (hkr : k + 1 ≤ r) :
    moranTreeNorm f ψ ε₀ n S N r =
      (moranTreeNorm f ψ ε₀ n S N k *
          (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ j) *
        ((moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ (N (k + 1) - j) *
          ∏ i ∈ Finset.Ico (k + 2) (r + 1), (moranStagePartSum f ψ ε₀ (n i) (S i)) ^ N i) := by
  let M : ℕ → ℝ := fun i ↦ moranStagePartSum f ψ ε₀ (n i) (S i)
  have h1 : moranTreeNorm f ψ ε₀ n S N r =
      (∏ i ∈ Finset.range (k + 2), M i ^ N i) *
        ∏ i ∈ Finset.Ico (k + 2) (r + 1), M i ^ N i := by
    rw [moranTreeNorm_def]
    exact (Finset.prod_range_mul_prod_Ico (fun i ↦ M i ^ N i) (by omega : k + 2 ≤ r + 1)).symm
  have h2 : (∏ i ∈ Finset.range (k + 2), M i ^ N i) =
      moranTreeNorm f ψ ε₀ n S N k * M (k + 1) ^ N (k + 1) := by
    rw [moranTreeNorm_def, Finset.prod_range_succ]
  have hpow : M (k + 1) ^ N (k + 1) = M (k + 1) ^ j * M (k + 1) ^ (N (k + 1) - j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  rw [h1, h2, hpow]
  ring

/-- **Lemma 3.18**: for every `r ≥ k + 1`, either
`μ_r(B_len(q, ε₀ / 2)) = 0` or there is a witness word `w : MoranTreeWord S N r` with
`moranTreeMap ... r w ∈ B_len(q, ε₀ / 2)` whose restricted-branching ratio bounds
`μ_r(B_len(q, ε₀ / 2))`. -/
theorem moranTreeProbMeasure_bowenBall_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → X} (hf : Continuous f) (ψ : X → ℝ) {n m N : ℕ → ℕ}
    {S : ℕ → Finset X} {ε₀ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀)
    (hS_ne : ∀ i, (S i).Nonempty)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    {k j len r : ℕ} (hj : j < N (k + 1)) (hkr : k + 1 ≤ r)
    (hdecomp_le : moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len) (q : X) :
    (moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne r : Measure X)
        (Dynamics.bowenBall f len q (ε₀ / 2)) = 0 ∨
      ∃ w : MoranTreeWord S N r,
        moranTreeMap hn hN hgap hε₀ r w ∈ Dynamics.bowenBall f len q (ε₀ / 2) ∧
        (moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne r : Measure X)
            (Dynamics.bowenBall f len q (ε₀ / 2)) ≤
          ENNReal.ofReal
            (((∏ i : Fin (k + 1), moranWordClusterWeight f ψ ε₀ n i.1 (w ⟨i.1, by omega⟩)) *
                ∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
                  moranStageWeight f ψ ε₀ (n (k + 1)) (w ⟨k + 1, by omega⟩ l : X)) /
              (moranTreeNorm f ψ ε₀ n S N k *
                (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ j)) := by
  classical
  let B : Set X := Dynamics.bowenBall f len q (ε₀ / 2)
  have hB_meas : MeasurableSet B := (isOpen_bowenBall_mb hf len q (ε₀ / 2)).measurableSet
  let W : Finset (MoranTreeWord S N r) :=
    Finset.univ.filter (fun w ↦ moranTreeMap hn hN hgap hε₀ r w ∈ B)
  rcases W.eq_empty_or_nonempty with hW_empty | ⟨wStar, hwStar⟩
  · left
    rw [moranTreeProbMeasure_apply_measurable ψ hn hN hgap hε₀ hS_ne r hB_meas]
    change ∑ w ∈ W, _ = 0
    rw [hW_empty, Finset.sum_empty]
  right
  have hwStar_mem : moranTreeMap hn hN hgap hε₀ r wStar ∈ B := (Finset.mem_filter.mp hwStar).2
  refine ⟨wStar, hwStar_mem, ?_⟩
  let T : ∀ i : Fin (r + 1), Finset (MoranClusterWord S N i.1) := fun i ↦
    if h1 : i.1 ≤ k then {wStar i}
    else if h2 : i.1 = k + 1 then
      Finset.univ.filter (fun u ↦ ∀ l : Fin (N i.1), l.1 < j → u l = wStar i l)
    else Finset.univ
  let W_sup : Finset (MoranTreeWord S N r) := Fintype.piFinset T
  have hW_sub : W ⊆ W_sup := fun w hw ↦ by
    have hw_mem : moranTreeMap hn hN hgap hε₀ r w ∈ B := (Finset.mem_filter.mp hw).2
    obtain ⟨heq_low, heq_mid⟩ :=
      moranTreeWord_eq_of_mem_bowenBall hn hN hgap hε₀ hS_sep hkr hdecomp_le hw_mem hwStar_mem
    refine Fintype.mem_piFinset.mpr fun i ↦ ?_
    dsimp only [T]
    split_ifs with h1 h2
    · exact Finset.mem_singleton.mpr (heq_low ⟨i.1, Nat.lt_succ_of_le h1⟩)
    · have hi_eq : i = ⟨k + 1, Nat.lt_succ_of_le hkr⟩ := Fin.ext h2
      subst hi_eq
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, heq_mid⟩
    · exact Finset.mem_univ _
  let M : ℕ → ℝ := fun i ↦ moranStagePartSum f ψ ε₀ (n i) (S i)
  have hM_pos : ∀ i, 0 < M i := fun i ↦ moranStagePartSum_pos f ψ ε₀ (n i) (hS_ne i)
  let tailProd : ℝ := M (k + 1) ^ (N (k + 1) - j) *
    ∏ i ∈ Finset.Ico (k + 2) (r + 1), M i ^ N i
  have htail_pos : 0 < tailProd :=
    mul_pos (pow_pos (hM_pos (k + 1)) _) (Finset.prod_pos fun i _ ↦ pow_pos (hM_pos i) _)
  let numHead : ℝ :=
    (∏ i : Fin (k + 1), moranWordClusterWeight f ψ ε₀ n i.1 (wStar ⟨i.1, by omega⟩)) *
      ∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
        moranStageWeight f ψ ε₀ (n (k + 1)) (wStar ⟨k + 1, by omega⟩ l : X)
  have hsum_T : ∀ i : Fin (r + 1),
      (∑ u ∈ T i, moranWordClusterWeight f ψ ε₀ n i.1 u) =
        if h1 : i.1 ≤ k then moranWordClusterWeight f ψ ε₀ n i.1 (wStar i)
        else if h2 : i.1 = k + 1 then
          (∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
              moranStageWeight f ψ ε₀ (n (k + 1)) (wStar ⟨k + 1, by omega⟩ l : X)) *
            M (k + 1) ^ (N (k + 1) - j)
        else M i.1 ^ N i.1 := fun i ↦ by
    dsimp only [T]
    split_ifs with h1 h2
    · simp
    · have hi_eq : i = ⟨k + 1, Nat.lt_succ_of_le hkr⟩ := Fin.ext h2
      subst hi_eq
      let U : Fin (N (k + 1)) → Finset (S (k + 1)) := fun l ↦
        if l.1 < j then {wStar ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l} else Finset.univ
      have hfilt : (Finset.univ : Finset (MoranClusterWord S N (k + 1))).filter
            (fun u ↦ ∀ l : Fin (N (k + 1)), l.1 < j →
              u l = wStar ⟨k + 1, Nat.lt_succ_of_le hkr⟩ l) =
          Fintype.piFinset U := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, U]
        constructor
        · intro h l; split_ifs with hl
          · exact Finset.mem_singleton.mpr (h l hl)
          · exact Finset.mem_univ _
        · intro h l hl
          have hmem := h l
          simp only [hl, ↓reduceIte, Finset.mem_singleton] at hmem
          exact hmem
      rw [hfilt]
      simp only [moranWordClusterWeight_def]
      rw [← Finset.prod_univ_sum U (fun l x ↦ moranStageWeight f ψ ε₀ (n (k + 1)) (x : X))]
      have hfac : ∀ l : Fin (N (k + 1)),
          (∑ x ∈ U l, moranStageWeight f ψ ε₀ (n (k + 1)) (x : X)) =
            if l.1 < j then
              moranStageWeight f ψ ε₀ (n (k + 1)) (wStar ⟨k + 1, by omega⟩ l : X)
            else M (k + 1) := fun l ↦ by
        dsimp only [U]
        split_ifs with hl
        · simp
        · dsimp only [M]
          rw [Finset.sum_coe_sort (S (k + 1)), moranStagePartSum_apply]
          simp_rw [moranStageWeight_def]
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const]
      congr 2
      have hcard : ((Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ ¬l.1 < j)).card =
          N (k + 1) - j := by
        have hbij : (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j) =
            (Finset.range j).attach.map
              ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans hj⟩,
                fun a b h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists]
          exact ⟨fun hl ↦ ⟨l.1, Finset.mem_range.mpr hl, rfl⟩,
            fun ⟨a, ha, heq⟩ ↦ heq ▸ Finset.mem_range.mp ha⟩
        have hclt : ((Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j)).card =
            j := by
          rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
        rw [← Finset.compl_filter, Finset.card_compl, Fintype.card_fin, hclt]
      rw [hcard]
    · exact sum_moranWordClusterWeight f ψ ε₀ n S N i.1
  have hsum_sup : (∑ w ∈ W_sup, moranWordTreeWeight f ψ ε₀ n r w) = numHead * tailProd := by
    simp only [moranWordTreeWeight_def, W_sup]
    rw [← Finset.prod_univ_sum T (fun i u ↦ moranWordClusterWeight f ψ ε₀ n i.1 u)]
    simp_rw [hsum_T]
    let g : ℕ → ℝ := fun i ↦
      if h1 : i ≤ k then
        moranWordClusterWeight f ψ ε₀ n i (wStar ⟨i, by omega⟩)
      else if i = k + 1 then
        (∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
            moranStageWeight f ψ ε₀ (n (k + 1)) (wStar ⟨k + 1, by omega⟩ l : X)) *
          M (k + 1) ^ (N (k + 1) - j)
      else M i ^ N i
    have hfin_eq : (∏ i : Fin (r + 1),
          if h1 : i.1 ≤ k then moranWordClusterWeight f ψ ε₀ n i.1 (wStar i)
          else if h2 : i.1 = k + 1 then
            (∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
                moranStageWeight f ψ ε₀ (n (k + 1)) (wStar ⟨k + 1, by omega⟩ l : X)) *
              M (k + 1) ^ (N (k + 1) - j)
          else M i.1 ^ N i.1) = ∏ i : Fin (r + 1), g i.1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [g]
      split_ifs <;> rfl
    rw [hfin_eq, Fin.prod_univ_eq_prod_range g (r + 1),
      ← Finset.prod_range_mul_prod_Ico g (by omega : k + 2 ≤ r + 1), Finset.prod_range_succ]
    have hlow : (∏ i ∈ Finset.range (k + 1), g i) =
        ∏ i : Fin (k + 1), moranWordClusterWeight f ψ ε₀ n i.1 (wStar ⟨i.1, by omega⟩) := by
      rw [← Fin.prod_univ_eq_prod_range g (k + 1)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
      simp only [g, hi, ↓reduceDIte]
    have hmid : g (k + 1) =
        (∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
            moranStageWeight f ψ ε₀ (n (k + 1)) (wStar ⟨k + 1, by omega⟩ l : X)) *
          M (k + 1) ^ (N (k + 1) - j) := by
      have hnot : ¬k + 1 ≤ k := by omega
      simp only [g, hnot, ↓reduceDIte, ↓reduceIte]
    have htail : (∏ i ∈ Finset.Ico (k + 2) (r + 1), g i) =
        ∏ i ∈ Finset.Ico (k + 2) (r + 1), M i ^ N i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi_ge : k + 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hnot1 : ¬i ≤ k := by omega
      have hnot2 : i ≠ k + 1 := by omega
      simp only [g, hnot1, hnot2, ↓reduceDIte, ↓reduceIte]
    rw [hlow, hmid, htail]
    dsimp only [numHead, tailProd]
    ring
  have hnorm_eq : moranTreeNorm f ψ ε₀ n S N r =
      (moranTreeNorm f ψ ε₀ n S N k * M (k + 1) ^ j) * tailProd :=
    moranTreeNorm_split_eq f ψ ε₀ n S N hj.le hkr
  have hnorm_pos : 0 < moranTreeNorm f ψ ε₀ n S N r := moranTreeNorm_pos f ψ ε₀ n hS_ne N r
  rw [moranTreeProbMeasure_apply_measurable ψ hn hN hgap hε₀ hS_ne r hB_meas]
  change ∑ w ∈ W,
      ENNReal.ofReal (moranWordTreeWeight f ψ ε₀ n r w / moranTreeNorm f ψ ε₀ n S N r) ≤ _
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦
      div_nonneg (moranWordTreeWeight_pos f ψ ε₀ n r w).le hnorm_pos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (∑ w ∈ W, moranWordTreeWeight f ψ ε₀ n r w / moranTreeNorm f ψ ε₀ n S N r)
      ≤ ∑ w ∈ W_sup, moranWordTreeWeight f ψ ε₀ n r w / moranTreeNorm f ψ ε₀ n S N r :=
        Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun w _ _ ↦
          div_nonneg (moranWordTreeWeight_pos f ψ ε₀ n r w).le hnorm_pos.le
    _ = (∑ w ∈ W_sup, moranWordTreeWeight f ψ ε₀ n r w) / moranTreeNorm f ψ ε₀ n S N r := by
        rw [← Finset.sum_div]
    _ = (numHead * tailProd) / ((moranTreeNorm f ψ ε₀ n S N k * M (k + 1) ^ j) * tailProd) := by
        rw [hsum_sup, hnorm_eq]
    _ = numHead / (moranTreeNorm f ψ ε₀ n S N k * M (k + 1) ^ j) :=
        mul_div_mul_right _ _ htail_pos.ne'

private lemma birkhoffSum_subword_sum_le_of_nonneg {X : Type*} (f : X → X) {ψ : X → ℝ}
    (hψ_nn : ∀ x, 0 ≤ ψ x) {n m N : ℕ → ℕ} (hn : ∀ i, 1 ≤ n i) (hN : ∀ i, 1 ≤ N i)
    {k j len : ℕ} (hj : j ≤ N (k + 1))
    (hdecomp_le : moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len) (q : X) :
    (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
        birkhoffSum f ψ (n i) (f^[moranSubwordStart n m N i l] q)) +
      ∑ l ∈ Finset.range j,
        birkhoffSum f ψ (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] q) ≤
      birkhoffSum f ψ len q := by
  classical
  let A_low : Finset (ℕ × ℕ) :=
    (Finset.range (k + 1)).biUnion fun i ↦ (Finset.range (N i)).image (fun l ↦ (i, l))
  let A_mid : Finset (ℕ × ℕ) := (Finset.range j).image (fun l ↦ (k + 1, l))
  have hA_disj : Disjoint A_low A_mid := by
    rw [Finset.disjoint_left]
    rintro ⟨i, l⟩ h1 h2
    obtain ⟨i', hi', heq1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨l₁, _, heq1'⟩ := Finset.mem_image.mp heq1
    obtain ⟨l₂, _, heq2⟩ := Finset.mem_image.mp h2
    have hi1 : i' < k + 1 := Finset.mem_range.mp hi'
    have hp1 : i = i' := (Prod.mk.inj heq1').1.symm
    have hp2 : i = k + 1 := (Prod.mk.inj heq2).1.symm
    omega
  let P : Finset (ℕ × ℕ) := A_low ∪ A_mid
  let I : ℕ × ℕ → Finset ℕ := fun p ↦
    Finset.Ico (moranSubwordStart n m N p.1 p.2) (moranSubwordStart n m N p.1 p.2 + n p.1)
  have hP_sub_range : ∀ p ∈ P, p.2 < N p.1 ∧ moranSubwordStart n m N p.1 p.2 + n p.1 ≤ len := by
    intro ⟨i, l⟩ hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨i', hi', hmem⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨l', hl', heq⟩ := Finset.mem_image.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Finset.mem_range] at hi' hl'
      exact ⟨hl', (moranSubwordStart_add_le_moranTreeTime n m N (Nat.lt_succ_iff.mp hi') hl').trans
        ((Nat.le_add_right _ _).trans hdecomp_le)⟩
    · obtain ⟨l', hl', heq⟩ := Finset.mem_image.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Finset.mem_range] at hl'
      refine ⟨hl'.trans_le hj, ?_⟩
      have h1 : moranSubwordStart n m N (k + 1) l' + n (k + 1) ≤
          moranTreeTime n m N k + (l' + 1) * (n (k + 1) + m (k + 1)) := by
        rw [moranSubwordStart_succ]; ring_nf; omega
      have h2 : (l' + 1) * (n (k + 1) + m (k + 1)) ≤ j * (n (k + 1) + m (k + 1)) :=
        Nat.mul_le_mul_right _ hl'
      dsimp only
      omega
  have hI_disj : (P : Set (ℕ × ℕ)).PairwiseDisjoint I := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hlt_disj : ∀ {a b : ℕ × ℕ}, a ∈ P → b ∈ P →
        (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) →
        moranSubwordStart n m N a.1 a.2 + n a.1 ≤ moranSubwordStart n m N b.1 b.2 := by
      intro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ ha _ hord
      have hN₁ := (hP_sub_range (i₁, l₁) ha).1
      rcases hord with hi | ⟨rfl, hl⟩
      · have h1 := moranSubwordStart_add_le_moranTreeTime n m N (le_rfl : i₁ ≤ i₁) hN₁
        obtain ⟨i₂', rfl⟩ : ∃ i₂', i₂ = i₂' + 1 := ⟨i₂ - 1, by omega⟩
        have h2 : moranTreeTime n m N i₁ ≤ moranTreeTime n m N i₂' :=
          moranTreeTime_mono hn hN (by omega : i₁ ≤ i₂')
        have h3 : moranTreeTime n m N i₂' ≤ moranSubwordStart n m N (i₂' + 1) l₂ := by
          rw [moranSubwordStart_succ]; omega
        exact h1.trans (h2.trans h3)
      · have h1 : moranSubwordStart n m N i₁ l₁ + n i₁ ≤
            moranSubwordStart n m N i₁ l₁ + (n i₁ + m i₁) := by omega
        have h2 : moranSubwordStart n m N i₁ l₁ + (n i₁ + m i₁) ≤
            moranSubwordStart n m N i₁ l₂ := by
          cases i₁ with
          | zero =>
            simp only [moranSubwordStart_zero]
            have hmul : (l₁ + 1) * (n 0 + m 0) ≤ l₂ * (n 0 + m 0) :=
              Nat.mul_le_mul_right _ hl
            linarith
          | succ i₁' =>
            simp only [moranSubwordStart_succ]
            have hmul : (l₁ + 1) * (n (i₁' + 1) + m (i₁' + 1)) ≤
                l₂ * (n (i₁' + 1) + m (i₁' + 1)) := Nat.mul_le_mul_right _ hl
            linarith
        exact h1.trans h2
    have hdisj_of_le : ∀ {a b : ℕ × ℕ},
        moranSubwordStart n m N a.1 a.2 + n a.1 ≤ moranSubwordStart n m N b.1 b.2 →
        Disjoint (I a) (I b) := fun h ↦ by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [I, Finset.mem_Ico] at ht1 ht2
      omega
    rcases lt_trichotomy p₁.1 p₂.1 with hi_lt | hi_eq | hi_gt
    · exact hdisj_of_le (hlt_disj hp₁ hp₂ (Or.inl hi_lt))
    · rcases lt_trichotomy p₁.2 p₂.2 with hl_lt | hl_eq | hl_gt
      · exact hdisj_of_le (hlt_disj hp₁ hp₂ (Or.inr ⟨hi_eq, hl_lt⟩))
      · exact absurd (Prod.ext hi_eq hl_eq) hne
      · exact (hdisj_of_le (hlt_disj hp₂ hp₁ (Or.inr ⟨hi_eq.symm, hl_gt⟩))).symm
    · exact (hdisj_of_le (hlt_disj hp₂ hp₁ (Or.inl hi_gt))).symm
  have hsum_I : ∀ p : ℕ × ℕ,
      (∑ t ∈ I p, ψ (f^[t] q)) = birkhoffSum f ψ (n p.1) (f^[moranSubwordStart n m N p.1 p.2] q) :=
    fun p ↦ by
      dsimp only [I]
      rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left, birkhoffSum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Function.iterate_add_apply, add_comm t (moranSubwordStart n m N p.1 p.2)]
  let F : ℕ × ℕ → ℝ := fun p ↦ birkhoffSum f ψ (n p.1) (f^[moranSubwordStart n m N p.1 p.2] q)
  have hsum_low : ∑ p ∈ A_low, F p =
      ∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i), F (i, l) := by
    dsimp only [A_low]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      obtain ⟨_, _, heq1⟩ := Finset.mem_image.mp ha
      obtain ⟨_, _, heq2⟩ := Finset.mem_image.mp hb
      exact hne ((Prod.mk.inj heq1).1.trans (Prod.mk.inj heq2).1.symm)
  have hsum_mid : ∑ p ∈ A_mid, F p = ∑ l ∈ Finset.range j, F (k + 1, l) :=
    Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2
  have hlhs_eq :
      (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i), F (i, l)) +
        ∑ l ∈ Finset.range j, F (k + 1, l) =
      ∑ p ∈ P, ∑ t ∈ I p, ψ (f^[t] q) := by
    simp_rw [hsum_I]
    dsimp only [P]
    rw [Finset.sum_union hA_disj, hsum_low, hsum_mid]
  change (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i), F (i, l)) +
      ∑ l ∈ Finset.range j, F (k + 1, l) ≤ _
  rw [hlhs_eq, ← Finset.sum_biUnion (fun p₁ hp₁ p₂ hp₂ hne ↦ hI_disj hp₁ hp₂ hne), birkhoffSum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_) (fun _ _ _ ↦ hψ_nn _)
  obtain ⟨p, hpP, htp⟩ := Finset.mem_biUnion.mp ht
  rw [Finset.mem_range]
  exact (Finset.mem_Ico.mp htp).2.trans_le (hP_sub_range p hpP).2

/-- **Lemma 3.17**: nonnegative-potential upper bound on the witness word
product weight along any `w : MoranTreeWord S N r` with `moranTreeMap ... r w ∈ B_len(q, ε₀ / 2)`.
-/
theorem moranTree_witness_weight_le {X : Type*} [PseudoMetricSpace X]
    {f : X → X} {ψ : X → ℝ} (hψ : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    {n m N : ℕ → ℕ} {S : ℕ → Finset X} {ε₀ : ℝ} [CompactSpace X]
    (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 5)
    {k j len r : ℕ} (hj : j < N (k + 1)) (hkr : k + 1 ≤ r)
    (hdecomp_le : moranTreeTime n m N k + j * (n (k + 1) + m (k + 1)) ≤ len)
    {q : X} {w : MoranTreeWord S N r}
    (hw : moranTreeMap hn hN hgap hε₀ r w ∈ Dynamics.bowenBall f len q (ε₀ / 2)) :
    (∏ i : Fin (k + 1), moranWordClusterWeight f ψ ε₀ n i.1 (w ⟨i.1, by omega⟩)) *
        (∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
          moranStageWeight f ψ ε₀ (n (k + 1)) (w ⟨k + 1, by omega⟩ l : X)) ≤
      Real.exp (birkhoffSum f ψ len q * Real.log (1 / (5 * ε₀)) +
        (len : ℝ) * potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀))) := by
  classical
  let z : X := moranTreeMap hn hN hgap hε₀ r w
  have hlen_pos : 1 ≤ len :=
    (one_le_moranTreeTime hn hN k).trans ((Nat.le_add_right _ _).trans hdecomp_le)
  have hdzq : Dynamics.bowenDist f len z q < ε₀ / 2 :=
    (Dynamics.mem_bowenBall_iff_bowenDist_lt hlen_pos).mp hw
  have hlog_pos : 0 < Real.log (1 / (5 * ε₀)) :=
    log_one_div_pos_mb (by linarith) (by linarith)
  have hsub_osc : ∀ (i : ℕ) (hik : i ≤ k + 1) (l : Fin (N i))
      (hst_le : moranSubwordStart n m N i l.1 + n i ≤ len),
      birkhoffSum f ψ (n i) (w ⟨i, Nat.lt_succ_of_le (hik.trans hkr)⟩ l : X) ≤
        birkhoffSum f ψ (n i) (f^[moranSubwordStart n m N i l.1] q) +
          (n i : ℝ) * potentialOsc ψ ε₀ := fun i hik l hst_le ↦ by
    let st := moranSubwordStart n m N i l.1
    have hd1 : Dynamics.bowenDist f (n i) (f^[st] q) (f^[st] z) < ε₀ / 2 := by
      rw [Dynamics.bowenDist_comm]
      exact (bowenDist_iterate_le_of_add_le f hst_le z q).trans_lt hdzq
    have hd2 : Dynamics.bowenDist f (n i) (f^[st] z)
        (w ⟨i, Nat.lt_succ_of_le (hik.trans hkr)⟩ l : X) < ε₀ / 2 :=
      moranTreeMap_subword_eq_cluster_lt_half hn hN hgap hε₀ (hik.trans hkr) w l
    have htri := Dynamics.bowenDist_triangle f (n i) (f^[st] q) (f^[st] z)
      (w ⟨i, Nat.lt_succ_of_le (hik.trans hkr)⟩ l : X)
    have hball : (w ⟨i, Nat.lt_succ_of_le (hik.trans hkr)⟩ l : X) ∈
        Dynamics.bowenBall f (n i) (f^[st] q) ε₀ := by
      rw [Dynamics.mem_bowenBall_iff_bowenDist_lt (hn i), Dynamics.bowenDist_comm]
      linarith
    have hosc := abs_birkhoffSum_sub_le_potentialOsc hψ hball
    linarith [(le_abs_self _).trans hosc]
  let g_term : ℕ → ℕ → ℝ := fun i l ↦
    Real.exp ((birkhoffSum f ψ (n i) (f^[moranSubwordStart n m N i l] q) +
      (n i : ℝ) * potentialOsc ψ ε₀) * Real.log (1 / (5 * ε₀)))
  have hlow_le :
      (∏ i : Fin (k + 1), moranWordClusterWeight f ψ ε₀ n i.1 (w ⟨i.1, by omega⟩)) ≤
        ∏ i ∈ Finset.range (k + 1), ∏ l ∈ Finset.range (N i), g_term i l := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ ∏ l ∈ Finset.range (N i), g_term i l) (k + 1)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (moranWordClusterWeight_pos _ _ _ _ _ _).le)
      fun i _ ↦ ?_
    rw [moranWordClusterWeight_def, ← Fin.prod_univ_eq_prod_range (fun l ↦ g_term i.1 l) (N i.1)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (moranStageWeight_pos _ _ _ _ _).le) fun l _ ↦ ?_
    rw [moranStageWeight_def]
    have hst_le : moranSubwordStart n m N i.1 l.1 + n i.1 ≤ len :=
      (moranSubwordStart_add_le_moranTreeTime n m N (Nat.lt_succ_iff.mp i.2) l.2).trans
        ((Nat.le_add_right _ _).trans hdecomp_le)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (hsub_osc i.1 (by omega) l hst_le) hlog_pos.le)
  have hmid_le :
      (∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
          moranStageWeight f ψ ε₀ (n (k + 1)) (w ⟨k + 1, by omega⟩ l : X)) ≤
        ∏ l ∈ Finset.range j, g_term (k + 1) l := by
    have hbij : (∏ l ∈ (Finset.univ : Finset (Fin (N (k + 1)))).filter (fun l ↦ l.1 < j),
          g_term (k + 1) l.1) = ∏ l ∈ Finset.range j, g_term (k + 1) l :=
      Finset.prod_bij (fun l _ ↦ l.1)
        (fun l hl ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hl).2)
        (fun a _ b _ h ↦ Fin.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_range.mp hx).trans hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [← hbij]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (moranStageWeight_pos _ _ _ _ _).le) fun l hl ↦ ?_
    rw [moranStageWeight_def]
    have hl_lt : l.1 < j := (Finset.mem_filter.mp hl).2
    have hst_le : moranSubwordStart n m N (k + 1) l.1 + n (k + 1) ≤ len := by
      have h1 : moranSubwordStart n m N (k + 1) l.1 + n (k + 1) ≤
          moranTreeTime n m N k + (l.1 + 1) * (n (k + 1) + m (k + 1)) := by
        rw [moranSubwordStart_succ]; ring_nf; omega
      have h2 : (l.1 + 1) * (n (k + 1) + m (k + 1)) ≤ j * (n (k + 1) + m (k + 1)) :=
        Nat.mul_le_mul_right _ hl_lt
      omega
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (hsub_osc (k + 1) le_rfl l hst_le) hlog_pos.le)
  have hprod_eq :
      (∏ i ∈ Finset.range (k + 1), ∏ l ∈ Finset.range (N i), g_term i l) *
        (∏ l ∈ Finset.range j, g_term (k + 1) l) =
      Real.exp (((∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
          (birkhoffSum f ψ (n i) (f^[moranSubwordStart n m N i l] q) +
            (n i : ℝ) * potentialOsc ψ ε₀)) +
        ∑ l ∈ Finset.range j,
          (birkhoffSum f ψ (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] q) +
            (n (k + 1) : ℝ) * potentialOsc ψ ε₀)) * Real.log (1 / (5 * ε₀))) := by
    simp only [g_term, ← Real.exp_sum, ← Real.exp_add, ← Finset.sum_mul, ← add_mul]
  refine (mul_le_mul hlow_le hmid_le
      (Finset.prod_nonneg fun _ _ ↦ (moranStageWeight_pos _ _ _ _ _).le)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans ?_
  rw [hprod_eq]
  refine Real.exp_le_exp.mpr ?_
  have hsplit_sum :
      (∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
          (birkhoffSum f ψ (n i) (f^[moranSubwordStart n m N i l] q) +
            (n i : ℝ) * potentialOsc ψ ε₀)) +
        ∑ l ∈ Finset.range j,
          (birkhoffSum f ψ (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] q) +
            (n (k + 1) : ℝ) * potentialOsc ψ ε₀) =
      ((∑ i ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (N i),
          birkhoffSum f ψ (n i) (f^[moranSubwordStart n m N i l] q)) +
        ∑ l ∈ Finset.range j,
          birkhoffSum f ψ (n (k + 1)) (f^[moranSubwordStart n m N (k + 1) l] q)) +
      (moranUsedLen n N k j : ℝ) * potentialOsc ψ ε₀ := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc]
    rw [← Finset.sum_mul, moranUsedLen_apply]
    push_cast
    ring
  rw [hsplit_sum, add_mul]
  have hbirk_le := birkhoffSum_subword_sum_le_of_nonneg f hψ_nn hn hN hj.le hdecomp_le q
  have hused_le : (moranUsedLen n N k j : ℝ) ≤ (len : ℝ) := by
    exact_mod_cast moranUsedLen_le_of_decomp n m N hdecomp_le
  have hosc_le := mul_le_mul_of_nonneg_right hused_le (potentialOsc_nonneg ψ ε₀)
  refine add_le_add (mul_le_mul_of_nonneg_right hbirk_le hlog_pos.le) ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hosc_le hlog_pos.le

/-- **Lemma 3.19**: lower bound on the Riesz tree denominator
`κ_k * M_{k+1}^j ≥ exp((moranUsedLen n N k j : ℝ) * (C_rate - 4 * γ))`. -/
theorem moranTreeNorm_mul_pow_ge {X : Type*} (f : X → X) (ψ : X → ℝ) (ε₀ : ℝ)
    (n : ℕ → ℕ) (S : ℕ → Finset X) (N : ℕ → ℕ) {C_rate γ : ℝ}
    (hpart : ∀ i, Real.exp ((n i : ℝ) * (C_rate - 4 * γ)) ≤ moranStagePartSum f ψ ε₀ (n i) (S i))
    (k j : ℕ) :
    Real.exp ((moranUsedLen n N k j : ℝ) * (C_rate - 4 * γ)) ≤
      moranTreeNorm f ψ ε₀ n S N k * (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ j := by
  let r : ℝ := C_rate - 4 * γ
  have hnorm_ge : Real.exp ((∑ i ∈ Finset.range (k + 1), ((N i * n i : ℕ) : ℝ)) * r) ≤
      moranTreeNorm f ψ ε₀ n S N k := by
    rw [moranTreeNorm_def, Finset.sum_mul, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
    calc Real.exp (((N i * n i : ℕ) : ℝ) * r)
        = Real.exp ((N i : ℝ) * ((n i : ℝ) * r)) := by push_cast; ring_nf
      _ = (Real.exp ((n i : ℝ) * r)) ^ N i := Real.exp_nat_mul _ (N i)
      _ ≤ (moranStagePartSum f ψ ε₀ (n i) (S i)) ^ N i :=
          pow_le_pow_left₀ (Real.exp_pos _).le (hpart i) (N i)
  have hpow_ge : Real.exp (((j * n (k + 1) : ℕ) : ℝ) * r) ≤
      (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ j := by
    calc Real.exp (((j * n (k + 1) : ℕ) : ℝ) * r)
        = Real.exp ((j : ℝ) * ((n (k + 1) : ℝ) * r)) := by push_cast; ring_nf
      _ = (Real.exp ((n (k + 1) : ℝ) * r)) ^ j := Real.exp_nat_mul _ j
      _ ≤ (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ j :=
          pow_le_pow_left₀ (Real.exp_pos _).le (hpart (k + 1)) j
  have hcast : (moranUsedLen n N k j : ℝ) =
      (∑ i ∈ Finset.range (k + 1), ((N i * n i : ℕ) : ℝ)) + ((j * n (k + 1) : ℕ) : ℝ) := by
    rw [moranUsedLen_apply]; norm_cast
  have hnorm_nn : 0 ≤ moranTreeNorm f ψ ε₀ n S N k := by
    rw [moranTreeNorm_def]
    refine Finset.prod_nonneg fun i _ ↦ pow_nonneg ?_ _
    rw [moranStagePartSum_apply]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  rw [hcast, add_mul, Real.exp_add]
  exact mul_le_mul hnorm_ge hpow_ge (Real.exp_pos _).le hnorm_nn

/-- **Lemma 3.20**: asymptotic Bowen-ball limsup upper bound for
`moranTreeProbMeasure` at radius `ε₀ / 2` with `5 * ε₀` potential weight, valid unconditionally
for all real `C_rate` regardless of the sign of `C_rate - 4 * γ`. -/
theorem limsup_moranTreeProbMeasure_bowenBall_le {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {f : X → X} (hf : Continuous f) {ψ : X → ℝ}
    (hψ : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x) {n m N : ℕ → ℕ} {S : ℕ → Finset X}
    {ε₀ C_rate γ : ℝ} (hn : ∀ k, 1 ≤ n k) (hN : ∀ k, 1 ≤ N k)
    (hgap : ∀ k, IsSpecGap f (ε₀ / 2 ^ (k + 7)) (m k)) (hε₀ : 0 < ε₀) (hε₀_lt : ε₀ < 1 / 5)
    (hγ : 0 < γ) (hS_ne : ∀ i, (S i).Nonempty)
    (hS_sep : ∀ k, ∀ x ∈ S k, ∀ y ∈ S k, x ≠ y → 9 * ε₀ / 8 < Dynamics.bowenDist f (n k) x y)
    (hm_div_n : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) atTop (𝓝 0))
    (hN_div₁ : Tendsto (fun k ↦ ((n (k + 1) : ℝ) + (m (k + 1) : ℝ)) / (N k : ℝ)) atTop (𝓝 0))
    (hpart : ∀ i, Real.exp ((n i : ℝ) * (C_rate - 4 * γ)) ≤ moranStagePartSum f ψ ε₀ (n i) (S i)) :
    ∃ L₀ : ℕ, ∀ len ≥ L₀, ∀ q : X,
      limsup (fun r ↦ (moranTreeProbMeasure ψ hn hN hgap hε₀ hS_ne r : Measure X)
          (Dynamics.bowenBall f len q (ε₀ / 2))) atTop ≤
        potWeight f (5 * ε₀) (C_rate - 5 * γ - potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀)))
          ψ q len := by
  let δ : ℝ := γ / (|C_rate - 4 * γ| + 1)
  have hδ : 0 < δ := div_pos hγ (by positivity)
  obtain ⟨K, L₁, _, hgap_lim⟩ := exists_moranGapCount_le_mul_of_atTop hn hN hm_div_n hN_div₁ hδ
  let L₀ : ℕ := max L₁ (moranTreeTime n m N 0)
  refine ⟨L₀, fun len hlen q ↦ ?_⟩
  obtain ⟨k, j, hj_lt, _, hk_lt, hdecomp_le, hdecomp_lt⟩ :=
    exists_moranTree_decomp hn hN ((le_max_right _ _).trans hlen)
  have hgap_bd := (hgap_lim ((le_max_left _ _).trans hlen) hdecomp_le hk_lt).2
  have hused_le : (moranUsedLen n N k j : ℝ) ≤ (len : ℝ) := by
    exact_mod_cast moranUsedLen_le_of_decomp n m N hdecomp_le
  have hlen_le_add : (len : ℝ) ≤ (moranUsedLen n N k j : ℝ) + (moranGapCount n m N k j : ℝ) := by
    exact_mod_cast le_moranUsedLen_add_moranGapCount hN hdecomp_lt
  have hdiff_nn : 0 ≤ (len : ℝ) - (moranUsedLen n N k j : ℝ) := by linarith
  have hdiff_le : (len : ℝ) - (moranUsedLen n N k j : ℝ) ≤ (moranGapCount n m N k j : ℝ) := by
    linarith
  have hden_exp : (len : ℝ) * (C_rate - 5 * γ) ≤ (moranUsedLen n N k j : ℝ) * (C_rate - 4 * γ) := by
    have hprod_le : (C_rate - 4 * γ) * ((len : ℝ) - (moranUsedLen n N k j : ℝ)) ≤
        |C_rate - 4 * γ| * (moranGapCount n m N k j : ℝ) :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _))
    have hgap_mul : |C_rate - 4 * γ| * (moranGapCount n m N k j : ℝ) ≤ γ * (len : ℝ) := by
      calc |C_rate - 4 * γ| * (moranGapCount n m N k j : ℝ)
          ≤ |C_rate - 4 * γ| * (δ * (len : ℝ)) :=
            mul_le_mul_of_nonneg_left hgap_bd (abs_nonneg _)
        _ = (|C_rate - 4 * γ| * δ) * (len : ℝ) := by ring
        _ ≤ γ * (len : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            calc |C_rate - 4 * γ| * (γ / (|C_rate - 4 * γ| + 1))
                = γ * (|C_rate - 4 * γ| / (|C_rate - 4 * γ| + 1)) := by ring
              _ ≤ γ * 1 := mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (by linarith [abs_nonneg (C_rate - 4 * γ)]))
                  hγ.le
              _ = γ := mul_one γ
    linarith
  let s : ℝ := C_rate - 5 * γ - potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with r hr
  rcases moranTreeProbMeasure_bowenBall_le hf ψ hn hN hgap hε₀ hS_ne hS_sep hj_lt hr
      hdecomp_le q with
    h0 | ⟨w, hw_mem, hw_le⟩
  · rw [h0]; exact bot_le
  · refine hw_le.trans ?_
    rw [potWeight_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum := moranTree_witness_weight_le hψ hψ_nn hn hN hgap hε₀ hε₀_lt hj_lt hr hdecomp_le
      hw_mem
    have hden : Real.exp ((len : ℝ) * (C_rate - 5 * γ)) ≤
        moranTreeNorm f ψ ε₀ n S N k *
          (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ j :=
      (Real.exp_le_exp.mpr hden_exp).trans (moranTreeNorm_mul_pow_ge f ψ ε₀ n S N hpart k j)
    have hden_pos : 0 < Real.exp ((len : ℝ) * (C_rate - 5 * γ)) := Real.exp_pos _
    calc _ / (moranTreeNorm f ψ ε₀ n S N k *
            (moranStagePartSum f ψ ε₀ (n (k + 1)) (S (k + 1))) ^ j)
        ≤ Real.exp (birkhoffSum f ψ len q * Real.log (1 / (5 * ε₀)) +
              (len : ℝ) * potentialOsc ψ ε₀ * Real.log (1 / (5 * ε₀))) /
            Real.exp ((len : ℝ) * (C_rate - 5 * γ)) :=
          div_le_div₀ (Real.exp_pos _).le hnum hden_pos hden
      _ = Real.exp (-s * (len : ℝ) + birkhoffSum f ψ len q * Real.log (1 / (5 * ε₀))) := by
          rw [← Real.exp_sub]; congr 1; dsimp only [s]; ring

end BallUpperBounds

end Papers.arxiv_2407_15027
