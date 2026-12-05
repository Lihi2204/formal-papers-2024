module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Edward D. Weinberger,
"Towards a Theory of Pragmatic Information", arXiv:2403.12324 (v8),
https://arxiv.org/abs/2403.12324. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_12324/README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Basic
public import Papers.arxiv_2403_12324.SingleMessage

import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProbabilityMassFunction.Finite
import TauCeti.Probability.StrongLaw

/-!
# Pragmatic Information of an Ensemble of Messages

Formalization of Section 3 and Section 3.2 (excluding Theorem 3.2.3 and the worked Boolean
example) of Edward D. Weinberger, *Towards a Theory of Pragmatic Information*
(`arXiv:2403.12324v8`): sample average pragmatic information $\Phi_N$, empirical-frequency
convergence, Birkhoff pointwise ergodic theorem with a `Bool` ergodic witness, Kolmogorov SLLN
for pairwise i.i.d. messages and `Measure.infinitePi`, Theorem 3.2.1, pragmatically definitive
ensembles, Theorem 3.2.2 (plus an uncoupled-$k$ counterexample), and Theorem 3.2.4 (Chain Rule).

## Main declarations

- **Section 3 preamble**: `sampleAvgPragmaticInfo`, `sampleAvgPragmaticInfo_eq_sum_empiricalFreq`,
  `tendsto_sampleAvgPragmaticInfo_of_empiricalFreq`, `ensemblePragmaticInfo_eq_sum_joint`,
  `sampleAvgPragmaticInfo_eq_birkhoffAverage`, `ae_tendsto_sampleAvgPragmaticInfo_of_ergodic`,
  `ae_tendsto_empiricalFreq_of_ergodic`, `exists_ergodic_bool_tendsto_sampleAvgPragmaticInfo`,
  `ae_tendsto_sampleAvgPragmaticInfo_of_iid`, `ae_tendsto_sampleAvgPragmaticInfo_infinitePi`.
- **Section 3.2**: `ensemblePragmaticInfo_nonneg`, `ensemblePragmaticInfo_eq_zero_iff`,
  `ensemblePragmaticInfo_eq_zero_iff_of_pos`, `IsPragmaticallyDefinitiveEnsemble`,
  `isPragmaticallyDefinitiveEnsemble_unitDist`, `ensemblePragmaticInfo_unitDist`,
  `ensemblePragmaticInfo_eq_neg_sum_of_isPragmaticallyDefinitiveEnsemble`,
  `ensemblePragmaticInfo_le_neg_sum_mul_logb`, `neg_sum_mul_logb_le_sup'_neg_logb`,
  `ensemblePragmaticInfo_le_sup'_neg_logb`,
  `exists_map_ensemblePragmaticInfo_le_neg_sum_mul_logb_le_sup'`,
  `exists_bool_not_ensemblePragmaticInfo_le_neg_sum_mul_logb_arbitrary_map`,
  `jointEnsemblePragmaticInfo`, `condEnsemblePragmaticInfo`, `ensemblePragmaticInfo_chain_rule`.

## Source correspondence

In `082526_first_prag_info_paper.tex`:
- Section 3 preamble and Definition (lines 249–274): `sampleAvgPragmaticInfo`,
  `sampleAvgPragmaticInfo_def`, `sampleAvgPragmaticInfo_eq_sum_empiricalFreq`,
  `tendsto_sampleAvgPragmaticInfo_of_empiricalFreq`, `ensemblePragmaticInfo_eq_sum_joint`,
  `sampleAvgPragmaticInfo_eq_birkhoffAverage`, `ae_tendsto_sampleAvgPragmaticInfo_of_ergodic`,
  `ae_tendsto_empiricalFreq_of_ergodic`, `exists_ergodic_bool_tendsto_sampleAvgPragmaticInfo`,
  `ae_tendsto_sampleAvgPragmaticInfo_of_iid`, `ae_tendsto_sampleAvgPragmaticInfo_infinitePi`.
- Section 3.2, Theorem 3.2.1 (lines 329–332): `ensemblePragmaticInfo_nonneg`,
  `ensemblePragmaticInfo_eq_zero_iff`, `ensemblePragmaticInfo_eq_zero_iff_of_pos`.
- Section 3.2, Definition (Pragmatically definitive ensemble, lines 334–342):
  `IsPragmaticallyDefinitiveEnsemble`, `isPragmaticallyDefinitiveEnsemble_def`,
  `isPragmaticallyDefinitiveEnsemble_iff`, `isPragmaticallyDefinitiveEnsemble_unitDist`,
  `ensemblePragmaticInfo_unitDist`,
  `ensemblePragmaticInfo_eq_neg_sum_of_isPragmaticallyDefinitiveEnsemble`.
- Section 3.2, Theorem 3.2.2 (lines 344–349): `ensemblePragmaticInfo_le_neg_sum_mul_logb`,
  `neg_sum_mul_logb_le_sup'_neg_logb`, `ensemblePragmaticInfo_le_sup'_neg_logb`,
  `exists_map_ensemblePragmaticInfo_le_neg_sum_mul_logb_le_sup'`,
  `exists_bool_not_ensemblePragmaticInfo_le_neg_sum_mul_logb_arbitrary_map`.
- Section 3.2, Definitions and Theorem 3.2.4 (`\label{PragmaticInfoChainRule}`, lines 356–391):
  `jointEnsemblePragmaticInfo`, `jointEnsemblePragmaticInfo_def`,
  `jointEnsemblePragmaticInfo_eq_sum_pragmaticInfo`,
  `jointEnsemblePragmaticInfo_eq_sum_fullJoint`, `condEnsemblePragmaticInfo`,
  `condEnsemblePragmaticInfo_def`, `ensemblePragmaticInfo_chain_rule`.

(Theorem 3.2.3 is formalized in `WrongCode`, and the worked Boolean example and Section 3.3 in
`PragmaticIndependence`.)

## Formalization notes

- **Section 3.2, pragmatically definitive ensembles and Theorem 3.2.2
  (`082526_first_prag_info_paper.tex`, lines 334–349)**:
  The map $k : \mathcal{M} \to \Omega$ in `082526_first_prag_info_paper.tex` (lines 334–349) is
  introduced for a pragmatically definitive ensemble $p_{i|m} = \delta_{i, k(m)}$ (equality:
  `ensemblePragmaticInfo_unitDist`,
  `ensemblePragmaticInfo_eq_neg_sum_of_isPragmaticallyDefinitiveEnsemble`). For a general ensemble,
  $\Phi_\Delta(\mathcal{M}; \Omega) \le -\sum_m \varphi_m \log_2 q_{k(m)}$ requires
  $q_{k(m)} \le q_i$ on the support of $\mathbf{p}_m$
  (`ensemblePragmaticInfo_le_neg_sum_mul_logb`; an explicit support-minimizing map $k$ witnessing
  both inequalities is given by `exists_map_ensemblePragmaticInfo_le_neg_sum_mul_logb_le_sup'`) and
  fails if $k : \mathcal{M} \to \Omega$ is uncoupled from $\mathbf{p}_m$
  (`exists_bool_not_ensemblePragmaticInfo_le_neg_sum_mul_logb_arbitrary_map`), whereas the global
  bound $\Phi_\Delta(\mathcal{M}; \Omega) \le \max_i (-\log_2 q_i)$ holds unconditionally
  (`ensemblePragmaticInfo_le_sup'_neg_logb`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open InformationTheory MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2403_12324

/-! ### Sample average pragmatic information, ergodic limit, and SLLN -/

section SampleAverage

/-- Sample average pragmatic information
$\Phi_N = \frac{1}{N} \sum_{k=0}^{N-1} D_\Delta(\mathbf{p}_{M_k} \Vert \mathbf{q})$ accrued
over the first $N$ messages of a message sequence `seq : ℕ → M`. -/
def sampleAvgPragmaticInfo {M Ω : Type*} [Fintype Ω] (p : M → Ω → ℝ) (q : Ω → ℝ)
    (seq : ℕ → M) (N : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N, pragmaticInfo (p (seq k)) q) / (N : ℝ)

/-- Definitional unfolding of `sampleAvgPragmaticInfo`. -/
lemma sampleAvgPragmaticInfo_def {M Ω : Type*} [Fintype Ω] (p : M → Ω → ℝ) (q : Ω → ℝ)
    (seq : ℕ → M) (N : ℕ) :
    sampleAvgPragmaticInfo p q seq N =
      (∑ k ∈ Finset.range N, pragmaticInfo (p (seq k)) q) / (N : ℝ) := by rfl

/-- Decomposition of the $N$-sample average pragmatic information $\Phi_N$ into a sum over the
message alphabet $M$ weighted by the empirical sampling frequencies
$\frac{1}{N} |\{k < N : M_k = m\}|$. -/
theorem sampleAvgPragmaticInfo_eq_sum_empiricalFreq {M Ω : Type*} [Fintype M] [DecidableEq M]
    [Fintype Ω] (p : M → Ω → ℝ) (q : Ω → ℝ) (seq : ℕ → M) (N : ℕ) :
    sampleAvgPragmaticInfo p q seq N =
      ∑ m : M, (((Finset.range N).filter (fun k ↦ seq k = m)).card : ℝ) / (N : ℝ) *
        pragmaticInfo (p m) q := by
  rw [sampleAvgPragmaticInfo_def]
  have hsum :
      (∑ k ∈ Finset.range N, pragmaticInfo (p (seq k)) q) =
        ∑ m : M, (((Finset.range N).filter (fun k ↦ seq k = m)).card : ℝ) *
          pragmaticInfo (p m) q := by
    have hpoint : ∀ k : ℕ,
        pragmaticInfo (p (seq k)) q =
          ∑ m : M, if seq k = m then pragmaticInfo (p m) q else 0 := fun k ↦ by simp
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_div_right_comm]

/-- **Empirical-frequency convergence of sample-average pragmatic information**: if the empirical
frequency of each message $m \in \mathcal{M}$ in `seq` converges to $\varphi_m$ as $N \to \infty$,
then the sample-average pragmatic information $\Phi_N$ converges to the ensemble pragmatic
information $\Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem tendsto_sampleAvgPragmaticInfo_of_empiricalFreq {M Ω : Type*} [Fintype M] [DecidableEq M]
    [Fintype Ω] (φ : M → ℝ) (p : M → Ω → ℝ) (q : Ω → ℝ) (seq : ℕ → M)
    (hfreq : ∀ m : M, Tendsto
      (fun N : ℕ ↦ (((Finset.range N).filter (fun k ↦ seq k = m)).card : ℝ) / (N : ℝ))
      atTop (nhds (φ m))) :
    Tendsto (fun N : ℕ ↦ sampleAvgPragmaticInfo p q seq N)
      atTop (nhds (ensemblePragmaticInfo φ p q)) := by
  simp_rw [sampleAvgPragmaticInfo_eq_sum_empiricalFreq]
  rw [ensemblePragmaticInfo_def]
  exact tendsto_finsetSum Finset.univ fun m _ ↦ (hfreq m).mul_const (pragmaticInfo (p m) q)

/-- Joint-probability representation of ensemble pragmatic information: when
$p_{i,m} = \varphi_m p_{i|m}$ for all $i \in \Omega$ and $m \in \mathcal{M}$,
$\Phi_\Delta(\mathcal{M}; \Omega) = \sum_{i \in \Omega} \sum_{m \in \mathcal{M}}
p_{i,m} \log_2(p_{i|m} / q_i)$. -/
theorem ensemblePragmaticInfo_eq_sum_joint {M Ω : Type*} [Fintype M] [Fintype Ω]
    {φ : M → ℝ} {p : M → Ω → ℝ} {pJoint : Ω → M → ℝ} (q : Ω → ℝ)
    (hJoint : ∀ i m, pJoint i m = φ m * p m i) :
    ensemblePragmaticInfo φ p q =
      ∑ i : Ω, ∑ m : M, pJoint i m * Real.logb 2 (p m i / q i) := by
  rw [ensemblePragmaticInfo_eq_double_sum]
  simp_rw [hJoint]

private lemma comp_fintype_eq_sum_indicator {S M : Type*} [Fintype M] (M₀ : S → M) (f : M → ℝ) :
    (fun s ↦ f (M₀ s)) = fun s ↦ ∑ m : M, (M₀ ⁻¹' {m}).indicator (fun _ ↦ f m) s := by
  ext s
  rw [Finset.sum_eq_single (M₀ s)]
  · simp
  · intro m _ hm
    simp [Ne.symm hm]
  · intro hs
    exact False.elim (hs (Finset.mem_univ (M₀ s)))

private lemma integrable_comp_finite {S M : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] [Finite M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {M₀ : S → M} (hM : Measurable M₀) (f : M → ℝ) :
    Integrable (fun s ↦ f (M₀ s)) P := by
  let _ : Fintype M := Fintype.ofFinite M
  rw [comp_fintype_eq_sum_indicator M₀ f]
  exact integrable_finsetSum Finset.univ fun m _ ↦
    (integrable_const (f m)).indicator (hM (measurableSet_singleton m))

private lemma integral_comp_fintype {S M : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {M₀ : S → M} (hM : Measurable M₀) (f : M → ℝ) :
    ∫ s, f (M₀ s) ∂P = ∑ m : M, P.real (M₀ ⁻¹' {m}) * f m := by
  have hterm : ∀ m : M, Integrable ((M₀ ⁻¹' {m}).indicator (fun _ ↦ f m)) P := fun m ↦
    (integrable_const (f m)).indicator (hM (measurableSet_singleton m))
  rw [comp_fintype_eq_sum_indicator M₀ f, integral_finsetSum _ fun m _ ↦ hterm m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_indicator (hM (measurableSet_singleton m)), setIntegral_const, smul_eq_mul]

/-- Exact identification of the $N$-sample average pragmatic information along an orbit
$k \mapsto M_0(T^k x)$ with the Birkhoff time average of $y \mapsto D_\Delta(\mathbf{p}_{M_0(y)}
\Vert \mathbf{q})$. -/
theorem sampleAvgPragmaticInfo_eq_birkhoffAverage {X M Ω : Type*} [Fintype Ω]
    (T : X → X) (M₀ : X → M) (p : M → Ω → ℝ) (q : Ω → ℝ) (N : ℕ) (x : X) :
    sampleAvgPragmaticInfo p q (fun k ↦ M₀ (T^[k] x)) N =
      birkhoffAverage ℝ T (fun y ↦ pragmaticInfo (p (M₀ y)) q) N x := by
  rw [sampleAvgPragmaticInfo_def, birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]

/-- **Birkhoff Pointwise Ergodic Theorem for Ensemble Pragmatic Information**: for an ergodic
measure-preserving transformation $T$ of a probability space $(X, \mu)$ and a measurable
message-valued observable $M_0 : X \to M$ into a finite alphabet $M$, the sample-average
pragmatic information $\Phi_N$ along orbits converges $\mu$-almost everywhere to
$\Phi_\Delta(\mathcal{M}; \Omega)$ with stationary message weights $\varphi_m = \mu(M_0^{-1}(m))$.
-/
theorem ae_tendsto_sampleAvgPragmaticInfo_of_ergodic {X M Ω : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype Ω]
    {M₀ : X → M} (hM : Measurable M₀) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    ∀ᵐ x ∂μ, Tendsto (fun N ↦ sampleAvgPragmaticInfo p q (fun k ↦ M₀ (T^[k] x)) N)
      atTop (nhds (ensemblePragmaticInfo (fun m ↦ μ.real (M₀ ⁻¹' {m})) p q)) := by
  have hint : Integrable (fun y ↦ pragmaticInfo (p (M₀ y)) q) μ :=
    integrable_comp_finite hM (fun m ↦ pragmaticInfo (p m) q)
  have hint_eq : ∫ y, pragmaticInfo (p (M₀ y)) q ∂μ =
      ensemblePragmaticInfo (fun m ↦ μ.real (M₀ ⁻¹' {m})) p q := by
    rw [integral_comp_fintype hM (fun m ↦ pragmaticInfo (p m) q), ensemblePragmaticInfo_def]
  filter_upwards [hT.ae_tendsto_birkhoffAverage_integral hint] with x hx
  simp_rw [sampleAvgPragmaticInfo_eq_birkhoffAverage]
  rwa [hint_eq] at hx

/-- **Ergodic asymptotic empirical frequencies**: under an ergodic transformation $T$ of a
probability space $(X, \mu)$, the empirical visit frequency of each message $m \in M$ along
$k \mapsto M_0(T^k x)$ converges $\mu$-almost everywhere to $\mu(M_0^{-1}(m))$. -/
theorem ae_tendsto_empiricalFreq_of_ergodic {X M : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : Ergodic T μ)
    [Finite M] [DecidableEq M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {M₀ : X → M} (hM : Measurable M₀) :
    ∀ᵐ x ∂μ, ∀ m : M, Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter (fun k ↦ M₀ (T^[k] x) = m)).card : ℝ) / (N : ℝ))
      atTop (nhds (μ.real (M₀ ⁻¹' {m}))) := by
  rw [ae_all_iff]
  intro m
  have h_ind : ∀ N (x : X),
      birkhoffAverage ℝ T ((M₀ ⁻¹' {m}).indicator 1) N x =
        (((Finset.range N).filter (fun k ↦ M₀ (T^[k] x) = m)).card : ℝ) / (N : ℝ) := by
    intro N x
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul]
    congr 1
    have hpt : ∀ k : ℕ,
        ((M₀ ⁻¹' {m}).indicator (1 : X → ℝ)) (T^[k] x) =
          if M₀ (T^[k] x) = m then (1 : ℝ) else 0 := fun k ↦ by
      by_cases h : M₀ (T^[k] x) = m <;> simp [h]
    simp_rw [hpt]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  filter_upwards [hT.ae_tendsto_birkhoffAverage_indicator_prob (hM (measurableSet_singleton m))]
    with x hx
  simpa only [h_ind] using hx

private lemma ergodic_swap_uniform_bool :
    Ergodic (⇑(Equiv.swap false true)) (PMF.uniformFintype Bool).toMeasure := by
  have hT_meas : Measurable (⇑(Equiv.swap false true)) := measurable_of_countable _
  have hmap :
      (PMF.uniformFintype Bool).map (⇑(Equiv.swap false true)) = PMF.uniformFintype Bool := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases b <;> simp [PMF.uniformFintype_apply]
  have hmp :
      MeasurePreserving (⇑(Equiv.swap false true))
        (PMF.uniformFintype Bool).toMeasure (PMF.uniformFintype Bool).toMeasure :=
    ⟨hT_meas, by rw [PMF.toMeasure_map _ _ hT_meas, hmap]⟩
  refine Ergodic.of_preimage_eq hmp fun s _ hs ↦ ?_
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hfalse : false ∈ s
  · refine Or.inl (Eventually.of_forall fun b ↦ ?_)
    have htrue : true ∈ s := by rw [← hs]; simpa using hfalse
    cases b <;> assumption
  · refine Or.inr (Eventually.of_forall fun b ↦ ?_)
    have htrue : true ∉ s := fun h ↦ hfalse (by rw [← hs]; simpa using h)
    cases b <;> assumption

/-- **Non-vacuity ergodic witness on `Bool`**: the bit-flip involution `Equiv.swap false true`
is genuinely ergodic for `(PMF.uniformFintype Bool).toMeasure`, yielding a strictly positive
ensemble pragmatic information limit approached almost surely by the sample averages $\Phi_N$. -/
theorem exists_ergodic_bool_tendsto_sampleAvgPragmaticInfo :
    ∃ (μ : Measure Bool) (T : Bool → Bool) (M₀ : Bool → Bool)
      (p : Bool → Bool → ℝ) (q : Bool → ℝ),
      μ = (PMF.uniformFintype Bool).toMeasure ∧
      T = ⇑(Equiv.swap false true) ∧
      IsProbabilityMeasure μ ∧
      Ergodic T μ ∧
      (∀ m, 0 < μ.real (M₀ ⁻¹' {m})) ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      (∀ i, 0 < q i) ∧ (∑ i, q i = 1) ∧
      0 < ensemblePragmaticInfo (fun m ↦ μ.real (M₀ ⁻¹' {m})) p q ∧
      ∀ᵐ x ∂μ, Tendsto (fun N ↦ sampleAvgPragmaticInfo p q (fun k ↦ M₀ (T^[k] x)) N)
        atTop (nhds (ensemblePragmaticInfo (fun m ↦ μ.real (M₀ ⁻¹' {m})) p q)) := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let T : Bool → Bool := ⇑(Equiv.swap false true)
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  have hμ_meas : ∀ m : Bool, μ.real (id ⁻¹' {m}) = 1 / 2 := fun m ↦ by
    rw [Set.preimage_id, measureReal_def,
      (PMF.uniformFintype Bool).toMeasure_apply_singleton m (measurableSet_singleton m),
      PMF.uniformFintype_apply, Fintype.card_bool]
    norm_num
  have hinfo :
      ensemblePragmaticInfo (fun m ↦ μ.real (id ⁻¹' {m})) unitDist q = 1 := by
    rw [ensemblePragmaticInfo_def]
    have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    simp only [hμ_meas, pragmaticInfo_unitDist _ (show 0 < q _ by dsimp [q]; norm_num),
      q, hlog, Fintype.sum_bool]
    norm_num
  refine ⟨μ, T, id, unitDist, q, rfl, rfl, inferInstance, ergodic_swap_uniform_bool,
    fun m ↦ by rw [hμ_meas m]; norm_num, unitDist_nonneg, sum_unitDist,
    fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num, ?_, ?_⟩
  · rw [hinfo]; norm_num
  · exact ae_tendsto_sampleAvgPragmaticInfo_of_ergodic ergodic_swap_uniform_bool
      measurable_id unitDist q

/-- **Kolmogorov Strong Law of Large Numbers for i.i.d. messages**: for any sequence
`M_seq : ℕ → S → M` of pairwise independent, identically distributed measurable messages on a
probability space `(S, P)`, the sample-average pragmatic information $\Phi_N$ converges
$P$-almost everywhere to $\Phi_\Delta(\mathcal{M}; \Omega)$ with $\varphi_m = P(M_0^{-1}(m))$. -/
theorem ae_tendsto_sampleAvgPragmaticInfo_of_iid {S M Ω : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype Ω] {M_seq : ℕ → S → M}
    (hM : ∀ k, Measurable (M_seq k))
    (hindep : Pairwise fun i j ↦ IndepFun (M_seq i) (M_seq j) P)
    (hident : ∀ k, IdentDistrib (M_seq k) (M_seq 0) P P)
    (p : M → Ω → ℝ) (q : Ω → ℝ) :
    ∀ᵐ s ∂P, Tendsto (fun N ↦ sampleAvgPragmaticInfo p q (fun k ↦ M_seq k s) N)
      atTop (nhds (ensemblePragmaticInfo (fun m ↦ P.real (M_seq 0 ⁻¹' {m})) p q)) := by
  let f : M → ℝ := fun m ↦ pragmaticInfo (p m) q
  have hf : Measurable f := measurable_of_countable f
  have hint : Integrable (fun s ↦ f (M_seq 0 s)) P := integrable_comp_finite (hM 0) f
  have hindepX : Pairwise fun i j ↦
      IndepFun (fun s ↦ f (M_seq i s)) (fun s ↦ f (M_seq j s)) P :=
    fun i j hij ↦ (hindep hij).comp hf hf
  have hidentX : ∀ k, IdentDistrib (fun s ↦ f (M_seq k s)) (fun s ↦ f (M_seq 0 s)) P P :=
    fun k ↦ (hident k).comp hf
  have hint_eq : ∫ s, f (M_seq 0 s) ∂P =
      ensemblePragmaticInfo (fun m ↦ P.real (M_seq 0 ⁻¹' {m})) p q := by
    rw [integral_comp_fintype (hM 0) f, ensemblePragmaticInfo_def]
  filter_upwards [strong_law_ae_real (fun k s ↦ f (M_seq k s)) hint hindepX hidentX] with s hs
  have h_eq : (fun N : ℕ ↦ sampleAvgPragmaticInfo p q (fun k ↦ M_seq k s) N) =
      fun N : ℕ ↦ (∑ k ∈ Finset.range N, f (M_seq k s)) / (N : ℝ) := by
    ext N; rw [sampleAvgPragmaticInfo_def]
  rw [h_eq, ← hint_eq]
  exact hs

/-- **Canonical `Measure.infinitePi` SLLN witness**: for any finite message distribution
`φ : PMF M`, the sample-average pragmatic information $\Phi_N$ converges almost everywhere under
the infinite product probability law `Measure.infinitePi (fun _ : ℕ ↦ φ.toMeasure)` to
$\Phi_\Delta(\mathcal{M}; \Omega) = \sum_m \varphi_m D_\Delta(\mathbf{p}_m \Vert \mathbf{q})$.
-/
theorem ae_tendsto_sampleAvgPragmaticInfo_infinitePi {M Ω : Type*} [Fintype M]
    [MeasurableSpace M] [MeasurableSingletonClass M] [Fintype Ω]
    (φ : PMF M) (p : M → Ω → ℝ) (q : Ω → ℝ) :
    ∀ᵐ seq ∂(Measure.infinitePi fun _ : ℕ ↦ φ.toMeasure),
      Tendsto (fun N ↦ sampleAvgPragmaticInfo p q seq N) atTop
        (nhds (ensemblePragmaticInfo (fun m ↦ (φ m).toReal) p q)) := by
  let f : M → ℝ := fun m ↦ pragmaticInfo (p m) q
  have hint : Integrable f φ.toMeasure := integrable_comp_finite measurable_id f
  have hint_eq : ∫ m, f m ∂φ.toMeasure =
      ensemblePragmaticInfo (fun m ↦ (φ m).toReal) p q := by
    have h1 := integral_comp_fintype (P := φ.toMeasure) measurable_id f
    simp only [id_eq, Set.preimage_id] at h1
    rw [h1, ensemblePragmaticInfo_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [measureReal_def, φ.toMeasure_apply_singleton m (measurableSet_singleton m)]
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi φ.toMeasure hint] with seq hseq
  have h_eq : (fun N : ℕ ↦ sampleAvgPragmaticInfo p q seq N) =
      fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, f (seq k) := by
    ext N; rw [sampleAvgPragmaticInfo_def, smul_eq_mul, div_eq_inv_mul]
  rw [h_eq, ← hint_eq]
  exact hseq

end SampleAverage

/-! ### Non-negativity, pragmatically definitive ensembles, and upper bounds -/

section EnsembleProperties

variable {M Ω : Type*} [Fintype M] [Fintype Ω]

/-- **Non-negativity of ensemble pragmatic information**: for nonnegative message weights
$\varphi_m \ge 0$, conditional probability distributions $\mathbf{p}_m$, and strictly positive
prior probability distribution $\mathbf{q} > 0$, $\Phi_\Delta(\mathcal{M}; \Omega) \ge 0$. -/
theorem ensemblePragmaticInfo_nonneg {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    0 ≤ ensemblePragmaticInfo φ p q := by
  rw [ensemblePragmaticInfo_def]
  exact Finset.sum_nonneg fun m _ ↦
    mul_nonneg (hφ m) (pragmaticInfo_nonneg (hp m) hq (hpSum m) hqSum)

/-- **Equality characterization for ensemble pragmatic information (general nonnegative weights)**:
for nonnegative message weights $\varphi_m \ge 0$, conditional probability distributions
$\mathbf{p}_m$, and strictly positive prior probability distribution $\mathbf{q} > 0$,
$\Phi_\Delta(\mathcal{M}; \Omega) = 0$ if and only if $\mathbf{p}_m = \mathbf{q}$ for every
message $m$ with $\varphi_m \ne 0$. -/
theorem ensemblePragmaticInfo_eq_zero_iff {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    ensemblePragmaticInfo φ p q = 0 ↔ ∀ m : M, φ m ≠ 0 → p m = q := by
  rw [ensemblePragmaticInfo_def, Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
    mul_nonneg (hφ m) (pragmaticInfo_nonneg (hp m) hq (hpSum m) hqSum)]
  refine ⟨fun h m hφm ↦ ?_, fun h m _ ↦ ?_⟩
  · have hm := mul_eq_zero.mp (h m (Finset.mem_univ m))
    exact (pragmaticInfo_eq_zero_iff (hp m) hq (hpSum m) hqSum).mp (hm.resolve_left hφm)
  · by_cases hφm : φ m = 0
    · simp [hφm]
    · rw [h m hφm, pragmaticInfo_self, mul_zero]

/-- **Equality characterization under positive sampling probabilities**: for conditional
probability distributions $\mathbf{p}_m$, strictly positive prior probability distribution
$\mathbf{q} > 0$, and strictly positive message weights $\varphi_m > 0$,
$\Phi_\Delta(\mathcal{M}; \Omega) = 0$ if and only if $\mathbf{p}_m = \mathbf{q}$ for all
$m \in \mathcal{M}$. -/
theorem ensemblePragmaticInfo_eq_zero_iff_of_pos {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 < φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hqSum : ∑ i, q i = 1) :
    ensemblePragmaticInfo φ p q = 0 ↔ ∀ m : M, p m = q := by
  rw [ensemblePragmaticInfo_eq_zero_iff (fun m ↦ (hφ m).le) hp hq hpSum hqSum]
  exact ⟨fun h m ↦ h m (hφ m).ne', fun h m _ ↦ h m⟩

/-- A message ensemble $\mathcal{M}$ with posteriors `p : M → Ω → ℝ` is **pragmatically
definitive** if every message $m \in \mathcal{M}$ induces a pragmatically definitive posterior
distribution $\mathbf{p}_m$. -/
def IsPragmaticallyDefinitiveEnsemble {M Ω : Type*} (p : M → Ω → ℝ) : Prop :=
  ∀ m : M, IsPragmaticallyDefinitive (p m)

/-- Definitional unfolding of `IsPragmaticallyDefinitiveEnsemble`. -/
lemma isPragmaticallyDefinitiveEnsemble_def {M Ω : Type*} (p : M → Ω → ℝ) :
    IsPragmaticallyDefinitiveEnsemble p = (∀ m : M, IsPragmaticallyDefinitive (p m)) := by rfl

/-- Equivalence characterization of `IsPragmaticallyDefinitiveEnsemble`. -/
@[simp, grind =] lemma isPragmaticallyDefinitiveEnsemble_iff {M Ω : Type*} (p : M → Ω → ℝ) :
    IsPragmaticallyDefinitiveEnsemble p ↔ ∀ m : M, IsPragmaticallyDefinitive (p m) := by rfl

/-- Any deterministic outcome assignment $k : M \to \Omega$ defines a pragmatically definitive
ensemble $m \mapsto \mathbf{u}_{k(m)}$. -/
lemma isPragmaticallyDefinitiveEnsemble_unitDist {M Ω : Type*} [DecidableEq Ω] (k : M → Ω) :
    IsPragmaticallyDefinitiveEnsemble (fun m ↦ unitDist (k m)) :=
  fun m ↦ isPragmaticallyDefinitive_unitDist (k m)

/-- **Pragmatic information of a pragmatically definitive ensemble**: when each message $m \in M$
deterministically selects outcome $k(m) \in \Omega$ ($p_{i|m} = \delta_{i, k(m)}$) with
$q_{k(m)} > 0$, $\Phi_\Delta(\mathcal{M}; \Omega) = -\sum_{m \in \mathcal{M}} \varphi_m
\log_2 q_{k(m)}$. -/
theorem ensemblePragmaticInfo_unitDist [DecidableEq Ω] (φ : M → ℝ) (k : M → Ω) {q : Ω → ℝ}
    (hq : ∀ m, 0 < q (k m)) :
    ensemblePragmaticInfo φ (fun m ↦ unitDist (k m)) q =
      -∑ m : M, φ m * Real.logb 2 (q (k m)) := by
  rw [ensemblePragmaticInfo_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [pragmaticInfo_unitDist (k m) (hq m), mul_neg]

/-- **Pragmatic information of an arbitrary pragmatically definitive ensemble**: for any
pragmatically definitive ensemble $\mathbf{p}$ and strictly positive prior $\mathbf{q} > 0$,
there exists a deterministic outcome assignment $k : M \to \Omega$ with
$\mathbf{p}_m = \mathbf{u}_{k(m)}$ for all $m \in M$ and
$\Phi_\Delta(\mathcal{M}; \Omega) = -\sum_{m \in \mathcal{M}} \varphi_m \log_2 q_{k(m)}$. -/
theorem ensemblePragmaticInfo_eq_neg_sum_of_isPragmaticallyDefinitiveEnsemble [DecidableEq Ω]
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hp : IsPragmaticallyDefinitiveEnsemble p) (hq : ∀ i, 0 < q i) :
    ∃ k : M → Ω, (∀ m, p m = unitDist (k m)) ∧
      ensemblePragmaticInfo φ p q = -∑ m : M, φ m * Real.logb 2 (q (k m)) := by
  choose k hk using fun m ↦ (isPragmaticallyDefinitive_iff_eq_unitDist (p m)).mp
    ((isPragmaticallyDefinitiveEnsemble_iff p).mp hp m)
  refine ⟨k, hk, ?_⟩
  have hp_eq : p = fun m ↦ unitDist (k m) := funext hk
  rw [hp_eq]
  exact ensemblePragmaticInfo_unitDist φ k fun m ↦ hq (k m)

/-- **Support-minimized upper bound on ensemble pragmatic information**: for nonnegative weights
$\varphi_m \ge 0$, probability distributions $\mathbf{p}_m$, and strictly positive prior
$\mathbf{q} > 0$, if $k : M \to \Omega$ satisfies $q_{k(m)} \le q_i$ for every outcome $i$ in the
support of $\mathbf{p}_m$ (in particular when $\mathbf{p}_m = \mathbf{u}_{k(m)}$ is
pragmatically definitive with outcome map $k$), then
$\Phi_\Delta(\mathcal{M}; \Omega) \le -\sum_{m \in \mathcal{M}} \varphi_m \log_2 q_{k(m)}$. -/
theorem ensemblePragmaticInfo_le_neg_sum_mul_logb {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (k : M → Ω) (hφ : ∀ m, 0 ≤ φ m) (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpSum : ∀ m, ∑ i, p m i = 1) (hk : ∀ m i, p m i ≠ 0 → q (k m) ≤ q i) :
    ensemblePragmaticInfo φ p q ≤ -∑ m : M, φ m * Real.logb 2 (q (k m)) := by
  rw [ensemblePragmaticInfo_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (hφ m)
  calc pragmaticInfo (p m) q
      ≤ ∑ i : Ω, p m i * (-Real.logb 2 (q i)) :=
        pragmaticInfo_le_sum_mul_neg_logb (hp m) hq (hpSum m)
    _ ≤ ∑ i : Ω, p m i * (-Real.logb 2 (q (k m))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hpmi : p m i = 0
        · simp [hpmi]
        · have hlog : Real.logb 2 (q (k m)) ≤ Real.logb 2 (q i) :=
            (Real.strictMonoOn_logb one_lt_two).monotoneOn (hq (k m)) (hq i) (hk m i hpmi)
          exact mul_le_mul_of_nonneg_left (neg_le_neg hlog) (hp m i)
    _ = -Real.logb 2 (q (k m)) := by
        rw [← Finset.sum_mul, hpSum m, one_mul]

/-- **Supremum upper bound on weighted prior log-probabilities**: for any probability distribution
$\varphi$ on $M$ and any map $k : M \to \Omega$ into a nonempty finite state space $\Omega$,
$-\sum_{m \in \mathcal{M}} \varphi_m \log_2 q_{k(m)} \le \max_{i \in \Omega} (-\log_2 q_i)$. -/
theorem neg_sum_mul_logb_le_sup'_neg_logb [Nonempty Ω] {φ : M → ℝ} {q : Ω → ℝ} (k : M → Ω)
    (hφ : ∀ m, 0 ≤ φ m) (hφSum : ∑ m, φ m = 1) :
    -∑ m : M, φ m * Real.logb 2 (q (k m)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) := by
  rw [← Finset.sum_neg_distrib]
  calc ∑ m : M, -(φ m * Real.logb 2 (q (k m)))
      = ∑ m : M, φ m * (-Real.logb 2 (q (k m))) :=
        Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ ∑ m : M, φ m * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun i ↦ -Real.logb 2 (q i)) (Finset.mem_univ (k m))) (hφ m)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) := by
        rw [← Finset.sum_mul, hφSum, one_mul]

/-- **Unconditional global upper bound on ensemble pragmatic information**: for any probability
distribution $\varphi$ on $M$, probability distributions $\mathbf{p}_m$ on a nonempty finite
sample space $\Omega$, and strictly positive prior $\mathbf{q} > 0$,
$\Phi_\Delta(\mathcal{M}; \Omega) \le \max_{i \in \Omega} (-\log_2 q_i)$. -/
theorem ensemblePragmaticInfo_le_sup'_neg_logb [Nonempty Ω] {φ : M → ℝ} {p : M → Ω → ℝ}
    {q : Ω → ℝ} (hφ : ∀ m, 0 ≤ φ m) (hφSum : ∑ m, φ m = 1)
    (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i) (hpSum : ∀ m, ∑ i, p m i = 1) :
    ensemblePragmaticInfo φ p q ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) := by
  rw [ensemblePragmaticInfo_def]
  calc ∑ m : M, φ m * pragmaticInfo (p m) q
      ≤ ∑ m : M, φ m * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (pragmaticInfo_le_sup'_neg_logb (hp m) hq (hpSum m)) (hφ m)
    _ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) := by
        rw [← Finset.sum_mul, hφSum, one_mul]

/-- **Full upper bound chain via a support-minimizing outcome map**: for any probability
distribution $\varphi$ on $M$, probability distributions $\mathbf{p}_m$ on a nonempty finite
sample space $\Omega$, and strictly positive prior $\mathbf{q} > 0$, there exists an outcome map
$k : M \to \Omega$ satisfying
$\Phi_\Delta(\mathcal{M}; \Omega) \le -\sum_{m \in \mathcal{M}} \varphi_m \log_2 q_{k(m)} \le
\max_{i \in \Omega} (-\log_2 q_i)$. -/
theorem exists_map_ensemblePragmaticInfo_le_neg_sum_mul_logb_le_sup' [Nonempty Ω]
    {φ : M → ℝ} {p : M → Ω → ℝ} {q : Ω → ℝ}
    (hφ : ∀ m, 0 ≤ φ m) (hφSum : ∑ m, φ m = 1)
    (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i) (hpSum : ∀ m, ∑ i, p m i = 1) :
    ∃ k : M → Ω,
      ensemblePragmaticInfo φ p q ≤ -∑ m : M, φ m * Real.logb 2 (q (k m)) ∧
      -∑ m : M, φ m * Real.logb 2 (q (k m)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ -Real.logb 2 (q i)) := by
  classical
  have hsupp : ∀ m : M, ∃ j : Ω, ∀ i : Ω, p m i ≠ 0 → q j ≤ q i := fun m ↦ by
    let s : Finset Ω := Finset.univ.filter (fun i ↦ p m i ≠ 0)
    have hs : s.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hne
      have hsum0 : ∑ i : Ω, p m i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_contra hpi
        have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpi⟩
        simp [hne] at hi
      linarith [hpSum m]
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image s q hs
    exact ⟨j, fun i hi ↦ hj i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩
  choose k hk using hsupp
  exact ⟨k, ensemblePragmaticInfo_le_neg_sum_mul_logb k hφ hp hq hpSum hk,
    neg_sum_mul_logb_le_sup'_neg_logb k hφ hφSum⟩

/-- **Counterexample for an uncoupled outcome map in the intermediate upper bound**: on `Bool`, if
the outcome map $k : \mathcal{M} \to \Omega$ is not coupled to the posterior $\mathbf{p}_m$ (for
example, $k$ selects the higher-prior-probability outcome `false` with $q_{\mathrm{false}} = 3/4$
while $\mathbf{p}_m$ concentrates on `true` with $q_{\mathrm{true}} = 1/4$), then
$-\sum_m \varphi_m \log_2 q_{k(m)} < \Phi_\Delta(\mathcal{M}; \Omega)$. -/
theorem exists_bool_not_ensemblePragmaticInfo_le_neg_sum_mul_logb_arbitrary_map :
    ∃ (φ : Bool → ℝ) (p : Bool → Bool → ℝ) (q : Bool → ℝ) (k : Bool → Bool),
      (∀ m, 0 < φ m) ∧ ∑ m, φ m = 1 ∧
      (∀ m i, 0 ≤ p m i) ∧ (∀ m, ∑ i, p m i = 1) ∧
      (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      -∑ m : Bool, φ m * Real.logb 2 (q (k m)) < ensemblePragmaticInfo φ p q := by
  let φ : Bool → ℝ := fun _ ↦ 1 / 2
  let p : Bool → Bool → ℝ := fun _ ↦ unitDist true
  let q : Bool → ℝ := fun i ↦ if i then 1 / 4 else 3 / 4
  let k : Bool → Bool := fun _ ↦ false
  refine ⟨φ, p, q, k, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m; dsimp [φ]; norm_num
  · rw [Fintype.sum_bool]; dsimp [φ]; norm_num
  · intro m i; exact unitDist_nonneg true i
  · intro m; exact sum_unitDist true
  · intro i; cases i <;> (dsimp [q]; norm_num)
  · rw [Fintype.sum_bool]; dsimp [q]; norm_num
  · have hq_true : ∀ m : Bool, 0 < q ((fun _ : Bool ↦ true) m) := fun _ ↦ by
      dsimp [q]; norm_num
    rw [ensemblePragmaticInfo_unitDist φ (fun _ ↦ true) hq_true]
    simp only [Fintype.sum_bool, φ, q, k, ↓reduceIte, Bool.false_eq_true]
    have hlog : Real.logb 2 (1 / 4 : ℝ) < Real.logb 2 (3 / 4 : ℝ) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    linarith

end EnsembleProperties

/-! ### Joint and conditional ensemble pragmatic information and chain rule -/

section JointAndConditional

variable {M M' Ω Ω' : Type*} [Fintype M] [Fintype M'] [Fintype Ω] [Fintype Ω']

/-- **Joint ensemble pragmatic information**
$\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}'; \Omega, \Omega') =
\sum_{i, i', m, m'} \varphi_{m, m'} p_{i, i' | m, m'} \log_2(p_{i, i' | m, m'} / q_{i, i'})$
of message ensembles $\mathcal{M}, \mathcal{M}'$ acting on decision makers $\Delta, \Delta'$. -/
def jointEnsemblePragmaticInfo (φJoint : M → M' → ℝ) (pJoint : M → M' → Ω → Ω' → ℝ)
    (qJoint : Ω → Ω' → ℝ) : ℝ :=
  ∑ i : Ω, ∑ i' : Ω', ∑ m : M, ∑ m' : M',
    φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i')

/-- Definitional unfolding of `jointEnsemblePragmaticInfo`. -/
lemma jointEnsemblePragmaticInfo_def (φJoint : M → M' → ℝ) (pJoint : M → M' → Ω → Ω' → ℝ)
    (qJoint : Ω → Ω' → ℝ) :
    jointEnsemblePragmaticInfo φJoint pJoint qJoint =
      ∑ i : Ω, ∑ i' : Ω', ∑ m : M, ∑ m' : M',
        φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') := by rfl

/-- Expected KL divergence representation of `jointEnsemblePragmaticInfo`:
$\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}'; \Omega, \Omega') =
\sum_{m, m'} \varphi_{m, m'} D(\{p_{i, i' | m, m'}\} \Vert \{q_{i, i'}\})$. -/
lemma jointEnsemblePragmaticInfo_eq_sum_pragmaticInfo (φJoint : M → M' → ℝ)
    (pJoint : M → M' → Ω → Ω' → ℝ) (qJoint : Ω → Ω' → ℝ) :
    jointEnsemblePragmaticInfo φJoint pJoint qJoint =
      ∑ m : M, ∑ m' : M', φJoint m m' *
        pragmaticInfo (fun x : Ω × Ω' ↦ pJoint m m' x.1 x.2)
          (fun x : Ω × Ω' ↦ qJoint x.1 x.2) := by
  have hrhs : ∀ m m',
      φJoint m m' *
          pragmaticInfo (fun x : Ω × Ω' ↦ pJoint m m' x.1 x.2)
            (fun x : Ω × Ω' ↦ qJoint x.1 x.2) =
        ∑ i : Ω, ∑ i' : Ω',
          φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') := by
    intro m m'
    rw [pragmaticInfo_def, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [← mul_assoc]
  calc jointEnsemblePragmaticInfo φJoint pJoint qJoint
      = ∑ i : Ω, ∑ i' : Ω', ∑ m : M, ∑ m' : M',
          φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') :=
        jointEnsemblePragmaticInfo_def φJoint pJoint qJoint
    _ = ∑ i : Ω, ∑ m : M, ∑ i' : Ω', ∑ m' : M',
          φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m : M, ∑ i : Ω, ∑ i' : Ω', ∑ m' : M',
          φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') :=
        Finset.sum_comm
    _ = ∑ m : M, ∑ i : Ω, ∑ m' : M', ∑ i' : Ω',
          φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m : M, ∑ m' : M', ∑ i : Ω, ∑ i' : Ω',
          φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ m : M, ∑ m' : M', φJoint m m' *
          pragmaticInfo (fun x : Ω × Ω' ↦ pJoint m m' x.1 x.2)
            (fun x : Ω × Ω' ↦ qJoint x.1 x.2) := by
        simp_rw [← hrhs]

/-- Full-joint-distribution representation of `jointEnsemblePragmaticInfo`: when
$p_{i, i', m, m'} = \varphi_{m, m'} p_{i, i' | m, m'}$,
$\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}'; \Omega, \Omega') =
\sum_{i, i', m, m'} p_{i, i', m, m'} \log_2(p_{i, i' | m, m'} / q_{i, i'})$. -/
lemma jointEnsemblePragmaticInfo_eq_sum_fullJoint {φJoint : M → M' → ℝ}
    {pJoint : M → M' → Ω → Ω' → ℝ} {fullJoint : Ω → Ω' → M → M' → ℝ}
    (qJoint : Ω → Ω' → ℝ)
    (hFull : ∀ i i' m m', fullJoint i i' m m' = φJoint m m' * pJoint m m' i i') :
    jointEnsemblePragmaticInfo φJoint pJoint qJoint =
      ∑ i : Ω, ∑ i' : Ω', ∑ m : M, ∑ m' : M',
        fullJoint i i' m m' * Real.logb 2 (pJoint m m' i i' / qJoint i i') := by
  rw [jointEnsemblePragmaticInfo_def]
  simp_rw [hFull]

/-- **Conditional ensemble pragmatic information**
$\Phi_{\Delta' | \Delta}(\mathcal{M}'; \Omega' | \mathcal{M}, \Omega) =
\sum_{i, i', m, m'} p_{i, i', m, m'} \log_2(p'_{i' | i, m, m'} / q'_{i' | i})$
of messages in $\mathcal{M}'$ acting on $\Delta'$ given the message $m \in \mathcal{M}$ and
outcome $\omega_i \in \Omega$ of $\Delta$. -/
def condEnsemblePragmaticInfo (fullJoint : Ω → Ω' → M → M' → ℝ)
    (pCond : M → M' → Ω → Ω' → ℝ) (qCond : Ω → Ω' → ℝ) : ℝ :=
  ∑ i : Ω, ∑ i' : Ω', ∑ m : M, ∑ m' : M',
    fullJoint i i' m m' * Real.logb 2 (pCond m m' i i' / qCond i i')

/-- Definitional unfolding of `condEnsemblePragmaticInfo`. -/
lemma condEnsemblePragmaticInfo_def (fullJoint : Ω → Ω' → M → M' → ℝ)
    (pCond : M → M' → Ω → Ω' → ℝ) (qCond : Ω → Ω' → ℝ) :
    condEnsemblePragmaticInfo fullJoint pCond qCond =
      ∑ i : Ω, ∑ i' : Ω', ∑ m : M, ∑ m' : M',
        fullJoint i i' m m' * Real.logb 2 (pCond m m' i i' / qCond i i') := by rfl

/-- **Chain rule for ensemble pragmatic information**: for nonnegative posteriors $p_{i|m} \ge 0$,
strictly positive prior $q_i > 0$, normalized nonnegative conditional posteriors
$p'_{i' | i, m, m'} \ge 0$ ($\sum_{i'} p'_{i' | i, m, m'} = 1$), and strictly positive conditional
priors $q'_{i' | i} > 0$, when $p_{i, i' | m, m'} = p_{i | m} p'_{i' | i, m, m'}$,
$q_{i, i'} = q_i q'_{i' | i}$, $\varphi_m = \sum_{m'} \varphi_{m, m'}$, and
$p_{i, i', m, m'} = \varphi_{m, m'} p_{i, i' | m, m'}$,
$\Phi_{\Delta, \Delta'}(\mathcal{M}, \mathcal{M}'; \Omega, \Omega') =
\Phi_\Delta(\mathcal{M}; \Omega) +
\Phi_{\Delta' | \Delta}(\mathcal{M}'; \Omega' | \mathcal{M}, \Omega)$. -/
theorem ensemblePragmaticInfo_chain_rule {φ : M → ℝ} {φJoint : M → M' → ℝ}
    {p : M → Ω → ℝ} {q : Ω → ℝ}
    {pCond : M → M' → Ω → Ω' → ℝ} {qCond : Ω → Ω' → ℝ}
    {pJoint : M → M' → Ω → Ω' → ℝ} {qJoint : Ω → Ω' → ℝ}
    {fullJoint : Ω → Ω' → M → M' → ℝ}
    (hφ : ∀ m, φ m = ∑ m' : M', φJoint m m')
    (hp : ∀ m i, 0 ≤ p m i) (hq : ∀ i, 0 < q i)
    (hpCond : ∀ m m' i i', 0 ≤ pCond m m' i i') (hqCond : ∀ i i', 0 < qCond i i')
    (hpCondSum : ∀ m m' i, ∑ i' : Ω', pCond m m' i i' = 1)
    (hpJoint : ∀ m m' i i', pJoint m m' i i' = p m i * pCond m m' i i')
    (hqJoint : ∀ i i', qJoint i i' = q i * qCond i i')
    (hFull : ∀ i i' m m', fullJoint i i' m m' = φJoint m m' * pJoint m m' i i') :
    jointEnsemblePragmaticInfo φJoint pJoint qJoint =
      ensemblePragmaticInfo φ p q + condEnsemblePragmaticInfo fullJoint pCond qCond := by
  have hterm : ∀ i i' m m',
      φJoint m m' * pJoint m m' i i' * Real.logb 2 (pJoint m m' i i' / qJoint i i') =
        φJoint m m' * (p m i * Real.logb 2 (p m i / q i)) * pCond m m' i i' +
          fullJoint i i' m m' * Real.logb 2 (pCond m m' i i' / qCond i i') := by
    intro i i' m m'
    rw [hFull i i' m m', hpJoint m m' i i', hqJoint i i']
    rcases (hp m i).eq_or_lt with hpi0 | hpi_pos
    · simp [← hpi0]
    · rcases (hpCond m m' i i').eq_or_lt with hpc0 | hpc_pos
      · simp [← hpc0]
      · have h1 : 0 < p m i / q i := div_pos hpi_pos (hq i)
        have h2 : 0 < pCond m m' i i' / qCond i i' := div_pos hpc_pos (hqCond i i')
        rw [mul_div_mul_comm, Real.logb, Real.logb, Real.logb, Real.log_mul h1.ne' h2.ne']
        ring
  rw [jointEnsemblePragmaticInfo_def, condEnsemblePragmaticInfo_def]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [ensemblePragmaticInfo_eq_double_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ m' : M',
      (∑ i' : Ω', φJoint m m' * (p m i * Real.logb 2 (p m i / q i)) * pCond m m' i i') =
        φJoint m m' * (p m i * Real.logb 2 (p m i / q i)) := fun m' ↦ by
    rw [← Finset.mul_sum, hpCondSum m m' i, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, ← hφ m, mul_assoc]

end JointAndConditional

end Papers.arxiv_2403_12324

end
