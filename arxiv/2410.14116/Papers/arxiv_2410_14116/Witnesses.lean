module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Zhou, Yanglei Song, Serdar Yüksel,
   "Robustness to Model Approximation, Model Learning From Data, and Sample Complexity in
   Wasserstein Regular MDPs", arXiv:2410.14116 (v1), https://arxiv.org/abs/2410.14116v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillinHaar
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2410_14116.Defs
public import Papers.arxiv_2410_14116.DisturbanceKernels
public import Papers.arxiv_2410_14116.MarkovConcentration
public import Papers.arxiv_2410_14116.Quantization
public import Papers.arxiv_2410_14116.RestartConcentration
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2410_14116.VanishingDiscount
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Counterexample for Lemma 3.3 ($M = 1, |\mathbb{U}| = 1$) and Intended-Domain Witnesses

Verification module under standard Lean axioms containing:
1. **Counterexample for Lemma 3.3 (`\label{lemma:Markov_con}`, claim 1) at
   $M = 1, |\mathbb{U}| = 1$** (`counterexample_lemma_markov_con_M1_U1`): a 2-state Bernoulli MDP
   (`Bool × PUnit`, `M = 1`) satisfying `BasicRegularity` and `MarkovLearningAssump` ($c_0 = 1/2,
   C_0 = 4$) whose expected empirical cost error exceeds the literal $\sqrt{\log(M|\mathbb{U}|)/N}$
   bound for every constant $C \in \mathbb{R}$.
2. **Intended-domain joint non-vacuity witnesses**:
   - `witness_continuous_mdp_main_hypotheses`: continuous-state contracting MDP on $[0, 1] \times
     \mathrm{Bool}$ witnessing `WassersteinRegular`, `AverageWassersteinRegular`, `Minorization`,
     `EquicontinuousAssump`, and a bounded 2-bin partition with positive minorant mass in every bin.
   - `witness_nondegenerate_learning_hypotheses`: non-degenerate 2-bin, 2-action MDP with
     state-and-action-dependent cost and kernel witnessing `IIDTransitionSample` ($N_0 = 1$),
     `MarkovLearningAssump`, $\kappa_{\pi, 2} > 0$, and $\kappa_{\mathcal{T}, 2} > 0$.
   - `witness_disturbance_and_projAdditive`: Euclidean projected-additive MDP on
     $S_1 = \{v \in \mathbb{R}^1 \mid v_0 \in [0, 1]\}$ with `Bool` actions witnessing
     `FournierGuillinExponentCond 1 3`, `TauCeti.HasFiniteMoment (ENNReal.ofReal 3)`, and
     `projAdditiveKernel` regularity.

## Main declarations

- `Papers.arxiv_2410_14116.cePi`, `ceKernel`, `ceCost`, `cePart`, `cePhi`, `ceProb`, `ceXseq`,
  `ceUseq`, `basicRegularity_ce`, `markovLearningAssump_ce`, `counterexample_lemma_markov_con_M1_U1`
- `Papers.arxiv_2410_14116.witness_continuous_mdp_main_hypotheses`
- `Papers.arxiv_2410_14116.witness_nondegenerate_learning_hypotheses`
- `Papers.arxiv_2410_14116.witness_disturbance_and_projAdditive`

## Source correspondence & errata

Corresponds to `ZSYModelApproximation.tex` (`arXiv:2410.14116v1`),
Sections 1.4, 2.1, 2.4, 3.1, 3.2, and 4. Formally witnesses the
$M = 1, |\mathbb{U}| = 1$ boundary discrepancy in Lemma 3.3(1).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2410_14116

/-! ### 1. Shared Integral, Regularity, and Two-Block Hoeffding Helpers -/

section Helpers

private lemma ennreal_half_add_half : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

private lemma ennreal_half_mul_half : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num

private lemma ennreal_quarter_add_three_quarters : (4 : ℝ≥0∞)⁻¹ + (3 / 4 : ℝ≥0∞) = 1 := by
  rw [show (3 / 4 : ℝ≥0∞) = 3 * (4 : ℝ≥0∞)⁻¹ by rw [div_eq_mul_inv],
    show (4 : ℝ≥0∞)⁻¹ + 3 * (4 : ℝ≥0∞)⁻¹ = 4 * (4 : ℝ≥0∞)⁻¹ by ring]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma isProb_twoPoint {α : Type*} [MeasurableSpace α]
    {a b : ℝ≥0∞} (hab : a + b = 1) (x y : α) :
    IsProbabilityMeasure (a • Measure.dirac x + b • Measure.dirac y) :=
  ⟨by simp [hab]⟩

private lemma integral_add_smul_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (x y : α) (f : α → ℝ) :
    ∫ z, f z ∂(a • Measure.dirac x + b • Measure.dirac y) = a.toReal * f x + b.toReal * f y := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ha)
      ((integrable_dirac (by simp)).smul_measure hb),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]

private lemma integrable_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α} (n : ℕ)
    (f : ℕ → α → ℝ) (hf : ∀ i < n, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ Finset.range n, f i ω) μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α} (n : ℕ)
    (f : ℕ → α → ℝ) (hf : ∀ i < n, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ Finset.range n, f i ω) ∂μ = ∑ i ∈ Finset.range n, ∫ ω, f i ω ∂μ := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range k f fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
        (hf k (Nat.lt_succ_self k)), ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)]

private lemma continuous_bool_if {X : Type*} [TopologicalSpace X] {f g : X × Bool → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun p : X × Bool ↦ if p.2 then f p else g p) :=
  Continuous.if (by
    have h : frontier {p : X × Bool | p.2 = true} = ∅ :=
      (isClopen_discrete ({true} : Set Bool)).preimage
        (continuous_snd : Continuous (Prod.snd : X × Bool → Bool)) |>.frontier_eq
    simp [h]) hf hg

private lemma half_lip_if {X : Type*} [PseudoMetricSpace X] {φ : X → ℝ}
    (hφ : ∀ x y, |φ x - φ y| = dist x y) (u : Bool) :
    LipschitzWith (1 / 2 : ℝ≥0) (fun x : X ↦ if u then φ x / 2 else (1 - φ x) / 2) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, ← hφ x y]
  cases u <;> simp only [Bool.false_eq_true, ↓reduceIte, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  · rw [show (1 - φ x) / 2 - (1 - φ y) / 2 = -((1 / 2 : ℝ) * (φ x - φ y)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by norm_num)]
  · rw [show φ x / 2 - φ y / 2 = (1 / 2 : ℝ) * (φ x - φ y) by ring,
      abs_mul, abs_of_nonneg (by norm_num)]

private lemma equicontinuous_two_thirds {X U : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace U] [PolishSpace U] [CompactSpace U] [Nonempty U]
    [MeasurableSpace U] [BorelSpace U] [OpensMeasurableSpace (X × U)]
    {c : X × U → ℝ} {T : Kernel (X × U) X} [IsMarkovKernel T]
    (hAW : AverageWassersteinRegular c T (1 / 2) (1 / 4)) : EquicontinuousAssump c T (2 / 3) := by
  have h := hAW.toEquicontinuousAssump
  have hconst : (⟨((1 / 2 : ℝ≥0) : ℝ) / (1 - ((1 / 4 : ℝ≥0) : ℝ)),
      div_nonneg (1 / 2 : ℝ≥0).coe_nonneg (sub_pos.2 hAW.LT_lt_one).le⟩ : ℝ≥0) =
      (2 / 3 : ℝ≥0) := by ext; norm_num
  rwa [hconst] at h

private lemma iIndepFun_infinitePi_adjacent_pairs {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (r : ℕ) :
    iIndepFun (fun k (ω : ℕ → α) ↦ (ω (2 * k + r), ω (2 * k + r + 1)))
      (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let φ : (Σ _ : ℕ, Bool) → ℕ := fun ⟨k, b⟩ ↦ 2 * k + r + if b then 1 else 0
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
    change 2 * k₁ + r + (if b₁ then 1 else 0) = 2 * k₂ + r + (if b₂ then 1 else 0) at h
    cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h
    · exact Sigma.ext (by dsimp; omega) (by simp)
    · omega
    · omega
    · exact Sigma.ext (by dsimp; omega) (by simp)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map
    fun k ↦ (measurable_pi_apply _).prodMk (measurable_pi_apply _)]
  let e : (Bool → α) ≃ᵐ α × α :=
    { toFun := fun f ↦ (f false, f true)
      invFun := fun p b ↦ if b then p.2 else p.1
      left_inv := fun f ↦ funext fun b ↦ by cases b <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
      measurable_invFun := measurable_pi_iff.mpr fun b ↦ by
        cases b <;> [simpa using measurable_fst; simpa using measurable_snd] }
  have hcurry : P.map (fun (ω : ℕ → α) k b ↦ ω (φ ⟨k, b⟩)) =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : Bool ↦ ν)) := by
    change P.map ((MeasurableEquiv.piCurry (fun _ _ ↦ α)) ∘ (fun (ω : ℕ → α) p ↦ ω (φ p))) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_infinitePi_infinitePi_of_inj hφ_inj,
      Measure.infinitePi_map_piCurry (fun _ _ ↦ ν)]
  have hcomp2 : (fun (ω : ℕ → α) k ↦ (ω (2 * k + r), ω (2 * k + r + 1))) =
      (fun (f : ℕ → Bool → α) k ↦ e (f k)) ∘ (fun (ω : ℕ → α) k b ↦ ω (φ ⟨k, b⟩)) := by
    ext ω k <;> simp [e, φ]
  rw [hcomp2, ← Measure.map_map (by fun_prop) (by fun_prop), hcurry,
    Measure.infinitePi_map_pi _ (fun _ ↦ e.measurable)]
  refine congrArg Measure.infinitePi (funext fun k ↦ ?_)
  rw [Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ ν) (by omega)]
  simpa [e] using Measure.infinitePi_map_eval_prod (P := fun _ : Bool ↦ ν)
    (i := false) (j := true) (by decide)

private lemma sum_range_split_even_odd (f : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.range n, f t =
      (∑ k ∈ Finset.range ((n + 1) / 2), f (2 * k)) +
        (∑ k ∈ Finset.range (n / 2), f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m + 1) / 2 = m by omega, show (m + m) / 2 = m by omega,
        show (m + m + 1 + 1) / 2 = m + 1 by omega, Finset.sum_range_succ (fun k ↦ f (2 * k)) m,
        show 2 * m = m + m by omega]; ring
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
        show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        Finset.sum_range_succ (fun k ↦ f (2 * k + 1)) m]; ring

private lemma block_hoeffding_tail {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {g : α × α → ℝ} (hg_meas : Measurable g)
    (hg_mem : ∀ p, g p ∈ Set.Icc (0 : ℝ) 1) {μ_g : ℝ}
    (hmean : ∫ p, g p ∂(ν.prod ν) = μ_g) (r : ℕ) (sgn : ℝ) (hsgn : |sgn| = 1)
    {m n : ℕ} (hmn : m ≤ n) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).real
      {ω | (n : ℝ) * ε / 2 ≤
        ∑ k ∈ Finset.range m, sgn * (g (ω (2 * k + r), ω (2 * k + r + 1)) - μ_g)} ≤
      Real.exp (-(1 / 2) * (n : ℝ) * ε ^ 2) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hεn : 0 < (n : ℝ) * ε / 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [show {ω : ℕ → α | (n : ℝ) * ε / 2 ≤ ∑ k ∈ Finset.range 0,
        sgn * (g (ω (2 * k + r), ω (2 * k + r + 1)) - μ_g)} = ∅ by
      ext ω; simp [not_le.mpr hεn], measureReal_empty]
    exact (Real.exp_pos _).le
  · let Y : ℕ → (ℕ → α) → ℝ := fun k ω ↦ g (ω (2 * k + r), ω (2 * k + r + 1))
    let Z : ℕ → (ℕ → α) → ℝ := fun k ω ↦ sgn * (Y k ω - μ_g)
    have hY_int : ∀ k, ∫ ω, Y k ω ∂P = μ_g := fun k ↦ by
      have h := integral_map (μ := P) (φ := fun ω ↦ (ω (2 * k + r), ω (2 * k + r + 1))) (f := g)
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable
        hg_meas.aestronglyMeasurable
      rw [Measure.infinitePi_map_eval_prod (by omega), hmean] at h; exact h.symm
    have hZ_subG : ∀ k < m, HasSubgaussianMGF (Z k) (1 / 4 : ℝ≥0) P := fun k _ ↦ by
      have hbase := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := Y k) (a := 0) (b := 1)
        (hg_meas.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))).aemeasurable
        (ae_of_all _ fun ω ↦ hg_mem _)
      rw [hY_int k] at hbase
      have hbase' : HasSubgaussianMGF (fun ω ↦ Y k ω - μ_g) (1 / 4 : ℝ≥0) P := by
        convert hbase using 1; ext; norm_num
      convert hbase'.const_mul sgn using 1
      ext; change (1 / 4 : ℝ) = sgn ^ 2 * (1 / 4)
      rw [show sgn ^ 2 = 1 by nlinarith [sq_abs sgn, hsgn], one_mul]
    have hindep : iIndepFun Z P :=
      (iIndepFun_infinitePi_adjacent_pairs ν r).comp (fun _ p ↦ sgn * (g p - μ_g))
        (fun _ ↦ measurable_const.mul (hg_meas.sub measurable_const))
    refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hindep hZ_subG hεn.le).trans
      (Real.exp_le_exp.mpr ?_)
    have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (2 : ℝ) * (m : ℝ) * ((1 / 4 : ℝ≥0) : ℝ) = (m : ℝ) / 2 by push_cast; ring, neg_div]
    have hdiv : ((n : ℝ) * ε / 2) ^ 2 / ((n : ℝ) / 2) ≤ ((n : ℝ) * ε / 2) ^ 2 / ((m : ℝ) / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    linarith [show ((n : ℝ) * ε / 2) ^ 2 / ((n : ℝ) / 2) = (1 / 2) * (n : ℝ) * ε ^ 2 by
      field_simp [hn']]

private lemma subgaussian_twoBlock_hoeffding {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {g : α × α → ℝ} (hg_meas : Measurable g)
    (hg_mem : ∀ p, g p ∈ Set.Icc (0 : ℝ) 1) {μ_g : ℝ}
    (hmean : ∫ p, g p ∂(ν.prod ν) = μ_g) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).real
      {ω | ε ≤ |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, g (ω t, ω (t + 1))) - μ_g|} ≤
      4 * Real.exp (-(1 / 2) * (n : ℝ) * ε ^ 2) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let S (r m : ℕ) (ω : ℕ → α) : ℝ :=
    ∑ k ∈ Finset.range m, (g (ω (2 * k + r), ω (2 * k + r + 1)) - μ_g)
  let A (r m : ℕ) (s : ℝ) : Set (ℕ → α) := {ω | (n : ℝ) * ε / 2 ≤ s * S r m ω}
  have hsub : {ω : ℕ → α | ε ≤ |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, g (ω t, ω (t + 1))) - μ_g|} ⊆
      (A 0 ((n + 1) / 2) 1 ∪ A 0 ((n + 1) / 2) (-1)) ∪ (A 1 (n / 2) 1 ∪ A 1 (n / 2) (-1)) := by
    intro ω hω
    have hsplit := sum_range_split_even_odd (fun t ↦ g (ω t, ω (t + 1)) - μ_g) n
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsplit
    have hsum : (n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, g (ω t, ω (t + 1))) - μ_g =
        (n : ℝ)⁻¹ * (S 0 ((n + 1) / 2) ω + S 1 (n / 2) ω) := by
      field_simp [hn_pos.ne']
      linarith [show ∑ t ∈ Finset.range n, g (ω t, ω (t + 1)) - (n : ℝ) * μ_g =
        S 0 ((n + 1) / 2) ω + S 1 (n / 2) ω by simpa [S] using hsplit]
    change ε ≤ |(n : ℝ)⁻¹ * (∑ t ∈ Finset.range n, g (ω t, ω (t + 1))) - μ_g| at hω
    rw [hsum, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul, le_div_iff₀ hn_pos] at hω
    have htri : (n : ℝ) * ε ≤ |S 0 ((n + 1) / 2) ω| + |S 1 (n / 2) ω| := by
      linarith [abs_add_le (S 0 ((n + 1) / 2) ω) (S 1 (n / 2) ω)]
    rcases le_or_gt ((n : ℝ) * ε / 2) |S 0 ((n + 1) / 2) ω| with h0 | h0
    · rcases le_or_gt 0 (S 0 ((n + 1) / 2) ω) with hs | hs
      · exact Or.inl (Or.inl (by simpa [A, abs_of_nonneg hs] using h0))
      · exact Or.inl (Or.inr (by simpa [A, abs_of_neg hs] using h0))
    · have h1 : (n : ℝ) * ε / 2 ≤ |S 1 (n / 2) ω| := by linarith
      rcases le_or_gt 0 (S 1 (n / 2) ω) with hs | hs
      · exact Or.inr (Or.inl (by simpa [A, abs_of_nonneg hs] using h1))
      · exact Or.inr (Or.inr (by simpa [A, abs_of_neg hs] using h1))
  have hA : ∀ r m s, m ≤ n → |s| = 1 → P.real (A r m s) ≤ Real.exp (-(1 / 2) * (n : ℝ) * ε ^ 2) :=
    fun r m s hm hs ↦ by
      simp only [A, S, Finset.mul_sum]
      exact block_hoeffding_tail ν hg_meas hg_mem hmean r s hs hm hn hε
  have hunion := (measureReal_union_le (μ := P)
      (A 0 ((n + 1) / 2) 1 ∪ A 0 ((n + 1) / 2) (-1)) (A 1 (n / 2) 1 ∪ A 1 (n / 2) (-1))).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
  exact (measureReal_mono hsub (measure_ne_top P _)).trans (hunion.trans (by
    linarith [hA 0 ((n + 1) / 2) 1 (by omega) (by norm_num),
      hA 0 ((n + 1) / 2) (-1) (by omega) (by norm_num),
      hA 1 (n / 2) 1 (by omega) (by norm_num), hA 1 (n / 2) (-1) (by omega) (by norm_num)]))

end Helpers

/-! ### 2. Counterexample to Lemma 3.3 Claim 1 at $M = 1, |\mathbb{U}| = 1$ -/

section CounterexampleLemma33

/-- Uniform probability distribution $(1/2)\delta_{\mathrm{false}} + (1/2)\delta_{\mathrm{true}}$
on `Bool`. -/
def cePi : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

/-- Definitional unfolding of `cePi`. -/
theorem cePi_def :
    cePi = (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true := by rw [cePi]

/-- `cePi` is a probability measure. -/
instance instIsProbabilityMeasureCePi : IsProbabilityMeasure cePi := by
  rw [cePi_def]; exact isProb_twoPoint ennreal_half_add_half false true

private lemma integral_cePi (f : Bool → ℝ) :
    ∫ x, f x ∂cePi = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
  rw [cePi_def, integral_add_smul_dirac (by simp) (by simp)]; simp

/-- Controlled i.i.d. uniform Markov kernel on `Bool × Fin 1`. -/
def ceKernel : Kernel (Bool × Fin 1) Bool := Kernel.const (Bool × Fin 1) cePi
/-- Definitional unfolding of `ceKernel`. -/
theorem ceKernel_def : ceKernel = Kernel.const (Bool × Fin 1) cePi := by rw [ceKernel]
/-- Pointwise evaluation of `ceKernel`. -/
@[simp] theorem ceKernel_apply (p : Bool × Fin 1) : ceKernel p = cePi := by
  rw [ceKernel_def, Kernel.const_apply]
/-- `ceKernel` is a Markov kernel. -/
instance instIsMarkovKernelCeKernel : IsMarkovKernel ceKernel := by
  rw [ceKernel_def]; infer_instance

/-- Nonnegative bounded continuous one-stage cost $c(x, 0) = \mathbf{1}_{x = \mathrm{true}}$. -/
def ceCost (p : Bool × Fin 1) : ℝ := if p.1 then 1 else 0
/-- Definitional unfolding of `ceCost`. -/
theorem ceCost_def : ceCost = fun p : Bool × Fin 1 ↦ if p.1 then (1 : ℝ) else 0 := by
  funext p; rw [ceCost]
/-- Pointwise evaluation of `ceCost`. -/
@[simp] theorem ceCost_apply (x : Bool) (u : Fin 1) : ceCost (x, u) = if x then 1 else 0 := by
  rw [ceCost_def]

/-- Single-bin state partition ($M = 1$) of `Bool`. -/
def cePart : StatePartition Bool 1 where
  bins _ := Set.univ
  reps _ := false
  bins_measurable _ := MeasurableSet.univ
  bins_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  bins_cover := by ext x; simp
  reps_mem _ := Set.mem_univ _

/-- Evaluation of `cePart.bins`. -/
@[simp] theorem cePart_bins (i : Fin 1) : cePart.bins i = Set.univ := by rw [cePart]

/-- Constant exploration policy $\phi(0) = 1$ on `Fin 1`. -/
def cePhi (_ : Fin 1) : ℝ := 1
/-- Pointwise evaluation of `cePhi`. -/
@[simp] theorem cePhi_apply (u : Fin 1) : cePhi u = 1 := by rw [cePhi]

/-- I.i.d. trajectory probability measure $\mathbb{P} = \pi^{\otimes \mathbb{N}}$ on `ℕ → Bool`. -/
def ceProb : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ cePi)
/-- Definitional unfolding of `ceProb`. -/
theorem ceProb_def : ceProb = Measure.infinitePi (fun _ : ℕ ↦ cePi) := by rw [ceProb]
/-- `ceProb` is a probability measure. -/
instance instIsProbabilityMeasureCeProb : IsProbabilityMeasure ceProb := by
  rw [ceProb_def]; infer_instance

/-- State process $X_n(\omega) = \omega(n)$ for the Lemma 3.3 counterexample. -/
def ceXseq (n : ℕ) (ω : ℕ → Bool) : Bool := ω n
/-- Pointwise evaluation of `ceXseq`. -/
@[simp] theorem ceXseq_apply (n : ℕ) (ω : ℕ → Bool) : ceXseq n ω = ω n := by rw [ceXseq]

/-- Constant action process $U_n(\omega) = 0 \in \mathrm{Fin}\,1$ for the Lemma 3.3 counterexample.
-/
def ceUseq (_ : ℕ) (_ : ℕ → Bool) : Fin 1 := 0
/-- Pointwise evaluation of `ceUseq`. -/
@[simp] theorem ceUseq_apply (n : ℕ) (ω : ℕ → Bool) : ceUseq n ω = 0 := by rw [ceUseq]

private lemma measurable_ceXseq (n : ℕ) : Measurable (ceXseq n) := by
  rw [show ceXseq n = fun ω : ℕ → Bool ↦ ω n from funext (ceXseq_apply n)]
  exact measurable_pi_apply n

/-- The counterexample MDP satisfies `BasicRegularity`. -/
theorem basicRegularity_ce : BasicRegularity ceCost ceKernel where
  cost_nonneg := fun ⟨x, u⟩ ↦ by cases x <;> simp
  cost_bdd := ⟨1, fun ⟨x, u⟩ ↦ by cases x <;> simp⟩
  cost_continuous := continuous_of_discreteTopology
  kernel_weaklyContinuous _ := continuous_of_discreteTopology

/-- Exact supremum norm `supNorm ceCost = 1`. -/
theorem supNorm_ceCost : supNorm ceCost = 1 := by
  refine le_antisymm (supNorm_le zero_le_one fun ⟨x, u⟩ ↦ by cases x <;> simp) ?_
  simpa using abs_le_supNorm_of_bdd (f := ceCost)
    ⟨1, fun ⟨x, u⟩ ↦ by cases x <;> simp⟩ (true, 0)

/-- Exact exploration-occupancy constant `kappaPi cePart cePi cePhi = 1`. -/
theorem kappaPi_ce : kappaPi cePart cePi cePhi = 1 := by
  have huniv : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by
    ext ⟨i, u⟩; simp [Subsingleton.elim i 0, Subsingleton.elim u 0]
  rw [kappaPi_eq_inf' cePart cePi cePhi ⟨(0, 0), Finset.mem_univ _⟩]
  simp only [huniv, Finset.inf'_singleton, cePhi_apply, cePart_bins, probReal_univ, mul_one]

/-- Exact quantized cost `quantizedCost cePart cePi ceCost (0, 0) = 1 / 2`. -/
theorem quantizedCost_ce : quantizedCost cePart cePi ceCost (0, 0) = 1 / 2 := by
  rw [quantizedCost_eq_div, cePart_bins, Measure.restrict_univ, probReal_univ, div_one]
  simpa [ceCost_apply] using integral_cePi (fun x ↦ ceCost (x, 0))

/-- The counterexample MDP satisfies `MarkovLearningAssump` with constants $c_0 = 1/2, C_0 = 4$. -/
theorem markovLearningAssump_ce :
    MarkovLearningAssump ceProb ceKernel cePi cePhi ceXseq ceUseq cePart (1 / 2) 4 where
  pi_prob := inferInstance
  pi_bins_pos i := by rw [cePart_bins, measure_univ]; exact zero_lt_one
  phi_pos _ := by simp
  phi_sum_one := by simp
  Xseq_meas := measurable_ceXseq
  Useq_meas _ := measurable_const
  c0_pos := by norm_num
  C0_pos := by norm_num
  hoeffding f hf_meas hf_mem ε hε n hn := by
    let g : Bool × Bool → ℝ := fun p ↦ f (p.1, 0, p.2)
    have hmean : ∫ p, g p ∂(cePi.prod cePi) =
        ∫ x, (∑ u : Fin 1, cePhi u * ∫ x', f (x, u, x') ∂(ceKernel (x, u))) ∂cePi := by
      rw [integral_prod g Integrable.of_finite]; simp [g]
    rw [ceProb_def]
    simpa [g, ceXseq_apply, ceUseq_apply] using subgaussian_twoBlock_hoeffding cePi
      (hf_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
      (fun p ↦ hf_mem _) hmean hε hn

private lemma empCostEst_ce_eq {N : ℕ} (hN : 1 ≤ N) (ω : ℕ → Bool) :
    empCostEst cePart ceCost ceXseq ceUseq N ω (0, 0) =
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, (if ω t then (1 : ℝ) else 0) := by
  classical
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hocc : empOccFreq cePart ceXseq ceUseq N 0 0 ω = 1 := by
    rw [empOccFreq_def]; simp [hN_pos.ne']
  rw [empCostEst_def, hocc, ite_eq_left_iff.mpr fun h ↦ absurd zero_lt_one h, div_one,
    empCostFreq_def]; simp

private lemma ce_variance_identity {N : ℕ} (hN : 1 ≤ N) :
    ∫ ω, (empCostEst cePart ceCost ceXseq ceUseq N ω (0, 0) - 1 / 2) ^ 2 ∂ceProb =
      1 / (4 * (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let ξ₀ : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else 0) - 1 / 2
  let ξ : ℕ → (ℕ → Bool) → ℝ := fun t ω ↦ ξ₀ (ω t)
  have hξ_meas : ∀ t, Measurable (ξ t) := fun t ↦
    (measurable_of_finite ξ₀).comp (measurable_pi_apply t)
  have hξ_bdd : ∀ t ω, |ξ t ω| ≤ 1 / 2 := fun t ω ↦ by
    cases h : ω t <;> (dsimp [ξ, ξ₀]; rw [h]; norm_num)
  have hξ_sq : ∀ t ω, ξ t ω * ξ t ω = 1 / 4 := fun t ω ↦ by
    cases h : ω t <;> (dsimp [ξ, ξ₀]; rw [h]; norm_num)
  have hξ_cross : ∀ t s, t ≠ s → ∫ ω, ξ t ω * ξ s ω ∂ceProb = 0 := fun t s hts ↦ by
    have h := integral_map (μ := ceProb) (φ := fun ω ↦ (ω t, ω s))
      (f := fun p : Bool × Bool ↦ ξ₀ p.1 * ξ₀ p.2)
      ((measurable_pi_apply t).prodMk (measurable_pi_apply s)).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable
    rw [ceProb_def, Measure.infinitePi_map_eval_prod hts, integral_prod _ Integrable.of_finite] at h
    simp only [integral_cePi, ξ₀, Bool.false_eq_true, ↓reduceIte] at h
    norm_num at h; exact h.symm
  have hpoint : ∀ ω, (empCostEst cePart ceCost ceXseq ceUseq N ω (0, 0) - 1 / 2) ^ 2 =
      ((N : ℝ)⁻¹) ^ 2 * ∑ t ∈ Finset.range N, ∑ s ∈ Finset.range N, ξ t ω * ξ s ω := fun ω ↦ by
    have hlin : empCostEst cePart ceCost ceXseq ceUseq N ω (0, 0) - 1 / 2 =
        (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ξ t ω := by
      rw [empCostEst_ce_eq hN ω]
      simp only [ξ, ξ₀, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    rw [hlin, mul_pow]; congr 1; rw [sq, Finset.sum_mul_sum]
  have hint_prod : ∀ t s, Integrable (fun ω ↦ ξ t ω * ξ s ω) ceProb := fun t s ↦
    Integrable.of_bound ((hξ_meas t).mul (hξ_meas s)).aestronglyMeasurable (1 / 4)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hξ_bdd t ω) (hξ_bdd s ω) (abs_nonneg _) (by norm_num)).trans_eq
          (by norm_num))
  simp_rw [hpoint]
  rw [integral_const_mul, integral_sum_range N _ fun t _ ↦
    integrable_sum_range N _ fun s _ ↦ hint_prod t s]
  have hinner : ∀ t ∈ Finset.range N,
      ∫ ω, (∑ s ∈ Finset.range N, ξ t ω * ξ s ω) ∂ceProb = 1 / 4 := fun t ht ↦ by
    rw [integral_sum_range N _ fun s _ ↦ hint_prod t s, Finset.sum_eq_single t]
    · simp_rw [hξ_sq]; simp
    · exact fun s _ hst ↦ hξ_cross t s hst.symm
    · exact fun hnt ↦ absurd ht hnt
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hN_pos.ne']

/-- **Compiling counterexample for Lemma 3.3 (`\label{lemma:Markov_con}`, claim 1) at
$M = 1, |\mathbb{U}| = 1$**: for every candidate absolute constant $C \in \mathbb{R}$, at $N = 100$
the literal Lemma 3.3(1) upper bound with $\sqrt{\log(M|\mathbb{U}|)/N}$ is strictly smaller than
the expected empirical cost error on the 2-state Bernoulli MDP. -/
theorem counterexample_lemma_markov_con_M1_U1 (C : ℝ) :
    ∃ N : ℕ, 1 ≤ N ∧
      C * Real.sqrt ((1 + 2 * 4) / (1 / 2)) * supNorm ceCost / kappaPi cePart cePi cePhi *
          Real.sqrt (Real.log ((1 : ℝ) * (Fintype.card (Fin 1) : ℝ)) / (N : ℝ)) +
        2 * 4 * supNorm ceCost * ((1 : ℝ) * (Fintype.card (Fin 1) : ℝ)) *
          Real.exp (-((1 / 2) / 4) * kappaPi cePart cePi cePhi ^ 2 * (N : ℝ)) <
      ∫ ω, supNorm (fun p ↦
        empCostEst cePart ceCost ceXseq ceUseq N ω p - quantizedCost cePart cePi ceCost p)
        ∂ceProb := by
  refine ⟨100, by norm_num, ?_⟩
  let D : (ℕ → Bool) → ℝ := fun ω ↦ empCostEst cePart ceCost ceXseq ceUseq 100 ω (0, 0) - 1 / 2
  have hsup_eq : ∀ ω, supNorm (fun p : Fin 1 × Fin 1 ↦
      empCostEst cePart ceCost ceXseq ceUseq 100 ω p - quantizedCost cePart cePi ceCost p) =
      |D ω| := fun ω ↦ le_antisymm
    (supNorm_le (abs_nonneg _) fun ⟨i, u⟩ ↦ by
      rw [Subsingleton.elim i 0, Subsingleton.elim u 0, quantizedCost_ce])
    (by
      have hle := abs_le_supNorm (f := fun p : Fin 1 × Fin 1 ↦
        empCostEst cePart ceCost ceXseq ceUseq 100 ω p - quantizedCost cePart cePi ceCost p)
        (Set.finite_range _).bddAbove (0, 0)
      rwa [quantizedCost_ce] at hle)
  simp_rw [hsup_eq]
  have hY_le : ∀ ω, |D ω| ≤ 1 / 2 := fun ω ↦ by
    have h0 := empCostEst_nonneg cePart basicRegularity_ce.cost_nonneg ceXseq ceUseq 100 ω (0, 0)
    have h1 := (le_abs_self _).trans (abs_empCostEst_le cePart (c := ceCost) zero_le_one
      (fun ⟨x, u⟩ ↦ by cases x <;> simp) ceXseq ceUseq 100 ω (0, 0))
    dsimp only [D]; rw [abs_le]; constructor <;> linarith
  have hD_meas : Measurable D :=
    (measurable_empCostEst cePart measurable_ceXseq (fun _ ↦ measurable_const) 100
      (measurable_of_finite ceCost) (0, 0)).sub measurable_const
  have hlb : 1 / 200 ≤ ∫ ω, |D ω| ∂ceProb := by
    have hY_int : Integrable (fun ω ↦ |D ω|) ceProb :=
      Integrable.of_bound (continuous_abs.measurable.comp hD_meas).aestronglyMeasurable (1 / 2)
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hY_le ω)
    have hsq_int : Integrable (fun ω ↦ 2 * (D ω) ^ 2) ceProb :=
      Integrable.of_bound (measurable_const.mul ((continuous_pow 2).measurable.comp
        hD_meas)).aestronglyMeasurable (1 / 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs]
          nlinarith [hY_le ω, abs_nonneg (D ω)])
    have hmono := integral_mono hsq_int hY_int fun ω ↦ by
      rw [← sq_abs]; nlinarith [hY_le ω, abs_nonneg (D ω)]
    rw [integral_const_mul, ce_variance_identity (N := 100) (by norm_num)] at hmono
    norm_num at hmono; exact hmono
  simp only [supNorm_ceCost, kappaPi_ce, Fintype.card_fin, Nat.cast_one, mul_one, Real.log_one,
    zero_div, Real.sqrt_zero, mul_zero, zero_add, one_pow, div_one]
  have hexp_ge : (4096 : ℝ) ≤ Real.exp (25 / 2) := calc
    (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) := by norm_num
    _ ≤ (Real.exp 1) ^ (12 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 12
    _ = Real.exp ((12 : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 12).symm
    _ ≤ Real.exp (25 / 2) := Real.exp_le_exp.mpr (by norm_num)
  have hexp_lt : 2 * 4 * Real.exp (-((1 / 2) / 4) * (100 : ℕ)) < 1 / 200 := by
    rw [show -((1 / 2 : ℝ) / 4) * (100 : ℕ) = -(25 / 2 : ℝ) by norm_num, Real.exp_neg,
      mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith

end CounterexampleLemma33

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses -/

section ContinuousMDPWitness

/-- **Witness 1 (continuous-state contracting MDP)**: on $X = [0, 1]$, $U = \mathrm{Bool}$,
jointly witnesses `WassersteinRegular`, `AverageWassersteinRegular`, `Minorization`,
`EquicontinuousAssump`, and a bounded 2-bin partition with positive minorant mass in every bin. -/
theorem witness_continuous_mdp_main_hypotheses :
    ∃ (c : Set.Icc (0 : ℝ) 1 × Bool → ℝ)
      (T : Kernel (Set.Icc (0 : ℝ) 1 × Bool) (Set.Icc (0 : ℝ) 1))
      (_ : IsMarkovKernel T) (ρ : Measure (Set.Icc (0 : ℝ) 1))
      (P : StatePartition (Set.Icc (0 : ℝ) 1) 2),
      WassersteinRegular c T (1 / 2) (1 / 2) (1 / 4) ∧
      AverageWassersteinRegular c T (1 / 2) (1 / 4) ∧
      Minorization T ρ (1 / 2) ∧
      EquicontinuousAssump c T (2 / 3) ∧
      (∀ i, Bornology.IsBounded (P.bins i)) ∧
      (∀ i, 0 < ρ (P.bins i)) ∧
      c (⟨0, by norm_num, by norm_num⟩, false) ≠ c (⟨0, by norm_num, by norm_num⟩, true) ∧
      c (⟨0, by norm_num, by norm_num⟩, true) ≠ c (⟨1, by norm_num, by norm_num⟩, true) := by
  let X := Set.Icc (0 : ℝ) 1
  let p₀ : X := ⟨1 / 4, by norm_num, by norm_num⟩
  let p₁ : X := ⟨3 / 4, by norm_num, by norm_num⟩
  let c : X × Bool → ℝ := fun p ↦ if p.2 then (p.1 : ℝ) / 2 else (1 - (p.1 : ℝ)) / 2
  let g : X × Bool → X := fun p ↦
    ⟨(1 / 2 : ℝ) * (p.1 : ℝ) + if p.2 then 1 / 2 else 0, by
      split_ifs <;> constructor <;> linarith [p.1.2.1, p.1.2.2]⟩
  let f : X × Bool × Fin 3 → X := fun q ↦
    if q.2.2 = 0 then g (q.1, q.2.1) else if q.2.2 = 1 then p₀ else p₁
  let μW : Measure (Fin 3) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 1 +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac 2
  have hμW_prob : IsProbabilityMeasure μW := ⟨by
    simp only [μW, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one, add_assoc]
    rw [show (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul], ennreal_half_add_half]⟩
  have hg_cont : Continuous g := Continuous.subtype_mk
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) else 0)).comp
        continuous_snd)) _
  have hf_cont_w : ∀ w : Fin 3, Continuous (fun p : X × Bool ↦ f (p.1, p.2, w)) := fun w ↦ by
    fin_cases w
    · simpa [f] using hg_cont
    · simpa [f] using (continuous_const : Continuous fun _ : X × Bool ↦ p₀)
    · simpa [f] using (continuous_const : Continuous fun _ : X × Bool ↦ p₁)
  have hf_meas : Measurable f :=
    Measurable.ite (measurable_snd.comp measurable_snd <| MeasurableSet.singleton 0)
      (hg_cont.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (Measurable.ite (measurable_snd.comp measurable_snd <| MeasurableSet.singleton 1)
        measurable_const measurable_const)
  let T : Kernel (X × Bool) X := disturbanceKernel f hf_meas μW
  let ρ : Measure X := (2 : ℝ≥0∞)⁻¹ • Measure.dirac p₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac p₁
  have hρ_prob : IsProbabilityMeasure ρ := isProb_twoPoint ennreal_half_add_half p₀ p₁
  have hT_apply : ∀ p : X × Bool, T p = (2 : ℝ≥0∞)⁻¹ • Measure.dirac (g p) +
      (4 : ℝ≥0∞)⁻¹ • Measure.dirac p₀ + (4 : ℝ≥0∞)⁻¹ • Measure.dirac p₁ := fun p ↦ by
    have hsec : Measurable (fun w : Fin 3 ↦ f (p.1, p.2, w)) := measurable_of_finite _
    rw [disturbanceKernel_apply, show μW = _ from rfl, Measure.map_add _ _ hsec,
      Measure.map_add _ _ hsec, Measure.map_smul _ hsec.aemeasurable,
      Measure.map_smul _ hsec.aemeasurable, Measure.map_smul _ hsec.aemeasurable,
      Measure.map_dirac' hsec, Measure.map_dirac' hsec, Measure.map_dirac' hsec]; simp [f]
  have hc_nn : ∀ p : X × Bool, 0 ≤ c p := fun p ↦ by
    simp only [c]; split_ifs <;> linarith [p.1.2.1, p.1.2.2]
  have hc_bdd : ∃ M : ℝ, ∀ p : X × Bool, |c p| ≤ M := ⟨1, fun p ↦ by
    rw [abs_of_nonneg (hc_nn p)]; simp only [c]; split_ifs <;> linarith [p.1.2.1, p.1.2.2]⟩
  have hc_cont : Continuous c := continuous_bool_if
    ((continuous_subtype_val.comp continuous_fst).div_const 2)
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div_const 2)
  have hc_lip : ∀ u : Bool, LipschitzWith (1 / 2 : ℝ≥0) (fun x : X ↦ c (x, u)) := fun u ↦
    half_lip_if (fun x y ↦ by rw [Subtype.dist_eq, Real.dist_eq]) u
  have hg_lip : ∀ u : Bool, LipschitzWith (1 / 2 : ℝ≥0) (fun x : X ↦ g (x, u)) := fun u ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [g, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show (1 / 2 : ℝ) * (x : ℝ) + (if u then (1 / 2 : ℝ) else 0) -
        ((1 / 2 : ℝ) * (y : ℝ) + if u then (1 / 2 : ℝ) else 0) =
        (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) by ring, abs_mul, abs_of_nonneg (by norm_num)]
  have hT_lip : ∀ (u : Bool) (x y : X),
      TauCeti.wassersteinEDist 1 (T (x, u)) (T (y, u)) ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro u x y
    rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine iSup₂_le fun v hv ↦ ?_
    have hint_T : ∀ p : X × Bool, ∫ z, v z ∂(T p) =
        (1 / 2 : ℝ) * v (g p) + (1 / 4 : ℝ) * v p₀ + (1 / 4 : ℝ) * v p₁ := fun p ↦ by
      rw [hT_apply p, integral_add_measure
        (((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
          ((integrable_dirac (by simp)).smul_measure (by simp)))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
        integral_add_smul_dirac (by simp) (by simp), integral_smul_measure, integral_dirac]
      simp [smul_eq_mul]
    rw [hint_T (x, u), hint_T (y, u)]
    have hvg : v (g (x, u)) - v (g (y, u)) ≤ dist (g (x, u)) (g (y, u)) := by
      simpa [Real.dist_eq] using (le_abs_self _).trans (hv.dist_le_mul (g (x, u)) (g (y, u)))
    have hgxy : dist (g (x, u)) (g (y, u)) ≤ (1 / 2 : ℝ) * dist x y := by
      simpa using (hg_lip u).dist_le_mul x y
    calc ENNReal.ofReal _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * dist x y) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ = ((1 / 4 : ℝ≥0) : ℝ≥0∞) * edist x y := by
          rw [ENNReal.ofReal_mul (by norm_num), ← edist_dist]
          congr 1; rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hAW : AverageWassersteinRegular c T (1 / 2) (1 / 4) :=
    (averageWassersteinRegular_iff c T (1 / 2) (1 / 4)).mpr
      ⟨basicRegularity_disturbanceKernel hc_nn hc_bdd hc_cont hf_meas hf_cont_w μW,
        hc_lip, hT_lip, by norm_num⟩
  have hmin : Minorization T ρ (1 / 2) :=
    { rho_prob := hρ_prob
      eps_pos := by norm_num
      minorize := fun x u A _ ↦ by
        rw [hT_apply (x, u), show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
        simp only [ρ, add_apply, smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
          ennreal_half_mul_half, add_assoc]
        exact le_add_self }
  let P : StatePartition X 2 :=
    { bins := fun i ↦ if i = 0 then {x : X | (x : ℝ) ≤ 1 / 2} else {x : X | 1 / 2 < (x : ℝ)}
      reps := fun i ↦ if i = 0 then p₀ else p₁
      bins_measurable := fun i ↦ by
        fin_cases i
        · exact measurableSet_le continuous_subtype_val.measurable measurable_const
        · exact measurableSet_lt measurable_const continuous_subtype_val.measurable
      bins_disjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact Set.disjoint_left.mpr fun x h0 h1 ↦ by
            change (x : ℝ) ≤ 1 / 2 at h0; change 1 / 2 < (x : ℝ) at h1; linarith
        · exact Set.disjoint_left.mpr fun x h1 h0 ↦ by
            change (x : ℝ) ≤ 1 / 2 at h0; change 1 / 2 < (x : ℝ) at h1; linarith
        · exact absurd rfl hij
      bins_cover := by
        ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases le_or_gt (x : ℝ) (1 / 2) with h | h
        · exact ⟨0, by simpa using h⟩
        · exact ⟨1, by simpa using h⟩
      reps_mem := fun i ↦ by fin_cases i <;> simp [p₀, p₁] <;> norm_num }
  have hρ_bins : ∀ i, 0 < ρ (P.bins i) := fun i ↦ by
    fin_cases i
    · have hp₀ : p₀ ∈ P.bins 0 := by simp [P, p₀]; norm_num
      have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * Measure.dirac p₀ (P.bins 0) := by simp [hp₀]
      exact hpos.trans_le (by simp only [ρ, add_apply, smul_apply, smul_eq_mul]; exact le_self_add)
    · have hp₁ : p₁ ∈ P.bins 1 := by simp [P, p₁]; norm_num
      have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ * Measure.dirac p₁ (P.bins 1) := by simp [hp₁]
      exact hpos.trans_le (by simp only [ρ, add_apply, smul_apply, smul_eq_mul]; exact le_add_self)
  exact ⟨c, T, inferInstance, ρ, P, hAW.toWassersteinRegular (by norm_num) (by norm_num),
    hAW, hmin, equicontinuous_two_thirds hAW,
    fun _ ↦ (isCompact_univ : IsCompact (Set.univ : Set X)).isBounded.subset (Set.subset_univ _),
    hρ_bins, by simp [c], by simp [c]⟩

end ContinuousMDPWitness

section LearningWitness

private def bernThreeQuarters : Measure Bool :=
  (4 : ℝ≥0∞)⁻¹ • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true

private def bernOneQuarter : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac false + (4 : ℝ≥0∞)⁻¹ • Measure.dirac true

private lemma map_not_bernThreeQuarters : bernThreeQuarters.map Bool.not = bernOneQuarter := by
  have hm : Measurable Bool.not := measurable_of_finite _
  rw [bernThreeQuarters, bernOneQuarter, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm false, Measure.map_dirac' hm true, Bool.not_false, Bool.not_true,
    add_comm]

private lemma integral_bernThreeQuarters (f : Bool → ℝ) :
    ∫ x, f x ∂bernThreeQuarters = (1 / 4 : ℝ) * f false + (3 / 4 : ℝ) * f true := by
  rw [bernThreeQuarters, integral_add_smul_dirac (by simp)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  simp [ENNReal.toReal_div]

private lemma integral_bernOneQuarter (f : Bool → ℝ) :
    ∫ x, f x ∂bernOneQuarter = (3 / 4 : ℝ) * f false + (1 / 4 : ℝ) * f true := by
  rw [bernOneQuarter, integral_add_smul_dirac (ENNReal.div_ne_top (by norm_num) (by norm_num))
    (by simp)]
  simp [ENNReal.toReal_div]

/-- **Witness 2 (non-degenerate 2-bin, 2-action learning MDP)**: on $X = \mathrm{Bool}$,
$U = \mathrm{Bool}$, $M = 2$, jointly witnesses a state-and-action-dependent MDP satisfying
`BasicRegularity`, `Minorization`, `IIDTransitionSample` ($N_0 = 1$), `MarkovLearningAssump`
($c_0 = 1/2, C_0 = 4$), $0 < \kappa_{\pi, 2}$, and $0 < \kappa_{\mathcal{T}, 2}$. -/
theorem witness_nondegenerate_learning_hypotheses :
    ∃ (c : Bool × Bool → ℝ) (T : Kernel (Bool × Bool) Bool) (_ : IsMarkovKernel T)
      (π : Measure Bool) (φ : Bool → ℝ) (P : StatePartition Bool 2)
      (P_prob : Measure (ℕ → Bool × Bool)) (_ : IsProbabilityMeasure P_prob)
      (Xseq : ℕ → (ℕ → Bool × Bool) → Bool) (Useq : ℕ → (ℕ → Bool × Bool) → Bool)
      (Xsim Ysim : Fin 1 → Fin 2 → Bool → (ℕ → Bool × Bool) → Bool),
      BasicRegularity c T ∧ Minorization T π (1 / 2) ∧
      IIDTransitionSample P_prob T π P Xsim Ysim ∧
      MarkovLearningAssump P_prob T π φ Xseq Useq P (1 / 2) 4 ∧
      0 < kappaPi P π φ ∧ 0 < kappaT P π T ∧
      T (false, false) ≠ T (true, false) ∧ T (false, false) ≠ T (false, true) ∧
      c (false, false) ≠ c (true, true) := by
  have : IsProbabilityMeasure bernThreeQuarters :=
    isProb_twoPoint ennreal_quarter_add_three_quarters false true
  have : IsProbabilityMeasure bernOneQuarter :=
    isProb_twoPoint (by rw [add_comm]; exact ennreal_quarter_add_three_quarters) false true
  let c : Bool × Bool → ℝ := fun p ↦
    if p.1 then (if p.2 then 1 else 1 / 2) else (if p.2 then 1 / 4 else 0)
  let T : Kernel (Bool × Bool) Bool :=
    { toFun := fun p ↦ if p.1 = p.2 then bernThreeQuarters else bernOneQuarter
      measurable' := measurable_of_finite _ }
  have hT_markov : IsMarkovKernel T := ⟨fun p ↦ by
    change IsProbabilityMeasure (if p.1 = p.2 then bernThreeQuarters else bernOneQuarter)
    split_ifs <;> infer_instance⟩
  let φ : Bool → ℝ := fun _ ↦ 1 / 2
  let P : StatePartition Bool 2 :=
    { bins := fun i ↦ if i = 0 then {false} else {true}
      reps := fun i ↦ if i = 0 then false else true
      bins_measurable := fun _ ↦ MeasurableSet.of_discrete
      bins_disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
      bins_cover := by
        ext x; cases x
        · exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨0, by simp⟩⟩
        · exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨1, by simp⟩⟩
      reps_mem := fun i ↦ by fin_cases i <;> simp }
  let ν : Measure (Bool × Bool) := cePi.prod bernThreeQuarters
  let P_prob : Measure (ℕ → Bool × Bool) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let dec : Bool × Bool → Bool := fun p ↦ if p.1 then p.2 else !p.2
  let Xseq : ℕ → (ℕ → Bool × Bool) → Bool := fun t ω ↦ dec (ω t)
  let Useq : ℕ → (ℕ → Bool × Bool) → Bool := fun t ω ↦
    if (ω (t + 1)).1 then dec (ω t) else !(dec (ω t))
  let Xsim : Fin 1 → Fin 2 → Bool → (ℕ → Bool × Bool) → Bool := fun _ i _ _ ↦ P.reps i
  let Ysim : Fin 1 → Fin 2 → Bool → (ℕ → Bool × Bool) → Bool := fun _ i u ω ↦
    if P.reps i = u then (ω 1).2 else !(ω 1).2
  have hbasic : BasicRegularity c T :=
    { cost_nonneg := fun ⟨x, u⟩ ↦ by cases x <;> cases u <;> simp [c]
      cost_bdd := ⟨1, fun ⟨x, u⟩ ↦ by cases x <;> cases u <;> simp [c] <;> norm_num⟩
      cost_continuous := continuous_of_discreteTopology
      kernel_weaklyContinuous := fun _ ↦ continuous_of_discreteTopology }
  have hmin : Minorization T cePi (1 / 2) :=
    { rho_prob := inferInstance
      eps_pos := by norm_num
      minorize := fun x u A _ ↦ by
        have hle34 : (4 : ℝ≥0∞)⁻¹ ≤ (3 / 4 : ℝ≥0∞) := by
          rw [show (3 / 4 : ℝ≥0∞) = 3 * (4 : ℝ≥0∞)⁻¹ by rw [div_eq_mul_inv]]
          calc (4 : ℝ≥0∞)⁻¹ = 1 * (4 : ℝ≥0∞)⁻¹ := (one_mul _).symm
            _ ≤ 3 * (4 : ℝ≥0∞)⁻¹ := mul_le_mul_left (by norm_num) _
        change ENNReal.ofReal (1 / 2) * cePi A ≤
          (if x = u then bernThreeQuarters else bernOneQuarter) A
        rw [show ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
        simp only [cePi_def, add_apply, smul_apply, smul_eq_mul, mul_add, ← mul_assoc,
          ennreal_half_mul_half]
        split_ifs
        · simp only [bernThreeQuarters, add_apply, smul_apply, smul_eq_mul]
          exact add_le_add le_rfl (mul_le_mul_left hle34 _)
        · simp only [bernOneQuarter, add_apply, smul_apply, smul_eq_mul]
          exact add_le_add (mul_le_mul_left hle34 _) le_rfl }
  have hπ_bins : ∀ i : Fin 2, 0 < cePi (P.bins i) := fun i ↦ by
    fin_cases i <;> simp [P, cePi_def]
  have hbinCond : ∀ i : Fin 2, binCondMeasure P cePi i = Measure.dirac (P.reps i) := fun i ↦ by
    ext A _
    fin_cases i <;>
      simp only [binCondMeasure_apply, P, cePi_def, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator]
    · by_cases hf : false ∈ A <;> simp [hf, ENNReal.mul_inv_cancel]
    · by_cases ht : true ∈ A <;> simp [ht, ENNReal.mul_inv_cancel]
  have hYsim_meas : ∀ k i u, Measurable (Ysim k i u) := fun _ i u ↦
    (measurable_of_finite (fun p : Bool × Bool ↦ if P.reps i = u then p.2 else !p.2)).comp
      (measurable_pi_apply 1)
  have hiid : IIDTransitionSample P_prob T cePi P Xsim Ysim :=
    { pi_prob := inferInstance
      pi_bins_pos := hπ_bins
      Xsim_meas := fun _ _ _ ↦ measurable_const
      Ysim_meas := hYsim_meas
      indep := fun i u ↦ by
        rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s sets _
        rcases Finset.eq_empty_or_nonempty s with rfl | ⟨k, hk⟩
        · simp
        · have hs : s = {k} := by
            ext j; simp only [Finset.mem_singleton]
            exact ⟨fun _ ↦ Subsingleton.elim j k, fun h ↦ h ▸ hk⟩
          simp [hs]
      law := fun k i u ↦ by
        have hmeas1 : Measurable (fun ω : ℕ → Bool × Bool ↦ (ω 1).2) :=
          measurable_snd.comp (measurable_pi_apply 1)
        have hmap1 : P_prob.map (fun ω ↦ (ω 1).2) = bernThreeQuarters := by
          change P_prob.map (Prod.snd ∘ fun ω ↦ ω 1) = _
          rw [← Measure.map_map measurable_snd (measurable_pi_apply 1),
            Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) 1, Measure.map_snd_prod, measure_univ,
            one_smul]
        have hY_map : P_prob.map (Ysim k i u) = T (P.reps i, u) := by
          change P_prob.map (Ysim k i u) =
            if P.reps i = u then bernThreeQuarters else bernOneQuarter
          by_cases hiu : P.reps i = u
          · simpa only [Ysim, hiu, ↓reduceIte] using hmap1
          · have hcomp : Ysim k i u = Bool.not ∘ (fun ω ↦ (ω 1).2) := by
              ext ω; simp [Ysim, hiu]
            rw [hcomp, ← Measure.map_map (measurable_of_finite Bool.not) hmeas1, hmap1,
              map_not_bernThreeQuarters, ite_eq_right_iff.mpr fun h ↦ absurd h hiu]
        have hpair : P_prob.map (fun ω ↦ (Xsim k i u ω, Ysim k i u ω)) =
            (Measure.dirac (P.reps i)).prod (P_prob.map (Ysim k i u)) := by
          change P_prob.map ((fun y ↦ (P.reps i, y)) ∘ Ysim k i u) = _
          rw [← Measure.map_map measurable_prodMk_left (hYsim_meas k i u)]
          ext s hs
          rw [Measure.map_apply measurable_prodMk_left hs, Measure.prod_apply hs,
            lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
        rw [hpair, hY_map, hbinCond i]
        ext s hs
        rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
          Measure.compProd_apply hs, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hs),
          Kernel.comap_apply] }
  have hmarkov : MarkovLearningAssump P_prob T cePi φ Xseq Useq P (1 / 2) 4 :=
    { pi_prob := inferInstance
      pi_bins_pos := hπ_bins
      phi_pos := fun _ ↦ by norm_num [φ]
      phi_sum_one := by norm_num [φ]
      Xseq_meas := fun n ↦ (measurable_of_finite dec).comp (measurable_pi_apply n)
      Useq_meas := fun n ↦ by
        change Measurable ((fun q : (Bool × Bool) × (Bool × Bool) ↦
          if q.2.1 then dec q.1 else !(dec q.1)) ∘ fun ω : ℕ → Bool × Bool ↦ (ω n, ω (n + 1)))
        exact (measurable_of_finite _).comp
          ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
      c0_pos := by norm_num
      C0_pos := by norm_num
      hoeffding := fun f _ hf_mem ε hε n hn ↦ by
        let g : (Bool × Bool) × (Bool × Bool) → ℝ := fun q ↦
          f (dec q.1, if q.2.1 then dec q.1 else !(dec q.1), dec q.2)
        have hmean : ∫ q, g q ∂(ν.prod ν) =
            ∫ x, (∑ u : Bool, φ u * ∫ x', f (x, u, x') ∂(T (x, u))) ∂cePi := by
          rw [integral_prod g Integrable.of_finite]
          have h1 : ∀ a : Bool × Bool, ∫ b, g (a, b) ∂ν =
              ∫ b₁, ∫ b₂, g (a, (b₁, b₂)) ∂bernThreeQuarters ∂cePi := fun a ↦
            integral_prod _ Integrable.of_finite
          simp_rw [h1]
          rw [show ν = cePi.prod bernThreeQuarters from rfl, integral_prod _ Integrable.of_finite]
          simp only [integral_cePi, integral_bernThreeQuarters, Fintype.sum_bool, φ, g, dec]
          change _ = (1 / 2 : ℝ) *
            ((1 / 2 : ℝ) * ∫ x', f (false, true, x') ∂bernOneQuarter +
              (1 / 2 : ℝ) * ∫ x', f (false, false, x') ∂bernThreeQuarters) +
            (1 / 2 : ℝ) *
            ((1 / 2 : ℝ) * ∫ x', f (true, true, x') ∂bernThreeQuarters +
              (1 / 2 : ℝ) * ∫ x', f (true, false, x') ∂bernOneQuarter)
          simp only [integral_bernThreeQuarters, integral_bernOneQuarter,
            Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
          ring
        simpa [g, P_prob, Xseq, Useq] using
          subgaussian_twoBlock_hoeffding ν (measurable_of_finite g) (fun q ↦ hf_mem _)
            hmean hε hn }
  have hne_meas : bernThreeQuarters ≠ bernOneQuarter := fun h ↦ by
    have h1 := congrArg (fun m : Measure Bool ↦ (m {true}).toReal) h
    simp [bernThreeQuarters, bernOneQuarter, ENNReal.toReal_div] at h1
    norm_num at h1
  exact ⟨c, T, hT_markov, cePi, φ, P, P_prob, inferInstance, Xseq, Useq, Xsim, Ysim,
    hbasic, hmin, hiid, hmarkov,
    kappaPi_pos P (by norm_num) hπ_bins (fun _ ↦ by norm_num [φ]),
    kappaT_pos P T (by norm_num) hπ_bins,
    by simpa [T] using hne_meas, by simpa [T] using hne_meas, by simp [c]⟩

end LearningWitness

section ProjAdditiveWitness

private lemma euclideanSpace_fin1_norm_eq (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- **Witness 3 (Fournier–Guillin + projected-additive Euclidean MDP)**: on
$S_1 = \{v \in \mathbb{R}^1 \mid v_0 \in [0, 1]\}$ with `Bool` actions, jointly witnesses
`MeasureTheory.FournierGuillinExponentCond 1 3`, `TauCeti.HasFiniteMoment (ENNReal.ofReal 3) μ`,
and `WassersteinRegular`, `AverageWassersteinRegular`, and `EquicontinuousAssump` for
`projAdditiveKernel`. -/
theorem witness_disturbance_and_projAdditive :
    let S₁ : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 ∈ Set.Icc (0 : ℝ) 1}
    ∃ (hS₁ne : S₁.Nonempty) (hS₁cl : IsClosed S₁) (hS₁conv : Convex ℝ S₁)
      (μ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ)
      (c : S₁ × Bool → ℝ) (r : S₁ × Bool → EuclideanSpace ℝ (Fin 1)) (hr : Measurable r),
      IsCompact S₁ ∧
      MeasureTheory.FournierGuillinExponentCond 1 3 ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal 3) μ ∧
      IsMarkovKernel (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ) ∧
      WassersteinRegular c (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ) (1 / 2) (1 / 2) (1 / 4) ∧
      AverageWassersteinRegular c (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ) (1 / 2) (1 / 4) ∧
      EquicontinuousAssump c (projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr μ) (2 / 3) := by
  intro S₁
  have hS₁ne : S₁.Nonempty := ⟨0, by simp [S₁]⟩
  have hS₁cl : IsClosed S₁ :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hS₁conv : Convex ℝ S₁ := fun x hx y hy a b ha hb hab ↦ by
    change (a • x + b • y) 0 ∈ Set.Icc (0 : ℝ) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact convex_Icc (0 : ℝ) 1 hx hy ha hb hab
  have hS₁comp : IsCompact S₁ := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨hS₁cl, isBounded_iff_forall_norm_le.mpr ⟨1, fun v hv ↦ ?_⟩⟩
    rw [euclideanSpace_fin1_norm_eq, abs_of_nonneg hv.1]; exact hv.2
  have : CompactSpace S₁ := isCompact_iff_compactSpace.mp hS₁comp
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac e₀
  have hμ_prob : IsProbabilityMeasure μ := isProb_twoPoint ennreal_half_add_half 0 e₀
  have hμ_mom : TauCeti.HasFiniteMoment (ENNReal.ofReal 3) μ := by
    have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac e₀) := Measure.smul_finite _ (by simp)
    exact ((TauCeti.hasFiniteMoment_dirac _ 0).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac _ e₀).smul_measure (by simp))
  have hFG : MeasureTheory.FournierGuillinExponentCond 1 3 := by
    rw [MeasureTheory.fournierGuillinExponentCond_iff]; norm_num
  let c : S₁ × Bool → ℝ := fun p ↦ if p.2 then p.1.1 0 / 2 else (1 - p.1.1 0) / 2
  let r : S₁ × Bool → EuclideanSpace ℝ (Fin 1) := fun p ↦
    WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ) * p.1.1 0 + if p.2 then 1 / 4 else 0)
  have h0 : Continuous (fun p : S₁ × Bool ↦ p.1.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      (continuous_subtype_val.comp continuous_fst)
  have hr_cont : Continuous r :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
      (continuous_const.mul h0).add
        ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 / 4 : ℝ) else 0)).comp
          continuous_snd))
  have hr_meas : Measurable r := hr_cont.measurable
  have hr_lip_x : ∀ u : Bool, LipschitzWith (1 / 4 : ℝ≥0) (fun x : S₁ ↦ r (x, u)) := fun u ↦ by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, euclideanSpace_fin1_norm_eq]
    simp only [r, PiLp.sub_apply, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show (1 / 4 : ℝ) * x.1 0 + (if u then (1 / 4 : ℝ) else 0) -
        ((1 / 4 : ℝ) * y.1 0 + if u then (1 / 4 : ℝ) else 0) =
        (1 / 4 : ℝ) * (x.1 0 - y.1 0) by ring,
      abs_mul, abs_of_nonneg (by norm_num), Subtype.dist_eq, dist_eq_norm,
      euclideanSpace_fin1_norm_eq, PiLp.sub_apply]
  have hc_nn : ∀ p : S₁ × Bool, 0 ≤ c p := fun p ↦ by
    simp only [c]; split_ifs <;> linarith [p.1.2.1, p.1.2.2]
  have hc_bdd : ∃ M : ℝ, ∀ p : S₁ × Bool, |c p| ≤ M := ⟨1, fun p ↦ by
    rw [abs_of_nonneg (hc_nn p)]; simp only [c]; split_ifs <;> linarith [p.1.2.1, p.1.2.2]⟩
  have hc_cont : Continuous c :=
    continuous_bool_if (h0.div_const 2) ((continuous_const.sub h0).div_const 2)
  have hc_lip_x : ∀ u : Bool, LipschitzWith (1 / 2 : ℝ≥0) (fun x : S₁ ↦ c (x, u)) := fun u ↦
    half_lip_if (fun x y ↦ by
      rw [Subtype.dist_eq, dist_eq_norm, euclideanSpace_fin1_norm_eq, PiLp.sub_apply]) u
  let T := projAdditiveKernel hS₁ne hS₁cl hS₁conv r hr_meas μ
  have hAW : AverageWassersteinRegular c T (1 / 2) (1 / 4) :=
    (averageWassersteinRegular_iff c T (1 / 2) (1 / 4)).mpr
      ⟨⟨hc_nn, hc_bdd, hc_cont,
          projAdditiveKernel_weaklyContinuous hS₁ne hS₁cl hS₁conv hr_meas hr_cont μ⟩,
        hc_lip_x,
        wassersteinEDist_projAdditiveKernel_le hS₁ne hS₁cl hS₁conv hr_meas hr_lip_x μ,
        by norm_num⟩
  exact ⟨hS₁ne, hS₁cl, hS₁conv, μ, hμ_prob, c, r, hr_meas, hS₁comp, hFG, hμ_mom,
    inferInstance, hAW.toWassersteinRegular (by norm_num) (by norm_num), hAW,
    equicontinuous_two_thirds hAW⟩

end ProjAdditiveWitness

end Papers.arxiv_2410_14116
