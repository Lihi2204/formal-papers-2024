module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v5), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs
public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost
public import PaperLib.Probability.MarkovChain.FundamentalMatrix
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging

/-!
# Average-Reward MDP Bellman Structure and Tabular TD SKM Formulation

Formalization of the MDP background, augmented edge chain, and stochastic Krasnoselskii–Mann
(SKM) reformulation of tabular average-reward temporal difference learning from Section 4
(`sec:RL`) of Blaser–Zhang (`arXiv:2409.19546v5`).

Reuses upstream MDP carriers and unichain Poisson/ergodic theorems from
`PaperLib.Probability.Control.BellmanDuality` and
`PaperLib.Probability.Decision.MarkovDecisionProcess.UnichainAverageCost`:
`ProbabilityTheory.mdpPolicyCost`, `ProbabilityTheory.mdpPolicyTransitionMatrix`,
`ProbabilityTheory.policyAverageCost`,
`ProbabilityTheory.tendsto_cesaro_pow_mulVec_policyAverageCost`,
`ProbabilityTheory.policyBias`, `ProbabilityTheory.isPolicyPoisson_policyAverageCost_policyBias`,
and `ProbabilityTheory.eq_policyBias_add_dotProduct_of_isPolicyPoisson`.

## Main declarations

* `isMDPTransitionKernel_of_isProbDist`, `isStochasticMatrix_of_isProbDist`,
  `isStochasticMatrix_mdpPolicyTransitionMatrix_of_isProbDist`,
  `isUnichain_mdpPolicyTransitionMatrix`: bridges from actionwise `IsProbDist` hypotheses to
  `ProbabilityTheory.IsMDPTransitionKernel`, `ProbabilityTheory.IsStochasticMatrix`, and
  `ProbabilityTheory.mdpPolicyTransitionMatrix`.
* `tendsto_cesaro_policyAverageCost`, `tendsto_cesaro_sum_sub_policyAverageCost`,
  `policyBias_bellman`, `bellmanFixedSet_eq`, `nonempty_bellmanFixedSet`: Cesàro
  characterizations of `ProbabilityTheory.policyAverageCost` and `ProbabilityTheory.policyBias`,
  Poisson/Bellman equation, and affine fixed-point locus `v_π + c • 1`.
* `AugEdge`, `nonempty_augEdge`, `augMatrix`, `isStochasticMatrix_augMatrix`, `augStationary`,
  `isProbDist_augStationary`, `isStationaryMeasure_augMatrix`, `augMatrix_pow_succ`,
  `isIrreducible_augMatrix`, `isPrimitive_augMatrix`, `isAperiodic_augMatrix`,
  `isUnichain_augMatrix`, `stationary_augMatrix_eq`: augmented edge chain `Y_{t+1} = (S_t, A_t,
  S_{t+1})`, stationary measure, and transfer of irreducibility and aperiodicity.
* `tdUpdateOp`, `stationaryOp_tdUpdateOp`, `fixedPoints_stationaryOp_tdUpdateOp`,
  `nonempty_fixedPoints_stationaryOp_tdUpdateOp`, `lipschitz_tdUpdateOp`,
  `lipschitzWith_tdUpdateOp`, `isNonexpansiveOn_tdUpdateOp`: average-reward TD operator `H`, its
  expected operator `h`, and its `1`-Lipschitz property under the sup norm.
* `avgTDJ`, `avgTDJ_eq_cesaro`, `avgTDV`, `avgTDErr`, `avgTDV_eq_skmIterate`, `norm_avgTDErr_eq`:
  coupled tabular average-reward TD updates and equivalence with `skmIterate`.

## Source correspondence

* `main.tex`, Section 4 (`sec:RL`):
  - Bellman equation and fixed-point set (Section 4.1): `policyBias_bellman`, `bellmanFixedSet_eq`.
  - Tabular average-reward TD update and compact SKM form (Section 4.2): `avgTDJ`, `avgTDV`,
    `tdUpdateOp`, `avgTDErr`, `avgTDV_eq_skmIterate` (where `avgTDErr` uses `J_bar - J_t` so
    `avgTDV_eq_skmIterate` holds verbatim while preserving `‖ε_{t+1}‖ = |J_bar - J_t|`; see
    `README.md`).
  - Theorem 4.2 setup (Section 4.2): `isIrreducible_augMatrix`, `isAperiodic_augMatrix`,
    `lipschitz_tdUpdateOp`, `nonempty_fixedPoints_stationaryOp_tdUpdateOp`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2409_19546

/-! ### Tabular MDP and Induced Policy Markov Chain (Bridges to Upstream Carriers) -/

section PolicyMarkovChain

/-- An action-indexed family of probability distributions `p : S → A → S → ℝ` forms a
`ProbabilityTheory.IsMDPTransitionKernel`. -/
theorem isMDPTransitionKernel_of_isProbDist {S A : Type*} [Fintype S]
    {p : S → A → S → ℝ} (hp : ∀ s a, IsProbDist (p s a)) :
    IsMDPTransitionKernel p :=
  isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ (hp s a).nonneg s', fun s ↦ (hp s a).sum_eq_one⟩

/-- A state-indexed family of action probability distributions `π : S → A → ℝ` forms a
row-stochastic policy matrix `Matrix.of π`. -/
theorem isStochasticMatrix_of_isProbDist {S A : Type*} [Fintype A]
    {π : S → A → ℝ} (hπ : ∀ s, IsProbDist (π s)) :
    IsStochasticMatrix (Matrix.of π) :=
  ⟨fun s a ↦ (hπ s).nonneg a, fun s ↦ (hπ s).sum_eq_one⟩

/-- The policy-induced transition matrix `mdpPolicyTransitionMatrix p (Matrix.of π)` is
row-stochastic whenever `π` and `p` are statewise/actionwise probability distributions. -/
theorem isStochasticMatrix_mdpPolicyTransitionMatrix_of_isProbDist {S A : Type*} [Fintype S]
    [Fintype A] {π : S → A → ℝ} {p : S → A → S → ℝ} (hπ : ∀ s, IsProbDist (π s))
    (hp : ∀ s a, IsProbDist (p s a)) :
    IsStochasticMatrix (mdpPolicyTransitionMatrix p (Matrix.of π)) :=
  isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_of_isProbDist hp) (isStochasticMatrix_of_isProbDist hπ)

/-- An irreducible policy-induced transition matrix `mdpPolicyTransitionMatrix p (Matrix.of π)`
is unichain. -/
theorem isUnichain_mdpPolicyTransitionMatrix {S A : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible) :
    (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain :=
  hIrr.isUnichain (isStochasticMatrix_mdpPolicyTransitionMatrix_of_isProbDist hπ hp)

end PolicyMarkovChain

/-! ### Average-Reward Gain, Bias, and Bellman Fixed-Point Locus -/

section GainAndBias

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Cesàro limit characterization of `ProbabilityTheory.policyAverageCost` from an initial
distribution `p₀` (Section 4.1). -/
theorem tendsto_cesaro_policyAverageCost (p : S → A → S → ℝ) (r : S → A → ℝ)
    (π : Matrix S A ℝ) (hP : (mdpPolicyTransitionMatrix p π).IsUnichain)
    {p₀ : S → ℝ} (hp₀ : IsProbDist p₀) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ t ∈ Finset.range T, p₀ ⬝ᵥ (((mdpPolicyTransitionMatrix p π) ^ t) *ᵥ mdpPolicyCost r π))
      atTop (𝓝 (policyAverageCost r hP)) := by
  have hid (T : ℕ) :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          p₀ ⬝ᵥ (((mdpPolicyTransitionMatrix p π) ^ t) *ᵥ mdpPolicyCost r π) =
        ∑ s₀ : S, p₀ s₀ * ((1 / (T : ℝ)) *
          ∑ t ∈ Finset.range T,
            (((mdpPolicyTransitionMatrix p π) ^ t) *ᵥ mdpPolicyCost r π) s₀) := by
    simp_rw [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hid]
  have hlim := tendsto_finsetSum Finset.univ fun s₀ (_ : s₀ ∈ Finset.univ) ↦
    (tendsto_const_nhds (x := p₀ s₀)).mul (tendsto_cesaro_pow_mulVec_policyAverageCost r hP s₀)
  simpa [← Finset.sum_mul, hp₀.sum_eq_one] using hlim

private lemma mdpPolicyMatrix_pow_mulVec_one {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (t : ℕ) : (P ^ t) *ᵥ (1 : S → ℝ) = 1 := by
  ext s
  simp [Matrix.mulVec, dotProduct, (hP.pow t).row_sum s]

private lemma stationaryMatrix_mulVec_mdpPolicyCost (p : S → A → S → ℝ) (r : S → A → ℝ)
    (π : Matrix S A ℝ) (hP : (mdpPolicyTransitionMatrix p π).IsUnichain) :
    hP.stationaryMatrix *ᵥ mdpPolicyCost r π = policyAverageCost r hP • (1 : S → ℝ) := by
  ext s
  simp [Matrix.mulVec, dotProduct, policyAverageCost_eq_dotProduct]

/-- Cesàro cumulative-excess characterization of `ProbabilityTheory.policyBias`
(Section 4.1). -/
theorem tendsto_cesaro_sum_sub_policyAverageCost (p : S → A → S → ℝ) (r : S → A → ℝ)
    (π : Matrix S A ℝ) (hP : (mdpPolicyTransitionMatrix p π).IsUnichain) (s : S) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range τ,
      (((mdpPolicyTransitionMatrix p π) ^ i) *ᵥ
        (mdpPolicyCost r π - policyAverageCost r hP • (1 : S → ℝ))) s)
      atTop (𝓝 (policyBias r hP s)) := by
  have hterm (i : ℕ) :
      (((mdpPolicyTransitionMatrix p π) ^ i) *ᵥ
        (mdpPolicyCost r π - policyAverageCost r hP • (1 : S → ℝ))) s =
        (((mdpPolicyTransitionMatrix p π) ^ i - hP.stationaryMatrix) *ᵥ mdpPolicyCost r π) s := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul,
      mdpPolicyMatrix_pow_mulVec_one hP.isStochasticMatrix i,
      ← stationaryMatrix_mulVec_mdpPolicyCost p r π hP, Matrix.sub_mulVec]
  simp_rw [hterm]
  have hM := hP.tendsto_cesaro_sum_pow_sub_stationaryMatrix
  have hshift : Tendsto (fun T : ℕ ↦ (1 / ((T + 1 : ℕ) : ℝ)) •
      ∑ n ∈ Finset.range (T + 1), ∑ i ∈ Finset.range n,
        ((mdpPolicyTransitionMatrix p π) ^ i - hP.stationaryMatrix))
      atTop (𝓝 hP.deviationMatrix) :=
    hM.comp (tendsto_add_atTop_nat 1)
  have hv : Tendsto (fun T : ℕ ↦
      (((1 / ((T + 1 : ℕ) : ℝ)) • ∑ n ∈ Finset.range (T + 1),
        ∑ i ∈ Finset.range n, ((mdpPolicyTransitionMatrix p π) ^ i - hP.stationaryMatrix)) *ᵥ
        mdpPolicyCost r π) s)
      atTop (𝓝 (policyBias r hP s)) := by
    simp only [Matrix.mulVec, dotProduct, policyBias_apply]
    exact tendsto_finsetSum Finset.univ fun s' _ ↦
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hshift s) s').mul
        (tendsto_const_nhds (x := mdpPolicyCost r π s')))
  have hratio : Tendsto (fun T : ℕ ↦ ((T + 1 : ℝ) / (T : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun T : ℕ ↦ (1 : ℝ) + 1 / (T : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h0
    refine h0.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hT0]
  have hprod := hratio.mul hv
  rw [one_mul] at hprod
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩)
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1 : (T + 1 : ℝ) ≠ 0 := by positivity
  have hsum_eq : ∑ n ∈ Finset.range (T + 1), ∑ i ∈ Finset.range n,
      ((mdpPolicyTransitionMatrix p π) ^ i - hP.stationaryMatrix) =
      ∑ τ ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range τ,
        ((mdpPolicyTransitionMatrix p π) ^ i - hP.stationaryMatrix) := by
    rw [Finset.sum_range_succ']
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hsum_eq, Matrix.smul_mulVec]
  simp_rw [Matrix.sum_mulVec]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  push_cast
  have hcancel : (T + 1 : ℝ) / T * (1 / (T + 1 : ℝ)) = 1 / T := by field_simp [hT0, hT1]
  rw [← mul_assoc, hcancel]

/-- Poisson / Bellman equation satisfied by `ProbabilityTheory.policyBias`
(Section 4.1). -/
theorem policyBias_bellman (p : S → A → S → ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ)
    (hP : (mdpPolicyTransitionMatrix p π).IsUnichain) :
    policyBias r hP =
      mdpPolicyCost r π - policyAverageCost r hP • (1 : S → ℝ) +
        mdpPolicyTransitionMatrix p π *ᵥ policyBias r hP := by
  have h := (isPolicyPoisson_iff_one_sub_mulVec p r π
    (policyAverageCost r hP) (policyBias r hP)).mp
    (isPolicyPoisson_policyAverageCost_policyBias r hP)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
  exact eq_add_of_sub_eq h

/-- Characterization of the Bellman fixed-point set `\fV_* = {v_π + c e | c ∈ ℝ}`
(Section 4.1). -/
theorem bellmanFixedSet_eq (p : S → A → S → ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ)
    (hP : (mdpPolicyTransitionMatrix p π).IsUnichain) :
    {v : S → ℝ | v = mdpPolicyCost r π - policyAverageCost r hP • (1 : S → ℝ) +
        mdpPolicyTransitionMatrix p π *ᵥ v} =
      {v : S → ℝ | ∃ c : ℝ, v = policyBias r hP + c • (1 : S → ℝ)} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv
    have hPoiss : IsPolicyPoisson p r π (policyAverageCost r hP) v := by
      rw [isPolicyPoisson_iff_one_sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_of_eq_add hv
    exact ⟨policyStationary hP ⬝ᵥ v,
      eq_policyBias_add_dotProduct_of_isPolicyPoisson hP hPoiss⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul,
      show mdpPolicyTransitionMatrix p π *ᵥ (1 : S → ℝ) = 1 from by
        ext s; simpa [Matrix.mulVec, dotProduct] using hP.isStochasticMatrix.row_sum s]
    have hb := policyBias_bellman p r π hP
    ext s
    have hbs := congrFun hb s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hbs ⊢
    linarith

/-- The Bellman fixed-point set `\fV_*` is nonempty (Section 4.2). -/
theorem nonempty_bellmanFixedSet (p : S → A → S → ℝ) (r : S → A → ℝ) (π : Matrix S A ℝ)
    (hP : (mdpPolicyTransitionMatrix p π).IsUnichain) :
    {v : S → ℝ | v = mdpPolicyCost r π - policyAverageCost r hP • (1 : S → ℝ) +
      mdpPolicyTransitionMatrix p π *ᵥ v}.Nonempty :=
  ⟨policyBias r hP, policyBias_bellman p r π hP⟩

end GainAndBias

/-! ### Augmented Edge Chain `(S_t, A_t, S_{t+1})` -/

section AugmentedChain

/-- Augmented state-action-next-state edge space
`Y = {(s, a, s') | π(a | s) > 0 ∧ p(s' | s, a) > 0}` (Section 4.2).
Declared as a nominal `structure` so its `Fintype` and `DecidableEq` instances never leak onto
unrelated `Subtype` goals. -/
@[ext]
structure AugEdge {S A : Type*} (π : S → A → ℝ) (p : S → A → S → ℝ) : Type _ where
  /-- Underlying state-action-next-state triple `(s, a, s')`. -/
  val : S × A × S
  /-- Positivity of the policy probability `π(a | s) > 0`. -/
  pi_pos : 0 < π val.1 val.2.1
  /-- Positivity of the transition probability `p(s' | s, a) > 0`. -/
  p_pos : 0 < p val.1 val.2.1 val.2.2

/-- `DecidableEq` instance on `AugEdge π p` when `S` and `A` have decidable equality. -/
instance instDecidableEqAugEdge {S A : Type*} [DecidableEq S] [DecidableEq A]
    (π : S → A → ℝ) (p : S → A → S → ℝ) : DecidableEq (AugEdge π p) :=
  fun x y ↦ decidable_of_iff (x.val = y.val)
    ⟨fun h ↦ AugEdge.ext h, fun h ↦ congrArg AugEdge.val h⟩

/-- `Fintype` instance on `AugEdge π p` when `S` and `A` are finite. -/
noncomputable instance instFintypeAugEdge {S A : Type*} [Fintype S] [Fintype A]
    (π : S → A → ℝ) (p : S → A → S → ℝ) : Fintype (AugEdge π p) := by
  classical
  exact Fintype.ofEquiv {y : S × A × S // 0 < π y.1 y.2.1 ∧ 0 < p y.1 y.2.1 y.2.2}
    { toFun := fun y ↦ ⟨y.1, y.2.1, y.2.2⟩
      invFun := fun y ↦ ⟨y.val, y.pi_pos, y.p_pos⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ AugEdge.ext rfl }

/-- `MeasurableSpace` instance on `AugEdge π p` induced by `AugEdge.val`. -/
instance instMeasurableSpaceAugEdge {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (π : S → A → ℝ) (p : S → A → S → ℝ) : MeasurableSpace (AugEdge π p) :=
  MeasurableSpace.comap AugEdge.val inferInstance

/-- `MeasurableSingletonClass` instance on `AugEdge π p`. -/
instance instMeasurableSingletonClassAugEdge {S A : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (π : S → A → ℝ) (p : S → A → S → ℝ) : MeasurableSingletonClass (AugEdge π p) where
  measurableSet_singleton y :=
    ⟨{y.val}, measurableSet_singleton y.val, by ext x; simp [AugEdge.ext_iff]⟩

/-- `AugEdge π p` is nonempty whenever `S` is nonempty and `π`, `p` are valid distributions. -/
theorem nonempty_augEdge {S A : Type*} [Fintype S] [Nonempty S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ} (hπ : ∀ s, IsProbDist (π s))
    (hp : ∀ s a, IsProbDist (p s a)) : Nonempty (AugEdge π p) := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨a₀, ha₀⟩ := (hπ s₀).exists_pos
  obtain ⟨s₁, hs₁⟩ := (hp s₀ a₀).exists_pos
  exact ⟨⟨(s₀, a₀, s₁), ha₀, hs₁⟩⟩

private lemma sum_augEdge_eq_sum_univ {S A : Type*} [Fintype S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ} (g : S × A × S → ℝ)
    (hg : ∀ y : S × A × S, ¬ (0 < π y.1 y.2.1 ∧ 0 < p y.1 y.2.1 y.2.2) → g y = 0) :
    ∑ y : AugEdge π p, g y.val = ∑ y : S × A × S, g y := by
  let emb : AugEdge π p ↪ S × A × S := ⟨AugEdge.val, fun _ _ h ↦ AugEdge.ext h⟩
  have hmap : ∑ y : AugEdge π p, g y.val = ∑ y ∈ Finset.univ.map emb, g y := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ hg y fun hP ↦ hy ?_
  exact Finset.mem_map.mpr ⟨⟨y, hP.1, hP.2⟩, Finset.mem_univ _, rfl⟩

private lemma sum_augEdge_eq_triple {S A : Type*} [Fintype S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ} (hπ0 : ∀ s a, 0 ≤ π s a)
    (hp0 : ∀ s a s', 0 ≤ p s a s') (g : S → A → S → ℝ)
    (hg : ∀ s a s', π s a * p s a s' = 0 → g s a s' = 0) :
    ∑ y : AugEdge π p, g y.val.1 y.val.2.1 y.val.2.2 =
      ∑ s : S, ∑ a : A, ∑ s' : S, g s a s' := by
  have hsum := sum_augEdge_eq_sum_univ (π := π) (p := p) (fun y ↦ g y.1 y.2.1 y.2.2)
    fun y hy ↦ hg y.1 y.2.1 y.2.2 <| by
      by_contra hne
      have hpos : 0 < π y.1 y.2.1 * p y.1 y.2.1 y.2.2 :=
        lt_of_le_of_ne (mul_nonneg (hπ0 y.1 y.2.1) (hp0 y.1 y.2.1 y.2.2)) (Ne.symm hne)
      rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hy ⟨h1, h2⟩
      · linarith [hπ0 y.1 y.2.1]
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Fintype.sum_prod_type _

/-- Transition matrix of the augmented Markov chain `Y_{t+1} = (S_t, A_t, S_{t+1})` on
`AugEdge π p`. -/
def augMatrix {S A : Type*} [DecidableEq S] (π : S → A → ℝ) (p : S → A → S → ℝ) :
    Matrix (AugEdge π p) (AugEdge π p) ℝ :=
  Matrix.of fun y y' ↦
    if y.val.2.2 = y'.val.1 then
      π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2
    else 0

/-- Definitional equation for `augMatrix`. -/
theorem augMatrix_def {S A : Type*} [DecidableEq S] (π : S → A → ℝ) (p : S → A → S → ℝ) :
    augMatrix π p = Matrix.of fun y y' ↦
      if y.val.2.2 = y'.val.1 then
        π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2
      else 0 := by
  rfl

/-- Entrywise evaluation of `augMatrix`. -/
@[simp, grind =]
theorem augMatrix_apply {S A : Type*} [DecidableEq S] (π : S → A → ℝ) (p : S → A → S → ℝ)
    (y y' : AugEdge π p) :
    augMatrix π p y y' =
      if y.val.2.2 = y'.val.1 then
        π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2
      else 0 := by
  rfl

/-- Entrywise nonnegativity of `augMatrix`. -/
theorem augMatrix_nonneg {S A : Type*} [DecidableEq S] (π : S → A → ℝ) (p : S → A → S → ℝ)
    (y y' : AugEdge π p) : 0 ≤ augMatrix π p y y' := by
  rw [augMatrix_apply]
  split_ifs
  · exact mul_nonneg y'.pi_pos.le y'.p_pos.le
  · exact le_rfl

/-- `augMatrix π p` is row-stochastic whenever `π` and `p` are probability distributions. -/
theorem isStochasticMatrix_augMatrix {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a)) :
    IsStochasticMatrix (augMatrix π p) := by
  refine ⟨augMatrix_nonneg π p, fun y ↦ ?_⟩
  have hrow : ∑ y' : AugEdge π p, augMatrix π p y y' =
      ∑ y' : AugEdge π p,
        if y.val.2.2 = y'.val.1 then
          π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2
        else 0 :=
    Finset.sum_congr rfl fun y' _ ↦ augMatrix_apply π p y y'
  rw [hrow]
  rw [sum_augEdge_eq_triple (fun s a ↦ (hπ s).nonneg a) (fun s a s' ↦ (hp s a).nonneg s')
    (fun s a s' ↦ if y.val.2.2 = s then π s a * p s a s' else 0)
    (fun s a s' h ↦ by split_ifs <;> simp [h])]
  have hite (s : S) : (∑ a : A, ∑ s' : S, if y.val.2.2 = s then π s a * p s a s' else 0) =
      if s = y.val.2.2 then ∑ a : A, ∑ s' : S, π s a * p s a s' else 0 := by
    by_cases h : s = y.val.2.2 <;> simp [h, eq_comm]
  simp_rw [hite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc ∑ a : A, ∑ s' : S, π y.val.2.2 a * p y.val.2.2 a s'
      = ∑ a : A, π y.val.2.2 a * ∑ s' : S, p y.val.2.2 a s' :=
        Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ a : A, π y.val.2.2 a :=
        Finset.sum_congr rfl fun a _ ↦ by rw [(hp y.val.2.2 a).sum_eq_one, mul_one]
    _ = 1 := (hπ y.val.2.2).sum_eq_one

/-- Candidate stationary distribution on `AugEdge π p` induced by `d_S : S → ℝ`:
`d_aug(s, a, s') = d_S(s) * π(a | s) * p(s' | s, a)`. -/
def augStationary {S A : Type*} (d_S : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ)
    (y : AugEdge π p) : ℝ :=
  d_S y.val.1 * π y.val.1 y.val.2.1 * p y.val.1 y.val.2.1 y.val.2.2

/-- Definitional equation for `augStationary`. -/
theorem augStationary_def {S A : Type*} (d_S : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) :
    augStationary d_S π p =
      fun y ↦ d_S y.val.1 * π y.val.1 y.val.2.1 * p y.val.1 y.val.2.1 y.val.2.2 := by
  rfl

/-- Pointwise evaluation of `augStationary`. -/
@[simp, grind =]
theorem augStationary_apply {S A : Type*} (d_S : S → ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ)
    (y : AugEdge π p) :
    augStationary d_S π p y =
      d_S y.val.1 * π y.val.1 y.val.2.1 * p y.val.1 y.val.2.1 y.val.2.2 := by
  rfl

/-- `augStationary d_S π p` is a probability distribution on `AugEdge π p` whenever `d_S`, `π`,
and `p` are probability distributions. -/
theorem isProbDist_augStationary {S A : Type*} [Fintype S] [Fintype A]
    {d_S : S → ℝ} {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hd : IsProbDist d_S) (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a)) :
    IsProbDist (augStationary d_S π p) := by
  refine ⟨fun y ↦ mul_nonneg (mul_nonneg (hd.nonneg y.val.1) y.pi_pos.le) y.p_pos.le, ?_⟩
  simp only [augStationary_apply]
  rw [sum_augEdge_eq_triple (fun s a ↦ (hπ s).nonneg a) (fun s a s' ↦ (hp s a).nonneg s')
    (fun s a s' ↦ d_S s * π s a * p s a s')
    (fun s a s' h ↦ by rw [mul_assoc, h, mul_zero])]
  calc ∑ s : S, ∑ a : A, ∑ s' : S, d_S s * π s a * p s a s'
      = ∑ s : S, ∑ a : A, d_S s * π s a * ∑ s' : S, p s a s' :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦
          (Finset.mul_sum ..).symm
    _ = ∑ s : S, ∑ a : A, d_S s * π s a :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ by
          rw [(hp s a).sum_eq_one, mul_one]
    _ = ∑ s : S, d_S s * ∑ a : A, π s a :=
        Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ s : S, d_S s := Finset.sum_congr rfl fun s _ ↦ by rw [(hπ s).sum_eq_one, mul_one]
    _ = 1 := hd.sum_eq_one

/-- If `d_S` is stationary for `mdpPolicyTransitionMatrix p (Matrix.of π)`, then
`augStationary d_S π p` is stationary for `augMatrix π p`. -/
theorem isStationaryMeasure_augMatrix {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {d_S : S → ℝ} {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hd : IsStationaryMeasure (mdpPolicyTransitionMatrix p (Matrix.of π)) d_S) :
    IsStationaryMeasure (augMatrix π p) (augStationary d_S π p) := by
  rw [isStationaryMeasure_iff]
  ext y'
  simp only [Matrix.vecMul, dotProduct, augStationary_apply, augMatrix_apply]
  rw [sum_augEdge_eq_triple (fun s a ↦ (hπ s).nonneg a) (fun s a s' ↦ (hp s a).nonneg s')
    (fun s a s' ↦
      d_S s * π s a * p s a s' *
        if s' = y'.val.1 then π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2 else 0)
    (fun s a s' h ↦ by
      rw [show d_S s * π s a * p s a s' = d_S s * (π s a * p s a s') by ring, h, mul_zero,
        zero_mul])]
  have hinner (s : S) (a : A) :
      ∑ s' : S, d_S s * π s a * p s a s' *
          (if s' = y'.val.1 then π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2 else 0) =
        d_S s * (π s a * p s a y'.val.1) *
          (π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2) := by
    have hite (s' : S) :
        d_S s * π s a * p s a s' *
            (if s' = y'.val.1 then
              π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2
            else 0) =
          if s' = y'.val.1 then
            d_S s * π s a * p s a y'.val.1 *
              (π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2)
          else 0 := by
      split_ifs with h
      · subst h; rfl
      · ring
    simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hinner, ← Finset.sum_mul]
  have hrow (s : S) : ∑ a : A, d_S s * (π s a * p s a y'.val.1) =
      d_S s * ∑ a : A, p s a y'.val.1 * Matrix.of π s a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.of_apply]
    ring
  simp_rw [hrow]
  have hstat := congrFun hd y'.val.1
  simp only [Matrix.vecMul, dotProduct, mdpPolicyTransitionMatrix_apply] at hstat
  rw [hstat, mul_assoc]

/-- Exact `(m + 1)`-step transition entry formula for `augMatrix π p`:
`((augMatrix π p) ^ (m + 1)) y y' = ((mdpPolicyTransitionMatrix p (Matrix.of π)) ^ m) y.val.2.2
y'.val.1 * π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2`. -/
theorem augMatrix_pow_succ {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ} [DecidableEq (AugEdge π p)]
    (hπ0 : ∀ s a, 0 ≤ π s a) (hp0 : ∀ s a s', 0 ≤ p s a s') (m : ℕ) (y y' : AugEdge π p) :
    ((augMatrix π p) ^ (m + 1)) y y' =
      ((mdpPolicyTransitionMatrix p (Matrix.of π)) ^ m) y.val.2.2 y'.val.1 *
        (π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2) := by
  induction m generalizing y' with
  | zero =>
    rw [Nat.zero_add, pow_one, pow_zero, augMatrix_apply, Matrix.one_apply]
    split_ifs <;> ring
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, augMatrix_apply]
    rw [sum_augEdge_eq_triple hπ0 hp0
      (fun s a s' ↦
        (((mdpPolicyTransitionMatrix p (Matrix.of π) ^ m) y.val.2.2 s) * (π s a * p s a s')) *
          if s' = y'.val.1 then π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2 else 0)
      (fun s a s' h ↦ by rw [h, mul_zero, zero_mul])]
    have hinner (s : S) (a : A) :
        ∑ s' : S, (((mdpPolicyTransitionMatrix p (Matrix.of π) ^ m) y.val.2.2 s) *
              (π s a * p s a s')) *
            (if s' = y'.val.1 then
              π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2
            else 0) =
          ((mdpPolicyTransitionMatrix p (Matrix.of π) ^ m) y.val.2.2 s) *
            (p s a y'.val.1 * Matrix.of π s a) *
            (π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2) := by
      have hite (s' : S) :
          (((mdpPolicyTransitionMatrix p (Matrix.of π) ^ m) y.val.2.2 s) *
              (π s a * p s a s')) *
              (if s' = y'.val.1 then
                π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2
              else 0) =
            if s' = y'.val.1 then
              (((mdpPolicyTransitionMatrix p (Matrix.of π) ^ m) y.val.2.2 s) *
                (p s a y'.val.1 * Matrix.of π s a)) *
                (π y'.val.1 y'.val.2.1 * p y'.val.1 y'.val.2.1 y'.val.2.2)
            else 0 := by
        split_ifs with h
        · subst h; simp only [Matrix.of_apply]; ring
        · ring
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1

/-- Irreducibility of `mdpPolicyTransitionMatrix p (Matrix.of π)` transfers to `augMatrix π p`
(Section 4.2). -/
theorem isIrreducible_augMatrix {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible) :
    (augMatrix π p).IsIrreducible := by
  classical
  rw [Matrix.isIrreducible_iff_exists_pow_pos (augMatrix_nonneg π p)]
  intro y y'
  obtain ⟨m, -, hm⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr y.val.2.2 y'.val.1
  refine ⟨m + 1, Nat.succ_pos m, ?_⟩
  rw [augMatrix_pow_succ (fun s a ↦ (hπ s).nonneg a) (fun s a s' ↦ (hp s a).nonneg s')]
  exact mul_pos hm (mul_pos y'.pi_pos y'.p_pos)

/-- Primitivity of `mdpPolicyTransitionMatrix p (Matrix.of π)` transfers to `augMatrix π p`. -/
theorem isPrimitive_augMatrix {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    (hAp : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsAperiodic) :
    (augMatrix π p).IsPrimitive := by
  have hPrim : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsPrimitive :=
    (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr ⟨hIrr, hAp⟩
  obtain ⟨k, _, hk⟩ := hPrim.exists_pos_pow
  refine ⟨augMatrix_nonneg π p, k + 1, Nat.succ_pos k, fun y y' ↦ ?_⟩
  rw [augMatrix_pow_succ (fun s a ↦ (hπ s).nonneg a) (fun s a s' ↦ (hp s a).nonneg s')]
  exact mul_pos (hk y.val.2.2 y'.val.1) (mul_pos y'.pi_pos y'.p_pos)

/-- Aperiodicity transfers from `mdpPolicyTransitionMatrix p (Matrix.of π)` to `augMatrix π p`
(Section 4.2). -/
theorem isAperiodic_augMatrix {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible)
    (hAp : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsAperiodic) :
    (augMatrix π p).IsAperiodic :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
    (isPrimitive_augMatrix hπ hp hIrr hAp)).2

/-- When `S` is nonempty and `mdpPolicyTransitionMatrix p (Matrix.of π)` is irreducible,
`augMatrix π p` is unichain. -/
theorem isUnichain_augMatrix {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    [DecidableEq A] {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible) :
    (augMatrix π p).IsUnichain := by
  have : Nonempty (AugEdge π p) := nonempty_augEdge hπ hp
  exact (isIrreducible_augMatrix hπ hp hIrr).isUnichain (isStochasticMatrix_augMatrix hπ hp)

/-- The unique stationary distribution of `augMatrix π p` equals
`augStationary (policyStationary hP) π p`. -/
theorem stationary_augMatrix_eq {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain)
    (hAug : (augMatrix π p).IsUnichain) :
    hAug.stationary = augStationary (policyStationary hP) π p := by
  symm
  rw [policyStationary_def]
  exact hAug.eq_stationary (isProbDist_augStationary hP.isProbDist_stationary hπ hp)
    (isStationaryMeasure_augMatrix hπ hp hP.isStationaryMeasure_stationary)

end AugmentedChain

/-! ### Average-Reward TD Operator and `1`-Lipschitz Property -/

section TDOperator

/-- Average-reward TD update operator `H(v, (s₀, a₀, s₁))[s] =
𝟙{s = s₀} (r(s₀, a₀) - J_bar + v(s₁) - v(s₀)) + v(s)` (Section 4.2). -/
def tdUpdateOp {S A : Type*} [DecidableEq S] (r : S → A → ℝ) (J_bar : ℝ)
    (π : S → A → ℝ) (p : S → A → S → ℝ) (v : S → ℝ) (y : AugEdge π p) (s : S) : ℝ :=
  (if s = y.val.1 then r y.val.1 y.val.2.1 - J_bar + v y.val.2.2 - v y.val.1 else 0) + v s

/-- Definitional equation for `tdUpdateOp`. -/
theorem tdUpdateOp_def {S A : Type*} [DecidableEq S] (r : S → A → ℝ) (J_bar : ℝ)
    (π : S → A → ℝ) (p : S → A → S → ℝ) :
    tdUpdateOp r J_bar π p = fun v y s ↦
      (if s = y.val.1 then r y.val.1 y.val.2.1 - J_bar + v y.val.2.2 - v y.val.1 else 0) + v s := by
  rfl

/-- Pointwise evaluation of `tdUpdateOp`. -/
@[simp, grind =]
theorem tdUpdateOp_apply {S A : Type*} [DecidableEq S] (r : S → A → ℝ) (J_bar : ℝ)
    (π : S → A → ℝ) (p : S → A → S → ℝ) (v : S → ℝ) (y : AugEdge π p) (s : S) :
    tdUpdateOp r J_bar π p v y s =
      (if s = y.val.1 then r y.val.1 y.val.2.1 - J_bar + v y.val.2.2 - v y.val.1 else 0) + v s := by
  rfl

/-- Evaluation of `tdUpdateOp` at the active state `s = y.val.1`. -/
theorem tdUpdateOp_apply_self {S A : Type*} [DecidableEq S] (r : S → A → ℝ) (J_bar : ℝ)
    (π : S → A → ℝ) (p : S → A → S → ℝ) (v : S → ℝ) (y : AugEdge π p) :
    tdUpdateOp r J_bar π p v y y.val.1 = r y.val.1 y.val.2.1 - J_bar + v y.val.2.2 := by
  simp [tdUpdateOp_apply]

/-- Evaluation of `tdUpdateOp` at an inactive state `s ≠ y.val.1`. -/
theorem tdUpdateOp_apply_ne {S A : Type*} [DecidableEq S] (r : S → A → ℝ) (J_bar : ℝ)
    (π : S → A → ℝ) (p : S → A → S → ℝ) (v : S → ℝ) (y : AugEdge π p) {s : S}
    (hs : s ≠ y.val.1) : tdUpdateOp r J_bar π p v y s = v s := by
  simp [tdUpdateOp_apply, hs]

/-- Stationary expected TD operator `h(v) = stationaryOp (tdUpdateOp r J_bar π p) (augStationary
d_S π p) v` evaluates entrywise to
`v(s) + d_S(s) * (mdpPolicyCost r (Matrix.of π) s - J_bar +
  (mdpPolicyTransitionMatrix p (Matrix.of π) *ᵥ v) s - v(s))`. -/
theorem stationaryOp_tdUpdateOp {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    (r : S → A → ℝ) (J_bar : ℝ) {d_S : S → ℝ} {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hd : IsProbDist d_S) (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (v : S → ℝ) (s : S) :
    stationaryOp (tdUpdateOp r J_bar π p) (augStationary d_S π p) v s =
      v s + d_S s * (mdpPolicyCost r (Matrix.of π) s - J_bar +
        (mdpPolicyTransitionMatrix p (Matrix.of π) *ᵥ v) s - v s) := by
  rw [stationaryOp_apply, Finset.sum_apply]
  have hsum_eq : ∑ y : AugEdge π p, (augStationary d_S π p y • tdUpdateOp r J_bar π p v y) s =
      ∑ y : AugEdge π p,
        augStationary d_S π p y *
          (if s = y.val.1 then r y.val.1 y.val.2.1 - J_bar + v y.val.2.2 - v y.val.1 else 0) +
        ∑ y : AugEdge π p, augStationary d_S π p y * v s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, tdUpdateOp_apply, mul_add]
  rw [hsum_eq]
  have hvs : ∑ y : AugEdge π p, augStationary d_S π p y * v s = v s := by
    rw [← Finset.sum_mul, (isProbDist_augStationary hd hπ hp).sum_eq_one, one_mul]
  rw [hvs, add_comm]
  congr 1
  simp only [augStationary_apply]
  rw [sum_augEdge_eq_triple (fun s₀ a₀ ↦ (hπ s₀).nonneg a₀) (fun s₀ a₀ s₁ ↦ (hp s₀ a₀).nonneg s₁)
    (fun s₀ a₀ s₁ ↦
      d_S s₀ * π s₀ a₀ * p s₀ a₀ s₁ *
        if s = s₀ then r s₀ a₀ - J_bar + v s₁ - v s₀ else 0)
    (fun s₀ a₀ s₁ h ↦ by
      rw [show d_S s₀ * π s₀ a₀ * p s₀ a₀ s₁ = d_S s₀ * (π s₀ a₀ * p s₀ a₀ s₁) by ring, h,
        mul_zero, zero_mul])]
  have hite (s₀ : S) :
      (∑ a₀ : A, ∑ s₁ : S, d_S s₀ * π s₀ a₀ * p s₀ a₀ s₁ *
          if s = s₀ then r s₀ a₀ - J_bar + v s₁ - v s₀ else 0) =
        if s₀ = s then
          ∑ a₀ : A, ∑ s₁ : S, d_S s₀ * π s₀ a₀ * p s₀ a₀ s₁ * (r s₀ a₀ - J_bar + v s₁ - v s₀)
        else 0 := by
    by_cases h : s₀ = s
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hite]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfact (a₀ : A) (s₁ : S) :
      d_S s * π s a₀ * p s a₀ s₁ * (r s a₀ - J_bar + v s₁ - v s) =
        d_S s * (π s a₀ * p s a₀ s₁ * (r s a₀ - J_bar - v s) + π s a₀ * p s a₀ s₁ * v s₁) := by
    ring
  simp_rw [hfact, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_add_distrib]
  have h1 : ∑ a₀ : A, ∑ s₁ : S, π s a₀ * p s a₀ s₁ * (r s a₀ - J_bar - v s) =
      mdpPolicyCost r (Matrix.of π) s - J_bar - v s := by
    have hinner (a₀ : A) :
        ∑ s₁ : S, π s a₀ * p s a₀ s₁ * (r s a₀ - J_bar - v s) =
          π s a₀ * (r s a₀ - J_bar - v s) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (hp s a₀).sum_eq_one, one_mul]
    simp_rw [hinner, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ s).sum_eq_one,
      one_mul, mdpPolicyCost_apply, Matrix.of_apply]
    rw [Finset.sum_congr rfl fun a₀ _ ↦ mul_comm (π s a₀) (r s a₀)]
  have h2 : ∑ a₀ : A, ∑ s₁ : S, π s a₀ * p s a₀ s₁ * v s₁ =
      (mdpPolicyTransitionMatrix p (Matrix.of π) *ᵥ v) s := by
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_apply, Matrix.of_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun a₀ _ ↦ by ring
  rw [h1, h2]
  ring

/-- Fixed points of `stationaryOp (tdUpdateOp r (policyAverageCost r hP) π p) hAug.stationary`
equal the Bellman fixed-point set `{v_π + c e | c ∈ ℝ}` when
`mdpPolicyTransitionMatrix p (Matrix.of π)` is irreducible. -/
theorem fixedPoints_stationaryOp_tdUpdateOp {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ} {p : S → A → S → ℝ}
    (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible) :
    let hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain :=
      isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    let hAug : (augMatrix π p).IsUnichain := isUnichain_augMatrix hπ hp hIrr
    Function.fixedPoints
        (stationaryOp (tdUpdateOp r (policyAverageCost r hP) π p) hAug.stationary) =
      {v : S → ℝ | ∃ c : ℝ, v = policyBias r hP + c • (1 : S → ℝ)} := by
  intro hP hAug
  rw [stationary_augMatrix_eq hπ hp hP hAug, ← bellmanFixedSet_eq p r (Matrix.of π) hP]
  ext v
  simp only [Function.mem_fixedPoints_iff, Set.mem_ofPred_eq]
  have hd_pos : ∀ s : S, 0 < policyStationary hP s := fun s ↦ by
    rw [policyStationary_pos_iff_mem_uniqueClosedClass, hIrr.uniqueClosedClass_eq_univ hP]
    exact Set.mem_univ s
  constructor
  · intro hv
    ext s
    have hvs := congrFun hv s
    rw [stationaryOp_tdUpdateOp r (policyAverageCost r hP)
      (isProbDist_policyStationary hP) hπ hp v s] at hvs
    have hmul : policyStationary hP s *
        (mdpPolicyCost r (Matrix.of π) s - policyAverageCost r hP +
          (mdpPolicyTransitionMatrix p (Matrix.of π) *ᵥ v) s - v s) = 0 := by
      linarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left (hd_pos s).ne'
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  · intro hv
    ext s
    rw [stationaryOp_tdUpdateOp r (policyAverageCost r hP)
      (isProbDist_policyStationary hP) hπ hp v s]
    have hvs := congrFun hv s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      at hvs
    have hzero : mdpPolicyCost r (Matrix.of π) s - policyAverageCost r hP +
        (mdpPolicyTransitionMatrix p (Matrix.of π) *ᵥ v) s - v s = 0 := by linarith
    rw [hzero, mul_zero, add_zero]

/-- Nonemptiness of the fixed-point set of the stationary TD operator (Section 4.2). -/
theorem nonempty_fixedPoints_stationaryOp_tdUpdateOp {S A : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [DecidableEq A] (r : S → A → ℝ) {π : S → A → ℝ}
    {p : S → A → S → ℝ} (hπ : ∀ s, IsProbDist (π s)) (hp : ∀ s a, IsProbDist (p s a))
    (hIrr : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsIrreducible) :
    let hP : (mdpPolicyTransitionMatrix p (Matrix.of π)).IsUnichain :=
      isUnichain_mdpPolicyTransitionMatrix hπ hp hIrr
    let hAug : (augMatrix π p).IsUnichain := isUnichain_augMatrix hπ hp hIrr
    (Function.fixedPoints
      (stationaryOp (tdUpdateOp r (policyAverageCost r hP) π p) hAug.stationary)).Nonempty := by
  intro hP hAug
  rw [fixedPoints_stationaryOp_tdUpdateOp r hπ hp hIrr]
  exact ⟨policyBias r hP, 0, by simp⟩

/-- `tdUpdateOp` is `1`-Lipschitz in `v` under the sup norm (Section 4.2). -/
theorem lipschitz_tdUpdateOp {S A : Type*} [Fintype S] [DecidableEq S] (r : S → A → ℝ)
    (J_bar : ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) (v v' : S → ℝ) (y : AugEdge π p) :
    ‖tdUpdateOp r J_bar π p v y - tdUpdateOp r J_bar π p v' y‖ ≤ ‖v - v'‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (v - v'))).mpr fun s ↦ ?_
  rw [Pi.sub_apply]
  by_cases hs : s = y.val.1
  · subst hs
    rw [tdUpdateOp_apply_self, tdUpdateOp_apply_self,
      show r y.val.1 y.val.2.1 - J_bar + v y.val.2.2 -
          (r y.val.1 y.val.2.1 - J_bar + v' y.val.2.2) =
        (v - v') y.val.2.2 by simp]
    exact norm_le_pi_norm (v - v') y.val.2.2
  · rw [tdUpdateOp_apply_ne r J_bar π p v y hs, tdUpdateOp_apply_ne r J_bar π p v' y hs]
    exact norm_le_pi_norm (v - v') s

/-- `LipschitzWith 1` form of `lipschitz_tdUpdateOp` for `tdUpdateOp`. -/
theorem lipschitzWith_tdUpdateOp {S A : Type*} [Fintype S] [DecidableEq S] (r : S → A → ℝ)
    (J_bar : ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) (y : AugEdge π p) :
    LipschitzWith 1 (fun v ↦ tdUpdateOp r J_bar π p v y) :=
  LipschitzWith.of_dist_le_mul fun v v' ↦ by
    simpa [dist_eq_norm] using lipschitz_tdUpdateOp r J_bar π p v v' y

/-- `IsNonexpansiveOn Set.univ` form of `lipschitz_tdUpdateOp` for `tdUpdateOp`. -/
theorem isNonexpansiveOn_tdUpdateOp {S A : Type*} [Fintype S] [DecidableEq S] (r : S → A → ℝ)
    (J_bar : ℝ) (π : S → A → ℝ) (p : S → A → S → ℝ) (y : AugEdge π p) :
    IsNonexpansiveOn Set.univ (fun v ↦ tdUpdateOp r J_bar π p v y) :=
  fun _ _ _ _ ↦ lipschitz_tdUpdateOp r J_bar π p _ _ y

end TDOperator

/-! ### Coupled Average-Reward TD Recurrence and SKM Identification -/

section AverageRewardTDDefs

variable {S A Ω : Type*}

/-- Average-reward gain estimator sequence (Section 4.2):
`J_{t+1} = J_t + β_{t+1} * (r(S_t, A_t) - J_t)`. -/
def avgTDJ (r : S → A → ℝ) (β : ℕ → ℝ) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A)
    (J₀ : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => J₀
  | t + 1 => fun ω ↦
      avgTDJ r β S_seq A_seq J₀ t ω +
        β (t + 1) * (r (S_seq t ω) (A_seq t ω) - avgTDJ r β S_seq A_seq J₀ t ω)

/-- Definitional equation for `avgTDJ`. -/
theorem avgTDJ_def (r : S → A → ℝ) (β : ℕ → ℝ) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A)
    (J₀ : Ω → ℝ) (t : ℕ) :
    avgTDJ r β S_seq A_seq J₀ t =
      match t with
      | 0 => J₀
      | k + 1 => fun ω ↦
          avgTDJ r β S_seq A_seq J₀ k ω +
            β (k + 1) * (r (S_seq k ω) (A_seq k ω) - avgTDJ r β S_seq A_seq J₀ k ω) := by
  cases t <;> rfl

/-- Initial value of `avgTDJ`. -/
@[simp, grind =]
theorem avgTDJ_zero (r : S → A → ℝ) (β : ℕ → ℝ) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A)
    (J₀ : Ω → ℝ) : avgTDJ r β S_seq A_seq J₀ 0 = J₀ := by
  rfl

/-- Successor recurrence for `avgTDJ`. -/
@[simp, grind =]
theorem avgTDJ_succ (r : S → A → ℝ) (β : ℕ → ℝ) (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A)
    (J₀ : Ω → ℝ) (t : ℕ) (ω : Ω) :
    avgTDJ r β S_seq A_seq J₀ (t + 1) ω =
      avgTDJ r β S_seq A_seq J₀ t ω +
        β (t + 1) * (r (S_seq t ω) (A_seq t ω) - avgTDJ r β S_seq A_seq J₀ t ω) := by
  rfl

/-- When `β_t = 1 / t` for `t ≥ 1`, `avgTDJ` equals the empirical Cesàro average of observed
rewards for every `t ≥ 1` (Section 4.2). -/
theorem avgTDJ_eq_cesaro (r : S → A → ℝ) {β : ℕ → ℝ} (hβ : ∀ n ≥ 1, β n = 1 / (n : ℝ))
    (S_seq : ℕ → Ω → S) (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (n : ℕ) (ω : Ω) :
    avgTDJ r β S_seq A_seq J₀ (n + 1) ω =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), r (S_seq k ω) (A_seq k ω) := by
  induction n with
  | zero =>
    simp [avgTDJ_succ, hβ 1 le_rfl]
  | succ n ih =>
    have hsum : ∑ k ∈ Finset.range (n + 2), r (S_seq k ω) (A_seq k ω) =
        ∑ k ∈ Finset.range (n + 1), r (S_seq k ω) (A_seq k ω) +
          r (S_seq (n + 1) ω) (A_seq (n + 1) ω) :=
      Finset.sum_range_succ _ _
    rw [avgTDJ_succ, ih, hβ (n + 2) (by omega), hsum]
    set S_sum := ∑ k ∈ Finset.range (n + 1), r (S_seq k ω) (A_seq k ω)
    set r_next := r (S_seq (n + 1) ω) (A_seq (n + 1) ω)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    field_simp [hn1]
    ring

/-- Tabular average-reward TD value iterates (Section 4.2):
`v_{t+1}(s) = v_t(s) + 𝟙{s = S_t} α_{t+1} (r(S_t, A_t) - J_t + v_t(S_{t+1}) - v_t(S_t))`. -/
def avgTDV [DecidableEq S] (r : S → A → ℝ) (α β : ℕ → ℝ) (S_seq : ℕ → Ω → S)
    (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (v₀ : Ω → S → ℝ) : ℕ → Ω → S → ℝ
  | 0 => v₀
  | t + 1 => fun ω s ↦
      avgTDV r α β S_seq A_seq J₀ v₀ t ω s +
        if s = S_seq t ω then
          α (t + 1) * (r (S_seq t ω) (A_seq t ω) - avgTDJ r β S_seq A_seq J₀ t ω +
            avgTDV r α β S_seq A_seq J₀ v₀ t ω (S_seq (t + 1) ω) -
            avgTDV r α β S_seq A_seq J₀ v₀ t ω (S_seq t ω))
        else 0

/-- Definitional equation for `avgTDV`. -/
theorem avgTDV_def [DecidableEq S] (r : S → A → ℝ) (α β : ℕ → ℝ) (S_seq : ℕ → Ω → S)
    (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (v₀ : Ω → S → ℝ) (t : ℕ) :
    avgTDV r α β S_seq A_seq J₀ v₀ t =
      match t with
      | 0 => v₀
      | k + 1 => fun ω s ↦
          avgTDV r α β S_seq A_seq J₀ v₀ k ω s +
            if s = S_seq k ω then
              α (k + 1) * (r (S_seq k ω) (A_seq k ω) - avgTDJ r β S_seq A_seq J₀ k ω +
                avgTDV r α β S_seq A_seq J₀ v₀ k ω (S_seq (k + 1) ω) -
                avgTDV r α β S_seq A_seq J₀ v₀ k ω (S_seq k ω))
            else 0 := by
  cases t <;> rfl

/-- Initial value of `avgTDV`. -/
@[simp, grind =]
theorem avgTDV_zero [DecidableEq S] (r : S → A → ℝ) (α β : ℕ → ℝ) (S_seq : ℕ → Ω → S)
    (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (v₀ : Ω → S → ℝ) :
    avgTDV r α β S_seq A_seq J₀ v₀ 0 = v₀ := by
  rfl

/-- Successor recurrence for `avgTDV`. -/
@[simp, grind =]
theorem avgTDV_succ [DecidableEq S] (r : S → A → ℝ) (α β : ℕ → ℝ) (S_seq : ℕ → Ω → S)
    (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (v₀ : Ω → S → ℝ) (t : ℕ) (ω : Ω) (s : S) :
    avgTDV r α β S_seq A_seq J₀ v₀ (t + 1) ω s =
      avgTDV r α β S_seq A_seq J₀ v₀ t ω s +
        if s = S_seq t ω then
          α (t + 1) * (r (S_seq t ω) (A_seq t ω) - avgTDJ r β S_seq A_seq J₀ t ω +
            avgTDV r α β S_seq A_seq J₀ v₀ t ω (S_seq (t + 1) ω) -
            avgTDV r α β S_seq A_seq J₀ v₀ t ω (S_seq t ω))
        else 0 := by
  rfl

/-- Gain estimation error vector `ε_{t+1}(s) = 𝟙{s = S_t}(\bar{J}_π - J_t)` (`ε_0 = 0`),
matching the compact SKM form (Section 4.2) with `tdUpdateOp`. -/
def avgTDErr [DecidableEq S] (J_bar : ℝ) (S_seq : ℕ → Ω → S) (J_seq : ℕ → Ω → ℝ) :
    ℕ → Ω → S → ℝ
  | 0 => 0
  | t + 1 => fun ω s ↦ if s = S_seq t ω then J_bar - J_seq t ω else 0

/-- Definitional equation for `avgTDErr`. -/
theorem avgTDErr_def [DecidableEq S] (J_bar : ℝ) (S_seq : ℕ → Ω → S) (J_seq : ℕ → Ω → ℝ)
    (t : ℕ) :
    avgTDErr J_bar S_seq J_seq t =
      match t with
      | 0 => 0
      | k + 1 => fun ω s ↦ if s = S_seq k ω then J_bar - J_seq k ω else 0 := by
  cases t <;> rfl

/-- `avgTDErr` vanishes at index `0`. -/
@[simp, grind =]
theorem avgTDErr_zero [DecidableEq S] (J_bar : ℝ) (S_seq : ℕ → Ω → S) (J_seq : ℕ → Ω → ℝ)
    (ω : Ω) : avgTDErr J_bar S_seq J_seq 0 ω = 0 := by
  rfl

/-- Evaluation of `avgTDErr` at index `t + 1`. -/
@[simp, grind =]
theorem avgTDErr_succ [DecidableEq S] (J_bar : ℝ) (S_seq : ℕ → Ω → S) (J_seq : ℕ → Ω → ℝ)
    (t : ℕ) (ω : Ω) (s : S) :
    avgTDErr J_bar S_seq J_seq (t + 1) ω s = if s = S_seq t ω then J_bar - J_seq t ω else 0 := by
  rfl

/-- Sample-path identification of `avgTDV` with `skmIterate` (Section 4.2). -/
theorem avgTDV_eq_skmIterate [DecidableEq S] (r : S → A → ℝ) (J_bar : ℝ)
    (π : S → A → ℝ) (p : S → A → S → ℝ) (α β : ℕ → ℝ) (S_seq : ℕ → Ω → S)
    (A_seq : ℕ → Ω → A) (J₀ : Ω → ℝ) (v₀ : Ω → S → ℝ) (Y_seq : ℕ → Ω → AugEdge π p) (ω : Ω)
    (hY : ∀ t, (Y_seq (t + 1) ω).val = (S_seq t ω, A_seq t ω, S_seq (t + 1) ω)) :
    ∀ t, avgTDV r α β S_seq A_seq J₀ v₀ t ω =
      skmIterate (tdUpdateOp r J_bar π p) α Y_seq
        (avgTDErr J_bar S_seq (avgTDJ r β S_seq A_seq J₀)) v₀ t ω := by
  intro t
  induction t with
  | zero => simp [avgTDV_zero, skmIterate_zero]
  | succ t ih =>
    ext s
    rw [skmIterate_succ]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, tdUpdateOp_apply,
      avgTDErr_succ, avgTDV_succ, ih]
    have h1 : (Y_seq (t + 1) ω).val.1 = S_seq t ω := by rw [hY t]
    have h2 : (Y_seq (t + 1) ω).val.2.1 = A_seq t ω := by rw [hY t]
    have h3 : (Y_seq (t + 1) ω).val.2.2 = S_seq (t + 1) ω := by rw [hY t]
    rw [h1, h2, h3]
    split_ifs <;> ring

/-- Sup-norm of the gain estimation error `avgTDErr` (Section 4.2). -/
theorem norm_avgTDErr_eq [Fintype S] [DecidableEq S] (J_bar : ℝ)
    (S_seq : ℕ → Ω → S) (J_seq : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ‖avgTDErr J_bar S_seq J_seq (t + 1) ω‖ = |J_bar - J_seq t ω| := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun s ↦ ?_
    rw [avgTDErr_succ]
    split_ifs
    · exact le_rfl
    · simp [abs_nonneg]
  · calc |J_bar - J_seq t ω|
        = ‖avgTDErr J_bar S_seq J_seq (t + 1) ω (S_seq t ω)‖ := by simp [avgTDErr_succ]
      _ ≤ ‖avgTDErr J_bar S_seq J_seq (t + 1) ω‖ :=
        norm_le_pi_norm (avgTDErr J_bar S_seq J_seq (t + 1) ω) (S_seq t ω)

end AverageRewardTDDefs

end Papers.arxiv_2409_19546
