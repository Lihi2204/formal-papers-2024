module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Papers.arxiv_2410_03651.BanditConcentration

/-!
# Uniform-Tie-Breaking Argmax Policies and Observable Empirical Statistics

This module provides shared causal policy infrastructure used by both Algorithm 2
(trust-blind UCB, `proof-lb.tex:7–30`) and Algorithm 1 (trust-aware UCB,
`MAB-ub.tex:11–54`) in Changxiao Cai and Jiacheng Zhang, *"Minimax-optimal trust-aware
multi-armed bandits"* (`arXiv:2410.03651v1`):

1. **Finite argmax sets and uniform-tie-breaking distributions (`MAB-ub.tex:36`,
   `proof-lb.tex:14`)**:
   - `Papers.arxiv_2410_03651.argmaxSet`: the nonempty subset of candidate arms maximizing a
     real-valued index function on a nonempty `Finset`.
   - `Papers.arxiv_2410_03651.uniformArgmaxPMF`: uniform distribution `PMF.uniformOfFinset` over
     `argmaxSet`, modeling *"$\arg\max$ with ties broken uniformly at random"*.
2. **Measurable causal argmax policies**:
   - `Papers.arxiv_2410_03651.AdmissiblePolicy.ofArgmax`: constructs an `AdmissiblePolicy K` from
     measurable candidate sets and measurable real-valued arm scores over observable histories
     `Fin s → ObsStep K`.
   - `Papers.arxiv_2410_03651.ae_forall_trajPm_mem_argmaxSet`: under `banditTrajMeasure`, at
     every step $s < H$, the recommended arm $a^{\mathsf{pm}}_{s+1}$ almost surely belongs to
     `argmaxSet`.
3. **Observable empirical pull counts and reward sums (`MAB-ub.tex:41, 48`,
   `proof-lb.tex:18, 24`)**:
   - `Papers.arxiv_2410_03651.obsPullCount` and `Papers.arxiv_2410_03651.obsRewardSum`, their
     measurability on `Fin s → ObsStep K`, and exact agreement along trajectories with
     `pullCountIco` and `rewardDevSum`.

## Main declarations

* `Papers.arxiv_2410_03651.argmaxSet`, `Papers.arxiv_2410_03651.uniformArgmaxPMF`: finite
  maximizer set and uniform tie-breaking `PMF`.
* `Papers.arxiv_2410_03651.AdmissiblePolicy.ofArgmax`: measurable causal policy constructor for
  uniform-tie-breaking index policies.
* `Papers.arxiv_2410_03651.ae_forall_trajPm_mem_argmaxSet`,
  `Papers.arxiv_2410_03651.trajCondProbPm_ofArgmax_le_one_div_succ`: almost-sure maximizer
  membership and tie-breaking upper bound on conditional recommendation probabilities.
* `Papers.arxiv_2410_03651.obsPullCount`, `Papers.arxiv_2410_03651.obsRewardSum`,
  `Papers.arxiv_2410_03651.obsPullCount_obsPrefix_prefixProj`,
  `Papers.arxiv_2410_03651.obsRewardSum_obsPrefix_prefixProj`: observable-history empirical
  statistics and trajectory bridge identities.

## Source correspondence

* Uniform-tie-breaking $\arg\max$ selection in Algorithm 1 (`MAB-ub.tex:36`) and Algorithm 2
  (`proof-lb.tex:14, 167–174`): `Papers.arxiv_2410_03651.argmaxSet`,
  `Papers.arxiv_2410_03651.uniformArgmaxPMF`,
  `Papers.arxiv_2410_03651.AdmissiblePolicy.ofArgmax`,
  `Papers.arxiv_2410_03651.trajCondProbPm_ofArgmax_le_one_div_succ`.
* Empirical pull counts and cumulative arm rewards (`MAB-ub.tex:41, 48`, `proof-lb.tex:18, 24`):
  `Papers.arxiv_2410_03651.obsPullCount`, `Papers.arxiv_2410_03651.obsRewardSum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Finite argmax sets and uniform tie-breaking PMFs -/

section ArgmaxPMF

variable {α : Type*}

/-- The set of maximizers $\arg\max_{a \in S} f(a)$ of a real-valued score `f` over a nonempty
finite set `S`. -/
def argmaxSet (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) : Finset α :=
  S.filter fun a ↦ S.sup' hS f ≤ f a

/-- Definitional unfolding of `argmaxSet`. -/
theorem argmaxSet_def (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    argmaxSet S hS f = S.filter fun a ↦ S.sup' hS f ≤ f a := by rfl

/-- Membership in `argmaxSet S hS f`: an element belongs to `argmaxSet S hS f` iff it lies in `S`
and dominates `f b` for every `b ∈ S`. -/
@[simp, grind =]
theorem mem_argmaxSet_iff {S : Finset α} (hS : S.Nonempty) {f : α → ℝ} {a : α} :
    a ∈ argmaxSet S hS f ↔ a ∈ S ∧ ∀ b ∈ S, f b ≤ f a := by
  rw [argmaxSet_def, Finset.mem_filter, Finset.sup'_le_iff]

/-- `argmaxSet S hS f` is a subset of `S`. -/
theorem argmaxSet_subset (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    argmaxSet S hS f ⊆ S :=
  Finset.filter_subset _ S

/-- `argmaxSet S hS f` is nonempty whenever `S` is nonempty. -/
theorem argmaxSet_nonempty (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    (argmaxSet S hS f).Nonempty := by
  obtain ⟨a, haS, ha_eq⟩ := Finset.exists_mem_eq_sup' hS f
  exact ⟨a, (mem_argmaxSet_iff hS).mpr ⟨haS, fun b hb ↦ (Finset.le_sup' f hb).trans_eq ha_eq⟩⟩

/-- Any singleton candidate set `{a}` has `argmaxSet {a} _ f = {a}`. -/
@[simp, grind =]
theorem argmaxSet_singleton (a : α) (f : α → ℝ) :
    argmaxSet {a} (Finset.singleton_nonempty a) f = {a} := by
  ext x
  rw [mem_argmaxSet_iff (Finset.singleton_nonempty a), Finset.mem_singleton]
  constructor
  · exact And.left
  · rintro rfl
    exact ⟨rfl, fun b hb ↦ by rw [Finset.mem_singleton.mp hb]⟩

/-- If some `b ∈ S` strictly beats `f a`, then `a ∉ argmaxSet S hS f`. -/
theorem notMem_argmaxSet_of_lt {S : Finset α} (hS : S.Nonempty) {f : α → ℝ} {a b : α}
    (hb : b ∈ S) (hlt : f a < f b) :
    a ∉ argmaxSet S hS f := by
  rw [mem_argmaxSet_iff]
  rintro ⟨_, hmax⟩
  exact (hlt.trans_le (hmax b hb)).false

/-- Uniform distribution over `argmaxSet S hS f`, representing $\arg\max_{a \in S} f(a)$ with ties
broken uniformly at random (`MAB-ub.tex:36`, `proof-lb.tex:14`). -/
def uniformArgmaxPMF (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) : PMF α :=
  PMF.uniformOfFinset (argmaxSet S hS f) (argmaxSet_nonempty S hS f)

/-- Definitional unfolding of `uniformArgmaxPMF`. -/
theorem uniformArgmaxPMF_def (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    uniformArgmaxPMF S hS f =
      PMF.uniformOfFinset (argmaxSet S hS f) (argmaxSet_nonempty S hS f) := by rfl

/-- Pointwise evaluation of `uniformArgmaxPMF` in `ℝ≥0∞`. -/
@[simp, grind =]
theorem uniformArgmaxPMF_apply [DecidableEq α] (S : Finset α) (hS : S.Nonempty) (f : α → ℝ)
    (a : α) :
    (uniformArgmaxPMF S hS f a : ℝ≥0∞) =
      if a ∈ argmaxSet S hS f then ((argmaxSet S hS f).card : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformArgmaxPMF_def, PMF.apply_uniformOfFinset]
  by_cases ha : a ∈ argmaxSet S hS f <;> simp [ha]

/-- Pointwise evaluation of `(uniformArgmaxPMF S hS f a).toReal`. -/
theorem toReal_uniformArgmaxPMF_apply [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (f : α → ℝ) (a : α) :
    (uniformArgmaxPMF S hS f a).toReal =
      if a ∈ argmaxSet S hS f then 1 / ((argmaxSet S hS f).card : ℝ) else 0 := by
  rw [uniformArgmaxPMF_apply]
  split_ifs with ha
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  · simp

/-- On a singleton `{a}`, `uniformArgmaxPMF` is `PMF.pure a`. -/
@[simp, grind =]
theorem uniformArgmaxPMF_singleton (a : α) (f : α → ℝ) :
    uniformArgmaxPMF {a} (Finset.singleton_nonempty a) f = PMF.pure a := by
  classical
  ext x
  rw [uniformArgmaxPMF_apply, argmaxSet_singleton, PMF.pure_apply]
  by_cases hx : x = a <;> simp [hx]

/-- If `b ∈ S` satisfies `f a < f b`, then `uniformArgmaxPMF S hS f` assigns probability `0` to
`a`. -/
theorem toReal_uniformArgmaxPMF_eq_zero_of_lt {S : Finset α} (hS : S.Nonempty) {f : α → ℝ}
    {a b : α} (hb : b ∈ S) (hlt : f a < f b) :
    (uniformArgmaxPMF S hS f a).toReal = 0 := by
  classical
  have hnot : a ∉ argmaxSet S hS f := notMem_argmaxSet_of_lt hS hb hlt
  rw [toReal_uniformArgmaxPMF_apply]
  simp [hnot]

/-- **Uniform tie-breaking probability bound (`proof-lb.tex:167–174`)**: if a subset `T` of
maximizers `T ⊆ argmaxSet S hS f` does not contain `k`, then the probability of selecting `k` under
`uniformArgmaxPMF S hS f` is at most `1 / (T.card + 1)`. -/
theorem toReal_uniformArgmaxPMF_le_one_div_succ_of_subset {S : Finset α} (hS : S.Nonempty)
    {f : α → ℝ} {T : Finset α} {k : α} (hT : T ⊆ argmaxSet S hS f) (hk : k ∉ T) :
    (uniformArgmaxPMF S hS f k).toReal ≤ 1 / ((T.card : ℝ) + 1) := by
  classical
  rw [toReal_uniformArgmaxPMF_apply]
  split_ifs with hmem
  · have hins : insert k T ⊆ argmaxSet S hS f := Finset.insert_subset_iff.mpr ⟨hmem, hT⟩
    have hcard_le : T.card + 1 ≤ (argmaxSet S hS f).card := by
      simpa only [Finset.card_insert_of_notMem hk] using Finset.card_le_card hins
    have hpos : (0 : ℝ) < (T.card : ℝ) + 1 := by positivity
    refine one_div_le_one_div_of_le hpos ?_
    exact_mod_cast hcard_le
  · positivity

end ArgmaxPMF

/-! ### Measurable causal argmax policies and trajectory properties -/

section CausalArgmaxPolicy

variable {K : ℕ}

private lemma argmaxSet_eq_iff {B A : Finset (Fin K)} (hB : B.Nonempty) (g : Fin K → ℝ) :
    argmaxSet B hB g = A ↔
      A ⊆ B ∧ (∀ a ∈ A, ∀ b ∈ B, g b ≤ g a) ∧ ∀ a ∈ B \ A, ∃ b ∈ B, g a < g b := by
  constructor
  · rintro rfl
    refine ⟨argmaxSet_subset B hB g, fun a ha b hb ↦ ((mem_argmaxSet_iff hB).mp ha).2 b hb,
      fun a ha ↦ ?_⟩
    obtain ⟨haB, haM⟩ := Finset.mem_sdiff.mp ha
    rw [mem_argmaxSet_iff hB, not_and, not_forall] at haM
    have hex := haM haB
    push Not at hex
    exact hex
  · rintro ⟨hAB, hdom, hlt⟩
    ext a
    rw [mem_argmaxSet_iff hB]
    constructor
    · rintro ⟨haB, hmax⟩
      by_contra haA
      obtain ⟨b, hbB, hstrict⟩ := hlt a (Finset.mem_sdiff.mpr ⟨haB, haA⟩)
      exact (hstrict.trans_le (hmax b hbB)).false
    · intro haA
      exact ⟨hAB haA, hdom a haA⟩

private lemma measurableSet_argmaxSet_eq {Ω : Type*} [MeasurableSpace Ω]
    {cand : Ω → Finset (Fin K)} (hcand_ne : ∀ ω, (cand ω).Nonempty)
    (hcand_meas : ∀ B : Finset (Fin K), MeasurableSet {ω | cand ω = B})
    {score : Ω → Fin K → ℝ} (hscore_meas : ∀ b : Fin K, Measurable fun ω ↦ score ω b)
    (A : Finset (Fin K)) :
    MeasurableSet {ω | argmaxSet (cand ω) (hcand_ne ω) (score ω) = A} := by
  let cell : Finset (Fin K) → Set Ω := fun B ↦
    if A ⊆ B then
      (⋂ a ∈ A, ⋂ b ∈ B, {ω | score ω b ≤ score ω a}) ∩
        (⋂ a ∈ B \ A, ⋃ b ∈ B, {ω | score ω a < score ω b})
    else ∅
  have hcell_meas : ∀ B : Finset (Fin K), MeasurableSet (cell B) := fun B ↦ by
    dsimp only [cell]
    split_ifs
    · refine MeasurableSet.inter ?_ ?_
      · exact Finset.measurableSet_biInter A fun a _ ↦
          Finset.measurableSet_biInter B fun b _ ↦
            measurableSet_le (hscore_meas b) (hscore_meas a)
      · exact Finset.measurableSet_biInter (B \ A) fun a _ ↦
          Finset.measurableSet_biUnion B fun b _ ↦
            measurableSet_lt (hscore_meas a) (hscore_meas b)
    · exact MeasurableSet.empty
  have heq :
      {ω | argmaxSet (cand ω) (hcand_ne ω) (score ω) = A} =
        ⋃ B : Finset (Fin K), {ω | cand ω = B} ∩ cell B := by
    ext ω
    have hmem_cell : ∀ B : Finset (Fin K), ω ∈ cell B ↔
        A ⊆ B ∧ (∀ a ∈ A, ∀ b ∈ B, score ω b ≤ score ω a) ∧
          ∀ a ∈ B \ A, ∃ b ∈ B, score ω a < score ω b := fun B ↦ by
      by_cases hAB : A ⊆ B
      · simp [cell, hAB, Set.mem_ofPred_eq]
      · simp [cell, hAB]
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hEq
      refine ⟨cand ω, rfl, (hmem_cell (cand ω)).mpr ?_⟩
      exact (argmaxSet_eq_iff (hcand_ne ω) (score ω)).mp hEq
    · rintro ⟨B, hB, hω⟩
      subst hB
      exact (argmaxSet_eq_iff (hcand_ne ω) (score ω)).mpr ((hmem_cell (cand ω)).mp hω)
  rw [heq]
  exact MeasurableSet.iUnion fun B ↦ (hcand_meas B).inter (hcell_meas B)

/-- Construct an `AdmissiblePolicy K` that at each 0-indexed step `s` (`h = s + 1`) selects an arm
from a nonempty measurable candidate set `cand s obs` maximizing `score s obs`, breaking ties
uniformly at random. -/
def AdmissiblePolicy.ofArgmax
    (cand : (s : ℕ) → (Fin s → ObsStep K) → Finset (Fin K))
    (hcand_ne : ∀ (s : ℕ) (obs : Fin s → ObsStep K), (cand s obs).Nonempty)
    (hcand_meas : ∀ (s : ℕ) (B : Finset (Fin K)), MeasurableSet {obs | cand s obs = B})
    (score : (s : ℕ) → (Fin s → ObsStep K) → Fin K → ℝ)
    (hscore_meas : ∀ (s : ℕ) (b : Fin K), Measurable fun obs ↦ score s obs b) :
    AdmissiblePolicy K where
  choose s obs := uniformArgmaxPMF (cand s obs) (hcand_ne s obs) (score s obs)
  measurable_choose s a := by
    have heq :
        (fun obs : Fin s → ObsStep K ↦
          (uniformArgmaxPMF (cand s obs) (hcand_ne s obs) (score s obs) a : ℝ≥0∞)) =
          fun obs ↦ ∑ A : Finset (Fin K),
            ({obs' : Fin s → ObsStep K |
              argmaxSet (cand s obs') (hcand_ne s obs') (score s obs') = A}.indicator
              (fun _ ↦ if a ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0) obs) := by
      funext obs
      rw [uniformArgmaxPMF_apply]
      set M := argmaxSet (cand s obs) (hcand_ne s obs) (score s obs)
      have hsum :
          (∑ A : Finset (Fin K),
            ({obs' : Fin s → ObsStep K |
              argmaxSet (cand s obs') (hcand_ne s obs') (score s obs') = A}.indicator
              (fun _ ↦ if a ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0) obs)) =
            ∑ A : Finset (Fin K),
              if M = A then (if a ∈ A then (A.card : ℝ≥0∞)⁻¹ else 0) else 0 :=
        Finset.sum_congr rfl fun A _ ↦ by simp [Set.indicator, M]
      rw [hsum, Finset.sum_ite_eq]
      simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun A _ ↦ ?_
    exact measurable_const.indicator
      (measurableSet_argmaxSet_eq (hcand_ne s) (hcand_meas s) (hscore_meas s) A)

@[simp, grind =]
theorem AdmissiblePolicy.ofArgmax_choose
    (cand : (s : ℕ) → (Fin s → ObsStep K) → Finset (Fin K))
    (hcand_ne : ∀ (s : ℕ) (obs : Fin s → ObsStep K), (cand s obs).Nonempty)
    (hcand_meas : ∀ (s : ℕ) (B : Finset (Fin K)), MeasurableSet {obs | cand s obs = B})
    (score : (s : ℕ) → (Fin s → ObsStep K) → Fin K → ℝ)
    (hscore_meas : ∀ (s : ℕ) (b : Fin K), Measurable fun obs ↦ score s obs b)
    (s : ℕ) (obs : Fin s → ObsStep K) :
    (AdmissiblePolicy.ofArgmax cand hcand_ne hcand_meas score hscore_meas).choose s obs =
      uniformArgmaxPMF (cand s obs) (hcand_ne s obs) (score s obs) := by rfl

/-- Tie-breaking conditional probability upper bound along a trajectory of
`AdmissiblePolicy.ofArgmax` (`proof-lb.tex:167–174`). -/
theorem trajCondProbPm_ofArgmax_le_one_div_succ
    (cand : (s : ℕ) → (Fin s → ObsStep K) → Finset (Fin K))
    (hcand_ne : ∀ (s : ℕ) (obs : Fin s → ObsStep K), (cand s obs).Nonempty)
    (hcand_meas : ∀ (s : ℕ) (B : Finset (Fin K)), MeasurableSet {obs | cand s obs = B})
    (score : (s : ℕ) → (Fin s → ObsStep K) → Fin K → ℝ)
    (hscore_meas : ∀ (s : ℕ) (b : Fin K), Measurable fun obs ↦ score s obs b)
    {H s : ℕ} (hs : s ≤ H) {ω : BanditHist K H} {T : Finset (Fin K)} {k : Fin K}
    (hT : T ⊆ argmaxSet (cand s (obsPrefix (prefixProj H s hs ω)))
      (hcand_ne s (obsPrefix (prefixProj H s hs ω)))
      (score s (obsPrefix (prefixProj H s hs ω))))
    (hk : k ∉ T) :
    trajCondProbPm (AdmissiblePolicy.ofArgmax cand hcand_ne hcand_meas score hscore_meas)
      H s k ω ≤ 1 / ((T.card : ℝ) + 1) := by
  rw [trajCondProbPm_of_le _ hs, AdmissiblePolicy.ofArgmax_choose]
  exact toReal_uniformArgmaxPMF_le_one_div_succ_of_subset _ hT hk

variable [NeZero K]

/-- Under `banditTrajMeasure`, an `AdmissiblePolicy.ofArgmax` policy almost surely recommends an
arm in `argmaxSet` at every step `s < H`. -/
theorem ae_forall_trajPm_mem_argmaxSet (E : TrustAwareBanditEnv K)
    (cand : (s : ℕ) → (Fin s → ObsStep K) → Finset (Fin K))
    (hcand_ne : ∀ (s : ℕ) (obs : Fin s → ObsStep K), (cand s obs).Nonempty)
    (hcand_meas : ∀ (s : ℕ) (B : Finset (Fin K)), MeasurableSet {obs | cand s obs = B})
    (score : (s : ℕ) → (Fin s → ObsStep K) → Fin K → ℝ)
    (hscore_meas : ∀ (s : ℕ) (b : Fin K), Measurable fun obs ↦ score s obs b)
    (H : ℕ) :
    ∀ᵐ ω ∂(banditTrajMeasure E
        (AdmissiblePolicy.ofArgmax cand hcand_ne hcand_meas score hscore_meas) H),
      ∀ (s : ℕ) (hs : s < H),
        trajPm H (s + 1) ω ∈
          argmaxSet (cand s (obsPrefix (prefixProj H s hs.le ω)))
            (hcand_ne s (obsPrefix (prefixProj H s hs.le ω)))
            (score s (obsPrefix (prefixProj H s hs.le ω))) := by
  let pol := AdmissiblePolicy.ofArgmax cand hcand_ne hcand_meas score hscore_meas
  let μ := banditTrajMeasure E pol H
  have hstep : ∀ s ∈ Finset.range H, ∀ᵐ ω ∂μ, ∀ hs : s < H,
      trajPm H (s + 1) ω ∈
        argmaxSet (cand s (obsPrefix (prefixProj H s hs.le ω)))
          (hcand_ne s (obsPrefix (prefixProj H s hs.le ω)))
          (score s (obsPrefix (prefixProj H s hs.le ω))) := by
    intro s hs_mem
    have hs : s < H := Finset.mem_range.mp hs_mem
    let obsOf : BanditHist K H → (Fin s → ObsStep K) :=
      fun ω ↦ obsPrefix (prefixProj H s hs.le ω)
    let M : BanditHist K H → Finset (Fin K) :=
      fun ω ↦ argmaxSet (cand s (obsOf ω)) (hcand_ne s (obsOf ω)) (score s (obsOf ω))
    have hbad_arm : ∀ k : Fin K,
        μ {ω | k ∉ M ω ∧ trajPm H (s + 1) ω = k} = 0 := fun k ↦ by
      let S_not : Set (BanditHist K H) := {ω | k ∉ M ω}
      have hS_not_meas_F : MeasurableSet[trajFiltration K H s] S_not := by
        have hpre :
            S_not = (fun ω ↦ prefixProj H s hs.le ω) ⁻¹'
              {h0 : BanditHist K s |
                k ∉ argmaxSet (cand s (obsPrefix h0)) (hcand_ne s (obsPrefix h0))
                  (score s (obsPrefix h0))} := rfl
        rw [trajFiltration_apply_of_le K H hs.le, hpre]
        refine ⟨_, ?_, rfl⟩
        have heq0 :
            {h0 : BanditHist K s |
              k ∉ argmaxSet (cand s (obsPrefix h0)) (hcand_ne s (obsPrefix h0))
                (score s (obsPrefix h0))} =
              ⋃ A ∈ (Finset.univ.filter fun A : Finset (Fin K) ↦ k ∉ A),
                (obsPrefix (K := K) (s := s)) ⁻¹'
                  {obs | argmaxSet (cand s obs) (hcand_ne s obs) (score s obs) = A} := by
          ext h0
          simp
        rw [heq0]
        exact Finset.measurableSet_biUnion _ fun A _ ↦
          (measurableSet_argmaxSet_eq (hcand_ne s) (hcand_meas s) (hscore_meas s) A).preimage
            (measurable_obsPrefix K s)
      have hS_not_meas : MeasurableSet S_not := (trajFiltration K H).le s _ hS_not_meas_F
      let f : BanditHist K H → ℝ :=
        fun ω ↦ S_not.indicator (fun _ ↦ (1 : ℝ)) ω *
          (if trajPm H (s + 1) ω = k then (1 : ℝ) else 0)
      have hf_meas : Measurable f :=
        (measurable_const.indicator hS_not_meas).mul
          ((measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
            (measurable_trajPm H (s + 1)))
      have hf_nn : ∀ ω, 0 ≤ f ω := fun ω ↦ by
        dsimp only [f]
        refine mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) ?_
        split_ifs <;> norm_num
      have hf_int : Integrable f μ := by
        refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]
        dsimp only [f, Set.indicator]
        split_ifs <;> norm_num
      have hI_int : Integrable (fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) μ := by
        refine Integrable.of_bound
          (((measurable_of_finite (fun a : Fin K ↦ if a = k then (1 : ℝ) else 0)).comp
            (measurable_trajPm H (s + 1)))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
        split_ifs <;> norm_num
      have hpull := condExp_mul_of_stronglyMeasurable_left
        (stronglyMeasurable_const.indicator hS_not_meas_F) hf_int hI_int
      have hce := condExp_indicator_trajPm_ae_eq E pol hs k
      have hint_zero : ∫ ω, f ω ∂μ = 0 := by
        rw [← integral_condExp ((trajFiltration K H).le s)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hpull, hce] with ω hp hceω
        change μ[(fun ω ↦ S_not.indicator (fun _ ↦ (1 : ℝ)) ω) *
            (fun ω ↦ if trajPm H (s + 1) ω = k then (1 : ℝ) else 0) |
              trajFiltration K H s] ω = 0
        rw [hp, Pi.mul_apply, hceω]
        by_cases hω : ω ∈ S_not
        · have hk_not : k ∉ M ω := hω
          rw [Set.indicator_of_mem hω]
          have hchoose : (pol.choose s (obsOf ω) k).toReal = 0 := by
            dsimp only [pol]
            rw [AdmissiblePolicy.ofArgmax_choose, toReal_uniformArgmaxPMF_apply]
            simp [M, hk_not]
          change (1 : ℝ) * (pol.choose s (obsOf ω) k).toReal = 0
          rw [hchoose, mul_zero]
        · simp [Set.indicator_of_notMem hω]
      have hae_zero : f =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp hint_zero
      rw [← nonpos_iff_eq_zero]
      have hsub_zero :
          {ω | k ∉ M ω ∧ trajPm H (s + 1) ω = k} ⊆ {ω | f ω ≠ 0} := by
        rintro ω ⟨hk_not, hk_eq⟩
        have h1 : ω ∈ S_not := hk_not
        change f ω ≠ 0
        dsimp only [f]
        simp [Set.indicator_of_mem h1, hk_eq]
      exact (measure_mono hsub_zero).trans_eq (ae_iff.mp hae_zero)
    have hfin : ∀ᵐ ω ∂μ, ∀ k : Fin K, ¬ (k ∉ M ω ∧ trajPm H (s + 1) ω = k) := by
      rw [ae_all_iff]
      intro k
      exact ae_iff.mpr (by simpa only [not_not] using hbad_arm k)
    filter_upwards [hfin] with ω hω _
    by_contra hnot
    exact hω (trajPm H (s + 1) ω) ⟨hnot, rfl⟩
  have hall := (ae_ball_iff (Finset.countable_toSet _)).mpr hstep
  filter_upwards [hall] with ω hω s hs
  exact hω s (Finset.mem_range.mpr hs) hs

end CausalArgmaxPolicy

/-! ### Observable-history empirical pull counts and reward sums -/

section ObservableStatistics

variable {K : ℕ}

/-- Number of executed pulls of arm `a` recorded in an observable history `obs : Fin s → ObsStep K`
at 0-indexed steps `i.1 ≥ s₀` (`h = i.1 + 1 ≥ s₀ + 1`). -/
def obsPullCount {s : ℕ} (s₀ : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) : ℕ :=
  ∑ i : Fin s, if s₀ ≤ i.1 ∧ (obs i).1 = a then 1 else 0

/-- Sum of realized rewards of arm `a` recorded in an observable history `obs : Fin s → ObsStep K`
at 0-indexed steps `i.1 ≥ s₀` (`h = i.1 + 1 ≥ s₀ + 1`). -/
def obsRewardSum {s : ℕ} (s₀ : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) : ℝ :=
  ∑ i : Fin s, if s₀ ≤ i.1 ∧ (obs i).1 = a then (obs i).2.2 else 0

/-- Definitional unfolding of `obsPullCount`. -/
theorem obsPullCount_def {s : ℕ} (s₀ : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) :
    obsPullCount s₀ obs a = ∑ i : Fin s, if s₀ ≤ i.1 ∧ (obs i).1 = a then 1 else 0 := by rfl

/-- Definitional unfolding of `obsRewardSum`. -/
theorem obsRewardSum_def {s : ℕ} (s₀ : ℕ) (obs : Fin s → ObsStep K) (a : Fin K) :
    obsRewardSum s₀ obs a =
      ∑ i : Fin s, if s₀ ≤ i.1 ∧ (obs i).1 = a then (obs i).2.2 else 0 := by rfl

/-- `obsPullCount s₀ · a` is measurable on `Fin s → ObsStep K`. -/
theorem measurable_obsPullCount (s s₀ : ℕ) (a : Fin K) :
    Measurable (fun obs : Fin s → ObsStep K ↦ obsPullCount s₀ obs a) := by
  simp_rw [obsPullCount_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  by_cases hi : s₀ ≤ i.1
  · simp only [hi, true_and]
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) measurable_const)
      measurable_const measurable_const
  · simp only [hi, false_and, ↓reduceIte]
    exact measurable_const

/-- `obsRewardSum s₀ · a` is measurable on `Fin s → ObsStep K`. -/
theorem measurable_obsRewardSum (s s₀ : ℕ) (a : Fin K) :
    Measurable (fun obs : Fin s → ObsStep K ↦ obsRewardSum s₀ obs a) := by
  simp_rw [obsRewardSum_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  by_cases hi : s₀ ≤ i.1
  · simp only [hi, true_and]
    exact Measurable.ite
      (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i)) measurable_const)
      (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))
      measurable_const
  · simp only [hi, false_and, ↓reduceIte]
    exact measurable_const

/-- Along a trajectory `ω : BanditHist K H`, `obsPullCount s₀` on the length-`s` observable prefix
equals `pullCountIco H s₀ s a ω`. -/
theorem obsPullCount_obsPrefix_prefixProj [NeZero K] {H s : ℕ} (hs : s ≤ H) (s₀ : ℕ) (a : Fin K)
    (ω : BanditHist K H) :
    obsPullCount s₀ (obsPrefix (prefixProj H s hs ω)) a = pullCountIco H s₀ s a ω := by
  rw [obsPullCount_def, pullCountIco_def]
  have h1 :
      (∑ i : Fin s,
          if s₀ ≤ i.1 ∧ (obsPrefix (prefixProj H s hs ω) i).1 = a then 1 else 0) =
        ∑ j ∈ Finset.range s,
          if s₀ ≤ j then (if trajAc H (j + 1) ω = a then 1 else 0) else 0 := by
    refine Finset.sum_bij (fun (i : Fin s) _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _,
        rfl⟩) fun i _ ↦ ?_
    rw [obsPrefix_prefixProj_apply hs ω i]
    by_cases hs₀ : s₀ ≤ i.1 <;> simp [hs₀]
  rw [h1, ← Finset.sum_filter (p := fun j ↦ s₀ ≤ j)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- Along a trajectory `ω : BanditHist K H`, `obsRewardSum s₀` on the length-`s` observable prefix
decomposes as `pullCountIco * rewardMean + rewardDevSum`. -/
theorem obsRewardSum_obsPrefix_prefixProj [NeZero K] (E : TrustAwareBanditEnv K) {H s : ℕ}
    (hs : s ≤ H) (s₀ : ℕ) (a : Fin K) (ω : BanditHist K H) :
    obsRewardSum s₀ (obsPrefix (prefixProj H s hs ω)) a =
      (pullCountIco H s₀ s a ω : ℝ) * E.rewardMean a + rewardDevSum E H s₀ s a ω := by
  rw [obsRewardSum_def, pullCountIco_def, rewardDevSum_def, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  have h1 :
      (∑ i : Fin s,
          if s₀ ≤ i.1 ∧ (obsPrefix (prefixProj H s hs ω) i).1 = a then
            (obsPrefix (prefixProj H s hs ω) i).2.2 else 0) =
        ∑ j ∈ Finset.range s,
          if s₀ ≤ j then (if trajAc H (j + 1) ω = a then trajReward H (j + 1) ω else 0)
          else 0 := by
    refine Finset.sum_bij (fun (i : Fin s) _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.isLt)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _,
        rfl⟩) fun i _ ↦ ?_
    rw [obsPrefix_prefixProj_apply hs ω i]
    by_cases hs₀ : s₀ ≤ i.1 <;> simp [hs₀]
  rw [h1, ← Finset.sum_filter (p := fun j ↦ s₀ ≤ j)]
  have hfilt : (Finset.range s).filter (fun j ↦ s₀ ≤ j) = Finset.Ico s₀ s := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hfilt]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases ha : trajAc H (j + 1) ω = a <;> simp [ha]

end ObservableStatistics

end Papers.arxiv_2410_03651

end
