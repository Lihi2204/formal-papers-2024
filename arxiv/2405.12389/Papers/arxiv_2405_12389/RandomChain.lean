module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.StepRecurrence
public import Papers.arxiv_2405_12389.DependentLimit
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Random Polyomino Chains, Markov Chain, and Finite-Dependence Helpers

This module formalizes the random polyomino chain model $RPC_n = RPC(n, p)$ on a probability
space $(\Omega, P)$ via an i.i.d. Bernoulli sequence of link types $L : \mathbb{N} \to \Omega \to
\mathrm{LinkType}$ with $\mathbb{P}(L_k = 1) = p \in (0, 1)$, proves non-vacuity via the canonical
infinite product measure on $\mathrm{LinkType}^{\mathbb{N}}$, establishes sliding-window sum
decompositions and $L^2$ integrability for $ZC_1(RPC_n)$ and $ZC_2(RPC_n)$, analyzes the induced
homogeneous $8$-state Markov chain on consecutive link triples $(L_j, L_{j+1}, L_{j+2})$ up to
its stabilization $P^k = P^3$ for $k \ge 3$, and proves general $m$-dependent variance and
shifted-window strong law of large numbers identities.

## Main declarations

* `Papers.arxiv_2405_12389.linkProb`, `Papers.arxiv_2405_12389.IsRandomPolyominoLinks`,
  `Papers.arxiv_2405_12389.linkBernoulliMeasure`,
  `Papers.arxiv_2405_12389.canonicalRandomPolyominoMeasure`,
  `Papers.arxiv_2405_12389.canonicalLinkSeq`,
  `Papers.arxiv_2405_12389.isRandomPolyominoLinks_canonical`: canonical i.i.d. link process,
  product-measure realization, and finite-window marginal API (`prob_eq_two`,
  `prob_singleton_eq`, `map_link_eq`, `identDistrib`, `map_window_eq`, `prob_window_eq`,
  `integral_window_eq_sum`).
* `Papers.arxiv_2405_12389.randomLinks`, `Papers.arxiv_2405_12389.randomZC1`,
  `Papers.arxiv_2405_12389.randomZC2`, `Papers.arxiv_2405_12389.randomZC1_eq_sum_g1`,
  `Papers.arxiv_2405_12389.randomZC2_eq_sum_g2`,
  `Papers.arxiv_2405_12389.measurable_randomZC1`,
  `Papers.arxiv_2405_12389.measurable_randomZC2`,
  `Papers.arxiv_2405_12389.memLp_two_randomZC1`,
  `Papers.arxiv_2405_12389.memLp_two_randomZC2`: random polyomino chain Zagreb connection
  indices, sliding-window sum decompositions, measurability, and $L^2$ membership.
* `Papers.arxiv_2405_12389.TripleState`, `Papers.arxiv_2405_12389.tripleMarkovMatrix`,
  `Papers.arxiv_2405_12389.tripleStationaryDist`,
  `Papers.arxiv_2405_12389.tripleMarkovMatrix_pow_three`,
  `Papers.arxiv_2405_12389.tripleMarkovMatrix_pow_three_pos`,
  `Papers.arxiv_2405_12389.vecMul_tripleStationaryDist_tripleMarkovMatrix`,
  `Papers.arxiv_2405_12389.tripleMarkovMatrix_pow_four`,
  `Papers.arxiv_2405_12389.tripleMarkovMatrix_pow_eq_three`: $8$-state transition matrix,
  three-step strict positivity, stationarity, and stabilization $P^k = P^3$ for $k \ge 3$.
* `Papers.arxiv_2405_12389.integral_sq_sum_range_zero_mean`,
  `Papers.arxiv_2405_12389.integral_sq_init_add_range_zero_mean`,
  `Papers.arxiv_2405_12389.tendsto_shifted_window_div_self`: general finite-dependence second
  moment expansion with boundary term and shifted-window strong law of large numbers.

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 1 (`L214`, Figures `\ref{f1}`, `\ref{f2}`) and Section 2 (`L327`):
    `IsRandomPolyominoLinks`, `canonicalRandomPolyominoMeasure`, `randomZC1`, `randomZC2`.
  * Section `\label{s2}`, Proof of Theorem `\label{t1s2}` (`L965–1001`) and Remark `\label{r1s2}`
    (`L1003–1007`): `tripleMarkovMatrix`, `tripleStationaryDist`,
    `tripleMarkovMatrix_pow_three`, `vecMul_tripleStationaryDist_tripleMarkovMatrix`,
    `tripleMarkovMatrix_pow_four`, `tripleMarkovMatrix_pow_eq_three`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_12389

/-! ### Canonical Random Polyomino Chain Model and Non-Vacuity -/

/-- Bernoulli probability mass function on `LinkType` assigning mass `p` to collinear link `.one`
and `1 - p` to kink link `.two`. -/
def linkProb (p : ℝ) : LinkType → ℝ
  | .one => p
  | .two => 1 - p

theorem linkProb_def (p : ℝ) (x : LinkType) :
    linkProb p x = match x with | .one => p | .two => 1 - p := by
  unfold linkProb; rfl

@[simp] theorem linkProb_one (p : ℝ) : linkProb p .one = p := by unfold linkProb; rfl
@[simp] theorem linkProb_two (p : ℝ) : linkProb p .two = 1 - p := by unfold linkProb; rfl

/-- Exponent form $p^{2 - f}(1 - p)^{f - 1}$ for $f \in \{1, 2\}$. -/
theorem linkProb_eq_pow (p : ℝ) (f : LinkType) :
    linkProb p f = p ^ (2 - f.toNat) * (1 - p) ^ (f.toNat - 1) := by
  cases f <;> simp

/-- Predicate asserting that `L : ℕ → Ω → LinkType` is an i.i.d. sequence of link choices on
`(Ω, P)` where each step chooses `.one` with probability `p ∈ (0, 1)`. -/
structure IsRandomPolyominoLinks {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (p : ℝ) (L : ℕ → Ω → LinkType) : Prop where
  /-- Probability `p` of a collinear link is strictly positive. -/
  prob_one_pos : 0 < p
  /-- Probability `p` of a collinear link is strictly less than `1`. -/
  prob_one_lt_one : p < 1
  /-- The sequence of link choices is mutually independent under `P`. -/
  indep : iIndepFun L P
  /-- Each link variable `L k` is measurable. -/
  measurable_link : ∀ k, Measurable (L k)
  /-- Each link variable equals `.one` with probability `p`. -/
  prob_eq_one : ∀ k, P.real (L k ⁻¹' {.one}) = p

/-- Bernoulli probability measure on `LinkType` with parameter `p ∈ [0, 1]`. -/
noncomputable def linkBernoulliMeasure (p : ℝ) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    Measure LinkType :=
  ENNReal.ofReal p • Measure.dirac .one + ENNReal.ofReal (1 - p) • Measure.dirac .two

theorem linkBernoulliMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    linkBernoulliMeasure p hp0 hp1 =
      ENNReal.ofReal p • Measure.dirac .one + ENNReal.ofReal (1 - p) • Measure.dirac .two := by
  unfold linkBernoulliMeasure; rfl

instance instIsProbabilityMeasureLinkBernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (linkBernoulliMeasure p hp0 hp1) where
  measure_univ := by
    rw [linkBernoulliMeasure_def]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

@[simp] theorem linkBernoulliMeasure_real_singleton (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : LinkType) :
    (linkBernoulliMeasure p hp0 hp1).real {x} = linkProb p x := by
  rw [Measure.real, linkBernoulliMeasure_def]
  cases x <;>
    simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Canonical infinite product probability measure on `ℕ → LinkType` with i.i.d. Bernoulli(`p`)
coordinates. -/
noncomputable def canonicalRandomPolyominoMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (ℕ → LinkType) :=
  Measure.infinitePi (fun _ : ℕ ↦ linkBernoulliMeasure p hp0 hp1)

theorem canonicalRandomPolyominoMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    canonicalRandomPolyominoMeasure p hp0 hp1 =
      Measure.infinitePi (fun _ : ℕ ↦ linkBernoulliMeasure p hp0 hp1) := by
  unfold canonicalRandomPolyominoMeasure; rfl

instance instIsProbabilityMeasureCanonicalRandomPolyomino (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (canonicalRandomPolyominoMeasure p hp0 hp1) := by
  rw [canonicalRandomPolyominoMeasure_def]
  infer_instance

/-- Coordinate projection `ω ↦ ω k` on the canonical sample space `ℕ → LinkType`. -/
def canonicalLinkSeq (k : ℕ) (ω : ℕ → LinkType) : LinkType := ω k

@[simp] theorem canonicalLinkSeq_apply (k : ℕ) (ω : ℕ → LinkType) :
    canonicalLinkSeq k ω = ω k := by
  unfold canonicalLinkSeq; rfl

/-- Non-vacuity theorem: for every `p ∈ (0, 1)`, the canonical infinite product space
`(ℕ → LinkType, canonicalRandomPolyominoMeasure p, canonicalLinkSeq)` satisfies
`IsRandomPolyominoLinks`. -/
theorem isRandomPolyominoLinks_canonical {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsRandomPolyominoLinks (canonicalRandomPolyominoMeasure p hp0.le hp1.le) p
      canonicalLinkSeq where
  prob_one_pos := hp0
  prob_one_lt_one := hp1
  indep := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro F sets _
    have hinter : (⋂ k ∈ F, canonicalLinkSeq k ⁻¹' sets k) =
        (F : Set ℕ).pi (fun k ↦ if k ∈ F then sets k else Set.univ) := by
      ext ω
      simp [canonicalLinkSeq_apply]
    rw [hinter, canonicalRandomPolyominoMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have hpre : canonicalLinkSeq k ⁻¹' sets k = (fun f : ℕ → LinkType ↦ f k) ⁻¹' sets k := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply k) MeasurableSet.of_discrete,
      Measure.infinitePi_map_eval]
  measurable_link k := measurable_pi_apply k
  prob_eq_one k := by
    rw [Measure.real, canonicalRandomPolyominoMeasure_def]
    have hpre : canonicalLinkSeq k ⁻¹' {.one} =
        (fun f : ℕ → LinkType ↦ f k) ⁻¹' {.one} := rfl
    rw [hpre,
      ← Measure.map_apply (measurable_pi_apply k) (MeasurableSet.singleton (.one : LinkType)),
      Measure.infinitePi_map_eval]
    simpa [Measure.real] using linkBernoulliMeasure_real_singleton p hp0.le hp1.le .one

section LinkProcessAPI

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℝ} {L : ℕ → Ω → LinkType}

/-- Each link variable equals `.two` with probability `1 - p`. -/
theorem IsRandomPolyominoLinks.prob_eq_two (hL : IsRandomPolyominoLinks P p L) (k : ℕ) :
    P.real (L k ⁻¹' {.two}) = 1 - p := by
  have h2 : MeasurableSet (L k ⁻¹' {.two}) :=
    (hL.measurable_link k) (MeasurableSet.singleton (.two : LinkType))
  have hdisj : Disjoint (L k ⁻¹' {.one}) (L k ⁻¹' {.two}) :=
    Set.disjoint_left.mpr fun ω ha hb ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
      rw [ha] at hb
      cases hb
  have huniv : L k ⁻¹' {.one} ∪ L k ⁻¹' {.two} = Set.univ := by
    ext ω
    cases h : L k ω <;> simp [h]
  have hsum : P.real (L k ⁻¹' {.one} ∪ L k ⁻¹' {.two}) =
      P.real (L k ⁻¹' {.one}) + P.real (L k ⁻¹' {.two}) :=
    measureReal_union hdisj h2
  rw [huniv, probReal_univ, hL.prob_eq_one k] at hsum
  linarith

/-- Single-link marginal probability `P.real (L k ⁻¹' {x}) = linkProb p x`. -/
theorem IsRandomPolyominoLinks.prob_singleton_eq (hL : IsRandomPolyominoLinks P p L)
    (k : ℕ) (x : LinkType) :
    P.real (L k ⁻¹' {x}) = linkProb p x := by
  cases x
  · exact hL.prob_eq_one k
  · exact hL.prob_eq_two k

/-- Pushforward of `P` under any single link `L k` is `linkBernoulliMeasure`. -/
theorem IsRandomPolyominoLinks.map_link_eq (hL : IsRandomPolyominoLinks P p L) (k : ℕ) :
    P.map (L k) = linkBernoulliMeasure p hL.prob_one_pos.le hL.prob_one_lt_one.le := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  have hfin1 : P (L k ⁻¹' {x}) ≠ ⊤ := measure_ne_top P _
  have hfin2 : linkBernoulliMeasure p hL.prob_one_pos.le hL.prob_one_lt_one.le {x} ≠ ⊤ :=
    measure_ne_top _ _
  rw [Measure.map_apply (hL.measurable_link k) (MeasurableSet.singleton x),
    ← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2]
  congr 1
  exact (hL.prob_singleton_eq k x).trans
    (linkBernoulliMeasure_real_singleton p hL.prob_one_pos.le hL.prob_one_lt_one.le x).symm

/-- All link variables `L k` are identically distributed. -/
theorem IsRandomPolyominoLinks.identDistrib (hL : IsRandomPolyominoLinks P p L) (k : ℕ) :
    IdentDistrib (L k) (L 0) P P where
  aemeasurable_fst := (hL.measurable_link k).aemeasurable
  aemeasurable_snd := (hL.measurable_link 0).aemeasurable
  map_eq := by rw [hL.map_link_eq k, hL.map_link_eq 0]

/-- Joint law of a contiguous `d`-tuple `(L s, ..., L (s + d - 1))`. -/
theorem IsRandomPolyominoLinks.map_window_eq (hL : IsRandomPolyominoLinks P p L) (d s : ℕ) :
    P.map (fun ω (r : Fin d) ↦ L (s + r) ω) =
      Measure.pi (fun _ : Fin d ↦
        linkBernoulliMeasure p hL.prob_one_pos.le hL.prob_one_lt_one.le) := by
  have hinj : Function.Injective (fun r : Fin d ↦ s + (r : ℕ)) := fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel h)
  have hind : iIndepFun (fun (r : Fin d) ω ↦ L (s + (r : ℕ)) ω) P := hL.indep.precomp hinj
  rw [(iIndepFun_iff_map_fun_eq_pi_map (ι := Fin d) fun r ↦
    (hL.measurable_link (s + (r : ℕ))).aemeasurable).mp hind]
  exact congr_arg Measure.pi (funext fun r ↦ hL.map_link_eq (s + (r : ℕ)))

/-- Finite-window joint cylinder probability
`P.real {ω | ∀ r : Fin d, L (s + r) ω = v r} = ∏ r : Fin d, linkProb p (v r)`. -/
theorem IsRandomPolyominoLinks.prob_window_eq (hL : IsRandomPolyominoLinks P p L)
    {d : ℕ} (s : ℕ) (v : Fin d → LinkType) :
    P.real {ω | ∀ r : Fin d, L (s + r) ω = v r} = ∏ r : Fin d, linkProb p (v r) := by
  have hmeas : Measurable (fun ω (r : Fin d) ↦ L (s + r) ω) :=
    measurable_pi_iff.mpr fun r ↦ hL.measurable_link (s + r)
  have hset : {ω | ∀ r : Fin d, L (s + r) ω = v r} =
      (fun ω (r : Fin d) ↦ L (s + r) ω) ⁻¹' {v} := by
    ext ω; simp [funext_iff]
  rw [hset, Measure.real, ← Measure.map_apply hmeas (MeasurableSet.singleton v),
    hL.map_window_eq d s, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact linkBernoulliMeasure_real_singleton p hL.prob_one_pos.le hL.prob_one_lt_one.le (v r)

/-- Exact finite-sum formula for the expectation of any functional of a `d`-window
`(L s, ..., L (s + d - 1))`. -/
theorem IsRandomPolyominoLinks.integral_window_eq_sum (hL : IsRandomPolyominoLinks P p L)
    (d s : ℕ) (ψ : (Fin d → LinkType) → ℝ) :
    ∫ ω, ψ (fun r : Fin d ↦ L (s + r) ω) ∂P =
      ∑ u : Fin d → LinkType, (∏ r : Fin d, linkProb p (u r)) * ψ u := by
  have hmeas : Measurable (fun ω (r : Fin d) ↦ L (s + r) ω) :=
    measurable_pi_iff.mpr fun r ↦ hL.measurable_link (s + r)
  have hmap : ∫ ω, ψ (fun r : Fin d ↦ L (s + r) ω) ∂P =
      ∫ u, ψ u ∂(P.map (fun ω (r : Fin d) ↦ L (s + r) ω)) :=
    (integral_map hmeas.aemeasurable (Measurable.of_discrete (f := ψ)).aestronglyMeasurable).symm
  rw [hmap, hL.map_window_eq d s, integral_fintype]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_eq_mul, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    exact linkBernoulliMeasure_real_singleton p hL.prob_one_pos.le hL.prob_one_lt_one.le (u r)
  · exact Integrable.of_finite

end LinkProcessAPI

/-! ### Random Polyomino Chain Indices and Sliding-Window Decompositions -/

section RandomChainDefs

variable {Ω : Type*}

/-- Random link list `(L 0 ω, ..., L (n - 3) ω)` generating the $n$-square random polyomino
chain $RPC_n$. -/
def randomLinks (L : ℕ → Ω → LinkType) (n : ℕ) (ω : Ω) : List LinkType :=
  List.ofFn (fun i : Fin (n - 2) ↦ L i ω)

theorem randomLinks_def (L : ℕ → Ω → LinkType) (n : ℕ) (ω : Ω) :
    randomLinks L n ω = List.ofFn (fun i : Fin (n - 2) ↦ L i ω) := by
  unfold randomLinks; rfl

/-- First Zagreb connection index $ZC_1(RPC_n)$ as a real-valued random variable. -/
noncomputable def randomZC1 (L : ℕ → Ω → LinkType) (n : ℕ) (ω : Ω) : ℝ :=
  zc1ChainReal (randomLinks L n ω)

theorem randomZC1_def (L : ℕ → Ω → LinkType) (n : ℕ) (ω : Ω) :
    randomZC1 L n ω = zc1ChainReal (randomLinks L n ω) := by
  unfold randomZC1; rfl

/-- Second Zagreb connection index $ZC_2(RPC_n)$ as a real-valued random variable. -/
noncomputable def randomZC2 (L : ℕ → Ω → LinkType) (n : ℕ) (ω : Ω) : ℝ :=
  zc2ChainReal (randomLinks L n ω)

theorem randomZC2_def (L : ℕ → Ω → LinkType) (n : ℕ) (ω : Ω) :
    randomZC2 L n ω = zc2ChainReal (randomLinks L n ω) := by
  unfold randomZC2; rfl

@[simp] theorem randomLinks_four (L : ℕ → Ω → LinkType) (ω : Ω) :
    randomLinks L 4 ω = [L 0 ω, L 1 ω] := by
  rw [randomLinks_def]
  rfl

@[simp] theorem randomLinks_five (L : ℕ → Ω → LinkType) (ω : Ω) :
    randomLinks L 5 ω = [L 0 ω, L 1 ω, L 2 ω] := by
  rw [randomLinks_def]
  rfl

private lemma list_ofFn_congr_len (f : ℕ → LinkType) {a b : ℕ} (h : a = b) :
    List.ofFn (fun i : Fin a ↦ f i) = List.ofFn (fun i : Fin b ↦ f i) := by
  subst h; rfl

private lemma list_ofFn_succ_last' (f : ℕ → LinkType) (m : ℕ) :
    List.ofFn (fun i : Fin (m + 1) ↦ f i) =
      List.ofFn (fun i : Fin m ↦ f i) ++ [f m] := by
  rw [List.ofFn_succ_last]
  rfl

private lemma randomLinks_succ_of_ge_two (L : ℕ → Ω → LinkType) {n : ℕ} (hn : 2 ≤ n) (ω : Ω) :
    randomLinks L (n + 1) ω = randomLinks L n ω ++ [L (n - 2) ω] := by
  rw [randomLinks_def, randomLinks_def,
    list_ofFn_congr_len (fun k ↦ L k ω) (show n + 1 - 2 = (n - 2) + 1 by omega),
    list_ofFn_succ_last' (fun k ↦ L k ω)]

private lemma randomLinks_eq_prefix_two (L : ℕ → Ω → LinkType) {n : ℕ} (hn : 4 ≤ n) (ω : Ω) :
    randomLinks L n ω =
      List.ofFn (fun i : Fin (n - 4) ↦ L i ω) ++ [L (n - 4) ω, L (n - 3) ω] := by
  rw [randomLinks_def,
    list_ofFn_congr_len (fun k ↦ L k ω) (show n - 2 = (n - 3) + 1 by omega),
    list_ofFn_succ_last' (fun k ↦ L k ω),
    list_ofFn_congr_len (fun k ↦ L k ω) (show n - 3 = (n - 4) + 1 by omega),
    list_ofFn_succ_last' (fun k ↦ L k ω), List.append_assoc]
  rfl

private lemma randomLinks_eq_prefix_three (L : ℕ → Ω → LinkType) {n : ℕ} (hn : 5 ≤ n) (ω : Ω) :
    randomLinks L n ω =
      List.ofFn (fun i : Fin (n - 5) ↦ L i ω) ++ [L (n - 5) ω, L (n - 4) ω, L (n - 3) ω] := by
  rw [randomLinks_def,
    list_ofFn_congr_len (fun k ↦ L k ω) (show n - 2 = (n - 3) + 1 by omega),
    list_ofFn_succ_last' (fun k ↦ L k ω),
    list_ofFn_congr_len (fun k ↦ L k ω) (show n - 3 = (n - 4) + 1 by omega),
    list_ofFn_succ_last' (fun k ↦ L k ω),
    list_ofFn_congr_len (fun k ↦ L k ω) (show n - 4 = (n - 5) + 1 by omega),
    list_ofFn_succ_last' (fun k ↦ L k ω), List.append_assoc, List.append_assoc]
  rfl

/-- Sliding-window sum decomposition of $ZC_1(RPC_n)$ for $n \ge 4$:
$$ZC_1(RPC_n) = ZC_1(PC(L_0, L_1)) + \sum_{j=0}^{n-5} g_1(L_j, L_{j+1}, L_{j+2}).$$ -/
theorem randomZC1_eq_sum_g1 (L : ℕ → Ω → LinkType) {n : ℕ} (hn : 4 ≤ n) (ω : Ω) :
    randomZC1 L n ω =
      zc1ChainReal [L 0 ω, L 1 ω] +
        ∑ j ∈ Finset.range (n - 4), (g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [randomZC1_def]
  | succ k hk ih =>
    have hstep_list : randomLinks L (k + 1) ω =
        List.ofFn (fun i : Fin (k - 4) ↦ L i ω) ++ [L (k - 4) ω, L (k - 3) ω, L (k - 2) ω] := by
      rw [randomLinks_succ_of_ge_two L (by omega), randomLinks_eq_prefix_two L hk,
        List.append_assoc]
      rfl
    have hrec := zc1Chain_append (List.ofFn (fun i : Fin (k - 4) ↦ L i ω))
      (L (k - 4) ω) (L (k - 3) ω) (L (k - 2) ω)
    rw [← randomLinks_eq_prefix_two L hk, ← hstep_list] at hrec
    have hreal : randomZC1 L (k + 1) ω =
        randomZC1 L k ω + (g1 (L (k - 4) ω) (L (k - 3) ω) (L (k - 2) ω) : ℝ) := by
      rw [randomZC1_def, randomZC1_def, ← natCast_zc1Chain, ← natCast_zc1Chain, hrec, Nat.cast_add]
    have hsub : k + 1 - 4 = (k - 4) + 1 := by omega
    have hidx1 : (k - 4) + 1 = k - 3 := by omega
    have hidx2 : (k - 4) + 2 = k - 2 := by omega
    rw [hreal, ih, hsub, Finset.sum_range_succ, hidx1, hidx2]
    ring

/-- Sliding-window sum decomposition of $ZC_2(RPC_n)$ for $n \ge 5$:
$$ZC_2(RPC_n) = ZC_2(PC(L_0, L_1, L_2)) + \sum_{j=0}^{n-6} g_2(L_j, L_{j+1}, L_{j+2}, L_{j+3}).$$ -/
theorem randomZC2_eq_sum_g2 (L : ℕ → Ω → LinkType) {n : ℕ} (hn : 5 ≤ n) (ω : Ω) :
    randomZC2 L n ω =
      zc2ChainReal [L 0 ω, L 1 ω, L 2 ω] +
        ∑ j ∈ Finset.range (n - 5),
          (g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [randomZC2_def]
  | succ k hk ih =>
    have hstep_list : randomLinks L (k + 1) ω =
        List.ofFn (fun i : Fin (k - 5) ↦ L i ω) ++
          [L (k - 5) ω, L (k - 4) ω, L (k - 3) ω, L (k - 2) ω] := by
      rw [randomLinks_succ_of_ge_two L (by omega), randomLinks_eq_prefix_three L hk,
        List.append_assoc]
      rfl
    have hrec := zc2Chain_append (List.ofFn (fun i : Fin (k - 5) ↦ L i ω))
      (L (k - 5) ω) (L (k - 4) ω) (L (k - 3) ω) (L (k - 2) ω)
    rw [← randomLinks_eq_prefix_three L hk, ← hstep_list] at hrec
    have hreal : randomZC2 L (k + 1) ω =
        randomZC2 L k ω +
          (g2 (L (k - 5) ω) (L (k - 4) ω) (L (k - 3) ω) (L (k - 2) ω) : ℝ) := by
      rw [randomZC2_def, randomZC2_def, ← natCast_zc2Chain, ← natCast_zc2Chain, hrec, Nat.cast_add]
    have hsub : k + 1 - 5 = (k - 5) + 1 := by omega
    have hidx1 : (k - 5) + 1 = k - 4 := by omega
    have hidx2 : (k - 5) + 2 = k - 3 := by omega
    have hidx3 : (k - 5) + 3 = k - 2 := by omega
    rw [hreal, ih, hsub, Finset.sum_range_succ, hidx1, hidx2, hidx3]
    ring

/-- Measurability of $ZC_1(RPC_n)$ when every link variable `L k` is measurable. -/
theorem measurable_randomZC1 [MeasurableSpace Ω] {L : ℕ → Ω → LinkType}
    (hL : ∀ k, Measurable (L k)) (n : ℕ) :
    Measurable (randomZC1 L n) := by
  have htuple : Measurable (fun ω (i : Fin (n - 2)) ↦ L i ω) :=
    measurable_pi_iff.mpr fun i ↦ hL i
  exact (Measurable.of_discrete (f := fun u : Fin (n - 2) → LinkType ↦
    zc1ChainReal (List.ofFn u))).comp htuple

/-- Measurability of $ZC_2(RPC_n)$ when every link variable `L k` is measurable. -/
theorem measurable_randomZC2 [MeasurableSpace Ω] {L : ℕ → Ω → LinkType}
    (hL : ∀ k, Measurable (L k)) (n : ℕ) :
    Measurable (randomZC2 L n) := by
  have htuple : Measurable (fun ω (i : Fin (n - 2)) ↦ L i ω) :=
    measurable_pi_iff.mpr fun i ↦ hL i
  exact (Measurable.of_discrete (f := fun u : Fin (n - 2) → LinkType ↦
    zc2ChainReal (List.ofFn u))).comp htuple

private lemma bounded_randomZC1 (L : ℕ → Ω → LinkType) (n : ℕ) :
    ∃ B : ℝ, ∀ ω, |randomZC1 L n ω| ≤ B := by
  let f : (Fin (n - 2) → LinkType) → ℝ := fun u ↦ |zc1ChainReal (List.ofFn u)|
  refine ⟨∑ u : Fin (n - 2) → LinkType, f u, fun ω ↦ ?_⟩
  have hnonneg : ∀ u : Fin (n - 2) → LinkType, 0 ≤ f u := fun _ ↦ abs_nonneg _
  exact Finset.single_le_sum (fun u _ ↦ hnonneg u)
    (Finset.mem_univ (fun i : Fin (n - 2) ↦ L i ω))

private lemma bounded_randomZC2 (L : ℕ → Ω → LinkType) (n : ℕ) :
    ∃ B : ℝ, ∀ ω, |randomZC2 L n ω| ≤ B := by
  let f : (Fin (n - 2) → LinkType) → ℝ := fun u ↦ |zc2ChainReal (List.ofFn u)|
  refine ⟨∑ u : Fin (n - 2) → LinkType, f u, fun ω ↦ ?_⟩
  have hnonneg : ∀ u : Fin (n - 2) → LinkType, 0 ≤ f u := fun _ ↦ abs_nonneg _
  exact Finset.single_le_sum (fun u _ ↦ hnonneg u)
    (Finset.mem_univ (fun i : Fin (n - 2) ↦ L i ω))

/-- Square integrability (`MemLp _ 2 P`) of $ZC_1(RPC_n)$ on any probability space. -/
theorem memLp_two_randomZC1 [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ → Ω → LinkType} (hL : ∀ k, Measurable (L k)) (n : ℕ) :
    MemLp (randomZC1 L n) 2 P := by
  obtain ⟨B, hB⟩ := bounded_randomZC1 L n
  exact MemLp.of_bound (measurable_randomZC1 hL n).aestronglyMeasurable B (.of_forall hB)

/-- Square integrability (`MemLp _ 2 P`) of $ZC_2(RPC_n)$ on any probability space. -/
theorem memLp_two_randomZC2 [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ → Ω → LinkType} (hL : ∀ k, Measurable (L k)) (n : ℕ) :
    MemLp (randomZC2 L n) 2 P := by
  obtain ⟨B, hB⟩ := bounded_randomZC2 L n
  exact MemLp.of_bound (measurable_randomZC2 hL n).aestronglyMeasurable B (.of_forall hB)

end RandomChainDefs

/-! ### Homogeneous 8-State Markov Chain on Consecutive Link Triples -/

/-- State space $S = \{1, 2\}^3$ of three consecutive links $(L_j, L_{j+1}, L_{j+2})$. -/
abbrev TripleState := LinkType × LinkType × LinkType

/-- One-step transition matrix $P$ of the homogeneous $8$-state Markov chain
$Y_j = (L_j, L_{j+1}, L_{j+2})$. -/
def tripleMarkovMatrix (p : ℝ) : Matrix TripleState TripleState ℝ :=
  Matrix.of fun u v ↦ if u.2.1 = v.1 ∧ u.2.2 = v.2.1 then linkProb p v.2.2 else 0

theorem tripleMarkovMatrix_apply (p : ℝ) (u v : TripleState) :
    tripleMarkovMatrix p u v =
      if u.2.1 = v.1 ∧ u.2.2 = v.2.1 then linkProb p v.2.2 else 0 := by
  unfold tripleMarkovMatrix; rfl

/-- Initial and stationary distribution $\pi_3$ of the $8$-state triple Markov chain. -/
def tripleStationaryDist (p : ℝ) (u : TripleState) : ℝ :=
  linkProb p u.1 * linkProb p u.2.1 * linkProb p u.2.2

theorem tripleStationaryDist_def (p : ℝ) (u : TripleState) :
    tripleStationaryDist p u = linkProb p u.1 * linkProb p u.2.1 * linkProb p u.2.2 := by
  unfold tripleStationaryDist; rfl

/-- Exponent formula $p^{6 - (d+e+f)}(1 - p)^{(d+e+f) - 3}$ for $\pi_3(def)$. -/
theorem tripleStationaryDist_eq_pow (p : ℝ) (u : TripleState) :
    tripleStationaryDist p u =
      p ^ (6 - (u.1.toNat + u.2.1.toNat + u.2.2.toNat)) *
        (1 - p) ^ (u.1.toNat + u.2.1.toNat + u.2.2.toNat - 3) := by
  rcases u with ⟨_ | _, _ | _, _ | _⟩ <;>
    (simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff, tripleStationaryDist_def]; ring)

private lemma sum_tripleState (f : TripleState → ℝ) :
    ∑ u : TripleState, f u =
      f (.one, .one, .one) + f (.one, .one, .two) +
      f (.one, .two, .one) + f (.one, .two, .two) +
      f (.two, .one, .one) + f (.two, .one, .two) +
      f (.two, .two, .one) + f (.two, .two, .two) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hlink (g : LinkType → ℝ) : ∑ x : LinkType, g x = g .one + g .two := by
    change Finset.univ.sum g = g .one + g .two
    have huniv : (Finset.univ : Finset LinkType) = {.one, .two} := rfl
    rw [huniv, Finset.sum_pair (by decide)]
  simp only [hlink]
  ring

/-- Marginal law of each triple $(L_j, L_{j+1}, L_{j+2})$ equals `tripleStationaryDist p`. -/
theorem IsRandomPolyominoLinks.prob_triple_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {L : ℕ → Ω → LinkType}
    (hL : IsRandomPolyominoLinks P p L) (j : ℕ) (u : TripleState) :
    P.real {ω | (L j ω, L (j + 1) ω, L (j + 2) ω) = u} = tripleStationaryDist p u := by
  let v : Fin 3 → LinkType := ![u.1, u.2.1, u.2.2]
  have hset : {ω | (L j ω, L (j + 1) ω, L (j + 2) ω) = u} =
      {ω | ∀ r : Fin 3, L (j + r) ω = v r} := by
    ext ω
    simp [Fin.forall_fin_succ, Prod.ext_iff, v]
  rw [hset, hL.prob_window_eq j v, Fin.prod_univ_three]
  simp [tripleStationaryDist_def, v]

/-- One-step Markov transition relation for consecutive link triples:
$$P(Y_j = u, Y_{j+1} = v) = P(Y_j = u)\, P_{u,v}.$$ -/
theorem IsRandomPolyominoLinks.prob_triple_step_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {L : ℕ → Ω → LinkType}
    (hL : IsRandomPolyominoLinks P p L) (j : ℕ) (u v : TripleState) :
    P.real {ω | (L j ω, L (j + 1) ω, L (j + 2) ω) = u ∧
        (L (j + 1) ω, L (j + 2) ω, L (j + 3) ω) = v} =
      P.real {ω | (L j ω, L (j + 1) ω, L (j + 2) ω) = u} * tripleMarkovMatrix p u v := by
  rw [hL.prob_triple_eq j u, tripleMarkovMatrix_apply]
  split_ifs with huv
  · rcases huv with ⟨h1, h2⟩
    let w : Fin 4 → LinkType := ![u.1, u.2.1, u.2.2, v.2.2]
    have hset : {ω | (L j ω, L (j + 1) ω, L (j + 2) ω) = u ∧
        (L (j + 1) ω, L (j + 2) ω, L (j + 3) ω) = v} =
        {ω | ∀ r : Fin 4, L (j + r) ω = w r} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, Fin.val_zero,
        IsEmpty.forall_iff, and_true, Prod.ext_iff, w]
      constructor
      · rintro ⟨⟨ha, hb, hc⟩, ⟨_, _, hf⟩⟩
        exact ⟨ha, hb, hc, hf⟩
      · rintro ⟨ha, hb, hc, hf⟩
        exact ⟨⟨ha, hb, hc⟩, ⟨hb.trans h1, hc.trans h2, hf⟩⟩
    rw [hset, hL.prob_window_eq j w, Fin.prod_univ_four]
    simp [tripleStationaryDist_def, w, mul_assoc]
  · have hemp : {ω | (L j ω, L (j + 1) ω, L (j + 2) ω) = u ∧
        (L (j + 1) ω, L (j + 2) ω, L (j + 3) ω) = v} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      rcases h with ⟨hA, hB⟩
      have hb : L (j + 1) ω = u.2.1 := congrArg (fun x ↦ x.2.1) hA
      have hc : L (j + 2) ω = u.2.2 := congrArg (fun x ↦ x.2.2) hA
      have hb' : L (j + 1) ω = v.1 := congrArg Prod.fst hB
      have hc' : L (j + 2) ω = v.2.1 := congrArg (fun x ↦ x.2.1) hB
      exact huv ⟨hb.symm.trans hb', hc.symm.trans hc'⟩
    rw [hemp, measureReal_empty, mul_zero]

/-- Exact three-step transition matrix $P^3$: every row equals the stationary distribution
$\pi_3$. -/
theorem tripleMarkovMatrix_pow_three (p : ℝ) (u v : TripleState) :
    (tripleMarkovMatrix p ^ 3) u v = tripleStationaryDist p v := by
  have hp3 : tripleMarkovMatrix p ^ 3 =
      (tripleMarkovMatrix p * tripleMarkovMatrix p) * tripleMarkovMatrix p := by
    rw [pow_three, mul_assoc]
  rw [hp3, Matrix.mul_apply]
  simp only [Matrix.mul_apply, tripleMarkovMatrix_apply, sum_tripleState]
  rcases u with ⟨_ | _, _ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [tripleStationaryDist_def]

/-- Strict positivity of every entry of $P^3$ for $0 < p < 1$ (irreducibility and aperiodicity). -/
theorem tripleMarkovMatrix_pow_three_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (u v : TripleState) :
    0 < (tripleMarkovMatrix p ^ 3) u v := by
  rw [tripleMarkovMatrix_pow_three, tripleStationaryDist_def]
  have hpos (x : LinkType) : 0 < linkProb p x := by
    cases x <;> simp <;> linarith
  exact mul_pos (mul_pos (hpos _) (hpos _)) (hpos _)

/-- Stationarity of $\pi_3$: $\pi_3 P = \pi_3$. -/
theorem vecMul_tripleStationaryDist_tripleMarkovMatrix (p : ℝ) :
    Matrix.vecMul (tripleStationaryDist p) (tripleMarkovMatrix p) = tripleStationaryDist p := by
  ext v
  rw [Matrix.vecMul]
  simp only [dotProduct, tripleMarkovMatrix_apply, sum_tripleState]
  rcases v with ⟨_ | _, _ | _, _ | _⟩ <;> simp [tripleStationaryDist_def] <;> ring

/-- Stabilization at step $4$: $P^4 = P^3$. -/
theorem tripleMarkovMatrix_pow_four (p : ℝ) :
    tripleMarkovMatrix p ^ 4 = tripleMarkovMatrix p ^ 3 := by
  ext u v
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, Matrix.mul_apply]
  simp_rw [tripleMarkovMatrix_pow_three]
  change Matrix.vecMul (tripleStationaryDist p) (tripleMarkovMatrix p) v =
    tripleStationaryDist p v
  rw [vecMul_tripleStationaryDist_tripleMarkovMatrix]

/-- Stabilization for all $k \ge 3$: $P^k = P^3$. -/
theorem tripleMarkovMatrix_pow_eq_three (p : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    tripleMarkovMatrix p ^ k = tripleMarkovMatrix p ^ 3 := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [pow_succ, ih, ← pow_succ]
    exact tripleMarkovMatrix_pow_four p

/-! ### Finite-Dependence Variance Identities and Shifted-Window Strong Law -/

/-- Second moment of a centered finite sum $\sum_{j=0}^{N-1} Y_j$ of bounded $m$-dependent
random variables. -/
theorem integral_sq_sum_range_zero_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ j, Measurable (Y j)) (hY_bd : ∃ B, ∀ j ω, |Y j ω| ≤ B)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0) {m : ℕ}
    (hYY_indep : ∀ j k, m + 1 ≤ j - k ∨ m + 1 ≤ k - j → IndepFun (Y j) (Y k) P) (N : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range N, Y j ω) ^ 2 ∂P =
      (∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂P) +
        2 * (∑ r ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (N - r),
          ∫ ω, Y j ω * Y (j + r) ω ∂P) := by
  obtain ⟨B, hB⟩ := hY_bd
  have hprod_int : ∀ j k, Integrable (fun ω ↦ Y j ω * Y k ω) P := fun j k ↦
    Integrable.of_bound ((hY_meas j).mul (hY_meas k)).aestronglyMeasurable (max B 0 * max B 0)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hB j ω).trans (le_max_left B 0)) ((hB k ω).trans (le_max_left B 0))
          (abs_nonneg _) (le_max_right B 0))
  have hsq_exp : ∀ ω, (∑ j ∈ Finset.range N, Y j ω) ^ 2 =
      (∑ j ∈ Finset.range N, Y j ω ^ 2) +
        2 * (∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico (j + 1) N, Y j ω * Y k ω) := by
    intro ω
    rw [sq, Finset.sum_mul]
    have hmul_in : (∑ j ∈ Finset.range N, Y j ω * ∑ k ∈ Finset.range N, Y k ω) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, Y j ω * Y k ω :=
      Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    rw [hmul_in]
    have hsplit_j : ∀ j ∈ Finset.range N,
        (∑ k ∈ Finset.range N, Y j ω * Y k ω) =
          (∑ k ∈ Finset.range j, Y j ω * Y k ω) + Y j ω ^ 2 +
            (∑ k ∈ Finset.Ico (j + 1) N, Y j ω * Y k ω) := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hjN),
        Finset.sum_eq_sum_Ico_succ_bot hjN, sq]
      ring
    rw [Finset.sum_congr rfl hsplit_j]
    simp only [Finset.sum_add_distrib]
    have hswap : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range j, Y j ω * Y k ω) =
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.Ico (j + 1) N, Y j ω * Y k ω := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        omega
      · intro p _ q _ hpq
        rcases p with ⟨a, b⟩
        rcases q with ⟨c, d⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at hpq
        rcases hpq with ⟨rfl, rfl⟩
        rfl
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        omega
      · intro p _
        simp [mul_comm]
    rw [hswap]
    ring
  simp_rw [hsq_exp]
  rw [integral_add
    (integrable_finsetSum _ fun j _ ↦ by simpa [sq] using hprod_int j j)
    ((integrable_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun k _ ↦ hprod_int j k).const_mul 2),
    integral_finsetSum _ fun j _ ↦ by simpa [sq] using hprod_int j j,
    integral_const_mul,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k]
  congr 2
  have hshift_j : ∀ j ∈ Finset.range N,
      (∑ k ∈ Finset.Ico (j + 1) N, ∫ ω, Y j ω * Y k ω ∂P) =
        ∑ r ∈ Finset.Icc 1 m, if j < N - r then ∫ ω, Y j ω * Y (j + r) ω ∂P else 0 := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hbij : (∑ k ∈ Finset.Ico (j + 1) N, ∫ ω, Y j ω * Y k ω ∂P) =
        ∑ r ∈ Finset.Icc 1 (N - 1 - j), ∫ ω, Y j ω * Y (j + r) ω ∂P := by
      refine Finset.sum_nbij (fun k ↦ k - j) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        dsimp only at h
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
        omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr
        refine ⟨j + r, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]
          omega
        · dsimp only
          omega
      · intro k hk
        simp only [Finset.mem_Ico] at hk
        have hjk : j + (k - j) = k := by omega
        rw [hjk]
    rw [hbij]
    by_cases hrem : N - 1 - j ≤ m
    · have hsub_icc : Finset.Icc 1 m =
          Finset.Icc 1 (N - 1 - j) ∪ Finset.Icc (N - j) m := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj_icc : Disjoint (Finset.Icc 1 (N - 1 - j)) (Finset.Icc (N - j) m) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_Icc] at hr1 hr2
        omega
      rw [hsub_icc, Finset.sum_union hdisj_icc]
      have h1 : (∑ r ∈ Finset.Icc 1 (N - 1 - j),
          if j < N - r then ∫ ω, Y j ω * Y (j + r) ω ∂P else 0) =
          ∑ r ∈ Finset.Icc 1 (N - 1 - j), ∫ ω, Y j ω * Y (j + r) ω ∂P := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Finset.mem_Icc] at hr
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      have h2 : (∑ r ∈ Finset.Icc (N - j) m,
          if j < N - r then ∫ ω, Y j ω * Y (j + r) ω ∂P else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp only [Finset.mem_Icc] at hr
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [h1, h2, add_zero]
    · have hsub_icc : Finset.Icc 1 (N - 1 - j) =
          Finset.Icc 1 m ∪ Finset.Icc (m + 1) (N - 1 - j) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj_icc : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (N - 1 - j)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_Icc] at hr1 hr2
        omega
      rw [hsub_icc, Finset.sum_union hdisj_icc]
      have h1 : (∑ r ∈ Finset.Icc 1 m,
          if j < N - r then ∫ ω, Y j ω * Y (j + r) ω ∂P else 0) =
          ∑ r ∈ Finset.Icc 1 m, ∫ ω, Y j ω * Y (j + r) ω ∂P := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Finset.mem_Icc] at hr
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
      have h2 : (∑ r ∈ Finset.Icc (m + 1) (N - 1 - j), ∫ ω, Y j ω * Y (j + r) ω ∂P) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        simp only [Finset.mem_Icc] at hr
        have hind := hYY_indep j (j + r) (Or.inr (by omega))
        rw [hind.integral_fun_mul_eq_mul_integral (hY_meas j).aestronglyMeasurable
          (hY_meas (j + r)).aestronglyMeasurable, hY_mean j, zero_mul]
      rw [h1, h2, add_zero]
  simp_rw [integral_finsetSum _ fun k _ ↦ hprod_int _ k]
  rw [Finset.sum_congr rfl hshift_j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [Finset.mem_Icc] at hr
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Second moment of a centered boundary term $W_0$ plus a finite sum $\sum_{j=0}^{N-1} Y_j$
of bounded $m$-dependent random variables with $W_0 \perp Y_j$ for $j \ge m$. -/
theorem integral_sq_init_add_range_zero_mean {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W₀ : Ω → ℝ} {Y : ℕ → Ω → ℝ}
    (hW₀_meas : Measurable W₀) (hW₀_bd : ∃ B, ∀ ω, |W₀ ω| ≤ B) (hW₀_mean : ∫ ω, W₀ ω ∂P = 0)
    (hY_meas : ∀ j, Measurable (Y j)) (hY_bd : ∃ B, ∀ j ω, |Y j ω| ≤ B)
    (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    {m : ℕ} (hWY_indep : ∀ j, m ≤ j → IndepFun W₀ (Y j) P)
    (hYY_indep : ∀ j k, m + 1 ≤ j - k ∨ m + 1 ≤ k - j → IndepFun (Y j) (Y k) P)
    {N : ℕ} (hmN : m ≤ N) :
    ∫ ω, (W₀ ω + ∑ j ∈ Finset.range N, Y j ω) ^ 2 ∂P =
      (∫ ω, W₀ ω ^ 2 ∂P) +
      2 * (∑ r ∈ Finset.range m, ∫ ω, W₀ ω * Y r ω ∂P) +
      (∑ j ∈ Finset.range N, ∫ ω, Y j ω ^ 2 ∂P) +
      2 * (∑ r ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (N - r), ∫ ω, Y j ω * Y (j + r) ω ∂P) := by
  obtain ⟨B₀, hB₀⟩ := hW₀_bd
  obtain ⟨B₁, hB₁⟩ := hY_bd
  let M₀ := max B₀ 0
  let M₁ := max B₁ 0
  have hS_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range N, Y j ω) :=
    Finset.measurable_sum _ fun j _ ↦ hY_meas j
  have hW₀_sq_int : Integrable (fun ω ↦ W₀ ω ^ 2) P :=
    Integrable.of_bound (hW₀_meas.pow_const 2).aestronglyMeasurable (M₀ ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hB₀ ω).trans (le_max_left B₀ 0)) 2)
  have hWY_int : ∀ j, Integrable (fun ω ↦ W₀ ω * Y j ω) P := fun j ↦
    Integrable.of_bound (hW₀_meas.mul (hY_meas j)).aestronglyMeasurable (M₀ * M₁)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((hB₀ ω).trans (le_max_left B₀ 0)) ((hB₁ j ω).trans (le_max_left B₁ 0))
          (abs_nonneg _) (le_max_right B₀ 0))
  have hWS_int : Integrable (fun ω ↦ 2 * (W₀ ω * ∑ j ∈ Finset.range N, Y j ω)) P := by
    have heq : (fun ω ↦ 2 * (W₀ ω * ∑ j ∈ Finset.range N, Y j ω)) =
        fun ω ↦ 2 * ∑ j ∈ Finset.range N, W₀ ω * Y j ω := by
      ext ω
      rw [Finset.mul_sum]
    rw [heq]
    exact (integrable_finsetSum _ fun j _ ↦ hWY_int j).const_mul 2
  have hS_sq_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range N, Y j ω) ^ 2) P :=
    Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable (((N : ℝ) * M₁) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |∑ j ∈ Finset.range N, Y j ω|
            ≤ ∑ j ∈ Finset.range N, |Y j ω| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.range N, M₁ :=
              Finset.sum_le_sum fun j _ ↦ (hB₁ j ω).trans (le_max_left B₁ 0)
          _ = (N : ℝ) * M₁ := by simp)
  have h12 : Integrable
      (fun ω ↦ W₀ ω ^ 2 + 2 * (W₀ ω * ∑ j ∈ Finset.range N, Y j ω)) P :=
    hW₀_sq_int.add hWS_int
  have hexp : ∀ ω, (W₀ ω + ∑ j ∈ Finset.range N, Y j ω) ^ 2 =
      W₀ ω ^ 2 + 2 * (W₀ ω * ∑ j ∈ Finset.range N, Y j ω) +
        (∑ j ∈ Finset.range N, Y j ω) ^ 2 := fun ω ↦ by ring
  simp_rw [hexp]
  rw [integral_add h12 hS_sq_int, integral_add hW₀_sq_int hWS_int, integral_const_mul]
  have hcross : ∫ ω, W₀ ω * ∑ j ∈ Finset.range N, Y j ω ∂P =
      ∑ r ∈ Finset.range m, ∫ ω, W₀ ω * Y r ω ∂P := by
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ ↦ hWY_int j,
      ← Finset.sum_range_add_sum_Ico _ hmN]
    have htail : ∑ j ∈ Finset.Ico m N, ∫ ω, W₀ ω * Y j ω ∂P = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hmj : m ≤ j := (Finset.mem_Ico.mp hj).1
      rw [(hWY_indep j hmj).integral_fun_mul_eq_mul_integral hW₀_meas.aestronglyMeasurable
        (hY_meas j).aestronglyMeasurable, hW₀_mean, zero_mul]
    rw [htail, add_zero]
  rw [hcross, integral_sq_sum_range_zero_mean hY_meas ⟨B₁, hB₁⟩ hY_mean hYY_indep N]
  ring

/-- Shifted-window strong law helper: if `S N / N → μ`, then `(c₀ + S (n - k₀)) / n → μ`. -/
theorem tendsto_shifted_window_div_self (k₀ : ℕ) (c₀ μ : ℝ) (S : ℕ → ℝ)
    (hS : Tendsto (fun N : ℕ ↦ S N / (N : ℝ)) atTop (𝓝 μ))
    (f : ℕ → ℝ) (hf : ∀ n, k₀ ≤ n → f n = c₀ + S (n - k₀)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 μ) := by
  have hsub_top : Tendsto (fun n : ℕ ↦ n - k₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B + k₀, fun n hn ↦ by omega⟩
  have h1 : Tendsto (fun n : ℕ ↦ S (n - k₀) / ((n - k₀ : ℕ) : ℝ)) atTop (𝓝 μ) :=
    hS.comp hsub_top
  have hratio : Tendsto (fun n : ℕ ↦ ((n - k₀ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (k₀ : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hz : Tendsto (fun n : ℕ ↦ (k₀ : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub hz
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (k₀ + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (by omega)]
    field_simp [hn_pos.ne']
  have h2 : Tendsto (fun n : ℕ ↦ S (n - k₀) / (n : ℝ)) atTop (𝓝 μ) := by
    have hmul := h1.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k₀ + 1)] with n hn
    have hnk_ne : ((n - k₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnk_ne]
  have h0 : Tendsto (fun n : ℕ ↦ c₀ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsum := h0.add h2
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with n hn
  rw [hf n hn, add_div]

end Papers.arxiv_2405_12389
