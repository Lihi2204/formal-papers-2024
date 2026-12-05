module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Pelekis, "A binomial random
   multigraph", arXiv:2401.00543 (v1), https://arxiv.org/abs/2401.00543. Original paper copyright
   (c) 2023 Christos Pelekis, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00543.RandomHypergraph
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.GeneratingFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Degree Distributions and Hypergraph Bridges in Binomial Random Multigraphs

This module formalizes Section 3 of Christos Pelekis, *A binomial random multigraph*
(`arXiv:2401.00543v1`): Poisson–binomial and binomial laws for vertex degrees and pair
multiplicities, the compound-model
equivalence `G(n, p; ℍ_{n,q;k}) = G(n, p q; binom([n], k))` (`main.tex:540-549`), and the repaired
hypergeometric–binomial mixture law for `G(n, p; ℍ_{n,m;k})` (`main.tex:554-569`) paired with
`prop_3_4_counterexample` refuting the source statement's `Bin(W, p)` and proof's swapped
`Bin(ℓ, 2p/k) = j` at `n = 3, k = 3, m = 1, p = 1`.

## Main declarations

- `twoDivProb`, `probDivChooseTwo`, `multisetPoissonBinomial`,
  `multisetPoissonBinomial_eq_poissonBinomialMeasure`.
- `degree_binomialMultigraph`, `hasLaw_degree_binomialMultigraph`,
  `degree_binomialMultigraph_eq_poissonBinomialMeasure`,
  `hasLaw_degree_binomialMultigraph_poissonBinomialMeasure`,
  `degree_binomialMultigraph_of_isUniform`, `hasLaw_degree_binomialMultigraph_of_isUniform`,
  `binomialMultigraph_real_degree_eq_zero`, `binomialMultigraph_real_isIsolated`,
  `HypergraphM.vertexDeg_completeUniform`.
- `edgeCount_binomialMultigraph`, `pairCount_binomialMultigraph`,
  `hasLaw_pairCount_binomialMultigraph`, `edgeCount_binomialMultigraph_of_isUniform`,
  `pairCount_binomialMultigraph_of_isUniform`,
  `hasLaw_pairCount_binomialMultigraph_of_isUniform`.
- `HypergraphM.binomialRandomHypergraphMultigraph_eq_binomialMultigraph_mul`,
  `degree_binomialRandomHypergraphMultigraph`,
  `hasLaw_degree_binomialRandomHypergraphMultigraph`.
- `degree_uniformRandomHypergraphMultigraph`,
  `uniformRandomHypergraphMultigraph_real_degree_eq`, `prop_3_4_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2401.00543v1`):
  - `\label{prop:1}` (Section 3): `degree_binomialMultigraph`,
    `hasLaw_degree_binomialMultigraph`, `degree_binomialMultigraph_eq_poissonBinomialMeasure`,
    `hasLaw_degree_binomialMultigraph_poissonBinomialMeasure`.
  - `\label{cor:1}` (Section 3): `degree_binomialMultigraph_of_isUniform`,
    `hasLaw_degree_binomialMultigraph_of_isUniform`,
    `binomialMultigraph_real_degree_eq_zero`, `binomialMultigraph_real_isIsolated`.
  - `\label{prop:2}` (Section 3): `edgeCount_binomialMultigraph`,
    `pairCount_binomialMultigraph`, `hasLaw_pairCount_binomialMultigraph`.
  - `\label{cor:2}` (Section 3): `edgeCount_binomialMultigraph_of_isUniform`,
    `pairCount_binomialMultigraph_of_isUniform`,
    `hasLaw_pairCount_binomialMultigraph_of_isUniform`.
  - Proposition 3.3 (`main.tex:540-549`): `degree_binomialRandomHypergraphMultigraph`,
    `hasLaw_degree_binomialRandomHypergraphMultigraph`.
  - Proposition 3.4 (`main.tex:554-569`, repaired):
    `degree_uniformRandomHypergraphMultigraph`,
    `uniformRandomHypergraphMultigraph_real_degree_eq`, `prop_3_4_counterexample`.

## Formalization notes

See `Papers/arxiv_2401_00543/README.md` (`## Formalization Notes`) for the omitted `2 / k` factor
in the statement of Proposition 3.4 (`main.tex:557`) and the swapped `Bin(ℓ, 2p/k) = j` display
in its proof (`main.tex:566`), both verified by `prop_3_4_counterexample`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal unitInterval ProbabilityTheory

namespace Papers.arxiv_2401_00543

/-! ### 1. Canonical probability rescalings on `unitInterval` -/

/-- Rescaled probability `2 * p / k` clamped to `I = [0, 1]`. -/
noncomputable def twoDivProb (p : I) (k : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one (2 * (p : ℝ) / (k : ℝ))

/-- Definitional unfolding of `twoDivProb`. -/
lemma twoDivProb_def (p : I) (k : ℕ) :
    twoDivProb p k = Set.projIcc 0 1 zero_le_one (2 * (p : ℝ) / (k : ℝ)) := by
  unfold twoDivProb; rfl

/-- When `2 ≤ k`, `2 * p / k` lies in `[0, 1]`, so `(twoDivProb p k : ℝ) = 2 * p / k`. -/
@[simp] lemma coe_twoDivProb_of_ge (p : I) {k : ℕ} (hk : 2 ≤ k) :
    (twoDivProb p k : ℝ) = 2 * (p : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hmem : 2 * (p : ℝ) / (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) p.2.1) hk_pos.le, div_le_one_of_le₀ ?_ hk_pos.le⟩
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith [p.2.2]
  rw [twoDivProb_def]; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- Real value of `twoDivProb (p * q) k` for `2 ≤ k`: `(2 * p / k) * q`. -/
lemma coe_twoDivProb_mul (p q : I) (k : ℕ) (hk : 2 ≤ k) :
    (twoDivProb (p * q) k : ℝ) = (2 * (p : ℝ) / (k : ℝ)) * (q : ℝ) := by
  rw [coe_twoDivProb_of_ge (p * q) hk]
  change 2 * ((p : ℝ) * (q : ℝ)) / (k : ℝ) = (2 * (p : ℝ) / (k : ℝ)) * (q : ℝ); ring

/-- Multiplicativity of `twoDivProb` for `2 ≤ k`: `twoDivProb (p * q) k = twoDivProb p k * q`. -/
lemma twoDivProb_mul (p q : I) {k : ℕ} (hk : 2 ≤ k) :
    twoDivProb (p * q) k = twoDivProb p k * q := by
  apply Subtype.ext; rw [coe_twoDivProb_mul p q k hk]
  change _ = (twoDivProb p k : ℝ) * (q : ℝ); rw [coe_twoDivProb_of_ge p hk]

/-- When `k = 2`, `twoDivProb p 2 = p`. -/
@[simp] lemma twoDivProb_two (p : I) : twoDivProb p 2 = p := by
  apply Subtype.ext; rw [coe_twoDivProb_of_ge p le_rfl]; norm_num

/-- Rescaled probability `p / binom(k, 2)` clamped to `I = [0, 1]`. -/
noncomputable def probDivChooseTwo (p : I) (k : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one ((p : ℝ) / (k.choose 2 : ℝ))

/-- Definitional unfolding of `probDivChooseTwo`. -/
lemma probDivChooseTwo_def (p : I) (k : ℕ) :
    probDivChooseTwo p k = Set.projIcc 0 1 zero_le_one ((p : ℝ) / (k.choose 2 : ℝ)) := by
  unfold probDivChooseTwo; rfl

/-- When `2 ≤ k`, `p / binom(k, 2)` lies in `[0, 1]`, so
`(probDivChooseTwo p k : ℝ) = p / k.choose 2`. -/
@[simp] lemma coe_probDivChooseTwo_of_ge (p : I) {k : ℕ} (hk : 2 ≤ k) :
    (probDivChooseTwo p k : ℝ) = (p : ℝ) / (k.choose 2 : ℝ) := by
  have hc_ge : (1 : ℝ) ≤ (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hmem : (p : ℝ) / (k.choose 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg p.2.1 (by positivity), div_le_one_of_le₀ (p.2.2.trans hc_ge) (by positivity)⟩
  rw [probDivChooseTwo_def]; exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- When `k = 2`, `probDivChooseTwo p 2 = p`. -/
@[simp] lemma probDivChooseTwo_two (p : I) : probDivChooseTwo p 2 = p := by
  apply Subtype.ext; rw [coe_probDivChooseTwo_of_ge p le_rfl]; norm_num

private lemma sub_one_div_choose_two {k : ℕ} (hk : 2 ≤ k) :
    ((k - 1 : ℕ) : ℝ) / (k.choose 2 : ℝ) = 2 / (k : ℝ) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hc0 : (k.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hnat : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hreal : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [div_eq_div_iff hc0 hk0]; linarith

/-! ### 2. Permutation-invariant Poisson–binomial law on `Multiset I` -/

private lemma prod_get_eq_prod_map {α M : Type*} [CommMonoid M] (L : List α) (f : α → M) :
    (∏ i : Fin L.length, f (L.get i)) = (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L _ =>
    simp [Fin.prod_univ_succ]

private lemma poissonBinomialMeasure_get_perm {L₁ L₂ : List I} (hperm : L₁.Perm L₂) :
    TauCeti.Probability.poissonBinomialMeasure (fun i : Fin L₁.length ↦ L₁.get i) =
      TauCeti.Probability.poissonBinomialMeasure (fun i : Fin L₂.length ↦ L₂.get i) := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  simp only [TauCeti.Probability.pgf_poissonBinomialMeasure]
  rw [prod_get_eq_prod_map L₁ (fun q : I ↦ 1 - (q : ℝ) + (q : ℝ) * z),
    prod_get_eq_prod_map L₂ (fun q : I ↦ 1 - (q : ℝ) + (q : ℝ) * z)]
  exact (hperm.map _).prod_eq

/-- Permutation-invariant Poisson–binomial distribution associated to a `Multiset I` of success
probabilities. -/
noncomputable def multisetPoissonBinomial (ps : Multiset I) : Measure ℕ :=
  Quotient.liftOn ps
    (fun L ↦ TauCeti.Probability.poissonBinomialMeasure (fun i : Fin L.length ↦ L.get i))
    (fun _ _ hperm ↦ poissonBinomialMeasure_get_perm hperm)

/-- Evaluation of `multisetPoissonBinomial` on a list cast to `Multiset I`. -/
lemma multisetPoissonBinomial_coe (L : List I) :
    multisetPoissonBinomial (L : Multiset I) =
      TauCeti.Probability.poissonBinomialMeasure (fun i : Fin L.length ↦ L.get i) := by
  unfold multisetPoissonBinomial; rfl

/-- `multisetPoissonBinomial ps` is a probability measure for every `ps : Multiset I`. -/
instance isProbabilityMeasure_multisetPoissonBinomial (ps : Multiset I) :
    IsProbabilityMeasure (multisetPoissonBinomial ps) := by
  induction ps using Quot.ind with
  | _ L =>
    change IsProbabilityMeasure (multisetPoissonBinomial (L : Multiset I))
    rw [multisetPoissonBinomial_coe]
    exact TauCeti.Probability.isProbabilityMeasure_poissonBinomialMeasure _

/-- Probability-generating function of `multisetPoissonBinomial ps`. -/
@[simp] lemma pgf_multisetPoissonBinomial (ps : Multiset I) (z : ℝ) :
    TauCeti.Probability.pgf id (multisetPoissonBinomial ps) z =
      (ps.map fun q : I ↦ 1 - (q : ℝ) + (q : ℝ) * z).prod := by
  induction ps using Quot.ind with
  | _ L =>
    change TauCeti.Probability.pgf id (multisetPoissonBinomial (L : Multiset I)) z =
      ((L : Multiset I).map fun q : I ↦ 1 - (q : ℝ) + (q : ℝ) * z).prod
    rw [multisetPoissonBinomial_coe, TauCeti.Probability.pgf_poissonBinomialMeasure,
      prod_get_eq_prod_map L (fun q : I ↦ 1 - (q : ℝ) + (q : ℝ) * z)]; rfl

/-- `multisetPoissonBinomial 0 = Measure.dirac 0`. -/
@[simp] lemma multisetPoissonBinomial_zero : multisetPoissonBinomial 0 = Measure.dirac 0 := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  rw [pgf_multisetPoissonBinomial, TauCeti.Probability.pgf_def]; simp

/-- Cons recursion for `multisetPoissonBinomial`: adjoining `q` convolves with `Ber(1, 0, q)`. -/
lemma multisetPoissonBinomial_cons (q : I) (ps : Multiset I) :
    multisetPoissonBinomial (q ::ₘ ps) =
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 q) ∗ multisetPoissonBinomial ps := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z hz
  rw [Measure.pgf_conv_of_abs_le_one _ _ (abs_le.mpr ⟨hz.1.le, hz.2.le⟩),
    pgf_multisetPoissonBinomial, pgf_multisetPoissonBinomial,
    TauCeti.Probability.pgf_bernoulliMeasure, Multiset.map_cons, Multiset.prod_cons]

/-- Additivity of `multisetPoissonBinomial` under multiset addition. -/
lemma multisetPoissonBinomial_add (ps₁ ps₂ : Multiset I) :
    multisetPoissonBinomial (ps₁ + ps₂) =
      multisetPoissonBinomial ps₁ ∗ multisetPoissonBinomial ps₂ := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z hz
  rw [Measure.pgf_conv_of_abs_le_one _ _ (abs_le.mpr ⟨hz.1.le, hz.2.le⟩),
    pgf_multisetPoissonBinomial, pgf_multisetPoissonBinomial, pgf_multisetPoissonBinomial,
    Multiset.map_add, Multiset.prod_add]

/-- Equal success probabilities recover the binomial distribution `ProbabilityTheory.binomial`. -/
@[simp] lemma multisetPoissonBinomial_replicate (m : ℕ) (q : I) :
    multisetPoissonBinomial (Multiset.replicate m q) = ProbabilityTheory.binomial m q := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  rw [pgf_multisetPoissonBinomial, TauCeti.Probability.pgf_binomial, Multiset.map_replicate,
    Multiset.prod_replicate]

/-- Bridge from `multisetPoissonBinomial` on `Finset.univ.val.map p` to
`TauCeti.Probability.poissonBinomialMeasure p`. -/
lemma multisetPoissonBinomial_map_univ {ι : Type*} [Fintype ι] (p : ι → I) :
    multisetPoissonBinomial (Finset.univ.val.map p) =
      TauCeti.Probability.poissonBinomialMeasure p := by
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  rw [pgf_multisetPoissonBinomial, TauCeti.Probability.pgf_poissonBinomialMeasure,
    Multiset.map_map]; rfl

/-- Bridge from `multisetPoissonBinomial ps` to `TauCeti.Probability.poissonBinomialMeasure p`
for any finite indexing `p : ι → I` realizing `ps`. -/
lemma multisetPoissonBinomial_eq_poissonBinomialMeasure {ι : Type*} [Fintype ι] (p : ι → I)
    {ps : Multiset I} (hps : Finset.univ.val.map p = ps) :
    multisetPoissonBinomial ps = TauCeti.Probability.poissonBinomialMeasure p := by
  rw [← hps, multisetPoissonBinomial_map_univ]

/-! ### 3. Vertex degrees and pair multiplicities (Propositions 3.1–3.2, Corollaries 3.1–3.2) -/

local instance instDiscreteMeasurableSpaceProdMultigraph (n : ℕ) :
    DiscreteMeasurableSpace (Multigraph n × Multigraph n) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

local instance instDiscreteMeasurableSpaceProdNat : DiscreteMeasurableSpace (ℕ × ℕ) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

/-- File-local `Fintype` instance on `TauCeti.UniformHypergraph k (Fin n)`. -/
noncomputable local instance instFintypeUniformHypergraphDeg (k n : ℕ) :
    Fintype (TauCeti.UniformHypergraph k (Fin n)) :=
  Fintype.ofInjective TauCeti.UniformHypergraph.edges
    (fun _ _ h ↦ TauCeti.UniformHypergraph.ext h)

local instance instDiscreteMeasurableSpaceUniformHypergraphDeg (k n : ℕ) :
    DiscreteMeasurableSpace (TauCeti.UniformHypergraph k (Fin n)) :=
  MeasurableSingletonClass.toDiscreteMeasurableSpace

/-- Pushforward of `HypergraphM.multigraphConv μ ν` under an additive statistic
`φ : Multigraph n → ℕ` equals the additive convolution `(μ.map φ) ∗ (ν.map φ)`. -/
lemma map_add_multigraphConv {n : ℕ} (μ ν : Measure (Multigraph n)) [SFinite ν]
    (φ : Multigraph n → ℕ) (hφ : ∀ G₁ G₂, φ (G₁ + G₂) = φ G₁ + φ G₂) :
    (HypergraphM.multigraphConv μ ν).map φ = (μ.map φ) ∗ (ν.map φ) := by
  rw [HypergraphM.multigraphConv_def, Measure.conv,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomp : φ ∘ (fun x : Multigraph n × Multigraph n ↦ x.1 + x.2) =
      (fun y : ℕ × ℕ ↦ y.1 + y.2) ∘ Prod.map φ φ := funext fun ⟨G₁, G₂⟩ ↦ hφ G₁ G₂
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    ← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]

private lemma pgf_map_hyperedgeTrialLaw {n : ℕ} (p : I) {H : Finset (Fin n)} (hH : 2 ≤ H.card)
    (φ : Multigraph n → ℕ) (h0 : φ (Multigraph.empty n) = 0) (z : ℝ) :
    TauCeti.Probability.pgf id ((HypergraphM.hyperedgeTrialLaw p H).map φ) z =
      1 - (p : ℝ) + ((p : ℝ) / (H.card.choose 2 : ℝ)) *
        ∑ e ∈ HypergraphM.doubletons H, z ^ (φ (Multigraph.singleEdge e)) := by
  have := HypergraphM.isProbabilityMeasure_hyperedgeTrialLaw p hH
  have hsm (c : ℝ≥0∞) (hc : c ≠ ⊤) (G : Multigraph n) :
      Integrable (fun x : Multigraph n ↦ z ^ φ x) (c • Measure.dirac G) :=
    (integrable_dirac eNorm_lt_top).smul_measure hc
  have hint (e : EdgePair n) :
      Integrable (fun G : Multigraph n ↦ z ^ φ G) (HypergraphM.pairTrialLaw p e) :=
    HypergraphM.pairTrialLaw_def p e ▸
      (hsm _ ENNReal.ofReal_ne_top _).add_measure (hsm _ ENNReal.ofReal_ne_top _)
  rw [TauCeti.Probability.pgf_map Measurable.of_discrete.aemeasurable,
    TauCeti.Probability.pgf_def, HypergraphM.hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    HypergraphM.card_doubletons, smul_eq_mul, integral_finsetSum_measure (fun e _ ↦ hint e)]
  have hpair (e : EdgePair n) :
      ∫ G, z ^ (φ G) ∂(HypergraphM.pairTrialLaw p e) =
        (1 - (p : ℝ)) + (p : ℝ) * z ^ (φ (Multigraph.singleEdge e)) := by
    rw [HypergraphM.pairTrialLaw_def,
      integral_add_measure (hsm _ ENNReal.ofReal_ne_top _) (hsm _ ENNReal.ofReal_ne_top _),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2), ENNReal.toReal_ofReal p.2.1,
      smul_eq_mul, smul_eq_mul, h0, pow_zero, mul_one]
  simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    HypergraphM.card_doubletons, ← Finset.mul_sum]
  have hc0 : (H.card.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hH).ne'
  field_simp

private lemma card_doubletons_filter_mem {n : ℕ} {H : Finset (Fin n)} {v : Fin n} (hv : v ∈ H) :
    ((HypergraphM.doubletons H).filter (fun e ↦ v ∈ e.1)).card = H.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem hv]
  refine (Finset.card_bij
    (fun w hw ↦ EdgePair.mk' (Finset.ne_of_mem_erase hw).symm) ?_ ?_ ?_).symm
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(HypergraphM.mk'_mem_doubletons H _).mpr
      ⟨hv, Finset.erase_subset _ _ hw⟩, by simp⟩
  · intro w₁ hw₁ w₂ _ heq
    have hmem : w₁ ∈ ({v, w₂} : Finset (Fin n)) :=
      (by simpa using congrArg EdgePair.toFinset heq :
        ({v, w₁} : Finset (Fin n)) = {v, w₂}) ▸ (by simp)
    exact (Finset.mem_singleton.mp
      ((Finset.mem_insert.mp hmem).resolve_left (Finset.ne_of_mem_erase hw₁)))
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨he_dbl, hv_mem⟩
    have hv_to : v ∈ e.toFinset := (EdgePair.mem_toFinset e v).mpr hv_mem
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem hv_to, e.card_toFinset])
    have hw_erase : w ∈ e.toFinset.erase v := by rw [hw_eq]; simp
    refine ⟨w, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw_erase,
      (HypergraphM.mem_doubletons H e).mp he_dbl (Finset.erase_subset _ _ hw_erase)⟩, ?_⟩
    apply EdgePair.toFinset_injective
    rw [EdgePair.toFinset_mk', ← hw_eq, Finset.insert_erase hv_to]

private lemma map_hyperedgeTrialLaw_degree {n : ℕ} (p : I) {H : Finset (Fin n)} (hH : 2 ≤ H.card)
    (v : Fin n) :
    (HypergraphM.hyperedgeTrialLaw p H).map (fun G ↦ G.degree v) =
      if v ∈ H then ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 (twoDivProb p H.card)
      else Measure.dirac 0 := by
  classical
  have := HypergraphM.isProbabilityMeasure_hyperedgeTrialLaw p hH
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  rw [pgf_map_hyperedgeTrialLaw p hH (fun G ↦ G.degree v) (Multigraph.degree_empty n v)]
  simp_rw [Multigraph.degree_singleEdge]
  have hc0 : (H.card.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hH).ne'
  split_ifs with hv
  · rw [TauCeti.Probability.pgf_bernoulliMeasure, coe_twoDivProb_of_ge p hH,
      ← Finset.sum_filter_add_sum_filter_not (HypergraphM.doubletons H) (fun e ↦ v ∈ e.1)]
    have h1 : ∑ e ∈ (HypergraphM.doubletons H).filter (fun e ↦ v ∈ e.1),
        (z ^ if v ∈ e.1 then 1 else 0) = ((H.card - 1 : ℕ) : ℝ) * z := by
      rw [Finset.sum_eq_card_nsmul (b := z) fun e he ↦ by simp [(Finset.mem_filter.mp he).2],
        card_doubletons_filter_mem hv, nsmul_eq_mul]
    have h2 : ∑ e ∈ (HypergraphM.doubletons H).filter (fun e ↦ ¬ v ∈ e.1),
        (z ^ if v ∈ e.1 then 1 else 0) =
        ((H.card.choose 2 : ℝ) - ((H.card - 1 : ℕ) : ℝ)) := by
      have hsplit : ((HypergraphM.doubletons H).filter (fun e ↦ v ∈ e.1)).card +
          ((HypergraphM.doubletons H).filter (fun e ↦ ¬ v ∈ e.1)).card =
          (HypergraphM.doubletons H).card :=
        Finset.card_filter_add_card_filter_not (fun e : EdgePair n ↦ v ∈ e.1)
      rw [card_doubletons_filter_mem hv, HypergraphM.card_doubletons] at hsplit
      have hreal : ((H.card - 1 : ℕ) : ℝ) +
          (((HypergraphM.doubletons H).filter (fun e ↦ ¬ v ∈ e.1)).card : ℝ) =
          (H.card.choose 2 : ℝ) := by exact_mod_cast hsplit
      rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ))
          fun e he ↦ by simp [(Finset.mem_filter.mp he).2], nsmul_eq_mul, mul_one]; linarith
    have hratio := sub_one_div_choose_two hH
    rw [h1, h2, show 1 - (p : ℝ) + ((p : ℝ) / (H.card.choose 2 : ℝ)) *
        (((H.card - 1 : ℕ) : ℝ) * z + ((H.card.choose 2 : ℝ) - ((H.card - 1 : ℕ) : ℝ))) =
      1 - (p : ℝ) * (((H.card - 1 : ℕ) : ℝ) / (H.card.choose 2 : ℝ)) +
        ((p : ℝ) * (((H.card - 1 : ℕ) : ℝ) / (H.card.choose 2 : ℝ))) * z by
      field_simp; ring, hratio]; ring
  · rw [TauCeti.Probability.pgf_def]
    have hsum : ∑ e ∈ HypergraphM.doubletons H, (z ^ if v ∈ e.1 then 1 else 0) =
        (H.card.choose 2 : ℝ) := by
      have hne : ∀ e ∈ HypergraphM.doubletons H, v ∉ e.1 := fun e he hmem ↦
        hv ((HypergraphM.mem_doubletons H e).mp he ((EdgePair.mem_toFinset e v).mpr hmem))
      rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun e he ↦ by simp [hne e he],
        nsmul_eq_mul, mul_one, HypergraphM.card_doubletons]
    rw [hsum, div_mul_cancel₀ _ hc0]; simp

private lemma map_binomialMultigraph_of_trial {n : ℕ} (p : I) (ℋ : HypergraphM n)
    (φ : Multigraph n → ℕ) (h0 : φ (Multigraph.empty n) = 0)
    (hadd : ∀ G₁ G₂, φ (G₁ + G₂) = φ G₁ + φ G₂)
    (P : Finset (Fin n) → Prop) [DecidablePred P] (f : Finset (Fin n) → I)
    (htrial : ∀ H : Finset (Fin n), 2 ≤ H.card →
      (HypergraphM.hyperedgeTrialLaw p H).map φ =
        if P H then ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 (f H) else Measure.dirac 0) :
    (HypergraphM.binomialMultigraph p ℋ).map φ =
      multisetPoissonBinomial ((ℋ.edges.filter P).map f) := by
  rcases ℋ with ⟨E, hE⟩
  induction E using Multiset.induction with
  | empty =>
    rw [show (⟨0, hE⟩ : HypergraphM n) = HypergraphM.empty n from rfl,
      HypergraphM.binomialMultigraph_empty, Measure.map_dirac' Measurable.of_discrete, h0]
    simp
  | cons H E ih =>
    have hH : 2 ≤ H.card := hE H (Multiset.mem_cons_self _ _)
    have hE' : ∀ H' ∈ E, 2 ≤ H'.card := fun H' hH' ↦ hE H' (Multiset.mem_cons_of_mem hH')
    have := HypergraphM.isProbabilityMeasure_hyperedgeTrialLaw p hH
    rw [show (⟨H ::ₘ E, hE⟩ : HypergraphM n) = (⟨E, hE'⟩ : HypergraphM n).cons H hH from rfl,
      HypergraphM.binomialMultigraph_cons, map_add_multigraphConv _ _ φ hadd, htrial H hH, ih hE']
    change _ = multisetPoissonBinomial (((H ::ₘ E).filter P).map f)
    rw [Multiset.filter_cons]
    by_cases hP : P H <;> simp [hP, multisetPoissonBinomial_cons, Measure.dirac_zero_conv]

/-- For any multi-hypergraph `ℋ : HypergraphM n`, `p : I`, and vertex `v : Fin n`, the degree
`G.degree v` under `G ~ G(n, p; ℋ)` follows the Poisson–binomial distribution with parameters
`{2 * p / |H| : H ∈ ℋ, v ∈ H}` (represented by `twoDivProb p H.card`). -/
theorem degree_binomialMultigraph {n : ℕ} (p : I) (ℋ : HypergraphM n) (v : Fin n) :
    (HypergraphM.binomialMultigraph p ℋ).map (fun G ↦ G.degree v) =
      multisetPoissonBinomial ((ℋ.edges.filter (v ∈ ·)).map fun H ↦ twoDivProb p H.card) :=
  map_binomialMultigraph_of_trial p ℋ (fun G ↦ G.degree v) (Multigraph.degree_empty n v)
    (fun G₁ G₂ ↦ Multigraph.degree_add G₁ G₂ v) (v ∈ ·) (fun H ↦ twoDivProb p H.card)
    fun _ hH ↦ map_hyperedgeTrialLaw_degree p hH v

/-- `HasLaw` form of `degree_binomialMultigraph`: `G.degree v` under `G(n, p; ℋ)` has the
multiset Poisson–binomial law `multisetPoissonBinomial`. -/
theorem hasLaw_degree_binomialMultigraph {n : ℕ} (p : I) (ℋ : HypergraphM n) (v : Fin n) :
    HasLaw (fun G : Multigraph n ↦ G.degree v)
      (multisetPoissonBinomial ((ℋ.edges.filter (v ∈ ·)).map fun H ↦ twoDivProb p H.card))
      (HypergraphM.binomialMultigraph p ℋ) :=
  ⟨Measurable.of_discrete.aemeasurable, degree_binomialMultigraph p ℋ v⟩

/-- `TauCeti.Probability.poissonBinomialMeasure` form of the vertex-degree law for any finite
indexing `q : ι → I` realizing `{twoDivProb p H.card : H ∈ ℋ, v ∈ H}`. -/
theorem degree_binomialMultigraph_eq_poissonBinomialMeasure {n : ℕ} (p : I) (ℋ : HypergraphM n)
    (v : Fin n) {ι : Type*} [Fintype ι] (q : ι → I)
    (hq : Finset.univ.val.map q = (ℋ.edges.filter (v ∈ ·)).map fun H ↦ twoDivProb p H.card) :
    (HypergraphM.binomialMultigraph p ℋ).map (fun G ↦ G.degree v) =
      TauCeti.Probability.poissonBinomialMeasure q := by
  rw [degree_binomialMultigraph, multisetPoissonBinomial_eq_poissonBinomialMeasure q hq]

/-- `HasLaw` form of `degree_binomialMultigraph_eq_poissonBinomialMeasure` using
`TauCeti.Probability.poissonBinomialMeasure`. -/
theorem hasLaw_degree_binomialMultigraph_poissonBinomialMeasure {n : ℕ} (p : I)
    (ℋ : HypergraphM n) (v : Fin n) {ι : Type*} [Fintype ι] (q : ι → I)
    (hq : Finset.univ.val.map q = (ℋ.edges.filter (v ∈ ·)).map fun H ↦ twoDivProb p H.card) :
    HasLaw (fun G : Multigraph n ↦ G.degree v) (TauCeti.Probability.poissonBinomialMeasure q)
      (HypergraphM.binomialMultigraph p ℋ) :=
  ⟨Measurable.of_discrete.aemeasurable,
    degree_binomialMultigraph_eq_poissonBinomialMeasure p ℋ v q hq⟩

private lemma map_filter_of_isUniform {n k : ℕ} {ℋ : HypergraphM n} (hU : ℋ.IsUniform k)
    (P : Finset (Fin n) → Prop) [DecidablePred P] (f : ℕ → I) :
    ((ℋ.edges.filter P).map fun H ↦ f H.card) =
      Multiset.replicate (ℋ.edges.filter P).card (f k) := by
  refine Multiset.eq_replicate.mpr ⟨by simp, fun q hq ↦ ?_⟩
  rcases Multiset.mem_map.mp hq with ⟨H, hH, rfl⟩
  rw [(HypergraphM.isUniform_iff ℋ k).mp hU H (Multiset.mem_filter.mp hH).1]

/-- For a `k`-uniform hypergraph `ℋ`, the degree of vertex `v` in `G ~ G(n, p; ℋ)` is distributed
as `Bin(deg_ℋ(v), twoDivProb p k)` (where `twoDivProb p k = 2p / k` whenever `k ≥ 2`). -/
theorem degree_binomialMultigraph_of_isUniform {n k : ℕ} (p : I)
    {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) (v : Fin n) :
    (HypergraphM.binomialMultigraph p ℋ).map (fun G ↦ G.degree v) =
      ProbabilityTheory.binomial (ℋ.vertexDeg v) (twoDivProb p k) := by
  rw [degree_binomialMultigraph, HypergraphM.vertexDeg_def,
    map_filter_of_isUniform hU (v ∈ ·) (twoDivProb p), multisetPoissonBinomial_replicate]

/-- `HasLaw` form of the binomial vertex-degree distribution for `k`-uniform hypergraphs. -/
theorem hasLaw_degree_binomialMultigraph_of_isUniform {n k : ℕ} (p : I)
    {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) (v : Fin n) :
    HasLaw (fun G : Multigraph n ↦ G.degree v)
      (ProbabilityTheory.binomial (ℋ.vertexDeg v) (twoDivProb p k))
      (HypergraphM.binomialMultigraph p ℋ) :=
  ⟨Measurable.of_discrete.aemeasurable, degree_binomialMultigraph_of_isUniform p hU v⟩

/-- Exact probability that `G.degree v = 0` under `G ~ G(n, p; ℋ)` for `k`-uniform `ℋ`
(`k ≥ 2`): `(1 - 2p / k) ^ deg_ℋ(v)`. -/
theorem binomialMultigraph_real_degree_eq_zero {n k : ℕ} (hk : 2 ≤ k) (p : I)
    {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) (v : Fin n) :
    (HypergraphM.binomialMultigraph p ℋ).real {G | G.degree v = 0} =
      (1 - 2 * (p : ℝ) / (k : ℝ)) ^ (ℋ.vertexDeg v) := by
  have hpre : {G : Multigraph n | G.degree v = 0} = (fun G ↦ G.degree v) ⁻¹' {0} := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
    degree_binomialMultigraph_of_isUniform p hU v, ← measureReal_def,
    ProbabilityTheory.binomial_real_zero, coe_twoDivProb_of_ge p hk]

/-- Exact probability that vertex `v` is isolated in `G ~ G(n, p; ℋ)` for `k`-uniform `ℋ`
(`k ≥ 2`): `(1 - 2p / k) ^ deg_ℋ(v)`. -/
theorem binomialMultigraph_real_isIsolated {n k : ℕ} (hk : 2 ≤ k) (p : I)
    {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) (v : Fin n) :
    (HypergraphM.binomialMultigraph p ℋ).real {G | G.IsIsolated v} =
      (1 - 2 * (p : ℝ) / (k : ℝ)) ^ (ℋ.vertexDeg v) := by
  simpa [Multigraph.isIsolated_iff] using binomialMultigraph_real_degree_eq_zero hk p hU v

namespace HypergraphM

/-- In the complete `k`-uniform hypergraph `completeUniform n k hk` (`2 ≤ k`), every vertex
`v : Fin n` has degree `(n - 1).choose (k - 1)`. -/
lemma vertexDeg_completeUniform {n k : ℕ} (hk : 2 ≤ k) (v : Fin n) :
    (completeUniform n k hk).vertexDeg v = (n - 1).choose (k - 1) := by
  classical
  rw [vertexDeg_def, completeUniform_def, ofFinset_edges, ← Finset.filter_val, Finset.card_val]
  let U : Finset (Fin n) := Finset.univ.erase v
  have hUcard : U.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rw [← hUcard, ← Finset.card_powersetCard (k - 1) U]
  refine Finset.card_bij (fun H _ ↦ H.erase v)
    (fun H hH ↦ let ⟨hp, hv⟩ := Finset.mem_filter.mp hH; Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase v (Finset.subset_univ H),
        by rw [Finset.card_erase_of_mem hv, (Finset.mem_powersetCard.mp hp).2]⟩)
    (fun H₁ h₁ H₂ h₂ heq ↦ by
      rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq])
    (fun S hS ↦ by
      rcases Finset.mem_powersetCard.mp hS with ⟨hSU, hSc⟩
      have hvS : v ∉ S := fun hc ↦ Finset.notMem_erase v Finset.univ (hSU hc)
      refine ⟨insert v S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hvS, hSc]; omega⟩,
        Finset.mem_insert_self v S⟩, Finset.erase_insert hvS⟩)

end HypergraphM

private lemma map_hyperedgeTrialLaw_eval {n : ℕ} (p : I) {H : Finset (Fin n)} (hH : 2 ≤ H.card)
    (e₀ : EdgePair n) :
    (HypergraphM.hyperedgeTrialLaw p H).map (fun G ↦ G e₀) =
      if e₀.toFinset ⊆ H
      then ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 (probDivChooseTwo p H.card)
      else Measure.dirac 0 := by
  classical
  have := HypergraphM.isProbabilityMeasure_hyperedgeTrialLaw p hH
  apply TauCeti.Probability.measure_eq_of_pgf_eqOn; intro z _
  rw [pgf_map_hyperedgeTrialLaw p hH (fun G ↦ G e₀) (Multigraph.empty_apply n e₀)]
  simp_rw [Multigraph.singleEdge_apply]
  have hc0 : (H.card.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hH).ne'
  split_ifs with he
  · rw [TauCeti.Probability.pgf_bernoulliMeasure, coe_probDivChooseTwo_of_ge p hH]
    have he_mem : e₀ ∈ HypergraphM.doubletons H := (HypergraphM.mem_doubletons H e₀).mpr he
    have hsum : (∑ e ∈ HypergraphM.doubletons H, (z ^ if e₀ = e then 1 else 0)) =
        z + ((H.card.choose 2 : ℝ) - 1) := by
      rw [← Finset.add_sum_erase _ _ he_mem]; simp only [↓reduceIte, pow_one]
      rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ))
          fun e he' ↦ by simp [Ne.symm (Finset.ne_of_mem_erase he')],
        nsmul_eq_mul, mul_one, Finset.card_erase_of_mem he_mem,
        HypergraphM.card_doubletons, Nat.cast_sub (Nat.choose_pos hH), Nat.cast_one]
    rw [hsum]; field_simp; ring
  · rw [TauCeti.Probability.pgf_def]
    have hsum : ∑ e ∈ HypergraphM.doubletons H, (z ^ if e₀ = e then 1 else 0) =
        (H.card.choose 2 : ℝ) := by
      have hne : ∀ e ∈ HypergraphM.doubletons H, e₀ ≠ e := fun e he' h ↦
        he ((HypergraphM.mem_doubletons H e₀).mp (h ▸ he'))
      rw [Finset.sum_eq_card_nsmul (b := (1 : ℝ)) fun e he' ↦ by simp [hne e he'],
        nsmul_eq_mul, mul_one, HypergraphM.card_doubletons]
    rw [hsum, div_mul_cancel₀ _ hc0]; simp

/-- For any multi-hypergraph `ℋ : HypergraphM n`, `p : I`, and vertex pair `e : EdgePair n`,
the multiplicity `G e` under `G ~ G(n, p; ℋ)` follows the Poisson–binomial distribution with
parameters `{p / binom(|H|, 2) : H ∈ ℋ, e.toFinset ⊆ H}` (represented by
`probDivChooseTwo p H.card`). -/
theorem edgeCount_binomialMultigraph {n : ℕ} (p : I) (ℋ : HypergraphM n) (e : EdgePair n) :
    (HypergraphM.binomialMultigraph p ℋ).map (fun G ↦ G e) =
      multisetPoissonBinomial
        ((ℋ.edges.filter (fun H ↦ e.toFinset ⊆ H)).map fun H ↦ probDivChooseTwo p H.card) :=
  map_binomialMultigraph_of_trial p ℋ (fun G ↦ G e) (Multigraph.empty_apply n e)
    (fun G₁ G₂ ↦ Pi.add_apply G₁ G₂ e) (fun H ↦ e.toFinset ⊆ H)
    (fun H ↦ probDivChooseTwo p H.card) fun _ hH ↦ map_hyperedgeTrialLaw_eval p hH e

/-- For distinct vertices `u ≠ v`, the number of edges between `u` and `v` in `G ~ G(n, p; ℋ)`
is Poisson–binomial with parameters `{probDivChooseTwo p H.card : H ∈ ℋ, {u, v} ⊆ H}`. -/
theorem pairCount_binomialMultigraph {n : ℕ} (p : I) (ℋ : HypergraphM n)
    {u v : Fin n} (huv : u ≠ v) :
    (HypergraphM.binomialMultigraph p ℋ).map (fun G ↦ G (EdgePair.mk' huv)) =
      multisetPoissonBinomial
        ((ℋ.edges.filter (fun H ↦ {u, v} ⊆ H)).map fun H ↦ probDivChooseTwo p H.card) := by
  simpa [EdgePair.toFinset_mk'] using edgeCount_binomialMultigraph p ℋ (EdgePair.mk' huv)

/-- `HasLaw` form of `pairCount_binomialMultigraph`. -/
theorem hasLaw_pairCount_binomialMultigraph {n : ℕ} (p : I) (ℋ : HypergraphM n)
    {u v : Fin n} (huv : u ≠ v) :
    HasLaw (fun G : Multigraph n ↦ G (EdgePair.mk' huv))
      (multisetPoissonBinomial
        ((ℋ.edges.filter (fun H ↦ {u, v} ⊆ H)).map fun H ↦ probDivChooseTwo p H.card))
      (HypergraphM.binomialMultigraph p ℋ) :=
  ⟨Measurable.of_discrete.aemeasurable, pairCount_binomialMultigraph p ℋ huv⟩

/-- For a `k`-uniform hypergraph `ℋ` and `e : EdgePair n`, the multiplicity `G e` in
`G ~ G(n, p; ℋ)` is distributed as `Bin(deg_ℋ(e), probDivChooseTwo p k)` (where
`probDivChooseTwo p k = p / binom(k, 2)` whenever `k ≥ 2`). -/
theorem edgeCount_binomialMultigraph_of_isUniform {n k : ℕ} (p : I)
    {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) (e : EdgePair n) :
    (HypergraphM.binomialMultigraph p ℋ).map (fun G ↦ G e) =
      ProbabilityTheory.binomial (ℋ.subsetDeg e.toFinset) (probDivChooseTwo p k) := by
  rw [edgeCount_binomialMultigraph, HypergraphM.subsetDeg_def,
    map_filter_of_isUniform hU (fun H ↦ e.toFinset ⊆ H) (probDivChooseTwo p),
    multisetPoissonBinomial_replicate]

/-- For a `k`-uniform hypergraph `ℋ` and distinct vertices `u ≠ v`, the number of edges between
`u` and `v` in `G ~ G(n, p; ℋ)` is distributed as `Bin(deg_ℋ({u, v}), probDivChooseTwo p k)`
(which equals `p / binom(k, 2)` when `k ≥ 2`). -/
theorem pairCount_binomialMultigraph_of_isUniform {n k : ℕ} (p : I)
    {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) {u v : Fin n} (huv : u ≠ v) :
    (HypergraphM.binomialMultigraph p ℋ).map (fun G ↦ G (EdgePair.mk' huv)) =
      ProbabilityTheory.binomial (ℋ.subsetDeg {u, v}) (probDivChooseTwo p k) := by
  simpa [EdgePair.toFinset_mk'] using
    edgeCount_binomialMultigraph_of_isUniform p hU (EdgePair.mk' huv)

/-- `HasLaw` form of the binomial pair-multiplicity law for `k`-uniform hypergraphs. -/
theorem hasLaw_pairCount_binomialMultigraph_of_isUniform {n k : ℕ} (p : I)
    {ℋ : HypergraphM n} (hU : ℋ.IsUniform k) {u v : Fin n} (huv : u ≠ v) :
    HasLaw (fun G : Multigraph n ↦ G (EdgePair.mk' huv))
      (ProbabilityTheory.binomial (ℋ.subsetDeg {u, v}) (probDivChooseTwo p k))
      (HypergraphM.binomialMultigraph p ℋ) :=
  ⟨Measurable.of_discrete.aemeasurable, pairCount_binomialMultigraph_of_isUniform p hU huv⟩

/-! ### 4. Compound binomial hypergraph bridge and Proposition 3.3 -/

namespace HypergraphM

private lemma hyperedgeTrialLaw_convex_eq_mul {n : ℕ} (p q : I) {H : Finset (Fin n)}
    (hH : 2 ≤ H.card) :
    (ENNReal.ofReal (1 - (q : ℝ))) • Measure.dirac (Multigraph.empty n) +
        (ENNReal.ofReal (q : ℝ)) • hyperedgeTrialLaw p H =
      hyperedgeTrialLaw (p * q) H := by
  have hmul : (ENNReal.ofReal (q : ℝ)) * (ENNReal.ofReal (p : ℝ)) =
      ENNReal.ofReal ((p * q : I) : ℝ) := by
    rw [← ENNReal.ofReal_mul q.2.1]; congr 1
    change (q : ℝ) * (p : ℝ) = (p : ℝ) * (q : ℝ); ring
  have h1pq : ENNReal.ofReal (1 - (q : ℝ)) +
      ENNReal.ofReal (q : ℝ) * ENNReal.ofReal (1 - (p : ℝ)) =
      ENNReal.ofReal (1 - ((p * q : I) : ℝ)) := by
    rw [← ENNReal.ofReal_mul q.2.1, ← ENNReal.ofReal_add (sub_nonneg.mpr q.2.2)
      (mul_nonneg q.2.1 (sub_nonneg.mpr p.2.2))]
    congr 1; change 1 - (q : ℝ) + (q : ℝ) * (1 - (p : ℝ)) = 1 - (p : ℝ) * (q : ℝ); ring
  have hne0 : ((doubletons H).card : ℝ≥0∞) ≠ 0 := by
    rw [card_doubletons]; exact_mod_cast (Nat.choose_pos hH).ne'
  have hnetop : ((doubletons H).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hyperedgeTrialLaw_eq_avg_pairTrialLaw p hH,
    hyperedgeTrialLaw_eq_avg_pairTrialLaw (p * q) hH]
  ext s _; simp only [add_apply, smul_apply, _root_.sum_apply, smul_eq_mul]
  have hpair (e : EdgePair n) :
      ENNReal.ofReal (1 - (q : ℝ)) * Measure.dirac (Multigraph.empty n) s +
          ENNReal.ofReal (q : ℝ) * pairTrialLaw p e s =
        pairTrialLaw (p * q) e s := by
    rw [pairTrialLaw_def, pairTrialLaw_def]; simp only [add_apply, smul_apply, smul_eq_mul]
    rw [mul_add, ← add_assoc, ← mul_assoc, ← mul_assoc, ← add_mul, h1pq, hmul]
  simp_rw [← hpair, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    mul_add]
  rw [← mul_assoc ((doubletons H).card : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hne0 hnetop, one_mul,
    mul_left_comm]

private lemma isFiniteMeasure_smul_of_ne_top {α : Type*} [MeasurableSpace α]
    {c : ℝ≥0∞} (hc : c ≠ ⊤) {μ : Measure α} [IsFiniteMeasure μ] :
    IsFiniteMeasure (c • μ) :=
  ⟨by simpa [smul_apply] using ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ _)⟩

private lemma multigraphConv_add_right {n : ℕ} (μ ν₁ ν₂ : Measure (Multigraph n))
    [SFinite μ] [SFinite ν₁] [SFinite ν₂] :
    multigraphConv μ (ν₁ + ν₂) = multigraphConv μ ν₁ + multigraphConv μ ν₂ := by
  rw [multigraphConv_comm, multigraphConv_comm μ ν₁, multigraphConv_comm μ ν₂,
    multigraphConv_def, Measure.add_prod, Measure.map_add _ _ Measurable.of_discrete]; rfl

private lemma multigraphConv_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (μ : Measure (Multigraph n)) (w : ι → ℝ≥0∞) (hw : ∀ i ∈ s, w i ≠ ⊤)
    (ν : ι → Measure (Multigraph n)) (hν : ∀ i ∈ s, IsFiniteMeasure (ν i)) :
    multigraphConv μ (∑ i ∈ s, w i • ν i) = ∑ i ∈ s, w i • multigraphConv μ (ν i) := by
  classical
  suffices h : IsFiniteMeasure (∑ i ∈ s, w i • ν i) ∧
      multigraphConv μ (∑ i ∈ s, w i • ν i) = ∑ i ∈ s, w i • multigraphConv μ (ν i) from h.2
  induction s using Finset.induction with
  | empty =>
    exact ⟨by simp only [Finset.sum_empty]; infer_instance,
      by simp [multigraphConv_def, Measure.prod_zero]⟩
  | insert a s ha ih =>
    have := hν a (Finset.mem_insert_self _ _)
    have := isFiniteMeasure_smul_of_ne_top (hw a (Finset.mem_insert_self _ _)) (μ := ν a)
    rcases ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hν i (Finset.mem_insert_of_mem hi)) with ⟨hs_fin, hs_eq⟩
    refine ⟨by rw [Finset.sum_insert ha]; infer_instance, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, multigraphConv_add_right,
      multigraphConv_comm μ (w a • ν a), multigraphConv_smul_left, multigraphConv_comm, hs_eq]

private noncomputable def binomialMultigraphFinset {n : ℕ} (p : I)
    (E : Finset (Finset (Fin n))) : Measure (Multigraph n) := by
  classical
  exact if h : ∀ H ∈ E, 2 ≤ H.card then binomialMultigraph p (ofFinset E h) else 0

private lemma binomialMultigraphFinset_of_valid {n : ℕ} (p : I) {E : Finset (Finset (Fin n))}
    (hE : ∀ H ∈ E, 2 ≤ H.card) :
    binomialMultigraphFinset p E = binomialMultigraph p (ofFinset E hE) := by
  unfold binomialMultigraphFinset; split_ifs; rfl

private lemma isFiniteMeasure_binomialMultigraphFinset {n : ℕ} (p : I)
    (E : Finset (Finset (Fin n))) :
    IsFiniteMeasure (binomialMultigraphFinset p E) := by
  unfold binomialMultigraphFinset; split_ifs <;> infer_instance

private lemma sum_powerset_binomialMultigraphFinset {n : ℕ} (p q : I)
    (U : Finset (Finset (Fin n))) (hU : ∀ H ∈ U, 2 ≤ H.card) :
    (∑ E ∈ U.powerset,
      ((ENNReal.ofReal (q : ℝ)) ^ E.card *
        (ENNReal.ofReal (1 - (q : ℝ))) ^ (U.card - E.card)) •
        binomialMultigraphFinset p E) =
      binomialMultigraph (p * q) (ofFinset U hU) := by
  classical
  let w (m k : ℕ) : ℝ≥0∞ :=
    (ENNReal.ofReal (q : ℝ)) ^ k * (ENNReal.ofReal (1 - (q : ℝ))) ^ (m - k)
  change (∑ E ∈ U.powerset, w U.card E.card • binomialMultigraphFinset p E) = _
  induction U using Finset.induction with
  | empty =>
    rw [Finset.powerset_empty, Finset.sum_singleton,
      binomialMultigraphFinset_of_valid p (by simp),
      show ofFinset (∅ : Finset (Finset (Fin n))) (by simp) = empty n by ext; simp]
    simp [w]
  | insert H₀ U hH₀U ih =>
    have hH₀ : 2 ≤ H₀.card := hU H₀ (Finset.mem_insert_self _ _)
    have hU' : ∀ H ∈ U, 2 ≤ H.card := fun H hH ↦ hU H (Finset.mem_insert_of_mem hH)
    have := isProbabilityMeasure_hyperedgeTrialLaw p hH₀
    have hdisj : Disjoint U.powerset (U.powerset.image (insert H₀)) :=
      Finset.disjoint_left.mpr fun E hEU hEimg ↦ by
        rcases Finset.mem_image.mp hEimg with ⟨_, _, rfl⟩
        exact hH₀U (Finset.mem_powerset.mp hEU (Finset.mem_insert_self _ _))
    have hinj : Set.InjOn (insert H₀) (U.powerset : Set (Finset (Finset (Fin n)))) :=
      fun E₁ h₁ E₂ h₂ heq ↦ by
        simpa [Finset.erase_insert fun h ↦ hH₀U (Finset.mem_powerset.mp h₁ h),
          Finset.erase_insert fun h ↦ hH₀U (Finset.mem_powerset.mp h₂ h)] using
          congrArg (fun S ↦ Finset.erase S H₀) heq
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hpart1 : (∑ E ∈ U.powerset, w (insert H₀ U).card E.card • binomialMultigraphFinset p E) =
        (ENNReal.ofReal (1 - (q : ℝ))) • binomialMultigraph (p * q) (ofFinset U hU') := by
      rw [← ih hU', Finset.smul_sum]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      have hcard_le : E.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hE)
      dsimp only [w]
      rw [Finset.card_insert_of_notMem hH₀U,
        show U.card + 1 - E.card = (U.card - E.card) + 1 by omega, pow_succ',
        ← mul_assoc, mul_comm ((ENNReal.ofReal (q : ℝ)) ^ E.card), mul_assoc, smul_smul]
    have hpart2 : (∑ E ∈ U.powerset, w (insert H₀ U).card (insert H₀ E).card •
        binomialMultigraphFinset p (insert H₀ E)) =
        (ENNReal.ofReal (q : ℝ)) • multigraphConv (hyperedgeTrialLaw p H₀)
          (binomialMultigraph (p * q) (ofFinset U hU')) := by
      rw [← ih hU', multigraphConv_sum_right U.powerset (hyperedgeTrialLaw p H₀) _
        (fun E _ ↦ ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) _
        (fun E _ ↦ isFiniteMeasure_binomialMultigraphFinset p E), Finset.smul_sum]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      have hH₀E : H₀ ∉ E := fun hmem ↦ hH₀U (Finset.mem_powerset.mp hE hmem)
      have hE_val : ∀ H ∈ E, 2 ≤ H.card := fun H hH ↦ hU' H (Finset.mem_powerset.mp hE hH)
      have hE_ins : ∀ H ∈ insert H₀ E, 2 ≤ H.card := fun H hH ↦
        (Finset.mem_insert.mp hH).elim (fun h ↦ h ▸ hH₀) (hE_val H)
      have hof_cons : ofFinset (insert H₀ E) hE_ins = (ofFinset E hE_val).cons H₀ hH₀ := by
        ext; simp [Finset.insert_val_of_notMem hH₀E]
      dsimp only [w]
      rw [binomialMultigraphFinset_of_valid p hE_ins,
        binomialMultigraphFinset_of_valid p hE_val, hof_cons, binomialMultigraph_cons,
        Finset.card_insert_of_notMem hH₀E, Finset.card_insert_of_notMem hH₀U,
        show U.card + 1 - (E.card + 1) = U.card - E.card by omega,
        pow_succ', mul_assoc, smul_smul]
    rw [hpart1, hpart2]
    have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal_ne_top (r := 1 - (q : ℝ)))
      (μ := Measure.dirac (Multigraph.empty n))
    have := isFiniteMeasure_smul_of_ne_top (ENNReal.ofReal_ne_top (r := (q : ℝ)))
      (μ := hyperedgeTrialLaw p H₀)
    have hof_ins : ofFinset (insert H₀ U) hU = (ofFinset U hU').cons H₀ hH₀ := by
      ext; simp [Finset.insert_val_of_notMem hH₀U]
    conv_lhs =>
      arg 1; rw [← multigraphConv_dirac_empty_left (binomialMultigraph (p * q) (ofFinset U hU'))]
    rw [← multigraphConv_smul_left, ← multigraphConv_smul_left,
      multigraphConv_comm _ (binomialMultigraph (p * q) (ofFinset U hU')),
      multigraphConv_comm _ (binomialMultigraph (p * q) (ofFinset U hU')),
      ← multigraphConv_add_right, multigraphConv_comm,
      hyperedgeTrialLaw_convex_eq_mul p q hH₀, hof_ins, binomialMultigraph_cons]

/-- Compound-model equivalence: `G(n, p; ℍ_{n,q;k})` has the exact same distribution on
`Multigraph n` as `G(n, p * q; binom([n], k))`. -/
theorem binomialRandomHypergraphMultigraph_eq_binomialMultigraph_mul (n k : ℕ) (hk : 2 ≤ k)
    (p q : I) :
    binomialRandomHypergraphMultigraph n k hk p q =
      binomialMultigraph (p * q) (completeUniform n k hk) := by
  classical
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hU : ∀ H ∈ U, 2 ≤ H.card := fun H hH ↦ (Finset.mem_powersetCard.mp hH).2.symm ▸ hk
  have hU_card : U.card = n.choose k := by simp [U]
  have hsum := sum_powerset_binomialMultigraphFinset p q U hU
  rw [show ofFinset U hU = completeUniform n k hk from by rw [completeUniform_def]] at hsum
  ext P _
  rw [← hsum, binomialRandomHypergraphMultigraph_def,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
    lintegral_fintype, _root_.sum_apply]
  refine Finset.sum_bij (fun H _ ↦ H.edges)
    (fun H _ ↦ Finset.mem_powerset.mpr H.edges_subset_powersetCard)
    (fun _ _ _ _ heq ↦ TauCeti.UniformHypergraph.ext heq)
    (fun E hE ↦ ⟨uniformHypergraphOfSubset E (Finset.mem_powerset.mp hE), Finset.mem_univ _, rfl⟩)
    (fun H _ ↦ ?_)
  have hH_valid : ∀ F ∈ H.edges, 2 ≤ F.card := fun F hF ↦ hU F (H.edges_subset_powersetCard hF)
  have hto : UniformHypergraph.toHypergraphM hk H = ofFinset H.edges hH_valid := by
    ext; simp [UniformHypergraph.toHypergraphM_def]
  have hsing :
      TauCeti.UniformHypergraph.binomialRandomMeasure k (Fin n) q {H} =
        (ENNReal.ofReal (q : ℝ)) ^ H.edges.card *
          (ENNReal.ofReal (1 - (q : ℝ))) ^ (n.choose k - H.edges.card) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      TauCeti.UniformHypergraph.binomialRandomMeasure_real_singleton,
      Fintype.card_fin, ENNReal.ofReal_mul (pow_nonneg q.2.1 _),
      ENNReal.ofReal_pow q.2.1, ENNReal.ofReal_pow (sub_nonneg.mpr q.2.2)]
  rw [hsing, hU_card, smul_apply, smul_eq_mul,
    binomialMultigraphFinset_of_valid p hH_valid, hto, mul_comm]

end HypergraphM

/-- For `k ≥ 2`, `p q : I`, and `v : Fin n`, the vertex degree `G.degree v` in
`G ~ G(n, p; ℍ_{n,q;k})` is distributed as `Bin(binom(n - 1, k - 1), (2 p / k) * q)`
(represented by `twoDivProb (p * q) k`). -/
theorem degree_binomialRandomHypergraphMultigraph {n k : ℕ} (hk : 2 ≤ k) (p q : I)
    (v : Fin n) :
    (HypergraphM.binomialRandomHypergraphMultigraph n k hk p q).map (fun G ↦ G.degree v) =
      ProbabilityTheory.binomial ((n - 1).choose (k - 1)) (twoDivProb (p * q) k) := by
  rw [HypergraphM.binomialRandomHypergraphMultigraph_eq_binomialMultigraph_mul,
    degree_binomialMultigraph_of_isUniform (p * q)
      (HypergraphM.isUniform_completeUniform n k hk) v,
    HypergraphM.vertexDeg_completeUniform hk v]

/-- `HasLaw` form of `degree_binomialRandomHypergraphMultigraph`. -/
theorem hasLaw_degree_binomialRandomHypergraphMultigraph {n k : ℕ} (hk : 2 ≤ k) (p q : I)
    (v : Fin n) :
    HasLaw (fun G : Multigraph n ↦ G.degree v)
      (ProbabilityTheory.binomial ((n - 1).choose (k - 1)) (twoDivProb (p * q) k))
      (HypergraphM.binomialRandomHypergraphMultigraph n k hk p q) :=
  ⟨Measurable.of_discrete.aemeasurable, degree_binomialRandomHypergraphMultigraph hk p q v⟩

/-! ### 5. Repaired Proposition 3.4 and counterexamples -/

/-- Under `G ~ G(n, p; ℍ_{n,m;k})` (`k ≥ 2`), the vertex degree `G.degree v` is the
hypergeometric–binomial mixture `w ~ Hyp(binom(n, k), binom(n - 1, k - 1), m)` followed by
`Bin(w, 2p / k)` (repaired from the unscaled `Bin(W, p)` statement). -/
theorem degree_uniformRandomHypergraphMultigraph {n k : ℕ} (hk : 2 ≤ k) (p : I) (m : ℕ)
    (v : Fin n) :
    (HypergraphM.uniformRandomHypergraphMultigraph n k hk p m).map (fun G ↦ G.degree v) =
      (TauCeti.Probability.hypergeometricMeasure (n.choose k) ((n - 1).choose (k - 1)) m).bind
        (fun w ↦ ProbabilityTheory.binomial w (twoDivProb p k)) := by
  let T : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter (v ∈ ·)
  have hT_sub : T ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := Finset.filter_subset _ _
  have hT_card : T.card = (n - 1).choose (k - 1) := by
    rw [← HypergraphM.vertexDeg_completeUniform hk v, HypergraphM.vertexDeg_def,
      HypergraphM.completeUniform_def, HypergraphM.ofFinset_edges, ← Finset.filter_val,
      Finset.card_val]
  have hmap :
      (HypergraphM.uniformRandomHypergraphMultigraph n k hk p m).map (fun G ↦ G.degree v) =
        (UniformHypergraph.uniformLaw n k m).bind
          (fun H ↦ ProbabilityTheory.binomial (H.edges ∩ T).card (twoDivProb p k)) := by
    rw [HypergraphM.uniformRandomHypergraphMultigraph_def,
      Measure.map_bind Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    congr 1; funext H
    rw [degree_binomialMultigraph_of_isUniform p
      (UniformHypergraph.isUniform_toHypergraphM hk H) v]
    congr 1
    rw [HypergraphM.vertexDeg_def, UniformHypergraph.toHypergraphM_edges, ← Finset.filter_val,
      Finset.card_val]
    congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_inter, T]
    exact ⟨fun ⟨hF, hv⟩ ↦ ⟨hF, H.edges_subset_powersetCard hF, hv⟩, fun ⟨hF, _, hv⟩ ↦ ⟨hF, hv⟩⟩
  rw [hmap, ← hT_card, ← UniformHypergraph.uniformLaw_map_card_inter n k m T hT_sub,
    Measure.bind_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]

private lemma choose_pred_le_choose {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n - 1).choose (k - 1) ≤ n.choose k := by
  have h := Nat.choose_succ_succ (n - 1) (k - 1)
  simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hn, Nat.sub_add_cancel hk] at h; omega

/-- Singleton degree probability in `G(n, p; ℍ_{n,m;k})` (`k ≥ 2`):
`Pr(G.degree v = ℓ) = ∑ j ∈ [ℓ, m], Pr(Bin(j, 2p/k) = ℓ) * Pr(W = j)`, where
`W ~ Hyp(binom(n, k), binom(n - 1, k - 1), m)`. -/
theorem uniformRandomHypergraphMultigraph_real_degree_eq {n k : ℕ} (hk : 2 ≤ k) (p : I)
    (m ℓ : ℕ) (v : Fin n) :
    (HypergraphM.uniformRandomHypergraphMultigraph n k hk p m).real {G | G.degree v = ℓ} =
      ∑ j ∈ Finset.Icc ℓ m,
        (ProbabilityTheory.binomial j (twoDivProb p k)).real {ℓ} *
          (TauCeti.Probability.hypergeometricMeasure
            (n.choose k) ((n - 1).choose (k - 1)) m).real {j} := by
  have hK : (n - 1).choose (k - 1) ≤ n.choose k := choose_pred_le_choose (Fin.pos v) (by omega)
  let wt := TauCeti.Probability.hypergeometricWeight (n.choose k) ((n - 1).choose (k - 1)) m
  let W : Measure ℕ :=
    TauCeti.Probability.hypergeometricMeasure (n.choose k) ((n - 1).choose (k - 1)) m
  have hpre : {G : Multigraph n | G.degree v = ℓ} = (fun G ↦ G.degree v) ⁻¹' {ℓ} := rfl
  rw [hpre, measureReal_def,
    ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton ℓ),
    degree_uniformRandomHypergraphMultigraph hk p m v,
    Measure.bind_apply (measurableSet_singleton ℓ) Measurable.of_discrete.aemeasurable]
  change (∫⁻ w, ProbabilityTheory.binomial w (twoDivProb p k) {ℓ} ∂W).toReal = _
  rw [show W = ∑ j ∈ Finset.range (m + 1), wt j • Measure.dirac j from
      TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac hK, lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hterm_ne_top : ∀ j ∈ Finset.range (m + 1),
      wt j * ProbabilityTheory.binomial j (twoDivProb p k) {ℓ} ≠ ⊤ := fun j _ ↦
    ENNReal.mul_ne_top (if hm : m ≤ n.choose k then
      TauCeti.Probability.hypergeometricWeight_ne_top _ _ _ _ hm else by
      dsimp only [wt]
      rw [TauCeti.Probability.hypergeometricWeight_eq_zero_of_lt hK (not_le.mp hm)]
      exact ENNReal.zero_ne_top) (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hterm_ne_top]
  have hterm_eq (j : ℕ) : (wt j * ProbabilityTheory.binomial j (twoDivProb p k) {ℓ}).toReal =
      (ProbabilityTheory.binomial j (twoDivProb p k)).real {ℓ} * W.real {j} := by
    dsimp only [wt]; rw [ENNReal.toReal_mul,
      ← TauCeti.Probability.hypergeometricMeasure_singleton hK j, ← measureReal_def,
      ← measureReal_def, mul_comm]
  simp_rw [hterm_eq]
  refine (Finset.sum_subset
    (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
    fun j hj hnot ↦ ?_).symm
  have hj_lt : j < ℓ := lt_of_not_ge fun hge ↦
    hnot (Finset.mem_Icc.mpr ⟨hge, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩)
  simp [ProbabilityTheory.binomial_real_singleton, Nat.choose_eq_zero_of_lt hj_lt]

/-- Counterexample refuting the unscaled `Bin(W, p)` degree-distribution formula and the
parameter-swapped `Bin(ℓ, 2p/k) = j` singleton probability sum at `n = 3, k = 3, m = 1, p = 1`,
`v = 0`:
1. `Pr(deg_G(0) = 1) = 2 / 3`, whereas `Bin(W, p)` evaluates to `1`.
2. `Pr(deg_G(0) = 0) = 1 / 3`, whereas the swapped `Bin(ℓ, 2p/k) = j` sum evaluates to `0`. -/
theorem prop_3_4_counterexample :
    let μ := HypergraphM.uniformRandomHypergraphMultigraph 3 3 (by norm_num) 1 1
    let W :=
      TauCeti.Probability.hypergeometricMeasure ((3 : ℕ).choose 3) ((3 - 1 : ℕ).choose (3 - 1)) 1
    μ.real {G | G.degree 0 = 1} = 2 / 3 ∧
      (W.bind (fun w ↦ ProbabilityTheory.binomial w (1 : I))).real {1} = 1 ∧
      μ.real {G | G.degree 0 = 1} ≠
        (W.bind (fun w ↦ ProbabilityTheory.binomial w (1 : I))).real {1} ∧
      μ.map (fun G ↦ G.degree 0) ≠ W.bind (fun w ↦ ProbabilityTheory.binomial w (1 : I)) ∧
      μ.real {G | G.degree 0 = 0} = 1 / 3 ∧
      (∑ j ∈ Finset.Icc 0 1,
        (ProbabilityTheory.binomial 0 (twoDivProb 1 3)).real {j} * W.real {j}) = 0 ∧
      μ.real {G | G.degree 0 = 0} ≠
        ∑ j ∈ Finset.Icc 0 1,
          (ProbabilityTheory.binomial 0 (twoDivProb 1 3)).real {j} * W.real {j} := by
  intro μ W
  have hW : TauCeti.Probability.hypergeometricMeasure
      ((3 : ℕ).choose 3) ((3 - 1 : ℕ).choose (3 - 1)) 1 = Measure.dirac 1 := by
    rw [show (3 : ℕ).choose 3 = 1 by decide, show (3 - 1 : ℕ).choose (3 - 1) = 1 by decide]
    exact TauCeti.Probability.hypergeometricMeasure_full_sample le_rfl
  have hW' : W = Measure.dirac 1 := hW
  have hdir1 : (Measure.dirac (1 : ℕ)).real {1} = 1 := by simp [measureReal_def]
  have hdir0 : (Measure.dirac (1 : ℕ)).real {0} = 0 := by simp [measureReal_def]
  have hreal1 : (W.bind (fun w ↦ ProbabilityTheory.binomial w (1 : I))).real {1} = 1 := by
    rw [hW', Measure.dirac_bind Measurable.of_discrete, ProbabilityTheory.binomial_real_singleton]
    norm_num
  have hμ1 : μ.real {G | G.degree 0 = 1} = 2 / 3 := by
    dsimp [μ]; rw [uniformRandomHypergraphMultigraph_real_degree_eq (by norm_num) 1 1 1 0,
      Finset.Icc_self, Finset.sum_singleton, hW, hdir1, mul_one,
      ProbabilityTheory.binomial_real_singleton, coe_twoDivProb_of_ge 1 (by norm_num)]; norm_num
  have hμ0 : μ.real {G | G.degree 0 = 0} = 1 / 3 := by
    dsimp [μ]; rw [uniformRandomHypergraphMultigraph_real_degree_eq (by norm_num) 1 1 0 0,
      Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton, hW, hdir0,
      hdir1, mul_zero, zero_add, mul_one, ProbabilityTheory.binomial_real_zero,
      coe_twoDivProb_of_ge 1 (by norm_num)]; norm_num
  have hswap : (∑ j ∈ Finset.Icc 0 1,
      (ProbabilityTheory.binomial 0 (twoDivProb 1 3)).real {j} * W.real {j}) = 0 := by
    rw [Finset.sum_Icc_succ_top (by norm_num), Finset.Icc_self, Finset.sum_singleton, hW', hdir0,
      mul_zero, zero_add, ProbabilityTheory.binomial_real_singleton]; norm_num
  have hneq_meas :
      μ.map (fun G ↦ G.degree 0) ≠ W.bind (fun w ↦ ProbabilityTheory.binomial w (1 : I)) := by
    intro heq
    have hc := congrArg (fun ν : Measure ℕ ↦ ν.real {1}) heq
    rw [measureReal_def, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1),
      show ((fun G : Multigraph 3 ↦ G.degree 0) ⁻¹' {1}) = {G | G.degree 0 = 1} from rfl,
      ← measureReal_def, hμ1, hreal1] at hc; norm_num at hc
  exact ⟨hμ1, hreal1, by rw [hμ1, hreal1]; norm_num, hneq_meas, hμ0, hswap,
    by rw [hμ0, hswap]; norm_num⟩

end Papers.arxiv_2401_00543
