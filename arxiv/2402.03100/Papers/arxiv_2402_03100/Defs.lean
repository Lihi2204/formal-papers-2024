module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Bezborodov, Tyll Krueger, Cornelia
   Pokalyuk, Piotr Szymański, Aurélien Velleret, "Inter-city infections and the role of size
   heterogeneity in containment strategies", arXiv:2402.03100 (v4),
   https://arxiv.org/abs/2402.03100v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.MeasureTheory.Measure.PowerBias

/-!
# Core Model Definitions for Inter-City Epidemic Containment

This module defines the shared mathematical objects for `arXiv:2402.03100v4`:

1. The two-mode infection type space `InfectionMode` (`inside` and `outside` transmissions),
2. The proportional and uniform city-isolation threshold functions `proportionalThreshold` and
   `uniformThreshold`,
3. Directed epidemic graphs on `Digraph`, edge transmission probabilities (`edgeProb`,
   `outsideEdgeProb`, `insideEdgeProb`), forward connected components, epidemic generations, and
   expected degree proxies,
4. Gravity-type separable mobility kernels (`mobilityKernel`, `outsideKernel`, `insideKernel`,
   `asymptoticKernel`), city-size moments (`cityMoment`, `cityMomentENNReal`), and forward and
   backward branching intensities and size-biased probability measures (`fwdRate`, `fwdMeasure`,
   `bwdRate`, `bwdMeasure`),
5. Outbreak and infection survival operators (`twoModeSurvivalOp`), expected epidemic burden and
   isolation functionals (`expectedInfectedP`, `expectedInfectedU`, `expectedIsolated`), the
   two-by-two transmission matrix `transmissionMatrix`, the integral transfer operator
   `transferOp`, and the basic reproduction numbers `basicReproU` and `basicReproP`.

## Main declarations

* `Papers.arxiv_2402_03100.InfectionMode`
* `Papers.arxiv_2402_03100.proportionalThreshold`,
  `Papers.arxiv_2402_03100.uniformThreshold`
* `Papers.arxiv_2402_03100.edgeProb`, `Papers.arxiv_2402_03100.outsideEdgeProb`,
  `Papers.arxiv_2402_03100.insideEdgeProb`
* `Papers.arxiv_2402_03100.forwardComponent`, `Papers.arxiv_2402_03100.epidemicGeneration`
* `Papers.arxiv_2402_03100.mobilityKernel`, `Papers.arxiv_2402_03100.outsideKernel`,
  `Papers.arxiv_2402_03100.insideKernel`, `Papers.arxiv_2402_03100.asymptoticKernel`
* `Papers.arxiv_2402_03100.cityMoment`, `Papers.arxiv_2402_03100.cityMomentENNReal`
* `Papers.arxiv_2402_03100.fwdOutsideRate`, `Papers.arxiv_2402_03100.fwdInsideRate`,
  `Papers.arxiv_2402_03100.fwdOutsideMeasure`, `Papers.arxiv_2402_03100.fwdInsideMeasure`
* `Papers.arxiv_2402_03100.bwdOutsideRate`, `Papers.arxiv_2402_03100.bwdInsideRate`,
  `Papers.arxiv_2402_03100.bwdOutsideMeasure`, `Papers.arxiv_2402_03100.bwdInsideMeasure`
* `Papers.arxiv_2402_03100.twoModeSurvivalOp`, `Papers.arxiv_2402_03100.expectedInfectedP`,
  `Papers.arxiv_2402_03100.expectedInfectedU`, `Papers.arxiv_2402_03100.expectedIsolated`
* `Papers.arxiv_2402_03100.transmissionMatrix`, `Papers.arxiv_2402_03100.transferOp`,
  `Papers.arxiv_2402_03100.transferOpENNReal`
* `Papers.arxiv_2402_03100.reproFactorU`, `Papers.arxiv_2402_03100.reproFactorP`,
  `Papers.arxiv_2402_03100.basicReproU`, `Papers.arxiv_2402_03100.basicReproP`

## Source correspondence

* `arXiv:2402.03100v4`, `JTB_ELS_Main_content.tex`:
  `\label{eq:transmission_matrix}`, `\label{sec_degree}`.
* `arXiv:2402.03100v4`, `JTB_Supplementary_material.tex`:
  `\label{sec_exp_form_prob}`, `\label{TfDef}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2402_03100

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Two-mode transmission type space -/

/-- The two transmission modes of an inter-city infection event: `inside` (visitors from a
susceptible city contract the pathogen while visiting an infected city and bring it home) and
`outside` (infected inhabitants of the source city travel to a susceptible city). -/
inductive InfectionMode : Type
  /-- Infection contracted inside the source city by visiting inhabitants of the target city. -/
  | inside : InfectionMode
  /-- Infection exported outside the source city by traveling inhabitants of the source city. -/
  | outside : InfectionMode
  deriving DecidableEq

/-- Equivalence between `InfectionMode` and `Bool` mapping `inside` to `false` and `outside` to
`true`. -/
def infectionModeEquivBool : InfectionMode ≃ Bool where
  toFun
    | .inside => false
    | .outside => true
  invFun
    | false => .inside
    | true => .outside
  left_inv m := by cases m <;> rfl
  right_inv b := by cases b <;> rfl

/-- Finite enumeration of `InfectionMode` with elements `inside` and `outside`. -/
instance instFintypeInfectionMode : Fintype InfectionMode :=
  Fintype.ofEquiv Bool infectionModeEquivBool.symm

/-- Inhabitation of `InfectionMode` defaulted to `inside`. -/
instance instInhabitedInfectionMode : Inhabited InfectionMode := ⟨.inside⟩

/-- Discrete measurable space structure on `InfectionMode`. -/
instance instMeasurableSpaceInfectionMode : MeasurableSpace InfectionMode := ⊤

/-- Every subset of `InfectionMode` is measurable. -/
instance instDiscreteMeasurableSpaceInfectionMode : DiscreteMeasurableSpace InfectionMode :=
  ⟨fun _ ↦ trivial⟩

@[simp]
lemma card_infectionMode : Fintype.card InfectionMode = 2 := by
  rw [Fintype.card_congr infectionModeEquivBool]
  rfl

lemma univ_infectionMode :
    (Finset.univ : Finset InfectionMode) = {.inside, .outside} := by
  ext m
  cases m <;> simp

@[simp]
lemma sum_infectionMode {M : Type*} [AddCommMonoid M] (f : InfectionMode → M) :
    (∑ m : InfectionMode, f m) = f .inside + f .outside := by
  rw [univ_infectionMode, Finset.sum_pair]
  decide

noncomputable section

/-! ### Isolation threshold strategies -/

/-- Proportional containment threshold `L_P(x) = pVee * x`, isolating a city once a fixed fraction
`pVee` of its population has been infected. -/
def proportionalThreshold (pVee : ℝ) (x : ℝ) : ℝ :=
  pVee * x

lemma proportionalThreshold_def (pVee : ℝ) :
    proportionalThreshold pVee = fun x ↦ pVee * x := by rfl

@[simp]
lemma proportionalThreshold_apply (pVee x : ℝ) :
    proportionalThreshold pVee x = pVee * x := by rfl

lemma measurable_proportionalThreshold (pVee : ℝ) :
    Measurable (proportionalThreshold pVee) :=
  measurable_const.mul measurable_id

/-- Uniform containment threshold `L_U(x) = lVee`, isolating any city once a fixed absolute number
`lVee` of inhabitants has been infected regardless of city size. -/
def uniformThreshold (lVee : ℝ) (_x : ℝ) : ℝ :=
  lVee

lemma uniformThreshold_def (lVee : ℝ) :
    uniformThreshold lVee = fun _ ↦ lVee := by rfl

@[simp]
lemma uniformThreshold_apply (lVee x : ℝ) :
    uniformThreshold lVee x = lVee := by rfl

lemma measurable_uniformThreshold (lVee : ℝ) :
    Measurable (uniformThreshold lVee) :=
  measurable_const

/-! ### Directed epidemic graphs, edge probabilities, and degree proxies -/

section EpidemicGraph

variable {ι : Type*}

/-- Expected infectious contact intensity from city `i` to city `j` given mobility matrix `M`,
threshold function `L`, city sizes `x`, and transmission scaling `kC`. -/
def transmissionIntensity (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  kC * (M i j + M j i) * (L (x i) / x i)

lemma transmissionIntensity_def (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) :
    transmissionIntensity kC M L x =
      fun i j ↦ kC * (M i j + M j i) * (L (x i) / x i) := by rfl

@[simp]
lemma transmissionIntensity_apply (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) :
    transmissionIntensity kC M L x i j = kC * (M i j + M j i) * (L (x i) / x i) := by rfl

/-- Probability `p_{ij}` of retaining the directed edge `(i, j)` in the epidemic graph. -/
def edgeProb (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  1 - Real.exp (-kC * (M i j + M j i) * (L (x i) / x i))

lemma edgeProb_def (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) :
    edgeProb kC M L x =
      fun i j ↦ 1 - Real.exp (-kC * (M i j + M j i) * (L (x i) / x i)) := by rfl

@[simp]
lemma edgeProb_apply (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) :
    edgeProb kC M L x i j = 1 - Real.exp (-kC * (M i j + M j i) * (L (x i) / x i)) := by rfl

/-- Probability `p^O_{ij}` of an infection from the outside along `(i, j)` caused by infected
citizens of `i` visiting `j`. -/
def outsideEdgeProb (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  1 - Real.exp (-kC * M i j * (L (x i) / x i))

lemma outsideEdgeProb_def (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) :
    outsideEdgeProb kC M L x =
      fun i j ↦ 1 - Real.exp (-kC * M i j * (L (x i) / x i)) := by rfl

@[simp]
lemma outsideEdgeProb_apply (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) :
    outsideEdgeProb kC M L x i j = 1 - Real.exp (-kC * M i j * (L (x i) / x i)) := by rfl

/-- Probability `p^I_{ij}` of an infection from the inside along `(i, j)` caused by citizens of
`j` visiting `i` and returning infected. -/
def insideEdgeProb (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  1 - Real.exp (-kC * M j i * (L (x i) / x i))

lemma insideEdgeProb_def (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) :
    insideEdgeProb kC M L x =
      fun i j ↦ 1 - Real.exp (-kC * M j i * (L (x i) / x i)) := by rfl

@[simp]
lemma insideEdgeProb_apply (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) :
    insideEdgeProb kC M L x i j = 1 - Real.exp (-kC * M j i * (L (x i) / x i)) := by rfl

/-- Exact survival-probability factorization `1 - p_{ij} = (1 - p^O_{ij}) * (1 - p^I_{ij})`
expressing `edgeProb` as the union probability of two independent outside/inside transmission
events. -/
theorem one_sub_edgeProb_eq_mul (kC : ℝ) (M : Matrix ι ι ℝ) (L : ℝ → ℝ) (x : ι → ℝ) (i j : ι) :
    1 - edgeProb kC M L x i j =
      (1 - outsideEdgeProb kC M L x i j) * (1 - insideEdgeProb kC M L x i j) := by
  simp only [edgeProb_apply, outsideEdgeProb_apply, insideEdgeProb_apply, sub_sub_cancel]
  rw [← Real.exp_add]
  ring_nf

/-- Under non-negative parameters and positive source city size, `edgeProb` lies in `[0, 1)`. -/
theorem edgeProb_mem_Ico {kC : ℝ} {M : Matrix ι ι ℝ} {L : ℝ → ℝ} {x : ι → ℝ} {i j : ι}
    (hkC : 0 ≤ kC) (hM : 0 ≤ M i j + M j i) (hL : 0 ≤ L (x i)) (hx : 0 < x i) :
    edgeProb kC M L x i j ∈ Set.Ico (0 : ℝ) 1 := by
  have hexp_pos : 0 < Real.exp (-kC * (M i j + M j i) * (L (x i) / x i)) := Real.exp_pos _
  have harg_nonpos : -kC * (M i j + M j i) * (L (x i) / x i) ≤ 0 := by
    have hdiv : 0 ≤ L (x i) / x i := div_nonneg hL hx.le
    have hprod : 0 ≤ kC * (M i j + M j i) * (L (x i) / x i) :=
      mul_nonneg (mul_nonneg hkC hM) hdiv
    linarith
  have hexp_le : Real.exp (-kC * (M i j + M j i) * (L (x i) / x i)) ≤ 1 :=
    Real.exp_le_one_iff.mpr harg_nonpos
  rw [edgeProb_apply, Set.mem_Ico]
  exact ⟨by linarith, by linarith⟩

/-- Under the proportional containment strategy, the edge probability matrix is symmetric whenever
all city sizes are nonzero. -/
theorem edgeProb_proportionalThreshold_symm (kC pVee : ℝ) (M : Matrix ι ι ℝ) {x : ι → ℝ}
    (hx : ∀ k, x k ≠ 0) (i j : ι) :
    edgeProb kC M (proportionalThreshold pVee) x i j =
      edgeProb kC M (proportionalThreshold pVee) x j i := by
  have hi : pVee * x i / x i = pVee := mul_div_cancel_right₀ pVee (hx i)
  have hj : pVee * x j / x j = pVee := mul_div_cancel_right₀ pVee (hx j)
  simp only [edgeProb_apply, proportionalThreshold_apply, hi, hj]
  rw [add_comm (M i j) (M j i)]

/-- Forward connected component of source city `i` in a directed epidemic graph `G`, consisting of
all vertices reachable from `i` along oriented paths. -/
def forwardComponent (G : Digraph ι) (i : ι) : Set ι :=
  {j | Relation.ReflTransGen G.Adj i j}

lemma forwardComponent_def (G : Digraph ι) (i : ι) :
    forwardComponent G i = {j | Relation.ReflTransGen G.Adj i j} := by rfl

@[simp]
lemma mem_forwardComponent_iff (G : Digraph ι) (i j : ι) :
    j ∈ forwardComponent G i ↔ Relation.ReflTransGen G.Adj i j := by rfl

/-- Vertices reachable from source `i` by a directed walk of exact step count `k`. -/
def reachableInSteps (G : Digraph ι) (i : ι) : ℕ → Set ι
  | 0 => {i}
  | k + 1 => {v | ∃ u ∈ reachableInSteps G i k, G.Adj u v}

@[simp]
lemma reachableInSteps_zero (G : Digraph ι) (i : ι) :
    reachableInSteps G i 0 = {i} := by rfl

@[simp]
lemma mem_reachableInSteps_succ_iff (G : Digraph ι) (i : ι) (k : ℕ) (v : ι) :
    v ∈ reachableInSteps G i (k + 1) ↔ ∃ u ∈ reachableInSteps G i k, G.Adj u v := by rfl

/-- The `k`-th generation of infected cities from source `i` in `G`, consisting of vertices at
directed graph distance `k` from `i` (reachable in `k` steps and no fewer). -/
def epidemicGeneration (G : Digraph ι) (i : ι) (k : ℕ) : Set ι :=
  reachableInSteps G i k \ ⋃ m < k, reachableInSteps G i m

lemma epidemicGeneration_def (G : Digraph ι) (i : ι) (k : ℕ) :
    epidemicGeneration G i k = reachableInSteps G i k \ ⋃ m < k, reachableInSteps G i m := by rfl

@[simp]
lemma epidemicGeneration_zero (G : Digraph ι) (i : ι) :
    epidemicGeneration G i 0 = {i} := by
  simp [epidemicGeneration]

/-- The forward connected component from `i` is the union of all epidemic generations `k : ℕ`. -/
theorem forwardComponent_eq_iUnion_epidemicGeneration (G : Digraph ι) (i : ι) :
    forwardComponent G i = ⋃ k : ℕ, epidemicGeneration G i k := by
  classical
  have hreach : ∀ j, Relation.ReflTransGen G.Adj i j ↔ ∃ k, j ∈ reachableInSteps G i k := by
    intro j
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, by simp⟩
      | tail _ hab ih =>
        rcases ih with ⟨k, hk⟩
        exact ⟨k + 1, mem_reachableInSteps_succ_iff G i k _ |>.mpr ⟨_, hk, hab⟩⟩
    · rintro ⟨k, hk⟩
      induction k generalizing j with
      | zero =>
        simp only [reachableInSteps_zero, Set.mem_singleton_iff] at hk
        subst hk
        exact Relation.ReflTransGen.refl
      | succ k ih =>
        rw [mem_reachableInSteps_succ_iff] at hk
        rcases hk with ⟨u, hu, huv⟩
        exact (ih u hu).tail huv
  ext j
  simp only [mem_forwardComponent_iff, hreach, Set.mem_iUnion]
  constructor
  · intro h
    refine ⟨Nat.find h, ⟨Nat.find_spec h, ?_⟩⟩
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
    exact fun m hm ↦ Nat.find_min h hm
  · rintro ⟨k, hk, -⟩
    exact ⟨k, hk⟩

section DegreeProxies

variable [Fintype ι]

/-- Expected indegree of city `i` in an inhomogeneous random digraph with edge probabilities `p`. -/
def expectedIndegree (p : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, p j i

lemma expectedIndegree_def (p : ι → ι → ℝ) :
    expectedIndegree p = fun i ↦ ∑ j : ι, p j i := by rfl

@[simp]
lemma expectedIndegree_apply (p : ι → ι → ℝ) (i : ι) :
    expectedIndegree p i = ∑ j : ι, p j i := by rfl

/-- Expected outdegree of city `i` in an inhomogeneous random digraph with edge probabilities
`p`. -/
def expectedOutdegree (p : ι → ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, p i j

lemma expectedOutdegree_def (p : ι → ι → ℝ) :
    expectedOutdegree p = fun i ↦ ∑ j : ι, p i j := by rfl

@[simp]
lemma expectedOutdegree_apply (p : ι → ι → ℝ) (i : ι) :
    expectedOutdegree p i = ∑ j : ι, p i j := by rfl

/-- Under the proportional strategy, expected indegree and expected outdegree coincide at every
city whenever all city sizes are nonzero. -/
theorem expectedIndegree_eq_expectedOutdegree_proportionalThreshold
    (kC pVee : ℝ) (M : Matrix ι ι ℝ) {x : ι → ℝ} (hx : ∀ k, x k ≠ 0) (i : ι) :
    expectedIndegree (edgeProb kC M (proportionalThreshold pVee) x) i =
      expectedOutdegree (edgeProb kC M (proportionalThreshold pVee) x) i := by
  simp only [expectedIndegree_apply, expectedOutdegree_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact edgeProb_proportionalThreshold_symm kC pVee M hx j i

/-- Linearized transportation-graph indegree proxy `\mathfrak{i}^{(P)}_i` under strategy `(P)`. -/
def tgIndegreeProxyP (kC pVee : ℝ) (m : Matrix ι ι ℝ) (i : ι) : ℝ :=
  kC * pVee * ∑ j : ι, (m j i + m i j)

@[simp]
lemma tgIndegreeProxyP_apply (kC pVee : ℝ) (m : Matrix ι ι ℝ) (i : ι) :
    tgIndegreeProxyP kC pVee m i = kC * pVee * ∑ j : ι, (m j i + m i j) := by rfl

/-- Linearized transportation-graph outdegree proxy `\mathfrak{o}^{(P)}_i` under strategy `(P)`,
coinciding with `tgIndegreeProxyP`. -/
def tgOutdegreeProxyP (kC pVee : ℝ) (m : Matrix ι ι ℝ) (i : ι) : ℝ :=
  tgIndegreeProxyP kC pVee m i

@[simp]
lemma tgOutdegreeProxyP_apply (kC pVee : ℝ) (m : Matrix ι ι ℝ) (i : ι) :
    tgOutdegreeProxyP kC pVee m i = kC * pVee * ∑ j : ι, (m j i + m i j) := by rfl

/-- Linearized transportation-graph indegree proxy `\mathfrak{i}^{(U)}_i` under strategy `(U)`. -/
def tgIndegreeProxyU (kC lVee : ℝ) (m : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  kC * lVee * ∑ j : ι, (m j i + m i j) / x j

@[simp]
lemma tgIndegreeProxyU_apply (kC lVee : ℝ) (m : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    tgIndegreeProxyU kC lVee m x i = kC * lVee * ∑ j : ι, (m j i + m i j) / x j := by rfl

/-- Linearized transportation-graph outdegree proxy `\mathfrak{o}^{(U)}_i` under strategy `(U)`. -/
def tgOutdegreeProxyU (kC lVee : ℝ) (m : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  kC * lVee * ∑ j : ι, (m j i + m i j) / x i

@[simp]
lemma tgOutdegreeProxyU_apply (kC lVee : ℝ) (m : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    tgOutdegreeProxyU kC lVee m x i = kC * lVee * ∑ j : ι, (m j i + m i j) / x i := by rfl

end DegreeProxies

end EpidemicGraph

/-! ### Gravity mobility kernels, city-size moments, and branching rates/measures -/

/-- Gravity-type separable mobility kernel `\kappa_M(x, y) = kM * x ^ (1 + b) * y ^ a`. -/
def mobilityKernel (kM a b x y : ℝ) : ℝ :=
  kM * x ^ (1 + b) * y ^ a

lemma mobilityKernel_def (kM a b : ℝ) :
    mobilityKernel kM a b = fun x y ↦ kM * x ^ (1 + b) * y ^ a := by rfl

@[simp]
lemma mobilityKernel_apply (kM a b x y : ℝ) :
    mobilityKernel kM a b x y = kM * x ^ (1 + b) * y ^ a := by rfl

/-- Finite-graph outside transmission kernel `\kappa_O(x, y)`. -/
def outsideKernel (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  (kB / (N : ℝ)) * L x * x ^ b * y ^ a

lemma outsideKernel_def (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b : ℝ) :
    outsideKernel kB N L a b = fun x y ↦ (kB / (N : ℝ)) * L x * x ^ b * y ^ a := by rfl

@[simp]
lemma outsideKernel_apply (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b x y : ℝ) :
    outsideKernel kB N L a b x y = (kB / (N : ℝ)) * L x * x ^ b * y ^ a := by rfl

/-- Finite-graph inside transmission kernel `\kappa_I(x, y)`. -/
def insideKernel (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  (kB / (N : ℝ)) * L x * x ^ (a - 1) * y ^ (1 + b)

lemma insideKernel_def (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b : ℝ) :
    insideKernel kB N L a b = fun x y ↦ (kB / (N : ℝ)) * L x * x ^ (a - 1) * y ^ (1 + b) := by rfl

@[simp]
lemma insideKernel_apply (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b x y : ℝ) :
    insideKernel kB N L a b x y = (kB / (N : ℝ)) * L x * x ^ (a - 1) * y ^ (1 + b) := by rfl

/-- Relation `\kappa_O(x, y) = kC * (L(x) / x) * \kappa_M(x, y)` for `kB = N * kC * kM` and
`0 < x`. -/
theorem outsideKernel_eq_mobilityKernel {kB kC kM : ℝ} {N : ℕ} (L : ℝ → ℝ) (a b : ℝ)
    {x y : ℝ} (hN : N ≠ 0) (hkB : kB = (N : ℝ) * kC * kM) (hx : 0 < x) :
    outsideKernel kB N L a b x y = kC * (L x / x) * mobilityKernel kM a b x y := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpow : x ^ (1 + b) = x * x ^ b := by
    rw [Real.rpow_add hx, Real.rpow_one]
  simp only [outsideKernel_apply, mobilityKernel_apply, hkB, hpow]
  field_simp [hN', hx.ne']

/-- Relation `\kappa_I(x, y) = kC * (L(x) / x) * \kappa_M(y, x)` for `kB = N * kC * kM` and
`0 < x`. -/
theorem insideKernel_eq_mobilityKernel {kB kC kM : ℝ} {N : ℕ} (L : ℝ → ℝ) (a b : ℝ)
    {x y : ℝ} (hN : N ≠ 0) (hkB : kB = (N : ℝ) * kC * kM) (hx : 0 < x) :
    insideKernel kB N L a b x y = kC * (L x / x) * mobilityKernel kM a b y x := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpow : x ^ a = x * x ^ (a - 1) := by
    have : a = 1 + (a - 1) := by ring
    conv_lhs => rw [this, Real.rpow_add hx, Real.rpow_one]
  simp only [insideKernel_apply, mobilityKernel_apply, hkB, hpow]
  field_simp [hN', hx.ne']

/-- Kernel-graph edge probability
`p^\kappa_{ij} = 1 - exp(-\kappa_O(x_i, x_j) - \kappa_I(x_i, x_j))`. -/
def kernelEdgeProb (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b : ℝ) {ι : Type*} (x : ι → ℝ) (i j : ι) :
    ℝ :=
  1 - Real.exp (-(outsideKernel kB N L a b (x i) (x j) + insideKernel kB N L a b (x i) (x j)))

@[simp]
lemma kernelEdgeProb_apply (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b : ℝ) {ι : Type*} (x : ι → ℝ)
    (i j : ι) :
    kernelEdgeProb kB N L a b x i j =
      1 - Real.exp (-(outsideKernel kB N L a b (x i) (x j) +
        insideKernel kB N L a b (x i) (x j))) := by rfl

/-- Logarithmic identity `-log(1 - p^\kappa_{ij}) = \kappa_O(x_i, x_j) + \kappa_I(x_i, x_j)`. -/
theorem neg_log_one_sub_kernelEdgeProb (kB : ℝ) (N : ℕ) (L : ℝ → ℝ) (a b : ℝ) {ι : Type*}
    (x : ι → ℝ) (i j : ι) :
    -Real.log (1 - kernelEdgeProb kB N L a b x i j) =
      outsideKernel kB N L a b (x i) (x j) + insideKernel kB N L a b (x i) (x j) := by
  simp [kernelEdgeProb_apply, Real.log_exp]

/-- Asymptotic rescaled transmission kernel
`\kappa(x, y) = kB * (L(x) * x^b * y^a + L(x) * x^(a - 1) * y^(1 + b))`. -/
def asymptoticKernel (kB : ℝ) (L : ℝ → ℝ) (a b x y : ℝ) : ℝ :=
  kB * (L x * x ^ b * y ^ a + L x * x ^ (a - 1) * y ^ (1 + b))

lemma asymptoticKernel_def (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) :
    asymptoticKernel kB L a b =
      fun x y ↦ kB * (L x * x ^ b * y ^ a + L x * x ^ (a - 1) * y ^ (1 + b)) := by rfl

@[simp]
lemma asymptoticKernel_apply (kB : ℝ) (L : ℝ → ℝ) (a b x y : ℝ) :
    asymptoticKernel kB L a b x y =
      kB * (L x * x ^ b * y ^ a + L x * x ^ (a - 1) * y ^ (1 + b)) := by rfl

/-- Raw moment `\mathcal{Z}_\gamma = \int y^\gamma \beta(dy)` of a city-size distribution
`\beta`. -/
def cityMoment (β : Measure ℝ) (γ : ℝ) : ℝ :=
  ∫ y, y ^ γ ∂β

lemma cityMoment_def (β : Measure ℝ) (γ : ℝ) :
    cityMoment β γ = ∫ y, y ^ γ ∂β := by rfl

/-- Extended non-negative raw moment `\int⁻ y, ofReal(y^\gamma) \beta(dy)` of a city-size
distribution `\beta`. -/
def cityMomentENNReal (β : Measure ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (y ^ γ) ∂β

lemma cityMomentENNReal_def (β : Measure ℝ) (γ : ℝ) :
    cityMomentENNReal β γ = ∫⁻ y, ENNReal.ofReal (y ^ γ) ∂β := by rfl

@[simp]
lemma cityMoment_zero (β : Measure ℝ) [IsProbabilityMeasure β] :
    cityMoment β 0 = 1 := by
  simp [cityMoment_def]

/-- Kernel-graph indegree proxy `\mathfrak{i}^{\kappa, (P)}_i` under strategy `(P)`. -/
def kgIndegreeProxyP (kB : ℝ) (N : ℕ) (pVee a b : ℝ) (β : Measure ℝ) {ι : Type*} (x : ι → ℝ)
    (i : ι) : ℝ :=
  (kB / (N : ℝ)) * pVee * (x i ^ a * cityMoment β (1 + b) + x i ^ (1 + b) * cityMoment β a)

@[simp]
lemma kgIndegreeProxyP_apply (kB : ℝ) (N : ℕ) (pVee a b : ℝ) (β : Measure ℝ) {ι : Type*}
    (x : ι → ℝ) (i : ι) :
    kgIndegreeProxyP kB N pVee a b β x i =
      (kB / (N : ℝ)) * pVee *
        (x i ^ a * cityMoment β (1 + b) + x i ^ (1 + b) * cityMoment β a) := by rfl

/-- Kernel-graph outdegree proxy `\mathfrak{o}^{\kappa, (P)}_i` under strategy `(P)`. -/
def kgOutdegreeProxyP (kB : ℝ) (N : ℕ) (pVee a b : ℝ) (β : Measure ℝ) {ι : Type*} (x : ι → ℝ)
    (i : ι) : ℝ :=
  kgIndegreeProxyP kB N pVee a b β x i

@[simp]
lemma kgOutdegreeProxyP_apply (kB : ℝ) (N : ℕ) (pVee a b : ℝ) (β : Measure ℝ) {ι : Type*}
    (x : ι → ℝ) (i : ι) :
    kgOutdegreeProxyP kB N pVee a b β x i =
      (kB / (N : ℝ)) * pVee *
        (x i ^ a * cityMoment β (1 + b) + x i ^ (1 + b) * cityMoment β a) := by rfl

/-- Kernel-graph indegree proxy `\mathfrak{i}^{\kappa, (U)}_i` under strategy `(U)`. -/
def kgIndegreeProxyU (kB : ℝ) (N : ℕ) (lVee a b : ℝ) (β : Measure ℝ) {ι : Type*} (x : ι → ℝ)
    (i : ι) : ℝ :=
  (kB / (N : ℝ)) * lVee * (x i ^ a * cityMoment β b + x i ^ (1 + b) * cityMoment β (a - 1))

@[simp]
lemma kgIndegreeProxyU_apply (kB : ℝ) (N : ℕ) (lVee a b : ℝ) (β : Measure ℝ) {ι : Type*}
    (x : ι → ℝ) (i : ι) :
    kgIndegreeProxyU kB N lVee a b β x i =
      (kB / (N : ℝ)) * lVee *
        (x i ^ a * cityMoment β b + x i ^ (1 + b) * cityMoment β (a - 1)) := by rfl

/-- Kernel-graph outdegree proxy `\mathfrak{o}^{\kappa, (U)}_i` under strategy `(U)`. -/
def kgOutdegreeProxyU (kB : ℝ) (N : ℕ) (lVee a b : ℝ) (β : Measure ℝ) {ι : Type*} (x : ι → ℝ)
    (i : ι) : ℝ :=
  (kB / (N : ℝ)) * lVee * (x i ^ (a - 1) * cityMoment β (1 + b) + x i ^ b * cityMoment β a)

@[simp]
lemma kgOutdegreeProxyU_apply (kB : ℝ) (N : ℕ) (lVee a b : ℝ) (β : Measure ℝ) {ι : Type*}
    (x : ι → ℝ) (i : ι) :
    kgOutdegreeProxyU kB N lVee a b β x i =
      (kB / (N : ℝ)) * lVee *
        (x i ^ (a - 1) * cityMoment β (1 + b) + x i ^ b * cityMoment β a) := by rfl

/-- Forward-in-time expected number `K_{O, \rightarrow}(x)` of secondary outside infections from a
city of size `x`. -/
def fwdOutsideRate (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) : ℝ :=
  kB * L x * x ^ b * cityMoment β a

lemma fwdOutsideRate_def (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    fwdOutsideRate kB L a b β = fun x ↦ kB * L x * x ^ b * cityMoment β a := by rfl

@[simp]
lemma fwdOutsideRate_apply (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) :
    fwdOutsideRate kB L a b β x = kB * L x * x ^ b * cityMoment β a := by rfl

/-- Forward-in-time expected number `K_{I, \rightarrow}(x)` of secondary inside infections from a
city of size `x`. -/
def fwdInsideRate (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) : ℝ :=
  kB * (L x / x) * x ^ a * cityMoment β (1 + b)

lemma fwdInsideRate_def (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    fwdInsideRate kB L a b β = fun x ↦ kB * (L x / x) * x ^ a * cityMoment β (1 + b) := by rfl

@[simp]
lemma fwdInsideRate_apply (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) :
    fwdInsideRate kB L a b β x = kB * (L x / x) * x ^ a * cityMoment β (1 + b) := by rfl

/-- Mode-indexed forward offspring rate `K_{m, \rightarrow}(x)`. -/
def fwdRate (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) : InfectionMode → ℝ → ℝ
  | .inside => fwdInsideRate kB L a b β
  | .outside => fwdOutsideRate kB L a b β

@[simp]
lemma fwdRate_inside (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    fwdRate kB L a b β .inside = fwdInsideRate kB L a b β := by rfl

@[simp]
lemma fwdRate_outside (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    fwdRate kB L a b β .outside = fwdOutsideRate kB L a b β := by rfl

/-- Size-biased probability measure `\nu_{O, \rightarrow}(dy) = y^a \beta(dy) / \mathcal{Z}_a`
governing cities infected from the outside in the forward branching approximation. -/
def fwdOutsideMeasure (β : Measure ℝ) (a : ℝ) : Measure ℝ :=
  β.powerBias a

lemma fwdOutsideMeasure_def (β : Measure ℝ) (a : ℝ) :
    fwdOutsideMeasure β a = β.powerBias a := by rfl

/-- Size-biased probability measure
`\nu_{I, \rightarrow}(dy) = y^{1+b} \beta(dy) / \mathcal{Z}_{1+b}` governing cities infected from
the inside in the forward branching approximation. -/
def fwdInsideMeasure (β : Measure ℝ) (b : ℝ) : Measure ℝ :=
  β.powerBias (1 + b)

lemma fwdInsideMeasure_def (β : Measure ℝ) (b : ℝ) :
    fwdInsideMeasure β b = β.powerBias (1 + b) := by rfl

/-- Mode-indexed forward offspring size distribution `\nu_{m, \rightarrow}`. -/
def fwdMeasure (β : Measure ℝ) (a b : ℝ) : InfectionMode → Measure ℝ
  | .inside => fwdInsideMeasure β b
  | .outside => fwdOutsideMeasure β a

@[simp]
lemma fwdMeasure_inside (β : Measure ℝ) (a b : ℝ) :
    fwdMeasure β a b .inside = fwdInsideMeasure β b := by rfl

@[simp]
lemma fwdMeasure_outside (β : Measure ℝ) (a b : ℝ) :
    fwdMeasure β a b .outside = fwdOutsideMeasure β a := by rfl

/-- Backward-in-time expected number `K_{O, \leftarrow}(x)` of outside infectors of a city of size
`x`. -/
def bwdOutsideRate (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) : ℝ :=
  kB * x ^ a * ∫ z, L z * z ^ b ∂β

lemma bwdOutsideRate_def (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    bwdOutsideRate kB L a b β = fun x ↦ kB * x ^ a * ∫ z, L z * z ^ b ∂β := by rfl

@[simp]
lemma bwdOutsideRate_apply (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) :
    bwdOutsideRate kB L a b β x = kB * x ^ a * ∫ z, L z * z ^ b ∂β := by rfl

/-- Backward-in-time expected number `K_{I, \leftarrow}(x)` of inside infectors of a city of size
`x`. -/
def bwdInsideRate (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) : ℝ :=
  kB * x ^ (1 + b) * ∫ z, L z * z ^ (a - 1) ∂β

lemma bwdInsideRate_def (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    bwdInsideRate kB L a b β = fun x ↦ kB * x ^ (1 + b) * ∫ z, L z * z ^ (a - 1) ∂β := by rfl

@[simp]
lemma bwdInsideRate_apply (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) (x : ℝ) :
    bwdInsideRate kB L a b β x = kB * x ^ (1 + b) * ∫ z, L z * z ^ (a - 1) ∂β := by rfl

/-- Mode-indexed backward infector rate `K_{m, \leftarrow}(x)`. -/
def bwdRate (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) : InfectionMode → ℝ → ℝ
  | .inside => bwdInsideRate kB L a b β
  | .outside => bwdOutsideRate kB L a b β

@[simp]
lemma bwdRate_inside (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    bwdRate kB L a b β .inside = bwdInsideRate kB L a b β := by rfl

@[simp]
lemma bwdRate_outside (kB : ℝ) (L : ℝ → ℝ) (a b : ℝ) (β : Measure ℝ) :
    bwdRate kB L a b β .outside = bwdOutsideRate kB L a b β := by rfl

/-- Weighted probability measure
`\nu_{O, \leftarrow}(dy) = L(y) y^b \beta(dy) / \int L(z) z^b \beta(dz)` governing outside
infectors in the backward branching approximation. -/
def bwdOutsideMeasure (β : Measure ℝ) (L : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  β.weighted fun y ↦ Real.toNNReal (L y * y ^ b)

lemma bwdOutsideMeasure_def (β : Measure ℝ) (L : ℝ → ℝ) (b : ℝ) :
    bwdOutsideMeasure β L b = β.weighted fun y ↦ Real.toNNReal (L y * y ^ b) := by rfl

/-- Weighted probability measure
`\nu_{I, \leftarrow}(dy) = L(y) y^{a-1} \beta(dy) / \int L(z) z^{a-1} \beta(dz)` governing inside
infectors in the backward branching approximation. -/
def bwdInsideMeasure (β : Measure ℝ) (L : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  β.weighted fun y ↦ Real.toNNReal (L y * y ^ (a - 1))

lemma bwdInsideMeasure_def (β : Measure ℝ) (L : ℝ → ℝ) (a : ℝ) :
    bwdInsideMeasure β L a = β.weighted fun y ↦ Real.toNNReal (L y * y ^ (a - 1)) := by rfl

/-- Mode-indexed backward infector size distribution `\nu_{m, \leftarrow}`. -/
def bwdMeasure (β : Measure ℝ) (L : ℝ → ℝ) (a b : ℝ) : InfectionMode → Measure ℝ
  | .inside => bwdInsideMeasure β L a
  | .outside => bwdOutsideMeasure β L b

@[simp]
lemma bwdMeasure_inside (β : Measure ℝ) (L : ℝ → ℝ) (a b : ℝ) :
    bwdMeasure β L a b .inside = bwdInsideMeasure β L a := by rfl

@[simp]
lemma bwdMeasure_outside (β : Measure ℝ) (L : ℝ → ℝ) (a b : ℝ) :
    bwdMeasure β L a b .outside = bwdOutsideMeasure β L b := by rfl

/-! ### Survival operators, epidemic burden functionals, transfer operator, and `R_0` -/

/-- Nonlinear survival fixed-point operator
`g ↦ (x ↦ 1 - exp(- K_I(x) \int g d\nu_I - K_O(x) \int g d\nu_O))` governing both forward outbreak
probabilities and backward infection probabilities. -/
def twoModeSurvivalOp (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - Real.exp (-(∑ m : InfectionMode, K m x * ∫ y, g y ∂ν m))

lemma twoModeSurvivalOp_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (g : ℝ → ℝ) :
    twoModeSurvivalOp K ν g =
      fun x ↦ 1 - Real.exp (-(∑ m : InfectionMode, K m x * ∫ y, g y ∂ν m)) := by rfl

@[simp]
lemma twoModeSurvivalOp_apply (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (g : ℝ → ℝ) (x : ℝ) :
    twoModeSurvivalOp K ν g x =
      1 - Real.exp (-(K .inside x * ∫ y, g y ∂ν .inside +
        K .outside x * ∫ y, g y ∂ν .outside)) := by
  simp [twoModeSurvivalOp_def]

/-- Explicit infection probability operator under strategy `(P)`:
`1 - exp(-kB * pVee * (x^a \int y^(b+1) \pi(y) \beta(dy) + x^(b+1) \int y^a \pi(y) \beta(dy)))`. -/
def infectionOpP (kB pVee a b : ℝ) (β : Measure ℝ) (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - Real.exp (-kB * pVee *
    (x ^ a * (∫ y, y ^ (b + 1) * π y ∂β) + x ^ (b + 1) * (∫ y, y ^ a * π y ∂β)))

lemma infectionOpP_def (kB pVee a b : ℝ) (β : Measure ℝ) (π : ℝ → ℝ) :
    infectionOpP kB pVee a b β π =
      fun x ↦ 1 - Real.exp (-kB * pVee *
        (x ^ a * (∫ y, y ^ (b + 1) * π y ∂β) + x ^ (b + 1) * (∫ y, y ^ a * π y ∂β))) := by rfl

@[simp]
lemma infectionOpP_apply (kB pVee a b : ℝ) (β : Measure ℝ) (π : ℝ → ℝ) (x : ℝ) :
    infectionOpP kB pVee a b β π x =
      1 - Real.exp (-kB * pVee *
        (x ^ a * (∫ y, y ^ (b + 1) * π y ∂β) + x ^ (b + 1) * (∫ y, y ^ a * π y ∂β))) := by rfl

/-- Explicit infection probability operator under strategy `(U)`:
`1 - exp(-kB * lVee * (x^a \int y^b \pi(y) \beta(dy) + x^(b+1) \int y^(a-1) \pi(y) \beta(dy)))`. -/
def infectionOpU (kB lVee a b : ℝ) (β : Measure ℝ) (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - Real.exp (-kB * lVee *
    (x ^ a * (∫ y, y ^ b * π y ∂β) + x ^ (b + 1) * (∫ y, y ^ (a - 1) * π y ∂β)))

lemma infectionOpU_def (kB lVee a b : ℝ) (β : Measure ℝ) (π : ℝ → ℝ) :
    infectionOpU kB lVee a b β π =
      fun x ↦ 1 - Real.exp (-kB * lVee *
        (x ^ a * (∫ y, y ^ b * π y ∂β) + x ^ (b + 1) * (∫ y, y ^ (a - 1) * π y ∂β))) := by rfl

@[simp]
lemma infectionOpU_apply (kB lVee a b : ℝ) (β : Measure ℝ) (π : ℝ → ℝ) (x : ℝ) :
    infectionOpU kB lVee a b β π x =
      1 - Real.exp (-kB * lVee *
        (x ^ a * (∫ y, y ^ b * π y ∂β) + x ^ (b + 1) * (∫ y, y ^ (a - 1) * π y ∂β))) := by rfl

/-- Explicit outbreak probability operator under strategy `(P)`, coinciding with `infectionOpP`. -/
def outbreakOpP (kB pVee a b : ℝ) (β : Measure ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  infectionOpP kB pVee a b β η x

@[simp]
lemma outbreakOpP_apply (kB pVee a b : ℝ) (β : Measure ℝ) (η : ℝ → ℝ) (x : ℝ) :
    outbreakOpP kB pVee a b β η x = infectionOpP kB pVee a b β η x := by rfl

/-- Explicit outbreak probability operator under strategy `(U)`:
`1 - exp(-kB * lVee * (x^(a-1) \int y^(1+b) \eta(y) \beta(dy) + x^b \int y^a \eta(y) \beta(dy)))`.
-/
def outbreakOpU (kB lVee a b : ℝ) (β : Measure ℝ) (η : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - Real.exp (-kB * lVee *
    (x ^ (a - 1) * (∫ y, y ^ (1 + b) * η y ∂β) + x ^ b * (∫ y, y ^ a * η y ∂β)))

lemma outbreakOpU_def (kB lVee a b : ℝ) (β : Measure ℝ) (η : ℝ → ℝ) :
    outbreakOpU kB lVee a b β η =
      fun x ↦ 1 - Real.exp (-kB * lVee *
        (x ^ (a - 1) * (∫ y, y ^ (1 + b) * η y ∂β) + x ^ b * (∫ y, y ^ a * η y ∂β))) := by rfl

@[simp]
lemma outbreakOpU_apply (kB lVee a b : ℝ) (β : Measure ℝ) (η : ℝ → ℝ) (x : ℝ) :
    outbreakOpU kB lVee a b β η x =
      1 - Real.exp (-kB * lVee *
        (x ^ (a - 1) * (∫ y, y ^ (1 + b) * η y ∂β) + x ^ b * (∫ y, y ^ a * η y ∂β))) := by rfl

/-- Expected number of eventually infected individuals `I_P = \int pVee * x * \pi_P(x) \beta(dx)`
under strategy `(P)`. -/
def expectedInfectedP (pVee : ℝ) (πP : ℝ → ℝ) (β : Measure ℝ) : ℝ :=
  ∫ x, pVee * x * πP x ∂β

lemma expectedInfectedP_def (pVee : ℝ) (πP : ℝ → ℝ) (β : Measure ℝ) :
    expectedInfectedP pVee πP β = ∫ x, pVee * x * πP x ∂β := by rfl

/-- Expected number of eventually infected individuals `I_U = \int lVee * \pi_U(x) \beta(dx)`
under strategy `(U)`. -/
def expectedInfectedU (lVee : ℝ) (πU : ℝ → ℝ) (β : Measure ℝ) : ℝ :=
  ∫ x, lVee * πU x ∂β

lemma expectedInfectedU_def (lVee : ℝ) (πU : ℝ → ℝ) (β : Measure ℝ) :
    expectedInfectedU lVee πU β = ∫ x, lVee * πU x ∂β := by rfl

/-- Expected number of isolated individuals `Q = \int x * \pi(x) \beta(dx)` under an infection
probability profile `\pi`. -/
def expectedIsolated (π : ℝ → ℝ) (β : Measure ℝ) : ℝ :=
  ∫ x, x * π x ∂β

lemma expectedIsolated_def (π : ℝ → ℝ) (β : Measure ℝ) :
    expectedIsolated π β = ∫ x, x * π x ∂β := by rfl

/-- Two-by-two mean transmission matrix `W_{m₁, m₂} = \langle \nu_{m₁} \mid K_{m₂} \rangle` on
`InfectionMode`. -/
def transmissionMatrix (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) :
    Matrix InfectionMode InfectionMode ℝ :=
  Matrix.of fun m₁ m₂ ↦ ∫ x, K m₂ x ∂ν m₁

lemma transmissionMatrix_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) :
    transmissionMatrix K ν = Matrix.of fun m₁ m₂ ↦ ∫ x, K m₂ x ∂ν m₁ := by rfl

@[simp]
lemma transmissionMatrix_apply (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (m₁ m₂ : InfectionMode) :
    transmissionMatrix K ν m₁ m₂ = ∫ x, K m₂ x ∂ν m₁ := by rfl

/-- Extended non-negative two-by-two transmission matrix
`W^{\ge 0}_{m₁, m₂} = \int⁻ x, ofReal(K_{m₂}(x)) d\nu_{m₁}`. -/
def transmissionMatrixENNReal (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) :
    Matrix InfectionMode InfectionMode ℝ≥0∞ :=
  Matrix.of fun m₁ m₂ ↦ ∫⁻ x, ENNReal.ofReal (K m₂ x) ∂ν m₁

@[simp]
lemma transmissionMatrixENNReal_apply (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (m₁ m₂ : InfectionMode) :
    transmissionMatrixENNReal K ν m₁ m₂ = ∫⁻ x, ENNReal.ofReal (K m₂ x) ∂ν m₁ := by rfl

/-- Rank-two integral transfer operator
`(\mathcal{T} f)(x) = K_I(x) \langle \nu_I \mid f \rangle + K_O(x) \langle \nu_O \mid f \rangle`
on real-valued functions. -/
def transferOp (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ m : InfectionMode, K m x * ∫ y, f y ∂ν m

lemma transferOp_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ) (f : ℝ → ℝ) :
    transferOp K ν f = fun x ↦ ∑ m : InfectionMode, K m x * ∫ y, f y ∂ν m := by rfl

@[simp]
lemma transferOp_apply (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    transferOp K ν f x =
      K .inside x * (∫ y, f y ∂ν .inside) + K .outside x * (∫ y, f y ∂ν .outside) := by
  simp [transferOp_def]

/-- Rank-two integral transfer operator on `ℝ≥0∞`-valued non-negative measurable functions. -/
def transferOpENNReal (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (f : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑ m : InfectionMode, ENNReal.ofReal (K m x) * ∫⁻ y, f y ∂ν m

lemma transferOpENNReal_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (f : ℝ → ℝ≥0∞) :
    transferOpENNReal K ν f =
      fun x ↦ ∑ m : InfectionMode, ENNReal.ofReal (K m x) * ∫⁻ y, f y ∂ν m := by rfl

@[simp]
lemma transferOpENNReal_apply (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (f : ℝ → ℝ≥0∞) (x : ℝ) :
    transferOpENNReal K ν f x =
      ENNReal.ofReal (K .inside x) * (∫⁻ y, f y ∂ν .inside) +
        ENNReal.ofReal (K .outside x) * (∫⁻ y, f y ∂ν .outside) := by
  simp [transferOpENNReal_def]

/-- Dual action `(\mu \mathcal{T})(A) = \sum_m (\int⁻ K_m d\mu) \cdot \nu_m(A)` of the transfer
operator on positive measures. -/
def dualTransferMeasure (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (μ : Measure ℝ) : Measure ℝ :=
  ∑ m : InfectionMode, (∫⁻ x, ENNReal.ofReal (K m x) ∂μ) • ν m

lemma dualTransferMeasure_def (K : InfectionMode → ℝ → ℝ) (ν : InfectionMode → Measure ℝ)
    (μ : Measure ℝ) :
    dualTransferMeasure K ν μ =
      ∑ m : InfectionMode, (∫⁻ x, ENNReal.ofReal (K m x) ∂μ) • ν m := by rfl

/-- Normalized basic reproduction factor
`r^U_0 = \mathcal{Z}_{a+b} + \sqrt{\mathcal{Z}_{2a-1} \mathcal{Z}_{2b+1}}` under strategy `(U)`. -/
def reproFactorU (β : Measure ℝ) (a b : ℝ) : ℝ :=
  cityMoment β (a + b) + Real.sqrt (cityMoment β (2 * a - 1) * cityMoment β (2 * b + 1))

lemma reproFactorU_def (β : Measure ℝ) (a b : ℝ) :
    reproFactorU β a b =
      cityMoment β (a + b) +
        Real.sqrt (cityMoment β (2 * a - 1) * cityMoment β (2 * b + 1)) := by rfl

/-- Normalized basic reproduction factor
`r^P_0 = \mathcal{Z}_{1+a+b} + \sqrt{\mathcal{Z}_{2a} \mathcal{Z}_{2+2b}}` under strategy `(P)`. -/
def reproFactorP (β : Measure ℝ) (a b : ℝ) : ℝ :=
  cityMoment β (1 + a + b) + Real.sqrt (cityMoment β (2 * a) * cityMoment β (2 + 2 * b))

lemma reproFactorP_def (β : Measure ℝ) (a b : ℝ) :
    reproFactorP β a b =
      cityMoment β (1 + a + b) +
        Real.sqrt (cityMoment β (2 * a) * cityMoment β (2 + 2 * b)) := by rfl

/-- Basic reproduction number `R^{(U)}_0 = kB * lVee * r^U_0` under strategy `(U)`. -/
def basicReproU (kB lVee : ℝ) (β : Measure ℝ) (a b : ℝ) : ℝ :=
  kB * lVee * reproFactorU β a b

lemma basicReproU_def (kB lVee : ℝ) (β : Measure ℝ) (a b : ℝ) :
    basicReproU kB lVee β a b = kB * lVee * reproFactorU β a b := by rfl

/-- Basic reproduction number `R^{(P)}_0 = kB * pVee * r^P_0` under strategy `(P)`. -/
def basicReproP (kB pVee : ℝ) (β : Measure ℝ) (a b : ℝ) : ℝ :=
  kB * pVee * reproFactorP β a b

lemma basicReproP_def (kB pVee : ℝ) (β : Measure ℝ) (a b : ℝ) :
    basicReproP kB pVee β a b = kB * pVee * reproFactorP β a b := by rfl

end

end Papers.arxiv_2402_03100
