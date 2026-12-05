module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohabat Tarkeshian, "On the geometry of
   exponential random graphs and applications", arXiv:2404.09680,
   https://arxiv.org/abs/2404.09680. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HalfPlaneStability.Homogenization
public import PaperLib.Combinatorics.MatchingEnumeration.PermanentCapacity
public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite

/-!
# Core Definitions, Markov Random Graphs, Example 2.5, and Generating Polynomials

This module formalizes Section 2 and the core
polynomial/distribution definitions of Sections 3 and 5 of Mohabat Tarkeshian,
*On the geometry of exponential random graphs and applications* (`arXiv:2404.09680`):

- Discrete probability distributions (`ProbabilityTheory.IsProbDist`), positive probability
  distributions, event probabilities, discrete random variables, and Bernoulli random variables
  (lines 63–78).
- **Definition 2.1**: Binary random fields with phases in `{0, 1}`.
- **Definition 2.2**: Neighbourhood systems (punctured and symmetric).
- **Definition 2.3**: Markov random fields (MRFs), positive MRFs, and finite
  Gibbs fields / exponential random graph distributions.
- **Definition 2.4**: The Markov edge-adjacency neighbourhood
  system, homomorphism densities `TauCeti.DenseGraphLimits.homDensityFin`, the star and triangle
  homomorphism identities `|Hom(S_k, G)| = ∑ v, deg(v)^k` and
  `|Hom(△, G)| = 6 * (# triangles in G)`, and the Markov random graph probability distribution on
  spanning subgraphs `G_S`.
- **Example 2.5**: Explicit homomorphism densities and Markov random graph
  weights for all `2^3 = 8` spanning subgraphs of the triangle graph `K_3`.
- **Definitions 3.1, 3.2, 3.4, 3.6 & 5.1–5.4**: Generating polynomials `g_P`, Bernoulli graph
  distributions, stable and real-stable polynomials, strongly Rayleigh distributions, and
  Lorentzian probability distributions.
-/

public section

namespace Papers.arxiv_2404_09680

open Finset SimpleGraph MvPolynomial ProbabilityTheory TauCeti.DenseGraphLimits

/-! ### 1. Finite Probability Distributions and Bernoulli Random Variables -/

section ProbabilitySetup

variable {Ω : Type*}

/-- A probability distribution `P` on `Ω` is positive if `P ω > 0` for all `ω ∈ Ω`
(`extensions--ergms.tex`, line 65). -/
structure IsPositiveProbDist [Fintype Ω] (P : Ω → ℝ) : Prop where
  /-- `P` is a finite probability distribution on `Ω`. -/
  isProbDist : IsProbDist P
  /-- Every outcome has strictly positive probability. -/
  pos : ∀ ω : Ω, 0 < P ω

/-- The probability of an event `A ⊆ Ω` is `P(A) := ∑ a ∈ A, P a`
(`extensions--ergms.tex`, lines 66–67). -/
def eventProb (P : Ω → ℝ) (A : Finset Ω) : ℝ :=
  ∑ a ∈ A, P a

@[simp]
theorem eventProb_apply (P : Ω → ℝ) (A : Finset Ω) :
    eventProb P A = ∑ a ∈ A, P a := by rfl

theorem eventProb_empty (P : Ω → ℝ) : eventProb P ∅ = 0 := by
  rw [eventProb_apply, sum_empty]

theorem eventProb_singleton (P : Ω → ℝ) (ω : Ω) : eventProb P {ω} = P ω := by
  rw [eventProb_apply, sum_singleton]

theorem eventProb_univ [Fintype Ω] {P : Ω → ℝ} (hP : IsProbDist P) :
    eventProb P univ = 1 := by
  rw [eventProb_apply]
  exact hP.sum_eq_one

theorem eventProb_nonneg [Fintype Ω] {P : Ω → ℝ} (hP : IsProbDist P) (A : Finset Ω) :
    0 ≤ eventProb P A := by
  rw [eventProb_apply]
  exact sum_nonneg fun a _ ↦ hP.nonneg a

/-- The probability mass function `p(x) = P(X = x)` of a discrete random variable `X : Ω → ℝ`
(`extensions--ergms.tex`, lines 68–69). -/
noncomputable def pmfOfRV [Fintype Ω] (P : Ω → ℝ) (X : Ω → ℝ) (x : ℝ) : ℝ := by
  classical exact eventProb P (univ.filter fun ω ↦ X ω = x)

theorem pmfOfRV_def [Fintype Ω] [DecidableEq ℝ] (P : Ω → ℝ) (X : Ω → ℝ) (x : ℝ) :
    pmfOfRV P X x = ∑ ω ∈ univ.filter (fun ω ↦ X ω = x), P ω := by
  unfold pmfOfRV eventProb
  congr 1
  exact filter_congr_decidable _ _ _

/-- The Bernoulli random variable distribution on `{0, 1}` (represented as `Fin 2`) with parameter
`p ∈ [0, 1]` (`extensions--ergms.tex`, lines 71–78). -/
def bernoulliDist (p : ℝ) (i : Fin 2) : ℝ :=
  if i = 1 then p else 1 - p

@[simp]
theorem bernoulliDist_zero (p : ℝ) : bernoulliDist p 0 = 1 - p := by rfl

@[simp]
theorem bernoulliDist_one (p : ℝ) : bernoulliDist p 1 = p := by rfl

theorem isProbDist_bernoulliDist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (bernoulliDist p) := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_two]

end ProbabilitySetup

/-! ### 2. Random Fields, Neighbourhood Systems, and Markov Random Fields (§2.1) -/

section MarkovRandomFields

variable {Ω : Type*}

/-- **Definition 2.1**: The binary configuration space `{0, 1}^Ω` of a
random field `X = {X_ω}_{ω ∈ Ω}` with phases in `{0, 1}` (`extensions--ergms.tex`, lines 86–90). -/
abbrev Config (Ω : Type*) : Type _ := Ω → Fin 2

/-- Coordinate random variable `X_ω : {0, 1}^Ω → ℝ` sending a configuration `x` to `x_ω ∈ {0, 1}`
(`extensions--ergms.tex`, lines 87–88). -/
def coordRV (ω : Ω) (x : Config Ω) : ℝ :=
  ((x ω : ℕ) : ℝ)

@[simp]
theorem coordRV_apply (ω : Ω) (x : Config Ω) : coordRV ω x = ((x ω : ℕ) : ℝ) := by rfl

/-- **Definition 2.2**: A neighbourhood system `N = {N_ω ⊆ Ω}_{ω ∈ Ω}`
on `Ω` has punctured neighbourhoods (`ω ∉ N_ω`) and symmetric neighbourhoods
(`ω₁ ∈ N_{ω₂} ↔ ω₂ ∈ N_{ω₁}`) (`extensions--ergms.tex`, lines 94–100). -/
structure NeighbourhoodSystem (Ω : Type*) where
  /-- The punctured neighbourhood `N_ω ⊆ Ω` of each element `ω ∈ Ω`. -/
  nbhd : Ω → Set Ω
  /-- Puncturedness: `ω ∉ N_ω` for all `ω ∈ Ω`. -/
  punctured : ∀ ω : Ω, ω ∉ nbhd ω
  /-- Symmetry: `ω₁ ∈ N_{ω₂} ↔ ω₂ ∈ N_{ω₁}` for all `ω₁, ω₂ ∈ Ω`. -/
  symm : ∀ ω₁ ω₂ : Ω, ω₁ ∈ nbhd ω₂ ↔ ω₂ ∈ nbhd ω₁

/-- Every neighbourhood system on `Ω` canonically defines a `SimpleGraph Ω`. -/
def NeighbourhoodSystem.toSimpleGraph (N : NeighbourhoodSystem Ω) : SimpleGraph Ω where
  Adj ω₁ ω₂ := ω₂ ∈ N.nbhd ω₁
  symm := ⟨fun _ _ h ↦ (N.symm _ _).mp h⟩
  loopless := ⟨N.punctured⟩

@[simp]
theorem NeighbourhoodSystem.toSimpleGraph_adj (N : NeighbourhoodSystem Ω) (ω₁ ω₂ : Ω) :
    N.toSimpleGraph.Adj ω₁ ω₂ ↔ ω₂ ∈ N.nbhd ω₁ := by rfl

/-- Two configurations `x, y ∈ {0, 1}^Ω` agree on a subset `A ⊆ Ω` (`X_A = x_A`). -/
def AgreeOn (A : Set Ω) (x y : Config Ω) : Prop :=
  ∀ ω ∈ A, x ω = y ω

@[simp]
theorem agreeOn_iff (A : Set Ω) (x y : Config Ω) :
    AgreeOn A x y ↔ ∀ ω ∈ A, x ω = y ω := by rfl

/-- Conditional probability `P(X_ω = x_ω | X_A = x_A)` on `{0, 1}^Ω`
(`extensions--ergms.tex`, lines 103–107). -/
noncomputable def condProbOn [Fintype Ω] (P : Config Ω → ℝ) (ω : Ω) (A : Set Ω)
    (x : Config Ω) : ℝ := by
  classical
  exact (∑ y ∈ univ.filter (fun y : Config Ω ↦ y ω = x ω ∧ AgreeOn A y x), P y) /
    (∑ y ∈ univ.filter (fun y : Config Ω ↦ AgreeOn A y x), P y)

/-- **Definition 2.3**: A Markov random field (MRF) with respect to a
neighbourhood system `N` is a probability distribution `P` on `{0, 1}^Ω` such that for all `ω ∈ Ω`
and `x ∈ {0, 1}^Ω`, `P(X_ω = x_ω | X_{Ω \ {ω}} = x_{Ω \ {ω}}) = P(X_ω = x_ω | X_{N_ω} = x_{N_ω})`
(`extensions--ergms.tex`, lines 102–108). -/
structure IsMarkovRandomField [Fintype Ω] [DecidableEq Ω] (N : NeighbourhoodSystem Ω)
    (P : Config Ω → ℝ) : Prop where
  /-- `P` is a finite probability distribution on `{0, 1}^Ω`. -/
  isProbDist : IsProbDist P
  /-- Local Markov conditional-independence condition. -/
  markov_cond : ∀ (ω : Ω) (x : Config Ω),
    condProbOn P ω ({ω}ᶜ : Set Ω) x = condProbOn P ω (N.nbhd ω) x

/-- **Definition 2.3** (`\label{def:mrf}`, line 108): A positive Markov random field is a Markov
random field with `P(X = x) > 0` for all `x ∈ {0, 1}^Ω`. -/
structure IsPositiveMarkovRandomField [Fintype Ω] [DecidableEq Ω] (N : NeighbourhoodSystem Ω)
    (P : Config Ω → ℝ) : Prop extends IsMarkovRandomField N P where
  pos : ∀ x : Config Ω, 0 < P x

/-- A subset `C ⊆ Ω` is a clique of a neighbourhood system `N` if every pair of distinct elements
of `C` are neighbours in `N` (`extensions--ergms.tex`, line 120). -/
def NeighbourhoodSystem.IsClique (N : NeighbourhoodSystem Ω) (C : Finset Ω) : Prop :=
  (C : Set Ω).Pairwise fun ω₁ ω₂ ↦ ω₂ ∈ N.nbhd ω₁

@[simp]
theorem NeighbourhoodSystem.isClique_iff (N : NeighbourhoodSystem Ω) (C : Finset Ω) :
    N.IsClique C ↔ (C : Set Ω).Pairwise fun ω₁ ω₂ ↦ ω₂ ∈ N.nbhd ω₁ := by rfl

/-- Energy function `E_P(x) = ∑ C ∈ Cliques(N), P_C(x)` of a finite Gibbs field with clique
potentials `potential : Finset Ω → Config Ω → ℝ` (`extensions--ergms.tex`, line 120). -/
noncomputable def gibbsEnergy [Fintype Ω] (N : NeighbourhoodSystem Ω)
    (potential : Finset Ω → Config Ω → ℝ) (x : Config Ω) : ℝ := by
  classical
  exact ∑ C ∈ univ.filter N.IsClique, potential C x

/-- Unnormalized Gibbs weight `exp(-(1 / T) * E_P(x))` (`extensions--ergms.tex`, lines 118–120). -/
noncomputable def gibbsWeight [Fintype Ω] (T : ℝ) (N : NeighbourhoodSystem Ω)
    (potential : Finset Ω → Config Ω → ℝ) (x : Config Ω) : ℝ :=
  Real.exp (-(1 / T) * gibbsEnergy N potential x)

@[simp]
theorem gibbsWeight_pos [Fintype Ω] (T : ℝ) (N : NeighbourhoodSystem Ω)
    (potential : Finset Ω → Config Ω → ℝ) (x : Config Ω) :
    0 < gibbsWeight T N potential x :=
  Real.exp_pos _

end MarkovRandomFields

/-! ### 3. Markov Neighbourhood System, Homomorphism Densities, and Markov Random Graphs -/

section MarkovRandomGraphs

variable {V : Type*}

/-- Two edges `e₁, e₂` of `G` share a vertex (`e₁ ∩ e₂ ≠ ∅`). -/
def EdgesShareVertex {G : SimpleGraph V} (e₁ e₂ : G.edgeSet) : Prop :=
  ∃ v : V, v ∈ (e₁.1 : Sym2 V) ∧ v ∈ (e₂.1 : Sym2 V)

@[simp]
theorem edgesShareVertex_iff {G : SimpleGraph V} (e₁ e₂ : G.edgeSet) :
    EdgesShareVertex e₁ e₂ ↔ ∃ v : V, v ∈ (e₁.1 : Sym2 V) ∧ v ∈ (e₂.1 : Sym2 V) := by rfl

theorem edgesShareVertex_symm {G : SimpleGraph V} {e₁ e₂ : G.edgeSet}
    (h : EdgesShareVertex e₁ e₂) : EdgesShareVertex e₂ e₁ :=
  let ⟨v, h1, h2⟩ := h; ⟨v, h2, h1⟩

/-- **Definition 2.4** (`\label{def:markovrandomgraph}`, lines 127–129): The Markov neighbourhood
system on the edge set `E` of a graph `G = (V, E)` defined by edge adjacency:
`N_e := {e' ∈ E \ {e} : e, e' share a vertex}`. -/
def markovNeighbourhoodSystem (G : SimpleGraph V) : NeighbourhoodSystem G.edgeSet where
  nbhd e := {e' : G.edgeSet | e' ≠ e ∧ EdgesShareVertex e e'}
  punctured _ h := h.1 rfl
  symm _ _ := ⟨fun ⟨hne, hsh⟩ ↦ ⟨hne.symm, edgesShareVertex_symm hsh⟩,
    fun ⟨hne, hsh⟩ ↦ ⟨hne.symm, edgesShareVertex_symm hsh⟩⟩

@[simp]
theorem mem_markovNeighbourhoodSystem_iff {G : SimpleGraph V} (e e' : G.edgeSet) :
    e' ∈ (markovNeighbourhoodSystem G).nbhd e ↔ e' ≠ e ∧ EdgesShareVertex e e' := by rfl

/-- **Definition 2.4** (`\label{def:markovrandomgraph}`, line 135): The spanning subgraph
`G_S = (V, S)` of `G` defined by a subset of edges `S ⊆ E(G)`. -/
def spanningSubgraph (G : SimpleGraph V) (S : Finset G.edgeSet) : SimpleGraph V where
  Adj u w := s(u, w) ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by
    obtain ⟨e, _, he⟩ := mem_map.mp h
    exact G.loopless.irrefl u (G.mem_edgeSet.mp (he ▸ e.2))⟩

instance instDecidableRelSpanningSubgraphAdj [DecidableEq V] (G : SimpleGraph V)
    (S : Finset G.edgeSet) : DecidableRel (spanningSubgraph G S).Adj := fun u w ↦
  inferInstanceAs (Decidable (s(u, w) ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩))

@[simp]
theorem spanningSubgraph_adj {G : SimpleGraph V} (S : Finset G.edgeSet) (u w : V) :
    (spanningSubgraph G S).Adj u w ↔
      s(u, w) ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by rfl

theorem spanningSubgraph_adj_iff_exists {G : SimpleGraph V} (S : Finset G.edgeSet) (u w : V) :
    (spanningSubgraph G S).Adj u w ↔
      ∃ h : G.Adj u w, (⟨s(u, w), G.mem_edgeSet.mpr h⟩ : G.edgeSet) ∈ S := by
  rw [spanningSubgraph_adj, mem_map]
  refine ⟨?_, fun ⟨hadj, hmem⟩ ↦ ⟨⟨s(u, w), G.mem_edgeSet.mpr hadj⟩, hmem, rfl⟩⟩
  rintro ⟨⟨e, he⟩, hmem, hval⟩
  change e = s(u, w) at hval
  subst hval
  exact ⟨G.mem_edgeSet.mp he, hmem⟩

@[simp]
theorem spanningSubgraph_empty (G : SimpleGraph V) :
    spanningSubgraph G ∅ = ⊥ := by
  ext u w
  simp

@[simp]
theorem spanningSubgraph_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    spanningSubgraph G univ = G := by
  ext u w
  rw [spanningSubgraph_adj_iff_exists]
  simp

theorem spanningSubgraph_le (G : SimpleGraph V) (S : Finset G.edgeSet) :
    spanningSubgraph G S ≤ G := by
  intro u w h
  exact (spanningSubgraph_adj_iff_exists S u w |>.mp h).1

@[simp]
theorem card_edgeFinset_spanningSubgraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset G.edgeSet) :
    (spanningSubgraph G S).edgeFinset.card = S.card := by
  have heq : (spanningSubgraph G S).edgeFinset = S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext e
    rw [mem_edgeFinset]
    induction e using Sym2.ind with
    | h u w => exact spanningSubgraph_adj S u w
  rw [heq, card_map]

/-- Handshaking identity on spanning subgraphs: `∑ v, deg_{G_S}(v) = 2 * |S|`. -/
theorem sum_degree_spanningSubgraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset G.edgeSet) :
    ∑ v : V, (spanningSubgraph G S).degree v = 2 * S.card := by
  rw [sum_degrees_eq_twice_card_edges, card_edgeFinset_spanningSubgraph]

/-- The triangle graph `△ = K_3` on `Fin 3` (`extensions--ergms.tex`, line 130). -/
abbrev triangleGraph : SimpleGraph (Fin 3) := ⊤

/-- **Definition 2.4** (`\label{def:markovrandomgraph}`, line 134):
`|Hom(S_k, G)| = ∑ v ∈ V(G), deg(v)^k`, where `S_k = SimpleGraph.starGraph (none : Option (Fin k))`.
-/
theorem card_hom_starGraph_eq_sum_degree_pow [Fintype V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Nat.card (SimpleGraph.starGraph (none : Option (Fin k)) →g G) = ∑ v : V, G.degree v ^ k := by
  classical
  rw [SimpleGraph.card_hom_eq_card_adjPreservingMaps]
  have hcond : ∀ f : Option (Fin k) → V,
      (∀ u w : Option (Fin k), (SimpleGraph.starGraph (none : Option (Fin k))).Adj u w →
        G.Adj (f u) (f w)) ↔
        ∀ i : Fin k, f (some i) ∈ G.neighborFinset (f none) := fun f ↦ by
    refine ⟨fun h i ↦ (G.mem_neighborFinset _ _).mpr
      (h none (some i) (SimpleGraph.starGraph_center_adj (Option.some_ne_none i).symm)),
      fun h u w hadj ↦ ?_⟩
    rw [SimpleGraph.starGraph_adj] at hadj
    rcases hadj with ⟨hne, rfl | rfl⟩
    · cases w with
      | none => exact absurd rfl hne
      | some i => exact (G.mem_neighborFinset _ _).mp (h i)
    · cases u with
      | none => exact absurd rfl hne
      | some i => exact G.adj_symm ((G.mem_neighborFinset _ _).mp (h i))
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilter : (univ.filter fun f : Option (Fin k) → V ↦
      ∀ u w : Option (Fin k), (SimpleGraph.starGraph (none : Option (Fin k))).Adj u w →
        G.Adj (f u) (f w)) =
      univ.filter fun f : Option (Fin k) → V ↦
        ∀ i : Fin k, f (some i) ∈ G.neighborFinset (f none) := by
    ext f; simp only [mem_filter, mem_univ, true_and]; exact hcond f
  rw [hfilter]
  have hfib : (univ.filter fun f : Option (Fin k) → V ↦
      ∀ i : Fin k, f (some i) ∈ G.neighborFinset (f none)) =
      univ.biUnion fun v : V ↦
        (Fintype.piFinset fun _ : Fin k ↦ G.neighborFinset v).map
          ⟨fun g : Fin k → V ↦ Option.elim' v g, fun g₁ g₂ h ↦ by
            ext i
            exact congrFun h (some i)⟩ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_map, Fintype.mem_piFinset]
    refine ⟨fun hf ↦ ⟨f none, fun i ↦ f (some i), hf, by ext (_ | i) <;> rfl⟩, ?_⟩
    rintro ⟨v, g, hg, rfl⟩ i
    exact hg i
  rw [hfib, card_biUnion]
  · refine sum_congr rfl fun v _ ↦ ?_
    rw [card_map, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
      card_neighborFinset_eq_degree]
  · intro v₁ _ v₂ _ hne
    refine Finset.disjoint_left.mpr fun f h1 h2 ↦ ?_
    simp only [mem_map] at h1 h2
    obtain ⟨g₁, _, rfl⟩ := h1
    obtain ⟨g₂, _, heq⟩ := h2
    exact hne (congrFun heq none).symm

/-- **Definition 2.4** (`\label{def:markovrandomgraph}`, line 134):
`|Hom(△, G)| = 6 * (# triangles in G)`. -/
theorem card_hom_triangleGraph_eq_six_mul_card_cliqueFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.card (triangleGraph →g G) = 6 * (G.cliqueFinset 3).card := by
  simpa [Nat.factorial] using SimpleGraph.card_top_hom (V := Fin 3) (G := G)

/-- Star homomorphism density `t(S_k, G) = (∑ v, deg(v)^k) / |V(G)|^{k+1}`
(`extensions--ergms.tex`, lines 133–134). -/
noncomputable def starHomDensity [Fintype V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ) ^ k) / (Fintype.card V : ℝ) ^ (k + 1)

@[simp]
theorem starHomDensity_apply [Fintype V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    starHomDensity k G = (∑ v : V, (G.degree v : ℝ) ^ k) / (Fintype.card V : ℝ) ^ (k + 1) := by rfl

theorem homDensityFin_starGraph_eq [Fintype V] (k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    homDensityFin (SimpleGraph.starGraph (none : Option (Fin k))) G = starHomDensity k G := by
  rw [homDensityFin_def, card_hom_starGraph_eq_sum_degree_pow, starHomDensity_apply]
  congr 1
  · push_cast; rfl
  · rw [Fintype.card_option, Fintype.card_fin]

/-- Triangle homomorphism density `t(△, G) = 6 * (# triangles in G) / |V(G)|^3`
(`extensions--ergms.tex`, lines 133–134). -/
noncomputable def triangleHomDensity [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (6 * (G.cliqueFinset 3).card : ℝ) / (Fintype.card V : ℝ) ^ 3

@[simp]
theorem triangleHomDensity_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    triangleHomDensity G = (6 * (G.cliqueFinset 3).card : ℝ) / (Fintype.card V : ℝ) ^ 3 := by rfl

theorem homDensityFin_triangleGraph_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    homDensityFin triangleGraph G = triangleHomDensity G := by
  rw [homDensityFin_top_fin_three, triangleHomDensity_apply]

/-- Parameters `(T, β, β_1, β_2, …)` of a Markov random graph model (`T > 0`, `β, β_k ∈ ℝ`)
(`extensions--ergms.tex`, lines 136–138). -/
structure MarkovGraphParams where
  /-- Temperature parameter `T > 0`. -/
  T : ℝ
  /-- Positivity of the temperature parameter `T > 0`. -/
  hT : 0 < T
  /-- Triangle homomorphism density parameter `β ∈ ℝ`. -/
  β : ℝ
  /-- `k`-star homomorphism density parameters `β_k ∈ ℝ`. -/
  βStar : ℕ → ℝ

/-- Update the edge parameter `β_1` of a Markov random graph model while keeping `T`, `β`, and all
higher star parameters `β_k` (`k ≠ 1`) fixed (`extensions--ergms.tex`, lines 292–296). -/
def MarkovGraphParams.withBeta1 (params : MarkovGraphParams) (β₁' : ℝ) : MarkovGraphParams where
  T := params.T
  hT := params.hT
  β := params.β
  βStar k := if k = 1 then β₁' else params.βStar k

@[simp]
theorem MarkovGraphParams.withBeta1_T (params : MarkovGraphParams) (β₁' : ℝ) :
    (params.withBeta1 β₁').T = params.T := by rfl

@[simp]
theorem MarkovGraphParams.withBeta1_β (params : MarkovGraphParams) (β₁' : ℝ) :
    (params.withBeta1 β₁').β = params.β := by rfl

@[simp]
theorem MarkovGraphParams.withBeta1_βStar_one (params : MarkovGraphParams) (β₁' : ℝ) :
    (params.withBeta1 β₁').βStar 1 = β₁' := by rfl

@[simp]
theorem MarkovGraphParams.withBeta1_βStar_of_ne (params : MarkovGraphParams) (β₁' : ℝ)
    {k : ℕ} (hk : k ≠ 1) :
    (params.withBeta1 β₁').βStar k = params.βStar k := by
  change (if k = 1 then β₁' else params.βStar k) = params.βStar k
  simp [hk]

/-- **Definition 2.4** (`\label{def:markovrandomgraph}`, line 132): The exponent term
`β t(△, G_S) + ∑_{k=1}^{max deg(G_S)} β_k t(S_k, G_S)` of a Markov random graph on `G`. -/
noncomputable def markovGraphExponent [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (params : MarkovGraphParams) (S : Finset G.edgeSet) : ℝ :=
  let GS := spanningSubgraph G S
  params.β * triangleHomDensity GS +
    ∑ k ∈ Icc 1 GS.maxDegree, params.βStar k * starHomDensity k GS

theorem markovGraphExponent_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (params : MarkovGraphParams) (S : Finset G.edgeSet) :
    markovGraphExponent G params S =
      params.β * triangleHomDensity (spanningSubgraph G S) +
        ∑ k ∈ Icc 1 (spanningSubgraph G S).maxDegree,
          params.βStar k * starHomDensity k (spanningSubgraph G S) := by rfl

/-- **Definition 2.4** (`\label{def:markovrandomgraph}`, line 132): Unnormalized Gibbs weight
`exp((1 / T) * (β t(△, G_S) + ∑_{k=1}^{max deg(G_S)} β_k t(S_k, G_S)))` of `S ⊆ E(G)`. -/
noncomputable def markovGraphWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (params : MarkovGraphParams) (S : Finset G.edgeSet) : ℝ :=
  Real.exp ((1 / params.T) * markovGraphExponent G params S)

theorem markovGraphWeight_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (params : MarkovGraphParams) (S : Finset G.edgeSet) :
    markovGraphWeight G params S =
      Real.exp ((1 / params.T) * markovGraphExponent G params S) := by rfl

@[simp]
theorem markovGraphWeight_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (params : MarkovGraphParams) (S : Finset G.edgeSet) :
    0 < markovGraphWeight G params S :=
  Real.exp_pos _

/-- Partition function (normalizing constant) `Z = ∑_{S ⊆ E(G)} markovGraphWeight G params S`. -/
noncomputable def markovGraphZ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) : ℝ :=
  ∑ S : Finset G.edgeSet, markovGraphWeight G params S

theorem markovGraphZ_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) :
    markovGraphZ G params = ∑ S : Finset G.edgeSet, markovGraphWeight G params S := by rfl

@[simp]
theorem markovGraphZ_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) :
    0 < markovGraphZ G params :=
  sum_pos (fun S _ ↦ markovGraphWeight_pos G params S) univ_nonempty

/-- **Definition 2.4** (`\label{def:markovrandomgraph}`, line 132): The normalized probability
distribution `P(S)` of the Markov random graph on `G`. -/
noncomputable def markovGraphProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) (S : Finset G.edgeSet) : ℝ :=
  markovGraphWeight G params S / markovGraphZ G params

theorem markovGraphProb_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) (S : Finset G.edgeSet) :
    markovGraphProb G params S = markovGraphWeight G params S / markovGraphZ G params := by rfl

@[simp]
theorem markovGraphProb_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) (S : Finset G.edgeSet) :
    0 < markovGraphProb G params S :=
  div_pos (markovGraphWeight_pos G params S) (markovGraphZ_pos G params)

theorem isPositiveProbDist_markovGraphProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) :
    IsPositiveProbDist (markovGraphProb G params) := by
  refine ⟨isProbDist_iff.mpr ⟨fun S ↦ (markovGraphProb_pos G params S).le, ?_⟩,
    markovGraphProb_pos G params⟩
  simp_rw [markovGraphProb_def, ← sum_div]
  exact div_self (markovGraphZ_pos G params).ne'

theorem isProbDist_markovGraphProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (params : MarkovGraphParams) :
    IsProbDist (markovGraphProb G params) :=
  (isPositiveProbDist_markovGraphProb G params).isProbDist

theorem maxDegree_spanningSubgraph_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (spanningSubgraph G ∅).maxDegree = 0 := by
  rw [SimpleGraph.maxDegree_eq_zero_iff]
  exact spanningSubgraph_empty G

theorem cliqueFinset_spanningSubgraph_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (spanningSubgraph G ∅).cliqueFinset 3 = ∅ := by
  ext s
  simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]
  rintro ⟨hcl, hsc⟩
  have h1 : 1 < s.card := by omega
  obtain ⟨u, hu, w, hw, huw⟩ := one_lt_card.mp h1
  have hadj := hcl hu hw huw
  simp at hadj

@[simp]
theorem markovGraphExponent_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (params : MarkovGraphParams) :
    markovGraphExponent G params ∅ = 0 := by
  rw [markovGraphExponent_def, maxDegree_spanningSubgraph_empty]
  have htri : triangleHomDensity (spanningSubgraph G ∅) = 0 := by
    rw [triangleHomDensity_apply, cliqueFinset_spanningSubgraph_empty]
    simp
  rw [htri]
  simp

@[simp]
theorem markovGraphWeight_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (params : MarkovGraphParams) :
    markovGraphWeight G params ∅ = 1 := by
  rw [markovGraphWeight_def, markovGraphExponent_empty, mul_zero, Real.exp_zero]

end MarkovRandomGraphs

/-! ### 4. Example 2.5: The Triangle Graph `K_3` -/

section CubicExample

/-- The complete graph `K_3` on `Fin 3` (`extensions--ergms.tex`, lines 140–183). -/
abbrev K3 : SimpleGraph (Fin 3) := ⊤

/-- The first edge `e_1 = {0, 1}` of `K_3`. -/
def k3Edge1 : K3.edgeSet := ⟨s(0, 1), by decide⟩
/-- The second edge `e_2 = {0, 2}` of `K_3`. -/
def k3Edge2 : K3.edgeSet := ⟨s(0, 2), by decide⟩
/-- The third edge `e_3 = {1, 2}` of `K_3`. -/
def k3Edge3 : K3.edgeSet := ⟨s(1, 2), by decide⟩

theorem k3Edge1_ne_k3Edge2 : k3Edge1 ≠ k3Edge2 := by decide
theorem k3Edge1_ne_k3Edge3 : k3Edge1 ≠ k3Edge3 := by decide
theorem k3Edge2_ne_k3Edge3 : k3Edge2 ≠ k3Edge3 := by decide

theorem univ_k3_edgeSet :
    (univ : Finset K3.edgeSet) = {k3Edge1, k3Edge2, k3Edge3} := by
  decide

theorem card_k3_edgeSet : Fintype.card K3.edgeSet = 3 := by
  change (univ : Finset K3.edgeSet).card = 3
  rw [univ_k3_edgeSet]
  decide

private lemma k3_spanning_degree_values (S : Finset K3.edgeSet) :
    (S.card = 1 → (spanningSubgraph K3 S).maxDegree = 1) ∧
    (S.card = 2 → (spanningSubgraph K3 S).maxDegree = 2 ∧
      (∑ v : Fin 3, (spanningSubgraph K3 S).degree v ^ 2) = 6) ∧
    (S.card = 3 → (spanningSubgraph K3 S).maxDegree = 2 ∧
      (∑ v : Fin 3, (spanningSubgraph K3 S).degree v ^ 2) = 12) := by
  have hmem : S ∈ ({k3Edge1, k3Edge2, k3Edge3} : Finset K3.edgeSet).powerset := by
    rw [← univ_k3_edgeSet, mem_powerset]
    exact subset_univ S
  have hpow : ∀ T ∈ ({k3Edge1, k3Edge2, k3Edge3} : Finset K3.edgeSet).powerset,
      (T.card = 1 → (spanningSubgraph K3 T).maxDegree = 1) ∧
      (T.card = 2 → (spanningSubgraph K3 T).maxDegree = 2 ∧
        (∑ v : Fin 3, (spanningSubgraph K3 T).degree v ^ 2) = 6) ∧
      (T.card = 3 → (spanningSubgraph K3 T).maxDegree = 2 ∧
        (∑ v : Fin 3, (spanningSubgraph K3 T).degree v ^ 2) = 12) := by
    decide
  exact hpow S hmem

private lemma k3_spanning_cliqueFinset_eq_empty {S : Finset K3.edgeSet} (hS : S.card < 3) :
    (spanningSubgraph K3 S).cliqueFinset 3 = ∅ := by
  ext s
  simp only [mem_cliqueFinset_iff, notMem_empty, iff_false]
  rintro ⟨hcl, hscard⟩
  have hs_univ : s = univ := eq_univ_of_card s hscard
  subst hs_univ
  have hsub : (univ : Finset K3.edgeSet) ⊆ S := by
    intro e _
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | h u w =>
      have huw : u ≠ w := K3.ne_of_adj (K3.mem_edgeSet.mp he)
      have hadj := hcl (mem_univ u) (mem_univ w) huw
      exact ((spanningSubgraph_adj_iff_exists S u w).mp hadj).2
  have hle := card_le_card hsub
  rw [show (univ : Finset K3.edgeSet).card = 3 from card_k3_edgeSet] at hle
  omega

private lemma k3_spanning_cliqueFinset_card_three {S : Finset K3.edgeSet} (hS : S.card = 3) :
    ((spanningSubgraph K3 S).cliqueFinset 3).card = 1 := by
  have hSu : S = univ := eq_univ_of_card S (hS.trans card_k3_edgeSet.symm)
  subst hSu
  have heq : ((spanningSubgraph K3 univ).cliqueFinset 3) = {univ} := by
    ext s
    simp only [mem_cliqueFinset_iff, mem_singleton]
    refine ⟨fun ⟨_, hsc⟩ ↦ eq_univ_of_card s hsc, ?_⟩
    rintro rfl
    refine ⟨fun u _ w _ huw ↦ ?_, by simp⟩
    rw [spanningSubgraph_adj_iff_exists]
    exact ⟨huw, mem_univ _⟩
  rw [heq, card_singleton]

/-- **Example 2.5** (`\label{ex:cubicdef}`, lines 155–157):
For `S = ∅` (`|S| = 0`), `P(∅) ∝ exp((1 / T) * 0) = 1`. -/
theorem markovGraphWeight_K3_card_zero (params : MarkovGraphParams)
    {S : Finset K3.edgeSet} (hS : S.card = 0) :
    markovGraphWeight K3 params S = 1 := by
  rw [card_eq_zero.mp hS, markovGraphWeight_empty]

/-- **Example 2.5** (`\label{ex:cubicdef}`, lines 158–162):
For any `1`-edge subset `S ⊆ E(K_3)`, `t(S_1, G_S) = 2 / 9` and
`P(S) ∝ exp((2 / (9 * T)) * β_1)`. -/
theorem starHomDensity_K3_card_one {S : Finset K3.edgeSet} (hS : S.card = 1) :
    starHomDensity 1 (spanningSubgraph K3 S) = 2 / 9 := by
  rw [starHomDensity_apply, Fintype.card_fin]
  have h1 := sum_degree_spanningSubgraph K3 S
  rw [hS] at h1
  have hsum : (∑ v : Fin 3, ((spanningSubgraph K3 S).degree v : ℝ) ^ 1) = 2 := by
    exact_mod_cast (by simpa using h1)
  rw [hsum]
  norm_num

theorem markovGraphWeight_K3_card_one (params : MarkovGraphParams)
    {S : Finset K3.edgeSet} (hS : S.card = 1) :
    markovGraphWeight K3 params S =
      Real.exp (2 / (9 * params.T) * params.βStar 1) := by
  have hmax := (k3_spanning_degree_values S).1 hS
  rw [markovGraphWeight_def, markovGraphExponent_def, hmax]
  have htri0 : triangleHomDensity (spanningSubgraph K3 S) = 0 := by
    rw [triangleHomDensity_apply, k3_spanning_cliqueFinset_eq_empty (by omega)]; simp
  have hIcc : Icc 1 1 = ({1} : Finset ℕ) := rfl
  rw [htri0, hIcc, sum_singleton, starHomDensity_K3_card_one hS]
  congr 1
  ring

/-- **Example 2.5** (`\label{ex:cubicdef}`, lines 163–171):
For any `2`-edge subset `S ⊆ E(K_3)`, `t(S_1, G_S) = 4 / 9`, `t(S_2, G_S) = 6 / 27`, and
`P(S) ∝ exp((4 / (9 * T)) * β_1 + (6 / (27 * T)) * β_2)`. -/
theorem starHomDensity_K3_card_two {S : Finset K3.edgeSet} (hS : S.card = 2) :
    starHomDensity 1 (spanningSubgraph K3 S) = 4 / 9 ∧
      starHomDensity 2 (spanningSubgraph K3 S) = 6 / 27 := by
  obtain ⟨_, hd2⟩ := (k3_spanning_degree_values S).2.1 hS
  have hd1 := sum_degree_spanningSubgraph K3 S
  rw [hS] at hd1
  refine ⟨?_, ?_⟩
  · rw [starHomDensity_apply, Fintype.card_fin]
    have hsum : (∑ v : Fin 3, ((spanningSubgraph K3 S).degree v : ℝ) ^ 1) = 4 := by
      exact_mod_cast (by simpa using hd1)
    rw [hsum]; norm_num
  · rw [starHomDensity_apply, Fintype.card_fin]
    have hsum : (∑ v : Fin 3, ((spanningSubgraph K3 S).degree v : ℝ) ^ 2) = 6 := by
      exact_mod_cast hd2
    rw [hsum]; norm_num

theorem markovGraphWeight_K3_card_two (params : MarkovGraphParams)
    {S : Finset K3.edgeSet} (hS : S.card = 2) :
    markovGraphWeight K3 params S =
      Real.exp (4 / (9 * params.T) * params.βStar 1 +
        6 / (27 * params.T) * params.βStar 2) := by
  obtain ⟨hmax, _⟩ := (k3_spanning_degree_values S).2.1 hS
  obtain ⟨hs1, hs2⟩ := starHomDensity_K3_card_two hS
  rw [markovGraphWeight_def, markovGraphExponent_def, hmax]
  have htri0 : triangleHomDensity (spanningSubgraph K3 S) = 0 := by
    rw [triangleHomDensity_apply, k3_spanning_cliqueFinset_eq_empty (by omega)]; simp
  have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [htri0, hIcc, sum_pair (by decide), hs1, hs2]
  congr 1
  ring

/-- **Example 2.5** (`\label{ex:cubicdef}`, lines 172–182):
For the `3`-edge subset `S = E(K_3)`, `t(S_1, G_S) = 6 / 9`, `t(S_2, G_S) = 12 / 27`,
`t(C_3, G_S) = 6 / 27`, and
`P(S) ∝ exp((6 / (9 * T)) * β_1 + (12 / (27 * T)) * β_2 + (6 / (27 * T)) * β)`. -/
theorem homDensities_K3_card_three {S : Finset K3.edgeSet} (hS : S.card = 3) :
    starHomDensity 1 (spanningSubgraph K3 S) = 6 / 9 ∧
      starHomDensity 2 (spanningSubgraph K3 S) = 12 / 27 ∧
      triangleHomDensity (spanningSubgraph K3 S) = 6 / 27 := by
  obtain ⟨_, hd2⟩ := (k3_spanning_degree_values S).2.2 hS
  have hd1 := sum_degree_spanningSubgraph K3 S
  rw [hS] at hd1
  have htri := k3_spanning_cliqueFinset_card_three hS
  refine ⟨?_, ?_, ?_⟩
  · rw [starHomDensity_apply, Fintype.card_fin]
    have hsum : (∑ v : Fin 3, ((spanningSubgraph K3 S).degree v : ℝ) ^ 1) = 6 := by
      exact_mod_cast (by simpa using hd1)
    rw [hsum]; norm_num
  · rw [starHomDensity_apply, Fintype.card_fin]
    have hsum : (∑ v : Fin 3, ((spanningSubgraph K3 S).degree v : ℝ) ^ 2) = 12 := by
      exact_mod_cast hd2
    rw [hsum]; norm_num
  · rw [triangleHomDensity_apply, Fintype.card_fin, htri]
    norm_num

theorem markovGraphWeight_K3_card_three (params : MarkovGraphParams)
    {S : Finset K3.edgeSet} (hS : S.card = 3) :
    markovGraphWeight K3 params S =
      Real.exp (6 / (9 * params.T) * params.βStar 1 +
        12 / (27 * params.T) * params.βStar 2 +
        6 / (27 * params.T) * params.β) := by
  obtain ⟨hmax, _⟩ := (k3_spanning_degree_values S).2.2 hS
  obtain ⟨hs1, hs2, htri⟩ := homDensities_K3_card_three hS
  rw [markovGraphWeight_def, markovGraphExponent_def, hmax]
  have hIcc : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [htri, hIcc, sum_pair (by decide), hs1, hs2]
  congr 1
  ring

end CubicExample

/-! ### 5. Generating Polynomials, Stability, Strongly Rayleigh, and Lorentzian Distributions -/

section GeneratingPolynomials

variable {E : Type*}

/-- Monomial `x^S := ∏_{e ∈ S} x_e` associated to a subset `S ⊆ E`
(`extensions--ergms.tex`, line 198). -/
noncomputable def setMonomial (S : Finset E) : MvPolynomial E ℝ :=
  ∏ e ∈ S, X e

@[simp]
theorem setMonomial_empty : setMonomial (∅ : Finset E) = 1 := by
  unfold setMonomial
  exact prod_empty

@[simp]
theorem setMonomial_singleton (e : E) : setMonomial ({e} : Finset E) = X e := by
  unfold setMonomial
  exact prod_singleton _ _

theorem setMonomial_insert [DecidableEq E] {e : E} {S : Finset E} (he : e ∉ S) :
    setMonomial (insert e S) = X e * setMonomial S := by
  unfold setMonomial
  exact prod_insert he

/-- **Definition 3.1** (`extensions--ergms.tex`, lines 193–199):
The generating polynomial `g_P(x) := ∑_{S ⊆ E} P(S) x^S ∈ ℝ[x_e : e ∈ E]` of a discrete
probability distribution `P` on `P(E)`. -/
noncomputable def generatingPoly [Fintype E] (P : Finset E → ℝ) : MvPolynomial E ℝ :=
  ∑ S : Finset E, C (P S) * setMonomial S

theorem generatingPoly_def [Fintype E] (P : Finset E → ℝ) :
    generatingPoly P = ∑ S : Finset E, C (P S) * setMonomial S := by rfl

/-- A polynomial `g ∈ ℝ[x_e : e ∈ E]` is multiaffine if it has degree at most `1` in each variable
(`extensions--ergms.tex`, line 233). -/
def IsMultiaffine (g : MvPolynomial E ℝ) : Prop :=
  ∀ e : E, g.degreeOf e ≤ 1

@[simp]
theorem isMultiaffine_iff (g : MvPolynomial E ℝ) :
    IsMultiaffine g ↔ ∀ e : E, g.degreeOf e ≤ 1 := by rfl

/-- **Definition 3.2** (`\label{def:bernoulli}`, lines 201–203) & **Example 3.3**
(`\label{ex:bernoulligen}`, line 206):
The Bernoulli distribution `B(S) = (∏_{e ∈ S} p_e) (∏_{e ∈ E \ S} (1 - p_e))` on `P(E)`. -/
def bernoulliGraphDist [Fintype E] [DecidableEq E] (p : E → ℝ) (S : Finset E) : ℝ :=
  (∏ e ∈ S, p e) * (∏ e ∈ univ \ S, (1 - p e))

@[simp]
theorem bernoulliGraphDist_apply [Fintype E] [DecidableEq E] (p : E → ℝ) (S : Finset E) :
    bernoulliGraphDist p S = (∏ e ∈ S, p e) * (∏ e ∈ univ \ S, (1 - p e)) := by rfl

/-- **Definition 3.4** (`\label{def:stable}`, lines 226–228):
A complex polynomial `g ∈ ℂ[x^E]` is stable if either `g = 0` or `g(α) ≠ 0` whenever `Im(α_e) > 0`
for all `e ∈ E`. -/
def IsStableComplex (g : MvPolynomial E ℂ) : Prop :=
  g = 0 ∨ g.IsHalfPlaneStable

@[simp]
theorem isStableComplex_iff (g : MvPolynomial E ℂ) :
    IsStableComplex g ↔ g = 0 ∨ ∀ z : E → ℂ, (∀ e : E, 0 < (z e).im) → eval z g ≠ 0 := by
  rw [IsStableComplex, isHalfPlaneStable_iff]
  tauto

/-- **Definition 3.6** (`\label{def:SR}`, lines 238–240):
A probability measure `P` on `P(E)` is **strongly Rayleigh** when its generating polynomial
`g_P ∈ ℝ[x^E]` is (real) stable (`g_P.IsRealStable`). -/
def IsStronglyRayleigh [Fintype E] (P : Finset E → ℝ) : Prop :=
  (generatingPoly P).IsRealStable

@[simp]
theorem isStronglyRayleigh_iff [Fintype E] (P : Finset E → ℝ) :
    IsStronglyRayleigh P ↔ (generatingPoly P).IsRealStable := by rfl

/-- **Definition 5.4** (`\label{def:lorentzprob}`, lines 335–338):
The degree-`|E|` homogenization `h_P(z, x_1, …, x_n) = z^n g_P(x_1 / z, …, x_n / z)` of the
generating polynomial `g_P`, represented in `MvPolynomial (Option E) ℝ` where `none` is the
homogenizing variable `z` and `some e` is `x_e`. -/
noncomputable def homogenizedGeneratingPoly [Fintype E]
    (P : Finset E → ℝ) : MvPolynomial (Option E) ℝ :=
  optionHomogenize (Fintype.card E) (generatingPoly P)

theorem homogenizedGeneratingPoly_def [Fintype E] (P : Finset E → ℝ) :
    homogenizedGeneratingPoly P = optionHomogenize (Fintype.card E) (generatingPoly P) := by rfl

/-- **Definition 5.4** (`\label{def:lorentzprob}`, lines 335–338):
A discrete probability measure `P` on `P(E)` is **Lorentzian** if the homogenization `h_P` of its
generating polynomial `g_P` is a Lorentzian polynomial of degree `|E|`. -/
def IsLorentzianDist [Fintype E] (P : Finset E → ℝ) : Prop :=
  (homogenizedGeneratingPoly P).IsLorentzian (Fintype.card E)

@[simp]
theorem isLorentzianDist_iff [Fintype E] (P : Finset E → ℝ) :
    IsLorentzianDist P ↔ (homogenizedGeneratingPoly P).IsLorentzian (Fintype.card E) := by rfl

end GeneratingPolynomials

end Papers.arxiv_2404_09680
