module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Itoh, "Narayana numbers in
   "explicit sufficient invariants for an interacting particle system ( by Itoh, Mallows, and
   Shepp)"", arXiv:2412.14777 (v1), https://arxiv.org/abs/2412.14777v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Papers.arxiv_2412_14777.GraphDiffusion

/-!
# Graph Diffusion SDE, McKean's Itô Table, and Coordinate Martingales

Formalizes the stochastic differential equation of Sections 1 and 2 of Yoshiaki Itoh, *"Narayana
numbers in 'explicit sufficient invariants for an interacting particle system (by Itoh, Mallows,
and Shepp)'"* (`arXiv:2412.14777v1`), directly for weak multi-Brownian Itô solutions
(`ProbabilityTheory.IsMultiItoProcess` driven by `ProbabilityTheory.IsFilteredIndepPreBrownian`)
on an arbitrary filtered probability space $(\Omega, \mathcal{F}, P)$:

* Equation (1) (`main.tex`, lines 75–86): $dX_i = \sum_{j \in \mathcal{N}_i} \sqrt{X_i X_j}\,
  dB_{ij}$ with independent standard Brownian motions indexed by undirected edges and
  skew-symmetry $B_{ji} = -B_{ij}$.
* Equation (2) (`\label{s2}`, `main.tex`, lines 92–96): explicit specialization to the star graph
  $S_2$.
* McKean's Itô multiplication table (`main.tex`, lines 107–119) derived from the edge-indexed
  diffusion coefficients.
* Algebraic product rule for `itoDrift` (`main.tex`, lines 122–128) and the
  `MeasureTheory.Martingale` property for zero-drift $L^2$ multi-Itô processes and graph diffusion
  coordinates $X_i(t)$ (`main.tex`, line 99). The multivariate polynomial Itô formula and Narayana
  polynomial martingales live in `Papers.arxiv_2412_14777.GraphSDEMartingale`.

All proofs use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14777.edgeSign`,
  `Papers.arxiv_2412_14777.graphDiffusionCoeff`,
  `Papers.arxiv_2412_14777.IsGraphDiffusionSolution`: skew-symmetric edge orientation, diffusion
  coefficients, and multi-Brownian Itô weak solution to the graph diffusion SDE on an arbitrary
  filtered probability space.
* `Papers.arxiv_2412_14777.sum_graphDiffusionCoeff_mul_eq_eval_itoCovariation`: McKean's Itô
  multiplication table $\sum_e \sigma_{i,e}(x)\sigma_{j,e}(x) = \text{itoCovariation}_G(i,j)(x)$.
* `Papers.arxiv_2412_14777.edge01S2`, `Papers.arxiv_2412_14777.edge02S2`,
  `Papers.arxiv_2412_14777.graphDiffusionCoeff_starGraphS2`,
  `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.starGraphS2_sde_ae_eq`: explicit
  specialization of the graph diffusion SDE to the star graph $S_2$.
* `Papers.arxiv_2412_14777.itoDrift_mul_X`: algebraic product rule for `itoDrift`.
* `Papers.arxiv_2412_14777.martingale_of_isMultiItoProcess_zero_drift`,
  `Papers.arxiv_2412_14777.IsGraphDiffusionSolution.martingale_coord`: zero-drift $L^2$
  multi-Itô processes are `MeasureTheory.Martingale`s, yielding the martingale property of
  coordinates $X_i(t)$.
-/

public section

namespace Papers.arxiv_2412_14777

open Finset MeasureTheory MvPolynomial ProbabilityTheory SimpleGraph TauCeti TauCeti.Probability
open scoped NNReal

noncomputable section

/-! ### Section 1: Skew-symmetric edge signs, diffusion coefficients, and the graph SDE -/

section GraphDiffusionSDE

variable {V : Type*}

/-- Skew-symmetric orientation sign encoding $B_{ji} = -B_{ij}$ on pairs of vertices of a linearly
ordered vertex type (`main.tex`, lines 82–86). -/
def edgeSign [LinearOrder V] (i j : V) : ℝ :=
  if i < j then 1 else if j < i then -1 else 0

/-- Definitional expansion of `edgeSign`. -/
theorem edgeSign_def [LinearOrder V] (i j : V) :
    edgeSign i j = if i < j then 1 else if j < i then -1 else 0 := by
  unfold edgeSign
  rfl

@[simp]
theorem edgeSign_self [LinearOrder V] (i : V) : edgeSign i i = 0 := by
  simp [edgeSign_def]

theorem edgeSign_of_lt [LinearOrder V] {i j : V} (h : i < j) : edgeSign i j = 1 := by
  simp [edgeSign_def, h]

theorem edgeSign_of_gt [LinearOrder V] {i j : V} (h : j < i) : edgeSign i j = -1 := by
  simp [edgeSign_def, not_lt.mpr h.le, h]

theorem edgeSign_skew [LinearOrder V] (i j : V) : edgeSign j i = -edgeSign i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [edgeSign_of_lt h, edgeSign_of_gt h]
  · simp
  · rw [edgeSign_of_gt h, edgeSign_of_lt h, neg_neg]

theorem edgeSign_mul_self_of_ne [LinearOrder V] {i j : V} (h : i ≠ j) :
    edgeSign i j * edgeSign i j = 1 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [edgeSign_of_lt hlt]
  · simp [edgeSign_of_gt hgt]

theorem edgeSign_mul_swap_of_ne [LinearOrder V] {i j : V} (h : i ≠ j) :
    edgeSign i j * edgeSign j i = -1 := by
  rw [edgeSign_skew i j, mul_neg, edgeSign_mul_self_of_ne h]

/-- The diffusion coefficient $\sigma_{i,e}(x)$ of vertex $i$ with respect to the undirected edge
Brownian motion $B_e$ in the graph diffusion SDE
$dX_i = \sum_{j \in \mathcal{N}_i} \sqrt{X_i X_j}\, dB_{ij}$ (`main.tex`, Eq. (1), lines 75–86).
-/
def graphDiffusionCoeff [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : V) (e : G.edgeFinset) (x : V → ℝ) : ℝ :=
  ∑ j ∈ G.neighborFinset i,
    if e.val = s(i, j) then edgeSign i j * Real.sqrt (x i * x j) else 0

/-- Definitional expansion of `graphDiffusionCoeff`. -/
theorem graphDiffusionCoeff_def [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : V) (e : G.edgeFinset) (x : V → ℝ) :
    graphDiffusionCoeff G i e x =
      ∑ j ∈ G.neighborFinset i,
        if e.val = s(i, j) then edgeSign i j * Real.sqrt (x i * x j) else 0 := by
  unfold graphDiffusionCoeff
  rfl

private lemma sym2_mk_eq_mk_left_iff {a b c : V} (hab : a ≠ b) :
    s(a, b) = s(a, c) ↔ b = c := by
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨_, hbc⟩ | ⟨rfl, hba⟩)
    · exact hbc
    · exact False.elim (hab hba.symm)
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

/-- When an undirected edge $e$ equals $\{i, j\}$ with $j \in \mathcal{N}_i$, the diffusion
coefficient $\sigma_{i,e}(x)$ equals $\mathrm{edgeSign}(i,j)\sqrt{x_i x_j}$. -/
theorem graphDiffusionCoeff_of_eq_mk [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i j : V} (hadj : G.Adj i j) {e : G.edgeFinset}
    (he : e.val = s(i, j)) (x : V → ℝ) :
    graphDiffusionCoeff G i e x = edgeSign i j * Real.sqrt (x i * x j) := by
  rw [graphDiffusionCoeff_def, he]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    split_ifs with heq
    · exact False.elim (hkj ((sym2_mk_eq_mk_left_iff hadj.ne).mp heq).symm)
    · rfl
  · intro hj
    exact False.elim (hj ((G.mem_neighborFinset i j).mpr hadj))

/-- When vertex $i$ is not incident to edge $e$, the diffusion coefficient $\sigma_{i,e}(x)$
vanishes. -/
theorem graphDiffusionCoeff_of_notMem [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : V} {e : G.edgeFinset} (hi : i ∉ e.val) (x : V → ℝ) :
    graphDiffusionCoeff G i e x = 0 := by
  rw [graphDiffusionCoeff_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split_ifs with he
  · exact False.elim (hi (by rw [he]; exact Sym2.mem_mk_left i j))
  · rfl

private lemma sym2_eq_mk_of_mem_of_mem {e : Sym2 V} {i j : V} (hij : i ≠ j)
    (hi : i ∈ e) (hj : j ∈ e) : e = s(i, j) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hi hj
    rw [Sym2.eq_iff]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact False.elim (hij rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (hij rfl)

/-- **McKean's Itô multiplication table** (`main.tex`, lines 107–119): for any nonnegative state
$x : V \to \mathbb{R}_{\ge 0}$, the inner product of the edge-indexed diffusion vectors of
vertices $i$ and $j$ matches `itoCovariation G i j`:
$$\sum_{e \in E(G)} \sigma_{i,e}(x)\,\sigma_{j,e}(x) =
\mathrm{eval}_x\bigl(\mathrm{itoCovariation}_G(i, j)\bigr).$$ -/
theorem sum_graphDiffusionCoeff_mul_eq_eval_itoCovariation [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) {x : V → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∑ e : G.edgeFinset, graphDiffusionCoeff G i e x * graphDiffusionCoeff G j e x =
      MvPolynomial.eval x (itoCovariation G i j) := by
  by_cases hij : i = j
  · subst hij
    rw [itoCovariation_self, map_mul, eval_X, map_sum, Finset.mul_sum]
    have hfilt :
        ∑ e : G.edgeFinset, graphDiffusionCoeff G i e x * graphDiffusionCoeff G i e x =
          ∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ i ∈ e.val),
            graphDiffusionCoeff G i e x * graphDiffusionCoeff G i e x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ hne ↦ ?_
      have hi : i ∉ e.val := by
        simpa [Finset.mem_filter] using hne
      rw [graphDiffusionCoeff_of_notMem G hi, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij'
      (fun e he ↦
        (Sym2.Mem.other (by simpa [Finset.mem_filter] using he : i ∈ e.val)))
      (fun k hk ↦ ⟨s(i, k), G.mem_edgeFinset.mpr ((G.mem_neighborFinset i k).mp hk)⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      have hi : i ∈ e.val := (Finset.mem_filter.mp he).2
      have heq : s(i, Sym2.Mem.other hi) = e.val := Sym2.other_spec hi
      have hadj : G.Adj i (Sym2.Mem.other hi) := by
        have hmem : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.property
        rw [← heq] at hmem
        exact hmem
      exact (G.mem_neighborFinset i _).mpr hadj
    · intro k hk
      simp [Finset.mem_filter]
    · intro e he
      have hi : i ∈ e.val := (Finset.mem_filter.mp he).2
      exact Subtype.ext (Sym2.other_spec hi)
    · intro k hk
      have hadj : G.Adj i k := (G.mem_neighborFinset i k).mp hk
      have hi : i ∈ s(i, k) := Sym2.mem_mk_left i k
      exact ((sym2_mk_eq_mk_left_iff hadj.ne).mp (Sym2.other_spec hi).symm).symm
    · intro e he
      have hi : i ∈ e.val := (Finset.mem_filter.mp he).2
      have heq : e.val = s(i, Sym2.Mem.other hi) := (Sym2.other_spec hi).symm
      have hadj : G.Adj i (Sym2.Mem.other hi) := by
        have hmem : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.property
        rw [heq] at hmem
        exact hmem
      rw [graphDiffusionCoeff_of_eq_mk G hadj heq, eval_X]
      calc (edgeSign i (Sym2.Mem.other hi) * Real.sqrt (x i * x (Sym2.Mem.other hi))) *
            (edgeSign i (Sym2.Mem.other hi) * Real.sqrt (x i * x (Sym2.Mem.other hi)))
          = (edgeSign i (Sym2.Mem.other hi) * edgeSign i (Sym2.Mem.other hi)) *
            (Real.sqrt (x i * x (Sym2.Mem.other hi)) *
              Real.sqrt (x i * x (Sym2.Mem.other hi))) := by ring
        _ = 1 * (x i * x (Sym2.Mem.other hi)) := by
            rw [edgeSign_mul_self_of_ne hadj.ne,
              Real.mul_self_sqrt (mul_nonneg (hx i) (hx _))]
        _ = x i * x (Sym2.Mem.other hi) := one_mul _
  · by_cases hadj : G.Adj i j
    · rw [itoCovariation_of_adj G hadj, map_neg, map_mul, eval_X, eval_X]
      let e₀ : G.edgeFinset := ⟨s(i, j), G.mem_edgeFinset.mpr hadj⟩
      rw [Finset.sum_eq_single e₀]
      · have he₁ : e₀.val = s(i, j) := rfl
        have he₂ : e₀.val = s(j, i) := Sym2.eq_swap
        rw [graphDiffusionCoeff_of_eq_mk G hadj he₁,
          graphDiffusionCoeff_of_eq_mk G hadj.symm he₂]
        calc (edgeSign i j * Real.sqrt (x i * x j)) *
              (edgeSign j i * Real.sqrt (x j * x i))
            = (edgeSign i j * edgeSign j i) *
              (Real.sqrt (x i * x j) * Real.sqrt (x i * x j)) := by
              rw [mul_comm (x j) (x i)]; ring
          _ = -1 * (x i * x j) := by
              rw [edgeSign_mul_swap_of_ne hij, Real.mul_self_sqrt (mul_nonneg (hx i) (hx j))]
          _ = -(x i * x j) := by ring
      · intro e _ hne
        by_cases hi : i ∈ e.val
        · by_cases hj : j ∈ e.val
          · exact False.elim (hne (Subtype.ext (sym2_eq_mk_of_mem_of_mem hij hi hj)))
          · rw [graphDiffusionCoeff_of_notMem G hj, mul_zero]
        · rw [graphDiffusionCoeff_of_notMem G hi, zero_mul]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ e₀))
    · rw [itoCovariation_of_ne_of_not_adj G hij hadj, map_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hi : i ∈ e.val
      · by_cases hj : j ∈ e.val
        · have heq : e.val = s(i, j) := sym2_eq_mk_of_mem_of_mem hij hi hj
          have hmem : e.val ∈ G.edgeSet := G.mem_edgeFinset.mp e.property
          rw [heq] at hmem
          exact False.elim (hadj hmem)
        · rw [graphDiffusionCoeff_of_notMem G hj, mul_zero]
      · rw [graphDiffusionCoeff_of_notMem G hi, zero_mul]

/-- A weak solution $(X, B)$ to the interacting-particle graph diffusion SDE on an arbitrary
filtered probability space $(\Omega, \mathcal{F}, P)$ (`main.tex`, Eq. (1), lines 75–86):
$B = (B_e)_{e \in E(G)}$ is an independent filtered family of continuous standard pre-Brownian
motions, $X$ stays almost surely in the probability simplex $\Delta_V$ with continuous sample
paths and initial value $X_0 = x_0$ a.s., and each coordinate $X_i$ is a zero-drift $L^2$
multi-Brownian Itô process driven by $B$ with diffusion coefficients $\sigma_{i,e}(X_t)$. -/
structure IsGraphDiffusionSolution [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (B : G.edgeFinset → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → V → ℝ)
    (x₀ : V → ℝ) : Prop where
  /-- The driving edge Brownian motions form an independent filtered pre-Brownian family. -/
  isFilteredIndepPreBrownian : IsFilteredIndepPreBrownian ℱ B P
  /-- Almost sure sample-path continuity of every edge Brownian motion $B_e$. -/
  ae_continuous_B : ∀ᵐ ω ∂P, ∀ e : G.edgeFinset, Continuous (fun t : ℝ≥0 ↦ B e t ω)
  /-- Almost sure nonnegativity of every coordinate at all times. -/
  ae_nonneg : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : V, 0 ≤ X t ω i
  /-- Almost sure conservation of total probability mass $\sum_{i \in V} X_i(t) = 1$. -/
  ae_sum_eq_one : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑ i : V, X t ω i = 1
  /-- Almost sure sample-path continuity of every coordinate. -/
  ae_continuous : ∀ᵐ ω ∂P, ∀ i : V, Continuous (fun t : ℝ≥0 ↦ X t ω i)
  /-- Almost sure deterministic initial condition $X(0) = x_0$. -/
  ae_init_eq : ∀ᵐ ω ∂P, X 0 ω = x₀
  /-- Coordinatewise $L^2$ multi-Brownian Itô SDE representation
  $dX_i = \sum_{j \in \mathcal{N}_i} \sqrt{X_i X_j}\, dB_{ij}$. -/
  isMultiIto : ∀ i : V,
    IsMultiItoProcess ℱ B P
      (fun e ↦ isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal e)
      (fun t ω ↦ X t ω i) (fun _ ↦ x₀ i) (fun _ _ ↦ 0)
      (fun e t ω ↦ graphDiffusionCoeff G i e (X t ω))

section Accessors

variable [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : G.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → V → ℝ} {x₀ : V → ℝ}

/-- `P` is a probability measure for any graph diffusion solution. -/
theorem IsGraphDiffusionSolution.isProbabilityMeasure
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) :
    IsProbabilityMeasure P :=
  hX.isFilteredIndepPreBrownian.isProbabilityMeasure

/-- Each driving edge process `B e` is a one-dimensional filtered pre-Brownian motion. -/
theorem IsGraphDiffusionSolution.coord_isFilteredPreBrownianReal
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (e : G.edgeFinset) :
    IsFilteredPreBrownianReal ℱ (B e) P :=
  hX.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal e

/-- Each driving edge process `B e` has almost surely continuous sample paths. -/
theorem IsGraphDiffusionSolution.ae_continuous_B_coord
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (e : G.edgeFinset) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ B e t ω) :=
  hX.ae_continuous_B.mono fun _ h ↦ h e

/-- Each solution coordinate `t ↦ X t ω i` has almost surely continuous sample paths. -/
theorem IsGraphDiffusionSolution.ae_continuous_coord
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (i : V) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ X t ω i) :=
  hX.ae_continuous.mono fun _ h ↦ h i

/-- Each solution coordinate `t ↦ X t ω i` is strongly predictable relative to `ℱ`. -/
theorem IsGraphDiffusionSolution.isStronglyPredictable
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (i : V) :
    IsStronglyPredictable ℱ (fun t ω ↦ X t ω i) :=
  (hX.isMultiIto i).isStronglyPredictable_X

/-- Each solution coordinate `t ↦ X t ω i` is strongly adapted to `ℱ`. -/
theorem IsGraphDiffusionSolution.stronglyAdapted
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (i : V) :
    StronglyAdapted ℱ (fun t ω ↦ X t ω i) :=
  (hX.isStronglyPredictable i).stronglyAdapted

/-- Each solution coordinate `t ↦ X t ω i` is adapted to `ℱ`. -/
theorem IsGraphDiffusionSolution.adapted
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (i : V) :
    Adapted ℱ (fun t ω ↦ X t ω i) :=
  fun t ↦ (hX.stronglyAdapted i t).measurable

/-- Almost surely, every coordinate of a graph diffusion solution is bounded above by `1` at all
times. -/
theorem IsGraphDiffusionSolution.ae_le_one
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : V, X t ω i ≤ 1 := by
  filter_upwards [hX.ae_nonneg, hX.ae_sum_eq_one] with ω hnn hsum t i
  rw [← hsum t]
  exact Finset.single_le_sum (fun j _ ↦ hnn t j) (Finset.mem_univ i)

/-- Almost surely, every coordinate of a graph diffusion solution takes values in `[0, 1]` at all
times. -/
theorem IsGraphDiffusionSolution.ae_mem_Icc
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ i : V, X t ω i ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hX.ae_nonneg, hX.ae_le_one] with ω hnn hle t i
  exact ⟨hnn t i, hle t i⟩

/-- Every coordinate of the deterministic initial state $x_0$ of a graph diffusion solution is
nonnegative. -/
theorem IsGraphDiffusionSolution.init_nonneg
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (i : V) :
    0 ≤ x₀ i := by
  have := hX.isProbabilityMeasure
  obtain ⟨ω, hnn, hinit⟩ := (hX.ae_nonneg.and hX.ae_init_eq).exists
  have h := hnn 0 i
  rwa [congrFun hinit i] at h

/-- Every coordinate of the deterministic initial state $x_0$ of a graph diffusion solution is at
most `1`. -/
theorem IsGraphDiffusionSolution.init_le_one
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (i : V) :
    x₀ i ≤ 1 := by
  have := hX.isProbabilityMeasure
  obtain ⟨ω, hle, hinit⟩ := (hX.ae_le_one.and hX.ae_init_eq).exists
  have h := hle 0 i
  rwa [congrFun hinit i] at h

/-- The deterministic initial state $x_0$ of a graph diffusion solution has total mass `1`. -/
theorem IsGraphDiffusionSolution.init_sum_eq_one
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) :
    ∑ i : V, x₀ i = 1 := by
  have := hX.isProbabilityMeasure
  obtain ⟨ω, hsum, hinit⟩ := (hX.ae_sum_eq_one.and hX.ae_init_eq).exists
  have h := hsum 0
  simpa only [hinit] using h

end Accessors

end GraphDiffusionSDE

/-! ### Section 2: Explicit specialization of the graph diffusion SDE to $S_2$ -/

section StarGraphS2Specialization

/-- The edge $\{0, 1\}$ in `starGraphS2.edgeFinset` (`main.tex`, Eq. (2)). -/
def edge01S2 : starGraphS2.edgeFinset :=
  ⟨s((0 : Fin 3), 1), starGraphS2.mem_edgeFinset.mpr starGraphS2_adj_zero_one⟩

/-- The edge $\{0, 2\}$ in `starGraphS2.edgeFinset` (`main.tex`, Eq. (2)). -/
def edge02S2 : starGraphS2.edgeFinset :=
  ⟨s((0 : Fin 3), 2), starGraphS2.mem_edgeFinset.mpr starGraphS2_adj_zero_two⟩

/-- Definitional expansion of `edge01S2`. -/
theorem edge01S2_def :
    edge01S2 =
      ⟨s((0 : Fin 3), 1), starGraphS2.mem_edgeFinset.mpr starGraphS2_adj_zero_one⟩ := by
  unfold edge01S2
  rfl

/-- Definitional expansion of `edge02S2`. -/
theorem edge02S2_def :
    edge02S2 =
      ⟨s((0 : Fin 3), 2), starGraphS2.mem_edgeFinset.mpr starGraphS2_adj_zero_two⟩ := by
  unfold edge02S2
  rfl

theorem edge01S2_ne_edge02S2 : edge01S2 ≠ edge02S2 := by
  rw [edge01S2_def, edge02S2_def]
  decide

/-- The edge set of `starGraphS2` consists precisely of `edge01S2` and `edge02S2`. -/
theorem univ_edgeFinset_starGraphS2 :
    (Finset.univ : Finset starGraphS2.edgeFinset) = {edge01S2, edge02S2} := by
  ext e
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases e with ⟨u, hu⟩
  induction u using Sym2.ind with
  | _ a b =>
    have hadj : starGraphS2.Adj a b := starGraphS2.mem_edgeFinset.mp hu
    fin_cases a <;> fin_cases b <;>
      first
      | exact False.elim (by revert hadj; decide)
      | (left; apply Subtype.ext; rw [edge01S2_def]; simp [Sym2.eq_swap]; done)
      | (right; apply Subtype.ext; rw [edge02S2_def]; simp [Sym2.eq_swap])

/-- Explicit values of `graphDiffusionCoeff` on `starGraphS2` matching `main.tex` Eq. (2)
(`\label{s2}`, lines 92–96):
* $dX_0 = \sqrt{X_0 X_1}\, dB_{01} + \sqrt{X_0 X_2}\, dB_{02}$,
* $dX_1 = -\sqrt{X_1 X_0}\, dB_{01}$,
* $dX_2 = -\sqrt{X_2 X_0}\, dB_{02}$. -/
theorem graphDiffusionCoeff_starGraphS2 (x : Fin 3 → ℝ) :
    graphDiffusionCoeff starGraphS2 0 edge01S2 x = Real.sqrt (x 0 * x 1) ∧
    graphDiffusionCoeff starGraphS2 0 edge02S2 x = Real.sqrt (x 0 * x 2) ∧
    graphDiffusionCoeff starGraphS2 1 edge01S2 x = -Real.sqrt (x 1 * x 0) ∧
    graphDiffusionCoeff starGraphS2 1 edge02S2 x = 0 ∧
    graphDiffusionCoeff starGraphS2 2 edge01S2 x = 0 ∧
    graphDiffusionCoeff starGraphS2 2 edge02S2 x = -Real.sqrt (x 2 * x 0) := by
  have he01 : edge01S2.val = s((0 : Fin 3), 1) := by rw [edge01S2_def]
  have he02 : edge02S2.val = s((0 : Fin 3), 2) := by rw [edge02S2_def]
  have he10 : edge01S2.val = s((1 : Fin 3), 0) := by rw [edge01S2_def]; exact Sym2.eq_swap
  have he20 : edge02S2.val = s((2 : Fin 3), 0) := by rw [edge02S2_def]; exact Sym2.eq_swap
  have h1not02 : (1 : Fin 3) ∉ edge02S2.val := by rw [edge02S2_def]; decide
  have h2not01 : (2 : Fin 3) ∉ edge01S2.val := by rw [edge01S2_def]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [graphDiffusionCoeff_of_eq_mk starGraphS2 starGraphS2_adj_zero_one he01,
      edgeSign_of_lt (by decide : (0 : Fin 3) < 1), one_mul]
  · rw [graphDiffusionCoeff_of_eq_mk starGraphS2 starGraphS2_adj_zero_two he02,
      edgeSign_of_lt (by decide : (0 : Fin 3) < 2), one_mul]
  · rw [graphDiffusionCoeff_of_eq_mk starGraphS2 starGraphS2_adj_one_zero he10,
      edgeSign_of_gt (by decide : (0 : Fin 3) < 1), neg_one_mul]
  · exact graphDiffusionCoeff_of_notMem starGraphS2 h1not02 x
  · exact graphDiffusionCoeff_of_notMem starGraphS2 h2not01 x
  · rw [graphDiffusionCoeff_of_eq_mk starGraphS2 starGraphS2_adj_two_zero he20,
      edgeSign_of_gt (by decide : (0 : Fin 3) < 2), neg_one_mul]

/-- Explicit integral SDE representation for the three coordinates of a graph diffusion on $S_2$
(`main.tex`, Eq. (2), lines 92–96). -/
theorem IsGraphDiffusionSolution.starGraphS2_sde_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : starGraphS2.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → Fin 3 → ℝ} {x₀ : Fin 3 → ℝ}
    (hX : IsGraphDiffusionSolution starGraphS2 ℱ P B X x₀) (t : ℝ≥0) :
    let hW01 := hX.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal edge01S2
    let hW02 := hX.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal edge02S2
    (∀ᵐ ω ∂P,
      X t ω 0 = x₀ 0 +
        hW01.itoIntegral (fun s ω ↦ Real.sqrt (X s ω 0 * X s ω 1)) t ω +
        hW02.itoIntegral (fun s ω ↦ Real.sqrt (X s ω 0 * X s ω 2)) t ω) ∧
    (∀ᵐ ω ∂P,
      X t ω 1 = x₀ 1 +
        hW01.itoIntegral (fun s ω ↦ -Real.sqrt (X s ω 1 * X s ω 0)) t ω) ∧
    (∀ᵐ ω ∂P,
      X t ω 2 = x₀ 2 +
        hW02.itoIntegral (fun s ω ↦ -Real.sqrt (X s ω 2 * X s ω 0)) t ω) := by
  let hW01 := hX.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal edge01S2
  let hW02 := hX.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal edge02S2
  have hc01 : ∀ᵐ ω ∂P, Continuous (fun u ↦ B edge01S2 u ω) := hX.ae_continuous_B_coord edge01S2
  have hc02 : ∀ᵐ ω ∂P, Continuous (fun u ↦ B edge02S2 u ω) := hX.ae_continuous_B_coord edge02S2
  have hzero01 : hW01.itoIntegral (fun _ _ ↦ (0 : ℝ)) t =ᵐ[P] 0 :=
    (hW01.itoIntegral_zero_indist hc01).ae_eq_eval t
  have hzero02 : hW02.itoIntegral (fun _ _ ↦ (0 : ℝ)) t =ᵐ[P] 0 :=
    (hW02.itoIntegral_zero_indist hc02).ae_eq_eval t
  have h01_0 : (fun s ω ↦ graphDiffusionCoeff starGraphS2 0 edge01S2 (X s ω)) =
      fun s ω ↦ Real.sqrt (X s ω 0 * X s ω 1) :=
    funext fun s ↦ funext fun ω ↦ (graphDiffusionCoeff_starGraphS2 (X s ω)).1
  have h02_0 : (fun s ω ↦ graphDiffusionCoeff starGraphS2 0 edge02S2 (X s ω)) =
      fun s ω ↦ Real.sqrt (X s ω 0 * X s ω 2) :=
    funext fun s ↦ funext fun ω ↦ (graphDiffusionCoeff_starGraphS2 (X s ω)).2.1
  have h01_1 : (fun s ω ↦ graphDiffusionCoeff starGraphS2 1 edge01S2 (X s ω)) =
      fun s ω ↦ -Real.sqrt (X s ω 1 * X s ω 0) :=
    funext fun s ↦ funext fun ω ↦ (graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.1
  have h02_1 : (fun s ω ↦ graphDiffusionCoeff starGraphS2 1 edge02S2 (X s ω)) =
      fun _ _ ↦ 0 :=
    funext fun s ↦ funext fun ω ↦ (graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.2.1
  have h01_2 : (fun s ω ↦ graphDiffusionCoeff starGraphS2 2 edge01S2 (X s ω)) =
      fun _ _ ↦ 0 :=
    funext fun s ↦ funext fun ω ↦ (graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.2.2.1
  have h02_2 : (fun s ω ↦ graphDiffusionCoeff starGraphS2 2 edge02S2 (X s ω)) =
      fun s ω ↦ -Real.sqrt (X s ω 2 * X s ω 0) :=
    funext fun s ↦ funext fun ω ↦ (graphDiffusionCoeff_starGraphS2 (X s ω)).2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [(hX.isMultiIto 0).ae_eq t] with ω hω
    simp only [integral_zero, add_zero, univ_edgeFinset_starGraphS2,
      Finset.sum_pair edge01S2_ne_edge02S2, h01_0, h02_0] at hω
    linarith
  · filter_upwards [(hX.isMultiIto 1).ae_eq t, hzero02] with ω hω hz
    simp only [integral_zero, add_zero, univ_edgeFinset_starGraphS2,
      Finset.sum_pair edge01S2_ne_edge02S2, h01_1, h02_1] at hω
    have hz' : hW02.itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hz
    linarith
  · filter_upwards [(hX.isMultiIto 2).ae_eq t, hzero01] with ω hω hz
    simp only [integral_zero, add_zero, univ_edgeFinset_starGraphS2,
      Finset.sum_pair edge01S2_ne_edge02S2, h01_2, h02_2] at hω
    have hz' : hW01.itoIntegral (fun _ _ ↦ (0 : ℝ)) t ω = 0 := hz
    linarith

end StarGraphS2Specialization

/-! ### Section 3: Drift product rule and zero-drift coordinate martingales -/

section DriftAndCoordinateMartingales

variable {V : Type*}

private lemma pderiv_X_eq_ite [DecidableEq V] (j k : V) :
    pderiv j (MvPolynomial.X k : MvPolynomial V ℝ) = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp
  · simp [hkj, pderiv_X_of_ne hkj]

/-- Algebraic product rule for the graph Itô drift operator `itoDrift`:
$$R(P \cdot X_k) = X_k \, R(P) + \sum_{i \in V} \mathrm{itoCovariation}_G(i, k) \,
\frac{\partial P}{\partial X_i}.$$ -/
theorem itoDrift_mul_X [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : MvPolynomial V ℝ) (k : V) :
    itoDrift G (P * MvPolynomial.X k) =
      MvPolynomial.X k * itoDrift G P + ∑ i : V, itoCovariation G i k * pderiv i P := by
  have hp2 (i j : V) :
      pderiv i (pderiv j (P * MvPolynomial.X k)) =
        MvPolynomial.X k * pderiv i (pderiv j P) +
          (if k = i then pderiv j P else 0) +
          (if k = j then pderiv i P else 0) := by
    have h1 : pderiv j (P * MvPolynomial.X k) =
        MvPolynomial.X k * pderiv j P + if k = j then P else 0 := by
      rw [Derivation.leibniz, pderiv_X_eq_ite]
      by_cases hkj : k = j <;> simp [hkj, smul_eq_mul, add_comm]
    rw [h1, map_add, Derivation.leibniz, pderiv_X_eq_ite]
    by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]
      simp [smul_eq_mul, add_comm]
    · simp only [hkj, ↓reduceIte, map_zero, add_zero]
      by_cases hki : k = i <;> simp [hki, smul_eq_mul, add_comm]
  rw [itoDrift_def, itoDrift_def]
  have hsum :
      ∑ i : V, ∑ j : V, itoCovariation G i j * pderiv i (pderiv j (P * MvPolynomial.X k)) =
        MvPolynomial.X k *
          (∑ i : V, ∑ j : V, itoCovariation G i j * pderiv i (pderiv j P)) +
        (∑ i : V, itoCovariation G i k * pderiv i P) +
        (∑ i : V, itoCovariation G i k * pderiv i P) := by
    simp_rw [hp2, mul_add, Finset.sum_add_distrib]
    have hA :
        ∑ i : V, ∑ j : V, itoCovariation G i j * (MvPolynomial.X k * pderiv i (pderiv j P)) =
          MvPolynomial.X k *
            ∑ i : V, ∑ j : V, itoCovariation G i j * pderiv i (pderiv j P) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hB :
        ∑ i : V, ∑ j : V, itoCovariation G i j * (if k = i then pderiv j P else 0) =
          ∑ i : V, itoCovariation G i k * pderiv i P := by
      calc ∑ i : V, ∑ j : V, itoCovariation G i j * (if k = i then pderiv j P else 0)
          = ∑ i : V, if k = i then ∑ j : V, itoCovariation G i j * pderiv j P else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
        _ = ∑ j : V, itoCovariation G k j * pderiv j P := by simp
        _ = ∑ i : V, itoCovariation G i k * pderiv i P := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [itoCovariation_comm]
    have hC :
        ∑ i : V, ∑ j : V, itoCovariation G i j * (if k = j then pderiv i P else 0) =
          ∑ i : V, itoCovariation G i k * pderiv i P := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_ite]
    rw [hA, hB, hC]
  rw [hsum, mul_add, mul_add]
  have htwo : C (1 / 2 : ℝ) * (∑ i : V, itoCovariation G i k * pderiv i P) +
      C (1 / 2 : ℝ) * (∑ i : V, itoCovariation G i k * pderiv i P) =
      ∑ i : V, itoCovariation G i k * pderiv i P := by
    rw [← add_mul, ← map_add]
    norm_num
  have hcomm :
      C (1 / 2 : ℝ) *
          (MvPolynomial.X k * ∑ i : V, ∑ j : V, itoCovariation G i j * pderiv i (pderiv j P)) =
        MvPolynomial.X k *
          (C (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, itoCovariation G i j * pderiv i (pderiv j P)) := by
    ring
  rw [hcomm, add_assoc, htwo]

/-- Any $L^2$ multi-Brownian Itô process with deterministic initial value and zero drift is a
`MeasureTheory.Martingale` with respect to `ℱ` under `P`. -/
theorem martingale_of_isMultiItoProcess_zero_drift {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ι → ℝ≥0 → Ω → ℝ} {hW : ∀ i : ι, IsFilteredPreBrownianReal ℱ (W i) P}
    (hW_cont : ∀ i : ι, ∀ᵐ ω ∂P, Continuous (fun t ↦ W i t ω))
    {Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hY : IsMultiItoProcess ℱ W P hW Y (fun _ ↦ c) (fun _ _ ↦ 0) b) :
    Martingale Y ℱ P := by
  have hmart (i : ι) : Martingale ((hW i).itoIntegral (b i)) ℱ P :=
    (hW i).martingale_itoIntegral (hW_cont i) (hY.brownianIntegrable_diff i)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ c + ∑ i : ι, (hW i).itoIntegral (b i) t ω
  have hM_ad : StronglyAdapted ℱ M := by
    intro t
    refine stronglyMeasurable_const.add ?_
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hmart i).stronglyAdapted t
  have hM_mart : Martingale M ℱ P := by
    refine ⟨hM_ad, fun s t hst ↦ ?_⟩
    have hint_sum : Integrable (fun ω ↦ ∑ i : ι, (hW i).itoIntegral (b i) t ω) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ (hmart i).integrable t
    have hfun_sum : (fun ω ↦ ∑ i : ι, (hW i).itoIntegral (b i) t ω) =
        ∑ i : ι, (hW i).itoIntegral (b i) t := by
      ext ω
      simp [Finset.sum_apply]
    have hce_sum :
        P[fun ω ↦ ∑ i : ι, (hW i).itoIntegral (b i) t ω | ℱ s] =ᵐ[P]
          fun ω ↦ ∑ i : ι, (hW i).itoIntegral (b i) s ω := by
      rw [hfun_sum]
      filter_upwards [condExp_finsetSum (m := ℱ s) (s := Finset.univ) fun i _ ↦
          (hmart i).integrable t,
        ae_all_iff.mpr fun i : ι ↦ (hmart i).condExp_ae_eq hst] with ω h1 h2
      rw [h1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ h2 i
    have hfun : M t = (fun _ ↦ c) + fun ω ↦ ∑ i : ι, (hW i).itoIntegral (b i) t ω := rfl
    rw [hfun]
    have hadd := condExp_add (integrable_const c) hint_sum (ℱ s)
    have hconst : P[fun _ : Ω ↦ c | ℱ s] = fun _ ↦ c := condExp_const (ℱ.le s) c
    filter_upwards [hadd, hce_sum] with ω h1 h2
    rw [h1, Pi.add_apply, hconst, h2]
  refine hM_mart.congr hY.isStronglyPredictable_X.stronglyAdapted fun t ↦ ?_
  filter_upwards [hY.ae_eq t] with ω hω
  simpa only [M, integral_zero, add_zero] using hω.symm

/-- Every coordinate $X_i(t)$ of a graph diffusion solution is a `MeasureTheory.Martingale`
(`main.tex`, line 99). -/
theorem IsGraphDiffusionSolution.martingale_coord [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : G.edgeFinset → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → V → ℝ} {x₀ : V → ℝ}
    (hX : IsGraphDiffusionSolution G ℱ P B X x₀) (i : V) :
    Martingale (fun t ω ↦ X t ω i) ℱ P := by
  have := hX.isProbabilityMeasure
  exact martingale_of_isMultiItoProcess_zero_drift hX.ae_continuous_B_coord (hX.isMultiIto i)

end DriftAndCoordinateMartingales

end

end Papers.arxiv_2412_14777
