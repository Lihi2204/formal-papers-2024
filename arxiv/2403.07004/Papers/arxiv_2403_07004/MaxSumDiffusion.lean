module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Voracek, Tomas Werner, "Convergence
   of Some Convex Message Passing Algorithms to a Fixed Point", arXiv:2403.07004 (v2),
   https://arxiv.org/abs/2403.07004. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2403_07004.Defs
public import Papers.arxiv_2403_07004.AffineConvergence

/-!
# Max-Sum Diffusion for Pairwise MAP Inference

Formalization of Section 3 and Section 3.1 of Voracek and Werner (`arXiv:2403.07004v2`):
pairwise MAP inference on an undirected graph $G = (V, E)$ with finite label set $L$, message
reparameterizations $\theta^\delta$, the upper bounds $U_1(\theta)$ and $U_2(\theta)$, the
max-sum diffusion update and cyclic sweep (Algorithm 2), the reduction of minimizing
$U_2(\theta^\delta)$ to coordinate descent on pointwise maxima of affine functions with
coefficients in $\{-1, 0, +1\}$, the weight lower bound (Lemma `lem:msd_bound`), and
$\mathcal{O}(1/\varepsilon)$ termination and iterate convergence to a fixed point.

## Main declarations

- `Papers.arxiv_2403_07004.MAPWeights`: unary and symmetric binary potentials on `(G, L)`.
- `Papers.arxiv_2403_07004.mapLabelingEnergy`, `mapMaxValue`: labeling energy and MAP value
  $F(\theta)$ (Equation `\ref{eq:maxsum}`).
- `Papers.arxiv_2403_07004.reparamWeights`, `mapLabelingEnergy_reparam`, `mapMaxValue_reparam`:
  message reparameterization $\theta^\delta$ (Equation `\ref{eq:reparam}`) and objective invariance.
- `Papers.arxiv_2403_07004.mapUpperBound₁`, `mapUpperBound₂`, `mapMaxValue_le_mapUpperBound₁`,
  `mapUpperBound₁_le_card_mul_mapUpperBound₂`: upper bounds $U_1(\theta)$, $U_2(\theta)$ and
  inequality `\ref{eq:F<U<U}`.
- `Papers.arxiv_2403_07004.IsMSDFixedPoint`, `msdDelta`, `msdStep`, `msdSweep`, `msdEta`,
  `msdIter`: fixed-point condition `\ref{eq:msd-fp}`, update `\ref{eq:msd-update}`, and
  Algorithm `\ref{alg:msd}`.
- `Papers.arxiv_2403_07004.MSDFeature`, `msdMatrix`, `msdOffset`,
  `msdMatrix_signConsistent`, `msdMatrix_unit_slopes`, `maxAffineObj_msdMatrix_eq_mapUpperBound₂`,
  `msdStep_equiv_coordStep`, `msdSweep_equiv_coordSweep`, `msdIter_equiv_coordDescentIter`,
  `isMSDFixedPoint_iff_isCoordFixedPoint`: exact equivalence with Algorithm 1.
- `Papers.arxiv_2403_07004.msdInvariant`, `msdInvariant_eq`, `msd_weights_bddBelow`,
  `msd_energy_bddBelow`: conservation identity and Lemma `lem:msd_bound`.
- `Papers.arxiv_2403_07004.msdFirstStopStep`, `msd_terminates_O_inv_eps`, `msd_isBigO`,
  `msd_eta_tendsto_zero`, `msd_converges_to_fixedPoint`, `msd_converges_of_isEmpty`:
  convergence of Max-Sum Diffusion.

## Source correspondence

- `main.tex` (`arXiv:2403.07004v2`, Section 3 and Section 3.1):
  Equations `\ref{eq:maxsum}`, `\ref{eq:I}`, `\ref{eq:P}`, `\ref{eq:reparam}`, `\ref{eq:F<U<U}`,
  `\ref{eq:msd-fp}`, `\ref{eq:msd-update}`, `\ref{eq:msd-maxf}`, Algorithm `\ref{alg:msd}`,
  Lemma `\ref{lem:msd_bound}`, and the Section 3.1 convergence theorem.

## Formalization Notes

- In Lemma `lem:msd_bound` (`main.tex` line 639), the conservation sum is written over
  $(i, j, x) \in P$ as $\sum_{(i,j,x) \in P} (|L|\theta^\delta_{i,x} + \sum_{y \in L}
  \theta^\delta_{ij,xy})$, which counts each vertex $i$ with multiplicity $\deg(i)$ and therefore
  leaves $(2 - \deg(i))|L|\delta_{ij,x}$ uncancelled when $\deg(i) \neq 2$ (and omits isolated
  vertices). Summing each unary weight once over $(i, x) \in V \times L$, namely
  $|L| \sum_{i \in V} \sum_{x \in L} \theta^\delta_{i,x} + \sum_{\{i,j\} \in E} \sum_{x,y \in L}
  \theta^\delta_{ij,xy}$, cancels every $\delta_{ij,x}$ identically on all graphs and bounds
  every unary and binary weight from below (`msdInvariant_eq` and `msd_weights_bddBelow`).
-/

namespace Papers.arxiv_2403_07004

open scoped Matrix
open Filter Topology

public section

/-! ### Pairwise MAP Inference and Reparameterization -/

/-- Pairwise MAP inference weight vector `θ` on an undirected graph `G : SimpleGraph V` with
label set `L`, consisting of unary potentials `θ_{i, x}` and symmetric binary potentials
`θ_{ij, xy} = θ_{ji, yx}`. -/
@[ext]
structure MAPWeights {V : Type*} (G : SimpleGraph V) (L : Type*) where
  /-- Unary potentials `θ_{i, x}` for `i ∈ V` and `x ∈ L`. -/
  unary : V → L → ℝ
  /-- Binary potentials `θ_{ij, xy}` for vertices `i, j ∈ V` and labels `x, y ∈ L`. -/
  binary : V → V → L → L → ℝ
  /-- Symmetry of binary potentials: `θ_{ij, xy} = θ_{ji, yx}`. -/
  binary_symm : ∀ (i j : V) (x y : L), binary i j x y = binary j i y x

section GraphDefs

variable {V L : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Objective value of a labeling `x : V → L` under weights `θ` (Equation `\ref{eq:maxsum}`). -/
def mapLabelingEnergy (θ : MAPWeights G L) (x : V → L) : ℝ :=
  ∑ i : V, θ.unary i (x i) +
    ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ θ.binary i j (x i) (x j),
        fun i j ↦ θ.binary_symm i j (x i) (x j)⟩ e

lemma mapLabelingEnergy_def (θ : MAPWeights G L) (x : V → L) :
    mapLabelingEnergy θ x =
      ∑ i : V, θ.unary i (x i) +
        ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ θ.binary i j (x i) (x j),
            fun i j ↦ θ.binary_symm i j (x i) (x j)⟩ e := by
  unfold mapLabelingEnergy; rfl

/-- Optimal pairwise MAP inference value `F(θ) = max_{x : V → L} E(θ, x)`
(Equation `\ref{eq:maxsum}`). -/
noncomputable def mapMaxValue [DecidableEq V] [Fintype L] [Nonempty L] (θ : MAPWeights G L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : V → L ↦ mapLabelingEnergy θ x

lemma mapMaxValue_def [DecidableEq V] [Fintype L] [Nonempty L] (θ : MAPWeights G L) :
    mapMaxValue θ =
      Finset.univ.sup' Finset.univ_nonempty fun x : V → L ↦ mapLabelingEnergy θ x := by
  unfold mapMaxValue; rfl

/-- Message-reparameterized weight vector `θ^δ` indexed by `G.Dart × L`
(Equation `\ref{eq:reparam}`). -/
noncomputable def reparamWeights [DecidableEq V] (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    MAPWeights G L where
  unary i x := θ.unary i x - ∑ d : G.Dart with d.fst = i, δ (d, x)
  binary i j x y :=
    if h : G.Adj i j then
      θ.binary i j x y + δ (⟨(i, j), h⟩, x) + δ (⟨(j, i), h.symm⟩, y)
    else
      θ.binary i j x y
  binary_symm i j x y := by
    by_cases h : G.Adj i j
    · simp [h, h.symm, θ.binary_symm]; ring
    · have h' : ¬ G.Adj j i := fun hji ↦ h hji.symm
      simp [h, h', θ.binary_symm]

@[simp]
lemma reparamWeights_unary [DecidableEq V] (θ : MAPWeights G L) (δ : G.Dart × L → ℝ)
    (i : V) (x : L) :
    (reparamWeights θ δ).unary i x =
      θ.unary i x - ∑ d : G.Dart with d.fst = i, δ (d, x) := by
  unfold reparamWeights; rfl

@[simp]
lemma reparamWeights_binary_of_adj [DecidableEq V] (θ : MAPWeights G L) (δ : G.Dart × L → ℝ)
    {i j : V} (h : G.Adj i j) (x y : L) :
    (reparamWeights θ δ).binary i j x y =
      θ.binary i j x y + δ (⟨(i, j), h⟩, x) + δ (⟨(j, i), h.symm⟩, y) := by
  unfold reparamWeights; simp [h]

@[simp]
lemma reparamWeights_binary_of_not_adj [DecidableEq V] (θ : MAPWeights G L) (δ : G.Dart × L → ℝ)
    {i j : V} (h : ¬ G.Adj i j) (x y : L) :
    (reparamWeights θ δ).binary i j x y = θ.binary i j x y := by
  unfold reparamWeights; simp [h]

@[simp]
lemma reparamWeights_zero [DecidableEq V] (θ : MAPWeights G L) :
    reparamWeights θ 0 = θ := by
  apply MAPWeights.ext
  · ext i x; simp
  · ext i j x y; by_cases h : G.Adj i j <;> simp [h]

private lemma two_mul_sum_edgeFinset_eq_sum_dart
    (g : V → V → ℝ) (hsymm : ∀ i j, g i j = g j i) :
    (2 : ℝ) * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨g, hsymm⟩ e =
      ∑ d : G.Dart, g d.fst d.snd := by
  classical
  have hmaps : ∀ d ∈ (Finset.univ : Finset G.Dart), d.edge ∈ G.edgeFinset :=
    fun d _ ↦ G.mem_edgeFinset.mpr d.adj
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun d : G.Dart ↦ g d.fst d.snd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hadj : G.Adj i j := G.mem_edgeFinset.mp he
    have hne : i ≠ j := G.ne_of_adj hadj
    let d₁ : G.Dart := ⟨(i, j), hadj⟩
    let d₂ : G.Dart := ⟨(j, i), hadj.symm⟩
    have hd_ne : d₁ ≠ d₂ := fun h ↦ hne (congrArg (fun d : G.Dart ↦ d.fst) h)
    have hfib : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(i, j)) = {d₁, d₂} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; ext <;> assumption
        · right; ext <;> assumption
      · rintro (rfl | rfl)
        · left; exact ⟨rfl, rfl⟩
        · right; exact ⟨rfl, rfl⟩
    rw [hfib, Finset.sum_pair hd_ne]
    simp only [Sym2.lift_mk, d₁, d₂, hsymm j i]
    ring

private lemma sum_dart_symm (f : G.Dart → ℝ) :
    ∑ d : G.Dart, f d.symm = ∑ d : G.Dart, f d :=
  Equiv.sum_comp ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
    SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩ f

/-- Reparameterization preserves the energy of every labeling `x : V → L`. -/
theorem mapLabelingEnergy_reparam [DecidableEq V] (θ : MAPWeights G L)
    (δ : G.Dart × L → ℝ) (x : V → L) :
    mapLabelingEnergy (reparamWeights θ δ) x = mapLabelingEnergy θ x := by
  simp only [mapLabelingEnergy_def]
  have hunary : ∑ i : V, (reparamWeights θ δ).unary i (x i) =
      ∑ i : V, θ.unary i (x i) - ∑ d : G.Dart, δ (d, x d.fst) := by
    have hsplit : ∑ i : V, (reparamWeights θ δ).unary i (x i) =
        ∑ i : V, θ.unary i (x i) -
          ∑ i : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i), δ (d, x i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ reparamWeights_unary θ δ i (x i)
    rw [hsplit]
    congr 1
    rw [← Finset.sum_fiberwise (Finset.univ : Finset G.Dart)
      (fun d : G.Dart ↦ d.fst) (fun d : G.Dart ↦ δ (d, x d.fst))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    rw [(Finset.mem_filter.mp hd).2]
  have hbinary :
      (2 : ℝ) * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j ↦ (reparamWeights θ δ).binary i j (x i) (x j),
          fun i j ↦ (reparamWeights θ δ).binary_symm i j (x i) (x j)⟩ e =
      (2 : ℝ) * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun i j ↦ θ.binary i j (x i) (x j),
          fun i j ↦ θ.binary_symm i j (x i) (x j)⟩ e +
      (2 : ℝ) * ∑ d : G.Dart, δ (d, x d.fst) := by
    rw [two_mul_sum_edgeFinset_eq_sum_dart, two_mul_sum_edgeFinset_eq_sum_dart]
    have hd : ∑ d : G.Dart, (reparamWeights θ δ).binary d.fst d.snd (x d.fst) (x d.snd) =
        ∑ d : G.Dart,
          (θ.binary d.fst d.snd (x d.fst) (x d.snd) +
            δ (d, x d.fst) + δ (d.symm, x d.symm.fst)) := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [reparamWeights_binary_of_adj θ δ d.adj]; rfl
    rw [hd, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_dart_symm (fun d : G.Dart ↦ δ (d, x d.fst))]
    ring
  linarith

/-- Reparameterization preserves the maximum MAP value `F(θ^δ) = F(θ)`. -/
theorem mapMaxValue_reparam [DecidableEq V] [Fintype L] [Nonempty L]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    mapMaxValue (reparamWeights θ δ) = mapMaxValue θ := by
  simp only [mapMaxValue_def, mapLabelingEnergy_reparam]

end GraphDefs

/-- Binary feature index `{(i, x), (j, y)}` with `{i, j} ∈ E` (Equation `\ref{eq:I}`). -/
abbrev MSDEdgeFeature {V : Type*} (G : SimpleGraph V) (L : Type*) : Type _ :=
  { q : Sym2 (V × L) // Sym2.map Prod.fst q ∈ G.edgeSet }

/-- Feature index type `(V × L) ⊕ MSDEdgeFeature G L` corresponding to the index set `I`
in Equation `\ref{eq:I}`. -/
abbrev MSDFeature {V : Type*} (G : SimpleGraph V) (L : Type*) : Type _ :=
  (V × L) ⊕ MSDEdgeFeature G L

private lemma adj_of_mem_edgeSet {V L : Type*} {G : SimpleGraph V} {a b : V × L}
    (hq : Sym2.map Prod.fst s(a, b) ∈ G.edgeSet) : G.Adj a.1 b.1 := hq

private lemma mem_edgeSet_of_adj {V L : Type*} {G : SimpleGraph V} {a b : V × L}
    (hab : G.Adj a.1 b.1) : Sym2.map Prod.fst s(a, b) ∈ G.edgeSet := hab

/-- Weight of a unary or binary feature `r : MSDFeature G L` under `θ`. -/
def featureWeight {V L : Type*} {G : SimpleGraph V}
    (θ : MAPWeights G L) : MSDFeature G L → ℝ
  | Sum.inl (i, x) => θ.unary i x
  | Sum.inr q =>
    Sym2.lift ⟨fun a b : V × L ↦ θ.binary a.1 b.1 a.2 b.2,
      fun a b ↦ θ.binary_symm a.1 b.1 a.2 b.2⟩ q.1

@[simp]
lemma featureWeight_inl {V L : Type*} {G : SimpleGraph V}
    (θ : MAPWeights G L) (i : V) (x : L) :
    featureWeight θ (Sum.inl (i, x)) = θ.unary i x := by
  unfold featureWeight; rfl

@[simp]
lemma featureWeight_inr_mk {V L : Type*} {G : SimpleGraph V}
    (θ : MAPWeights G L) {i j : V} {x y : L}
    (hij : Sym2.map Prod.fst s((i, x), (j, y)) ∈ G.edgeSet) :
    featureWeight θ (Sum.inr ⟨s((i, x), (j, y)), hij⟩) = θ.binary i j x y := by
  unfold featureWeight; rfl

private noncomputable def edgeFeatureFiber {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (L : Type*) [Fintype L] (e : G.edgeSet) :
    Finset (MSDEdgeFeature G L) := by
  classical
  exact Finset.univ.filter fun q : MSDEdgeFeature G L ↦ Sym2.map Prod.fst q.1 = e.1

private lemma edgeFeatureFiber_nonempty {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (L : Type*) [Fintype L] [Nonempty L] (e : G.edgeSet) :
    (edgeFeatureFiber L e).Nonempty := by
  classical
  let y₀ : L := Classical.arbitrary L
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    refine ⟨⟨s((i, y₀), (j, y₀)), mem_edgeSet_of_adj he⟩, ?_⟩
    simp [edgeFeatureFiber]

section UpperBounds

variable {V L : Type*} [Fintype V] [Fintype L] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Sum-of-maxima LP relaxation upper bound `U₁(θ) = ∑_i max_x θ_{i,x} + ∑_e max_{x,y} θ_{e,xy}`. -/
noncomputable def mapUpperBound₁ [Nonempty L] (θ : MAPWeights G L) : ℝ :=
  (∑ i : V, Finset.univ.sup' Finset.univ_nonempty fun x : L ↦ θ.unary i x) +
    ∑ e : G.edgeSet,
      (edgeFeatureFiber L e).sup' (edgeFeatureFiber_nonempty L e) fun q ↦
        featureWeight θ (Sum.inr q)

/-- Global maximum upper bound `U₂(θ) = max_{r ∈ I} θ_r` (defaults to `0` when `V` is empty). -/
noncomputable def mapUpperBound₂ (θ : MAPWeights G L) : ℝ := by
  classical
  exact if _ : Nonempty (MSDFeature G L) then
    Finset.univ.sup' Finset.univ_nonempty (featureWeight θ)
  else
    0

lemma featureWeight_le_mapUpperBound₂ (θ : MAPWeights G L) (r : MSDFeature G L) :
    featureWeight θ r ≤ mapUpperBound₂ θ := by
  classical
  have hne : Nonempty (MSDFeature G L) := ⟨r⟩
  unfold mapUpperBound₂
  split_ifs
  exact Finset.le_sup' (featureWeight θ) (Finset.mem_univ r)

lemma unary_le_mapUpperBound₂ (θ : MAPWeights G L) (i : V) (x : L) :
    θ.unary i x ≤ mapUpperBound₂ θ :=
  featureWeight_le_mapUpperBound₂ θ (Sum.inl (i, x))

lemma binary_le_mapUpperBound₂ (θ : MAPWeights G L) {i j : V} (hij : G.Adj i j) (x y : L) :
    θ.binary i j x y ≤ mapUpperBound₂ θ :=
  featureWeight_le_mapUpperBound₂ θ (Sum.inr ⟨s((i, x), (j, y)), mem_edgeSet_of_adj hij⟩)

/-- First inequality in Equation `\ref{eq:F<U<U}`: `F(θ) ≤ U₁(θ)`. -/
theorem mapMaxValue_le_mapUpperBound₁ [DecidableEq V] [Nonempty L] (θ : MAPWeights G L) :
    mapMaxValue θ ≤ mapUpperBound₁ θ := by
  classical
  rw [mapMaxValue_def, Finset.sup'_le_iff]
  intro x _
  rw [mapLabelingEnergy_def, mapUpperBound₁]
  refine add_le_add ?_ ?_
  · exact Finset.sum_le_sum fun i _ ↦
      Finset.le_sup' (fun z : L ↦ θ.unary i z) (Finset.mem_univ (x i))
  · have hcoe :
        (∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ θ.binary i j (x i) (x j),
            fun i j ↦ θ.binary_symm i j (x i) (x j)⟩ e) =
        ∑ e : G.edgeSet,
          Sym2.lift ⟨fun i j ↦ θ.binary i j (x i) (x j),
            fun i j ↦ θ.binary_symm i j (x i) (x j)⟩ e.1 :=
      Finset.sum_subtype G.edgeFinset (fun _ ↦ G.mem_edgeFinset) _
    rw [hcoe]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ i j =>
      let q : MSDEdgeFeature G L := ⟨s((i, x i), (j, x j)), mem_edgeSet_of_adj he⟩
      have hq_mem : q ∈ edgeFeatureFiber L ⟨s(i, j), he⟩ := by simp [edgeFeatureFiber, q]
      simp only [Sym2.lift_mk]
      rw [← featureWeight_inr_mk θ he]
      exact Finset.le_sup' (fun q' : MSDEdgeFeature G L ↦ featureWeight θ (Sum.inr q')) hq_mem

/-- Second inequality in Equation `\ref{eq:F<U<U}`: `U₁(θ) ≤ (|V| + |E|) U₂(θ)`. -/
theorem mapUpperBound₁_le_card_mul_mapUpperBound₂ [Nonempty L] (θ : MAPWeights G L) :
    mapUpperBound₁ θ ≤ ((Fintype.card V + G.edgeFinset.card : ℕ) : ℝ) * mapUpperBound₂ θ := by
  rw [mapUpperBound₁]
  have h1 : (∑ i : V, Finset.univ.sup' Finset.univ_nonempty fun x : L ↦ θ.unary i x) ≤
      (Fintype.card V : ℝ) * mapUpperBound₂ θ := by
    have hsum : (∑ i : V, Finset.univ.sup' Finset.univ_nonempty fun x : L ↦ θ.unary i x) ≤
        ∑ _ : V, mapUpperBound₂ θ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.sup'_le_iff]; intro x _; exact unary_le_mapUpperBound₂ θ i x
    simpa using hsum
  have h2 : (∑ e : G.edgeSet,
      (edgeFeatureFiber L e).sup' (edgeFeatureFiber_nonempty L e) fun q ↦
        featureWeight θ (Sum.inr q)) ≤
      (G.edgeFinset.card : ℝ) * mapUpperBound₂ θ := by
    have hsum : (∑ e : G.edgeSet,
        (edgeFeatureFiber L e).sup' (edgeFeatureFiber_nonempty L e) fun q ↦
          featureWeight θ (Sum.inr q)) ≤
        ∑ _ : G.edgeSet, mapUpperBound₂ θ := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [Finset.sup'_le_iff]; intro q _; exact featureWeight_le_mapUpperBound₂ θ (Sum.inr q)
    simpa [G.edgeFinset_card] using hsum
  push_cast
  linarith

end UpperBounds

/-! ### Max-Sum Diffusion Algorithm (Algorithm 2) -/

section AlgorithmDefs

variable {V L : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Fixed-point condition of Max-Sum Diffusion (Equation `\ref{eq:msd-fp}`):
`θ^δ_{i, x} = max_{y ∈ L} θ^δ_{ij, xy}` for every `(i, j, x) ∈ P`. -/
def IsMSDFixedPoint [Fintype L] [Nonempty L] (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) : Prop :=
  ∀ (d : G.Dart) (x : L),
    (reparamWeights θ δ).unary d.fst x =
      Finset.univ.sup' Finset.univ_nonempty fun y : L ↦
        (reparamWeights θ δ).binary d.fst d.snd x y

lemma isMSDFixedPoint_def [Fintype L] [Nonempty L] (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    IsMSDFixedPoint θ δ ↔
      ∀ (d : G.Dart) (x : L),
        (reparamWeights θ δ).unary d.fst x =
          Finset.univ.sup' Finset.univ_nonempty fun y : L ↦
            (reparamWeights θ δ).binary d.fst d.snd x y :=
  Iff.rfl

/-- Single coordinate increment `d = (1/2) (θ^δ_{i, x} - max_{y ∈ L} θ^δ_{ij, xy})`
in Algorithm `\ref{alg:msd}` (Equation `\ref{eq:msd-update}`). -/
noncomputable def msdDelta [Fintype L] [Nonempty L] (θ : MAPWeights G L)
    (p : G.Dart × L) (δ : G.Dart × L → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((reparamWeights θ δ).unary p.1.fst p.2 -
      Finset.univ.sup' Finset.univ_nonempty fun y : L ↦
        (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 y)

lemma msdDelta_def [Fintype L] [Nonempty L] (θ : MAPWeights G L)
    (p : G.Dart × L) (δ : G.Dart × L → ℝ) :
    msdDelta θ p δ =
      (1 / 2 : ℝ) *
        ((reparamWeights θ δ).unary p.1.fst p.2 -
          Finset.univ.sup' Finset.univ_nonempty fun y : L ↦
            (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 y) := by
  unfold msdDelta; rfl

/-- Single inner update of Max-Sum Diffusion updating `δ p ↦ δ p + msdDelta θ p δ`
(Equation `\ref{eq:msd-update}`). -/
noncomputable def msdStep [Fintype L] [Nonempty L] [DecidableEq L] (θ : MAPWeights G L)
    (p : G.Dart × L) (δ : G.Dart × L → ℝ) : G.Dart × L → ℝ :=
  Function.update δ p (δ p + msdDelta θ p δ)

lemma msdStep_def [Fintype L] [Nonempty L] [DecidableEq L] (θ : MAPWeights G L)
    (p : G.Dart × L) (δ : G.Dart × L → ℝ) :
    msdStep θ p δ = Function.update δ p (δ p + msdDelta θ p δ) := by
  unfold msdStep; rfl

@[simp]
lemma msdStep_self [Fintype L] [Nonempty L] [DecidableEq L] (θ : MAPWeights G L)
    (p : G.Dart × L) (δ : G.Dart × L → ℝ) :
    msdStep θ p δ p = δ p + msdDelta θ p δ := by
  simp [msdStep_def]

@[simp]
lemma msdStep_of_ne [Fintype L] [Nonempty L] [DecidableEq L] (θ : MAPWeights G L)
    {p q : G.Dart × L} (hqp : q ≠ p) (δ : G.Dart × L → ℝ) :
    msdStep θ p δ q = δ q := by
  simp [msdStep_def, hqp]

/-- Perturbing a single message `δ_p` shifts `θ^δ_{p.1.fst, p.2}` (Equation `\ref{eq:msd-maxf}`). -/
lemma reparamWeights_update_unary_self [DecidableEq L]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) (p : G.Dart × L) (t : ℝ) :
    (reparamWeights θ (Function.update δ p t)).unary p.1.fst p.2 =
      (reparamWeights θ δ).unary p.1.fst p.2 + (δ p - t) := by
  simp only [reparamWeights_unary]
  have hp_mem : p.1 ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = p.1.fst) := by simp
  rw [← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase _ _ hp_mem]
  simp only [Function.update_self]
  have hrest :
      ∑ d ∈ (Finset.univ.filter (fun d : G.Dart ↦ d.fst = p.1.fst)).erase p.1,
        Function.update δ p t (d, p.2) =
      ∑ d ∈ (Finset.univ.filter (fun d : G.Dart ↦ d.fst = p.1.fst)).erase p.1,
        δ (d, p.2) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpne : (d, p.2) ≠ p := fun h ↦ Finset.ne_of_mem_erase hd (congrArg Prod.fst h)
    simp [hpne]
  rw [hrest]
  ring

/-- Perturbing a single message `δ_p` shifts `θ^δ_{p.1.fst p.1.snd, p.2 y}`
(Equation `\ref{eq:msd-maxf}`). -/
lemma reparamWeights_update_binary_self [DecidableEq L]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) (p : G.Dart × L) (t : ℝ) (y : L) :
    (reparamWeights θ (Function.update δ p t)).binary p.1.fst p.1.snd p.2 y =
      (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 y + (t - δ p) := by
  rw [reparamWeights_binary_of_adj θ _ p.1.adj, reparamWeights_binary_of_adj θ _ p.1.adj]
  have hp1 : (⟨(p.1.fst, p.1.snd), p.1.adj⟩ : G.Dart) = p.1 := by ext <;> rfl
  have hp2 : ((⟨(p.1.snd, p.1.fst), p.1.adj.symm⟩ : G.Dart), y) ≠ p := fun h ↦
    G.ne_of_adj p.1.adj (congrArg (fun d : G.Dart ↦ d.fst) (congrArg Prod.fst h)).symm
  rw [hp1, Function.update_self, Function.update_of_ne hp2]
  ring

end AlgorithmDefs

/-- Canonical enumeration `(G.Dart × L) ≃ Fin n` used to order the inner sweep of Algorithm 2. -/
noncomputable def msdColEquiv {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (L : Type*) [Fintype L] :
    (G.Dart × L) ≃ Fin (Fintype.card (G.Dart × L)) :=
  Fintype.equivFin (G.Dart × L)

/-- Canonical enumeration `MSDFeature G L ≃ Fin m` of the affine constraints in `U₂(θ^δ)`. -/
noncomputable def msdRowEquiv {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (L : Type*) [Fintype L] :
    MSDFeature G L ≃ Fin (Fintype.card (MSDFeature G L)) := by
  classical
  exact Fintype.equivFin (MSDFeature G L)

section SweepDefs

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L] [DecidableEq L]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Partial cyclic sweep of Algorithm `\ref{alg:msd}` updating the first `k` coordinates. -/
noncomputable def msdSweepPrefix (θ : MAPWeights G L) :
    (k : ℕ) → k ≤ Fintype.card (G.Dart × L) → (G.Dart × L → ℝ) → (G.Dart × L → ℝ)
  | 0, _, δ => δ
  | k + 1, hk, δ =>
    msdStep θ ((msdColEquiv G L).symm ⟨k, hk⟩) (msdSweepPrefix θ k (Nat.le_of_lt hk) δ)

@[simp]
lemma msdSweepPrefix_zero (θ : MAPWeights G L) (h0 : 0 ≤ Fintype.card (G.Dart × L))
    (δ : G.Dart × L → ℝ) :
    msdSweepPrefix θ 0 h0 δ = δ := by unfold msdSweepPrefix; rfl

@[simp]
lemma msdSweepPrefix_succ (θ : MAPWeights G L) (k : ℕ) (hk : k + 1 ≤ Fintype.card (G.Dart × L))
    (δ : G.Dart × L → ℝ) :
    msdSweepPrefix θ (k + 1) hk δ =
      msdStep θ ((msdColEquiv G L).symm ⟨k, hk⟩)
        (msdSweepPrefix θ k (Nat.le_of_lt hk) δ) := by
  conv_lhs => unfold msdSweepPrefix

/-- One full outer cyclic sweep of Max-Sum Diffusion (Algorithm `\ref{alg:msd}`). -/
noncomputable def msdSweep (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) : G.Dart × L → ℝ :=
  msdSweepPrefix θ (Fintype.card (G.Dart × L)) le_rfl δ

lemma msdSweep_def (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    msdSweep θ δ = msdSweepPrefix θ (Fintype.card (G.Dart × L)) le_rfl δ := by
  unfold msdSweep; rfl

/-- Maximum step magnitude accumulated during the first `k` inner updates of a sweep. -/
noncomputable def msdEtaPrefix (θ : MAPWeights G L) :
    (k : ℕ) → k ≤ Fintype.card (G.Dart × L) → (G.Dart × L → ℝ) → ℝ
  | 0, _, _ => 0
  | k + 1, hk, δ =>
    max |msdDelta θ ((msdColEquiv G L).symm ⟨k, hk⟩)
          (msdSweepPrefix θ k (Nat.le_of_lt hk) δ)|
      (msdEtaPrefix θ k (Nat.le_of_lt hk) δ)

@[simp]
lemma msdEtaPrefix_zero (θ : MAPWeights G L) (h0 : 0 ≤ Fintype.card (G.Dart × L))
    (δ : G.Dart × L → ℝ) :
    msdEtaPrefix θ 0 h0 δ = 0 := by unfold msdEtaPrefix; rfl

@[simp]
lemma msdEtaPrefix_succ (θ : MAPWeights G L) (k : ℕ) (hk : k + 1 ≤ Fintype.card (G.Dart × L))
    (δ : G.Dart × L → ℝ) :
    msdEtaPrefix θ (k + 1) hk δ =
      max |msdDelta θ ((msdColEquiv G L).symm ⟨k, hk⟩)
            (msdSweepPrefix θ k (Nat.le_of_lt hk) δ)|
        (msdEtaPrefix θ k (Nat.le_of_lt hk) δ) := by
  conv_lhs => unfold msdEtaPrefix

/-- Outer sweep residual `η` computed during one pass of Algorithm `\ref{alg:msd}`. -/
noncomputable def msdEta (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) : ℝ :=
  msdEtaPrefix θ (Fintype.card (G.Dart × L)) le_rfl δ

lemma msdEta_def (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    msdEta θ δ = msdEtaPrefix θ (Fintype.card (G.Dart × L)) le_rfl δ := by
  unfold msdEta; rfl

/-- Sequence of outer message vectors `δ^(t)` generated by Algorithm `\ref{alg:msd}` from `δ₀`. -/
noncomputable def msdIter (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) : ℕ → (G.Dart × L → ℝ)
  | 0 => δ₀
  | t + 1 => msdSweep θ (msdIter θ δ₀ t)

@[simp]
lemma msdIter_zero (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) :
    msdIter θ δ₀ 0 = δ₀ := by unfold msdIter; rfl

@[simp]
lemma msdIter_succ (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) (t : ℕ) :
    msdIter θ δ₀ (t + 1) = msdSweep θ (msdIter θ δ₀ t) := by
  conv_lhs => unfold msdIter

end SweepDefs

/-! ### Reduction to Coordinate Descent on Pointwise Maxima of Affine Functions -/

private def edgeFeatureCoeff {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} (a b : V × L) (p : G.Dart × L) : ℝ :=
  (if p.1.fst = a.1 ∧ p.1.snd = b.1 ∧ p.2 = a.2 then 1 else 0) +
    (if p.1.fst = b.1 ∧ p.1.snd = a.1 ∧ p.2 = b.2 then 1 else 0)

private lemma edgeFeatureCoeff_symm {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} (a b : V × L) (p : G.Dart × L) :
    edgeFeatureCoeff (G := G) a b p = edgeFeatureCoeff (G := G) b a p := by
  unfold edgeFeatureCoeff; exact add_comm _ _

private def msdRawMatrix {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} : MSDFeature G L → (G.Dart × L) → ℝ
  | Sum.inl (i, x), p => if p.1.fst = i ∧ p.2 = x then (-1 : ℝ) else 0
  | Sum.inr q, p =>
    Sym2.lift ⟨fun a b ↦ edgeFeatureCoeff (G := G) a b p,
      fun a b ↦ by dsimp only; exact edgeFeatureCoeff_symm (G := G) a b p⟩ q.1

/-- Constraint matrix `A ∈ {-1, 0, +1}^{m × n}` representing the reparameterization map
`δ ↦ θ^δ - θ` in the standard basis indexed by `msdRowEquiv` and `msdColEquiv`. -/
noncomputable def msdMatrix {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (L : Type*) [Fintype L] [DecidableEq L] :
    Matrix (Fin (Fintype.card (MSDFeature G L))) (Fin (Fintype.card (G.Dart × L))) ℝ :=
  Matrix.of fun i j ↦ msdRawMatrix ((msdRowEquiv G L).symm i) ((msdColEquiv G L).symm j)

/-- Offset vector `b ∈ ℝ^m` representing the initial weight vector `θ`. -/
noncomputable def msdOffset {V L : Type*} [Fintype V] [Fintype L]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) : Fin (Fintype.card (MSDFeature G L)) → ℝ :=
  fun i ↦ featureWeight θ ((msdRowEquiv G L).symm i)

private lemma edgeFeatureCoeff_unit {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} {a b : V × L} (hab : G.Adj a.1 b.1) (p : G.Dart × L) :
    edgeFeatureCoeff (G := G) a b p = 0 ∨ edgeFeatureCoeff (G := G) a b p = 1 := by
  have hne : a.1 ≠ b.1 := G.ne_of_adj hab
  unfold edgeFeatureCoeff
  split_ifs with h1 h2 h2
  · exact absurd (h1.1.symm.trans h2.1) hne
  · right; norm_num
  · right; norm_num
  · left; norm_num

private lemma msdRawMatrix_unit {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} (r : MSDFeature G L) (p : G.Dart × L) :
    msdRawMatrix r p = -1 ∨ msdRawMatrix r p = 0 ∨ msdRawMatrix r p = 1 := by
  rcases r with ⟨i, x⟩ | ⟨q, hq⟩
  · simp only [msdRawMatrix]
    split_ifs
    · left; rfl
    · right; left; rfl
  · induction q using Sym2.ind with
    | _ a b =>
      simp only [msdRawMatrix, Sym2.lift_mk]
      rcases edgeFeatureCoeff_unit (G := G) (adj_of_mem_edgeSet hq) p with h0 | h1
      · right; left; exact h0
      · right; right; exact h1

/-- Every entry of `msdMatrix G L` lies in `{-1, 0, 1}` (Equation `\ref{eq:slopes}`). -/
theorem msdMatrix_unit_slopes {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (L : Type*) [Fintype L] [DecidableEq L]
    (i : Fin (Fintype.card (MSDFeature G L))) (j : Fin (Fintype.card (G.Dart × L))) :
    msdMatrix G L i j = -1 ∨ msdMatrix G L i j = 0 ∨ msdMatrix G L i j = 1 := by
  unfold msdMatrix
  simpa using msdRawMatrix_unit ((msdRowEquiv G L).symm i) ((msdColEquiv G L).symm j)

private lemma msdRawMatrix_inl_eq_neg_one_iff {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} (i : V) (x : L) (p : G.Dart × L) :
    msdRawMatrix (Sum.inl (i, x)) p = -1 ↔ p.1.fst = i ∧ p.2 = x := by
  simp only [msdRawMatrix]
  split_ifs with h <;> simp [h]

private lemma edgeFeatureCoeff_eq_one_iff {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} {a b : V × L} (hab : G.Adj a.1 b.1) (p : G.Dart × L) :
    edgeFeatureCoeff (G := G) a b p = 1 ↔
      (p.1.fst = a.1 ∧ p.1.snd = b.1 ∧ p.2 = a.2) ∨
      (p.1.fst = b.1 ∧ p.1.snd = a.1 ∧ p.2 = b.2) := by
  have hne : a.1 ≠ b.1 := G.ne_of_adj hab
  unfold edgeFeatureCoeff
  split_ifs with h1 h2 h2
  · exact absurd (h1.1.symm.trans h2.1) hne
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

private lemma msdRawMatrix_inr_mk_eq_one_iff {V L : Type*} [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} {a b : V × L}
    (hab : Sym2.map Prod.fst s(a, b) ∈ G.edgeSet) (p : G.Dart × L) :
    msdRawMatrix (Sum.inr ⟨s(a, b), hab⟩) p = 1 ↔
      (p.1.fst = a.1 ∧ p.1.snd = b.1 ∧ p.2 = a.2) ∨
      (p.1.fst = b.1 ∧ p.1.snd = a.1 ∧ p.2 = b.2) := by
  have hadj : G.Adj a.1 b.1 := adj_of_mem_edgeSet hab
  have hlift : msdRawMatrix (Sum.inr ⟨s(a, b), hab⟩) p = edgeFeatureCoeff (G := G) a b p := rfl
  rw [hlift, edgeFeatureCoeff_eq_one_iff (G := G) hadj p]

/-- Column sign consistency of `msdMatrix G L` when `L` is nonempty: every column `p = (d, x)`
has entry `-1` in row `(d.fst, x)` and `+1` in row `s((d.fst, x), (d.snd, y₀))`. -/
theorem msdMatrix_signConsistent {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (L : Type*) [Fintype L] [Nonempty L] [DecidableEq L] :
    SignConsistent (msdMatrix G L) := by
  rw [signConsistent_def]
  intro j
  let p := (msdColEquiv G L).symm j
  let y₀ : L := Classical.arbitrary L
  constructor
  · refine ⟨msdRowEquiv G L (Sum.inl (p.1.fst, p.2)), ?_⟩
    unfold msdMatrix; dsimp only [p]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, msdRawMatrix, and_self, ↓reduceIte]
    norm_num
  · let q : MSDEdgeFeature G L :=
      ⟨s((p.1.fst, p.2), (p.1.snd, y₀)), mem_edgeSet_of_adj p.1.adj⟩
    refine ⟨msdRowEquiv G L (Sum.inr q), ?_⟩
    have hm : msdRawMatrix (Sum.inr q) p = 1 :=
      (msdRawMatrix_inr_mk_eq_one_iff (mem_edgeSet_of_adj p.1.adj) p).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
    unfold msdMatrix; simp only [Matrix.of_apply, Equiv.symm_apply_apply]; linarith

/-- Affine evaluation `(msdMatrix *ᵥ (δ ∘ eCol.symm) + msdOffset θ) (eRow r)` equals the
reparameterized feature weight `featureWeight (reparamWeights θ δ) r`. -/
theorem msdMatrix_mulVec_add_offset {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) (r : MSDFeature G L) :
    (msdMatrix G L *ᵥ (δ ∘ (msdColEquiv G L).symm) + msdOffset θ) (msdRowEquiv G L r) =
      featureWeight (reparamWeights θ δ) r := by
  have hrow : (msdMatrix G L *ᵥ (δ ∘ (msdColEquiv G L).symm) + msdOffset θ)
      (msdRowEquiv G L r) =
      (∑ p : G.Dart × L, msdRawMatrix r p * δ p) + featureWeight θ r := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, msdMatrix, msdOffset, Matrix.of_apply,
      Equiv.symm_apply_apply, Function.comp_apply]
    rw [Equiv.sum_comp (msdColEquiv G L).symm fun p ↦ msdRawMatrix r p * δ p]
  rw [hrow]
  rcases r with ⟨i, x⟩ | ⟨q, hq⟩
  · simp only [featureWeight_inl, reparamWeights_unary, msdRawMatrix]
    have hsum :
        ∑ p : G.Dart × L, (if p.1.fst = i ∧ p.2 = x then (-1 : ℝ) else 0) * δ p =
          - ∑ d : G.Dart with d.fst = i, δ (d, x) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ d : G.Dart,
          (∑ z : L, (if d.fst = i ∧ z = x then (-1 : ℝ) else 0) * δ (d, z)) =
            if d.fst = i then - δ (d, x) else 0 := by
        intro d; by_cases hdi : d.fst = i <;> simp [hdi]
      simp_rw [hinner]
      rw [← Finset.sum_filter, Finset.sum_neg_distrib]
    rw [hsum]; ring
  · induction q using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a.1 b.1 := adj_of_mem_edgeSet hq
      rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
      simp only [featureWeight_inr_mk, reparamWeights_binary_of_adj θ δ hab,
        msdRawMatrix, Sym2.lift_mk]
      have hterm : ∀ (u w : V) (huw : G.Adj u w) (lbl : L),
          ∑ p : G.Dart × L,
            (if p.1.fst = u ∧ p.1.snd = w ∧ p.2 = lbl then (1 : ℝ) else 0) * δ p =
            δ (⟨(u, w), huw⟩, lbl) := by
        intro u w huw lbl
        let d₀ : G.Dart := ⟨(u, w), huw⟩
        rw [Fintype.sum_prod_type]
        have h1 : ∀ d : G.Dart,
            (∑ z : L, (if d.fst = u ∧ d.snd = w ∧ z = lbl then (1 : ℝ) else 0) * δ (d, z)) =
              if d = d₀ then δ (d₀, lbl) else 0 := by
          intro d
          by_cases hd : d = d₀
          · subst hd; simp [d₀]
          · have hnot : ¬ (d.fst = u ∧ d.snd = w) := fun ⟨h1, h2⟩ ↦ hd (by ext <;> assumption)
            have hif : ∀ z : L,
                (if d.fst = u ∧ d.snd = w ∧ z = lbl then (1 : ℝ) else 0) * δ (d, z) = 0 := by
              intro z; split_ifs with hc
              · exact absurd ⟨hc.1, hc.2.1⟩ hnot
              · exact zero_mul _
            simp [hd, hif]
        simp_rw [h1]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
      unfold edgeFeatureCoeff; simp_rw [add_mul]
      rw [Finset.sum_add_distrib, hterm i j hab x, hterm j i hab.symm y]; ring

/-- The pointwise maximum objective `maxAffineObj (msdMatrix G L) (msdOffset θ) (δ ∘ eCol.symm)`
equals `U₂(θ^δ)`. -/
theorem maxAffineObj_msdMatrix_eq_mapUpperBound₂ {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    [NeZero (Fintype.card (MSDFeature G L))]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    maxAffineObj (msdMatrix G L) (msdOffset θ) (δ ∘ (msdColEquiv G L).symm) =
      mapUpperBound₂ (reparamWeights θ δ) := by
  classical
  rw [maxAffineObj_def]; unfold mapUpperBound₂
  split_ifs with h
  · apply le_antisymm
    · rw [Finset.sup'_le_iff]; intro i _
      let r := (msdRowEquiv G L).symm i
      have hi : msdRowEquiv G L r = i := Equiv.apply_symm_apply _ i
      rw [← hi, affineValue_def, msdMatrix_mulVec_add_offset]
      exact Finset.le_sup' (featureWeight (reparamWeights θ δ)) (Finset.mem_univ r)
    · rw [Finset.sup'_le_iff]; intro r _
      rw [← msdMatrix_mulVec_add_offset θ δ r, ← affineValue_def]
      exact Finset.le_sup'
        (affineValue (msdMatrix G L) (msdOffset θ) (δ ∘ (msdColEquiv G L).symm))
        (Finset.mem_univ (msdRowEquiv G L r))
  · exact absurd (inferInstance : Nonempty (MSDFeature G L)) h

private lemma negSlopeFinset_msdMatrix {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (p : G.Dart × L) :
    negSlopeFinset (msdMatrix G L) (msdColEquiv G L p) =
      {msdRowEquiv G L (Sum.inl (p.1.fst, p.2))} := by
  ext i
  rw [mem_negSlopeFinset, Finset.mem_singleton]
  let r := (msdRowEquiv G L).symm i
  have hi : msdRowEquiv G L r = i := Equiv.apply_symm_apply _ i
  rw [← hi]; simp only [Equiv.apply_eq_iff_eq]
  have hmat : msdMatrix G L (msdRowEquiv G L r) (msdColEquiv G L p) = msdRawMatrix r p := by
    unfold msdMatrix; simp
  rw [hmat]
  constructor
  · intro hlt
    have hneg1 : msdRawMatrix r p = -1 := by
      rcases msdRawMatrix_unit r p with h1 | h0 | h1 <;> linarith
    rcases r with ⟨v, x⟩ | ⟨q, hq⟩
    · obtain ⟨hv, hx⟩ := (msdRawMatrix_inl_eq_neg_one_iff v x p).mp hneg1
      subst hv; subst hx; rfl
    · exfalso; induction q using Sym2.ind with
      | _ a b =>
        rcases edgeFeatureCoeff_unit (G := G) (adj_of_mem_edgeSet hq) p with h0 | h1 <;>
          simp only [msdRawMatrix, Sym2.lift_mk] at hneg1 <;> linarith
  · intro hr; rw [hr]; simp only [msdRawMatrix, and_self, ↓reduceIte]; norm_num

private lemma posSlopeMax_msdMatrix {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) (p : G.Dart × L) :
    posSlopeMax (msdMatrix G L) (msdOffset θ) (msdColEquiv G L p)
      (Function.update (δ ∘ (msdColEquiv G L).symm) (msdColEquiv G L p) 0) =
      (Finset.univ.sup' Finset.univ_nonempty fun y : L ↦
        (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 y) - δ p := by
  have hA : SignConsistent (msdMatrix G L) := msdMatrix_signConsistent G L
  let j := msdColEquiv G L p
  let x0 := Function.update (δ ∘ (msdColEquiv G L).symm) j 0
  have hx0 : x0 = (Function.update δ p 0) ∘ (msdColEquiv G L).symm := by
    ext k; simp only [x0, j, Function.comp_apply, Function.update_apply]
    by_cases hk : k = msdColEquiv G L p
    · subst hk; simp
    · have hpk : (msdColEquiv G L).symm k ≠ p := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
      simp [hk, hpk]
  rw [posSlopeMax_eq_sup' hA]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro i hi
    have hgt : 0 < msdMatrix G L i j := (mem_posSlopeFinset (msdMatrix G L) j i).mp hi
    let r := (msdRowEquiv G L).symm i
    have hir : msdRowEquiv G L r = i := Equiv.apply_symm_apply _ i
    have hmat : msdMatrix G L i j = msdRawMatrix r p := by rw [← hir]; unfold msdMatrix j; simp
    have hpos1 : msdRawMatrix r p = 1 := by
      rcases msdRawMatrix_unit r p with h | h | h <;> linarith
    rcases r with ⟨v, z⟩ | ⟨q, hq⟩
    · exfalso; simp only [msdRawMatrix] at hpos1; split_ifs at hpos1 <;> norm_num at hpos1
    · induction q using Sym2.ind with
      | _ a b =>
        obtain ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ := (msdRawMatrix_inr_mk_eq_one_iff hq p).mp hpos1
        · rcases a with ⟨u, x⟩; rcases b with ⟨w, y⟩
          dsimp only at h1 h2 h3; subst h1 h2 h3; rw [← hir]
          change affineValue (msdMatrix G L) (msdOffset θ) x0
            (msdRowEquiv G L (Sum.inr ⟨s((p.1.fst, p.2), (p.1.snd, y)), hq⟩)) ≤ _
          rw [affineValue_def, hx0, msdMatrix_mulVec_add_offset, featureWeight_inr_mk,
            reparamWeights_update_binary_self]
          have hle := Finset.le_sup'
            (fun z : L ↦ (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 z) (Finset.mem_univ y)
          linarith
        · rcases a with ⟨u, x⟩; rcases b with ⟨w, y⟩
          dsimp only at h1 h2 h3; subst h1 h2 h3; rw [← hir]
          change affineValue (msdMatrix G L) (msdOffset θ) x0
            (msdRowEquiv G L (Sum.inr ⟨s((p.1.snd, x), (p.1.fst, p.2)), hq⟩)) ≤ _
          rw [affineValue_def, hx0, msdMatrix_mulVec_add_offset, featureWeight_inr_mk,
            (reparamWeights θ (Function.update δ p 0)).binary_symm p.1.snd p.1.fst x p.2,
            reparamWeights_update_binary_self]
          have hle := Finset.le_sup'
            (fun z : L ↦ (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 z) (Finset.mem_univ x)
          linarith
  · obtain ⟨yStar, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun z : L ↦ (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 z
    rw [hmax]
    let r : MSDFeature G L :=
      Sum.inr ⟨s((p.1.fst, p.2), (p.1.snd, yStar)), mem_edgeSet_of_adj p.1.adj⟩
    have hmem : msdRowEquiv G L r ∈ posSlopeFinset (msdMatrix G L) j := by
      rw [mem_posSlopeFinset]
      have hm : msdRawMatrix r p = 1 :=
        (msdRawMatrix_inr_mk_eq_one_iff (mem_edgeSet_of_adj p.1.adj) p).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
      unfold msdMatrix j; simp [hm]
    have hval : affineValue (msdMatrix G L) (msdOffset θ) x0 (msdRowEquiv G L r) =
        (reparamWeights θ δ).binary p.1.fst p.1.snd p.2 yStar - δ p := by
      rw [affineValue_def, hx0, msdMatrix_mulVec_add_offset]; dsimp only [r]
      rw [featureWeight_inr_mk, reparamWeights_update_binary_self]; ring
    rw [← hval]; exact Finset.le_sup' _ hmem

private lemma update_comp_colEquiv_symm {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (δ : G.Dart × L → ℝ) (p : G.Dart × L) (t : ℝ) :
    Function.update (δ ∘ (msdColEquiv G L).symm) (msdColEquiv G L p) t =
      (Function.update δ p t) ∘ (msdColEquiv G L).symm := by
  ext j; simp only [Function.comp_apply, Function.update_apply]
  by_cases hj : j = msdColEquiv G L p
  · subst hj; simp
  · have hpj : (msdColEquiv G L).symm j ≠ p := fun h ↦ hj (by rw [← h, Equiv.apply_symm_apply])
    simp [hj, hpj]

/-- Single coordinate update `msdStep` corresponds via `msdColEquiv` to `coordStep` on
`(msdMatrix G L, msdOffset θ)`. -/
theorem msdStep_equiv_coordStep {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (p : G.Dart × L) (δ : G.Dart × L → ℝ) :
    (msdStep θ p δ) ∘ (msdColEquiv G L).symm =
      coordStep (msdMatrix G L) (msdOffset θ) (msdColEquiv G L p)
        (δ ∘ (msdColEquiv G L).symm) := by
  have hA : SignConsistent (msdMatrix G L) := msdMatrix_signConsistent G L
  let j := msdColEquiv G L p
  let x := δ ∘ (msdColEquiv G L).symm
  have hneg : negSlopeMax (msdMatrix G L) (msdOffset θ) j (Function.update x j 0) =
      (reparamWeights θ δ).unary p.1.fst p.2 + δ p := by
    rw [negSlopeMax_eq_sup' hA]
    have hset : negSlopeFinset (msdMatrix G L) j =
        {msdRowEquiv G L (Sum.inl (p.1.fst, p.2))} := negSlopeFinset_msdMatrix p
    have hsingle : ∀ (S : Finset (Fin (Fintype.card (MSDFeature G L)))) (hS : S.Nonempty),
        S = {msdRowEquiv G L (Sum.inl (p.1.fst, p.2))} →
        S.sup' hS (affineValue (msdMatrix G L) (msdOffset θ) (Function.update x j 0)) =
          affineValue (msdMatrix G L) (msdOffset θ) (Function.update x j 0)
            (msdRowEquiv G L (Sum.inl (p.1.fst, p.2))) := by
      intro S hS hEq; subst hEq; simp
    rw [hsingle _ _ hset, affineValue_def, update_comp_colEquiv_symm,
      msdMatrix_mulVec_add_offset, featureWeight_inl, reparamWeights_update_unary_self]; ring
  have hpos := posSlopeMax_msdMatrix θ δ p
  have hmin : coordMin (msdMatrix G L) (msdOffset θ) x j = δ p + msdDelta θ p δ := by
    rw [coordMin_eq_half_sub_of_unit_slopes hA (msdMatrix_unit_slopes G L),
      hneg, hpos, msdDelta_def]
    ring
  rw [msdStep_def, coordStep_def, hmin, ← update_comp_colEquiv_symm]

private lemma msdSweepPrefix_equiv_coordSweepPrefix {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (k : ℕ) (hk : k ≤ Fintype.card (G.Dart × L))
    (δ : G.Dart × L → ℝ) :
    (msdSweepPrefix θ k hk δ) ∘ (msdColEquiv G L).symm =
      coordSweepPrefix (msdMatrix G L) (msdOffset θ) k hk (δ ∘ (msdColEquiv G L).symm) := by
  induction k with
  | zero => rw [msdSweepPrefix_zero, coordSweepPrefix_zero]
  | succ k ih => rw [msdSweepPrefix_succ, coordSweepPrefix_succ, msdStep_equiv_coordStep, ih]; simp

/-- Full cyclic sweep `msdSweep` corresponds via `msdColEquiv` to `coordSweep`. -/
theorem msdSweep_equiv_coordSweep {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    (msdSweep θ δ) ∘ (msdColEquiv G L).symm =
      coordSweep (msdMatrix G L) (msdOffset θ) (δ ∘ (msdColEquiv G L).symm) := by
  rw [msdSweep_def, coordSweep_def]; exact msdSweepPrefix_equiv_coordSweepPrefix θ _ le_rfl δ

private lemma msdEtaPrefix_eq_sweepEtaPrefix {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (k : ℕ) (hk : k ≤ Fintype.card (G.Dart × L)) (δ : G.Dart × L → ℝ) :
    msdEtaPrefix θ k hk δ =
      sweepEtaPrefix (msdMatrix G L) (msdOffset θ) k hk (δ ∘ (msdColEquiv G L).symm) := by
  induction k with
  | zero => rw [msdEtaPrefix_zero, sweepEtaPrefix_zero]
  | succ k ih =>
    rw [msdEtaPrefix_succ, sweepEtaPrefix_succ, ih]; congr 1
    let p := (msdColEquiv G L).symm ⟨k, hk⟩
    let δPrev := msdSweepPrefix θ k (Nat.le_of_lt hk) δ
    have hprev : coordSweepPrefix (msdMatrix G L) (msdOffset θ) k (Nat.le_of_lt hk)
        (δ ∘ (msdColEquiv G L).symm) = δPrev ∘ (msdColEquiv G L).symm :=
      (msdSweepPrefix_equiv_coordSweepPrefix θ k (Nat.le_of_lt hk) δ).symm
    have hval1 : msdStep θ p δPrev ((msdColEquiv G L).symm ⟨k, hk⟩) =
        coordStep (msdMatrix G L) (msdOffset θ) (msdColEquiv G L p)
          (δPrev ∘ (msdColEquiv G L).symm) ⟨k, hk⟩ :=
      congr_fun (msdStep_equiv_coordStep θ p δPrev) ⟨k, hk⟩
    have hpk : (msdColEquiv G L).symm ⟨k, hk⟩ = p := rfl
    have hkp : msdColEquiv G L p = ⟨k, hk⟩ := Equiv.apply_symm_apply _ _
    rw [hpk, hkp, msdStep_self, coordStep_self] at hval1
    rw [hprev]
    have hprev_k : (δPrev ∘ (msdColEquiv G L).symm) ⟨k, hk⟩ = δPrev p := rfl
    rw [hprev_k, ← hval1]; ring_nf; exact (abs_neg _).symm

/-- Sweep residual `msdEta` coincides with `sweepEta` on `(msdMatrix G L, msdOffset θ)`. -/
theorem msdEta_eq_sweepEta {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    msdEta θ δ = sweepEta (msdMatrix G L) (msdOffset θ) (δ ∘ (msdColEquiv G L).symm) := by
  rw [msdEta_def, sweepEta_def]; exact msdEtaPrefix_eq_sweepEtaPrefix θ _ le_rfl δ

/-- Outer iterate sequence `msdIter` corresponds via `msdColEquiv` to `coordDescentIter`. -/
theorem msdIter_equiv_coordDescentIter {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) (t : ℕ) :
    (msdIter θ δ₀ t) ∘ (msdColEquiv G L).symm =
      coordDescentIter (msdMatrix G L) (msdOffset θ) (δ₀ ∘ (msdColEquiv G L).symm) t := by
  induction t with
  | zero => rw [msdIter_zero, coordDescentIter_zero]
  | succ t ih => rw [msdIter_succ, coordDescentIter_succ, msdSweep_equiv_coordSweep, ih]

/-- Max-Sum Diffusion fixed points coincide with coordinate fixed points of Algorithm 1. -/
theorem isMSDFixedPoint_iff_isCoordFixedPoint {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    IsMSDFixedPoint θ δ ↔
      IsCoordFixedPoint (msdMatrix G L) (msdOffset θ) (δ ∘ (msdColEquiv G L).symm) := by
  have hA : SignConsistent (msdMatrix G L) := msdMatrix_signConsistent G L
  rw [isMSDFixedPoint_def, isCoordFixedPoint_def]
  constructor
  · intro hfp j
    let p := (msdColEquiv G L).symm j
    rw [← Equiv.apply_symm_apply (msdColEquiv G L) j]
    have hstep : msdStep θ p δ = δ := by
      ext q; by_cases hqp : q = p
      · subst hqp; rw [msdStep_self, msdDelta_def, hfp p.1 p.2, sub_self, mul_zero, add_zero]
      · exact msdStep_of_ne θ hqp δ
    have hcoord := msdStep_equiv_coordStep θ p δ
    rw [hstep] at hcoord
    have hmin : coordMin (msdMatrix G L) (msdOffset θ) (δ ∘ (msdColEquiv G L).symm)
        (msdColEquiv G L p) = (δ ∘ (msdColEquiv G L).symm) (msdColEquiv G L p) := by
      have := congr_fun hcoord (msdColEquiv G L p); simpa using this.symm
    have hspec := coordMin_spec hA (msdOffset θ) (δ ∘ (msdColEquiv G L).symm)
      (msdColEquiv G L p)
    rwa [coordStep_def, hmin, Function.update_eq_self] at hspec
  · intro hfp d x
    let p : G.Dart × L := (d, x)
    have hstat := hfp (msdColEquiv G L p)
    have hup : Function.update (δ ∘ (msdColEquiv G L).symm) (msdColEquiv G L p) (δ p) =
        δ ∘ (msdColEquiv G L).symm := by
      have heq : (δ ∘ (msdColEquiv G L).symm) (msdColEquiv G L p) = δ p := by simp
      rw [← heq]; exact Function.update_eq_self _ _
    have hmin : δ p =
        coordMin (msdMatrix G L) (msdOffset θ) (δ ∘ (msdColEquiv G L).symm)
          (msdColEquiv G L p) :=
      coordMin_eq_of_isCoordFixedPointAt hA (msdOffset θ) (δ ∘ (msdColEquiv G L).symm)
        (msdColEquiv G L p) (by rwa [hup])
    have hcoord := congr_fun (msdStep_equiv_coordStep θ p δ) (msdColEquiv G L p)
    have hcoord1 : msdStep θ p δ ((msdColEquiv G L).symm (msdColEquiv G L p)) =
        coordStep (msdMatrix G L) (msdOffset θ) (msdColEquiv G L p)
          (δ ∘ (msdColEquiv G L).symm) (msdColEquiv G L p) := hcoord
    rw [Equiv.symm_apply_apply, msdStep_self, coordStep_self] at hcoord1
    have hdelta0 : msdDelta θ p δ = 0 := by linarith
    rw [msdDelta_def] at hdelta0; linarith

/-! ### Weight Lower Bound (`lem:msd_bound`) and Convergence Theorem -/

/-- Conserved linear combination of unary and binary potentials:
`|L| ∑_{i ∈ V} ∑_{x ∈ L} θ^δ_{i, x} + ∑_{q ∈ E × L²} θ^δ_q`. -/
noncomputable def msdInvariant {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) : ℝ :=
  (∑ i : V, ∑ x : L, (Fintype.card L : ℝ) * (reparamWeights θ δ).unary i x) +
    ∑ q : MSDEdgeFeature G L, featureWeight (reparamWeights θ δ) (Sum.inr q)

private lemma two_mul_sum_edgeFeature_eq_sum_dart {V L : Type*} [Fintype V] [Fintype L]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : MAPWeights G L) :
    (2 : ℝ) * (∑ q : MSDEdgeFeature G L, featureWeight w (Sum.inr q)) =
      ∑ d : G.Dart, ∑ xy : L × L, w.binary d.fst d.snd xy.1 xy.2 := by
  classical
  let φ : (G.Dart × (L × L)) → MSDEdgeFeature G L := fun p ↦
    ⟨s((p.1.fst, p.2.1), (p.1.snd, p.2.2)), mem_edgeSet_of_adj p.1.adj⟩
  have hval : ∀ p : G.Dart × (L × L),
      featureWeight w (Sum.inr (φ p)) = w.binary p.1.fst p.1.snd p.2.1 p.2.2 := fun _ ↦ rfl
  rw [← Fintype.sum_prod_type
    (f := fun p : G.Dart × (L × L) ↦ w.binary p.1.fst p.1.snd p.2.1 p.2.2)]
  simp_rw [← hval]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (G.Dart × (L × L))) φ
    (fun p ↦ featureWeight w (Sum.inr (φ p))), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases q with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a.1 b.1 := adj_of_mem_edgeSet hq
    have hne : a.1 ≠ b.1 := G.ne_of_adj hab
    let p₁ : G.Dart × (L × L) := (⟨(a.1, b.1), hab⟩, (a.2, b.2))
    let p₂ : G.Dart × (L × L) := (⟨(b.1, a.1), hab.symm⟩, (b.2, a.2))
    have hp_ne : p₁ ≠ p₂ := fun h ↦ hne (congrArg (fun p : G.Dart × (L × L) ↦ p.1.fst) h)
    have hfib :
        (Finset.univ.filter fun p : G.Dart × (L × L) ↦ φ p = ⟨s(a, b), hq⟩) = {p₁, p₂} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, φ, Sym2.eq_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
          obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
          exact Or.inl (Prod.ext (SimpleGraph.Dart.ext p.1 _ (Prod.ext h1a h2a))
            (Prod.ext h1b h2b))
        · obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1
          obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
          exact Or.inr (Prod.ext (SimpleGraph.Dart.ext p.1 _ (Prod.ext h1a h2a))
            (Prod.ext h1b h2b))
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
    rw [hfib, Finset.sum_pair hp_ne]
    have h2 : featureWeight w (Sum.inr (φ p₂)) = featureWeight w (Sum.inr (φ p₁)) := by
      simp only [hval, p₁, p₂]; exact w.binary_symm b.1 a.1 b.2 a.2
    rw [h2]; have hq_eq : (⟨s(a, b), hq⟩ : MSDEdgeFeature G L) = φ p₁ := rfl; rw [hq_eq]; ring

/-- The linear invariant `msdInvariant θ δ` is independent of `δ`. -/
theorem msdInvariant_eq {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ : G.Dart × L → ℝ) :
    msdInvariant θ δ = msdInvariant θ 0 := by
  classical
  unfold msdInvariant; rw [reparamWeights_zero]
  have hunary :
      (∑ i : V, ∑ x : L, (Fintype.card L : ℝ) * (reparamWeights θ δ).unary i x) =
        (∑ i : V, ∑ x : L, (Fintype.card L : ℝ) * θ.unary i x) -
          (Fintype.card L : ℝ) * ∑ p : G.Dart × L, δ p := by
    have hswap : ∀ f : V → L → ℝ,
        (∑ i : V, ∑ x : L, (Fintype.card L : ℝ) * f i x) =
          (Fintype.card L : ℝ) * ∑ x : L, ∑ i : V, f i x := by
      intro f; rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap, hswap, ← mul_sub]; congr 1
    have hx : ∀ x : L,
        (∑ i : V, (reparamWeights θ δ).unary i x) =
          (∑ i : V, θ.unary i x) - ∑ d : G.Dart, δ (d, x) := by
      intro x; simp_rw [reparamWeights_unary]; rw [Finset.sum_sub_distrib]; congr 1
      exact Finset.sum_fiberwise (Finset.univ : Finset G.Dart)
        (fun d : G.Dart ↦ d.fst) (fun d : G.Dart ↦ δ (d, x))
    simp_rw [hx]; rw [Finset.sum_sub_distrib, Fintype.sum_prod_type]
    congr 1; exact Finset.sum_comm
  have hbinary :
      (2 : ℝ) * (∑ q : MSDEdgeFeature G L, featureWeight (reparamWeights θ δ) (Sum.inr q)) =
      (2 : ℝ) * (∑ q : MSDEdgeFeature G L, featureWeight θ (Sum.inr q)) +
      (2 : ℝ) * ((Fintype.card L : ℝ) * ∑ p : G.Dart × L, δ p) := by
    rw [two_mul_sum_edgeFeature_eq_sum_dart, two_mul_sum_edgeFeature_eq_sum_dart]
    have hd :
        (∑ d : G.Dart, ∑ xy : L × L, (reparamWeights θ δ).binary d.fst d.snd xy.1 xy.2) =
        (∑ d : G.Dart, ∑ xy : L × L, θ.binary d.fst d.snd xy.1 xy.2) +
          ((∑ d : G.Dart, ∑ xy : L × L, δ (d, xy.1)) +
            ∑ d : G.Dart, ∑ xy : L × L, δ (d.symm, xy.2)) := by
      have hterm : ∀ d : G.Dart,
          (∑ xy : L × L, (reparamWeights θ δ).binary d.fst d.snd xy.1 xy.2) =
          (∑ xy : L × L, θ.binary d.fst d.snd xy.1 xy.2) +
            ((∑ xy : L × L, δ (d, xy.1)) + ∑ xy : L × L, δ (d.symm, xy.2)) := by
        intro d
        have h1 : ∀ xy : L × L,
            (reparamWeights θ δ).binary d.fst d.snd xy.1 xy.2 =
              θ.binary d.fst d.snd xy.1 xy.2 + (δ (d, xy.1) + δ (d.symm, xy.2)) := by
          intro xy; rw [reparamWeights_binary_of_adj θ δ d.adj]
          have hsym : (⟨(d.snd, d.fst), d.adj.symm⟩ : G.Dart) = d.symm := rfl
          rw [hsym]; ring
        simp_rw [h1, Finset.sum_add_distrib]
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hd, sum_dart_symm (fun d : G.Dart ↦ ∑ xy : L × L, δ (d, xy.2))]; congr 1
    have hprod_xy : ∀ (f : G.Dart → L → ℝ) (proj : L × L → L),
        (∀ a : L, (Finset.univ.filter fun xy : L × L ↦ proj xy = a).card = Fintype.card L) →
        (∑ d : G.Dart, ∑ xy : L × L, f d (proj xy)) =
          (Fintype.card L : ℝ) * ∑ p : G.Dart × L, f p.1 p.2 := by
      intro f proj hcard
      have hinner : ∀ d : G.Dart,
          (∑ xy : L × L, f d (proj xy)) = (Fintype.card L : ℝ) * ∑ a : L, f d a := by
        intro d
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (L × L)) proj (fun xy ↦ f d (proj xy))]
        have hfib : ∀ a : L,
            (∑ xy ∈ Finset.univ.filter (fun xy : L × L ↦ proj xy = a), f d (proj xy)) =
              (Fintype.card L : ℝ) * f d a := by
          intro a
          have hcongr : (∑ xy ∈ Finset.univ.filter (fun xy : L × L ↦ proj xy = a), f d (proj xy)) =
              ∑ _ ∈ Finset.univ.filter (fun xy : L × L ↦ proj xy = a), f d a :=
            Finset.sum_congr rfl fun xy hxy ↦ by rw [(Finset.mem_filter.mp hxy).2]
          rw [hcongr, Finset.sum_const, hcard a, nsmul_eq_mul]
        simp_rw [hfib, Finset.mul_sum]
      simp_rw [hinner, Fintype.sum_prod_type]; rw [Finset.mul_sum]
    have hc1 : ∀ a : L, (Finset.univ.filter fun xy : L × L ↦ xy.1 = a).card = Fintype.card L := by
      intro a
      have heq : (Finset.univ.filter fun xy : L × L ↦ xy.1 = a) =
          Finset.univ.image fun b : L ↦ (a, b) := by ext ⟨u, v⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_univ]
    have hc2 : ∀ a : L, (Finset.univ.filter fun xy : L × L ↦ xy.2 = a).card = Fintype.card L := by
      intro a
      have heq : (Finset.univ.filter fun xy : L × L ↦ xy.2 = a) =
          Finset.univ.image fun b : L ↦ (b, a) := by ext ⟨u, v⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
    rw [hprod_xy (fun d x ↦ δ (d, x)) Prod.fst hc1, hprod_xy (fun d x ↦ δ (d, x)) Prod.snd hc2]
    ring
  linarith

/-- Along Algorithm 2, the upper bound `U₂(θ^{δ^(t)})` is nonincreasing. -/
theorem mapUpperBound₂_msdIter_antitone {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) :
    Antitone fun t : ℕ ↦ mapUpperBound₂ (reparamWeights θ (msdIter θ δ₀ t)) := by
  have : NeZero (Fintype.card (MSDFeature G L)) := ⟨Fintype.card_ne_zero⟩
  have hanti := maxAffineObj_coordDescentIter_antitone (msdMatrix_signConsistent G L)
    (msdOffset θ) (δ₀ ∘ (msdColEquiv G L).symm)
  intro s t hst; have hle := hanti hst; dsimp only at hle ⊢
  rw [← msdIter_equiv_coordDescentIter, ← msdIter_equiv_coordDescentIter,
    maxAffineObj_msdMatrix_eq_mapUpperBound₂, maxAffineObj_msdMatrix_eq_mapUpperBound₂] at hle
  exact hle

private lemma sum_erase_le_card_mul {ι : Type*} (S : Finset ι)
    {a : ι} (ha : a ∈ S) (f : ι → ℝ) (U : ℝ) (hU : 0 ≤ U) (hf : ∀ i ∈ S, f i ≤ U) :
    (∑ i ∈ S, f i) - f a ≤ (S.card : ℝ) * U := by
  classical
  rw [← Finset.add_sum_erase S f ha, add_sub_cancel_left]
  have h1 : ∑ i ∈ S.erase a, f i ≤ ∑ _ ∈ S.erase a, U :=
    Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  have hcard : ((S.erase a).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_erase_le
  simp only [Finset.sum_const, nsmul_eq_mul] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right hcard hU)

/-- Lemma `lem:msd_bound`: every unary and binary weight of `θ^{δ^(t)}` is bounded below
uniformly over all iterations `t : ℕ`. -/
theorem msd_weights_bddBelow {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) :
    ∃ B : ℝ,
      (∀ (t : ℕ) (i : V) (x : L),
        B ≤ (reparamWeights θ (msdIter θ δ₀ t)).unary i x) ∧
      (∀ (t : ℕ) (i j : V) (x y : L), G.Adj i j →
        B ≤ (reparamWeights θ (msdIter θ δ₀ t)).binary i j x y) := by
  classical
  by_cases hV : Nonempty V
  · have hU_bound : ∀ t : ℕ,
        mapUpperBound₂ (reparamWeights θ (msdIter θ δ₀ t)) ≤
          mapUpperBound₂ (reparamWeights θ δ₀) := fun t ↦ by
      simpa using mapUpperBound₂_msdIter_antitone θ δ₀ (Nat.zero_le t)
    let U₀ : ℝ := mapUpperBound₂ (reparamWeights θ δ₀)
    have hU₀_nonneg : 0 ≤ max U₀ 0 := le_max_right U₀ 0
    have hU_le : ∀ (t : ℕ) (r : MSDFeature G L),
        featureWeight (reparamWeights θ (msdIter θ δ₀ t)) r ≤ max U₀ 0 := fun t r ↦
      le_trans (featureWeight_le_mapUpperBound₂ _ r) (le_trans (hU_bound t) (le_max_left U₀ 0))
    let cL : ℝ := (Fintype.card L : ℝ)
    have hcL_ge1 : (1 : ℝ) ≤ cL := by dsimp only [cL]; exact_mod_cast (Fintype.card_pos (α := L))
    let W : ℝ :=
      (Fintype.card V : ℝ) * (Fintype.card L : ℝ) * (cL * max U₀ 0) +
        (Fintype.card (MSDEdgeFeature G L) : ℝ) * max U₀ 0
    have hW_nonneg : 0 ≤ W := by dsimp only [W, cL]; positivity
    refine ⟨msdInvariant θ 0 - 2 * W, ?_, ?_⟩
    · intro t i₀ x₀
      let δ := msdIter θ δ₀ t
      have hinv : msdInvariant θ δ = msdInvariant θ 0 := msdInvariant_eq θ δ
      have hunary_rest :
          (∑ p : V × L, cL * (reparamWeights θ δ).unary p.1 p.2) -
            cL * (reparamWeights θ δ).unary i₀ x₀ ≤
          (Fintype.card V : ℝ) * (Fintype.card L : ℝ) * (cL * max U₀ 0) := by
        have h1 := sum_erase_le_card_mul (Finset.univ : Finset (V × L)) (Finset.mem_univ (i₀, x₀))
          (fun p : V × L ↦ cL * (reparamWeights θ δ).unary p.1 p.2)
          (cL * max U₀ 0) (mul_nonneg (by linarith) hU₀_nonneg)
          (fun p _ ↦ mul_le_mul_of_nonneg_left (hU_le t (Sum.inl p)) (by linarith))
        simpa [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] using h1
      have hbinary_all :
          (∑ q : MSDEdgeFeature G L, featureWeight (reparamWeights θ δ) (Sum.inr q)) ≤
            (Fintype.card (MSDEdgeFeature G L) : ℝ) * max U₀ 0 := by
        have h1 : (∑ q : MSDEdgeFeature G L, featureWeight (reparamWeights θ δ) (Sum.inr q)) ≤
            ∑ _ : MSDEdgeFeature G L, max U₀ 0 := Finset.sum_le_sum fun q _ ↦ hU_le t (Sum.inr q)
        simpa [Finset.sum_const, Finset.card_univ] using h1
      have hinv_prod :
          (∑ p : V × L, cL * (reparamWeights θ δ).unary p.1 p.2) +
            (∑ q : MSDEdgeFeature G L, featureWeight (reparamWeights θ δ) (Sum.inr q)) =
            msdInvariant θ 0 := by rw [Fintype.sum_prod_type]; exact hinv
      have hcu : msdInvariant θ 0 - W ≤ cL * (reparamWeights θ δ).unary i₀ x₀ := by
        dsimp only [W, δ] at *; linarith
      rcases le_total ((reparamWeights θ δ).unary i₀ x₀) 0 with hu_neg | hu_pos
      · have hcu_le : cL * (reparamWeights θ δ).unary i₀ x₀ ≤
            1 * (reparamWeights θ δ).unary i₀ x₀ := mul_le_mul_of_nonpos_right hcL_ge1 hu_neg
        dsimp only [δ] at *; linarith
      · have hterm_le : (reparamWeights θ δ).unary i₀ x₀ ≤ max U₀ 0 := hU_le t (Sum.inl (i₀, x₀))
        have hV1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (Fintype.card_pos (α := V))
        have hVL : (1 : ℝ) ≤ (Fintype.card V : ℝ) * (Fintype.card L : ℝ) := by nlinarith
        have hdiff_le : (cL - 1) * (reparamWeights θ δ).unary i₀ x₀ ≤ W := by
          have h1 : (cL - 1) * (reparamWeights θ δ).unary i₀ x₀ ≤ (cL - 1) * max U₀ 0 :=
            mul_le_mul_of_nonneg_left hterm_le (by linarith)
          have h2 : 1 * ((cL - 1) * max U₀ 0) ≤
              ((Fintype.card V : ℝ) * (Fintype.card L : ℝ)) * (cL * max U₀ 0) :=
            mul_le_mul hVL (by linarith) (mul_nonneg (by linarith) hU₀_nonneg) (by linarith)
          have hE0 : (0 : ℝ) ≤ (Fintype.card (MSDEdgeFeature G L) : ℝ) * max U₀ 0 := by positivity
          dsimp only [W, cL] at *; linarith
        have hsplit : cL * (reparamWeights θ δ).unary i₀ x₀ =
            (reparamWeights θ δ).unary i₀ x₀ +
              (cL - 1) * (reparamWeights θ δ).unary i₀ x₀ := by ring
        dsimp only [δ] at *; linarith
    · intro t i₀ j₀ x₀ y₀ hij
      let δ := msdIter θ δ₀ t
      have hinv : msdInvariant θ δ = msdInvariant θ 0 := msdInvariant_eq θ δ
      unfold msdInvariant at hinv ⊢
      let q₀ : MSDEdgeFeature G L := ⟨s((i₀, x₀), (j₀, y₀)), mem_edgeSet_of_adj hij⟩
      have hunary_all :
          (∑ i : V, ∑ x : L, cL * (reparamWeights θ δ).unary i x) ≤
            (Fintype.card V : ℝ) * (Fintype.card L : ℝ) * (cL * max U₀ 0) := by
        have h1 : (∑ i : V, ∑ x : L, cL * (reparamWeights θ δ).unary i x) ≤
            ∑ _ : V, ∑ _ : L, cL * max U₀ 0 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hU_le t (Sum.inl (i, x))) (by linarith)
        simpa [Finset.sum_const, Finset.card_univ, mul_assoc] using h1
      have hbinary_rest :
          (∑ q : MSDEdgeFeature G L, featureWeight (reparamWeights θ δ) (Sum.inr q)) -
            (reparamWeights θ δ).binary i₀ j₀ x₀ y₀ ≤
          (Fintype.card (MSDEdgeFeature G L) : ℝ) * max U₀ 0 := by
        have h1 := sum_erase_le_card_mul (Finset.univ : Finset (MSDEdgeFeature G L))
          (Finset.mem_univ q₀)
          (fun q : MSDEdgeFeature G L ↦ featureWeight (reparamWeights θ δ) (Sum.inr q))
          (max U₀ 0) hU₀_nonneg (fun q _ ↦ hU_le t (Sum.inr q))
        have hq0_val : featureWeight (reparamWeights θ δ) (Sum.inr q₀) =
            (reparamWeights θ δ).binary i₀ j₀ x₀ y₀ := rfl
        simpa [Finset.card_univ, hq0_val] using h1
      dsimp only [W, cL, δ] at *; linarith
  · refine ⟨0, fun _ i ↦ False.elim (hV ⟨i⟩), fun _ i ↦ False.elim (hV ⟨i⟩)⟩

/-- Boundedness below of the lexicographic exponential energy along Max-Sum Diffusion
(Lemma `lem:msd_bound` combined with Definition `def:energy`). -/
theorem msd_energy_bddBelow {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) :
    IsEnergyBounded (msdMatrix G L) (msdOffset θ) (δ₀ ∘ (msdColEquiv G L).symm) := by
  rw [isEnergyBounded_def]
  obtain ⟨Bw, hunary, hbinary⟩ := msd_weights_bddBelow θ δ₀
  let A := msdMatrix G L; let b := msdOffset θ; let x₀ := δ₀ ∘ (msdColEquiv G L).symm
  let m := Fintype.card (MSDFeature G L); let n := Fintype.card (G.Dart × L)
  let k := 1 + maxSlope A / minNonzeroSlope A
  by_cases hp : Nonempty (Fin m × Fin n)
  · obtain ⟨⟨i₀, j₀⟩⟩ := hp
    have hk_nonneg : 0 ≤ k := by
      have hc : 0 < minNonzeroSlope A := minNonzeroSlope_pos A
      have hC : 0 ≤ maxSlope A := le_trans (abs_nonneg _) (abs_le_maxSlope A i₀ j₀)
      have hdiv : 0 ≤ maxSlope A / minNonzeroSlope A := div_nonneg hC (le_of_lt hc)
      dsimp [k]; linarith
    refine ⟨∑ i : Fin m, k ^ ((i : ℕ) + 1) * Bw, fun t ↦ ?_⟩
    rw [← msdIter_equiv_coordDescentIter]
    have hcoord_ge : ∀ i : Fin m, Bw ≤ (A *ᵥ (msdIter θ δ₀ t ∘ (msdColEquiv G L).symm) + b) i := by
      intro i; let r := (msdRowEquiv G L).symm i
      have hi : msdRowEquiv G L r = i := Equiv.apply_symm_apply _ i
      rw [← hi, msdMatrix_mulVec_add_offset]
      rcases r with ⟨v, x⟩ | ⟨q, hq⟩
      · exact hunary t v x
      · induction q using Sym2.ind with
        | _ a b => exact hbinary t a.1 b.1 a.2 b.2 (adj_of_mem_edgeSet hq)
    have hperm1 :
        (∑ i : Fin m, k ^ ((i : ℕ) + 1) * Bw) ≤
          lexExpEnergyPerm k (A *ᵥ (msdIter θ δ₀ t ∘ (msdColEquiv G L).symm) + b) 1 := by
      rw [lexExpEnergyPerm_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Equiv.Perm.one_apply]
      exact mul_le_mul_of_nonneg_left (hcoord_ge i) (pow_nonneg hk_nonneg _)
    exact le_trans hperm1 (lexExpEnergyPerm_le_lexExpEnergy k _ 1)
  · refine ⟨lexExpEnergy k (A *ᵥ x₀ + b), fun t ↦ ?_⟩
    have hx_eq : coordDescentIter A b x₀ t = x₀ := by
      ext j; exact False.elim (hp ⟨msdRowEquiv G L
        (Sum.inl (((msdColEquiv G L).symm j).1.fst, ((msdColEquiv G L).symm j).2)), j⟩)
    rw [hx_eq]

/-- First outer iteration count `T ≥ 1` at which Max-Sum Diffusion achieves `msdEta < ε`. -/
noncomputable def msdFirstStopStep {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) (ε : ℝ) : ℕ :=
  sInf {T : ℕ | 1 ≤ T ∧ msdEta θ (msdIter θ δ₀ (T - 1)) < ε}

/-- Section 3.1 Convergence Theorem (finite termination for `ε > 0`): when `G.Dart` and `L`
are nonempty, Algorithm `\ref{alg:msd}` terminates within `O(1/ε)` outer iterations. -/
theorem msd_terminates_O_inv_eps {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty G.Dart]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℝ) (T : ℕ), 1 ≤ T ∧
      (T : ℝ) ≤
        (lexExpEnergy
            (1 + maxSlope (msdMatrix G L) / minNonzeroSlope (msdMatrix G L))
            (msdMatrix G L *ᵥ (δ₀ ∘ (msdColEquiv G L).symm) + msdOffset θ) - B) /
          (minNonzeroSlope (msdMatrix G L) * ε) + 1 ∧
      (∀ t < T - 1, ε ≤ msdEta θ (msdIter θ δ₀ t)) ∧
      msdEta θ (msdIter θ δ₀ (T - 1)) < ε := by
  have : NeZero (Fintype.card (G.Dart × L)) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨B, hB⟩ := (isEnergyBounded_def _ _ _).mp (msd_energy_bddBelow θ δ₀)
  obtain ⟨T, hT1, hT_bound, hT_ge, hT_lt⟩ :=
    maxAffine_coordDescent_terminates_O_inv_eps (msdMatrix_signConsistent G L)
      (msdOffset θ) (δ₀ ∘ (msdColEquiv G L).symm) hB hε
  refine ⟨B, T, hT1, hT_bound, ?_, ?_⟩
  · intro t ht; rw [msdEta_eq_sweepEta, msdIter_equiv_coordDescentIter]; exact hT_ge t ht
  · rw [msdEta_eq_sweepEta, msdIter_equiv_coordDescentIter]; exact hT_lt

/-- Asymptotic `O(1/ε)` outer iteration complexity of Max-Sum Diffusion as `ε → 0⁺`. -/
theorem msd_isBigO {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty G.Dart]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) :
    (fun ε : ℝ ↦ (msdFirstStopStep θ δ₀ ε : ℝ)) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε⁻¹) := by
  have : NeZero (Fintype.card (G.Dart × L)) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨B, hB⟩ := (isEnergyBounded_def _ _ _).mp (msd_energy_bddBelow θ δ₀)
  let A := msdMatrix G L; let b := msdOffset θ; let x₀ := δ₀ ∘ (msdColEquiv G L).symm
  let E0 := lexExpEnergy (1 + maxSlope A / minNonzeroSlope A) (A *ᵥ x₀ + b)
  let M : ℝ := max 0 ((E0 - B) / minNonzeroSlope A) + 1
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]; linarith [le_max_left (0 : ℝ) ((E0 - B) / minNonzeroSlope A)]
  rw [Asymptotics.isBigO_iff]; refine ⟨M, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨T, hT1, hT_bound, _, hT_lt⟩ :=
    maxAffine_coordDescent_terminates_O_inv_eps (msdMatrix_signConsistent G L) b x₀ hB hε0
  have hT_msd_lt : msdEta θ (msdIter θ δ₀ (T - 1)) < ε := by
    rw [msdEta_eq_sweepEta, msdIter_equiv_coordDescentIter]; exact hT_lt
  have hfirst_real : (msdFirstStopStep θ δ₀ ε : ℝ) ≤ (T : ℝ) :=
    Nat.cast_le.mpr (Nat.sInf_le ⟨hT1, hT_msd_lt⟩)
  have hεinv_gt1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr (le_of_lt hε1)
  have hεinv_nonneg : 0 ≤ ε⁻¹ := inv_nonneg.mpr (le_of_lt hε0)
  have hdiv_eq : (E0 - B) / (minNonzeroSlope A * ε) = ((E0 - B) / minNonzeroSlope A) * ε⁻¹ := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hbound_M : (T : ℝ) ≤ M * ε⁻¹ := by
    have h1 : (T : ℝ) ≤ ((E0 - B) / minNonzeroSlope A) * ε⁻¹ + 1 := by
      rw [← hdiv_eq]; exact hT_bound
    have h2 : ((E0 - B) / minNonzeroSlope A) * ε⁻¹ ≤ max 0 ((E0 - B) / minNonzeroSlope A) * ε⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hεinv_nonneg
    dsimp [M]; nlinarith
  rw [Real.norm_natCast, Real.norm_of_nonneg hεinv_nonneg]
  exact le_trans hfirst_real hbound_M

/-- Section 3.1 Convergence Theorem (vanishing sweep residual for `ε = 0`):
`lim_{t → ∞} msdEta θ (msdIter θ δ₀ t) = 0`. -/
theorem msd_eta_tendsto_zero {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty G.Dart]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) :
    Tendsto (fun t : ℕ ↦ msdEta θ (msdIter θ δ₀ t)) atTop (𝓝 0) := by
  have : NeZero (Fintype.card (G.Dart × L)) := ⟨Fintype.card_ne_zero⟩
  have hlim := maxAffine_coordDescent_eta_tendsto_zero (msdMatrix_signConsistent G L)
    (msdOffset θ) (δ₀ ∘ (msdColEquiv G L).symm) (msd_energy_bddBelow θ δ₀)
  refine hlim.congr fun t ↦ ?_
  rw [msdEta_eq_sweepEta, msdIter_equiv_coordDescentIter]

/-- Section 3.1 Convergence Theorem (iterate convergence for `ε = 0`): when `G.Dart` and `L`
are nonempty, the message iterates `msdIter θ δ₀ t` converge as `t → ∞` to a limit `δStar`
satisfying `IsMSDFixedPoint θ δStar`, and all reparameterized weights converge accordingly. -/
theorem msd_converges_to_fixedPoint {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [Nonempty L] [DecidableEq L]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty G.Dart]
    (θ : MAPWeights G L) (δ₀ : G.Dart × L → ℝ) :
    ∃ δStar : G.Dart × L → ℝ,
      Tendsto (msdIter θ δ₀) atTop (𝓝 δStar) ∧
      (∀ (i : V) (x : L),
        Tendsto (fun t : ℕ ↦ (reparamWeights θ (msdIter θ δ₀ t)).unary i x)
          atTop (𝓝 ((reparamWeights θ δStar).unary i x))) ∧
      (∀ (i j : V) (x y : L),
        Tendsto (fun t : ℕ ↦ (reparamWeights θ (msdIter θ δ₀ t)).binary i j x y)
          atTop (𝓝 ((reparamWeights θ δStar).binary i j x y))) ∧
      IsMSDFixedPoint θ δStar := by
  have : NeZero (Fintype.card (G.Dart × L)) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨xStar, hx_conv, hAx_conv, hx_fp⟩ :=
    maxAffine_coordDescent_converges_to_fixedPoint (msdMatrix_signConsistent G L)
      (msdOffset θ) (δ₀ ∘ (msdColEquiv G L).symm) (msd_energy_bddBelow θ δ₀)
  let δStar : G.Dart × L → ℝ := xStar ∘ msdColEquiv G L
  have hxStar_eq : δStar ∘ (msdColEquiv G L).symm = xStar := by ext j; simp [δStar]
  have hδ_conv : Tendsto (msdIter θ δ₀) atTop (𝓝 δStar) := by
    rw [tendsto_pi_nhds]; intro p
    have hcoord := (tendsto_pi_nhds.mp hx_conv) (msdColEquiv G L p)
    refine hcoord.congr fun t ↦ ?_
    have h1 := congr_fun (msdIter_equiv_coordDescentIter θ δ₀ t) (msdColEquiv G L p)
    simpa using h1.symm
  refine ⟨δStar, hδ_conv, ?_, ?_, ?_⟩
  · intro i x
    have hrow := (tendsto_pi_nhds.mp hAx_conv) (msdRowEquiv G L (Sum.inl (i, x)))
    rw [← hxStar_eq, msdMatrix_mulVec_add_offset, featureWeight_inl] at hrow
    refine hrow.congr fun t ↦ ?_
    rw [← msdIter_equiv_coordDescentIter, msdMatrix_mulVec_add_offset, featureWeight_inl]
  · intro i j x y
    by_cases hij : G.Adj i j
    · let q : MSDEdgeFeature G L := ⟨s((i, x), (j, y)), mem_edgeSet_of_adj hij⟩
      have hrow := (tendsto_pi_nhds.mp hAx_conv) (msdRowEquiv G L (Sum.inr q))
      rw [← hxStar_eq, msdMatrix_mulVec_add_offset, featureWeight_inr_mk] at hrow
      refine hrow.congr fun t ↦ ?_
      rw [← msdIter_equiv_coordDescentIter, msdMatrix_mulVec_add_offset, featureWeight_inr_mk]
    · simp only [reparamWeights_binary_of_not_adj θ _ hij]; exact tendsto_const_nhds
  · rw [isMSDFixedPoint_iff_isCoordFixedPoint, hxStar_eq]; exact hx_fp

/-! ### Degenerate Edgeless Graph Case (`IsEmpty G.Dart`) -/

section EmptyGraph

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [Nonempty L]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- When `G` has no edges (`IsEmpty G.Dart`), every message vector is a fixed point of
Max-Sum Diffusion. -/
theorem isMSDFixedPoint_of_isEmpty (hG : IsEmpty G.Dart) (θ : MAPWeights G L)
    (δ : G.Dart × L → ℝ) : IsMSDFixedPoint θ δ :=
  fun d ↦ hG.elim d

/-- When `G` has no edges (`IsEmpty G.Dart`), the sweep residual `msdEta` is identically `0`. -/
theorem msdEta_of_isEmpty [DecidableEq L] (hG : IsEmpty G.Dart) (θ : MAPWeights G L)
    (δ : G.Dart × L → ℝ) : msdEta θ δ = 0 := by
  have : IsEmpty (G.Dart × L) := ⟨fun p ↦ hG.elim p.1⟩
  have hcard : Fintype.card (G.Dart × L) = 0 := Fintype.card_eq_zero
  rw [msdEta_def]; unfold msdEtaPrefix; split <;> [rfl; omega]

/-- When `G` has no edges (`IsEmpty G.Dart`), `msdIter θ δ₀ t = δ₀` for all `t`. -/
theorem msdIter_of_isEmpty [DecidableEq L] (hG : IsEmpty G.Dart) (θ : MAPWeights G L)
    (δ₀ : G.Dart × L → ℝ) (t : ℕ) : msdIter θ δ₀ t = δ₀ := by
  have : IsEmpty (G.Dart × L) := ⟨fun p ↦ hG.elim p.1⟩
  have hcard : Fintype.card (G.Dart × L) = 0 := Fintype.card_eq_zero
  induction t with
  | zero => rfl
  | succ t ih => rw [msdIter_succ, ih, msdSweep_def]; unfold msdSweepPrefix; split <;> [rfl; omega]

/-- Section 3.1 Convergence Theorem on edgeless graphs (`IsEmpty G.Dart`): Algorithm 2 halts at
`T = 1` for every `ε > 0`, and `msdIter θ δ₀` is constant at the fixed point `δ₀`. -/
theorem msd_converges_of_isEmpty [DecidableEq L] (hG : IsEmpty G.Dart) (θ : MAPWeights G L)
    (δ₀ : G.Dart × L → ℝ) :
    (∀ {ε : ℝ}, 0 < ε → msdEta θ (msdIter θ δ₀ 0) < ε) ∧
      Tendsto (msdIter θ δ₀) atTop (𝓝 δ₀) ∧
      IsMSDFixedPoint θ δ₀ := by
  refine ⟨fun hε ↦ by rw [msdEta_of_isEmpty hG]; exact hε, ?_,
    isMSDFixedPoint_of_isEmpty hG θ δ₀⟩
  rw [show msdIter θ δ₀ = fun _ ↦ δ₀ from funext (msdIter_of_isEmpty hG θ δ₀)]
  exact tendsto_const_nhds

end EmptyGraph

end

end Papers.arxiv_2403_07004
