module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandala von Westenholz, Martin Atzmueller,
   Tim Römer, "Simplicial complexes in network intrusion profiling", arXiv:2408.09788,
   https://arxiv.org/abs/2408.09788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.AlgebraicTopology.SimplicialComplex.Dimension

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Card

/-!
# Preliminaries on Simplicial Complexes and Vietoris–Rips Constructions

Formalizes Section 2 of `arXiv:2408.09788` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` simplicial-complex carriers (`AbstractSimplicialComplex`,
`AbstractSimplicialComplex.dimension`, `SimpleGraph.cliqueComplex`, `vietorisRipsComplex`).

## Main declarations

- `Papers.arxiv_2408_09788.IsKSimplex`, `Papers.arxiv_2408_09788.simplicialDim`,
  `Papers.arxiv_2408_09788.coe_simplicialDim_eq_dimension`: abstract $k$-simplices and finite
  complex dimension bridged to `AbstractSimplicialComplex.dimension`.
- `Papers.arxiv_2408_09788.thresholdGraph`,
  `Papers.arxiv_2408_09788.closedVietorisRips`,
  `Papers.arxiv_2408_09788.closedVietorisRipsComplex`: closed Vietoris–Rips complex
  (`d(u, v) ≤ r`) and its characterization as the Whitney clique complex of `thresholdGraph`.
- `Papers.arxiv_2408_09788.distEuclid`, `Papers.arxiv_2408_09788.distLInf`,
  `Papers.arxiv_2408_09788.distL1`, `Papers.arxiv_2408_09788.distExchangeSize`,
  `Papers.arxiv_2408_09788.distExchangeIndicator`: network metrics $d_1, \dots, d_5$ and the
  Gilbert / interaction-graph equivalence for $d_5$.
- `Papers.arxiv_2408_09788.exampleComplex`: the 5-vertex simplicial complex of
  `\label{Exa: simplicial complex}`, its dimension, its closed Vietoris–Rips realization at
  `r = 3`, and distance computations on its $\mathbb{R}^2$ embedding.

## Source correspondence

- `\label{Def: abstract simplicial complex, k-simplex}` (`main.tex`,
  L300–304): `AbstractSimplicialComplex`, `IsKSimplex`, `simplicialDim`,
  `coe_simplicialDim_eq_dimension`.
- `\label{Exa: simplicial complex}` (L306–384, L428–430, L440–443): `exampleComplex`,
  `simplicialDim_exampleComplex`, `exampleComplex_eq_closedVietorisRips`, `exampleComplex_dist_d1`,
  `exampleComplex_dist_d2`, `exampleComplex_dist_d3`, `exampleComplex_dist_d5`.
- `\label{Def: Vietoris-Rips}` (L397–437): `thresholdGraph`, `closedVietorisRips`,
  `closedVietorisRipsComplex`, `closedVietorisRips_eq_cliqueComplex`,
  `oneSkeleton_closedVietorisRips`, `vietorisRipsComplex_le_closedVietorisRipsComplex`,
  `distEuclid`, `distLInf`, `distL1`, `distExchangeSize`, `distExchangeIndicator`,
  `closedVietorisRips_distExchangeIndicator_eq_cliqueComplex`.

## Formalization Notes

- In `main.tex:442`, the Euclidean distance between the TikZ embedding coordinates
  $x_1 = (1, 0)$ and $x_2 = (2.5, 0.5)$ is stated as $\sqrt{10}/4$, whereas
  $\sqrt{1.5^2 + 0.5^2} = \sqrt{10}/2$; recorded here in `exampleComplex_dist_d1`.
-/

public section

namespace Papers.arxiv_2408_09788

section SimplicialBasics

variable {V : Type*}

/-- An abstract `k`-simplex in an abstract simplicial complex `Δ`: a face `σ ∈ Δ` of
cardinality `k + 1` (Section 2). -/
def IsKSimplex (Δ : AbstractSimplicialComplex V) (k : ℕ) (σ : Finset V) : Prop :=
  σ ∈ Δ ∧ σ.card = k + 1

/-- Definitional characterization of `IsKSimplex`. -/
theorem isKSimplex_def (Δ : AbstractSimplicialComplex V) (k : ℕ) (σ : Finset V) :
    IsKSimplex Δ k σ = (σ ∈ Δ ∧ σ.card = k + 1) := by rfl

/-- Membership characterization for `IsKSimplex`. -/
@[simp, grind =] theorem isKSimplex_iff {Δ : AbstractSimplicialComplex V} {k : ℕ}
    {σ : Finset V} : IsKSimplex Δ k σ ↔ σ ∈ Δ ∧ σ.card = k + 1 := by rfl

/-- Every face `σ ∈ Δ` is an `IsKSimplex Δ (σ.card - 1) σ`. -/
theorem isKSimplex_card_sub_one {Δ : AbstractSimplicialComplex V} {σ : Finset V}
    (hσ : σ ∈ Δ) : IsKSimplex Δ (σ.card - 1) σ := by
  have hne := (Δ.isRelLowerSet_faces hσ).1
  have hpos : 0 < σ.card := Finset.card_pos.mpr hne
  exact ⟨hσ, by omega⟩

/-- The combinatorial dimension of an abstract simplicial complex `Δ` as a natural number: the
supremum of `k` over all `k`-simplices of `Δ` (defaulting to `0` when `V` is empty). -/
noncomputable def simplicialDim (Δ : AbstractSimplicialComplex V) : ℕ :=
  sSup {k : ℕ | ∃ σ ∈ Δ, σ.card = k + 1}

/-- Definitional equation for `simplicialDim`. -/
theorem simplicialDim_def (Δ : AbstractSimplicialComplex V) :
    simplicialDim Δ = sSup {k : ℕ | ∃ σ ∈ Δ, σ.card = k + 1} := by rfl

private lemma bddAbove_dimSet_of_finite [Finite V] (Δ : AbstractSimplicialComplex V) :
    BddAbove {k : ℕ | ∃ σ ∈ Δ, σ.card = k + 1} := by
  classical
  let := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun k ⟨σ, _, hcard⟩ ↦ ?_⟩
  have hle : σ.card ≤ Fintype.card V := Finset.card_le_univ σ
  omega

/-- On a finite vertex type, every face `σ ∈ Δ` has `σ.card - 1 ≤ simplicialDim Δ`. -/
theorem card_sub_one_le_simplicialDim [Finite V] {Δ : AbstractSimplicialComplex V}
    {σ : Finset V} (hσ : σ ∈ Δ) : σ.card - 1 ≤ simplicialDim Δ := by
  have hne := (Δ.isRelLowerSet_faces hσ).1
  have hpos : 0 < σ.card := Finset.card_pos.mpr hne
  exact le_csSup (bddAbove_dimSet_of_finite Δ) ⟨σ, hσ, by omega⟩

/-- On a finite vertex type, `simplicialDim Δ ≤ d` iff every face has at most `d + 1` vertices. -/
theorem simplicialDim_le_iff [Finite V] {Δ : AbstractSimplicialComplex V} {d : ℕ} :
    simplicialDim Δ ≤ d ↔ ∀ σ ∈ Δ, σ.card ≤ d + 1 := by
  refine ⟨fun h σ hσ ↦ ?_, fun h ↦ ?_⟩
  · have hle := (card_sub_one_le_simplicialDim hσ).trans h
    have hpos : 0 < σ.card := Finset.card_pos.mpr (Δ.isRelLowerSet_faces hσ).1
    omega
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · have hempty : {k : ℕ | ∃ σ ∈ Δ, σ.card = k + 1} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro σ hσ
        obtain ⟨v, -⟩ := (Δ.isRelLowerSet_faces hσ).1
        exact False.elim (IsEmpty.false v)
      rw [simplicialDim_def, hempty, csSup_empty]
      exact Nat.zero_le d
    · refine csSup_le ⟨0, {v}, Δ.singleton_mem v, Finset.card_singleton v⟩ ?_
      rintro k ⟨σ, hσ, hcard⟩
      have := h σ hσ
      omega

/-- On a finite nonempty vertex type, `simplicialDim Δ` is attained by some simplex. -/
theorem exists_isKSimplex_simplicialDim [Finite V] [Nonempty V]
    (Δ : AbstractSimplicialComplex V) :
    ∃ σ, IsKSimplex Δ (simplicialDim Δ) σ := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hne : {k : ℕ | ∃ σ ∈ Δ, σ.card = k + 1}.Nonempty :=
    ⟨0, {v}, Δ.singleton_mem v, Finset.card_singleton v⟩
  exact Nat.sSup_mem hne (bddAbove_dimSet_of_finite Δ)

/-- Bridge between `simplicialDim` and `TauCeti`'s `AbstractSimplicialComplex.dimension` on a
finite nonempty vertex type. -/
theorem coe_simplicialDim_eq_dimension [Finite V] [Nonempty V]
    (Δ : AbstractSimplicialComplex V) :
    ((simplicialDim Δ : ℕ) : WithBot ℕ∞) = Δ.dimension := by
  apply le_antisymm
  · obtain ⟨σ, hσ, hcard⟩ := exists_isKSimplex_simplicialDim Δ
    have hle := AbstractSimplicialComplex.le_dimension hσ
    rwa [hcard, Nat.add_sub_cancel] at hle
  · rw [AbstractSimplicialComplex.dimension_le_iff]
    intro σ hσ
    exact_mod_cast card_sub_one_le_simplicialDim hσ

end SimplicialBasics

section VietorisRips

variable {V : Type*}

/-- The threshold simple graph associated with a symmetric-threshold condition `d u v ≤ r ∧
d v u ≤ r` for `u ≠ v`. -/
def thresholdGraph (d : V → V → ℝ) (r : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ d u v ≤ r ∧ d v u ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `thresholdGraph`. -/
@[simp, grind =] theorem thresholdGraph_adj {d : V → V → ℝ} {r : ℝ} {u v : V} :
    (thresholdGraph d r).Adj u v ↔ u ≠ v ∧ d u v ≤ r ∧ d v u ≤ r := by rfl

/-- Closed Vietoris–Rips complex (`\label{Def: Vietoris-Rips}`, `main.tex:397–402`) for a
general distance function `d : V → V → ℝ` and threshold `r` satisfying `∀ v, d v v ≤ r`. -/
def closedVietorisRips (d : V → V → ℝ) (r : ℝ) (hr : ∀ v, d v v ≤ r) :
    AbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, d u v ≤ r}
  isRelLowerSet_faces := fun {_} ⟨hσ, hd⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, fun u hu v hv ↦ hd u (hτσ hu) v (hτσ hv)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun a ha b hb ↦ by
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hr v⟩

/-- Definitional equation for `closedVietorisRips`. -/
theorem closedVietorisRips_def (d : V → V → ℝ) (r : ℝ) (hr : ∀ v, d v v ≤ r) :
    (closedVietorisRips d r hr).faces =
      {σ : Finset V | σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, d u v ≤ r} := by rfl

/-- Membership characterization for `closedVietorisRips`. -/
@[simp, grind =] theorem mem_closedVietorisRips_iff {d : V → V → ℝ} {r : ℝ}
    {hr : ∀ v, d v v ≤ r} {σ : Finset V} :
    σ ∈ closedVietorisRips d r hr ↔ σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, d u v ≤ r := by rfl

/-- Closed Vietoris–Rips complex of a pseudometric space `X` at radius `r ≥ 0`. -/
def closedVietorisRipsComplex (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    AbstractSimplicialComplex X :=
  closedVietorisRips dist r (fun x ↦ by simpa only [dist_self] using hr)

/-- Definitional equation for `closedVietorisRipsComplex`. -/
theorem closedVietorisRipsComplex_def (X : Type*) [PseudoMetricSpace X] (r : ℝ) (hr : 0 ≤ r) :
    closedVietorisRipsComplex X r hr =
      closedVietorisRips dist r (fun x ↦ by simpa only [dist_self] using hr) := by rfl

/-- Membership characterization for `closedVietorisRipsComplex`. -/
@[simp, grind =] theorem mem_closedVietorisRipsComplex_iff {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} {hr : 0 ≤ r} {σ : Finset X} :
    σ ∈ closedVietorisRipsComplex X r hr ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r := by
  rw [closedVietorisRipsComplex_def, mem_closedVietorisRips_iff]

/-- The open Vietoris–Rips complex from `PaperLib` is a subcomplex of
`closedVietorisRipsComplex`. -/
theorem vietorisRipsComplex_le_closedVietorisRipsComplex (X : Type*) [PseudoMetricSpace X]
    (r : ℝ) (hr : 0 < r) :
    AbstractSimplicialComplex.vietorisRipsComplex X r hr ≤
      closedVietorisRipsComplex X r hr.le := by
  intro σ hσ
  change σ ∈ AbstractSimplicialComplex.vietorisRipsComplex X r hr at hσ
  change σ ∈ closedVietorisRipsComplex X r hr.le
  rw [AbstractSimplicialComplex.mem_vietorisRipsComplex_iff] at hσ
  rw [mem_closedVietorisRipsComplex_iff]
  exact ⟨hσ.1, fun x hx y hy ↦ (hσ.2 x hx y hy).le⟩

/-- The closed Vietoris–Rips complex coincides with the Whitney clique complex of
`thresholdGraph d r` (`main.tex:404–405`). -/
theorem closedVietorisRips_eq_cliqueComplex (d : V → V → ℝ) (r : ℝ) (hr : ∀ v, d v v ≤ r) :
    closedVietorisRips d r hr = (thresholdGraph d r).cliqueComplex := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_closedVietorisRips_iff, SimpleGraph.mem_cliqueComplex_iff]
  refine and_congr_right fun _ ↦ ⟨fun hd u hu v hv huv ↦ ?_, fun hcl u hu v hv ↦ ?_⟩
  · exact ⟨huv, hd u hu v hv, hd v hv u hu⟩
  · by_cases huv : u = v
    · subst huv; exact hr u
    · exact (hcl hu hv huv).2.1

/-- The `1`-skeleton of `closedVietorisRips d r hr` is `thresholdGraph d r`. -/
@[simp] theorem oneSkeleton_closedVietorisRips (d : V → V → ℝ) (r : ℝ)
    (hr : ∀ v, d v v ≤ r) :
    (closedVietorisRips d r hr).oneSkeleton = thresholdGraph d r := by
  rw [closedVietorisRips_eq_cliqueComplex, SimpleGraph.oneSkeleton_cliqueComplex]

end VietorisRips

section NetworkMetrics

/-- Euclidean distance $d_1(x, y) = \|y - x\|_2$ on $\mathbb{R}^n$ (`main.tex:412`). -/
noncomputable def distEuclid {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dist x y

/-- Explicit formula for `distEuclid`. -/
theorem distEuclid_eq_sqrt {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    distEuclid x y = Real.sqrt (∑ i : Fin n, (x i - y i) ^ 2) := by
  rw [distEuclid, EuclideanSpace.dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.dist_eq, sq_abs]

/-- $L^\infty$ distance $d_2(x, y) = \|y - x\|_\infty$ on $\mathbb{R}^n$ (`main.tex:413`). -/
noncomputable def distLInf {n : ℕ} (x y : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) : ℝ :=
  dist x y

/-- Explicit formula for `distLInf` when `0 < n`. -/
theorem distLInf_eq_sup {n : ℕ} (hn : 0 < n) (x y : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    distLInf x y = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ |x i - y i|) := by
  rw [distLInf, dist_eq_norm, PiLp.norm_eq_ciSup]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnorm (i : Fin n) : ‖(x - y).ofLp i‖ = |x i - y i| := by
    rw [PiLp.sub_apply, Real.norm_eq_abs]
  simp_rw [hnorm]
  refine le_antisymm (ciSup_le fun i ↦ Finset.le_sup' (fun j ↦ |x j - y j|) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Finite.bddAbove_range (fun j ↦ |x j - y j|)) i)

/-- $L^1$ distance $d_3(x, y) = \|y - x\|_1$ on $\mathbb{R}^n$ (`main.tex:413`). -/
noncomputable def distL1 {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) : ℝ :=
  dist x y

/-- Explicit formula for `distL1`. -/
theorem distL1_eq_sum {n : ℕ} (x y : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    distL1 x y = ∑ i : Fin n, |x i - y i| := by
  rw [distL1, PiLp.dist_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.dist_eq]

/-- Data-exchange-size distance $d_4$ (`main.tex:414–419`): `1 / e` when a data exchange of size
`e > 0` occurs between `x` and `y` (`x ≠ y`), `0` on the diagonal, and `2` otherwise. -/
noncomputable def distExchangeSize {V : Type*} (exchSize : V → V → Option ℝ) (x y : V) : ℝ :=
  by
    classical
    exact if x = y then 0 else match exchSize x y with | some e => 1 / e | none => 2

/-- Diagonal value of `distExchangeSize`. -/
@[simp] theorem distExchangeSize_self {V : Type*} (exchSize : V → V → Option ℝ) (x : V) :
    distExchangeSize exchSize x x = 0 := by
  classical
  simp [distExchangeSize]

/-- Off-diagonal value of `distExchangeSize`. -/
theorem distExchangeSize_of_ne {V : Type*} (exchSize : V → V → Option ℝ) {x y : V}
    (hne : x ≠ y) :
    distExchangeSize exchSize x y = match exchSize x y with | some e => 1 / e | none => 2 := by
  classical
  rw [distExchangeSize, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  rfl

/-- Binary interaction distance $d_5$ (`main.tex:420–425`): `0` if `x = y` or there is a
possible data exchange `rel x y`, and `1` otherwise. -/
noncomputable def distExchangeIndicator {V : Type*} (rel : V → V → Prop) (x y : V) : ℝ :=
  by
    classical
    exact if x = y ∨ rel x y then 0 else 1

/-- Diagonal value of `distExchangeIndicator`. -/
@[simp] theorem distExchangeIndicator_self {V : Type*} (rel : V → V → Prop) (x : V) :
    distExchangeIndicator rel x x = 0 := by
  classical
  simp [distExchangeIndicator]

/-- Off-diagonal equivalence for `distExchangeIndicator rel x y ≤ r` when `0 ≤ r < 1`. -/
theorem distExchangeIndicator_le_iff {V : Type*} {rel : V → V → Prop}
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {x y : V} :
    distExchangeIndicator rel x y ≤ r ↔ x = y ∨ rel x y := by
  classical
  rw [distExchangeIndicator]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ hr0⟩
  · exact ⟨fun hle ↦ absurd hle (not_le.mpr hr1), fun h' ↦ absurd h' h⟩

/-- For a symmetric interaction relation `G : SimpleGraph V` and `0 ≤ r < 1`, the closed
Vietoris–Rips complex of `distExchangeIndicator G.Adj` at radius `r` coincides with the Gilbert
/ clique complex `G.cliqueComplex` (`main.tex:435–436`, `1165`). -/
theorem closedVietorisRips_distExchangeIndicator_eq_cliqueComplex {V : Type*}
    (G : SimpleGraph V) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    closedVietorisRips (distExchangeIndicator G.Adj) r
      (fun v ↦ by rw [distExchangeIndicator_self]; exact hr0) = G.cliqueComplex := by
  rw [closedVietorisRips_eq_cliqueComplex]
  congr 1
  ext u v
  simp only [thresholdGraph_adj, distExchangeIndicator_le_iff hr0 hr1]
  refine ⟨fun ⟨hne, h1, _⟩ ↦ h1.resolve_left hne, fun hadj ↦
    ⟨hadj.ne, Or.inr hadj, Or.inr hadj.symm⟩⟩

end NetworkMetrics

section ExampleComplex

/-- The 5-vertex simplicial complex of `\label{Exa: simplicial complex}` (`main.tex:306–384`),
whose maximal simplices are `{0, 1, 2}` (`{x₁, x₂, x₃}`) and `{1, 3, 4}` (`{x₂, x₄, x₅}`). -/
def exampleComplex : AbstractSimplicialComplex (Fin 5) where
  faces := {σ : Finset (Fin 5) | σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {1, 3, 4})}
  isRelLowerSet_faces := fun {_} ⟨hσ, hsub⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hsub.elim (fun h ↦ Or.inl (hτσ.trans h))
      (fun h ↦ Or.inr (hτσ.trans h))⟩⟩
  singleton_mem i := by
    refine ⟨Finset.singleton_nonempty i, ?_⟩
    fin_cases i <;> simp

/-- Membership characterization for `exampleComplex`. -/
@[simp, grind =] theorem mem_exampleComplex_iff {σ : Finset (Fin 5)} :
    σ ∈ exampleComplex ↔ σ.Nonempty ∧ (σ ⊆ {0, 1, 2} ∨ σ ⊆ {1, 3, 4}) := by rfl

/-- `exampleComplex` has dimension `2`. -/
theorem simplicialDim_exampleComplex : simplicialDim exampleComplex = 2 := by
  apply le_antisymm
  · rw [simplicialDim_le_iff]
    rintro σ ⟨_, hsub | hsub⟩
    · exact (Finset.card_le_card hsub).trans (by decide)
    · exact (Finset.card_le_card hsub).trans (by decide)
  · have hmem : ({0, 1, 2} : Finset (Fin 5)) ∈ exampleComplex :=
      ⟨by decide, Or.inl Finset.Subset.rfl⟩
    have hle := card_sub_one_le_simplicialDim hmem
    simpa using hle

private def exampleVRCoordsZ : Fin 5 → Fin 2 → ℤ
  | 0 => ![0, 0]
  | 1 => ![10, 5]
  | 2 => ![0, 10]
  | 3 => ![20, 0]
  | 4 => ![20, 10]

/-- Explicit $\mathbb{R}^2$ coordinates realizing `exampleComplex` as a closed Vietoris–Rips
complex for Euclidean distance $d_1$ at radius $r = 3$ (`main.tex:428–430`). -/
noncomputable def exampleVRPoints : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun k ↦ (exampleVRCoordsZ i k : ℝ) / 4)

private lemma exampleVRCoordsZ_dist_sq_le :
    ∀ i j : Fin 5,
      (exampleVRCoordsZ i 0 - exampleVRCoordsZ j 0) ^ 2 +
        (exampleVRCoordsZ i 1 - exampleVRCoordsZ j 1) ^ 2 ≤ 144 ↔
        (i ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
          (i ∈ ({1, 3, 4} : Finset (Fin 5)) ∧ j ∈ ({1, 3, 4} : Finset (Fin 5))) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private lemma exampleVRPoints_dist_sq_le_nine (i j : Fin 5) :
    ∑ k : Fin 2, (exampleVRPoints i k - exampleVRPoints j k) ^ 2 ≤ 9 ↔
      (i ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
        (i ∈ ({1, 3, 4} : Finset (Fin 5)) ∧ j ∈ ({1, 3, 4} : Finset (Fin 5))) := by
  rw [Fin.sum_univ_two]
  have hcast :
      16 * ((exampleVRPoints i 0 - exampleVRPoints j 0) ^ 2 +
          (exampleVRPoints i 1 - exampleVRPoints j 1) ^ 2) =
        (((exampleVRCoordsZ i 0 - exampleVRCoordsZ j 0) ^ 2 +
          (exampleVRCoordsZ i 1 - exampleVRCoordsZ j 1) ^ 2 : ℤ) : ℝ) := by
    simp only [exampleVRPoints, WithLp.equiv_symm_apply]
    push_cast
    ring
  rw [← exampleVRCoordsZ_dist_sq_le i j, ← Int.cast_le (R := ℝ), ← hcast]
  push_cast
  constructor <;> intro h <;> linarith

/-- `exampleComplex` equals the closed Vietoris–Rips complex of `exampleVRPoints` under Euclidean
distance $d_1$ with radius $r = 3$ (`main.tex:428–430`). -/
theorem exampleComplex_eq_closedVietorisRips :
    exampleComplex =
      closedVietorisRips (fun i j ↦ distEuclid (exampleVRPoints i) (exampleVRPoints j))
        3 (fun _ ↦ by simp [distEuclid]) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_exampleComplex_iff, mem_closedVietorisRips_iff]
  refine and_congr_right fun _ ↦ ?_
  have hdist (i j : Fin 5) :
      distEuclid (exampleVRPoints i) (exampleVRPoints j) ≤ 3 ↔
        (i ∈ ({0, 1, 2} : Finset (Fin 5)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 5))) ∨
          (i ∈ ({1, 3, 4} : Finset (Fin 5)) ∧ j ∈ ({1, 3, 4} : Finset (Fin 5))) := by
    rw [distEuclid_eq_sqrt, ← exampleVRPoints_dist_sq_le_nine i j]
    constructor
    · intro h
      have hnn : 0 ≤ Real.sqrt (∑ k : Fin 2, (exampleVRPoints i k - exampleVRPoints j k) ^ 2) :=
        Real.sqrt_nonneg _
      have hsq : Real.sqrt (∑ k : Fin 2, (exampleVRPoints i k - exampleVRPoints j k) ^ 2) ^ 2 ≤
          3 ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun k _ ↦ sq_nonneg _), show (3 : ℝ) ^ 2 = 9 by norm_num]
        at hsq
    · intro h
      calc Real.sqrt (∑ k : Fin 2, (exampleVRPoints i k - exampleVRPoints j k) ^ 2)
          ≤ Real.sqrt 9 := Real.sqrt_le_sqrt h
        _ = Real.sqrt (3 ^ 2) := by norm_num
        _ = 3 := Real.sqrt_sq (by norm_num)
  constructor
  · rintro (hsub | hsub) u hu v hv
    · exact (hdist u v).mpr (Or.inl ⟨hsub hu, hsub hv⟩)
    · exact (hdist u v).mpr (Or.inr ⟨hsub hu, hsub hv⟩)
  · intro hd
    by_cases h0 : (0 : Fin 5) ∈ σ ∨ (2 : Fin 5) ∈ σ
    · refine Or.inl fun x hx ↦ ?_
      rcases h0 with h | h
      · rcases (hdist x 0).mp (hd x hx 0 h) with ⟨hx', _⟩ | ⟨_, h0'⟩
        · exact hx'
        · exfalso; revert h0'; decide
      · rcases (hdist x 2).mp (hd x hx 2 h) with ⟨hx', _⟩ | ⟨_, h2'⟩
        · exact hx'
        · exfalso; revert h2'; decide
    · refine Or.inr fun x hx ↦ ?_
      have hx0 : x ≠ 0 := fun h ↦ h0 (Or.inl (h ▸ hx))
      have hx2 : x ≠ 2 := fun h ↦ h0 (Or.inr (h ▸ hx))
      have hsub134 : ∀ y : Fin 5, y ≠ 0 → y ≠ 2 → y ∈ ({1, 3, 4} : Finset (Fin 5)) := by decide
      exact hsub134 x hx0 hx2

/-- TikZ embedding coordinates for `x₁, x₂, x₃, x₄, x₅` from `\label{Exa: simplicial complex}`
(`main.tex:327–337`). -/
noncomputable def exampleTikzPoints : Fin 5 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![2.5, 0.5]
  | 2 => ![1.5, 1.5]
  | 3 => ![3.5, 1.5]
  | 4 => ![4.5, 1.5]

/-- Euclidean distance $d_1(x_1, x_2) = \sqrt{10}/2$ for the TikZ points of
`\label{Exa: simplicial complex}` (correcting $\sqrt{10}/4$ at `main.tex:442`). -/
theorem exampleComplex_dist_d1 :
    distEuclid ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (exampleTikzPoints 0))
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (exampleTikzPoints 1)) = Real.sqrt 10 / 2 := by
  rw [distEuclid_eq_sqrt, Fin.sum_univ_two]
  simp only [WithLp.equiv_symm_apply, exampleTikzPoints, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsum : (1 - (2.5 : ℝ)) ^ 2 + (0 - 0.5) ^ 2 = 10 / 4 := by norm_num
  rw [hsum, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- $L^\infty$ distance $d_2(x_1, x_2) = 3/2$ for `\label{Exa: simplicial complex}`
(`main.tex:442`). -/
theorem exampleComplex_dist_d2 :
    distLInf ((WithLp.equiv ⊤ (Fin 2 → ℝ)).symm (exampleTikzPoints 0))
      ((WithLp.equiv ⊤ (Fin 2 → ℝ)).symm (exampleTikzPoints 1)) = 3 / 2 := by
  rw [distLInf_eq_sup (by norm_num)]
  simp only [WithLp.equiv_symm_apply, exampleTikzPoints]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> norm_num
  · have h0 : (3 : ℝ) / 2 ≤ |![(1 : ℝ), 0] 0 - ![2.5, 0.5] 0| := by norm_num
    exact h0.trans (Finset.le_sup' (fun i ↦ |![(1 : ℝ), 0] i - ![2.5, 0.5] i|)
      (Finset.mem_univ (0 : Fin 2)))

/-- $L^1$ distance $d_3(x_1, x_2) = 2$ for `\label{Exa: simplicial complex}`
(`main.tex:442`). -/
theorem exampleComplex_dist_d3 :
    distL1 ((WithLp.equiv 1 (Fin 2 → ℝ)).symm (exampleTikzPoints 0))
      ((WithLp.equiv 1 (Fin 2 → ℝ)).symm (exampleTikzPoints 1)) = 2 := by
  rw [distL1_eq_sum, Fin.sum_univ_two]
  simp only [WithLp.equiv_symm_apply, exampleTikzPoints, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Data-exchange indicator distance $d_5(x_1, x_2) = 0$ (`main.tex:442`) when an interaction
exists between `x₁` and `x₂`. -/
theorem exampleComplex_dist_d5 {V : Type*} {rel : V → V → Prop} {x₁ x₂ : V}
    (h : rel x₁ x₂) : distExchangeIndicator rel x₁ x₂ = 0 := by
  classical
  simp [distExchangeIndicator, h]

end ExampleComplex

end Papers.arxiv_2408_09788
