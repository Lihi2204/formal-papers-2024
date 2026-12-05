module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamin Jung, "The connectivity and phase
   transition in inhomogeneous random graphs of finite types", arXiv:2411.02898,
   https://arxiv.org/abs/2411.02898. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Sigma

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Inhomogeneous Random Graph Models, Spectral Perron Theory, and Asymptotic Notations

This module defines the finite-type and multi-block inhomogeneous random graph models, establishes
the spectral Perron–Frobenius theory for the mean offspring matrix `Λ`, and provides the asymptotic
and component-size notations used throughout the formalization.

## Main declarations

* `GraphModelParams`, `GraphModelParams.Vertex`, `GraphModelParams.typeCard`,
  `GraphModelParams.totalVerts`, `GraphModelParams.typeSet`, `clampedProb`,
  `GraphModelParams.edgeProb`, `GraphModelParams.measure`, `GraphModelParams.collapsedGraph`,
  `GraphModelParams.IsConnectedCollapsed`.
* `GraphModelParams.lambdaMatrix`, `GraphModelParams.perronRoot`,
  `GraphModelParams.symmMatrix`, `GraphModelParams.perronRoot_symmMatrix_eq`,
  `GraphModelParams.exists_pos_perronVec`, `GraphModelParams.perronVec`,
  `GraphModelParams.uMin`, `GraphModelParams.uMax`, `GraphModelParams.weightedNormSq`,
  `GraphModelParams.weightedNorm`, `GraphModelParams.weightedOpNorm`,
  `GraphModelParams.perronRoot_eq_weightedOperatorNorm`, `GraphModelParams.bVec`,
  `GraphModelParams.bMin`.
* `MultiBlockParams`, `MultiBlockParams.Vertex`, `MultiBlockParams.edgeProb`,
  `MultiBlockParams.measure`, `MultiBlockParams.collapsedBlockGraph`,
  `MultiBlockParams.IsConnectedBlockGraph`, `MultiBlockParams.IsConnectedBlocks`.
* `Whp`, `TendstoInProb`, `AsympSimInProb`, `componentSize`, `largestComponentSize`,
  `secondLargestComponentSize`, `largestComponentSet`, `largestComponentCardType`.
* `sampleTwoTypeParams`, `sampleTwoBlockParams`.

## Source correspondence

Corresponds to `MultiGraph.tex`:
* `\label{def: graph model 1}` and `\label{main thm: assumption}`: `GraphModelParams`,
  `GraphModelParams.Vertex`, `GraphModelParams.edgeProb`, `GraphModelParams.measure`,
  `GraphModelParams.collapsedGraph`, `GraphModelParams.IsConnectedCollapsed`.
* Section 1 (`\Lambda`), Remark 1.8, and `\label{prop: u>0}`: `GraphModelParams.lambdaMatrix`,
  `GraphModelParams.perronRoot`, `GraphModelParams.symmMatrix`,
  `GraphModelParams.perronVec`, `GraphModelParams.weightedOpNorm`,
  `GraphModelParams.perronRoot_eq_weightedOperatorNorm`, `GraphModelParams.bVec`,
  `GraphModelParams.bMin`.
* `\label{def: graph model 2}` and `\label{main thm: assumption 2}`: `MultiBlockParams`,
  `MultiBlockParams.Vertex`, `MultiBlockParams.edgeProb`, `MultiBlockParams.measure`,
  `MultiBlockParams.collapsedBlockGraph`, `MultiBlockParams.IsConnectedBlockGraph`.
* Section 2.1: `Whp`, `TendstoInProb`, `AsympSimInProb`,
  `componentSize`, `largestComponentSize`, `secondLargestComponentSize`,
  `largestComponentCardType`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_02898

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped Matrix Topology RealInnerProductSpace ENNReal

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (c i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Finite-type inhomogeneous random graph model -/

section SingleBlockModel

/-- Parameters of a finite-type inhomogeneous random graph model: `m ≥ 1` vertex types, positive
type proportions `a : Fin m → ℝ`, and a symmetric entrywise nonnegative interaction matrix
`c : Matrix (Fin m) (Fin m) ℝ`. -/
structure GraphModelParams where
  /-- Number of vertex types. -/
  m : ℕ
  /-- Positivity of the number of vertex types. -/
  hm : 0 < m
  /-- Asymptotic vertex-type proportions. -/
  a : Fin m → ℝ
  /-- Strict positivity of every vertex-type proportion. -/
  ha : ∀ k, 0 < a k
  /-- Symmetric pairwise interaction matrix between vertex types. -/
  c : Matrix (Fin m) (Fin m) ℝ
  /-- Symmetry of the interaction matrix. -/
  hc_symm : c.IsSymm
  /-- Nonnegativity of all entries of the interaction matrix. -/
  hc_nonneg : ∀ k l, 0 ≤ c k l

namespace GraphModelParams

theorem nonempty_fin (P : GraphModelParams) : Nonempty (Fin P.m) := ⟨⟨0, P.hm⟩⟩
theorem univ_nonempty (P : GraphModelParams) : (Finset.univ : Finset (Fin P.m)).Nonempty :=
  ⟨⟨0, P.hm⟩, Finset.mem_univ _⟩

/-- Number of vertices of type `k` at scale `n`, namely `⌊P.a k * n⌋₊`. -/
noncomputable def typeCard (P : GraphModelParams) (n : ℕ) (k : Fin P.m) : ℕ := ⌊P.a k * n⌋₊
theorem typeCard_def (P : GraphModelParams) (n : ℕ) (k : Fin P.m) :
    P.typeCard n k = ⌊P.a k * n⌋₊ := rfl

/-- Total number of vertices at scale `n`. -/
noncomputable def totalVerts (P : GraphModelParams) (n : ℕ) : ℕ := ∑ k : Fin P.m, P.typeCard n k
theorem totalVerts_def (P : GraphModelParams) (n : ℕ) :
    P.totalVerts n = ∑ k : Fin P.m, P.typeCard n k := rfl

/-- Canonical labeled vertex type at scale `n`, partitioned by vertex type `k : Fin P.m` with
`⌊P.a k * n⌋₊` vertices of type `k`. -/
def Vertex (P : GraphModelParams) (n : ℕ) : Type := Σ k : Fin P.m, Fin ⌊P.a k * n⌋₊
/-- Equivalence between `P.Vertex n` and the sigma type `Σ k, Fin ⌊P.a k * n⌋₊`. -/
def vertexEquiv (P : GraphModelParams) (n : ℕ) :
    P.Vertex n ≃ Σ k : Fin P.m, Fin ⌊P.a k * n⌋₊ where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
/-- Constructs a vertex of type `k` and index `i` in `P.Vertex n`. -/
def mkVertex (P : GraphModelParams) (n : ℕ) (k : Fin P.m) (i : Fin ⌊P.a k * n⌋₊) :
    P.Vertex n := ⟨k, i⟩
/-- The vertex type `k : Fin P.m` of a vertex `v : P.Vertex n`. -/
def Vertex.type {P : GraphModelParams} {n : ℕ} (v : P.Vertex n) : Fin P.m :=
  (P.vertexEquiv n v).1
/-- The within-type index of a vertex `v : P.Vertex n`. -/
def Vertex.idx {P : GraphModelParams} {n : ℕ} (v : P.Vertex n) : Fin ⌊P.a v.type * n⌋₊ :=
  (P.vertexEquiv n v).2
@[simp, grind =]
theorem vertexType_mk (P : GraphModelParams) (n : ℕ) (k : Fin P.m) (i : Fin ⌊P.a k * n⌋₊) :
    (P.mkVertex n k i).type = k := rfl
/-- Lexicographic order embedding of `P.Vertex n` into `Σₗ k, Fin ⌊P.a k * n⌋₊`. -/
def vertexToLex (P : GraphModelParams) (n : ℕ) (v : P.Vertex n) :
    Σₗ k : Fin P.m, Fin ⌊P.a k * n⌋₊ := toLex (P.vertexEquiv n v)
theorem vertexToLex_injective (P : GraphModelParams) (n : ℕ) :
    Function.Injective (P.vertexToLex n) := fun _ _ h ↦
  (P.vertexEquiv n).injective (toLex.injective h)

noncomputable instance instDecidableEqVertex (P : GraphModelParams) (n : ℕ) :
    DecidableEq (P.Vertex n) :=
  inferInstanceAs (DecidableEq (Σ k : Fin P.m, Fin ⌊P.a k * n⌋₊))
noncomputable instance instFintypeVertex (P : GraphModelParams) (n : ℕ) : Fintype (P.Vertex n) :=
  inferInstanceAs (Fintype (Σ k : Fin P.m, Fin ⌊P.a k * n⌋₊))
noncomputable instance instLinearOrderVertex (P : GraphModelParams) (n : ℕ) :
    LinearOrder (P.Vertex n) where
  le u v := P.vertexToLex n u ≤ P.vertexToLex n v
  lt u v := P.vertexToLex n u < P.vertexToLex n v
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := P.vertexToLex_injective n (le_antisymm h1 h2)
  le_total _ _ := le_total _ _
  toDecidableEq := instDecidableEqVertex P n
  toDecidableLE u v := inferInstanceAs (Decidable (P.vertexToLex n u ≤ P.vertexToLex n v))
  toDecidableLT u v := inferInstanceAs (Decidable (P.vertexToLex n u < P.vertexToLex n v))

theorem vertex_le_iff (P : GraphModelParams) (n : ℕ) (u v : P.Vertex n) :
    u ≤ v ↔ P.vertexToLex n u ≤ P.vertexToLex n v := Iff.rfl
theorem vertex_lt_iff (P : GraphModelParams) (n : ℕ) (u v : P.Vertex n) :
    u < v ↔ P.vertexToLex n u < P.vertexToLex n v := Iff.rfl

@[simp]
theorem card_vertex (P : GraphModelParams) (n : ℕ) :
    Fintype.card (P.Vertex n) = P.totalVerts n := by
  change Fintype.card (Σ k : Fin P.m, Fin ⌊P.a k * n⌋₊) = ∑ k : Fin P.m, P.typeCard n k
  simp [typeCard_def]

/-- Finset of vertices of type `k` in `P.Vertex n`. -/
noncomputable def typeSet (P : GraphModelParams) (n : ℕ) (k : Fin P.m) : Finset (P.Vertex n) :=
  Finset.univ.filter fun v ↦ v.type = k
theorem typeSet_def (P : GraphModelParams) (n : ℕ) (k : Fin P.m) :
    P.typeSet n k = Finset.univ.filter fun v ↦ v.type = k := rfl
@[simp, grind =]
theorem mem_typeSet_iff (P : GraphModelParams) (n : ℕ) (k : Fin P.m) (v : P.Vertex n) :
    v ∈ P.typeSet n k ↔ v.type = k := by simp [typeSet_def]
@[simp]
theorem card_typeSet (P : GraphModelParams) (n : ℕ) (k : Fin P.m) :
    (P.typeSet n k).card = P.typeCard n k := by
  let e : {v : P.Vertex n // v.type = k} ≃ Fin ⌊P.a k * n⌋₊ :=
    { toFun := fun ⟨⟨j, i⟩, hj⟩ ↦ by cases hj; exact i
      invFun := fun i ↦ ⟨⟨k, i⟩, rfl⟩
      left_inv := by rintro ⟨⟨j, i⟩, rfl⟩; rfl
      right_inv := fun _ ↦ rfl }
  rw [typeSet_def, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin, typeCard_def]
theorem ncard_coe_typeSet (P : GraphModelParams) (n : ℕ) (k : Fin P.m) :
    ((P.typeSet n k : Set (P.Vertex n))).ncard = P.typeCard n k := by
  rw [Set.ncard_coe_finset, card_typeSet]
theorem disjoint_typeSet (P : GraphModelParams) (n : ℕ) {k l : Fin P.m} (hkl : k ≠ l) :
    Disjoint (P.typeSet n k) (P.typeSet n l) := by
  rw [Finset.disjoint_left]
  intro v hk hl
  exact hkl (((mem_typeSet_iff P n k v).mp hk).symm.trans ((mem_typeSet_iff P n l v).mp hl))
theorem biUnion_typeSet (P : GraphModelParams) (n : ℕ) :
    Finset.univ.biUnion (P.typeSet n) = (Finset.univ : Finset (P.Vertex n)) := by ext v; simp

/-- The rescaled type cardinality `(P.typeCard n k : ℝ) / n` converges to `P.a k` as `n → ∞`. -/
theorem tendsto_typeCard_div_nat (P : GraphModelParams) (k : Fin P.m) :
    Tendsto (fun n : ℕ ↦ (P.typeCard n k : ℝ) / n) atTop (𝓝 (P.a k)) := by
  have hlim_lo : Tendsto (fun n : ℕ ↦ P.a k - 1 / (n : ℝ)) atTop (𝓝 (P.a k)) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : P.a k * n - 1 < (P.typeCard n k : ℝ) := by
      linarith [Nat.lt_floor_add_one (P.a k * n), show (P.typeCard n k : ℝ) = ⌊P.a k * n⌋₊ from rfl]
    calc P.a k - 1 / (n : ℝ) = (P.a k * n - 1) / n := by field_simp
      _ ≤ (P.typeCard n k : ℝ) / n := div_le_div_of_nonneg_right hmul.le hnr.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : (P.typeCard n k : ℝ) ≤ P.a k * n := Nat.floor_le (mul_nonneg (P.ha k).le hnr.le)
    exact (div_le_div_of_nonneg_right hle hnr.le).trans_eq (by field_simp)

theorem tendsto_totalVerts_div_nat (P : GraphModelParams) :
    Tendsto (fun n : ℕ ↦ (P.totalVerts n : ℝ) / n) atTop (𝓝 (∑ k : Fin P.m, P.a k)) := by
  have hfun : (fun n : ℕ ↦ (P.totalVerts n : ℝ) / n) =
      fun n : ℕ ↦ ∑ k : Fin P.m, (P.typeCard n k : ℝ) / n := by
    ext n; simp [totalVerts_def, Finset.sum_div]
  rw [hfun]
  exact tendsto_finset_sum' Finset.univ _ _ fun k _ ↦ P.tendsto_typeCard_div_nat k

theorem eventually_typeCard_pos (P : GraphModelParams) (k : Fin P.m) :
    ∀ᶠ n in atTop, 0 < P.typeCard n k := by
  have h := (P.tendsto_typeCard_div_nat k).eventually (Ioi_mem_nhds (half_lt_self (P.ha k)))
  filter_upwards [h, eventually_gt_atTop 0] with n hn hpos
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hpos
  refine Nat.cast_pos (α := ℝ).mp ?_
  by_contra hle
  have h0 : (P.typeCard n k : ℝ) / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hnr.le
  linarith [P.ha k, Set.mem_Ioi.mp hn]

theorem eventually_nonempty_vertex (P : GraphModelParams) :
    ∀ᶠ n in atTop, Nonempty (P.Vertex n) := by
  obtain ⟨k⟩ := P.nonempty_fin
  filter_upwards [P.eventually_typeCard_pos k] with n hk
  exact ⟨⟨k, ⟨0, hk⟩⟩⟩

end GraphModelParams

/-- Clamping a real number to `[0, 1]` (`unitInterval`), mapping `r ↦ max 0 (min r 1)`. -/
def clampedProb (r : ℝ) : unitInterval :=
  ⟨max 0 (min r 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clampedProb_def (r : ℝ) : (clampedProb r : ℝ) = max 0 (min r 1) := rfl
@[simp] theorem clampedProb_coe_nonneg (r : ℝ) : 0 ≤ (clampedProb r : ℝ) := (clampedProb r).2.1
@[simp] theorem clampedProb_coe_le_one (r : ℝ) : (clampedProb r : ℝ) ≤ 1 := (clampedProb r).2.2

theorem clampedProb_eq_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc 0 1) : (clampedProb r : ℝ) = r := by
  rw [clampedProb_def, min_eq_left hr.2, max_eq_right hr.1]

theorem clampedProb_coe_le {r : ℝ} (hr : 0 ≤ r) : (clampedProb r : ℝ) ≤ r :=
  max_le hr (min_le_left r 1)

theorem clampedProb_coe_ge {r : ℝ} (hr : r ≤ 1) : r ≤ (clampedProb r : ℝ) :=
  le_max_of_le_right (le_min le_rfl hr)

@[simp] theorem clampedProb_zero : clampedProb 0 = 0 :=
  Subtype.ext (clampedProb_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩)

@[simp] theorem clampedProb_one : clampedProb 1 = 1 :=
  Subtype.ext (clampedProb_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩)

namespace GraphModelParams

/-- Edge probability assigned to an unordered vertex pair `e : Sym2 (P.Vertex n)` at base scale
`p : ℝ`, clamped to `[0, 1]`. -/
def edgeProb (P : GraphModelParams) (p : ℝ) (n : ℕ) (e : Sym2 (P.Vertex n)) : unitInterval :=
  Sym2.lift ⟨fun u v ↦ clampedProb (P.c u.type v.type * p),
    fun u v ↦ by simp only; rw [P.hc_symm.apply v.type u.type]⟩ e

theorem edgeProb_def (P : GraphModelParams) (p : ℝ) (n : ℕ) (e : Sym2 (P.Vertex n)) :
    P.edgeProb p n e = Sym2.lift ⟨fun u v ↦ clampedProb (P.c u.type v.type * p),
      fun u v ↦ by simp only; rw [P.hc_symm.apply v.type u.type]⟩ e := rfl

@[simp, grind =]
theorem edgeProb_mk (P : GraphModelParams) (p : ℝ) (n : ℕ) (u v : P.Vertex n) :
    P.edgeProb p n s(u, v) = clampedProb (P.c u.type v.type * p) := rfl

theorem edgeProb_coe_le (P : GraphModelParams) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) (u v : P.Vertex n) :
    (P.edgeProb p n s(u, v) : ℝ) ≤ P.c u.type v.type * p :=
  clampedProb_coe_le (mul_nonneg (P.hc_nonneg u.type v.type) hp)

theorem edgeProb_coe_eq_of_mem_Icc (P : GraphModelParams) {p : ℝ} {n : ℕ} {u v : P.Vertex n}
    (h : P.c u.type v.type * p ∈ Set.Icc 0 1) :
    (P.edgeProb p n s(u, v) : ℝ) = P.c u.type v.type * p :=
  clampedProb_eq_of_mem_Icc h

/-- Law of the finite-type inhomogeneous random graph `G(n, m, a, c, p(n))` as a probability
measure on `SimpleGraph (P.Vertex n)`. -/
noncomputable def measure (P : GraphModelParams) (p : ℕ → ℝ) (n : ℕ) :
    Measure (SimpleGraph (P.Vertex n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb (p n) n)

theorem measure_def (P : GraphModelParams) (p : ℕ → ℝ) (n : ℕ) :
    P.measure p n = SimpleGraph.inhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb (p n) n) := rfl

noncomputable instance instIsProbabilityMeasureMeasure (P : GraphModelParams) (p : ℕ → ℝ)
    (n : ℕ) : IsProbabilityMeasure (P.measure p n) :=
  SimpleGraph.instIsProbabilityMeasureInhomogeneousRandomMeasure (P.Vertex n) (P.edgeProb (p n) n)

theorem measure_edge_mem (P : GraphModelParams) (p : ℕ → ℝ) (n : ℕ) {u v : P.Vertex n}
    (huv : u ≠ v) :
    (P.measure p n).real {G : SimpleGraph (P.Vertex n) | s(u, v) ∈ G.edgeSet} =
      (P.edgeProb (p n) n s(u, v) : ℝ) :=
  SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem (P.edgeProb (p n) n)
    (Sym2.mk_isDiag_iff.not.mpr huv)

/-- The collapsed type graph on `Fin P.m` whose edges connect distinct types `k ≠ l` with
`0 < P.c k l`. -/
def collapsedGraph (P : GraphModelParams) : SimpleGraph (Fin P.m) where
  Adj k l := k ≠ l ∧ 0 < P.c k l
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, by rw [← P.hc_symm.apply]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem collapsedGraph_adj (P : GraphModelParams) (k l : Fin P.m) :
    P.collapsedGraph.Adj k l ↔ k ≠ l ∧ 0 < P.c k l := Iff.rfl

/-- Standing connectivity assumption on the collapsed type graph `P.collapsedGraph`. -/
def IsConnectedCollapsed (P : GraphModelParams) : Prop := P.collapsedGraph.Connected

theorem isConnectedCollapsed_def (P : GraphModelParams) :
    P.IsConnectedCollapsed ↔ P.collapsedGraph.Connected := Iff.rfl

end GraphModelParams

end SingleBlockModel

/-! ### 2. Mean matrix `Λ`, Perron–Frobenius eigenvector, and weighted operator norm -/

section PerronAndNorm

namespace GraphModelParams

/-- Mean offspring matrix `Λ` with `(k, l)` entry `P.a l * P.c k l`. -/
def lambdaMatrix (P : GraphModelParams) : Matrix (Fin P.m) (Fin P.m) ℝ :=
  Matrix.of fun k l ↦ P.a l * P.c k l

theorem lambdaMatrix_def (P : GraphModelParams) :
    P.lambdaMatrix = Matrix.of fun k l ↦ P.a l * P.c k l := rfl
@[simp, grind =] theorem lambdaMatrix_apply (P : GraphModelParams) (k l : Fin P.m) :
    P.lambdaMatrix k l = P.a l * P.c k l := rfl
theorem lambdaMatrix_nonneg (P : GraphModelParams) (k l : Fin P.m) : 0 ≤ P.lambdaMatrix k l :=
  mul_nonneg (P.ha l).le (P.hc_nonneg k l)

/-- Perron root `μ` of `P.lambdaMatrix`. -/
noncomputable def perronRoot (P : GraphModelParams) : ℝ := Matrix.perronRoot P.lambdaMatrix

theorem perronRoot_def (P : GraphModelParams) :
    P.perronRoot = Matrix.perronRoot P.lambdaMatrix := rfl
theorem perronRoot_nonneg (P : GraphModelParams) : 0 ≤ P.perronRoot :=
  Matrix.perronRoot_nonneg P.lambdaMatrix

/-- Symmetrized matrix `(k, l) ↦ √(a_k) * c_{kl} * √(a_l)` diagonally similar to `P.lambdaMatrix`.
-/
noncomputable def symmMatrix (P : GraphModelParams) : Matrix (Fin P.m) (Fin P.m) ℝ :=
  Matrix.of fun k l ↦ Real.sqrt (P.a k) * P.c k l * Real.sqrt (P.a l)

theorem symmMatrix_def (P : GraphModelParams) :
    P.symmMatrix = Matrix.of fun k l ↦ Real.sqrt (P.a k) * P.c k l * Real.sqrt (P.a l) := rfl
@[simp, grind =] theorem symmMatrix_apply (P : GraphModelParams) (k l : Fin P.m) :
    P.symmMatrix k l = Real.sqrt (P.a k) * P.c k l * Real.sqrt (P.a l) := rfl
theorem symmMatrix_nonneg (P : GraphModelParams) (k l : Fin P.m) : 0 ≤ P.symmMatrix k l :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (P.hc_nonneg k l)) (Real.sqrt_nonneg _)

theorem isSymm_symmMatrix (P : GraphModelParams) : P.symmMatrix.IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro k l
  simp only [symmMatrix_apply]; rw [P.hc_symm.apply k l]; ring

theorem isHermitian_symmMatrix (P : GraphModelParams) : P.symmMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr P.isSymm_symmMatrix

/-- Diagonal similarity matrix `D = diag(√(a_k))`. -/
noncomputable def sqrtDiag (P : GraphModelParams) : Matrix (Fin P.m) (Fin P.m) ℝ :=
  Matrix.diagonal fun k ↦ Real.sqrt (P.a k)

/-- Inverse of `P.sqrtDiag`, namely `diag(1 / √(a_k))`. -/
noncomputable def invSqrtDiag (P : GraphModelParams) : Matrix (Fin P.m) (Fin P.m) ℝ :=
  Matrix.diagonal fun k ↦ (Real.sqrt (P.a k))⁻¹

theorem sqrtDiag_def (P : GraphModelParams) :
    P.sqrtDiag = Matrix.diagonal fun k ↦ Real.sqrt (P.a k) := rfl
theorem invSqrtDiag_def (P : GraphModelParams) :
    P.invSqrtDiag = Matrix.diagonal fun k ↦ (Real.sqrt (P.a k))⁻¹ := rfl

@[simp] theorem sqrtDiag_mul_invSqrtDiag (P : GraphModelParams) :
    P.sqrtDiag * P.invSqrtDiag = 1 := by
  ext k l; simp only [sqrtDiag_def, invSqrtDiag_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
    Matrix.diagonal_apply]
  split_ifs with h <;> [exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (P.ha k)).ne'; rfl]

@[simp] theorem invSqrtDiag_mul_sqrtDiag (P : GraphModelParams) :
    P.invSqrtDiag * P.sqrtDiag = 1 := by
  ext k l; simp only [sqrtDiag_def, invSqrtDiag_def, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
    Matrix.diagonal_apply]
  split_ifs with h <;> [exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (P.ha k)).ne'; rfl]

/-- Similarity intertwining `D * Λ = S * D` for `D = diag(√(a_k))` and `S = P.symmMatrix`. -/
theorem sqrtDiag_mul_lambdaMatrix (P : GraphModelParams) :
    P.sqrtDiag * P.lambdaMatrix = P.symmMatrix * P.sqrtDiag := by
  ext k l
  simp only [sqrtDiag_def, lambdaMatrix_def, symmMatrix_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.of_apply]
  calc Real.sqrt (P.a k) * (P.a l * P.c k l)
      = Real.sqrt (P.a k) * ((Real.sqrt (P.a l) * Real.sqrt (P.a l)) * P.c k l) := by
        rw [Real.mul_self_sqrt (P.ha l).le]
    _ = Real.sqrt (P.a k) * P.c k l * Real.sqrt (P.a l) * Real.sqrt (P.a l) := by ring

theorem symmMatrix_eq_conj (P : GraphModelParams) :
    P.symmMatrix = P.sqrtDiag * P.lambdaMatrix * P.invSqrtDiag := by
  rw [P.sqrtDiag_mul_lambdaMatrix, Matrix.mul_assoc, P.sqrtDiag_mul_invSqrtDiag, Matrix.mul_one]

/-- Eigenvector correspondence between `P.lambdaMatrix` and `P.symmMatrix` under `P.sqrtDiag`. -/
theorem lambdaMatrix_mulVec_eq_iff_symmMatrix_mulVec_eq (P : GraphModelParams)
    (u : Fin P.m → ℝ) (r : ℝ) :
    P.lambdaMatrix *ᵥ u = r • u ↔ P.symmMatrix *ᵥ (P.sqrtDiag *ᵥ u) = r • (P.sqrtDiag *ᵥ u) := by
  constructor
  · intro hu
    rw [Matrix.mulVec_mulVec, ← P.sqrtDiag_mul_lambdaMatrix, ← Matrix.mulVec_mulVec, hu,
      Matrix.mulVec_smul]
  · intro hv
    have hmul := congrArg (P.invSqrtDiag *ᵥ ·) hv
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← P.sqrtDiag_mul_lambdaMatrix,
      ← Matrix.mul_assoc, P.invSqrtDiag_mul_sqrtDiag, Matrix.one_mul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, P.invSqrtDiag_mul_sqrtDiag, Matrix.one_mulVec] at hmul
    exact hmul

/-- Complexification of `P.symmMatrix` and `P.lambdaMatrix` share the same complex spectrum. -/
theorem spectrum_symmMatrix_complex_eq (P : GraphModelParams) :
    spectrum ℂ (P.symmMatrix.map Complex.ofReal) =
      spectrum ℂ (P.lambdaMatrix.map Complex.ofReal) := by
  have hmap_mul : ∀ A B : Matrix (Fin P.m) (Fin P.m) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext k l
    simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  let DC : Matrix (Fin P.m) (Fin P.m) ℂ := P.sqrtDiag.map Complex.ofReal
  let DinvC : Matrix (Fin P.m) (Fin P.m) ℂ := P.invSqrtDiag.map Complex.ofReal
  have hone : (1 : Matrix (Fin P.m) (Fin P.m) ℝ).map Complex.ofReal = 1 := by
    ext k l; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hCD : DC * DinvC = 1 := by rw [← hmap_mul, P.sqrtDiag_mul_invSqrtDiag, hone]
  have hDC : DinvC * DC = 1 := by rw [← hmap_mul, P.invSqrtDiag_mul_sqrtDiag, hone]
  have hconj : P.symmMatrix.map Complex.ofReal =
      DC * (P.lambdaMatrix.map Complex.ofReal) * DinvC := by
    rw [← hmap_mul, ← hmap_mul, ← P.symmMatrix_eq_conj]
  ext z
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨v, hv0, hSv⟩
    refine ⟨DinvC *ᵥ v, fun hw0 ↦ hv0 ?_, ?_⟩
    · rw [← Matrix.one_mulVec v, ← hCD, ← Matrix.mulVec_mulVec, hw0, Matrix.mulVec_zero]
    · have h1 := congrArg (DinvC *ᵥ ·) hSv
      rw [hconj, Matrix.mulVec_mulVec, ← Matrix.mul_assoc DinvC,
        ← Matrix.mul_assoc DinvC, hDC, Matrix.one_mul, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_smul] at h1
      exact h1
  · rintro ⟨w, hw0, hLw⟩
    refine ⟨DC *ᵥ w, fun hv0 ↦ hw0 ?_, ?_⟩
    · rw [← Matrix.one_mulVec w, ← hDC, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
    · rw [hconj, Matrix.mulVec_mulVec, Matrix.mul_assoc (DC * _), hDC, Matrix.mul_one,
        ← Matrix.mulVec_mulVec, hLw, Matrix.mulVec_smul]

/-- The symmetrized matrix `P.symmMatrix` has the same Perron root as `P.lambdaMatrix`. -/
theorem perronRoot_symmMatrix_eq (P : GraphModelParams) :
    Matrix.perronRoot P.symmMatrix = P.perronRoot := by
  rw [Matrix.perronRoot_def, perronRoot_def, Matrix.perronRoot_def,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, P.spectrum_symmMatrix_complex_eq]

private lemma symmMatrix_pow_pos_of_walk (P : GraphModelParams) :
    ∀ {k l : Fin P.m} (w : P.collapsedGraph.Walk k l),
      1 ≤ w.length → 0 < (P.symmMatrix ^ w.length) k l
  | k, _, .nil, hlen => by simp at hlen
  | k, l, .cons (v := u) hku w', _ => by
    have hstep : 0 < P.symmMatrix k u := mul_pos
      (mul_pos (Real.sqrt_pos.mpr (P.ha k)) ((P.collapsedGraph_adj k u).mp hku).2)
      (Real.sqrt_pos.mpr (P.ha u))
    rcases Nat.eq_zero_or_pos w'.length with h0 | hw'
    · cases w' with
      | nil => simpa using hstep
      | cons _ _ => simp at h0
    · rw [SimpleGraph.Walk.length_cons, pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun j _ ↦ mul_nonneg (P.symmMatrix_nonneg k j)
          (Matrix.pow_apply_nonneg P.symmMatrix_nonneg w'.length j l))
        ⟨u, Finset.mem_univ u, mul_pos hstep (symmMatrix_pow_pos_of_walk P w' hw')⟩

/-- Under `P.IsConnectedCollapsed` and the existence of at least one positive interaction entry,
`P.symmMatrix` is irreducible. -/
theorem isIrreducible_symmMatrix (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hpos : ∃ k l, 0 < P.c k l) : P.symmMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos P.symmMatrix_nonneg]
  intro k l
  by_cases hkl : k = l
  · subst hkl
    rcases eq_or_ne P.m 1 with hm1 | hmne
    · obtain ⟨i, j, hij⟩ := hpos
      refine ⟨1, Nat.one_pos, ?_⟩
      simpa [(Fin.ext (by omega) : i = k), (Fin.ext (by omega) : j = k)] using
        mul_pos (mul_pos (Real.sqrt_pos.mpr (P.ha k)) hij) (Real.sqrt_pos.mpr (P.ha k))
    · have hm2 : 2 ≤ P.m := by have := P.hm; omega
      obtain ⟨j, hjk⟩ : ∃ j : Fin P.m, k ≠ j := by
        by_cases hk0 : k.1 = 0
        · exact ⟨⟨1, hm2⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
        · exact ⟨⟨0, P.hm⟩, fun h ↦ hk0 (congrArg Fin.val h)⟩
      obtain ⟨w⟩ := hconn.preconnected k j
      have hw : 1 ≤ w.length := by
        cases w with
        | nil => exact absurd rfl hjk
        | cons _ _ => simp
      exact ⟨w.length + w.reverse.length, by omega,
        Matrix.pow_apply_add_pos_of_pos P.symmMatrix_nonneg
          (symmMatrix_pow_pos_of_walk P w hw)
          (symmMatrix_pow_pos_of_walk P w.reverse (by simpa using hw))⟩
  · obtain ⟨w⟩ := hconn.preconnected k l
    have hw : 1 ≤ w.length := by
      cases w with
      | nil => exact absurd rfl hkl
      | cons _ _ => simp
    exact ⟨w.length, hw, symmMatrix_pow_pos_of_walk P w hw⟩

theorem isIrreducible_symmMatrix_of_two_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hm : 2 ≤ P.m) : P.symmMatrix.IsIrreducible := by
  obtain ⟨w⟩ := hconn.preconnected ⟨0, P.hm⟩ ⟨1, hm⟩
  cases w with
  | @cons _ j _ h _ => exact P.isIrreducible_symmMatrix hconn ⟨⟨0, P.hm⟩, j, h.2⟩

theorem perronRoot_pos (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hpos : ∃ k l, 0 < P.c k l) : 0 < P.perronRoot := by
  have := P.nonempty_fin; rw [← P.perronRoot_symmMatrix_eq]
  exact Matrix.perronRoot_pos_of_isIrreducible (P.isIrreducible_symmMatrix hconn hpos)

theorem perronRoot_pos_of_two_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hm : 2 ≤ P.m) : 0 < P.perronRoot := by
  have := P.nonempty_fin; rw [← P.perronRoot_symmMatrix_eq]
  exact Matrix.perronRoot_pos_of_isIrreducible (P.isIrreducible_symmMatrix_of_two_le hconn hm)

/-- Every `GraphModelParams` admits a normalized nonnegative right eigenvector of `P.lambdaMatrix`
for `P.perronRoot` with maximum entry `1`. -/
theorem exists_nonneg_perronVec (P : GraphModelParams) :
    ∃ u : Fin P.m → ℝ, (∀ k, 0 ≤ u k) ∧
      Finset.univ.sup' P.univ_nonempty u = 1 ∧
      P.lambdaMatrix *ᵥ u = P.perronRoot • u := by
  have := P.nonempty_fin
  obtain ⟨r, hr, hspec, v, hv_nn, hv0, hLv⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg P.lambdaMatrix_nonneg
  have hr_eq : P.perronRoot = r := by
    rw [perronRoot_def, Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv0
  set vmax : ℝ := Finset.univ.sup' P.univ_nonempty v
  have hvmax_pos : 0 < vmax := lt_of_lt_of_le (lt_of_le_of_ne (hv_nn k₀) hk₀.symm)
    (Finset.le_sup' v (Finset.mem_univ k₀))
  refine ⟨vmax⁻¹ • v, fun k ↦ mul_nonneg (inv_pos.mpr hvmax_pos).le (hv_nn k), ?_, ?_⟩
  · refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · change vmax⁻¹ * v k ≤ 1; rw [inv_mul_le_one₀ hvmax_pos]
      exact Finset.le_sup' v (Finset.mem_univ k)
    · obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_sup' P.univ_nonempty v
      have hk1_eq : (vmax⁻¹ • v) k₁ = 1 := by
        change vmax⁻¹ * v k₁ = 1; rw [← hk₁, inv_mul_cancel₀ hvmax_pos.ne']
      exact hk1_eq ▸ Finset.le_sup' (vmax⁻¹ • v) (Finset.mem_univ k₁)
  · rw [Matrix.mulVec_smul, hLv, smul_comm, ← hr_eq]

private lemma walk_zero_contra (P : GraphModelParams) {u : Fin P.m → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (heig : P.lambdaMatrix *ᵥ u = P.perronRoot • u) :
    ∀ {a b : Fin P.m}, P.collapsedGraph.Walk a b → u a = 0 → 0 < u b → False
  | _, _, .nil, ha, hb => by linarith
  | a, _, .cons (v := m) ham p', ha, hb => by
    by_cases hm : u m = 0
    · exact walk_zero_contra P hu_nn heig p' hm hb
    · have hm_pos : 0 < u m := lt_of_le_of_ne (hu_nn m) (Ne.symm hm)
      have hrow := congrFun heig a
      simp only [Matrix.mulVec, dotProduct, lambdaMatrix_apply, Pi.smul_apply, smul_eq_mul,
        ha, mul_zero] at hrow
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (P.lambdaMatrix_nonneg a l) (hu_nn l)).mp hrow m (Finset.mem_univ m)
      exact (mul_pos (mul_pos (P.ha m) ((P.collapsedGraph_adj a m).mp ham).2) hm_pos).ne' hterm

/-- Under `P.IsConnectedCollapsed`, any nonzero nonnegative eigenvector of `P.lambdaMatrix` for
`P.perronRoot` is strictly positive in every coordinate. -/
theorem pos_of_nonneg_perronVec (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    {u : Fin P.m → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu0 : u ≠ 0)
    (heig : P.lambdaMatrix *ᵥ u = P.perronRoot • u) : ∀ k, 0 < u k := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu0
  have hk₀_pos : 0 < u k₀ := lt_of_le_of_ne (hu_nn k₀) hk₀.symm
  intro k; by_contra hle; obtain ⟨w⟩ := hconn.preconnected k k₀
  exact walk_zero_contra P hu_nn heig w (le_antisymm (not_lt.mp hle) (hu_nn k)) hk₀_pos

/-- Under `P.IsConnectedCollapsed`, there exists a strictly positive right eigenvector `u` of
`P.lambdaMatrix` for `P.perronRoot` with maximum entry `1`. -/
theorem exists_pos_perronVec (P : GraphModelParams) (hconn : P.IsConnectedCollapsed) :
    ∃ u : Fin P.m → ℝ, (∀ k, 0 < u k) ∧ (∀ k, u k ≤ 1) ∧
      Finset.univ.sup' P.univ_nonempty u = 1 ∧
      P.lambdaMatrix *ᵥ u = P.perronRoot • u := by
  obtain ⟨u, hu_nn, hsup, heig⟩ := P.exists_nonneg_perronVec
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have h1 : Finset.univ.sup' P.univ_nonempty (0 : Fin P.m → ℝ) = 0 := by simp
    rw [h0, h1] at hsup; norm_num at hsup
  exact ⟨u, P.pos_of_nonneg_perronVec hconn hu_nn hu0 heig,
    fun k ↦ hsup ▸ Finset.le_sup' u (Finset.mem_univ k), hsup, heig⟩

/-- Canonical right Perron eigenvector of `P.lambdaMatrix`, normalized to have maximum entry `1`. -/
noncomputable def perronVec (P : GraphModelParams) : Fin P.m → ℝ := P.exists_nonneg_perronVec.choose

theorem perronVec_def (P : GraphModelParams) : P.perronVec = P.exists_nonneg_perronVec.choose := rfl
theorem perronVec_nonneg (P : GraphModelParams) (k : Fin P.m) : 0 ≤ P.perronVec k :=
  P.exists_nonneg_perronVec.choose_spec.1 k
theorem sup'_perronVec_eq_one (P : GraphModelParams) :
    Finset.univ.sup' P.univ_nonempty P.perronVec = 1 := P.exists_nonneg_perronVec.choose_spec.2.1
theorem perronVec_le_one (P : GraphModelParams) (k : Fin P.m) : P.perronVec k ≤ 1 :=
  P.sup'_perronVec_eq_one ▸ Finset.le_sup' P.perronVec (Finset.mem_univ k)

theorem perronVec_ne_zero (P : GraphModelParams) : P.perronVec ≠ 0 := fun h0 ↦ by
  have hsup := P.sup'_perronVec_eq_one
  have h1 : Finset.univ.sup' P.univ_nonempty (0 : Fin P.m → ℝ) = 0 := by simp
  rw [h0, h1] at hsup; norm_num at hsup

theorem lambdaMatrix_mulVec_perronVec (P : GraphModelParams) :
    P.lambdaMatrix *ᵥ P.perronVec = P.perronRoot • P.perronVec :=
  P.exists_nonneg_perronVec.choose_spec.2.2

theorem perronVec_pos (P : GraphModelParams) (hconn : P.IsConnectedCollapsed) (k : Fin P.m) :
    0 < P.perronVec k :=
  P.pos_of_nonneg_perronVec hconn P.perronVec_nonneg P.perronVec_ne_zero
    P.lambdaMatrix_mulVec_perronVec k

/-- Minimum coordinate `u = min_k u_k` of `P.perronVec`. -/
noncomputable def uMin (P : GraphModelParams) : ℝ := Finset.univ.inf' P.univ_nonempty P.perronVec

/-- Maximum coordinate `U = max_k u_k` of `P.perronVec`. -/
noncomputable def uMax (P : GraphModelParams) : ℝ := Finset.univ.sup' P.univ_nonempty P.perronVec

theorem uMin_def (P : GraphModelParams) :
    P.uMin = Finset.univ.inf' P.univ_nonempty P.perronVec := rfl
theorem uMax_def (P : GraphModelParams) :
    P.uMax = Finset.univ.sup' P.univ_nonempty P.perronVec := rfl
theorem uMax_eq_one (P : GraphModelParams) : P.uMax = 1 := P.sup'_perronVec_eq_one
theorem uMax_pos (P : GraphModelParams) : 0 < P.uMax := by rw [P.uMax_eq_one]; exact zero_lt_one
theorem uMin_le_perronVec (P : GraphModelParams) (k : Fin P.m) : P.uMin ≤ P.perronVec k :=
  Finset.inf'_le P.perronVec (Finset.mem_univ k)
theorem perronVec_le_uMax (P : GraphModelParams) (k : Fin P.m) : P.perronVec k ≤ P.uMax :=
  Finset.le_sup' P.perronVec (Finset.mem_univ k)
theorem uMin_le_uMax (P : GraphModelParams) : P.uMin ≤ P.uMax := by
  obtain ⟨k⟩ := P.nonempty_fin; exact (P.uMin_le_perronVec k).trans (P.perronVec_le_uMax k)
theorem uMin_nonneg (P : GraphModelParams) : 0 ≤ P.uMin :=
  Finset.le_inf' _ _ fun k _ ↦ P.perronVec_nonneg k

theorem uMin_pos (P : GraphModelParams) (hconn : P.IsConnectedCollapsed) : 0 < P.uMin := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' P.univ_nonempty P.perronVec
  rw [uMin_def, hk]; exact P.perronVec_pos hconn k

/-- Weighted inner product `⟨x, y⟩_a = ∑ k, P.a k * x k * y k` on `ℝ^m`. -/
def weightedInner (P : GraphModelParams) (x y : Fin P.m → ℝ) : ℝ :=
  ∑ k : Fin P.m, P.a k * x k * y k

theorem weightedInner_def (P : GraphModelParams) (x y : Fin P.m → ℝ) :
    P.weightedInner x y = ∑ k : Fin P.m, P.a k * x k * y k := rfl

theorem weightedInner_lambdaMatrix_mulVec (P : GraphModelParams) (x y : Fin P.m → ℝ) :
    P.weightedInner (P.lambdaMatrix *ᵥ x) y = P.weightedInner x (P.lambdaMatrix *ᵥ y) := by
  simp only [weightedInner_def, Matrix.mulVec, dotProduct, lambdaMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [P.hc_symm.apply k l]; ring

/-- Weighted squared norm `‖x‖_a^2 = ∑ k, P.a k * (x k)^2`. -/
def weightedNormSq (P : GraphModelParams) (x : Fin P.m → ℝ) : ℝ :=
  ∑ k : Fin P.m, P.a k * (x k) ^ 2

theorem weightedNormSq_def (P : GraphModelParams) (x : Fin P.m → ℝ) :
    P.weightedNormSq x = ∑ k : Fin P.m, P.a k * (x k) ^ 2 := rfl
theorem weightedNormSq_nonneg (P : GraphModelParams) (x : Fin P.m → ℝ) : 0 ≤ P.weightedNormSq x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (P.ha k).le (sq_nonneg _)

/-- Weighted norm `‖x‖_a = √(∑ k, P.a k * (x k)^2)`. -/
noncomputable def weightedNorm (P : GraphModelParams) (x : Fin P.m → ℝ) : ℝ :=
  Real.sqrt (P.weightedNormSq x)

theorem weightedNorm_def (P : GraphModelParams) (x : Fin P.m → ℝ) :
    P.weightedNorm x = Real.sqrt (P.weightedNormSq x) := rfl
theorem weightedNorm_nonneg (P : GraphModelParams) (x : Fin P.m → ℝ) : 0 ≤ P.weightedNorm x :=
  Real.sqrt_nonneg _
theorem weightedNorm_sq (P : GraphModelParams) (x : Fin P.m → ℝ) :
    P.weightedNorm x ^ 2 = P.weightedNormSq x := Real.sq_sqrt (P.weightedNormSq_nonneg x)

theorem weightedNormSq_eq_zero_iff (P : GraphModelParams) (x : Fin P.m → ℝ) :
    P.weightedNormSq x = 0 ↔ x = 0 := by
  rw [weightedNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
    fun k _ ↦ mul_nonneg (P.ha k).le (sq_nonneg _)]
  exact ⟨fun h ↦ funext fun k ↦
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (h k (Finset.mem_univ k))).resolve_left (P.ha k).ne'),
    by rintro rfl k _; simp⟩

theorem weightedNorm_eq_zero_iff (P : GraphModelParams) (x : Fin P.m → ℝ) :
    P.weightedNorm x = 0 ↔ x = 0 := by
  rw [weightedNorm_def, Real.sqrt_eq_zero (P.weightedNormSq_nonneg x), P.weightedNormSq_eq_zero_iff]

theorem weightedNorm_pos_of_ne_zero (P : GraphModelParams) {x : Fin P.m → ℝ} (hx : x ≠ 0) :
    0 < P.weightedNorm x :=
  lt_of_le_of_ne (P.weightedNorm_nonneg x) (fun h ↦ hx ((P.weightedNorm_eq_zero_iff x).mp h.symm))

theorem weightedNorm_smul (P : GraphModelParams) (c : ℝ) (x : Fin P.m → ℝ) :
    P.weightedNorm (c • x) = |c| * P.weightedNorm x := by
  have hsq : P.weightedNormSq (c • x) = c ^ 2 * P.weightedNormSq x := by
    simp only [weightedNormSq_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [weightedNorm_def, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, weightedNorm_def]

theorem weightedNormSq_eq_dotProduct_sqrtDiag (P : GraphModelParams) (x : Fin P.m → ℝ) :
    P.weightedNormSq x = (P.sqrtDiag *ᵥ x) ⬝ᵥ (P.sqrtDiag *ᵥ x) := by
  simp only [weightedNormSq_def, dotProduct, sqrtDiag_def, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc P.a k * x k ^ 2 = (Real.sqrt (P.a k) * Real.sqrt (P.a k)) * (x k * x k) := by
        rw [Real.mul_self_sqrt (P.ha k).le, sq]
    _ = (Real.sqrt (P.a k) * x k) * (Real.sqrt (P.a k) * x k) := by ring

/-- Weighted operator norm `‖A‖_a = sup {‖A x‖_a : ‖x‖_a ≤ 1}` on `ℝ^m`. -/
noncomputable def weightedOpNorm (P : GraphModelParams) (A : Matrix (Fin P.m) (Fin P.m) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : Fin P.m → ℝ, P.weightedNorm x ≤ 1 ∧ r = P.weightedNorm (A *ᵥ x)}

theorem weightedOpNorm_def (P : GraphModelParams) (A : Matrix (Fin P.m) (Fin P.m) ℝ) :
    P.weightedOpNorm A =
      sSup {r : ℝ | ∃ x : Fin P.m → ℝ, P.weightedNorm x ≤ 1 ∧ r = P.weightedNorm (A *ᵥ x)} := rfl

theorem nonempty_weightedOpNorm_set (P : GraphModelParams) (A : Matrix (Fin P.m) (Fin P.m) ℝ) :
    {r : ℝ | ∃ x : Fin P.m → ℝ, P.weightedNorm x ≤ 1 ∧ r = P.weightedNorm (A *ᵥ x)}.Nonempty :=
  ⟨0, 0, by simp [weightedNorm, weightedNormSq], by simp [weightedNorm, weightedNormSq]⟩

theorem bddAbove_weightedOpNorm_set (P : GraphModelParams) (A : Matrix (Fin P.m) (Fin P.m) ℝ) :
    BddAbove {r : ℝ | ∃ x : Fin P.m → ℝ, P.weightedNorm x ≤ 1 ∧ r = P.weightedNorm (A *ᵥ x)} := by
  let aMin : ℝ := Finset.univ.inf' P.univ_nonempty P.a
  have haMin_pos : 0 < aMin := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' P.univ_nonempty P.a
    have hEq : aMin = P.a k := hk; rw [hEq]; exact P.ha k
  let M : Fin P.m → ℝ := fun k ↦ ∑ l : Fin P.m, |A k l| * Real.sqrt aMin⁻¹
  refine ⟨Real.sqrt (∑ k : Fin P.m, P.a k * M k ^ 2), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have hsq1 : P.weightedNormSq x ≤ 1 := by
    rw [← P.weightedNorm_sq x]; exact pow_le_one₀ (P.weightedNorm_nonneg x) hx
  have hxk : ∀ l : Fin P.m, |x l| ≤ Real.sqrt aMin⁻¹ := fun l ↦ by
    have hterm : aMin * x l ^ 2 ≤ 1 :=
      ((mul_le_mul_of_nonneg_right (Finset.inf'_le P.a (Finset.mem_univ l)) (sq_nonneg _)).trans
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (P.ha j).le (sq_nonneg _))
          (Finset.mem_univ l))).trans hsq1
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rwa [← le_inv_mul_iff₀ haMin_pos, mul_one] at hterm)
  have hAxk : ∀ k : Fin P.m, |(A *ᵥ x) k| ≤ M k := fun k ↦ by
    calc |(A *ᵥ x) k| = |∑ l : Fin P.m, A k l * x l| := rfl
      _ ≤ ∑ l : Fin P.m, |A k l * x l| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin P.m, |A k l| * |x l| := Finset.sum_congr rfl fun l _ ↦ abs_mul _ _
      _ ≤ M k := Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hxk l) (abs_nonneg _)
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (P.ha k).le)
  rw [← sq_abs ((A *ᵥ x) k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hAxk k) 2

/-- Spectral norm bound `‖Λ x‖_a ≤ μ ‖x‖_a` for every `x : Fin P.m → ℝ`. -/
theorem weightedNorm_lambdaMatrix_mulVec_le (P : GraphModelParams) (x : Fin P.m → ℝ) :
    P.weightedNorm (P.lambdaMatrix *ᵥ x) ≤ P.perronRoot * P.weightedNorm x := by
  let hS := P.isHermitian_symmMatrix; let b := hS.eigenvectorBasis
  let y : Fin P.m → ℝ := P.sqrtDiag *ᵥ x
  let u : EuclideanSpace ℝ (Fin P.m) := WithLp.toLp 2 y
  let c : Fin P.m → ℝ := fun i ↦ b.repr u i
  have hy_dot : y ⬝ᵥ y = ∑ i : Fin P.m, c i ^ 2 := by
    have hinner : ⟪u, u⟫ = y ⬝ᵥ y := by rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    have hparseval := b.sum_sq_norm_inner_right u
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [← hinner, real_inner_self_eq_norm_sq, ← hparseval]
  have hy_repr : y = ∑ i : Fin P.m, c i • (⇑(b i) : Fin P.m → ℝ) := by
    ext k; simpa [c] using congrArg (fun v : EuclideanSpace ℝ (Fin P.m) ↦ v k) (b.sum_repr u).symm
  have hSy : P.symmMatrix *ᵥ y =
      ∑ i : Fin P.m, (c i * hS.eigenvalues i) • (⇑(b i) : Fin P.m → ℝ) := by
    conv_lhs => rw [hy_repr]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, hS.mulVec_eigenvectorBasis i, smul_smul]
  have hSy_dot : (P.symmMatrix *ᵥ y) ⬝ᵥ (P.symmMatrix *ᵥ y) =
      ∑ i : Fin P.m, (c i * hS.eigenvalues i) ^ 2 := by
    let w : EuclideanSpace ℝ (Fin P.m) := WithLp.toLp 2 (P.symmMatrix *ᵥ y)
    have hw : w = ∑ i : Fin P.m, (c i * hS.eigenvalues i) • b i := by ext k; simp [w, hSy]
    have hinner : ⟪w, w⟫ = (P.symmMatrix *ᵥ y) ⬝ᵥ (P.symmMatrix *ᵥ y) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
    rw [← hinner]; conv_lhs => rw [hw]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [b.orthonormal.1 i]; ring
    · intro j _ hji; simp [b.orthonormal.2 hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hSy_le : (P.symmMatrix *ᵥ y) ⬝ᵥ (P.symmMatrix *ᵥ y) ≤ P.perronRoot ^ 2 * (y ⬝ᵥ y) := by
    rw [hSy_dot, hy_dot, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heig : hS.eigenvalues i ^ 2 ≤ P.perronRoot ^ 2 := by
      rw [← sq_abs (hS.eigenvalues i)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (P.perronRoot_symmMatrix_eq ▸ hS.abs_eigenvalues_le_perronRoot i) 2
    calc (c i * hS.eigenvalues i) ^ 2 = hS.eigenvalues i ^ 2 * c i ^ 2 := by ring
      _ ≤ P.perronRoot ^ 2 * c i ^ 2 := mul_le_mul_of_nonneg_right heig (sq_nonneg _)
  have hLHS : P.weightedNormSq (P.lambdaMatrix *ᵥ x) =
      (P.symmMatrix *ᵥ y) ⬝ᵥ (P.symmMatrix *ᵥ y) := by
    rw [P.weightedNormSq_eq_dotProduct_sqrtDiag]
    have hmul : P.sqrtDiag *ᵥ (P.lambdaMatrix *ᵥ x) = P.symmMatrix *ᵥ y := by
      rw [Matrix.mulVec_mulVec, P.sqrtDiag_mul_lambdaMatrix, ← Matrix.mulVec_mulVec]
    rw [hmul]
  have hsq : P.weightedNormSq (P.lambdaMatrix *ᵥ x) ≤ (P.perronRoot * P.weightedNorm x) ^ 2 := by
    rw [hLHS, mul_pow, P.weightedNorm_sq, P.weightedNormSq_eq_dotProduct_sqrtDiag x]; exact hSy_le
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (mul_nonneg P.perronRoot_nonneg (P.weightedNorm_nonneg x)))

/-- The `a`-weighted operator norm of `Λ` equals its Perron root `μ`. -/
theorem perronRoot_eq_weightedOperatorNorm (P : GraphModelParams) :
    P.perronRoot = P.weightedOpNorm P.lambdaMatrix := by
  refine le_antisymm ?_ ?_
  · let u := P.perronVec
    have hu_pos : 0 < P.weightedNorm u := P.weightedNorm_pos_of_ne_zero P.perronVec_ne_zero
    let x : Fin P.m → ℝ := (P.weightedNorm u)⁻¹ • u
    have hx_norm : P.weightedNorm x = 1 := by
      rw [P.weightedNorm_smul, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
    have hx_val : P.weightedNorm (P.lambdaMatrix *ᵥ x) = P.perronRoot := by
      rw [Matrix.mulVec_smul, P.lambdaMatrix_mulVec_perronVec, smul_comm]
      change P.weightedNorm (P.perronRoot • x) = P.perronRoot
      rw [P.weightedNorm_smul, abs_of_nonneg P.perronRoot_nonneg, hx_norm, mul_one]
    exact le_csSup (P.bddAbove_weightedOpNorm_set P.lambdaMatrix) ⟨x, hx_norm.le, hx_val.symm⟩
  · refine csSup_le (P.nonempty_weightedOpNorm_set P.lambdaMatrix) ?_
    rintro r ⟨x, hx, rfl⟩
    exact (P.weightedNorm_lambdaMatrix_mulVec_le x).trans
      ((mul_le_mul_of_nonneg_left hx P.perronRoot_nonneg).trans_eq (mul_one _))

/-- Expected degree scaling factor `b_k = ∑ l, a_l * c_{kl}` of a type-`k` vertex. -/
def bVec (P : GraphModelParams) (k : Fin P.m) : ℝ := ∑ l : Fin P.m, P.a l * P.c k l

theorem bVec_def (P : GraphModelParams) (k : Fin P.m) :
    P.bVec k = ∑ l : Fin P.m, P.a l * P.c k l := rfl
theorem bVec_nonneg (P : GraphModelParams) (k : Fin P.m) : 0 ≤ P.bVec k :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (P.ha l).le (P.hc_nonneg k l)

theorem bVec_pos_iff (P : GraphModelParams) (k : Fin P.m) :
    0 < P.bVec k ↔ ∃ l : Fin P.m, 0 < P.c k l := by
  constructor
  · intro hpos; by_contra hnone; push Not at hnone
    exact hpos.ne' (Finset.sum_eq_zero fun l _ ↦ by simp [le_antisymm (hnone l) (P.hc_nonneg k l)])
  · rintro ⟨l, hl⟩
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (P.ha j).le (P.hc_nonneg k j))
      ⟨l, Finset.mem_univ l, mul_pos (P.ha l) hl⟩

/-- Minimum expected degree coefficient `b = min_k b_k` governing the connectivity threshold. -/
noncomputable def bMin (P : GraphModelParams) : ℝ := Finset.univ.inf' P.univ_nonempty P.bVec

theorem bMin_def (P : GraphModelParams) : P.bMin = Finset.univ.inf' P.univ_nonempty P.bVec := rfl
theorem bMin_nonneg (P : GraphModelParams) : 0 ≤ P.bMin :=
  Finset.le_inf' _ _ fun k _ ↦ P.bVec_nonneg k
theorem bMin_le_bVec (P : GraphModelParams) (k : Fin P.m) : P.bMin ≤ P.bVec k :=
  Finset.inf'_le P.bVec (Finset.mem_univ k)

theorem bMin_pos_iff (P : GraphModelParams) :
    0 < P.bMin ↔ ∀ k : Fin P.m, ∃ l : Fin P.m, 0 < P.c k l := by
  rw [bMin_def, Finset.lt_inf'_iff]
  exact ⟨fun h k ↦ (P.bVec_pos_iff k).mp (h k (Finset.mem_univ k)),
    fun h k _ ↦ (P.bVec_pos_iff k).mpr (h k)⟩

theorem bMin_pos (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hpos : ∃ k l, 0 < P.c k l) : 0 < P.bMin := by
  rw [P.bMin_pos_iff]; intro k
  rcases eq_or_ne P.m 1 with hm1 | hmne
  · obtain ⟨i, j, hij⟩ := hpos; exact ⟨j, (Fin.ext (by omega) : i = k) ▸ hij⟩
  · have hm2 : 2 ≤ P.m := by have := P.hm; omega
    obtain ⟨j, hjk⟩ : ∃ j : Fin P.m, k ≠ j := by
      by_cases hk0 : k.1 = 0
      · exact ⟨⟨1, hm2⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, P.hm⟩, fun h ↦ hk0 (congrArg Fin.val h)⟩
    obtain ⟨w⟩ := hconn.preconnected k j
    cases w with
    | nil => exact absurd rfl hjk
    | @cons _ l _ h _ => exact ⟨l, ((P.collapsedGraph_adj k l).mp h).2⟩

theorem bMin_pos_of_two_le (P : GraphModelParams) (hconn : P.IsConnectedCollapsed)
    (hm : 2 ≤ P.m) : 0 < P.bMin := by
  obtain ⟨w⟩ := hconn.preconnected ⟨0, P.hm⟩ ⟨1, hm⟩
  cases w with | @cons _ j _ h _ => exact P.bMin_pos hconn ⟨⟨0, P.hm⟩, j, h.2⟩

theorem bMin_le_perronRoot (P : GraphModelParams) : P.bMin ≤ P.perronRoot := by
  have := P.nonempty_fin
  exact Matrix.le_perronRoot_of_le_rowSum P.lambdaMatrix_nonneg P.bMin_nonneg P.bMin_le_bVec

end GraphModelParams

end PerronAndNorm

/-! ### 3. Multi-block inhomogeneous random graph model -/

section MultiBlockModel

/-- Parameters of a multi-block inhomogeneous random graph model formed by `r ≥ 1` finite-type
blocks `blocks i` with cross-block interaction matrices `d i j` operating at a secondary edge scale
`p'(n)`. -/
structure MultiBlockParams where
  /-- Number of blocks. -/
  r : ℕ
  /-- Positivity of the number of blocks. -/
  hr : 0 < r
  /-- Individual block models. -/
  blocks : Fin r → GraphModelParams
  /-- Cross-block pairwise interaction weights. -/
  d : ∀ i j : Fin r, Matrix (Fin (blocks i).m) (Fin (blocks j).m) ℝ
  /-- Cross-block symmetry `d i j k l = d j i l k`. -/
  hd_symm : ∀ i j k l, d i j k l = d j i l k
  /-- Nonnegativity of cross-block weights. -/
  hd_nonneg : ∀ i j k l, 0 ≤ d i j k l

namespace MultiBlockParams

theorem nonempty_fin (Q : MultiBlockParams) : Nonempty (Fin Q.r) := ⟨⟨0, Q.hr⟩⟩
theorem univ_nonempty (Q : MultiBlockParams) : (Finset.univ : Finset (Fin Q.r)).Nonempty :=
  ⟨⟨0, Q.hr⟩, Finset.mem_univ _⟩

/-- Total number of vertices across all blocks of `Q` at scale `n`. -/
noncomputable def totalVerts (Q : MultiBlockParams) (n : ℕ) : ℕ :=
  ∑ i : Fin Q.r, (Q.blocks i).totalVerts n
theorem totalVerts_def (Q : MultiBlockParams) (n : ℕ) :
    Q.totalVerts n = ∑ i : Fin Q.r, (Q.blocks i).totalVerts n := rfl

/-- Labeled vertex type of the multi-block model at scale `n`. -/
def Vertex (Q : MultiBlockParams) (n : ℕ) : Type := Σ i : Fin Q.r, (Q.blocks i).Vertex n
/-- Equivalence between `Q.Vertex n` and `Σ i : Fin Q.r, (Q.blocks i).Vertex n`. -/
def vertexEquiv (Q : MultiBlockParams) (n : ℕ) :
    Q.Vertex n ≃ Σ i : Fin Q.r, (Q.blocks i).Vertex n where
  toFun := id; invFun := id; left_inv _ := rfl; right_inv _ := rfl
/-- Constructs a vertex in block `i` of `Q.Vertex n`. -/
def mkVertex (Q : MultiBlockParams) (n : ℕ) (i : Fin Q.r) (x : (Q.blocks i).Vertex n) :
    Q.Vertex n := ⟨i, x⟩
/-- The block index `i : Fin Q.r` of a multi-block vertex `v`. -/
def Vertex.block {Q : MultiBlockParams} {n : ℕ} (v : Q.Vertex n) : Fin Q.r :=
  (Q.vertexEquiv n v).1
/-- The within-block vertex corresponding to a multi-block vertex `v`. -/
def Vertex.sub {Q : MultiBlockParams} {n : ℕ} (v : Q.Vertex n) : (Q.blocks v.block).Vertex n :=
  (Q.vertexEquiv n v).2
@[simp, grind =]
theorem vertexBlock_mk (Q : MultiBlockParams) (n : ℕ) (i : Fin Q.r)
    (x : (Q.blocks i).Vertex n) : (Q.mkVertex n i x).block = i := rfl
@[simp, grind =]
theorem vertexSub_mk (Q : MultiBlockParams) (n : ℕ) (i : Fin Q.r)
    (x : (Q.blocks i).Vertex n) : (Q.mkVertex n i x).sub = x := rfl
noncomputable instance instDecidableEqVertex (Q : MultiBlockParams) (n : ℕ) :
    DecidableEq (Q.Vertex n) :=
  inferInstanceAs (DecidableEq (Σ i : Fin Q.r, (Q.blocks i).Vertex n))
noncomputable instance instFintypeVertex (Q : MultiBlockParams) (n : ℕ) :
    Fintype (Q.Vertex n) :=
  inferInstanceAs (Fintype (Σ i : Fin Q.r, (Q.blocks i).Vertex n))
@[simp]
theorem card_vertex (Q : MultiBlockParams) (n : ℕ) :
    Fintype.card (Q.Vertex n) = Q.totalVerts n := by
  change Fintype.card (Σ i : Fin Q.r, (Q.blocks i).Vertex n) =
    ∑ i : Fin Q.r, (Q.blocks i).totalVerts n
  simp

theorem tendsto_totalVerts_div_nat (Q : MultiBlockParams) :
    Tendsto (fun n : ℕ ↦ (Q.totalVerts n : ℝ) / n) atTop
      (𝓝 (∑ i : Fin Q.r, ∑ k : Fin (Q.blocks i).m, (Q.blocks i).a k)) := by
  have hfun : (fun n : ℕ ↦ (Q.totalVerts n : ℝ) / n) =
      fun n : ℕ ↦ ∑ i : Fin Q.r, ((Q.blocks i).totalVerts n : ℝ) / n := by
    ext n; simp [totalVerts_def, Finset.sum_div]
  rw [hfun]
  exact tendsto_finset_sum' Finset.univ _ _ fun i _ ↦ (Q.blocks i).tendsto_totalVerts_div_nat

theorem edgeProb_symm (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ) (u v : Q.Vertex n) :
    (if h : u.block = v.block then
        clampedProb ((Q.blocks u.block).c u.sub.type (h ▸ v.sub).type * p)
      else clampedProb (Q.d u.block v.block u.sub.type v.sub.type * p')) =
      (if h : v.block = u.block then
        clampedProb ((Q.blocks v.block).c v.sub.type (h ▸ u.sub).type * p)
      else clampedProb (Q.d v.block u.block v.sub.type u.sub.type * p')) := by
  obtain ⟨i, x, rfl⟩ : ∃ i x, u = Q.mkVertex n i x := ⟨u.1, u.2, rfl⟩
  obtain ⟨j, y, rfl⟩ : ∃ j y, v = Q.mkVertex n j y := ⟨v.1, v.2, rfl⟩
  simp only [vertexBlock_mk, vertexSub_mk]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte]
    rw [(Q.blocks i).hc_symm.apply y.type x.type]
  · simp only [hij, Ne.symm hij, ↓reduceDIte]
    rw [Q.hd_symm i j x.type y.type]

/-- Edge probability assigned to an unordered pair `e : Sym2 (Q.Vertex n)`: within block `i`, uses
the block interaction matrix at scale `p`; across distinct blocks `i ≠ j`, uses `Q.d i j` at
scale `p'`. -/
def edgeProb (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ) (e : Sym2 (Q.Vertex n)) : unitInterval :=
  Sym2.lift
    ⟨fun u v ↦
      if h : u.block = v.block then
        clampedProb ((Q.blocks u.block).c u.sub.type (h ▸ v.sub).type * p)
      else clampedProb (Q.d u.block v.block u.sub.type v.sub.type * p'),
      Q.edgeProb_symm p p' n⟩ e
theorem edgeProb_def (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ) (e : Sym2 (Q.Vertex n)) :
    Q.edgeProb p p' n e = Sym2.lift
      ⟨fun u v ↦
        if h : u.block = v.block then
          clampedProb ((Q.blocks u.block).c u.sub.type (h ▸ v.sub).type * p)
        else clampedProb (Q.d u.block v.block u.sub.type v.sub.type * p'),
        Q.edgeProb_symm p p' n⟩ e := rfl
@[simp, grind =]
theorem edgeProb_mk_same (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ) (i : Fin Q.r)
    (x y : (Q.blocks i).Vertex n) :
    Q.edgeProb p p' n s(Q.mkVertex n i x, Q.mkVertex n i y) =
      (Q.blocks i).edgeProb p n s(x, y) := by simp [edgeProb_def]
@[simp, grind =]
theorem edgeProb_mk_ne (Q : MultiBlockParams) (p p' : ℝ) (n : ℕ) {i j : Fin Q.r} (hij : i ≠ j)
    (x : (Q.blocks i).Vertex n) (y : (Q.blocks j).Vertex n) :
    Q.edgeProb p p' n s(Q.mkVertex n i x, Q.mkVertex n j y) =
      clampedProb (Q.d i j x.type y.type * p') := by simp [edgeProb_def, hij]

/-- Law of the multi-block inhomogeneous random graph as a probability measure on
`SimpleGraph (Q.Vertex n)`. -/
noncomputable def measure (Q : MultiBlockParams) (p p' : ℕ → ℝ) (n : ℕ) :
    Measure (SimpleGraph (Q.Vertex n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (Q.Vertex n) (Q.edgeProb (p n) (p' n) n)
theorem measure_def (Q : MultiBlockParams) (p p' : ℕ → ℝ) (n : ℕ) :
    Q.measure p p' n =
      SimpleGraph.inhomogeneousRandomMeasure (Q.Vertex n) (Q.edgeProb (p n) (p' n) n) := rfl
noncomputable instance instIsProbabilityMeasureMeasure (Q : MultiBlockParams) (p p' : ℕ → ℝ)
    (n : ℕ) : IsProbabilityMeasure (Q.measure p p' n) :=
  SimpleGraph.instIsProbabilityMeasureInhomogeneousRandomMeasure (Q.Vertex n)
    (Q.edgeProb (p n) (p' n) n)

/-- Collapsed block graph on `Fin Q.r`: blocks `i ≠ j` are adjacent iff there exist vertex types
`k, l` in blocks `i, j` with `0 < Q.d i j k l`. -/
def collapsedBlockGraph (Q : MultiBlockParams) : SimpleGraph (Fin Q.r) where
  Adj i j := i ≠ j ∧ ∃ k : Fin (Q.blocks i).m, ∃ l : Fin (Q.blocks j).m, 0 < Q.d i j k l
  symm := ⟨fun i j h ↦ ⟨Ne.symm h.1, let ⟨k, l, hkl⟩ := h.2; ⟨l, k, by rw [Q.hd_symm]; exact hkl⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem collapsedBlockGraph_adj (Q : MultiBlockParams) (i j : Fin Q.r) :
    Q.collapsedBlockGraph.Adj i j ↔
      i ≠ j ∧ ∃ k : Fin (Q.blocks i).m, ∃ l : Fin (Q.blocks j).m, 0 < Q.d i j k l := Iff.rfl

/-- Connectivity assumption on the collapsed block graph `Q.collapsedBlockGraph`. -/
def IsConnectedBlockGraph (Q : MultiBlockParams) : Prop := Q.collapsedBlockGraph.Connected
/-- Assumption that every block `Q.blocks i` has a connected collapsed type graph. -/
def IsConnectedBlocks (Q : MultiBlockParams) : Prop :=
  ∀ i : Fin Q.r, (Q.blocks i).IsConnectedCollapsed

end MultiBlockParams
end MultiBlockModel

/-! ### 4. Asymptotic probabilities and graph component size observables -/

section AsymptoticsAndComponents

/-- An event sequence `E n` holds with high probability (w.h.p.) under measures `μ n` if
`(μ n).real (E n) → 1` as `n → ∞`. -/
def Whp {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    (E : ∀ n, Set (V n)) : Prop := Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 1)
theorem whp_def {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    (E : ∀ n, Set (V n)) : Whp μ E ↔ Tendsto (fun n ↦ (μ n).real (E n)) atTop (𝓝 1) := Iff.rfl

theorem whp_iff_ennreal {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    [∀ n, IsProbabilityMeasure (μ n)] (E : ∀ n, Set (V n)) :
    Whp μ E ↔ Tendsto (fun n ↦ μ n (E n)) atTop (𝓝 1) := by
  rw [whp_def]; constructor
  · intro h
    have hof := (ENNReal.continuous_ofReal.tendsto 1).comp h
    simp only [ENNReal.ofReal_one] at hof
    exact hof.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top (μ n) (E n))
  · intro h; simpa [Measure.real, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h

theorem whp_iff_compl_tendsto_zero {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (μ : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (μ n)] (E : ∀ n, Set (V n))
    (hE : ∀ n, MeasurableSet (E n)) :
    Whp μ E ↔ Tendsto (fun n ↦ (μ n).real (E n)ᶜ) atTop (𝓝 0) := by
  have hcompl : ∀ n, (μ n).real (E n)ᶜ = 1 - (μ n).real (E n) := fun n ↦ by
    have hadd := measureReal_add_measureReal_compl (μ := μ n) (hE n)
    have huniv : (μ n).real Set.univ = 1 := by simp [Measure.real]
    linarith
  simp_rw [whp_def, hcompl]
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact ⟨fun h ↦ by simpa using h1.sub h, fun h ↦ by simpa using h1.sub h⟩

theorem Whp.mono {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] {μ : ∀ n, Measure (V n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E F : ∀ n, Set (V n)}
    (hsub : ∀ᶠ n in atTop, E n ⊆ F n) (hE : Whp μ E) : Whp μ F := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds ?_ ?_
  · filter_upwards [hsub] with n hn; exact measureReal_mono hn (measure_ne_top (μ n) (F n))
  · exact Eventually.of_forall fun n ↦ by
      simpa [Measure.real] using
        ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ n) (s := F n))

theorem Whp.and {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] {μ : ∀ n, Measure (V n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E F : ∀ n, Set (V n)}
    (hEm : ∀ n, MeasurableSet (E n)) (hFm : ∀ n, MeasurableSet (F n))
    (hE : Whp μ E) (hF : Whp μ F) : Whp μ (fun n ↦ E n ∩ F n) := by
  rw [whp_iff_compl_tendsto_zero μ _ fun n ↦ (hEm n).inter (hFm n)]
  have hE0 := (whp_iff_compl_tendsto_zero μ E hEm).mp hE
  have hF0 := (whp_iff_compl_tendsto_zero μ F hFm).mp hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hE0.add hF0) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards with n; rw [Set.compl_inter]; exact measureReal_union_le (E n)ᶜ (F n)ᶜ

theorem Whp.of_eventually {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] {μ : ∀ n, Measure (V n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E : ∀ n, Set (V n)}
    (hE : ∀ᶠ n in atTop, E n = Set.univ) : Whp μ E := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hE] with n hn; simp [hn, Measure.real]

theorem Whp.of_compl_le {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] {μ : ∀ n, Measure (V n)}
    [∀ n, IsProbabilityMeasure (μ n)] {E : ∀ n, Set (V n)} (hEm : ∀ n, MeasurableSet (E n))
    {f : ℕ → ℝ} (hle : ∀ᶠ n in atTop, (μ n).real (E n)ᶜ ≤ f n)
    (hf : Tendsto f atTop (𝓝 0)) : Whp μ E := by
  rw [whp_iff_compl_tendsto_zero μ E hEm]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle

/-- Convergence in probability of real random variables `X n` to a constant `c`. -/
def TendstoInProb {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    (X : ∀ n, V n → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0)

theorem tendstoInProb_def {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    (X : ∀ n, V n → ℝ) (c : ℝ) : TendstoInProb μ X c ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (μ n).real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0) := Iff.rfl

theorem tendstoInProb_iff_whp {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)]
    (μ : ∀ n, Measure (V n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, V n → ℝ) (hX : ∀ n, Measurable (X n)) (c : ℝ) :
    TendstoInProb μ X c ↔ ∀ ε : ℝ, 0 < ε → Whp μ (fun n ↦ {ω | |X n ω - c| < ε}) := by
  refine forall₂_congr fun ε _ ↦ ?_
  have hmeas : ∀ n, MeasurableSet {ω | |X n ω - c| < ε} := fun n ↦
    measurableSet_lt (continuous_abs.measurable.comp ((hX n).sub_const c)) measurable_const
  have hcompl : ∀ n, {ω | |X n ω - c| < ε}ᶜ = {ω | ε ≤ |X n ω - c|} := fun n ↦ by
    ext ω; simp [not_lt]
  rw [whp_iff_compl_tendsto_zero μ _ hmeas]; simp_rw [hcompl]

theorem tendstoInProb_const {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    (c : ℝ) : TendstoInProb μ (fun _ _ ↦ c) c := by
  intro ε hε
  have hfun : (fun n ↦ (μ n).real {ω : V n | ε ≤ |c - c|}) = fun _ ↦ 0 := by
    ext n; have hemp : ({ω : V n | ε ≤ |c - c|} : Set (V n)) = ∅ := by ext ω; simp [hε.not_ge]
    rw [hemp, measureReal_empty]
  rw [hfun]; exact tendsto_const_nhds

theorem tendstoInProb_add {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] {μ : ∀ n, Measure (V n)}
    [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, V n → ℝ} {a b : ℝ}
    (hX : TendstoInProb μ X a) (hY : TendstoInProb μ Y b) :
    TendstoInProb μ (fun n ω ↦ X n ω + Y n ω) (a + b) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
  have hsub : {ω : V n | ε ≤ |X n ω + Y n ω - (a + b)|} ⊆
      {ω : V n | ε / 2 ≤ |X n ω - a|} ∪ {ω : V n | ε / 2 ≤ |Y n ω - b|} := by
    intro ω hω; change ε ≤ |X n ω + Y n ω - (a + b)| at hω
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |X n ω + Y n ω - (a + b)| ≤ |X n ω - a| + |Y n ω - b| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_add_le (X n ω - a) (Y n ω - b)
    linarith
  exact (measureReal_mono hsub (measure_ne_top (μ n) _)).trans
    (measureReal_union_le {ω | ε / 2 ≤ |X n ω - a|} {ω | ε / 2 ≤ |Y n ω - b|})

theorem tendstoInProb_sub {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] {μ : ∀ n, Measure (V n)}
    [∀ n, IsFiniteMeasure (μ n)] {X Y : ∀ n, V n → ℝ} {a b : ℝ}
    (hX : TendstoInProb μ X a) (hY : TendstoInProb μ Y b) :
    TendstoInProb μ (fun n ω ↦ X n ω - Y n ω) (a - b) := by
  have hYneg : TendstoInProb μ (fun n ω ↦ -Y n ω) (-b) := fun ε hε ↦ by
    simpa [abs_sub_comm, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] using hY ε hε
  simpa [sub_eq_add_neg] using tendstoInProb_add hX hYneg

/-- Asymptotic equivalence in probability `X_n ~ a_n`: `X_n / a_n → 1` in probability. -/
def AsympSimInProb {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    (X : ∀ n, V n → ℝ) (a : ℕ → ℝ) : Prop :=
  TendstoInProb μ (fun n ω ↦ X n ω / a n) 1

theorem asympSimInProb_def {V : ℕ → Type*} [∀ n, MeasurableSpace (V n)] (μ : ∀ n, Measure (V n))
    (X : ∀ n, V n → ℝ) (a : ℕ → ℝ) :
    AsympSimInProb μ X a ↔ TendstoInProb μ (fun n ω ↦ X n ω / a n) 1 := Iff.rfl

/-- Number of vertices in the connected component of `G` containing `x`. -/
noncomputable def componentSize {V : Type*} (G : SimpleGraph V) (x : V) : ℕ :=
  (G.connectedComponentMk x).supp.ncard

theorem componentSize_def {V : Type*} (G : SimpleGraph V) (x : V) :
    componentSize G x = (G.connectedComponentMk x).supp.ncard := rfl
theorem componentSize_pos {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    0 < componentSize G x := by
  rw [componentSize_def, Set.ncard_pos (Set.toFinite _)]
  exact ⟨x, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
theorem componentSize_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    componentSize G x ≤ Fintype.card V := by
  rw [componentSize_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
theorem componentSize_eq_of_reachable {V : Type*} (G : SimpleGraph V) {x y : V}
    (h : G.Reachable x y) : componentSize G x = componentSize G y := by
  rw [componentSize_def, componentSize_def, SimpleGraph.ConnectedComponent.eq.mpr h]

/-- Size of a largest connected component in a finite graph `G` (returning `0` if `V` is empty). -/
noncomputable def largestComponentSize {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun x : V ↦ componentSize G x

theorem largestComponentSize_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    largestComponentSize G = Finset.univ.sup fun x : V ↦ componentSize G x := rfl
theorem componentSize_le_largestComponentSize {V : Type*} [Fintype V] (G : SimpleGraph V)
    (x : V) : componentSize G x ≤ largestComponentSize G :=
  Finset.le_sup (f := fun y : V ↦ componentSize G y) (Finset.mem_univ x)
theorem largestComponentSize_le_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) :
    largestComponentSize G ≤ m ↔ ∀ x : V, componentSize G x ≤ m := by
  rw [largestComponentSize_def, Finset.sup_le_iff]; simp
theorem exists_componentSize_eq_largestComponentSize {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : ∃ x : V, componentSize G x = largestComponentSize G := by
  rw [largestComponentSize_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun y : V ↦ componentSize G y
  exact ⟨x, hx.symm⟩
theorem largestComponentSize_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < largestComponentSize G := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact (componentSize_pos G x).trans_le (componentSize_le_largestComponentSize G x)
theorem largestComponentSize_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    largestComponentSize G ≤ Fintype.card V :=
  (largestComponentSize_le_iff G (Fintype.card V)).mpr (componentSize_le_card G)

theorem connected_iff_largestComponentSize_eq_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : G.Connected ↔ largestComponentSize G = Fintype.card V := by
  constructor
  · intro hconn; obtain ⟨x⟩ := ‹Nonempty V›
    have hsupp : (G.connectedComponentMk x).supp = Set.univ := by
      ext y; simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq, Set.mem_univ, iff_true]; exact hconn.preconnected y x
    refine le_antisymm (largestComponentSize_le_card G) ?_
    calc Fintype.card V = (Set.univ : Set V).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = componentSize G x := by rw [componentSize_def, hsupp]
      _ ≤ largestComponentSize G := componentSize_le_largestComponentSize G x
  · intro hcard; obtain ⟨x, hx⟩ := exists_componentSize_eq_largestComponentSize G
    have hsub : (G.connectedComponentMk x).supp = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, ← hcard, ← hx, componentSize_def])
        (Set.toFinite _)
    refine ⟨fun u v ↦ ?_⟩
    have hu : G.connectedComponentMk u = G.connectedComponentMk x := by
      rw [← SimpleGraph.ConnectedComponent.mem_supp_iff, hsub]; trivial
    have hv : G.connectedComponentMk v = G.connectedComponentMk x := by
      rw [← SimpleGraph.ConnectedComponent.mem_supp_iff, hsub]; trivial
    exact SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)

/-- Predicate asserting that `C` attains the maximum component cardinality in `G`. -/
def IsLargestComponent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) : Prop := C.supp.ncard = largestComponentSize G
theorem isLargestComponent_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) : IsLargestComponent G C ↔ C.supp.ncard = largestComponentSize G :=
  Iff.rfl
theorem exists_largestComponent {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ C : G.ConnectedComponent, IsLargestComponent G C :=
  let ⟨x, hx⟩ := exists_componentSize_eq_largestComponentSize G; ⟨G.connectedComponentMk x, hx⟩
/-- Canonical chosen connected component of `G` attaining `largestComponentSize G`. -/
noncomputable def largestComponent {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.ConnectedComponent := (exists_largestComponent G).choose
theorem largestComponent_spec {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    IsLargestComponent G (largestComponent G) := (exists_largestComponent G).choose_spec
/-- Vertex support of `largestComponent G` (or `∅` when `V` is empty). -/
noncomputable def largestComponentSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set V := by
  classical exact if h : Nonempty V then (@largestComponent V _ h G).supp else ∅
theorem largestComponentSet_eq_supp {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    largestComponentSet G = (largestComponent G).supp := by
  classical simp [largestComponentSet, dite_eq_left]

@[simp]
theorem ncard_largestComponentSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (largestComponentSet G).ncard = largestComponentSize G := by
  by_cases h : Nonempty V
  · rw [largestComponentSet_eq_supp]; exact largestComponent_spec G
  · have : IsEmpty V := not_nonempty_iff.mp h
    have h0 : largestComponentSize G = 0 := by
      rw [largestComponentSize_def]; simp [Finset.univ_eq_empty]
    rw [Set.eq_empty_of_isEmpty (largestComponentSet G), Set.ncard_empty, h0]

/-- Size of a second largest connected component of `G`: the supremum of `C₂.supp.ncard` over
components `C₂ ≠ C₁` where `C₁` is a largest component (and `0` if `G` has at most one component).
-/
noncomputable def secondLargestComponentSize {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ C₁ C₂ : G.ConnectedComponent,
    C₁ ≠ C₂ ∧ C₁.supp.ncard = largestComponentSize G ∧ m = C₂.supp.ncard}

theorem secondLargestComponentSize_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    secondLargestComponentSize G = sSup {m : ℕ | ∃ C₁ C₂ : G.ConnectedComponent,
      C₁ ≠ C₂ ∧ C₁.supp.ncard = largestComponentSize G ∧ m = C₂.supp.ncard} := rfl

private theorem bddAbove_secondLargestComponentSize_set {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    BddAbove {m : ℕ | ∃ C₁ C₂ : G.ConnectedComponent,
      C₁ ≠ C₂ ∧ C₁.supp.ncard = largestComponentSize G ∧ m = C₂.supp.ncard} := by
  refine ⟨Fintype.card V, ?_⟩; rintro m ⟨_, C₂, _, _, rfl⟩
  obtain ⟨x, hx⟩ := C₂.nonempty_supp
  rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ x).mp hx]; exact componentSize_le_card G x

theorem secondLargestComponentSize_le_largestComponentSize {V : Type*} [Fintype V]
    (G : SimpleGraph V) : secondLargestComponentSize G ≤ largestComponentSize G := by
  rw [secondLargestComponentSize_def]; refine csSup_le' ?_
  rintro m ⟨_, C₂, _, _, rfl⟩; obtain ⟨x, hx⟩ := C₂.nonempty_supp
  rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ x).mp hx]
  exact componentSize_le_largestComponentSize G x

theorem le_secondLargestComponentSize_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V}
    {C₁ C₂ : G.ConnectedComponent} (hne : C₁ ≠ C₂) (h1 : IsLargestComponent G C₁) :
    C₂.supp.ncard ≤ secondLargestComponentSize G :=
  le_csSup (bddAbove_secondLargestComponentSize_set G) ⟨C₁, C₂, hne, h1, rfl⟩

theorem eq_largestComponent_of_secondLargest_lt_ncard {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {C : G.ConnectedComponent}
    (h : secondLargestComponentSize G < C.supp.ncard) : C = largestComponent G := by
  by_contra hne
  have hle := le_secondLargestComponentSize_of_ne (Ne.symm hne) (largestComponent_spec G); omega

theorem existsUnique_largestComponent_of_second_lt {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (h : secondLargestComponentSize G < largestComponentSize G) :
    ∃! C : G.ConnectedComponent, IsLargestComponent G C :=
  ⟨largestComponent G, largestComponent_spec G,
    fun _ hC ↦ eq_largestComponent_of_secondLargest_lt_ncard (hC ▸ h)⟩

theorem eq_largestComponent_of_second_lt {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (h : secondLargestComponentSize G < largestComponentSize G)
    {C : G.ConnectedComponent} (hC : IsLargestComponent G C) : C = largestComponent G :=
  (existsUnique_largestComponent_of_second_lt h).unique hC (largestComponent_spec G)

theorem not_connected_iff_secondLargestComponentSize_pos {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : ¬ G.Connected ↔ 0 < secondLargestComponentSize G := by
  constructor
  · intro hnot
    have hpre : ¬ G.Preconnected := fun h ↦ hnot ⟨h⟩
    simp only [SimpleGraph.Preconnected, not_forall] at hpre
    obtain ⟨x, y, hxy⟩ := hpre
    have hne : G.connectedComponentMk x ≠ G.connectedComponentMk y :=
      fun heq ↦ hxy (SimpleGraph.ConnectedComponent.exact heq)
    obtain ⟨C, hC⟩ : ∃ C : G.ConnectedComponent, C ≠ largestComponent G := by
      by_cases hx : G.connectedComponentMk x = largestComponent G
      · exact ⟨G.connectedComponentMk y, fun hy ↦ hne (hx.trans hy.symm)⟩
      · exact ⟨G.connectedComponentMk x, hx⟩
    exact ((Set.ncard_pos (Set.toFinite _)).mpr C.nonempty_supp).trans_le
      (le_secondLargestComponentSize_of_ne (Ne.symm hC) (largestComponent_spec G))
  · intro hpos hconn
    have h0 : secondLargestComponentSize G = 0 := by
      rw [secondLargestComponentSize_def]
      have hemp : {m : ℕ | ∃ C₁ C₂ : G.ConnectedComponent,
          C₁ ≠ C₂ ∧ C₁.supp.ncard = largestComponentSize G ∧ m = C₂.supp.ncard} = ∅ := by
        ext m
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        rintro C₁ C₂ ⟨hne, -, -⟩
        obtain ⟨x, hx⟩ := C₁.nonempty_supp; obtain ⟨y, hy⟩ := C₂.nonempty_supp
        rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff C₁ x).mp hx,
          ← (SimpleGraph.ConnectedComponent.mem_supp_iff C₂ y).mp hy] at hne
        exact hne (SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected x y))
      rw [hemp]; simp
    omega

/-- Number of type-`k` vertices in the canonical largest component `largestComponentSet G`. -/
noncomputable def largestComponentCardType {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (k : Fin P.m) : ℕ :=
  (largestComponentSet G ∩ (P.typeSet n k : Set (P.Vertex n))).ncard

theorem largestComponentCardType_def {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (k : Fin P.m) :
    largestComponentCardType G k =
      (largestComponentSet G ∩ (P.typeSet n k : Set (P.Vertex n))).ncard := rfl

theorem largestComponentCardType_le_typeCard {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) (k : Fin P.m) :
    largestComponentCardType G k ≤ P.typeCard n k := by
  rw [largestComponentCardType_def, ← P.ncard_coe_typeSet n k]
  exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)

theorem sum_largestComponentCardType {P : GraphModelParams} {n : ℕ}
    (G : SimpleGraph (P.Vertex n)) :
    ∑ k : Fin P.m, largestComponentCardType G k = largestComponentSize G := by
  classical
  let L : Finset (P.Vertex n) := (Set.toFinite (largestComponentSet G)).toFinset
  have hL_coe : (L : Set (P.Vertex n)) = largestComponentSet G := by simp [L]
  have hterm : ∀ k : Fin P.m, largestComponentCardType G k = (L ∩ P.typeSet n k).card := fun k ↦ by
    rw [largestComponentCardType_def, ← hL_coe, ← Finset.coe_inter, Set.ncard_coe_finset]
  simp_rw [hterm]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.m))
      fun k ↦ L ∩ P.typeSet n k := fun k _ l _ hkl ↦
    (P.disjoint_typeSet n hkl).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj]
  have hunion : Finset.univ.biUnion (fun k ↦ L ∩ P.typeSet n k) = L := by
    rw [← Finset.inter_biUnion, P.biUnion_typeSet, Finset.inter_univ]
  rw [hunion, ← Set.ncard_coe_finset, hL_coe, ncard_largestComponentSet]

theorem largestComponentCardType_eq_ncard_of_unique {P : GraphModelParams} {n : ℕ}
    {G : SimpleGraph (P.Vertex n)}
    (huniq : secondLargestComponentSize G < largestComponentSize G)
    {C : G.ConnectedComponent} (hC : IsLargestComponent G C) (k : Fin P.m) :
    largestComponentCardType G k = (C.supp ∩ (P.typeSet n k : Set (P.Vertex n))).ncard := by
  have : Nonempty (P.Vertex n) := C.inductionOn fun v ↦ ⟨v⟩
  rw [largestComponentCardType_def, largestComponentSet_eq_supp,
    eq_largestComponent_of_second_lt huniq hC]

end AsymptoticsAndComponents

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Concrete asymmetric 2-type inhomogeneous random graph parameters with `a = (1, 2)` and
`c = [[0, 1], [1, 1]]`. -/
def sampleTwoTypeParams : GraphModelParams where
  m := 2
  hm := by decide
  a := ![1, 2]
  ha := fun k ↦ by fin_cases k <;> norm_num
  c := Matrix.of ![![0, 1], ![1, 1]]
  hc_symm := by rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp
  hc_nonneg := fun k l ↦ by fin_cases k <;> fin_cases l <;> norm_num

theorem isConnectedCollapsed_sampleTwoTypeParams :
    sampleTwoTypeParams.IsConnectedCollapsed := by
  have : Nonempty (Fin sampleTwoTypeParams.m) := sampleTwoTypeParams.nonempty_fin
  have h01 : sampleTwoTypeParams.collapsedGraph.Adj
      ⟨0, sampleTwoTypeParams.hm⟩ ⟨1, by decide⟩ := by simp [sampleTwoTypeParams]
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
  have hm : sampleTwoTypeParams.m = 2 := rfl; rw [hm] at hi hj
  interval_cases i <;> interval_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _

theorem perronRoot_pos_sampleTwoTypeParams : 0 < sampleTwoTypeParams.perronRoot :=
  sampleTwoTypeParams.perronRoot_pos_of_two_le isConnectedCollapsed_sampleTwoTypeParams (by decide)
theorem perronVec_pos_sampleTwoTypeParams (k : Fin sampleTwoTypeParams.m) :
    0 < sampleTwoTypeParams.perronVec k :=
  sampleTwoTypeParams.perronVec_pos isConnectedCollapsed_sampleTwoTypeParams k
theorem bMin_pos_sampleTwoTypeParams : 0 < sampleTwoTypeParams.bMin :=
  sampleTwoTypeParams.bMin_pos_of_two_le isConnectedCollapsed_sampleTwoTypeParams (by decide)

/-- Concrete 2-block multi-block inhomogeneous random graph parameters built from
`sampleTwoTypeParams` with cross-block coupling weight `1` between type-0 vertices. -/
def sampleTwoBlockParams : MultiBlockParams where
  r := 2
  hr := by decide
  blocks := fun _ ↦ sampleTwoTypeParams
  d := fun i j ↦ if i = j then 0 else Matrix.of fun k l ↦ if k.1 = 0 ∧ l.1 = 0 then 1 else 0
  hd_symm := fun i j k l ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, Matrix.of_apply, and_comm]
  hd_nonneg := fun i j k l ↦ by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, Matrix.of_apply]; split_ifs <;> norm_num

theorem isConnectedBlockGraph_sampleTwoBlockParams :
    sampleTwoBlockParams.IsConnectedBlockGraph := by
  have : Nonempty (Fin sampleTwoBlockParams.r) := sampleTwoBlockParams.nonempty_fin
  have h01 : sampleTwoBlockParams.collapsedBlockGraph.Adj
      ⟨0, sampleTwoBlockParams.hr⟩ ⟨1, by decide⟩ := by
    refine ⟨by simp [Fin.ext_iff], ⟨⟨0, sampleTwoTypeParams.hm⟩, ⟨0, sampleTwoTypeParams.hm⟩, ?_⟩⟩
    simp [sampleTwoBlockParams]
  refine ⟨fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
  have hr : sampleTwoBlockParams.r = 2 := rfl; rw [hr] at hi hj
  interval_cases i <;> interval_cases j
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _

theorem isConnectedBlocks_sampleTwoBlockParams :
    sampleTwoBlockParams.IsConnectedBlocks := fun _ ↦ isConnectedCollapsed_sampleTwoTypeParams
theorem nonempty_vertex_sampleTwoTypeParams : Nonempty (sampleTwoTypeParams.Vertex 1) :=
  ⟨⟨⟨0, sampleTwoTypeParams.hm⟩, ⟨0, by simp [sampleTwoTypeParams]⟩⟩⟩
theorem nonempty_vertex_sampleTwoBlockParams : Nonempty (sampleTwoBlockParams.Vertex 1) :=
  ⟨⟨⟨0, sampleTwoBlockParams.hr⟩, ⟨⟨0, sampleTwoTypeParams.hm⟩,
    ⟨0, by simp [sampleTwoBlockParams, sampleTwoTypeParams]⟩⟩⟩⟩

end Witnesses

end Papers.arxiv_2411_02898
