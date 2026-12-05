module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Eslava, Sergio I. López, Marco L.
   Ortiz, "A degree-biased cutting process for random recursive trees", arXiv:2408.05168,
   https://arxiv.org/abs/2408.05168. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LabeledTree.ChildDegree
public import PaperLib.Combinatorics.LabeledTree.IncreasingTree
public import PaperLib.Probability.RandomWalk.BarrierWalk.Basic
public import PaperLib.Probability.RandomWalk.BarrierWalk.Renewal
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Sym2
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.SimpleGraph.Measurable

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Core Definitions for the Degree-Biased Cutting Process on Random Recursive Trees

Combinatorial and probabilistic objects for Laura Eslava, Sergio I. López, and Marco L. Ortiz,
*A degree-biased cutting process for random recursive trees*, `arXiv:2408.05168v2`
(`arXiv:2408.05168`):

1. Increasing trees `RecursiveTree n` ($I_n$) on `VertexSet n` ($[n]$), uniform random recursive
   tree measure `rrtMeasure n` ($T_n$), and canonical order-preserving relabeling `relabelToIcc`
   ($\Phi$).
2. Single degree-biased cuts via uniform edge choice, edge-to-non-root bijection with lower-endpoint
   fiber `SimpleGraph.childDeg`, removed sector $t^{(v_1)}$, remaining subtree $t^{\mathrm{root}}$
   (or instant erasure when $v_1 = 1$), and the one-cut space `OneCutSpace n`.
3. Sequential degree-biased cutting Markov chain `cuttingTreeSeq n` ($(G_t)_{t \ge 0}$) on
   `CutProcessSpace n`, relabeling commutation, and deletion time `deletionCuts n` ($K_n$).
4. Harmonic jump law `harmonicJumpMass` / `harmonicJumpMeasure` ($\zeta$), telescopic and cumulative
   sums, i.i.d. walk on `HarmonicWalkSpace` (`harmonicPartialSum` via
   `ProbabilityTheory.stepPartialSum`, `harmonicExceedTime` via
   `ProbabilityTheory.walkExceedTime`), and barrier jump count `harmonicBarrierJumps` ($J_n$).

## Main declarations

- Increasing trees and RRTs: `VertexSet`, `card_vertexSet`, `RecursiveTree`, `rootVertex`,
  `rrtMeasure`, `orderIsoIccOfCardEq`, `relabelToIccOfCardEq`, `relabelToIcc`.
- Single cut: `treeEdgeFinset`, `cutLowerVertex`, `cutUpperVertex`, `edgeFinsetEquivNonRoot`,
  `card_filter_cutLowerVertex_eq_childDeg`, `treeEdgeEquivFin`, `cutSubtreeSet`,
  `cutSubtreeFinset`, `cutSubtreeSize`, `cutSubtree`, `cutSubtreeRelabeled`, `cutRootFinset`,
  `cutRoot`, `cutRootRelabeled`, `OneCutSpace`, `oneCutMeasure`, `integral_oneCutMeasure`.
- Cutting process: `CutTreeState`, `StepChoice`, `CutProcessSpace`, `cutProcessMeasure`,
  `cuttingTreeSeq`, `deletionCuts`.
- Harmonic barrier walk: `harmonicJumpMass`, `sum_inv_mul_succ_Icc`, `sum_harmonicJumpMass_Icc`,
  `hasSum_harmonicJumpMass`, `harmonicJumpPMF`, `harmonicJumpMeasure`, `HarmonicWalkSpace`,
  `harmonicWalkMeasure`, `harmonicWalkStep`, `harmonicPartialSum`, `harmonicExceedTime`,
  `harmonicBarrierWalk`, `harmonicBarrierJumps`.

## Source correspondence

- `\label{dfn: cut}` in `Arxive2.tex`: `cutSubtree`,
  `cutSubtreeRelabeled`, `cutRootFinset`, `cutRoot`, `cutRootRelabeled`, `OneCutSpace`,
  `oneCutMeasure`.
- `\label{dfn: process}` in `Arxive2.tex`: `CutTreeState`,
  `CutTreeState.cutStep`, `cuttingTreeSeq`, `deletionCuts`.
- `\label{dfn: z}` in `Arxive2.tex`: `harmonicJumpMass`,
  `harmonicJumpPMF`, `harmonicJumpMeasure`.
- `\label{eq: telescopic}`, `\label{eq: dist xi}` in `Arxive2.tex`:
  `sum_inv_mul_succ_Icc`, `sum_harmonicJumpMass_Icc`, `hasSum_harmonicJumpMass`.
-/

public section

namespace Papers.arxiv_2408_05168

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Nat Topology

/-! ### 1. Increasing Trees on `[n]`, Random Recursive Trees, and Canonical Relabeling -/

/-- The discrete integer interval `[n] = {1, …, n}` serving as the standard vertex set. -/
abbrev VertexSet (n : ℕ) : Type := Set.Icc 1 n
/-- The finite type $I_n$ of increasing trees on `[n] = Set.Icc 1 n`. -/
abbrev RecursiveTree (n : ℕ) : Type := SimpleGraph.IncreasingTree (Set.Icc 1 n)

/-- The root vertex `1` in `Set.Icc 1 n` when `1 ≤ n`. -/
def rootVertex (n : ℕ) (hn : 1 ≤ n) : Set.Icc 1 n := ⟨1, Set.left_mem_Icc.mpr hn⟩
lemma rootVertex_def (n : ℕ) (hn : 1 ≤ n) : rootVertex n hn = ⟨1, Set.left_mem_Icc.mpr hn⟩ := by rfl
@[simp] lemma rootVertex_val (n : ℕ) (hn : 1 ≤ n) : (rootVertex n hn).1 = 1 := by rfl

/-- When `1 ≤ n`, the vertex set `Set.Icc 1 n` is nonempty. -/
theorem nonempty_vertexSet {n : ℕ} (hn : 1 ≤ n) : Nonempty (Set.Icc 1 n) := ⟨rootVertex n hn⟩
/-- Nonemptiness of `Set.Icc 1 n` implies `1 ≤ n`. -/
theorem one_le_of_nonempty_vertexSet {n : ℕ} [h : Nonempty (Set.Icc 1 n)] : 1 ≤ n := by
  rcases h with ⟨⟨x, _, _⟩⟩; omega

/-- On `Set.Icc 1 n` (`1 ≤ n`), `SimpleGraph.minVertex` coincides with `rootVertex n hn`. -/
@[simp] theorem minVertex_vertexSet_eq_rootVertex (n : ℕ) (hn : 1 ≤ n) [Nonempty (Set.Icc 1 n)] :
    SimpleGraph.minVertex (Set.Icc 1 n) = rootVertex n hn :=
  (SimpleGraph.eq_minVertex_of_forall_le fun x ↦ x.2.1).symm
lemma card_vertexSet (n : ℕ) : Fintype.card (Set.Icc 1 n) = n := by
  rw [Fintype.card_ofFinset]; simp
/-- When `1 ≤ n`, `RecursiveTree n` is nonempty. -/
theorem nonempty_recursiveTree {n : ℕ} (hn : 1 ≤ n) : Nonempty (RecursiveTree n) := by
  rw [← Fintype.card_pos_iff, SimpleGraph.fintypeCard_increasingTree_Icc n hn]
  exact Nat.factorial_pos (n - 1)

/-- Uniform probability measure on `RecursiveTree n` ($I_n$), modeling $T_n$. -/
noncomputable def rrtMeasure (n : ℕ) : Measure (RecursiveTree n) :=
  ProbabilityTheory.uniformOn Set.univ
lemma rrtMeasure_def (n : ℕ) : rrtMeasure n = ProbabilityTheory.uniformOn Set.univ := by rfl
/-- For `1 ≤ n`, `rrtMeasure n` is a probability measure on `RecursiveTree n`. -/
theorem isProbabilityMeasure_rrtMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (rrtMeasure n) := by
  let _inst : Nonempty (RecursiveTree n) := nonempty_recursiveTree hn
  rw [rrtMeasure_def]; infer_instance

/-- Under `rrtMeasure n` (`1 ≤ n`), every `t : RecursiveTree n` has mass `((n - 1)! : ℝ)⁻¹`. -/
theorem rrtMeasure_singleton {n : ℕ} (hn : 1 ≤ n) (t : RecursiveTree n) :
    (rrtMeasure n).real {t} = ((n - 1)! : ℝ)⁻¹ := by
  rw [Measure.real, rrtMeasure_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
    SimpleGraph.fintypeCard_increasingTree_Icc n hn, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
/-- Expectation of `f : RecursiveTree n → ℝ` under `rrtMeasure n` (`1 ≤ n`). -/
theorem integral_rrtMeasure {n : ℕ} (hn : 1 ≤ n) (f : RecursiveTree n → ℝ) :
    ∫ t, f t ∂rrtMeasure n = ((n - 1)! : ℝ)⁻¹ * ∑ t : RecursiveTree n, f t := by
  let _inst : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure hn
  rw [integral_fintype (f := f) Integrable.of_finite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_eq_mul, rrtMeasure_singleton hn t]
/-- Real probability of `A : Finset (RecursiveTree n)` (`1 ≤ n`). -/
theorem rrtMeasure_real_finset {n : ℕ} (hn : 1 ≤ n) (A : Finset (RecursiveTree n)) :
    (rrtMeasure n).real (A : Set (RecursiveTree n)) = ((n - 1)! : ℝ)⁻¹ * (A.card : ℝ) := by
  rw [Measure.real, rrtMeasure_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finset, SimpleGraph.fintypeCard_increasingTree_Icc n hn,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]; ring

/-- Any two order isomorphisms between finite linear orders coincide. -/
theorem orderIso_unique {V₁ V₂ : Type*} [Finite V₁] [LinearOrder V₁] [LinearOrder V₂]
    (e₁ e₂ : V₁ ≃o V₂) : e₁ = e₂ := by
  cases nonempty_fintype V₁
  let _inst : Fintype V₂ := Fintype.ofEquiv V₁ e₁.toEquiv
  have hc : Fintype.card V₂ = Fintype.card V₁ := Fintype.card_congr e₁.symm.toEquiv
  have h1 := Finset.orderEmbOfFin_unique' (f := (Finset.univ.orderEmbOfFin rfl).trans
    e₁.toOrderEmbedding) hc fun _ ↦ Finset.mem_univ _
  have h2 := Finset.orderEmbOfFin_unique' (f := (Finset.univ.orderEmbOfFin rfl).trans
    e₂.toOrderEmbedding) hc fun _ ↦ Finset.mem_univ _
  ext x
  let i : Fin (Fintype.card V₁) := (Finset.univ.orderIsoOfFin rfl).symm ⟨x, Finset.mem_univ x⟩
  have hx : Finset.univ.orderEmbOfFin rfl i = x :=
    congrArg Subtype.val ((Finset.univ.orderIsoOfFin rfl).apply_symm_apply ⟨x, Finset.mem_univ x⟩)
  have heq : e₁ (Finset.univ.orderEmbOfFin rfl i) = e₂ (Finset.univ.orderEmbOfFin rfl i) :=
    congrArg (fun f : Fin (Fintype.card V₁) ↪o V₂ ↦ f i) (h1.trans h2.symm)
  rwa [hx] at heq

/-- Unique order isomorphism `Set.Icc 1 m ≃o V` when `Fintype.card V = m`. -/
noncomputable def orderIsoIccOfCardEq {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (hm : Fintype.card V = m) : Set.Icc 1 m ≃o V :=
  (SimpleGraph.orderIsoFinOfCardEq (card_vertexSet m)).symm.trans
    (SimpleGraph.orderIsoFinOfCardEq hm)
lemma orderIsoIccOfCardEq_def {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (hm : Fintype.card V = m) : orderIsoIccOfCardEq hm =
      (SimpleGraph.orderIsoFinOfCardEq (card_vertexSet m)).symm.trans
        (SimpleGraph.orderIsoFinOfCardEq hm) := by rfl
@[simp] lemma orderIsoIccOfCardEq_refl (m : ℕ) :
    orderIsoIccOfCardEq (card_vertexSet m) = OrderIso.refl (Set.Icc 1 m) := orderIso_unique _ _
@[simp] lemma orderIsoIccOfCardEq_rootVertex {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {m : ℕ} (hm : Fintype.card V = m) (hm1 : 1 ≤ m) :
    orderIsoIccOfCardEq hm (rootVertex m hm1) = SimpleGraph.minVertex V := by
  let _inst : Nonempty (Set.Icc 1 m) := nonempty_vertexSet hm1
  rw [← minVertex_vertexSet_eq_rootVertex m hm1, SimpleGraph.minVertex_orderIso]

/-- Canonical order-preserving relabeling equivalence $\Phi_m : \mathrm{IncreasingTree}(V) \simeq
I_m$ when `Fintype.card V = m`. -/
noncomputable def relabelToIccOfCardEq {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (hm : Fintype.card V = m) : SimpleGraph.IncreasingTree V ≃ RecursiveTree m :=
  SimpleGraph.IncreasingTree.congrOrderIso (orderIsoIccOfCardEq hm).symm
lemma relabelToIccOfCardEq_def {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (hm : Fintype.card V = m) : relabelToIccOfCardEq hm =
      SimpleGraph.IncreasingTree.congrOrderIso (orderIsoIccOfCardEq hm).symm := by rfl
@[simp] lemma relabelToIccOfCardEq_apply_val {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (hm : Fintype.card V = m) (T : SimpleGraph.IncreasingTree V) :
    (relabelToIccOfCardEq hm T).1 = T.1.comap (orderIsoIccOfCardEq hm) := by
  rw [relabelToIccOfCardEq_def, SimpleGraph.IncreasingTree.congrOrderIso_apply, OrderIso.symm_symm]
@[simp] lemma relabelToIccOfCardEq_symm_apply_val {V : Type*} [Fintype V] [LinearOrder V] {m : ℕ}
    (hm : Fintype.card V = m) (T' : RecursiveTree m) :
    ((relabelToIccOfCardEq hm).symm T').1 = T'.1.comap (orderIsoIccOfCardEq hm).symm := by
  rw [relabelToIccOfCardEq_def, SimpleGraph.IncreasingTree.congrOrderIso_symm_apply]

/-- Canonical order-preserving relabeling $\Phi : \mathrm{IncreasingTree}(V) \to I_{|V|}$. -/
noncomputable def relabelToIcc {V : Type*} [Fintype V] [LinearOrder V]
    (T : SimpleGraph.IncreasingTree V) : RecursiveTree (Fintype.card V) :=
  relabelToIccOfCardEq rfl T
lemma relabelToIcc_def {V : Type*} [Fintype V] [LinearOrder V] (T : SimpleGraph.IncreasingTree V) :
    relabelToIcc T = relabelToIccOfCardEq rfl T := by rfl
@[simp] lemma relabelToIcc_apply_val {V : Type*} [Fintype V] [LinearOrder V]
    (T : SimpleGraph.IncreasingTree V) :
    (relabelToIcc T).1 = T.1.comap (orderIsoIccOfCardEq rfl) :=
  relabelToIccOfCardEq_apply_val rfl T
@[simp] lemma relabelToIccOfCardEq_rfl {V : Type*} [Fintype V] [LinearOrder V]
    (T : SimpleGraph.IncreasingTree V) : relabelToIccOfCardEq rfl T = relabelToIcc T := by rfl
@[simp] lemma relabelToIccOfCardEq_self {m : ℕ} (hm : Fintype.card (Set.Icc 1 m) = m)
    (T : RecursiveTree m) : relabelToIccOfCardEq hm T = T := by
  ext u v; simp [orderIso_unique (orderIsoIccOfCardEq hm) (OrderIso.refl _)]
@[simp] lemma relabelToIccOfCardEq_congrOrderIso {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁]
    [Fintype V₂] [LinearOrder V₂] (e : V₁ ≃o V₂) {m : ℕ} (hm : Fintype.card V₂ = m)
    (T : SimpleGraph.IncreasingTree V₁) :
    relabelToIccOfCardEq hm (SimpleGraph.IncreasingTree.congrOrderIso e T) =
      relabelToIccOfCardEq ((Fintype.card_congr e.toEquiv).trans hm) T := by
  have hsymm : (orderIsoIccOfCardEq hm).trans e.symm =
      orderIsoIccOfCardEq ((Fintype.card_congr e.toEquiv).trans hm) := orderIso_unique _ _
  ext u v; simp [← hsymm]

/-- Transporting `T` along `e : V₁ ≃o V₂` preserves its canonical relabeling. -/
theorem relabelToIcc_congrOrderIso {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁]
    [Fintype V₂] [LinearOrder V₂] (e : V₁ ≃o V₂) (T : SimpleGraph.IncreasingTree V₁) :
    relabelToIccOfCardEq (Fintype.card_congr e.symm.toEquiv)
      (SimpleGraph.IncreasingTree.congrOrderIso e T) = relabelToIcc T := by simp
/-- `relabelToIcc` is bijective on increasing trees over any finite linear order `V`. -/
theorem relabelToIcc_bijective (V : Type*) [Fintype V] [LinearOrder V] :
    Function.Bijective (relabelToIcc (V := V)) := (relabelToIccOfCardEq (V := V) rfl).bijective
/-- For any `S : Finset (Set.Icc 1 n)`, `relabelToIcc` bijects onto `RecursiveTree S.card`. -/
theorem relabelToIcc_finset_bijective {n : ℕ} (S : Finset (Set.Icc 1 n)) :
    Function.Bijective (relabelToIcc (V := S)) := relabelToIcc_bijective S

lemma childDeg_root_relabelToIccOfCardEq {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] {m : ℕ} (hm : Fintype.card V = m) (hm1 : 1 ≤ m)
    (T : SimpleGraph.IncreasingTree V) :
    SimpleGraph.childDeg (relabelToIccOfCardEq hm T).1 (rootVertex m hm1) =
      SimpleGraph.childDeg T.1 (SimpleGraph.minVertex V) := by
  rw [relabelToIccOfCardEq_apply_val, SimpleGraph.childDeg_comap_orderIso]; simp
lemma childDeg_root_relabelToIcc {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (T : SimpleGraph.IncreasingTree V) :
    SimpleGraph.childDeg (relabelToIcc T).1 (rootVertex (Fintype.card V) Fintype.card_pos) =
      SimpleGraph.childDeg T.1 (SimpleGraph.minVertex V) :=
  childDeg_root_relabelToIccOfCardEq rfl Fintype.card_pos T

/-! ### 2. Degree-Biased Single Cut and Subtree Decomposition -/

section SingleCut

/-- Lower endpoint $v_1 = \min(u, w)$ of $e = \{u, w\} \in \mathrm{Sym2}(V)$. -/
def cutLowerVertex {V : Type*} [LinearOrder V] (e : Sym2 V) : V := e.inf
/-- Upper endpoint $v_2 = \max(u, w)$ of $e = \{u, w\} \in \mathrm{Sym2}(V)$. -/
def cutUpperVertex {V : Type*} [LinearOrder V] (e : Sym2 V) : V := e.sup
lemma cutLowerVertex_def {V : Type*} [LinearOrder V] (e : Sym2 V) :
    cutLowerVertex e = e.inf := by rfl
lemma cutUpperVertex_def {V : Type*} [LinearOrder V] (e : Sym2 V) :
    cutUpperVertex e = e.sup := by rfl
@[simp] lemma cutLowerVertex_mk_of_le {V : Type*} [LinearOrder V] {u v : V} (h : u ≤ v) :
    cutLowerVertex s(u, v) = u := by rw [cutLowerVertex_def, Sym2.inf_mk, inf_eq_left.mpr h]
@[simp] lemma cutUpperVertex_mk_of_le {V : Type*} [LinearOrder V] {u v : V} (h : u ≤ v) :
    cutUpperVertex s(u, v) = v := by rw [cutUpperVertex_def, Sym2.sup_mk, sup_eq_right.mpr h]

@[simp] lemma sym2_cutLowerVertex_cutUpperVertex {V : Type*} [LinearOrder V] (e : Sym2 V) :
    s(cutLowerVertex e, cutUpperVertex e) = e := by
  induction e using Sym2.ind with | _ u v =>
  rcases le_total u v with h | h
  · rw [cutLowerVertex_mk_of_le h, cutUpperVertex_mk_of_le h]
  · rw [show s(u, v) = s(v, u) from Sym2.eq_swap, cutLowerVertex_mk_of_le h,
      cutUpperVertex_mk_of_le h]

@[simp] lemma cutLowerVertex_map_orderIso {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (f : V₁ ≃o V₂) (e : Sym2 V₁) : cutLowerVertex (e.map f) = f (cutLowerVertex e) := by
  induction e using Sym2.ind with | _ u v =>
  change cutLowerVertex s(f u, f v) = f (cutLowerVertex s(u, v))
  rcases le_total u v with h | h
  · rw [cutLowerVertex_mk_of_le (f.le_iff_le.mpr h), cutLowerVertex_mk_of_le h]
  · rw [show s(u, v) = s(v, u) from Sym2.eq_swap, show s(f u, f v) = s(f v, f u) from Sym2.eq_swap,
      cutLowerVertex_mk_of_le (f.le_iff_le.mpr h), cutLowerVertex_mk_of_le h]

@[simp] lemma cutUpperVertex_map_orderIso {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    (f : V₁ ≃o V₂) (e : Sym2 V₁) : cutUpperVertex (e.map f) = f (cutUpperVertex e) := by
  induction e using Sym2.ind with | _ u v =>
  change cutUpperVertex s(f u, f v) = f (cutUpperVertex s(u, v))
  rcases le_total u v with h | h
  · rw [cutUpperVertex_mk_of_le (f.le_iff_le.mpr h), cutUpperVertex_mk_of_le h]
  · rw [show s(u, v) = s(v, u) from Sym2.eq_swap, show s(f u, f v) = s(f v, f u) from Sym2.eq_swap,
      cutUpperVertex_mk_of_le (f.le_iff_le.mpr h), cutUpperVertex_mk_of_le h]

/-- For every edge `e` of `t`, `t.1.Adj (cutLowerVertex e) (cutUpperVertex e)`. -/
theorem adj_cutLowerVertex_cutUpperVertex {V : Type*} [LinearOrder V]
    {t : SimpleGraph.IncreasingTree V} {e : Sym2 V} (he : e ∈ t.1.edgeSet) :
    t.1.Adj (cutLowerVertex e) (cutUpperVertex e) := by
  rwa [← SimpleGraph.mem_edgeSet, sym2_cutLowerVertex_cutUpperVertex]

/-- For every edge `e` of `t`, `cutLowerVertex e < cutUpperVertex e`. -/
theorem cutLowerVertex_lt_cutUpperVertex {V : Type*} [LinearOrder V]
    {t : SimpleGraph.IncreasingTree V} {e : Sym2 V} (he : e ∈ t.1.edgeSet) :
    cutLowerVertex e < cutUpperVertex e :=
  lt_of_le_of_ne (Sym2.inf_le_sup e) (adj_cutLowerVertex_cutUpperVertex he).ne

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Finite edge set of `t : SimpleGraph.IncreasingTree V`. -/
noncomputable def treeEdgeFinset (t : SimpleGraph.IncreasingTree V) : Finset (Sym2 V) := by
  classical exact t.1.edgeFinset
@[simp] lemma mem_treeEdgeFinset (t : SimpleGraph.IncreasingTree V) {e : Sym2 V} :
    e ∈ treeEdgeFinset t ↔ e ∈ t.1.edgeSet := by classical simp [treeEdgeFinset]
@[simp] lemma coe_treeEdgeFinset (t : SimpleGraph.IncreasingTree V) :
    (treeEdgeFinset t : Set (Sym2 V)) = t.1.edgeSet := by ext e; simp
@[simp] lemma treeEdgeFinset_eq_edgeFinset (t : SimpleGraph.IncreasingTree V)
    [Fintype t.1.edgeSet] : treeEdgeFinset t = t.1.edgeFinset := by ext e; simp
@[simp] lemma card_treeEdgeFinset (t : SimpleGraph.IncreasingTree V) :
    (treeEdgeFinset t).card = Fintype.card V - 1 := by
  classical have h := t.2.isTree.card_edgeFinset; rw [treeEdgeFinset]; omega

/-- When `2 ≤ Fintype.card V`, `treeEdgeFinset t` is nonempty. -/
theorem nonempty_treeEdgeFinset (t : SimpleGraph.IncreasingTree V) (hcard : 2 ≤ Fintype.card V) :
    (treeEdgeFinset t).Nonempty := by rw [← Finset.card_pos, card_treeEdgeFinset]; omega

/-- The number of edges of `t` with lower endpoint `v` equals `SimpleGraph.childDeg t.1 v`. -/
theorem card_filter_cutLowerVertex_eq_childDeg (t : SimpleGraph.IncreasingTree V) (v : V) :
    ((treeEdgeFinset t).filter fun e ↦ cutLowerVertex e = v).card = SimpleGraph.childDeg t.1 v := by
  classical
  rw [SimpleGraph.childDeg_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ cutUpperVertex e) ?_ ?_ ?_
  · intro e he
    obtain ⟨he_mem, rfl⟩ := Finset.mem_filter.mp he
    have he' := (mem_treeEdgeFinset t).mp he_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_cutLowerVertex_cutUpperVertex he',
      cutLowerVertex_lt_cutUpperVertex he'⟩
  · intro e₁ he₁ e₂ he₂ hsup
    rw [← sym2_cutLowerVertex_cutUpperVertex e₁, ← sym2_cutLowerVertex_cutUpperVertex e₂,
      (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2, hsup]
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨_, hadj, hlt⟩
    refine ⟨s(v, w), Finset.mem_filter.mpr ⟨(mem_treeEdgeFinset t).mpr hadj,
      cutLowerVertex_mk_of_le hlt.le⟩, cutUpperVertex_mk_of_le hlt.le⟩

/-- Under a uniformly chosen edge of `t`, vertex `v` is selected as lower endpoint with probability
`(SimpleGraph.childDeg t.1 v : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ)`. -/
theorem uniformOn_treeEdgeFinset_cutLowerVertex_eq [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (t : SimpleGraph.IncreasingTree V) (v : V) :
    (ProbabilityTheory.uniformOn (treeEdgeFinset t : Set (Sym2 V))).real
      {e : Sym2 V | cutLowerVertex e = v} =
      (SimpleGraph.childDeg t.1 v : ℝ) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have hdisc : ∀ A : Set (Sym2 V), MeasurableSet A := fun A ↦ by
    change MeasurableSet (Quot.mk (Sym2.Rel V) ⁻¹' A); exact MeasurableSet.of_discrete
  have hset : ({e : Sym2 V | cutLowerVertex e = v} : Set (Sym2 V)) =
      ((Finset.univ.filter fun e : Sym2 V ↦ cutLowerVertex e = v) : Set (Sym2 V)) := by ext e; simp
  rw [Measure.real, hset, ProbabilityTheory.uniformOn_apply_finset' (hdisc _) (hdisc _)]
  have hinter : (treeEdgeFinset t) ∩ (Finset.univ.filter fun e : Sym2 V ↦ cutLowerVertex e = v) =
      (treeEdgeFinset t).filter (fun e ↦ cutLowerVertex e = v) := by ext e; simp
  rw [hinter, card_filter_cutLowerVertex_eq_childDeg, card_treeEdgeFinset,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

section NonemptyCut
variable [Nonempty V]

/-- In `t`, `cutLowerVertex e` is the parent of `cutUpperVertex e`. -/
theorem rootParent_cutUpperVertex {t : SimpleGraph.IncreasingTree V} {e : Sym2 V}
    (he : e ∈ t.1.edgeSet) :
    t.2.isTree.rootParent (SimpleGraph.minVertex V) (cutUpperVertex e) = cutLowerVertex e :=
  t.2.rootParent_eq_of_adj_of_lt t.2.isTree SimpleGraph.minVertex_le
    (cutLowerVertex_lt_cutUpperVertex he) (adj_cutLowerVertex_cutUpperVertex he)

/-- `cutUpperVertex e` of any edge is strictly greater than `minVertex V`. -/
theorem cutUpperVertex_ne_minVertex {t : SimpleGraph.IncreasingTree V} {e : Sym2 V}
    (he : e ∈ t.1.edgeSet) : cutUpperVertex e ≠ SimpleGraph.minVertex V :=
  ne_of_gt (lt_of_le_of_lt (SimpleGraph.minVertex_le _) (cutLowerVertex_lt_cutUpperVertex he))

/-- Bijection between `treeEdgeFinset t` and `{w : V // w ≠ SimpleGraph.minVertex V}`. -/
noncomputable def edgeFinsetEquivNonRoot (t : SimpleGraph.IncreasingTree V) :
    treeEdgeFinset t ≃ {w : V // w ≠ SimpleGraph.minVertex V} where
  toFun e := ⟨cutUpperVertex e.1, cutUpperVertex_ne_minVertex ((mem_treeEdgeFinset t).mp e.2)⟩
  invFun w := ⟨s(t.2.isTree.rootParent (SimpleGraph.minVertex V) w.1, w.1),
    (mem_treeEdgeFinset t).mpr (t.2.isTree.adj_rootParent_of_ne w.2).symm⟩
  left_inv e := Subtype.ext <| by simp [rootParent_cutUpperVertex ((mem_treeEdgeFinset t).mp e.2)]
  right_inv w := Subtype.ext <|
    cutUpperVertex_mk_of_le (t.2.rootParent_lt_of_ne t.2.isTree SimpleGraph.minVertex_le w.2).le

@[simp] lemma edgeFinsetEquivNonRoot_apply_val (t : SimpleGraph.IncreasingTree V)
    (e : treeEdgeFinset t) : (edgeFinsetEquivNonRoot t e).1 = cutUpperVertex e.1 := by rfl
@[simp] lemma edgeFinsetEquivNonRoot_symm_apply_val (t : SimpleGraph.IncreasingTree V)
    (w : {w : V // w ≠ SimpleGraph.minVertex V}) :
    ((edgeFinsetEquivNonRoot t).symm w).1 =
      s(t.2.isTree.rootParent (SimpleGraph.minVertex V) w.1, w.1) := by rfl

/-- Bijection `Fin (Fintype.card V - 1) ≃ treeEdgeFinset t` via non-root upper endpoints. -/
noncomputable def treeEdgeEquivFin (t : SimpleGraph.IncreasingTree V) :
    Fin (Fintype.card V - 1) ≃ treeEdgeFinset t :=
  have hcard : (Finset.univ.erase (SimpleGraph.minVertex V)).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  ((Finset.univ.erase (SimpleGraph.minVertex V)).orderIsoOfFin hcard).toEquiv.trans <|
    (Equiv.subtypeEquivRight (by simp)).trans (edgeFinsetEquivNonRoot t).symm

/-- Vertex set $V(t^{(v_1)})$ of the subtree removed by cutting edge `e` in `t`. -/
@[expose] def cutSubtreeSet (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) : Set V :=
  t.2.isTree.sector (SimpleGraph.minVertex V) (cutLowerVertex e)
lemma cutSubtreeSet_def (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutSubtreeSet t e = t.2.isTree.sector (SimpleGraph.minVertex V) (cutLowerVertex e) := by rfl
@[simp] lemma mem_cutSubtreeSet (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) {x : V} :
    x ∈ cutSubtreeSet t e ↔
      t.2.isTree.IsAncestor (SimpleGraph.minVertex V) (cutLowerVertex e) x :=
  t.2.isTree.mem_sector_iff

/-- Finite vertex set of $t^{(v_1)}$. -/
noncomputable def cutSubtreeFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) : Finset V := by
  classical exact (cutSubtreeSet t e).toFinset
@[simp] lemma mem_cutSubtreeFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) {x : V} :
    x ∈ cutSubtreeFinset t e ↔ x ∈ cutSubtreeSet t e := by classical simp [cutSubtreeFinset]
@[simp] lemma coe_cutSubtreeFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    (cutSubtreeFinset t e : Set V) = cutSubtreeSet t e := by ext x; simp

/-- Number of vertices $|t^{(v_1)}|$ in the removed subtree. -/
noncomputable def cutSubtreeSize (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) : ℕ :=
  (cutSubtreeFinset t e).card
lemma cutSubtreeSize_def (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutSubtreeSize t e = (cutSubtreeFinset t e).card := by rfl
@[simp] lemma card_cutSubtreeFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    (cutSubtreeFinset t e).card = cutSubtreeSize t e := by rfl

/-- `cutLowerVertex e` belongs to `cutSubtreeSet t e`. -/
theorem cutLowerVertex_mem_cutSubtreeSet (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutLowerVertex e ∈ cutSubtreeSet t e := t.2.isTree.self_mem_sector _ _

/-- For any edge `e` of `t`, `cutUpperVertex e` belongs to `cutSubtreeSet t e`. -/
theorem cutUpperVertex_mem_cutSubtreeSet {t : SimpleGraph.IncreasingTree V} {e : Sym2 V}
    (he : e ∈ t.1.edgeSet) : cutUpperVertex e ∈ cutSubtreeSet t e :=
  ((t.2.isChild_iff_adj_and_lt t.2.isTree SimpleGraph.minVertex_le _ _).mpr
    ⟨adj_cutLowerVertex_cutUpperVertex he, cutLowerVertex_lt_cutUpperVertex he⟩).isAncestor

/-- Every degree-biased cut removes at least the two endpoints of `e`. -/
theorem two_le_cutSubtreeSize {t : SimpleGraph.IncreasingTree V} {e : Sym2 V}
    (he : e ∈ t.1.edgeSet) : 2 ≤ cutSubtreeSize t e := by
  rw [cutSubtreeSize_def]
  have hsub : ({cutLowerVertex e, cutUpperVertex e} : Finset V) ⊆ cutSubtreeFinset t e := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_cutSubtreeFinset]
    rcases hx with rfl | rfl
    · exact cutLowerVertex_mem_cutSubtreeSet t e
    · exact cutUpperVertex_mem_cutSubtreeSet he
  simpa [Finset.card_pair (cutLowerVertex_lt_cutUpperVertex he).ne] using Finset.card_le_card hsub

/-- `cutSubtreeSize t e ≤ Fintype.card V`. -/
theorem cutSubtreeSize_le_card (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutSubtreeSize t e ≤ Fintype.card V := Finset.card_le_univ (cutSubtreeFinset t e)

/-- Induced increasing tree $t^{(v_1)}$ on `cutSubtreeSet t e`. -/
def cutSubtree (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    SimpleGraph.IncreasingTree (cutSubtreeSet t e) := t.induceSector (cutLowerVertex e)
lemma cutSubtree_def (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutSubtree t e = t.induceSector (cutLowerVertex e) := by rfl
@[simp] lemma cutSubtree_val (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    (cutSubtree t e).1 = t.1.induce (cutSubtreeSet t e) := by
  rw [cutSubtree_def, SimpleGraph.IncreasingTree.induceSector_val]; rfl

/-- Canonically relabeled removed increasing tree $\Phi(t^{(v_1)}) \in I_{|t^{(v_1)}|}$. -/
noncomputable def cutSubtreeRelabeled (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    RecursiveTree (cutSubtreeSize t e) := by
  let _inst : Fintype (cutSubtreeSet t e) := Fintype.ofFinite (cutSubtreeSet t e)
  have hcard : Fintype.card (cutSubtreeSet t e) = cutSubtreeSize t e :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (mem_cutSubtreeFinset t e).symm)).trans
      (Fintype.card_coe (cutSubtreeFinset t e))
  exact relabelToIccOfCardEq hcard (cutSubtree t e)

/-- `cutSubtreeRelabeled` coincides with `relabelToIccOfCardEq` for any `Fintype` instance. -/
theorem cutSubtreeRelabeled_eq_relabelToIccOfCardEq (t : SimpleGraph.IncreasingTree V) (e : Sym2 V)
    [inst : Fintype (cutSubtreeSet t e)]
    (hcard : Fintype.card (cutSubtreeSet t e) = cutSubtreeSize t e) :
    cutSubtreeRelabeled t e = relabelToIccOfCardEq hcard (cutSubtree t e) := by
  let inst₀ : Fintype (cutSubtreeSet t e) := Fintype.ofFinite (cutSubtreeSet t e)
  have hcard₀ : @Fintype.card (cutSubtreeSet t e) inst₀ = cutSubtreeSize t e :=
    (@Fintype.card_congr _ _ inst₀ _ (Equiv.subtypeEquivRight fun _ ↦
      (mem_cutSubtreeFinset t e).symm)).trans (Fintype.card_coe (cutSubtreeFinset t e))
  have hiso : @orderIsoIccOfCardEq (cutSubtreeSet t e) inst₀ _ _ hcard₀ =
      @orderIsoIccOfCardEq (cutSubtreeSet t e) inst _ _ hcard := orderIso_unique _ _
  ext u v
  change ((@relabelToIccOfCardEq _ inst₀ _ _ hcard₀ (cutSubtree t e)).1).Adj u v ↔
    ((@relabelToIccOfCardEq _ inst _ _ hcard (cutSubtree t e)).1).Adj u v
  rw [@relabelToIccOfCardEq_apply_val _ inst₀, @relabelToIccOfCardEq_apply_val _ inst, hiso]

/-- Finite vertex set $V(t^{\mathrm{root}}) = V \setminus V(t^{(v_1)})$ of the remaining subtree. -/
noncomputable def cutRootFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) : Finset V :=
  Finset.univ \ cutSubtreeFinset t e
lemma cutRootFinset_def (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutRootFinset t e = Finset.univ \ cutSubtreeFinset t e := by rfl
@[simp] lemma mem_cutRootFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) {x : V} :
    x ∈ cutRootFinset t e ↔ x ∉ cutSubtreeSet t e := by simp [cutRootFinset_def]
@[simp] lemma coe_cutRootFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    (cutRootFinset t e : Set V) = (cutSubtreeSet t e)ᶜ := by ext x; simp
@[simp] lemma card_cutRootFinset (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    (cutRootFinset t e).card = Fintype.card V - cutSubtreeSize t e := by
  rw [cutRootFinset_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    cutSubtreeSize_def]

/-- Instant-erasure characterization: `cutRootFinset t e = ∅ ↔ cutLowerVertex e = minVertex V`. -/
@[simp] theorem cutRootFinset_eq_empty_iff (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutRootFinset t e = ∅ ↔ cutLowerVertex e = SimpleGraph.minVertex V := by
  constructor
  · intro hemp; by_contra hv
    have hmem := (mem_cutRootFinset t e).mpr (t.minVertex_mem_compl_sector hv)
    rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
  · intro hr; ext x; rw [mem_cutRootFinset, cutSubtreeSet_def, hr, t.2.isTree.sector_root]; simp

@[simp] theorem cutSubtreeSize_eq_card_iff (t : SimpleGraph.IncreasingTree V) (e : Sym2 V) :
    cutSubtreeSize t e = Fintype.card V ↔ cutLowerVertex e = SimpleGraph.minVertex V := by
  rw [← cutRootFinset_eq_empty_iff, ← Finset.card_eq_zero, card_cutRootFinset,
    Nat.sub_eq_zero_iff_le]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (cutSubtreeSize_le_card t e) h⟩

/-- Unique boundary edge between `cutSubtreeSet t e` and `(cutSubtreeSet t e)ᶜ` when non-root. -/
theorem adj_cutSubtreeSet_compl_iff (t : SimpleGraph.IncreasingTree V) {e : Sym2 V}
    (hv : cutLowerVertex e ≠ SimpleGraph.minVertex V) {a b : V}
    (ha : a ∈ cutSubtreeSet t e) (hb : b ∈ (cutSubtreeSet t e)ᶜ) :
    t.1.Adj a b ↔ a = cutLowerVertex e ∧
      b = t.2.isTree.rootParent (SimpleGraph.minVertex V) (cutLowerVertex e) :=
  t.2.isTree.adj_of_mem_sector_of_mem_compl_sector_iff hv ha hb

/-- Induced increasing tree $t^{\mathrm{root}}$ on `(cutSubtreeSet t e)ᶜ`. -/
def cutRoot (t : SimpleGraph.IncreasingTree V) (e : Sym2 V)
    (hv : cutLowerVertex e ≠ SimpleGraph.minVertex V) :
    SimpleGraph.IncreasingTree ↥(cutSubtreeSet t e)ᶜ := t.induceComplSector hv
lemma cutRoot_def (t : SimpleGraph.IncreasingTree V) (e : Sym2 V)
    (hv : cutLowerVertex e ≠ SimpleGraph.minVertex V) :
    cutRoot t e hv = t.induceComplSector hv := by rfl
@[simp] lemma cutRoot_val (t : SimpleGraph.IncreasingTree V) (e : Sym2 V)
    (hv : cutLowerVertex e ≠ SimpleGraph.minVertex V) :
    (cutRoot t e hv).1 = t.1.induce (cutSubtreeSet t e)ᶜ := by
  rw [cutRoot_def, SimpleGraph.IncreasingTree.induceComplSector_val]; rfl

/-- Canonically relabeled remaining increasing tree $\Phi(t^{\mathrm{root}})$. -/
noncomputable def cutRootRelabeled (t : SimpleGraph.IncreasingTree V) (e : Sym2 V)
    (hv : cutLowerVertex e ≠ SimpleGraph.minVertex V) :
    RecursiveTree (Fintype.card V - cutSubtreeSize t e) := by
  let _inst : Fintype ↥(cutSubtreeSet t e)ᶜ := Fintype.ofFinite ↥(cutSubtreeSet t e)ᶜ
  have hcard : Fintype.card ↥(cutSubtreeSet t e)ᶜ = Fintype.card V - cutSubtreeSize t e :=
    ((Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (mem_cutRootFinset t e).symm)).trans
      (Fintype.card_coe (cutRootFinset t e))).trans (card_cutRootFinset t e)
  exact relabelToIccOfCardEq hcard (cutRoot t e hv)

/-- `cutRootRelabeled` coincides with `relabelToIccOfCardEq` for any `Fintype` instance. -/
theorem cutRootRelabeled_eq_relabelToIccOfCardEq (t : SimpleGraph.IncreasingTree V) (e : Sym2 V)
    (hv : cutLowerVertex e ≠ SimpleGraph.minVertex V) [inst : Fintype ↥(cutSubtreeSet t e)ᶜ]
    (hcard : Fintype.card ↥(cutSubtreeSet t e)ᶜ = Fintype.card V - cutSubtreeSize t e) :
    cutRootRelabeled t e hv = relabelToIccOfCardEq hcard (cutRoot t e hv) := by
  let inst₀ : Fintype ↥(cutSubtreeSet t e)ᶜ := Fintype.ofFinite ↥(cutSubtreeSet t e)ᶜ
  have hcard₀ : @Fintype.card ↥(cutSubtreeSet t e)ᶜ inst₀ = Fintype.card V - cutSubtreeSize t e :=
    ((@Fintype.card_congr _ _ inst₀ _ (Equiv.subtypeEquivRight fun _ ↦
      (mem_cutRootFinset t e).symm)).trans (Fintype.card_coe (cutRootFinset t e))).trans
      (card_cutRootFinset t e)
  have hiso : @orderIsoIccOfCardEq ↥(cutSubtreeSet t e)ᶜ inst₀ _ _ hcard₀ =
      @orderIsoIccOfCardEq ↥(cutSubtreeSet t e)ᶜ inst _ _ hcard := orderIso_unique _ _
  ext u v
  change ((@relabelToIccOfCardEq _ inst₀ _ _ hcard₀ (cutRoot t e hv)).1).Adj u v ↔
    ((@relabelToIccOfCardEq _ inst _ _ hcard (cutRoot t e hv)).1).Adj u v
  rw [@relabelToIccOfCardEq_apply_val _ inst₀, @relabelToIccOfCardEq_apply_val _ inst, hiso]

end NonemptyCut

/-- Order-isomorphism equivariance of `treeEdgeEquivFin`. -/
theorem treeEdgeEquivFin_congrOrderIso {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁] [Nonempty V₁]
    [Fintype V₂] [LinearOrder V₂] [Nonempty V₂] (f : V₁ ≃o V₂)
    (t : SimpleGraph.IncreasingTree V₁) (idx : Fin (Fintype.card V₁ - 1)) :
    (treeEdgeEquivFin (SimpleGraph.IncreasingTree.congrOrderIso f t)
      (Fin.cast (by rw [Fintype.card_congr f.toEquiv]) idx)).1 =
      (treeEdgeEquivFin t idx).1.map f := by
  have hc₁ : (Finset.univ.erase (SimpleGraph.minVertex V₁)).card = Fintype.card V₁ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hc₂ : (Finset.univ.erase (SimpleGraph.minVertex V₂)).card = Fintype.card V₂ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcard : Fintype.card V₁ - 1 = Fintype.card V₂ - 1 := by rw [Fintype.card_congr f.toEquiv]
  let g : Fin (Fintype.card V₂ - 1) → V₂ := fun j ↦
    f ((Finset.univ.erase (SimpleGraph.minVertex V₁)).orderEmbOfFin hc₁ (Fin.cast hcard.symm j))
  have hg_mem : ∀ j, g j ∈ Finset.univ.erase (SimpleGraph.minVertex V₂) := fun j ↦ by
    have hj := Finset.orderEmbOfFin_mem (Finset.univ.erase (SimpleGraph.minVertex V₁)) hc₁
      (Fin.cast hcard.symm j)
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun heq ↦ hj.1 (f.injective (heq.trans (SimpleGraph.minVertex_orderIso f).symm)),
      Finset.mem_univ _⟩
  have hg_eq : g = (Finset.univ.erase (SimpleGraph.minVertex V₂)).orderEmbOfFin hc₂ :=
    Finset.orderEmbOfFin_unique hc₂ hg_mem fun _ _ hij ↦
      f.lt_iff_lt.mpr (((Finset.univ.erase _).orderEmbOfFin hc₁).strictMono hij)
  let w₁ : V₁ := (Finset.univ.erase (SimpleGraph.minVertex V₁)).orderEmbOfFin hc₁ idx
  have hw₁ : w₁ ≠ SimpleGraph.minVertex V₁ := (Finset.mem_erase.mp
    (Finset.orderEmbOfFin_mem (Finset.univ.erase (SimpleGraph.minVertex V₁)) hc₁ idx)).1
  have hw₂_eq : (Finset.univ.erase (SimpleGraph.minVertex V₂)).orderEmbOfFin hc₂
      (Fin.cast hcard idx) = f w₁ := by
    simpa [g, w₁] using (congrFun hg_eq (Fin.cast hcard idx)).symm
  let t' := SimpleGraph.IncreasingTree.congrOrderIso f t
  have hadj : t'.1.Adj (f (t.2.isTree.rootParent (SimpleGraph.minVertex V₁) w₁)) (f w₁) := by
    simp [t', (t.2.isTree.adj_rootParent_of_ne hw₁).symm]
  have hpar : t'.2.isTree.rootParent (SimpleGraph.minVertex V₂) (f w₁) =
      f (t.2.isTree.rootParent (SimpleGraph.minVertex V₁) w₁) :=
    t'.2.rootParent_eq_of_adj_of_lt t'.2.isTree SimpleGraph.minVertex_le
      (f.lt_iff_lt.mpr (t.2.rootParent_lt_of_ne t.2.isTree SimpleGraph.minVertex_le hw₁)) hadj
  change ((edgeFinsetEquivNonRoot t').symm ⟨_, _⟩).1 =
    (((edgeFinsetEquivNonRoot t).symm ⟨w₁, hw₁⟩).1).map f
  rw [edgeFinsetEquivNonRoot_symm_apply_val, edgeFinsetEquivNonRoot_symm_apply_val]
  change s(t'.2.isTree.rootParent (SimpleGraph.minVertex V₂)
    ((Finset.univ.erase (SimpleGraph.minVertex V₂)).orderEmbOfFin hc₂ (Fin.cast hcard idx)),
    (Finset.univ.erase (SimpleGraph.minVertex V₂)).orderEmbOfFin hc₂ (Fin.cast hcard idx)) =
    s(f (t.2.isTree.rootParent (SimpleGraph.minVertex V₁) w₁), f w₁)
  rw [hw₂_eq, hpar]

/-- Order-isomorphism invariance of descendant sectors and `cutSubtreeSize`. -/
theorem mem_cutSubtreeSet_congrOrderIso {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁] [Nonempty V₁]
    [Fintype V₂] [LinearOrder V₂] [Nonempty V₂] (f : V₁ ≃o V₂)
    (t : SimpleGraph.IncreasingTree V₁) (e : Sym2 V₁) (x : V₁) :
    f x ∈ cutSubtreeSet (SimpleGraph.IncreasingTree.congrOrderIso f t) (e.map f) ↔
      x ∈ cutSubtreeSet t e := by
  let t' := SimpleGraph.IncreasingTree.congrOrderIso f t
  let gHom : t.1 →g t'.1 := { toFun := f, map_rel' := by intro a b hab; simp [t', hab] }
  have hpath : t'.2.isTree.uniquePath (SimpleGraph.minVertex V₂) (f x) =
      ((t.2.isTree.uniquePath (SimpleGraph.minVertex V₁) x).map gHom).copy
        (SimpleGraph.minVertex_orderIso f) rfl :=
    (t'.2.isTree.uniquePath_eq_of_isPath ((SimpleGraph.Walk.isPath_copy _ _ _).mpr
      ((t.2.isTree.uniquePath_isPath _ x).map (f := gHom) f.injective))).symm
  rw [mem_cutSubtreeSet, mem_cutSubtreeSet, SimpleGraph.IsTree.isAncestor_def,
    SimpleGraph.IsTree.isAncestor_def, cutLowerVertex_map_orderIso, hpath,
    SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
  simp [gHom, f.injective.eq_iff]

@[simp] theorem cutSubtreeSize_congrOrderIso {V₁ V₂ : Type*} [Fintype V₁] [LinearOrder V₁]
    [Nonempty V₁] [Fintype V₂] [LinearOrder V₂] [Nonempty V₂] (f : V₁ ≃o V₂)
    (t : SimpleGraph.IncreasingTree V₁) (e : Sym2 V₁) :
    cutSubtreeSize (SimpleGraph.IncreasingTree.congrOrderIso f t) (e.map f) =
      cutSubtreeSize t e := by
  rw [cutSubtreeSize_def, cutSubtreeSize_def]
  refine Finset.card_bij (fun y _ ↦ f.symm y) ?_ ?_ ?_
  · intro y hy; rw [mem_cutSubtreeFinset] at hy ⊢
    exact (mem_cutSubtreeSet_congrOrderIso f t e (f.symm y)).mp (by simpa using hy)
  · intro _ _ _ _ h; exact f.symm.injective h
  · intro x hx; refine ⟨f x, ?_, f.symm_apply_apply x⟩
    rw [mem_cutSubtreeFinset] at hx ⊢; exact (mem_cutSubtreeSet_congrOrderIso f t e x).mpr hx

/-- Sample space of a single degree-biased cut on $T_n$: `(t, e)` with `e ∈ treeEdgeFinset t`. -/
abbrev OneCutSpace (n : ℕ) : Type :=
  {p : RecursiveTree n × Sym2 (Set.Icc 1 n) // p.2 ∈ treeEdgeFinset p.1}

/-- Every subset of `OneCutSpace n` is measurable. -/
theorem measurableSet_oneCutSpace {n : ℕ} (A : Set (OneCutSpace n)) : MeasurableSet A := by
  rw [← Set.biUnion_of_singleton A]
  refine MeasurableSet.biUnion (Set.to_countable A) fun p _ ↦ ?_
  have hp : ({p} : Set (OneCutSpace n)) = Subtype.val ⁻¹' ({p.1.1} ×ˢ {p.1.2}) := by
    ext q; simp [Subtype.ext_iff, Prod.ext_iff]
  have hsym : MeasurableSet ({p.1.2} : Set (Sym2 (Set.Icc 1 n))) := by
    change MeasurableSet (Quot.mk (Sym2.Rel (Set.Icc 1 n)) ⁻¹' {p.1.2})
    exact MeasurableSet.of_discrete
  rw [hp]; exact measurable_subtype_coe ((measurableSet_singleton p.1.1).prod hsym)

/-- Bijection `OneCutSpace n ≃ RecursiveTree n × Fin (n - 1)` (`1 ≤ n`). -/
noncomputable def oneCutEquivProdFin {n : ℕ} (hn : 1 ≤ n) :
    OneCutSpace n ≃ RecursiveTree n × Fin (n - 1) := by
  let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet hn
  exact
    { toFun := fun p ↦ (p.1.1, Fin.cast (by rw [card_vertexSet])
        ((treeEdgeEquivFin p.1.1).symm ⟨p.1.2, p.2⟩))
      invFun := fun q ↦ ⟨(q.1, (treeEdgeEquivFin q.1 (Fin.cast (by rw [card_vertexSet]) q.2)).1),
        (treeEdgeEquivFin q.1 (Fin.cast (by rw [card_vertexSet]) q.2)).2⟩
      left_inv := fun p ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
@[simp] lemma oneCutEquivProdFin_fst {n : ℕ} (hn : 1 ≤ n) (p : OneCutSpace n) :
    (oneCutEquivProdFin hn p).1 = p.1.1 := by rfl
lemma oneCutEquivProdFin_symm_val {n : ℕ} (hn : 1 ≤ n) (q : RecursiveTree n × Fin (n - 1)) :
    let _inst : Nonempty (Set.Icc 1 n) := nonempty_vertexSet hn
    ((oneCutEquivProdFin hn).symm q).1 =
      (q.1, (treeEdgeEquivFin q.1 (Fin.cast (by rw [card_vertexSet]) q.2)).1) := by rfl

/-- Cardinality of `OneCutSpace n` (`1 ≤ n`): `(n - 1)! * (n - 1)`. -/
theorem card_oneCutSpace {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (OneCutSpace n) = (n - 1)! * (n - 1) := by
  rw [Fintype.card_congr (oneCutEquivProdFin hn), Fintype.card_prod,
    SimpleGraph.fintypeCard_increasingTree_Icc n hn, Fintype.card_fin]

/-- Uniform probability measure on `OneCutSpace n` (`2 ≤ n`). -/
noncomputable def oneCutMeasure (n : ℕ) : Measure (OneCutSpace n) :=
  ProbabilityTheory.uniformOn Set.univ
lemma oneCutMeasure_def (n : ℕ) : oneCutMeasure n = ProbabilityTheory.uniformOn Set.univ := by rfl

/-- For `2 ≤ n`, `oneCutMeasure n` is a probability measure on `OneCutSpace n`. -/
theorem isProbabilityMeasure_oneCutMeasure {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (oneCutMeasure n) := by
  have hpos : 0 < Fintype.card (OneCutSpace n) := by
    rw [card_oneCutSpace (by omega)]; exact Nat.mul_pos (Nat.factorial_pos _) (by omega)
  let _inst : Nonempty (OneCutSpace n) := Fintype.card_pos_iff.mp hpos
  rw [oneCutMeasure_def]; infer_instance

/-- Every singleton `p : OneCutSpace n` (`2 ≤ n`) has mass `(((n - 1)! * (n - 1)) : ℝ)⁻¹`. -/
theorem oneCutMeasure_singleton {n : ℕ} (hn : 2 ≤ n) (p : OneCutSpace n) :
    (oneCutMeasure n).real {p} = (((n - 1)! * (n - 1) : ℕ) : ℝ)⁻¹ := by
  rw [Measure.real, oneCutMeasure_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton' (measurableSet_oneCutSpace {p}), card_oneCutSpace (by omega),
    one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Expectation of `f : OneCutSpace n → ℝ` (`2 ≤ n`) as uniform averaging over `t` and `e`. -/
theorem integral_oneCutMeasure {n : ℕ} (hn : 2 ≤ n) (f : OneCutSpace n → ℝ) :
    ∫ p, f p ∂oneCutMeasure n =
      ((n - 1)! : ℝ)⁻¹ * ∑ t : RecursiveTree n,
        ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ e : treeEdgeFinset t, f ⟨(t, e.1), e.2⟩ := by
  let _inst : IsProbabilityMeasure (oneCutMeasure n) := isProbabilityMeasure_oneCutMeasure hn
  let _instD : DiscreteMeasurableSpace (OneCutSpace n) := ⟨measurableSet_oneCutSpace⟩
  let _instV : Nonempty (Set.Icc 1 n) := nonempty_vertexSet (by omega)
  rw [integral_fintype (f := f) Integrable.of_finite]
  have hsum : (∑ p : OneCutSpace n, (oneCutMeasure n).real {p} • f p) =
      (((n - 1)! * (n - 1) : ℕ) : ℝ)⁻¹ * ∑ p : OneCutSpace n, f p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_eq_mul, oneCutMeasure_singleton hn p]
  rw [hsum, ← Equiv.sum_comp (oneCutEquivProdFin (by omega)).symm, Fintype.sum_prod_type]
  have hinner : ∀ t : RecursiveTree n,
      (∑ j : Fin (n - 1), f ((oneCutEquivProdFin (by omega)).symm (t, j))) =
        ∑ e : treeEdgeFinset t, f ⟨(t, e.1), e.2⟩ := fun t ↦ by
    let eqv : Fin (n - 1) ≃ treeEdgeFinset t :=
      (Fin.castOrderIso (congrArg (· - 1) (card_vertexSet n).symm)).toEquiv.trans
        (treeEdgeEquivFin t)
    rw [← Equiv.sum_comp eqv.symm]
    exact Finset.sum_congr rfl fun e _ ↦ congrArg f (Subtype.ext (by
      rw [oneCutEquivProdFin_symm_val]; simp [eqv]))
  simp_rw [hinner, ← Finset.mul_sum]
  push_cast; rw [mul_inv]; ring

end SingleCut

/-! ### 3. Sequential Degree-Biased Cutting Process and Deletion Time -/

/-- State of a subtree inside `[n]` during the sequential degree-biased cutting process: either the
empty state (`verts = ∅`, `graph = ⊥`) or a nonempty vertex subset `verts ⊆ [n]` carrying an
increasing tree on `verts` and no edges outside `verts`. -/
@[ext]
structure CutTreeState (n : ℕ) where
  /-- Active vertex subset inside `Set.Icc 1 n`. -/
  verts : Finset (Set.Icc 1 n)
  /-- Underlying simple graph on `Set.Icc 1 n`, supported on `verts`. -/
  graph : SimpleGraph (Set.Icc 1 n)
  /-- Every edge of `graph` has both endpoints in `verts`. -/
  adj_mem : ∀ ⦃u v⦄, graph.Adj u v → u ∈ verts ∧ v ∈ verts
  /-- When `verts` is nonempty, the induced subgraph on `verts` is an increasing tree. -/
  isIncreasing_induce :
    verts.Nonempty → (graph.induce (verts : Set (Set.Icc 1 n))).IsOrderIncreasingTree

noncomputable instance instFintypeCutTreeState (n : ℕ) : Fintype (CutTreeState n) := by
  have hinj : Function.Injective (fun s : CutTreeState n ↦ (s.verts, s.graph)) :=
    fun _ _ h ↦ CutTreeState.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  let _inst : Finite (CutTreeState n) := Finite.of_injective _ hinj
  exact Fintype.ofFinite (CutTreeState n)

noncomputable instance instDecidableEqCutTreeState (n : ℕ) : DecidableEq (CutTreeState n) :=
  Classical.decEq (CutTreeState n)
instance instMeasurableSpaceCutTreeState (n : ℕ) : MeasurableSpace (CutTreeState n) := ⊤
instance instDiscreteMeasurableSpaceCutTreeState (n : ℕ) :
    DiscreteMeasurableSpace (CutTreeState n) := ⟨fun _ ↦ trivial⟩

/-- The empty state $\emptyset$ obtained upon instant deletion of the root. -/
def CutTreeState.empty (n : ℕ) : CutTreeState n where
  verts := ∅
  graph := ⊥
  adj_mem := by simp
  isIncreasing_induce h := (Finset.not_nonempty_empty h).elim
@[simp] lemma CutTreeState.empty_verts (n : ℕ) : (CutTreeState.empty n).verts = ∅ := by rfl
@[simp] lemma CutTreeState.empty_graph (n : ℕ) : (CutTreeState.empty n).graph = ⊥ := by rfl

/-- Initial state $G_0 = t$ associated to `t : RecursiveTree n`. -/
def CutTreeState.ofRecursiveTree {n : ℕ} (t : RecursiveTree n) : CutTreeState n where
  verts := Finset.univ
  graph := t.1
  adj_mem _ _ _ := ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  isIncreasing_induce _ := by
    let iso : ↥((Finset.univ : Finset (Set.Icc 1 n)) : Set (Set.Icc 1 n)) ≃o Set.Icc 1 n :=
      ⟨⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    exact (SimpleGraph.isOrderIncreasingTree_comap_iff iso t.1).mpr t.2
@[simp] lemma CutTreeState.ofRecursiveTree_verts {n : ℕ} (t : RecursiveTree n) :
    (CutTreeState.ofRecursiveTree t).verts = Finset.univ := by rfl
@[simp] lemma CutTreeState.ofRecursiveTree_graph {n : ℕ} (t : RecursiveTree n) :
    (CutTreeState.ofRecursiveTree t).graph = t.1 := by rfl

/-- Number of active vertices $|G|$ in `s : CutTreeState n`. -/
@[expose] def CutTreeState.size {n : ℕ} (s : CutTreeState n) : ℕ := s.verts.card
lemma CutTreeState.size_def {n : ℕ} (s : CutTreeState n) : s.size = s.verts.card := by rfl
@[simp] lemma CutTreeState.size_empty (n : ℕ) : (CutTreeState.empty n).size = 0 := by rfl
@[simp] lemma CutTreeState.size_ofRecursiveTree {n : ℕ} (t : RecursiveTree n) :
    (CutTreeState.ofRecursiveTree t).size = n := by
  rw [CutTreeState.size_def, CutTreeState.ofRecursiveTree_verts, Finset.card_univ, card_vertexSet]
theorem CutTreeState.size_le {n : ℕ} (s : CutTreeState n) : s.size ≤ n := by
  simpa [CutTreeState.size_def] using Finset.card_le_univ s.verts

/-- Bundled increasing tree on `s.verts` when `s.verts.Nonempty`. -/
def CutTreeState.toIncreasingTree {n : ℕ} (s : CutTreeState n) (hs : s.verts.Nonempty) :
    SimpleGraph.IncreasingTree s.verts :=
  ⟨s.graph.induce (s.verts : Set (Set.Icc 1 n)), s.isIncreasing_induce hs⟩
@[simp] lemma CutTreeState.toIncreasingTree_val {n : ℕ} (s : CutTreeState n)
    (hs : s.verts.Nonempty) :
    (s.toIncreasingTree hs).1 = s.graph.induce (s.verts : Set (Set.Icc 1 n)) := by rfl

/-- Canonically relabeled increasing tree $\Phi(s) \in I_{|s|}$ when `s.verts.Nonempty`. -/
noncomputable def CutTreeState.relabel {n : ℕ} (s : CutTreeState n) (hs : s.verts.Nonempty) :
    RecursiveTree s.size :=
  relabelToIccOfCardEq (show Fintype.card s.verts = s.size from Fintype.card_coe s.verts)
    (s.toIncreasingTree hs)
lemma CutTreeState.relabel_def {n : ℕ} (s : CutTreeState n) (hs : s.verts.Nonempty) :
    s.relabel hs =
      relabelToIccOfCardEq (show Fintype.card s.verts = s.size from Fintype.card_coe s.verts)
        (s.toIncreasingTree hs) := by rfl

/-- Edge in `s.verts` selected at index `idx : Fin (s.size - 1)`. -/
noncomputable def CutTreeState.stepEdge {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (hs : s.verts.Nonempty) : Sym2 s.verts :=
  let _inst : Nonempty s.verts := hs.to_subtype
  (treeEdgeEquivFin (s.toIncreasingTree hs) (Fin.cast (by rw [Fintype.card_coe]; rfl) idx)).1
lemma CutTreeState.stepEdge_def {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (hs : s.verts.Nonempty) :
    s.stepEdge idx hs = (@treeEdgeEquivFin s.verts _ _ hs.to_subtype (s.toIncreasingTree hs)
      (Fin.cast (by rw [Fintype.card_coe]; rfl) idx)).1 := by rfl

/-- Deterministic degree-biased cut step on `s : CutTreeState n` along edge index
`idx : Fin (s.size - 1)` via `treeEdgeEquivFin`: excises the descendant sector of the lower
endpoint of the `idx`-th edge, yielding `t^{root}` (or `CutTreeState.empty n` if the root is
cut). -/
noncomputable def CutTreeState.cutStep {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) : CutTreeState n :=
  have hs : s.verts.Nonempty := Finset.card_pos.mp (by
    have hlt : idx.1 < s.verts.card - 1 := idx.2; omega)
  let _inst : Nonempty s.verts := hs.to_subtype
  let T := s.toIncreasingTree hs
  let e : Sym2 s.verts := s.stepEdge idx hs
  let verts' : Finset (Set.Icc 1 n) :=
    (cutRootFinset T e).map ⟨Subtype.val, Subtype.val_injective⟩
  let G' : SimpleGraph (Set.Icc 1 n) :=
    { Adj := fun u v ↦ u ∈ verts' ∧ v ∈ verts' ∧ s.graph.Adj u v
      symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ s.graph.loopless.irrefl _ h.2.2⟩ }
  { verts := verts'
    graph := G'
    adj_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
    isIncreasing_induce := fun hne ↦ by
      have hroot_ne : cutRootFinset T e ≠ ∅ := fun hemp ↦ by simp [verts', hemp] at hne
      have hv : cutLowerVertex e ≠ SimpleGraph.minVertex s.verts :=
        mt (cutRootFinset_eq_empty_iff T e).mpr hroot_ne
      let iso : ↥(verts' : Set (Set.Icc 1 n)) ≃o ↥(cutSubtreeSet T e)ᶜ :=
        { toFun := fun x ↦
            ⟨⟨x.1, by rcases Finset.mem_map.mp x.2 with ⟨y, _, hyx⟩; exact hyx ▸ y.2⟩, by
              rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyx⟩
              have hy_eq : (⟨x.1, hyx ▸ y.2⟩ : s.verts) = y := Subtype.ext hyx.symm
              rw [Set.mem_compl_iff, hy_eq]; exact (mem_cutRootFinset T e).mp hy⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_map.mpr
            ⟨y.1, (mem_cutRootFinset T e).mpr y.2, rfl⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      have hcomap : G'.induce (verts' : Set (Set.Icc 1 n)) = (cutRoot T e hv).1.comap iso := by
        rw [cutRoot_val]; ext a b
        dsimp [G', T, CutTreeState.toIncreasingTree, SimpleGraph.induce, SimpleGraph.comap]
        simp only [Finset.mem_coe.mp a.2, Finset.mem_coe.mp b.2, true_and]; rfl
      rw [hcomap]
      exact (SimpleGraph.isOrderIncreasingTree_comap_iff iso _).mpr (cutRoot T e hv).2 }
lemma CutTreeState.verts_cutStep {n : ℕ} (s : CutTreeState n) (idx : Fin (s.size - 1))
    (hs : s.verts.Nonempty) :
    (s.cutStep idx).verts =
      (@cutRootFinset s.verts _ _ hs.to_subtype (s.toIncreasingTree hs) (s.stepEdge idx hs)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by rfl
@[simp] lemma CutTreeState.graph_cutStep_adj {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (u v : Set.Icc 1 n) :
    (s.cutStep idx).graph.Adj u v ↔
      u ∈ (s.cutStep idx).verts ∧ v ∈ (s.cutStep idx).verts ∧ s.graph.Adj u v := by rfl

/-- Exact remaining size after `CutTreeState.cutStep`: `s.size - cutSubtreeSize T e`. -/
theorem CutTreeState.size_cutStep_eq {n : ℕ} (s : CutTreeState n) (idx : Fin (s.size - 1))
    (hs : s.verts.Nonempty) :
    (s.cutStep idx).size =
      s.size - @cutSubtreeSize s.verts _ _ hs.to_subtype
        (s.toIncreasingTree hs) (s.stepEdge idx hs) := by
  let _inst : Nonempty s.verts := hs.to_subtype
  rw [CutTreeState.size_def, s.verts_cutStep idx hs, Finset.card_map, card_cutRootFinset,
    Fintype.card_coe, ← CutTreeState.size_def]

/-- Every degree-biased cut step removes at least `2` vertices:
`(s.cutStep idx).size ≤ s.size - 2`. -/
theorem CutTreeState.size_cutStep_le {n : ℕ} (s : CutTreeState n) (idx : Fin (s.size - 1)) :
    (s.cutStep idx).size ≤ s.size - 2 := by
  have hs : s.verts.Nonempty := Finset.card_pos.mp (by
    have hlt : idx.1 < s.verts.card - 1 := idx.2; omega)
  let _inst : Nonempty s.verts := hs.to_subtype
  let eSub := treeEdgeEquivFin (s.toIncreasingTree hs)
    (Fin.cast (by rw [Fintype.card_coe]; rfl) idx)
  have h2 : 2 ≤ cutSubtreeSize (s.toIncreasingTree hs) (s.stepEdge idx hs) :=
    two_le_cutSubtreeSize ((mem_treeEdgeFinset (s.toIncreasingTree hs)).mp eSub.2)
  have hsz := s.size_cutStep_eq idx hs; omega

private lemma relabelToIccOfCardEq_comp {V : Type*} [Fintype V] [LinearOrder V] {m₁ m₂ : ℕ}
    (hm₁ : Fintype.card V = m₁) (hm₂ : Fintype.card (Set.Icc 1 m₁) = m₂)
    (T : SimpleGraph.IncreasingTree V) :
    relabelToIccOfCardEq hm₂ (relabelToIccOfCardEq hm₁ T) =
      relabelToIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) T := by
  have heq : (orderIsoIccOfCardEq hm₂).trans (orderIsoIccOfCardEq hm₁) =
      orderIsoIccOfCardEq (hm₁.trans ((card_vertexSet m₁).symm.trans hm₂)) := orderIso_unique _ _
  ext u v; simp [← OrderIso.trans_apply, heq]

private lemma CutTreeState.cutStep_congrOrderIso_aux {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] {n : ℕ} (t : SimpleGraph.IncreasingTree V) (s : CutTreeState n)
    (hs : s.verts.Nonempty) (f : V ≃o s.verts)
    (hT : s.toIncreasingTree hs = SimpleGraph.IncreasingTree.congrOrderIso f t)
    (idx : Fin (s.size - 1)) (idxV : Fin (Fintype.card V - 1)) (hidx : idx.1 = idxV.1) :
    (s.cutStep idx).size = Fintype.card V - cutSubtreeSize t (treeEdgeEquivFin t idxV).1 ∧
      ∀ (hv : cutLowerVertex (treeEdgeEquivFin t idxV).1 ≠ SimpleGraph.minVertex V)
        (hne : (s.cutStep idx).verts.Nonempty)
        (hc : Fintype.card (Set.Icc 1 (s.cutStep idx).size) =
          Fintype.card V - cutSubtreeSize t (treeEdgeEquivFin t idxV).1),
        relabelToIccOfCardEq hc ((s.cutStep idx).relabel hne) =
          cutRootRelabeled t (treeEdgeEquivFin t idxV).1 hv := by
  let _inst : Nonempty s.verts := hs.to_subtype
  let eV : Sym2 V := (treeEdgeEquivFin t idxV).1
  have hedge : s.stepEdge idx hs = eV.map f := by
    rw [s.stepEdge_def]
    have hj : ∀ j : Fin (Fintype.card s.verts - 1), j.1 = idxV.1 →
        (treeEdgeEquivFin (s.toIncreasingTree hs) j).1 = eV.map f := fun j hj ↦ by
      have hj' : j = Fin.cast (by rw [Fintype.card_congr f.toEquiv]) idxV := by ext; simpa using hj
      rw [hj', hT]; exact treeEdgeEquivFin_congrOrderIso f t idxV
    exact hj _ (by simpa using hidx)
  have hsub_sz : cutSubtreeSize (s.toIncreasingTree hs) (s.stepEdge idx hs) =
      cutSubtreeSize t eV := by rw [hedge, hT, cutSubtreeSize_congrOrderIso]
  have hcard : Fintype.card V = s.size :=
    (Fintype.card_congr f.toEquiv).trans (Fintype.card_coe s.verts)
  have hsz : (s.cutStep idx).size = Fintype.card V - cutSubtreeSize t eV := by
    rw [s.size_cutStep_eq idx hs, hsub_sz, hcard]
  refine ⟨hsz, fun hv hne hc ↦ ?_⟩
  have hmem_iff : ∀ x : V, (f x).1 ∈ (s.cutStep idx).verts ↔ x ∈ (cutSubtreeSet t eV)ᶜ := by
    intro x; rw [s.verts_cutStep idx hs, Finset.mem_map]
    refine ⟨?_, fun hx ↦ ⟨f x, ?_, rfl⟩⟩
    · rintro ⟨y, hy, hyx⟩; obtain rfl : y = f x := Subtype.ext hyx
      rwa [mem_cutRootFinset, hedge, hT, mem_cutSubtreeSet_congrOrderIso] at hy
    · rwa [mem_cutRootFinset, hedge, hT, mem_cutSubtreeSet_congrOrderIso]
  let g : ↥(cutSubtreeSet t eV)ᶜ ≃o (s.cutStep idx).verts :=
    { toFun := fun x ↦ ⟨(f x.1).1, (hmem_iff x.1).mpr x.2⟩
      invFun := fun y ↦
        have hy_mem : y.1 ∈ s.verts := by
          let yv : Set.Icc 1 n := y.1
          have hy : yv ∈ (s.cutStep idx).verts := y.2
          rw [s.verts_cutStep idx hs] at hy
          rcases Finset.mem_map.mp hy with ⟨z, _, hzy⟩
          change yv ∈ s.verts; rw [← hzy]; exact z.2
        ⟨f.symm ⟨y.1, hy_mem⟩, (hmem_iff _).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun _ ↦ Subtype.ext (by simp)
      map_rel_iff' := f.le_iff_le }
  have hT' : (s.cutStep idx).toIncreasingTree hne =
      SimpleGraph.IncreasingTree.congrOrderIso g (cutRoot t eV hv) := by
    ext u v
    have hgu : (f (g.symm u).1).1 = u.1 := congrArg Subtype.val (g.apply_symm_apply u)
    have hgv : (f (g.symm v).1).1 = v.1 := congrArg Subtype.val (g.apply_symm_apply v)
    have hadj_f : s.graph.Adj u.1 v.1 ↔ (s.toIncreasingTree hs).1.Adj (f (g.symm u).1)
        (f (g.symm v).1) := by rw [CutTreeState.toIncreasingTree_val]; simp [hgu, hgv]
    simp [hadj_f, hT]
  let _instC : Fintype ↥(cutSubtreeSet t eV)ᶜ := Fintype.ofEquiv _ g.symm.toEquiv
  have hcardC : Fintype.card ↥(cutSubtreeSet t eV)ᶜ = Fintype.card V - cutSubtreeSize t eV :=
    ((Fintype.card_congr g.toEquiv).trans (Fintype.card_coe _)).trans hsz
  rw [CutTreeState.relabel_def, relabelToIccOfCardEq_comp, hT', relabelToIccOfCardEq_congrOrderIso,
    cutRootRelabeled_eq_relabelToIccOfCardEq t eV hv hcardC]

/-- Remaining size after one `cutStep` on `CutTreeState.ofRecursiveTree t`. -/
theorem CutTreeState.size_cutStep_ofRecursiveTree {n : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (idx : Fin ((CutTreeState.ofRecursiveTree t).size - 1)) :
    ((CutTreeState.ofRecursiveTree t).cutStep idx).size =
      n - cutSubtreeSize t (treeEdgeEquivFin t (Fin.cast (by simp) idx)).1 := by
  let s := CutTreeState.ofRecursiveTree t
  have hs : s.verts.Nonempty := Finset.univ_nonempty
  let f : Set.Icc 1 n ≃o s.verts :=
    ⟨⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hT : s.toIncreasingTree hs = SimpleGraph.IncreasingTree.congrOrderIso f t := by
    ext a b; rw [CutTreeState.toIncreasingTree_val, SimpleGraph.IncreasingTree.congrOrderIso_apply]
    rfl
  simpa [card_vertexSet] using
    (CutTreeState.cutStep_congrOrderIso_aux t s hs f hT idx (Fin.cast (by simp) idx) rfl).1

/-- Canonically relabeled remaining tree after one `cutStep` on `CutTreeState.ofRecursiveTree t`. -/
theorem CutTreeState.relabel_cutStep_ofRecursiveTree {n : ℕ} [Nonempty (Set.Icc 1 n)]
    (t : RecursiveTree n) (idx : Fin ((CutTreeState.ofRecursiveTree t).size - 1))
    (hv : cutLowerVertex (treeEdgeEquivFin t (Fin.cast (by simp) idx)).1 ≠
      SimpleGraph.minVertex (Set.Icc 1 n))
    (hne : ((CutTreeState.ofRecursiveTree t).cutStep idx).verts.Nonempty) :
    relabelToIccOfCardEq ((card_vertexSet _).trans
        ((CutTreeState.size_cutStep_ofRecursiveTree t idx).trans
          (congrArg (· - cutSubtreeSize t _) (card_vertexSet n).symm)))
      (((CutTreeState.ofRecursiveTree t).cutStep idx).relabel hne) =
      cutRootRelabeled t (treeEdgeEquivFin t (Fin.cast (by simp) idx)).1 hv := by
  let s := CutTreeState.ofRecursiveTree t
  have hs : s.verts.Nonempty := Finset.univ_nonempty
  let f : Set.Icc 1 n ≃o s.verts :=
    ⟨⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hT : s.toIncreasingTree hs = SimpleGraph.IncreasingTree.congrOrderIso f t := by
    ext a b; rw [CutTreeState.toIncreasingTree_val, SimpleGraph.IncreasingTree.congrOrderIso_apply]
    rfl
  exact (CutTreeState.cutStep_congrOrderIso_aux t s hs f hT idx (Fin.cast (by simp) idx) rfl).2
    hv hne _

/-- Relabeling commutation for `CutTreeState.cutStep` size. -/
theorem CutTreeState.size_cutStep_ofRecursiveTree_relabel {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (hs : s.verts.Nonempty) :
    ((CutTreeState.ofRecursiveTree (s.relabel hs)).cutStep
      (Fin.cast (by simp) idx)).size = (s.cutStep idx).size := by
  let _inst₁ : Nonempty s.verts := hs.to_subtype
  let _inst₂ : Nonempty (Set.Icc 1 s.size) := nonempty_vertexSet (Finset.card_pos.mpr hs)
  let s₀ := CutTreeState.ofRecursiveTree (s.relabel hs)
  have hs₀ : s₀.verts.Nonempty := Finset.univ_nonempty
  have hcard : Fintype.card s.verts = s.size := Fintype.card_coe s.verts
  let f : s.verts ≃o s₀.verts := (orderIsoIccOfCardEq hcard).symm.trans
    ⟨⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hT : s₀.toIncreasingTree hs₀ =
      SimpleGraph.IncreasingTree.congrOrderIso f (s.toIncreasingTree hs) := by
    ext a b; rw [CutTreeState.toIncreasingTree_val, SimpleGraph.IncreasingTree.congrOrderIso_apply]
    simp only [s₀, CutTreeState.ofRecursiveTree_graph, CutTreeState.relabel_def,
      relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj, CutTreeState.toIncreasingTree_val]; rfl
  let idxV : Fin (Fintype.card s.verts - 1) := Fin.cast (by rw [hcard]) idx
  exact ((CutTreeState.cutStep_congrOrderIso_aux (s.toIncreasingTree hs) s₀ hs₀ f hT
    (Fin.cast (by simp [s₀]) idx) idxV rfl).1).trans
    ((CutTreeState.cutStep_congrOrderIso_aux (s.toIncreasingTree hs) s hs
      (OrderIso.refl s.verts) (by ext a b; simp) idx idxV rfl).1).symm

/-- Relabeling commutation for `CutTreeState.cutStep` relabeled tree. -/
theorem CutTreeState.relabel_cutStep_ofRecursiveTree_relabel {n : ℕ} (s : CutTreeState n)
    (idx : Fin (s.size - 1)) (hs : s.verts.Nonempty) (hne : (s.cutStep idx).verts.Nonempty)
    (hne₀ : ((CutTreeState.ofRecursiveTree (s.relabel hs)).cutStep
      (Fin.cast (by simp) idx)).verts.Nonempty) :
    relabelToIccOfCardEq
      ((card_vertexSet _).trans (s.size_cutStep_ofRecursiveTree_relabel idx hs))
      (((CutTreeState.ofRecursiveTree (s.relabel hs)).cutStep
        (Fin.cast (by simp) idx)).relabel hne₀) =
      (s.cutStep idx).relabel hne := by
  let _inst₁ : Nonempty s.verts := hs.to_subtype
  let _inst₂ : Nonempty (Set.Icc 1 s.size) := nonempty_vertexSet (Finset.card_pos.mpr hs)
  let s₀ := CutTreeState.ofRecursiveTree (s.relabel hs)
  have hs₀ : s₀.verts.Nonempty := Finset.univ_nonempty
  have hcard : Fintype.card s.verts = s.size := Fintype.card_coe s.verts
  let f : s.verts ≃o s₀.verts := (orderIsoIccOfCardEq hcard).symm.trans
    ⟨⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have hT : s₀.toIncreasingTree hs₀ =
      SimpleGraph.IncreasingTree.congrOrderIso f (s.toIncreasingTree hs) := by
    ext a b; rw [CutTreeState.toIncreasingTree_val, SimpleGraph.IncreasingTree.congrOrderIso_apply]
    simp only [s₀, CutTreeState.ofRecursiveTree_graph, CutTreeState.relabel_def,
      relabelToIccOfCardEq_apply_val, SimpleGraph.comap_adj, CutTreeState.toIncreasingTree_val]; rfl
  let idxV : Fin (Fintype.card s.verts - 1) := Fin.cast (by rw [hcard]) idx
  have aux₂ := CutTreeState.cutStep_congrOrderIso_aux (s.toIncreasingTree hs) s hs
    (OrderIso.refl s.verts) (by ext a b; simp) idx idxV rfl
  have aux₀ := CutTreeState.cutStep_congrOrderIso_aux (s.toIncreasingTree hs) s₀ hs₀ f hT
    (Fin.cast (by simp [s₀]) idx) idxV rfl
  have hv : cutLowerVertex (treeEdgeEquivFin (s.toIncreasingTree hs) idxV).1 ≠
      SimpleGraph.minVertex s.verts := fun hr ↦
    (Finset.card_pos.mpr hne).ne'
      (by rw [← CutTreeState.size_def, aux₂.1, (cutSubtreeSize_eq_card_iff _ _).mpr hr,
        Nat.sub_self])
  apply (relabelToIccOfCardEq ((card_vertexSet _).trans aux₂.1)).injective
  rw [relabelToIccOfCardEq_comp, aux₀.2 hv hne₀ _, aux₂.2 hv hne _]

/-- Per-step uniform edge-index choice table across all possible active sizes `m ≤ n`. -/
abbrev StepChoice (n : ℕ) : Type := ∀ m : Fin (n + 1), Fin (max (m.1 - 1) 1)
scoped instance instNonemptyStepChoice (n : ℕ) : Nonempty (StepChoice n) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
/-- Canonical probability space for the sequential degree-biased cutting process on $T_n$. -/
abbrev CutProcessSpace (n : ℕ) : Type := RecursiveTree n × (ℕ → StepChoice n)

/-- Product probability measure on `CutProcessSpace n`. -/
noncomputable def cutProcessMeasure (n : ℕ) : Measure (CutProcessSpace n) :=
  (rrtMeasure n).prod
    (Measure.infinitePi fun _ : ℕ ↦ (ProbabilityTheory.uniformOn Set.univ : Measure (StepChoice n)))
lemma cutProcessMeasure_def (n : ℕ) :
    cutProcessMeasure n = (rrtMeasure n).prod (Measure.infinitePi fun _ : ℕ ↦
      (ProbabilityTheory.uniformOn Set.univ : Measure (StepChoice n))) := by rfl
/-- For `1 ≤ n`, `cutProcessMeasure n` is a probability measure on `CutProcessSpace n`. -/
theorem isProbabilityMeasure_cutProcessMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (cutProcessMeasure n) := by
  let _inst : IsProbabilityMeasure (rrtMeasure n) := isProbabilityMeasure_rrtMeasure hn
  rw [cutProcessMeasure_def]; infer_instance

/-- Sequential degree-biased cutting process $(G_t)_{t \ge 0}$. -/
noncomputable def cuttingTreeSeq (n : ℕ) : ℕ → CutProcessSpace n → CutTreeState n
  | 0, ω => CutTreeState.ofRecursiveTree ω.1
  | t + 1, ω =>
      let s := cuttingTreeSeq n t ω
      if h : 2 ≤ s.size then
        s.cutStep (Fin.cast (Nat.max_eq_left (by omega))
          (ω.2 t ⟨s.size, Nat.lt_succ_of_le s.size_le⟩))
      else s
@[simp] lemma cuttingTreeSeq_zero (n : ℕ) (ω : CutProcessSpace n) :
    cuttingTreeSeq n 0 ω = CutTreeState.ofRecursiveTree ω.1 := by rfl
lemma cuttingTreeSeq_succ (n t : ℕ) (ω : CutProcessSpace n) :
    cuttingTreeSeq n (t + 1) ω =
      if h : 2 ≤ (cuttingTreeSeq n t ω).size then
        (cuttingTreeSeq n t ω).cutStep (Fin.cast (Nat.max_eq_left (by omega))
          (ω.2 t ⟨(cuttingTreeSeq n t ω).size,
            Nat.lt_succ_of_le (cuttingTreeSeq n t ω).size_le⟩))
      else cuttingTreeSeq n t ω := by rfl
@[simp] lemma cuttingTreeSeq_succ_of_lt_two {n t : ℕ} {ω : CutProcessSpace n}
    (h : (cuttingTreeSeq n t ω).size < 2) :
    cuttingTreeSeq n (t + 1) ω = cuttingTreeSeq n t ω := by
  rw [cuttingTreeSeq_succ]; simp [not_le_of_gt h]
lemma cuttingTreeSeq_succ_of_two_le {n t : ℕ} {ω : CutProcessSpace n}
    (h : 2 ≤ (cuttingTreeSeq n t ω).size) :
    cuttingTreeSeq n (t + 1) ω =
      (cuttingTreeSeq n t ω).cutStep (Fin.cast (Nat.max_eq_left (by omega))
        (ω.2 t ⟨(cuttingTreeSeq n t ω).size,
          Nat.lt_succ_of_le (cuttingTreeSeq n t ω).size_le⟩)) := by
  rw [cuttingTreeSeq_succ]; simp [h]

/-- Each time-`t` tree state `cuttingTreeSeq n t` is measurable on `CutProcessSpace n`. -/
theorem measurable_cuttingTreeSeq (n t : ℕ) : Measurable (cuttingTreeSeq n t) := by
  induction t with
  | zero =>
    exact (show Measurable (CutTreeState.ofRecursiveTree (n := n)) from
      fun _ _ ↦ (Set.toFinite _).measurableSet).comp measurable_fst
  | succ t ih =>
    let stepFn : CutTreeState n × StepChoice n → CutTreeState n := fun p ↦
      if h : 2 ≤ p.1.size then
        p.1.cutStep (Fin.cast (Nat.max_eq_left (by omega))
          (p.2 ⟨p.1.size, Nat.lt_succ_of_le p.1.size_le⟩))
      else p.1
    exact (show Measurable stepFn from fun _ _ ↦ (Set.toFinite _).measurableSet).comp
      (ih.prodMk ((measurable_pi_apply t).comp measurable_snd))

/-- Active vertex count `(cuttingTreeSeq n t ω).size` is nonincreasing in `t`. -/
theorem antitone_size_cuttingTreeSeq (n : ℕ) (ω : CutProcessSpace n) :
    Antitone (fun t ↦ (cuttingTreeSeq n t ω).size) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  by_cases h : 2 ≤ (cuttingTreeSeq n t ω).size
  · rw [cuttingTreeSeq_succ_of_two_le h]
    exact ((cuttingTreeSeq n t ω).size_cutStep_le _).trans (Nat.sub_le _ _)
  · rw [cuttingTreeSeq_succ_of_lt_two (lt_of_not_ge h)]

/-- Quantitative pathwise decay: `(cuttingTreeSeq n t ω).size ≤ max 1 (n - 2 * t)`. -/
theorem size_cuttingTreeSeq_le_max_one_sub (n t : ℕ) (ω : CutProcessSpace n) :
    (cuttingTreeSeq n t ω).size ≤ max 1 (n - 2 * t) := by
  induction t with
  | zero => simp only [cuttingTreeSeq_zero, CutTreeState.size_ofRecursiveTree]; omega
  | succ t ih =>
    by_cases h : 2 ≤ (cuttingTreeSeq n t ω).size
    · rw [cuttingTreeSeq_succ_of_two_le h]
      exact ((cuttingTreeSeq n t ω).size_cutStep_le _).trans (by omega)
    · rw [cuttingTreeSeq_succ_of_lt_two (lt_of_not_ge h)]; omega
/-- Pathwise halting by step `n - 1`. -/
theorem size_cuttingTreeSeq_pred_le_one (n : ℕ) (ω : CutProcessSpace n) :
    (cuttingTreeSeq n (n - 1) ω).size ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have h := size_cuttingTreeSeq_le_max_one_sub n (n - 1) ω; omega
/-- Pathwise halting by step `n`. -/
theorem size_cuttingTreeSeq_self_le_one (n : ℕ) (ω : CutProcessSpace n) :
    (cuttingTreeSeq n n ω).size ≤ 1 := by
  have h := size_cuttingTreeSeq_le_max_one_sub n n ω; omega

/-- Number of degree-biased cuts $K_n$ required to erase $T_n$, with $K_0 = K_1 = 0$. -/
noncomputable def deletionCuts (n : ℕ) (ω : CutProcessSpace n) : ℕ :=
  if n ≤ 1 then 0 else sInf {t : ℕ | 1 ≤ t ∧ (cuttingTreeSeq n t ω).size ∈ ({0, 1} : Set ℕ)}
lemma deletionCuts_def (n : ℕ) (ω : CutProcessSpace n) :
    deletionCuts n ω =
      if n ≤ 1 then 0 else sInf {t : ℕ | 1 ≤ t ∧ (cuttingTreeSeq n t ω).size ∈ ({0, 1} : Set ℕ)} :=
  by rfl
@[simp] lemma deletionCuts_zero (ω : CutProcessSpace 0) : deletionCuts 0 ω = 0 := by rfl
@[simp] lemma deletionCuts_one (ω : CutProcessSpace 1) : deletionCuts 1 ω = 0 := by rfl
lemma deletionCuts_of_le_one {n : ℕ} (hn : n ≤ 1) (ω : CutProcessSpace n) :
    deletionCuts n ω = 0 := by rw [deletionCuts_def]; simp [hn]

private lemma mem_zero_one_iff_le_one {k : ℕ} : k ∈ ({0, 1} : Set ℕ) ↔ k ≤ 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
private lemma nonempty_haltingSet {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    ({t : ℕ | 1 ≤ t ∧ (cuttingTreeSeq n t ω).size ∈ ({0, 1} : Set ℕ)}).Nonempty :=
  ⟨n - 1, by omega, mem_zero_one_iff_le_one.mpr (size_cuttingTreeSeq_pred_le_one n ω)⟩

/-- For `2 ≤ n`, `1 ≤ deletionCuts n ω` everywhere. -/
theorem one_le_deletionCuts {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    1 ≤ deletionCuts n ω := by
  have hn1 : ¬ n ≤ 1 := by omega
  rw [deletionCuts_def]; simp only [hn1, ↓reduceIte]
  exact (Nat.sInf_mem (nonempty_haltingSet hn ω)).1
/-- For `2 ≤ n`, `deletionCuts n ω ≤ n - 1` everywhere. -/
theorem deletionCuts_le_sub_one {n : ℕ} (hn : 2 ≤ n) (ω : CutProcessSpace n) :
    deletionCuts n ω ≤ n - 1 := by
  have hn1 : ¬ n ≤ 1 := by omega
  rw [deletionCuts_def]; simp only [hn1, ↓reduceIte]
  exact Nat.sInf_le ⟨by omega, mem_zero_one_iff_le_one.mpr (size_cuttingTreeSeq_pred_le_one n ω)⟩

/-- At the halting time `deletionCuts n ω`, the active tree has at most `1` vertex. -/
theorem size_cuttingTreeSeq_deletionCuts_le_one (n : ℕ) (ω : CutProcessSpace n) :
    (cuttingTreeSeq n (deletionCuts n ω) ω).size ≤ 1 := by
  by_cases hn : n ≤ 1
  · rw [deletionCuts_of_le_one hn, cuttingTreeSeq_zero, CutTreeState.size_ofRecursiveTree]; exact hn
  · have hmem := Nat.sInf_mem (nonempty_haltingSet (by omega) ω)
    have heq : deletionCuts n ω =
        sInf {t : ℕ | 1 ≤ t ∧ (cuttingTreeSeq n t ω).size ∈ ({0, 1} : Set ℕ)} := by
      rw [deletionCuts_def]; simp [hn]
    rw [heq]; exact mem_zero_one_iff_le_one.mp hmem.2

/-- For `2 ≤ n` and `1 ≤ k`, `deletionCuts n ω ≤ k` iff `(cuttingTreeSeq n k ω).size ≤ 1`. -/
theorem deletionCuts_le_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (ω : CutProcessSpace n) :
    deletionCuts n ω ≤ k ↔ (cuttingTreeSeq n k ω).size ≤ 1 := by
  refine ⟨fun hle ↦ (antitone_size_cuttingTreeSeq n ω hle).trans
    (size_cuttingTreeSeq_deletionCuts_le_one n ω), fun hsz ↦ ?_⟩
  have hn1 : ¬ n ≤ 1 := by omega
  rw [deletionCuts_def]; simp only [hn1, ↓reduceIte]
  exact Nat.sInf_le ⟨hk, mem_zero_one_iff_le_one.mpr hsz⟩
@[simp] theorem deletionCuts_two (ω : CutProcessSpace 2) : deletionCuts 2 ω = 1 :=
  le_antisymm (deletionCuts_le_sub_one (by decide) ω) (one_le_deletionCuts (by decide) ω)
@[simp] theorem deletionCuts_three (ω : CutProcessSpace 3) : deletionCuts 3 ω = 1 := by
  refine le_antisymm ((deletionCuts_le_iff (by decide) le_rfl ω).mpr ?_)
    (one_le_deletionCuts (by decide) ω)
  have h := size_cuttingTreeSeq_le_max_one_sub 3 1 ω; omega

/-- `deletionCuts n` ($K_n$) is measurable on `CutProcessSpace n`. -/
theorem measurable_deletionCuts (n : ℕ) : Measurable (deletionCuts n) := by
  by_cases hn : n ≤ 1
  · rw [show deletionCuts n = fun _ ↦ 0 from funext (deletionCuts_of_le_one hn)]
    exact measurable_const
  · have hn2 : 2 ≤ n := by omega
    have hle : ∀ m : ℕ, MeasurableSet {ω : CutProcessSpace n | deletionCuts n ω ≤ m} := fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [show {ω : CutProcessSpace n | deletionCuts n ω ≤ 0} = ∅ by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := one_le_deletionCuts hn2 ω; omega]
        exact MeasurableSet.empty
      · have hm1 : 1 ≤ m := by omega
        rw [show {ω : CutProcessSpace n | deletionCuts n ω ≤ m} =
            cuttingTreeSeq n m ⁻¹' {s : CutTreeState n | s.size ≤ 1} by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, deletionCuts_le_iff hn2 hm1]]
        exact measurable_cuttingTreeSeq n m MeasurableSet.of_discrete
    refine measurable_to_countable' fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [show deletionCuts n ⁻¹' ({0} : Set ℕ) = ∅ by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        have := one_le_deletionCuts hn2 ω; omega]
      exact MeasurableSet.empty
    · rw [show deletionCuts n ⁻¹' ({k} : Set ℕ) =
          {ω | deletionCuts n ω ≤ k} \ {ω | deletionCuts n ω ≤ k - 1} by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_ofPred_eq]; omega]
      exact (hle k).diff (hle (k - 1))

/-! ### 4. Harmonic Jump Distribution and Barrier Walk Jump Count -/

/-- Point mass $p_k = \mathbf{P}(\zeta = k) = H_{k-1} / (k (k + 1))$ ($0$ for $k < 2$). -/
noncomputable def harmonicJumpMass (k : ℕ) : ℝ :=
  if 2 ≤ k then (harmonic (k - 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0
lemma harmonicJumpMass_def (k : ℕ) : harmonicJumpMass k =
    if 2 ≤ k then (harmonic (k - 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) else 0 := by rfl
@[simp] lemma harmonicJumpMass_zero : harmonicJumpMass 0 = 0 := by simp [harmonicJumpMass_def]
@[simp] lemma harmonicJumpMass_one : harmonicJumpMass 1 = 0 := by simp [harmonicJumpMass_def]
lemma harmonicJumpMass_of_lt_two {k : ℕ} (hk : k < 2) : harmonicJumpMass k = 0 := by
  simp [harmonicJumpMass_def, not_le_of_gt hk]
lemma harmonicJumpMass_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    harmonicJumpMass k = (harmonic (k - 1) : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  simp [harmonicJumpMass_def, hk]
theorem harmonicJumpMass_nonneg (k : ℕ) : 0 ≤ harmonicJumpMass k := by
  by_cases hk : 2 ≤ k
  · rw [harmonicJumpMass_of_two_le hk]
    have hharm : (0 : ℝ) ≤ (harmonic (k - 1) : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]; exact Finset.sum_nonneg fun i _ ↦ by positivity
    positivity
  · rw [harmonicJumpMass_of_lt_two (lt_of_not_ge hk)]

/-- Telescopic sum $\sum_{k = i + 1}^n \frac{1}{k (k + 1)} = \frac{1}{i + 1} - \frac{1}{n + 1}$. -/
theorem sum_inv_mul_succ_Icc {i n : ℕ} (hin : i ≤ n) :
    ∑ k ∈ Finset.Icc (i + 1) n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      1 / ((i : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hin; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hin with rfl | hlt
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega), ih (Nat.le_of_lt_succ hlt)]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℝ) + 1 + 1) ≠ 0 := by positivity
      push_cast; field_simp; ring

/-- Cumulative sum of `harmonicJumpMass` (`2 ≤ n`): $1 - \frac{1}{n} - \frac{H_{n - 1}}{n + 1}$. -/
theorem sum_harmonicJumpMass_Icc {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, harmonicJumpMass k =
      1 - 1 / (n : ℝ) - (harmonic (n - 1) : ℝ) / ((n : ℝ) + 1) := by
  have hexpand : ∑ k ∈ Finset.Icc 2 n, harmonicJumpMass k =
      ∑ k ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 1 (k - 1),
        (1 : ℝ) / (i : ℝ) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [harmonicJumpMass_of_two_le (Finset.mem_Icc.mp hk).1, harmonic_eq_sum_Icc, Rat.cast_sum,
        div_eq_mul_one_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]
  have hswap : (∑ k ∈ Finset.Icc 2 n, ∑ i ∈ Finset.Icc 1 (k - 1),
        (1 : ℝ) / (i : ℝ) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)))) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.Icc (i + 1) n,
        (1 : ℝ) / (i : ℝ) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨k, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; cases h; rfl
    · rintro ⟨i, k⟩ hp; refine ⟨⟨k, i⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega
  have hinner : ∑ i ∈ Finset.Icc 1 (n - 1), ∑ k ∈ Finset.Icc (i + 1) n,
        (1 : ℝ) / (i : ℝ) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1))) =
      (∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((i : ℝ) * ((i : ℝ) + 1))) -
        (∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (i : ℝ)) / ((n : ℝ) + 1) := by
    conv_rhs => rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := by have := (Finset.mem_Icc.mp hi).2; omega
    rw [← Finset.mul_sum, sum_inv_mul_succ_Icc hin, mul_sub, one_div_mul_one_div,
      div_eq_mul_one_div ((1 : ℝ) / (i : ℝ))]
  have hn_sub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega)
  have hfirst : ∑ k ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      1 - 1 / (n : ℝ) := by
    simpa [hn_sub] using sum_inv_mul_succ_Icc (i := 0) (n := n - 1) (Nat.zero_le _)
  have hharm : (harmonic (n - 1) : ℝ) = ∑ i ∈ Finset.Icc 1 (n - 1), (1 : ℝ) / (i : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]
  rw [hexpand, hswap, hinner, hfirst, hharm]

private lemma tendsto_harmonic_sub_one_div_succ :
    Tendsto (fun n : ℕ ↦ (harmonic (n - 1) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 + Real.log (n : ℝ)) / (n : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnonneg : 0 ≤ (harmonic (n - 1) : ℝ) / ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (harmonic (n - 1) : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity
      positivity
    rw [Real.norm_of_nonneg hnonneg]
    have h1 : (harmonic (n - 1) : ℝ) ≤ 1 + Real.log ((n - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (n - 1)
    have hlog : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n - 1))
        (by exact_mod_cast (by omega : n - 1 ≤ n))
    have h1log : 0 ≤ 1 + Real.log (n : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n); linarith
    exact (div_le_div_of_nonneg_right (h1.trans (by linarith)) (by positivity)).trans
      (div_le_div_of_nonneg_left h1log (by positivity) (by linarith))
  · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa [add_div] using h1.add (hreal.comp tendsto_natCast_atTop_atTop)

/-- The real point masses `harmonicJumpMass k` sum to `1`. -/
theorem hasSum_harmonicJumpMass_real : HasSum harmonicJumpMass 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg harmonicJumpMass_nonneg, ← tendsto_add_atTop_iff_nat 1]
  have heq : (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), harmonicJumpMass i) =ᶠ[atTop]
      fun n : ℕ ↦ 1 - 1 / (n : ℝ) - (harmonic (n - 1) : ℝ) / ((n : ℝ) + 1) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h0 : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      harmonicJumpMass_zero, harmonicJumpMass_one, zero_add, zero_add,
      sum_harmonicJumpMass_Icc hn]
  rw [tendsto_congr' heq]
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hinv).sub tendsto_harmonic_sub_one_div_succ

/-- The `ℝ≥0∞`-valued harmonic jump masses sum to `1`, defining a valid `PMF ℕ`. -/
theorem hasSum_harmonicJumpMass :
    HasSum (fun k : ℕ ↦ ENNReal.ofReal (harmonicJumpMass k)) 1 := by
  let g : ℕ → ℝ≥0 := fun k ↦ ⟨harmonicJumpMass k, harmonicJumpMass_nonneg k⟩
  have henn : HasSum (fun k : ℕ ↦ (g k : ℝ≥0∞)) (1 : ℝ≥0∞) :=
    ENNReal.hasSum_coe.mpr (NNReal.hasSum_coe.mp hasSum_harmonicJumpMass_real)
  refine henn.congr_fun fun k ↦ ?_
  rw [ENNReal.ofReal]; congr 1; ext; exact Real.coe_toNNReal _ (harmonicJumpMass_nonneg k)

/-- Probability mass function of $\zeta$ on `ℕ`. -/
noncomputable def harmonicJumpPMF : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal (harmonicJumpMass k), hasSum_harmonicJumpMass⟩
@[simp] lemma harmonicJumpPMF_apply (k : ℕ) :
    harmonicJumpPMF k = ENNReal.ofReal (harmonicJumpMass k) := by rfl
/-- Probability measure on `ℕ` of $\zeta$. -/
noncomputable def harmonicJumpMeasure : Measure ℕ := harmonicJumpPMF.toMeasure
lemma harmonicJumpMeasure_def : harmonicJumpMeasure = harmonicJumpPMF.toMeasure := by rfl
instance instIsProbabilityMeasureHarmonicJumpMeasure :
    IsProbabilityMeasure harmonicJumpMeasure := by rw [harmonicJumpMeasure_def]; infer_instance
@[simp] theorem harmonicJumpMeasure_real_singleton (k : ℕ) :
    harmonicJumpMeasure.real {k} = harmonicJumpMass k := by
  rw [Measure.real, harmonicJumpMeasure_def,
    harmonicJumpPMF.toMeasure_apply_singleton k (measurableSet_singleton k),
    harmonicJumpPMF_apply, ENNReal.toReal_ofReal (harmonicJumpMass_nonneg k)]

/-- Cumulative distribution of `harmonicJumpMeasure` on `Set.Iic n` (`2 ≤ n`). -/
theorem harmonicJumpMeasure_real_Iic {n : ℕ} (hn : 2 ≤ n) :
    harmonicJumpMeasure.real (Set.Iic n) =
      1 - 1 / (n : ℝ) - (harmonic (n - 1) : ℝ) / ((n : ℝ) + 1) := by
  have hiic : (Set.Iic n : Set ℕ) = (Finset.range (n + 1) : Set ℕ) := by ext k; simp
  rw [Measure.real, harmonicJumpMeasure_def, hiic, PMF.toMeasure_apply_finset, ENNReal.toReal_sum]
  · have hsum : ∑ x ∈ Finset.range (n + 1), (harmonicJumpPMF x).toReal =
        ∑ x ∈ Finset.range (n + 1), harmonicJumpMass x :=
      Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_ofReal (harmonicJumpMass_nonneg x)
    have h0 : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsum, h0, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      harmonicJumpMass_zero, harmonicJumpMass_one, zero_add, zero_add,
      sum_harmonicJumpMass_Icc hn]
  · exact fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Canonical trajectory space `ℕ → ℕ` for $(\zeta_i)_{i \ge 0}$. -/
abbrev HarmonicWalkSpace : Type := ℕ → ℕ
/-- Product probability measure on `HarmonicWalkSpace` with i.i.d. `harmonicJumpMeasure` steps. -/
noncomputable def harmonicWalkMeasure : Measure HarmonicWalkSpace :=
  Measure.infinitePi fun _ : ℕ ↦ harmonicJumpMeasure
lemma harmonicWalkMeasure_def :
    harmonicWalkMeasure = Measure.infinitePi fun _ : ℕ ↦ harmonicJumpMeasure := by rfl
instance instIsProbabilityMeasureHarmonicWalkMeasure :
    IsProbabilityMeasure harmonicWalkMeasure := by rw [harmonicWalkMeasure_def]; infer_instance

/-- Coordinate step variable $\zeta_i(\omega) = \omega(i)$ on `HarmonicWalkSpace`. -/
def harmonicWalkStep (i : ℕ) (ω : HarmonicWalkSpace) : ℕ := ω i
@[simp] lemma harmonicWalkStep_apply (i : ℕ) (ω : HarmonicWalkSpace) :
    harmonicWalkStep i ω = ω i := by rfl
@[fun_prop] theorem measurable_harmonicWalkStep (i : ℕ) : Measurable (harmonicWalkStep i) :=
  measurable_pi_apply i
/-- Coordinate steps `harmonicWalkStep i` are mutually independent under `harmonicWalkMeasure`. -/
theorem iIndepFun_harmonicWalkStep : iIndepFun harmonicWalkStep harmonicWalkMeasure := by
  rw [harmonicWalkMeasure_def]; exact ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
/-- Each step `harmonicWalkStep i` has law `harmonicJumpMeasure`. -/
theorem map_harmonicWalkStep (i : ℕ) :
    harmonicWalkMeasure.map (harmonicWalkStep i) = harmonicJumpMeasure := by
  rw [harmonicWalkMeasure_def]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ harmonicJumpMeasure) i
/-- Every `harmonicWalkStep i` is identically distributed with `harmonicWalkStep 0`. -/
theorem identDistrib_harmonicWalkStep (i : ℕ) :
    IdentDistrib (harmonicWalkStep i) (harmonicWalkStep 0)
      harmonicWalkMeasure harmonicWalkMeasure :=
  ⟨(measurable_harmonicWalkStep i).aemeasurable, (measurable_harmonicWalkStep 0).aemeasurable,
    (map_harmonicWalkStep i).trans (map_harmonicWalkStep 0).symm⟩

/-- Almost surely under `harmonicWalkMeasure`, `2 ≤ harmonicWalkStep 0 ω`. -/
theorem ae_two_le_harmonicWalkStep_zero :
    ∀ᵐ ω ∂harmonicWalkMeasure, 2 ≤ harmonicWalkStep 0 ω := by
  rw [ae_iff]
  have hset : {ω : HarmonicWalkSpace | ¬ 2 ≤ harmonicWalkStep 0 ω} =
      harmonicWalkStep 0 ⁻¹' ({0, 1} : Finset ℕ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, harmonicWalkStep_apply]; omega
  rw [hset, ← Measure.map_apply (measurable_harmonicWalkStep 0) MeasurableSet.of_discrete,
    map_harmonicWalkStep 0, harmonicJumpMeasure_def, PMF.toMeasure_apply_finset]; simp
/-- Almost surely under `harmonicWalkMeasure`, `1 ≤ harmonicWalkStep 0 ω`. -/
theorem ae_one_le_harmonicWalkStep_zero :
    ∀ᵐ ω ∂harmonicWalkMeasure, 1 ≤ harmonicWalkStep 0 ω :=
  ae_two_le_harmonicWalkStep_zero.mono fun _ h ↦ by omega

/-- Partial sum $S_k(\omega)$ via `ProbabilityTheory.stepPartialSum`. -/
def harmonicPartialSum (k : ℕ) (ω : HarmonicWalkSpace) : ℕ :=
  ProbabilityTheory.stepPartialSum harmonicWalkStep k ω
lemma harmonicPartialSum_def (k : ℕ) (ω : HarmonicWalkSpace) :
    harmonicPartialSum k ω = ProbabilityTheory.stepPartialSum harmonicWalkStep k ω := by rfl
@[simp] lemma harmonicPartialSum_zero (ω : HarmonicWalkSpace) : harmonicPartialSum 0 ω = 0 := by
  simp [harmonicPartialSum_def]
@[simp] lemma harmonicPartialSum_succ (k : ℕ) (ω : HarmonicWalkSpace) :
    harmonicPartialSum (k + 1) ω = harmonicPartialSum k ω + harmonicWalkStep k ω := by
  simp [harmonicPartialSum_def]

/-- First passage time $N_n(\omega)$ via `ProbabilityTheory.walkExceedTime`. -/
noncomputable def harmonicExceedTime (n : ℕ) (ω : HarmonicWalkSpace) : ℕ :=
  ProbabilityTheory.walkExceedTime harmonicWalkStep n ω
lemma harmonicExceedTime_def (n : ℕ) (ω : HarmonicWalkSpace) :
    harmonicExceedTime n ω = ProbabilityTheory.walkExceedTime harmonicWalkStep n ω := by rfl
theorem measurable_harmonicExceedTime (n : ℕ) : Measurable (harmonicExceedTime n) :=
  ProbabilityTheory.measurable_walkExceedTime measurable_harmonicWalkStep n
theorem integrable_harmonicExceedTime (n : ℕ) :
    Integrable (fun ω ↦ (harmonicExceedTime n ω : ℝ)) harmonicWalkMeasure :=
  ProbabilityTheory.integrable_walkExceedTime measurable_harmonicWalkStep
    identDistrib_harmonicWalkStep ae_one_le_harmonicWalkStep_zero n

/-- Harmonic random walk $R^{(n)}_i(\omega)$ via `ProbabilityTheory.barrierWalk`. -/
def harmonicBarrierWalk (n i : ℕ) (ω : HarmonicWalkSpace) : ℕ :=
  ProbabilityTheory.barrierWalk harmonicWalkStep n i ω
lemma harmonicBarrierWalk_def (n i : ℕ) (ω : HarmonicWalkSpace) :
    harmonicBarrierWalk n i ω = ProbabilityTheory.barrierWalk harmonicWalkStep n i ω := by rfl
@[simp] lemma harmonicBarrierWalk_zero (n : ℕ) (ω : HarmonicWalkSpace) :
    harmonicBarrierWalk n 0 ω = 0 := by simp [harmonicBarrierWalk_def]

/-- Number of jumps $J_n(\omega)$ of the harmonic barrier walk at `n + 1` via
`ProbabilityTheory.barrierJumpCount`. -/
noncomputable def harmonicBarrierJumps (n : ℕ) (ω : HarmonicWalkSpace) : ℕ :=
  ProbabilityTheory.barrierJumpCount harmonicWalkStep (n + 1) ω
lemma harmonicBarrierJumps_def (n : ℕ) (ω : HarmonicWalkSpace) :
    harmonicBarrierJumps n ω =
      ProbabilityTheory.barrierJumpCount harmonicWalkStep (n + 1) ω := by rfl
theorem measurable_harmonicBarrierJumps (n : ℕ) : Measurable (harmonicBarrierJumps n) :=
  ProbabilityTheory.measurable_barrierJumpCount measurable_harmonicWalkStep (n + 1)
theorem integrable_harmonicBarrierJumps (n : ℕ) :
    Integrable (fun ω ↦ (harmonicBarrierJumps n ω : ℝ)) harmonicWalkMeasure :=
  ProbabilityTheory.integrable_barrierJumpCount measurable_harmonicWalkStep
    identDistrib_harmonicWalkStep ae_one_le_harmonicWalkStep_zero (n + 1)

end Papers.arxiv_2408_05168
