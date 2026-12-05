module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paired Digraphs and Exact-Arithmetic Circulation LP Solver

This module formalizes the circulation linear program of Section 3 of Chan, He, and Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322`), together with an exact-arithmetic
polynomial-step solver built on `Cslib.Algorithms.Ellipsoid`:

- `PairedDigraph`, `PairedDigraph.div`, `PairedDigraph.IsCirculation`, `PairedDigraph.IsLPFeasible`,
  `PairedDigraph.IsAntisymmWinding`: directed graphs with reverse-edge involution `rev`, flow
  conservation, and antisymmetric winding constraints.
- `PairedDigraph.IsDirectedWalk`, `walkFlow`, `PairedDigraph.div_walkFlow`: directed walks and their
  unit edge-flow indicators.
- `PairedDigraph.solveCirculationLP` and `PairedDigraph.solveCirculationLP_spec`: exact-arithmetic
  polynomial-step (`O(|E|^2 (log (|E| + |V|))^2)` ellipsoid steps) solver that reduces threshold
  feasibility to a full-dimensional `ε`-relaxed polytope, solves it via
  `Cslib.Algorithms.Ellipsoid.run`, repairs tiny divergence imbalances along spanning-forest paths,
  eliminates tiny negative weights symmetrically using `rev`, and applies doubling search to obtain
  an exact nonnegative feasible circulation of cost at most `4 * OPT_LP + 4`.
-/

public section

namespace Papers.arxiv_2402_17322

open Finset Matrix

/-! ### Paired directed graphs and circulation linear program -/

/-- A directed graph whose edges come in opposite-direction pairs `e` and `rev e`. -/
structure PairedDigraph (V E : Type*) where
  /-- Source vertex of a directed edge. -/
  src : E → V
  /-- Target vertex of a directed edge. -/
  dst : E → V
  /-- Reverse-edge involution. -/
  rev : E ≃ E
  /-- Reversing twice is the identity. -/
  rev_rev : ∀ e, rev (rev e) = e
  /-- Every edge is distinct from its reverse. -/
  rev_ne : ∀ e, rev e ≠ e
  /-- The source of the reverse edge is the target of the edge. -/
  src_rev : ∀ e, src (rev e) = dst e
  /-- The target of the reverse edge is the source of the edge. -/
  dst_rev : ∀ e, dst (rev e) = src e

/-- Flow placing weight `c` along every edge occurrence in a list of edges `P`. -/
def walkFlow {E : Type*} [DecidableEq E] (P : List E) (c : ℝ) : E → ℝ :=
  fun e ↦ c * (P.count e : ℝ)

/-- Evaluation formula for `walkFlow`. -/
theorem walkFlow_apply {E : Type*} [DecidableEq E] (P : List E) (c : ℝ) (e : E) :
    walkFlow P c e = c * (P.count e : ℝ) := by
  rfl

namespace PairedDigraph

section BasicDiv

variable {V E Q : Type*}

/-- Net outflow minus inflow of a flow `x : E → ℝ` at vertex `u`. -/
def div [DecidableEq V] [Fintype E] (G : PairedDigraph V E) (x : E → ℝ) (u : V) : ℝ :=
  (∑ e : E with G.src e = u, x e) - ∑ e : E with G.dst e = u, x e

/-- Divergence is additive in `x`. -/
theorem div_add [DecidableEq V] [Fintype E] (G : PairedDigraph V E) (x y : E → ℝ) (u : V) :
    G.div (x + y) u = G.div x u + G.div y u := by
  simp only [div, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- Divergence is homogeneous in `x`. -/
theorem div_smul [DecidableEq V] [Fintype E] (G : PairedDigraph V E) (c : ℝ) (x : E → ℝ) (u : V) :
    G.div (c • x) u = c * G.div x u := by
  simp only [div, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Divergence of the zero flow vanishes. -/
@[simp]
theorem div_zero [DecidableEq V] [Fintype E] (G : PairedDigraph V E) (u : V) : G.div 0 u = 0 := by
  simp [div]

/-- Divergence of a finite sum of flows is the sum of their divergences. -/
theorem div_sum [DecidableEq V] [Fintype E] (G : PairedDigraph V E) {ι : Type*}
    (s : Finset ι) (f : ι → E → ℝ) (u : V) :
    G.div (∑ i ∈ s, f i) u = ∑ i ∈ s, G.div (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, G.div_add, ih]

/-- Divergence indicator vector in `{-1, 0, 1}`. -/
def divVec [DecidableEq V] (G : PairedDigraph V E) (u : V) : E → ℝ :=
  fun e ↦ (if G.src e = u then (1 : ℝ) else 0) - if G.dst e = u then 1 else 0

theorem divVec_apply [DecidableEq V] (G : PairedDigraph V E) (u : V) (e : E) :
    G.divVec u e = (if G.src e = u then (1 : ℝ) else 0) - if G.dst e = u then 1 else 0 := by
  rfl

theorem div_eq_dotProduct [DecidableEq V] [Fintype E] (G : PairedDigraph V E) (x : E → ℝ) (u : V) :
    G.div x u = G.divVec u ⬝ᵥ x := by
  simp only [div, divVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Adding a symmetric weight `s e = s (rev e)` leaves divergence unchanged. -/
theorem div_eq_zero_of_rev_symm [DecidableEq V] [Fintype E] (G : PairedDigraph V E)
    {s : E → ℝ} (hs : ∀ e, s (G.rev e) = s e) (u : V) : G.div s u = 0 := by
  rw [div, sub_eq_zero]
  refine Finset.sum_bij (fun e _ ↦ G.rev e) ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [G.dst_rev, he]
  · intro e₁ _ e₂ _ h
    exact G.rev.injective h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    refine ⟨G.rev e, ?_, G.rev_rev e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, G.src_rev, he]
  · intro e _
    exact (hs e).symm

/-- Total divergence over any vertex subset equals boundary outflow minus inflow. -/
theorem sum_div_eq_cut [DecidableEq V] [Fintype E] (G : PairedDigraph V E)
    (x : E → ℝ) (S : Finset V) :
    ∑ u ∈ S, G.div x u =
      (∑ e : E with G.src e ∈ S ∧ G.dst e ∉ S, x e) -
        ∑ e : E with G.src e ∉ S ∧ G.dst e ∈ S, x e := by
  have hsrc : ∑ u ∈ S, ∑ e : E with G.src e = u, x e = ∑ e : E with G.src e ∈ S, x e := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : G.src e ∈ S
    · rw [ite_eq_left h, Finset.sum_eq_single (G.src e)]
      · simp
      · intro u _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hn; exact absurd h hn
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun u hu ↦
        ite_eq_right (show G.src e ≠ u from fun heq ↦ h (heq ▸ hu))
  have hdst : ∑ u ∈ S, ∑ e : E with G.dst e = u, x e = ∑ e : E with G.dst e ∈ S, x e := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : G.dst e ∈ S
    · rw [ite_eq_left h, Finset.sum_eq_single (G.dst e)]
      · simp
      · intro u _ hne; exact ite_eq_right (Ne.symm hne)
      · intro hn; exact absurd h hn
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun u hu ↦
        ite_eq_right (show G.dst e ≠ u from fun heq ↦ h (heq ▸ hu))
  simp_rw [div, Finset.sum_sub_distrib, hsrc, hdst]
  have hsplit_src : ∑ e : E with G.src e ∈ S, x e =
      (∑ e : E with G.src e ∈ S ∧ G.dst e ∈ S, x e) +
        ∑ e : E with G.src e ∈ S ∧ G.dst e ∉ S, x e := by
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;> simp [hs, hd]
  have hsplit_dst : ∑ e : E with G.dst e ∈ S, x e =
      (∑ e : E with G.src e ∈ S ∧ G.dst e ∈ S, x e) +
        ∑ e : E with G.src e ∉ S ∧ G.dst e ∈ S, x e := by
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hs : G.src e ∈ S <;> by_cases hd : G.dst e ∈ S <;> simp [hs, hd]
  linarith

/-- A nonnegative circulation on `G`. -/
def IsCirculation [DecidableEq V] [Fintype E] (G : PairedDigraph V E) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ u, G.div x u = 0

theorem isCirculation_iff [DecidableEq V] [Fintype E] {G : PairedDigraph V E} {x : E → ℝ} :
    G.IsCirculation x ↔ (∀ e, 0 ≤ x e) ∧ ∀ u, G.div x u = 0 := Iff.rfl

/-- Feasibility for the Section 3 circulation LP with winding matrix `wind : Q → E → ℤ`. -/
def IsLPFeasible [DecidableEq V] [Fintype E] (G : PairedDigraph V E)
    (wind : Q → E → ℤ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ u, G.div x u = 0) ∧
    ∀ q, (1 : ℝ) ≤ ∑ e : E, (wind q e : ℝ) * x e

theorem isLPFeasible_iff [DecidableEq V] [Fintype E] {G : PairedDigraph V E}
    {wind : Q → E → ℤ} {x : E → ℝ} :
    G.IsLPFeasible wind x ↔
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ (∀ u, G.div x u = 0) ∧
        ∀ q, (1 : ℝ) ≤ ∑ e : E, (wind q e : ℝ) * x e := Iff.rfl

/-- Winding constraint antisymmetry and `{-1, 0, 1}` bound. -/
structure IsAntisymmWinding (G : PairedDigraph V E) (wind : Q → E → ℤ) : Prop where
  /-- Reversing an edge negates its winding contribution. -/
  rev_neg : ∀ q e, wind q (G.rev e) = -wind q e
  /-- Every edge contributes at most `1` in magnitude to any ray crossing. -/
  abs_le_one : ∀ q e, |wind q e| ≤ 1

/-- Adding a `rev`-symmetric vector leaves every antisymmetric winding sum unchanged. -/
theorem sum_wind_eq_zero_of_rev_symm [Fintype E] (G : PairedDigraph V E)
    {wind : Q → E → ℤ} (hw : G.IsAntisymmWinding wind)
    {s : E → ℝ} (hs : ∀ e, s (G.rev e) = s e) (q : Q) :
    ∑ e : E, (wind q e : ℝ) * s e = 0 := by
  have hneg : ∑ e : E, (wind q e : ℝ) * s e = -(∑ e : E, (wind q e : ℝ) * s e) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv G.rev _ _ fun e ↦ ?_
    rw [hw.rev_neg q e, hs e]
    push_cast
    ring
  linarith

/-! ### Directed walks and edge-flow indicators -/

/-- A list of edges `P` forms a directed walk in `G` from `u` to `v`. -/
inductive IsDirectedWalk (G : PairedDigraph V E) : V → V → List E → Prop
  | nil (u : V) : IsDirectedWalk G u u []
  | cons {u v : V} {e : E} {es : List E} (hsrc : G.src e = u)
      (htail : IsDirectedWalk G (G.dst e) v es) : IsDirectedWalk G u v (e :: es)

theorem div_walkFlow [DecidableEq V] [Fintype E] [DecidableEq E] (G : PairedDigraph V E)
    {u v : V} {P : List E} (hP : G.IsDirectedWalk u v P) (c : ℝ) (w : V) :
    G.div (walkFlow P c) w = (if u = w then c else 0) - if v = w then c else 0 := by
  induction hP with
  | nil u =>
    have h0 : walkFlow ([] : List E) c = 0 := by ext e; simp [walkFlow]
    rw [h0, G.div_zero, sub_self]
  | @cons u v e es hsrc htail ih =>
    have hadd : walkFlow (e :: es) c = Pi.single e c + walkFlow es c := by
      ext e'
      simp only [walkFlow, Pi.add_apply, List.count_cons, Pi.single_apply, beq_iff_eq]
      by_cases h : e' = e
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    have hsingle : G.div (Pi.single e c) w =
        (if G.src e = w then c else 0) - if G.dst e = w then c else 0 := by
      simp only [div]
      have h1 : (∑ e' : E with G.src e' = w, Pi.single e c e') =
          if G.src e = w then c else 0 := by
        rw [Finset.sum_filter, Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ e) hn
      have h2 : (∑ e' : E with G.dst e' = w, Pi.single e c e') =
          if G.dst e = w then c else 0 := by
        rw [Finset.sum_filter, Finset.sum_eq_single e]
        · simp
        · intro e' _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ e) hn
      rw [h1, h2]
    rw [hadd, G.div_add, hsingle, ih, hsrc]
    ring

theorem walk_append {G : PairedDigraph V E} {a b c : V} {L₁ L₂ : List E}
    (h1 : G.IsDirectedWalk a b L₁) (h2 : G.IsDirectedWalk b c L₂) :
    G.IsDirectedWalk a c (L₁ ++ L₂) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hsrc _ ih => exact IsDirectedWalk.cons hsrc (ih h2)

theorem walk_split {G : PairedDigraph V E} {a c : V} {L₁ L₂ : List E}
    (hw : G.IsDirectedWalk a c (L₁ ++ L₂)) :
    ∃ b : V, G.IsDirectedWalk a b L₁ ∧ G.IsDirectedWalk b c L₂ := by
  induction L₁ generalizing a with
  | nil => exact ⟨a, IsDirectedWalk.nil a, by simpa using hw⟩
  | cons e es ih =>
    cases hw with
    | cons hsrc htail =>
      obtain ⟨b, h1, h2⟩ := ih htail
      exact ⟨b, IsDirectedWalk.cons hsrc h1, h2⟩

end BasicDiv

/-! ### Exact-arithmetic polynomial-step Ellipsoid LP solver -/

section EllipsoidSolver

variable {V E Q : Type*}

/-- Perturbation tolerance `ε = 1 / (4 (|E| + 1) (|V| + 1))` for full-dimensional LP relaxation. -/
noncomputable def relaxEps (V E : Type*) [Fintype V] [Fintype E] : ℝ :=
  1 / (4 * ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1))

theorem relaxEps_pos (V E : Type*) [Fintype V] [Fintype E] : 0 < relaxEps V E := by
  unfold relaxEps
  positivity

theorem relaxEps_le_quarter (V E : Type*) [Fintype V] [Fintype E] : relaxEps V E ≤ 1 / 4 := by
  unfold relaxEps
  have hE : (1 : ℝ) ≤ (Fintype.card E : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
  have hV : (1 : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hden : (4 : ℝ) ≤ 4 * ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) := by
    nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hden

/-- The `ε`-relaxed circulation polytope at objective threshold `t`. -/
noncomputable def relaxedPolytope [Fintype V] [DecidableEq V] [Fintype E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) (t : ℝ) : Set (E → ℝ) :=
  { x | (∀ e, -relaxEps V E ≤ x e ∧ x e ≤ 1 + relaxEps V E) ∧
        (∀ u, |G.div x u| ≤ relaxEps V E) ∧
        (∀ q, 1 - relaxEps V E ≤ ∑ e : E, (wind q e : ℝ) * x e) ∧
        ∑ e : E, x e ≤ t + relaxEps V E }

/-- Strong separation oracle for `relaxedPolytope G wind t`. -/
noncomputable def sepOracle [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) (t : ℝ) (z : E → ℝ) : Option (E → ℝ) := by
  classical
  exact if h1 : ∃ e : E, z e < -relaxEps V E then
    some (-Pi.single (Classical.choose h1) (1 : ℝ))
  else if h2 : ∃ e : E, 1 + relaxEps V E < z e then
    some (Pi.single (Classical.choose h2) (1 : ℝ))
  else if h3 : ∃ u : V, relaxEps V E < G.div z u then
    some (G.divVec (Classical.choose h3))
  else if h4 : ∃ u : V, G.div z u < -relaxEps V E then
    some (-G.divVec (Classical.choose h4))
  else if h5 : ∃ q : Q, ∑ e : E, (wind q e : ℝ) * z e < 1 - relaxEps V E then
    if ∃ e : E, wind (Classical.choose h5) e ≠ 0 then
      some (fun e ↦ -(wind (Classical.choose h5) e : ℝ))
    else
      some (fun _ ↦ 1)
  else if t + relaxEps V E < ∑ e : E, z e then
    some (fun _ ↦ 1)
  else
    none

/-- Verification of the `Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle` contract. -/
theorem isStrongSeparationOracle_sepOracle [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty E] (G : PairedDigraph V E) (wind : Q → E → ℤ) (t : ℝ) :
    Cslib.Algorithms.Ellipsoid.IsStrongSeparationOracle
      (G.relaxedPolytope wind t) (G.sepOracle wind t) := by
  classical
  have hε_pos : 0 < relaxEps V E := relaxEps_pos V E
  have hε_lt : relaxEps V E < 1 := lt_of_le_of_lt (relaxEps_le_quarter V E) (by norm_num)
  have hconst_ne : (fun _ : E ↦ (1 : ℝ)) ≠ 0 := by
    obtain ⟨e₀⟩ := ‹Nonempty E›
    intro h
    have := congrFun h e₀
    norm_num at this
  refine ⟨?_, ?_, ?_⟩
  · intro z hnone
    unfold sepOracle at hnone
    split_ifs at hnone with h1 h2 h3 h4 h5 h5' h6
    push Not at h1 h2 h3 h4 h5 h6
    exact ⟨fun e ↦ ⟨h1 e, h2 e⟩, fun u ↦ abs_le.mpr ⟨h4 u, h3 u⟩, h5, h6⟩
  · intro z a hsome
    unfold sepOracle at hsome
    split_ifs at hsome with h1 h2 h3 h4 h5 h5' h6
    · injection hsome with ha; subst ha
      intro h0
      have := congrFun h0 (Classical.choose h1)
      simp at this
    · injection hsome with ha; subst ha
      intro h0
      have := congrFun h0 (Classical.choose h2)
      simp at this
    · injection hsome with ha; subst ha
      intro h0
      have hgt := Classical.choose_spec h3
      rw [G.div_eq_dotProduct, h0, zero_dotProduct] at hgt
      linarith
    · injection hsome with ha; subst ha
      intro h0
      have hlt := Classical.choose_spec h4
      have hdv0 : G.divVec (Classical.choose h4) = 0 := neg_eq_zero.mp h0
      rw [G.div_eq_dotProduct, hdv0, zero_dotProduct] at hlt
      linarith
    · injection hsome with ha; subst ha
      obtain ⟨e, he⟩ := h5'
      intro h0
      have := congrFun h0 e
      simp only [Pi.zero_apply, neg_eq_zero, Int.cast_eq_zero] at this
      exact he this
    · injection hsome with ha; subst ha
      exact hconst_ne
    · injection hsome with ha; subst ha
      exact hconst_ne
  · intro z a hsome x hx
    unfold sepOracle at hsome
    split_ifs at hsome with h1 h2 h3 h4 h5 h5' h6
    · injection hsome with ha; subst ha
      have hlt := Classical.choose_spec h1
      have hge := (hx.1 (Classical.choose h1)).1
      simp only [dotProduct, Pi.neg_apply, Pi.single_apply, neg_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (Classical.choose h1), Finset.sum_eq_single (Classical.choose h1)]
      · simp; linarith
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · injection hsome with ha; subst ha
      have hgt := Classical.choose_spec h2
      have hle := (hx.1 (Classical.choose h2)).2
      simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single (Classical.choose h2), Finset.sum_eq_single (Classical.choose h2)]
      · simp; linarith
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro e _ hne; simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · injection hsome with ha; subst ha
      have hgt := Classical.choose_spec h3
      have hle := (abs_le.mp (hx.2.1 (Classical.choose h3))).2
      rw [← G.div_eq_dotProduct, ← G.div_eq_dotProduct]
      linarith
    · injection hsome with ha; subst ha
      have hlt := Classical.choose_spec h4
      have hge := (abs_le.mp (hx.2.1 (Classical.choose h4))).1
      rw [neg_dotProduct, neg_dotProduct, ← G.div_eq_dotProduct, ← G.div_eq_dotProduct]
      linarith
    · injection hsome with ha; subst ha
      have hlt := Classical.choose_spec h5
      have hge := hx.2.2.1 (Classical.choose h5)
      simp only [dotProduct, neg_mul, Finset.sum_neg_distrib]
      linarith
    · push Not at h5'
      have hge := hx.2.2.1 (Classical.choose h5)
      simp only [h5', Int.cast_zero, zero_mul, Finset.sum_const_zero] at hge
      linarith
    · injection hsome with ha; subst ha
      have hle := hx.2.2.2
      simp only [dotProduct, one_mul]
      linarith

/-- Polynomial step-count bound for a single ellipsoid feasibility test:
`O(|E|^2 log (|E| + |V|))`. -/
def ellipsoidSteps (V E : Type*) [Fintype V] [Fintype E] : ℕ :=
  2 * Fintype.card E * (Fintype.card E + 1) *
    (Nat.log 2 (16 * (Fintype.card E + 1) ^ 3 * (Fintype.card V + 1)) + 2)

/-- Single ellipsoid feasibility test on `relaxedPolytope G wind t`. -/
noncomputable def ellipsoidTest [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) (t : ℝ) : Option (E → ℝ) :=
  let R : ℝ := 2 * ((Fintype.card E : ℝ) + 1)
  let c := (Cslib.Algorithms.Ellipsoid.run (G.sepOracle wind t)
    ((R ^ 2) • (1 : Matrix E E ℝ)) 0 (ellipsoidSteps V E)).center
  match G.sepOracle wind t c with
  | none => some c
  | some _ => none

theorem ellipsoidTest_mem [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Nonempty E]
    (G : PairedDigraph V E) {wind : Q → E → ℤ} {t : ℝ} {x : E → ℝ}
    (h : G.ellipsoidTest wind t = some x) : x ∈ G.relaxedPolytope wind t := by
  unfold ellipsoidTest at h
  dsimp only at h
  split at h
  · rename_i hnone
    injection h with hx
    subst hx
    exact (G.isStrongSeparationOracle_sepOracle wind t).mem_of_eq_none hnone
  · cases h

theorem ellipsoidTest_isSome_of_feasible [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Nonempty E] (G : PairedDigraph V E) {wind : Q → E → ℤ}
    (hw : G.IsAntisymmWinding wind) {xStar : E → ℝ} {t : ℝ}
    (hx : G.IsLPFeasible wind xStar) (hcost : ∑ e : E, xStar e ≤ t) :
    ∃ x, G.ellipsoidTest wind t = some x ∧ x ∈ G.relaxedPolytope wind t := by
  set ε := relaxEps V E
  have hε_pos : 0 < ε := relaxEps_pos V E
  have hε_le : ε ≤ 1 / 4 := relaxEps_le_quarter V E
  let r : ℝ := ε / (2 * ((Fintype.card E : ℝ) + 1))
  let R : ℝ := 2 * ((Fintype.card E : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hR_pos : 0 < R := by positivity
  have hball_in : {x | (x - xStar) ⬝ᵥ (x - xStar) ≤ r ^ 2} ⊆ G.relaxedPolytope wind t := by
    intro x hdist
    change (x - xStar) ⬝ᵥ (x - xStar) ≤ r ^ 2 at hdist
    have hcoord : ∀ e : E, |x e - xStar e| ≤ r := by
      intro e
      have hsq : (x e - xStar e) ^ 2 ≤ r ^ 2 := by
        have hterm : (x e - xStar e) ^ 2 ≤ ∑ e' : E, (x e' - xStar e') ^ 2 :=
          Finset.single_le_sum (f := fun e' ↦ (x e' - xStar e') ^ 2)
            (fun e' _ ↦ sq_nonneg _) (Finset.mem_univ e)
        have hdot : (x - xStar) ⬝ᵥ (x - xStar) = ∑ e' : E, (x e' - xStar e') ^ 2 := by
          simp only [dotProduct, Pi.sub_apply, sq]
        linarith
      nlinarith [sq_abs (x e - xStar e), abs_nonneg (x e - xStar e)]
    have hr_le_ε : r ≤ ε := by
      have hden : (1 : ℝ) ≤ 2 * ((Fintype.card E : ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card E)]
      exact div_le_self hε_pos.le hden
    have hEr_le : (Fintype.card E : ℝ) * r ≤ ε / 2 := by
      have h1 : (Fintype.card E : ℝ) ≤ (Fintype.card E : ℝ) + 1 := by linarith
      have h2 : 0 < (Fintype.card E : ℝ) + 1 := by positivity
      dsimp [r]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e
      have h1 := hx.1 e
      have h2 := abs_le.mp (hcoord e)
      constructor <;> linarith
    · intro u
      have hsub : G.div x u = G.div (x - xStar) u := by
        have h0 : G.div xStar u = 0 := hx.2.1 u
        have : x = xStar + (x - xStar) := by ext e; simp
        conv_lhs => rw [this, G.div_add, h0, zero_add]
      rw [hsub, G.div_eq_dotProduct]
      calc |G.divVec u ⬝ᵥ (x - xStar)|
          ≤ ∑ e : E, |G.divVec u e * (x e - xStar e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : E, 2 * r := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [abs_mul]
            have hdv : |G.divVec u e| ≤ 2 := by
              unfold divVec
              split_ifs <;> norm_num
            have hcr := hcoord e
            nlinarith [abs_nonneg (G.divVec u e), abs_nonneg (x e - xStar e)]
        _ = 2 * ((Fintype.card E : ℝ) * r) := by simp; ring
        _ ≤ ε := by linarith
    · intro q
      have hdiff : |∑ e : E, (wind q e : ℝ) * (x e - xStar e)| ≤ ε := by
        calc |∑ e : E, (wind q e : ℝ) * (x e - xStar e)|
            ≤ ∑ e : E, |(wind q e : ℝ) * (x e - xStar e)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _e : E, r := by
              refine Finset.sum_le_sum fun e _ ↦ ?_
              rw [abs_mul]
              have hwa : |(wind q e : ℝ)| ≤ 1 := by exact_mod_cast hw.abs_le_one q e
              have hcr := hcoord e
              nlinarith [abs_nonneg (wind q e : ℝ), abs_nonneg (x e - xStar e)]
          _ = (Fintype.card E : ℝ) * r := by simp
          _ ≤ ε := by linarith
      have hsum_sub : (∑ e : E, (wind q e : ℝ) * x e) - (∑ e : E, (wind q e : ℝ) * xStar e) =
          ∑ e : E, (wind q e : ℝ) * (x e - xStar e) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by ring
      have h1 := hx.2.2 q
      have h2 := (abs_le.mp hdiff).1
      linarith
    · have hsum_sub : (∑ e : E, x e) - (∑ e : E, xStar e) ≤ (Fintype.card E : ℝ) * r := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ e : E, (x e - xStar e)
            ≤ ∑ _e : E, r := Finset.sum_le_sum fun e _ ↦ (abs_le.mp (hcoord e)).2
          _ = (Fintype.card E : ℝ) * r := by simp
      linarith
  have hball_out : G.relaxedPolytope wind t ⊆ {x | (x - 0) ⬝ᵥ (x - 0) ≤ R ^ 2} := by
    intro x hxP
    change (x - 0) ⬝ᵥ (x - 0) ≤ R ^ 2
    simp only [sub_zero, dotProduct]
    calc ∑ e : E, x e * x e
        ≤ ∑ _e : E, (4 : ℝ) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have h1 := (hxP.1 e).1
          have h2 := (hxP.1 e).2
          nlinarith
      _ = 4 * (Fintype.card E : ℝ) := by simp; ring
      _ ≤ R ^ 2 := by dsimp [R]; nlinarith
  have hratio : R / r = 16 * ((Fintype.card E : ℝ) + 1) ^ 3 * ((Fintype.card V : ℝ) + 1) := by
    dsimp [R, r, ε, relaxEps]
    field_simp
    ring
  have hN : 2 * (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) + 1) * Real.log (R / r) <
      (ellipsoidSteps V E : ℝ) := by
    set M : ℕ := 16 * (Fintype.card E + 1) ^ 3 * (Fintype.card V + 1)
    have hM_cast : (M : ℝ) = R / r := by
      rw [hratio]; dsimp [M]; push_cast; ring
    have hM_lt : (M : ℝ) < (2 : ℝ) ^ (Nat.log 2 M + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega) M
    have hlog_lt : Real.log (R / r) < (Nat.log 2 M : ℝ) + 2 := by
      rw [← hM_cast]
      have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
      have h1 : Real.log (M : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 M + 1)) :=
        Real.log_lt_log hM_pos hM_lt
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 < 1 := by
        have hexp : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
          linarith
        calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp
          _ = 1 := Real.log_exp 1
      have hnn : (0 : ℝ) ≤ (Nat.log 2 M : ℝ) + 1 := by positivity
      push_cast at h1
      nlinarith
    have hcard_pos : (0 : ℝ) < 2 * (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) + 1) := by
      have : 0 < Fintype.card E := Fintype.card_pos
      positivity
    have hsteps_cast : (ellipsoidSteps V E : ℝ) =
        2 * (Fintype.card E : ℝ) * ((Fintype.card E : ℝ) + 1) * ((Nat.log 2 M : ℝ) + 2) := by
      unfold ellipsoidSteps; dsimp [M]; push_cast; ring
    rw [hsteps_cast]
    exact mul_lt_mul_of_pos_left hlog_lt hcard_pos
  have hmem := Cslib.Algorithms.Ellipsoid.center_mem_of_ball_subset
    (G.isStrongSeparationOracle_sepOracle wind t) hr_pos hR_pos hball_in hball_out hN
  have hnone := (G.isStrongSeparationOracle_sepOracle wind t).eq_none_iff.mpr hmem
  refine ⟨_, ?_, hmem⟩
  unfold ellipsoidTest
  dsimp only
  rw [hnone]

/-! ### Exact divergence & sign repair to a genuine circulation -/

private def adjRel (G : PairedDigraph V E) (u v : V) : Prop :=
  ∃ e : E, G.src e = u ∧ G.dst e = v

private def Reachable (G : PairedDigraph V E) (u v : V) : Prop :=
  Relation.ReflTransGen G.adjRel u v

private theorem reachable_symm (G : PairedDigraph V E) {u v : V} (h : G.Reachable u v) :
    G.Reachable v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    obtain ⟨e, hs, hd⟩ := hstep
    exact Relation.ReflTransGen.head ⟨G.rev e, by rw [G.src_rev, hd], by rw [G.dst_rev, hs]⟩ ih

private theorem exists_nodup_walk_of_reachable (G : PairedDigraph V E) {u v : V}
    (h : G.Reachable u v) :
    ∃ P : List E, G.IsDirectedWalk u v P ∧ P.Nodup := by
  have hex : ∃ n : ℕ, ∃ P : List E, G.IsDirectedWalk u v P ∧ P.length = n := by
    induction h with
    | refl => exact ⟨0, [], IsDirectedWalk.nil u, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨_, P, hP, rfl⟩ := ih
      obtain ⟨e, hs, hd⟩ := hstep
      exact ⟨_, P ++ [e], walk_append hP (IsDirectedWalk.cons hs (hd ▸ IsDirectedWalk.nil _)), rfl⟩
  classical
  let n₀ := Nat.find hex
  obtain ⟨P, hP, hlen⟩ := Nat.find_spec hex
  refine ⟨P, hP, ?_⟩
  by_contra hnot
  have hdup : ∃ (P₁ P₂ P₃ : List E) (e : E), P = P₁ ++ e :: P₂ ++ e :: P₃ := by
    have haux : ∀ L : List E, ¬ L.Nodup → ∃ L₁ L₂ L₃ e, L = L₁ ++ e :: L₂ ++ e :: L₃ := by
      intro L
      induction L with
      | nil => intro h; exact absurd List.nodup_nil h
      | cons a t ih =>
        intro h
        rw [List.nodup_cons] at h
        by_cases hat : a ∈ t
        · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hat
          exact ⟨[], L₂, L₃, a, by simp⟩
        · obtain ⟨L₁, L₂, L₃, e, rfl⟩ := ih fun hnd ↦ h ⟨hat, hnd⟩
          exact ⟨a :: L₁, L₂, L₃, e, by simp⟩
    exact haux P hnot
  obtain ⟨P₁, P₂, P₃, e, hPeq⟩ := hdup
  rw [hPeq, List.append_assoc] at hP
  obtain ⟨w₁, hw₁, hw_mid⟩ := walk_split hP
  cases hw_mid with
  | cons he1 hw_after1 =>
    obtain ⟨_, _, hw_after2⟩ := walk_split hw_after1
    cases hw_after2 with
    | cons _ hw₃ =>
      have hshort : G.IsDirectedWalk u v (P₁ ++ e :: P₃) :=
        walk_append hw₁ (IsDirectedWalk.cons he1 hw₃)
      have hlt : (P₁ ++ e :: P₃).length < n₀ := by
        dsimp only [n₀]
        rw [← hlen, hPeq]
        simp [List.length_append]
      exact Nat.find_min hex hlt ⟨P₁ ++ e :: P₃, hshort, rfl⟩

/-- Exact repair of any point `x ∈ relaxedPolytope G wind t` into a nonnegative circulation
preserving the winding lower bound `≥ 1` and costing at most `2 * t + 2`. -/
noncomputable def repairToCirculation [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (x : E → ℝ) : E → ℝ := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let comp (u : V) : Finset V := Finset.univ.filter fun v ↦ G.Reachable u v
  let root (u : V) : V :=
    eV.symm (((comp u).image eV).min' ⟨eV u, Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, rfl⟩⟩)
  let path (u : V) : List E :=
    Classical.choose (G.exists_nodup_walk_of_reachable (by
      have hmem : eV (root u) ∈ (comp u).image eV := by
        simpa [root] using Finset.min'_mem ((comp u).image eV) _
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
      have hwu : w = root u := eV.injective heq
      subst hwu
      exact (Finset.mem_filter.mp hw).2))
  let δ₁ : E → ℝ := ∑ u : V, walkFlow (path u) (-G.div x u)
  let x₁ : E → ℝ := x + δ₁
  let s : E → ℝ := fun e ↦ max (-x₁ e) 0 + max (-x₁ (G.rev e)) 0
  exact (2 : ℝ) • (x₁ + s)

theorem repairToCirculation_spec [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) {wind : Q → E → ℤ} (hw : G.IsAntisymmWinding wind)
    {t : ℝ} {x : E → ℝ} (hx : x ∈ G.relaxedPolytope wind t) :
    G.IsCirculation (G.repairToCirculation x) ∧
      (∀ q : Q, (1 : ℝ) ≤ ∑ e : E, (wind q e : ℝ) * G.repairToCirculation x e) ∧
      ∑ e : E, G.repairToCirculation x e ≤ 2 * t + 2 := by
  classical
  set ε := relaxEps V E
  have hε_pos : 0 < ε := relaxEps_pos V E
  have hε_le : ε ≤ 1 / 4 := relaxEps_le_quarter V E
  unfold repairToCirculation
  dsimp only
  set eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  set comp : V → Finset V := fun u ↦ Finset.univ.filter fun v ↦ G.Reachable u v
  have hcomp_ne : ∀ u : V, ((comp u).image eV).Nonempty := fun u ↦
    ⟨eV u, Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, rfl⟩⟩
  set root : V → V := fun u ↦ eV.symm (((comp u).image eV).min' (hcomp_ne u))
  have hreach_root : ∀ u : V, G.Reachable u (root u) := by
    intro u
    have hmem : eV (root u) ∈ (comp u).image eV := by
      simpa [root] using Finset.min'_mem ((comp u).image eV) (hcomp_ne u)
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hmem
    have hwu : w = root u := eV.injective heq
    subst hwu
    exact (Finset.mem_filter.mp hw).2
  have hcomp_eq : ∀ {u v : V}, G.Reachable u v → comp u = comp v := by
    intro u v huv
    ext w
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huw ↦ (G.reachable_symm huv).trans huw, fun hvw ↦ huv.trans hvw⟩
  have hroot_eq : ∀ {u v : V}, G.Reachable u v → root u = root v := by
    intro u v huv
    simp only [root, hcomp_eq huv]
  have hroot_idem : ∀ u : V, root (root u) = root u := fun u ↦
    (hroot_eq (hreach_root u)).symm
  set path : V → List E := fun u ↦
    Classical.choose (G.exists_nodup_walk_of_reachable (hreach_root u))
  have hpath_walk : ∀ u : V, G.IsDirectedWalk u (root u) (path u) := fun u ↦
    (Classical.choose_spec (G.exists_nodup_walk_of_reachable (hreach_root u))).1
  have hpath_nd : ∀ u : V, (path u).Nodup := fun u ↦
    (Classical.choose_spec (G.exists_nodup_walk_of_reachable (hreach_root u))).2
  set δ₁ : E → ℝ := ∑ u : V, walkFlow (path u) (-G.div x u)
  set x₁ : E → ℝ := x + δ₁
  set s : E → ℝ := fun e ↦ max (-x₁ e) 0 + max (-x₁ (G.rev e)) 0
  have hdiv_x₁ : ∀ w : V, G.div x₁ w = 0 := by
    intro w
    have hdiv_δ₁ : G.div δ₁ w = -G.div x w + ∑ u : V with root u = w, G.div x u := by
      rw [G.div_sum]
      have hterm : ∀ u : V, G.div (walkFlow (path u) (-G.div x u)) w =
          (if u = w then -G.div x u else 0) + if root u = w then G.div x u else 0 := by
        intro u
        rw [G.div_walkFlow (hpath_walk u)]
        by_cases h1 : u = w
        · subst h1
          by_cases h2 : root u = u <;> simp [h2]
        · by_cases h2 : root u = w <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single w]
        · simp
        · intro u _ hne; simp [hne]
        · intro hn; exact absurd (Finset.mem_univ w) hn
      · rw [Finset.sum_filter]
    have hcomp_sum : ∑ u : V with root u = w, G.div x u = 0 := by
      by_cases hwr : root w = w
      · have hset : (Finset.univ.filter fun u : V ↦ root u = w) = comp w := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp]
          constructor
          · intro hru
            exact G.reachable_symm (hru ▸ hreach_root u)
          · intro hwu
            rw [← hroot_eq hwu, hwr]
        rw [hset, G.sum_div_eq_cut]
        have hno_out :
            (Finset.univ.filter fun e : E ↦ G.src e ∈ comp w ∧ G.dst e ∉ comp w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp] at he
          exact he.2 (he.1.tail ⟨e, rfl, rfl⟩)
        have hno_in :
            (Finset.univ.filter fun e : E ↦ G.src e ∉ comp w ∧ G.dst e ∈ comp w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, comp] at he
          exact he.1 (he.2.tail ⟨G.rev e, G.src_rev e, G.dst_rev e⟩)
        rw [hno_out, hno_in]
        simp
      · refine Finset.sum_eq_zero fun u hu ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have : root w = w := by rw [← hu, hroot_idem]
        exact absurd this hwr
    rw [show x₁ = x + δ₁ from rfl, G.div_add, hdiv_δ₁, hcomp_sum]
    ring
  have hδ₁_abs : ∀ e : E, |δ₁ e| ≤ (Fintype.card V : ℝ) * ε := by
    intro e
    have heval : δ₁ e = ∑ u : V, walkFlow (path u) (-G.div x u) e := by
      simp [δ₁]
    rw [heval]
    calc |∑ u : V, walkFlow (path u) (-G.div x u) e|
        ≤ ∑ u : V, |walkFlow (path u) (-G.div x u) e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : V, ε := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          simp only [walkFlow, abs_mul, abs_neg]
          have hcnt : ((path u).count e : ℝ) ≤ 1 := by
            exact_mod_cast List.nodup_iff_count_le_one.mp (hpath_nd u) e
          have hcnt_nn : (0 : ℝ) ≤ ((path u).count e : ℝ) := Nat.cast_nonneg _
          have hdiv_le : |G.div x u| ≤ ε := hx.2.1 u
          rw [abs_of_nonneg hcnt_nn]
          nlinarith [abs_nonneg (G.div x u)]
      _ = (Fintype.card V : ℝ) * ε := by simp
  have hs_symm : ∀ e : E, s (G.rev e) = s e := fun e ↦ by
    simp only [s, G.rev_rev, add_comm]
  have hx₂_nn : ∀ e : E, 0 ≤ x₁ e + s e := fun e ↦ by
    have h1 : -x₁ e ≤ max (-x₁ e) 0 := le_max_left _ _
    have h2 : 0 ≤ max (-x₁ (G.rev e)) 0 := le_max_right _ _
    dsimp [s]
    linarith
  have hs_le : ∀ e : E, s e ≤ 2 * ((Fintype.card V : ℝ) + 1) * ε := by
    intro e
    have hx₁_ge : ∀ e' : E, -((Fintype.card V : ℝ) + 1) * ε ≤ x₁ e' := by
      intro e'
      have h1 := (hx.1 e').1
      have h2 := (abs_le.mp (hδ₁_abs e')).1
      dsimp [x₁]
      linarith
    have h1 : max (-x₁ e) 0 ≤ ((Fintype.card V : ℝ) + 1) * ε :=
      max_le (by linarith [hx₁_ge e]) (by positivity)
    have h2 : max (-x₁ (G.rev e)) 0 ≤ ((Fintype.card V : ℝ) + 1) * ε :=
      max_le (by linarith [hx₁_ge (G.rev e)]) (by positivity)
    dsimp [s]
    linarith
  have hEV_ε : (Fintype.card E : ℝ) * ((Fintype.card V : ℝ) + 1) * ε ≤ 1 / 4 := by
    dsimp [ε, relaxEps]
    have hden : 0 < 4 * ((Fintype.card E : ℝ) + 1) * ((Fintype.card V : ℝ) + 1) := by positivity
    rw [mul_one_div, div_le_div_iff₀ hden (by norm_num)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have hEV_ε' : (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * ε ≤ 1 / 4 := by
    have : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by linarith
    have hnn : 0 ≤ (Fintype.card E : ℝ) * ε := by positivity
    nlinarith
  refine ⟨⟨fun e ↦ by simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]; linarith [hx₂_nn e],
      fun u ↦ by rw [G.div_smul, G.div_add, hdiv_x₁ u, G.div_eq_zero_of_rev_symm hs_symm u]; ring⟩,
    ?_, ?_⟩
  · intro q
    have hsum_eq : ∑ e : E, (wind q e : ℝ) * ((2 : ℝ) • (x₁ + s)) e =
        2 * ((∑ e : E, (wind q e : ℝ) * x e) + (∑ e : E, (wind q e : ℝ) * δ₁ e)) := by
      have hs0 := G.sum_wind_eq_zero_of_rev_symm hw hs_symm q
      calc ∑ e : E, (wind q e : ℝ) * ((2 : ℝ) • (x₁ + s)) e
          = 2 * ∑ e : E, ((wind q e : ℝ) * x e + (wind q e : ℝ) * δ₁ e +
              (wind q e : ℝ) * s e) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, x₁]
            ring
        _ = 2 * ((∑ e : E, (wind q e : ℝ) * x e) + (∑ e : E, (wind q e : ℝ) * δ₁ e) +
              ∑ e : E, (wind q e : ℝ) * s e) := by
            simp only [Finset.sum_add_distrib]
        _ = 2 * ((∑ e : E, (wind q e : ℝ) * x e) + (∑ e : E, (wind q e : ℝ) * δ₁ e)) := by
            rw [hs0, add_zero]
    rw [hsum_eq]
    have hδ_wind : |∑ e : E, (wind q e : ℝ) * δ₁ e| ≤ 1 / 4 := by
      calc |∑ e : E, (wind q e : ℝ) * δ₁ e|
          ≤ ∑ e : E, |(wind q e : ℝ) * δ₁ e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : E, (Fintype.card V : ℝ) * ε := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [abs_mul]
            have hwa : |(wind q e : ℝ)| ≤ 1 := by exact_mod_cast hw.abs_le_one q e
            have hda := hδ₁_abs e
            nlinarith [abs_nonneg (wind q e : ℝ), abs_nonneg (δ₁ e)]
        _ = (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * ε := by simp; ring
        _ ≤ 1 / 4 := hEV_ε'
    have h1 := hx.2.2.1 q
    have h2 := (abs_le.mp hδ_wind).1
    linarith
  · have hsum_δ₁ : ∑ e : E, δ₁ e ≤ 1 / 4 := by
      calc ∑ e : E, δ₁ e
          ≤ ∑ _e : E, (Fintype.card V : ℝ) * ε :=
            Finset.sum_le_sum fun e _ ↦ (abs_le.mp (hδ₁_abs e)).2
        _ = (Fintype.card E : ℝ) * (Fintype.card V : ℝ) * ε := by simp; ring
        _ ≤ 1 / 4 := hEV_ε'
    have hsum_s : ∑ e : E, s e ≤ 1 / 2 := by
      calc ∑ e : E, s e
          ≤ ∑ _e : E, 2 * ((Fintype.card V : ℝ) + 1) * ε := Finset.sum_le_sum fun e _ ↦ hs_le e
        _ = 2 * ((Fintype.card E : ℝ) * ((Fintype.card V : ℝ) + 1) * ε) := by simp; ring
        _ ≤ 1 / 2 := by linarith
    have hcost_x := hx.2.2.2
    have hsum_tot : ∑ e : E, ((2 : ℝ) • (x₁ + s)) e =
        2 * ((∑ e : E, x e) + (∑ e : E, δ₁ e) + ∑ e : E, s e) := by
      have h1 : ∑ e : E, ((2 : ℝ) • (x₁ + s)) e =
          ∑ e : E, 2 * (x e + δ₁ e + s e) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, x₁]
      rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsum_tot]
    linarith

/-- Candidate objective thresholds for doubling search: `0, 1, 2, 4, ..., 2^(⌊log₂ |E|⌋ + 1)`. -/
def doublingThresholds (E : Type*) [Fintype E] : List ℝ :=
  0 :: (List.range (Nat.log 2 (Fintype.card E) + 2)).map (fun k ↦ (2 : ℝ) ^ k)

/-- Exact-arithmetic polynomial-step solver for the Section 3 circulation LP: performs doubling
search over `O(log |E|)` thresholds, runs `Cslib.Algorithms.Ellipsoid.run` for
`O(|E|^2 log (|E|+|V|))` steps per threshold, and repairs the first certified solution to an exact
nonnegative circulation. -/
noncomputable def solveCirculationLP [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) (wind : Q → E → ℤ) : Option (E → ℝ) := by
  classical
  exact if Nonempty E then
    match (doublingThresholds E).findSome? (fun t ↦ G.ellipsoidTest wind t) with
    | some x => some (G.repairToCirculation x)
    | none => none
  else
    if ∀ _q : Q, False then some 0 else none

/-- Total ellipsoid step count performed by `solveCirculationLP`:
`O(|E|^2 (log (|E| + |V|))^2)`. -/
def solveCirculationLPSteps (V E : Type*) [Fintype V] [Fintype E] : ℕ :=
  (doublingThresholds E).length * ellipsoidSteps V E

/-- Explicit closed form for `solveCirculationLPSteps`. -/
theorem solveCirculationLPSteps_eq (V E : Type*) [Fintype V] [Fintype E] :
    solveCirculationLPSteps V E =
      (Nat.log 2 (Fintype.card E) + 3) *
        (2 * Fintype.card E * (Fintype.card E + 1) *
          (Nat.log 2 (16 * (Fintype.card E + 1) ^ 3 * (Fintype.card V + 1)) + 2)) := by
  simp [solveCirculationLPSteps, doublingThresholds, ellipsoidSteps]

theorem solveCirculationLP_spec [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : PairedDigraph V E) {wind : Q → E → ℤ} (hw : G.IsAntisymmWinding wind)
    {xStar : E → ℝ} (hx : G.IsLPFeasible wind xStar) :
    ∃ x, G.solveCirculationLP wind = some x ∧
      G.IsCirculation x ∧
      (∀ q : Q, (1 : ℝ) ≤ ∑ e : E, (wind q e : ℝ) * x e) ∧
      ∑ e : E, x e ≤ 4 * (∑ e : E, xStar e) + 4 := by
  classical
  by_cases hE : Nonempty E
  · have hcost_le_E : ∑ e : E, xStar e ≤ (Fintype.card E : ℝ) := by
      calc ∑ e : E, xStar e
          ≤ ∑ _e : E, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hx.1 e).2
        _ = (Fintype.card E : ℝ) := by simp
    have hcost_nn : 0 ≤ ∑ e : E, xStar e :=
      Finset.sum_nonneg fun e _ ↦ (hx.1 e).1
    have hfind : ∀ (L : List ℝ), (∃ t ∈ L, (G.ellipsoidTest wind t).isSome) →
        ∃ (i : ℕ) (hi : i < L.length) (x : E → ℝ),
          L.findSome? (fun t ↦ G.ellipsoidTest wind t) = some x ∧
          G.ellipsoidTest wind (L[i]'hi) = some x ∧
          ∀ j : ℕ, (hj : j < i) → G.ellipsoidTest wind (L[j]'(lt_trans hj hi)) = none := by
      intro L
      induction L with
      | nil => intro ⟨_, hm, _⟩; cases hm
      | cons a ts ih =>
        intro hex
        cases ha : G.ellipsoidTest wind a with
        | some x =>
          refine ⟨0, by simp, x, ?_, ha, fun j hj ↦ by omega⟩
          simp [List.findSome?, ha]
        | none =>
          have hex' : ∃ t ∈ ts, (G.ellipsoidTest wind t).isSome := by
            obtain ⟨t, ht, hsome⟩ := hex
            rcases List.mem_cons.mp ht with rfl | ht'
            · simp [ha] at hsome
            · exact ⟨t, ht', hsome⟩
          obtain ⟨i, hi, x, hres, hget, hprev⟩ := ih hex'
          refine ⟨i + 1, by simp [hi], x, ?_, by simpa using hget, ?_⟩
          · simp [List.findSome?, ha, hres]
          · intro j hj
            cases j with
            | zero => simpa using ha
            | succ j' => simpa using hprev j' (by omega)
    let L := doublingThresholds E
    have hlast_mem : (2 : ℝ) ^ (Nat.log 2 (Fintype.card E) + 1) ∈ L := by
      refine List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨Nat.log 2 (Fintype.card E) + 1, ?_, rfl⟩)
      exact List.mem_range.mpr (by omega)
    have hcost_le_last : ∑ e : E, xStar e ≤ (2 : ℝ) ^ (Nat.log 2 (Fintype.card E) + 1) := by
      have hlt : (Fintype.card E : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Fintype.card E) + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega) (Fintype.card E)
      linarith
    have hex_some : ∃ t ∈ L, (G.ellipsoidTest wind t).isSome := by
      obtain ⟨y, hy, _⟩ := G.ellipsoidTest_isSome_of_feasible hw hx hcost_le_last
      exact ⟨_, hlast_mem, by simp [hy]⟩
    obtain ⟨i, hi, x₀, hfind_eq, hget_eq, hprev_none⟩ := hfind L hex_some
    have hx₀_mem : x₀ ∈ G.relaxedPolytope wind (L[i]'hi) := G.ellipsoidTest_mem hget_eq
    obtain ⟨hcirc, hwind, hrep_cost⟩ := G.repairToCirculation_spec hw hx₀_mem
    have hti_bound : L[i]'hi ≤ 2 * (∑ e : E, xStar e) + 1 := by
      cases i with
      | zero =>
        have h0 : L[0]'hi = 0 := rfl
        rw [h0]; linarith
      | succ j =>
        cases j with
        | zero =>
          have h1 : L[1]'hi = 1 := by simp [L, doublingThresholds]
          rw [h1]; linarith
        | succ k =>
          have hval_curr : L[k + 2]'hi = (2 : ℝ) ^ (k + 1) := by
            simp [L, doublingThresholds]
          have hval_prev : L[k + 1]'(by omega) = (2 : ℝ) ^ k := by
            simp [L, doublingThresholds]
          have hnone_prev := hprev_none (k + 1) (by omega)
          rw [hval_prev] at hnone_prev
          have hgt : (2 : ℝ) ^ k < ∑ e : E, xStar e := by
            by_contra hle
            push Not at hle
            obtain ⟨y, hy, _⟩ := G.ellipsoidTest_isSome_of_feasible hw hx hle
            rw [hnone_prev] at hy
            cases hy
          rw [hval_curr, pow_succ]
          linarith
    refine ⟨G.repairToCirculation x₀, ?_, hcirc, hwind, by linarith⟩
    unfold solveCirculationLP
    rw [ite_eq_left hE, hfind_eq]
  · have hQ_empty : ∀ _q : Q, False := by
      intro q
      have h1 := hx.2.2 q
      have h0 : (Finset.univ : Finset E) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e _
        exact hE ⟨e⟩
      rw [h0, Finset.sum_empty] at h1
      linarith
    refine ⟨0, ?_, ⟨fun _ ↦ le_refl 0, fun u ↦ G.div_zero u⟩, fun q ↦ (hQ_empty q).elim, ?_⟩
    · unfold solveCirculationLP
      rw [ite_eq_right hE, ite_eq_left hQ_empty]
    · have h0 : (Finset.univ : Finset E) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e _
        exact hE ⟨e⟩
      simp [h0]

end EllipsoidSolver

end PairedDigraph

end Papers.arxiv_2402_17322
