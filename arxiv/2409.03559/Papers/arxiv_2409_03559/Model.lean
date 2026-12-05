module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Nonlinear identifiability of directed acyclic graphs with partial excitation and
   measurement", arXiv:2409.03559, https://arxiv.org/abs/2409.03559. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.ShiftUniqueness
public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.PNat.Defs

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Network Model, Causal Input–Output Maps, and Pure Nonlinear Class

This module formalizes the network model, causal input–output dynamics, identifiability framework,
and pure nonlinear function class `\mathcal{F}_{Z,NL}` for `arXiv:2409.03559` (Renato Vizuete and
Julien M. Hendrickx, "Nonlinear identifiability of directed acyclic graphs with partial excitation
and measurement").

## Main declarations

* `Digraph` neighborhood helpers: `inNeighbors`, `outNeighbors`, `wellFounded_transGen_adj`.
* Signal and causal trajectory operators: `excSignal`, `shiftSignal`, `lagSample`, `evalOutput`,
  `ioMap`, `IsTrajectory`, `trajectoryAt`, together with recursive unfolding (`evalOutput_eq`,
  `ioMap_eq_sum_inNeighbors`), shift equivariance (`evalOutput_add_shift`), finite-horizon
  dependence (`ioMap_finite_horizon`), and trajectory uniqueness (`existsUnique_isTrajectory`).
* Identification patterns and identifiability: `IdentificationPattern`,
  `IdentificationPattern.numActions`, `measuredFunctions`, `EdgeInClass`, `NonzeroOnEdges`,
  `EdgeIdentifiableAt`, `NetworkIdentifiableAt`, `EdgeIdentifiable`, `NetworkIdentifiable`.
* Function class `\mathcal{F}_{Z,NL}`: `PureNonlinear` together with derivative/non-affinity
  equivalences (`pureNonlinear_iff_not_exists_mul`), scaling and shift-rigidity lemmas, concrete
  cubic witnesses (`pureNonlinear_pow_three`, `pureNonlinear_mul_pow_three`,
  `pureNonlinear_pow_three_add_id`), and a non-degenerate `Fin 3` chain identifiability witness.

## Source correspondence

* `arXiv.tex` (`arXiv:2409.03559v1`, Section 2):
  - Eq. `(1)` (`eq:nonlinear_model`): `evalOutput`, `IsTrajectory`, `trajectoryAt`,
    `existsUnique_isTrajectory`.
  - Assumption 1 (`ass:full_excitation`): fixed topology `G`, `EdgeInClass`, `NonzeroOnEdges`,
    `EdgeInClass.nonzeroOnEdges_of_pureNonlinear`.
  - Eq. `(2)` (`eq:function_Fi`) and time-shift `F_i^{(s)}`: `ioMap`, `evalOutput_zero_eq`,
    `evalOutput_add_shift`, `ioMap_finite_horizon`.
  - Definition 1 (`Identification pattern`): `IdentificationPattern`.
  - Definition 2 (`Number of identification actions`): `IdentificationPattern.numActions`.
  - Definition 3 (`def:set_measured_functions`): `measuredFunctions`, `measuredFunctions_eq_iff`,
    `measuredFunctions_eq_iff_evalOutput`, `measuredFunctions_eq_iff_trajectoryAt`.
  - Definition 4 (`def:math_identifiability`): `EdgeIdentifiableAt`, `NetworkIdentifiableAt`,
    `EdgeIdentifiable`, `NetworkIdentifiable`.
  - Definition 5 (`def:class_functions`, class `\Ftwo`): `PureNonlinear`, `pureNonlinear_iff`,
    `pureNonlinear_iff_not_exists_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation Set

namespace Papers.arxiv_2409_03559

/-! ### 1. Digraph Neighborhoods and Acyclic Well-Foundedness -/

section DigraphHelpers

/-- The finite set of in-neighbors `{j | G.Adj j i}` of a vertex `i` in `G` (edges oriented from
`j` to `i`). -/
noncomputable def inNeighbors {V : Type*} [Fintype V] (G : Digraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter (fun j ↦ G.Adj j i)

/-- Definitional unfolding of `inNeighbors`. -/
lemma inNeighbors_def {V : Type*} [Fintype V] (G : Digraph V) (i : V) :
    inNeighbors G i = by classical exact Finset.univ.filter (fun j ↦ G.Adj j i) :=
  rfl

/-- Membership characterization for `inNeighbors`. -/
@[simp, grind =] theorem mem_inNeighbors_iff {V : Type*} [Fintype V] {G : Digraph V}
    {i j : V} : j ∈ inNeighbors G i ↔ G.Adj j i := by
  classical
  simp [inNeighbors_def]

/-- The cardinality of `inNeighbors G i` equals `G.inDegree i`. -/
theorem card_inNeighbors {V : Type*} [Fintype V] (G : Digraph V) (i : V) :
    (inNeighbors G i).card = G.inDegree i := by
  classical
  rw [inNeighbors_def, Digraph.inDegree_eq_card_filter]

/-- A vertex `i` is a source of `G` if and only if its finite in-neighborhood is empty. -/
theorem isSource_iff_inNeighbors_eq_empty {V : Type*} [Fintype V] {G : Digraph V} {i : V} :
    G.IsSource i ↔ inNeighbors G i = ∅ := by
  simp only [Digraph.isSource_iff, Finset.eq_empty_iff_forall_notMem, mem_inNeighbors_iff]

/-- A source vertex has empty in-neighborhood. -/
theorem inNeighbors_eq_empty_of_isSource {V : Type*} [Fintype V] {G : Digraph V} {i : V}
    (hi : G.IsSource i) : inNeighbors G i = ∅ :=
  isSource_iff_inNeighbors_eq_empty.mp hi

/-- The finite set of out-neighbors `{j | G.Adj i j}` of a vertex `i` in `G`. -/
noncomputable def outNeighbors {V : Type*} [Fintype V] (G : Digraph V) (i : V) : Finset V := by
  classical exact Finset.univ.filter (fun j ↦ G.Adj i j)

/-- Definitional unfolding of `outNeighbors`. -/
lemma outNeighbors_def {V : Type*} [Fintype V] (G : Digraph V) (i : V) :
    outNeighbors G i = by classical exact Finset.univ.filter (fun j ↦ G.Adj i j) :=
  rfl

/-- Membership characterization for `outNeighbors`. -/
@[simp, grind =] theorem mem_outNeighbors_iff {V : Type*} [Fintype V] {G : Digraph V}
    {i j : V} : j ∈ outNeighbors G i ↔ G.Adj i j := by
  classical
  simp [outNeighbors_def]

/-- The cardinality of `outNeighbors G i` equals `G.outDegree i`. -/
theorem card_outNeighbors {V : Type*} [Fintype V] (G : Digraph V) (i : V) :
    (outNeighbors G i).card = G.outDegree i := by
  classical
  rw [outNeighbors_def, Digraph.outDegree_eq_card_filter]

/-- A vertex `i` is a sink of `G` if and only if its finite out-neighborhood is empty. -/
theorem isSink_iff_outNeighbors_eq_empty {V : Type*} [Fintype V] {G : Digraph V} {i : V} :
    G.IsSink i ↔ outNeighbors G i = ∅ := by
  simp only [Digraph.isSink_iff, Finset.eq_empty_iff_forall_notMem, mem_outNeighbors_iff]

/-- A sink vertex has empty out-neighborhood. -/
theorem outNeighbors_eq_empty_of_isSink {V : Type*} [Fintype V] {G : Digraph V} {i : V}
    (hi : G.IsSink i) : outNeighbors G i = ∅ :=
  isSink_iff_outNeighbors_eq_empty.mp hi

/-- On a finite acyclic digraph `G`, positive-length directed reachability `Relation.TransGen G.Adj`
is well-founded. -/
theorem wellFounded_transGen_adj {V : Type*} [Finite V] {G : Digraph V} (hG : G.IsAcyclic) :
    WellFounded (Relation.TransGen G.Adj) := by
  have : IsTrans V (Relation.TransGen G.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl (Relation.TransGen G.Adj) := ⟨hG⟩
  exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen G.Adj)

end DigraphHelpers

/-! ### 2. Excitation Signals, Causal Recurrence, and Input–Output Map -/

section CausalDynamics

/-- Mask an input signal `u : V → ℕ → ℝ` to an excited node set `N_e`, setting unexcited nodes
to `0`. -/
noncomputable def excSignal {V : Type*} (N_e : Finset V) (u : V → ℕ → ℝ) : V → ℕ → ℝ := by
  classical exact fun i d ↦ if i ∈ N_e then u i d else 0

/-- Definitional unfolding of `excSignal`. -/
lemma excSignal_def {V : Type*} (N_e : Finset V) (u : V → ℕ → ℝ) :
    excSignal N_e u = by classical exact fun i d ↦ if i ∈ N_e then u i d else 0 :=
  rfl

/-- Evaluation of `excSignal` at an excited node `i ∈ N_e`. -/
@[simp] theorem excSignal_apply_of_mem {V : Type*} {N_e : Finset V} {u : V → ℕ → ℝ} {i : V}
    (hi : i ∈ N_e) (d : ℕ) : excSignal N_e u i d = u i d := by
  classical
  simp [excSignal_def, hi]

/-- Evaluation of `excSignal` at an unexcited node `i ∉ N_e`. -/
@[simp] theorem excSignal_apply_of_notMem {V : Type*} {N_e : Finset V} {u : V → ℕ → ℝ} {i : V}
    (hi : i ∉ N_e) (d : ℕ) : excSignal N_e u i d = 0 := by
  classical
  simp [excSignal_def, hi]

/-- Evaluation of `excSignal` with an arbitrary decidability predicate. -/
theorem excSignal_apply {V : Type*} (N_e : Finset V) [DecidablePred (· ∈ N_e)]
    (u : V → ℕ → ℝ) (i : V) (d : ℕ) :
    excSignal N_e u i d = if i ∈ N_e then u i d else 0 := by
  by_cases hi : i ∈ N_e <;> simp [hi]

/-- Masking by `Finset.univ` leaves every input signal unchanged. -/
@[simp] theorem excSignal_univ {V : Type*} [Fintype V] (u : V → ℕ → ℝ) :
    excSignal (Finset.univ : Finset V) u = u := by
  ext i d
  exact excSignal_apply_of_mem (Finset.mem_univ i) d

/-- Masking by the empty excitation set produces the zero signal. -/
@[simp] theorem excSignal_empty {V : Type*} (u : V → ℕ → ℝ) :
    excSignal (∅ : Finset V) u = 0 := by
  ext i d
  exact excSignal_apply_of_notMem (Finset.notMem_empty i) d

/-- Masking is idempotent on nested excitation sets `N_e₁ ⊆ N_e₂`. -/
theorem excSignal_excSignal_of_subset {V : Type*} {N_e₁ N_e₂ : Finset V}
    (hsub : N_e₁ ⊆ N_e₂) (u : V → ℕ → ℝ) :
    excSignal N_e₂ (excSignal N_e₁ u) = excSignal N_e₁ u := by
  ext i d
  by_cases hi : i ∈ N_e₁
  · rw [excSignal_apply_of_mem (hsub hi), excSignal_apply_of_mem hi]
  · by_cases hi2 : i ∈ N_e₂
    · rw [excSignal_apply_of_mem hi2, excSignal_apply_of_notMem hi]
    · rw [excSignal_apply_of_notMem hi2, excSignal_apply_of_notMem hi]

/-- Delay-shift a lag-indexed input signal `u : V → ℕ → ℝ` by `s` time steps (`u_r^{k - d - s}`).
-/
def shiftSignal {V : Type*} (u : V → ℕ → ℝ) (s : ℕ) : V → ℕ → ℝ :=
  fun r d ↦ u r (d + s)

/-- Definitional unfolding of `shiftSignal`. -/
lemma shiftSignal_def {V : Type*} (u : V → ℕ → ℝ) (s : ℕ) :
    shiftSignal u s = fun r d ↦ u r (d + s) :=
  rfl

/-- Evaluation of `shiftSignal`. -/
@[simp, grind =] theorem shiftSignal_apply {V : Type*} (u : V → ℕ → ℝ) (s : ℕ) (r : V) (d : ℕ) :
    shiftSignal u s r d = u r (d + s) :=
  rfl

/-- Shifting by `0` leaves a lag signal unchanged. -/
@[simp] theorem shiftSignal_zero {V : Type*} (u : V → ℕ → ℝ) : shiftSignal u 0 = u :=
  rfl

/-- Composition of two lag shifts adds their delays. -/
theorem shiftSignal_add {V : Type*} (u : V → ℕ → ℝ) (s₁ s₂ : ℕ) :
    shiftSignal (shiftSignal u s₁) s₂ = shiftSignal u (s₂ + s₁) := by
  ext r d
  simp only [shiftSignal_apply, Nat.add_assoc]

/-- Masking commutes with lag shifting. -/
@[simp] theorem excSignal_shiftSignal {V : Type*} (N_e : Finset V) (u : V → ℕ → ℝ) (s : ℕ) :
    excSignal N_e (shiftSignal u s) = shiftSignal (excSignal N_e u) s := by
  ext r d
  by_cases hr : r ∈ N_e <;> simp [hr]

/-- Extract the lag-indexed past signal at time `k : ℤ` from a two-sided time-indexed signal
`u : ℤ → V → ℝ`, sending `(r, d)` to `u (k - d) r`. -/
def lagSample {V : Type*} (u : ℤ → V → ℝ) (k : ℤ) : V → ℕ → ℝ :=
  fun r d ↦ u (k - d) r

/-- Definitional unfolding of `lagSample`. -/
lemma lagSample_def {V : Type*} (u : ℤ → V → ℝ) (k : ℤ) :
    lagSample u k = fun r (d : ℕ) ↦ u (k - (d : ℤ)) r :=
  rfl

/-- Evaluation of `lagSample`. -/
@[simp, grind =] theorem lagSample_apply {V : Type*} (u : ℤ → V → ℝ) (k : ℤ) (r : V) (d : ℕ) :
    lagSample u k r d = u (k - d) r :=
  rfl

/-- Shifting `lagSample u k` by `s` steps agrees with sampling `u` at time `k - s`. -/
@[simp] theorem shiftSignal_lagSample {V : Type*} (u : ℤ → V → ℝ) (k : ℤ) (s : ℕ) :
    shiftSignal (lagSample u k) s = lagSample u (k - s) := by
  ext r d
  simp only [shiftSignal_apply, lagSample_apply, Nat.cast_add]
  ring_nf

/-- Every lag signal `v : V → ℕ → ℝ` arises as `lagSample u k` for a suitable two-sided signal
`u : ℤ → V → ℝ`. -/
theorem lagSample_surjective {V : Type*} (k : ℤ) :
    Function.Surjective (fun u : ℤ → V → ℝ ↦ lagSample u k) := by
  intro v
  refine ⟨fun t r ↦ if t ≤ k then v r (k - t).toNat else 0, ?_⟩
  ext r d
  have hle : k - (d : ℤ) ≤ k := by omega
  simp [lagSample_apply, hle]

/-- Evaluate the causal node output `y_i^{k - d}` at lag `d : ℕ` on an acyclic digraph `G` with
positive edge delays `m`, edge functions `f`, and lag-indexed external signal `u : V → ℕ → ℝ`, by
well-founded recursion on `Relation.TransGen G.Adj`. -/
noncomputable def evalOutput {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (u : V → ℕ → ℝ) (i : V) (d : ℕ) : ℝ := by
  classical
  exact (wellFounded_transGen_adj hG).fix (C := fun _ ↦ ℕ → ℝ) (fun v ih t ↦
    (∑ j : V, if h : G.Adj j v then
      f v j (ih j (Relation.TransGen.single h) (t + (m v j : ℕ))) else 0) + u v (t + 1)) i d

/-- Recursive equation satisfied by `evalOutput` at every vertex `i` and lag `d`. -/
theorem evalOutput_eq {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (u : V → ℕ → ℝ) (i : V) (d : ℕ) :
    evalOutput hG m f u i d =
      (∑ j ∈ inNeighbors G i, f i j (evalOutput hG m f u j (d + m i j))) + u i (d + 1) := by
  classical
  conv_lhs => rw [evalOutput, WellFounded.fix_eq]
  rw [inNeighbors_def, Finset.sum_filter]
  congr 1

/-- At a source node `i`, `evalOutput` reduces directly to its external signal `u i (d + 1)`. -/
theorem evalOutput_of_isSource {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (u : V → ℕ → ℝ) {i : V} (hi : G.IsSource i)
    (d : ℕ) : evalOutput hG m f u i d = u i (d + 1) := by
  rw [evalOutput_eq, inNeighbors_eq_empty_of_isSource hi, Finset.sum_empty, zero_add]

/-- Evaluating `evalOutput` at lag `d + s` equals evaluating at lag `d` on `shiftSignal u s`. -/
theorem evalOutput_add_shift {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (u : V → ℕ → ℝ) (i : V) (d s : ℕ) :
    evalOutput hG m f u i (d + s) = evalOutput hG m f (shiftSignal u s) i d := by
  induction i using (wellFounded_transGen_adj hG).induction generalizing d with
  | h i ih =>
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : Relation.TransGen G.Adj j i := .single (mem_inNeighbors_iff.mp hj)
      have hadd : d + s + (m i j : ℕ) = d + (m i j : ℕ) + s := by omega
      rw [hadd, ih j hji (d + (m i j : ℕ))]
    · simp only [shiftSignal_apply]
      congr 1
      omega

/-- Congruence of `evalOutput` with respect to edge functions on ancestors of `i`. -/
theorem evalOutput_congr_reach {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (u : V → ℕ → ℝ) (i : V)
    (hf : ∀ a b : V, Relation.ReflTransGen G.Adj a i → G.Adj b a → f a b = f' a b) (d : ℕ) :
    evalOutput hG m f u i d = evalOutput hG m f' u i d := by
  induction i using (wellFounded_transGen_adj hG).induction generalizing d with
  | h i ih =>
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
    have hfj : ∀ a b : V, Relation.ReflTransGen G.Adj a j → G.Adj b a → f a b = f' a b :=
      fun a b haj hab ↦ hf a b (haj.tail hji) hab
    rw [hf i j .refl hji, ih j (.single hji) hfj (d + m i j)]

/-- Congruence of `evalOutput` when `f` and `f'` agree on all directed edges of `G`. -/
theorem evalOutput_congr_f {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (u : V → ℕ → ℝ)
    (hf : ∀ ⦃a b : V⦄, G.Adj b a → f a b = f' a b) (i : V) (d : ℕ) :
    evalOutput hG m f u i d = evalOutput hG m f' u i d :=
  evalOutput_congr_reach hG m u i (fun _ _ _ hab ↦ hf hab) d

/-- Congruence of `evalOutput` when `f` and `f'` agree on every realized argument
`evalOutput hG m f u b d` along directed edges `G.Adj b a`. -/
theorem evalOutput_congr_on_outputs {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (u : V → ℕ → ℝ)
    (hf : ∀ ⦃a b : V⦄ (d : ℕ), G.Adj b a →
      f a b (evalOutput hG m f u b d) = f' a b (evalOutput hG m f u b d))
    (i : V) (d : ℕ) : evalOutput hG m f u i d = evalOutput hG m f' u i d := by
  induction i using (wellFounded_transGen_adj hG).induction generalizing d with
  | h i ih =>
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
    rw [← ih j (.single hji) (d + m i j), hf (d + m i j) hji]

/-- `evalOutput` at `(i, d)` depends only on input values `u r t` for ancestors `r` of `i` and
lags `t ≥ d + 1`. -/
theorem evalOutput_eq_of_eqOn {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) {u u' : V → ℕ → ℝ} (i : V) (d : ℕ)
    (hu : ∀ r t, Relation.ReflTransGen G.Adj r i → d + 1 ≤ t → u r t = u' r t) :
    evalOutput hG m f u i d = evalOutput hG m f u' i d := by
  induction i using (wellFounded_transGen_adj hG).induction generalizing d with
  | h i ih =>
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
      have huj : ∀ r t, Relation.ReflTransGen G.Adj r j → (d + (m i j : ℕ)) + 1 ≤ t →
          u r t = u' r t := fun r t hrj ht ↦ hu r t (hrj.tail hji) (by omega)
      rw [ih j (.single hji) (d + m i j) huj]
    · exact hu i (d + 1) .refl le_rfl

/-- Finite-horizon dependence of `evalOutput`: for each vertex `i`, there exists a lag bound `B`
such that `evalOutput` at `(i, d)` depends only on `u r t` with `d + 1 ≤ t ≤ d + B`. -/
theorem evalOutput_finite_horizon {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (i : V) :
    ∃ B : ℕ, ∀ (d : ℕ) (u u' : V → ℕ → ℝ),
      (∀ r t, Relation.ReflTransGen G.Adj r i → d + 1 ≤ t → t ≤ d + B → u r t = u' r t) →
      evalOutput hG m f u i d = evalOutput hG m f u' i d := by
  induction i using (wellFounded_transGen_adj hG).induction with
  | h i ih =>
    have hch : ∀ j ∈ inNeighbors G i, ∃ B : ℕ, ∀ (d : ℕ) (u u' : V → ℕ → ℝ),
        (∀ r t, Relation.ReflTransGen G.Adj r j → d + 1 ≤ t → t ≤ d + B → u r t = u' r t) →
        evalOutput hG m f u j d = evalOutput hG m f u' j d :=
      fun j hj ↦ ih j (.single (mem_inNeighbors_iff.mp hj))
    choose Bj hBj using hch
    let B : ℕ := max 1 ((inNeighbors G i).attach.sup fun j ↦ (m i j.1 : ℕ) + Bj j.1 j.2)
    refine ⟨B, fun d u u' hu ↦ ?_⟩
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
      have hleB : (m i j : ℕ) + Bj j hj ≤ B :=
        le_trans (Finset.le_sup (f := fun x : {x // x ∈ inNeighbors G i} ↦
          (m i x.1 : ℕ) + Bj x.1 x.2) (Finset.mem_attach _ ⟨j, hj⟩)) (le_max_right _ _)
      congr 1
      refine hBj j hj (d + m i j) u u' fun r t hrj ht1 ht2 ↦ ?_
      exact hu r t (hrj.tail hji) (by omega) (by omega)
    · exact hu i (d + 1) .refl le_rfl (by omega)

/-- When all edge functions vanish at `0`, a signal vanishing from lag `d + 1` onward produces zero
output at lag `d`. -/
theorem evalOutput_zero_of_zero {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f : V → V → ℝ → ℝ} (hf0 : ∀ ⦃a b : V⦄, G.Adj b a → f a b 0 = 0)
    {u : V → ℕ → ℝ} (i : V) (d : ℕ)
    (hu : ∀ r t, Relation.ReflTransGen G.Adj r i → d + 1 ≤ t → u r t = 0) :
    evalOutput hG m f u i d = 0 := by
  induction i using (wellFounded_transGen_adj hG).induction generalizing d with
  | h i ih =>
    rw [evalOutput_eq, hu i (d + 1) .refl le_rfl, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
    have hij : evalOutput hG m f u j (d + m i j) = 0 :=
      ih j (.single hji) (d + m i j) fun r t hrj ht ↦ hu r t (hrj.tail hji) (by omega)
    rw [hij, hf0 hji]

/-- An unexcited source node always has zero output at every lag. -/
theorem evalOutput_eq_zero_of_isSource_of_notMem {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) {N_e : Finset V}
    (u : V → ℕ → ℝ) {i : V} (hi : G.IsSource i) (hnot : i ∉ N_e) (d : ℕ) :
    evalOutput hG m f (excSignal N_e u) i d = 0 := by
  rw [evalOutput_of_isSource hG m f _ hi, excSignal_apply_of_notMem hnot]

/-- Continuity of `evalOutput` with respect to an auxiliary parameter space `E` when the edge
functions and input signals vary continuously. -/
theorem evalOutput_continuous {V E : Type*} [Fintype V] [TopologicalSpace E] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {f : V → V → ℝ → ℝ}
    (hf : ∀ ⦃a b : V⦄, G.Adj b a → Continuous (f a b))
    {u : E → V → ℕ → ℝ} (hu : ∀ r d, Continuous (fun p ↦ u p r d)) (i : V) (d : ℕ) :
    Continuous (fun p ↦ evalOutput hG m f (u p) i d) := by
  induction i using (wellFounded_transGen_adj hG).induction generalizing d with
  | h i ih =>
    have hfun : (fun p ↦ evalOutput hG m f (u p) i d) =
        fun p ↦ (∑ j ∈ inNeighbors G i,
          f i j (evalOutput hG m f (u p) j (d + m i j))) + u p i (d + 1) := by
      ext p
      exact evalOutput_eq hG m f (u p) i d
    rw [hfun]
    refine (continuous_finsetSum _ fun j hj ↦ ?_).add (hu i (d + 1))
    have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
    exact (hf hji).comp (ih j (.single hji) (d + m i j))

/-- The causal input–output map `F_i(u)` at node `i` with excited node set `N_e`, defined as the
sum over in-neighbors `j` of `f i j (y_j^{k - m_{i,j}})`. -/
noncomputable def ioMap {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) (u : V → ℕ → ℝ) : ℝ :=
  ∑ j ∈ inNeighbors G i, f i j (evalOutput hG m f (excSignal N_e u) j (m i j))

/-- Definitional unfolding of `ioMap`. -/
lemma ioMap_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) (u : V → ℕ → ℝ) :
    ioMap hG m f N_e i u =
      ∑ j ∈ inNeighbors G i, f i j (evalOutput hG m f (excSignal N_e u) j (m i j)) :=
  rfl

/-- Decomposition of the lag-0 output as `y_i^k = u_i^{k-1} + F_i(u)` (with `u_i^{k-1} = 0` when
`i ∉ N_e`). -/
theorem evalOutput_zero_eq {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) (u : V → ℕ → ℝ) :
    evalOutput hG m f (excSignal N_e u) i 0 = excSignal N_e u i 1 + ioMap hG m f N_e i u := by
  rw [evalOutput_eq, ioMap_def, add_comm]
  simp only [Nat.zero_add]

/-- Lag-0 output decomposition when `i ∈ N_e`. -/
theorem evalOutput_zero_eq_of_mem {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) {N_e : Finset V} {i : V} (hi : i ∈ N_e)
    (u : V → ℕ → ℝ) :
    evalOutput hG m f (excSignal N_e u) i 0 = u i 1 + ioMap hG m f N_e i u := by
  rw [evalOutput_zero_eq, excSignal_apply_of_mem hi]

/-- Lag-0 output decomposition when `i ∉ N_e`. -/
theorem evalOutput_zero_eq_of_notMem {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) {N_e : Finset V} {i : V} (hi : i ∉ N_e)
    (u : V → ℕ → ℝ) :
    evalOutput hG m f (excSignal N_e u) i 0 = ioMap hG m f N_e i u := by
  rw [evalOutput_zero_eq, excSignal_apply_of_notMem hi, zero_add]

/-- At any source node `i`, the causal input–output map `ioMap` vanishes identically. -/
theorem ioMap_of_isSource {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) {i : V} (hi : G.IsSource i)
    (u : V → ℕ → ℝ) : ioMap hG m f N_e i u = 0 := by
  rw [ioMap_def, inNeighbors_eq_empty_of_isSource hi, Finset.sum_empty]

/-- Recursive expansion of `ioMap` in terms of in-neighbors' excitation inputs and shifted
input–output maps `F_j^{(m_{i,j})}`. -/
theorem ioMap_eq_sum_inNeighbors {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) (u : V → ℕ → ℝ) :
    ioMap hG m f N_e i u =
      ∑ j ∈ inNeighbors G i,
        f i j (excSignal N_e u j (m i j + 1) + ioMap hG m f N_e j (shiftSignal u (m i j))) := by
  rw [ioMap_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hshift : evalOutput hG m f (excSignal N_e u) j (0 + m i j) =
      evalOutput hG m f (excSignal N_e (shiftSignal u (m i j))) j 0 := by
    rw [evalOutput_add_shift, excSignal_shiftSignal]
  rw [Nat.zero_add] at hshift
  rw [hshift, evalOutput_zero_eq]
  simp only [excSignal_shiftSignal, shiftSignal_apply]
  congr 3
  omega

/-- Congruence of `ioMap` with respect to edge functions on ancestors of `i`. -/
theorem ioMap_congr_reach {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (N_e : Finset V) (i : V)
    (hf : ∀ a b : V, Relation.ReflTransGen G.Adj a i → G.Adj b a → f a b = f' a b)
    (u : V → ℕ → ℝ) : ioMap hG m f N_e i u = ioMap hG m f' N_e i u := by
  rw [ioMap_def, ioMap_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
  rw [hf i j .refl hji]
  congr 1
  exact evalOutput_congr_reach hG m _ j (fun a b haj hab ↦ hf a b (haj.tail hji) hab) (m i j)

/-- Congruence of `ioMap` when `f` and `f'` agree on all directed edges of `G`. -/
theorem ioMap_congr_f {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (N_e : Finset V)
    (hf : ∀ ⦃a b : V⦄, G.Adj b a → f a b = f' a b) (i : V) (u : V → ℕ → ℝ) :
    ioMap hG m f N_e i u = ioMap hG m f' N_e i u :=
  ioMap_congr_reach hG m N_e i (fun _ _ _ hab ↦ hf hab) u

/-- Congruence of `ioMap` when `f` and `f'` agree on every realized excited argument
`evalOutput hG m f (excSignal N_e u) b d` along directed edges `G.Adj b a`. -/
theorem ioMap_congr_on_outputs {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (N_e : Finset V) (u : V → ℕ → ℝ)
    (hf : ∀ ⦃a b : V⦄ (d : ℕ), G.Adj b a →
      f a b (evalOutput hG m f (excSignal N_e u) b d) =
        f' a b (evalOutput hG m f (excSignal N_e u) b d))
    (i : V) : ioMap hG m f N_e i u = ioMap hG m f' N_e i u := by
  rw [ioMap_def, ioMap_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
  rw [← evalOutput_congr_on_outputs hG m (excSignal N_e u) hf j (m i j), hf (m i j) hji]

/-- `ioMap` at node `i` depends only on excited ancestors `r ∈ N_e` with `TransGen G.Adj r i`
and lags `t ≥ 2`. -/
theorem ioMap_eq_of_eqOn {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) {u u' : V → ℕ → ℝ}
    (hu : ∀ r ∈ N_e, Relation.TransGen G.Adj r i → ∀ t ≥ 2, u r t = u' r t) :
    ioMap hG m f N_e i u = ioMap hG m f N_e i u' := by
  rw [ioMap_def, ioMap_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
  congr 1
  refine evalOutput_eq_of_eqOn hG m f j (m i j) fun r t hrj ht ↦ ?_
  by_cases hr : r ∈ N_e
  · rw [excSignal_apply_of_mem hr, excSignal_apply_of_mem hr]
    exact hu r hr (TransGen.tail' hrj hji) t (by have := (m i j).pos; omega)
  · rw [excSignal_apply_of_notMem hr, excSignal_apply_of_notMem hr]

/-- Finite-horizon dependence of `ioMap`: for each node `i`, there is a finite lag horizon `M`
such that `ioMap` depends only on `u r t` for `r ∈ N_e`, `TransGen G.Adj r i`, and `2 ≤ t ≤ M`. -/
theorem ioMap_finite_horizon {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) :
    ∃ M : ℕ, ∀ u u' : V → ℕ → ℝ,
      (∀ r ∈ N_e, Relation.TransGen G.Adj r i → ∀ t, 2 ≤ t → t ≤ M → u r t = u' r t) →
      ioMap hG m f N_e i u = ioMap hG m f N_e i u' := by
  have hch : ∀ j ∈ inNeighbors G i, ∃ B : ℕ, ∀ (d : ℕ) (u u' : V → ℕ → ℝ),
      (∀ r t, Relation.ReflTransGen G.Adj r j → d + 1 ≤ t → t ≤ d + B → u r t = u' r t) →
      evalOutput hG m f u j d = evalOutput hG m f u' j d :=
    fun j _ ↦ evalOutput_finite_horizon hG m f j
  choose Bj hBj using hch
  let M : ℕ := (inNeighbors G i).attach.sup fun j ↦ (m i j.1 : ℕ) + Bj j.1 j.2
  refine ⟨M, fun u u' hu ↦ ?_⟩
  rw [ioMap_def, ioMap_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
  have hleM : (m i j : ℕ) + Bj j hj ≤ M :=
    Finset.le_sup (f := fun x : {x // x ∈ inNeighbors G i} ↦ (m i x.1 : ℕ) + Bj x.1 x.2)
      (Finset.mem_attach _ ⟨j, hj⟩)
  congr 1
  refine hBj j hj (m i j) (excSignal N_e u) (excSignal N_e u') fun r t hrj ht1 ht2 ↦ ?_
  by_cases hr : r ∈ N_e
  · rw [excSignal_apply_of_mem hr, excSignal_apply_of_mem hr]
    exact hu r hr (TransGen.tail' hrj hji) t (by have := (m i j).pos; omega) (by omega)
  · rw [excSignal_apply_of_notMem hr, excSignal_apply_of_notMem hr]

/-- When all edge functions vanish at `0`, `ioMap` sends the zero signal to `0`. -/
theorem ioMap_zero_signal {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f : V → V → ℝ → ℝ} (hf0 : ∀ ⦃a b : V⦄, G.Adj b a → f a b 0 = 0)
    (N_e : Finset V) (i : V) : ioMap hG m f N_e i 0 = 0 := by
  rw [ioMap_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
  have hj0 : evalOutput hG m f (excSignal N_e 0) j (m i j) = 0 :=
    evalOutput_zero_of_zero hG m hf0 j (m i j) fun r t _ _ ↦ by
      by_cases hr : r ∈ N_e
      · simp [hr]
      · simp [hr]
  rw [hj0, hf0 hji]

/-- Continuity of `ioMap` with respect to an auxiliary parameter space `E` when the edge
functions and input signals vary continuously. -/
theorem ioMap_continuous {V E : Type*} [Fintype V] [TopologicalSpace E] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {f : V → V → ℝ → ℝ}
    (hf : ∀ ⦃a b : V⦄, G.Adj b a → Continuous (f a b)) (N_e : Finset V)
    {u : E → V → ℕ → ℝ} (hu : ∀ r d, Continuous (fun p ↦ u p r d)) (i : V) :
    Continuous (fun p ↦ ioMap hG m f N_e i (u p)) := by
  have hfun : (fun p ↦ ioMap hG m f N_e i (u p)) =
      fun p ↦ ∑ j ∈ inNeighbors G i, f i j (evalOutput hG m f (excSignal N_e (u p)) j (m i j)) :=
    rfl
  rw [hfun]
  refine continuous_finsetSum _ fun j hj ↦ ?_
  have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
  refine (hf hji).comp (evalOutput_continuous hG m hf (fun r d ↦ ?_) j (m i j))
  by_cases hr : r ∈ N_e
  · simpa [excSignal_apply_of_mem hr] using hu r d
  · simpa [excSignal_apply_of_notMem hr] using continuous_const

/-- A two-sided trajectory `y : ℤ → V → ℝ` satisfies the causal nonlinear network recurrence for a
two-sided excitation signal `u : ℤ → V → ℝ` and excited set `N_e`. -/
def IsTrajectory {V : Type*} [Fintype V] (G : Digraph V) (m : V → V → ℕ+)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (u y : ℤ → V → ℝ) : Prop := by
  classical
  exact ∀ (k : ℤ) (i : V),
    y k i = (∑ j ∈ inNeighbors G i, f i j (y (k - (m i j : ℤ)) j)) +
      if i ∈ N_e then u (k - 1) i else 0

/-- Definitional unfolding of `IsTrajectory`. -/
lemma isTrajectory_def {V : Type*} [Fintype V] (G : Digraph V) (m : V → V → ℕ+)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (u y : ℤ → V → ℝ) :
    IsTrajectory G m f N_e u y = by
      classical
      exact ∀ (k : ℤ) (i : V),
        y k i = (∑ j ∈ inNeighbors G i, f i j (y (k - (m i j : ℤ)) j)) +
          if i ∈ N_e then u (k - 1) i else 0 :=
  rfl

/-- Characterization of `IsTrajectory`. -/
@[grind =] theorem isTrajectory_iff {V : Type*} [Fintype V] {G : Digraph V} {m : V → V → ℕ+}
    {f : V → V → ℝ → ℝ} {N_e : Finset V} [DecidablePred (· ∈ N_e)] {u y : ℤ → V → ℝ} :
    IsTrajectory G m f N_e u y ↔
      ∀ (k : ℤ) (i : V),
        y k i = (∑ j ∈ inNeighbors G i, f i j (y (k - (m i j : ℤ)) j)) +
          if i ∈ N_e then u (k - 1) i else 0 := by
  classical
  rw [isTrajectory_def]
  refine forall₂_congr fun k i ↦ ?_
  by_cases hi : i ∈ N_e <;> simp [hi]

/-- The unique causal trajectory evaluated at time `k : ℤ` and node `i : V` via `evalOutput`. -/
noncomputable def trajectoryAt {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (u : ℤ → V → ℝ)
    (k : ℤ) (i : V) : ℝ :=
  evalOutput hG m f (excSignal N_e (lagSample u k)) i 0

/-- Definitional unfolding of `trajectoryAt`. -/
lemma trajectoryAt_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (u : ℤ → V → ℝ)
    (k : ℤ) (i : V) :
    trajectoryAt hG m f N_e u k i = evalOutput hG m f (excSignal N_e (lagSample u k)) i 0 :=
  rfl

/-- Decomposition of `trajectoryAt` into the immediate input and `ioMap`. -/
theorem trajectoryAt_eq_add_ioMap {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (u : ℤ → V → ℝ)
    (k : ℤ) (i : V) :
    trajectoryAt hG m f N_e u k i =
      excSignal N_e (lagSample u k) i 1 + ioMap hG m f N_e i (lagSample u k) :=
  evalOutput_zero_eq hG m f N_e i (lagSample u k)

/-- `trajectoryAt` satisfies the two-sided causal recurrence `IsTrajectory`. -/
theorem isTrajectory_trajectoryAt {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (u : ℤ → V → ℝ) :
    IsTrajectory G m f N_e u (trajectoryAt hG m f N_e u) := by
  classical
  rw [isTrajectory_iff]
  intro k i
  rw [trajectoryAt_def, evalOutput_eq]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hshift : evalOutput hG m f (excSignal N_e (lagSample u k)) j (0 + m i j) =
        evalOutput hG m f (excSignal N_e (lagSample u (k - (m i j : ℤ)))) j 0 := by
      rw [evalOutput_add_shift, ← excSignal_shiftSignal, shiftSignal_lagSample]
    rw [hshift, ← trajectoryAt_def]

/-- Every two-sided solution to the causal recurrence equals `trajectoryAt`. -/
theorem IsTrajectory.eq_trajectoryAt {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {m : V → V → ℕ+} {f : V → V → ℝ → ℝ} {N_e : Finset V} {u y : ℤ → V → ℝ}
    (hy : IsTrajectory G m f N_e u y) : y = trajectoryAt hG m f N_e u := by
  classical
  funext k i
  induction i using (wellFounded_transGen_adj hG).induction generalizing k with
  | h i ih =>
    have hy' := isTrajectory_iff.mp hy k i
    have ht' := isTrajectory_iff.mp (isTrajectory_trajectoryAt hG m f N_e u) k i
    rw [hy', ht']
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j (.single (mem_inNeighbors_iff.mp hj)) (k - (m i j : ℤ))]

/-- Existence and uniqueness of the two-sided trajectory for any external signal `u`. -/
theorem existsUnique_isTrajectory {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (u : ℤ → V → ℝ) :
    ∃! y : ℤ → V → ℝ, IsTrajectory G m f N_e u y :=
  ⟨trajectoryAt hG m f N_e u, isTrajectory_trajectoryAt hG m f N_e u,
    fun _ hy ↦ hy.eq_trajectoryAt hG⟩

end CausalDynamics

/-! ### 3. Identification Patterns, Measured Functions, and Identifiability -/

section Identifiability

/-- An identification pattern `(N^e, N^m)` specifying the excited nodes `excited` and measured
nodes `measured`. -/
@[ext]
structure IdentificationPattern (V : Type*) where
  /-- The set of excited nodes `N^e`. -/
  excited : Finset V
  /-- The set of measured nodes `N^m`. -/
  measured : Finset V

/-- Modify an identification pattern to measure all nodes while keeping the excited set fixed. -/
def IdentificationPattern.withFullMeasurement {V : Type*} [Fintype V]
    (P : IdentificationPattern V) : IdentificationPattern V :=
  ⟨P.excited, Finset.univ⟩

/-- Modify an identification pattern to excite all nodes while keeping the measured set fixed. -/
def IdentificationPattern.withFullExcitation {V : Type*} [Fintype V]
    (P : IdentificationPattern V) : IdentificationPattern V :=
  ⟨Finset.univ, P.measured⟩

/-- Evaluation of `withFullMeasurement`. -/
@[simp] theorem IdentificationPattern.withFullMeasurement_excited {V : Type*} [Fintype V]
    (P : IdentificationPattern V) : P.withFullMeasurement.excited = P.excited :=
  rfl

/-- Evaluation of `withFullMeasurement` measured set. -/
@[simp] theorem IdentificationPattern.withFullMeasurement_measured {V : Type*} [Fintype V]
    (P : IdentificationPattern V) : P.withFullMeasurement.measured = Finset.univ :=
  rfl

/-- Evaluation of `withFullExcitation` excited set. -/
@[simp] theorem IdentificationPattern.withFullExcitation_excited {V : Type*} [Fintype V]
    (P : IdentificationPattern V) : P.withFullExcitation.excited = Finset.univ :=
  rfl

/-- Evaluation of `withFullExcitation` measured set. -/
@[simp] theorem IdentificationPattern.withFullExcitation_measured {V : Type*} [Fintype V]
    (P : IdentificationPattern V) : P.withFullExcitation.measured = P.measured :=
  rfl

/-- The number of identification actions `N^{m,e} = |N^e| + |N^m|` of an identification pattern.
-/
def IdentificationPattern.numActions {V : Type*} (P : IdentificationPattern V) : ℕ :=
  P.excited.card + P.measured.card

/-- Definitional unfolding of `IdentificationPattern.numActions`. -/
lemma IdentificationPattern.numActions_def {V : Type*} (P : IdentificationPattern V) :
    P.numActions = P.excited.card + P.measured.card :=
  rfl

/-- If every vertex is either excited or measured, the number of identification actions is at least
the number of vertices. -/
theorem IdentificationPattern.card_le_numActions_of_forall_mem {V : Type*} [Fintype V]
    {P : IdentificationPattern V} (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) :
    Fintype.card V ≤ P.numActions := by
  classical
  have huniv : P.excited ∪ P.measured = Finset.univ := by
    ext v
    simpa [Finset.mem_union] using hcover v
  calc
    Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ = (P.excited ∪ P.measured).card := by rw [huniv]
    _ ≤ P.excited.card + P.measured.card := Finset.card_union_le P.excited P.measured

/-- When every vertex is excited or measured, `P.numActions = Fintype.card V` if and only if
`P.excited` and `P.measured` partition `V`. -/
theorem IdentificationPattern.numActions_eq_card_iff_disjoint {V : Type*} [Fintype V]
    {P : IdentificationPattern V} (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) :
    P.numActions = Fintype.card V ↔ Disjoint P.excited P.measured := by
  classical
  have huniv : P.excited ∪ P.measured = Finset.univ := by
    ext v
    simpa [Finset.mem_union] using hcover v
  have hunion : (P.excited ∪ P.measured).card + (P.excited ∩ P.measured).card =
      P.excited.card + P.measured.card := Finset.card_union_add_card_inter P.excited P.measured
  rw [huniv, Finset.card_univ] at hunion
  rw [IdentificationPattern.numActions_def, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.card_eq_zero]
  omega

/-- Whenever `P.numActions` strictly exceeds `Fintype.card V`, at least one vertex is both
excited and measured. -/
theorem IdentificationPattern.exists_mem_excited_and_measured_of_card_lt_numActions
    {V : Type*} [Fintype V] {P : IdentificationPattern V} (hlt : Fintype.card V < P.numActions) :
    ∃ v : V, v ∈ P.excited ∧ v ∈ P.measured := by
  classical
  have hunion : (P.excited ∪ P.measured).card + (P.excited ∩ P.measured).card =
      P.numActions := by
    rw [IdentificationPattern.numActions_def]
    exact Finset.card_union_add_card_inter P.excited P.measured
  have hle : (P.excited ∪ P.measured).card ≤ Fintype.card V :=
    (Finset.card_le_univ _).trans_eq Finset.card_univ
  have hpos : 0 < (P.excited ∩ P.measured).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, Finset.mem_inter.mp hv⟩

/-- The indexed family of measured input–output functions `{F_i | i ∈ N^m}` associated with an
identification pattern `P`. -/
noncomputable def measuredFunctions {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (P : IdentificationPattern V) :
    ↥P.measured → (V → ℕ → ℝ) → ℝ :=
  fun i ↦ ioMap hG m f P.excited i.1

/-- Definitional unfolding of `measuredFunctions`. -/
lemma measuredFunctions_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (P : IdentificationPattern V) :
    measuredFunctions hG m f P = fun i ↦ ioMap hG m f P.excited i.1 :=
  rfl

/-- Evaluation of `measuredFunctions` at a measured node `i`. -/
@[simp, grind =] theorem measuredFunctions_apply {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (P : IdentificationPattern V)
    (i : ↥P.measured) (u : V → ℕ → ℝ) :
    measuredFunctions hG m f P i u = ioMap hG m f P.excited i.1 u :=
  rfl

/-- Equality of measured function families is equivalent to nodewise equality of `ioMap` on
`P.measured`. -/
theorem measuredFunctions_eq_iff {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (P : IdentificationPattern V) :
    measuredFunctions hG m f P = measuredFunctions hG m f' P ↔
      ∀ i ∈ P.measured, ioMap hG m f P.excited i = ioMap hG m f' P.excited i := by
  constructor
  · intro h i hi
    exact congrFun h ⟨i, hi⟩
  · intro h
    funext ⟨i, hi⟩
    exact h i hi

/-- Equality of measured function families is equivalent to equality of lag-0 node outputs
`evalOutput ... i 0` on `P.measured`. -/
theorem measuredFunctions_eq_iff_evalOutput {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (P : IdentificationPattern V) :
    measuredFunctions hG m f P = measuredFunctions hG m f' P ↔
      ∀ i ∈ P.measured, ∀ u : V → ℕ → ℝ,
        evalOutput hG m f (excSignal P.excited u) i 0 =
          evalOutput hG m f' (excSignal P.excited u) i 0 := by
  rw [measuredFunctions_eq_iff]
  refine forall₂_congr fun i _ ↦ ?_
  simp only [evalOutput_zero_eq, add_right_inj, funext_iff]

/-- Equality of measured function families is equivalent to equality of all two-sided measured
trajectories `y_i^k`. -/
theorem measuredFunctions_eq_iff_trajectoryAt {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {f f' : V → V → ℝ → ℝ} (P : IdentificationPattern V) :
    measuredFunctions hG m f P = measuredFunctions hG m f' P ↔
      ∀ i ∈ P.measured, ∀ (u : ℤ → V → ℝ) (k : ℤ),
        trajectoryAt hG m f P.excited u k i = trajectoryAt hG m f' P.excited u k i := by
  rw [measuredFunctions_eq_iff]
  constructor
  · intro h i hi u k
    rw [trajectoryAt_eq_add_ioMap, trajectoryAt_eq_add_ioMap, h i hi]
  · intro h i hi
    funext v
    obtain ⟨u, hu⟩ := lagSample_surjective (V := V) 0 v
    change lagSample u 0 = v at hu
    have h0 := h i hi u 0
    rw [trajectoryAt_eq_add_ioMap, trajectoryAt_eq_add_ioMap, hu] at h0
    exact add_left_cancel h0

/-- An edge-function family `f` belongs to class `C` on `G` if `C (f i j)` holds for every
directed arc `G.Adj j i`. -/
def EdgeInClass {V : Type*} (G : Digraph V) (C : (ℝ → ℝ) → Prop) (f : V → V → ℝ → ℝ) : Prop :=
  ∀ ⦃i j : V⦄, G.Adj j i → C (f i j)

/-- Definitional unfolding of `EdgeInClass`. -/
lemma edgeInClass_def {V : Type*} (G : Digraph V) (C : (ℝ → ℝ) → Prop) (f : V → V → ℝ → ℝ) :
    EdgeInClass G C f = ∀ ⦃i j : V⦄, G.Adj j i → C (f i j) :=
  rfl

/-- Characterization of `EdgeInClass`. -/
@[grind =] theorem edgeInClass_iff {V : Type*} {G : Digraph V} {C : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} : EdgeInClass G C f ↔ ∀ ⦃i j : V⦄, G.Adj j i → C (f i j) :=
  .rfl

/-- An edge-function family `f` is nonzero on every directed arc `G.Adj j i` of `G`. -/
def NonzeroOnEdges {V : Type*} (G : Digraph V) (f : V → V → ℝ → ℝ) : Prop :=
  ∀ ⦃i j : V⦄, G.Adj j i → f i j ≠ 0

/-- Definitional unfolding of `NonzeroOnEdges`. -/
lemma nonzeroOnEdges_def {V : Type*} (G : Digraph V) (f : V → V → ℝ → ℝ) :
    NonzeroOnEdges G f = ∀ ⦃i j : V⦄, G.Adj j i → f i j ≠ 0 :=
  rfl

/-- Characterization of `NonzeroOnEdges`. -/
@[grind =] theorem nonzeroOnEdges_iff {V : Type*} {G : Digraph V} {f : V → V → ℝ → ℝ} :
    NonzeroOnEdges G f ↔ ∀ ⦃i j : V⦄, G.Adj j i → f i j ≠ 0 :=
  .rfl

/-- Identifiability of edge `(i, j)` (arc `j → i`) at a given edge-function family `f` in class
`C` under identification pattern `P`. -/
def EdgeIdentifiableAt {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) (i j : V) : Prop :=
  ∀ f' : V → V → ℝ → ℝ, EdgeInClass G C f' →
    measuredFunctions hG m f P = measuredFunctions hG m f' P →
    f i j = f' i j

/-- Definitional unfolding of `EdgeIdentifiableAt`. -/
lemma edgeIdentifiableAt_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) (i j : V) :
    EdgeIdentifiableAt hG m P C f i j =
      (∀ f' : V → V → ℝ → ℝ, EdgeInClass G C f' →
        measuredFunctions hG m f P = measuredFunctions hG m f' P →
        f i j = f' i j) :=
  rfl

/-- Characterization of `EdgeIdentifiableAt`. -/
@[grind =] theorem edgeIdentifiableAt_iff {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) (i j : V) :
    EdgeIdentifiableAt hG m P C f i j ↔
      ∀ f' : V → V → ℝ → ℝ, EdgeInClass G C f' →
        (∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q) →
        f i j = f' i j := by
  simp only [edgeIdentifiableAt_def, measuredFunctions_eq_iff]

/-- Network identifiability at a given edge-function family `f` in class `C` under identification
pattern `P`. -/
def NetworkIdentifiableAt {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) : Prop :=
  ∀ ⦃i j : V⦄, G.Adj j i → EdgeIdentifiableAt hG m P C f i j

/-- Definitional unfolding of `NetworkIdentifiableAt`. -/
lemma networkIdentifiableAt_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) :
    NetworkIdentifiableAt hG m P C f =
      (∀ ⦃i j : V⦄, G.Adj j i → EdgeIdentifiableAt hG m P C f i j) :=
  rfl

/-- Characterization of `NetworkIdentifiableAt`. -/
@[grind =] theorem networkIdentifiableAt_iff {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) :
    NetworkIdentifiableAt hG m P C f ↔
      ∀ f' : V → V → ℝ → ℝ, EdgeInClass G C f' →
        (∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q) →
        ∀ ⦃i j : V⦄, G.Adj j i → f i j = f' i j := by
  simp only [networkIdentifiableAt_def, edgeIdentifiableAt_iff]
  exact ⟨fun h f' hf' hm i j hij ↦ h hij f' hf' hm,
    fun h i j hij f' hf' hm ↦ h f' hf' hm hij⟩

/-- Uniform identifiability of edge `(i, j)` (arc `j → i`) across all families in class `C`. -/
def EdgeIdentifiable {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop) (i j : V) : Prop :=
  ∀ f : V → V → ℝ → ℝ, EdgeInClass G C f → EdgeIdentifiableAt hG m P C f i j

/-- Definitional unfolding of `EdgeIdentifiable`. -/
lemma edgeIdentifiable_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop) (i j : V) :
    EdgeIdentifiable hG m P C i j =
      (∀ f : V → V → ℝ → ℝ, EdgeInClass G C f → EdgeIdentifiableAt hG m P C f i j) :=
  rfl

/-- Characterization of `EdgeIdentifiable`. -/
@[grind =] theorem edgeIdentifiable_iff {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (i j : V) :
    EdgeIdentifiable hG m P C i j ↔
      ∀ f f' : V → V → ℝ → ℝ, EdgeInClass G C f → EdgeInClass G C f' →
        (∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q) →
        f i j = f' i j := by
  simp only [edgeIdentifiable_def, edgeIdentifiableAt_iff]
  exact ⟨fun h f f' hf hf' hm ↦ h f hf f' hf' hm, fun h f hf f' hf' hm ↦ h f f' hf hf' hm⟩

/-- Uniform identifiability of all edges of `G` in class `C` under identification pattern `P`. -/
def NetworkIdentifiable {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop) : Prop :=
  ∀ f : V → V → ℝ → ℝ, EdgeInClass G C f → NetworkIdentifiableAt hG m P C f

/-- Definitional unfolding of `NetworkIdentifiable`. -/
lemma networkIdentifiable_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop) :
    NetworkIdentifiable hG m P C =
      (∀ f : V → V → ℝ → ℝ, EdgeInClass G C f → NetworkIdentifiableAt hG m P C f) :=
  rfl

/-- Characterization of `NetworkIdentifiable`. -/
@[grind =] theorem networkIdentifiable_iff {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop) :
    NetworkIdentifiable hG m P C ↔ ∀ ⦃i j : V⦄, G.Adj j i → EdgeIdentifiable hG m P C i j := by
  simp only [networkIdentifiable_def, networkIdentifiableAt_def, edgeIdentifiable_def]
  exact ⟨fun h i j hij f hf ↦ h f hf hij, fun h f hf i j hij ↦ h hij f hf⟩

/-- Adding measured nodes preserves `EdgeIdentifiableAt`. -/
theorem EdgeIdentifiableAt.mono_measured {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hexc : P.excited = P'.excited) (hsub : P.measured ⊆ P'.measured) {C : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} {i j : V} (h : EdgeIdentifiableAt hG m P C f i j) :
    EdgeIdentifiableAt hG m P' C f i j := by
  rw [edgeIdentifiableAt_iff] at h ⊢
  intro f' hf' hm
  exact h f' hf' fun q hq ↦ hexc ▸ hm q (hsub hq)

/-- Adding measured nodes preserves `NetworkIdentifiableAt`. -/
theorem NetworkIdentifiableAt.mono_measured {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hexc : P.excited = P'.excited) (hsub : P.measured ⊆ P'.measured) {C : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} (h : NetworkIdentifiableAt hG m P C f) :
    NetworkIdentifiableAt hG m P' C f :=
  fun _ _ hij ↦ (h hij).mono_measured hG hexc hsub

/-- Adding measured nodes preserves `NetworkIdentifiable`. -/
theorem NetworkIdentifiable.mono_measured {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hexc : P.excited = P'.excited) (hsub : P.measured ⊆ P'.measured) {C : (ℝ → ℝ) → Prop}
    (h : NetworkIdentifiable hG m P C) : NetworkIdentifiable hG m P' C :=
  fun f hf ↦ (h f hf).mono_measured hG hexc hsub

/-- In particular, identifiability under `(N^e, N^m)` implies identifiability under full
measurement `(N^e, V)`. -/
theorem NetworkIdentifiableAt.withFullMeasurement {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P : IdentificationPattern V} {C : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} (h : NetworkIdentifiableAt hG m P C f) :
    NetworkIdentifiableAt hG m P.withFullMeasurement C f :=
  NetworkIdentifiableAt.mono_measured (P := P) (P' := P.withFullMeasurement) hG rfl
    (Finset.subset_univ P.measured) h

/-- Uniform identifiability under `(N^e, N^m)` implies uniform identifiability under full
measurement `(N^e, V)`. -/
theorem NetworkIdentifiable.withFullMeasurement {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P : IdentificationPattern V} {C : (ℝ → ℝ) → Prop}
    (h : NetworkIdentifiable hG m P C) : NetworkIdentifiable hG m P.withFullMeasurement C :=
  NetworkIdentifiable.mono_measured (P := P) (P' := P.withFullMeasurement) hG rfl
    (Finset.subset_univ P.measured) h

/-- Adding excited nodes preserves `EdgeIdentifiableAt`. -/
theorem EdgeIdentifiableAt.mono_excited {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hsub : P.excited ⊆ P'.excited) (hmeas : P.measured = P'.measured) {C : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} {i j : V} (h : EdgeIdentifiableAt hG m P C f i j) :
    EdgeIdentifiableAt hG m P' C f i j := by
  rw [edgeIdentifiableAt_iff] at h ⊢
  intro f' hf' hm
  refine h f' hf' fun q hq ↦ ?_
  have hq' : q ∈ P'.measured := hmeas ▸ hq
  funext u
  have hm' := congrFun (hm q hq') (excSignal P.excited u)
  have hio (g : V → V → ℝ → ℝ) :
      ioMap hG m g P'.excited q (excSignal P.excited u) = ioMap hG m g P.excited q u := by
    simp only [ioMap_def, excSignal_excSignal_of_subset hsub]
  rwa [hio f, hio f'] at hm'

/-- Adding excited nodes preserves `NetworkIdentifiableAt`. -/
theorem NetworkIdentifiableAt.mono_excited {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hsub : P.excited ⊆ P'.excited) (hmeas : P.measured = P'.measured) {C : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} (h : NetworkIdentifiableAt hG m P C f) :
    NetworkIdentifiableAt hG m P' C f :=
  fun _ _ hij ↦ (h hij).mono_excited hG hsub hmeas

/-- Adding excited nodes preserves `NetworkIdentifiable`. -/
theorem NetworkIdentifiable.mono_excited {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hsub : P.excited ⊆ P'.excited) (hmeas : P.measured = P'.measured) {C : (ℝ → ℝ) → Prop}
    (h : NetworkIdentifiable hG m P C) : NetworkIdentifiable hG m P' C :=
  fun f hf ↦ (h f hf).mono_excited hG hsub hmeas

end Identifiability

/-! ### 4. Class of Pure Nonlinear Functions `\mathcal{F}_{Z,NL}` -/

section PureNonlinearClass

/-- A function `f : ℝ → ℝ` belongs to the pure nonlinear surjective class `\mathcal{F}_{Z,NL}`
if it is real-analytic on all of `ℝ`, vanishes at `0`, has at least one nonzero Maclaurin series
coefficient of degree `n ≥ 2`, and is surjective onto `ℝ`. -/
def PureNonlinear (f : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ f Set.univ ∧
    f 0 = 0 ∧
    (∃ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f 0) ≠ 0) ∧
    Set.range f = Set.univ

/-- Definitional unfolding of `PureNonlinear`. -/
lemma pureNonlinear_def (f : ℝ → ℝ) :
    PureNonlinear f =
      (AnalyticOnNhd ℝ f Set.univ ∧
        f 0 = 0 ∧
        (∃ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f 0) ≠ 0) ∧
        Set.range f = Set.univ) :=
  rfl

/-- Characterization of `PureNonlinear`. -/
@[grind =] theorem pureNonlinear_iff {f : ℝ → ℝ} :
    PureNonlinear f ↔
      AnalyticOnNhd ℝ f Set.univ ∧
        f 0 = 0 ∧
        (∃ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f 0) ≠ 0) ∧
        Set.range f = Set.univ :=
  .rfl

/-- A function in `PureNonlinear` is real-analytic on `ℝ`. -/
theorem PureNonlinear.analyticOnNhd {f : ℝ → ℝ} (hf : PureNonlinear f) :
    AnalyticOnNhd ℝ f Set.univ :=
  hf.1

/-- A function in `PureNonlinear` is real-analytic at every point `x : ℝ`. -/
theorem PureNonlinear.analyticAt {f : ℝ → ℝ} (hf : PureNonlinear f) (x : ℝ) :
    AnalyticAt ℝ f x :=
  hf.1 x (Set.mem_univ x)

/-- A function in `PureNonlinear` is everywhere differentiable. -/
theorem PureNonlinear.differentiable {f : ℝ → ℝ} (hf : PureNonlinear f) :
    Differentiable ℝ f :=
  fun x ↦ (hf.analyticAt x).differentiableAt

/-- A function in `PureNonlinear` is smooth (`ContDiff ℝ ⊤`). -/
theorem PureNonlinear.contDiff {f : ℝ → ℝ} (hf : PureNonlinear f) :
    ContDiff ℝ ⊤ f :=
  hf.analyticOnNhd.contDiff

/-- A function in `PureNonlinear` is continuous on `ℝ`. -/
theorem PureNonlinear.continuous {f : ℝ → ℝ} (hf : PureNonlinear f) : Continuous f :=
  hf.analyticOnNhd.continuous

/-- A function in `PureNonlinear` satisfies `f 0 = 0`. -/
theorem PureNonlinear.map_zero {f : ℝ → ℝ} (hf : PureNonlinear f) : f 0 = 0 :=
  hf.2.1

/-- A function in `PureNonlinear` has a nonzero Maclaurin coefficient of degree `n ≥ 2`. -/
theorem PureNonlinear.exists_coeff_taylorSeries_ne_zero {f : ℝ → ℝ} (hf : PureNonlinear f) :
    ∃ n ≥ 2, PowerSeries.coeff n (TauCeti.taylorSeries f 0) ≠ 0 :=
  hf.2.2.1

/-- A function in `PureNonlinear` has range equal to `Set.univ`. -/
theorem PureNonlinear.range_eq_univ {f : ℝ → ℝ} (hf : PureNonlinear f) : Set.range f = Set.univ :=
  hf.2.2.2

/-- A function in `PureNonlinear` is surjective onto `ℝ`. -/
theorem PureNonlinear.surjective {f : ℝ → ℝ} (hf : PureNonlinear f) : Function.Surjective f :=
  Set.range_eq_univ.mp hf.range_eq_univ

/-- A function in `PureNonlinear` is nonzero. -/
theorem PureNonlinear.ne_zero {f : ℝ → ℝ} (hf : PureNonlinear f) : f ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := hf.surjective 1
  simp [h0] at hx

/-- Any family of `PureNonlinear` edge functions automatically satisfies the nonzero-edge
condition on `G`. -/
theorem EdgeInClass.nonzeroOnEdges_of_pureNonlinear {V : Type*} {G : Digraph V}
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f) : NonzeroOnEdges G f :=
  fun _ _ hij ↦ (hf hij).ne_zero

/-- A function in `PureNonlinear` is not affine. -/
theorem PureNonlinear.not_exists_mul_add {f : ℝ → ℝ} (hf : PureNonlinear f) :
    ¬ ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b :=
  (hf.analyticOnNhd.not_exists_mul_add_eq_iff_exists_coeff_taylorSeries_ne_zero 0).mpr
    hf.exists_coeff_taylorSeries_ne_zero

/-- A function in `PureNonlinear` is not linear. -/
theorem PureNonlinear.not_exists_mul {f : ℝ → ℝ} (hf : PureNonlinear f) :
    ¬ ∃ a : ℝ, ∀ x : ℝ, f x = a * x :=
  (hf.analyticOnNhd.not_exists_mul_eq_iff_exists_coeff_taylorSeries_ne_zero hf.map_zero).mpr
    hf.exists_coeff_taylorSeries_ne_zero

/-- A function in `PureNonlinear` has a nonzero higher derivative at every base point `x₀`. -/
theorem PureNonlinear.exists_iteratedDeriv_ne_zero {f : ℝ → ℝ} (hf : PureNonlinear f)
    (x₀ : ℝ) : ∃ n ≥ 2, iteratedDeriv n f x₀ ≠ 0 :=
  (hf.analyticOnNhd.not_exists_mul_add_eq_iff_exists_iteratedDeriv_ne_zero x₀).mp
    hf.not_exists_mul_add

/-- A function in `PureNonlinear` has a nonzero second derivative at some point. -/
theorem PureNonlinear.exists_iteratedDeriv_two_ne_zero {f : ℝ → ℝ} (hf : PureNonlinear f) :
    ∃ x : ℝ, iteratedDeriv 2 f x ≠ 0 :=
  (hf.analyticOnNhd.not_exists_mul_add_eq_iff_exists_iteratedDeriv_two_ne_zero).mp
    hf.not_exists_mul_add

/-- Characterization of `PureNonlinear` replacing the Taylor-coefficient condition with
non-linearity (`¬ ∃ a, ∀ x, f x = a * x`) and surjectivity. -/
theorem pureNonlinear_iff_not_exists_mul {f : ℝ → ℝ} :
    PureNonlinear f ↔
      AnalyticOnNhd ℝ f Set.univ ∧
        f 0 = 0 ∧
        (¬ ∃ a : ℝ, ∀ x : ℝ, f x = a * x) ∧
        Function.Surjective f := by
  refine ⟨fun hf ↦ ⟨hf.analyticOnNhd, hf.map_zero, hf.not_exists_mul, hf.surjective⟩, ?_⟩
  rintro ⟨han, h0, hnl, hsurj⟩
  refine ⟨han, h0, ?_, Set.range_eq_univ.mpr hsurj⟩
  exact (han.not_exists_mul_eq_iff_exists_coeff_taylorSeries_ne_zero h0).mp hnl

/-- Shift rigidity for `PureNonlinear`: if `f ∈ PureNonlinear`, `E` is preconnected, `g, g'` are
continuous with `g y₀ = g' y₀`, and `f (x + g y) = f (x + g' y) + h y`, then `g = g'` and `h = 0`.
-/
theorem PureNonlinear.eq_of_shift_eq_add {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {f : ℝ → ℝ} (hf : PureNonlinear f) {g g' h : E → ℝ} (hg : Continuous g) (hg' : Continuous g')
    (y₀ : E) (heq₀ : g y₀ = g' y₀) (heq : ∀ (x : ℝ) (y : E), f (x + g y) = f (x + g' y) + h y) :
    g = g' ∧ h = 0 :=
  hf.analyticOnNhd.eq_of_shift_eq_add_of_coeff_taylorSeries_ne_zero
    hf.exists_coeff_taylorSeries_ne_zero hg hg' y₀ heq₀ heq

/-- Scaling the output of a `PureNonlinear` map by a nonzero constant preserves `PureNonlinear`. -/
theorem PureNonlinear.const_mul {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf : PureNonlinear f) :
    PureNonlinear (fun x ↦ c * f x) := by
  rw [pureNonlinear_iff_not_exists_mul]
  refine ⟨fun x _ ↦ analyticAt_const.mul (hf.analyticAt x), by simp [hf.map_zero], ?_, ?_⟩
  · rintro ⟨a, ha⟩
    refine hf.not_exists_mul ⟨a / c, fun x ↦ ?_⟩
    have hfx : c * f x = a * x := ha x
    field_simp
    linarith
  · intro y
    obtain ⟨x, hx⟩ := hf.surjective (y / c)
    refine ⟨x, ?_⟩
    dsimp only
    rw [hx]
    field_simp

/-- Scaling the input of a `PureNonlinear` map by a nonzero constant preserves `PureNonlinear`. -/
theorem PureNonlinear.comp_const_mul {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf : PureNonlinear f) :
    PureNonlinear (fun x ↦ f (c * x)) := by
  rw [pureNonlinear_iff_not_exists_mul]
  refine ⟨fun x _ ↦ (hf.analyticAt (c * x)).comp (analyticAt_const.mul analyticAt_id),
    by simp [hf.map_zero], ?_, ?_⟩
  · rintro ⟨a, ha⟩
    refine hf.not_exists_mul ⟨a / c, fun z ↦ ?_⟩
    have hz : f (c * (z / c)) = a * (z / c) := ha (z / c)
    have hcz : c * (z / c) = z := by field_simp
    rw [hcz] at hz
    rw [hz]
    field_simp
  · intro y
    obtain ⟨z, hz⟩ := hf.surjective y
    refine ⟨z / c, ?_⟩
    dsimp only
    have hcz : c * (z / c) = z := by field_simp
    rw [hcz, hz]

/-- Dividing the input of a `PureNonlinear` map by a nonzero constant preserves `PureNonlinear`.
-/
theorem PureNonlinear.comp_div_const {c : ℝ} (hc : c ≠ 0) {f : ℝ → ℝ} (hf : PureNonlinear f) :
    PureNonlinear (fun x ↦ f (x / c)) := by
  have hfun : (fun x : ℝ ↦ f (x / c)) = fun x ↦ f (c⁻¹ * x) := by
    ext x
    rw [div_eq_inv_mul]
  rw [hfun]
  exact hf.comp_const_mul (inv_ne_zero hc)

/-- Every `PureNonlinear` function admits a distinct `PureNonlinear` function. -/
theorem PureNonlinear.exists_ne {f : ℝ → ℝ} (hf : PureNonlinear f) :
    ∃ g : ℝ → ℝ, PureNonlinear g ∧ g ≠ f := by
  refine ⟨fun x ↦ 2 * f x, hf.const_mul two_ne_zero, fun h ↦ hf.ne_zero ?_⟩
  ext x
  have hx : 2 * f x = f x := congrFun h x
  change f x = 0
  linarith

private lemma pow_three_surjective : Function.Surjective (fun x : ℝ ↦ x ^ 3) := by
  intro y
  let M : ℝ := |y| + 1
  have habs : 0 ≤ |y| := abs_nonneg y
  have hle : -M ≤ M := by simp only [M]; linarith
  have hub : y ≤ M ^ 3 := by
    have h1 : 0 ≤ |y| * |y| * |y| := by positivity
    have h2 : 0 ≤ |y| * |y| := by positivity
    have h3 : y ≤ |y| := le_abs_self y
    have h4 : M ^ 3 = |y| * |y| * |y| + 3 * (|y| * |y|) + 3 * |y| + 1 := by
      simp only [M]; ring
    linarith
  have hlb : (-M) ^ 3 ≤ y := by
    have h1 : 0 ≤ |y| * |y| * |y| := by positivity
    have h2 : 0 ≤ |y| * |y| := by positivity
    have h3 : -|y| ≤ y := neg_abs_le y
    have h4 : (-M) ^ 3 = -(|y| * |y| * |y| + 3 * (|y| * |y|) + 3 * |y| + 1) := by
      simp only [M]; ring
    linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 3) (Set.Icc (-M) M) :=
    (continuous_pow 3).continuousOn
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hcont ⟨hlb, hub⟩
  exact ⟨x, hx⟩

/-- Concrete benchmark witness: `x ↦ x ^ 3` belongs to `PureNonlinear`. -/
theorem pureNonlinear_pow_three : PureNonlinear (fun x : ℝ ↦ x ^ 3) := by
  rw [pureNonlinear_iff_not_exists_mul]
  refine ⟨fun _ _ ↦ analyticAt_id.pow 3, by norm_num, ?_, pow_three_surjective⟩
  rintro ⟨a, ha⟩
  have h1 : (1 : ℝ) ^ 3 = a * 1 := ha 1
  have h2 : (2 : ℝ) ^ 3 = a * 2 := ha 2
  linarith

/-- Concrete benchmark witness: `x ↦ a * x ^ 3` belongs to `PureNonlinear` whenever `a ≠ 0`. -/
theorem pureNonlinear_mul_pow_three {a : ℝ} (ha : a ≠ 0) :
    PureNonlinear (fun x : ℝ ↦ a * x ^ 3) :=
  pureNonlinear_pow_three.const_mul ha

private lemma pow_three_add_id_surjective : Function.Surjective (fun x : ℝ ↦ x ^ 3 + x) := by
  intro y
  let M : ℝ := |y|
  have habs : 0 ≤ |y| := abs_nonneg y
  have hle : -M ≤ M := by simp only [M]; linarith
  have hub : y ≤ M ^ 3 + M := by
    have h1 : 0 ≤ M ^ 3 := pow_nonneg (abs_nonneg y) 3
    have h2 : y ≤ M := le_abs_self y
    linarith
  have hlb : (-M) ^ 3 + (-M) ≤ y := by
    have h1 : (-M) ^ 3 = -(M ^ 3) := by ring
    have h2 : 0 ≤ M ^ 3 := pow_nonneg (abs_nonneg y) 3
    have h3 : -M ≤ y := neg_abs_le y
    linarith
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 3 + x) (Set.Icc (-M) M) :=
    ((continuous_pow 3).add continuous_id).continuousOn
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle hcont ⟨hlb, hub⟩
  exact ⟨x, hx⟩

/-- Concrete benchmark witness: `x ↦ x ^ 3 + x` belongs to `PureNonlinear`. -/
theorem pureNonlinear_pow_three_add_id : PureNonlinear (fun x : ℝ ↦ x ^ 3 + x) := by
  rw [pureNonlinear_iff_not_exists_mul]
  refine ⟨fun _ _ ↦ (analyticAt_id.pow 3).add analyticAt_id, by norm_num, ?_,
    pow_three_add_id_surjective⟩
  rintro ⟨a, ha⟩
  have h1 : (1 : ℝ) ^ 3 + 1 = a * 1 := ha 1
  have h2 : (2 : ℝ) ^ 3 + 2 = a * 2 := ha 2
  linarith

end PureNonlinearClass

/-! ### 5. Non-Vacuity Benchmark Witness on a Connected `Fin 3` Directed Chain -/

section Witnesses

/-- Non-vacuity witness on the 3-vertex directed chain `0 → 1 → 2` with unit delays and pattern
`({0}, {1, 2})`: the network is acyclic and weakly connected, `numActions = 3`, cubic edge
functions belong to `PureNonlinear`, and the network is uniformly identifiable in
`PureNonlinear`. -/
theorem finThree_chain_networkIdentifiable_witness :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ u.1 + 1 = v.1⟩
    let m : Fin 3 → Fin 3 → ℕ+ := fun _ _ ↦ 1
    let P : IdentificationPattern (Fin 3) := ⟨{0}, {1, 2}⟩
    let f : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ x ↦ x ^ 3
    ∃ hG : G.IsAcyclic,
      G.toSimpleGraphInclusive.Connected ∧
      P.numActions = 3 ∧
      EdgeInClass G PureNonlinear f ∧
      NetworkIdentifiable hG m P PureNonlinear := by
  intro G m P f
  have hG : G.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr
      ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have hconn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h01s : G.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, Or.inl h01⟩
    have h12s : G.toSimpleGraphInclusive.Adj 1 2 := ⟨by decide, Or.inl h12⟩
    have h0 : ∀ w : Fin 3, G.toSimpleGraphInclusive.Reachable 0 w := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact h01s.reachable
      · exact h01s.reachable.trans h12s.reachable
    exact (h0 u).symm.trans (h0 v)
  refine ⟨hG, hconn, by decide, fun _ _ _ ↦ pureNonlinear_pow_three, fun g hg i j hij ↦ ?_⟩
  rw [edgeIdentifiableAt_iff]
  intro g' hg' hm
  have hin0 : inNeighbors G 0 = ∅ := by
    ext x
    simp [G]
  have hin1 : inNeighbors G 1 = {0} := by
    ext x
    fin_cases x <;> simp [G]
  have hin2 : inNeighbors G 2 = {1} := by
    ext x
    fin_cases x <;> simp [G]
  have hid10 : g 1 0 = g' 1 0 := by
    ext x
    have hm1 := congrFun (hm 1 (by simp [P])) (fun _ _ ↦ x)
    have hval (h : Fin 3 → Fin 3 → ℝ → ℝ) :
        ioMap hG m h P.excited 1 (fun _ _ ↦ x) = h 1 0 x := by
      rw [ioMap_def, hin1, Finset.sum_singleton, evalOutput_eq, hin0, Finset.sum_empty, zero_add]
      rw [excSignal_apply_of_mem (by simp [P])]
    rwa [hval g, hval g'] at hm1
  have hid21 : g 2 1 = g' 2 1 := by
    ext x
    obtain ⟨z, hz⟩ := (hg h01).surjective x
    have hm2 := congrFun (hm 2 (by simp [P])) (fun _ _ ↦ z)
    have hval (h : Fin 3 → Fin 3 → ℝ → ℝ) :
        ioMap hG m h P.excited 2 (fun _ _ ↦ z) = h 2 1 (h 1 0 z) := by
      rw [ioMap_def, hin2, Finset.sum_singleton, evalOutput_eq, hin1, Finset.sum_singleton,
        evalOutput_eq, hin0, Finset.sum_empty, zero_add,
        excSignal_apply_of_mem (by simp [P]),
        excSignal_apply_of_notMem (by simp [P]), add_zero]
    rw [hval g, hval g', hid10] at hm2
    have hgz : g' 1 0 z = x := by rw [← hid10, hz]
    rwa [hgz] at hm2
  fin_cases i <;> fin_cases j <;> simp only [G] at hij
  all_goals first
    | exact hid10
    | exact hid21
    | exact absurd hij (by omega)

end Witnesses

end Papers.arxiv_2409_03559
