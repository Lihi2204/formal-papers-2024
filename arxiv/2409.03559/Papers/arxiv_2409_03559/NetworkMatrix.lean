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

public import Papers.arxiv_2409_03559.Model
public import PaperLib.Combinatorics.Network.NeumannInvertible
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases

/-!
# Nonlinear Network Matrix, Transfer Inverse, and Delay Alignment

This module formalizes Section 5.2 of `arXiv:2409.03559` (Renato Vizuete and Julien M. Hendrickx,
"Nonlinear identifiability of directed acyclic graphs with partial excitation and measurement"):
steady-state input–output maps under constant excitation, global real-analyticity and
differentiability, the nonlinear network matrix `J_G(v)` and transfer inverse `T_G(v)` with the
exact Jacobian identity, the generic nonlinear network matrix condition (Definition 6 /
Assumption 2), delay alignment (Eq. `(8)`) and multipartite digraphs, plus non-vacuity and
sharpness witnesses.

## Main declarations

* `extendExc`, `extendExcCLM`, `restrictExcCLM`, `steadyState`, `steadyStateExc`,
  `evalOutput_const_eq_steadyState`, `ioMap_const_eq`.
* `analyticOnNhd_steadyStateExc`, `analyticOnNhd_steadyState`, `differentiable_steadyStateExc`.
* `nonlinearNetworkMatrix`, `transferMatrix`, `mulVecCLM`, `hasFDerivAt_steadyStateExc`,
  `one_sub_nonlinearNetworkMatrix_mulVec_fderiv_steadyStateExc`, `fderiv_steadyStateExc_toMatrix`.
* `GenericNetworkMatrix`, `rank_submatrix_inv_one_sub_nonlinearNetworkMatrix_le_symbolic`,
  `genericNetworkMatrix_iff_exists_exc`,
  `genericNetworkMatrix_iff_forall_isSupportedOn_rank_le`,
  `exists_fderiv_steadyStateExc_submatrix_surjective_of_generic`.
* `walkDelay`, `HasAlignedDelays`, `ioMap_eq_of_hasAlignedDelays`,
  `ioMap_eq_sum_steadyStateExc_of_hasAlignedDelays`, `evalOutput_zero_eq_of_hasAlignedDelays`,
  `hasAlignedDelays_of_potential`, `hasAlignedDelays_of_layered`.
* `finThree_chain_genericNetworkMatrix_witness`,
  `figThreeDAG_unidentifiable_not_genericNetworkMatrix_witness`,
  `finThree_triangle_hasAlignedDelays_witness`, `figTwoMultipartite_hasAlignedDelays_witness`.

## Source correspondence

* `arXiv.tex` (`arXiv:2409.03559v1`, Section 5.2):
  - Fig. 2 (`fig:multipartite_digraph`, `arXiv.tex:561-618`) and uniform-delay alignment:
    `hasAlignedDelays_of_layered`, `figTwoMultipartite_hasAlignedDelays_witness`.
  - Eq. `(6)`–`(7)` (`eq:relation_m_T_0`, `eq:relation_m_T`, `arXiv.tex:620-630`, `639-643`):
    `finThree_triangle_hasAlignedDelays_witness`.
  - Eq. `(8)` (`eq:function_Fi_2`, `arXiv.tex:634-638`): `walkDelay`, `HasAlignedDelays`,
    `ioMap_eq_of_hasAlignedDelays`, `ioMap_eq_sum_steadyStateExc_of_hasAlignedDelays`,
    `evalOutput_zero_eq_of_hasAlignedDelays`.
  - Fig. 3 (`fig:DAG_unidentifiable`) and Example 1 (`ex:particular_choice`, `arXiv.tex:650-698`):
    `figThreeDAG_unidentifiable_not_genericNetworkMatrix_witness`.
  - Nonlinear network matrix `J_G(v)` and transfer matrix `T_G(v)` (`arXiv.tex:701-705`):
    `nonlinearNetworkMatrix`, `transferMatrix`, `transferMatrix_eq_sum_pow`,
    `transferMatrix_apply_eq_totalPathWeight`, `fderiv_steadyStateExc_toMatrix`.
  - Definition 6 (`Generic nonlinear network matrix`, `arXiv.tex:708-710`) and Assumption 2
    (`ass:nogamma`, `arXiv.tex:770-772`): `GenericNetworkMatrix`,
    `rank_submatrix_inv_one_sub_nonlinearNetworkMatrix_le_symbolic`,
    `genericNetworkMatrix_iff_forall_isSupportedOn_rank_le`,
    `exists_fderiv_steadyStateExc_submatrix_surjective_of_generic`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation Set
open scoped Matrix

namespace Papers.arxiv_2409_03559

/-! ### 1. Excitation Extension and Steady-State Input–Output Maps -/

section SteadyState

/-- Zero-extend a vector `w : ↥N_e → ℝ` on excited nodes to `V → ℝ`. -/
noncomputable def extendExc {V : Type*} (N_e : Finset V) (w : ↥N_e → ℝ) (r : V) : ℝ := by
  classical exact if hr : r ∈ N_e then w ⟨r, hr⟩ else 0

/-- Definitional unfolding of `extendExc`. -/
lemma extendExc_def {V : Type*} (N_e : Finset V) (w : ↥N_e → ℝ) :
    extendExc N_e w = by classical exact fun r ↦ if hr : r ∈ N_e then w ⟨r, hr⟩ else 0 := rfl

/-- Evaluation of `extendExc` at an excited node `r ∈ N_e`. -/
@[simp] theorem extendExc_apply_of_mem {V : Type*} {N_e : Finset V} {w : ↥N_e → ℝ} {r : V}
    (hr : r ∈ N_e) : extendExc N_e w r = w ⟨r, hr⟩ := by
  classical simp [extendExc_def, hr]

/-- Evaluation of `extendExc` at an unexcited node `r ∉ N_e`. -/
@[simp] theorem extendExc_apply_of_notMem {V : Type*} {N_e : Finset V} {w : ↥N_e → ℝ} {r : V}
    (hr : r ∉ N_e) : extendExc N_e w r = 0 := by
  classical simp [extendExc_def, hr]

/-- Evaluation of `extendExc` using an arbitrary decidable membership predicate. -/
theorem extendExc_apply {V : Type*} (N_e : Finset V) [DecidablePred (· ∈ N_e)]
    (w : ↥N_e → ℝ) (r : V) :
    extendExc N_e w r = if hr : r ∈ N_e then w ⟨r, hr⟩ else 0 := by
  by_cases hr : r ∈ N_e <;> simp [hr]

/-- Additivity of `extendExc`. -/
theorem extendExc_add {V : Type*} (N_e : Finset V) (w₁ w₂ : ↥N_e → ℝ) :
    extendExc N_e (w₁ + w₂) = extendExc N_e w₁ + extendExc N_e w₂ := by
  ext r; by_cases hr : r ∈ N_e <;> simp [hr]

/-- Scalar homogeneity of `extendExc`. -/
theorem extendExc_smul {V : Type*} (N_e : Finset V) (c : ℝ) (w : ↥N_e → ℝ) :
    extendExc N_e (c • w) = c • extendExc N_e w := by
  ext r; by_cases hr : r ∈ N_e <;> simp [hr]

/-- `extendExc` sends `0` to `0`. -/
@[simp] theorem extendExc_zero {V : Type*} (N_e : Finset V) :
    extendExc N_e (0 : ↥N_e → ℝ) = 0 := by
  ext r; by_cases hr : r ∈ N_e <;> simp [hr]

/-- `extendExc` is injective. -/
theorem extendExc_injective {V : Type*} (N_e : Finset V) : Function.Injective (extendExc N_e) := by
  intro w₁ w₂ h; ext ⟨r, hr⟩
  have hr' := congrFun h r
  rwa [extendExc_apply_of_mem hr, extendExc_apply_of_mem hr] at hr'

/-- `extendExc` sends the standard basis vector `Pi.single b 1` on `↥N_e` to `Pi.single b.1 1` on
`V`. -/
theorem extendExc_single {V : Type*} [DecidableEq V] (N_e : Finset V) (b : ↥N_e) (c : ℝ) :
    extendExc N_e (Pi.single b c) = Pi.single b.1 c := by
  ext r
  by_cases hr : r ∈ N_e
  · rw [extendExc_apply_of_mem hr]
    by_cases hrb : r = b.1
    · subst hrb; simp
    · have hne : (⟨r, hr⟩ : ↥N_e) ≠ b := fun h ↦ hrb (congrArg Subtype.val h)
      simp [hne, hrb]
  · rw [extendExc_apply_of_notMem hr]
    have hne : r ≠ b.1 := fun h ↦ hr (h ▸ b.2)
    simp [hne]

/-- `extendExc N_e` as a continuous `ℝ`-linear map `(↥N_e → ℝ) →L[ℝ] (V → ℝ)`. -/
noncomputable def extendExcCLM {V : Type*} (N_e : Finset V) :
    (↥N_e → ℝ) →L[ℝ] (V → ℝ) where
  toFun := extendExc N_e
  map_add' := extendExc_add N_e
  map_smul' := extendExc_smul N_e
  cont := by
    refine continuous_pi fun r ↦ ?_
    by_cases hr : r ∈ N_e
    · simpa only [extendExc_apply_of_mem hr] using continuous_apply (⟨r, hr⟩ : ↥N_e)
    · simpa only [extendExc_apply_of_notMem hr] using continuous_const

/-- Evaluation of `extendExcCLM`. -/
@[simp] theorem extendExcCLM_apply {V : Type*} (N_e : Finset V) (w : ↥N_e → ℝ) :
    extendExcCLM N_e w = extendExc N_e w := rfl

/-- Coordinate projection `V → ℝ` to `↥N_e → ℝ` as a continuous `ℝ`-linear map. -/
noncomputable def restrictExcCLM {V : Type*} (N_e : Finset V) :
    (V → ℝ) →L[ℝ] (↥N_e → ℝ) where
  toFun v r := v r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun r ↦ continuous_apply r.1

/-- Evaluation of `restrictExcCLM`. -/
@[simp] theorem restrictExcCLM_apply {V : Type*} (N_e : Finset V) (v : V → ℝ)
    (r : ↥N_e) : restrictExcCLM N_e v r = v r.1 := rfl

/-- Restricting `extendExc N_e w` back to `N_e` recovers `w`. -/
@[simp] theorem restrictExcCLM_extendExc {V : Type*} (N_e : Finset V)
    (w : ↥N_e → ℝ) : restrictExcCLM N_e (extendExc N_e w) = w := by
  ext ⟨r, hr⟩; simp [hr]

/-- Steady-state node output `y_i(v)` under constant-in-time external excitation `v` on `N_e`. -/
noncomputable def steadyState {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) (i : V) : ℝ :=
  evalOutput hG (fun _ _ ↦ 1) f (excSignal N_e (fun r _ ↦ v r)) i 0

/-- Definitional unfolding of `steadyState`. -/
lemma steadyState_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) (i : V) :
    steadyState hG f N_e v i =
      evalOutput hG (fun _ _ ↦ 1) f (excSignal N_e (fun r _ ↦ v r)) i 0 := rfl

private lemma evalOutput_const_independent {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m₁ m₂ : V → V → ℕ+) (f : V → V → ℝ → ℝ) (u₀ : V → ℝ) (i : V)
    (d₁ d₂ : ℕ) :
    evalOutput hG m₁ f (fun r _ ↦ u₀ r) i d₁ = evalOutput hG m₂ f (fun r _ ↦ u₀ r) i d₂ := by
  induction i using (wellFounded_transGen_adj hG).induction generalizing d₁ d₂ with
  | h i ih =>
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j (.single (mem_inNeighbors_iff.mp hj)) (d₁ + m₁ i j) (d₂ + m₂ i j)]

/-- Under a constant-in-time signal `fun r _ ↦ v r`, `evalOutput` is independent of both the edge
delays `m` and the lag `d`, and equals `steadyState hG f N_e v i`. -/
theorem evalOutput_const_eq_steadyState {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) (i : V) (d : ℕ) :
    evalOutput hG m f (excSignal N_e (fun r _ ↦ v r)) i d = steadyState hG f N_e v i := by
  classical
  have hexc : excSignal N_e (fun r _ ↦ v r) = fun r _ ↦ if r ∈ N_e then v r else 0 := by
    ext r k; by_cases hr : r ∈ N_e <;> simp [hr]
  rw [steadyState_def, hexc]
  exact evalOutput_const_independent hG m (fun _ _ ↦ 1) f _ i d 0

/-- Recursive fixed-point equation satisfied by `steadyState` at every vertex `i`. -/
theorem steadyState_eq {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) [DecidablePred (· ∈ N_e)] (v : V → ℝ) (i : V) :
    steadyState hG f N_e v i =
      (∑ j ∈ inNeighbors G i, f i j (steadyState hG f N_e v j)) +
        if i ∈ N_e then v i else 0 := by
  rw [steadyState_def, evalOutput_eq]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [evalOutput_const_eq_steadyState]
  · by_cases hi : i ∈ N_e <;> simp [hi]

/-- Steady-state equation at an excited node `i ∈ N_e`. -/
theorem steadyState_eq_of_mem {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) {N_e : Finset V} {i : V} (hi : i ∈ N_e) (v : V → ℝ) :
    steadyState hG f N_e v i =
      (∑ j ∈ inNeighbors G i, f i j (steadyState hG f N_e v j)) + v i := by
  classical
  rw [steadyState_eq, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

/-- Steady-state equation at an unexcited node `i ∉ N_e`. -/
theorem steadyState_eq_of_notMem {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) {N_e : Finset V} {i : V} (hi : i ∉ N_e) (v : V → ℝ) :
    steadyState hG f N_e v i = ∑ j ∈ inNeighbors G i, f i j (steadyState hG f N_e v j) := by
  classical
  rw [steadyState_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hi, add_zero]

/-- On constant-in-time signals `fun r _ ↦ v r`, the causal input–output map `ioMap` evaluates to
the sum of incoming edge functions applied to `steadyState`. -/
theorem ioMap_const_eq {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) (v : V → ℝ) :
    ioMap hG m f N_e i (fun r _ ↦ v r) =
      ∑ j ∈ inNeighbors G i, f i j (steadyState hG f N_e v j) := by
  rw [ioMap_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [evalOutput_const_eq_steadyState]

/-- Decomposition of `steadyState` into the direct excitation input and `ioMap`. -/
theorem steadyState_eq_add_ioMap {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) [DecidablePred (· ∈ N_e)]
    (v : V → ℝ) (i : V) :
    steadyState hG f N_e v i =
      (if i ∈ N_e then v i else 0) + ioMap hG m f N_e i (fun r _ ↦ v r) := by
  rw [steadyState_eq, ioMap_const_eq, add_comm]

/-- Congruence of `steadyState` when two edge-function families agree on all arcs of `G`. -/
theorem steadyState_congr_f {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f f' : V → V → ℝ → ℝ} (hf : ∀ ⦃a b : V⦄, G.Adj b a → f a b = f' a b)
    (N_e : Finset V) (v : V → ℝ) (i : V) :
    steadyState hG f N_e v i = steadyState hG f' N_e v i :=
  evalOutput_congr_f hG (fun _ _ ↦ 1) _ hf i 0

/-- `steadyState` depends only on the values of `v` on the excited set `N_e`. -/
theorem steadyState_eq_of_eqOn {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) {v v' : V → ℝ}
    (hv : ∀ r ∈ N_e, v r = v' r) :
    steadyState hG f N_e v = steadyState hG f N_e v' := by
  ext i
  refine evalOutput_eq_of_eqOn hG (fun _ _ ↦ 1) f i 0 fun r _ _ _ ↦ ?_
  by_cases hr : r ∈ N_e
  · rw [excSignal_apply_of_mem hr, excSignal_apply_of_mem hr, hv r hr]
  · rw [excSignal_apply_of_notMem hr, excSignal_apply_of_notMem hr]

/-- Steady-state node output `y_i(w)` restricted to the excited-node parameter space
`↥N_e → ℝ`. -/
noncomputable def steadyStateExc {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (w : ↥N_e → ℝ) (i : V) : ℝ :=
  steadyState hG f N_e (extendExc N_e w) i

/-- Definitional unfolding of `steadyStateExc`. -/
lemma steadyStateExc_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (w : ↥N_e → ℝ) (i : V) :
    steadyStateExc hG f N_e w i = steadyState hG f N_e (extendExc N_e w) i := rfl

/-- Any ambient vector `v : V → ℝ` yields the same steady state as its restriction to `↥N_e`. -/
theorem steadyState_eq_steadyStateExc {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) (i : V) :
    steadyState hG f N_e v i = steadyStateExc hG f N_e (fun r ↦ v r.1) i := by
  rw [steadyStateExc_def]
  exact congrFun (steadyState_eq_of_eqOn hG f N_e fun r hr ↦
    (extendExc_apply_of_mem (w := fun x ↦ v x.1) hr).symm) i

/-- Recursive fixed-point equation for `steadyStateExc` written via `extendExc`. -/
theorem steadyStateExc_eq_extendExc {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (w : ↥N_e → ℝ) (i : V) :
    steadyStateExc hG f N_e w i =
      (∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e w j)) + extendExc N_e w i := by
  classical
  rw [steadyStateExc_def, steadyState_eq]
  congr 1
  by_cases hi : i ∈ N_e
  · rw [extendExc_apply_of_mem hi, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
  · rw [extendExc_apply_of_notMem hi, ite_eq_right_iff.mpr fun h ↦ absurd h hi]

/-- Recursive fixed-point equation for `steadyStateExc` with decidable membership in `N_e`. -/
theorem steadyStateExc_eq {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) [DecidablePred (· ∈ N_e)] (w : ↥N_e → ℝ) (i : V) :
    steadyStateExc hG f N_e w i =
      (∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e w j)) +
        if hi : i ∈ N_e then w ⟨i, hi⟩ else 0 := by
  rw [steadyStateExc_eq_extendExc, extendExc_apply]

/-- Evaluation of `ioMap` on the constant zero-extended signal `fun r _ ↦ extendExc N_e w r`. -/
theorem ioMap_const_extendExc_eq {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (w : ↥N_e → ℝ) (i : V) :
    ioMap hG m f N_e i (fun r _ ↦ extendExc N_e w r) =
      ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e w j) :=
  ioMap_const_eq hG m f N_e i (extendExc N_e w)

/-- When all edge functions vanish at `0`, the steady state at zero excitation is `0`. -/
theorem steadyStateExc_zero_of_map_zero {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf0 : ∀ ⦃a b : V⦄, G.Adj b a → f a b 0 = 0)
    (N_e : Finset V) (i : V) : steadyStateExc hG f N_e 0 i = 0 := by
  induction i using (wellFounded_transGen_adj hG).induction with
  | h i ih =>
    rw [steadyStateExc_eq_extendExc, extendExc_zero, Pi.zero_apply, add_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
    rw [ih j (.single hji), hf0 hji]

/-- Congruence of `steadyStateExc` when two edge-function families agree on all arcs of `G`. -/
theorem steadyStateExc_congr_f {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f f' : V → V → ℝ → ℝ} (hf : ∀ ⦃a b : V⦄, G.Adj b a → f a b = f' a b)
    (N_e : Finset V) (w : ↥N_e → ℝ) (i : V) :
    steadyStateExc hG f N_e w i = steadyStateExc hG f' N_e w i :=
  steadyState_congr_f hG hf N_e (extendExc N_e w) i

end SteadyState

/-! ### 2. Real-Analyticity and Differentiability of Steady-State Maps -/

section Analyticity

/-- Every `PureNonlinear` edge family is globally real-analytic on all edges of `G`. -/
theorem EdgeInClass.analyticOnNhd_of_pureNonlinear {V : Type*} {G : Digraph V}
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f) :
    EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f :=
  fun _ _ hij ↦ (hf hij).analyticOnNhd

/-- Every globally real-analytic edge family is everywhere differentiable on all edges of `G`. -/
theorem EdgeInClass.differentiable_of_analyticOnNhd {V : Type*} {G : Digraph V}
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f) :
    EdgeInClass G (Differentiable ℝ) f :=
  fun _ _ hij x ↦ ((hf hij) x (Set.mem_univ x)).differentiableAt

/-- For any real-analytic edge family, each coordinate `w ↦ steadyStateExc hG f N_e w i` is
real-analytic everywhere on `↥N_e → ℝ`. -/
theorem analyticOnNhd_steadyStateExc_apply {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f) (N_e : Finset V) (i : V) :
    AnalyticOnNhd ℝ (fun w : ↥N_e → ℝ ↦ steadyStateExc hG f N_e w i) Set.univ := by
  induction i using (wellFounded_transGen_adj hG).induction with
  | h i ih =>
    have hfun : (fun w : ↥N_e → ℝ ↦ steadyStateExc hG f N_e w i) =
        (fun w ↦ ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e w j)) +
          fun w ↦ extendExc N_e w i := by ext w; exact steadyStateExc_eq_extendExc hG f N_e w i
    rw [hfun]
    refine AnalyticOnNhd.add ?_ ?_
    · refine Finset.analyticOnNhd_fun_sum (inNeighbors G i) fun j hj ↦ ?_
      have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
      exact (hf hji).comp (ih j (.single hji)) (Set.mapsTo_univ _ _)
    · exact ((ContinuousLinearMap.proj (R := ℝ) i).comp (extendExcCLM N_e)).analyticOnNhd Set.univ

/-- For any real-analytic edge family, `steadyStateExc hG f N_e : (↥N_e → ℝ) → (V → ℝ)` is
real-analytic everywhere. -/
theorem analyticOnNhd_steadyStateExc {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f)
    (N_e : Finset V) : AnalyticOnNhd ℝ (steadyStateExc hG f N_e) Set.univ :=
  AnalyticOnNhd.pi fun i ↦ analyticOnNhd_steadyStateExc_apply hG hf N_e i

/-- Every node-selected projection `w ↦ (fun k : Fin r ↦ steadyStateExc hG f N_e w (A k))` is
real-analytic everywhere. -/
theorem analyticOnNhd_steadyStateExc_submatrix {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f) (N_e : Finset V)
    {r : ℕ} (A : Fin r → V) :
    AnalyticOnNhd ℝ (fun w : ↥N_e → ℝ ↦ fun k : Fin r ↦ steadyStateExc hG f N_e w (A k))
      Set.univ :=
  AnalyticOnNhd.pi fun k ↦ analyticOnNhd_steadyStateExc_apply hG hf N_e (A k)

/-- Each coordinate `v ↦ steadyState hG f N_e v i` on `V → ℝ` is real-analytic everywhere. -/
theorem analyticOnNhd_steadyState_apply {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f)
    (N_e : Finset V) (i : V) :
    AnalyticOnNhd ℝ (fun v : V → ℝ ↦ steadyState hG f N_e v i) Set.univ := by
  have hfun : (fun v : V → ℝ ↦ steadyState hG f N_e v i) =
      (fun w : ↥N_e → ℝ ↦ steadyStateExc hG f N_e w i) ∘ restrictExcCLM N_e := by
    ext v; exact steadyState_eq_steadyStateExc hG f N_e v i
  rw [hfun]
  exact (analyticOnNhd_steadyStateExc_apply hG hf N_e i).comp
    ((restrictExcCLM N_e).analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)

/-- The full steady-state map `steadyState hG f N_e : (V → ℝ) → (V → ℝ)` is real-analytic
everywhere. -/
theorem analyticOnNhd_steadyState {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f)
    (N_e : Finset V) : AnalyticOnNhd ℝ (steadyState hG f N_e) Set.univ :=
  AnalyticOnNhd.pi fun i ↦ analyticOnNhd_steadyState_apply hG hf N_e i

/-- Continuity of `steadyStateExc hG f N_e` for real-analytic edge families. -/
theorem continuous_steadyStateExc {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f)
    (N_e : Finset V) : Continuous (steadyStateExc hG f N_e) :=
  (analyticOnNhd_steadyStateExc hG hf N_e).continuous

/-- Differentiability of `steadyStateExc hG f N_e` for real-analytic edge families. -/
theorem differentiable_steadyStateExc {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f)
    (N_e : Finset V) : Differentiable ℝ (steadyStateExc hG f N_e) :=
  fun w ↦ ((analyticOnNhd_steadyStateExc hG hf N_e) w (Set.mem_univ w)).differentiableAt

/-- Differentiability of `steadyState hG f N_e` for real-analytic edge families. -/
theorem differentiable_steadyState {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f)
    (N_e : Finset V) : Differentiable ℝ (steadyState hG f N_e) :=
  fun v ↦ ((analyticOnNhd_steadyState hG hf N_e) v (Set.mem_univ v)).differentiableAt

end Analyticity

/-! ### 3. Nonlinear Network Matrix `J_G(v)`, Transfer Matrix `T_G(v)`, and Jacobian Identity -/

section NonlinearNetworkMatrix

/-- The nonlinear network matrix `J_G(v)` associated with `G`, edge functions `f`, and excited
nodes `N_e`, whose `(i, j)` entry is `f'_{i,j}(y_j(v))` when `G.Adj j i` and `0` otherwise. -/
noncomputable def nonlinearNetworkMatrix {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) : Matrix V V ℝ :=
  (G.weightedAdjMatrix fun j i ↦ deriv (f i j) (steadyState hG f N_e v j))ᵀ

/-- Definitional unfolding of `nonlinearNetworkMatrix`. -/
lemma nonlinearNetworkMatrix_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    nonlinearNetworkMatrix hG f N_e v =
      (G.weightedAdjMatrix fun j i ↦ deriv (f i j) (steadyState hG f N_e v j))ᵀ := rfl

/-- Entry formula for `nonlinearNetworkMatrix`. -/
@[simp, grind =] theorem nonlinearNetworkMatrix_apply {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ)
    (i j : V) :
    nonlinearNetworkMatrix hG f N_e v i j =
      if G.Adj j i then deriv (f i j) (steadyState hG f N_e v j) else 0 := by
  rw [nonlinearNetworkMatrix_def, Matrix.transpose_apply, G.weightedAdjMatrix_apply]

/-- Entry of `nonlinearNetworkMatrix` along an arc `G.Adj j i`. -/
theorem nonlinearNetworkMatrix_apply_of_adj {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) {i j : V}
    (hji : G.Adj j i) :
    nonlinearNetworkMatrix hG f N_e v i j = deriv (f i j) (steadyState hG f N_e v j) := by
  classical simp [hji]

/-- Entry of `nonlinearNetworkMatrix` on a non-arc `¬ G.Adj j i`. -/
theorem nonlinearNetworkMatrix_apply_of_not_adj {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) {i j : V}
    (hji : ¬ G.Adj j i) : nonlinearNetworkMatrix hG f N_e v i j = 0 := by
  classical simp [hji]

/-- `nonlinearNetworkMatrix hG f N_e v` is supported on the reversed digraph `G.reverse`. -/
@[simp] theorem isSupportedOn_reverse_nonlinearNetworkMatrix {V : Type*} [Fintype V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    G.reverse.IsSupportedOn (nonlinearNetworkMatrix hG f N_e v) :=
  (G.isSupportedOn_weightedAdjMatrix _).transpose

/-- `nonlinearNetworkMatrix` depends only on the values of `v` on `N_e`. -/
theorem nonlinearNetworkMatrix_eq_of_eqOn {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (f : V → V → ℝ → ℝ) (N_e : Finset V) {v v' : V → ℝ} (hv : ∀ r ∈ N_e, v r = v' r) :
    nonlinearNetworkMatrix hG f N_e v = nonlinearNetworkMatrix hG f N_e v' := by
  rw [nonlinearNetworkMatrix_def, nonlinearNetworkMatrix_def, steadyState_eq_of_eqOn hG f N_e hv]

/-- Replacing `v` by `extendExc N_e (fun r ↦ v r.1)` does not change `nonlinearNetworkMatrix`. -/
theorem nonlinearNetworkMatrix_extendExc_restrict {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    nonlinearNetworkMatrix hG f N_e (extendExc N_e fun r ↦ v r.1) =
      nonlinearNetworkMatrix hG f N_e v :=
  nonlinearNetworkMatrix_eq_of_eqOn hG f N_e fun _ hr ↦ extendExc_apply_of_mem hr

/-- Topological triangularity gives `(1 - J_G(v)).det = 1`. -/
theorem det_one_sub_nonlinearNetworkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    (1 - nonlinearNetworkMatrix hG f N_e v).det = 1 :=
  hG.reverse.det_one_sub_eq_one (isSupportedOn_reverse_nonlinearNetworkMatrix hG f N_e v)

/-- `1 - J_G(v)` is always a unit in `Matrix V V ℝ`. -/
theorem isUnit_one_sub_nonlinearNetworkMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    IsUnit (1 - nonlinearNetworkMatrix hG f N_e v) :=
  hG.reverse.isUnit_one_sub_of_isSupportedOn
    (isSupportedOn_reverse_nonlinearNetworkMatrix hG f N_e v)

/-- Finite Neumann series formula `(1 - J_G(v))⁻¹ = ∑ k ∈ range (card V), J_G(v) ^ k`. -/
theorem inv_one_sub_nonlinearNetworkMatrix_eq_sum_pow {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    (1 - nonlinearNetworkMatrix hG f N_e v)⁻¹ =
      ∑ k ∈ Finset.range (Fintype.card V), (nonlinearNetworkMatrix hG f N_e v) ^ k :=
  hG.reverse.inv_one_sub_eq_sum_pow (isSupportedOn_reverse_nonlinearNetworkMatrix hG f N_e v)

/-- The transfer matrix `T_G(v) = (I - J_G(v))⁻¹` associated with `nonlinearNetworkMatrix`. -/
noncomputable def transferMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) : Matrix V V ℝ :=
  (1 - nonlinearNetworkMatrix hG f N_e v)⁻¹

/-- Definitional unfolding of `transferMatrix`. -/
lemma transferMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    transferMatrix hG f N_e v = (1 - nonlinearNetworkMatrix hG f N_e v)⁻¹ := rfl

/-- Neumann power expansion of `transferMatrix`. -/
theorem transferMatrix_eq_sum_pow {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    transferMatrix hG f N_e v =
      ∑ k ∈ Finset.range (Fintype.card V), (nonlinearNetworkMatrix hG f N_e v) ^ k :=
  inv_one_sub_nonlinearNetworkMatrix_eq_sum_pow hG f N_e v

/-- Left-inverse identity `(1 - J_G(v)) * T_G(v) = 1`. -/
@[simp] theorem one_sub_mul_transferMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    (1 - nonlinearNetworkMatrix hG f N_e v) * transferMatrix hG f N_e v = 1 := by
  rw [transferMatrix_def, Matrix.mul_nonsing_inv _ (by
    rw [det_one_sub_nonlinearNetworkMatrix]; exact isUnit_one)]

/-- Right-inverse identity `T_G(v) * (1 - J_G(v)) = 1`. -/
@[simp] theorem transferMatrix_mul_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    transferMatrix hG f N_e v * (1 - nonlinearNetworkMatrix hG f N_e v) = 1 := by
  rw [transferMatrix_def, Matrix.nonsing_inv_mul _ (by
    rw [det_one_sub_nonlinearNetworkMatrix]; exact isUnit_one)]

/-- Determinant of `transferMatrix` equals `1`. -/
theorem det_transferMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    (transferMatrix hG f N_e v).det = 1 :=
  hG.reverse.det_inv_one_sub_eq_one (isSupportedOn_reverse_nonlinearNetworkMatrix hG f N_e v)

/-- Entry `(i, r)` of `T_G(v)` equals the sum over all directed walks from `r` to `i` in `G` of
the products of edge derivatives `f'_{y,x}(y_x(v))`. -/
theorem transferMatrix_apply_eq_totalPathWeight {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ)
    (i r : V) :
    transferMatrix hG f N_e v i r =
      TauCeti.totalPathWeight (G.isAcyclic_iff_quiverIsAcyclic.mp hG)
        (fun x y _ ↦ deriv (f y x) (steadyState hG f N_e v x)) r i := by
  rw [transferMatrix_def, nonlinearNetworkMatrix_def]
  exact hG.inv_one_sub_transpose_weightedAdjMatrix_apply_eq_totalPathWeight _ r i

/-- Replacing `v` by `extendExc N_e (fun r ↦ v r.1)` leaves `transferMatrix` unchanged. -/
theorem transferMatrix_extendExc_restrict {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) (v : V → ℝ) :
    transferMatrix hG f N_e (extendExc N_e fun r ↦ v r.1) = transferMatrix hG f N_e v := by
  rw [transferMatrix_def, transferMatrix_def, nonlinearNetworkMatrix_extendExc_restrict]

/-- Matrix multiplication `M.mulVec` as a continuous `ℝ`-linear map `(n → ℝ) →L[ℝ] (m → ℝ)`. -/
noncomputable def mulVecCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) where
  toLinearMap := M.mulVecLin
  cont := by
    classical
    refine continuous_pi fun i ↦ ?_
    change Continuous fun x : n → ℝ ↦ ∑ j : n, M i j * x j
    induction (Finset.univ : Finset n) using Finset.induction with
    | empty => simpa using continuous_const
    | @insert j s hj ih =>
      have hsum : (fun x : n → ℝ ↦ ∑ k ∈ insert j s, M i k * x k) =
          ((fun _ ↦ M i j) * fun x ↦ x j) + fun x ↦ ∑ k ∈ s, M i k * x k := by
        ext x; simp only [Finset.sum_insert hj, Pi.add_apply, Pi.mul_apply]
      rw [hsum]
      exact (continuous_const.mul (continuous_apply j)).add ih

/-- Evaluation of `mulVecCLM`. -/
@[simp] theorem mulVecCLM_apply {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (x : n → ℝ) : mulVecCLM M x = M *ᵥ x := rfl

/-- Fréchet derivative of `w ↦ steadyStateExc hG f N_e w i` at `w` is the `i`-th row of
`T_G(extendExc w)` composed with `extendExcCLM`. -/
theorem hasFDerivAt_steadyStateExc_apply {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (Differentiable ℝ) f) (N_e : Finset V) (w : ↥N_e → ℝ) (i : V) :
    HasFDerivAt (fun u : ↥N_e → ℝ ↦ steadyStateExc hG f N_e u i)
      ((ContinuousLinearMap.proj (R := ℝ) i).comp
        ((mulVecCLM (transferMatrix hG f N_e (extendExc N_e w))).comp (extendExcCLM N_e))) w := by
  induction i using (wellFounded_transGen_adj hG).induction with
  | h i ih =>
    let J : Matrix V V ℝ := nonlinearNetworkMatrix hG f N_e (extendExc N_e w)
    let T : Matrix V V ℝ := transferMatrix hG f N_e (extendExc N_e w)
    let D : V → (↥N_e → ℝ) →L[ℝ] ℝ := fun v ↦
      (ContinuousLinearMap.proj (R := ℝ) v).comp ((mulVecCLM T).comp (extendExcCLM N_e))
    have hsum : HasFDerivAt
        (fun u ↦ ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e u j))
        (∑ j ∈ inNeighbors G i, deriv (f i j) (steadyStateExc hG f N_e w j) • D j) w := by
      refine HasFDerivAt.fun_sum fun j hj ↦ ?_
      have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
      exact ((hf hji (steadyStateExc hG f N_e w j)).hasDerivAt).comp_hasFDerivAt w
        (ih j (.single hji))
    have hadd := hsum.add
      ((ContinuousLinearMap.proj (R := ℝ) i).comp (extendExcCLM N_e)).hasFDerivAt
    have hfun : (fun u ↦ ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e u j)) +
        ⇑((ContinuousLinearMap.proj (R := ℝ) i).comp (extendExcCLM N_e)) =
        fun u ↦ steadyStateExc hG f N_e u i := by
      ext u; exact (steadyStateExc_eq_extendExc hG f N_e u i).symm
    have hd_eq : (∑ j ∈ inNeighbors G i, deriv (f i j) (steadyStateExc hG f N_e w j) • D j) +
        (ContinuousLinearMap.proj (R := ℝ) i).comp (extendExcCLM N_e) = D i := by
      ext dw
      rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply]
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, mulVecCLM_apply, extendExcCLM_apply, smul_eq_mul, D]
      have hJmul : (∑ j ∈ inNeighbors G i,
          deriv (f i j) (steadyStateExc hG f N_e w j) * (T *ᵥ extendExc N_e dw) j) =
          (J *ᵥ (T *ᵥ extendExc N_e dw)) i := by
        classical
        rw [Matrix.mulVec, dotProduct, inNeighbors_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hji : G.Adj j i <;> simp [J, hji, steadyStateExc_def]
      have hJT : J * T + 1 = T := by
        have hmul := one_sub_mul_transferMatrix hG f N_e (extendExc N_e w)
        change (1 - J) * T = 1 at hmul
        rw [sub_mul, one_mul] at hmul
        exact ((eq_add_of_sub_eq hmul).trans (add_comm 1 (J * T))).symm
      rw [hJmul, Matrix.mulVec_mulVec]
      have h1 : extendExc N_e dw i = ((1 : Matrix V V ℝ) *ᵥ extendExc N_e dw) i := by
        rw [Matrix.one_mulVec]
      rw [h1, ← Pi.add_apply, ← Matrix.add_mulVec, hJT]
    rwa [hfun, hd_eq] at hadd

/-- Fréchet derivative of `steadyStateExc hG f N_e : (↥N_e → ℝ) → (V → ℝ)` at `w` equals
`dw ↦ (1 - J_G(extendExc w))⁻¹ *ᵥ extendExc dw`. -/
theorem hasFDerivAt_steadyStateExc {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (Differentiable ℝ) f)
    (N_e : Finset V) (w : ↥N_e → ℝ) :
    HasFDerivAt (steadyStateExc hG f N_e)
      ((mulVecCLM (transferMatrix hG f N_e (extendExc N_e w))).comp (extendExcCLM N_e)) w :=
  hasFDerivAt_pi'' fun i ↦ hasFDerivAt_steadyStateExc_apply hG hf N_e w i

/-- Evaluation of `fderiv ℝ (steadyStateExc hG f N_e) w` on `dw`. -/
theorem fderiv_steadyStateExc_apply {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ} (hf : EdgeInClass G (Differentiable ℝ) f)
    (N_e : Finset V) (w dw : ↥N_e → ℝ) :
    fderiv ℝ (steadyStateExc hG f N_e) w dw =
      (1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e w))⁻¹ *ᵥ extendExc N_e dw := by
  rw [(hasFDerivAt_steadyStateExc hG hf N_e w).fderiv]; rfl

/-- Strict Fréchet derivative of `steadyStateExc hG f N_e` at `w` for real-analytic edges. -/
theorem hasStrictFDerivAt_steadyStateExc {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f)
    (N_e : Finset V) (w : ↥N_e → ℝ) :
    HasStrictFDerivAt (steadyStateExc hG f N_e)
      ((mulVecCLM (transferMatrix hG f N_e (extendExc N_e w))).comp (extendExcCLM N_e)) w := by
  have hs := ((analyticOnNhd_steadyStateExc hG hf N_e) w (Set.mem_univ w)).hasStrictFDerivAt
  have hfd := (hasFDerivAt_steadyStateExc hG hf.differentiable_of_analyticOnNhd N_e w).fderiv
  rwa [hfd] at hs

/-- Linear-system form of the steady-state Jacobian identity:
`(I - J_G(extendExc w)) *ᵥ fderiv ℝ (steadyStateExc hG f N_e) w dw = extendExc N_e dw`. -/
theorem one_sub_nonlinearNetworkMatrix_mulVec_fderiv_steadyStateExc {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (Differentiable ℝ) f) (N_e : Finset V) (w dw : ↥N_e → ℝ) :
    (1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e w)) *ᵥ
        (fderiv ℝ (steadyStateExc hG f N_e) w dw) =
      extendExc N_e dw := by
  rw [fderiv_steadyStateExc_apply hG hf N_e w dw, Matrix.mulVec_mulVec, ← transferMatrix_def,
    one_sub_mul_transferMatrix, Matrix.one_mulVec]

/-- Fréchet derivative of a node-selected map `u ↦ (fun k : Fin r ↦ steadyStateExc ... u (A k))`.
-/
theorem hasFDerivAt_steadyStateExc_submatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (Differentiable ℝ) f) (N_e : Finset V) {r : ℕ} (A : Fin r → V)
    (w : ↥N_e → ℝ) :
    HasFDerivAt (fun u : ↥N_e → ℝ ↦ fun k : Fin r ↦ steadyStateExc hG f N_e u (A k))
      (mulVecCLM ((transferMatrix hG f N_e (extendExc N_e w)).submatrix A Subtype.val)) w := by
  refine hasFDerivAt_pi'.mpr fun k ↦ ?_
  have hk := hasFDerivAt_steadyStateExc_apply hG hf N_e w (A k)
  have hlin : (ContinuousLinearMap.proj (R := ℝ) k).comp
      (mulVecCLM ((transferMatrix hG f N_e (extendExc N_e w)).submatrix A Subtype.val)) =
      (ContinuousLinearMap.proj (R := ℝ) (A k)).comp
        ((mulVecCLM (transferMatrix hG f N_e (extendExc N_e w))).comp (extendExcCLM N_e)) := by
    ext dw
    change ∑ b : ↥N_e, transferMatrix hG f N_e (extendExc N_e w) (A k) b.1 * dw b =
      ∑ j : V, transferMatrix hG f N_e (extendExc N_e w) (A k) j * extendExc N_e dw j
    classical
    rw [← Finset.sum_subset (Finset.subset_univ N_e) fun j _ hj ↦ by
      simp only [extendExc_apply_of_notMem hj, mul_zero]]
    rw [← Finset.sum_attach N_e fun j ↦
      transferMatrix hG f N_e (extendExc N_e w) (A k) j * extendExc N_e dw j]
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [extendExc_apply_of_mem b.2]
  rwa [hlin]

/-- Strict Fréchet derivative of `u ↦ (fun k : Fin r ↦ steadyStateExc ... u (A k))` when edge
functions are real-analytic. -/
theorem hasStrictFDerivAt_steadyStateExc_submatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (fun g ↦ AnalyticOnNhd ℝ g Set.univ) f) (N_e : Finset V)
    {r : ℕ} (A : Fin r → V) (w : ↥N_e → ℝ) :
    HasStrictFDerivAt (fun u : ↥N_e → ℝ ↦ fun k : Fin r ↦ steadyStateExc hG f N_e u (A k))
      (mulVecCLM ((transferMatrix hG f N_e (extendExc N_e w)).submatrix A Subtype.val)) w := by
  have hs :=
    ((analyticOnNhd_steadyStateExc_submatrix hG hf N_e A) w (Set.mem_univ w)).hasStrictFDerivAt
  have hfd := (hasFDerivAt_steadyStateExc_submatrix hG hf.differentiable_of_analyticOnNhd
    N_e A w).fderiv
  rwa [hfd] at hs

/-- Matrix representation of the Jacobian of `u ↦ (fun k : Fin r ↦ steadyStateExc ... u (A k))` at
`w` equals the `(A, N_e)`-submatrix of `T_G(extendExc w) = (1 - J_G(extendExc w))⁻¹`. -/
theorem fderiv_steadyStateExc_toMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (Differentiable ℝ) f) (N_e : Finset V) {r : ℕ} (A : Fin r → V)
    (w : ↥N_e → ℝ) :
    LinearMap.toMatrix'
        (fderiv ℝ (fun u : ↥N_e → ℝ ↦ fun k : Fin r ↦ steadyStateExc hG f N_e u (A k)) w :
          (↥N_e → ℝ) →ₗ[ℝ] (Fin r → ℝ)) =
      ((1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e w))⁻¹).submatrix A Subtype.val := by
  rw [(hasFDerivAt_steadyStateExc_submatrix hG hf N_e A w).fderiv]
  exact LinearMap.toMatrix'.apply_symm_apply _

/-- If the `(A, N_e)`-submatrix of `T_G(extendExc w)` has full row rank `r`, then the Fréchet
derivative of `u ↦ (fun k : Fin r ↦ steadyStateExc ... u (A k))` at `w` is surjective. -/
theorem surjective_fderiv_steadyStateExc_of_rank_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (Differentiable ℝ) f) (N_e : Finset V) {r : ℕ} (A : Fin r → V)
    (w : ↥N_e → ℝ)
    (hrank : (((1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e w))⁻¹).submatrix
      A (Subtype.val : ↥N_e → V)).rank = r) :
    Function.Surjective
      (fderiv ℝ (fun u : ↥N_e → ℝ ↦ fun k : Fin r ↦ steadyStateExc hG f N_e u (A k)) w) := by
  rw [(hasFDerivAt_steadyStateExc_submatrix hG hf N_e A w).fderiv]
  change (((1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e w))⁻¹).submatrix
    A (Subtype.val : ↥N_e → V)).mulVec.Surjective
  rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact hrank

end NonlinearNetworkMatrix

/-! ### 4. Generic Nonlinear Network Matrix (Definition 6 & Assumption 2) -/

section GenericNetworkMatrix

private lemma exists_submatrix_det_ne_zero_of_rank {K m n : Type*} [Field K] [Finite m]
    [Fintype n] (M : Matrix m n K) :
    ∃ (r_idx : Fin M.rank → m) (c_idx : Fin M.rank → n),
      (M.submatrix r_idx c_idx).det ≠ 0 := by
  cases nonempty_fintype m
  classical
  obtain ⟨κ, r, hr_inj, hr_span, hr_li⟩ := exists_linearIndependent' K M.row
  have : Finite κ := Finite.of_injective r hr_inj
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    have h1 := finrank_span_eq_card hr_li
    rw [hr_span, ← Matrix.rank_eq_finrank_span_row] at h1
    exact h1.symm
  let e : Fin M.rank ≃ κ := (Fintype.equivOfCardEq (by simpa [Fintype.card_fin] using hcard)).symm
  let r_idx : Fin M.rank → m := r ∘ e
  have hr_li' : LinearIndependent K (M.submatrix r_idx id).row := by
    have hrow : (M.submatrix r_idx id).row = (M.row ∘ r) ∘ e := rfl
    rw [hrow]
    exact hr_li.comp e e.injective
  have hrank_sub : (M.submatrix r_idx id).rank = Fintype.card (Fin M.rank) := hr_li'.rank_matrix
  obtain ⟨c_idx, _, hdet⟩ := Matrix.exists_submatrix_col_det_ne_zero_of_rank_eq_card_rows hrank_sub
  exact ⟨r_idx, c_idx, hdet⟩

/-- Mapping a matrix over a commutative ring `R` along an arbitrary ring homomorphism `ψ : R →+* L`
into a field `L` never exceeds its rank after mapping along an injective homomorphism `φ : R →+* K`
into a field `K`. -/
theorem rank_map_le_rank_map_of_injective {R K L m n : Type*} [CommRing R] [Field K] [Field L]
    [Finite m] [Fintype n] (M : Matrix m n R) {φ : R →+* K} (hφ : Function.Injective φ)
    (ψ : R →+* L) : (M.map ψ).rank ≤ (M.map φ).rank := by
  cases nonempty_fintype m
  classical
  obtain ⟨r_idx, c_idx, hdet_ψ⟩ := exists_submatrix_det_ne_zero_of_rank (M.map ψ)
  have hsub_ψ : (M.map ψ).submatrix r_idx c_idx = (M.submatrix r_idx c_idx).map ψ := rfl
  have hdet_R : (M.submatrix r_idx c_idx).det ≠ 0 := by
    intro h0
    apply hdet_ψ
    rw [hsub_ψ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hsub_φ : (M.map φ).submatrix r_idx c_idx = (M.submatrix r_idx c_idx).map φ := rfl
  have hdet_φ : ((M.map φ).submatrix r_idx c_idx).det ≠ 0 := by
    rw [hsub_φ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff φ hφ).mpr hdet_R
  have hrank_eq : ((M.map φ).submatrix r_idx c_idx).rank = (M.map ψ).rank := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_φ
  rw [← hrank_eq]
  exact Matrix.rank_submatrix_le (M.map φ) r_idx c_idx

/-- Mapping a matrix over a field `K` along any field homomorphism `φ : K →+* L` preserves rank. -/
theorem rank_map_eq_of_ringHom {K L m n : Type*} [Field K] [Field L] [Finite m] [Fintype n]
    (M : Matrix m n K) (φ : K →+* L) : (M.map φ).rank = M.rank := by
  cases nonempty_fintype m
  have hid : M.map (RingHom.id K) = M := by ext i j; rfl
  refine le_antisymm ?_ ?_
  · rw [← hid]
    exact rank_map_le_rank_map_of_injective M Function.injective_id φ
  · rw [← hid]
    exact rank_map_le_rank_map_of_injective M φ.injective (RingHom.id K)

/-- For any matrix `W` supported on `G.reverse`, the rank of any submatrix of `(1 - W)⁻¹` is at
most the rank of the corresponding submatrix of the symbolic transfer matrix over
`FractionRing (MvPolynomial (V × V) ℝ)`. -/
theorem rank_submatrix_inv_one_sub_le_symbolic {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {W : Matrix V V ℝ} (hW : G.reverse.IsSupportedOn W)
    {r c : ℕ} (A : Fin r → V) (B : Fin c → V) :
    let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
    let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
      (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
    (((1 - W)⁻¹).submatrix A B).rank ≤ (T_sym.submatrix A B).rank := by
  intro F_sym T_sym
  let w : V × V → ℝ := fun p ↦ W p.2 p.1
  have hW_eq : W = (G.weightedAdjMatrix fun u v ↦ w (u, v))ᵀ := by
    ext i j; rw [Matrix.transpose_apply]
    by_cases hji : G.Adj j i
    · rw [G.weightedAdjMatrix_apply_of_adj hji]
    · rw [G.weightedAdjMatrix_apply_of_not_adj hji, hW i j hji]
  have hmap_W : ((1 - W)⁻¹).submatrix A B =
      (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).submatrix A B).map (MvPolynomial.eval w) := by
    rw [hW_eq, ← hG.map_eval_symbolicTransfer_transpose w, G.inv_one_sub_transpose_symbolicAdj ℝ]
    rfl
  have hmap_sym : T_sym.submatrix A B =
      (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).submatrix A B).map
        (algebraMap (MvPolynomial (V × V) ℝ) F_sym) := rfl
  rw [hmap_W, hmap_sym]
  exact rank_map_le_rank_map_of_injective _
    (IsFractionRing.injective (MvPolynomial (V × V) ℝ) F_sym) (MvPolynomial.eval w)

/-- Every submatrix of `T_G(v) = (1 - J_G(v))⁻¹` has rank bounded above by the corresponding
symbolic rank over `FractionRing (MvPolynomial (V × V) ℝ)`. -/
theorem rank_submatrix_inv_one_sub_nonlinearNetworkMatrix_le_symbolic {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V)
    (v : V → ℝ) {r c : ℕ} (A : Fin r → V) (B : Fin c → V) :
    let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
    let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
      (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
    (((1 - nonlinearNetworkMatrix hG f N_e v)⁻¹).submatrix A B).rank ≤
      (T_sym.submatrix A B).rank :=
  rank_submatrix_inv_one_sub_le_symbolic hG
    (isSupportedOn_reverse_nonlinearNetworkMatrix hG f N_e v) A B

/-- The symbolic rank of `T_sym.submatrix A B` is achieved by at least one `G.reverse`-supported
real matrix `W`. -/
theorem exists_isSupportedOn_rank_submatrix_eq_symbolic {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) {r c : ℕ} (A : Fin r → V) (B : Fin c → V) :
    let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
    let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
      (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
    ∃ W : Matrix V V ℝ, G.reverse.IsSupportedOn W ∧
      (((1 - W)⁻¹).submatrix A B).rank = (T_sym.submatrix A B).rank := by
  intro F_sym T_sym
  obtain ⟨r_idx, c_idx, hdet_sym⟩ := exists_submatrix_det_ne_zero_of_rank (T_sym.submatrix A B)
  let φ := algebraMap (MvPolynomial (V × V) ℝ) F_sym
  have hsub_sym : (T_sym.submatrix A B).submatrix r_idx c_idx =
      (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).submatrix (A ∘ r_idx) (B ∘ c_idx)).map φ := rfl
  have hdet_poly : (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).submatrix (A ∘ r_idx) (B ∘ c_idx)).det ≠ 0 := by
    intro h0; apply hdet_sym
    rw [hsub_sym, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨w, hw⟩ := MvPolynomial.exists_eval_ne_zero hdet_poly
  let W : Matrix V V ℝ := (G.weightedAdjMatrix fun u v ↦ w (u, v))ᵀ
  have hW : G.reverse.IsSupportedOn W := (G.isSupportedOn_weightedAdjMatrix _).transpose
  refine ⟨W, hW, le_antisymm (rank_submatrix_inv_one_sub_le_symbolic hG hW A B) ?_⟩
  have hsub_W : (((1 - W)⁻¹).submatrix A B).submatrix r_idx c_idx =
      (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).submatrix (A ∘ r_idx) (B ∘ c_idx)).map
        (MvPolynomial.eval w) := by
    rw [← hG.map_eval_symbolicTransfer_transpose w, G.inv_one_sub_transpose_symbolicAdj ℝ]; rfl
  have hdet_W : ((((1 - W)⁻¹).submatrix A B).submatrix r_idx c_idx).det ≠ 0 := by
    rwa [hsub_W, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hrank_sub : ((((1 - W)⁻¹).submatrix A B).submatrix r_idx c_idx).rank =
      (T_sym.submatrix A B).rank := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet_W
  rw [← hrank_sub]; exact Matrix.rank_submatrix_le _ r_idx c_idx

/-- Generic nonlinear network matrix condition: the nonlinear network matrix `J_G(v)` is
generic if there exists `vStar : V → ℝ` at which every submatrix of
`T_G(vStar) = (I - J_G(vStar))⁻¹` achieves the maximal (symbolic) rank over
`FractionRing (MvPolynomial (V × V) ℝ)`. -/
def GenericNetworkMatrix {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) : Prop :=
  let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
  let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
    (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
  ∃ vStar : V → ℝ, ∀ (r c : ℕ) (A : Fin r → V) (B : Fin c → V),
    (((1 - nonlinearNetworkMatrix hG f N_e vStar)⁻¹).submatrix A B).rank =
      (T_sym.submatrix A B).rank

/-- Definitional unfolding of `GenericNetworkMatrix`. -/
lemma genericNetworkMatrix_def {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) :
    GenericNetworkMatrix hG f N_e =
      (let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
      let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
        (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
      ∃ vStar : V → ℝ, ∀ (r c : ℕ) (A : Fin r → V) (B : Fin c → V),
        (((1 - nonlinearNetworkMatrix hG f N_e vStar)⁻¹).submatrix A B).rank =
          (T_sym.submatrix A B).rank) := rfl

/-- Characterization of `GenericNetworkMatrix`. -/
@[grind =] theorem genericNetworkMatrix_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) :
    GenericNetworkMatrix hG f N_e ↔
      let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
      let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
        (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
      ∃ vStar : V → ℝ, ∀ (r c : ℕ) (A : Fin r → V) (B : Fin c → V),
        (((1 - nonlinearNetworkMatrix hG f N_e vStar)⁻¹).submatrix A B).rank =
          (T_sym.submatrix A B).rank := .rfl

/-- `GenericNetworkMatrix` depends only on the restricted excitation vector `wStar : ↥N_e → ℝ`. -/
theorem genericNetworkMatrix_iff_exists_exc {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) :
    GenericNetworkMatrix hG f N_e ↔
      let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
      let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
        (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
      ∃ wStar : ↥N_e → ℝ, ∀ (r c : ℕ) (A : Fin r → V) (B : Fin c → V),
        (((1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e wStar))⁻¹).submatrix A B).rank =
          (T_sym.submatrix A B).rank := by
  constructor
  · rintro ⟨vStar, hvStar⟩; refine ⟨fun r ↦ vStar r.1, fun r c A B ↦ ?_⟩
    rw [nonlinearNetworkMatrix_extendExc_restrict]; exact hvStar r c A B
  · rintro ⟨wStar, hwStar⟩; exact ⟨extendExc N_e wStar, hwStar⟩

/-- Equivalence of `GenericNetworkMatrix` with maximality of every submatrix rank over all
matrices `W` supported on `G.reverse` (free variables for the edges of `J_G`). -/
theorem genericNetworkMatrix_iff_forall_isSupportedOn_rank_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic) (f : V → V → ℝ → ℝ) (N_e : Finset V) :
    GenericNetworkMatrix hG f N_e ↔
      ∃ vStar : V → ℝ, ∀ (r c : ℕ) (A : Fin r → V) (B : Fin c → V) (W : Matrix V V ℝ),
        G.reverse.IsSupportedOn W →
          (((1 - W)⁻¹).submatrix A B).rank ≤
            (((1 - nonlinearNetworkMatrix hG f N_e vStar)⁻¹).submatrix A B).rank := by
  constructor
  · rintro ⟨vStar, hvStar⟩; refine ⟨vStar, fun r c A B W hW ↦ ?_⟩
    rw [hvStar r c A B]; exact rank_submatrix_inv_one_sub_le_symbolic hG hW A B
  · rintro ⟨vStar, hvStar⟩; refine ⟨vStar, fun r c A B ↦ ?_⟩
    refine le_antisymm
      (rank_submatrix_inv_one_sub_nonlinearNetworkMatrix_le_symbolic hG f N_e vStar A B) ?_
    obtain ⟨W, hW, hW_eq⟩ := exists_isSupportedOn_rank_submatrix_eq_symbolic hG A B
    rw [← hW_eq]; exact hvStar r c A B W hW

/-- Under `GenericNetworkMatrix`, if there exist `r` pairwise vertex-disjoint walks from excited
nodes `B k ∈ N_e` to target nodes `A k`, then there exists `wStar : ↥N_e → ℝ` at which the Jacobian
of `u ↦ (fun k ↦ steadyStateExc hG f N_e u (A k))` is surjective. -/
theorem exists_fderiv_steadyStateExc_submatrix_surjective_of_generic {V : Type*} [Fintype V]
    [DecidableEq V] {G : Digraph V} (hG : G.IsAcyclic) {f : V → V → ℝ → ℝ}
    (hf : EdgeInClass G (Differentiable ℝ) f) {N_e : Finset V}
    (hgen : GenericNetworkMatrix hG f N_e) {r : ℕ} (A : Fin r → V) (B : Fin r → ↥N_e)
    (P : ∀ k : Fin r, TauCeti.ArrowWalk G.AdjHom (B k).1 (A k))
    (hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j)) :
    ∃ wStar : ↥N_e → ℝ, Function.Surjective
      (fderiv ℝ (fun u : ↥N_e → ℝ ↦ fun k : Fin r ↦ steadyStateExc hG f N_e u (A k)) wStar) := by
  obtain ⟨wStar, hwStar⟩ := (genericNetworkMatrix_iff_exists_exc hG f N_e).mp hgen
  refine ⟨wStar, surjective_fderiv_steadyStateExc_of_rank_eq hG hf N_e A wStar ?_⟩
  have hsym :
      let F_sym := FractionRing (MvPolynomial (V × V) ℝ)
      let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
        (algebraMap (MvPolynomial (V × V) ℝ) F_sym)
      (T_sym.submatrix A (fun k ↦ (B k).1)).rank = r :=
    (hG.rank_submatrix_inv_one_sub_transpose_symbolicAdj_eq_iff ℝ A (fun k ↦ (B k).1)).mpr
      ⟨id, P, hP⟩
  have hnum := (hwStar r r A (fun k ↦ (B k).1)).trans hsym
  let M : Matrix (Fin r) (↥N_e) ℝ :=
    ((1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e wStar))⁻¹).submatrix A Subtype.val
  have hsub : M.submatrix id B =
      ((1 - nonlinearNetworkMatrix hG f N_e (extendExc N_e wStar))⁻¹).submatrix
        A (fun k ↦ (B k).1) := rfl
  refine le_antisymm (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height M) ?_
  calc r = (M.submatrix id B).rank := by rw [hsub, hnum]
    _ ≤ M.rank := Matrix.rank_submatrix_le M id B

end GenericNetworkMatrix

/-! ### 5. Delay Alignment (`Eq. (8)`) and Multipartite Digraphs -/

section DelayAlignment

/-- Total edge-delay sum along a directed walk `p` in `G` under delays `m : V → V → ℕ+` (where
arc `a → b` carries delay `m b a`). -/
def walkDelay {V : Type*} {G : Digraph V} (m : V → V → ℕ+) {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk G.AdjHom s t → ℕ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ t x p _ => walkDelay m p + (m x t : ℕ)

/-- Base case `nil` for `walkDelay`. -/
@[simp] theorem walkDelay_nil {V : Type*} {G : Digraph V} (m : V → V → ℕ+) (s : V) :
    walkDelay m (TauCeti.ArrowWalk.nil (Q := G.AdjHom) s) = 0 := rfl

/-- Single-step extension `cons` for `walkDelay`. -/
@[simp] theorem walkDelay_cons {V : Type*} {G : Digraph V} (m : V → V → ℕ+) {s t x : V}
    (p : TauCeti.ArrowWalk G.AdjHom s t) (e : G.AdjHom t x) :
    walkDelay m (TauCeti.ArrowWalk.cons p e) = walkDelay m p + (m x t : ℕ) := rfl

/-- Concatenation of walks adds their edge-delay sums. -/
@[simp] theorem walkDelay_comp {V : Type*} {G : Digraph V} (m : V → V → ℕ+) {s t x : V}
    (p : TauCeti.ArrowWalk G.AdjHom s t) (q : TauCeti.ArrowWalk G.AdjHom t x) :
    walkDelay m (TauCeti.ArrowWalk.comp p q) = walkDelay m p + walkDelay m q := by
  induction q with
  | nil => rfl
  | @cons y z q' e ih =>
    change walkDelay m (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp p q') e) =
      walkDelay m p + walkDelay m (TauCeti.ArrowWalk.cons q' e)
    rw [walkDelay_cons, walkDelay_cons, ih, add_assoc]

/-- Since every edge delay `m y x` is positive, `walkDelay m p ≥ p.length`. -/
theorem length_le_walkDelay {V : Type*} {G : Digraph V} (m : V → V → ℕ+) {s t : V}
    (p : TauCeti.ArrowWalk G.AdjHom s t) : TauCeti.ArrowWalk.length p ≤ walkDelay m p := by
  induction p with
  | nil => simp
  | @cons y z p' e ih =>
    have hpos : 1 ≤ (m z y : ℕ) := (m z y).pos
    change TauCeti.ArrowWalk.length p' + 1 ≤
      walkDelay m (TauCeti.ArrowWalk.cons p' e)
    rw [walkDelay_cons]
    omega

/-- When every edge carries the same positive delay `c`, `walkDelay` equals `p.length * c`. -/
theorem walkDelay_const {V : Type*} {G : Digraph V} (c : ℕ+) {s t : V}
    (p : TauCeti.ArrowWalk G.AdjHom s t) :
    walkDelay (fun _ _ ↦ c) p = TauCeti.ArrowWalk.length p * (c : ℕ) := by
  induction p with
  | nil => simp
  | @cons y z p' e ih =>
    change walkDelay (fun _ _ ↦ c) (TauCeti.ArrowWalk.cons p' e) =
      (TauCeti.ArrowWalk.length p' + 1) * (c : ℕ)
    rw [walkDelay_cons, ih, Nat.add_mul, Nat.one_mul]

/-- Delay-alignment condition at node `i`: every positive-length directed walk from an excited node
`r ∈ N_e` to `i` has constant total lag `walkDelay m p + 1 = T i r`. -/
def HasAlignedDelays {V : Type*} (G : Digraph V) (m : V → V → ℕ+) (i : V)
    (N_e : Finset V) (T : V → V → ℕ) : Prop :=
  ∀ r ∈ N_e, ∀ p : TauCeti.ArrowWalk G.AdjHom r i,
    0 < TauCeti.ArrowWalk.length p → walkDelay m p + 1 = T i r

/-- Definitional unfolding of `HasAlignedDelays`. -/
lemma hasAlignedDelays_def {V : Type*} (G : Digraph V) (m : V → V → ℕ+) (i : V)
    (N_e : Finset V) (T : V → V → ℕ) :
    HasAlignedDelays G m i N_e T =
      (∀ r ∈ N_e, ∀ p : TauCeti.ArrowWalk G.AdjHom r i,
        0 < TauCeti.ArrowWalk.length p → walkDelay m p + 1 = T i r) := rfl

/-- Characterization of `HasAlignedDelays`. -/
@[grind =] theorem hasAlignedDelays_iff {V : Type*} {G : Digraph V} {m : V → V → ℕ+} {i : V}
    {N_e : Finset V} {T : V → V → ℕ} :
    HasAlignedDelays G m i N_e T ↔
      ∀ r ∈ N_e, ∀ p : TauCeti.ArrowWalk G.AdjHom r i,
        0 < TauCeti.ArrowWalk.length p → walkDelay m p + 1 = T i r := .rfl

private lemma transGen_of_arrowWalk_length_pos {V : Type*} {G : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk G.AdjHom s t) (hp : 0 < TauCeti.ArrowWalk.length p) :
    Relation.TransGen G.Adj s t := by
  induction p with
  | nil => exact absurd hp (Nat.lt_irrefl 0)
  | @cons a b q e ih =>
    cases q with
    | nil => exact .single e.down
    | cons => exact (ih (Nat.succ_pos _)).tail e.down

private lemma evalOutput_eq_of_hasAlignedDelays_aux {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V)
    {T : V → V → ℕ} (halign : HasAlignedDelays G m i N_e T) {u u' : V → ℕ → ℝ}
    (hu : ∀ r ∈ N_e, Relation.TransGen G.Adj r i → u r (T i r) = u' r (T i r))
    (v : V) (q : TauCeti.ArrowWalk G.AdjHom v i) (hq : 0 < TauCeti.ArrowWalk.length q) :
    evalOutput hG m f (excSignal N_e u) v (walkDelay m q) =
      evalOutput hG m f (excSignal N_e u') v (walkDelay m q) := by
  induction v using (wellFounded_transGen_adj hG).induction with
  | h v ih =>
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkv : G.Adj k v := mem_inNeighbors_iff.mp hk
      let q' : TauCeti.ArrowWalk G.AdjHom k i :=
        TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil k) ⟨hkv⟩) q
      have hq'pos : 0 < TauCeti.ArrowWalk.length q' := by
        rw [← TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.arrows_comp, List.length_append]
        simp
      have hdelay : walkDelay m q' = walkDelay m q + (m v k : ℕ) := by
        dsimp only [q']
        rw [walkDelay_comp, walkDelay_cons, walkDelay_nil, zero_add, add_comm]
      rw [← hdelay, ih k (.single hkv) q' hq'pos]
    · by_cases hv : v ∈ N_e
      · rw [excSignal_apply_of_mem hv, excSignal_apply_of_mem hv, halign v hv q hq]
        exact hu v hv (transGen_of_arrowWalk_length_pos q hq)
      · rw [excSignal_apply_of_notMem hv, excSignal_apply_of_notMem hv]

/-- Under delay alignment at node `i`, `ioMap hG m f N_e i u` depends only on the single
time-delayed sample `u r (T i r)` for each excited ancestor `r ∈ N_e` with `TransGen G.Adj r i`. -/
theorem ioMap_eq_of_hasAlignedDelays {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V) {T : V → V → ℕ}
    (halign : HasAlignedDelays G m i N_e T) {u u' : V → ℕ → ℝ}
    (hu : ∀ r ∈ N_e, Relation.TransGen G.Adj r i → u r (T i r) = u' r (T i r)) :
    ioMap hG m f N_e i u = ioMap hG m f N_e i u' := by
  rw [ioMap_def, ioMap_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : G.Adj j i := mem_inNeighbors_iff.mp hj
  let q : TauCeti.ArrowWalk G.AdjHom j i :=
    TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil j) ⟨hji⟩
  have hqpos : 0 < TauCeti.ArrowWalk.length q := by simp [q]
  have hdelay : walkDelay m q = (m i j : ℕ) := by simp [q]
  congr 1
  rw [← hdelay]
  exact evalOutput_eq_of_hasAlignedDelays_aux hG m f N_e i halign hu j q hqpos

/-- Under delay alignment at node `i`, `ioMap hG m f N_e i u` reduces directly to the
steady-state evaluation at `w r = u r.1 (T i r.1)`. -/
theorem ioMap_eq_sum_steadyStateExc_of_hasAlignedDelays {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V) (i : V)
    {T : V → V → ℕ} (halign : HasAlignedDelays G m i N_e T) (u : V → ℕ → ℝ) :
    ioMap hG m f N_e i u =
      ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e (fun r ↦ u r.1 (T i r.1)) j) := by
  calc
    ioMap hG m f N_e i u = ioMap hG m f N_e i (fun r _ ↦ u r (T i r)) :=
      ioMap_eq_of_hasAlignedDelays hG m f N_e i halign fun _ _ _ ↦ rfl
    _ = ∑ j ∈ inNeighbors G i, f i j (steadyState hG f N_e (fun r ↦ u r (T i r)) j) :=
      ioMap_const_eq hG m f N_e i (fun r ↦ u r (T i r))
    _ = ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e (fun r ↦ u r.1 (T i r.1)) j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [steadyState_eq_steadyStateExc]

/-- Output decomposition at lag `0` under `HasAlignedDelays`. -/
theorem evalOutput_zero_eq_of_hasAlignedDelays {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V)
    [DecidablePred (· ∈ N_e)] (i : V) {T : V → V → ℕ} (halign : HasAlignedDelays G m i N_e T)
    (u : V → ℕ → ℝ) :
    evalOutput hG m f (excSignal N_e u) i 0 =
      (if i ∈ N_e then u i 1 else 0) +
        ∑ j ∈ inNeighbors G i, f i j (steadyStateExc hG f N_e (fun r ↦ u r.1 (T i r.1)) j) := by
  rw [evalOutput_zero_eq, excSignal_apply,
    ioMap_eq_sum_steadyStateExc_of_hasAlignedDelays hG m f N_e i halign u]

/-- Any vertex potential `φ : V → ℕ` compatible with all edge delays (`φ b = φ a + m b a` along
`G.Adj a b`) yields aligned delays `T i r = φ i - φ r + 1` at every vertex `i`. -/
theorem hasAlignedDelays_of_potential {V : Type*} (G : Digraph V) (m : V → V → ℕ+)
    (φ : V → ℕ) (hφ : ∀ ⦃a b : V⦄, G.Adj a b → φ b = φ a + (m b a : ℕ))
    (i : V) (N_e : Finset V) :
    HasAlignedDelays G m i N_e (fun i r ↦ φ i - φ r + 1) := by
  have hwalk : ∀ {s t : V} (p : TauCeti.ArrowWalk G.AdjHom s t),
      φ t = φ s + walkDelay m p := by
    intro s t p
    induction p with
    | nil => simp
    | @cons a b p' e ih => rw [walkDelay_cons, hφ e.down, ih, add_assoc]
  intro r _ p _
  have hp := hwalk p
  dsimp only
  omega

/-- Every layered (multipartite) digraph with uniform edge delays `c : ℕ+` has aligned delays at
every node `i`, with `T i r = (layer i - layer r) * c + 1`. -/
theorem hasAlignedDelays_of_layered {V : Type*} (G : Digraph V) (layer : V → ℕ)
    (hlayer : ∀ ⦃a b : V⦄, G.Adj a b → layer b = layer a + 1) (c : ℕ+)
    (i : V) (N_e : Finset V) :
    HasAlignedDelays G (fun _ _ ↦ c) i N_e (fun i r ↦ (layer i - layer r) * (c : ℕ) + 1) := by
  have hpot : ∀ ⦃a b : V⦄, G.Adj a b → layer b * (c : ℕ) = layer a * (c : ℕ) + (c : ℕ) := by
    intro a b hab; rw [hlayer hab, Nat.add_mul, Nat.one_mul]
  have h := hasAlignedDelays_of_potential G (fun _ _ ↦ c) (fun v ↦ layer v * (c : ℕ)) hpot i N_e
  intro r hr p hp
  have h1 := h r hr p hp
  have hle : layer r ≤ layer i := by
    have hwalk : ∀ {s t : V} (q : TauCeti.ArrowWalk G.AdjHom s t), layer s ≤ layer t := by
      intro s t q
      induction q with
      | nil => exact le_rfl
      | @cons a b _ e ih => exact ih.trans (by rw [hlayer e.down]; omega)
    exact hwalk p
  have hsub : layer i * (c : ℕ) - layer r * (c : ℕ) = (layer i - layer r) * (c : ℕ) :=
    (Nat.sub_mul (layer i) (layer r) (c : ℕ)).symm
  dsimp only at h1 ⊢
  omega

end DelayAlignment

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma finThree_chain_transfer_rank_eq {K : Type*} [Field K] (ψ : ℝ →+* K)
    (d : Fin 3 → K) (hd : ∀ i, d i ≠ 0) {r c : ℕ} (A : Fin r → Fin 3) (B : Fin c → Fin 3) :
    let M₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
    let T : Matrix (Fin 3) (Fin 3) K :=
      Matrix.diagonal d * M₀.map ψ * Matrix.diagonal (fun i ↦ (d i)⁻¹)
    (T.submatrix A B).rank = (M₀.submatrix A B).rank := by
  intro M₀ T
  have hT_sub : T.submatrix A B =
      Matrix.diagonal (d ∘ A) * ((M₀.submatrix A B).map ψ) *
        Matrix.diagonal (fun k ↦ (d (B k))⁻¹) := by
    ext i j; simp [T, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hdetA : (Matrix.diagonal (d ∘ A)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd (A i)
  have hdetB : (Matrix.diagonal (fun k ↦ (d (B k))⁻¹)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero (hd (B k))
  rw [hT_sub, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hdetB),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hdetA),
    rank_map_eq_of_ringHom]

/-- Non-vacuity witness for `GenericNetworkMatrix`: on the connected 3-vertex
chain `0 → 1 → 2` with `N_e = {0}` and `PureNonlinear` edge functions `f i j x = x ^ 3`, the
nonlinear network matrix is generic at `vStar = fun _ ↦ 1`. -/
theorem finThree_chain_genericNetworkMatrix_witness :
    let G : Digraph (Fin 3) := ⟨fun u v ↦ u.1 + 1 = v.1⟩
    let f : Fin 3 → Fin 3 → ℝ → ℝ := fun _ _ x ↦ x ^ 3
    ∃ hG : G.IsAcyclic, EdgeInClass G PureNonlinear f ∧ GenericNetworkMatrix hG f {0} := by
  intro G f
  have hG : G.IsAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩
  refine ⟨hG, fun _ _ _ ↦ pureNonlinear_pow_three, fun _ ↦ 1, fun r c A B ↦ ?_⟩
  let vStar : Fin 3 → ℝ := fun _ ↦ 1
  have hy : ∀ i : Fin 3, steadyState hG f {0} vStar i = 1 := by
    have hy0 : steadyState hG f {0} vStar 0 = 1 := by
      rw [steadyState_eq_of_mem hG f (by simp : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))]
      have hin0 : inNeighbors G 0 = ∅ := by ext x; simp [G]
      simp [hin0, vStar]
    have hy1 : steadyState hG f {0} vStar 1 = 1 := by
      rw [steadyState_eq_of_notMem hG f (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)))]
      have hin1 : inNeighbors G 1 = {0} := by ext x; fin_cases x <;> simp [G]
      simp [hin1, hy0, f]
    have hy2 : steadyState hG f {0} vStar 2 = 1 := by
      rw [steadyState_eq_of_notMem hG f (by decide : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)))]
      have hin2 : inNeighbors G 2 = {1} := by ext x; fin_cases x <;> simp [G]
      simp [hin2, hy1, f]
    intro i; fin_cases i <;> assumption
  have hderiv : deriv (fun x : ℝ ↦ x ^ 3) 1 = 3 := by
    simp [((hasDerivAt_pow 3 (1 : ℝ)).deriv)]
  let M₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if j ≤ i then 1 else 0
  let d_num : Fin 3 → ℝ := ![1, 3, 9]
  let T_num_fac : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal d_num * M₀.map (RingHom.id ℝ) * Matrix.diagonal (fun i ↦ (d_num i)⁻¹)
  have hT_num : (1 - nonlinearNetworkMatrix hG f {0} vStar)⁻¹ = T_num_fac := by
    have hmul : (1 - nonlinearNetworkMatrix hG f {0} vStar) * T_num_fac = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.sub_apply, nonlinearNetworkMatrix_apply, G, hy, f, hderiv, T_num_fac,
          M₀, d_num, Matrix.diagonal_mul, Matrix.mul_diagonal] <;> norm_num
    exact Matrix.inv_eq_right_inv hmul
  let F_sym := FractionRing (MvPolynomial (Fin 3 × Fin 3) ℝ)
  let φ : MvPolynomial (Fin 3 × Fin 3) ℝ →+* F_sym :=
    algebraMap (MvPolynomial (Fin 3 × Fin 3) ℝ) F_sym
  let ψ : ℝ →+* F_sym := φ.comp MvPolynomial.C
  have hφ_inj : Function.Injective φ :=
    IsFractionRing.injective (MvPolynomial (Fin 3 × Fin 3) ℝ) F_sym
  let x₀₁ : F_sym := φ (MvPolynomial.X (0, 1))
  let x₁₂ : F_sym := φ (MvPolynomial.X (1, 2))
  have hx₀₁ : x₀₁ ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr (MvPolynomial.X_ne_zero _)
  have hx₁₂ : x₁₂ ≠ 0 := (map_ne_zero_iff φ hφ_inj).mpr (MvPolynomial.X_ne_zero _)
  let d_sym : Fin 3 → F_sym := ![1, x₀₁, x₀₁ * x₁₂]
  let T_sym_fac : Matrix (Fin 3) (Fin 3) F_sym :=
    Matrix.diagonal d_sym * M₀.map ψ * Matrix.diagonal (fun i ↦ (d_sym i)⁻¹)
  have hT_sym : ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map φ = T_sym_fac := by
    have hmul_left : T_sym_fac * ((1 - (G.symbolicAdj ℝ)ᵀ).map φ) = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.map_apply, Matrix.sub_apply, Digraph.symbolicAdj_apply, G, T_sym_fac, M₀,
          d_sym, x₀₁, x₁₂, Matrix.diagonal_mul, Matrix.mul_diagonal]
      all_goals
        field_simp [hx₀₁, hx₁₂]
        first | exact div_self hx₀₁ | exact div_self (mul_ne_zero hx₀₁ hx₁₂) | ring
    have hinv_one :
        ((1 - (G.symbolicAdj ℝ)ᵀ).map φ) * (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map φ) = 1 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
        Matrix.mul_nonsing_inv _
          (hG.reverse.isUnit_one_sub_det (G.isSupportedOn_symbolicAdj ℝ).transpose), map_one]
    calc
      ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map φ
          = (T_sym_fac * ((1 - (G.symbolicAdj ℝ)ᵀ).map φ)) *
              (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map φ) := by rw [hmul_left, Matrix.one_mul]
      _ = T_sym_fac * (((1 - (G.symbolicAdj ℝ)ᵀ).map φ) *
              (((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map φ)) := Matrix.mul_assoc _ _ _
      _ = T_sym_fac := by rw [hinv_one, Matrix.mul_one]
  rw [hT_num, hT_sym]
  have hd_num : ∀ i, d_num i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [d_num]
  have hd_sym : ∀ i, d_sym i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact hx₀₁
    · exact mul_ne_zero hx₀₁ hx₁₂
  rw [finThree_chain_transfer_rank_eq (RingHom.id ℝ) d_num hd_num A B,
    finThree_chain_transfer_rank_eq ψ d_sym hd_sym A B]

/-- Negative witness on the 6-vertex DAG with edges `0 → 2`, `0 → 3`, `1 → 2`, `1 → 3`, `2 → 4`,
`3 → 5`, `4 → 5` and `N_e = {0, 1}`: choosing proportional branch functions `f 2 0 = f 3 0` and
`f 2 1 = f 3 1` (e.g. all `x ↦ x ^ 3`) gives a `PureNonlinear` family where the `2 × 2` minor from
`{0, 1}` to `{3, 4}` has rank `< 2` at every `v`, failing `GenericNetworkMatrix`. -/
theorem figThreeDAG_unidentifiable_not_genericNetworkMatrix_witness :
    let G : Digraph (Fin 6) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
        (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5) ∨ (u = 4 ∧ v = 5)⟩
    let f : Fin 6 → Fin 6 → ℝ → ℝ := fun _ _ x ↦ x ^ 3
    ∃ hG : G.IsAcyclic, EdgeInClass G PureNonlinear f ∧ ¬ GenericNetworkMatrix hG f {0, 1} := by
  intro G f
  have hG : G.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  refine ⟨hG, fun _ _ _ ↦ pureNonlinear_pow_three, fun hgen ↦ ?_⟩
  let A : Fin 2 → Fin 6 := ![3, 4]
  let B : Fin 2 → Fin 6 := ![0, 1]
  have h03 : G.Adj 0 3 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : G.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h24 : G.Adj 2 4 := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  let P : ∀ k : Fin 2, TauCeti.ArrowWalk G.AdjHom (B k) (A k) := fun
    | ⟨0, _⟩ => TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (0 : Fin 6)) ⟨h03⟩
    | ⟨1, _⟩ =>
      TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (1 : Fin 6)) ⟨h12⟩)
        ⟨h24⟩
  have hP : Pairwise fun i j ↦ TauCeti.AreVertexDisjoint (P i) (P j) := by
    intro i j hij; rw [TauCeti.areVertexDisjoint_iff]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · intro v hv0 hv1; change v ∈ [0, 3] at hv0; change v ∈ [1, 2, 4] at hv1
      fin_cases v <;> simp_all
    · intro v hv1 hv0; change v ∈ [1, 2, 4] at hv1; change v ∈ [0, 3] at hv0
      fin_cases v <;> simp_all
    · exact absurd rfl hij
  have hsym :
      let F_sym := FractionRing (MvPolynomial (Fin 6 × Fin 6) ℝ)
      let T_sym := ((1 - (G.symbolicAdj ℝ)ᵀ)⁻¹).map
        (algebraMap (MvPolynomial (Fin 6 × Fin 6) ℝ) F_sym)
      (T_sym.submatrix A B).rank = 2 :=
    (hG.rank_submatrix_inv_one_sub_transpose_symbolicAdj_eq_iff ℝ A B).mpr ⟨id, P, hP⟩
  obtain ⟨vStar, hvStar⟩ := hgen
  have hrank2 : (((1 - nonlinearNetworkMatrix hG f {0, 1} vStar)⁻¹).submatrix A B).rank = 2 :=
    (hvStar 2 2 A B).trans hsym
  have hdet_ne : (((1 - nonlinearNetworkMatrix hG f {0, 1} vStar)⁻¹).submatrix A B).det ≠ 0 := by
    intro h0
    obtain ⟨x, hx_ne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hker : LinearMap.ker
        ((((1 - nonlinearNetworkMatrix hG f {0, 1} vStar)⁻¹).submatrix A B).mulVecLin) = ⊥ := by
      have hdim := LinearMap.finrank_range_add_finrank_ker
        ((((1 - nonlinearNetworkMatrix hG f {0, 1} vStar)⁻¹).submatrix A B).mulVecLin)
      rw [← Matrix.rank, hrank2, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hx_mem : x ∈ LinearMap.ker
        ((((1 - nonlinearNetworkMatrix hG f {0, 1} vStar)⁻¹).submatrix A B).mulVecLin) := hx
    rw [hker, Submodule.mem_bot] at hx_mem
    exact hx_ne hx_mem
  let N : Matrix (Fin 6) (Fin 6) ℝ := nonlinearNetworkMatrix hG f {0, 1} vStar
  have hN30 : N 3 0 = N 2 0 := by
    simp only [N, nonlinearNetworkMatrix_apply_of_adj hG f {0, 1} vStar h03,
      nonlinearNetworkMatrix_apply_of_adj hG f {0, 1} vStar (Or.inl ⟨rfl, rfl⟩)]; rfl
  have hN31 : N 3 1 = N 2 1 := by
    simp only [N, nonlinearNetworkMatrix_apply_of_adj hG f {0, 1} vStar
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      nonlinearNetworkMatrix_apply_of_adj hG f {0, 1} vStar h12]; rfl
  have hNz : ∀ i j : Fin 6, ¬ G.Adj j i → N i j = 0 :=
    fun i j hji ↦ nonlinearNetworkMatrix_apply_of_not_adj hG f {0, 1} vStar hji
  have hN0 : ∀ k : Fin 6, N 0 k = 0 := fun k ↦ hNz 0 k (by fin_cases k <;> simp [G])
  have hN1 : ∀ k : Fin 6, N 1 k = 0 := fun k ↦ hNz 1 k (by fin_cases k <;> simp [G])
  have hN2 : N 2 2 = 0 ∧ N 2 3 = 0 ∧ N 2 4 = 0 ∧ N 2 5 = 0 :=
    ⟨hNz 2 2 (by simp [G]), hNz 2 3 (by simp [G]), hNz 2 4 (by simp [G]), hNz 2 5 (by simp [G])⟩
  have hN3 : N 3 2 = 0 ∧ N 3 3 = 0 ∧ N 3 4 = 0 ∧ N 3 5 = 0 :=
    ⟨hNz 3 2 (by simp [G]), hNz 3 3 (by simp [G]), hNz 3 4 (by simp [G]), hNz 3 5 (by simp [G])⟩
  have hN4 : N 4 0 = 0 ∧ N 4 1 = 0 ∧ N 4 3 = 0 ∧ N 4 4 = 0 ∧ N 4 5 = 0 :=
    ⟨hNz 4 0 (by simp [G]), hNz 4 1 (by simp [G]), hNz 4 3 (by simp [G]),
      hNz 4 4 (by simp [G]), hNz 4 5 (by simp [G])⟩
  have hprod : (1 - N) * (1 - N)⁻¹ = 1 := one_sub_mul_transferMatrix hG f {0, 1} vStar
  have entry : ∀ i j : Fin 6, ((1 - N) * (1 - N)⁻¹) i j =
      (1 : Matrix (Fin 6) (Fin 6) ℝ) i j := fun i j ↦ congrFun (congrFun hprod i) j
  have h0 : ∀ j : Fin 6, (1 - N)⁻¹ 0 j = if 0 = j then 1 else 0 := fun j ↦ by
    have h := entry 0 j; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
    simpa [Matrix.sub_apply, Matrix.one_apply, hN0] using h
  have h1 : ∀ j : Fin 6, (1 - N)⁻¹ 1 j = if 1 = j then 1 else 0 := fun j ↦ by
    have h := entry 1 j; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
    simpa [Matrix.sub_apply, Matrix.one_apply, hN1] using h
  have h2 : ∀ j : Fin 6, (j = 0 ∨ j = 1) → (1 - N)⁻¹ 2 j = N 2 j := fun j hj ↦ by
    rcases hj with rfl | rfl
    · have h := entry 2 0; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
      simp [Matrix.sub_apply, hN2, h0, h1] at h; linarith
    · have h := entry 2 1; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
      simp [Matrix.sub_apply, hN2, h0, h1] at h; linarith
  have h3 : ∀ j : Fin 6, (j = 0 ∨ j = 1) → (1 - N)⁻¹ 3 j = N 3 j := fun j hj ↦ by
    rcases hj with rfl | rfl
    · have h := entry 3 0; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
      simp [Matrix.sub_apply, hN3, h0, h1] at h; linarith
    · have h := entry 3 1; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
      simp [Matrix.sub_apply, hN3, h0, h1] at h; linarith
  have h4 : ∀ j : Fin 6, (j = 0 ∨ j = 1) → (1 - N)⁻¹ 4 j = N 4 2 * N 2 j := fun j hj ↦ by
    rcases hj with rfl | rfl
    · have h := entry 4 0; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
      simp [Matrix.sub_apply, hN4, h2 0 (.inl rfl)] at h; linarith
    · have h := entry 4 1; rw [Matrix.mul_apply, Fin.sum_univ_six] at h
      simp [Matrix.sub_apply, hN4, h2 1 (.inr rfl)] at h; linarith
  exact hdet_ne (by
    rw [Matrix.det_fin_two]
    change (1 - N)⁻¹ 3 0 * (1 - N)⁻¹ 4 1 - (1 - N)⁻¹ 3 1 * (1 - N)⁻¹ 4 0 = 0
    rw [h3 0 (.inl rfl), h3 1 (.inr rfl), h4 0 (.inl rfl), h4 1 (.inr rfl), hN30, hN31]; ring)

/-- Delay-alignment witness on the 3-vertex triangle `0 → 1`, `1 → 2`, `0 → 2`
with `N_e = {0}` and `m 2 0 = m 1 0 + m 2 1`: node `2` satisfies `HasAlignedDelays` with
`T 2 0 = m 1 0 + m 2 1 + 1`, collapsing `ioMap` at node `2` to a single lag `u 0 (T 2 0)`. -/
theorem finThree_triangle_hasAlignedDelays_witness (a b : ℕ+) (f : Fin 3 → Fin 3 → ℝ → ℝ)
    (u : Fin 3 → ℕ → ℝ) :
    let G : Digraph (Fin 3) := ⟨fun x y ↦ x.1 < y.1⟩
    let m : Fin 3 → Fin 3 → ℕ+ :=
      fun x y ↦ if x = 1 ∧ y = 0 then a else if x = 2 ∧ y = 1 then b else a + b
    let T : Fin 3 → Fin 3 → ℕ := fun i r ↦
      if i = 2 ∧ r = 0 then (a : ℕ) + (b : ℕ) + 1 else if i = 1 ∧ r = 0 then (a : ℕ) + 1 else 0
    ∃ hG : G.IsAcyclic, HasAlignedDelays G m 2 {0} T ∧
      ioMap hG m f {0} 2 u = f 2 0 (u 0 (T 2 0)) + f 2 1 (f 1 0 (u 0 (T 2 0))) := by
  intro G m T
  have hG : G.IsAcyclic :=
    Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩
  let φ : Fin 3 → ℕ := fun | 0 => 0 | 1 => (a : ℕ) | 2 => (a : ℕ) + (b : ℕ)
  have hφ : ∀ ⦃x y : Fin 3⦄, G.Adj x y → φ y = φ x + (m y x : ℕ) := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [G, φ, m]
  have halign_φ := hasAlignedDelays_of_potential G m φ hφ 2 {0}
  have halign : HasAlignedDelays G m 2 {0} T := by
    intro r hr p hp; rw [Finset.mem_singleton] at hr; subst hr
    simpa [T, φ] using halign_φ 0 (by simp) p hp
  refine ⟨hG, halign, ?_⟩
  rw [ioMap_eq_sum_steadyStateExc_of_hasAlignedDelays hG m f {0} 2 halign u]
  have hin0 : inNeighbors G 0 = ∅ := by ext x; simp [G]
  have hin1 : inNeighbors G 1 = {0} := by ext x; fin_cases x <;> simp [G]
  have hin2 : inNeighbors G 2 = {0, 1} := by ext x; fin_cases x <;> simp [G]
  have hy0 : steadyStateExc hG f {0} (fun r ↦ u r.1 (T 2 r.1)) 0 = u 0 (T 2 0) := by
    rw [steadyStateExc_eq_extendExc, hin0, Finset.sum_empty, zero_add,
      extendExc_apply_of_mem (by simp : (0 : Fin 3) ∈ ({0} : Finset (Fin 3)))]
  have hy1 : steadyStateExc hG f {0} (fun r ↦ u r.1 (T 2 r.1)) 1 = f 1 0 (u 0 (T 2 0)) := by
    rw [steadyStateExc_eq_extendExc, hin1, Finset.sum_singleton,
      extendExc_apply_of_notMem (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3))),
      add_zero, hy0]
  rw [hin2, Finset.sum_pair (by decide), hy0, hy1]

/-- Multipartite 9-vertex digraph with 4 layers (`{0,1}`, `{2,3,4}`, `{5,6}`, `{7,8}`)
and uniform edge delay `c : ℕ+`: acyclic, weakly connected, and delay-aligned at every vertex. -/
theorem figTwoMultipartite_hasAlignedDelays_witness (c : ℕ+) :
    let G : Digraph (Fin 9) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨
        (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 6) ∨ (u = 2 ∧ v = 5) ∨ (u = 2 ∧ v = 6) ∨
        (u = 5 ∧ v = 7) ∨ (u = 6 ∧ v = 8) ∨ (u = 6 ∧ v = 7)⟩
    let N_e : Finset (Fin 9) := {0, 1, 2, 4, 5}
    let layer : Fin 9 → ℕ := fun | 0 | 1 => 0 | 2 | 3 | 4 => 1 | 5 | 6 => 2 | 7 | 8 => 3
    let T : Fin 9 → Fin 9 → ℕ := fun i r ↦ (layer i - layer r) * (c : ℕ) + 1
    G.IsAcyclic ∧ G.toSimpleGraphInclusive.Connected ∧
      ∀ i : Fin 9, HasAlignedDelays G (fun _ _ ↦ c) i N_e T := by
  intro G N_e layer T
  have hlayer : ∀ ⦃a b : Fin 9⦄, G.Adj a b → layer b = layer a + 1 := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  have hG : G.IsAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide⟩
  have hconn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hadj : ∀ a b : Fin 9, G.Adj a b → G.toSimpleGraphInclusive.Reachable a b :=
      fun a b hab ↦ SimpleGraph.Adj.reachable ⟨fun h ↦ hG.isLoopless.not_adj_self a (h ▸ hab),
        Or.inl hab⟩
    have r02 := hadj 0 2 (Or.inl ⟨rfl, rfl⟩)
    have r03 := hadj 0 3 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have r14 := hadj 1 4 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have r36 := hadj 3 6 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have r46 := hadj 4 6 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    have r25 := hadj 2 5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    have r57 := hadj 5 7 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl⟩))))))))
    have r68 := hadj 6 8 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))))
    have h0 : ∀ w : Fin 9, G.toSimpleGraphInclusive.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact .refl 0
      · exact r03.trans (r36.trans (r46.symm.trans r14.symm))
      · exact r02
      · exact r03
      · exact r03.trans (r36.trans r46.symm)
      · exact r02.trans r25
      · exact r03.trans r36
      · exact r02.trans (r25.trans r57)
      · exact r03.trans (r36.trans r68)
    exact (h0 u).symm.trans (h0 v)
  exact ⟨hG, hconn, fun i ↦ hasAlignedDelays_of_layered G layer hlayer c i N_e⟩

end Witnesses

end Papers.arxiv_2409_03559
