module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Guy Van den Broeck, "On the
   Relationship Between Monotone and Squared Probabilistic Circuits", arXiv:2408.00876,
   https://arxiv.org/abs/2408.00876. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2408_00876.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_00876.ComplexProduct
import Papers.arxiv_2408_00876.Factorization

/-!
# Augmented Probabilistic Circuits (Definition 5) and InceptionPC Distribution

This module formalizes Definition 5 (Augmented PC, `main.tex:322-328`) and the InceptionPC
probability distribution (`main.tex:331-334`) of Wang & Van den Broeck, *"On the Relationship
Between Monotone and Squared Probabilistic Circuits"* (`arXiv:2408.00876`).

## Main definitions

- `ProbabilisticCircuit.HasUniformSumDegree`: every reachable sum node has a uniform number of
  children `K_U * K_W` (`main.tex:320, 323`).
- `ProbabilisticCircuit.HasSumConsistentProdChildren`: no reachable product child is an input node
  sharing a scope with a reachable sum node (exact condition for `C_aug` smoothness).
- `sumScopeFinset`, `SumScope`, `AugVar`, `AugDom`, `augAssign`: latent variables `U, W` indexed
  by scopes of reachable sum nodes (`main.tex:320`).
- `augmentedCircuit`: verbatim Definition 5 construction `C_aug` replacing each child
  `n_{i K_W + j}` of a sum node `n` by `n_{i K_W + j} × ⟦U_{sc(n)} = i⟧ × ⟦W_{sc(n)} = j⟧`
  (`main.tex:322-328`).
- `inceptionUnnorm`, `inceptionProb`: unnormalized and normalized InceptionPC distributions
  (`main.tex:331-334`).

## Main results

- `augmentedCircuit_evalNode_input`, `augmentedCircuit_evalNode_prod`,
  `augmentedCircuit_evalNode_sum`: exact node-by-node evaluation recurrences of `C_aug`.
- `augmentedCircuit_scopeNode_mem`, `augmentedCircuit_evalNode_congr`: scope containment and
  dependence congruence of `C_aug`.
- `augmentedCircuit_isDecomposable`: `C_aug` retains decomposability (`main.tex:342`).
- `augmentedCircuit_isSmooth`, `augmentedCircuit_isStructuredDecomposable`: under
  `HasSumConsistentProdChildren`, `C_aug` retains smoothness and structured decomposability
  (`main.tex:342`).
- `inceptionProb_nonneg_and_sum`: `inceptionProb` is a valid probability distribution.
-/

public section

namespace Papers.arxiv_2408_00876

universe u

section AugmentedDefs

variable {R : Type*} {V : Type*} [DecidableEq V] {Dom : V → Type u}

/-- Every reachable sum node in `C` has exactly `d` children (`main.tex:320, 323`). -/
def ProbabilisticCircuit.HasUniformSumDegree (C : ProbabilisticCircuit R Dom) (d : ℕ) : Prop :=
  ∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)),
    C.IsReachable i → C.nodes i = .sum cs → cs.length = d

/-- Characterization of `HasUniformSumDegree`. -/
theorem ProbabilisticCircuit.hasUniformSumDegree_iff {C : ProbabilisticCircuit R Dom} {d : ℕ} :
    C.HasUniformSumDegree d ↔
      ∀ (i : Fin C.numNodes) (cs : List (R × Fin i.1)),
        C.IsReachable i → C.nodes i = .sum cs → cs.length = d :=
  Iff.rfl

/-- Applying `HasUniformSumDegree` to a reachable sum node. -/
theorem ProbabilisticCircuit.HasUniformSumDegree.apply {C : ProbabilisticCircuit R Dom} {d : ℕ}
    (h : C.HasUniformSumDegree d) {i : Fin C.numNodes} {cs : List (R × Fin i.1)}
    (hr : C.IsReachable i) (hn : C.nodes i = .sum cs) :
    cs.length = d :=
  h i cs hr hn

/-- No reachable product node has an input child whose scope coincides with the scope of a reachable
sum node. This is the exact condition ensuring that `C_aug` retains smoothness (`main.tex:342`)
and that `K_U = 1` / `K_W = 1` recover squared / monotone PCs without duplicate latent factors. -/
def ProbabilisticCircuit.HasSumConsistentProdChildren (C : ProbabilisticCircuit R Dom) : Prop :=
  ∀ (p : Fin C.numNodes) (cs : List (Fin p.1)),
    C.IsReachable p → C.nodes p = .prod cs →
      ∀ c ∈ cs, ∀ (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
        C.nodes ⟨c.1, lt_trans c.2 p.2⟩ = .input sc fn →
          ∀ (s : Fin C.numNodes) (cs' : List (R × Fin s.1)),
            C.IsReachable s → C.nodes s = .sum cs' → C.scopeNode s ≠ sc

/-- Characterization of `HasSumConsistentProdChildren`. -/
theorem ProbabilisticCircuit.hasSumConsistentProdChildren_iff {C : ProbabilisticCircuit R Dom} :
    C.HasSumConsistentProdChildren ↔
      ∀ (p : Fin C.numNodes) (cs : List (Fin p.1)),
        C.IsReachable p → C.nodes p = .prod cs →
          ∀ c ∈ cs, ∀ (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R),
            C.nodes ⟨c.1, lt_trans c.2 p.2⟩ = .input sc fn →
              ∀ (s : Fin C.numNodes) (cs' : List (R × Fin s.1)),
                C.IsReachable s → C.nodes s = .sum cs' → C.scopeNode s ≠ sc :=
  Iff.rfl

/-- The finset of scopes of all reachable sum nodes in `C` (`main.tex:320`). -/
noncomputable def sumScopeFinset (C : ProbabilisticCircuit R Dom) : Finset (Finset V) := by
  classical
  exact (C.reachableNodes.filter (fun u => ∃ cs, C.nodes u = .sum cs)).image C.scopeNode

/-- Membership characterization for `sumScopeFinset`. -/
theorem mem_sumScopeFinset_iff {C : ProbabilisticCircuit R Dom} {S : Finset V} :
    S ∈ sumScopeFinset C ↔
      ∃ u : Fin C.numNodes, C.IsReachable u ∧ (∃ cs, C.nodes u = .sum cs) ∧ C.scopeNode u = S := by
  classical
  unfold sumScopeFinset
  simp only [Finset.mem_image, Finset.mem_filter, ProbabilisticCircuit.mem_reachableNodes_iff]
  constructor
  · rintro ⟨u, ⟨hr, hsum⟩, rfl⟩; exact ⟨u, hr, hsum, rfl⟩
  · rintro ⟨u, hr, hsum, rfl⟩; exact ⟨u, ⟨hr, hsum⟩, rfl⟩

/-- Type of scopes of reachable sum nodes in `C`, canonically finite via `sumScopeFinset C`. -/
abbrev SumScope (C : ProbabilisticCircuit R Dom) := { S : Finset V // S ∈ sumScopeFinset C }

/-- Every scope in `SumScope C` is contained in the root scope `C.scope`. -/
theorem sumScope_subset_root (C : ProbabilisticCircuit R Dom) (T : SumScope C) :
    T.1 ⊆ C.scope := by
  rcases mem_sumScopeFinset_iff.mp T.2 with ⟨u, hru, _, hTu⟩
  rw [← hTu]
  exact C.scopeNode_subset_of_isReachable hru

/-- Every scope in `SumScope C` is nonempty when `C` has proper internal nodes and nonempty
reachable input scopes. -/
theorem sumScope_nonempty (C : ProbabilisticCircuit ℂ Dom)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (T : SumScope C) : T.1.Nonempty := by
  rcases mem_sumScopeFinset_iff.mp T.2 with ⟨u, hru, _, hTu⟩
  rw [← hTu]
  exact reachable_scopeNode_nonempty C hproper hne_in u hru

/-- Variable index type `V ∪ U ∪ W` of the augmented probabilistic circuit (`main.tex:320`). -/
abbrev AugVar (C : ProbabilisticCircuit R Dom) := V ⊕ (SumScope C ⊕ SumScope C)

/-- Variable domain assignment for the augmented PC (`main.tex:320`): `Dom v` for `v ∈ V`,
`ULift (Fin K_U)` for `U_S`, and `ULift (Fin K_W)` for `W_S`. -/
@[expose] def AugDom (C : ProbabilisticCircuit R Dom) (K_U K_W : ℕ) : AugVar C → Type u
  | .inl v => Dom v
  | .inr (.inl _) => ULift.{u} (Fin K_U)
  | .inr (.inr _) => ULift.{u} (Fin K_W)

/-- Combine a visible assignment `x` and latent assignments `uA, wA` into an assignment on
`AugVar C`. -/
@[expose] def augAssign (C : ProbabilisticCircuit R Dom) {K_U K_W : ℕ}
    (x : ∀ v : V, Dom v) (uA : SumScope C → Fin K_U) (wA : SumScope C → Fin K_W) :
    ∀ a : AugVar C, AugDom C K_U K_W a
  | .inl v => x v
  | .inr (.inl S) => ULift.up (uA S)
  | .inr (.inr S) => ULift.up (wA S)

private abbrev augStride (K_U K_W : ℕ) : ℕ := 3 * (K_U * K_W) + 1

private abbrev augOrigIdxImpl (C : ProbabilisticCircuit R Dom) (K_U K_W : ℕ)
    (u : Fin C.numNodes) : Fin (C.numNodes * augStride K_U K_W) :=
  ⟨u.1 * augStride K_U K_W + 3 * (K_U * K_W), by
    have h1 : (u.1 + 1) * augStride K_U K_W ≤ C.numNodes * augStride K_U K_W :=
      Nat.mul_le_mul_right _ u.2
    simp only [augStride] at h1 ⊢; linarith⟩

private theorem augOrigIdx_lt_block {M K_U K_W : ℕ} {u : Fin M} (c : Fin u.1) (r : ℕ) :
    c.1 * augStride K_U K_W + 3 * (K_U * K_W) < u.1 * augStride K_U K_W + r := by
  have h1 : (c.1 + 1) * augStride K_U K_W ≤ u.1 * augStride K_U K_W :=
    Nat.mul_le_mul_right _ c.2
  simp only [augStride] at h1 ⊢; linarith

/-- Helper building the indicator/product-gate node for a sum node `u` and branch `t < K_U * K_W`
at remainder slot `rem`. -/
private noncomputable def augSumHelperNode [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (rem : Fin (augStride K_U K_W))
    (hrem : rem.1 < 3 * (K_U * K_W)) (hr : C.IsReachable u)
    (cs : List (R × Fin u.1)) (hn : C.nodes u = .sum cs)
    (hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) :
    NodeKind R (AugDom C K_U K_W) (u.1 * augStride K_U K_W + rem.1) :=
  let t : ℕ := rem.1 / 3
  have ht : t < K_U * K_W := by omega
  let S : SumScope C := ⟨C.scopeNode u, mem_sumScopeFinset_iff.mpr ⟨u, hr, ⟨cs, hn⟩, rfl⟩⟩
  let i : Fin K_U := ⟨t / K_W, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
  let j : Fin K_W := ⟨t % K_W, Nat.mod_lt t hdeg.2.2⟩
  if h0 : rem.1 % 3 = 0 then
    .input {Sum.inr (Sum.inl S)} (fun a =>
      if (a ⟨Sum.inr (Sum.inl S), Finset.mem_singleton_self _⟩).down = i then 1 else 0)
  else if h1 : rem.1 % 3 = 1 then
    .input {Sum.inr (Sum.inr S)} (fun a =>
      if (a ⟨Sum.inr (Sum.inr S), Finset.mem_singleton_self _⟩).down = j then 1 else 0)
  else
    let c := (cs[t]'(by omega)).2
    .prod [
      ⟨c.1 * augStride K_U K_W + 3 * (K_U * K_W), augOrigIdx_lt_block c rem.1⟩,
      ⟨u.1 * augStride K_U K_W + 3 * t, by omega⟩,
      ⟨u.1 * augStride K_U K_W + (3 * t + 1), by omega⟩]

/-- Node specification at block `(u, rem)` of `augmentedCircuit` (Definition 5,
`main.tex:322-328`). -/
private noncomputable def augNodeAt [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (rem : Fin (augStride K_U K_W)) :
    NodeKind R (AugDom C K_U K_W) (u.1 * augStride K_U K_W + rem.1) := by
  classical
  exact if hlast : rem.1 = 3 * (K_U * K_W) then
    if hr : C.IsReachable u then
      match C.nodes u with
      | .input sc fn =>
        .input (sc.image Sum.inl)
          (fun a => fn (fun v => a ⟨Sum.inl v.1, Finset.mem_image_of_mem Sum.inl v.2⟩))
      | .prod cs =>
        .prod (cs.map (fun c =>
          ⟨c.1 * augStride K_U K_W + 3 * (K_U * K_W), augOrigIdx_lt_block c rem.1⟩))
      | .sum cs =>
        if hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W then
          .sum ((List.finRange (K_U * K_W)).map (fun t =>
            ((cs[t.1]'(by have := t.2; omega)).1,
              ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), by have := t.2; omega⟩)))
        else .input ∅ (fun _ => 0)
    else .input ∅ (fun _ => 0)
  else
    if hr : C.IsReachable u then
      if hsum : ∃ cs, C.nodes u = .sum cs ∧ cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W then
        augSumHelperNode C K_U K_W u rem (by have := rem.2; simp only [augStride] at this; omega)
          hr (Classical.choose hsum) (Classical.choose_spec hsum).1 (Classical.choose_spec hsum).2
      else .input ∅ (fun _ => 0)
    else .input ∅ (fun _ => 0)

private noncomputable abbrev augmentedCircuitImpl [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) : ProbabilisticCircuit R (AugDom C K_U K_W) :=
  { numNodes := C.numNodes * augStride K_U K_W
    nodes := fun idx =>
      let B := augStride K_U K_W
      have hB : 0 < B := Nat.succ_pos _
      have hu : idx.1 / B < C.numNodes :=
        Nat.div_lt_of_lt_mul (mul_comm C.numNodes (augStride K_U K_W) ▸ idx.2)
      have hrem : idx.1 % B < B := Nat.mod_lt _ hB
      have hidx : idx.1 / B * B + idx.1 % B = idx.1 := by
        simpa [mul_comm] using Nat.div_add_mod idx.1 B
      hidx ▸ augNodeAt C K_U K_W ⟨idx.1 / B, hu⟩ ⟨idx.1 % B, hrem⟩
    root := augOrigIdxImpl C K_U K_W C.root }

/-- Definition 5 (`main.tex:322-328`): the augmented probabilistic circuit `C_aug` over
`V ∪ U ∪ W`, replacing each child `n_{i K_W + j}` of a reachable sum node `n` by
`n_{i K_W + j} × ⟦U_{sc(n)} = i⟧ × ⟦W_{sc(n)} = j⟧`. -/
noncomputable def augmentedCircuit [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) : ProbabilisticCircuit R (AugDom C K_U K_W) :=
  augmentedCircuitImpl C K_U K_W

/-- Index of original node `u` inside `augmentedCircuit C K_U K_W`. -/
noncomputable def augOrigIdx [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) : Fin (augmentedCircuit C K_U K_W).numNodes :=
  augOrigIdxImpl C K_U K_W u

/-- The root of `augmentedCircuit C K_U K_W` is `augOrigIdx C K_U K_W C.root`. -/
theorem augOrigIdx_root [CommSemiring R] (C : ProbabilisticCircuit R Dom) (K_U K_W : ℕ) :
    augOrigIdx C K_U K_W C.root = (augmentedCircuit C K_U K_W).root := by
  rfl

private theorem augmentedCircuit_nodes_eq [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (rem : Fin (augStride K_U K_W))
    (hidx : u.1 * augStride K_U K_W + rem.1 < C.numNodes * augStride K_U K_W) :
    (augmentedCircuitImpl C K_U K_W).nodes ⟨u.1 * augStride K_U K_W + rem.1, hidx⟩ =
      augNodeAt C K_U K_W u rem := by
  let B := augStride K_U K_W
  have hB : 0 < B := Nat.succ_pos _
  have hdiv : (u.1 * B + rem.1) / B = u.1 := by
    rw [mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt rem.2, add_zero]
  have hmod : (u.1 * B + rem.1) % B = rem.1 := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt rem.2]
  dsimp only [augmentedCircuitImpl]
  generalize_proofs hp1 hp2 hp3
  revert hp1 hp2 hp3
  rw [hdiv, hmod]
  intro hp1 hp2 hp3
  rfl

private theorem augNodeAt_orig_input [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (hr : C.IsReachable u)
    (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R) (hn : C.nodes u = .input sc fn) :
    (augmentedCircuitImpl C K_U K_W).nodes (augOrigIdxImpl C K_U K_W u) =
      .input (sc.image Sum.inl)
        (fun a => fn (fun v => a ⟨Sum.inl v.1, Finset.mem_image_of_mem Sum.inl v.2⟩)) := by
  rw [augmentedCircuit_nodes_eq C K_U K_W u ⟨3 * (K_U * K_W), by simp [augStride]⟩
    (augOrigIdxImpl C K_U K_W u).2]
  unfold augNodeAt
  simp only [↓reduceDIte, hr, hn]

private theorem augNodeAt_orig_prod [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (hr : C.IsReachable u)
    (cs : List (Fin u.1)) (hn : C.nodes u = .prod cs) :
    (augmentedCircuitImpl C K_U K_W).nodes (augOrigIdxImpl C K_U K_W u) =
      .prod (cs.map (fun c =>
        ⟨c.1 * augStride K_U K_W + 3 * (K_U * K_W),
          augOrigIdx_lt_block c (3 * (K_U * K_W))⟩)) := by
  rw [augmentedCircuit_nodes_eq C K_U K_W u ⟨3 * (K_U * K_W), by simp [augStride]⟩
    (augOrigIdxImpl C K_U K_W u).2]
  unfold augNodeAt
  simp only [↓reduceDIte, hr, hn]

private theorem augNodeAt_orig_sum [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (hr : C.IsReachable u)
    (cs : List (R × Fin u.1)) (hn : C.nodes u = .sum cs)
    (hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) :
    (augmentedCircuitImpl C K_U K_W).nodes (augOrigIdxImpl C K_U K_W u) =
      .sum ((List.finRange (K_U * K_W)).map (fun t =>
        ((cs[t.1]'(by have := t.2; omega)).1,
          ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), by
            dsimp only [augOrigIdxImpl]; have := t.2; omega⟩))) := by
  rw [augmentedCircuit_nodes_eq C K_U K_W u ⟨3 * (K_U * K_W), by simp [augStride]⟩
    (augOrigIdxImpl C K_U K_W u).2]
  unfold augNodeAt
  simp only [↓reduceDIte, hr, hn, hdeg, and_self]

private theorem augSumHelperNode_congr [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (rem : Fin (augStride K_U K_W))
    (hrem : rem.1 < 3 * (K_U * K_W)) (hr : C.IsReachable u)
    {cs₁ cs₂ : List (R × Fin u.1)} (hcs : cs₁ = cs₂)
    (hn₁ : C.nodes u = .sum cs₁) (hn₂ : C.nodes u = .sum cs₂)
    (hdeg₁ : cs₁.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W)
    (hdeg₂ : cs₂.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) :
    augSumHelperNode C K_U K_W u rem hrem hr cs₁ hn₁ hdeg₁ =
      augSumHelperNode C K_U K_W u rem hrem hr cs₂ hn₂ hdeg₂ := by
  subst hcs; rfl

private theorem augNodeAt_helper_eq [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (rem : Fin (augStride K_U K_W))
    (hrem : rem.1 < 3 * (K_U * K_W)) (hr : C.IsReachable u)
    (cs : List (R × Fin u.1)) (hn : C.nodes u = .sum cs)
    (hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W)
    (hidx : u.1 * augStride K_U K_W + rem.1 < C.numNodes * augStride K_U K_W) :
    (augmentedCircuitImpl C K_U K_W).nodes ⟨u.1 * augStride K_U K_W + rem.1, hidx⟩ =
      augSumHelperNode C K_U K_W u rem hrem hr cs hn hdeg := by
  rw [augmentedCircuit_nodes_eq C K_U K_W u rem hidx]
  unfold augNodeAt
  have hne : rem.1 ≠ 3 * (K_U * K_W) := by omega
  have hsum : ∃ cs', C.nodes u = .sum cs' ∧ cs'.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W :=
    ⟨cs, hn, hdeg⟩
  simp only [hne, ↓reduceDIte, hr, hsum]
  exact augSumHelperNode_congr C K_U K_W u rem hrem hr
    (NodeKind.sum.inj ((Classical.choose_spec hsum).1.symm.trans hn)) _ hn _ hdeg

private theorem augNodeAt_indU [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (hr : C.IsReachable u)
    (cs : List (R × Fin u.1)) (hn : C.nodes u = .sum cs)
    (hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) (t : Fin (K_U * K_W))
    (hidx : u.1 * augStride K_U K_W + 3 * t.1 < C.numNodes * augStride K_U K_W) :
    (augmentedCircuitImpl C K_U K_W).nodes ⟨u.1 * augStride K_U K_W + 3 * t.1, hidx⟩ =
      .input {Sum.inr (Sum.inl ⟨C.scopeNode u,
          mem_sumScopeFinset_iff.mpr ⟨u, hr, ⟨cs, hn⟩, rfl⟩⟩)}
        (fun a =>
          if (a ⟨Sum.inr (Sum.inl ⟨C.scopeNode u,
              mem_sumScopeFinset_iff.mpr ⟨u, hr, ⟨cs, hn⟩, rfl⟩⟩),
            Finset.mem_singleton_self _⟩).down =
            ⟨t.1 / K_W, Nat.div_lt_of_lt_mul (mul_comm K_U K_W ▸ t.2)⟩
          then 1 else 0) := by
  rw [augNodeAt_helper_eq C K_U K_W u ⟨3 * t.1, by dsimp [augStride]; omega⟩
    (by dsimp; omega) hr cs hn hdeg hidx]
  unfold augSumHelperNode
  have hmod0 : 3 * t.1 % 3 = 0 := by omega
  have hdiv : 3 * t.1 / 3 = t.1 := by omega
  simp only [hmod0, ↓reduceDIte, hdiv]

private theorem augNodeAt_indW [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (hr : C.IsReachable u)
    (cs : List (R × Fin u.1)) (hn : C.nodes u = .sum cs)
    (hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) (t : Fin (K_U * K_W))
    (hidx : u.1 * augStride K_U K_W + (3 * t.1 + 1) < C.numNodes * augStride K_U K_W) :
    (augmentedCircuitImpl C K_U K_W).nodes ⟨u.1 * augStride K_U K_W + (3 * t.1 + 1), hidx⟩ =
      .input {Sum.inr (Sum.inr ⟨C.scopeNode u,
          mem_sumScopeFinset_iff.mpr ⟨u, hr, ⟨cs, hn⟩, rfl⟩⟩)}
        (fun a =>
          if (a ⟨Sum.inr (Sum.inr ⟨C.scopeNode u,
              mem_sumScopeFinset_iff.mpr ⟨u, hr, ⟨cs, hn⟩, rfl⟩⟩),
            Finset.mem_singleton_self _⟩).down =
            ⟨t.1 % K_W, Nat.mod_lt t.1 hdeg.2.2⟩
          then 1 else 0) := by
  rw [augNodeAt_helper_eq C K_U K_W u ⟨3 * t.1 + 1, by dsimp [augStride]; omega⟩
    (by dsimp; omega) hr cs hn hdeg hidx]
  unfold augSumHelperNode
  have hmod1 : (3 * t.1 + 1) % 3 = 1 := by omega
  have hdiv : (3 * t.1 + 1) / 3 = t.1 := by omega
  simp only [hmod1, Nat.one_ne_zero, ↓reduceDIte, hdiv]

private theorem augNodeAt_prodGate [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (hr : C.IsReachable u)
    (cs : List (R × Fin u.1)) (hn : C.nodes u = .sum cs)
    (hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) (t : Fin (K_U * K_W))
    (hidx : u.1 * augStride K_U K_W + (3 * t.1 + 2) < C.numNodes * augStride K_U K_W) :
    (augmentedCircuitImpl C K_U K_W).nodes ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), hidx⟩ =
      .prod [
        ⟨(cs[t.1]'(by have := t.2; omega)).2.1 * augStride K_U K_W + 3 * (K_U * K_W),
          augOrigIdx_lt_block (cs[t.1]'(by have := t.2; omega)).2 (3 * t.1 + 2)⟩,
        ⟨u.1 * augStride K_U K_W + 3 * t.1, by dsimp; omega⟩,
        ⟨u.1 * augStride K_U K_W + (3 * t.1 + 1), by dsimp; omega⟩] := by
  rw [augNodeAt_helper_eq C K_U K_W u ⟨3 * t.1 + 2, by dsimp [augStride]; omega⟩
    (by dsimp; omega) hr cs hn hdeg hidx]
  unfold augSumHelperNode
  have hmod0 : (3 * t.1 + 2) % 3 ≠ 0 := by omega
  have hmod1 : (3 * t.1 + 2) % 3 ≠ 1 := by omega
  have hdiv : (3 * t.1 + 2) / 3 = t.1 := by omega
  simp only [hmod0, hmod1, ↓reduceDIte, hdiv]

private theorem aug_rem_gate_lt {K_U K_W : ℕ} (t : Fin (K_U * K_W)) :
    3 * t.1 + 2 < augStride K_U K_W := by
  have := t.2; dsimp [augStride]; omega

private theorem aug_idx_eq_block {M K_U K_W : ℕ} (idx : Fin (M * augStride K_U K_W)) :
    ∃ (u : Fin M) (rem : Fin (augStride K_U K_W))
      (h : u.1 * augStride K_U K_W + rem.1 < M * augStride K_U K_W),
      idx = ⟨u.1 * augStride K_U K_W + rem.1, h⟩ := by
  let B := augStride K_U K_W
  have hB : 0 < B := Nat.succ_pos _
  have hu : idx.1 / B < M := Nat.div_lt_of_lt_mul (mul_comm M B ▸ idx.2)
  have hrem : idx.1 % B < B := Nat.mod_lt _ hB
  have hdm : idx.1 / B * B + idx.1 % B = idx.1 := by
    simpa [mul_comm] using Nat.div_add_mod idx.1 B
  exact ⟨⟨idx.1 / B, hu⟩, ⟨idx.1 % B, hrem⟩, hdm.symm ▸ idx.2, Fin.ext hdm.symm⟩

/-- Classification of every `.prod` node in `augmentedCircuitImpl`. -/
private theorem aug_classify_prod [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (idx : Fin (C.numNodes * augStride K_U K_W)) (cs' : List (Fin idx.1))
    (hn' : (augmentedCircuitImpl C K_U K_W).nodes idx = .prod cs') :
    (∃ (u : Fin C.numNodes) (cs : List (Fin u.1)) (heq : idx = augOrigIdxImpl C K_U K_W u),
      C.IsReachable u ∧ C.nodes u = .prod cs ∧
      heq ▸ cs' = cs.map (fun c => ⟨c.1 * augStride K_U K_W + 3 * (K_U * K_W),
        augOrigIdx_lt_block c (3 * (K_U * K_W))⟩)) ∨
    (∃ (u : Fin C.numNodes) (cs : List (R × Fin u.1))
      (_hru : C.IsReachable u) (_hn : C.nodes u = .sum cs)
      (hdeg' : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) (t : Fin (K_U * K_W))
      (hidx2 : u.1 * augStride K_U K_W + (3 * t.1 + 2) < C.numNodes * augStride K_U K_W)
      (heq : idx = ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), hidx2⟩),
      heq ▸ cs' = [
        ⟨(cs[t.1]'(by have := t.2; omega)).2.1 * augStride K_U K_W + 3 * (K_U * K_W),
          augOrigIdx_lt_block (cs[t.1]'(by have := t.2; omega)).2 (3 * t.1 + 2)⟩,
        ⟨u.1 * augStride K_U K_W + 3 * t.1, by dsimp; omega⟩,
        ⟨u.1 * augStride K_U K_W + (3 * t.1 + 1), by dsimp; omega⟩]) := by
  obtain ⟨u, rem, hidx, rfl⟩ := aug_idx_eq_block idx
  by_cases hlast : rem.1 = 3 * (K_U * K_W)
  · have hrem_eq : rem = ⟨3 * (K_U * K_W), by simp [augStride]⟩ := Fin.ext hlast
    subst hrem_eq
    have hnd := augmentedCircuit_nodes_eq C K_U K_W u ⟨3 * (K_U * K_W), by simp [augStride]⟩ hidx
    rw [hnd] at hn'; unfold augNodeAt at hn'
    by_cases hru : C.IsReachable u
    · simp only [↓reduceDIte, hru] at hn'
      cases hn : C.nodes u with
      | input _ _ => rw [hn] at hn'; cases hn'
      | prod cs =>
        rw [hn] at hn'; cases hn'
        exact Or.inl ⟨u, cs, rfl, hru, hn, rfl⟩
      | sum cs =>
        rw [hn] at hn'; dsimp only at hn'; split_ifs at hn'
    · simp only [↓reduceDIte, hru] at hn'; cases hn'
  · have hrem_lt : rem.1 < 3 * (K_U * K_W) := by
      have := rem.2; simp only [augStride] at this; omega
    have hnd := augmentedCircuit_nodes_eq C K_U K_W u rem hidx
    have hn_orig := hn'
    rw [hnd] at hn'; unfold augNodeAt at hn'
    simp only [hlast, ↓reduceDIte] at hn'
    by_cases hru : C.IsReachable u
    · simp only [hru, ↓reduceDIte] at hn'
      by_cases hsum : ∃ cs, C.nodes u = .sum cs ∧ cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W
      · simp only [hsum, ↓reduceDIte] at hn'
        unfold augSumHelperNode at hn'
        by_cases h0 : rem.1 % 3 = 0
        · simp only [h0, ↓reduceDIte] at hn'; cases hn'
        · by_cases h1 : rem.1 % 3 = 1
          · simp only [h1, ↓reduceDIte] at hn'; cases hn'
          · obtain ⟨t, hrem_eq⟩ : ∃ t : Fin (K_U * K_W),
                rem = ⟨3 * t.1 + 2, aug_rem_gate_lt t⟩ :=
              ⟨⟨rem.1 / 3, by omega⟩, Fin.ext (by dsimp; omega)⟩
            subst hrem_eq
            have hcs := Classical.choose_spec hsum
            have hgate := augNodeAt_prodGate C K_U K_W u hru (Classical.choose hsum) hcs.1 hcs.2 t
              hidx
            rw [hgate] at hn_orig
            cases hn_orig
            exact Or.inr ⟨u, Classical.choose hsum, hru, hcs.1, hcs.2, t, hidx, rfl, rfl⟩
      · simp only [hsum, ↓reduceDIte] at hn'; cases hn'
    · simp only [hru, ↓reduceDIte] at hn'; cases hn'

/-- Classification of every `.sum` node in `augmentedCircuitImpl`. -/
private theorem aug_classify_sum [CommSemiring R] (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (idx : Fin (C.numNodes * augStride K_U K_W)) (cs' : List (R × Fin idx.1))
    (hn' : (augmentedCircuitImpl C K_U K_W).nodes idx = .sum cs') :
    ∃ (u : Fin C.numNodes) (cs : List (R × Fin u.1))
      (_hru : C.IsReachable u) (_hn : C.nodes u = .sum cs)
      (hdeg' : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W)
      (heq : idx = augOrigIdxImpl C K_U K_W u),
      heq ▸ cs' = (List.finRange (K_U * K_W)).map (fun t =>
        ((cs[t.1]'(by have := t.2; omega)).1,
          ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), by
            dsimp only [augOrigIdxImpl]; have := t.2; omega⟩)) := by
  obtain ⟨u, rem, hidx, rfl⟩ := aug_idx_eq_block idx
  by_cases hlast : rem.1 = 3 * (K_U * K_W)
  · have hrem_eq : rem = ⟨3 * (K_U * K_W), by simp [augStride]⟩ := Fin.ext hlast
    subst hrem_eq
    rw [augmentedCircuit_nodes_eq C K_U K_W u ⟨3 * (K_U * K_W), by simp [augStride]⟩ hidx] at hn'
    unfold augNodeAt at hn'
    by_cases hru : C.IsReachable u
    · simp only [↓reduceDIte, hru] at hn'
      cases hn : C.nodes u with
      | input _ _ => rw [hn] at hn'; cases hn'
      | prod _ => rw [hn] at hn'; cases hn'
      | sum cs =>
        rw [hn] at hn'
        by_cases hdeg' : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W
        · simp only [hdeg', and_self, ↓reduceDIte] at hn'; cases hn'
          exact ⟨u, cs, hru, hn, hdeg', rfl, rfl⟩
        · simp only [hdeg', ↓reduceDIte] at hn'; cases hn'
    · simp only [↓reduceDIte, hru] at hn'; cases hn'
  · rw [augmentedCircuit_nodes_eq C K_U K_W u rem hidx] at hn'
    unfold augNodeAt at hn'
    simp only [hlast, ↓reduceDIte] at hn'
    split_ifs at hn'
    · unfold augSumHelperNode at hn'; dsimp only at hn'; split_ifs at hn'

end AugmentedDefs

section AugmentedEvalAndScope

variable {R : Type*} [CommSemiring R] {V : Type*} [DecidableEq V] {Dom : V → Type u}

/-- Evaluation of `augmentedCircuit` at a reachable input node `u`. -/
theorem augmentedCircuit_evalNode_input (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (x : ∀ v : V, Dom v) (uA : SumScope C → Fin K_U) (wA : SumScope C → Fin K_W)
    (u : Fin C.numNodes) (hr : C.IsReachable u) (sc : Finset V) (fn : (∀ v : sc, Dom v.1) → R)
    (hn : C.nodes u = .input sc fn) :
    (augmentedCircuit C K_U K_W).evalNode (augAssign C x uA wA) (augOrigIdx C K_U K_W u) =
      fn (fun v => x v.1) := by
  change (augmentedCircuitImpl C K_U K_W).evalNode (augAssign C x uA wA)
    (augOrigIdxImpl C K_U K_W u) = _
  rw [(augmentedCircuitImpl C K_U K_W).evalNode_input _ _ _ _
    (augNodeAt_orig_input C K_U K_W u hr sc fn hn)]
  rfl

/-- Evaluation of `augmentedCircuit` at a reachable product node `u`. -/
theorem augmentedCircuit_evalNode_prod (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (x : ∀ v : V, Dom v) (uA : SumScope C → Fin K_U) (wA : SumScope C → Fin K_W)
    (u : Fin C.numNodes) (hr : C.IsReachable u) (cs : List (Fin u.1))
    (hn : C.nodes u = .prod cs) :
    (augmentedCircuit C K_U K_W).evalNode (augAssign C x uA wA) (augOrigIdx C K_U K_W u) =
      (cs.map (fun c =>
        (augmentedCircuit C K_U K_W).evalNode (augAssign C x uA wA)
          (augOrigIdx C K_U K_W ⟨c.1, lt_trans c.2 u.2⟩))).prod := by
  change (augmentedCircuitImpl C K_U K_W).evalNode (augAssign C x uA wA)
    (augOrigIdxImpl C K_U K_W u) = _
  rw [(augmentedCircuitImpl C K_U K_W).evalNode_prod _ _ _
    (augNodeAt_orig_prod C K_U K_W u hr cs hn), List.map_map]
  rfl

/-- Evaluation of `augmentedCircuit` at a reachable sum node `u`: the latent indicators collapse
the sum to the single branch indexed by `(uA S).1 * K_W + (wA S).1`. -/
theorem augmentedCircuit_evalNode_sum (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (x : ∀ v : V, Dom v) (uA : SumScope C → Fin K_U) (wA : SumScope C → Fin K_W)
    (u : Fin C.numNodes) (hr : C.IsReachable u) (cs : List (R × Fin u.1))
    (hn : C.nodes u = .sum cs) (hlen : cs.length = K_U * K_W) :
    let S : SumScope C := ⟨C.scopeNode u, mem_sumScopeFinset_iff.mpr ⟨u, hr, ⟨cs, hn⟩, rfl⟩⟩
    let t0 : Fin (K_U * K_W) := ⟨(uA S).1 * K_W + (wA S).1, by
      have h1 : ((uA S).1 + 1) * K_W ≤ K_U * K_W := Nat.mul_le_mul_right K_W (uA S).2
      linarith [(wA S).2]⟩
    (augmentedCircuit C K_U K_W).evalNode (augAssign C x uA wA) (augOrigIdx C K_U K_W u) =
      (cs[t0.1]'(by have := t0.2; omega)).1 *
        (augmentedCircuit C K_U K_W).evalNode (augAssign C x uA wA)
          (augOrigIdx C K_U K_W ⟨(cs[t0.1]'(by have := t0.2; omega)).2.1,
            lt_trans (cs[t0.1]'(by have := t0.2; omega)).2.2 u.2⟩) := by
  intro S t0
  change (augmentedCircuitImpl C K_U K_W).evalNode (augAssign C x uA wA)
    (augOrigIdxImpl C K_U K_W u) = _
  have hdeg : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W := ⟨hlen, hKU, hKW⟩
  rw [(augmentedCircuitImpl C K_U K_W).evalNode_sum _ _ _
    (augNodeAt_orig_sum C K_U K_W u hr cs hn hdeg), List.map_map]
  have hsum_eq :
      ((List.finRange (K_U * K_W)).map (fun t =>
        (cs[t.1]'(by have := t.2; omega)).1 *
          (augmentedCircuitImpl C K_U K_W).evalNode (augAssign C x uA wA)
            ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2),
              lt_trans (by dsimp only [augOrigIdxImpl]; have := t.2; omega)
                (augOrigIdxImpl C K_U K_W u).2⟩)).sum =
      ∑ t : Fin (K_U * K_W),
        if t = t0 then
          (cs[t.1]'(by have := t.2; omega)).1 *
            (augmentedCircuitImpl C K_U K_W).evalNode (augAssign C x uA wA)
              (augOrigIdxImpl C K_U K_W ⟨(cs[t.1]'(by have := t.2; omega)).2.1,
                lt_trans (cs[t.1]'(by have := t.2; omega)).2.2 u.2⟩)
        else 0 := by
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl
    intro t _
    have hidx2 : u.1 * augStride K_U K_W + (3 * t.1 + 2) < C.numNodes * augStride K_U K_W :=
      lt_trans (by dsimp only [augOrigIdxImpl]; have := t.2; omega)
        (augOrigIdxImpl C K_U K_W u).2
    have hidx0 : u.1 * augStride K_U K_W + 3 * t.1 < C.numNodes * augStride K_U K_W := by omega
    have hidx1 : u.1 * augStride K_U K_W + (3 * t.1 + 1) < C.numNodes * augStride K_U K_W := by
      omega
    rw [(augmentedCircuitImpl C K_U K_W).evalNode_prod _ _ _
      (augNodeAt_prodGate C K_U K_W u hr cs hn hdeg t hidx2)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [(augmentedCircuitImpl C K_U K_W).evalNode_input _ _ _ _
      (augNodeAt_indU C K_U K_W u hr cs hn hdeg t hidx0),
      (augmentedCircuitImpl C K_U K_W).evalNode_input _ _ _ _
      (augNodeAt_indW C K_U K_W u hr cs hn hdeg t hidx1)]
    have hcond : (uA S = ⟨t.1 / K_W, Nat.div_lt_of_lt_mul (mul_comm K_U K_W ▸ t.2)⟩ ∧
        wA S = ⟨t.1 % K_W, Nat.mod_lt t.1 hKW⟩) ↔ t = t0 := by
      constructor
      · rintro ⟨h1, h2⟩
        apply Fin.ext
        have h1' : (uA S).1 = t.1 / K_W := congrArg Fin.val h1
        have h2' : (wA S).1 = t.1 % K_W := congrArg Fin.val h2
        dsimp only [t0]; rw [h1', h2']
        have := Nat.div_add_mod t.1 K_W; linarith
      · rintro rfl
        refine ⟨Fin.ext ?_, Fin.ext ?_⟩
        · dsimp only [t0]
          rw [mul_comm, Nat.mul_add_div hKW, Nat.div_eq_of_lt (wA S).2, add_zero]
        · dsimp only [t0]
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (wA S).2]
    change (cs[t.1]'(by have := t.2; omega)).1 *
      ((augmentedCircuitImpl C K_U K_W).evalNode (augAssign C x uA wA)
        (augOrigIdxImpl C K_U K_W ⟨(cs[t.1]'(by have := t.2; omega)).2.1,
          lt_trans (cs[t.1]'(by have := t.2; omega)).2.2 u.2⟩) *
      ((if uA S = ⟨t.1 / K_W, Nat.div_lt_of_lt_mul (mul_comm K_U K_W ▸ t.2)⟩
        then (1 : R) else 0) *
      (if wA S = ⟨t.1 % K_W, Nat.mod_lt t.1 hKW⟩ then (1 : R) else 0))) = _
    by_cases ht0 : t = t0
    · obtain ⟨h1, h2⟩ := hcond.mpr ht0
      simp only [ht0, h1, h2, ↓reduceIte, mul_one]
    · have hnot : ¬ (uA S = ⟨t.1 / K_W, Nat.div_lt_of_lt_mul (mul_comm K_U K_W ▸ t.2)⟩ ∧
          wA S = ⟨t.1 % K_W, Nat.mod_lt t.1 hKW⟩) := fun h => ht0 (hcond.mp h)
      simp only [ht0, ↓reduceIte]
      by_cases h1 : uA S = ⟨t.1 / K_W, Nat.div_lt_of_lt_mul (mul_comm K_U K_W ▸ t.2)⟩
      · have h2 : wA S ≠ ⟨t.1 % K_W, Nat.mod_lt t.1 hKW⟩ := fun h => hnot ⟨h1, h⟩
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
  change ((List.finRange (K_U * K_W)).map (fun t =>
        (cs[t.1]'(by have := t.2; omega)).1 *
          (augmentedCircuitImpl C K_U K_W).evalNode (augAssign C x uA wA)
            ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2),
              lt_trans (by dsimp only [augOrigIdxImpl]; have := t.2; omega)
                (augOrigIdxImpl C K_U K_W u).2⟩)).sum = _
  rw [hsum_eq, Finset.sum_ite_eq' Finset.univ t0]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

/-- Scope of a sum-child product gate equals the union of its child's scope with `{U_S, W_S}`. -/
private theorem augGate_scopeNode (C : ProbabilisticCircuit R Dom)
    (K_U K_W : ℕ) (u : Fin C.numNodes) (hru : C.IsReachable u)
    (cs : List (R × Fin u.1)) (hn : C.nodes u = .sum cs)
    (hdeg' : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) (t : Fin (K_U * K_W))
    (hidx2 : u.1 * augStride K_U K_W + (3 * t.1 + 2) < C.numNodes * augStride K_U K_W) :
    (augmentedCircuitImpl C K_U K_W).scopeNode
      ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), hidx2⟩ =
    (augmentedCircuitImpl C K_U K_W).scopeNode
      (augOrigIdxImpl C K_U K_W ⟨(cs[t.1]'(by have := t.2; omega)).2.1,
        lt_trans (cs[t.1]'(by have := t.2; omega)).2.2 u.2⟩) ∪
    {Sum.inr (Sum.inl ⟨C.scopeNode u, mem_sumScopeFinset_iff.mpr ⟨u, hru, ⟨cs, hn⟩, rfl⟩⟩),
     Sum.inr (Sum.inr ⟨C.scopeNode u, mem_sumScopeFinset_iff.mpr ⟨u, hru, ⟨cs, hn⟩, rfl⟩⟩)} := by
  have hidx0 : u.1 * augStride K_U K_W + 3 * t.1 < C.numNodes * augStride K_U K_W := by omega
  have hidx1 : u.1 * augStride K_U K_W + (3 * t.1 + 1) < C.numNodes * augStride K_U K_W := by omega
  rw [(augmentedCircuitImpl C K_U K_W).scopeNode_prod _ _
    (augNodeAt_prodGate C K_U K_W u hru cs hn hdeg' t hidx2)]
  simp only [List.toFinset_cons, List.toFinset_nil, Finset.biUnion_insert,
    Finset.biUnion_empty, Finset.union_empty]
  rw [(augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
    (augNodeAt_indU C K_U K_W u hru cs hn hdeg' t hidx0),
    (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
    (augNodeAt_indW C K_U K_W u hru cs hn hdeg' t hidx1)]
  ext a
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

private theorem augmentedCircuitImpl_scopeNode_mem (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hdec : C.IsDecomposable)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) :
    ∀ u : Fin C.numNodes, C.IsReachable u →
      (∀ v : V,
        Sum.inl v ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) ↔
          v ∈ C.scopeNode u) ∧
      (∀ z : SumScope C ⊕ SumScope C,
        Sum.inr z ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) →
          (Sum.elim id id z).1 ⊆ C.scopeNode u ∧
            ((∀ cs, C.nodes u ≠ .sum cs) → (Sum.elim id id z).1 ⊂ C.scopeNode u)) := by
  suffices hmain : ∀ k : ℕ, ∀ u : Fin C.numNodes, u.1 = k → C.IsReachable u →
      (∀ v : V,
        Sum.inl v ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) ↔
          v ∈ C.scopeNode u) ∧
      (∀ z : SumScope C ⊕ SumScope C,
        Sum.inr z ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) →
          (Sum.elim id id z).1 ⊆ C.scopeNode u ∧
            ((∀ cs, C.nodes u ≠ .sum cs) → (Sum.elim id id z).1 ⊂ C.scopeNode u)) from
    fun u hru => hmain u.1 u rfl hru
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hru
    subst hu
    cases hn : C.nodes u with
    | input sc fn =>
      have hsc_aug := (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
        (augNodeAt_orig_input C K_U K_W u hru sc fn hn)
      rw [hsc_aug, C.scopeNode_input u sc fn hn]
      exact ⟨fun v => by simp, fun z hz => by simp at hz⟩
    | prod cs =>
      have hsc_aug := (augmentedCircuitImpl C K_U K_W).scopeNode_prod _ _
        (augNodeAt_orig_prod C K_U K_W u hru cs hn)
      have hchild_reach : ∀ c ∈ cs, C.IsReachable ⟨c.1, lt_trans c.2 u.2⟩ := fun c hc =>
        C.isReachable_tail hru ((C.isChild_prod_iff hn).mpr ⟨c, hc, rfl⟩)
      have hchild_ssub : ∀ c ∈ cs, C.scopeNode ⟨c.1, lt_trans c.2 u.2⟩ ⊂ C.scopeNode u := by
        intro c hc
        have hsub : C.scopeNode ⟨c.1, lt_trans c.2 u.2⟩ ⊆ C.scopeNode u :=
          C.scopeNode_subset_of_isChild ((C.isChild_prod_iff hn).mpr ⟨c, hc, rfl⟩)
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩
        have hlen : 2 ≤ cs.length :=
          (ProbabilisticCircuit.hasProperInternalNodes_iff.mp hproper).2 u cs hn
        have hpw := hdec.apply hn
        obtain ⟨c', hc', hdisj⟩ : ∃ c' ∈ cs,
            Disjoint (C.scopeNode ⟨c.1, lt_trans c.2 u.2⟩)
              (C.scopeNode ⟨c'.1, lt_trans c'.2 u.2⟩) := by
          cases cs with
          | nil => simp at hlen
          | cons a tail =>
            cases tail with
            | nil => simp at hlen
            | cons b rest =>
              rw [List.pairwise_cons] at hpw
              rcases List.mem_cons.mp hc with rfl | hc_tail
              · exact ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, hpw.1 b List.mem_cons_self⟩
              · exact ⟨a, List.mem_cons_self, (hpw.1 c hc_tail).symm⟩
        have hsub' : C.scopeNode ⟨c'.1, lt_trans c'.2 u.2⟩ ⊆ C.scopeNode u :=
          C.scopeNode_subset_of_isChild ((C.isChild_prod_iff hn).mpr ⟨c', hc', rfl⟩)
        rw [← heq] at hsub'
        obtain ⟨v, hv⟩ := reachable_scopeNode_nonempty C hproper hne_in _ (hchild_reach c' hc')
        exact Finset.disjoint_left.mp hdisj (hsub' hv) hv
      refine ⟨fun v => ?_, fun z hz => ?_⟩
      · rw [hsc_aug, C.scopeNode_prod u cs hn]
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨_, ⟨c, hc, rfl⟩, hv⟩
          exact ⟨c, hc, (ih c.1 c.2 ⟨c.1, lt_trans c.2 u.2⟩ rfl (hchild_reach c hc)).1 v |>.mp hv⟩
        · rintro ⟨c, hc, hv⟩
          exact ⟨⟨c.1 * augStride K_U K_W + 3 * (K_U * K_W),
            augOrigIdx_lt_block c (3 * (K_U * K_W))⟩, ⟨c, hc, rfl⟩,
            (ih c.1 c.2 ⟨c.1, lt_trans c.2 u.2⟩ rfl (hchild_reach c hc)).1 v |>.mpr hv⟩
      · rw [hsc_aug] at hz
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hz
        rcases hz with ⟨_, ⟨c, hc, rfl⟩, hzc⟩
        have h1 := ((ih c.1 c.2 ⟨c.1, lt_trans c.2 u.2⟩ rfl (hchild_reach c hc)).2 z hzc).1
        have hss := lt_of_le_of_lt h1 (hchild_ssub c hc)
        exact ⟨le_of_lt hss, fun _ => hss⟩
    | sum cs =>
      have hlen : cs.length = K_U * K_W := hdeg.apply hru hn
      have hdeg' : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W := ⟨hlen, hKU, hKW⟩
      have hsc_aug := (augmentedCircuitImpl C K_U K_W).scopeNode_sum _ _
        (augNodeAt_orig_sum C K_U K_W u hru cs hn hdeg')
      refine ⟨fun v => ?_, fun z hz => ?_⟩
      · rw [hsc_aug, C.scopeNode_sum u cs hn]
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨_, ⟨_, ⟨t, _, rfl⟩, rfl⟩, hv⟩
          rw [augGate_scopeNode C K_U K_W u hru cs hn hdeg' t _] at hv
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            reduceCtorEq, or_false] at hv
          have hcmem : cs[t.1]'(by have := t.2; omega) ∈ cs := List.getElem_mem _
          have hcr : C.IsReachable ⟨(cs[t.1]'(by have := t.2; omega)).2.1,
              lt_trans (cs[t.1]'(by have := t.2; omega)).2.2 u.2⟩ :=
            C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨_, hcmem, rfl⟩)
          exact ⟨(cs[t.1]'(by have := t.2; omega)).2, ⟨cs[t.1]'(by have := t.2; omega), hcmem, rfl⟩,
            (ih _ (cs[t.1]'(by have := t.2; omega)).2.2 _ rfl hcr).1 v |>.mp hv⟩
        · rintro ⟨_, ⟨p, hp, rfl⟩, hv⟩
          obtain ⟨t_idx, ht_lt, hget⟩ := List.getElem_of_mem hp
          let t : Fin (K_U * K_W) := ⟨t_idx, hlen ▸ ht_lt⟩
          refine ⟨⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), by have := t.2; omega⟩,
            ⟨_, ⟨t, List.mem_finRange t, rfl⟩, rfl⟩, ?_⟩
          rw [augGate_scopeNode C K_U K_W u hru cs hn hdeg' t _]
          apply Finset.mem_union_left
          have hcr : C.IsReachable ⟨p.2.1, lt_trans p.2.2 u.2⟩ :=
            C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨p, hp, rfl⟩)
          have hget' : cs[t.1]'(by have := t.2; omega) = p := hget
          simpa [hget'] using (ih _ p.2.2 _ rfl hcr).1 v |>.mpr hv
      · refine ⟨?_, fun hns => (hns cs rfl).elim⟩
        rw [hsc_aug] at hz
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hz
        rcases hz with ⟨_, ⟨_, ⟨t, _, rfl⟩, rfl⟩, hzt⟩
        rw [augGate_scopeNode C K_U K_W u hru cs hn hdeg' t _] at hzt
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq] at hzt
        rcases hzt with hzc | rfl | rfl
        · have hcmem : cs[t.1]'(by have := t.2; omega) ∈ cs := List.getElem_mem _
          have hcr : C.IsReachable ⟨(cs[t.1]'(by have := t.2; omega)).2.1,
              lt_trans (cs[t.1]'(by have := t.2; omega)).2.2 u.2⟩ :=
            C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨_, hcmem, rfl⟩)
          exact Finset.Subset.trans ((ih _ (cs[t.1]'(by have := t.2; omega)).2.2 _ rfl hcr).2 z
              hzc).1
            (C.scopeNode_subset_of_isChild ((C.isChild_sum_iff hn).mpr ⟨_, hcmem, rfl⟩))
        · exact Finset.Subset.refl _
        · exact Finset.Subset.refl _

/-- Scope characterization of `augmentedCircuit` at any reachable node `u`:
every visible variable belongs to `C.scopeNode u`, and every latent variable `U_T` or `W_T`
satisfies `T.1 ⊆ C.scopeNode u` (strictly `T.1 ⊂ C.scopeNode u` when `u` is not a sum node). -/
theorem augmentedCircuit_scopeNode_mem (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hdec : C.IsDecomposable)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) :
    ∀ u : Fin C.numNodes, C.IsReachable u →
      (∀ v : V, Sum.inl v ∈ (augmentedCircuit C K_U K_W).scopeNode (augOrigIdx C K_U K_W u) ↔
        v ∈ C.scopeNode u) ∧
      (∀ z : SumScope C ⊕ SumScope C,
        Sum.inr z ∈ (augmentedCircuit C K_U K_W).scopeNode (augOrigIdx C K_U K_W u) →
          (Sum.elim id id z).1 ⊆ C.scopeNode u ∧
            ((∀ cs, C.nodes u ≠ .sum cs) → (Sum.elim id id z).1 ⊂ C.scopeNode u)) :=
  augmentedCircuitImpl_scopeNode_mem C K_U K_W hKU hKW hdec hproper hne_in hdeg

/-- Node evaluation in `augmentedCircuit` at a reachable node `u` depends only on `x` on
`C.scopeNode u` and on `(uA T, wA T)` for `T.1 ⊆ C.scopeNode u` (and strictly `T.1 ⊂ C.scopeNode u`
when `u` is not a sum node). -/
theorem augmentedCircuit_evalNode_congr (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hdec : C.IsDecomposable)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    (u : Fin C.numNodes) (hru : C.IsReachable u)
    {x₁ x₂ : ∀ v : V, Dom v} {uA₁ uA₂ : SumScope C → Fin K_U} {wA₁ wA₂ : SumScope C → Fin K_W}
    (hx : ∀ v ∈ C.scopeNode u, x₁ v = x₂ v)
    (huA : ∀ T : SumScope C, T.1 ⊆ C.scopeNode u →
      ((∀ cs, C.nodes u ≠ .sum cs) → T.1 ⊂ C.scopeNode u) → uA₁ T = uA₂ T)
    (hwA : ∀ T : SumScope C, T.1 ⊆ C.scopeNode u →
      ((∀ cs, C.nodes u ≠ .sum cs) → T.1 ⊂ C.scopeNode u) → wA₁ T = wA₂ T) :
    (augmentedCircuit C K_U K_W).evalNode (augAssign C x₁ uA₁ wA₁) (augOrigIdx C K_U K_W u) =
      (augmentedCircuit C K_U K_W).evalNode (augAssign C x₂ uA₂ wA₂) (augOrigIdx C K_U K_W u) := by
  have hsc := augmentedCircuit_scopeNode_mem C K_U K_W hKU hKW hdec hproper hne_in hdeg u hru
  apply (augmentedCircuit C K_U K_W).evalNode_congr (augOrigIdx C K_U K_W u)
  intro a ha
  rcases a with v | T | T
  · exact hx v ((hsc.1 v).mp ha)
  · exact congrArg ULift.up (huA T (hsc.2 (.inl T) ha).1 (hsc.2 (.inl T) ha).2)
  · exact congrArg ULift.up (hwA T (hsc.2 (.inr T) ha).1 (hsc.2 (.inr T) ha).2)

/-- `augmentedCircuit` retains decomposability (`main.tex:342`). -/
theorem augmentedCircuit_isDecomposable (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes)
    (hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty)
    (hdeg : C.HasUniformSumDegree (K_U * K_W)) :
    (augmentedCircuit C K_U K_W).IsDecomposable := by
  change (augmentedCircuitImpl C K_U K_W).IsDecomposable
  rw [ProbabilisticCircuit.isDecomposable_iff]
  intro idx cs' hn'
  rcases aug_classify_prod C K_U K_W idx cs' hn' with
    ⟨u, cs, rfl, hru, hn, rfl⟩ | ⟨u, cs, hru, hn, hdeg', t, hidx2, rfl, rfl⟩
  · rw [List.pairwise_map]
    refine (hdec.apply hn).imp_of_mem ?_
    intro c₁ c₂ hc₁ hc₂ hdisj
    have hr₁ : C.IsReachable ⟨c₁.1, lt_trans c₁.2 u.2⟩ :=
      C.isReachable_tail hru ((C.isChild_prod_iff hn).mpr ⟨c₁, hc₁, rfl⟩)
    have hr₂ : C.IsReachable ⟨c₂.1, lt_trans c₂.2 u.2⟩ :=
      C.isReachable_tail hru ((C.isChild_prod_iff hn).mpr ⟨c₂, hc₂, rfl⟩)
    have hsc₁ := augmentedCircuitImpl_scopeNode_mem C K_U K_W hKU hKW hdec hproper hne_in hdeg
      _ hr₁
    have hsc₂ := augmentedCircuitImpl_scopeNode_mem C K_U K_W hKU hKW hdec hproper hne_in hdeg
      _ hr₂
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    rcases a with v | z
    · exact Finset.disjoint_left.mp hdisj ((hsc₁.1 v).mp ha₁) ((hsc₂.1 v).mp ha₂)
    · obtain ⟨v, hv⟩ := sumScope_nonempty C hproper hne_in (Sum.elim id id z)
      exact Finset.disjoint_left.mp hdisj ((hsc₁.2 z ha₁).1 hv) ((hsc₂.2 z ha₂).1 hv)
  · have hidx0 : u.1 * augStride K_U K_W + 3 * t.1 < C.numNodes * augStride K_U K_W := by omega
    have hidx1 : u.1 * augStride K_U K_W + (3 * t.1 + 1) < C.numNodes * augStride K_U K_W := by
      omega
    have hsc0 := (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
      (augNodeAt_indU C K_U K_W u hru cs hn hdeg' t hidx0)
    have hsc1 := (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
      (augNodeAt_indW C K_U K_W u hru cs hn hdeg' t hidx1)
    let c : Fin C.numNodes := ⟨(cs[t.1]'(by have := t.2; omega)).2.1,
      lt_trans (cs[t.1]'(by have := t.2; omega)).2.2 u.2⟩
    have hcmem : cs[t.1]'(by have := t.2; omega) ∈ cs := List.getElem_mem _
    have hrc : C.IsReachable c :=
      C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨_, hcmem, rfl⟩)
    have hnot_sum : ∀ cs'', C.nodes c ≠ .sum cs'' :=
      (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u cs hn _ hcmem
    have hc_scope : C.scopeNode c = C.scopeNode u := hsm.apply hn hcmem
    have hsc_c := augmentedCircuitImpl_scopeNode_mem C K_U K_W hKU hKW hdec hproper
      hne_in hdeg c hrc
    have hdisj_lat : ∀ (z : SumScope C ⊕ SumScope C),
        (Sum.elim id id z).1 = C.scopeNode u →
        Disjoint ((augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W c))
          {Sum.inr z} := by
      intro z hz
      rw [Finset.disjoint_singleton_right]
      intro hmem
      have hss := (hsc_c.2 z hmem).2 hnot_sum
      rw [hc_scope, ← hz] at hss
      exact lt_irrefl _ hss
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [hsc0] using hdisj_lat (.inl ⟨C.scopeNode u,
        mem_sumScopeFinset_iff.mpr ⟨u, hru, ⟨cs, hn⟩, rfl⟩⟩) rfl
    · simpa [hsc1] using hdisj_lat (.inr ⟨C.scopeNode u,
        mem_sumScopeFinset_iff.mpr ⟨u, hru, ⟨cs, hn⟩, rfl⟩⟩) rfl
    · rw [hsc0, hsc1]; simp

private theorem augmentedCircuitImpl_scopeNode_eq (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    (hcons : C.HasSumConsistentProdChildren) :
    ∀ u : Fin C.numNodes, C.IsReachable u →
      (∀ v : V,
        Sum.inl v ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) ↔
          v ∈ C.scopeNode u) ∧
      (∀ z : SumScope C ⊕ SumScope C,
        Sum.inr z ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) ↔
          ((∃ cs, C.nodes u = .sum cs) ∧ (Sum.elim id id z).1 ⊆ C.scopeNode u) ∨
          ((∀ cs, C.nodes u ≠ .sum cs) ∧ (Sum.elim id id z).1 ⊂ C.scopeNode u)) := by
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  suffices hmain : ∀ k : ℕ, ∀ u : Fin C.numNodes, u.1 = k → C.IsReachable u →
      (∀ v : V,
        Sum.inl v ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) ↔
          v ∈ C.scopeNode u) ∧
      (∀ z : SumScope C ⊕ SumScope C,
        Sum.inr z ∈ (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) ↔
          ((∃ cs, C.nodes u = .sum cs) ∧ (Sum.elim id id z).1 ⊆ C.scopeNode u) ∨
          ((∀ cs, C.nodes u ≠ .sum cs) ∧ (Sum.elim id id z).1 ⊂ C.scopeNode u)) from
    fun u hru => hmain u.1 u rfl hru
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hru
    subst hu
    have hmem := augmentedCircuitImpl_scopeNode_mem C K_U K_W hKU hKW hstruct.decomposable
      hproper hne_in hdeg u hru
    refine ⟨hmem.1, fun z => ⟨?_, ?_⟩⟩
    · intro hz
      by_cases hsum : ∃ cs, C.nodes u = .sum cs
      · exact Or.inl ⟨hsum, (hmem.2 z hz).1⟩
      · have hns : ∀ cs, C.nodes u ≠ .sum cs := fun cs h => hsum ⟨cs, h⟩
        exact Or.inr ⟨hns, (hmem.2 z hz).2 hns⟩
    · intro hz
      let T := Sum.elim id id z
      cases hn : C.nodes u with
      | input sc fn =>
        rcases hz with ⟨⟨cs, hcs⟩, _⟩ | ⟨_, hss⟩
        · rw [hn] at hcs; cases hcs
        · rw [C.scopeNode_input u sc fn hn] at hss
          have hlt := Finset.card_lt_card hss
          rw [huniv.apply hn] at hlt
          have hpos : 0 < (Sum.elim id id z).1.card :=
            Finset.card_pos.mpr (sumScope_nonempty C hproper hne_in T)
          omega
      | prod cs =>
        rcases hz with ⟨⟨cs', hcs⟩, _⟩ | ⟨_, hss⟩
        · rw [hn] at hcs; cases hcs
        · rcases mem_sumScopeFinset_iff.mp T.2 with ⟨s, hrs, ⟨cs_s, hns⟩, hTs⟩
          rcases C.strong_laminar hstruct hrs hru hn with hsub | hdisj | ⟨c, hc, hsc⟩
          · rw [hTs] at hsub; exact ((not_le_of_gt hss) hsub).elim
          · rw [hTs] at hdisj
            obtain ⟨v, hv⟩ := sumScope_nonempty C hproper hne_in T
            exact (Finset.disjoint_left.mp hdisj (hss.1 hv) hv).elim
          · rw [hTs] at hsc
            let c' : Fin C.numNodes := ⟨c.1, lt_trans c.2 u.2⟩
            have hrc' : C.IsReachable c' :=
              C.isReachable_tail hru ((C.isChild_prod_iff hn).mpr ⟨c, hc, rfl⟩)
            have hih := ih c.1 c.2 c' rfl hrc'
            have hzin : Sum.inr z ∈
                (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W c') := by
              rw [hih.2 z]
              cases hnc : C.nodes c' with
              | sum cs_c => exact Or.inl ⟨⟨cs_c, rfl⟩, hsc⟩
              | prod cs_c =>
                exact ((ProbabilisticCircuit.isAlternating_iff.mp halt).2
                  u cs hn c hc cs_c hnc).elim
              | input sc_c fn_c =>
                refine Or.inr ⟨(fun cs'' h => by cases h), ?_⟩
                have hne_eq : T.1 ≠ C.scopeNode c' := by
                  rw [C.scopeNode_input c' sc_c fn_c hnc, ← hTs]
                  exact hcons u cs hru hn c hc sc_c fn_c hnc s cs_s hrs hns
                exact Finset.ssubset_iff_subset_ne.mpr ⟨hsc, hne_eq⟩
            rw [(augmentedCircuitImpl C K_U K_W).scopeNode_prod _ _
              (augNodeAt_orig_prod C K_U K_W u hru cs hn)]
            exact Finset.mem_biUnion.mpr ⟨⟨c.1 * augStride K_U K_W + 3 * (K_U * K_W),
              augOrigIdx_lt_block c (3 * (K_U * K_W))⟩,
              List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), hzin⟩
      | sum cs =>
        have hsub : T.1 ⊆ C.scopeNode u := by
          rcases hz with ⟨_, h1⟩ | ⟨hns, _⟩
          · exact h1
          · exact (hns cs hn).elim
        have hlen : cs.length = K_U * K_W := hdeg.apply hru hn
        have hdeg' : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W := ⟨hlen, hKU, hKW⟩
        let t0 : Fin (K_U * K_W) := ⟨0, Nat.mul_pos hKU hKW⟩
        rw [(augmentedCircuitImpl C K_U K_W).scopeNode_sum _ _
          (augNodeAt_orig_sum C K_U K_W u hru cs hn hdeg')]
        refine Finset.mem_biUnion.mpr
          ⟨⟨u.1 * augStride K_U K_W + (3 * t0.1 + 2), by
              dsimp only [augOrigIdxImpl]; have := t0.2; omega⟩,
           List.mem_toFinset.mpr (List.mem_map.mpr
             ⟨_, List.mem_map.mpr ⟨t0, List.mem_finRange t0, rfl⟩, rfl⟩), ?_⟩
        rw [augGate_scopeNode C K_U K_W u hru cs hn hdeg' t0 _]
        by_cases heq : T.1 = C.scopeNode u
        · apply Finset.mem_union_right
          cases z with
          | inl T' =>
            simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, Sum.inl.injEq]
            exact Or.inl (Subtype.ext heq)
          | inr T' =>
            simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inr.injEq, reduceCtorEq,
              false_or]
            exact Subtype.ext heq
        · apply Finset.mem_union_left
          have hss : T.1 ⊂ C.scopeNode u := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
          let c' : Fin C.numNodes := ⟨(cs[t0.1]'(by have := t0.2; omega)).2.1,
            lt_trans (cs[t0.1]'(by have := t0.2; omega)).2.2 u.2⟩
          have hcmem : cs[t0.1]'(by have := t0.2; omega) ∈ cs := List.getElem_mem _
          have hrc' : C.IsReachable c' :=
            C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨_, hcmem, rfl⟩)
          have hnot_sum : ∀ cs'', C.nodes c' ≠ .sum cs'' :=
            (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u cs hn _ hcmem
          have hih := ih c'.1 (cs[t0.1]'(by have := t0.2; omega)).2.2 c' rfl hrc'
          have hsc_c : C.scopeNode c' = C.scopeNode u := hstruct.smooth.apply hn hcmem
          exact (hih.2 z).mpr (Or.inr ⟨hnot_sum, hsc_c.symm ▸ hss⟩)

/-- Exact scope formula for `augmentedCircuit` under `HasSumConsistentProdChildren`:
every reachable sum node has augmented scope `S ∪ {U_T, W_T | T ⊆ S}`, while every reachable
non-sum node has augmented scope `S ∪ {U_T, W_T | T ⊂ S}`. -/
theorem augmentedCircuit_scopeNode_eq (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    (hcons : C.HasSumConsistentProdChildren) :
    ∀ u : Fin C.numNodes, C.IsReachable u →
      (∀ v : V, Sum.inl v ∈ (augmentedCircuit C K_U K_W).scopeNode (augOrigIdx C K_U K_W u) ↔
        v ∈ C.scopeNode u) ∧
      (∀ z : SumScope C ⊕ SumScope C,
        Sum.inr z ∈ (augmentedCircuit C K_U K_W).scopeNode (augOrigIdx C K_U K_W u) ↔
          ((∃ cs, C.nodes u = .sum cs) ∧ (Sum.elim id id z).1 ⊆ C.scopeNode u) ∨
          ((∀ cs, C.nodes u ≠ .sum cs) ∧ (Sum.elim id id z).1 ⊂ C.scopeNode u)) :=
  augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv hdeg hcons

/-- `augmentedCircuit` retains smoothness under `HasSumConsistentProdChildren` (`main.tex:342`). -/
theorem augmentedCircuit_isSmooth (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    (hcons : C.HasSumConsistentProdChildren) :
    (augmentedCircuit C K_U K_W).IsSmooth := by
  change (augmentedCircuitImpl C K_U K_W).IsSmooth
  rw [ProbabilisticCircuit.isSmooth_iff]
  intro idx cs' hn' p hp
  obtain ⟨u, cs, hru, hn, hdeg', rfl, rfl⟩ := aug_classify_sum C K_U K_W idx cs' hn'
  rcases List.mem_map.mp hp with ⟨t, _, rfl⟩
  let c' : Fin C.numNodes := ⟨(cs[t.1]'(by have := t.2; omega)).2.1,
    lt_trans (cs[t.1]'(by have := t.2; omega)).2.2 u.2⟩
  have hcmem : cs[t.1]'(by have := t.2; omega) ∈ cs := List.getElem_mem _
  have hrc' : C.IsReachable c' :=
    C.isReachable_tail hru ((C.isChild_sum_iff hn).mpr ⟨_, hcmem, rfl⟩)
  have hnot_sum : ∀ cs'', C.nodes c' ≠ .sum cs'' :=
    (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u cs hn _ hcmem
  have hsc_c : C.scopeNode c' = C.scopeNode u := hstruct.smooth.apply hn hcmem
  have hsc_u := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
    hdeg hcons u hru
  have hsc_c' := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
    hdeg hcons c' hrc'
  ext a
  rw [augGate_scopeNode C K_U K_W u hru cs hn hdeg' t _]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rcases a with v | z
  · simp only [reduceCtorEq, or_false]
    exact (hsc_c'.1 v).trans (by rw [hsc_c, ← hsc_u.1 v])
  · rw [hsc_c'.2 z, hsc_u.2 z]
    simp only [Sum.inr.injEq]
    constructor
    · rintro ((⟨⟨cs'', hcs⟩, _⟩ | ⟨_, hss⟩) | rfl | rfl)
      · exact (hnot_sum cs'' hcs).elim
      · exact Or.inl ⟨⟨cs, hn⟩, le_of_lt (hsc_c ▸ hss)⟩
      · exact Or.inl ⟨⟨cs, hn⟩, Finset.Subset.refl _⟩
      · exact Or.inl ⟨⟨cs, hn⟩, Finset.Subset.refl _⟩
    · rintro (⟨_, hsub⟩ | ⟨hns, _⟩)
      · by_cases heq : (Sum.elim id id z).1 = C.scopeNode u
        · cases z with
          | inl T => exact Or.inr (Or.inl (congrArg Sum.inl (Subtype.ext heq)))
          | inr T => exact Or.inr (Or.inr (congrArg Sum.inr (Subtype.ext heq)))
        · exact Or.inl (Or.inr ⟨hnot_sum,
            hsc_c.symm ▸ Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩⟩)
      · exact (hns cs hn).elim

/-- `augmentedCircuit` retains structured decomposability under `HasSumConsistentProdChildren`
(`main.tex:342`). -/
theorem augmentedCircuit_isStructuredDecomposable (C : ProbabilisticCircuit ℂ Dom)
    (K_U K_W : ℕ) (hKU : 0 < K_U) (hKW : 0 < K_W)
    (hstruct : C.IsStructuredDecomposable) (halt : C.IsAlternating)
    (hproper : C.HasProperInternalNodes) (huniv : C.HasUnivariateInputs)
    (hdeg : C.HasUniformSumDegree (K_U * K_W))
    (hcons : C.HasSumConsistentProdChildren) :
    (augmentedCircuit C K_U K_W).IsStructuredDecomposable := by
  have hne_in : ∀ i sc fn, C.IsReachable i → C.nodes i = .input sc fn → sc.Nonempty :=
    fun i sc fn _ hn => Finset.card_pos.mp (by rw [huniv.apply hn]; exact Nat.one_pos)
  have hsm_aug := augmentedCircuit_isSmooth C K_U K_W hKU hKW hstruct halt hproper huniv hdeg hcons
  have hdec_aug := augmentedCircuit_isDecomposable C K_U K_W hKU hKW hstruct.smooth
    hstruct.decomposable halt hproper hne_in hdeg
  change (augmentedCircuitImpl C K_U K_W).IsStructuredDecomposable
  refine ⟨hsm_aug, hdec_aug, ?_⟩
  intro i j cs₁ cs₂ hn₁ hn₂ hsc_eq
  have hgate_sc : ∀ u cs (hru : C.IsReachable u) (hn : C.nodes u = .sum cs)
      (hdeg' : cs.length = K_U * K_W ∧ 0 < K_U ∧ 0 < K_W) (t : Fin (K_U * K_W))
      (hidx2 : u.1 * augStride K_U K_W + (3 * t.1 + 2) < C.numNodes * augStride K_U K_W),
      (augmentedCircuitImpl C K_U K_W).scopeNode
        ⟨u.1 * augStride K_U K_W + (3 * t.1 + 2), hidx2⟩ =
      (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u) :=
    fun u cs hru hn hdeg' t _ =>
      hsm_aug.apply (augNodeAt_orig_sum C K_U K_W u hru cs hn hdeg')
        (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)
  rcases aug_classify_prod C K_U K_W i cs₁ hn₁ with
    ⟨u₁, csu₁, rfl, hru₁, hnu₁, rfl⟩ | ⟨u₁, csu₁, hru₁, hnu₁, hdeg₁, t₁, hidx₁, rfl, rfl⟩ <;>
  rcases aug_classify_prod C K_U K_W j cs₂ hn₂ with
    ⟨u₂, csu₂, rfl, hru₂, hnu₂, rfl⟩ | ⟨u₂, csu₂, hru₂, hnu₂, hdeg₂, t₂, hidx₂, rfl, rfl⟩
  · have hu₁_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₁ hru₁
    have hu₂_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₂ hru₂
    have hC_eq : C.scopeNode u₁ = C.scopeNode u₂ := by
      ext v; rw [← hu₁_sc.1 v, ← hu₂_sc.1 v, hsc_eq]
    have hprod_eq := hstruct.structured u₁ u₂ csu₁ csu₂ hnu₁ hnu₂ hC_eq
    have hchild_aug_eq : ∀ (c₁ : Fin u₁.1) (c₂ : Fin u₂.1),
        c₁ ∈ csu₁ → c₂ ∈ csu₂ →
        C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ = C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ →
        (augmentedCircuitImpl C K_U K_W).scopeNode
          (augOrigIdxImpl C K_U K_W ⟨c₁.1, lt_trans c₁.2 u₁.2⟩) =
        (augmentedCircuitImpl C K_U K_W).scopeNode
          (augOrigIdxImpl C K_U K_W ⟨c₂.1, lt_trans c₂.2 u₂.2⟩) := by
      intro c₁ c₂ hc₁ hc₂ hce
      let a : Fin C.numNodes := ⟨c₁.1, lt_trans c₁.2 u₁.2⟩
      let b : Fin C.numNodes := ⟨c₂.1, lt_trans c₂.2 u₂.2⟩
      have hra : C.IsReachable a :=
        C.isReachable_tail hru₁ ((C.isChild_prod_iff hnu₁).mpr ⟨c₁, hc₁, rfl⟩)
      have hrb : C.IsReachable b :=
        C.isReachable_tail hru₂ ((C.isChild_prod_iff hnu₂).mpr ⟨c₂, hc₂, rfl⟩)
      have ha := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
        hdeg hcons a hra
      have hb := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
        hdeg hcons b hrb
      have hsum_iff : (∃ cs, C.nodes a = .sum cs) ↔ (∃ cs, C.nodes b = .sum cs) := by
        constructor
        · rintro ⟨cs, hna⟩
          cases hnb : C.nodes b with
          | sum csb => exact ⟨csb, rfl⟩
          | prod csb =>
            exact ((ProbabilisticCircuit.isAlternating_iff.mp halt).2
              u₂ csu₂ hnu₂ c₂ hc₂ csb hnb).elim
          | input scb fnb =>
            have hne := hcons u₂ csu₂ hru₂ hnu₂ c₂ hc₂ scb fnb hnb a cs hra hna
            rw [hce, C.scopeNode_input b scb fnb hnb] at hne
            exact (hne rfl).elim
        · rintro ⟨cs, hnb⟩
          cases hna : C.nodes a with
          | sum csa => exact ⟨csa, rfl⟩
          | prod csa =>
            exact ((ProbabilisticCircuit.isAlternating_iff.mp halt).2
              u₁ csu₁ hnu₁ c₁ hc₁ csa hna).elim
          | input sca fna =>
            have hne := hcons u₁ csu₁ hru₁ hnu₁ c₁ hc₁ sca fna hna b cs hrb hnb
            rw [← hce, C.scopeNode_input a sca fna hna] at hne
            exact (hne rfl).elim
      ext z
      rcases z with v | z'
      · rw [ha.1 v, hb.1 v, hce]
      · rw [ha.2 z', hb.2 z', hce]
        constructor
        · rintro (⟨hs, h1⟩ | ⟨hns, h2⟩)
          · exact Or.inl ⟨hsum_iff.mp hs, h1⟩
          · exact Or.inr ⟨fun cs hb' =>
              let ⟨cs', ha'⟩ := hsum_iff.mpr ⟨cs, hb'⟩; hns cs' ha', h2⟩
        · rintro (⟨hs, h1⟩ | ⟨hns, h2⟩)
          · exact Or.inl ⟨hsum_iff.mpr hs, h1⟩
          · exact Or.inr ⟨fun cs ha' =>
              let ⟨cs', hb'⟩ := hsum_iff.mp ⟨cs, ha'⟩; hns cs' hb', h2⟩
    ext S
    rw [(augmentedCircuitImpl C K_U K_W).mem_prodChildScopes_iff,
      (augmentedCircuitImpl C K_U K_W).mem_prodChildScopes_iff]
    simp only [List.mem_map]
    constructor
    · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, rfl⟩
      have hm1 : C.scopeNode ⟨c₁.1, lt_trans c₁.2 u₁.2⟩ ∈ C.prodChildScopes csu₁ :=
        C.mem_prodChildScopes_iff.mpr ⟨c₁, hc₁, rfl⟩
      rw [hprod_eq, C.mem_prodChildScopes_iff] at hm1
      rcases hm1 with ⟨c₂, hc₂, hce⟩
      exact ⟨_, ⟨c₂, hc₂, rfl⟩, (hchild_aug_eq c₁ c₂ hc₁ hc₂ hce.symm).symm⟩
    · rintro ⟨_, ⟨c₂, hc₂, rfl⟩, rfl⟩
      have hm2 : C.scopeNode ⟨c₂.1, lt_trans c₂.2 u₂.2⟩ ∈ C.prodChildScopes csu₂ :=
        C.mem_prodChildScopes_iff.mpr ⟨c₂, hc₂, rfl⟩
      rw [← hprod_eq, C.mem_prodChildScopes_iff] at hm2
      rcases hm2 with ⟨c₁, hc₁, hce⟩
      exact ⟨_, ⟨c₁, hc₁, rfl⟩, hchild_aug_eq c₁ c₂ hc₁ hc₂ hce⟩
  · rw [hgate_sc u₂ csu₂ hru₂ hnu₂ hdeg₂ t₂ hidx₂] at hsc_eq
    have hu₁_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₁ hru₁
    have hu₂_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₂ hru₂
    have hC_eq : C.scopeNode u₁ = C.scopeNode u₂ := by
      ext v; rw [← hu₁_sc.1 v, ← hu₂_sc.1 v, hsc_eq]
    let S₂ : SumScope C :=
      ⟨C.scopeNode u₂, mem_sumScopeFinset_iff.mpr ⟨u₂, hru₂, ⟨csu₂, hnu₂⟩, rfl⟩⟩
    have hmem2 : Sum.inr (Sum.inl S₂) ∈
        (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u₂) :=
      (hu₂_sc.2 (.inl S₂)).mpr (Or.inl ⟨⟨csu₂, hnu₂⟩, Finset.Subset.refl _⟩)
    rw [← hsc_eq, hu₁_sc.2 (.inl S₂)] at hmem2
    rcases hmem2 with ⟨⟨cs, hcs⟩, _⟩ | ⟨_, hss⟩
    · rw [hnu₁] at hcs; cases hcs
    · simp only [Sum.elim_inl, id_eq, hC_eq] at hss
      exact (lt_irrefl _ hss).elim
  · rw [hgate_sc u₁ csu₁ hru₁ hnu₁ hdeg₁ t₁ hidx₁] at hsc_eq
    have hu₁_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₁ hru₁
    have hu₂_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₂ hru₂
    have hC_eq : C.scopeNode u₁ = C.scopeNode u₂ := by
      ext v; rw [← hu₁_sc.1 v, ← hu₂_sc.1 v, hsc_eq]
    let S₁ : SumScope C :=
      ⟨C.scopeNode u₁, mem_sumScopeFinset_iff.mpr ⟨u₁, hru₁, ⟨csu₁, hnu₁⟩, rfl⟩⟩
    have hmem1 : Sum.inr (Sum.inl S₁) ∈
        (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W u₁) :=
      (hu₁_sc.2 (.inl S₁)).mpr (Or.inl ⟨⟨csu₁, hnu₁⟩, Finset.Subset.refl _⟩)
    rw [hsc_eq, hu₂_sc.2 (.inl S₁)] at hmem1
    rcases hmem1 with ⟨⟨cs, hcs⟩, _⟩ | ⟨_, hss⟩
    · rw [hnu₂] at hcs; cases hcs
    · simp only [Sum.elim_inl, id_eq, ← hC_eq] at hss
      exact (lt_irrefl _ hss).elim
  · rw [hgate_sc u₁ csu₁ hru₁ hnu₁ hdeg₁ t₁ hidx₁,
      hgate_sc u₂ csu₂ hru₂ hnu₂ hdeg₂ t₂ hidx₂] at hsc_eq
    have hu₁_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₁ hru₁
    have hu₂_sc := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons u₂ hru₂
    have hC_eq : C.scopeNode u₁ = C.scopeNode u₂ := by
      ext v; rw [← hu₁_sc.1 v, ← hu₂_sc.1 v, hsc_eq]
    have hS_eq : (⟨C.scopeNode u₁, mem_sumScopeFinset_iff.mpr ⟨u₁, hru₁, ⟨csu₁, hnu₁⟩, rfl⟩⟩ :
        SumScope C) =
      ⟨C.scopeNode u₂, mem_sumScopeFinset_iff.mpr ⟨u₂, hru₂, ⟨csu₂, hnu₂⟩, rfl⟩⟩ :=
      Subtype.ext hC_eq
    let c₁ : Fin C.numNodes := ⟨(csu₁[t₁.1]'(by have := t₁.2; omega)).2.1,
      lt_trans (csu₁[t₁.1]'(by have := t₁.2; omega)).2.2 u₁.2⟩
    let c₂ : Fin C.numNodes := ⟨(csu₂[t₂.1]'(by have := t₂.2; omega)).2.1,
      lt_trans (csu₂[t₂.1]'(by have := t₂.2; omega)).2.2 u₂.2⟩
    have hc₁_mem : csu₁[t₁.1]'(by have := t₁.2; omega) ∈ csu₁ := List.getElem_mem _
    have hc₂_mem : csu₂[t₂.1]'(by have := t₂.2; omega) ∈ csu₂ := List.getElem_mem _
    have hrc₁ : C.IsReachable c₁ :=
      C.isReachable_tail hru₁ ((C.isChild_sum_iff hnu₁).mpr ⟨_, hc₁_mem, rfl⟩)
    have hrc₂ : C.IsReachable c₂ :=
      C.isReachable_tail hru₂ ((C.isChild_sum_iff hnu₂).mpr ⟨_, hc₂_mem, rfl⟩)
    have hns₁ : ∀ cs, C.nodes c₁ ≠ .sum cs :=
      (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₁ csu₁ hnu₁ _ hc₁_mem
    have hns₂ : ∀ cs, C.nodes c₂ ≠ .sum cs :=
      (ProbabilisticCircuit.isAlternating_iff.mp halt).1 u₂ csu₂ hnu₂ _ hc₂_mem
    have hcc_eq : C.scopeNode c₁ = C.scopeNode c₂ := by
      rw [hstruct.smooth.apply hnu₁ hc₁_mem, hstruct.smooth.apply hnu₂ hc₂_mem, hC_eq]
    have hc₁_aug := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons c₁ hrc₁
    have hc₂_aug := augmentedCircuitImpl_scopeNode_eq C K_U K_W hKU hKW hstruct halt hproper huniv
      hdeg hcons c₂ hrc₂
    have hchild_eq : (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W c₁) =
        (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W c₂) := by
      ext z
      rcases z with v | z'
      · rw [hc₁_aug.1 v, hc₂_aug.1 v, hcc_eq]
      · rw [hc₁_aug.2 z', hc₂_aug.2 z', hcc_eq]
        constructor
        · rintro (⟨⟨cs, hcs⟩, _⟩ | ⟨_, h2⟩)
          · exact (hns₁ cs hcs).elim
          · exact Or.inr ⟨hns₂, h2⟩
        · rintro (⟨⟨cs, hcs⟩, _⟩ | ⟨_, h2⟩)
          · exact (hns₂ cs hcs).elim
          · exact Or.inr ⟨hns₁, h2⟩
    have hidx1_0 : u₁.1 * augStride K_U K_W + 3 * t₁.1 < C.numNodes * augStride K_U K_W := by omega
    have hidx1_1 : u₁.1 * augStride K_U K_W + (3 * t₁.1 + 1) < C.numNodes * augStride K_U K_W := by
      omega
    have hidx2_0 : u₂.1 * augStride K_U K_W + 3 * t₂.1 < C.numNodes * augStride K_U K_W := by omega
    have hidx2_1 : u₂.1 * augStride K_U K_W + (3 * t₂.1 + 1) < C.numNodes * augStride K_U K_W := by
      omega
    have hu1_0 := (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
      (augNodeAt_indU C K_U K_W u₁ hru₁ csu₁ hnu₁ hdeg₁ t₁ hidx1_0)
    have hu1_1 := (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
      (augNodeAt_indW C K_U K_W u₁ hru₁ csu₁ hnu₁ hdeg₁ t₁ hidx1_1)
    have hu2_0 := (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
      (augNodeAt_indU C K_U K_W u₂ hru₂ csu₂ hnu₂ hdeg₂ t₂ hidx2_0)
    have hu2_1 := (augmentedCircuitImpl C K_U K_W).scopeNode_input _ _ _
      (augNodeAt_indW C K_U K_W u₂ hru₂ csu₂ hnu₂ hdeg₂ t₂ hidx2_1)
    ext S
    rw [(augmentedCircuitImpl C K_U K_W).mem_prodChildScopes_iff,
      (augmentedCircuitImpl C K_U K_W).mem_prodChildScopes_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
    change (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W c₁) = S ∨
        (augmentedCircuitImpl C K_U K_W).scopeNode
          ⟨u₁.1 * augStride K_U K_W + 3 * t₁.1, hidx1_0⟩ = S ∨
        (augmentedCircuitImpl C K_U K_W).scopeNode
          ⟨u₁.1 * augStride K_U K_W + (3 * t₁.1 + 1), hidx1_1⟩ = S ↔
      (augmentedCircuitImpl C K_U K_W).scopeNode (augOrigIdxImpl C K_U K_W c₂) = S ∨
        (augmentedCircuitImpl C K_U K_W).scopeNode
          ⟨u₂.1 * augStride K_U K_W + 3 * t₂.1, hidx2_0⟩ = S ∨
        (augmentedCircuitImpl C K_U K_W).scopeNode
          ⟨u₂.1 * augStride K_U K_W + (3 * t₂.1 + 1), hidx2_1⟩ = S
    rw [hchild_eq, hu1_0, hu1_1, hu2_0, hu2_1, hS_eq]

end AugmentedEvalAndScope

section InceptionDistribution

variable {V : Type*} [DecidableEq V] {Dom : V → Type u}

/-- Unnormalized InceptionPC value `∑_u |∑_w f_{C_aug}(x, u, w)|^2` (`main.tex:333, 339`). -/
noncomputable def inceptionUnnorm (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ)
    (x : ∀ v : V, Dom v) : ℝ :=
  ∑ uA : SumScope C → Fin K_U,
    ‖∑ wA : SumScope C → Fin K_W,
      (augmentedCircuit C K_U K_W).eval (augAssign C x uA wA)‖ ^ 2

/-- Expansion of `inceptionUnnorm` as the sum over `U` of squared norms of sums over `W`. -/
theorem inceptionUnnorm_eq (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ)
    (x : ∀ v : V, Dom v) :
    inceptionUnnorm C K_U K_W x =
      ∑ uA : SumScope C → Fin K_U,
        ‖∑ wA : SumScope C → Fin K_W,
          (augmentedCircuit C K_U K_W).eval (augAssign C x uA wA)‖ ^ 2 := by
  rfl

/-- Unnormalized InceptionPC value is always non-negative. -/
theorem inceptionUnnorm_nonneg (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ)
    (x : ∀ v : V, Dom v) : 0 ≤ inceptionUnnorm C K_U K_W x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- InceptionPC probability distribution (`main.tex:331-334`):
`p_Inception(x) = (∑_u |∑_w f_{C_aug}(x, u, w)|^2) / (∑_{x'} ∑_u |∑_w f_{C_aug}(x', u, w)|^2)`. -/
noncomputable def inceptionProb [Fintype V] [∀ v, Fintype (Dom v)]
    (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ) (x : ∀ v : V, Dom v) : ℝ :=
  inceptionUnnorm C K_U K_W x / ∑ y : ∀ v : V, Dom v, inceptionUnnorm C K_U K_W y

/-- `inceptionProb` is non-negative and sums to `1` whenever the normalizing constant is
positive. -/
theorem inceptionProb_nonneg_and_sum [Fintype V] [∀ v, Fintype (Dom v)]
    (C : ProbabilisticCircuit ℂ Dom) (K_U K_W : ℕ)
    (hZ : 0 < ∑ y : ∀ v : V, Dom v, inceptionUnnorm C K_U K_W y) :
    (∀ x, 0 ≤ inceptionProb C K_U K_W x) ∧
    (∑ x : ∀ v : V, Dom v, inceptionProb C K_U K_W x) = 1 := by
  refine ⟨fun x => div_nonneg (inceptionUnnorm_nonneg C K_U K_W x) (le_of_lt hZ), ?_⟩
  simp only [inceptionProb, ← Finset.sum_div]
  exact div_self (ne_of_gt hZ)

end InceptionDistribution

end Papers.arxiv_2408_00876

end
