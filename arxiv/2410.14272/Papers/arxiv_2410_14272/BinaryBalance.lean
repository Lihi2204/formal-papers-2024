module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.BinaryAlgoDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-Time Augmenting-Path Balancer for `{0, 1}`-Graphical Welfare

This module defines the polynomial-time augmenting-path transfer algorithm (`balanceBinaryOwners`
and `findEFXAllWelfareBinary`) used to compute a single `{0, 1}`-graphical allocation that is
simultaneously EFX, Utilitarian Maximal, Egalitarian Maximal, and Nash Maximal (**Corollaries 14,
15, and 16** of `arXiv:2410.14272`), together with its `ComputableInPolyTime` proofs.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Executable balancing algorithm and semantic lemmas -/

section BalanceDefs

/-- Number of edges in `I.edges` assigned to agent `v` under `owners` that `v` values at `1`. -/
def utilOf (I : EncodedGraphicalInstance) (owners : List ℕ) (v : ℕ) : ℕ :=
  (I.edges.zip owners).countP fun p =>
    (decide (p.1.u = v) && decide (p.1.valU = 1) && decide (p.2 = v)) ||
      (decide (p.1.v = v) && decide (p.1.valV = 1) && decide (p.2 = v))

theorem utilOf_eq_countP (I : EncodedGraphicalInstance) (owners : List ℕ) (v : ℕ) :
    utilOf I owners v =
      (I.edges.zip owners).countP fun p =>
        (decide (p.1.u = v) && decide (p.1.valU = 1) && decide (p.2 = v)) ||
          (decide (p.1.v = v) && decide (p.1.valV = 1) && decide (p.2 = v)) := by
  rfl

/-- Lookup entry `v` in a BFS parent list `parent` via indexed scan. -/
def lookupParent (parent : List (Option (ℕ × ℕ))) (v : ℕ) : Option (ℕ × ℕ) :=
  (parent.zipIdx.find? fun q => decide (q.2 = v)).elim none fun q => q.1

theorem lookupParent_eq_getD (parent : List (Option (ℕ × ℕ))) (v : ℕ) :
    lookupParent parent v = parent.getD v none := by
  unfold lookupParent
  by_cases hv : v < parent.length
  · have hfind : (parent.zipIdx.find? fun q => decide (q.2 = v)) = some (parent[v], v) := by
      have hmem : (parent[v], v) ∈ parent.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff]
        exact ⟨hv, rfl⟩
      have hsome : (parent.zipIdx.find? fun q => decide (q.2 = v)).isSome :=
        List.find?_isSome.2 ⟨_, hmem, by simp⟩
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hsome
      have hqmem := List.mem_of_find?_eq_some hq
      have hqpred := List.find?_some hq
      simp only [decide_eq_true_eq] at hqpred
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hqmem)
      have hqeq : q = (parent[v], v) := by
        rcases q with ⟨a, b⟩
        simp only at hqpred hget
        subst hqpred
        exact Prod.ext hget.symm rfl
      rwa [hqeq] at hq
    rw [hfind, Option.elim_some, list_getD_of_lt parent none hv]
  · have hnone : (parent.zipIdx.find? fun q => decide (q.2 = v)) = none := by
      rw [List.find?_eq_none]
      intro q hq
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hq)
      simp only [decide_eq_true_eq]
      omega
    rw [hnone, Option.elim_none, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hv)]
    rfl

/-- Initial BFS parent table from source vertex `s`. -/
def bfsInit (I : EncodedGraphicalInstance) (s : ℕ) : List (Option (ℕ × ℕ)) :=
  (List.range I.numAgents).map fun w => if decide (w = s) then some (s, I.edges.length) else none

theorem bfsInit_length (I : EncodedGraphicalInstance) (s : ℕ) :
    (bfsInit I s).length = I.numAgents := by
  simp [bfsInit]

theorem bfsInit_getD (I : EncodedGraphicalInstance) (s : ℕ) {w : ℕ} (hw : w < I.numAgents) :
    (bfsInit I s).getD w none = if w = s then some (s, I.edges.length) else none := by
  rw [list_getD_of_lt _ _ (by simp [bfsInit, hw])]
  simp [bfsInit]

/-- One synchronous BFS expansion round in the transfer graph of `(I, owners)`. -/
def bfsStep (I : EncodedGraphicalInstance) (owners : List ℕ)
    (parent : List (Option (ℕ × ℕ))) : List (Option (ℕ × ℕ)) :=
  parent.zipIdx.map fun q =>
    q.1.elim
      (((I.edges.zip owners).zipIdx.find? fun t =>
          decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
            ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = q.2) &&
                (lookupParent parent t.1.1.u).isSome) ||
              (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = q.2) &&
                (lookupParent parent t.1.1.v).isSome))).elim
        none fun t => some (t.1.2, t.2))
      some

theorem bfsStep_length (I : EncodedGraphicalInstance) (owners : List ℕ)
    (parent : List (Option (ℕ × ℕ))) :
    (bfsStep I owners parent).length = parent.length := by
  simp [bfsStep]

theorem bfsStep_getD_of_some {I : EncodedGraphicalInstance} {owners : List ℕ}
    {parent : List (Option (ℕ × ℕ))} {w : ℕ} (hw : w < parent.length) {p : ℕ × ℕ}
    (hp : parent.getD w none = some p) :
    (bfsStep I owners parent).getD w none = some p := by
  rw [list_getD_of_lt _ _ (by simp [bfsStep, hw])]
  rw [list_getD_of_lt _ _ hw] at hp
  simp [bfsStep, List.getElem_zipIdx, hp]

theorem bfsStep_getD_of_none {I : EncodedGraphicalInstance} {owners : List ℕ}
    {parent : List (Option (ℕ × ℕ))} {w : ℕ} (hw : w < parent.length)
    (hp : parent.getD w none = none) :
    (bfsStep I owners parent).getD w none =
      (((I.edges.zip owners).zipIdx.find? fun t =>
          decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
            ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = w) &&
                (parent.getD t.1.1.u none).isSome) ||
              (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = w) &&
                (parent.getD t.1.1.v none).isSome))).elim
        none fun t => some (t.1.2, t.2)) := by
  rw [list_getD_of_lt _ _ (by simp [bfsStep, hw])]
  rw [list_getD_of_lt _ _ hw] at hp
  simp [bfsStep, List.getElem_zipIdx, hp, lookupParent_eq_getD]

/-- Run `|V|` BFS rounds from source `s`. -/
def bfsLoop (I : EncodedGraphicalInstance) (owners : List ℕ) (s : ℕ) : List (Option (ℕ × ℕ)) :=
  (bfsStep I owners)^[I.numAgents] (bfsInit I s)

theorem bfsLoop_eq_iterate (I : EncodedGraphicalInstance) (owners : List ℕ) (s : ℕ) :
    bfsLoop I owners s = (bfsStep I owners)^[I.numAgents] (bfsInit I s) := by
  rfl

/-- Single edge-transfer step walking backwards from `cur` toward source `s` along `parent`. -/
def flipStep (s : ℕ) (parent : List (Option (ℕ × ℕ))) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  if decide (st.1 = s) then st
  else (lookupParent parent st.1).elim st fun p => (p.1, st.2.set p.2 st.1)

theorem flipStep_of_eq (s : ℕ) (parent : List (Option (ℕ × ℕ))) (owners : List ℕ) :
    flipStep s parent (s, owners) = (s, owners) := by
  simp [flipStep]

theorem flipStep_of_ne_some {s cur prev idx : ℕ} {parent : List (Option (ℕ × ℕ))}
    {owners : List ℕ} (hne : cur ≠ s) (hp : parent.getD cur none = some (prev, idx)) :
    flipStep s parent (cur, owners) = (prev, owners.set idx cur) := by
  unfold flipStep
  have hdec : decide (cur = s) = false := decide_eq_false hne
  dsimp only
  simp only [hdec, Bool.false_eq_true, ↓reduceIte, lookupParent_eq_getD, hp]
  rfl

/-- Follow parent pointers from `t` back to `s` for `n` steps, transferring edges along the path. -/
def flipLoop (n s : ℕ) (parent : List (Option (ℕ × ℕ))) (t : ℕ) (owners : List ℕ) :
    ℕ × List ℕ :=
  (flipStep s parent)^[n] (t, owners)

theorem flipLoop_eq_iterate (n s : ℕ) (parent : List (Option (ℕ × ℕ))) (t : ℕ) (owners : List ℕ) :
    flipLoop n s parent t owners = (flipStep s parent)^[n] (t, owners) := by
  rfl

/-- Search for a reachable sink `t` with `utilOf t + 2 ≤ utilOf s` from source `s`. -/
def findTargetFrom (I : EncodedGraphicalInstance) (owners : List ℕ) (s : ℕ) : Option ℕ :=
  let parent := bfsLoop I owners s
  (List.range I.numAgents).find? fun t =>
    (lookupParent parent t).isSome && decide (utilOf I owners t + 1 < utilOf I owners s)

theorem findTargetFrom_eq (I : EncodedGraphicalInstance) (owners : List ℕ) (s : ℕ) :
    findTargetFrom I owners s =
      (List.range I.numAgents).find? fun t =>
        ((bfsLoop I owners s).getD t none).isSome &&
          decide (utilOf I owners t + 1 < utilOf I owners s) := by
  simp [findTargetFrom, lookupParent_eq_getD]

/-- One augmenting-path transfer step, if any pair `(s, t)` with `u(t) + 2 ≤ u(s)` exists. -/
def balanceStep (I : EncodedGraphicalInstance) (owners : List ℕ) : List ℕ :=
  ((List.range I.numAgents).find? fun s => (findTargetFrom I owners s).isSome).elim owners fun s =>
    (findTargetFrom I owners s).elim owners fun t =>
      (flipLoop I.numAgents s (bfsLoop I owners s) t owners).2

theorem balanceStep_eq (I : EncodedGraphicalInstance) (owners : List ℕ) :
    balanceStep I owners =
      ((List.range I.numAgents).find? fun s => (findTargetFrom I owners s).isSome).elim owners
        fun s => (findTargetFrom I owners s).elim owners fun t =>
          (flipLoop I.numAgents s (bfsLoop I owners s) t owners).2 := by
  rfl

/-- Iterate `balanceStep` for `|E|^2` rounds, sufficient to reach a Lorenz-optimal allocation. -/
def balanceBinaryOwners (I : EncodedGraphicalInstance) (owners : List ℕ) : List ℕ :=
  (balanceStep I)^[I.edges.length * I.edges.length] owners

theorem balanceBinaryOwners_eq_iterate (I : EncodedGraphicalInstance) (owners : List ℕ) :
    balanceBinaryOwners I owners = (balanceStep I)^[I.edges.length * I.edges.length] owners := by
  rfl

/-- Polynomial-time algorithm for **Corollary 16 (`main.tex:526-528`)**: returns a single
allocation on a `{0, 1}`-graphical instance that is simultaneously non-wasteful, EFX, Utilitarian
Maximal, Egalitarian Maximal, and Nash Maximal. -/
def findEFXAllWelfareBinary (I : EncodedGraphicalInstance) : List ℕ :=
  let base := findEFXBinary I
  let bal := balanceBinaryOwners I base
  if (List.range I.numAgents).any fun v => decide (utilOf I bal v = 0) then base else bal

theorem findEFXAllWelfareBinary_eq (I : EncodedGraphicalInstance) :
    findEFXAllWelfareBinary I =
      if (List.range I.numAgents).any
          fun v => decide (utilOf I (balanceBinaryOwners I (findEFXBinary I)) v = 0) then
        findEFXBinary I
      else balanceBinaryOwners I (findEFXBinary I) := by
  rfl

end BalanceDefs

/-! ### Polynomial-time complexity proofs (`ComputableInPolyTime`) -/

section BalancePolyTime

/-- Encoding of a single BFS parent entry `Option (ℕ × ℕ)`. -/
abbrev encParentEntry : Option (ℕ × ℕ) ↪ List Bool :=
  encOption (encPair encNat encUnary)

/-- Encoding of a BFS parent list `List (Option (ℕ × ℕ))`. -/
abbrev encParent : List (Option (ℕ × ℕ)) ↪ List Bool :=
  encList encParentEntry

private theorem encPair_fst_le {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) : (e₁ p.1).length ≤ (encPair e₁ e₂ p).length := by
  change (e₁ p.1).length ≤ (frame (e₁ p.1) ++ e₂ p.2).length
  rw [List.length_append, length_frame]
  omega

private theorem encPair_snd_le {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) : (e₂ p.2).length ≤ (encPair e₁ e₂ p).length := by
  change (e₂ p.2).length ≤ (frame (e₁ p.1) ++ e₂ p.2).length
  rw [List.length_append, length_frame]
  omega

private theorem encPair_length_le {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) : (encPair e₁ e₂ p).length ≤ 2 * (e₁ p.1).length + (e₂ p.2).length + 2 := by
  change (frame (e₁ p.1) ++ e₂ p.2).length ≤ _
  rw [List.length_append, length_frame]
  omega

private theorem comp_pair {α β₁ β₂ γ : Type}
    {encA : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {encC : γ ↪ List Bool}
    {f : β₁ → β₂ → γ} {g₁ : α → β₁} {g₂ : α → β₂}
    (hf : ComputableInPolyTime (fun p : β₁ × β₂ => f p.1 p.2) (encPair enc₁ enc₂) encC)
    (hg₁ : ComputableInPolyTime g₁ encA enc₁) (hg₂ : ComputableInPolyTime g₂ encA enc₂) :
    ComputableInPolyTime (fun a => f (g₁ a) (g₂ a)) encA encC :=
  hf.comp' (hg₁.prod hg₂)

private theorem encNat_length_le_of_lt (w n : ℕ) (hw : w < n) :
    (encNat w).length ≤ n + 2 := by
  have h1 : (encNat w).length = w.size := by
    change w.bits.length = w.size
    exact Nat.size_eq_bits_len w
  have h2 : w.size ≤ w := Nat.size_le_self w
  omega

attribute [local fun_prop] encWeightedEdge_u_polyTime encWeightedEdge_v_polyTime
  encWeightedEdge_valU_polyTime encWeightedEdge_valV_polyTime encWeightedEdge_mk_polyTime
  encGraphicalInstance_numAgents_polyTime encGraphicalInstance_edges_polyTime
  encGraphicalInstance_mk_polyTime

@[fun_prop]
theorem computableInPolyTime_utilOf :
    ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => utilOf p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphicalInstance (encList encNat)) encNat) encUnary := by
  unfold utilOf
  refine countPWithInput (by fun_prop) ?_
  fun_prop

@[fun_prop]
theorem computableInPolyTime_lookupParent :
    ComputableInPolyTime
      (fun p : List (Option (ℕ × ℕ)) × ℕ => lookupParent p.1 p.2)
      (encPair encParent encNat) encParentEntry := by
  unfold lookupParent
  have hzip : ComputableInPolyTime
      (fun p : List (Option (ℕ × ℕ)) × ℕ => p.1.zipIdx)
      (encPair encParent encNat) (encList (encPair encParentEntry encUnary)) := by
    fun_prop
  have hfind : ComputableInPolyTime
      (fun p : List (Option (ℕ × ℕ)) × ℕ => p.1.zipIdx.find? fun q => decide (q.2 = p.2))
      (encPair encParent encNat) (encOption (encPair encParentEntry encUnary)) := by
    refine findWithInput hzip ?_
    have h1 : ComputableInPolyTime
        (fun x : (List (Option (ℕ × ℕ)) × ℕ) × (Option (ℕ × ℕ) × ℕ) => x.2.2)
        (encPair (encPair encParent encNat) (encPair encParentEntry encUnary)) encNat :=
      unary_to_binary.comp (by fun_prop)
    exact h1.decide_eq' (by fun_prop)
  exact optionElimWithInput hfind (const none) (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_bfsInit :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × ℕ => bfsInit p.1 p.2)
      (encPair encGraphicalInstance encNat) encParent := by
  unfold bfsInit
  have hrange : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × ℕ => List.range p.1.numAgents)
      (encPair encGraphicalInstance encNat) (encList encUnary) :=
    unary_range' (by fun_prop)
  refine mapWithInput hrange ?_
  have hw : ComputableInPolyTime (fun q : (EncodedGraphicalInstance × ℕ) × ℕ => q.2)
      (encPair (encPair encGraphicalInstance encNat) encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  have hcond : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair (encPair encGraphicalInstance encNat) encUnary) encBool :=
    hw.decide_eq' (by fun_prop)
  have hlen : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × ℕ) × ℕ => q.1.1.edges.length)
      (encPair (encPair encGraphicalInstance encNat) encUnary) encUnary :=
    (length_list encWeightedEdge).comp (by fun_prop)
  have hsome : ComputableInPolyTime
      (fun q : (EncodedGraphicalInstance × ℕ) × ℕ => some (q.1.2, q.1.1.edges.length))
      (encPair (encPair encGraphicalInstance encNat) encUnary) encParentEntry :=
    (optionSome (encPair encNat encUnary)).comp
      ((by fun_prop : ComputableInPolyTime _ _ encNat).prod hlen)
  exact hcond.ite hsome (const none)

@[fun_prop]
theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × List (Option (ℕ × ℕ)) =>
        bfsStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphicalInstance (encList encNat)) encParent) encParent := by
  unfold bfsStep
  let encS := encPair (encPair encGraphicalInstance (encList encNat)) encParent
  let encQ := encPair encParentEntry encUnary
  let encT := encPair (encPair encWeightedEdge encNat) encUnary
  have hzipP : ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × List (Option (ℕ × ℕ)) => p.2.zipIdx)
      encS (encList encQ) := by fun_prop
  refine mapWithInput hzipP ?_
  have hzipE : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × List (Option (ℕ × ℕ))) ×
          (Option (ℕ × ℕ) × ℕ) => (x.1.1.1.edges.zip x.1.1.2).zipIdx)
      (encPair encS encQ) (encList encT) := by fun_prop
  have hfind : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × List (Option (ℕ × ℕ))) ×
          (Option (ℕ × ℕ) × ℕ) =>
        (x.1.1.1.edges.zip x.1.1.2).zipIdx.find? fun t =>
          decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
            ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = x.2.2) &&
                (lookupParent x.1.2 t.1.1.u).isSome) ||
              (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = x.2.2) &&
                (lookupParent x.1.2 t.1.1.v).isSome)))
      (encPair encS encQ) (encOption encT) := by
    refine findWithInput hzipE ?_
    let encX := encPair (encPair encS encQ) encT
    have hq2 : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) => y.1.2.2)
        encX encNat :=
      unary_to_binary.comp (by fun_prop)
    have hlu : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        (lookupParent y.1.1.2 y.2.1.1.u).isSome) encX encBool := by
      have hlp : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
          List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
          lookupParent y.1.1.2 y.2.1.1.u) encX encParentEntry :=
        computableInPolyTime_lookupParent.comp
          (((snd (encPair encGraphicalInstance (encList encNat)) encParent).comp
            ((fst encS encQ).comp (fst _ _))).prod (by fun_prop))
      exact (optionElimWithInput hlp (const false) (const true)).of_enc_eq fun y => by
        cases lookupParent y.1.1.2 y.2.1.1.u <;> rfl
    have hlv : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        (lookupParent y.1.1.2 y.2.1.1.v).isSome) encX encBool := by
      have hlp : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
          List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
          lookupParent y.1.1.2 y.2.1.1.v) encX encParentEntry :=
        computableInPolyTime_lookupParent.comp
          (((snd (encPair encGraphicalInstance (encList encNat)) encParent).comp
            ((fst encS encQ).comp (fst _ _))).prod (by fun_prop))
      exact (optionElimWithInput hlp (const false) (const true)).of_enc_eq fun y => by
        cases lookupParent y.1.1.2 y.2.1.1.v <;> rfl
    have hvalU : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        decide (y.2.1.1.valU = 1)) encX encBool := by fun_prop
    have hvalV : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        decide (y.2.1.1.valV = 1)) encX encBool := by fun_prop
    have howU : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        decide (y.2.1.2 = y.2.1.1.u)) encX encBool := by fun_prop
    have howV : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        decide (y.2.1.2 = y.2.1.1.v)) encX encBool := by fun_prop
    have hvu : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        decide (y.2.1.1.v = y.1.2.2)) encX encBool :=
      (by fun_prop : ComputableInPolyTime _ encX encNat).decide_eq' hq2
    have huv : ComputableInPolyTime (fun y : (((EncodedGraphicalInstance × List ℕ) ×
        List (Option (ℕ × ℕ))) × (Option (ℕ × ℕ) × ℕ)) × ((WeightedEdge × ℕ) × ℕ) =>
        decide (y.2.1.1.u = y.1.2.2)) encX encBool :=
      (by fun_prop : ComputableInPolyTime _ encX encNat).decide_eq' hq2
    have hbr1 := bool_and' (bool_and' howU hvu) hlu
    have hbr2 := bool_and' (bool_and' howV huv) hlv
    exact bool_and' (bool_and' hvalU hvalV) (bool_or' hbr1 hbr2)
  have hnoneBranch : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × List (Option (ℕ × ℕ))) ×
          (Option (ℕ × ℕ) × ℕ) =>
        ((x.1.1.1.edges.zip x.1.1.2).zipIdx.find? fun t =>
          decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
            ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = x.2.2) &&
                (lookupParent x.1.2 t.1.1.u).isSome) ||
              (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = x.2.2) &&
                (lookupParent x.1.2 t.1.1.v).isSome))).elim
          none fun t => some (t.1.2, t.2))
      (encPair encS encQ) encParentEntry :=
    optionElimWithInput hfind (const none) (by fun_prop)
  exact optionElimWithInput (by fun_prop) hnoneBranch (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_bfsLoop :
    ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => bfsLoop p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphicalInstance (encList encNat)) encNat) encParent := by
  unfold bfsLoop
  let encA := encPair (encPair encGraphicalInstance (encList encNat)) encNat
  let inv : ((EncodedGraphicalInstance × List ℕ) × ℕ) → ℕ → List (Option (ℕ × ℕ)) → Prop :=
    fun p _ parent =>
      parent.length = p.1.1.numAgents ∧
      ∀ o ∈ parent, o = none ∨ ∃ w idx, o = some (w, idx) ∧ idx ≤ p.1.1.edges.length ∧
        (w = p.2 ∨ w ∈ p.1.2)
  have hcount : ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => p.1.1.numAgents) encA encUnary := by
    fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => bfsInit p.1.1 p.2) encA encParent :=
    computableInPolyTime_bfsInit.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))
  have hpar : ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => p.1)
      encA (encPair encGraphicalInstance (encList encNat)) := fst _ _
  have hsize : PolyBounded (fun p => (encA p).length)
      (fun p => p.1.1.numAgents * (8 * (encA p).length + 20)) :=
    PolyBounded.of_forall_le 30 2 fun p => by
      have hnum : (encUnary p.1.1.numAgents).length = p.1.1.numAgents := List.length_replicate
      have h1 := encGraphicalInstance_numAgents_length_le p.1.1
      have ha := encPair_fst_le encGraphicalInstance (encList encNat) p.1
      have hb := encPair_fst_le (encPair encGraphicalInstance (encList encNat)) encNat p
      dsimp only [encA] at *
      have hle : p.1.1.numAgents ≤
          (encPair (encPair encGraphicalInstance (encList encNat)) encNat p).length := by omega
      nlinarith
  refine (iterateWith_spec (step := fun par st => bfsStep par.1 par.2 st)
    hpar hcount hinit computableInPolyTime_bfsStep inv ?_ ?_ hsize ?_).1
  · intro p
    refine ⟨bfsInit_length p.1.1 p.2, fun o ho => ?_⟩
    simp only [bfsInit, List.mem_map] at ho
    obtain ⟨w, _, rfl⟩ := ho
    split_ifs
    · exact Or.inr ⟨p.2, p.1.1.edges.length, rfl, le_refl _, Or.inl rfl⟩
    · exact Or.inl rfl
  · intro p _ st _ ⟨hlen, hmem⟩
    refine ⟨(bfsStep_length _ _ _).trans hlen, fun o ho => ?_⟩
    simp only [bfsStep, List.mem_map] at ho
    obtain ⟨q, hq, rfl⟩ := ho
    cases hq1 : q.1 with
    | some v =>
      have hqmem : some v ∈ st := by
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hq)
        have : st[q.2] = some v := hget.trans hq1
        exact this ▸ List.getElem_mem hlt
      exact hmem (some v) hqmem
    | none =>
      cases hf : ((p.1.1.edges.zip p.1.2).zipIdx.find? fun t =>
          decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
            ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = q.2) &&
                (lookupParent st t.1.1.u).isSome) ||
              (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = q.2) &&
                (lookupParent st t.1.1.v).isSome))) with
      | none => exact Or.inl rfl
      | some t =>
        have htmem := List.mem_of_find?_eq_some hf
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 htmem)
        have hlt_e : t.2 < p.1.1.edges.length := by
          have : (p.1.1.edges.zip p.1.2).length ≤ p.1.1.edges.length := by simp
          omega
        have hlt_o : t.2 < p.1.2.length := by
          have : (p.1.1.edges.zip p.1.2).length ≤ p.1.2.length := by simp
          omega
        have hget_o : t.1.2 = p.1.2[t.2] := by
          have h1 : t.1 = (p.1.1.edges.zip p.1.2)[t.2] := hget.symm
          simpa [List.getElem_zip] using congrArg Prod.snd h1
        exact Or.inr ⟨t.1.2, t.2, rfl, Nat.le_of_lt hlt_e, Or.inr (hget_o ▸ List.getElem_mem hlt_o)⟩
  · intro p _ st _ ⟨hlen, hmem⟩
    have hbound : ∀ o ∈ st, (encParentEntry o).length ≤ 4 * (encA p).length + 9 := by
      intro o ho
      rcases hmem o ho with rfl | ⟨w, idx, rfl, hidx, hw⟩
      · simp [encParentEntry, encOption]
      · have hw_le : (encNat w).length ≤ (encA p).length := by
          rcases hw with rfl | hwo
          · exact encPair_snd_le (encPair encGraphicalInstance (encList encNat)) encNat p
          · have h1 := length_le_encList_of_mem encNat hwo
            have h2 := encPair_snd_le encGraphicalInstance (encList encNat) p.1
            have h3 := encPair_fst_le (encPair encGraphicalInstance (encList encNat)) encNat p
            dsimp only [encA]; omega
        have hidx_le : (encUnary idx).length ≤ (encA p).length := by
          have h1 : idx ≤ p.1.1.edges.length := hidx
          have h2 := length_le_length_encList encWeightedEdge p.1.1.edges
          have h3 := encGraphicalInstance_edges_length_le p.1.1
          have h4 := encPair_fst_le encGraphicalInstance (encList encNat) p.1
          have h5 := encPair_fst_le (encPair encGraphicalInstance (encList encNat)) encNat p
          have h6 : (encUnary idx).length = idx := List.length_replicate
          dsimp only [encA]; omega
        have hpair : (encPair encNat encUnary (w, idx)).length ≤
            2 * (encNat w).length + (encUnary idx).length + 2 :=
          encPair_length_le encNat encUnary (w, idx)
        have hopt : (encParentEntry (some (w, idx))).length =
            (encPair encNat encUnary (w, idx)).length + 1 := rfl
        omega
    have hle := length_encList_le encParentEntry st hbound
    rw [hlen] at hle
    calc (encParent st).length
        ≤ p.1.1.numAgents * (2 * (4 * (encA p).length + 9) + 1) := hle
      _ ≤ p.1.1.numAgents * (8 * (encA p).length + 20) := by
          exact Nat.mul_le_mul_left _ (by omega)

@[fun_prop]
theorem computableInPolyTime_flipStep :
    ComputableInPolyTime
      (fun p : (ℕ × List (Option (ℕ × ℕ))) × (ℕ × List ℕ) => flipStep p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encParent) (encPair encNat (encList encNat)))
      (encPair encNat (encList encNat)) := by
  unfold flipStep
  let encP := encPair encNat encParent
  let encSt := encPair encNat (encList encNat)
  have hcond : ComputableInPolyTime
      (fun p : (ℕ × List (Option (ℕ × ℕ))) × (ℕ × List ℕ) => decide (p.2.1 = p.1.1))
      (encPair encP encSt) encBool := by fun_prop
  have hlp : ComputableInPolyTime
      (fun p : (ℕ × List (Option (ℕ × ℕ))) × (ℕ × List ℕ) => lookupParent p.1.2 p.2.1)
      (encPair encP encSt) encParentEntry :=
    computableInPolyTime_lookupParent.comp
      (((snd encNat encParent).comp (fst encP encSt)).prod
        ((fst encNat (encList encNat)).comp (snd encP encSt)))
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × List (Option (ℕ × ℕ))) × (ℕ × List ℕ) =>
        (lookupParent p.1.2 p.2.1).elim p.2 fun q => (q.1, p.2.2.set q.2 p.2.1))
      (encPair encP encSt) encSt := by
    refine optionElimWithInput hlp (snd _ _) ?_
    have hset : ComputableInPolyTime
        (fun x : ((ℕ × List (Option (ℕ × ℕ))) × (ℕ × List ℕ)) × (ℕ × ℕ) =>
          x.1.2.2.set x.2.2 x.1.2.1)
        (encPair (encPair encP encSt) (encPair encNat encUnary)) (encList encNat) :=
      listSetWithInput encNat (by fun_prop) (by fun_prop) (by fun_prop)
    exact (by fun_prop : ComputableInPolyTime _ _ encNat).prod hset
  exact hcond.ite (snd _ _) hbody

private theorem bfsLoop_mem_bound (I : EncodedGraphicalInstance) (owners : List ℕ) (s : ℕ)
    (o : Option (ℕ × ℕ)) (ho : o ∈ bfsLoop I owners s) :
    o = none ∨ ∃ w idx, o = some (w, idx) ∧ (w = s ∨ w ∈ owners) := by
  rw [bfsLoop_eq_iterate] at ho
  suffices h : ∀ k : ℕ, ∀ o' ∈ (bfsStep I owners)^[k] (bfsInit I s),
      o' = none ∨ ∃ w idx, o' = some (w, idx) ∧ (w = s ∨ w ∈ owners) from h I.numAgents o ho
  intro k
  induction k with
  | zero =>
    intro o' ho'
    simp only [Function.iterate_zero, id_eq, bfsInit, List.mem_map] at ho'
    obtain ⟨w, _, rfl⟩ := ho'
    split_ifs
    · exact Or.inr ⟨s, I.edges.length, rfl, Or.inl rfl⟩
    · exact Or.inl rfl
  | succ k ih =>
    intro o' ho'
    rw [Function.iterate_succ_apply'] at ho'
    simp only [bfsStep, List.mem_map] at ho'
    obtain ⟨r, hr, rfl⟩ := ho'
    cases hr1 : r.1 with
    | some v =>
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hr)
      exact ih (some v) (hget.trans hr1 ▸ List.getElem_mem hlt)
    | none =>
      cases hf : ((I.edges.zip owners).zipIdx.find? fun t =>
          decide (t.1.1.valU = 1) && decide (t.1.1.valV = 1) &&
            ((decide (t.1.2 = t.1.1.u) && decide (t.1.1.v = r.2) &&
                (lookupParent ((bfsStep I owners)^[k] (bfsInit I s)) t.1.1.u).isSome) ||
              (decide (t.1.2 = t.1.1.v) && decide (t.1.1.u = r.2) &&
                (lookupParent ((bfsStep I owners)^[k] (bfsInit I s)) t.1.1.v).isSome))) with
      | none => exact Or.inl rfl
      | some t =>
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1
          (List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some hf))
        have hlt_o : t.2 < owners.length := by
          have : (I.edges.zip owners).length ≤ owners.length := by simp
          omega
        have hget_o : t.1.2 = owners[t.2] := by
          have h1 : t.1 = (I.edges.zip owners)[t.2] := hget.symm
          simpa [List.getElem_zip] using congrArg Prod.snd h1
        exact Or.inr ⟨t.1.2, t.2, rfl, Or.inr (hget_o ▸ List.getElem_mem hlt_o)⟩

private theorem flipStep_preserves_inv
    (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ)
    (parent : List (Option (ℕ × ℕ)))
    (hmem_p : ∀ o ∈ parent, o = none ∨ ∃ w idx, o = some (w, idx) ∧ (w = x.1.2 ∨ w ∈ x.1.1.2))
    (st : ℕ × List ℕ)
    (hinv : st.2.length = x.1.1.2.length ∧
      (st.1 = x.2 ∨ st.1 = x.1.2 ∨ st.1 ∈ x.1.1.2) ∧
      ∀ w ∈ st.2, w ∈ x.1.1.2 ∨ w = x.2 ∨ w = x.1.2) :
    let st' := flipStep x.1.2 parent st
    st'.2.length = x.1.1.2.length ∧
      (st'.1 = x.2 ∨ st'.1 = x.1.2 ∨ st'.1 ∈ x.1.1.2) ∧
      ∀ w ∈ st'.2, w ∈ x.1.1.2 ∨ w = x.2 ∨ w = x.1.2 := by
  obtain ⟨hlen, hcur, hmem⟩ := hinv
  by_cases hcs : st.1 = x.1.2
  · have hfs : flipStep x.1.2 parent st = st := by
      rcases st with ⟨cur, ow⟩
      dsimp only at hcs
      rw [hcs, flipStep_of_eq]
    rw [hfs]
    exact ⟨hlen, hcur, hmem⟩
  · cases hget : parent.getD st.1 none with
    | none =>
      have hfs : flipStep x.1.2 parent st = st := by
        unfold flipStep
        have hd : decide (st.1 = x.1.2) = false := decide_eq_false hcs
        simp only [hd, Bool.false_eq_true, ↓reduceIte, lookupParent_eq_getD, hget]
        rfl
      rw [hfs]
      exact ⟨hlen, hcur, hmem⟩
    | some q =>
      rcases q with ⟨prev, idx⟩
      have hfs : flipStep x.1.2 parent st = (prev, st.2.set idx st.1) := by
        rcases st with ⟨cur, ow⟩
        exact flipStep_of_ne_some hcs hget
      rw [hfs]
      have hqmem : some (prev, idx) ∈ parent := by
        by_cases hlt : st.1 < parent.length
        · rw [list_getD_of_lt _ _ hlt] at hget
          exact hget ▸ List.getElem_mem hlt
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget
          cases hget
      have hq1 : prev = x.1.2 ∨ prev ∈ x.1.1.2 := by
        rcases hmem_p (some (prev, idx)) hqmem with h | ⟨w, i', hEq, hw⟩
        · cases h
        · cases hEq; exact hw
      refine ⟨by simp [hlen], Or.inr hq1, fun w hw => ?_⟩
      rcases List.mem_or_eq_of_mem_set hw with hold | rfl
      · exact hmem w hold
      · rcases hcur with h1 | h2 | hmem_cur
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl hmem_cur

private theorem computableInPolyTime_flipLoop_general
    (step : (ℕ × List (Option (ℕ × ℕ))) → ℕ × List ℕ → ℕ × List ℕ)
    (hstep_poly : ComputableInPolyTime
      (fun p : (ℕ × List (Option (ℕ × ℕ))) × (ℕ × List ℕ) => step p.1 p.2)
      (encPair (encPair encNat encParent) (encPair encNat (encList encNat)))
      (encPair encNat (encList encNat)))
    (bfs : ((EncodedGraphicalInstance × List ℕ) × ℕ) → List (Option (ℕ × ℕ)))
    (hbfs_poly : ComputableInPolyTime bfs
      (encPair (encPair encGraphicalInstance (encList encNat)) encNat) encParent)
    (hstep_inv : ∀ (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) (st : ℕ × List ℕ),
      (st.2.length = x.1.1.2.length ∧
        (st.1 = x.2 ∨ st.1 = x.1.2 ∨ st.1 ∈ x.1.1.2) ∧
        ∀ w ∈ st.2, w ∈ x.1.1.2 ∨ w = x.2 ∨ w = x.1.2) →
      let st' := step (x.1.2, bfs x.1) st
      st'.2.length = x.1.1.2.length ∧
        (st'.1 = x.2 ∨ st'.1 = x.1.2 ∨ st'.1 ∈ x.1.1.2) ∧
        ∀ w ∈ st'.2, w ∈ x.1.1.2 ∨ w = x.2 ∨ w = x.1.2) :
    ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ =>
        (step (x.1.2, bfs x.1))^[x.1.1.1.numAgents] (x.2, x.1.1.2))
      (encPair (encPair (encPair encGraphicalInstance (encList encNat)) encNat) encNat)
      (encPair encNat (encList encNat)) := by
  let encS := encPair encGraphicalInstance (encList encNat)
  let encA := encPair encS encNat
  let encX := encPair encA encNat
  let inv : (((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) → ℕ → ℕ × List ℕ → Prop :=
    fun x _ st =>
      st.2.length = x.1.1.2.length ∧
      (st.1 = x.2 ∨ st.1 = x.1.2 ∨ st.1 ∈ x.1.1.2) ∧
      ∀ w ∈ st.2, w ∈ x.1.1.2 ∨ w = x.2 ∨ w = x.1.2
  have hxS : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => x.1.1) encX encS :=
    (fst encS encNat).comp' (fst encA encNat)
  have hcount : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => x.1.1.1.numAgents)
      encX encUnary :=
    encGraphicalInstance_numAgents_polyTime
      ((fst encGraphicalInstance (encList encNat)).comp' hxS)
  have hxSrc : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => x.1.2) encX encNat :=
    (snd encS encNat).comp' (fst encA encNat)
  have hxBfs : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => bfs x.1) encX encParent :=
    hbfs_poly.comp' (fst encA encNat)
  have hpar : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => (x.1.2, bfs x.1))
      encX (encPair encNat encParent) :=
    hxSrc.prod hxBfs
  have hxOw : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => x.1.1.2) encX (encList encNat) :=
    (snd encGraphicalInstance (encList encNat)).comp' hxS
  have hinit : ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ => (x.2, x.1.1.2))
      encX (encPair encNat (encList encNat)) :=
    (snd encA encNat).prod hxOw
  have hfst_A (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) :
      (encA x.1).length ≤ (encX x).length := encPair_fst_le encA encNat x
  have hsnd_A (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) :
      (encNat x.2).length ≤ (encX x).length := encPair_snd_le encA encNat x
  have hfst_S (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) :
      (encS x.1.1).length ≤ (encA x.1).length := encPair_fst_le encS encNat x.1
  have hsnd_S (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) :
      (encNat x.1.2).length ≤ (encA x.1).length := encPair_snd_le encS encNat x.1
  have hsnd_ow (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) :
      (encList encNat x.1.1.2).length ≤ (encS x.1.1).length :=
    encPair_snd_le encGraphicalInstance (encList encNat) x.1.1
  have hsize : PolyBounded (fun x => (encX x).length)
      (fun x => 2 * (encX x).length + x.1.1.2.length * (2 * (encX x).length + 1) + 4) :=
    PolyBounded.of_forall_le 10 2 fun x => by
      have hle : x.1.1.2.length ≤ (encX x).length :=
        (length_le_length_encList encNat x.1.1.2).trans
          ((hsnd_ow x).trans ((hfst_S x).trans (hfst_A x)))
      set L := (encX x).length
      set m := x.1.1.2.length
      nlinarith
  have hlen_inv : ∀ (x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ) (k : ℕ)
      (st : ℕ × List ℕ), k ≤ x.1.1.1.numAgents → inv x k st →
      (encPair encNat (encList encNat) st).length ≤
        2 * (encX x).length + x.1.1.2.length * (2 * (encX x).length + 1) + 4 := by
    intro x _ st _ ⟨hlen, hcur, hmem⟩
    have hitem_le : ∀ w, (w ∈ x.1.1.2 ∨ w = x.2 ∨ w = x.1.2) →
        (encNat w).length ≤ (encX x).length := by
      intro w hw
      rcases hw with hwo | rfl | rfl
      · exact (length_le_encList_of_mem encNat hwo).trans
          ((hsnd_ow x).trans ((hfst_S x).trans (hfst_A x)))
      · exact hsnd_A x
      · exact (hsnd_S x).trans (hfst_A x)
    have hcur_le : (encNat st.1).length ≤ (encX x).length := by
      rcases hcur with h1 | h2 | hmem_cur
      · exact hitem_le st.1 (Or.inr (Or.inl h1))
      · exact hitem_le st.1 (Or.inr (Or.inr h2))
      · exact hitem_le st.1 (Or.inl hmem_cur)
    have hlist_le : (encList encNat st.2).length ≤ x.1.1.2.length * (2 * (encX x).length + 1) := by
      have h := length_encList_le encNat st.2 (fun w hw => hitem_le w (hmem w hw))
      rwa [hlen] at h
    have hpair := encPair_length_le encNat (encList encNat) st
    calc (encPair encNat (encList encNat) st).length
        ≤ 2 * (encNat st.1).length + (encList encNat st.2).length + 2 := hpair
      _ ≤ 2 * (encX x).length + x.1.1.2.length * (2 * (encX x).length + 1) + 2 := by
          gcongr
      _ ≤ 2 * (encX x).length + x.1.1.2.length * (2 * (encX x).length + 1) + 4 := by
          exact Nat.add_le_add_left (by decide : 2 ≤ 4) _
  exact (iterateWith_spec (step := step) hpar hcount hinit hstep_poly inv
    (fun x => ⟨rfl, Or.inl rfl, fun w hw => Or.inl hw⟩)
    (fun x _ st _ hinv => hstep_inv x st hinv) hsize hlen_inv).1

theorem computableInPolyTime_flipLoopFrom :
    ComputableInPolyTime
      (fun x : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ =>
        flipLoop x.1.1.1.numAgents x.1.2 (bfsLoop x.1.1.1 x.1.1.2 x.1.2) x.2 x.1.1.2)
      (encPair (encPair (encPair encGraphicalInstance (encList encNat)) encNat) encNat)
      (encPair encNat (encList encNat)) :=
  (computableInPolyTime_flipLoop_general (fun par st => flipStep par.1 par.2 st)
    computableInPolyTime_flipStep
    (fun p => bfsLoop p.1.1 p.1.2 p.2) computableInPolyTime_bfsLoop
    (fun x st hinv =>
      flipStep_preserves_inv x (bfsLoop x.1.1.1 x.1.1.2 x.1.2)
        (fun o ho => bfsLoop_mem_bound x.1.1.1 x.1.1.2 x.1.2 o ho) st hinv)).of_enc_eq
    fun x => congrArg (encPair encNat (encList encNat))
      (flipLoop_eq_iterate x.1.1.1.numAgents x.1.2
        (bfsLoop x.1.1.1 x.1.1.2 x.1.2) x.2 x.1.1.2).symm

@[fun_prop]
theorem computableInPolyTime_findTargetFrom :
    ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => findTargetFrom p.1.1 p.1.2 p.2)
      (encPair (encPair encGraphicalInstance (encList encNat)) encNat) (encOption encNat) := by
  unfold findTargetFrom
  let encA := encPair (encPair encGraphicalInstance (encList encNat)) encNat
  have hrange : ComputableInPolyTime
      (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => List.range p.1.1.numAgents)
      encA (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun p : (EncodedGraphicalInstance × List ℕ) × ℕ => (List.range p.1.1.numAgents).map id)
        encA (encList encNat) :=
      mapWithInput (encA := encUnary) (encB := encNat)
        (unary_range' (by fun_prop))
        (unary_to_binary.comp (snd _ _))
    exact hmap.of_enc_eq fun p => congrArg (encList encNat) (List.map_id _).symm
  refine findWithInput hrange ?_
  have hreach : ComputableInPolyTime
      (fun q : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ =>
        (lookupParent (bfsLoop q.1.1.1 q.1.1.2 q.1.2) q.2).isSome)
      (encPair encA encNat) encBool := by
    have hlp : ComputableInPolyTime
        (fun q : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ =>
          lookupParent (bfsLoop q.1.1.1 q.1.1.2 q.1.2) q.2)
        (encPair encA encNat) encParentEntry :=
      computableInPolyTime_lookupParent.comp
        ((computableInPolyTime_bfsLoop.comp (fst encA encNat)).prod (snd encA encNat))
    exact (optionElimWithInput hlp (const false) (const true)).of_enc_eq fun q => by
      cases lookupParent (bfsLoop q.1.1.1 q.1.1.2 q.1.2) q.2 <;> rfl
  have hut : ComputableInPolyTime
      (fun q : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ =>
        utilOf q.1.1.1 q.1.1.2 q.2 + 1)
      (encPair encA encNat) encNat := by
    have hu : ComputableInPolyTime
        (fun q : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ =>
          utilOf q.1.1.1 q.1.1.2 q.2)
        (encPair encA encNat) encUnary :=
      computableInPolyTime_utilOf.comp (((fst _ _).comp (fst encA encNat)).prod (snd encA encNat))
    exact unary_to_binary.comp (unary_add' hu (const 1))
  have hus : ComputableInPolyTime
      (fun q : ((EncodedGraphicalInstance × List ℕ) × ℕ) × ℕ =>
        utilOf q.1.1.1 q.1.1.2 q.1.2)
      (encPair encA encNat) encNat :=
    unary_to_binary.comp (computableInPolyTime_utilOf.comp (fst encA encNat))
  exact bool_and' hreach (binary_lt' hut hus)

@[fun_prop]
theorem computableInPolyTime_balanceStep :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List ℕ => balanceStep p.1 p.2)
      (encPair encGraphicalInstance (encList encNat)) (encList encNat) := by
  unfold balanceStep
  let encS := encPair encGraphicalInstance (encList encNat)
  have hrange : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List ℕ => List.range p.1.numAgents)
      encS (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun p : EncodedGraphicalInstance × List ℕ => (List.range p.1.numAgents).map id)
        encS (encList encNat) :=
      mapWithInput (encA := encUnary) (encB := encNat)
        (unary_range' (by fun_prop))
        (unary_to_binary.comp (snd _ _))
    exact hmap.of_enc_eq fun p => congrArg (encList encNat) (List.map_id _).symm
  have hfindS : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List ℕ =>
        (List.range p.1.numAgents).find? fun s => (findTargetFrom p.1 p.2 s).isSome)
      encS (encOption encNat) := by
    refine findWithInput hrange ?_
    exact (optionElimWithInput computableInPolyTime_findTargetFrom (const false)
      (const true)).of_enc_eq fun q => by cases findTargetFrom q.1.1 q.1.2 q.2 <;> rfl
  refine optionElimWithInput hfindS (snd encGraphicalInstance (encList encNat)) ?_
  refine optionElimWithInput computableInPolyTime_findTargetFrom
    ((snd encGraphicalInstance (encList encNat)).comp (fst encS encNat)) ?_
  exact (snd encNat (encList encNat)).comp computableInPolyTime_flipLoopFrom

@[fun_prop]
theorem computableInPolyTime_balanceBinaryOwners :
    ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List ℕ => balanceBinaryOwners p.1 p.2)
      (encPair encGraphicalInstance (encList encNat)) (encList encNat) := by
  unfold balanceBinaryOwners
  let encS := encPair encGraphicalInstance (encList encNat)
  let inv : EncodedGraphicalInstance × List ℕ → ℕ → List ℕ → Prop := fun p _ st =>
    st.length = p.2.length ∧ ∀ w ∈ st, w ∈ p.2 ∨ w < p.1.numAgents
  have hcount : ComputableInPolyTime
      (fun p : EncodedGraphicalInstance × List ℕ => p.1.edges.length * p.1.edges.length)
      encS encUnary := by
    have hm : ComputableInPolyTime
        (fun p : EncodedGraphicalInstance × List ℕ => p.1.edges.length) encS encUnary :=
      (length_list encWeightedEdge).comp
        (encGraphicalInstance_edges_polyTime (fst encGraphicalInstance (encList encNat)))
    exact unary_mul' hm hm
  have hsize : PolyBounded (fun p => (encS p).length)
      (fun p => p.2.length * (2 * ((encS p).length + 2) + 1)) :=
    PolyBounded.of_forall_le 10 2 fun p => by
      have h1 := length_le_length_encList encNat p.2
      have h2 := encPair_snd_le encGraphicalInstance (encList encNat) p
      dsimp only [encS] at *
      have hle : p.2.length ≤ (encPair encGraphicalInstance (encList encNat) p).length := by omega
      nlinarith
  refine (iterateWith_spec (fst encGraphicalInstance (encList encNat)) hcount (snd _ _)
    computableInPolyTime_balanceStep inv ?_ ?_ hsize ?_).1
  · intro p
    exact ⟨rfl, fun w hw => Or.inl hw⟩
  · intro p _ st _ ⟨hlen, hmem⟩
    rw [balanceStep_eq]
    cases hfs : (List.range p.1.numAgents).find? fun s => (findTargetFrom p.1 st s).isSome with
    | none => exact ⟨hlen, hmem⟩
    | some s =>
      simp only [Option.elim_some]
      have hs_lt : s < p.1.numAgents := List.mem_range.1 (List.mem_of_find?_eq_some hfs)
      cases hft : findTargetFrom p.1 st s with
      | none => exact ⟨hlen, hmem⟩
      | some t =>
        simp only [Option.elim_some, flipLoop_eq_iterate]
        have ht_lt : t < p.1.numAgents := by
          rw [findTargetFrom_eq] at hft
          exact List.mem_range.1 (List.mem_of_find?_eq_some hft)
        have hbfs_ok : ∀ k : ℕ, ∀ o ∈ (bfsStep p.1 st)^[k] (bfsInit p.1 s),
            o = none ∨ ∃ w idx, o = some (w, idx) ∧ (w ∈ p.2 ∨ w < p.1.numAgents) := by
          intro k
          induction k with
          | zero =>
            intro o ho
            simp only [Function.iterate_zero, id_eq, bfsInit, List.mem_map] at ho
            obtain ⟨w, _, rfl⟩ := ho
            split_ifs
            · exact Or.inr ⟨s, p.1.edges.length, rfl, Or.inr hs_lt⟩
            · exact Or.inl rfl
          | succ k ih =>
            intro o ho
            rw [Function.iterate_succ_apply'] at ho
            simp only [bfsStep, List.mem_map] at ho
            obtain ⟨q, hq, rfl⟩ := ho
            cases hq1 : q.1 with
            | some v =>
              obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hq)
              exact ih (some v) (hget.trans hq1 ▸ List.getElem_mem hlt)
            | none =>
              cases hf : ((p.1.edges.zip st).zipIdx.find? fun t' =>
                  decide (t'.1.1.valU = 1) && decide (t'.1.1.valV = 1) &&
                    ((decide (t'.1.2 = t'.1.1.u) && decide (t'.1.1.v = q.2) &&
                        (lookupParent ((bfsStep p.1 st)^[k] (bfsInit p.1 s)) t'.1.1.u).isSome) ||
                      (decide (t'.1.2 = t'.1.1.v) && decide (t'.1.1.u = q.2) &&
                        (lookupParent ((bfsStep p.1 st)^[k] (bfsInit p.1 s))
                          t'.1.1.v).isSome))) with
              | none => exact Or.inl rfl
              | some t' =>
                obtain ⟨hlt, hget⟩ :=
                  List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1
                    (List.mem_of_find?_eq_some hf))
                have hlt_st : t'.2 < st.length := by
                  have : (p.1.edges.zip st).length ≤ st.length := by simp
                  omega
                have hgt : t'.1.2 = st[t'.2] := by
                  have h1 : t'.1 = (p.1.edges.zip st)[t'.2] := hget.symm
                  simpa [List.getElem_zip] using congrArg Prod.snd h1
                exact Or.inr ⟨t'.1.2, t'.2, rfl, hmem _ (hgt ▸ List.getElem_mem hlt_st)⟩
        have hflip_step : ∀ cur ow,
            ow.length = p.2.length → (cur ∈ p.2 ∨ cur < p.1.numAgents) →
            (∀ w ∈ ow, w ∈ p.2 ∨ w < p.1.numAgents) →
            let res := flipStep s (bfsLoop p.1 st s) (cur, ow)
            res.2.length = p.2.length ∧ (res.1 ∈ p.2 ∨ res.1 < p.1.numAgents) ∧
              ∀ w ∈ res.2, w ∈ p.2 ∨ w < p.1.numAgents := by
          intro cur ow hl hc hm
          by_cases hcs : cur = s
          · rw [hcs, flipStep_of_eq]; exact ⟨hl, hcs ▸ hc, hm⟩
          · cases hget : (bfsLoop p.1 st s).getD cur none with
            | none =>
              have hfs' : flipStep s (bfsLoop p.1 st s) (cur, ow) = (cur, ow) := by
                unfold flipStep
                have hd : decide (cur = s) = false := decide_eq_false hcs
                dsimp only
                simp only [hd, Bool.false_eq_true, ↓reduceIte, lookupParent_eq_getD, hget]
                rfl
              rw [hfs']
              exact ⟨hl, hc, hm⟩
            | some q =>
              rcases q with ⟨prev, idx⟩
              rw [flipStep_of_ne_some hcs hget]
              have hqmem : some (prev, idx) ∈ bfsLoop p.1 st s := by
                by_cases hlt : cur < (bfsLoop p.1 st s).length
                · rw [list_getD_of_lt _ _ hlt] at hget
                  exact hget ▸ List.getElem_mem hlt
                · rw [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hget
                  cases hget
              have hq1 : prev ∈ p.2 ∨ prev < p.1.numAgents := by
                rcases hbfs_ok p.1.numAgents (some (prev, idx)) hqmem with h | ⟨w, i', hEq, hw⟩
                · cases h
                · cases hEq; exact hw
              refine ⟨by simp [hl], hq1, fun w hw => ?_⟩
              rcases List.mem_or_eq_of_mem_set hw with hold | rfl
              · exact hm w hold
              · exact hc
        have hflip_ok : ∀ k : ℕ,
            let res := (flipStep s (bfsLoop p.1 st s))^[k] (t, st)
            res.2.length = p.2.length ∧ (res.1 ∈ p.2 ∨ res.1 < p.1.numAgents) ∧
              ∀ w ∈ res.2, w ∈ p.2 ∨ w < p.1.numAgents := by
          intro k
          induction k with
          | zero => exact ⟨hlen, Or.inr ht_lt, hmem⟩
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            obtain ⟨hl, hc, hm⟩ := ih
            exact hflip_step _ _ hl hc hm
        have hres := hflip_ok p.1.numAgents
        exact ⟨hres.1, hres.2.2⟩
  · intro p _ st _ ⟨hlen, hmem⟩
    have hbound : ∀ w ∈ st, (encNat w).length ≤ (encS p).length + 2 := by
      intro w hw
      rcases hmem w hw with hwp | hwlt
      · have h1 := length_le_encList_of_mem encNat hwp
        have h2 := encPair_snd_le encGraphicalInstance (encList encNat) p
        dsimp only [encS]; omega
      · have h1 := encNat_length_le_of_lt w p.1.numAgents hwlt
        have hnum : (encUnary p.1.numAgents).length = p.1.numAgents := List.length_replicate
        have h2 := encGraphicalInstance_numAgents_length_le p.1
        have h3 := encPair_fst_le encGraphicalInstance (encList encNat) p
        dsimp only [encS]; omega
    have hle := length_encList_le encNat st hbound
    rwa [hlen] at hle

/-- **Corollary 16 (`main.tex:526-528`, polynomial-time):** `findEFXAllWelfareBinary` runs in
polynomial time on multi-tape Turing machines. -/
theorem computableInPolyTime_findEFXAllWelfareBinary :
    ComputableInPolyTime findEFXAllWelfareBinary encGraphicalInstance (encList encNat) := by
  have hbal : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => balanceBinaryOwners I (findEFXBinary I))
      encGraphicalInstance (encList encNat) :=
    comp_pair computableInPolyTime_balanceBinaryOwners id' computableInPolyTime_findEFXBinary
  have hrange : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance => List.range I.numAgents)
      encGraphicalInstance (encList encNat) := by
    have hmap : ComputableInPolyTime
        (fun I : EncodedGraphicalInstance => (List.range I.numAgents).map id)
        encGraphicalInstance (encList encNat) :=
      mapWithInput (encA := encUnary) (encB := encNat)
        (unary_range' (encGraphicalInstance_numAgents_polyTime id'))
        (unary_to_binary.comp (snd encGraphicalInstance encUnary))
    exact hmap.of_enc_eq fun I => congrArg (encList encNat) (List.map_id _).symm
  have hzero : ComputableInPolyTime
      (fun I : EncodedGraphicalInstance =>
        (List.range I.numAgents).any fun v =>
          decide (utilOf I (balanceBinaryOwners I (findEFXBinary I)) v = 0))
      encGraphicalInstance encBool := by
    refine anyWithInput hrange ?_
    have hu : ComputableInPolyTime
        (fun p : EncodedGraphicalInstance × ℕ =>
          utilOf p.1 (balanceBinaryOwners p.1 (findEFXBinary p.1)) p.2)
        (encPair encGraphicalInstance encNat) encUnary :=
      computableInPolyTime_utilOf.comp
        ((((fst encGraphicalInstance encNat).prod
          (hbal.comp (fst encGraphicalInstance encNat)))).prod
          (snd encGraphicalInstance encNat))
    exact hu.decide_eq' (const 0)
  exact (hzero.ite computableInPolyTime_findEFXBinary hbal).of_enc_eq fun I =>
    congrArg (encList encNat) (findEFXAllWelfareBinary_eq I).symm

end BalancePolyTime

end Papers.arxiv_2410_14272
