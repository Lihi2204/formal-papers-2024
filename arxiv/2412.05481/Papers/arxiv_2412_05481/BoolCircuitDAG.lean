module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import Papers.arxiv_2412_05481.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Tactic.Ring

/-!
# Concrete Univariate Boolean Circuit DAG Carrier

This module provides a concrete, binary-encoded representation of topologically ordered
univariate Boolean algebraic circuits (`BoolGate`, `encBoolGate`, `BoolCircuitDAG.IsWellFormed`)
together with its faithful semantic embedding `BoolCircuitDAG.toAlgCircuit` into `AlgCircuit`
over `BoolSemiring`. It is shared by both `#P`-hardness reductions:
* **Theorem 6 (`HardnessXFirst`)**: `#P`-hardness of 2AMC under `X`-firstness;
* **Theorem 10 (`HardnessXDet`)**: `#P`-hardness of 2AMC under `X`-determinism.

## Main definitions

* `BoolGate`, `BoolGate.toSum`, `encBoolGate`: binary-encoded circuit gates (`lit`, `prod`, `sum`).
* `BoolGate.IsWellFormed`, `BoolCircuitDAG.IsWellFormed`: topological well-formedness.
* `BoolCircuitDAG.toAlgCircuit`: semantic embedding into `AlgCircuit` over `BoolSemiring`.

## Main results

* `computableInPolyTime_boolGate_lit`, `computableInPolyTime_boolGate_prod`,
  `computableInPolyTime_boolGate_sum`: polynomial-time gate constructors.
* `BoolCircuitDAG.toAlgCircuit_isUnivariate`, `BoolCircuitDAG.toAlgCircuit_scope_lit`,
  `BoolCircuitDAG.toAlgCircuit_eval_lit`, `BoolCircuitDAG.toAlgCircuit_scope_prod`,
  `BoolCircuitDAG.toAlgCircuit_eval_prod`, `BoolCircuitDAG.toAlgCircuit_kind_sum`:
  semantic API for concrete circuit DAGs.
-/

public section

namespace Papers.arxiv_2412_05481

open Turing.MultiTapeTM

/-- Concrete gate in a topologically ordered univariate Boolean circuit DAG with node indices
`0, ..., |gates| - 1` (children strictly precede their parents). -/
inductive BoolGate : Type
  /-- Boolean literal gate testing whether variable `var` equals `val`. -/
  | lit (var : ℕ) (val : Bool)
  /-- Binary product gate combining child gates `left` and `right`. -/
  | prod (left right : ℕ)
  /-- Non-empty sum gate combining `children`. -/
  | sum (children : List ℕ)
  deriving DecidableEq, Repr

/-- Underlying sum representation of `BoolGate` for standard binary Turing-machine encoding. -/
def BoolGate.toSum : BoolGate → (ℕ × Bool) ⊕ ((ℕ × ℕ) ⊕ List ℕ)
  | .lit v b => Sum.inl (v, b)
  | .prod l r => Sum.inr (Sum.inl (l, r))
  | .sum cs => Sum.inr (Sum.inr cs)

/-- Standard binary encoding of a `BoolGate` via tagged sums and framed pairs/lists. -/
def encBoolGate : BoolGate ↪ List Bool :=
  ⟨fun g ↦ encSum (encPair encNat encBool)
      (encSum (encPair encNat encNat) (encList encNat)) g.toSum,
    fun a b h ↦ by
      have h' := (encSum _ _).injective h
      cases a <;> cases b <;> simp only [BoolGate.toSum, Sum.inl.injEq, Sum.inr.injEq,
        Prod.mk.injEq, reduceCtorEq] at h'
      · exact congrArg₂ BoolGate.lit h'.1 h'.2
      · exact congrArg₂ BoolGate.prod h'.1 h'.2
      · exact congrArg BoolGate.sum h'⟩

/-- Polynomial-time construction of `BoolGate.lit`. -/
@[fun_prop]
theorem computableInPolyTime_boolGate_lit :
    ComputableInPolyTime (fun p : ℕ × Bool ↦ BoolGate.lit p.1 p.2)
      (encPair encNat encBool) encBoolGate :=
  (ComputableInPolyTime.sumInl (encPair encNat encBool)
    (encSum (encPair encNat encNat) (encList encNat))).of_enc_eq fun _ ↦ rfl

/-- Polynomial-time construction of `BoolGate.prod`. -/
@[fun_prop]
theorem computableInPolyTime_boolGate_prod :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ BoolGate.prod p.1 p.2)
      (encPair encNat encNat) encBoolGate :=
  ((ComputableInPolyTime.sumInr (encPair encNat encBool)
      (encSum (encPair encNat encNat) (encList encNat))).comp
    (ComputableInPolyTime.sumInl (encPair encNat encNat) (encList encNat))).of_enc_eq
    fun _ ↦ rfl

/-- Polynomial-time construction of `BoolGate.sum`. -/
@[fun_prop]
theorem computableInPolyTime_boolGate_sum :
    ComputableInPolyTime BoolGate.sum (encList encNat) encBoolGate :=
  ((ComputableInPolyTime.sumInr (encPair encNat encBool)
      (encSum (encPair encNat encNat) (encList encNat))).comp
    (ComputableInPolyTime.sumInr (encPair encNat encNat) (encList encNat))).of_enc_eq
    fun _ ↦ rfl

/-- Gate-level topological well-formedness at position `pos` over `numVars` Boolean variables. -/
@[expose] def BoolGate.IsWellFormed (numVars pos : ℕ) : BoolGate → Prop
  | .lit v _ => v < numVars
  | .prod l r => l < pos ∧ r < pos
  | .sum cs => cs ≠ [] ∧ ∀ c ∈ cs, c < pos

/-- Well-formedness characterization for a literal gate. -/
theorem BoolGate.isWellFormed_lit_iff {numVars pos v : ℕ} {b : Bool} :
    (BoolGate.lit v b).IsWellFormed numVars pos ↔ v < numVars := by
  unfold IsWellFormed; rfl

/-- Well-formedness characterization for a product gate. -/
theorem BoolGate.isWellFormed_prod_iff {numVars pos l r : ℕ} :
    (BoolGate.prod l r).IsWellFormed numVars pos ↔ l < pos ∧ r < pos := by
  unfold IsWellFormed; rfl

/-- Well-formedness characterization for a sum gate. -/
theorem BoolGate.isWellFormed_sum_iff {numVars pos : ℕ} {cs : List ℕ} :
    (BoolGate.sum cs).IsWellFormed numVars pos ↔ cs ≠ [] ∧ ∀ c ∈ cs, c < pos := by
  unfold IsWellFormed; rfl

/-- Well-formedness of a topologically ordered Boolean circuit DAG `gates` over `numVars` Boolean
variables: `gates` is non-empty (its last gate is the root) and every gate satisfies
`BoolGate.IsWellFormed`. -/
@[expose] def BoolCircuitDAG.IsWellFormed (numVars : ℕ) (gates : List BoolGate) : Prop :=
  gates ≠ [] ∧ ∀ (u : Fin gates.length), (gates.get u).IsWellFormed numVars u.1

/-- Non-dependent translation of a single well-formed `BoolGate` into a `NodeKind`. -/
private def BoolCircuitDAG.gateToKind {numVars numNodes : ℕ} (u : Fin numNodes) :
    (g : BoolGate) → g.IsWellFormed numVars u.1 →
      NodeKind (Fin numVars) (fun _ ↦ Bool) BoolSemiring (Fin numNodes)
  | .lit v b, hv =>
      .input {⟨v, hv⟩} (fun x ↦ if x ⟨v, hv⟩ = b then 1 else 0)
        (fun x y hxy ↦ by rw [hxy ⟨v, hv⟩ (by simp)])
  | .prod l r, hlr =>
      .prod ⟨l, hlr.1.trans u.2⟩ ⟨r, hlr.2.trans u.2⟩
  | .sum cs, hcs =>
      .sum (cs.attach.map fun ⟨c, hc⟩ ↦ ⟨c, (hcs.2 c hc).trans u.2⟩) (by simp [hcs.1])

/-- Convert a well-formed concrete Boolean circuit DAG into a semantic `AlgCircuit` over
`BoolSemiring`. -/
def BoolCircuitDAG.toAlgCircuit (numVars : ℕ) (gates : List BoolGate)
    (h : BoolCircuitDAG.IsWellFormed numVars gates) :
    AlgCircuit (Fin numVars) (fun _ ↦ Bool) BoolSemiring (Fin gates.length) where
  kind u := gateToKind u (gates.get u) (h.2 u)
  rank u := u.1
  root := ⟨gates.length - 1, Nat.sub_lt (List.length_pos_of_ne_nil h.1) Nat.one_pos⟩
  sum_lt u cs' hne v hku hv := by
    generalize hgu : gates.get u = g
    have hg : g.IsWellFormed numVars u.1 := hgu ▸ h.2 u
    have hku' : gateToKind u g hg = .sum cs' hne := by
      have : gateToKind u (gates.get u) (h.2 u) = gateToKind u g hg := by subst hgu; rfl
      exact this.symm.trans hku
    cases g with
    | lit _ _ => cases hku'
    | prod _ _ => cases hku'
    | sum cs =>
      simp only [gateToKind, NodeKind.sum.injEq] at hku'
      subst hku'
      rcases List.mem_map.mp hv with ⟨⟨c, hc⟩, _, rfl⟩
      exact hg.2 c hc
  prod_lt u l r hku := by
    generalize hgu : gates.get u = g
    have hg : g.IsWellFormed numVars u.1 := hgu ▸ h.2 u
    have hku' : gateToKind u g hg = .prod l r := by
      have : gateToKind u (gates.get u) (h.2 u) = gateToKind u g hg := by subst hgu; rfl
      exact this.symm.trans hku
    cases g with
    | lit _ _ => cases hku'
    | sum _ => cases hku'
    | prod l0 r0 =>
      simp only [gateToKind, NodeKind.prod.injEq] at hku'
      obtain ⟨rfl, rfl⟩ := hku'
      exact hg

/-- `kind` lemma for a literal gate in `BoolCircuitDAG.toAlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_kind_lit {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) {u : Fin gates.length}
    {v : ℕ} {b : Bool} (hgu : gates.get u = .lit v b) :
    ∃ (hv : v < numVars) (dep : _),
      (BoolCircuitDAG.toAlgCircuit numVars gates h).kind u =
        .input {⟨v, hv⟩} (fun x ↦ if x ⟨v, hv⟩ = b then 1 else 0) dep := by
  have hv : v < numVars := by have hu := h.2 u; rw [hgu] at hu; exact hu
  refine ⟨hv, fun x y hxy ↦ by rw [hxy ⟨v, hv⟩ (by simp)], ?_⟩
  change gateToKind u (gates.get u) (h.2 u) = gateToKind u (.lit v b) hv
  grind

/-- `kind` lemma for a product gate in `BoolCircuitDAG.toAlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_kind_prod {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) {u : Fin gates.length}
    {l r : ℕ} (hgu : gates.get u = .prod l r) :
    ∃ (hl : l < gates.length) (hr : r < gates.length),
      (BoolCircuitDAG.toAlgCircuit numVars gates h).kind u = .prod ⟨l, hl⟩ ⟨r, hr⟩ := by
  have hlr : l < u.1 ∧ r < u.1 := by have hu := h.2 u; rw [hgu] at hu; exact hu
  refine ⟨hlr.1.trans u.2, hlr.2.trans u.2, ?_⟩
  change gateToKind u (gates.get u) (h.2 u) = gateToKind u (.prod l r) hlr
  grind

/-- `kind` lemma for a sum gate in `BoolCircuitDAG.toAlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_kind_sum {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) {u : Fin gates.length}
    {cs : List ℕ} (hgu : gates.get u = .sum cs) :
    ∃ (cs' : List (Fin gates.length)) (hne' : cs' ≠ []),
      cs'.map Fin.val = cs ∧
      (BoolCircuitDAG.toAlgCircuit numVars gates h).kind u = .sum cs' hne' := by
  have hcs : cs ≠ [] ∧ ∀ c ∈ cs, c < u.1 := by have hu := h.2 u; rw [hgu] at hu; exact hu
  refine ⟨cs.attach.map fun ⟨c, hc⟩ ↦ ⟨c, (hcs.2 c hc).trans u.2⟩, by simp [hcs.1], ?_, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · change gateToKind u (gates.get u) (h.2 u) = gateToKind u (.sum cs) hcs
    grind

/-- Every well-formed `BoolCircuitDAG` yields a univariate `AlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_isUnivariate (numVars : ℕ) (gates : List BoolGate)
    (h : BoolCircuitDAG.IsWellFormed numVars gates) :
    (BoolCircuitDAG.toAlgCircuit numVars gates h).IsUnivariate := by
  rw [AlgCircuit.isUnivariate_iff]
  intro u s fn dep hku
  cases hgu : gates.get u with
  | lit v b =>
    obtain ⟨hv, _, hku'⟩ := toAlgCircuit_kind_lit h hgu
    rw [hku'] at hku; cases hku; simp
  | prod l r =>
    obtain ⟨_, _, hku'⟩ := toAlgCircuit_kind_prod h hgu
    rw [hku'] at hku; cases hku
  | sum cs =>
    obtain ⟨_, _, _, hku'⟩ := toAlgCircuit_kind_sum h hgu
    rw [hku'] at hku; cases hku

/-- `scope` of a literal gate in `BoolCircuitDAG.toAlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_scope_lit {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) {u : Fin gates.length}
    {v : ℕ} {b : Bool} (hgu : gates.get u = .lit v b) (hv : v < numVars) :
    (BoolCircuitDAG.toAlgCircuit numVars gates h).scope u = {⟨v, hv⟩} := by
  obtain ⟨hv', _, hk⟩ := toAlgCircuit_kind_lit h hgu
  rw [AlgCircuit.scope_input _ hk]

/-- `eval` of a literal gate in `BoolCircuitDAG.toAlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_eval_lit {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) {u : Fin gates.length}
    {v : ℕ} {b : Bool} (hgu : gates.get u = .lit v b) (hv : v < numVars)
    (x : Fin numVars → Bool) :
    (BoolCircuitDAG.toAlgCircuit numVars gates h).eval u x =
      if x ⟨v, hv⟩ = b then 1 else 0 := by
  obtain ⟨hv', _, hk⟩ := toAlgCircuit_kind_lit h hgu
  rw [AlgCircuit.eval_input _ hk]

/-- `scope` of a product gate in `BoolCircuitDAG.toAlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_scope_prod {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) {u : Fin gates.length}
    {l r : ℕ} (hgu : gates.get u = .prod l r)
    (hl : l < gates.length) (hr : r < gates.length) :
    (BoolCircuitDAG.toAlgCircuit numVars gates h).scope u =
      (BoolCircuitDAG.toAlgCircuit numVars gates h).scope ⟨l, hl⟩ ∪
        (BoolCircuitDAG.toAlgCircuit numVars gates h).scope ⟨r, hr⟩ := by
  obtain ⟨hl', hr', hk⟩ := toAlgCircuit_kind_prod h hgu
  rw [AlgCircuit.scope_prod _ hk]

/-- `eval` of a product gate in `BoolCircuitDAG.toAlgCircuit`. -/
theorem BoolCircuitDAG.toAlgCircuit_eval_prod {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) {u : Fin gates.length}
    {l r : ℕ} (hgu : gates.get u = .prod l r)
    (hl : l < gates.length) (hr : r < gates.length) (x : Fin numVars → Bool) :
    (BoolCircuitDAG.toAlgCircuit numVars gates h).eval u x =
      (BoolCircuitDAG.toAlgCircuit numVars gates h).eval ⟨l, hl⟩ x *
        (BoolCircuitDAG.toAlgCircuit numVars gates h).eval ⟨r, hr⟩ x := by
  obtain ⟨hl', hr', hk⟩ := toAlgCircuit_kind_prod h hgu
  rw [AlgCircuit.eval_prod _ hk]

/-- `root` of `BoolCircuitDAG.toAlgCircuit` is the last gate `gates.length - 1`. -/
theorem BoolCircuitDAG.toAlgCircuit_root_val {numVars : ℕ} {gates : List BoolGate}
    (h : BoolCircuitDAG.IsWellFormed numVars gates) :
    (BoolCircuitDAG.toAlgCircuit numVars gates h).root.1 = gates.length - 1 := by
  unfold toAlgCircuit; rfl

/-- Length of `flatMap` when every block has constant length `k`. -/
theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb), List.length_cons]
    ring

/-- Indexing into `flatMap` when every block has constant length `k > 0`. -/
theorem getElem_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hk : 0 < k) (hf : ∀ a ∈ l, (f a).length = k) (idx : ℕ)
    (hidx : idx < (l.flatMap f).length) :
    (l.flatMap f)[idx] =
      (f (l[idx / k]'(by
        rw [length_flatMap_const l f k hf] at hidx
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))))[idx % k]'(by
          rw [hf _ (List.getElem_mem _)]; exact Nat.mod_lt idx hk) := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a l ih =>
    have hfa : (f a).length = k := hf a (List.mem_cons_self ..)
    have hfl : ∀ b ∈ l, (f b).length = k := fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
    simp only [List.flatMap_cons]
    by_cases hlt : idx < k
    · have hdiv : idx / k = 0 := Nat.div_eq_of_lt hlt
      have hmod : idx % k = idx := Nat.mod_eq_of_lt hlt
      rw [List.getElem_append_left (by omega)]
      simp only [hdiv, hmod, List.getElem_cons_zero]
    · have hge : k ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by omega)]
      have hsub : idx - (f a).length = idx - k := by rw [hfa]
      have hlen' : idx - k < (l.flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append, hfa] at hidx
        omega
      have hrec := ih hfl (idx - k) hlen'
      have hdiv' : idx / k = (idx - k) / k + 1 := by
        have h1 : idx = (idx - k) + k := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [h1]
        exact Nat.add_div_right (idx - k) hk
      have hmod' : idx % k = (idx - k) % k := by
        have h1 : idx = (idx - k) + k := (Nat.sub_add_cancel hge).symm
        conv_lhs => rw [h1]
        exact Nat.add_mod_right (idx - k) k
      simp only [hsub, hrec, hdiv', hmod', List.getElem_cons_succ]

end Papers.arxiv_2412_05481
