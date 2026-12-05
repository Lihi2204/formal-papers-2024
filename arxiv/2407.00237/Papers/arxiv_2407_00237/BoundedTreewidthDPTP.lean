module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.SeparatorProfileDefs
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import Papers.arxiv_2407_00237.SeparatorProfileComplete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Section 3.2 (Part 1a): Polynomial-Time `3-DPTP` Decision on Bounded-Treewidth Digraphs

Formalizes the polynomial-time decision half of `Lemma lem:3dpp` (Part 1, `main.tex:1008-1021`
and Appendix `app:3dpp_btw`, `main.tex:1639-1728`): for every fixed treewidth bound `w : ℕ`, the
separator profile dynamic program `decideThreeDPTP w` is computable in polynomial time
(`Turing.MultiTapeTM.ComputableInPolyTime`), placing the bounded-treewidth `3-DPTP` decision
language in `Cslib.Complexity.P`.

## Main definitions

* `Papers.arxiv_2407_00237.ThreeDPTPInstance`: adjacency-matrix `3-DPTP` instance on `Fin n`.
* `Papers.arxiv_2407_00237.encThreeDPTP`: injective binary encoding of `ThreeDPTPInstance`.
* `Papers.arxiv_2407_00237.BoundedTWThreeDPTPInstance`,
  `Papers.arxiv_2407_00237.encBoundedTWThreeDPTP`,
  `Papers.arxiv_2407_00237.boundedTWThreeDPTPLang`: treewidth-`≤ w` subtype and language.
* `Papers.arxiv_2407_00237.decideThreeDPTPInst`: executable decider on `ThreeDPTPInstance`.

## Main results

* `Papers.arxiv_2407_00237.computableInPolyTime_decideThreeDPTP`: for every fixed `w : ℕ`,
  `decideThreeDPTPInst w` is `ComputableInPolyTime`.
* `Papers.arxiv_2407_00237.lem_3dpp_btw_decision_mem_P`:
  `boundedTWThreeDPTPLang w ∈ Cslib.Complexity.P (encBoundedTWThreeDPTP w)`.
-/

public section

namespace Papers.arxiv_2407_00237

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

section BoundedTreewidthDPTP

/-! ### 1. Instance structure and encodings -/

/-- An explicit `3-DPTP` decision/search instance on `Fin n` given by a flattened `n × n` adjacency
bit-table, four terminal indices `(v₁, v₂, v₃, v₄)`, and target parity bit `parity`. -/
@[ext]
structure ThreeDPTPInstance where
  /-- Number of vertices `n`. -/
  n : ℕ
  /-- Flattened `n × n` row-major adjacency matrix (`adj.getD (u * n + v) false`). -/
  adj : List Bool
  /-- First terminal index `v₁`. -/
  v₁ : ℕ
  /-- Second terminal index `v₂`. -/
  v₂ : ℕ
  /-- Third terminal index `v₃`. -/
  v₃ : ℕ
  /-- Fourth terminal index `v₄`. -/
  v₄ : ℕ
  /-- Target parity (`false` for even / `0`, `true` for odd / `1`). -/
  parity : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Underlying `Digraph (Fin inst.n)` represented by a `ThreeDPTPInstance`. -/
@[expose] def ThreeDPTPInstance.toDigraph (inst : ThreeDPTPInstance) : Digraph (Fin inst.n) :=
  digraphOfBits inst.n inst.adj

theorem ThreeDPTPInstance.toDigraph_adj (inst : ThreeDPTPInstance) (u v : Fin inst.n) :
    inst.toDigraph.Adj u v ↔ inst.adj.getD (u.val * inst.n + v.val) false = true := Iff.rfl

/-- Tuple representation of `ThreeDPTPInstance` for binary encoding. -/
@[expose] def packThreeDPTP (inst : ThreeDPTPInstance) :
    ((ℕ × List Bool) × ((ℕ × ℕ) × (ℕ × ℕ))) × Bool :=
  (((inst.n, inst.adj), ((inst.v₁, inst.v₂), (inst.v₃, inst.v₄))), inst.parity)

/-- Standard binary encoding on the packed tuple representation of `ThreeDPTPInstance`. -/
@[expose] def encRawThreeDPTP : (((ℕ × List Bool) × ((ℕ × ℕ) × (ℕ × ℕ))) × Bool) ↪ List Bool :=
  encPair
    (encPair (encPair encUnary encBits)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))
    encBool

theorem packThreeDPTP_injective : Function.Injective packThreeDPTP := by
  intro a b h
  simp only [packThreeDPTP, Prod.mk.injEq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, h7⟩
  exact ThreeDPTPInstance.ext h1 h2 h3 h4 h5 h6 h7

/-- Injective binary encoding of `ThreeDPTPInstance`. -/
@[expose] def encThreeDPTP : ThreeDPTPInstance ↪ List Bool :=
  ⟨fun inst ↦ encRawThreeDPTP (packThreeDPTP inst),
    encRawThreeDPTP.injective.comp packThreeDPTP_injective⟩

/-- Subtype of `3-DPTP` instances whose underlying undirected graph has treewidth at most `w`. -/
@[expose] def BoundedTWThreeDPTPInstance (w : ℕ) : Type :=
  {inst : ThreeDPTPInstance // (underlyingGraph inst.toDigraph).HasTreewidthLe w}

/-- Encoding of `BoundedTWThreeDPTPInstance w` inherited from `encThreeDPTP`. -/
@[expose] def encBoundedTWThreeDPTP (w : ℕ) : BoundedTWThreeDPTPInstance w ↪ List Bool :=
  (Function.Embedding.subtype _).trans encThreeDPTP

/-- Decision language for `3-DPTP` on treewidth-`≤ w` instances. -/
@[expose] def boundedTWThreeDPTPLang (w : ℕ) : Set (BoundedTWThreeDPTPInstance w) :=
  {x | ∃ (hv₁ : x.1.v₁ < x.1.n) (hv₂ : x.1.v₂ < x.1.n)
         (hv₃ : x.1.v₃ < x.1.n) (hv₄ : x.1.v₄ < x.1.n),
      HasThreeDPTP x.1.toDigraph ⟨x.1.v₁, hv₁⟩ ⟨x.1.v₂, hv₂⟩ ⟨x.1.v₃, hv₃⟩ ⟨x.1.v₄, hv₄⟩
        (if x.1.parity then 1 else 0)}

/-- Executable `3-DPTP` decider on `ThreeDPTPInstance`. -/
@[expose] def decideThreeDPTPInst (w : ℕ) (inst : ThreeDPTPInstance) : Bool :=
  decideThreeDPTP w inst.n inst.adj inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity

theorem decideThreeDPTPInst_eq (w : ℕ) (inst : ThreeDPTPInstance) :
    decideThreeDPTPInst w inst =
      decideThreeDPTP w inst.n inst.adj inst.v₁ inst.v₂ inst.v₃ inst.v₄ inst.parity := rfl

/-! ### 2. Projection and constructor polynomial-time certificates -/

private theorem cpt_packThreeDPTP :
    ComputableInPolyTime packThreeDPTP encThreeDPTP encRawThreeDPTP :=
  of_eq fun _ ↦ rfl

/-- Constructing a `ThreeDPTPInstance` from its fields is polynomial time. -/
theorem encThreeDPTP_mk {γ : Type} {enc : γ ↪ List Bool}
    {n v₁ v₂ v₃ v₄ : γ → ℕ} {adj : γ → List Bool} {parity : γ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hadj : ComputableInPolyTime adj enc encBits)
    (hv₁ : ComputableInPolyTime v₁ enc encUnary)
    (hv₂ : ComputableInPolyTime v₂ enc encUnary)
    (hv₃ : ComputableInPolyTime v₃ enc encUnary)
    (hv₄ : ComputableInPolyTime v₄ enc encUnary)
    (hpar : ComputableInPolyTime parity enc encBool) :
    ComputableInPolyTime
      (fun x ↦ ({ n := n x, adj := adj x, v₁ := v₁ x, v₂ := v₂ x,
                  v₃ := v₃ x, v₄ := v₄ x, parity := parity x } : ThreeDPTPInstance))
      enc encThreeDPTP :=
  ((((hn.prod hadj).prod ((hv₁.prod hv₂).prod (hv₃.prod hv₄))).prod hpar)).of_enc_eq fun _ ↦ rfl

/-- Projecting `ThreeDPTPInstance.n` is polynomial time. -/
theorem encThreeDPTP_n :
    ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.n) encThreeDPTP encUnary :=
  cpt_packThreeDPTP.fst'.fst'.fst'

/-- Projecting `ThreeDPTPInstance.adj` is polynomial time. -/
theorem encThreeDPTP_adj :
    ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.adj) encThreeDPTP encBits :=
  cpt_packThreeDPTP.fst'.fst'.snd'

/-- Projecting `ThreeDPTPInstance.v₁` is polynomial time. -/
theorem encThreeDPTP_v₁ :
    ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.v₁) encThreeDPTP encUnary :=
  cpt_packThreeDPTP.fst'.snd'.fst'.fst'

/-- Projecting `ThreeDPTPInstance.v₂` is polynomial time. -/
theorem encThreeDPTP_v₂ :
    ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.v₂) encThreeDPTP encUnary :=
  cpt_packThreeDPTP.fst'.snd'.fst'.snd'

/-- Projecting `ThreeDPTPInstance.v₃` is polynomial time. -/
theorem encThreeDPTP_v₃ :
    ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.v₃) encThreeDPTP encUnary :=
  cpt_packThreeDPTP.fst'.snd'.snd'.fst'

/-- Projecting `ThreeDPTPInstance.v₄` is polynomial time. -/
theorem encThreeDPTP_v₄ :
    ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.v₄) encThreeDPTP encUnary :=
  cpt_packThreeDPTP.fst'.snd'.snd'.snd'

/-- Projecting `ThreeDPTPInstance.parity` is polynomial time. -/
theorem encThreeDPTP_parity :
    ComputableInPolyTime (fun x : ThreeDPTPInstance ↦ x.parity) encThreeDPTP encBool :=
  cpt_packThreeDPTP.snd'

/-! ### 3. Direct compositional polytime combinators (zero backtracking) -/

private theorem p_n {γ : Type} {enc : γ ↪ List Bool} {inst : γ → ThreeDPTPInstance}
    (h : ComputableInPolyTime inst enc encThreeDPTP) :
    ComputableInPolyTime (fun x ↦ (inst x).n) enc encUnary := encThreeDPTP_n.comp h

private theorem p_adj {γ : Type} {enc : γ ↪ List Bool} {inst : γ → ThreeDPTPInstance}
    (h : ComputableInPolyTime inst enc encThreeDPTP) :
    ComputableInPolyTime (fun x ↦ (inst x).adj) enc encBits := encThreeDPTP_adj.comp h

private theorem p_v₁ {γ : Type} {enc : γ ↪ List Bool} {inst : γ → ThreeDPTPInstance}
    (h : ComputableInPolyTime inst enc encThreeDPTP) :
    ComputableInPolyTime (fun x ↦ (inst x).v₁) enc encUnary := encThreeDPTP_v₁.comp h

private theorem p_v₂ {γ : Type} {enc : γ ↪ List Bool} {inst : γ → ThreeDPTPInstance}
    (h : ComputableInPolyTime inst enc encThreeDPTP) :
    ComputableInPolyTime (fun x ↦ (inst x).v₂) enc encUnary := encThreeDPTP_v₂.comp h

private theorem p_v₃ {γ : Type} {enc : γ ↪ List Bool} {inst : γ → ThreeDPTPInstance}
    (h : ComputableInPolyTime inst enc encThreeDPTP) :
    ComputableInPolyTime (fun x ↦ (inst x).v₃) enc encUnary := encThreeDPTP_v₃.comp h

private theorem p_v₄ {γ : Type} {enc : γ ↪ List Bool} {inst : γ → ThreeDPTPInstance}
    (h : ComputableInPolyTime inst enc encThreeDPTP) :
    ComputableInPolyTime (fun x ↦ (inst x).v₄) enc encUnary := encThreeDPTP_v₄.comp h

private theorem p_par {γ : Type} {enc : γ ↪ List Bool} {inst : γ → ThreeDPTPInstance}
    (h : ComputableInPolyTime inst enc encThreeDPTP) :
    ComputableInPolyTime (fun x ↦ (inst x).parity) enc encBool := encThreeDPTP_parity.comp h

private theorem p_and {γ : Type} {enc : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x && g x) enc encBool := bool_and.comp (hf.prod hg)

private theorem p_or {γ : Type} {enc : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ f x || g x) enc encBool := bool_or.comp (hf.prod hg)

private theorem p_not {γ : Type} {enc : γ ↪ List Bool} {f : γ → Bool}
    (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x ↦ !f x) enc encBool := bool_not.comp hf

private theorem p_xor {γ : Type} {enc : γ ↪ List Bool} {f g : γ → Bool}
    (hf : ComputableInPolyTime f enc encBool) (hg : ComputableInPolyTime g enc encBool) :
    ComputableInPolyTime (fun x ↦ xor (f x) (g x)) enc encBool :=
  (of_finite (fun p : Bool × Bool ↦ xor p.1 p.2)).comp (hf.prod hg)

private theorem p_lt {γ : Type} {enc : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) (hg : ComputableInPolyTime g enc encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x < g x)) enc encBool := unary_lt.comp (hf.prod hg)

private theorem p_pow {γ : Type} {enc : γ ↪ List Bool} (d : ℕ) {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ f x ^ d) enc encUnary := (unary_pow d).comp hf

private theorem p_range {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (f x)) enc (encList encUnary) := range.comp hf

private theorem p_ite_prop {γ β : Type} {enc : γ ↪ List Bool} {encB : β ↪ List Bool}
    {P : γ → Prop} [∀ x, Decidable (P x)] {f g : γ → β}
    (hP : ComputableInPolyTime (fun x ↦ decide (P x)) enc encBool)
    (hf : ComputableInPolyTime f enc encB) (hg : ComputableInPolyTime g enc encB) :
    ComputableInPolyTime (fun x ↦ if P x then f x else g x) enc encB := by
  simpa only [decide_eq_true_eq] using ite' hP hf hg

private theorem p_all {γ α : Type} {enc : γ ↪ List Bool} {encA : α ↪ List Bool}
    {list : γ → List α} {test : γ → α → Bool}
    (hl : ComputableInPolyTime list enc (encList encA))
    (ht : ComputableInPolyTime (fun p : γ × α ↦ test p.1 p.2) (encPair enc encA) encBool) :
    ComputableInPolyTime (fun x ↦ (list x).all (test x)) enc encBool :=
  allWith ht id' hl

private theorem p_iterate_const {γ β : Type} {enc : γ ↪ List Bool} {encB : β ↪ List Bool}
    (k : ℕ) {init : γ → β} {step : γ → β → β}
    (hinit : ComputableInPolyTime init enc encB)
    (hstep : ComputableInPolyTime (fun p : γ × β ↦ step p.1 p.2) (encPair enc encB) encB) :
    ComputableInPolyTime (fun x ↦ (step x)^[k] (init x)) enc encB := by
  induction k with
  | zero => simpa using hinit
  | succ k ih =>
    simpa only [Function.iterate_succ_apply', Function.comp_def] using hstep.comp (id'.prod ih)

private theorem p_foldl_const {γ β ι : Type} {enc : γ ↪ List Bool} {encB : β ↪ List Bool}
    (l : List ι) {init : γ → β} {step : γ → β → ι → β}
    (hinit : ComputableInPolyTime init enc encB)
    (hstep : ∀ i ∈ l, ComputableInPolyTime (fun p : γ × β ↦ step p.1 p.2 i)
      (encPair enc encB) encB) :
    ComputableInPolyTime (fun x ↦ l.foldl (step x) (init x)) enc encB := by
  induction l generalizing init with
  | nil => simpa using hinit
  | cons a tl ih =>
    simp only [List.foldl_cons]
    exact ih (init := fun x ↦ step x (init x) a)
      ((hstep a List.mem_cons_self).comp (id'.prod hinit))
      (fun i hi ↦ hstep i (List.mem_cons_of_mem a hi))

private theorem range_dispatch_eq {β : Type*} (f : ℕ → β) (d : β) :
    ∀ m (i : ℕ), i < m →
      (List.range m).foldl (fun acc j ↦ if i = j then f j else acc) d = f i := by
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro i hi
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hne : i ≠ m := by omega
      simp only [hne, ↓reduceIte]
      exact ih i hlt
    · simp

/-! ### 4. Bottom-up polynomial-time certificates for `decideThreeDPTP` -/

private theorem cpt_slotVal_const {γ : Type} {enc : γ ↪ List Bool} (i : ℕ)
    {inst : γ → ThreeDPTPInstance} {code : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ slotVal (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i)
      enc encUnary := by
  rcases i with _ | _ | _ | _ | k
  · exact p_v₁ hi
  · exact p_v₂ hi
  · exact p_v₃ hi
  · exact p_v₄ hi
  · have heq : (fun x ↦ slotVal (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (k + 4)) = fun x ↦ (code x / (inst x).n ^ k) % (inst x).n :=
      funext fun x ↦ slotVal_add_four ..
    rw [heq]
    exact unary_mod' (unary_div' hc (p_pow k (p_n hi))) (p_n hi)

private def slotValCapped (w n v₁ v₂ v₃ v₄ code i : ℕ) : ℕ :=
  (List.range (w + 6)).foldl (fun acc j ↦ if i = j then slotVal n v₁ v₂ v₃ v₄ code j else acc) 0

private theorem slotValCapped_eq {w n v₁ v₂ v₃ v₄ code i : ℕ} (hi : i < w + 6) :
    slotValCapped w n v₁ v₂ v₃ v₄ code i = slotVal n v₁ v₂ v₃ v₄ code i :=
  range_dispatch_eq (slotVal n v₁ v₂ v₃ v₄ code) 0 (w + 6) i hi

private theorem cpt_slotValCapped {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code idx : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ slotValCapped w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (idx x))
      enc encUnary := by
  unfold slotValCapped
  refine p_foldl_const (List.range (w + 6)) (const 0) fun j _ ↦ ?_
  let hx := fst enc encUnary
  let hacc := snd enc encUnary
  exact p_ite_prop (decide_eq' (hidx.comp hx) (const j))
    (cpt_slotVal_const j (hi.comp hx) (hc.comp hx)) hacc

private theorem cpt_pSlotVal_const {γ : Type} {enc : γ ↪ List Bool} (w i : ℕ)
    {pid : γ → ℕ} (hp : ComputableInPolyTime pid enc encUnary) :
    ComputableInPolyTime (fun x ↦ pSlotVal w (pid x) i) enc encUnary :=
  unary_mod' ((unary_div_const ((valBase w) ^ i)).comp hp) (const (valBase w))

private def pSlotValCapped (w pid i : ℕ) : ℕ :=
  (List.range (w + 6)).foldl (fun acc j ↦ if i = j then pSlotVal w pid j else acc) 0

private theorem pSlotValCapped_eq {w pid i : ℕ} (hi : i < w + 6) :
    pSlotValCapped w pid i = pSlotVal w pid i :=
  range_dispatch_eq (pSlotVal w pid) 0 (w + 6) i hi

private theorem cpt_pSlotValCapped {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {pid idx : γ → ℕ}
    (hp : ComputableInPolyTime pid enc encUnary)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun x ↦ pSlotValCapped w (pid x) (idx x)) enc encUnary := by
  unfold pSlotValCapped
  refine p_foldl_const (List.range (w + 6)) (const 0) fun j _ ↦ ?_
  let hx := fst enc encUnary
  let hacc := snd enc encUnary
  exact p_ite_prop (decide_eq' (hidx.comp hx) (const j))
    (cpt_pSlotVal_const w j (hp.comp hx)) hacc

private theorem cpt_uAdjBits {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → ThreeDPTPInstance} {u v : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hu : ComputableInPolyTime u enc encUnary)
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime (fun x ↦ uAdjBits (inst x).n (inst x).adj (u x) (v x)) enc encBool :=
  p_and (decide_ne hu hv)
    (p_or (bitsGetDWithInput (p_adj hi) (unary_add' (unary_mul' hu (p_n hi)) hv) false)
          (bitsGetDWithInput (p_adj hi) (unary_add' (unary_mul' hv (p_n hi)) hu) false))

private theorem cpt_inSep {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code u : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ inSep w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) (u x))
      enc encBool :=
  anyConst (List.range (w + 5)) fun i _ ↦ decide_eq' (cpt_slotVal_const i hi hc) hu

private theorem cpt_isCanonSlot_const {γ : Type} {enc : γ ↪ List Bool} (i : ℕ)
    {inst : γ → ThreeDPTPInstance} {code : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ isCanonSlot (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i)
      enc encBool :=
  allConst (List.range i) fun i' _ ↦
    decide_ne (cpt_slotVal_const i' hi hc) (cpt_slotVal_const i hi hc)

private def isCanonSlotCapped (w n v₁ v₂ v₃ v₄ code i : ℕ) : Bool :=
  (List.range (w + 6)).foldl
    (fun acc j ↦ if i = j then isCanonSlot n v₁ v₂ v₃ v₄ code j else acc) false

private theorem isCanonSlotCapped_eq {w n v₁ v₂ v₃ v₄ code i : ℕ} (hi : i < w + 6) :
    isCanonSlotCapped w n v₁ v₂ v₃ v₄ code i = isCanonSlot n v₁ v₂ v₃ v₄ code i :=
  range_dispatch_eq (isCanonSlot n v₁ v₂ v₃ v₄ code) false (w + 6) i hi

private theorem cpt_isCanonSlotCapped {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code idx : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ isCanonSlotCapped w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (idx x))
      enc encBool := by
  unfold isCanonSlotCapped
  refine p_foldl_const (List.range (w + 6)) (const false) fun j _ ↦ ?_
  let hx := fst enc encBool
  let hacc := snd enc encBool
  exact p_ite_prop (decide_eq' (hidx.comp hx) (const j))
    (cpt_isCanonSlot_const j (hi.comp hx) (hc.comp hx)) hacc

private theorem cpt_canonSlot {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code u : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (u x))
      enc encUnary := by
  change ComputableInPolyTime
    (fun x ↦ (List.range (w + 5)).foldl
      (fun acc i ↦ if decide (acc = w + 5) &&
          decide (slotVal (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
            (code x) i = u x)
        then i else acc) (w + 5)) enc encUnary
  refine p_foldl_const (List.range (w + 5)) (const (w + 5)) fun i _ ↦ ?_
  let hx := fst enc encUnary
  let hacc := snd enc encUnary
  exact ite' (p_and (decide_eq' hacc (const (w + 5)))
    (decide_eq' (cpt_slotVal_const i (hi.comp hx) (hc.comp hx)) (hu.comp hx))) (const i) hacc

private theorem cpt_compStep (w : ℕ) :
    ComputableInPolyTime
      (fun p : (ThreeDPTPInstance × ℕ) × List Bool ↦
        compStep w p.1.1.n p.1.1.adj p.1.1.v₁ p.1.1.v₂ p.1.1.v₃ p.1.1.v₄ p.1.2 p.2)
      (encPair (encPair encThreeDPTP encUnary) encBits) encBits := by
  let encP := encPair (encPair encThreeDPTP encUnary) encBits
  change ComputableInPolyTime
    (fun p : (ThreeDPTPInstance × ℕ) × List Bool ↦
      (List.range p.1.1.n).map fun u ↦
        !inSep w p.1.1.n p.1.1.v₁ p.1.1.v₂ p.1.1.v₃ p.1.1.v₄ p.1.2 u &&
          (p.2.getD u false ||
            (List.range p.1.1.n).any fun x ↦
              p.2.getD x false && uAdjBits p.1.1.n p.1.1.adj x u)) encP encBits
  let hp : ComputableInPolyTime id encP encP := id'
  refine mapToBitsWithInput (p_range (p_n hp.fst'.fst')) ?_
  let h1 := fst encP encUnary
  let hu := snd encP encUnary
  let hInst := h1.fst'.fst'
  let hCode := h1.fst'.snd'
  let hMask := h1.snd'
  refine p_and (p_not (cpt_inSep w hInst hCode hu))
    (p_or (bitsGetDWithInput hMask hu false) (anyWithInput (p_range (p_n hInst)) ?_))
  let h2 := fst (encPair encP encUnary) encUnary
  let hx := snd (encPair encP encUnary) encUnary
  exact p_and (bitsGetDWithInput (hMask.comp h2) hx false)
    (cpt_uAdjBits (hInst.comp h2) hx (hu.comp h2))

private theorem cpt_compMask {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code r : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ compMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (r x))
      enc encBits := by
  have hinit : ComputableInPolyTime
      (fun x ↦ (List.range (inst x).n).map fun u ↦
        decide (u = r x) &&
          !inSep w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) u)
      enc encBits := by
    refine mapToBitsWithInput (p_range (p_n hi)) ?_
    let hx := fst enc encUnary
    let hu := snd enc encUnary
    exact p_and (decide_eq' hu (hr.comp hx)) (p_not (cpt_inSep w (hi.comp hx) (hc.comp hx) hu))
  refine iterateWith (par := fun x ↦ (inst x, code x)) (count := fun x ↦ (inst x).n)
    (step := fun q m ↦ compStep w q.1.n q.1.adj q.1.v₁ q.1.v₂ q.1.v₃ q.1.v₄ q.2 m)
    (hi.prod hc) (p_n hi) hinit (cpt_compStep w) (bound := fun x ↦ (inst x).n)
    (p_n hi).polyBounded ?_
  intro x i _
  simp only [encBits_apply]
  cases i with
  | zero => simp
  | succ i' => rw [Function.iterate_succ_apply', length_compStep]

private theorem cpt_isMinCompRep {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code r : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ isMinCompRep w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
        (inst x).v₄ (code x) (r x))
      enc encBool := by
  change ComputableInPolyTime
    (fun x ↦ !inSep w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) (r x) &&
      (List.range (r x)).all fun u ↦
        !(compMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code x) (r x)).getD u false) enc encBool
  refine p_and (p_not (cpt_inSep w hi hc hr)) (p_all (p_range hr) ?_)
  let hx := fst enc encUnary
  let hu := snd enc encUnary
  exact p_not (bitsGetDWithInput (cpt_compMask w (hi.comp hx) (hc.comp hx) (hr.comp hx)) hu false)

private theorem cpt_validChildSep {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code r code' : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hc' : ComputableInPolyTime code' enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ validChildSep w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
        (inst x).v₄ (code x) (r x) (code' x))
      enc encBool := by
  change ComputableInPolyTime
    (fun x ↦
      ((List.range (inst x).n).all fun u ↦
        !inSep w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) u ||
        !((List.range (inst x).n).any fun c ↦
          (compMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
            (code x) (r x)).getD c false && uAdjBits (inst x).n (inst x).adj u c) ||
        inSep w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code' x) u) &&
      ((List.range (inst x).n).any fun c ↦
        (compMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code x) (r x)).getD c false &&
        inSep w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code' x) c))
    enc encBool
  have hcm := cpt_compMask w hi hc hr
  refine p_and (p_all (p_range (p_n hi)) ?_) (anyWithInput (p_range (p_n hi)) ?_)
  · let hx := fst enc encUnary
    let hu := snd enc encUnary
    refine p_or (p_or (p_not (cpt_inSep w (hi.comp hx) (hc.comp hx) hu))
      (p_not (anyWithInput (p_range (p_n (hi.comp hx))) ?_)))
      (cpt_inSep w (hi.comp hx) (hc'.comp hx) hu)
    let hq := fst (encPair enc encUnary) encUnary
    let hc_v := snd (encPair enc encUnary) encUnary
    exact p_and (bitsGetDWithInput (hcm.comp (hx.comp hq)) hc_v false)
      (cpt_uAdjBits (hi.comp (hx.comp hq)) (hu.comp hq) hc_v)
  · let hx := fst enc encUnary
    let hc_v := snd enc encUnary
    exact p_and (bitsGetDWithInput (hcm.comp hx) hc_v false)
      (cpt_inSep w (hi.comp hx) (hc'.comp hx) hc_v)

private theorem cpt_isValidPid {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code pid : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hp : ComputableInPolyTime pid enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ isValidPid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (pid x))
      enc encBool := by
  have heq : ∀ x,
      isValidPid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) (pid x) =
      (decide (pid x < profileCard w) &&
        (List.range (w + 5)).all fun i ↦
          let v := pSlotVal w (pid x) i
          decide (v = 0) ||
            (isCanonSlot (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i &&
             decide ((v - 1) / 2 < w + 5) &&
             isCanonSlotCapped w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
               (code x) ((v - 1) / 2) &&
             decide (i ≠ (v - 1) / 2) &&
             (List.range (w + 5)).all fun i' ↦
               decide (i' = i) || decide (pSlotVal w (pid x) i' = 0) ||
               decide ((pSlotVal w (pid x) i' - 1) / 2 ≠ (v - 1) / 2))) := by
    intro x
    change (decide (pid x < profileCard w) &&
        (List.range (w + 5)).all fun i ↦
          let v := pSlotVal w (pid x) i
          decide (v = 0) ||
            (isCanonSlot (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i &&
             decide ((v - 1) / 2 < w + 5) &&
             isCanonSlot (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
               (code x) ((v - 1) / 2) &&
             decide (i ≠ (v - 1) / 2) &&
             (List.range (w + 5)).all fun i' ↦
               decide (i' = i) || decide (pSlotVal w (pid x) i' = 0) ||
               decide ((pSlotVal w (pid x) i' - 1) / 2 ≠ (v - 1) / 2))) = _
    congr 2
    funext i
    dsimp only
    have hvlt : (pSlotVal w (pid x) i - 1) / 2 < w + 6 := by
      have := pSlotVal_lt w (pid x) i; rw [valBase_eq] at this; omega
    rw [isCanonSlotCapped_eq hvlt]
  simp_rw [heq]
  refine p_and (p_lt hp (const (profileCard w))) (allConst (List.range (w + 5)) fun i _ ↦ ?_)
  have hv := cpt_pSlotVal_const w i hp
  have htgt := (unary_div_const 2).comp (unary_sub' hv (const 1))
  refine p_or (decide_eq' hv (const 0))
    (p_and (p_and (p_and (p_and (cpt_isCanonSlot_const i hi hc) (p_lt htgt (const (w + 5))))
      (cpt_isCanonSlotCapped w hi hc htgt)) (decide_ne (const i) htgt))
      (allConst (List.range (w + 5)) fun i' _ ↦ ?_))
  have hv' := cpt_pSlotVal_const w i' hp
  have htgt' := (unary_div_const 2).comp (unary_sub' hv' (const 1))
  exact p_or (p_or (const (decide (i' = i))) (decide_eq' hv' (const 0))) (decide_ne htgt' htgt)

private theorem cpt_isBasePid {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code pid : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hp : ComputableInPolyTime pid enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ isBasePid w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
        (inst x).v₄ (code x) (pid x))
      enc encBool := by
  have heq : ∀ x,
      isBasePid w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (pid x) =
      (isValidPid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) (pid x) &&
        (List.range (w + 5)).all fun i ↦
          let v := pSlotVal w (pid x) i
          decide (v = 0) ||
            (decide ((v - 1) % 2 = 1) &&
             (inst x).adj.getD
               (slotVal (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i *
                  (inst x).n +
                slotValCapped w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
                  (code x) ((v - 1) / 2))
               false)) := by
    intro x
    change (isValidPid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (pid x) &&
        (List.range (w + 5)).all fun i ↦
          let v := pSlotVal w (pid x) i
          decide (v = 0) ||
            (decide ((v - 1) % 2 = 1) &&
             (inst x).adj.getD
               (slotVal (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i *
                  (inst x).n +
                slotVal (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
                  (code x) ((v - 1) / 2))
               false)) = _
    congr 2
    funext i
    dsimp only
    have hvlt : (pSlotVal w (pid x) i - 1) / 2 < w + 6 := by
      have := pSlotVal_lt w (pid x) i; rw [valBase_eq] at this; omega
    rw [slotValCapped_eq hvlt]
  simp_rw [heq]
  refine p_and (cpt_isValidPid w hi hc hp) (allConst (List.range (w + 5)) fun i _ ↦ ?_)
  have hv := cpt_pSlotVal_const w i hp
  have htgt := (unary_div_const 2).comp (unary_sub' hv (const 1))
  exact p_or (decide_eq' hv (const 0))
    (p_and (decide_eq' (unary_mod' (unary_sub' hv (const 1)) (const 2)) (const 1))
      (bitsGetDWithInput (p_adj hi)
        (unary_add' (unary_mul' (cpt_slotVal_const i hi hc) (p_n hi))
          (cpt_slotValCapped w hi hc htgt)) false))

private theorem cpt_baseMask {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ baseMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x))
      enc encBits :=
  listToBits.comp (mapConst (List.range (profileCard w)) fun pid _ ↦
    cpt_isBasePid w hi hc (const pid))

private theorem cpt_mergeMasks {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {m₁ m₂ : γ → List Bool}
    (h1 : ComputableInPolyTime m₁ enc encBits)
    (h2 : ComputableInPolyTime m₂ enc encBits) :
    ComputableInPolyTime (fun x ↦ mergeMasks w (m₁ x) (m₂ x)) enc encBits := by
  change ComputableInPolyTime
    (fun x ↦ (List.range (profileCard w)).map fun pid ↦
      (List.range (profileCard w)).any fun pid₁ ↦
        (m₁ x).getD pid₁ false &&
        (List.range (profileCard w)).any fun pid₂ ↦
          (m₂ x).getD pid₂ false && canMergePid w pid₁ pid₂ &&
          decide (mergePid w pid₁ pid₂ = pid)) enc encBits
  refine listToBits.comp (mapConst (List.range (profileCard w)) fun pid _ ↦ ?_)
  refine anyConst (List.range (profileCard w)) fun pid₁ _ ↦ ?_
  refine p_and (bitsGetDWithInput h1 (const pid₁) false)
    (anyConst (List.range (profileCard w)) fun pid₂ _ ↦ ?_)
  exact p_and (p_and (bitsGetDWithInput h2 (const pid₂) false) (const (canMergePid w pid₁ pid₂)))
    (const (decide (mergePid w pid₁ pid₂ = pid)))

private def followStepCapped (w n v₁ v₂ v₃ v₄ code' code pid' startSlot : ℕ) (cm : List Bool)
    (st : (ℕ × Bool) × (Bool × Bool)) : (ℕ × Bool) × (Bool × Bool) :=
  if !st.2.2 || st.2.1 then st
  else
    let u := slotValCapped w n v₁ v₂ v₃ v₄ code' st.1.1
    if inSep w n v₁ v₂ v₃ v₄ code u then
      let j := canonSlot w n v₁ v₂ v₃ v₄ code u
      if j = startSlot then ((0, false), (true, false))
      else ((j, st.1.2), (true, true))
    else if cm.getD u false then
      let v := pSlotValCapped w pid' st.1.1
      if v = 0 then ((0, false), (true, false))
      else (((v - 1) / 2, xor st.1.2 (decide ((v - 1) % 2 = 1))), (false, true))
    else ((0, false), (true, false))

private theorem followStepCapped_iter_eq {w n v₁ v₂ v₃ v₄ code' code pid' startSlot : ℕ}
    {cm : List Bool} {st : (ℕ × Bool) × (Bool × Bool)} (hst : st.1.1 < w + 6) :
    ∀ k, (followStepCapped w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm)^[k] st =
        (followStep w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm)^[k] st ∧
      ((followStepCapped w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm)^[k] st).1.1 < w + 6 := by
  intro k
  induction k with
  | zero => exact ⟨rfl, hst⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set st' := (followStepCapped w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm)^[k] st
    have hstep :
        followStepCapped w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm st' =
          followStep w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm st' ∧
        (followStepCapped w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm st').1.1 < w + 6 := by
      unfold followStepCapped
      have hst_eq : followStep w n v₁ v₂ v₃ v₄ code' code pid' startSlot cm st' =
          if !st'.2.2 || st'.2.1 then st'
          else
            let u := slotVal n v₁ v₂ v₃ v₄ code' st'.1.1
            if inSep w n v₁ v₂ v₃ v₄ code u then
              let j := canonSlot w n v₁ v₂ v₃ v₄ code u
              if j = startSlot then ((0, false), (true, false)) else ((j, st'.1.2), (true, true))
            else if cm.getD u false then
              let v := pSlotVal w pid' st'.1.1
              if v = 0 then ((0, false), (true, false))
              else (((v - 1) / 2, xor st'.1.2 (decide ((v - 1) % 2 = 1))), (false, true))
            else ((0, false), (true, false)) := rfl
      rw [hst_eq, slotValCapped_eq ih.2, pSlotValCapped_eq ih.2]
      refine ⟨rfl, ?_⟩
      dsimp only
      split_ifs with h1 h2 h3 h4 h5
      · exact ih.2
      · dsimp only; omega
      · dsimp only; have := (canonSlot_spec_of_inSep h2).1; omega
      · dsimp only; omega
      · dsimp only; have := pSlotVal_lt w pid' st'.1.1; rw [valBase_eq] at this; omega
      · dsimp only; omega
    exact ⟨hstep.1.trans (congrArg _ ih.1), hstep.2⟩

private abbrev FollowSt := (ℕ × Bool) × (Bool × Bool)

private def encFollowSt : FollowSt ↪ List Bool :=
  encPair (encPair encUnary encBool) (encPair encBool encBool)

private def extractFollow (w : ℕ) (res : FollowSt) : ℕ :=
  if res.2.2 && res.2.1 then 1 + 2 * res.1.1 + res.1.2.toNat else valBase w

private def followSlotValCapped (w n v₁ v₂ v₃ v₄ code' code pid' i : ℕ) (cm : List Bool) : ℕ :=
  let u := slotVal n v₁ v₂ v₃ v₄ code i
  let i' := canonSlot w n v₁ v₂ v₃ v₄ code' u
  if i' = w + 5 then 0
  else
    let v₀ := pSlotValCapped w pid' i'
    if v₀ = 0 then 0
    else
      let init : FollowSt := (((v₀ - 1) / 2, decide ((v₀ - 1) % 2 = 1)), (false, true))
      extractFollow w ((followStepCapped w n v₁ v₂ v₃ v₄ code' code pid' i cm)^[w + 5] init)

private theorem followSlotVal_eq_capped (w n v₁ v₂ v₃ v₄ code' code pid' i : ℕ) (cm : List Bool) :
    followSlotVal w n v₁ v₂ v₃ v₄ code' code pid' i cm =
      followSlotValCapped w n v₁ v₂ v₃ v₄ code' code pid' i cm := by
  rw [followSlotVal_eq]
  unfold followSlotValCapped extractFollow
  dsimp only
  set u := slotVal n v₁ v₂ v₃ v₄ code i
  set i' := canonSlot w n v₁ v₂ v₃ v₄ code' u
  by_cases h1 : i' = w + 5
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    have hi'lt : i' < w + 6 := by
      by_cases hin : inSep w n v₁ v₂ v₃ v₄ code' u = true
      · have := (canonSlot_spec_of_inSep hin).1; omega
      · rw [show i' = w + 5 from canonSlot_eq_of_not_inSep (Bool.eq_false_iff.mpr hin)] at h1
        exact absurd rfl h1
    rw [pSlotValCapped_eq hi'lt]
    by_cases h2 : pSlotVal w pid' i' = 0
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      have hinit_lt : (pSlotVal w pid' i' - 1) / 2 < w + 6 := by
        have := pSlotVal_lt w pid' i'; rw [valBase_eq] at this; omega
      rw [(followStepCapped_iter_eq hinit_lt (w + 5)).1]

private theorem cpt_extractFollow (w : ℕ) :
    ComputableInPolyTime (extractFollow w) encFollowSt encUnary := by
  unfold extractFollow
  let h : ComputableInPolyTime (id : FollowSt → FollowSt) encFollowSt encFollowSt := id'
  exact ite' (p_and h.snd'.snd' h.snd'.fst')
    (unary_add' (unary_add' (const 1) (unary_mul' (const 2) h.fst'.fst'))
      (bool_toUnary.comp h.fst'.snd'))
    (const (valBase w))

private theorem cpt_followSlotVal {γ : Type} {enc : γ ↪ List Bool} (w i : ℕ)
    {inst : γ → ThreeDPTPInstance} {code' code pid' : γ → ℕ} {cm : γ → List Bool}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc' : ComputableInPolyTime code' enc encUnary)
    (hc : ComputableInPolyTime code enc encUnary)
    (hp' : ComputableInPolyTime pid' enc encUnary)
    (hcm : ComputableInPolyTime cm enc encBits) :
    ComputableInPolyTime
      (fun x ↦ followSlotVal w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code' x) (code x) (pid' x) i (cm x))
      enc encUnary := by
  have heq :
      (fun x ↦ followSlotVal w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code' x) (code x) (pid' x) i (cm x)) =
      (fun x ↦ followSlotValCapped w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code' x) (code x) (pid' x) i (cm x)) :=
    funext fun x ↦ followSlotVal_eq_capped ..
  rw [heq]
  unfold followSlotValCapped
  have hstep : ComputableInPolyTime
      (fun p : γ × FollowSt ↦
        followStepCapped w (inst p.1).n (inst p.1).v₁ (inst p.1).v₂ (inst p.1).v₃ (inst p.1).v₄
          (code' p.1) (code p.1) (pid' p.1) i (cm p.1) p.2)
      (encPair enc encFollowSt) encFollowSt := by
    unfold followStepCapped
    let hx := fst enc encFollowSt
    let hst := snd enc encFollowSt
    have hu := cpt_slotValCapped w (hi.comp hx) (hc'.comp hx) hst.fst'.fst'
    refine ite' (p_or (p_not hst.snd'.snd') hst.snd'.fst') hst ?_
    refine ite' (cpt_inSep w (hi.comp hx) (hc.comp hx) hu) ?_ ?_
    · have hj := cpt_canonSlot w (hi.comp hx) (hc.comp hx) hu
      exact p_ite_prop (decide_eq' hj (const i)) (const ((0, false), (true, false)))
        ((hj.prod hst.fst'.snd').prod (const (true, true)))
    · refine ite' (bitsGetDWithInput (hcm.comp hx) hu false) ?_
        (const ((0, false), (true, false)))
      have hv := cpt_pSlotValCapped w (hp'.comp hx) hst.fst'.fst'
      refine p_ite_prop (decide_eq' hv (const 0)) (const ((0, false), (true, false))) ?_
      have hnxt := (unary_div_const 2).comp (unary_sub' hv (const 1))
      have hq := decide_eq' (unary_mod' (unary_sub' hv (const 1)) (const 2)) (const 1)
      exact (hnxt.prod (p_xor hst.fst'.snd' hq)).prod (const (false, true))
  have hu := cpt_slotVal_const i hi hc
  have hi' := cpt_canonSlot w hi hc' hu
  have hv₀ := cpt_pSlotValCapped w hp' hi'
  have hinit : ComputableInPolyTime
      (fun x ↦
        let u := slotVal (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i
        let i' := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code' x) u
        let v₀ := pSlotValCapped w (pid' x) i'
        ((((v₀ - 1) / 2, decide ((v₀ - 1) % 2 = 1)), (false, true)) : FollowSt))
      enc encFollowSt :=
    (((unary_div_const 2).comp (unary_sub' hv₀ (const 1))).prod
      (decide_eq' (unary_mod' (unary_sub' hv₀ (const 1)) (const 2)) (const 1))).prod
      (const (false, true))
  have hres := p_iterate_const (w + 5)
    (step := fun x ↦ followStepCapped w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
      (code' x) (code x) (pid' x) i (cm x))
    hinit hstep
  exact p_ite_prop (decide_eq' hi' (const (w + 5))) (const 0)
    (p_ite_prop (decide_eq' hv₀ (const 0)) (const 0) ((cpt_extractFollow w).comp hres))

private theorem cpt_projectPidVal {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code' code pid' : γ → ℕ} {cm : γ → List Bool}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc' : ComputableInPolyTime code' enc encUnary)
    (hc : ComputableInPolyTime code enc encUnary)
    (hp' : ComputableInPolyTime pid' enc encUnary)
    (hcm : ComputableInPolyTime cm enc encBits) :
    ComputableInPolyTime
      (fun x ↦ projectPidVal w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code' x) (code x) (pid' x) (cm x))
      enc encUnary := by
  change ComputableInPolyTime
    (fun x ↦ (List.range (w + 5)).foldl
      (fun acc i ↦ acc +
        (if isCanonSlot (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄ (code x) i then
          followSlotVal w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
            (code' x) (code x) (pid' x) i (cm x)
        else 0) * (valBase w) ^ i) 0) enc encUnary
  refine p_foldl_const (List.range (w + 5)) (const 0) fun i _ ↦ ?_
  let hx := fst enc encUnary
  let hacc := snd enc encUnary
  have hd := ite' (cpt_isCanonSlot_const i (hi.comp hx) (hc.comp hx))
    (cpt_followSlotVal w i (hi.comp hx) (hc'.comp hx) (hc.comp hx) (hp'.comp hx) (hcm.comp hx))
    (const 0)
  exact unary_add' hacc (unary_mul' hd (const ((valBase w) ^ i)))

private theorem cpt_projectPidValid {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code' code pid' : γ → ℕ} {cm : γ → List Bool}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc' : ComputableInPolyTime code' enc encUnary)
    (hc : ComputableInPolyTime code enc encUnary)
    (hp' : ComputableInPolyTime pid' enc encUnary)
    (hcm : ComputableInPolyTime cm enc encBits) :
    ComputableInPolyTime
      (fun x ↦ projectPidValid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code' x) (code x) (pid' x) (cm x))
      enc encBool :=
  p_and (p_and (cpt_isValidPid w hi hc' hp')
    (allConst (List.range (w + 5)) fun i _ ↦
      p_or (p_not (cpt_isCanonSlot_const i hi hc))
        (p_lt (cpt_followSlotVal w i hi hc' hc hp' hcm) (const (valBase w)))))
    (cpt_isValidPid w hi hc (cpt_projectPidVal w hi hc' hc hp' hcm))

private theorem cpt_projectMask {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code' code : γ → ℕ} {cm m' : γ → List Bool}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc' : ComputableInPolyTime code' enc encUnary)
    (hc : ComputableInPolyTime code enc encUnary)
    (hcm : ComputableInPolyTime cm enc encBits)
    (hm' : ComputableInPolyTime m' enc encBits) :
    ComputableInPolyTime
      (fun x ↦ projectMask w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code' x) (code x) (cm x) (m' x))
      enc encBits := by
  change ComputableInPolyTime
    (fun x ↦ (List.range (profileCard w)).map fun pid ↦
      (List.range (profileCard w)).any fun pid' ↦
        (m' x).getD pid' false &&
        projectPidValid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code' x) (code x) pid' (cm x) &&
        decide (projectPidVal w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code' x) (code x) pid' (cm x) = pid)) enc encBits
  refine listToBits.comp (mapConst (List.range (profileCard w)) fun pid _ ↦ ?_)
  refine anyConst (List.range (profileCard w)) fun pid' _ ↦ ?_
  exact p_and (p_and (bitsGetDWithInput hm' (const pid') false)
    (cpt_projectPidValid w hi hc' hc (const pid') hcm))
    (decide_eq' (cpt_projectPidVal w hi hc' hc (const pid') hcm) (const pid))

private theorem cpt_tableRow {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {n code r : γ → ℕ} {table : γ → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime table enc encBits)
    (hc : ComputableInPolyTime code enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x ↦ tableRow w (n x) (table x) (code x) (r x)) enc encBits := by
  change ComputableInPolyTime
    (fun x ↦ (List.range (profileCard w)).map fun pid ↦
      (table x).getD ((code x * n x + r x) * profileCard w + pid) false) enc encBits
  refine listToBits.comp (mapConst (List.range (profileCard w)) fun pid _ ↦ ?_)
  exact bitsGetDWithInput ht
    (unary_add' (unary_mul' (unary_add' (unary_mul' hc hn) hr) (const (profileCard w)))
      (const pid)) false

private theorem cpt_combineChildren {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code r code' : γ → ℕ} {table : γ → List Bool}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (hc' : ComputableInPolyTime code' enc encUnary)
    (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime
      (fun x ↦ combineChildren w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
        (inst x).v₄ (code x) (r x) (code' x) (table x))
      enc encBits := by
  change ComputableInPolyTime
    (fun x ↦ (List.range (inst x).n).foldl
      (fun acc r' ↦
        if (compMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
            (code x) (r x)).getD r' false &&
            isMinCompRep w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
              (inst x).v₄ (code' x) r' then
          mergeMasks w acc (tableRow w (inst x).n (table x) (code' x) r')
        else acc)
      (baseMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code' x))) enc encBits
  have hcm := cpt_compMask w hi hc hr
  refine foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encBits) id' (p_range (p_n hi)) (cpt_baseMask w hi hc') ?_
    (growth := fun _ ↦ profileCard w) (.const (profileCard w)) ?_
  · let hp := fst (encPair enc encBits) encUnary
    let hx := hp.fst'
    let hacc := hp.snd'
    let hr' := snd (encPair enc encBits) encUnary
    exact ite' (p_and (bitsGetDWithInput (hcm.comp hx) hr' false)
      (cpt_isMinCompRep w (hi.comp hx) (hc'.comp hx) hr'))
      (cpt_mergeMasks w hacc
        (cpt_tableRow w (p_n (hi.comp hx)) (ht.comp hx) (hc'.comp hx) hr'))
      hacc
  · intro _ state _ _
    simp only [encBits_apply]
    split_ifs <;> simp [length_mergeMasks]

private theorem cpt_stepRow {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code r : γ → ℕ} {table : γ → List Bool}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary)
    (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime
      (fun x ↦ stepRow w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (r x) (table x))
      enc encBits := by
  have heq : (fun x ↦ stepRow w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
      (inst x).v₄ (code x) (r x) (table x)) =
    (fun x ↦
      let cm := compMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
        (inst x).v₄ (code x) (r x)
      let bm := baseMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
        (inst x).v₄ (code x)
      let cur := tableRow w (inst x).n (table x) (code x) (r x)
      (List.range ((inst x).n ^ (w + 1))).foldl
        (fun acc code' ↦
          if validChildSep w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃
              (inst x).v₄ (code x) (r x) code' then
            let combined := combineChildren w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂
              (inst x).v₃ (inst x).v₄ (code x) (r x) code' (table x)
            let proj := projectMask w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
              code' (code x) cm combined
            let merged := mergeMasks w bm proj
            (List.range (profileCard w)).map fun pid ↦ acc.getD pid false || merged.getD pid false
          else acc)
        ((List.range (profileCard w)).map fun pid ↦ cur.getD pid false || bm.getD pid false)) :=
    funext fun x ↦ stepRow_eq_foldl ..
  rw [heq]
  dsimp only
  have hcm := cpt_compMask w hi hc hr
  have hbm := cpt_baseMask w hi hc
  have hcur := cpt_tableRow w (p_n hi) ht hc hr
  have hinit : ComputableInPolyTime
      (fun x ↦ (List.range (profileCard w)).map fun pid ↦
        (tableRow w (inst x).n (table x) (code x) (r x)).getD pid false ||
        (baseMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code x)).getD pid false)
      enc encBits :=
    listToBits.comp (mapConst (List.range (profileCard w)) fun pid _ ↦
      p_or (bitsGetDWithInput hcur (const pid) false) (bitsGetDWithInput hbm (const pid) false))
  refine foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encBits) id' (p_range (p_pow (w + 1) (p_n hi))) hinit ?_
    (growth := fun _ ↦ profileCard w) (.const (profileCard w)) ?_
  · let hp := fst (encPair enc encBits) encUnary
    let hx := hp.fst'
    let hacc := hp.snd'
    let hc' := snd (encPair enc encBits) encUnary
    have hcomb := cpt_combineChildren w (hi.comp hx) (hc.comp hx) (hr.comp hx) hc' (ht.comp hx)
    have hproj := cpt_projectMask w (hi.comp hx) hc' (hc.comp hx) (hcm.comp hx) hcomb
    have hmerged := cpt_mergeMasks w (hbm.comp hx) hproj
    refine ite' (cpt_validChildSep w (hi.comp hx) (hc.comp hx) (hr.comp hx) hc') ?_ hacc
    exact listToBits.comp (mapConst (List.range (profileCard w)) fun pid _ ↦
      p_or (bitsGetDWithInput hacc (const pid) false)
        (bitsGetDWithInput hmerged (const pid) false))
  · intro _ state _ _
    simp only [encBits_apply]
    split_ifs <;> simp

private theorem cpt_initTable (w : ℕ) :
    ComputableInPolyTime
      (fun x : ThreeDPTPInstance ↦ initTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄)
      encThreeDPTP encBits := by
  change ComputableInPolyTime
    (fun x : ThreeDPTPInstance ↦
      (List.range (x.n ^ (w + 1) * x.n * profileCard w)).map fun idx ↦
        isBasePid w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ (idx / (x.n * profileCard w))
          (idx % profileCard w)) encThreeDPTP encBits
  have hlen := unary_mul' (unary_mul' (p_pow (w + 1) encThreeDPTP_n) encThreeDPTP_n)
    (const (profileCard w))
  refine mapToBitsWithInput (p_range hlen) ?_
  let hx := fst encThreeDPTP encUnary
  let hidx := snd encThreeDPTP encUnary
  have hcode := unary_div' hidx (unary_mul' (p_n hx) (const (profileCard w)))
  have hpid := unary_mod' hidx (const (profileCard w))
  exact cpt_isBasePid w hx hcode hpid

private theorem cpt_stepTable (w : ℕ) :
    ComputableInPolyTime
      (fun p : ThreeDPTPInstance × List Bool ↦
        stepTable w p.1.n p.1.adj p.1.v₁ p.1.v₂ p.1.v₃ p.1.v₄ p.2)
      (encPair encThreeDPTP encBits) encBits := by
  let encP := encPair encThreeDPTP encBits
  change ComputableInPolyTime
    (fun p : ThreeDPTPInstance × List Bool ↦
      (List.range (p.1.n ^ (w + 1) * p.1.n * profileCard w)).map fun idx ↦
        let cell := idx / profileCard w
        (stepRow w p.1.n p.1.adj p.1.v₁ p.1.v₂ p.1.v₃ p.1.v₄ (cell / p.1.n) (cell % p.1.n)
          p.2).getD (idx % profileCard w) false) encP encBits
  let hx0 := fst encThreeDPTP encBits
  have hlen := unary_mul' (unary_mul' (p_pow (w + 1) (p_n hx0)) (p_n hx0))
    (const (profileCard w))
  refine mapToBitsWithInput (p_range hlen) ?_
  let hp := fst encP encUnary
  let hidx := snd encP encUnary
  have hcell := unary_div' hidx (const (profileCard w))
  have hcode := unary_div' hcell (p_n hp.fst')
  have hr := unary_mod' hcell (p_n hp.fst')
  have hpid := unary_mod' hidx (const (profileCard w))
  exact bitsGetDWithInput (cpt_stepRow w hp.fst' hcode hr hp.snd') hpid false

private theorem cpt_finalTable (w : ℕ) :
    ComputableInPolyTime
      (fun x : ThreeDPTPInstance ↦ finalTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄)
      encThreeDPTP encBits := by
  have heq : (fun x : ThreeDPTPInstance ↦ finalTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄) =
      fun x : ThreeDPTPInstance ↦
        (stepTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄)^[x.n]
          (initTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄) :=
    funext fun x ↦ finalTable_eq_iterate ..
  rw [heq]
  have hbound : ComputableInPolyTime
      (fun x : ThreeDPTPInstance ↦ x.n ^ (w + 1) * x.n * profileCard w)
      encThreeDPTP encUnary :=
    unary_mul' (unary_mul' (p_pow (w + 1) encThreeDPTP_n) encThreeDPTP_n)
      (const (profileCard w))
  exact iterateWith (α := ThreeDPTPInstance) (β := List Bool) (π := ThreeDPTPInstance)
    (encIn := encThreeDPTP) (encState := encBits) (encPar := encThreeDPTP)
    (par := fun x : ThreeDPTPInstance ↦ x) (count := fun x : ThreeDPTPInstance ↦ x.n)
    (init := fun x : ThreeDPTPInstance ↦ initTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄)
    (step := fun x : ThreeDPTPInstance ↦ stepTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄)
    id' encThreeDPTP_n (cpt_initTable w) (cpt_stepTable w)
    (bound := fun x ↦ x.n ^ (w + 1) * x.n * profileCard w) hbound.polyBounded fun x i _ ↦ by
      simp only [encBits_apply]
      cases i with
      | zero => rw [Function.iterate_zero_apply, length_initTable]
      | succ i' => rw [Function.iterate_succ_apply', length_stepTable]

private def acceptStepCapped (w pid i₁ i₂ i₃ i₄ : ℕ)
    (st : ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool)) :
    ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool) :=
  if !st.2.2 || st.2.1 then st
  else
    let v := pSlotValCapped w pid st.1.1.1
    if v = 0 then (((0, false), (false, false)), (true, false))
    else
      let nxt := (v - 1) / 2
      let q := decide ((v - 1) % 2 = 1)
      let par' := xor st.1.1.2 q
      let seen2' := st.1.2.1 || decide (nxt = i₂)
      let seen3' := st.1.2.2 || (st.1.2.1 && decide (nxt = i₃))
      let ok' := st.2.2 && decide (nxt ≠ i₁) && (st.1.2.1 || decide (nxt ≠ i₃))
      let reached4' := decide (nxt = i₄)
      (((nxt, par'), (seen2', seen3')), (reached4', ok'))

private theorem acceptStepCapped_iter_eq {w pid i₁ i₂ i₃ i₄ : ℕ}
    {st : ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool)} (hst : st.1.1.1 < w + 6) :
    ∀ k, (acceptStepCapped w pid i₁ i₂ i₃ i₄)^[k] st =
        (acceptStep w pid i₁ i₂ i₃ i₄)^[k] st ∧
      ((acceptStepCapped w pid i₁ i₂ i₃ i₄)^[k] st).1.1.1 < w + 6 := by
  intro k
  induction k with
  | zero => exact ⟨rfl, hst⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set st' := (acceptStepCapped w pid i₁ i₂ i₃ i₄)^[k] st
    have hstep :
        acceptStepCapped w pid i₁ i₂ i₃ i₄ st' = acceptStep w pid i₁ i₂ i₃ i₄ st' ∧
        (acceptStepCapped w pid i₁ i₂ i₃ i₄ st').1.1.1 < w + 6 := by
      unfold acceptStepCapped
      have hst_eq : acceptStep w pid i₁ i₂ i₃ i₄ st' =
          if !st'.2.2 || st'.2.1 then st'
          else
            let v := pSlotVal w pid st'.1.1.1
            if v = 0 then (((0, false), (false, false)), (true, false))
            else
              let nxt := (v - 1) / 2
              let q := decide ((v - 1) % 2 = 1)
              let par' := xor st'.1.1.2 q
              let seen2' := st'.1.2.1 || decide (nxt = i₂)
              let seen3' := st'.1.2.2 || (st'.1.2.1 && decide (nxt = i₃))
              let ok' := st'.2.2 && decide (nxt ≠ i₁) && (st'.1.2.1 || decide (nxt ≠ i₃))
              let reached4' := decide (nxt = i₄)
              (((nxt, par'), (seen2', seen3')), (reached4', ok')) := rfl
      rw [hst_eq, pSlotValCapped_eq ih.2]
      refine ⟨rfl, ?_⟩
      dsimp only
      split_ifs with h1 h2
      · exact ih.2
      · dsimp only; omega
      · dsimp only; have := pSlotVal_lt w pid st'.1.1.1; rw [valBase_eq] at this; omega
    exact ⟨hstep.1.trans (congrArg _ ih.1), hstep.2⟩

private abbrev AcceptSt := ((ℕ × Bool) × (Bool × Bool)) × (Bool × Bool)

private def encAcceptSt : AcceptSt ↪ List Bool :=
  encPair (encPair (encPair encUnary encBool) (encPair encBool encBool)) (encPair encBool encBool)

private def extractAccept (res : AcceptSt) (p : Bool) : Bool :=
  res.2.2 && res.2.1 && res.1.2.1 && res.1.2.2 && decide (res.1.1.2 = p)

private def acceptsPidCapped (w n v₁ v₂ v₃ v₄ : ℕ) (p : Bool) (code pid : ℕ) : Bool :=
  let i₁ := canonSlot w n v₁ v₂ v₃ v₄ code v₁
  let i₂ := canonSlot w n v₁ v₂ v₃ v₄ code v₂
  let i₃ := canonSlot w n v₁ v₂ v₃ v₄ code v₃
  let i₄ := canonSlot w n v₁ v₂ v₃ v₄ code v₄
  isValidPid w n v₁ v₂ v₃ v₄ code pid &&
  decide (i₂ ≠ i₃) &&
  let init : AcceptSt := (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃)))
  extractAccept ((acceptStepCapped w pid i₁ i₂ i₃ i₄)^[w + 5] init) p

private theorem acceptsPid_eq_capped (w n v₁ v₂ v₃ v₄ : ℕ) (p : Bool) (code pid : ℕ) :
    acceptsPid w n v₁ v₂ v₃ v₄ p code pid = acceptsPidCapped w n v₁ v₂ v₃ v₄ p code pid := by
  unfold acceptsPidCapped extractAccept
  dsimp only
  have hi1 : canonSlot w n v₁ v₂ v₃ v₄ code v₁ < w + 6 := by
    have hin : inSep w n v₁ v₂ v₃ v₄ code v₁ = true := inSep_eq_true_iff.mpr ⟨0, by omega, rfl⟩
    have := (canonSlot_spec_of_inSep hin).1; omega
  let i₁ := canonSlot w n v₁ v₂ v₃ v₄ code v₁
  let i₂ := canonSlot w n v₁ v₂ v₃ v₄ code v₂
  let i₃ := canonSlot w n v₁ v₂ v₃ v₄ code v₃
  let i₄ := canonSlot w n v₁ v₂ v₃ v₄ code v₄
  have hiter := (acceptStepCapped_iter_eq (w := w) (pid := pid) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃)
    (i₄ := i₄) (st := (((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃))))
    hi1 (w + 5)).1
  rw [hiter]
  rfl

private theorem cpt_extractAccept :
    ComputableInPolyTime (fun q : AcceptSt × Bool ↦ extractAccept q.1 q.2)
      (encPair encAcceptSt encBool) encBool := by
  unfold extractAccept
  let hres := fst encAcceptSt encBool
  let hp := snd encAcceptSt encBool
  exact p_and (p_and (p_and (p_and hres.snd'.snd' hres.snd'.fst') hres.fst'.snd'.fst')
    hres.fst'.snd'.snd') (decide_eq' hres.fst'.fst'.snd' hp)

private theorem cpt_acceptsPid {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code pid : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (hp : ComputableInPolyTime pid enc encUnary) :
    ComputableInPolyTime
      (fun x ↦ acceptsPid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (inst x).parity (code x) (pid x))
      enc encBool := by
  have heq :
      (fun x ↦ acceptsPid w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (inst x).parity (code x) (pid x)) =
      (fun x ↦ acceptsPidCapped w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (inst x).parity (code x) (pid x)) :=
    funext fun x ↦ acceptsPid_eq_capped ..
  rw [heq]
  unfold acceptsPidCapped
  have hi₁ := cpt_canonSlot w hi hc (p_v₁ hi)
  have hi₂ := cpt_canonSlot w hi hc (p_v₂ hi)
  have hi₃ := cpt_canonSlot w hi hc (p_v₃ hi)
  have hi₄ := cpt_canonSlot w hi hc (p_v₄ hi)
  have hstep : ComputableInPolyTime
      (fun p : γ × AcceptSt ↦
        let i₁ := canonSlot w (inst p.1).n (inst p.1).v₁ (inst p.1).v₂ (inst p.1).v₃ (inst p.1).v₄
          (code p.1) (inst p.1).v₁
        let i₂ := canonSlot w (inst p.1).n (inst p.1).v₁ (inst p.1).v₂ (inst p.1).v₃ (inst p.1).v₄
          (code p.1) (inst p.1).v₂
        let i₃ := canonSlot w (inst p.1).n (inst p.1).v₁ (inst p.1).v₂ (inst p.1).v₃ (inst p.1).v₄
          (code p.1) (inst p.1).v₃
        let i₄ := canonSlot w (inst p.1).n (inst p.1).v₁ (inst p.1).v₂ (inst p.1).v₃ (inst p.1).v₄
          (code p.1) (inst p.1).v₄
        acceptStepCapped w (pid p.1) i₁ i₂ i₃ i₄ p.2)
      (encPair enc encAcceptSt) encAcceptSt := by
    unfold acceptStepCapped
    let hx := fst enc encAcceptSt
    let hst := snd enc encAcceptSt
    refine ite' (p_or (p_not hst.snd'.snd') hst.snd'.fst') hst ?_
    have hv := cpt_pSlotValCapped w (hp.comp hx) hst.fst'.fst'.fst'
    refine p_ite_prop (decide_eq' hv (const 0))
      (const (((0, false), (false, false)), (true, false))) ?_
    have hnxt := (unary_div_const 2).comp (unary_sub' hv (const 1))
    have hq := decide_eq' (unary_mod' (unary_sub' hv (const 1)) (const 2)) (const 1)
    have hpar := p_xor hst.fst'.fst'.snd' hq
    have hs2 := p_or hst.fst'.snd'.fst' (decide_eq' hnxt (hi₂.comp hx))
    have hs3 := p_or hst.fst'.snd'.snd'
      (p_and hst.fst'.snd'.fst' (decide_eq' hnxt (hi₃.comp hx)))
    have hok := p_and (p_and hst.snd'.snd' (decide_ne hnxt (hi₁.comp hx)))
      (p_or hst.fst'.snd'.fst' (decide_ne hnxt (hi₃.comp hx)))
    have hr4 := decide_eq' hnxt (hi₄.comp hx)
    exact ((hnxt.prod hpar).prod (hs2.prod hs3)).prod (hr4.prod hok)
  have hinit : ComputableInPolyTime
      (fun x ↦
        let i₁ := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code x) (inst x).v₁
        let i₂ := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code x) (inst x).v₂
        let i₃ := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
          (code x) (inst x).v₃
        ((((i₁, false), (decide (i₁ = i₂), false)), (false, decide (i₁ ≠ i₃))) : AcceptSt))
      enc encAcceptSt :=
    ((hi₁.prod (const false)).prod ((decide_eq' hi₁ hi₂).prod (const false))).prod
      ((const false).prod (decide_ne hi₁ hi₃))
  have hres := p_iterate_const (w + 5)
    (step := fun x ↦
      let i₁ := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (inst x).v₁
      let i₂ := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (inst x).v₂
      let i₃ := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (inst x).v₃
      let i₄ := canonSlot w (inst x).n (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (inst x).v₄
      acceptStepCapped w (pid x) i₁ i₂ i₃ i₄)
    hinit hstep
  exact p_and (p_and (cpt_isValidPid w hi hc hp) (decide_ne hi₂ hi₃))
    (cpt_extractAccept.comp (hres.prod (p_par hi)))

private theorem cpt_rootMask {γ : Type} {enc : γ ↪ List Bool} (w : ℕ)
    {inst : γ → ThreeDPTPInstance} {code : γ → ℕ} {table : γ → List Bool}
    (hi : ComputableInPolyTime inst enc encThreeDPTP)
    (hc : ComputableInPolyTime code enc encUnary)
    (ht : ComputableInPolyTime table enc encBits) :
    ComputableInPolyTime
      (fun x ↦ rootMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x) (table x))
      enc encBits := by
  change ComputableInPolyTime
    (fun x ↦ (List.range (inst x).n).foldl
      (fun acc r' ↦
        if isMinCompRep w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
            (code x) r' then
          mergeMasks w acc (tableRow w (inst x).n (table x) (code x) r')
        else acc)
      (baseMask w (inst x).n (inst x).adj (inst x).v₁ (inst x).v₂ (inst x).v₃ (inst x).v₄
        (code x))) enc encBits
  refine foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encBits) id' (p_range (p_n hi)) (cpt_baseMask w hi hc) ?_
    (growth := fun _ ↦ profileCard w) (.const (profileCard w)) ?_
  · let hp := fst (encPair enc encBits) encUnary
    let hx := hp.fst'
    let hacc := hp.snd'
    let hr' := snd (encPair enc encBits) encUnary
    exact ite' (cpt_isMinCompRep w (hi.comp hx) (hc.comp hx) hr')
      (cpt_mergeMasks w hacc
        (cpt_tableRow w (p_n (hi.comp hx)) (ht.comp hx) (hc.comp hx) hr'))
      hacc
  · intro _ state _ _
    simp only [encBits_apply]
    split_ifs <;> simp [length_mergeMasks]

/-- For every fixed treewidth bound `w : ℕ`, the executable `3-DPTP` decider `decideThreeDPTPInst w`
is computable in polynomial time on `ThreeDPTPInstance`. -/
theorem computableInPolyTime_decideThreeDPTP (w : ℕ) :
    ComputableInPolyTime (decideThreeDPTPInst w) encThreeDPTP encBool := by
  change ComputableInPolyTime
    (fun x : ThreeDPTPInstance ↦
      decide (x.v₁ < x.n) && decide (x.v₂ < x.n) && decide (x.v₃ < x.n) &&
      decide (x.v₄ < x.n) && decide (x.v₂ ≠ x.v₃) &&
      (List.range (x.n ^ (w + 1))).any fun code ↦
        (List.range (profileCard w)).any fun pid ↦
          (rootMask w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄ code
            (finalTable w x.n x.adj x.v₁ x.v₂ x.v₃ x.v₄)).getD pid false &&
          acceptsPid w x.n x.v₁ x.v₂ x.v₃ x.v₄ x.parity code pid)
    encThreeDPTP encBool
  have hguard := p_and (p_and (p_and (p_and (p_lt encThreeDPTP_v₁ encThreeDPTP_n)
    (p_lt encThreeDPTP_v₂ encThreeDPTP_n)) (p_lt encThreeDPTP_v₃ encThreeDPTP_n))
    (p_lt encThreeDPTP_v₄ encThreeDPTP_n)) (decide_ne encThreeDPTP_v₂ encThreeDPTP_v₃)
  refine p_and hguard (anyWithInput (p_range (p_pow (w + 1) encThreeDPTP_n)) ?_)
  let hx := fst encThreeDPTP encUnary
  let hcode := snd encThreeDPTP encUnary
  have hrm := cpt_rootMask w hx hcode ((cpt_finalTable w).comp hx)
  exact anyConst (List.range (profileCard w)) fun pid _ ↦
    p_and (bitsGetDWithInput hrm (const pid) false) (cpt_acceptsPid w hx hcode (const pid))

/-- **`Lemma lem:3dpp` (Part 1 — Bounded-treewidth `3-DPTP` is in `P`)**: for every fixed
treewidth bound `w : ℕ`, `boundedTWThreeDPTPLang w ∈ Cslib.Complexity.P`. -/
theorem lem_3dpp_btw_decision_mem_P (w : ℕ) :
    boundedTWThreeDPTPLang w ∈ Cslib.Complexity.P (encBoundedTWThreeDPTP w) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun x ↦ decideThreeDPTPInst w x.1,
    (computableInPolyTime_decideThreeDPTP w).comp (of_eq fun _ ↦ rfl), fun x ↦ ?_⟩
  exact (decideThreeDPTP_eq_true_iff x.2).symm

end BoundedTreewidthDPTP

end Papers.arxiv_2407_00237
