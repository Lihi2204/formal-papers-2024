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


public import Papers.arxiv_2407_00237.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Projection Network Definitions and Separator Decomposition

Foundational definitions and 3-clique-separator path decomposition machinery for Phase II of
`arXiv:2407.00237` (`main.tex:1079-1212`).

## Main definitions

* `Papers.arxiv_2407_00237.RealizesSnapshot`, `Papers.arxiv_2407_00237.ProjectionNetwork`,
  `Papers.arxiv_2407_00237.RealizesProjectionNetwork`,
  `Papers.arxiv_2407_00237.IsProjectionSet`.
* `Papers.arxiv_2407_00237.PathToTargetDecomp`, `Papers.arxiv_2407_00237.leftTrace`,
  `Papers.arxiv_2407_00237.prefixTo`.

## Main results

* `Papers.arxiv_2407_00237.realizesSnapshot_iff_exists_projectionNetwork`
* `Papers.arxiv_2407_00237.projNet_segment_cases`
* `Papers.arxiv_2407_00237.amalg_path_to_target_decomp`
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section ProjectionDefs

variable {V V₁ V₂ : Type*}

/-! ### 1. Potential snapshots and projection networks (`main.tex:1093-1134`) -/

/-- Canonical embedding of the three clique terminals `{0, 1, 2}` into `Fin 7`. -/
@[expose] def projTerm (i : Fin 3) : Fin 7 := ⟨i.val, by omega⟩

/-- Canonical target vertex `t` in the 7-vertex projection-network carrier `Fin 7`. -/
@[expose] def projTarget : Fin 7 := ⟨3, by decide⟩

theorem projTerm_val (i : Fin 3) : (projTerm i).val = i.val := rfl

theorem projTarget_eq : projTarget = 3 := rfl

theorem projTarget_val : projTarget.val = 3 := rfl

theorem projTerm_injective : Function.Injective projTerm :=
  fun _ _ h ↦ Fin.ext (show _ = _ from congrArg (fun x : Fin 7 ↦ x.val) h)

theorem projTarget_notMem_range : projTarget ∉ Set.range projTerm := by
  rintro ⟨i, hi⟩; have := congrArg Fin.val hi; change i.val = 3 at this; omega

/-- A digraph `G` with clique terminals `v : Fin 3 → V` and target `t : V` realizes a potential
snapshot specification `spec : SnapshotSpec` (`main.tex:1093-1104`). -/
@[expose] def RealizesSnapshot (G : Digraph V) (v : Fin 3 → V) (t : V) : SnapshotSpec → Prop
  | .type1 i p =>
      ∃ P : List V, G.IsDipath (v i) t P ∧ (∀ r : Fin 3, r ≠ i → v r ∉ P) ∧ pathParity P = p
  | .type2 i j _ p =>
      ∃ P₁ P₂ : List V, G.IsDipath (v i) (v j) P₁ ∧ G.IsDipath (v j) t P₂ ∧
        (∀ x, x ∈ P₁ → x ∈ P₂ → x = v j) ∧
        (∀ r : Fin 3, r ≠ i → r ≠ j → v r ∉ P₁ ∧ v r ∉ P₂) ∧
        pathParity P₁ + pathParity P₂ = p
  | .type3 i j k _ _ _ p =>
      HasThreeDPTP G (v i) (v j) (v k) t p
  | .type4 i j k _ _ _ p =>
      ∃ P₁ P₂ : List V, G.IsDipath (v i) (v j) P₁ ∧ G.IsDipath (v k) t P₂ ∧
        (∀ x, x ∈ P₁ → x ∈ P₂ → False) ∧ pathParity P₁ + pathParity P₂ = p

/-- A concrete projection network (`main.tex:1106-1124`) obtained from a potential snapshot witness
by replacing each terminal-to-terminal segment of parity `p` with a directed path of length
`2 - p`. -/
inductive ProjectionNetwork where
  /-- Type 1 projection network: a single path `v_i → t` of length `2 - p₁`. -/
  | type1 (i : Fin 3) (p₁ : ZMod 2)
  /-- Type 2 projection network: `v_i → v_j` (length `2 - p₁`) and `v_j → t` (length `2 - p₂`). -/
  | type2 (i j : Fin 3) (hij : i ≠ j) (p₁ p₂ : ZMod 2)
  /-- Type 3 projection network: `v_i → v_j`, `v_j → v_k`, `v_k → t` of parities `p₁, p₂, p₃`. -/
  | type3 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p₁ p₂ p₃ : ZMod 2)
  /-- Type 4 projection network: disjoint `v_i → v_j` (parity `p₁`) and `v_k → t` (parity `p₂`). -/
  | type4 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (p₁ p₂ : ZMod 2)
  deriving DecidableEq

/-- Total-parity `SnapshotSpec` associated with a `ProjectionNetwork`. -/
@[expose] def ProjectionNetwork.spec : ProjectionNetwork → SnapshotSpec
  | .type1 i p₁ => .type1 i p₁
  | .type2 i j hij p₁ p₂ => .type2 i j hij (p₁ + p₂)
  | .type3 i j k hij hjk hik p₁ p₂ p₃ => .type3 i j k hij hjk hik (p₁ + p₂ + p₃)
  | .type4 i j k hij hjk hik p₁ p₂ => .type4 i j k hij hjk hik (p₁ + p₂)

@[simp] theorem ProjectionNetwork.spec_type1 (i : Fin 3) (p₁ : ZMod 2) :
    (ProjectionNetwork.type1 i p₁).spec = .type1 i p₁ := rfl

@[simp] theorem ProjectionNetwork.spec_type2 (i j : Fin 3) (hij : i ≠ j) (p₁ p₂ : ZMod 2) :
    (ProjectionNetwork.type2 i j hij p₁ p₂).spec = .type2 i j hij (p₁ + p₂) := rfl

@[simp] theorem ProjectionNetwork.spec_type3 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (p₁ p₂ p₃ : ZMod 2) : (ProjectionNetwork.type3 i j k hij hjk hik p₁ p₂ p₃).spec =
      .type3 i j k hij hjk hik (p₁ + p₂ + p₃) := rfl

@[simp] theorem ProjectionNetwork.spec_type4 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (p₁ p₂ : ZMod 2) : (ProjectionNetwork.type4 i j k hij hjk hik p₁ p₂).spec =
      .type4 i j k hij hjk hik (p₁ + p₂) := rfl

/-- Directed adjacency relation of a single path segment from `u` to `w` of length `2 - p` (a single
arc `u → w` if `p = 1`, or a 2-arc path `u → s → w` via subdivision vertex `s` if `p = 0`). -/
@[expose] def segAdj (u w s : Fin 7) (p : ZMod 2) (x y : Fin 7) : Prop :=
  if p = 1 then x = u ∧ y = w else (x = u ∧ y = s) ∨ (x = s ∧ y = w)

/-- The canonical 7-vertex digraph of a `ProjectionNetwork`: vertices `0, 1, 2` are the clique
terminals, `3` is the target `t`, and `4, 5, 6` are dedicated subdivision vertices for the up to
three segments. -/
@[expose] def ProjectionNetwork.digraph : ProjectionNetwork → Digraph (Fin 7)
  | .type1 i p₁ =>
      ⟨fun x y ↦ segAdj (projTerm i) projTarget 6 p₁ x y⟩
  | .type2 i j _ p₁ p₂ =>
      ⟨fun x y ↦ segAdj (projTerm i) (projTerm j) 4 p₁ x y ∨
        segAdj (projTerm j) projTarget 6 p₂ x y⟩
  | .type3 i j k _ _ _ p₁ p₂ p₃ =>
      ⟨fun x y ↦ segAdj (projTerm i) (projTerm j) 4 p₁ x y ∨
        segAdj (projTerm j) (projTerm k) 5 p₂ x y ∨
        segAdj (projTerm k) projTarget 6 p₃ x y⟩
  | .type4 i j k _ _ _ p₁ p₂ =>
      ⟨fun x y ↦ segAdj (projTerm i) (projTerm j) 4 p₁ x y ∨
        segAdj (projTerm k) projTarget 6 p₂ x y⟩

/-- Realizability of a specific `ProjectionNetwork` (matching individual segment parities) by a
potential snapshot witness in `(G, v, t)` (`main.tex:1114-1118`). -/
@[expose] def RealizesProjectionNetwork (G : Digraph V) (v : Fin 3 → V) (t : V) :
    ProjectionNetwork → Prop
  | .type1 i p₁ =>
      ∃ P₁ : List V, G.IsDipath (v i) t P₁ ∧ (∀ r : Fin 3, r ≠ i → v r ∉ P₁) ∧
        pathParity P₁ = p₁
  | .type2 i j _ p₁ p₂ =>
      ∃ P₁ P₂ : List V, G.IsDipath (v i) (v j) P₁ ∧ G.IsDipath (v j) t P₂ ∧
        (∀ x, x ∈ P₁ → x ∈ P₂ → x = v j) ∧
        (∀ r : Fin 3, r ≠ i → r ≠ j → v r ∉ P₁ ∧ v r ∉ P₂) ∧
        pathParity P₁ = p₁ ∧ pathParity P₂ = p₂
  | .type3 i j k _ _ _ p₁ p₂ p₃ =>
      ∃ P₁ P₂ P₃ : List V, G.IsDipath (v i) (v j) P₁ ∧ G.IsDipath (v j) (v k) P₂ ∧
        G.IsDipath (v k) t P₃ ∧
        (∀ x, x ∈ P₁ → x ∈ P₂ → x = v j) ∧
        (∀ x, x ∈ P₂ → x ∈ P₃ → x = v k) ∧
        (∀ x, x ∈ P₁ → x ∈ P₃ → False) ∧
        pathParity P₁ = p₁ ∧ pathParity P₂ = p₂ ∧ pathParity P₃ = p₃
  | .type4 i j k _ _ _ p₁ p₂ =>
      ∃ P₁ P₂ : List V, G.IsDipath (v i) (v j) P₁ ∧ G.IsDipath (v k) t P₂ ∧
        (∀ x, x ∈ P₁ → x ∈ P₂ → False) ∧
        pathParity P₁ = p₁ ∧ pathParity P₂ = p₂

/-- A valid set of projection networks `projset(G_m)` (`main.tex:1106-1134`): every member is
realized by a witness in `G_m`, and every realizable `SnapshotSpec` is represented by at least
one member with matching total parity. -/
@[expose] def IsProjectionSet (G : Digraph V) (v : Fin 3 → V) (t : V)
    (S : Set ProjectionNetwork) : Prop :=
  (∀ N ∈ S, RealizesProjectionNetwork G v t N) ∧
  (∀ spec : SnapshotSpec, RealizesSnapshot G v t spec → ∃ N ∈ S, N.spec = spec)

/-- Realizing a `SnapshotSpec` is equivalent to realizing some `ProjectionNetwork` with that
total-parity specification. -/
theorem realizesSnapshot_iff_exists_projectionNetwork (G : Digraph V) (v : Fin 3 → V) (t : V)
    (spec : SnapshotSpec) :
    RealizesSnapshot G v t spec ↔
      ∃ N : ProjectionNetwork, N.spec = spec ∧ RealizesProjectionNetwork G v t N := by
  constructor
  · cases spec with
    | type1 i p =>
      rintro ⟨P, hP, hav, hp⟩
      exact ⟨.type1 i p, rfl, P, hP, hav, hp⟩
    | type2 i j hij p =>
      rintro ⟨P₁, P₂, h1, h2, h12, hav, hp⟩
      refine ⟨.type2 i j hij (pathParity P₁) (pathParity P₂), ?_, P₁, P₂, h1, h2, h12, hav, rfl,
        rfl⟩
      simp [ProjectionNetwork.spec, hp]
    | type3 i j k hij hjk hik p =>
      rintro ⟨P₁, P₂, P₃, h1, h2, h3, h12, h23, h13, hp⟩
      refine ⟨.type3 i j k hij hjk hik (pathParity P₁) (pathParity P₂) (pathParity P₃), ?_,
        P₁, P₂, P₃, h1, h2, h3, h12, h23, h13, rfl, rfl, rfl⟩
      simp [ProjectionNetwork.spec, hp]
    | type4 i j k hij hjk hik p =>
      rintro ⟨P₁, P₂, h1, h2, h12, hp⟩
      refine ⟨.type4 i j k hij hjk hik (pathParity P₁) (pathParity P₂), ?_,
        P₁, P₂, h1, h2, h12, rfl, rfl⟩
      simp [ProjectionNetwork.spec, hp]
  · rintro ⟨N, rfl, hN⟩
    cases N with
    | type1 i p₁ => exact hN
    | type2 i j hij p₁ p₂ =>
      obtain ⟨P₁, P₂, h1, h2, h12, hav, hp1, hp2⟩ := hN
      exact ⟨P₁, P₂, h1, h2, h12, hav, by rw [hp1, hp2]⟩
    | type3 i j k hij hjk hik p₁ p₂ p₃ =>
      obtain ⟨P₁, P₂, P₃, h1, h2, h3, h12, h23, h13, hp1, hp2, hp3⟩ := hN
      exact ⟨P₁, P₂, P₃, h1, h2, h3, h12, h23, h13, by rw [hp1, hp2, hp3]⟩
    | type4 i j k hij hjk hik p₁ p₂ =>
      obtain ⟨P₁, P₂, h1, h2, h12, hp1, hp2⟩ := hN
      exact ⟨P₁, P₂, h1, h2, h12, by rw [hp1, hp2]⟩

/-! ### 2. Canonical segment paths inside `ProjectionNetwork.digraph` -/

/-- Canonical directed path of length `2 - p` for a segment `(u, w, s, p)`. -/
@[expose] def segPath (u w s : Fin 7) (p : ZMod 2) : List (Fin 7) :=
  if p = 1 then [u, w] else [u, s, w]

/-- Every vertex of `segPath u w s p` is `u`, `s`, or `w`. -/
theorem mem_segPath {u w s : Fin 7} {p : ZMod 2} {x : Fin 7} (hx : x ∈ segPath u w s p) :
    x = u ∨ x = s ∨ x = w := by
  unfold segPath at hx
  split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> tauto

/-- Every vertex in the tail of `segPath u w s p` is `s` or `w`. -/
theorem mem_segPath_tail {u w s : Fin 7} {p : ZMod 2} {x : Fin 7}
    (hx : x ∈ (segPath u w s p).tail) : x = s ∨ x = w := by
  unfold segPath at hx
  split_ifs at hx <;> simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hx
    <;> tauto

/-- `segPath u w s p` is a simple dipath from `u` to `w` of parity `p`. -/
theorem isDipath_segPath {G : Digraph (Fin 7)} {u w s : Fin 7} {p : ZMod 2}
    (huw : u ≠ w) (hus : u ≠ s) (hws : w ≠ s)
    (hle : ∀ x y, segAdj u w s p x y → G.Adj x y) :
    G.IsDipath u w (segPath u w s p) ∧ pathParity (segPath u w s p) = p := by
  have hp : p = 0 ∨ p = 1 := by
    fin_cases p
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hp with rfl | rfl
  · have h01 : ¬ ((0 : ZMod 2) = 1) := by decide
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [segPath, h01, huw, hus, hws.symm]
    · simp [segPath, h01]
    · simp [segPath, h01]
    · simp only [segPath, eq_false h01, ↓reduceIte, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      exact ⟨hle u s (by simp [segAdj, h01]), hle s w (by simp [segAdj, h01])⟩
    · simp only [segPath, eq_false h01, ↓reduceIte, pathParity_eq_length, List.length_cons,
        List.length_nil]
      decide
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [segPath, huw]
    · simp [segPath]
    · simp [segPath]
    · simp only [segPath, ↓reduceIte, List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact hle u w (by simp [segAdj])
    · simp [segPath, pathParity_eq_length]

/-- Every terminal `projTerm i` is distinct from `projTarget`. -/
theorem projTerm_ne_three (i : Fin 3) : projTerm i ≠ projTarget :=
  fun h ↦ projTarget_notMem_range ⟨i, h⟩

/-- Every terminal `projTerm i` is distinct from `4`. -/
theorem projTerm_ne_four (i : Fin 3) : projTerm i ≠ 4 := by
  intro h; have := congrArg Fin.val h; change i.val = 4 at this; omega

/-- Every terminal `projTerm i` is distinct from `5`. -/
theorem projTerm_ne_five (i : Fin 3) : projTerm i ≠ 5 := by
  intro h; have := congrArg Fin.val h; change i.val = 5 at this; omega

/-- Every terminal `projTerm i` is distinct from `6`. -/
theorem projTerm_ne_six (i : Fin 3) : projTerm i ≠ 6 := by
  intro h; have := congrArg Fin.val h; change i.val = 6 at this; omega

/-- Case split on a single directed edge of `segAdj`. -/
theorem segAdj_dest_cases {u w s : Fin 7} {p : ZMod 2} {x y : Fin 7}
    (h : segAdj u w s p x y) :
    (p = 1 ∧ x = u ∧ y = w) ∨ (p ≠ 1 ∧ ((x = u ∧ y = s) ∨ (x = s ∧ y = w))) := by
  unfold segAdj at h
  by_cases hp : p = 1
  · simp only [hp, ↓reduceIte] at h; exact Or.inl ⟨hp, h⟩
  · simp only [eq_false hp, ↓reduceIte] at h; exact Or.inr ⟨hp, h⟩

/-- Any non-trivial dipath in `N.digraph` between vertices in `{0, 1, 2, 3}` whose internal
vertices avoid `{0, 1, 2}` must traverse a single active segment of `N` with the exact same
parity. -/
theorem projNet_segment_cases (N : ProjectionNetwork) {x y : Fin 7} {Q : List (Fin 7)}
    (hQ : N.digraph.IsDipath x y Q) (hxy : x ≠ y)
    (hx : x.val < 4) (hy : y.val < 4)
    (hno_int : ∀ z ∈ Q, z.val < 3 → z = x ∨ z = y) :
    match N with
    | .type1 i p₁ =>
        x = projTerm i ∧ y = projTarget ∧ pathParity Q = p₁
    | .type2 i j _ p₁ p₂ =>
        (x = projTerm i ∧ y = projTerm j ∧ pathParity Q = p₁) ∨
        (x = projTerm j ∧ y = projTarget ∧ pathParity Q = p₂)
    | .type3 i j k _ _ _ p₁ p₂ p₃ =>
        (x = projTerm i ∧ y = projTerm j ∧ pathParity Q = p₁) ∨
        (x = projTerm j ∧ y = projTerm k ∧ pathParity Q = p₂) ∨
        (x = projTerm k ∧ y = projTarget ∧ pathParity Q = p₃)
    | .type4 i j k _ _ _ p₁ p₂ =>
        (x = projTerm i ∧ y = projTerm j ∧ pathParity Q = p₁) ∨
        (x = projTerm k ∧ y = projTarget ∧ pathParity Q = p₂) := by
  have hQ_len : ∃ v rest, Q = x :: v :: rest ∧ N.digraph.Adj x v := by
    rcases Q with _ | ⟨a, _ | ⟨v, rest⟩⟩
    · exact absurd rfl (isDipath_ne_nil hQ)
    · have ha : a = x := Option.some.inj hQ.2.1
      have hl : a = y := Option.some.inj hQ.2.2.1
      exact absurd (ha.symm.trans hl) hxy
    · have ha : a = x := Option.some.inj hQ.2.1
      subst ha
      exact ⟨v, rest, rfl, (List.isChain_cons_cons.mp hQ.2.2.2).1⟩
  obtain ⟨v, rest, rfl, hxv⟩ := hQ_len
  -- Helper: if the first step enters a segment `(u, w, s, p)` whose subdivision vertex `s` has
  -- unique outgoing arc `s → w` and `w` has `w.val < 4` (with `w = 3` having out-degree 0), then
  -- `x = u`, `y = w`, and `pathParity Q = p`.
  have hseg : ∀ {u w s : Fin 7} {p : ZMod 2},
      u.val < 3 → w.val < 4 → 4 ≤ s.val →
      segAdj u w s p x v →
      (∀ z, N.digraph.Adj s z → z = w) →
      (w = projTarget → ∀ z, ¬ N.digraph.Adj w z) →
      x = u ∧ y = w ∧ pathParity (x :: v :: rest) = p := by
    intro u w s p hu hw hs hstep hsout htout
    have hnd := List.nodup_cons.mp hQ.1
    rcases segAdj_dest_cases hstep with ⟨rfl, hxu, hvw⟩ | ⟨hp1, ⟨hxu, hvs⟩ | ⟨hxs, _⟩⟩
    · -- `p = 1`, `x = u`, `v = w`, so `rest` must be `[]`!
      subst hxu; subst v
      cases rest with
      | nil =>
        have hyw : y = w := (Option.some.inj (by simpa using hQ.2.2.1)).symm
        exact ⟨rfl, hyw, by simp [pathParity_eq_length]⟩
      | cons z zs =>
        exfalso
        by_cases hwt : w = projTarget
        · exact htout hwt z (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hQ.2.2.2).2).1
        · have hw3 : w.val < 3 := by
            have : w.val ≠ 3 := fun h ↦ hwt (Fin.ext h)
            omega
          rcases hno_int w (by simp) hw3 with hwu | hwy
          · exact hnd.1 (by simp [hwu])
          · subst hwy
            have hmem : w ∈ z :: zs := List.mem_of_getLast? (by simpa using hQ.2.2.1)
            exact (List.nodup_cons.mp hnd.2).1 hmem
    · -- `p ≠ 1` (so `p = 0`), `x = u`, `v = s`. Since `s ≠ y`, `rest` is `z :: zs` with `z = w`,
      -- and then `zs = []`.
      subst hxu; subst v
      have hp0 : p = 0 := by
        fin_cases p
        · rfl
        · exact absurd rfl hp1
      cases rest with
      | nil =>
        have hsy : s = y := Option.some.inj (by simpa using hQ.2.2.1)
        have hsyv : s.val = y.val := congrArg Fin.val hsy
        omega
      | cons z zs =>
        have hsz : N.digraph.Adj s z :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hQ.2.2.2).2).1
        have hzw : z = w := hsout z hsz
        subst z
        cases zs with
        | nil =>
          have hyw : y = w := (Option.some.inj (by simpa using hQ.2.2.1)).symm
          refine ⟨rfl, hyw, ?_⟩
          subst hp0
          simp only [pathParity_eq_length, List.length_cons, List.length_nil]
          decide
        | cons z' zs' =>
          exfalso
          by_cases hwt : w = projTarget
          · exact htout hwt z'
              (List.isChain_cons_cons.mp
                (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hQ.2.2.2).2).2).1
          · have hw3 : w.val < 3 := by
              have : w.val ≠ 3 := fun h ↦ hwt (Fin.ext h)
              omega
            rcases hno_int w (by simp) hw3 with hwu | hwy
            · exact hnd.1 (by simp [hwu])
            · subst hwy
              have hmem : w ∈ z' :: zs' := List.mem_of_getLast? (by simpa using hQ.2.2.1)
              exact (List.nodup_cons.mp (List.nodup_cons.mp hnd.2).2).1 hmem
    · have hxv_val : x.val = s.val := congrArg Fin.val hxs
      omega
  cases N with
  | type1 i p₁ =>
    exact hseg i.isLt (by decide) (by decide) hxv
      (fun z hz ↦ by
        rcases segAdj_dest_cases hz with ⟨_, h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · exact absurd h1.symm (projTerm_ne_six i)
        · exact absurd h1.symm (projTerm_ne_six i)
        · exact h2)
      (fun _ z hz ↦ by
        rcases segAdj_dest_cases hz with ⟨_, h1, _⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact projTerm_ne_three i h1.symm
        · exact projTerm_ne_three i h1.symm
        · exact absurd h1 (by decide))
  | type2 i j hij p₁ p₂ =>
    rcases hxv with h1 | h2
    · left
      exact hseg i.isLt (by exact Nat.lt_succ_of_lt j.isLt) (by decide) h1
        (fun z hz ↦ by
          rcases hz with ha | hb
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h.symm (projTerm_ne_four i)
            · exact absurd h.symm (projTerm_ne_four i)
            · exact h
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_four j)
            · exact absurd h.symm (projTerm_ne_four j)
            · exact absurd h (by decide))
        (fun h _ _ ↦ absurd h (projTerm_ne_three j))
    · right
      exact hseg j.isLt (by decide) (by decide) h2
        (fun z hz ↦ by
          rcases hz with ha | hb
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_six i)
            · exact absurd h.symm (projTerm_ne_six i)
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h.symm (projTerm_ne_six j)
            · exact absurd h.symm (projTerm_ne_six j)
            · exact h)
        (fun _ z hz ↦ by
          rcases hz with ha | hb
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact projTerm_ne_three i h.symm
            · exact projTerm_ne_three i h.symm
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact projTerm_ne_three j h.symm
            · exact projTerm_ne_three j h.symm
            · exact absurd h (by decide))
  | type3 i j k hij hjk hik p₁ p₂ p₃ =>
    rcases hxv with h1 | h2 | h3
    · left
      exact hseg i.isLt (Nat.lt_succ_of_lt j.isLt) (by decide) h1
        (fun z hz ↦ by
          rcases hz with ha | hb | hc
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h.symm (projTerm_ne_four i)
            · exact absurd h.symm (projTerm_ne_four i)
            · exact h
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_four j)
            · exact absurd h.symm (projTerm_ne_four j)
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hc with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_four k)
            · exact absurd h.symm (projTerm_ne_four k)
            · exact absurd h (by decide))
        (fun h _ _ ↦ absurd h (projTerm_ne_three j))
    · right; left
      exact hseg j.isLt (Nat.lt_succ_of_lt k.isLt) (by decide) h2
        (fun z hz ↦ by
          rcases hz with ha | hb | hc
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_five i)
            · exact absurd h.symm (projTerm_ne_five i)
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h.symm (projTerm_ne_five j)
            · exact absurd h.symm (projTerm_ne_five j)
            · exact h
          · rcases segAdj_dest_cases hc with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_five k)
            · exact absurd h.symm (projTerm_ne_five k)
            · exact absurd h (by decide))
        (fun h _ _ ↦ absurd h (projTerm_ne_three k))
    · right; right
      exact hseg k.isLt (by decide) (by decide) h3
        (fun z hz ↦ by
          rcases hz with ha | hb | hc
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_six i)
            · exact absurd h.symm (projTerm_ne_six i)
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_six j)
            · exact absurd h.symm (projTerm_ne_six j)
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hc with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h.symm (projTerm_ne_six k)
            · exact absurd h.symm (projTerm_ne_six k)
            · exact h)
        (fun _ z hz ↦ by
          rcases hz with ha | hb | hc
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact projTerm_ne_three i h.symm
            · exact projTerm_ne_three i h.symm
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact projTerm_ne_three j h.symm
            · exact projTerm_ne_three j h.symm
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hc with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact projTerm_ne_three k h.symm
            · exact projTerm_ne_three k h.symm
            · exact absurd h (by decide))
  | type4 i j k hij hjk hik p₁ p₂ =>
    rcases hxv with h1 | h2
    · left
      exact hseg i.isLt (Nat.lt_succ_of_lt j.isLt) (by decide) h1
        (fun z hz ↦ by
          rcases hz with ha | hb
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h.symm (projTerm_ne_four i)
            · exact absurd h.symm (projTerm_ne_four i)
            · exact h
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_four k)
            · exact absurd h.symm (projTerm_ne_four k)
            · exact absurd h (by decide))
        (fun h _ _ ↦ absurd h (projTerm_ne_three j))
    · right
      exact hseg k.isLt (by decide) (by decide) h2
        (fun z hz ↦ by
          rcases hz with ha | hb
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact absurd h.symm (projTerm_ne_six i)
            · exact absurd h.symm (projTerm_ne_six i)
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨_, h⟩⟩
            · exact absurd h.symm (projTerm_ne_six k)
            · exact absurd h.symm (projTerm_ne_six k)
            · exact h)
        (fun _ z hz ↦ by
          rcases hz with ha | hb
          · rcases segAdj_dest_cases ha with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact projTerm_ne_three i h.symm
            · exact projTerm_ne_three i h.symm
            · exact absurd h (by decide)
          · rcases segAdj_dest_cases hb with ⟨_, h, _⟩ | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
            · exact projTerm_ne_three k h.symm
            · exact projTerm_ne_three k h.symm
            · exact absurd h (by decide))

/-! ### 3. Path decomposition across a 3-vertex separator in `dirAmalg` -/

/-- First-occurrence split of a list containing an element satisfying `p`. -/
theorem exists_first_mem {α : Type*} (p : α → Prop) :
    ∀ (l : List α), (∃ x ∈ l, p x) →
      ∃ (pre suf : List α) (u : α), l = pre ++ u :: suf ∧ p u ∧ ∀ x ∈ pre, ¬ p x := by
  classical
  intro l
  induction l with
  | nil => rintro ⟨_, h, _⟩; cases h
  | cons a as ih =>
    intro h
    by_cases ha : p a
    · exact ⟨[], as, a, rfl, ha, fun _ hx ↦ by cases hx⟩
    · have hex : ∃ x ∈ as, p x := by
        obtain ⟨x, hx, hpx⟩ := h
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hpx ha
        · exact ⟨x, hx', hpx⟩
      obtain ⟨pre, suf, u, rfl, hpu, hpre⟩ := ih hex
      refine ⟨a :: pre, suf, u, rfl, hpu, fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hpre x hx'

/-- Split a dipath at its first vertex satisfying `p`. -/
theorem split_dipath_at_first {G : Digraph V} (p : V → Prop)
    {s t : V} {P : List V} (hP : G.IsDipath s t P) (hex : ∃ x ∈ P, p x) :
    ∃ (u : V) (P₁ P₂ : List V),
      p u ∧ G.IsDipath s u P₁ ∧ G.IsDipath u t P₂ ∧
      P₁ ++ P₂.tail = P ∧
      (∀ x ∈ P₁, p x → x = u) ∧
      (∀ x, x ∈ P₁ → x ∈ P₂ → x = u) ∧
      (∀ x, x ∈ P ↔ x ∈ P₁ ∨ x ∈ P₂) ∧
      pathParity P = pathParity P₁ + pathParity P₂ := by
  obtain ⟨pre, suf, u, hEq, hpu, hpre⟩ := exists_first_mem p P hex
  have hu_mem : u ∈ P := by rw [hEq]; simp
  obtain ⟨P₁, P₂, h1, h2, hcat, hdisj, hmem, hpar⟩ := isDipath_split_at hP hu_mem
  have hP₁_sub : ∀ x ∈ P₁, x ∈ pre ∨ x = u := by
    intro x hx1
    have hxP : x ∈ pre ++ u :: suf := hEq ▸ (hmem x).mpr (Or.inl hx1)
    rcases List.mem_append.mp hxP with h1' | h2'
    · exact Or.inl h1'
    · rcases List.mem_cons.mp h2' with rfl | hsuf
      · exact Or.inr rfl
      · exfalso
        -- `P₁ ++ P₂.tail = pre ++ u :: suf` with `Nodup` implies `x ∈ P₂` as well, hence `x = u`.
        have hP₂_eq : P₂ = u :: suf := by
          have hP₁_ne : P₁ ≠ [] := isDipath_ne_nil h1
          have hP₂_ne : P₂ ≠ [] := isDipath_ne_nil h2
          rcases hP₂_c : P₂ with _ | ⟨b, bs⟩
          · exact absurd hP₂_c hP₂_ne
          · have hbu : b = u := Option.some.inj (by simpa [hP₂_c] using h2.2.1)
            subst b
            rw [hP₂_c] at hcat
            have h1last : P₁ = P₁.dropLast ++ [u] := by
              have hl := h1.2.2.1
              rw [List.getLast?_eq_some_getLast hP₁_ne] at hl
              have := Option.some.inj hl
              conv_lhs => rw [← List.dropLast_append_getLast hP₁_ne]
              rw [this]
            rw [h1last, List.tail_cons, hEq] at hcat
            have hcat' : P₁.dropLast ++ u :: bs = pre ++ u :: suf := by
              simpa [List.append_assoc] using hcat
            have hnd : (pre ++ u :: suf).Nodup := hEq ▸ hP.1
            have hnd_eq : P₁.dropLast = pre ∧ bs = suf := by
              have hnot1 : u ∉ P₁.dropLast := by
                have hnd1 := h1.1
                rw [h1last, List.nodup_append] at hnd1
                exact fun hm ↦ hnd1.2.2 u hm u List.mem_cons_self rfl
              have hnot2 : u ∉ pre := fun hm ↦ hpre u hm hpu
              clear h1last hcat hEq hP h1 h2 hdisj hmem hpar hx1 hxP hsuf hP₂_c hP₁_ne hP₂_ne
                hpre hpu
              generalize P₁.dropLast = l at hcat' hnot1
              induction l generalizing pre with
              | nil =>
                cases pre with
                | nil => simpa using hcat'
                | cons a as =>
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at hcat'
                  exact absurd (hcat'.1 ▸ List.mem_cons_self) hnot2
              | cons c cs ih =>
                cases pre with
                | nil =>
                  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hcat'
                  exact absurd (hcat'.1.symm ▸ List.mem_cons_self) hnot1
                | cons a as =>
                  simp only [List.cons_append, List.cons.injEq] at hcat'
                  rcases hcat' with ⟨rfl, htail⟩
                  have hnd' := (List.nodup_cons.mp hnd).2
                  have h1' : u ∉ cs := fun hm ↦ hnot1 (List.mem_cons_of_mem _ hm)
                  have h2' : u ∉ as := fun hm ↦ hnot2 (List.mem_cons_of_mem _ hm)
                  obtain ⟨hcs, hbs⟩ := ih as hnd' h2' htail h1'
                  exact ⟨by rw [hcs], hbs⟩
            rw [hnd_eq.2]
        have hx2 : x ∈ P₂ := by rw [hP₂_eq]; exact List.mem_cons_of_mem _ hsuf
        have hxu : x = u := hdisj x hx1 hx2
        subst hxu
        have hnd2 := h2.1
        rw [hP₂_eq, List.nodup_cons] at hnd2
        exact hnd2.1 hsuf
  refine ⟨u, P₁, P₂, hpu, h1, h2, hcat, ?_, hdisj, hmem, hpar⟩
  intro x hx1 hpx
  rcases hP₁_sub x hx1 with h1' | h2'
  · exact absurd hpx (hpre x h1')
  · exact h2'

/-- Embed a `G₁`-dipath into `dirAmalg G₁ G₂ f₁ f₂`. -/
theorem isDipath_amalgInl {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s t : V₁} {P : List V₁} (hP : G₁.IsDipath s t P) :
    (dirAmalg G₁ G₂ f₁ f₂).IsDipath
      (amalgInl f₁ f₂ s) (amalgInl f₁ f₂ t) (P.map (amalgInl f₁ f₂)) :=
  isDipath_map (amalgInl f₁ f₂) (SimpleGraph.amalgInl_injective hf₁ hf₂)
    (fun _ _ h ↦ Or.inl ⟨_, _, h, rfl, rfl⟩) hP

/-- Embed a `G₂`-dipath into `dirAmalg G₁ G₂ f₁ f₂`. -/
theorem isDipath_amalgInr {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s t : V₂} {P : List V₂} (hP : G₂.IsDipath s t P) :
    (dirAmalg G₁ G₂ f₁ f₂).IsDipath
      (amalgInr f₁ f₂ s) (amalgInr f₁ f₂ t) (P.map (amalgInr f₁ f₂)) :=
  isDipath_map (amalgInr f₁ f₂) (SimpleGraph.amalgInr_injective hf₁ hf₂)
    (fun _ _ h ↦ Or.inr ⟨_, _, h, rfl, rfl⟩) hP

/-- Any dipath in `dirAmalg G₁ G₂ f₁ f₂` with no internal separator vertices lies wholly in `G₁`
or wholly in `G₂`. -/
theorem dirAmalg_segment_pure {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {x y : Quotient (amalgSetoid f₁ f₂)}
    {Q : List (Quotient (amalgSetoid f₁ f₂))}
    (hQ : (dirAmalg G₁ G₂ f₁ f₂).IsDipath x y Q)
    (hno_int : ∀ z ∈ Q, (∃ i : Fin 3, amalgInl f₁ f₂ (f₁ i) = z) → z = x ∨ z = y) :
    (∃ (x₁ y₁ : V₁) (Q₁ : List V₁), G₁.IsDipath x₁ y₁ Q₁ ∧ Q = Q₁.map (amalgInl f₁ f₂)) ∨
    (∃ (x₂ y₂ : V₂) (Q₂ : List V₂), G₂.IsDipath x₂ y₂ Q₂ ∧ Q = Q₂.map (amalgInr f₁ f₂)) := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjR := SimpleGraph.amalgInr_injective hf₁ hf₂
  have hliftL : ∀ (l : List (Quotient (amalgSetoid f₁ f₂))) (a : V₁),
      l.head? = some (amalgInl f₁ f₂ a) → l.Nodup →
      (∀ z ∈ l, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) →
        z = amalgInl f₁ f₂ a ∨ l.getLast? = some z) →
      (l.length ≤ 1 ∨ (∀ i, amalgInl f₁ f₂ (f₁ i) ≠ amalgInl f₁ f₂ a)) →
      l.IsChain (dirAmalg G₁ G₂ f₁ f₂).Adj →
      ∃ Q₁ : List V₁, Q₁.head? = some a ∧ Q₁.Nodup ∧ Q₁.IsChain G₁.Adj ∧
        l = Q₁.map (amalgInl f₁ f₂) := by
    intro l
    induction l with
    | nil => intro _ hh; simp at hh
    | cons u us ih =>
      intro a hh hnd hint hstrict hch
      have hu : u = amalgInl f₁ f₂ a := Option.some.inj hh; subst u
      cases us with
      | nil => exact ⟨[a], rfl, List.nodup_singleton a, List.isChain_singleton a, rfl⟩
      | cons v vs =>
        have hstep := List.isChain_cons_cons.mp hch
        have ha_notT : ∀ i, amalgInl f₁ f₂ (f₁ i) ≠ amalgInl f₁ f₂ a := fun i heq ↦ by
          rcases hstrict with hle | hne
          · simp at hle
          · exact hne i heq
        have hadjL : ∃ b : V₁, G₁.Adj a b ∧ amalgInl f₁ f₂ b = v := by
          rcases hstep.1 with ⟨p, q, hpq, hp, hq⟩ | ⟨p, _, _, hp, _⟩
          · have hpa : p = a := hinjL hp; subst hpa; exact ⟨q, hpq, hq⟩
          · exfalso
            obtain ⟨i, hi, _⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hp.symm
            exact ha_notT i (by rw [hi])
        obtain ⟨b, hab, rfl⟩ := hadjL
        have hnd' := List.nodup_cons.mp hnd
        have hstrict' : (amalgInl f₁ f₂ b :: vs).length ≤ 1 ∨
            ∀ i, amalgInl f₁ f₂ (f₁ i) ≠ amalgInl f₁ f₂ b := by
          cases vs with
          | nil => exact Or.inl (by simp)
          | cons w ws =>
            right; intro i heq
            rcases hint _ (by simp) ⟨i, heq⟩ with hba | hlast
            · exact hnd'.1 (by simp [hba])
            · exact (List.nodup_cons.mp hnd'.2).1 (List.mem_of_getLast? (by simpa using hlast))
        have hint' : ∀ z ∈ amalgInl f₁ f₂ b :: vs, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) →
            z = amalgInl f₁ f₂ b ∨ (amalgInl f₁ f₂ b :: vs).getLast? = some z := by
          intro z hz hT
          rcases hint z (List.mem_cons_of_mem _ hz) hT with rfl | hlast
          · exact absurd hz hnd'.1
          · right; simpa using hlast
        obtain ⟨Q₁, hQhead, hQnd, hQch, hQeq⟩ := ih b rfl hnd'.2 hint' hstrict' hstep.2
        have ha_notQ : a ∉ Q₁ := fun hm ↦ hnd'.1 (by rw [hQeq]; exact List.mem_map_of_mem hm)
        refine ⟨a :: Q₁, rfl, List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, ?_, by simp [hQeq]⟩
        cases Q₁ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead; subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩
  have hliftR : ∀ (l : List (Quotient (amalgSetoid f₁ f₂))) (a : V₂),
      l.head? = some (amalgInr f₁ f₂ a) → l.Nodup →
      (∀ z ∈ l, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) →
        z = amalgInr f₁ f₂ a ∨ l.getLast? = some z) →
      (l.length ≤ 1 ∨ (∀ i, amalgInr f₁ f₂ (f₂ i) ≠ amalgInr f₁ f₂ a)) →
      l.IsChain (dirAmalg G₁ G₂ f₁ f₂).Adj →
      ∃ Q₂ : List V₂, Q₂.head? = some a ∧ Q₂.Nodup ∧ Q₂.IsChain G₂.Adj ∧
        l = Q₂.map (amalgInr f₁ f₂) := by
    intro l
    induction l with
    | nil => intro _ hh; simp at hh
    | cons u us ih =>
      intro a hh hnd hint hstrict hch
      have hu : u = amalgInr f₁ f₂ a := Option.some.inj hh; subst u
      cases us with
      | nil => exact ⟨[a], rfl, List.nodup_singleton a, List.isChain_singleton a, rfl⟩
      | cons v vs =>
        have hstep := List.isChain_cons_cons.mp hch
        have ha_notT : ∀ i, amalgInr f₁ f₂ (f₂ i) ≠ amalgInr f₁ f₂ a := fun i heq ↦ by
          rcases hstrict with hle | hne
          · simp at hle
          · exact hne i heq
        have hadjR : ∃ b : V₂, G₂.Adj a b ∧ amalgInr f₁ f₂ b = v := by
          rcases hstep.1 with ⟨p, _, _, hp, _⟩ | ⟨p, q, hpq, hp, hq⟩
          · exfalso
            obtain ⟨i, _, hi⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hp
            exact ha_notT i (by rw [hi])
          · have hpa : p = a := hinjR hp; subst hpa; exact ⟨q, hpq, hq⟩
        obtain ⟨b, hab, rfl⟩ := hadjR
        have hnd' := List.nodup_cons.mp hnd
        have hstrict' : (amalgInr f₁ f₂ b :: vs).length ≤ 1 ∨
            ∀ i, amalgInr f₁ f₂ (f₂ i) ≠ amalgInr f₁ f₂ b := by
          cases vs with
          | nil => exact Or.inl (by simp)
          | cons w ws =>
            right; intro i heq
            have hT : ∃ j, amalgInl f₁ f₂ (f₁ j) = amalgInr f₁ f₂ b :=
              ⟨i, (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i).trans heq⟩
            rcases hint _ (by simp) hT with hba | hlast
            · exact hnd'.1 (by simp [hba])
            · exact (List.nodup_cons.mp hnd'.2).1 (List.mem_of_getLast? (by simpa using hlast))
        have hint' : ∀ z ∈ amalgInr f₁ f₂ b :: vs, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) →
            z = amalgInr f₁ f₂ b ∨ (amalgInr f₁ f₂ b :: vs).getLast? = some z := by
          intro z hz hT
          rcases hint z (List.mem_cons_of_mem _ hz) hT with rfl | hlast
          · exact absurd hz hnd'.1
          · right; simpa using hlast
        obtain ⟨Q₂, hQhead, hQnd, hQch, hQeq⟩ := ih b rfl hnd'.2 hint' hstrict' hstep.2
        have ha_notQ : a ∉ Q₂ := fun hm ↦ hnd'.1 (by rw [hQeq]; exact List.mem_map_of_mem hm)
        refine ⟨a :: Q₂, rfl, List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, ?_, by simp [hQeq]⟩
        cases Q₂ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead; subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩
  rcases Q with _ | ⟨u, us⟩
  · exact absurd rfl (isDipath_ne_nil hQ)
  have hu : u = x := Option.some.inj hQ.2.1; subst u
  cases us with
  | nil =>
    have hxy : x = y := Option.some.inj hQ.2.2.1; subst y
    rcases SimpleGraph.exists_amalgInl_or_amalgInr x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨a, a, [a], isDipath_singleton G₁ a, rfl⟩
    · exact Or.inr ⟨a, a, [a], isDipath_singleton G₂ a, rfl⟩
  | cons v vs =>
    have hstep := List.isChain_cons_cons.mp hQ.2.2.2
    have hnd := List.nodup_cons.mp hQ.1
    have hstrict_v : (v :: vs).length ≤ 1 ∨ ∀ i, amalgInl f₁ f₂ (f₁ i) ≠ v := by
      cases vs with
      | nil => exact Or.inl (by simp)
      | cons w ws =>
        right; intro i heq
        rcases hno_int v (by simp) ⟨i, heq⟩ with rfl | rfl
        · exact hnd.1 (by simp)
        · exact (List.nodup_cons.mp hnd.2).1 (List.mem_of_getLast? (by simpa using hQ.2.2.1))
    have hint_v : ∀ z ∈ v :: vs, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) →
        z = v ∨ (v :: vs).getLast? = some z := by
      intro z hz hT
      rcases hno_int z (List.mem_cons_of_mem _ hz) hT with rfl | rfl
      · exact absurd hz hnd.1
      · right; simpa using hQ.2.2.1
    rcases hstep.1 with ⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩
    · obtain ⟨Q₁, hQhead, hQnd, hQch, hQeq⟩ :=
        hliftL (amalgInl f₁ f₂ b :: vs) b rfl hnd.2 hint_v hstrict_v hstep.2
      have ha_notQ : a ∉ Q₁ := fun hm ↦ hnd.1 (by rw [hQeq]; exact List.mem_map_of_mem hm)
      have hQ1_ne : Q₁ ≠ [] := by intro h; simp [h] at hQhead
      refine Or.inl ⟨a, Q₁.getLast hQ1_ne, a :: Q₁,
        ⟨List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, rfl, ?_, ?_⟩, by simp [hQeq]⟩
      · cases Q₁ with
        | nil => exact absurd rfl hQ1_ne
        | cons c cs => simp [List.getLast?_eq_some_getLast]
      · cases Q₁ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead; subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩
    · obtain ⟨Q₂, hQhead, hQnd, hQch, hQeq⟩ :=
        hliftR (amalgInr f₁ f₂ b :: vs) b rfl hnd.2 hint_v
          (by
            rcases hstrict_v with h | h
            · exact Or.inl h
            · exact Or.inr (fun i hi ↦
                h i ((SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i).trans hi)))
          hstep.2
      have ha_notQ : a ∉ Q₂ := fun hm ↦ hnd.1 (by rw [hQeq]; exact List.mem_map_of_mem hm)
      have hQ2_ne : Q₂ ≠ [] := by intro h; simp [h] at hQhead
      refine Or.inr ⟨a, Q₂.getLast hQ2_ne, a :: Q₂,
        ⟨List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, rfl, ?_, ?_⟩, by simp [hQeq]⟩
      · cases Q₂ with
        | nil => exact absurd rfl hQ2_ne
        | cons c cs => simp [List.getLast?_eq_some_getLast]
      · cases Q₂ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead; subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩

/-- Lift a separator-ending dipath avoiding other terminals into `G₁`. -/
theorem dirAmalg_segment_left {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s : V₁} {i : Fin 3}
    {Q : List (Quotient (amalgSetoid f₁ f₂))}
    (hQ : (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s) (amalgInl f₁ f₂ (f₁ i)) Q)
    (hno_T : ∀ z ∈ Q, (∃ r : Fin 3, amalgInl f₁ f₂ (f₁ r) = z) → z = amalgInl f₁ f₂ (f₁ i)) :
    ∃ Q₁ : List V₁, G₁.IsDipath s (f₁ i) Q₁ ∧ Q = Q₁.map (amalgInl f₁ f₂) := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  by_cases hs : s = f₁ i
  · subst hs
    have hQeq : Q = [amalgInl f₁ f₂ (f₁ i)] := by
      rcases Q with _ | ⟨a, _ | ⟨b, bs⟩⟩
      · exact absurd rfl (isDipath_ne_nil hQ)
      · have ha : a = amalgInl f₁ f₂ (f₁ i) := Option.some.inj hQ.2.1; subst ha; rfl
      · exfalso
        have ha : a = amalgInl f₁ f₂ (f₁ i) := Option.some.inj hQ.2.1; subst ha
        have hmem : amalgInl f₁ f₂ (f₁ i) ∈ b :: bs :=
          List.mem_of_getLast? (by simpa using hQ.2.2.1)
        exact (List.nodup_cons.mp hQ.1).1 hmem
    exact ⟨[f₁ i], isDipath_singleton G₁ (f₁ i), hQeq⟩
  · have hno_int : ∀ z ∈ Q, (∃ r : Fin 3, amalgInl f₁ f₂ (f₁ r) = z) →
        z = amalgInl f₁ f₂ s ∨ z = amalgInl f₁ f₂ (f₁ i) :=
      fun z hz hT ↦ Or.inr (hno_T z hz hT)
    rcases dirAmalg_segment_pure hf₁ hf₂ hQ hno_int with
      ⟨x₁, y₁, Q₁, hQ₁, hQeq⟩ | ⟨x₂, _, Q₂, hQ₂, hQeq⟩
    · have hx : x₁ = s := hinjL (Option.some.inj
        (by simpa [hQeq, List.head?_map, hQ₁.2.1] using hQ.2.1))
      have hy : y₁ = f₁ i := hinjL (Option.some.inj
        (by simpa [hQeq, List.getLast?_map, hQ₁.2.2.1] using hQ.2.2.1))
      subst hx; subst hy
      exact ⟨Q₁, hQ₁, hQeq⟩
    · exfalso
      have hhead := hQ.2.1
      rw [hQeq, List.head?_map, hQ₂.2.1] at hhead
      obtain ⟨r, hr, _⟩ :=
        (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (Option.some.inj hhead).symm
      have hEq := hno_T (amalgInl f₁ f₂ s) (isDipath_start_mem hQ) ⟨r, by rw [hr]⟩
      exact hs (hinjL hEq)

/-- Lift a target-ending dipath avoiding other terminals into `G₂`. -/
theorem dirAmalg_segment_right_to_target {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {i : Fin 3} {t : V₂} (ht : t ∉ Set.range f₂)
    {Q : List (Quotient (amalgSetoid f₁ f₂))}
    (hQ : (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ (f₁ i)) (amalgInr f₁ f₂ t) Q)
    (hno_T : ∀ z ∈ Q, (∃ r : Fin 3, amalgInl f₁ f₂ (f₁ r) = z) → z = amalgInl f₁ f₂ (f₁ i)) :
    ∃ Q₂ : List V₂, G₂.IsDipath (f₂ i) t Q₂ ∧ Q = Q₂.map (amalgInr f₁ f₂) ∧
      (∀ r : Fin 3, r ≠ i → f₂ r ∉ Q₂) := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjR := SimpleGraph.amalgInr_injective hf₁ hf₂
  have hno_int : ∀ z ∈ Q, (∃ r : Fin 3, amalgInl f₁ f₂ (f₁ r) = z) →
      z = amalgInl f₁ f₂ (f₁ i) ∨ z = amalgInr f₁ f₂ t :=
    fun z hz hT ↦ Or.inl (hno_T z hz hT)
  rcases dirAmalg_segment_pure hf₁ hf₂ hQ hno_int with
    ⟨_, y₁, Q₁, hQ₁, hQeq⟩ | ⟨x₂, y₂, Q₂, hQ₂, hQeq⟩
  · exfalso
    have hlast := hQ.2.2.1
    rw [hQeq, List.getLast?_map, hQ₁.2.2.1] at hlast
    obtain ⟨r, _, hr⟩ :=
      (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (Option.some.inj hlast)
    exact ht ⟨r, hr⟩
  · have hx : x₂ = f₂ i := hinjR ((Option.some.inj
      (by simpa [hQeq, List.head?_map, hQ₂.2.1] using hQ.2.1)).trans
      (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i))
    have hy : y₂ = t := hinjR (Option.some.inj
      (by simpa [hQeq, List.getLast?_map, hQ₂.2.2.1] using hQ.2.2.1))
    subst hx; subst hy
    refine ⟨Q₂, hQ₂, hQeq, fun r hri hmem ↦ ?_⟩
    have hmQ : amalgInl f₁ f₂ (f₁ r) ∈ Q := by
      rw [hQeq, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ r]
      exact List.mem_map_of_mem hmem
    exact hri (hf₁ (hinjL (hno_T _ hmQ ⟨r, rfl⟩)))

/-- Every `amalgInl s → amalgInr t` dipath (`t ∉ range f₂`) hits the separator. -/
theorem dirAmalg_path_hits_sep {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s : V₁} {t : V₂} (ht : t ∉ Set.range f₂)
    {P : List (Quotient (amalgSetoid f₁ f₂))}
    (hP : (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s) (amalgInr f₁ f₂ t) P) :
    ∃ z ∈ P, ∃ i : Fin 3, amalgInl f₁ f₂ (f₁ i) = z := by
  have haux : ∀ (l : List (Quotient (amalgSetoid f₁ f₂))) (a : V₁),
      l.head? = some (amalgInl f₁ f₂ a) → l.getLast? = some (amalgInr f₁ f₂ t) →
      l.IsChain (dirAmalg G₁ G₂ f₁ f₂).Adj →
      ∃ z ∈ l, ∃ i : Fin 3, amalgInl f₁ f₂ (f₁ i) = z := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons u us ih =>
      intro a hh hl hch
      have hu : u = amalgInl f₁ f₂ a := Option.some.inj hh; subst u
      cases us with
      | nil =>
        have heq : amalgInl f₁ f₂ a = amalgInr f₁ f₂ t := Option.some.inj hl
        obtain ⟨i, _, hi⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp heq
        exact absurd ⟨i, hi⟩ ht
      | cons v vs =>
        have hstep := List.isChain_cons_cons.mp hch
        rcases hstep.1 with ⟨_, b, _, _, rfl⟩ | ⟨p, _, _, hp, _⟩
        · obtain ⟨z, hz, hT⟩ := ih b rfl (by simpa using hl) hstep.2
          exact ⟨z, List.mem_cons_of_mem _ hz, hT⟩
        · obtain ⟨i, hi, _⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hp.symm
          exact ⟨amalgInl f₁ f₂ a, List.mem_cons_self, i, by rw [hi]⟩
  exact haux P s hP.2.1 hP.2.2.1 hP.2.2.2

/-- Structure describing the exact trace of an `amalgInl s → amalgInr t` dipath across a 3-clique
separator, classifying its `G₂`-part into Snapshot Types 1–4 while preserving its exact `V₁`-trace
(`V₁`-vertices in order). -/
inductive PathToTargetDecomp (G₁ : Digraph V₁) (G₂ : Digraph V₂)
    (f₁ : Fin 3 → V₁) (f₂ : Fin 3 → V₂) (s : V₁) (t : V₂)
    (P : List (Quotient (amalgSetoid f₁ f₂))) : Prop
  | type1 (i : Fin 3) (Qa : List V₁) (Qm : List V₂) :
      G₁.IsDipath s (f₁ i) Qa → G₂.IsDipath (f₂ i) t Qm →
      (∀ r : Fin 3, r ≠ i → f₂ r ∉ Qm) →
      P = Qa.map (amalgInl f₁ f₂) ++ (Qm.map (amalgInr f₁ f₂)).tail →
      pathParity Qa + pathParity Qm = pathParity P →
      PathToTargetDecomp G₁ G₂ f₁ f₂ s t P
  | type2 (i j : Fin 3) (hij : i ≠ j) (Qa : List V₁) (Qm₁ Qm₂ : List V₂) :
      G₁.IsDipath s (f₁ i) Qa → f₁ j ∉ Qa →
      G₂.IsDipath (f₂ i) (f₂ j) Qm₁ → G₂.IsDipath (f₂ j) t Qm₂ →
      (∀ x, x ∈ Qm₁ → x ∈ Qm₂ → x = f₂ j) →
      (∀ r : Fin 3, r ≠ i → r ≠ j → f₂ r ∉ Qm₁ ∧ f₂ r ∉ Qm₂) →
      P = Qa.map (amalgInl f₁ f₂) ++ (Qm₁.map (amalgInr f₁ f₂)).tail ++
        (Qm₂.map (amalgInr f₁ f₂)).tail →
      pathParity Qa + (pathParity Qm₁ + pathParity Qm₂) = pathParity P →
      PathToTargetDecomp G₁ G₂ f₁ f₂ s t P
  | type3 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (Qa : List V₁) (Qm₁ Qm₂ Qm₃ : List V₂) :
      G₁.IsDipath s (f₁ i) Qa → f₁ j ∉ Qa → f₁ k ∉ Qa →
      IsThreeDPTP G₂ (f₂ i) (f₂ j) (f₂ k) t
        (pathParity Qm₁ + pathParity Qm₂ + pathParity Qm₃) Qm₁ Qm₂ Qm₃ →
      P = Qa.map (amalgInl f₁ f₂) ++ (Qm₁.map (amalgInr f₁ f₂)).tail ++
        (Qm₂.map (amalgInr f₁ f₂)).tail ++ (Qm₃.map (amalgInr f₁ f₂)).tail →
      pathParity Qa + (pathParity Qm₁ + pathParity Qm₂ + pathParity Qm₃) = pathParity P →
      PathToTargetDecomp G₁ G₂ f₁ f₂ s t P
  | type4 (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
      (Qa Qb : List V₁) (Qm₁ Qm₂ : List V₂) :
      G₁.IsDipath s (f₁ i) Qa → G₁.IsDipath (f₁ j) (f₁ k) Qb →
      (∀ x, x ∈ Qa → x ∈ Qb → False) →
      G₂.IsDipath (f₂ i) (f₂ j) Qm₁ → G₂.IsDipath (f₂ k) t Qm₂ →
      (∀ x, x ∈ Qm₁ → x ∈ Qm₂ → False) →
      P = Qa.map (amalgInl f₁ f₂) ++ (Qm₁.map (amalgInr f₁ f₂)).tail ++
        (Qb.map (amalgInl f₁ f₂)).tail ++ (Qm₂.map (amalgInr f₁ f₂)).tail →
      pathParity Qa + pathParity Qb + (pathParity Qm₁ + pathParity Qm₂) = pathParity P →
      PathToTargetDecomp G₁ G₂ f₁ f₂ s t P

private theorem eq_or_eq_or_thirdFin3 {a b : Fin 3} (hab : a ≠ b) (r : Fin 3) :
    r = a ∨ r = b ∨ r = thirdFin3 a b := by
  fin_cases a <;> fin_cases b <;> fin_cases r <;> simp_all [thirdFin3_eq_ite]

/-- Classify any `amalgInl s → amalgInr t` dipath into Snapshot Types 1–4. -/
theorem amalg_path_to_target_decomp {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) {s : V₁} {t : V₂} (ht : t ∉ Set.range f₂)
    {P : List (Quotient (amalgSetoid f₁ f₂))}
    (hP : (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s) (amalgInr f₁ f₂ t) P) :
    PathToTargetDecomp G₁ G₂ f₁ f₂ s t P := by
  classical
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjR := SimpleGraph.amalgInr_injective hf₁ hf₂
  let isT : Quotient (amalgSetoid f₁ f₂) → Prop := fun z ↦ ∃ i : Fin 3, amalgInl f₁ f₂ (f₁ i) = z
  -- Split `P` at its first separator vertex `u₁ = amalgInl (f₁ i₁)`.
  obtain ⟨u₁, P₀, R₁, ⟨i₁, rfl⟩, hP₀, hR₁, hcat1, hP₀_T, hdisj1, _, hpar1⟩ :=
    split_dipath_at_first isT hP (dirAmalg_path_hits_sep hf₁ hf₂ ht hP)
  obtain ⟨Qa, hQa, hQa_eq⟩ := dirAmalg_segment_left hf₁ hf₂ hP₀ hP₀_T
  -- Check whether `R₁` hits another separator vertex distinct from `u₁`.
  by_cases hhit2 : ∃ z ∈ R₁, isT z ∧ z ≠ amalgInl f₁ f₂ (f₁ i₁)
  · obtain ⟨u₂, P₁, R₂, ⟨⟨i₂, rfl⟩, hu2_ne⟩, hP₁, hR₂, hcat2, hP₁_T, hdisj2, hmem2, hpar2⟩ :=
      split_dipath_at_first (fun z ↦ isT z ∧ z ≠ amalgInl f₁ f₂ (f₁ i₁)) hR₁ hhit2
    have hi12 : i₁ ≠ i₂ := fun h ↦ hu2_ne (by rw [h])
    have hP₁_int : ∀ z ∈ P₁, isT z → z = amalgInl f₁ f₂ (f₁ i₁) ∨ z = amalgInl f₁ f₂ (f₁ i₂) := by
      intro z hz hTz
      by_cases h1 : z = amalgInl f₁ f₂ (f₁ i₁)
      · exact Or.inl h1
      · exact Or.inr (hP₁_T z hz ⟨hTz, h1⟩)
    -- Lift `P₁` into either `G₁` or `G₂`.
    have hP₁_lift :
        (∃ Q₁ : List V₁, G₁.IsDipath (f₁ i₁) (f₁ i₂) Q₁ ∧ P₁ = Q₁.map (amalgInl f₁ f₂)) ∨
        (∃ Q₁ : List V₂, G₂.IsDipath (f₂ i₁) (f₂ i₂) Q₁ ∧ P₁ = Q₁.map (amalgInr f₁ f₂)) := by
      rcases dirAmalg_segment_pure hf₁ hf₂ hP₁ hP₁_int with
        ⟨x₁, y₁, Q₁, hQ₁, hEq⟩ | ⟨x₂, y₂, Q₁, hQ₁, hEq⟩
      · have hx : x₁ = f₁ i₁ := hinjL (Option.some.inj
          (by simpa [hEq, List.head?_map, hQ₁.2.1] using hP₁.2.1))
        have hy : y₁ = f₁ i₂ := hinjL (Option.some.inj
          (by simpa [hEq, List.getLast?_map, hQ₁.2.2.1] using hP₁.2.2.1))
        subst hx; subst hy; exact Or.inl ⟨Q₁, hQ₁, hEq⟩
      · have hx : x₂ = f₂ i₁ := hinjR ((Option.some.inj
          (by simpa [hEq, List.head?_map, hQ₁.2.1] using hP₁.2.1)).trans
          (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₁))
        have hy : y₂ = f₂ i₂ := hinjR ((Option.some.inj
          (by simpa [hEq, List.getLast?_map, hQ₁.2.2.1] using hP₁.2.2.1)).trans
          (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₂))
        subst hx; subst hy; exact Or.inr ⟨Q₁, hQ₁, hEq⟩
    -- Note `f₁ i₂ ∉ Qa` since `u₂ ∈ R₁` and `P₀ ∩ R₁ = {u₁}`.
    have hi2_nQa : f₁ i₂ ∉ Qa := fun hm ↦ by
      have h1 : amalgInl f₁ f₂ (f₁ i₂) ∈ P₀ := by rw [hQa_eq]; exact List.mem_map_of_mem hm
      have h2 : amalgInl f₁ f₂ (f₁ i₂) ∈ R₁ := (hmem2 _).mpr (Or.inr (isDipath_start_mem hR₂))
      exact hu2_ne (hdisj1 _ h1 h2)
    -- Helper for the 3rd separator vertex `i₃`.
    let i₃ := thirdFin3 i₁ i₂
    have hi3_ne := thirdFin3_ne hi12
    have hfin3 : ∀ r : Fin 3, r = i₁ ∨ r = i₂ ∨ r = i₃ := eq_or_eq_or_thirdFin3 hi12
    have hu1_nR2 : amalgInl f₁ f₂ (f₁ i₁) ∉ R₂ := fun hm ↦
      hu2_ne.symm (hdisj2 _ (isDipath_start_mem hP₁) hm)
    -- Check whether `R₂` hits the third terminal `i₃`.
    by_cases hhit3 : amalgInl f₁ f₂ (f₁ i₃) ∈ R₂
    · obtain ⟨P₂, P₃, hP₂, hP₃, hcat3, hdisj3, hmem3, hpar3⟩ := isDipath_split_at hR₂ hhit3
      have hu2_nP3 : amalgInl f₁ f₂ (f₁ i₂) ∉ P₃ := fun hm ↦ by
        have hEq := hdisj3 _ (isDipath_start_mem hP₂) hm
        exact hi3_ne.2 (hf₁ (hinjL hEq.symm))
      have hP₂_int : ∀ z ∈ P₂, isT z →
          z = amalgInl f₁ f₂ (f₁ i₂) ∨ z = amalgInl f₁ f₂ (f₁ i₃) := by
        intro z hz hTz
        obtain ⟨r, rfl⟩ := hTz
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd ((hmem3 _).mpr (Or.inl hz)) hu1_nR2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hP₃_T : ∀ z ∈ P₃, isT z → z = amalgInl f₁ f₂ (f₁ i₃) := by
        intro z hz hTz
        obtain ⟨r, rfl⟩ := hTz
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd ((hmem3 _).mpr (Or.inr hz)) hu1_nR2
        · exact absurd hz hu2_nP3
        · rfl
      obtain ⟨Qm₃, hQm₃, hQm₃_eq, _⟩ := dirAmalg_segment_right_to_target hf₁ hf₂ ht hP₃ hP₃_T
      have hP₂_lift :
          (∃ Q₂ : List V₁, G₁.IsDipath (f₁ i₂) (f₁ i₃) Q₂ ∧ P₂ = Q₂.map (amalgInl f₁ f₂)) ∨
          (∃ Q₂ : List V₂, G₂.IsDipath (f₂ i₂) (f₂ i₃) Q₂ ∧ P₂ = Q₂.map (amalgInr f₁ f₂)) := by
        rcases dirAmalg_segment_pure hf₁ hf₂ hP₂ hP₂_int with
          ⟨x₁, y₁, Q₂, hQ₂, hEq⟩ | ⟨x₂, y₂, Q₂, hQ₂, hEq⟩
        · have hx : x₁ = f₁ i₂ := hinjL (Option.some.inj
            (by simpa [hEq, List.head?_map, hQ₂.2.1] using hP₂.2.1))
          have hy : y₁ = f₁ i₃ := hinjL (Option.some.inj
            (by simpa [hEq, List.getLast?_map, hQ₂.2.2.1] using hP₂.2.2.1))
          subst hx; subst hy; exact Or.inl ⟨Q₂, hQ₂, hEq⟩
        · have hx : x₂ = f₂ i₂ := hinjR ((Option.some.inj
            (by simpa [hEq, List.head?_map, hQ₂.2.1] using hP₂.2.1)).trans
            (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₂))
          have hy : y₂ = f₂ i₃ := hinjR ((Option.some.inj
            (by simpa [hEq, List.getLast?_map, hQ₂.2.2.1] using hP₂.2.2.1)).trans
            (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₃))
          subst hx; subst hy; exact Or.inr ⟨Q₂, hQ₂, hEq⟩
      have hi3_nQa : f₁ i₃ ∉ Qa := fun hm ↦ by
        have h1 : amalgInl f₁ f₂ (f₁ i₃) ∈ P₀ := by rw [hQa_eq]; exact List.mem_map_of_mem hm
        have h2 : amalgInl f₁ f₂ (f₁ i₃) ∈ R₁ := (hmem2 _).mpr (Or.inr hhit3)
        exact hi3_ne.1 (hf₁ (hinjL (hdisj1 _ h1 h2)))
      -- Expand `P = P₀ ++ P₁.tail ++ P₂.tail ++ P₃.tail`.
      have hP_cat4 : P = P₀ ++ P₁.tail ++ P₂.tail ++ P₃.tail := by
        have hR1_tail : R₁.tail = P₁.tail ++ R₂.tail := by
          rw [← hcat2, List.tail_append_of_ne_nil (isDipath_ne_nil hP₁)]
        have hR2_tail : R₂.tail = P₂.tail ++ P₃.tail := by
          rw [← hcat3, List.tail_append_of_ne_nil (isDipath_ne_nil hP₂)]
        rw [← hcat1, hR1_tail, hR2_tail, List.append_assoc, List.append_assoc]
      rcases hP₁_lift with ⟨Qb1, hQb1, hQb1_eq⟩ | ⟨Qm1, hQm1, hQm1_eq⟩ <;>
        rcases hP₂_lift with ⟨Qb2, hQb2, hQb2_eq⟩ | ⟨Qm2, hQm2, hQm2_eq⟩
      · -- `(G₁, G₁)`: merge `Qa ++ Qb1.tail ++ Qb2.tail` in `G₁` → Type 1 at `i₃`!
        have hdisj_ab1 : ∀ x, x ∈ Qa → x ∈ Qb1 → x = f₁ i₁ := fun x h1 h2 ↦
          hinjL (hdisj1 _ (by rw [hQa_eq]; exact List.mem_map_of_mem h1)
            ((hmem2 _).mpr (Or.inl (by rw [hQb1_eq]; exact List.mem_map_of_mem h2))))
        obtain ⟨hQ01, hpar01⟩ := isDipath_append_of_inter_eq hQa hQb1 hdisj_ab1
        have hdisj_012 : ∀ x, x ∈ Qa ++ Qb1.tail → x ∈ Qb2 → x = f₁ i₂ := by
          intro x hx1 hx2
          have h2 : amalgInl f₁ f₂ x ∈ R₂ :=
            (hmem3 _).mpr (Or.inl (by rw [hQb2_eq]; exact List.mem_map_of_mem hx2))
          rcases List.mem_append.mp hx1 with ha | hb
          · have h1 := hdisj1 _ (by rw [hQa_eq]; exact List.mem_map_of_mem ha)
              ((hmem2 _).mpr (Or.inr h2))
            exact absurd (h1 ▸ h2) hu1_nR2
          · have h1 : amalgInl f₁ f₂ x ∈ P₁ := by
              rw [hQb1_eq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hb)
            exact hinjL (hdisj2 _ h1 h2)
        obtain ⟨hQ012, hpar012⟩ := isDipath_append_of_inter_eq hQ01 hQb2 hdisj_012
        refine .type1 i₃ ((Qa ++ Qb1.tail) ++ Qb2.tail) Qm₃ hQ012 hQm₃ ?_ ?_ ?_
        · intro r hr hmem
          have hmP3 : amalgInl f₁ f₂ (f₁ r) ∈ P₃ := by
            rw [hQm₃_eq, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ r]
            exact List.mem_map_of_mem hmem
          exact hr (hf₁ (hinjL (hP₃_T _ hmP3 ⟨r, rfl⟩)))
        · rw [hP_cat4, hQa_eq, hQb1_eq, hQb2_eq, hQm₃_eq]
          simp [List.map_append, List.map_tail]
        · rw [hpar012, hpar01, hpar1, hpar2, hpar3, ← pathParity_map (amalgInl f₁ f₂) Qa,
            ← pathParity_map (amalgInl f₁ f₂) Qb1, ← pathParity_map (amalgInl f₁ f₂) Qb2,
            ← pathParity_map (amalgInr f₁ f₂) Qm₃, ← hQa_eq, ← hQb1_eq, ← hQb2_eq, ← hQm₃_eq]
          ring
      · -- `(G₁, G₂)`: merge `Qa ++ Qb1.tail` in `G₁` → Type 2 at `(i₂, i₃)`!
        have hdisj_ab1 : ∀ x, x ∈ Qa → x ∈ Qb1 → x = f₁ i₁ := fun x h1 h2 ↦
          hinjL (hdisj1 _ (by rw [hQa_eq]; exact List.mem_map_of_mem h1)
            ((hmem2 _).mpr (Or.inl (by rw [hQb1_eq]; exact List.mem_map_of_mem h2))))
        obtain ⟨hQ01, hpar01⟩ := isDipath_append_of_inter_eq hQa hQb1 hdisj_ab1
        have hi3_nQ01 : f₁ i₃ ∉ Qa ++ Qb1.tail := by
          intro hm
          rcases List.mem_append.mp hm with ha | hb
          · exact hi3_nQa ha
          · have h1 : amalgInl f₁ f₂ (f₁ i₃) ∈ P₁ := by
              rw [hQb1_eq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hb)
            exact hi3_ne.2 (hf₁ (hinjL (hdisj2 _ h1 hhit3)))
        have hdisj_m23 : ∀ x, x ∈ Qm2 → x ∈ Qm₃ → x = f₂ i₃ := fun x h1 h2 ↦
          hinjR ((hdisj3 _ (by rw [hQm2_eq]; exact List.mem_map_of_mem h1)
            (by rw [hQm₃_eq]; exact List.mem_map_of_mem h2)).trans
            (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₃))
        refine .type2 i₂ i₃ hi3_ne.2.symm (Qa ++ Qb1.tail) Qm2 Qm₃ hQ01 hi3_nQ01 hQm2 hQm₃
          hdisj_m23 ?_ ?_ ?_
        · intro r hr2 hr3
          have hri1 : r = i₁ := by
            rcases hfin3 r with rfl | rfl | rfl
            · rfl
            · exact absurd rfl hr2
            · exact absurd rfl hr3
          subst r
          refine ⟨fun hm ↦ hu1_nR2 ((hmem3 _).mpr (Or.inl ?_)),
            fun hm ↦ hu1_nR2 ((hmem3 _).mpr (Or.inr ?_))⟩
          · rw [hQm2_eq, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₁]
            exact List.mem_map_of_mem hm
          · rw [hQm₃_eq, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₁]
            exact List.mem_map_of_mem hm
        · rw [hP_cat4, hQa_eq, hQb1_eq, hQm2_eq, hQm₃_eq]
          simp [List.map_append, List.map_tail]
        · rw [hpar01, hpar1, hpar2, hpar3, ← pathParity_map (amalgInl f₁ f₂) Qa,
            ← pathParity_map (amalgInl f₁ f₂) Qb1, ← pathParity_map (amalgInr f₁ f₂) Qm2,
            ← pathParity_map (amalgInr f₁ f₂) Qm₃, ← hQa_eq, ← hQb1_eq, ← hQm2_eq, ← hQm₃_eq]
          ring
      · -- `(G₂, G₁)`: Type 4 at `(i₁, i₂, i₃)`!
        have hdisj_ab : ∀ x, x ∈ Qa → x ∈ Qb2 → False := fun x ha hb ↦ by
          have h2 : amalgInl f₁ f₂ x ∈ R₂ :=
            (hmem3 _).mpr (Or.inl (by rw [hQb2_eq]; exact List.mem_map_of_mem hb))
          have h1 := hdisj1 _ (by rw [hQa_eq]; exact List.mem_map_of_mem ha)
            ((hmem2 _).mpr (Or.inr h2))
          exact hu1_nR2 (h1 ▸ h2)
        have hdisj_m : ∀ x, x ∈ Qm1 → x ∈ Qm₃ → False := fun x h1 h2 ↦ by
          have hP1m : amalgInr f₁ f₂ x ∈ P₁ := by rw [hQm1_eq]; exact List.mem_map_of_mem h1
          have hP3m : amalgInr f₁ f₂ x ∈ P₃ := by rw [hQm₃_eq]; exact List.mem_map_of_mem h2
          have hEq := hdisj2 _ hP1m ((hmem3 _).mpr (Or.inr hP3m))
          exact hu2_nP3 (hEq ▸ hP3m)
        refine .type4 i₁ i₂ i₃ hi12 hi3_ne.2.symm hi3_ne.1.symm Qa Qb2 Qm1 Qm₃ hQa hQb2 hdisj_ab
          hQm1 hQm₃ hdisj_m ?_ ?_
        · rw [hP_cat4, hQa_eq, hQm1_eq, hQb2_eq, hQm₃_eq]
        · rw [hpar1, hpar2, hpar3, ← pathParity_map (amalgInl f₁ f₂) Qa,
            ← pathParity_map (amalgInr f₁ f₂) Qm1, ← pathParity_map (amalgInl f₁ f₂) Qb2,
            ← pathParity_map (amalgInr f₁ f₂) Qm₃, ← hQa_eq, ← hQm1_eq, ← hQb2_eq, ← hQm₃_eq]
          ring
      · -- `(G₂, G₂)`: Type 3 at `(i₁, i₂, i₃)`!
        have hdisj12 : ∀ x, x ∈ Qm1 → x ∈ Qm2 → x = f₂ i₂ := fun x h1 h2 ↦
          hinjR ((hdisj2 _ (by rw [hQm1_eq]; exact List.mem_map_of_mem h1)
            ((hmem3 _).mpr (Or.inl (by rw [hQm2_eq]; exact List.mem_map_of_mem h2)))).trans
            (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₂))
        have hdisj23 : ∀ x, x ∈ Qm2 → x ∈ Qm₃ → x = f₂ i₃ := fun x h1 h2 ↦
          hinjR ((hdisj3 _ (by rw [hQm2_eq]; exact List.mem_map_of_mem h1)
            (by rw [hQm₃_eq]; exact List.mem_map_of_mem h2)).trans
            (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₃))
        have hdisj13 : ∀ x, x ∈ Qm1 → x ∈ Qm₃ → False := fun x h1 h2 ↦ by
          have hP1m : amalgInr f₁ f₂ x ∈ P₁ := by rw [hQm1_eq]; exact List.mem_map_of_mem h1
          have hP3m : amalgInr f₁ f₂ x ∈ P₃ := by rw [hQm₃_eq]; exact List.mem_map_of_mem h2
          have hEq := hdisj2 _ hP1m ((hmem3 _).mpr (Or.inr hP3m))
          exact hu2_nP3 (hEq ▸ hP3m)
        refine .type3 i₁ i₂ i₃ hi12 hi3_ne.2.symm hi3_ne.1.symm Qa Qm1 Qm2 Qm₃ hQa hi2_nQa
          hi3_nQa ⟨hQm1, hQm2, hQm₃, hdisj12, hdisj23, hdisj13, rfl⟩ ?_ ?_
        · rw [hP_cat4, hQa_eq, hQm1_eq, hQm2_eq, hQm₃_eq]
        · rw [hpar1, hpar2, hpar3, ← pathParity_map (amalgInl f₁ f₂) Qa,
            ← pathParity_map (amalgInr f₁ f₂) Qm1, ← pathParity_map (amalgInr f₁ f₂) Qm2,
            ← pathParity_map (amalgInr f₁ f₂) Qm₃, ← hQa_eq, ← hQm1_eq, ← hQm2_eq, ← hQm₃_eq]
          ring
    · -- `R₂` avoids `i₃` (and `i₁`), so `R₂` lifts wholly into `G₂` (`f₂ i₂ → t`).
      have hR₂_T : ∀ z ∈ R₂, isT z → z = amalgInl f₁ f₂ (f₁ i₂) := by
        intro z hz hTz
        obtain ⟨r, rfl⟩ := hTz
        rcases hfin3 r with rfl | rfl | rfl
        · exact absurd hz hu1_nR2
        · rfl
        · exact absurd hz hhit3
      obtain ⟨Qm₂, hQm₂, hQm₂_eq, hQm₂_av⟩ := dirAmalg_segment_right_to_target hf₁ hf₂ ht hR₂ hR₂_T
      have hP_cat3 : P = P₀ ++ P₁.tail ++ R₂.tail := by
        have hR1_tail : R₁.tail = P₁.tail ++ R₂.tail := by
          rw [← hcat2, List.tail_append_of_ne_nil (isDipath_ne_nil hP₁)]
        rw [← hcat1, hR1_tail, List.append_assoc]
      rcases hP₁_lift with ⟨Qb1, hQb1, hQb1_eq⟩ | ⟨Qm1, hQm1, hQm1_eq⟩
      · -- `P₁` in `G₁`: merge `Qa ++ Qb1.tail` → Type 1 at `i₂`!
        have hdisj_ab1 : ∀ x, x ∈ Qa → x ∈ Qb1 → x = f₁ i₁ := fun x h1 h2 ↦
          hinjL (hdisj1 _ (by rw [hQa_eq]; exact List.mem_map_of_mem h1)
            ((hmem2 _).mpr (Or.inl (by rw [hQb1_eq]; exact List.mem_map_of_mem h2))))
        obtain ⟨hQ01, hpar01⟩ := isDipath_append_of_inter_eq hQa hQb1 hdisj_ab1
        refine .type1 i₂ (Qa ++ Qb1.tail) Qm₂ hQ01 hQm₂ hQm₂_av ?_ ?_
        · rw [hP_cat3, hQa_eq, hQb1_eq, hQm₂_eq]
          simp [List.map_append, List.map_tail]
        · rw [hpar01, hpar1, hpar2, ← pathParity_map (amalgInl f₁ f₂) Qa,
            ← pathParity_map (amalgInl f₁ f₂) Qb1, ← pathParity_map (amalgInr f₁ f₂) Qm₂,
            ← hQa_eq, ← hQb1_eq, ← hQm₂_eq]
          ring
      · -- `P₁` in `G₂`: Type 2 at `(i₁, i₂)`!
        have hdisj_m : ∀ x, x ∈ Qm1 → x ∈ Qm₂ → x = f₂ i₂ := fun x h1 h2 ↦
          hinjR ((hdisj2 _ (by rw [hQm1_eq]; exact List.mem_map_of_mem h1)
            (by rw [hQm₂_eq]; exact List.mem_map_of_mem h2)).trans
            (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₂))
        refine .type2 i₁ i₂ hi12 Qa Qm1 Qm₂ hQa hi2_nQa hQm1 hQm₂ hdisj_m ?_ ?_ ?_
        · intro r hr1 hr2
          refine ⟨fun hm ↦ ?_, hQm₂_av r hr2⟩
          have hP1m : amalgInl f₁ f₂ (f₁ r) ∈ P₁ := by
            rw [hQm1_eq, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ r]
            exact List.mem_map_of_mem hm
          rcases hP₁_int _ hP1m ⟨r, rfl⟩ with h1 | h2
          · exact hr1 (hf₁ (hinjL h1))
          · exact hr2 (hf₁ (hinjL h2))
        · rw [hP_cat3, hQa_eq, hQm1_eq, hQm₂_eq]
        · rw [hpar1, hpar2, ← pathParity_map (amalgInl f₁ f₂) Qa,
            ← pathParity_map (amalgInr f₁ f₂) Qm1, ← pathParity_map (amalgInr f₁ f₂) Qm₂,
            ← hQa_eq, ← hQm1_eq, ← hQm₂_eq]
  · -- `R₁` hits no separator vertex other than `u₁`: Type 1 at `i₁`!
    have hR₁_T : ∀ z ∈ R₁, isT z → z = amalgInl f₁ f₂ (f₁ i₁) := by
      intro z hz hTz
      by_contra hne
      exact hhit2 ⟨z, hz, hTz, hne⟩
    obtain ⟨Qm, hQm, hQm_eq, hQm_av⟩ := dirAmalg_segment_right_to_target hf₁ hf₂ ht hR₁ hR₁_T
    refine .type1 i₁ Qa Qm hQa hQm hQm_av (by rw [← hcat1, hQa_eq, hQm_eq]) ?_
    rw [hpar1, ← pathParity_map (amalgInl f₁ f₂) Qa, ← pathParity_map (amalgInr f₁ f₂) Qm,
      ← hQa_eq, ← hQm_eq]

/-! ### 4. Replacing `G_m` by `N` (forward) and `N` by `G_m` (backward) preserving `V₁`-trace -/

/-- The ordered list of `V₁`-vertices visited by a path `P` in `dirAmalg G₁ G₂ f₁ f₂` (ignoring
strictly internal `G₂`-vertices). -/
noncomputable def leftTrace {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) : List (Quotient (amalgSetoid f₁ f₂)) → List V₁
  | [] => []
  | z :: zs =>
      @dite _ (∃ x : V₁, amalgInl f₁ f₂ x = z) (Classical.dec _)
        (fun h ↦ h.choose :: leftTrace hf₁ hf₂ zs)
        (fun _ ↦ leftTrace hf₁ hf₂ zs)

/-- `leftTrace` distributes over list append. -/
theorem leftTrace_append {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁)
    (hf₂ : Function.Injective f₂) (l₁ l₂ : List (Quotient (amalgSetoid f₁ f₂))) :
    leftTrace hf₁ hf₂ (l₁ ++ l₂) = leftTrace hf₁ hf₂ l₁ ++ leftTrace hf₁ hf₂ l₂ := by
  induction l₁ with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.cons_append, leftTrace]
    split_ifs <;> simp [ih]

/-- `leftTrace` recovers a `G₁`-mapped list verbatim. -/
theorem leftTrace_map_amalgInl {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (l : List V₁) :
    leftTrace hf₁ hf₂ (l.map (amalgInl f₁ f₂)) = l := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, leftTrace]
    have hex : ∃ y : V₁, amalgInl f₁ f₂ y = amalgInl f₁ f₂ x := ⟨x, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hinjL hex.choose_spec, ih]

/-- `leftTrace` vanishes on a `G₂`-list avoiding `range f₂`. -/
theorem leftTrace_map_amalgInr_of_no_term {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) {l : List V₂}
    (hno : ∀ y ∈ l, y ∉ Set.range f₂) :
    leftTrace hf₁ hf₂ (l.map (amalgInr f₁ f₂)) = [] := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, leftTrace]
    have hnot : ¬ ∃ x : V₁, amalgInl f₁ f₂ x = amalgInr f₁ f₂ y := by
      rintro ⟨x, hx⟩
      obtain ⟨i, _, hi⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hx
      exact hno y List.mem_cons_self ⟨i, hi⟩
    simp only [hnot, ↓reduceDIte]
    exact ih (fun z hz ↦ hno z (List.mem_cons_of_mem _ hz))

/-- `leftTrace` on the tail of a terminal-to-terminal `G₂`-path yields `[f₁ b]`. -/
theorem leftTrace_map_amalgInr_tail_to_term {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) {l : List V₂} {a b : Fin 3}
    (hhead : l.head? = some (f₂ a)) (hlast : l.getLast? = some (f₂ b)) (hnd : l.Nodup)
    (hno_other : ∀ y ∈ l, y ∈ Set.range f₂ → y = f₂ a ∨ y = f₂ b) :
    leftTrace hf₁ hf₂ ((l.map (amalgInr f₁ f₂)).tail) =
      if a = b then [] else [f₁ b] := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  rcases l with _ | ⟨x, xs⟩
  · simp at hhead
  have hxa : x = f₂ a := Option.some.inj hhead; subst hxa
  simp only [List.map_cons, List.tail_cons]
  have hnd' := List.nodup_cons.mp hnd
  by_cases hab : a = b
  · subst hab
    cases xs with
    | nil => simp [leftTrace]
    | cons y ys =>
      exfalso
      have hm : f₂ a ∈ y :: ys := List.mem_of_getLast? (by simpa using hlast)
      exact hnd'.1 hm
  · simp only [eq_false hab, ↓reduceIte]
    have hxs_ne : xs ≠ [] := by
      intro h; subst h
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact hab (hf₂ hlast)
    have hxs_last : xs.getLast hxs_ne = f₂ b := by
      have : xs.getLast? = some (f₂ b) := by
        cases xs with
        | nil => exact absurd rfl hxs_ne
        | cons _ _ => simpa using hlast
      rw [List.getLast?_eq_some_getLast hxs_ne] at this
      exact Option.some.inj this
    have hxs_eq : xs = xs.dropLast ++ [f₂ b] := by
      conv_lhs => rw [← List.dropLast_append_getLast hxs_ne, hxs_last]
    rw [hxs_eq, List.map_append, leftTrace_append, leftTrace_map_amalgInr_of_no_term hf₁ hf₂]
    · simp only [List.map_singleton, leftTrace]
      have hex : ∃ z : V₁, amalgInl f₁ f₂ z = amalgInr f₁ f₂ (f₂ b) :=
        ⟨f₁ b, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ b⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = f₁ b :=
        hinjL (hex.choose_spec.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ b).symm)
      rw [hch]; rfl
    · intro y hy hrange
      have hym : y ∈ f₂ a :: xs := List.mem_cons_of_mem _ (by rw [hxs_eq]; simp [hy])
      rcases hno_other y hym hrange with rfl | rfl
      · exact hnd'.1 (by rw [hxs_eq]; simp [hy])
      · have hnd_xs := hnd'.2
        rw [hxs_eq, List.nodup_append] at hnd_xs
        exact hnd_xs.2.2 (f₂ b) hy (f₂ b) List.mem_cons_self rfl

/-- Membership in `leftTrace` coincides with `amalgInl`-membership in the path. -/
theorem mem_leftTrace_iff {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (l : List (Quotient (amalgSetoid f₁ f₂))) (x : V₁) :
    x ∈ leftTrace hf₁ hf₂ l ↔ amalgInl f₁ f₂ x ∈ l := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  induction l with
  | nil => simp [leftTrace]
  | cons z zs ih =>
    simp only [leftTrace, List.mem_cons]
    split_ifs with h
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | hm)
        · exact Or.inl h.choose_spec
        · exact Or.inr hm
      · rintro (rfl | hm)
        · exact Or.inl (hinjL h.choose_spec).symm
        · exact Or.inr hm
    · constructor
      · intro hm
        exact Or.inr (ih.mp hm)
      · rintro (hEq | hm)
        · exact absurd ⟨x, hEq⟩ h
        · exact ih.mpr hm

/-- `leftTrace` preserves nodup. -/
theorem leftTrace_nodup {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {l : List (Quotient (amalgSetoid f₁ f₂))} (hnd : l.Nodup) :
    (leftTrace hf₁ hf₂ l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    obtain ⟨hz, hzs⟩ := List.nodup_cons.mp hnd
    simp only [leftTrace]
    split_ifs with h
    · exact List.nodup_cons.mpr
        ⟨fun hm ↦ hz (h.choose_spec ▸ (mem_leftTrace_iff hf₁ hf₂ zs _).mp hm), ih hzs⟩
    · exact ih hzs

/-! ### 4. Prefix-to-vertex parity helpers -/

/-- Prefix of `l` up to and including its first occurrence of `x`. -/
@[expose] def prefixTo {α : Type*} [DecidableEq α] (l : List α) (x : α) : List α :=
  l.takeWhile (fun z ↦ decide (z ≠ x)) ++ [x]

/-- If `l = P₁ ++ P₂.tail` is a nodup split at `x`, then `prefixTo l x = P₁`. -/
theorem prefixTo_eq_of_split {α : Type*} [DecidableEq α] {l P₁ P₂ : List α} {x : α}
    (hnd : l.Nodup) (hcat : P₁ ++ P₂.tail = l) (h1 : P₁.getLast? = some x) :
    prefixTo l x = P₁ := by
  have h1ne : P₁ ≠ [] := fun h ↦ by simp [h] at h1
  have h1eq : P₁ = P₁.dropLast ++ [x] := by
    rw [List.getLast?_eq_some_getLast h1ne] at h1
    conv_lhs => rw [← List.dropLast_append_getLast h1ne, Option.some.inj h1]
  have hleq : l = P₁.dropLast ++ x :: P₂.tail := by rw [← hcat, h1eq]; simp
  have hxnot : x ∉ P₁.dropLast := by
    rw [hleq, List.nodup_append] at hnd
    exact fun hm ↦ hnd.2.2 x hm x List.mem_cons_self rfl
  have htw : ∀ (a b : List α), x ∉ a → (a ++ x :: b).takeWhile (fun z ↦ decide (z ≠ x)) = a := by
    intro a b; induction a with
    | nil => intro _; simp
    | cons u us ih =>
      intro hnot
      have hux : u ≠ x := fun h ↦ hnot (h ▸ List.mem_cons_self)
      rw [List.cons_append, List.takeWhile_cons]
      simp only [hux, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact congrArg (u :: ·) (ih (fun hm ↦ hnot (List.mem_cons_of_mem _ hm)))
  rw [prefixTo, hleq, htw P₁.dropLast P₂.tail hxnot, ← h1eq]

/-- `prefixTo` on an append when `x` already appears in the left list. -/
theorem prefixTo_append_of_mem {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hx : x ∈ l₁) : prefixTo (l₁ ++ l₂) x = prefixTo l₁ x := by
  unfold prefixTo; congr 1
  induction l₁ with
  | nil => cases hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp
    · rw [List.cons_append, List.takeWhile_cons, List.takeWhile_cons]
      simp only [hax, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        ih (List.mem_cons.mp hx |>.resolve_left (Ne.symm hax))]

/-- `prefixTo` on an append when `x` does not appear in the left list. -/
theorem prefixTo_append_of_notMem {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {x : α}
    (hx : x ∉ l₁) : prefixTo (l₁ ++ l₂) x = l₁ ++ prefixTo l₂ x := by
  unfold prefixTo; rw [← List.append_assoc]; congr 1
  induction l₁ with
  | nil => simp
  | cons a as ih =>
    have hax : a ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    rw [List.cons_append, List.takeWhile_cons]
    simp only [hax, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    exact congrArg (a :: ·) (ih (fun hm ↦ hx (List.mem_cons_of_mem _ hm)))

/-- `prefixTo` commutes with injective `List.map`. -/
theorem prefixTo_map {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) (x : α) :
    prefixTo (l.map f) (f x) = (prefixTo l x).map f := by
  unfold prefixTo; rw [List.map_append, List.map_singleton]; congr 1
  induction l with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp
    · rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons]
      simp only [hax, hf.ne hax, ne_eq, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, ih]

/-- For a nodup list ending at `x`, `prefixTo l x = l`. -/
theorem prefixTo_self_end {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hnd : l.Nodup) (hlast : l.getLast? = some x) : prefixTo l x = l :=
  prefixTo_eq_of_split (P₂ := [x]) hnd (by simp) hlast

/-- `pathParity` of `l₁ ++ l₂` when `l₁ ≠ []`. -/
theorem pathParity_append_of_ne_nil {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) :
    pathParity (l₁ ++ l₂) = pathParity l₁ + (l₂.length : ZMod 2) := by
  simp only [pathParity_eq_length, List.length_append]
  have hpos : 1 ≤ l₁.length := List.length_pos_of_ne_nil h₁
  have hsub : l₁.length + l₂.length - 1 = (l₁.length - 1) + l₂.length := by omega
  rw [hsub, Nat.cast_add]

/-- Tail length cast to `ZMod 2` equals `pathParity` for nonempty lists. -/
theorem length_tail_cast_eq_pathParity {α : Type*} {l : List α} :
    (l.tail.length : ZMod 2) = pathParity l := by simp [pathParity_eq_length]

end ProjectionDefs

end Papers.arxiv_2407_00237
