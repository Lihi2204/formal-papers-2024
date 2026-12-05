module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuldeep S. Meel, Alexis de Colnet, "An
   FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs",
   arXiv:2406.16515, https://arxiv.org/abs/2406.16515. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16515.NFBDD
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Derivation Paths and Last Common Prefix Nodes (Section 4)

Formalizes Section 4 (`section:derivation_path`) of Kuldeep S. Meel and Alexis de Colnet,
*An FPRAS for Model Counting for Non-Deterministic Read-Once Branching Programs*
(`arXiv:2406.16515`):

* **Definition 1** (`main.tex:387-394`): the canonical derivation path `path(α, q)` of a model
  `α ∈ mod(q)` in a normalized nFBDD `B`.
* **Definition 2** (`main.tex:412-413`): the last common prefix node `lcpn(P, P')` of two
  derivation paths and the divergence fiber `I(α, q, ℓ)`.
* **Lemma 3** (`lemma:derivation_path`, `main.tex:421-426`):
  `|I(α, q, ℓ)| ≤ |mod(q)| / |mod(q_ℓ)|`.

## Main definitions

* `Papers.arxiv_2406_16515.EdgeTag`: directed edge label (`0`/`1`-branch or `∨`-child index).
* `Papers.arxiv_2406_16515.DerivPath`: vertex/edge sequence from `1`-sink upward.
* `Papers.arxiv_2406_16515.NormalNFBDD.derivationPath`: canonical derivation path `path(α, q)`.
* `Papers.arxiv_2406_16515.DerivPath.lcpnIdx`, `DerivPath.lcpn`: last common prefix index/node.
* `Papers.arxiv_2406_16515.NormalNFBDD.divergeSet`: the set `I(α, q, ℓ)`.

## Main results

* `Papers.arxiv_2406_16515.NormalNFBDD.derivationPath_injective`: distinct models have distinct
  derivation paths.
* `Papers.arxiv_2406_16515.NormalNFBDD.card_divergeSet_mul_le` and
  `Papers.arxiv_2406_16515.NormalNFBDD.card_divergeSet_le_div`: Lemma 3 (`lemma:derivation_path`).
-/

public section

namespace Papers.arxiv_2406_16515

open Finset

/-- Edge tag distinguishing outgoing edges of a node in a derivation path (distinguishing the
`0`-edge and `1`-edge of `ite(x, q', q')` even when both point to the same child `q'`). -/
inductive EdgeTag : Type
  /-- The `b`-branch of a decision node. -/
  | dec (b : Bool) : EdgeTag
  /-- The `idx`-th child edge of a `∨`-node. -/
  | orIdx (idx : ℕ) : EdgeTag
  deriving DecidableEq

/-- A derivation path `P = (V(P), E(P))` in `B`, listing vertices from the `1`-sink upward and
the corresponding sequence of edge tags. -/
@[ext]
structure DerivPath {n : ℕ} (B : NormalNFBDD n) : Type where
  /-- Vertex sequence `(q₀, q₁, ..., q_i)` with `q₀ = 1-sink` and `q_i = q`. -/
  verts : List (Fin B.numNodes)
  /-- Edge sequence `(e₁, ..., e_i)` connecting `q_{j-1}` to `q_j`. -/
  edges : List EdgeTag
  deriving DecidableEq

namespace DerivPath

/-- Helper computing the length of the longest common prefix of two vertex/edge sequences. -/
@[expose]
def lcpnIdxAux {α β : Type*} [DecidableEq α] [DecidableEq β] :
    List α → List β → List α → List β → ℕ
  | u :: v :: vs, e :: es, u' :: v' :: vs', e' :: es' =>
    if u = u' ∧ v = v' ∧ e = e' then 1 + lcpnIdxAux (v :: vs) es (v' :: vs') es' else 0
  | _, _, _, _ => 0

/-- The index `i` of the last common prefix node `lcpn(P, P')` (Definition 2). -/
@[expose]
def lcpnIdx {n : ℕ} {B : NormalNFBDD n} (P P' : DerivPath B) : ℕ :=
  lcpnIdxAux P.verts P.edges P'.verts P'.edges

/-- The last common prefix node `lcpn(P, P')` (Definition 2, `main.tex:412-413`), defaulting to
`B.oneSink` if `P.verts` is empty. -/
@[expose]
def lcpn {n : ℕ} {B : NormalNFBDD n} (P P' : DerivPath B) : Fin B.numNodes :=
  P.verts.getD (lcpnIdx P P') B.oneSink

/-- `lcpnIdxAux` is bounded by the left edge-list length. -/
theorem lcpnIdxAux_le_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (vs vs' : List α) (es es' : List β) : lcpnIdxAux vs es vs' es' ≤ es.length := by
  induction es generalizing vs vs' es' with
  | nil => cases vs <;> cases vs' <;> simp [lcpnIdxAux]
  | cons e rest ih =>
    cases vs with
    | nil => simp [lcpnIdxAux]
    | cons u vs1 =>
      cases vs1 with
      | nil => simp [lcpnIdxAux]
      | cons v vs2 =>
        cases vs' with
        | nil => simp [lcpnIdxAux]
        | cons u' vs1' =>
          cases vs1' with
          | nil => simp [lcpnIdxAux]
          | cons v' vs2' =>
            cases es' with
            | nil => simp [lcpnIdxAux]
            | cons e' rest' =>
              simp only [lcpnIdxAux, List.length_cons]
              split_ifs
              · have := ih (v :: vs2) (v' :: vs2') rest'
                omega
              · exact Nat.zero_le _

/-- `lcpnIdxAux` is symmetric. -/
theorem lcpnIdxAux_comm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (vs vs' : List α) (es es' : List β) :
    lcpnIdxAux vs es vs' es' = lcpnIdxAux vs' es' vs es := by
  induction es generalizing vs vs' es' with
  | nil =>
    cases vs with
    | nil =>
      cases vs' with
      | nil => cases es' <;> rfl
      | cons u' vs1' => cases vs1' <;> cases es' <;> rfl
    | cons u vs1 =>
      cases vs1 with
      | nil =>
        cases vs' with
        | nil => cases es' <;> rfl
        | cons u' vs1' => cases vs1' <;> cases es' <;> rfl
      | cons v vs2 =>
        cases vs' with
        | nil => rfl
        | cons u' vs1' =>
          cases vs1' with
          | nil => rfl
          | cons v' vs2' => cases es' <;> rfl
  | cons e rest ih =>
    cases vs with
    | nil =>
      cases vs' with
      | nil => rfl
      | cons u' vs1' =>
        cases vs1' <;> cases es' <;> rfl
    | cons u vs1 =>
      cases vs1 with
      | nil =>
        cases vs' with
        | nil => rfl
        | cons u' vs1' =>
          cases vs1' <;> cases es' <;> rfl
      | cons v vs2 =>
        cases vs' with
        | nil => rfl
        | cons u' vs1' =>
          cases vs1' with
          | nil => rfl
          | cons v' vs2' =>
            cases es' with
            | nil => rfl
            | cons e' rest' =>
              simp only [lcpnIdxAux]
              by_cases h : u = u' ∧ v = v' ∧ e = e'
              · rcases h with ⟨rfl, rfl, rfl⟩
                simp only [and_self, ↓reduceIte, ih (v :: vs2) (v :: vs2') rest']
              · have h' : ¬(u' = u ∧ v' = v ∧ e' = e) :=
                  fun ⟨a, b, c⟩ => h ⟨a.symm, b.symm, c.symm⟩
                simp [h, h']

/-- Appending one vertex and one edge to two equal-length paths: if the prefixes are equal and the
new steps differ, `lcpnIdx` is the prefix length; if the prefixes differ, `lcpnIdx` is unchanged. -/
theorem lcpnIdxAux_append_singleton {α β : Type*} [DecidableEq α] [DecidableEq β]
    (vs vs' : List α) (es es' : List β) (hv : vs.length = es.length + 1)
    (hv' : vs'.length = es'.length + 1) (hlen : es.length = es'.length)
    (hhead : vs.head? = vs'.head?) (q q' : α) (e e' : β) :
    lcpnIdxAux (vs ++ [q]) (es ++ [e]) (vs' ++ [q']) (es' ++ [e']) =
      if vs = vs' ∧ es = es' then
        if q = q' ∧ e = e' then es.length + 1 else es.length
      else lcpnIdxAux vs es vs' es' := by
  induction es generalizing vs vs' es' with
  | nil =>
    cases es' with
    | cons _ _ => simp at hlen
    | nil =>
      cases vs with
      | nil => simp at hv
      | cons u vs1 =>
        cases vs1 with
        | cons _ _ => simp at hv
        | nil =>
          cases vs' with
          | nil => simp at hv'
          | cons u' vs1' =>
            cases vs1' with
            | cons _ _ => simp at hv'
            | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              simp [lcpnIdxAux]
  | cons e1 rest ih =>
    cases es' with
    | nil => simp at hlen
    | cons e1' rest' =>
      cases vs with
      | nil => simp at hv
      | cons u vs1 =>
        cases vs1 with
        | nil => simp at hv
        | cons v vs2 =>
          cases vs' with
          | nil => simp at hv'
          | cons u' vs1' =>
            cases vs1' with
            | nil => simp at hv'
            | cons v' vs2' =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              simp only [List.length_cons] at hv hv' hlen
              simp only [List.cons_append, lcpnIdxAux, true_and, List.length_cons, List.cons.injEq]
              by_cases hstep : v = v' ∧ e1 = e1'
              · rcases hstep with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceIte, true_and]
                have hrec := ih (v :: vs2) (v :: vs2') rest' (by simp; omega) (by simp; omega)
                  (by omega) rfl
                simp only [List.cons_append, List.cons.injEq, true_and] at hrec
                rw [hrec]
                split_ifs <;> omega
              · have hnot : ¬((v = v' ∧ vs2 = vs2') ∧ (e1 = e1' ∧ rest = rest')) :=
                  fun h => hstep ⟨h.1.1, h.2.1⟩
                simp [hstep, hnot]

/-- Vertices agree at all indices `≤ lcpnIdxAux` when heads match. -/
theorem getElem_eq_of_le_lcpnIdxAux {α β : Type*} [DecidableEq α] [DecidableEq β]
    {vs vs' : List α} {es es' : List β} (hhead : vs.head? = vs'.head?)
    {j : ℕ} (hj : j ≤ lcpnIdxAux vs es vs' es') (h1 : j < vs.length) (h2 : j < vs'.length) :
    vs[j]'h1 = vs'[j]'h2 := by
  induction j generalizing vs vs' es es' with
  | zero =>
    cases vs with
    | nil => simp at h1
    | cons u _ =>
      cases vs' with
      | nil => simp at h2
      | cons u' _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact hhead
  | succ j' ih =>
    cases vs with
    | nil => simp at h1
    | cons u vs1 =>
      cases vs1 with
      | nil => simp [lcpnIdxAux] at hj
      | cons v vs2 =>
        cases vs' with
        | nil => simp at h2
        | cons u' vs1' =>
          cases vs1' with
          | nil => simp [lcpnIdxAux] at hj
          | cons v' vs2' =>
            cases es with
            | nil => simp [lcpnIdxAux] at hj
            | cons e rest =>
              cases es' with
              | nil => simp [lcpnIdxAux] at hj
              | cons e' rest' =>
                simp only [lcpnIdxAux] at hj
                split_ifs at hj with hstep
                · rcases hstep with ⟨rfl, rfl, rfl⟩
                  exact ih (vs := v :: vs2) (vs' := v :: vs2') (es := rest) (es' := rest')
                    rfl (by omega) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                · omega

/-- Edges agree at all indices `< lcpnIdxAux`. -/
theorem edges_getElem_eq_of_lt_lcpnIdxAux {α β : Type*} [DecidableEq α] [DecidableEq β]
    {vs vs' : List α} {es es' : List β}
    {j : ℕ} (hj : j < lcpnIdxAux vs es vs' es') (h1 : j < es.length) (h2 : j < es'.length) :
    es[j]'h1 = es'[j]'h2 := by
  induction j generalizing vs vs' es es' with
  | zero =>
    cases vs with
    | nil => simp [lcpnIdxAux] at hj
    | cons u vs1 =>
      cases vs1 with
      | nil => simp [lcpnIdxAux] at hj
      | cons v vs2 =>
        cases vs' with
        | nil => simp [lcpnIdxAux] at hj
        | cons u' vs1' =>
          cases vs1' with
          | nil => simp [lcpnIdxAux] at hj
          | cons v' vs2' =>
            cases es with
            | nil => simp at h1
            | cons e rest =>
              cases es' with
              | nil => simp at h2
              | cons e' rest' =>
                simp only [lcpnIdxAux] at hj
                split_ifs at hj with hstep
                · exact hstep.2.2
                · omega
  | succ j' ih =>
    cases vs with
    | nil => simp [lcpnIdxAux] at hj
    | cons u vs1 =>
      cases vs1 with
      | nil => simp [lcpnIdxAux] at hj
      | cons v vs2 =>
        cases vs' with
        | nil => simp [lcpnIdxAux] at hj
        | cons u' vs1' =>
          cases vs1' with
          | nil => simp [lcpnIdxAux] at hj
          | cons v' vs2' =>
            cases es with
            | nil => simp at h1
            | cons e rest =>
              cases es' with
              | nil => simp at h2
              | cons e' rest' =>
                simp only [lcpnIdxAux] at hj
                split_ifs at hj with hstep
                · rcases hstep with ⟨rfl, rfl, rfl⟩
                  exact ih (vs := v :: vs2) (vs' := v :: vs2') (es := rest) (es' := rest')
                    (by omega) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
                · omega

/-- `lcpnIdxAux` equals `es.length` iff equal-length paths with matching heads are identical. -/
theorem lcpnIdxAux_eq_length_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {vs vs' : List α} {es es' : List β} (hv : vs.length = es.length + 1)
    (hv' : vs'.length = es'.length + 1) (hlen : es.length = es'.length)
    (hhead : vs.head? = vs'.head?) :
    lcpnIdxAux vs es vs' es' = es.length ↔ vs = vs' ∧ es = es' := by
  induction es generalizing vs vs' es' with
  | nil =>
    cases es' with
    | cons _ _ => simp at hlen
    | nil =>
      cases vs with
      | nil => simp at hv
      | cons u vs1 =>
        cases vs1 with
        | cons _ _ => simp at hv
        | nil =>
          cases vs' with
          | nil => simp at hv'
          | cons u' vs1' =>
            cases vs1' with
            | cons _ _ => simp at hv'
            | nil =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              simp [lcpnIdxAux]
  | cons e rest ih =>
    cases es' with
    | nil => simp at hlen
    | cons e' rest' =>
      cases vs with
      | nil => simp at hv
      | cons u vs1 =>
        cases vs1 with
        | nil => simp at hv
        | cons v vs2 =>
          cases vs' with
          | nil => simp at hv'
          | cons u' vs1' =>
            cases vs1' with
            | nil => simp at hv'
            | cons v' vs2' =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              simp only [List.length_cons] at hv hv' hlen
              simp only [lcpnIdxAux, true_and, List.length_cons, List.cons.injEq]
              by_cases hstep : v = v' ∧ e = e'
              · rcases hstep with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceIte, true_and]
                have hrec := ih (vs := v :: vs2) (vs' := v :: vs2') (es' := rest')
                  (by simp; omega) (by simp; omega) (by omega) rfl
                simp only [List.cons.injEq, true_and] at hrec
                rw [Nat.add_comm 1, Nat.add_right_cancel_iff]
                exact hrec
              · have hnot : ¬((v = v' ∧ vs2 = vs2') ∧ (e = e' ∧ rest = rest')) :=
                  fun h => hstep ⟨h.1.1, h.2.1⟩
                simp [hstep, hnot]

/-- Extending two equal-length derivation paths by one step preserves `lcpn` whenever equal
prefixes receive distinct steps. -/
theorem lcpn_append_of_ne {n : ℕ} {B : NormalNFBDD n}
    (P₁ P₂ : DerivPath B) (L : ℕ)
    (hv1 : P₁.verts.length = L + 1) (he1 : P₁.edges.length = L)
    (hv2 : P₂.verts.length = L + 1) (he2 : P₂.edges.length = L)
    (hhead : P₁.verts.head? = P₂.verts.head?)
    (q₁ q₂ : Fin B.numNodes) (e₁ e₂ : EdgeTag)
    (hstep_ne : P₁ = P₂ → ¬(q₁ = q₂ ∧ e₁ = e₂)) :
    lcpn ⟨P₁.verts ++ [q₁], P₁.edges ++ [e₁]⟩ ⟨P₂.verts ++ [q₂], P₂.edges ++ [e₂]⟩ =
      lcpn P₁ P₂ := by
  unfold lcpn lcpnIdx
  rw [lcpnIdxAux_append_singleton P₁.verts P₂.verts P₁.edges P₂.edges
    (by omega) (by omega) (by omega) hhead q₁ q₂ e₁ e₂]
  have hget : ∀ k ≤ L, (P₁.verts ++ [q₁]).getD k B.oneSink = P₁.verts.getD k B.oneSink := by
    intro k hk
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega : k < P₁.verts.length)]
  by_cases hEq : P₁.verts = P₂.verts ∧ P₁.edges = P₂.edges
  · have hPeq : P₁ = P₂ := DerivPath.ext hEq.1 hEq.2
    have hnot := hstep_ne hPeq
    have hidx : lcpnIdxAux P₁.verts P₁.edges P₂.verts P₂.edges = L := by
      rw [← he1]
      exact (lcpnIdxAux_eq_length_iff (by omega) (by omega) (by omega) hhead).mpr hEq
    have hif : (if P₁.verts = P₂.verts ∧ P₁.edges = P₂.edges then
        if q₁ = q₂ ∧ e₁ = e₂ then P₁.edges.length + 1 else P₁.edges.length
      else lcpnIdxAux P₁.verts P₁.edges P₂.verts P₂.edges) = L := by
      simp [hEq, hnot, he2]
    rw [hif, hidx]
    exact hget L le_rfl
  · simp only [hEq, ↓reduceIte]
    have hle : lcpnIdxAux P₁.verts P₁.edges P₂.verts P₂.edges ≤ L :=
      (lcpnIdxAux_le_left _ _ _ _).trans_eq he1
    exact hget _ hle

end DerivPath

namespace NormalNFBDD

variable {n : ℕ} (B : NormalNFBDD n)

/-! ### First child of a `∨`-node accepting an assignment -/

/-- The smallest index `idx` in `cs` such that `α ∈ B.mods cs[idx]`, or `cs.length` if none. -/
def firstChildIdx (cs : List (Fin B.numNodes)) (α : PartialAssign n) : ℕ :=
  match cs with
  | [] => 0
  | c :: rest => if α ∈ B.mods c then 0 else 1 + firstChildIdx rest α

/-- Specification of `firstChildIdx` when `α` belongs to some child's model set. -/
theorem firstChildIdx_spec {cs : List (Fin B.numNodes)} {α : PartialAssign n}
    (hex : ∃ c ∈ cs, α ∈ B.mods c) :
    ∃ hlt : B.firstChildIdx cs α < cs.length,
      α ∈ B.mods (cs[B.firstChildIdx cs α]'hlt) ∧
      ∀ (j : ℕ) (hj : j < B.firstChildIdx cs α), α ∉ B.mods (cs[j]'(hj.trans hlt)) := by
  induction cs with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons c rest ih =>
    by_cases hc : α ∈ B.mods c
    · refine ⟨by simp [firstChildIdx, hc], by simp [firstChildIdx, hc], ?_⟩
      intro j hj
      simp [firstChildIdx, hc] at hj
    · have hex' : ∃ d ∈ rest, α ∈ B.mods d := by
        obtain ⟨d, hd, hαd⟩ := hex
        rcases List.mem_cons.mp hd with rfl | hd
        · exact absurd hαd hc
        · exact ⟨d, hd, hαd⟩
      obtain ⟨hlt, hmem, hmin⟩ := ih hex'
      have hidx : B.firstChildIdx (c :: rest) α = 1 + B.firstChildIdx rest α := by
        simp [firstChildIdx, hc]
      refine ⟨by rw [hidx]; simp; omega, ?_, ?_⟩
      · simpa [hidx, Nat.add_comm 1] using hmem
      · intro j hj
        rw [hidx] at hj
        cases j with
        | zero => exact hc
        | succ j' =>
          simpa using hmin j' (by omega)

/-- Uniqueness of `firstChildIdx`: if `α ∈ mod(cs[idx])` and `α ∉ mod(cs[j])` for all `j < idx`,
then `firstChildIdx cs α = idx`. -/
theorem firstChildIdx_eq_of_min {cs : List (Fin B.numNodes)} {α : PartialAssign n}
    {idx : ℕ} (hidx : idx < cs.length) (hmem : α ∈ B.mods (cs[idx]'hidx))
    (hmin : ∀ (j : ℕ) (hj : j < idx), α ∉ B.mods (cs[j]'(hj.trans hidx))) :
    B.firstChildIdx cs α = idx := by
  obtain ⟨hlt, hmem', hmin'⟩ := B.firstChildIdx_spec ⟨cs[idx]'hidx, List.getElem_mem hidx, hmem⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
  · exact hmin _ hlt' hmem'
  · exact hmin' idx hgt' hmem

/-! ### Definition 1: Canonical derivation path `path(α, q)` -/

/-- The canonical derivation path `path(α, q)` for `q ∈ B` and `α ∈ mod(q)`
(Definition 1, `main.tex:387-394`). -/
def derivationPath (q : Fin B.numNodes) (α : PartialAssign n) : DerivPath B :=
  match hk : B.kind q with
  | .sink0 => ⟨[B.zeroSink], []⟩
  | .sink1 => ⟨[B.oneSink], []⟩
  | .decision x q1 q0 =>
    let b := toTotalAssign α x
    let child := if b then q1 else q0
    have hlt : child.val < q.val := by
      dsimp only [child]
      cases b <;> exact B.isDag q _ (by rw [hk]; simp)
    let P := derivationPath child (eraseAssign α x)
    ⟨P.verts ++ [q], P.edges ++ [.dec b]⟩
  | .orNode cs =>
    let idx := B.firstChildIdx cs α
    if hlt : idx < cs.length then
      let c := cs[idx]'hlt
      have hclt : c.val < q.val := B.isDag q c (by rw [hk]; exact List.getElem_mem hlt)
      let P := derivationPath c α
      ⟨P.verts ++ [q], P.edges ++ [.orIdx idx]⟩
    else
      ⟨[q], []⟩
termination_by q.val

/-- Unfolding `derivationPath` at the `1`-sink. -/
@[simp]
theorem derivationPath_oneSink (α : PartialAssign n) :
    B.derivationPath B.oneSink α = ⟨[B.oneSink], []⟩ := by
  rw [derivationPath]
  split <;> rename_i h <;> rw [B.kind_oneSink] at h <;> cases h

/-- Unfolding `derivationPath` at a decision node `q = ite(x, q₁, q₀)`. -/
theorem derivationPath_decision {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) (α : PartialAssign n) :
    B.derivationPath q α =
      let b := toTotalAssign α x
      let P := B.derivationPath (if b then q1 else q0) (eraseAssign α x)
      ⟨P.verts ++ [q], P.edges ++ [.dec b]⟩ := by
  conv_lhs => rw [derivationPath]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  rfl

/-- Unfolding `derivationPath` at a `∨`-node `q` for `α ∈ mod(q)`. -/
theorem derivationPath_orNode {q : Fin B.numNodes} {cs : List (Fin B.numNodes)}
    (hk : B.kind q = .orNode cs) {α : PartialAssign n} (hα : α ∈ B.mods q) :
    ∃ hlt : B.firstChildIdx cs α < cs.length,
      B.derivationPath q α =
        let P := B.derivationPath (cs[B.firstChildIdx cs α]'hlt) α
        ⟨P.verts ++ [q], P.edges ++ [.orIdx (B.firstChildIdx cs α)]⟩ := by
  have hex : ∃ c ∈ cs, α ∈ B.mods c := (B.mem_mods_orNode hk α).mp hα
  obtain ⟨hlt, _, _⟩ := B.firstChildIdx_spec hex
  refine ⟨hlt, ?_⟩
  conv_lhs => rw [derivationPath]
  split <;> rename_i h <;> rw [hk] at h <;> cases h
  simp only [hlt, ↓reduceDIte]

/-- For a decision node `q = ite(x, q₁, q₀)` and `α ∈ mod(q)`, `eraseAssign α x` is a model of the
selected child `q_{α(x)}` (which is therefore not the `0`-sink). -/
theorem eraseAssign_mem_mods_child {q q1 q0 : Fin B.numNodes} {x : Fin n}
    (hk : B.kind q = .decision x q1 q0) {α : PartialAssign n} (hα : α ∈ B.mods q) :
    let b := toTotalAssign α x
    let child := if b then q1 else q0
    α x = some b ∧ child ≠ B.zeroSink ∧ eraseAssign α x ∈ B.mods child := by
  have hmem := (B.mods_decision hk ▸ hα)
  have hfree := B.isFree q x q1 q0 hk
  rw [Finset.mem_union,
    mem_tensorAssign_iff (fun β hβ => by rw [(B.mem_mods.mp hβ).1]; exact hfree.1),
    mem_tensorAssign_iff (fun β hβ => by rw [(B.mem_mods.mp hβ).1]; exact hfree.2)] at hmem
  rcases hmem with ⟨hx, hmod⟩ | ⟨hx, hmod⟩
  · have hb : toTotalAssign α x = true := toTotalAssign_of_some hx
    have hne : q1 ≠ B.zeroSink := fun h0 => by rw [h0, B.mods_zeroSink] at hmod; simp at hmod
    dsimp only
    simp only [hb, ↓reduceIte]
    exact ⟨hx, hne, hmod⟩
  · have hb : toTotalAssign α x = false := toTotalAssign_of_some hx
    have hne : q0 ≠ B.zeroSink := fun h0 => by rw [h0, B.mods_zeroSink] at hmod; simp at hmod
    dsimp only
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hx, hne, hmod⟩

/-- Comprehensive structural invariants of `B.derivationPath q α` for `α ∈ B.mods q`:
1. `verts.length = B.layer q + 1`, `edges.length = B.layer q`;
2. `verts[0] = B.oneSink` and `verts[B.layer q] = q`;
3. `B.layer verts[j] = j` and `verts[j] ≠ B.zeroSink` for all `j ≤ B.layer q`;
4. `B.var verts[j] ⊆ B.var q`, `verts[j] ∈ insert q (B.descendants q)` (and in `B.descendants q`
   for `j < B.layer q`);
5. `restrictAssign α (B.var verts[j]) ∈ B.mods verts[j]` and its derivation path is the `j`-prefix;
6. For any `γ ∈ B.mods verts[j]`,
   `mergeAssign γ (restrictAssign α (B.var q \ B.var verts[j])) ∈ B.mods q`. -/
theorem derivationPath_spec (q : Fin B.numNodes) {α : PartialAssign n} (hα : α ∈ B.mods q) :
    let P := B.derivationPath q α
    P.verts.length = B.layer q + 1 ∧
    P.edges.length = B.layer q ∧
    P.verts.head? = some B.oneSink ∧
    (∀ j ≤ B.layer q,
      ∃ hv : j < P.verts.length,
        let qj := P.verts[j]'hv
        B.layer qj = j ∧
        qj ≠ B.zeroSink ∧
        (j = B.layer q → qj = q) ∧
        (j < B.layer q → qj ∈ B.descendants q) ∧
        B.var qj ⊆ B.var q ∧
        restrictAssign α (B.var qj) ∈ B.mods qj ∧
        (B.derivationPath qj (restrictAssign α (B.var qj))).verts = P.verts.take (j + 1) ∧
        (B.derivationPath qj (restrictAssign α (B.var qj))).edges = P.edges.take j ∧
        (∀ γ ∈ B.mods qj,
          mergeAssign γ (restrictAssign α (B.var q \ B.var qj)) ∈ B.mods q)) := by
  induction hqv : q.val using Nat.strong_induction_on generalizing q α with
  | ind k ih =>
    subst hqv
    cases hk : B.kind q with
    | sink0 =>
      rw [(B.sink0_iff q).mp hk, B.mods_zeroSink] at hα; simp at hα
    | sink1 =>
      have hq1 : q = B.oneSink := (B.sink1_iff q).mp hk
      subst hq1
      rw [B.mods_oneSink, Finset.mem_singleton] at hα
      subst hα
      refine ⟨by simp, by simp, by simp, fun j hj => ?_⟩
      rw [B.layer_oneSink] at hj
      have hj0 : j = 0 := Nat.le_zero.mp hj
      subst hj0
      refine ⟨by simp, by simp, by simp [B.zeroSink_ne_oneSink.symm], fun _ => by simp,
        fun h => by simp at h, by simp, ?_, by simp, by simp, ?_⟩
      · simp
      · intro γ hγ
        simp only [derivationPath_oneSink, List.getElem_cons_zero] at hγ ⊢
        rw [B.mods_oneSink, Finset.mem_singleton] at hγ
        subst hγ
        simp
    | decision x q1 q0 =>
      obtain ⟨hαx, hch_ne0, hα'_mod⟩ := B.eraseAssign_mem_mods_child hk hα
      set b := toTotalAssign α x
      set child := if b then q1 else q0
      set α' := eraseAssign α x
      have hch_mem : child = q1 ∨ child = q0 := by
        dsimp only [child]; cases b <;> simp
      have hch_lt : child.val < q.val :=
        B.isDag q child (by rw [hk]; rcases hch_mem with h | h <;> simp [h])
      have hlayer : B.layer child + 1 = B.layer q :=
        B.layer_child_of_decision hk hch_mem hch_ne0
      have hvar_ch : B.var child = (B.var q).erase x := by
        rcases hch_mem with h | h
        · rw [h]; exact (B.isOneComplete.2.1 q x q1 q0 hk).1 (h ▸ hch_ne0)
        · rw [h]; exact (B.isOneComplete.2.1 q x q1 q0 hk).2 (h ▸ hch_ne0)
      have hx_not_ch : x ∉ B.var child := by
        have hfree := B.isFree q x q1 q0 hk
        rcases hch_mem with h | h <;> rw [h]
        · exact hfree.1
        · exact hfree.2
      have hPeq : B.derivationPath q α =
          ⟨(B.derivationPath child α').verts ++ [q],
           (B.derivationPath child α').edges ++ [.dec b]⟩ := B.derivationPath_decision hk α
      obtain ⟨hlenV, hlenE, hhead, hspec⟩ := ih child.val hch_lt child hα'_mod rfl
      refine ⟨by rw [hPeq]; simp [hlenV, hlayer], by rw [hPeq]; simp [hlenE, hlayer], ?_, ?_⟩
      · rw [hPeq]
        have hne : (B.derivationPath child α').verts ≠ [] := by
          intro he; rw [he] at hlenV; simp at hlenV
        rw [List.head?_append_of_ne_nil _ hne]
        exact hhead
      · intro j hj
        by_cases hjlt : j ≤ B.layer child
        · obtain ⟨hv_ch, hlj, hne0, _, hdesc_ch, hvar_sub, hmod_ch, htakeV, htakeE, hmerge_ch⟩ :=
            hspec j hjlt
          have hv : j < (B.derivationPath q α).verts.length := by
            rw [hPeq]; simp; omega
          have hget : (B.derivationPath q α).verts[j]'hv =
              (B.derivationPath child α').verts[j]'hv_ch := by
            simp only [hPeq, List.getElem_append_left hv_ch]
          set qj := (B.derivationPath child α').verts[j]'hv_ch
          have hvar_sub_q : B.var qj ⊆ B.var q :=
            hvar_sub.trans (hvar_ch.symm ▸ Finset.erase_subset x (B.var q))
          have hrestrict_eq : restrictAssign α (B.var qj) = restrictAssign α' (B.var qj) := by
            funext y
            by_cases hy : y ∈ B.var qj
            · have hyne : y ≠ x := fun h => hx_not_ch (hvar_sub (h ▸ hy))
              simp [hy, α', hyne]
            · simp [hy]
          refine ⟨hv, by rw [hget]; exact hlj, by rw [hget]; exact hne0,
            fun h => by omega, ?_, by rw [hget]; exact hvar_sub_q, ?_, ?_, ?_, ?_⟩
          · intro _
            rw [hget]
            have hch_in : child ∈ (B.kind q).children := by
              rw [hk]; rcases hch_mem with h | h <;> simp [h]
            by_cases heq : j = B.layer child
            · have : qj = child := (hspec j hjlt).choose_spec.2.2.1 heq
              rw [this]
              exact B.mem_descendants_of_mem_children hch_in
            · exact B.mem_descendants_trans (B.mem_descendants_of_mem_children hch_in)
                (hdesc_ch (by omega))
          · rw [hget, hrestrict_eq]; exact hmod_ch
          · rw [hget, hrestrict_eq, htakeV, hPeq]
            simp only [List.take_append_of_le_length (by rw [hlenV]; omega : j + 1 ≤ _)]
          · rw [hget, hrestrict_eq, htakeE, hPeq]
            simp only [List.take_append_of_le_length (by rw [hlenE]; omega : j ≤ _)]
          · intro γ hγ
            rw [hget] at hγ ⊢
            have hmem_ch := hmerge_ch γ hγ
            have hdom_ch : assignDomain (mergeAssign γ (restrictAssign α' (B.var child \ B.var qj)))
                = B.var child := (B.mem_mods.mp hmem_ch).1
            have hmerge_ext :
                extendAssign (mergeAssign γ (restrictAssign α' (B.var child \ B.var qj))) x b =
                mergeAssign γ (restrictAssign α (B.var q \ B.var qj)) := by
              funext y
              by_cases hyx : y = x
              · rcases hyx with rfl
                have hx_not_qj : y ∉ B.var qj := fun h => hx_not_ch (hvar_sub h)
                have hγx : γ y = none := by
                  have : y ∉ assignDomain γ := by rw [(B.mem_mods.mp hγ).1]; exact hx_not_qj
                  rwa [mem_assignDomain, Option.isSome_iff_ne_none, not_not] at this
                have hx_in_q : y ∈ B.var q := by
                  rw [B.var_decision hk]; exact Finset.mem_insert_self _ _
                rw [extendAssign_self, mergeAssign_of_none hγx,
                  restrictAssign_of_mem (Finset.mem_sdiff.mpr ⟨hx_in_q, hx_not_qj⟩), hαx]
              · have hiff : y ∈ B.var child \ B.var qj ↔ y ∈ B.var q \ B.var qj := by
                  simp [hvar_ch, Finset.mem_sdiff, Finset.mem_erase, hyx]
                by_cases hys : y ∈ B.var q \ B.var qj
                · have hys' : y ∈ B.var child \ B.var qj := hiff.mpr hys
                  rw [extendAssign_of_ne _ _ hyx, mergeAssign_at, mergeAssign_at,
                    restrictAssign_of_mem hys', restrictAssign_of_mem hys]
                  simp [α', hyx]
                · have hys' : y ∉ B.var child \ B.var qj := fun h => hys (hiff.mp h)
                  rw [extendAssign_of_ne _ _ hyx, mergeAssign_at, mergeAssign_at,
                    restrictAssign_of_not_mem hys', restrictAssign_of_not_mem hys]
            rw [← hmerge_ext, B.mods_decision hk, Finset.mem_union]
            cases hb : b with
            | true =>
              left
              have hq1eq : child = q1 := by simp [child, hb]
              exact Finset.mem_image.mpr ⟨_, hq1eq ▸ hmem_ch, rfl⟩
            | false =>
              right
              have hq0eq : child = q0 := by simp [child, hb]
              exact Finset.mem_image.mpr ⟨_, hq0eq ▸ hmem_ch, rfl⟩
        · have hjeq : j = B.layer q := by omega
          subst hjeq
          have hv : B.layer q < (B.derivationPath q α).verts.length := by
            rw [hPeq]; simp [hlenV, hlayer]
          have hget : (B.derivationPath q α).verts[B.layer q]'hv = q := by
            have hidx : B.layer q = (B.derivationPath child α').verts.length := by omega
            simp only [hPeq, hidx]
            simp
          have hreq : restrictAssign α (B.var q) = α := by
            rw [← (B.mem_mods.mp hα).1]; exact restrictAssign_assignDomain α
          have hne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.kind_zeroSink] at hk; cases hk
          refine ⟨hv, by rw [hget], by rw [hget]; exact hne0, fun _ => hget, fun h => by omega,
            by rw [hget], by rw [hget, hreq]; exact hα, ?_, ?_, ?_⟩
          · rw [hget, hreq, List.take_of_length_le (by rw [hPeq]; simp [hlenV, hlayer])]
          · rw [hget, hreq, List.take_of_length_le (by rw [hPeq]; simp [hlenE, hlayer])]
          · intro γ hγ
            rw [hget] at hγ ⊢
            rw [Finset.sdiff_self, restrictAssign_empty, mergeAssign_empty_right]
            exact hγ
    | orNode cs =>
      obtain ⟨hlt_idx, hPeq⟩ := B.derivationPath_orNode hk hα
      have ⟨hlt_idx', hmod_c, _⟩ := B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)
      set idx := B.firstChildIdx cs α
      set c := cs[idx]'hlt_idx
      have hc_mem : c ∈ cs := List.getElem_mem hlt_idx
      have hc_lt : c.val < q.val := B.isDag q c (by rw [hk]; exact hc_mem)
      have hlayer : B.layer c + 1 = B.layer q := B.layer_child_of_orNode hk hc_mem
      have hvar_c : B.var c = B.var q := B.isOneComplete.2.2 q cs hk c hc_mem
      obtain ⟨hlenV, hlenE, hhead, hspec⟩ := ih c.val hc_lt c hmod_c rfl
      refine ⟨by rw [hPeq]; simp [hlenV, hlayer], by rw [hPeq]; simp [hlenE, hlayer], ?_, ?_⟩
      · rw [hPeq]
        have hne : (B.derivationPath c α).verts ≠ [] := by
          intro he; rw [he] at hlenV; simp at hlenV
        rw [List.head?_append_of_ne_nil _ hne]
        exact hhead
      · intro j hj
        by_cases hjlt : j ≤ B.layer c
        · obtain ⟨hv_c, hlj, hne0, _, hdesc_c, hvar_sub, hmod_cj, htakeV, htakeE, hmerge_c⟩ :=
            hspec j hjlt
          have hv : j < (B.derivationPath q α).verts.length := by
            rw [hPeq]; simp; omega
          have hget : (B.derivationPath q α).verts[j]'hv =
              (B.derivationPath c α).verts[j]'hv_c := by
            simp only [hPeq, List.getElem_append_left hv_c]
          set qj := (B.derivationPath c α).verts[j]'hv_c
          refine ⟨hv, by rw [hget]; exact hlj, by rw [hget]; exact hne0, fun h => by omega, ?_,
            by rw [hget, ← hvar_c]; exact hvar_sub, by rw [hget]; exact hmod_cj, ?_, ?_, ?_⟩
          · intro _
            rw [hget]
            have hc_in : c ∈ (B.kind q).children := by rw [hk]; exact hc_mem
            by_cases heq : j = B.layer c
            · have : qj = c := (hspec j hjlt).choose_spec.2.2.1 heq
              rw [this]
              exact B.mem_descendants_of_mem_children hc_in
            · exact B.mem_descendants_trans (B.mem_descendants_of_mem_children hc_in)
                (hdesc_c (by omega))
          · rw [hget, htakeV, hPeq]
            simp only [List.take_append_of_le_length (by rw [hlenV]; omega : j + 1 ≤ _)]
          · rw [hget, htakeE, hPeq]
            simp only [List.take_append_of_le_length (by rw [hlenE]; omega : j ≤ _)]
          · intro γ hγ
            rw [hget] at hγ ⊢
            rw [← hvar_c]
            exact B.mods_subset_of_orNode hk hc_mem (hmerge_c γ hγ)
        · have hjeq : j = B.layer q := by omega
          subst hjeq
          have hv : B.layer q < (B.derivationPath q α).verts.length := by
            rw [hPeq]; simp [hlenV, hlayer]
          have hget : (B.derivationPath q α).verts[B.layer q]'hv = q := by
            have hidx : B.layer q = (B.derivationPath c α).verts.length := by omega
            simp only [hPeq, hidx]
            simp
          have hreq : restrictAssign α (B.var q) = α := by
            rw [← (B.mem_mods.mp hα).1]; exact restrictAssign_assignDomain α
          have hne0 : q ≠ B.zeroSink := fun h0 => by rw [h0, B.kind_zeroSink] at hk; cases hk
          refine ⟨hv, by rw [hget], by rw [hget]; exact hne0, fun _ => hget, fun h => by omega,
            by rw [hget], by rw [hget, hreq]; exact hα, ?_, ?_, ?_⟩
          · rw [hget, hreq, List.take_of_length_le (by rw [hPeq]; simp [hlenV, hlayer])]
          · rw [hget, hreq, List.take_of_length_le (by rw [hPeq]; simp [hlenE, hlayer])]
          · intro γ hγ
            rw [hget] at hγ ⊢
            rw [Finset.sdiff_self, restrictAssign_empty, mergeAssign_empty_right]
            exact hγ

/-- Distinct models of `q` have distinct derivation paths (`path(α, q)` uniquely determines `α`). -/
theorem derivationPath_injective {q : Fin B.numNodes} {α α' : PartialAssign n}
    (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q)
    (hEq : B.derivationPath q α = B.derivationPath q α') : α = α' := by
  induction hqv : q.val using Nat.strong_induction_on generalizing q α α' with
  | ind k ih =>
    subst hqv
    cases hk : B.kind q with
    | sink0 => rw [(B.sink0_iff q).mp hk, B.mods_zeroSink] at hα; simp at hα
    | sink1 =>
      have hq1 : q = B.oneSink := (B.sink1_iff q).mp hk
      subst hq1
      rw [B.mods_oneSink, Finset.mem_singleton] at hα hα'
      rw [hα, hα']
    | decision x q1 q0 =>
      obtain ⟨hαx, _, hα'_mod⟩ := B.eraseAssign_mem_mods_child hk hα
      obtain ⟨hα'x, _, hβ'_mod⟩ := B.eraseAssign_mem_mods_child hk hα'
      rw [B.derivationPath_decision hk α, B.derivationPath_decision hk α'] at hEq
      have hE : (B.derivationPath (if toTotalAssign α x then q1 else q0) (eraseAssign α x)).edges ++
          [.dec (toTotalAssign α x)] =
          (B.derivationPath (if toTotalAssign α' x then q1 else q0) (eraseAssign α' x)).edges ++
          [.dec (toTotalAssign α' x)] := congrArg DerivPath.edges hEq
      have hV : (B.derivationPath (if toTotalAssign α x then q1 else q0) (eraseAssign α x)).verts ++
          [q] =
          (B.derivationPath (if toTotalAssign α' x then q1 else q0) (eraseAssign α' x)).verts ++
          [q] := congrArg DerivPath.verts hEq
      have hEb := List.append_inj_right' hE rfl
      have hEc := List.append_inj_left' hE rfl
      have hVc := List.append_inj_left' hV rfl
      simp only [List.cons.injEq, EdgeTag.dec.injEq, and_true] at hEb
      have hchild_lt : (if toTotalAssign α x then q1 else q0).val < q.val := by
        cases toTotalAssign α x <;> exact B.isDag q _ (by rw [hk]; simp)
      have hPchild : B.derivationPath (if toTotalAssign α x then q1 else q0) (eraseAssign α x) =
          B.derivationPath (if toTotalAssign α x then q1 else q0) (eraseAssign α' x) := by
        refine DerivPath.ext ?_ ?_
        · simpa only [hEb] using hVc
        · simpa only [hEb] using hEc
      have herase : eraseAssign α x = eraseAssign α' x :=
        ih _ hchild_lt hα'_mod (by simpa only [hEb] using hβ'_mod) hPchild rfl
      rw [← extendAssign_eraseAssign hαx, ← extendAssign_eraseAssign hα'x, herase, hEb]
    | orNode cs =>
      obtain ⟨hlt1, hP1⟩ := B.derivationPath_orNode hk hα
      obtain ⟨hlt2, hP2⟩ := B.derivationPath_orNode hk hα'
      rw [hP1, hP2] at hEq
      have hE := congrArg DerivPath.edges hEq
      have hV := congrArg DerivPath.verts hEq
      have hidx : B.firstChildIdx cs α = B.firstChildIdx cs α' := by
        have := List.append_inj_right' hE rfl
        simpa using this
      have hEc := List.append_inj_left' hE rfl
      have hVc := List.append_inj_left' hV rfl
      set idx := B.firstChildIdx cs α
      have hmod1 : α ∈ B.mods (cs[idx]'hlt1) :=
        (B.firstChildIdx_spec ((B.mem_mods_orNode hk α).mp hα)).choose_spec.1
      have hmod2 : α' ∈ B.mods (cs[idx]'hlt1) := by
        have := (B.firstChildIdx_spec ((B.mem_mods_orNode hk α').mp hα')).choose_spec.1
        simpa [hidx] using this
      have hclt : (cs[idx]'hlt1).val < q.val :=
        B.isDag q _ (by rw [hk]; exact List.getElem_mem hlt1)
      have hPc : B.derivationPath (cs[idx]'hlt1) α = B.derivationPath (cs[idx]'hlt1) α' := by
        refine DerivPath.ext ?_ ?_
        · simpa only [idx, hidx] using hVc
        · simpa only [idx, hidx] using hEc
      exact ih _ hclt hmod1 hmod2 hPc rfl

/-- If `ℓ ≤ lcpnIdx (path α q) (path α' q)`, then `α` and `α'` agree on `var(q_ℓ)`. -/
theorem restrict_eq_of_le_lcpnIdx {q : Fin B.numNodes} {α α' : PartialAssign n}
    (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q) {ℓ : ℕ}
    (hℓ : ℓ ≤ DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α')) :
    let spec := B.derivationPath_spec q hα
    let hle : ℓ ≤ B.layer q := hℓ.trans
      ((DerivPath.lcpnIdxAux_le_left _ _ _ _).trans_eq spec.2.1)
    let qℓ := (B.derivationPath q α).verts[ℓ]'(spec.2.2.2 ℓ hle).choose
    restrictAssign α (B.var qℓ) = restrictAssign α' (B.var qℓ) := by
  intro spec hle qℓ
  have spec' := B.derivationPath_spec q hα'
  have hv1 := (spec.2.2.2 ℓ hle).choose
  have hv2 := (spec'.2.2.2 ℓ hle).choose
  have hqeq : (B.derivationPath q α).verts[ℓ]'hv1 = (B.derivationPath q α').verts[ℓ]'hv2 :=
    DerivPath.getElem_eq_of_le_lcpnIdxAux (spec.2.2.1.trans spec'.2.2.1.symm) hℓ hv1 hv2
  have hPeq : B.derivationPath qℓ (restrictAssign α (B.var qℓ)) =
      B.derivationPath qℓ (restrictAssign α' (B.var qℓ)) := by
    have hs1 := (spec.2.2.2 ℓ hle).choose_spec
    have hs2 := (spec'.2.2.2 ℓ hle).choose_spec
    refine DerivPath.ext ?_ ?_
    · rw [hs1.2.2.2.2.2.2.1, show qℓ = (B.derivationPath q α').verts[ℓ]'hv2 from hqeq,
        hs2.2.2.2.2.2.2.1]
      apply List.ext_getElem
      · simp [spec.1, spec'.1, hle]
      · intro j hj1 hj2
        simp only [List.getElem_take]
        have hjle : j ≤ DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') := by
          have : j < ℓ + 1 := by simp [spec.1, hle] at hj1; omega
          omega
        exact DerivPath.getElem_eq_of_le_lcpnIdxAux (spec.2.2.1.trans spec'.2.2.1.symm) hjle _ _
    · rw [hs1.2.2.2.2.2.2.2.1, show qℓ = (B.derivationPath q α').verts[ℓ]'hv2 from hqeq,
        hs2.2.2.2.2.2.2.2.1]
      apply List.ext_getElem
      · simp [spec.2.1, spec'.2.1, hle]
      · intro j hj1 hj2
        simp only [List.getElem_take]
        have hjlt : j < DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') := by
          have : j < ℓ := by simp [spec.2.1, hle] at hj1; omega
          omega
        exact DerivPath.edges_getElem_eq_of_lt_lcpnIdxAux hjlt _ _
  have hm1 := (spec.2.2.2 ℓ hle).choose_spec.2.2.2.2.2.1
  have hm2 : restrictAssign α' (B.var qℓ) ∈ B.mods qℓ := by
    rw [show qℓ = (B.derivationPath q α').verts[ℓ]'hv2 from hqeq]
    exact (spec'.2.2.2 ℓ hle).choose_spec.2.2.2.2.2.1
  exact B.derivationPath_injective hm1 hm2 hPeq

/-! ### Definition 2 (`I(α, q, ℓ)`) and Lemma 3 (`lemma:derivation_path`) -/

/-- The divergence set `I(α, q, ℓ) = { α' ∈ mod(q) | lcpn(path(α, q), path(α', q)) = q_ℓ }`
(Section 4, `main.tex:417`). Since vertex `q_ℓ` uniquely sits at layer `ℓ`, this is equivalent to
`lcpnIdx (path α q) (path α' q) = ℓ`. -/
@[expose]
def divergeSet (q : Fin B.numNodes) (α : PartialAssign n) (ℓ : ℕ) : Finset (PartialAssign n) :=
  (B.mods q).filter fun α' =>
    DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') = ℓ

/-- Equivalence between `lcpn = q_ℓ` and `lcpnIdx = ℓ` for models `α, α' ∈ mod(q)`. -/
theorem lcpn_eq_iff_lcpnIdx_eq {q : Fin B.numNodes} {α α' : PartialAssign n}
    (hα : α ∈ B.mods q) {ℓ : ℕ} (hℓ : ℓ ≤ B.layer q) :
    let spec := B.derivationPath_spec q hα
    let qℓ := (B.derivationPath q α).verts[ℓ]'(spec.2.2.2 ℓ hℓ).choose
    DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α') = qℓ ↔
      DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') = ℓ := by
  intro spec qℓ
  set k := DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α')
  have hk_le : k ≤ B.layer q := (DerivPath.lcpnIdxAux_le_left _ _ _ _).trans_eq spec.2.1
  have hvk := (spec.2.2.2 k hk_le).choose
  have hvl := (spec.2.2.2 ℓ hℓ).choose
  have hlcpn : DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α') =
      (B.derivationPath q α).verts[k]'hvk := by
    simp [DerivPath.lcpn, k, List.getD_eq_getElem?_getD, hvk]
  rw [hlcpn]
  constructor
  · intro heq
    have hl1 := (spec.2.2.2 k hk_le).choose_spec.1
    have hl2 := (spec.2.2.2 ℓ hℓ).choose_spec.1
    rw [heq] at hl1
    exact hl1.symm.trans hl2
  · intro heq
    subst heq
    rfl

/-- On a node with `α ∈ mod(q)`, `lcpn(path(α, q), path(α, q)) = q`. -/
theorem lcpn_self_derivationPath {q : Fin B.numNodes}
    {α : PartialAssign n} (hα : α ∈ B.mods q) :
    DerivPath.lcpn (B.derivationPath q α) (B.derivationPath q α) = q := by
  have spec := B.derivationPath_spec q hα
  have hidx : DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α) = B.layer q := by
    rw [← spec.2.1]
    exact (DerivPath.lcpnIdxAux_eq_length_iff (by rw [spec.1, spec.2.1])
      (by rw [spec.1, spec.2.1]) rfl rfl).mpr ⟨rfl, rfl⟩
  have hq := (spec.2.2.2 (B.layer q) le_rfl).choose_spec.2.2.1 rfl
  have hv := (spec.2.2.2 (B.layer q) le_rfl).choose
  unfold DerivPath.lcpn
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some, hq]

/-- For `α, α' ∈ mod(q)` with `α ≠ α'`, `lcpnIdx (path α q) (path α' q) < B.layer q`. -/
theorem lcpnIdx_lt_layer_of_ne {q : Fin B.numNodes} {α α' : PartialAssign n}
    (hα : α ∈ B.mods q) (hα' : α' ∈ B.mods q) (hne : α ≠ α') :
    DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') < B.layer q := by
  have spec := B.derivationPath_spec q hα
  have spec' := B.derivationPath_spec q hα'
  have hle : DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') ≤ B.layer q :=
    (DerivPath.lcpnIdxAux_le_left _ _ _ _).trans_eq spec.2.1
  by_contra hge
  have heq : DerivPath.lcpnIdx (B.derivationPath q α) (B.derivationPath q α') =
      (B.derivationPath q α).edges.length := by rw [spec.2.1]; omega
  have hpeq := (DerivPath.lcpnIdxAux_eq_length_iff
    (by rw [spec.1, spec.2.1]) (by rw [spec'.1, spec'.2.1])
    (spec.2.1.trans spec'.2.1.symm) (spec.2.2.1.trans spec'.2.2.1.symm)).mp heq
  exact hne (B.derivationPath_injective hα hα' (DerivPath.ext hpeq.1 hpeq.2))

/-- **Lemma 3 (`lemma:derivation_path`, `main.tex:421-426`)** in exact natural-number form:
`|mod(q_ℓ)| * |I(α, q, ℓ)| ≤ |mod(q)|`. -/
theorem card_divergeSet_mul_le {q : Fin B.numNodes} {α : PartialAssign n}
    (hα : α ∈ B.mods q) (ℓ : ℕ) (hℓ : ℓ ≤ B.layer q) :
    let spec := B.derivationPath_spec q hα
    let qℓ := (B.derivationPath q α).verts[ℓ]'(spec.2.2.2 ℓ hℓ).choose
    (B.mods qℓ).card * (B.divergeSet q α ℓ).card ≤ (B.mods q).card := by
  intro spec qℓ
  rw [← Finset.card_product]
  have hvar_sub : B.var qℓ ⊆ B.var q := (spec.2.2.2 ℓ hℓ).choose_spec.2.2.2.2.1
  refine Finset.card_le_card_of_injOn
    (fun p : PartialAssign n × PartialAssign n =>
      mergeAssign p.1 (restrictAssign p.2 (B.var q \ B.var qℓ))) ?_ ?_
  · rintro ⟨γ, α'⟩ hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    obtain ⟨hγ, hα'⟩ := hp
    rw [divergeSet, Finset.mem_filter] at hα'
    have spec' := B.derivationPath_spec q hα'.1
    have hqeq : (B.derivationPath q α').verts[ℓ]'(spec'.2.2.2 ℓ hℓ).choose = qℓ :=
      (DerivPath.getElem_eq_of_le_lcpnIdxAux (spec.2.2.1.trans spec'.2.2.1.symm)
        (le_of_eq hα'.2.symm) _ _).symm
    have hγ' : γ ∈ B.mods ((B.derivationPath q α').verts[ℓ]'(spec'.2.2.2 ℓ hℓ).choose) :=
      hqeq.symm ▸ hγ
    have hres := (spec'.2.2.2 ℓ hℓ).choose_spec.2.2.2.2.2.2.2.2 γ hγ'
    rwa [hqeq] at hres
  · rintro ⟨γ1, α1⟩ hp1 ⟨γ2, α2⟩ hp2 hEq
    rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
    obtain ⟨hγ1, hα1⟩ := hp1
    obtain ⟨hγ2, hα2⟩ := hp2
    rw [divergeSet, Finset.mem_filter] at hα1 hα2
    have hdomγ1 : assignDomain γ1 = B.var qℓ := (B.mem_mods.mp hγ1).1
    have hdomγ2 : assignDomain γ2 = B.var qℓ := (B.mem_mods.mp hγ2).1
    have hγeq : γ1 = γ2 := by
      have h := congrArg (fun β => restrictAssign β (B.var qℓ)) hEq
      dsimp only at h
      rwa [← hdomγ1, restrictAssign_mergeAssign_left, hdomγ1, ← hdomγ2,
        restrictAssign_mergeAssign_left] at h
    have hdomα1 : assignDomain α1 = B.var q := (B.mem_mods.mp hα1.1).1
    have hdomα2 : assignDomain α2 = B.var q := (B.mem_mods.mp hα2.1).1
    have hdomR1 : assignDomain (restrictAssign α1 (B.var q \ B.var qℓ)) = B.var q \ B.var qℓ :=
      assignDomain_restrictAssign_of_subset (hdomα1.symm ▸ Finset.sdiff_subset)
    have hdomR2 : assignDomain (restrictAssign α2 (B.var q \ B.var qℓ)) = B.var q \ B.var qℓ :=
      assignDomain_restrictAssign_of_subset (hdomα2.symm ▸ Finset.sdiff_subset)
    have hdisj1 : Disjoint (assignDomain γ1)
        (assignDomain (restrictAssign α1 (B.var q \ B.var qℓ))) := by
      rw [hdomγ1, hdomR1]; exact disjoint_sdiff_self_right
    have hdisj2 : Disjoint (assignDomain γ2)
        (assignDomain (restrictAssign α2 (B.var q \ B.var qℓ))) := by
      rw [hdomγ2, hdomR2]; exact disjoint_sdiff_self_right
    have hReq : restrictAssign α1 (B.var q \ B.var qℓ) =
        restrictAssign α2 (B.var q \ B.var qℓ) := by
      have h := congrArg (fun β => restrictAssign β (B.var q \ B.var qℓ)) hEq
      dsimp only at h
      have h1 := restrictAssign_mergeAssign_right hdisj1
      rw [hdomR1] at h1
      have h2 := restrictAssign_mergeAssign_right hdisj2
      rw [hdomR2] at h2
      rw [h1, h2] at h
      exact h
    have hL1 : restrictAssign α (B.var qℓ) = restrictAssign α1 (B.var qℓ) :=
      B.restrict_eq_of_le_lcpnIdx hα hα1.1 (le_of_eq hα1.2.symm)
    have hL2 : restrictAssign α (B.var qℓ) = restrictAssign α2 (B.var qℓ) :=
      B.restrict_eq_of_le_lcpnIdx hα hα2.1 (le_of_eq hα2.2.symm)
    have hαeq : α1 = α2 := by
      rw [← mergeAssign_restrict_sdiff α1 (B.var qℓ), ← mergeAssign_restrict_sdiff α2 (B.var qℓ),
        hdomα1, hdomα2, ← hL1, hL2, hReq]
    exact Prod.ext hγeq hαeq

/-- **Lemma 3 (`lemma:derivation_path`, `main.tex:421-426`)** in real division form:
`|I(α, q, ℓ)| ≤ |mod(q)| / |mod(q_ℓ)|`. -/
theorem card_divergeSet_le_div {q : Fin B.numNodes} {α : PartialAssign n}
    (hα : α ∈ B.mods q) (ℓ : ℕ) (hℓ : ℓ ≤ B.layer q) :
    let spec := B.derivationPath_spec q hα
    let qℓ := (B.derivationPath q α).verts[ℓ]'(spec.2.2.2 ℓ hℓ).choose
    ((B.divergeSet q α ℓ).card : ℝ) ≤ (B.mods q).card / (B.mods qℓ).card := by
  intro spec qℓ
  have hne0 : qℓ ≠ B.zeroSink := (spec.2.2.2 ℓ hℓ).choose_spec.2.1
  have hpos : (0 : ℝ) < (B.mods qℓ).card := Nat.cast_pos.mpr (B.card_mods_pos hne0)
  rw [le_div_iff₀ hpos, mul_comm]
  exact_mod_cast B.card_divergeSet_mul_le hα ℓ hℓ

end NormalNFBDD

end Papers.arxiv_2406_16515
