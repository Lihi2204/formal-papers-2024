module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10194.WalkEmbedding
public import Papers.arxiv_2410_10194.RoutingDim2

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2D, $D$-Dimensional, and Expander-Graph Wire Codes (Sections 2.2, 2.3, 2.4)

This module instantiates the general walk-based wire-code graph-embedding theorem
(`WalkEmbedding.lean`) with our self-contained grid routing and incidence-coloring machinery
(`Routing.lean`, `RoutingDim2.lean`) to prove the three main architectural theorems of Baspin and
Williamson (*Wire Codes*, `arXiv:2410.10194`):

1. **Theorem `thm:2d-wire-codes`** (`wire_code_2d`, Algorithms 1–3, `main.tex`:582–596): any
   stabilizer code with max check weight $\omega \ge 1$ and max qubit degree $\delta$ maps to a
   weight-3, multi-qubit-degree-3 subsystem code local on the 2D grid `gridGraph 1 W H` with
   vertex density at most $2 \omega + 7$, $k_{\mathrm{wire}} = k_{\mathrm{in}}$,
   $d_{\mathrm{in}} \le \omega \, d_{\mathrm{wire}}$, and
   $n_{\mathrm{wire}} \le n + 3 (W + H) \delta n$ (which is $O(\delta^2 n^2)$ whenever all checks
   are non-empty).
2. **Theorem `thm:wire-codes`** (`wire_code_high_dim`, Algorithm 4, `main.tex`:677–691): for any
   dimension $D \ge 3$ and side length $m \ge 1$ with $n, m_C \le m^{D-1}$, any stabilizer code
   maps to a weight-3, multi-qubit-degree-3 subsystem code local on `gridGraph (D - 1) m (c_D * m)`
   with constant LDPC vertex density $1 + \delta + \omega + (\omega \delta + 1)(2 D + 1)$,
   $n_{\mathrm{wire}} \le n + 12 c_D m \delta n$, $k_{\mathrm{wire}} = k_{\mathrm{in}}$, and
   $d_{\mathrm{in}} \le \omega \, d_{\mathrm{wire}}$.
3. **Theorem `thm:expander-wire-codes`** (`IsCongestionRoutable`, `expander_wire_code_of_routable`,
   Algorithm 5, `main.tex`:720–767): on any bounded-degree graph $G$ admitting congestion-$C$
   terminal routing on a subset $V' \subseteq V$ (the exact output of Chuzhoy 2016 Theorem 1.2,
   Lemma `lem:routing-expanders`), any stabilizer code with $n + m_C \le |V'|$ embeds as a
   weight-3, multi-qubit-degree-3 subsystem code local on $G$ with vertex density
   $1 + \delta + \omega + (\omega \delta + 1)(C \Delta + 1)$,
   $n_{\mathrm{wire}} \le \rho |V|$, $k_{\mathrm{wire}} = k_{\mathrm{in}}$, and
   $d_{\mathrm{in}} \le \omega \, d_{\mathrm{wire}}$.

## Main definitions

* `Papers.arxiv_2410_10194.IsCongestionRoutable`: congestion-bounded terminal routing predicate
  on a graph subset $V' \subseteq V$.

## Main results

* `Papers.arxiv_2410_10194.wire_code_2d` (**Theorem `thm:2d-wire-codes`**).
* `Papers.arxiv_2410_10194.wire_code_high_dim` (**Theorem `thm:wire-codes`**, $D \ge 3$).
* `Papers.arxiv_2410_10194.isCongestionRoutable_top`: unconditional congestion-1 routing on the
  complete graph `⊤`.
* `Papers.arxiv_2410_10194.expander_wire_code_of_routable` (**Theorem `thm:expander-wire-codes`**
  in general congestion-routable form).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Sections 2.2–2.4
(lines 560–778).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped BigOperators

universe u v

namespace Papers.arxiv_2410_10194

/-! ### 1. General walk-occupancy and congestion helpers -/

/-- Support vertex count of a walk concatenation is bounded by the sum of the two counts. -/
private lemma walk_append_support_count_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (w₁ : G.Walk a b) (w₂ : G.Walk b c) (v : V) :
    (w₁.append w₂).support.count v ≤ w₁.support.count v + w₂.support.count v := by
  rw [SimpleGraph.Walk.support_append, List.count_append]
  exact Nat.add_le_add_left ((List.tail_sublist _).count_le v) _

/-- For any simple-edge list `L ⊆ G.edgeSet`, the number of edges in `L` incident to `v` is at most
the sum of indicators over the incident edges `s(v, u)` (`G.Adj v u`). -/
private lemma list_countP_incident_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    ∀ (L : List (Sym2 V)), L.Nodup → (∀ e ∈ L, e ∈ G.edgeSet) →
      L.countP (fun e ↦ decide (v ∈ e)) ≤
        ∑ e ∈ (Finset.univ.filter fun u : V ↦ G.Adj v u).image (fun u ↦ s(v, u)),
          if e ∈ L then 1 else 0
  | [], _, _ => by simp
  | a :: t, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ih := list_countP_incident_le v t hnd.2 (fun e he ↦ hsub e (List.mem_cons_of_mem a he))
    let Ev : Finset (Sym2 V) :=
      (Finset.univ.filter fun u : V ↦ G.Adj v u).image (fun u ↦ s(v, u))
    rw [List.countP_cons]
    by_cases hv : v ∈ a
    · have ha_mem : a ∈ Ev := by
        have hadj : a ∈ G.edgeSet := hsub a (List.mem_cons_self ..)
        induction a using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at hadj
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          · exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, Sym2.eq_swap⟩
      have hinc : (∑ e ∈ Ev, if e ∈ t then 1 else 0) + 1 ≤
          ∑ e ∈ Ev, if e ∈ a :: t then 1 else 0 := by
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ ha_mem]
        have h1 : (if a ∈ t then 1 else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ (hnd.1 h).elim
        have h2 : (if a ∈ a :: t then 1 else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ (h (List.mem_cons_self ..)).elim
        rw [h1, h2, zero_add]
        have hrest : (∑ e ∈ Ev.erase a, if e ∈ t then 1 else 0) ≤
            ∑ e ∈ Ev.erase a, if e ∈ a :: t then 1 else 0 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (List.mem_cons_of_mem a h1) h2
          · exact Nat.zero_le _
          · exact le_rfl
        omega
      simp only [hv, decide_true, ↓reduceIte]
      change List.countP (fun e ↦ decide (v ∈ e)) t + 1 ≤ ∑ e ∈ Ev, if e ∈ a :: t then 1 else 0
      change List.countP (fun e ↦ decide (v ∈ e)) t ≤ ∑ e ∈ Ev, if e ∈ t then 1 else 0 at ih
      omega
    · simp only [hv, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih.trans (Finset.sum_le_sum fun e _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (List.mem_cons_of_mem a h1) h2
        · exact Nat.zero_le _
        · exact le_rfl)

/-- If a finite family of simple-edge walks `w i : G.Walk (a i) (b i)` on a graph `G` of max degree
`≤ Δ` has edge congestion `≤ C_cong` and injective end vertices `b`, then their total vertex
multiplicity at any vertex `v` is at most `C_cong * Δ + 1`. -/
private lemma sum_walk_support_count_le_of_congestion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {l Δ C_cong : ℕ}
    (hΔ : ∀ v : V, (Finset.univ.filter fun u : V ↦ G.Adj v u).card ≤ Δ)
    {a b : Fin l → V} (hb : Function.Injective b)
    (w : ∀ i : Fin l, G.Walk (a i) (b i))
    (hnodup : ∀ i, (w i).edges.Nodup)
    (hcong : ∀ e : Sym2 V, (Finset.univ.filter fun i : Fin l ↦ e ∈ (w i).edges).card ≤ C_cong)
    (v : V) :
    (∑ i : Fin l, (w i).support.count v) ≤ C_cong * Δ + 1 := by
  let Ev : Finset (Sym2 V) :=
    (Finset.univ.filter fun u : V ↦ G.Adj v u).image (fun u ↦ s(v, u))
  have hEv_card : Ev.card ≤ Δ := Finset.card_image_le.trans (hΔ v)
  have h1 : (∑ i : Fin l, (w i).support.count v) ≤
      (∑ i : Fin l, (w i).edges.countP (fun e ↦ decide (v ∈ e))) +
      (∑ i : Fin l, if v = b i then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ WalkWireEmbedding.walk_support_count_le_edges_countP (w i) v
  have h2 : (∑ i : Fin l, (w i).edges.countP (fun e ↦ decide (v ∈ e))) ≤ C_cong * Δ := by
    calc (∑ i : Fin l, (w i).edges.countP (fun e ↦ decide (v ∈ e)))
      _ ≤ ∑ i : Fin l, ∑ e ∈ Ev, if e ∈ (w i).edges then 1 else 0 :=
          Finset.sum_le_sum fun i _ ↦
            list_countP_incident_le v (w i).edges (hnodup i)
              (fun e he ↦ SimpleGraph.Walk.edges_subset_edgeSet (w i) he)
      _ = ∑ e ∈ Ev, ∑ i : Fin l, if e ∈ (w i).edges then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ Ev, (Finset.univ.filter fun i : Fin l ↦ e ∈ (w i).edges).card :=
          Finset.sum_congr rfl fun e _ ↦ (Finset.card_filter _ _).symm
      _ ≤ ∑ _e ∈ Ev, C_cong := Finset.sum_le_sum fun e _ ↦ hcong e
      _ = Ev.card * C_cong := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Δ * C_cong := Nat.mul_le_mul_right C_cong hEv_card
      _ = C_cong * Δ := mul_comm Δ C_cong
  have h3 : (∑ i : Fin l, if v = b i then 1 else 0) ≤ 1 := by
    rw [← Finset.card_filter]
    refine Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦ ?_
    exact hb ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  omega

/-- If every vertex of `G` holds at most `ρ` wire qubits under `emb.qubitLoc`, then the total
number of wire qubits is at most `ρ * Fintype.card V`. -/
private lemma card_wireQubit_le_density_mul_card {ι κ V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Fintype V] [DecidableEq V] {C : PresentedStabilizerCode ι κ} {G : SimpleGraph V}
    (emb : WalkWireEmbedding C G) {ρ : ℕ}
    (hdens : ∀ v : V, (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦
      emb.qubitLoc r = v).card ≤ ρ) :
    Fintype.card (WireQubit emb.toWireCodeSpec) ≤ ρ * Fintype.card V := by
  have hpart : Fintype.card (WireQubit emb.toWireCodeSpec) =
      ∑ v : V, (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦
        emb.qubitLoc r = v).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  rw [hpart]
  calc (∑ v : V, (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦
          emb.qubitLoc r = v).card)
    _ ≤ ∑ _v : V, ρ := Finset.sum_le_sum fun v _ ↦ hdens v
    _ = Fintype.card V * ρ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = ρ * Fintype.card V := mul_comm _ _

/-- Helper: total sum of `qubitPauliDegree q p` over `p : NonTrivPauli` equals `qubitDegree q`. -/
private lemma sum_qubitPauliDegree_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) (q : ι) :
    (∑ p : NonTrivPauli, C.qubitPauliDegree q p) = C.qubitDegree q := by
  classical
  rw [PresentedStabilizerCode.qubitDegree_eq]
  simp_rw [PresentedStabilizerCode.qubitPauliDegree_eq]
  have hpart :
      (Finset.univ.filter fun s : κ ↦ q ∈ (C.check s).support).card =
      ∑ p : NonTrivPauli,
        (Finset.univ.filter fun s : κ ↦ C.pauliAt q s = some p).card := by
    let S : Finset κ := Finset.univ.filter fun s : κ ↦ q ∈ (C.check s).support
    have hf : ∀ s ∈ S, ∃ p : NonTrivPauli, C.pauliAt q s = some p := fun s hs ↦
      Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr (Finset.mem_filter.mp hs).2)
    have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
      (f := fun s : κ ↦ (C.pauliAt q s).getD .X) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg Finset.card ?_
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨hsup, hget⟩
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr hsup)
      rw [hp'] at hget ⊢
      simpa using hget
    · intro hp
      refine ⟨C.pauliAt_isSome_iff.mp (by rw [hp]; rfl), by rw [hp]; rfl⟩
  exact hpart.symm

/-- Helper: sum of `1` over a subtype `p : α → Prop` with at most one element satisfying `p`. -/
private lemma sum_ite_le_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (huniq : ∀ a b : α, P a → P b → a = b) :
    (∑ a : α, if P a then (1 : ℕ) else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  exact Finset.card_le_one.mpr fun a ha b hb ↦
    huniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

/-- Helper: sum of `f a` over `a : α` where `f a = 0` outside at most one `a` with `P a`, and
`f a ≤ B` when `P a`. -/
private lemma sum_le_of_unique_active {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) (B : ℕ)
    (huniq : ∀ a b : α, P a → P b → a = b)
    (hle : ∀ a : α, f a ≤ if P a then B else 0) :
    (∑ a : α, f a) ≤ B := by
  calc (∑ a : α, f a)
    _ ≤ ∑ a : α, if P a then B else 0 := Finset.sum_le_sum fun a _ ↦ hle a
    _ = (Finset.univ.filter P).card * B := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ 1 * B := Nat.mul_le_mul_right B
        (Finset.card_le_one.mpr fun a ha b hb ↦
          huniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
    _ = B := one_mul B

/-- Helper: if `f : α → β` is injective, summing `g (f a)` over `α` is bounded by summing `g` over
`β`. -/
private lemma sum_comp_le_of_injective {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) (g : β → ℕ) :
    (∑ a : α, g (f a)) ≤ ∑ b : β, g b := by
  classical
  calc (∑ a : α, g (f a))
    _ = ∑ b ∈ Finset.univ.image f, g b := (Finset.sum_image fun _ _ _ _ h ↦ hf h).symm
    _ ≤ ∑ b : β, g b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Helper: injectivity of `pauliCheckEquiv` across dependent indices after matching `(q, p)`. -/
private lemma pauliCheckEquiv_val_inj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) {q₁ q₂ : ι} {p₁ p₂ : NonTrivPauli} {s₁ s₂ : κ}
    (h₁ : C.pauliAt q₁ s₁ = some p₁) (h₂ : C.pauliAt q₂ s₂ = some p₂)
    (hq : q₁ = q₂) (hp : p₁ = p₂)
    (hj : (pauliCheckEquiv C q₁ p₁ ⟨s₁, h₁⟩).val = (pauliCheckEquiv C q₂ p₂ ⟨s₂, h₂⟩).val) :
    s₁ = s₂ := by
  subst hq; subst hp
  exact congrArg Subtype.val ((pauliCheckEquiv C q₁ p₁).injective (Fin.ext hj))

/-- Helper: in any finite graph `G`, a simple path has length at most `Fintype.card V`. -/
private lemma isPath_length_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.length ≤ Fintype.card V := by
  have h1 : p.length + 1 = p.support.length := (SimpleGraph.Walk.length_support p).symm
  have h2 : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  omega

/-- Helper: when every spine walk of check `s` is a constant nil walk at `f s` (for injective
`f : κ → V`), total spine-walk occupancy at any vertex `v` is at most `ω`. -/
private lemma sum_spineWalk_nil_support_count_le {ι κ V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq V]
    {C : PresentedStabilizerCode ι κ} {G : SimpleGraph V}
    (emb : WalkWireEmbedding C G) {ω : ℕ} (hω : C.HasMaxWeight ω)
    (f : κ → V) (hf : Function.Injective f)
    (hwalk : ∀ s e, (emb.spineWalk s e).support = [f s]) (v : V) :
    (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
      (emb.spineWalk s e).support.count v) ≤ ω := by
  refine sum_le_of_unique_active (fun s : κ ↦ f s = v) _ ω
    (fun s₁ s₂ h1 h2 ↦ hf (h1.trans h2.symm)) fun s ↦ ?_
  by_cases hs : f s = v
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
    calc (∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
          (emb.spineWalk s e).support.count v)
      _ ≤ ∑ _e : Fin (pathTree ((C.check s).weight - 3)).numAnc, 1 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [hwalk s e, List.count_cons, List.count_nil, Nat.zero_add]
          split_ifs <;> omega
      _ = (pathTree ((C.check s).weight - 3)).numAnc := by simp
      _ = (C.check s).weight - 3 := numAnc_pathTree _
      _ ≤ ω := (Nat.sub_le _ _).trans (hω.weight_le s)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim]
    refine Nat.le_zero.mpr (Finset.sum_eq_zero fun e _ ↦ ?_)
    rw [hwalk s e, List.count_cons, List.count_nil, Nat.zero_add]
    simp [beq_false_of_ne hs]

/-! ### 2. Theorem `thm:2d-wire-codes`: 2D wire codes (Section 2.2, Algorithms 1–3) -/

/-- **Theorem `thm:2d-wire-codes`** (`main.tex`:582–596, Algorithms 1–3): any stabilizer code `C`
on `n = Fintype.card ι` qubits and `m_C = Fintype.card κ` checks with max check weight `ω ≥ 1` and
max qubit degree `δ` yields a weight-3, multi-qubit-degree-3 subsystem code local on the 2D grid
`gridGraph 1 W H` (`W = max 1 (n * (δ + 1))`, `H = m_C`) with vertex density at most `2 * ω + 7`,
`n_wire ≤ n + 3 * (W + H) * δ * n` (which is `O(δ² n²)` when all checks are non-empty),
`k_wire = k_in`, and `d_in ≤ ω * d_wire`. -/
theorem wire_code_2d {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) {ω δ : ℕ}
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) :
    let W := max 1 (Fintype.card ι * (δ + 1))
    let H := Fintype.card κ
    ∃ (ι' κ' : Type (max u v)) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → GridVertex 1 W H),
      Fintype.card ι' ≤ Fintype.card ι + 3 * (W + H) * δ * Fintype.card ι ∧
      Fintype.card ι' ≤ (2 * ω + 7) * (W * (H + 1)) ∧
      Cwire.toSubsystemCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits ∧
      C.toStabilizerCode.minDist ≤ ω * Cwire.toSubsystemCode.minDist ∧
      Cwire.IsLocalOnGraph (gridGraph 1 W H) loc (2 * ω + 7) ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  classical
  intro W H
  have hW1 : 1 ≤ W := le_max_left _ _
  let eI : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eK : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let colOf (x : ℕ) (hx : x < W) : Fin 1 → Fin W := fun _ ↦ ⟨x, hx⟩
  let baseX (q : ι) : ℕ := (eI q).val * (δ + 1)
  have hbaseX_lt : ∀ q : ι, baseX q + δ < W := fun q ↦ by
    have hq := (eI q).isLt
    have hmul : (eI q).val * (δ + 1) + (δ + 1) ≤ Fintype.card ι * (δ + 1) := by
      have : (eI q).val + 1 ≤ Fintype.card ι := hq
      have h1 := Nat.mul_le_mul_right (δ + 1) this
      simpa [Nat.add_mul, Nat.one_mul] using h1
    have hle : Fintype.card ι * (δ + 1) ≤ W := le_max_right _ _
    dsimp only [baseX]; omega
  let offsetOf (q : ι) (p : NonTrivPauli) (j : Fin (C.qubitPauliDegree q p)) : ℕ :=
    match p with
    | .X => j.val + 1
    | .Y => C.qubitPauliDegree q .X + j.val + 1
    | .Z => C.qubitPauliDegree q .X + C.qubitPauliDegree q .Y + j.val + 1
  have hdeg_sum : ∀ q : ι,
      C.qubitPauliDegree q .X + C.qubitPauliDegree q .Y + C.qubitPauliDegree q .Z ≤ δ := fun q ↦ by
    have hs := sum_qubitPauliDegree_eq C q
    have hfin : (∑ p : NonTrivPauli, C.qubitPauliDegree q p) =
        C.qubitPauliDegree q .X + C.qubitPauliDegree q .Y + C.qubitPauliDegree q .Z := by
      have huniv : (Finset.univ : Finset NonTrivPauli) = {.X, .Y, .Z} := rfl
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
      ring
    have hqle : C.qubitDegree q ≤ δ := hδ.degree_le q
    omega
  have hoffset_pos : ∀ q p j, 1 ≤ offsetOf q p j := fun q p j ↦ by
    cases p <;> dsimp only [offsetOf] <;> omega
  have hoffset_le : ∀ q p j, offsetOf q p j ≤ δ := fun q p j ↦ by
    have hds := hdeg_sum q
    have hj := j.isLt
    cases p <;> dsimp only [offsetOf] <;> omega
  let copyX (q : ι) (p : NonTrivPauli) (j : Fin (C.qubitPauliDegree q p)) : ℕ :=
    baseX q + offsetOf q p j
  have hcopyX_lt : ∀ q p j, copyX q p j < W := fun q p j ↦ by
    have := hbaseX_lt q; have := hoffset_le q p j; dsimp only [copyX]; omega
  have hcopyX_inj : ∀ {q₁ q₂ : ι} {p₁ p₂ : NonTrivPauli}
      {j₁ : Fin (C.qubitPauliDegree q₁ p₁)} {j₂ : Fin (C.qubitPauliDegree q₂ p₂)},
      copyX q₁ p₁ j₁ = copyX q₂ p₂ j₂ →
      q₁ = q₂ ∧ p₁ = p₂ ∧ j₁.val = j₂.val := by
    intro q₁ q₂ p₁ p₂ j₁ j₂ heq
    have h1 := hoffset_le q₁ p₁ j₁
    have h2 := hoffset_le q₂ p₂ j₂
    have hdiv1 : copyX q₁ p₁ j₁ / (δ + 1) = (eI q₁).val := by
      dsimp only [copyX, baseX]
      rw [mul_comm (eI q₁).val (δ + 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv2 : copyX q₂ p₂ j₂ / (δ + 1) = (eI q₂).val := by
      dsimp only [copyX, baseX]
      rw [mul_comm (eI q₂).val (δ + 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero]
    have hq : q₁ = q₂ := eI.injective (Fin.ext (by rw [← hdiv1, ← hdiv2, heq]))
    subst hq
    have hoff : offsetOf q₁ p₁ j₁ = offsetOf q₁ p₂ j₂ := by
      dsimp only [copyX] at heq; omega
    have hj1 := j₁.isLt; have hj2 := j₂.isLt
    cases p₁ <;> cases p₂ <;> dsimp only [offsetOf] at hoff <;> first
      | exact ⟨rfl, rfl, by omega⟩
      | omega
  have hcopyX_step : ∀ q p (j : Fin (C.qubitPauliDegree q p)) (hj : j.val ≠ 0),
      copyX q p ⟨j.val - 1, by omega⟩ + 1 = copyX q p j := fun q p j hj ↦ by
    cases p <;> dsimp only [copyX, offsetOf] <;> omega
  let rowOf (s : κ) : Fin (H + 1) := ⟨(eK s).val + 1, by have := (eK s).isLt; dsimp [H]; omega⟩
  -- Build the concrete `WalkWireEmbedding` on `gridGraph 1 W H`.
  let emb : WalkWireEmbedding C (gridGraph 1 W H) :=
    { locData := fun q ↦ (colOf (baseX q) (by have := hbaseX_lt q; omega), 0)
      locCopy := fun q p j ↦ (colOf (copyX q p j) (hcopyX_lt q p j), 0)
      locSpine := fun s _ ↦ (colOf 0 hW1, rowOf s)
      copyWalk := fun q p j ↦
        if hj : j.val = 0 then
          (horizWalk1D (H := H) 0 (colOf (baseX q) (by have := hbaseX_lt q; omega))
            (colOf (copyX q p j) (hcopyX_lt q p j))).copy (by simp [hj]) rfl
        else
          (horizWalk1D (H := H) 0 (colOf (copyX q p ⟨j.val - 1, by omega⟩) (hcopyX_lt q p _))
            (colOf (copyX q p j) (hcopyX_lt q p j))).copy (by simp [hj]) rfl
      spineWalk := fun _ _ ↦ SimpleGraph.Walk.nil
      portWalk := fun s q p hp ↦
        let j := pauliCheckEquiv C q p ⟨s, hp⟩
        let xCol := colOf (copyX q p j) (hcopyX_lt q p j)
        (horizWalk1D (rowOf s) (colOf 0 hW1) xCol).append
          ((vertWalk1D xCol 0 (rowOf s)
            (show (0 : Fin (H + 1)).val ≤ (rowOf s).val by simp)).reverse) }
  -- Bound walk lengths by `W + H` (`≥ 1`).
  have hcopy_len : ∀ q p j, (emb.copyWalk q p j).length ≤ W + H := fun q p j ↦ by
    dsimp only [emb]
    split_ifs <;>
      (rw [SimpleGraph.Walk.length_copy]
       exact (horizWalk1D_length ..).trans (Nat.le_add_right W H))
  have hspine_len : ∀ s e, (emb.spineWalk s e).length ≤ W + H := fun _ _ ↦ Nat.zero_le _
  have hport_len : ∀ s q p hp, (emb.portWalk s q p hp).length ≤ W + H := fun s q p hp ↦ by
    dsimp only [emb]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, vertWalk1D_length]
    have h1 := horizWalk1D_length (rowOf s) (colOf 0 hW1)
      (colOf (copyX q p (pauliCheckEquiv C q p ⟨s, hp⟩)) (hcopyX_lt q p _))
    have h2 : (rowOf s).val - (0 : Fin (H + 1)).val ≤ H := by
      have := (rowOf s).isLt; simp; omega
    omega
  -- Prove vertex density `≤ 2 * ω + 7` via `WalkWireEmbedding.card_qubitLoc_eq_le`.
  have hdens : ∀ v : GridVertex 1 W H,
      (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦ emb.qubitLoc r = v).card ≤
        2 * ω + 7 := by
    intro v
    have hcard := emb.card_qubitLoc_eq_le v
    -- 1. Data qubits at `v`: at most 1.
    have hdata : (Finset.univ.filter fun q : ι ↦ emb.locData q = v).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun q₁ h₁ q₂ h₂ ↦ ?_
      have heq := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      have hx : baseX q₁ = baseX q₂ := by
        have := congrArg (fun p : GridVertex 1 W H ↦ (p.1 0).val) heq
        simpa [emb, colOf] using this
      exact eI.injective (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < δ + 1) hx))
    -- 2. Copy walks at `v`: at most `3 + 2 = 5`.
    have hcopy : (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
        (emb.copyWalk q p j).support.count v) ≤ 5 := by
      -- Split each `(q, p, j)` into `j.val = 0` vs `j.val ≠ 0`.
      have hsplit :
          (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
            (emb.copyWalk q p j).support.count v) =
          (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
            if j.val = 0 then (emb.copyWalk q p j).support.count v else 0) +
          (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
            if j.val ≠ 0 then (emb.copyWalk q p j).support.count v else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.val = 0 <;> simp [hj]
      rw [hsplit]
      -- `j = 0`: at most 1 qubit `q` has `(v.1 0).val ∈ [baseX q, baseX q + δ]`, at most 3 `p`s.
      have hzero : (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
          if j.val = 0 then (emb.copyWalk q p j).support.count v else 0) ≤ 3 := by
        refine sum_le_of_unique_active (fun q : ι ↦ (v.1 0).val / (δ + 1) = (eI q).val) _ 3
          (fun q₁ q₂ h1 h2 ↦ eI.injective (Fin.ext (h1.symm.trans h2))) fun q ↦ ?_
        by_cases hq : (v.1 0).val / (δ + 1) = (eI q).val
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
          calc (∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
                if j.val = 0 then (emb.copyWalk q p j).support.count v else 0)
            _ ≤ ∑ _p : NonTrivPauli, 1 := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                refine sum_le_of_unique_active (fun j : Fin (C.qubitPauliDegree q p) ↦ j.val = 0)
                  _ 1 (fun j₁ j₂ h1 h2 ↦ Fin.ext (h1.trans h2.symm)) fun j ↦ ?_
                by_cases hj : j.val = 0
                · simp only [hj, ↓reduceIte, emb, ↓reduceDIte, SimpleGraph.Walk.support_copy]
                  exact (horizWalk1D_support_count_le ..).trans (by split_ifs <;> omega)
                · simp [hj]
            _ = 3 := by rw [Finset.sum_const, Finset.card_univ, NonTrivPauli.card, smul_eq_mul,
                mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
          refine Nat.le_zero.mpr (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
          by_cases hj : j.val = 0
          · simp only [hj, ↓reduceIte, emb, ↓reduceDIte, SimpleGraph.Walk.support_copy]
            have hle := horizWalk1D_support_count_le 0
              (colOf (baseX q) (by have := hbaseX_lt q; omega))
              (colOf (copyX q p j) (hcopyX_lt q p j)) v
            have hnot : ¬ (v.2 = 0 ∧ min (baseX q) (copyX q p j) ≤ (v.1 0).val ∧
                (v.1 0).val ≤ max (baseX q) (copyX q p j)) := by
              rintro ⟨_, hmin, hmax⟩
              have hoff := hoffset_le q p j
              have hlo : baseX q ≤ (v.1 0).val := by dsimp [copyX] at hmin; omega
              have hhi : (v.1 0).val ≤ baseX q + δ := by dsimp [copyX] at hmax; omega
              have hdiv : (v.1 0).val / (δ + 1) = (eI q).val := by
                have hrem : (v.1 0).val = (eI q).val * (δ + 1) + ((v.1 0).val - baseX q) := by
                  dsimp [baseX] at hlo ⊢; omega
                rw [hrem, mul_comm (eI q).val (δ + 1), Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt (by dsimp [baseX] at hlo hhi; omega), add_zero]
              exact hq hdiv
            refine Nat.le_zero.mp (hle.trans ?_)
            dsimp only [colOf]
            rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
          · simp [hj]
      -- `j > 0`: step from `copyX - 1` to `copyX`, so only `copyX ∈ {(v.1 0).val, (v.1 0).val + 1}`
      -- can hit `v` (at most 2 triples globally by `hcopyX_inj`!).
      have hpos : (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
          if j.val ≠ 0 then (emb.copyWalk q p j).support.count v else 0) ≤ 2 := by
        let T := Σ q : ι, Σ p : NonTrivPauli, Fin (C.qubitPauliDegree q p)
        have hrew : (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
            if j.val ≠ 0 then (emb.copyWalk q p j).support.count v else 0) =
            ∑ t : T,
              if t.2.2.val ≠ 0 then (emb.copyWalk t.1 t.2.1 t.2.2).support.count v else 0 := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Fintype.sum_sigma]
        rw [hrew]
        have hpt : ∀ t : T,
            (if t.2.2.val ≠ 0 then (emb.copyWalk t.1 t.2.1 t.2.2).support.count v else 0) ≤
              (if copyX t.1 t.2.1 t.2.2 = (v.1 0).val then 1 else 0) +
              (if copyX t.1 t.2.1 t.2.2 = (v.1 0).val + 1 then 1 else 0) := by
          intro ⟨q, p, j⟩
          by_cases hj : j.val = 0
          · simp [hj]
          · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte, emb, ↓reduceDIte,
              SimpleGraph.Walk.support_copy]
            have hle := horizWalk1D_support_count_le 0
              (colOf (copyX q p ⟨j.val - 1, by omega⟩) (hcopyX_lt q p _))
              (colOf (copyX q p j) (hcopyX_lt q p j)) v
            have hst := hcopyX_step q p j hj
            refine hle.trans ?_
            dsimp only [colOf]
            split_ifs <;> omega
        have hsum_le : (∑ t : T, if t.2.2.val ≠ 0 then
              (emb.copyWalk t.1 t.2.1 t.2.2).support.count v else 0) ≤
            (∑ t : T, if copyX t.1 t.2.1 t.2.2 = (v.1 0).val then 1 else 0) +
            (∑ t : T, if copyX t.1 t.2.1 t.2.2 = (v.1 0).val + 1 then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun t _ ↦ hpt t
        have hTinj : ∀ (t₁ t₂ : T), copyX t₁.1 t₁.2.1 t₁.2.2 = copyX t₂.1 t₂.2.1 t₂.2.2 →
            t₁ = t₂ := by
          rintro ⟨q₁, p₁, j₁⟩ ⟨q₂, p₂, j₂⟩ heq
          obtain ⟨rfl, rfl, hj⟩ := hcopyX_inj heq
          cases Fin.ext hj; rfl
        have hb1 : (∑ t : T, if copyX t.1 t.2.1 t.2.2 = (v.1 0).val then 1 else 0) ≤ 1 :=
          sum_ite_le_one _ fun t₁ t₂ h1 h2 ↦ hTinj t₁ t₂ (h1.trans h2.symm)
        have hb2 : (∑ t : T, if copyX t.1 t.2.1 t.2.2 = (v.1 0).val + 1 then 1 else 0) ≤ 1 :=
          sum_ite_le_one _ fun t₁ t₂ h1 h2 ↦ hTinj t₁ t₂ (h1.trans h2.symm)
        omega
      omega
    -- 3. Spine nil walks at `v`: at most `ω`.
    have hspine : (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
        (emb.spineWalk s e).support.count v) ≤ ω :=
      sum_spineWalk_nil_support_count_le emb hω (fun s ↦ (colOf 0 hW1, rowOf s))
        (fun s₁ s₂ h ↦ eK.injective (Fin.ext (by
          have := congrArg (fun p : GridVertex 1 W H ↦ p.2.val) h
          dsimp [rowOf] at this; omega)))
        (fun _ _ ↦ rfl) v
    -- 4. Port walks at `v`: horizontal part `≤ ω` + vertical part `≤ 1`.
    have hport : (∑ s : κ, ∑ r : Fin (C.check s).weight,
        let qh := (checkSuppEquiv C s).symm r
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) ≤ ω + 1 := by
      have hsplit : (∑ s : κ, ∑ r : Fin (C.check s).weight,
          let qh := (checkSuppEquiv C s).symm r
          let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
          (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) ≤
        (∑ s : κ, ∑ r : Fin (C.check s).weight,
          if rowOf s = v.2 then 1 else 0) +
        (∑ s : κ, ∑ r : Fin (C.check s).weight,
          let qh := (checkSuppEquiv C s).symm r
          let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
          let j := pauliCheckEquiv C qh.1 hex.choose ⟨s, hex.choose_spec⟩
          if copyX qh.1 hex.choose j = (v.1 0).val then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        dsimp only [emb]
        let qh := (checkSuppEquiv C s).symm r
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        let j := pauliCheckEquiv C qh.1 hex.choose ⟨s, hex.choose_spec⟩
        let xCol := colOf (copyX qh.1 hex.choose j) (hcopyX_lt qh.1 hex.choose j)
        have hwa := walk_append_support_count_le (horizWalk1D (rowOf s) (colOf 0 hW1) xCol)
          ((vertWalk1D xCol 0 (rowOf s)
            (show (0 : Fin (H + 1)).val ≤ (rowOf s).val by simp)).reverse) v
        have hh := horizWalk1D_support_count_le (rowOf s) (colOf 0 hW1) xCol v
        have hv : ((vertWalk1D xCol 0 (rowOf s)
            (show (0 : Fin (H + 1)).val ≤ (rowOf s).val by simp)).reverse).support.count v ≤
            if copyX qh.1 hex.choose j = (v.1 0).val then 1 else 0 := by
          rw [SimpleGraph.Walk.support_reverse, List.count_reverse]
          refine (vertWalk1D_support_count_le xCol 0 (rowOf s) _ v).trans ?_
          by_cases hcv : v.1 = xCol
          · have hxv : copyX qh.1 hex.choose j = (v.1 0).val := by
              have := congrArg (fun f : Fin 1 → Fin W ↦ (f 0).val) hcv.symm
              simpa [xCol, colOf] using this
            simp [hcv, hxv]
          · simp [hcv]
        have hh' : (horizWalk1D (rowOf s) (colOf 0 hW1) xCol).support.count v ≤
            if rowOf s = v.2 then 1 else 0 :=
          hh.trans (by split_ifs with h1 h2 <;> first | exact le_rfl | exact Nat.zero_le _ |
            exact absurd h1.1.symm h2)
        exact hwa.trans (Nat.add_le_add hh' hv)
      have hhor : (∑ s : κ, ∑ _r : Fin (C.check s).weight,
          if rowOf s = v.2 then (1 : ℕ) else 0) ≤ ω := by
        refine sum_le_of_unique_active (fun s : κ ↦ rowOf s = v.2) _ ω
          (fun s₁ s₂ h1 h2 ↦ eK.injective (Fin.ext (by
            have := congrArg Fin.val (h1.trans h2.symm); dsimp [rowOf] at this; omega))) fun s ↦ ?_
        by_cases hs : rowOf s = v.2
        · simp only [hs, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]
          exact hω.weight_le s
        · simp [hs]
      have hver : (∑ s : κ, ∑ r : Fin (C.check s).weight,
          let qh := (checkSuppEquiv C s).symm r
          let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
          let j := pauliCheckEquiv C qh.1 hex.choose ⟨s, hex.choose_spec⟩
          if copyX qh.1 hex.choose j = (v.1 0).val then 1 else 0) ≤ 1 := by
        let P := Σ s : κ, Fin (C.check s).weight
        let g : P → Prop := fun x ↦
          let qh := (checkSuppEquiv C x.1).symm x.2
          let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
          let j := pauliCheckEquiv C qh.1 hex.choose ⟨x.1, hex.choose_spec⟩
          copyX qh.1 hex.choose j = (v.1 0).val
        have hrew : (∑ s : κ, ∑ r : Fin (C.check s).weight,
            let qh := (checkSuppEquiv C s).symm r
            let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
            let j := pauliCheckEquiv C qh.1 hex.choose ⟨s, hex.choose_spec⟩
            if copyX qh.1 hex.choose j = (v.1 0).val then 1 else 0) =
            ∑ x : P, if g x then 1 else 0 :=
          (Fintype.sum_sigma (fun x : P ↦ if g x then (1 : ℕ) else 0)).symm
        rw [hrew]
        refine sum_ite_le_one g fun a b ha hb ↦ ?_
        rcases a with ⟨s₁, r₁⟩; rcases b with ⟨s₂, r₂⟩
        dsimp only [g] at ha hb
        obtain ⟨hq, hp, hjval⟩ := hcopyX_inj (ha.trans hb.symm)
        have hs : s₁ = s₂ := pauliCheckEquiv_val_inj C _ _ hq hp hjval
        subst hs
        have hr : r₁ = r₂ := (checkSuppEquiv C s₁).symm.injective (Subtype.ext hq)
        subst hr
        rfl
      omega
    omega
  have hmain := wire_code_graph_embedding emb hω hω1 hδ
    (show 1 ≤ W + H by omega) hcopy_len hspine_len hport_len hdens
  have hvol : Fintype.card (WireQubit emb.toWireCodeSpec) ≤ (2 * ω + 7) * (W * (H + 1)) := by
    have hcardV : Fintype.card (GridVertex 1 W H) = W * (H + 1) := by
      rw [card_gridVertex, pow_one]
    simpa [hcardV] using card_wireQubit_le_density_mul_card emb hdens
  exact ⟨WireQubit emb.toWireCodeSpec, WireCheck emb.toWireCodeSpec, inferInstance, inferInstance,
    inferInstance, emb.toWireCodeSpec.toPresentedSubsystemCode, emb.qubitLoc,
    hmain.1, hvol, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-! ### 3. Theorem `thm:wire-codes`: $D$-dimensional wire codes ($D \ge 3$, Algorithm 4) -/

/-- **Theorem `thm:wire-codes`** (`main.tex`:677–691, Algorithm 4): for any dimension $D \ge 3$ and
base side length $m \ge 1$ with $n, m_C \le m^{D-1}$, any stabilizer code `C` with max check weight
`ω ≥ 1` and max qubit degree `δ` yields a weight-3, multi-qubit-degree-3 subsystem code local on the
$D$-dimensional hypercubic grid `gridGraph (D - 1) m (thompsonConst D * m)` with constant LDPC
vertex density `ρ = 1 + δ + ω + (ω * δ + 1) * (2 * D + 1)`,
`n_wire ≤ n + 12 * H * δ * n`, `n_wire ≤ ρ * (m ^ (D - 1) * (H + 1))`,
`k_wire = k_in`, and `d_in ≤ ω * d_wire`. -/
theorem wire_code_high_dim {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) {D m ω δ : ℕ}
    (hD : 3 ≤ D) (hm : 1 ≤ m)
    (hn : Fintype.card ι ≤ m ^ (D - 1)) (hmc : Fintype.card κ ≤ m ^ (D - 1))
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) :
    let H := thompsonConst D * m
    let ρ := 1 + δ + ω + (ω * δ + 1) * (2 * D + 1)
    ∃ (ι' κ' : Type (max u v)) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → GridVertex (D - 1) m H),
      Fintype.card ι' ≤ Fintype.card ι + 12 * H * δ * Fintype.card ι ∧
      Fintype.card ι' ≤ ρ * (m ^ (D - 1) * (H + 1)) ∧
      Cwire.toSubsystemCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits ∧
      C.toStabilizerCode.minDist ≤ ω * Cwire.toSubsystemCode.minDist ∧
      Cwire.IsLocalOnGraph (gridGraph (D - 1) m H) loc ρ ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  classical
  intro H ρ
  have hH_pos : 1 ≤ H := by
    dsimp only [H]
    rw [thompsonConst_eq]
    have h1 : 1 ≤ 3 * (2 * D - 3) := by omega
    simpa only [one_mul] using Nat.mul_le_mul h1 hm
  -- Inject `ι` and `κ` into the `(D - 1)`-dimensional base `Fin (D - 1) → Fin m`.
  let Base := Fin (D - 1) → Fin m
  have hBase_card : Fintype.card Base = m ^ (D - 1) := by
    simp [Base]
  let eBase : Fin (m ^ (D - 1)) ≃ Base :=
    (Equiv.cast (by rw [hBase_card])).trans (Fintype.equivFin Base).symm
  let eI : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eK : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let locQ (q : ι) : Base := eBase ⟨(eI q).val, lt_of_lt_of_le (eI q).isLt hn⟩
  let locS (s : κ) : Base := eBase ⟨(eK s).val, lt_of_lt_of_le (eK s).isLt hmc⟩
  have hlocQ_inj : Function.Injective locQ := fun q₁ q₂ h ↦ by
    have h1 := eBase.injective h
    have hv := congrArg Fin.val h1
    exact eI.injective (Fin.ext hv)
  have hlocS_inj : Function.Injective locS := fun s₁ s₂ h ↦ by
    have h1 := eBase.injective h
    have hv := congrArg Fin.val h1
    exact eK.injective (Fin.ext hv)
  -- Color qubit–check incidences into `ω * δ + 1` matchings (`lem:colourclasses`).
  obtain ⟨col, hcol⟩ := exists_matching_partition_incidence C hω hδ
  let Ic (c : Fin (ω * δ + 1)) : Finset (ι × κ) :=
    Finset.univ.filter fun x : ι × κ ↦ x.1 ∈ (C.check x.2).support ∧ col x = c
  let eIc (c : Fin (ω * δ + 1)) : {x : ι × κ // x ∈ Ic c} ≃ Fin (Ic c).card :=
    (Ic c).equivFin
  let qMap (c : Fin (ω * δ + 1)) (i : Fin (Ic c).card) : Base :=
    locQ ((eIc c).symm i).1.1
  let sMap (c : Fin (ω * δ + 1)) (i : Fin (Ic c).card) : Base :=
    locS ((eIc c).symm i).1.2
  have hqMap_inj : ∀ c, Function.Injective (qMap c) := fun c i₁ i₂ h ↦ by
    have hq : ((eIc c).symm i₁).1.1 = ((eIc c).symm i₂).1.1 := hlocQ_inj h
    have hm1 := (Finset.mem_filter.mp ((eIc c).symm i₁).2).2
    have hm2 := (Finset.mem_filter.mp ((eIc c).symm i₂).2).2
    have heq : ((eIc c).symm i₁).1 = ((eIc c).symm i₂).1 := by
      by_contra hne
      exact hcol _ _ _ _ hm1.1 hm2.1 hne (Or.inl hq) (hm1.2.trans hm2.2.symm)
    exact (eIc c).symm.injective (Subtype.ext heq)
  have hsMap_inj : ∀ c, Function.Injective (sMap c) := fun c i₁ i₂ h ↦ by
    have hs : ((eIc c).symm i₁).1.2 = ((eIc c).symm i₂).1.2 := hlocS_inj h
    have hm1 := (Finset.mem_filter.mp ((eIc c).symm i₁).2).2
    have hm2 := (Finset.mem_filter.mp ((eIc c).symm i₂).2).2
    have heq : ((eIc c).symm i₁).1 = ((eIc c).symm i₂).1 := by
      by_contra hne
      exact hcol _ _ _ _ hm1.1 hm2.1 hne (Or.inr hs) (hm1.2.trans hm2.2.symm)
    exact (eIc c).symm.injective (Subtype.ext heq)
  -- Route each color class independently with edge-disjoint walks (`lem:Ddimrouting`).
  let rawData (c : Fin (ω * δ + 1)) :=
    exists_edgeDisjoint_grid_routing D m (Ic c).card hD hm (qMap c) (sMap c)
      (hqMap_inj c) (hsMap_inj c)
  let rawW (c : Fin (ω * δ + 1)) :
      ∀ i : Fin (Ic c).card,
        (gridGraph (D - 1) m H).Walk (qMap c i, 0) (sMap c i, Fin.last H) :=
    (rawData c).choose
  have hrawW_len : ∀ c i, (rawW c i).length ≤ 4 * H := fun c ↦ (rawData c).choose_spec.1
  have hrawW_disj : ∀ c (i j : Fin (Ic c).card), i ≠ j →
      ∀ e, ¬ (e ∈ (rawW c i).edges ∧ e ∈ (rawW c j).edges) := fun c ↦ (rawData c).choose_spec.2
  -- Bypass and reverse each walk to a simple path from `(locS s, Fin.last H)` to `(locQ q, 0)`.
  let simpW (c : Fin (ω * δ + 1)) (i : Fin (Ic c).card) :
      (gridGraph (D - 1) m H).Walk (sMap c i, Fin.last H) (qMap c i, 0) :=
    (rawW c i).bypass.reverse
  have hsimpW_len : ∀ c i, (simpW c i).length ≤ 4 * H := fun c i ↦ by
    dsimp only [simpW]
    rw [SimpleGraph.Walk.length_reverse]
    exact (SimpleGraph.Walk.length_bypass_le_length _).trans (hrawW_len c i)
  have hsimpW_nodup : ∀ c i, (simpW c i).edges.Nodup := fun c i ↦
    ((SimpleGraph.Walk.bypass_isPath (rawW c i)).reverse).isTrail.edges_nodup
  have hsimpW_cong : ∀ c e,
      (Finset.univ.filter fun i : Fin (Ic c).card ↦ e ∈ (simpW c i).edges).card ≤ 1 := by
    intro c e
    refine Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦ ?_
    by_contra hne
    have hm1 : e ∈ (rawW c i₁).edges := by
      have he := (Finset.mem_filter.mp h₁).2
      dsimp only [simpW] at he
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
      exact SimpleGraph.Walk.edges_bypass_subset_edges _ he
    have hm2 : e ∈ (rawW c i₂).edges := by
      have he := (Finset.mem_filter.mp h₂).2
      dsimp only [simpW] at he
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
      exact SimpleGraph.Walk.edges_bypass_subset_edges _ he
    exact hrawW_disj c i₁ i₂ hne e ⟨hm1, hm2⟩
  -- Build `WalkWireEmbedding` on `gridGraph (D - 1) m H`.
  let emb : WalkWireEmbedding C (gridGraph (D - 1) m H) :=
    { locData := fun q ↦ (locQ q, 0)
      locCopy := fun q _ _ ↦ (locQ q, 0)
      locSpine := fun s _ ↦ (locS s, Fin.last H)
      copyWalk := fun _ _ _ ↦ (SimpleGraph.Walk.nil).copy (by split_ifs <;> rfl) rfl
      spineWalk := fun _ _ ↦ SimpleGraph.Walk.nil
      portWalk := fun s q p hp ↦
        let hsup : q ∈ (C.check s).support := C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)
        let c := col (q, s)
        let hmem : (q, s) ∈ Ic c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsup, rfl⟩
        let idx := eIc c ⟨(q, s), hmem⟩
        (simpW c idx).copy
          (Prod.ext (by dsimp only [sMap, idx]; rw [Equiv.symm_apply_apply]) rfl)
          (Prod.ext (by dsimp only [qMap, idx]; rw [Equiv.symm_apply_apply]) rfl) }
  have hcopy_len : ∀ q p j, (emb.copyWalk q p j).length ≤ 4 * H := fun _ _ _ ↦ by
    dsimp only [emb]; rw [SimpleGraph.Walk.length_copy]; exact Nat.zero_le _
  have hspine_len : ∀ s e, (emb.spineWalk s e).length ≤ 4 * H := fun _ _ ↦ Nat.zero_le _
  have hport_len : ∀ s q p hp, (emb.portWalk s q p hp).length ≤ 4 * H := fun s q p hp ↦ by
    dsimp only [emb]
    rw [SimpleGraph.Walk.length_copy]
    exact hsimpW_len _ _
  -- Bound vertex density by `ρ = 1 + δ + ω + (ω * δ + 1) * (2 * D + 1)`.
  have hdens : ∀ v : GridVertex (D - 1) m H,
      (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦ emb.qubitLoc r = v).card ≤ ρ := by
    intro v
    have hcard := emb.card_qubitLoc_eq_le v
    have hdata : (Finset.univ.filter fun q : ι ↦ emb.locData q = v).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun q₁ h₁ q₂ h₂ ↦ ?_
      have heq := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
      exact hlocQ_inj (congrArg Prod.fst heq)
    have hcopy : (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
        (emb.copyWalk q p j).support.count v) ≤ δ := by
      refine sum_le_of_unique_active (fun q : ι ↦ (locQ q, (0 : Fin (H + 1))) = v) _ δ
        (fun q₁ q₂ h1 h2 ↦ hlocQ_inj (congrArg Prod.fst (h1.trans h2.symm))) fun q ↦ ?_
      by_cases hq : (locQ q, (0 : Fin (H + 1))) = v
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
        calc (∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
              (emb.copyWalk q p j).support.count v)
          _ ≤ ∑ p : NonTrivPauli, ∑ _j : Fin (C.qubitPauliDegree q p), 1 := by
              refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              simp only [emb, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
                List.count_cons, List.count_nil, Nat.zero_add]
              split_ifs <;> omega
          _ = ∑ p : NonTrivPauli, C.qubitPauliDegree q p := by simp
          _ = C.qubitDegree q := sum_qubitPauliDegree_eq C q
          _ ≤ δ := hδ.degree_le q
      · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
        refine Nat.le_zero.mpr (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
        simp only [emb, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.count_cons, List.count_nil, Nat.zero_add]
        simp [beq_false_of_ne hq]
    have hspine : (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
        (emb.spineWalk s e).support.count v) ≤ ω :=
      sum_spineWalk_nil_support_count_le emb hω (fun s ↦ (locS s, Fin.last H))
        (fun s₁ s₂ h ↦ hlocS_inj (congrArg Prod.fst h)) (fun _ _ ↦ rfl) v
    have hport : (∑ s : κ, ∑ r : Fin (C.check s).weight,
        let qh := (checkSuppEquiv C s).symm r
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) ≤
        (ω * δ + 1) * (2 * D + 1) := by
      let P := Σ s : κ, Fin (C.check s).weight
      let Q := Σ c : Fin (ω * δ + 1), Fin (Ic c).card
      let f : P → Q := fun ⟨s, r⟩ ↦
        let qh := (checkSuppEquiv C s).symm r
        let c := col (qh.1, s)
        let hmem : (qh.1, s) ∈ Ic c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, qh.2, rfl⟩
        ⟨c, eIc c ⟨(qh.1, s), hmem⟩⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ heq
        obtain ⟨hc, hi⟩ := Sigma.mk.inj_iff.mp heq
        have hpair : (((checkSuppEquiv C s₁).symm r₁).1, s₁) =
            (((checkSuppEquiv C s₂).symm r₂).1, s₂) := by
          have hsub : ∀ {c₁ c₂ : Fin (ω * δ + 1)} {a : {x : ι × κ // x ∈ Ic c₁}}
              {b : {x : ι × κ // x ∈ Ic c₂}},
              c₁ = c₂ → HEq (eIc c₁ a) (eIc c₂ b) → a.1 = b.1 := by
            intro c₁ c₂ a b hce hheq
            subst hce
            exact congrArg Subtype.val ((eIc c₁).injective (eq_of_heq hheq))
          exact hsub hc hi
        have hs : s₁ = s₂ := congrArg Prod.snd hpair
        subst hs
        have hq : ((checkSuppEquiv C s₁).symm r₁).1 = ((checkSuppEquiv C s₁).symm r₂).1 :=
          congrArg Prod.fst hpair
        have hr : r₁ = r₂ := (checkSuppEquiv C s₁).symm.injective (Subtype.ext hq)
        subst hr; rfl
      have hrew : (∑ s : κ, ∑ r : Fin (C.check s).weight,
          let qh := (checkSuppEquiv C s).symm r
          let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
          (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) =
          ∑ x : P, (simpW (f x).1 (f x).2).support.count v := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [emb, f]
        rw [SimpleGraph.Walk.support_copy]
      rw [hrew]
      have hdeg_G : ∀ u : GridVertex (D - 1) m H,
          (Finset.univ.filter fun w : GridVertex (D - 1) m H ↦
            (gridGraph (D - 1) m H).Adj u w).card ≤ 2 * D := fun u ↦ by
        have := gridGraph_degree_le (D - 1) m H u
        have hD1 : D - 1 + 1 = D := by omega
        rwa [hD1] at this
      calc (∑ x : P, (simpW (f x).1 (f x).2).support.count v)
        _ ≤ ∑ y : Q, (simpW y.1 y.2).support.count v :=
            sum_comp_le_of_injective hf_inj (fun y ↦ (simpW y.1 y.2).support.count v)
        _ = ∑ c : Fin (ω * δ + 1), ∑ i : Fin (Ic c).card, (simpW c i).support.count v :=
            Fintype.sum_sigma _
        _ ≤ ∑ _c : Fin (ω * δ + 1), (1 * (2 * D) + 1) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            exact sum_walk_support_count_le_of_congestion hdeg_G
              (fun i₁ i₂ h ↦ hqMap_inj c (congrArg Prod.fst h))
              (simpW c) (hsimpW_nodup c) (hsimpW_cong c) v
        _ = (ω * δ + 1) * (2 * D + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, one_mul]
    dsimp only [ρ]; omega
  have hmain := wire_code_graph_embedding emb hω hω1 hδ
    (show 1 ≤ 4 * H by omega) hcopy_len hspine_len hport_len hdens
  have h12 : Fintype.card ι + 3 * (4 * H) * δ * Fintype.card ι =
      Fintype.card ι + 12 * H * δ * Fintype.card ι := by ring
  have hvol : Fintype.card (WireQubit emb.toWireCodeSpec) ≤ ρ * (m ^ (D - 1) * (H + 1)) := by
    have hcardV : Fintype.card (GridVertex (D - 1) m H) = m ^ (D - 1) * (H + 1) :=
      card_gridVertex (D - 1) m H
    simpa [hcardV] using card_wireQubit_le_density_mul_card emb hdens
  exact ⟨WireQubit emb.toWireCodeSpec, WireCheck emb.toWireCodeSpec, inferInstance, inferInstance,
    inferInstance, emb.toWireCodeSpec.toPresentedSubsystemCode, emb.qubitLoc,
    h12 ▸ hmain.1, hvol, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

/-! ### 4. Theorem `thm:expander-wire-codes`: Congestion-routable graphs (Section 2.4, Alg. 5) -/

/-- A graph `G` is `C_cong`-congestion routable on a terminal subset `V' ⊆ V` if every pairing of
two disjoint injective sets of `l` terminals inside `V'` can be connected by walks in `G` whose
edge congestion is at most `C_cong` (the exact output of Chuzhoy 2016 Theorem 1.2, cited as
Lemma `lem:routing-expanders` in `main.tex`:707–711). -/
def IsCongestionRoutable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (V' : Finset V)
    (C_cong : ℕ) : Prop :=
  ∀ (l : ℕ) (q s : Fin l → V),
    Function.Injective q → Function.Injective s →
    (∀ i, q i ∈ V') → (∀ i, s i ∈ V') → (∀ i j, q i ≠ s j) →
    ∃ w : ∀ i : Fin l, G.Walk (q i) (s i),
      ∀ e : Sym2 V, (Finset.univ.filter fun i : Fin l ↦ e ∈ (w i).edges).card ≤ C_cong

theorem isCongestionRoutable_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {V' : Finset V} {C_cong : ℕ} :
    IsCongestionRoutable G V' C_cong ↔
      ∀ (l : ℕ) (q s : Fin l → V),
        Function.Injective q → Function.Injective s →
        (∀ i, q i ∈ V') → (∀ i, s i ∈ V') → (∀ i j, q i ≠ s j) →
        ∃ w : ∀ i : Fin l, G.Walk (q i) (s i),
          ∀ e : Sym2 V, (Finset.univ.filter fun i : Fin l ↦ e ∈ (w i).edges).card ≤ C_cong :=
  Iff.rfl

/-- The complete graph `⊤` is unconditionally `1`-congestion routable on any subset `V'`. -/
theorem isCongestionRoutable_top {V : Type*} [DecidableEq V] (V' : Finset V) :
    IsCongestionRoutable (⊤ : SimpleGraph V) V' 1 := by
  intro l q s hq _ _ _ hdisj
  refine ⟨fun i ↦ SimpleGraph.Walk.cons (show (⊤ : SimpleGraph V).Adj (q i) (s i) from hdisj i i)
    SimpleGraph.Walk.nil, fun e ↦ ?_⟩
  refine Finset.card_le_one.mpr fun i₁ h₁ i₂ h₂ ↦ ?_
  have he1 : e = s(q i₁, s i₁) := by
    simpa [SimpleGraph.Walk.edges] using (Finset.mem_filter.mp h₁).2
  have he2 : e = s(q i₂, s i₂) := by
    simpa [SimpleGraph.Walk.edges] using (Finset.mem_filter.mp h₂).2
  rcases Sym2.eq_iff.mp (he1.symm.trans he2) with ⟨hqq, _⟩ | ⟨hqs, _⟩
  · exact hq hqq
  · exact absurd hqs (hdisj i₁ i₂)

/-- **Theorem `thm:expander-wire-codes`** (`main.tex`:720–767, Algorithm 5): given any finite graph
`G` of max degree `≤ Δ` that is `C_cong`-congestion routable on a subset `V' ⊆ V`, any stabilizer
code `C` with `Fintype.card ι + Fintype.card κ ≤ V'.card`, max weight `ω ≥ 1`, and max degree `δ`
embeds as a weight-3, multi-qubit-degree-3 subsystem code local on `G` with vertex density at most
`ρ = 1 + δ + ω + (ω * δ + 1) * (C_cong * Δ + 1)`, `n_wire ≤ ρ * Fintype.card V`,
`k_wire = k_in`, and `d_in ≤ ω * d_wire`. -/
theorem expander_wire_code_of_routable {ι : Type u} {κ : Type v} {V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V' : Finset V} {Δ C_cong : ℕ}
    (hΔ : ∀ v : V, (Finset.univ.filter fun u : V ↦ G.Adj v u).card ≤ Δ)
    (hroute : IsCongestionRoutable G V' C_cong)
    (C : PresentedStabilizerCode ι κ) {ω δ : ℕ}
    (hVcard : Fintype.card ι + Fintype.card κ ≤ V'.card)
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) :
    let ρ := 1 + δ + ω + (ω * δ + 1) * (C_cong * Δ + 1)
    ∃ (ι' κ' : Type (max u v)) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → V),
      Fintype.card ι' ≤ ρ * Fintype.card V ∧
      Cwire.toSubsystemCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits ∧
      C.toStabilizerCode.minDist ≤ ω * Cwire.toSubsystemCode.minDist ∧
      Cwire.IsLocalOnGraph G loc ρ ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  classical
  intro ρ
  -- Embed `ι ⊕ κ` injectively into `V'` so qubit and check terminals are disjoint.
  let eSum : ι ⊕ κ ≃ Fin (Fintype.card ι + Fintype.card κ) :=
    (Fintype.equivFin (ι ⊕ κ)).trans (Equiv.cast (by rw [Fintype.card_sum]))
  let eV' : Fin V'.card ≃ {v : V // v ∈ V'} := V'.equivFin.symm
  let locQ (q : ι) : V :=
    (eV' ⟨(eSum (Sum.inl q)).val, lt_of_lt_of_le (eSum (Sum.inl q)).isLt hVcard⟩).1
  let locS (s : κ) : V :=
    (eV' ⟨(eSum (Sum.inr s)).val, lt_of_lt_of_le (eSum (Sum.inr s)).isLt hVcard⟩).1
  have hlocQ_mem : ∀ q, locQ q ∈ V' := fun q ↦ (eV' _).2
  have hlocS_mem : ∀ s, locS s ∈ V' := fun s ↦ (eV' _).2
  have hlocQ_inj : Function.Injective locQ := fun q₁ q₂ h ↦ by
    have h1 := eV'.injective (Subtype.ext h)
    have hv := congrArg Fin.val h1
    exact Sum.inl.inj (eSum.injective (Fin.ext hv))
  have hlocS_inj : Function.Injective locS := fun s₁ s₂ h ↦ by
    have h1 := eV'.injective (Subtype.ext h)
    have hv := congrArg Fin.val h1
    exact Sum.inr.inj (eSum.injective (Fin.ext hv))
  have hloc_disj : ∀ q s, locQ q ≠ locS s := fun q s h ↦ by
    have h1 := eV'.injective (Subtype.ext h)
    have hv := congrArg Fin.val h1
    have h2 := eSum.injective (Fin.ext hv)
    cases h2
  -- Color qubit–check incidences into `ω * δ + 1` matchings (`lem:colourclasses`).
  obtain ⟨col, hcol⟩ := exists_matching_partition_incidence C hω hδ
  let Ic (c : Fin (ω * δ + 1)) : Finset (ι × κ) :=
    Finset.univ.filter fun x : ι × κ ↦ x.1 ∈ (C.check x.2).support ∧ col x = c
  let eIc (c : Fin (ω * δ + 1)) : {x : ι × κ // x ∈ Ic c} ≃ Fin (Ic c).card :=
    (Ic c).equivFin
  let qMap (c : Fin (ω * δ + 1)) (i : Fin (Ic c).card) : V := locQ ((eIc c).symm i).1.1
  let sMap (c : Fin (ω * δ + 1)) (i : Fin (Ic c).card) : V := locS ((eIc c).symm i).1.2
  have hqMap_inj : ∀ c, Function.Injective (qMap c) := fun c i₁ i₂ h ↦ by
    have hq : ((eIc c).symm i₁).1.1 = ((eIc c).symm i₂).1.1 := hlocQ_inj h
    have hm1 := (Finset.mem_filter.mp ((eIc c).symm i₁).2).2
    have hm2 := (Finset.mem_filter.mp ((eIc c).symm i₂).2).2
    have heq : ((eIc c).symm i₁).1 = ((eIc c).symm i₂).1 := by
      by_contra hne
      exact hcol _ _ _ _ hm1.1 hm2.1 hne (Or.inl hq) (hm1.2.trans hm2.2.symm)
    exact (eIc c).symm.injective (Subtype.ext heq)
  have hsMap_inj : ∀ c, Function.Injective (sMap c) := fun c i₁ i₂ h ↦ by
    have hs : ((eIc c).symm i₁).1.2 = ((eIc c).symm i₂).1.2 := hlocS_inj h
    have hm1 := (Finset.mem_filter.mp ((eIc c).symm i₁).2).2
    have hm2 := (Finset.mem_filter.mp ((eIc c).symm i₂).2).2
    have heq : ((eIc c).symm i₁).1 = ((eIc c).symm i₂).1 := by
      by_contra hne
      exact hcol _ _ _ _ hm1.1 hm2.1 hne (Or.inr hs) (hm1.2.trans hm2.2.symm)
    exact (eIc c).symm.injective (Subtype.ext heq)
  -- Route each color class independently with congestion `≤ C_cong`.
  let rawData (c : Fin (ω * δ + 1)) :=
    hroute (Ic c).card (qMap c) (sMap c) (hqMap_inj c) (hsMap_inj c)
      (fun i ↦ hlocQ_mem _) (fun i ↦ hlocS_mem _) (fun i j ↦ hloc_disj _ _)
  let rawW (c : Fin (ω * δ + 1)) : ∀ i : Fin (Ic c).card, G.Walk (qMap c i) (sMap c i) :=
    (rawData c).choose
  have hrawW_cong : ∀ c e,
      (Finset.univ.filter fun i : Fin (Ic c).card ↦ e ∈ (rawW c i).edges).card ≤ C_cong :=
    fun c ↦ (rawData c).choose_spec
  let simpW (c : Fin (ω * δ + 1)) (i : Fin (Ic c).card) : G.Walk (sMap c i) (qMap c i) :=
    (rawW c i).bypass.reverse
  have hsimpW_isPath : ∀ c i, (simpW c i).IsPath := fun c i ↦
    (SimpleGraph.Walk.bypass_isPath (rawW c i)).reverse
  have hsimpW_nodup : ∀ c i, (simpW c i).edges.Nodup := fun c i ↦
    (hsimpW_isPath c i).isTrail.edges_nodup
  have hsimpW_len : ∀ c i, (simpW c i).length ≤ max 1 (Fintype.card V) := fun c i ↦
    (isPath_length_le_card (hsimpW_isPath c i)).trans (le_max_right _ _)
  have hsimpW_cong : ∀ c e,
      (Finset.univ.filter fun i : Fin (Ic c).card ↦ e ∈ (simpW c i).edges).card ≤ C_cong := by
    intro c e
    refine (Finset.card_le_card fun i hi ↦ ?_).trans (hrawW_cong c e)
    have he := (Finset.mem_filter.mp hi).2
    dsimp only [simpW] at he
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Walk.edges_bypass_subset_edges _ he⟩
  -- Build `WalkWireEmbedding` on `G`.
  let emb : WalkWireEmbedding C G :=
    { locData := locQ
      locCopy := fun q _ _ ↦ locQ q
      locSpine := fun s _ ↦ locS s
      copyWalk := fun _ _ _ ↦ (SimpleGraph.Walk.nil).copy (by split_ifs <;> rfl) rfl
      spineWalk := fun _ _ ↦ SimpleGraph.Walk.nil
      portWalk := fun s q p hp ↦
        let hsup : q ∈ (C.check s).support := C.pauliAt_isSome_iff.mp (by rw [hp]; rfl)
        let c := col (q, s)
        let hmem : (q, s) ∈ Ic c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsup, rfl⟩
        let idx := eIc c ⟨(q, s), hmem⟩
        (simpW c idx).copy
          (by dsimp only [sMap, idx]; rw [Equiv.symm_apply_apply])
          (by dsimp only [qMap, idx]; rw [Equiv.symm_apply_apply]) }
  have hcopy_len : ∀ q p j, (emb.copyWalk q p j).length ≤ max 1 (Fintype.card V) := fun _ _ _ ↦ by
    dsimp only [emb]; rw [SimpleGraph.Walk.length_copy]; exact Nat.zero_le _
  have hspine_len : ∀ s e, (emb.spineWalk s e).length ≤ max 1 (Fintype.card V) :=
    fun _ _ ↦ Nat.zero_le _
  have hport_len : ∀ s q p hp, (emb.portWalk s q p hp).length ≤ max 1 (Fintype.card V) :=
    fun s q p hp ↦ by
      dsimp only [emb]
      rw [SimpleGraph.Walk.length_copy]
      exact hsimpW_len _ _
  -- Bound vertex density by `ρ = 1 + δ + ω + (ω * δ + 1) * (C_cong * Δ + 1)`.
  have hdens : ∀ v : V,
      (Finset.univ.filter fun r : WireQubit emb.toWireCodeSpec ↦ emb.qubitLoc r = v).card ≤ ρ := by
    intro v
    have hcard := emb.card_qubitLoc_eq_le v
    have hdata : (Finset.univ.filter fun q : ι ↦ emb.locData q = v).card ≤ 1 :=
      Finset.card_le_one.mpr fun q₁ h₁ q₂ h₂ ↦
        hlocQ_inj ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
    have hcopy : (∑ q : ι, ∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
        (emb.copyWalk q p j).support.count v) ≤ δ := by
      refine sum_le_of_unique_active (fun q : ι ↦ locQ q = v) _ δ
        (fun q₁ q₂ h1 h2 ↦ hlocQ_inj (h1.trans h2.symm)) fun q ↦ ?_
      by_cases hq : locQ q = v
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim]
        calc (∑ p : NonTrivPauli, ∑ j : Fin (C.qubitPauliDegree q p),
              (emb.copyWalk q p j).support.count v)
          _ ≤ ∑ p : NonTrivPauli, ∑ _j : Fin (C.qubitPauliDegree q p), 1 := by
              refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              simp only [emb, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
                List.count_cons, List.count_nil, Nat.zero_add]
              split_ifs <;> omega
          _ = ∑ p : NonTrivPauli, C.qubitPauliDegree q p := by simp
          _ = C.qubitDegree q := sum_qubitPauliDegree_eq C q
          _ ≤ δ := hδ.degree_le q
      · rw [ite_eq_right_iff.mpr fun h ↦ (hq h).elim]
        refine Nat.le_zero.mpr (Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
        simp only [emb, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_nil,
          List.count_cons, List.count_nil, Nat.zero_add]
        simp [beq_false_of_ne hq]
    have hspine : (∑ s : κ, ∑ e : Fin (pathTree ((C.check s).weight - 3)).numAnc,
        (emb.spineWalk s e).support.count v) ≤ ω :=
      sum_spineWalk_nil_support_count_le emb hω locS hlocS_inj (fun _ _ ↦ rfl) v
    have hport : (∑ s : κ, ∑ r : Fin (C.check s).weight,
        let qh := (checkSuppEquiv C s).symm r
        let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
        (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) ≤
        (ω * δ + 1) * (C_cong * Δ + 1) := by
      let P := Σ s : κ, Fin (C.check s).weight
      let Q := Σ c : Fin (ω * δ + 1), Fin (Ic c).card
      let f : P → Q := fun ⟨s, r⟩ ↦
        let qh := (checkSuppEquiv C s).symm r
        let c := col (qh.1, s)
        let hmem : (qh.1, s) ∈ Ic c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, qh.2, rfl⟩
        ⟨c, eIc c ⟨(qh.1, s), hmem⟩⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ heq
        obtain ⟨hc, hi⟩ := Sigma.mk.inj_iff.mp heq
        have hpair : (((checkSuppEquiv C s₁).symm r₁).1, s₁) =
            (((checkSuppEquiv C s₂).symm r₂).1, s₂) := by
          have hsub : ∀ {c₁ c₂ : Fin (ω * δ + 1)} {a : {x : ι × κ // x ∈ Ic c₁}}
              {b : {x : ι × κ // x ∈ Ic c₂}},
              c₁ = c₂ → HEq (eIc c₁ a) (eIc c₂ b) → a.1 = b.1 := by
            intro c₁ c₂ a b hce hheq
            subst hce
            exact congrArg Subtype.val ((eIc c₁).injective (eq_of_heq hheq))
          exact hsub hc hi
        have hs : s₁ = s₂ := congrArg Prod.snd hpair
        subst hs
        have hq : ((checkSuppEquiv C s₁).symm r₁).1 = ((checkSuppEquiv C s₁).symm r₂).1 :=
          congrArg Prod.fst hpair
        have hr : r₁ = r₂ := (checkSuppEquiv C s₁).symm.injective (Subtype.ext hq)
        subst hr; rfl
      have hrew : (∑ s : κ, ∑ r : Fin (C.check s).weight,
          let qh := (checkSuppEquiv C s).symm r
          let hex := Option.isSome_iff_exists.mp (C.pauliAt_isSome_iff.mpr qh.2)
          (emb.portWalk s qh.1 hex.choose hex.choose_spec).support.count v) =
          ∑ x : P, (simpW (f x).1 (f x).2).support.count v := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [emb, f]
        rw [SimpleGraph.Walk.support_copy]
      rw [hrew]
      calc (∑ x : P, (simpW (f x).1 (f x).2).support.count v)
        _ ≤ ∑ y : Q, (simpW y.1 y.2).support.count v :=
            sum_comp_le_of_injective hf_inj (fun y ↦ (simpW y.1 y.2).support.count v)
        _ = ∑ c : Fin (ω * δ + 1), ∑ i : Fin (Ic c).card, (simpW c i).support.count v :=
            Fintype.sum_sigma _
        _ ≤ ∑ _c : Fin (ω * δ + 1), (C_cong * Δ + 1) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            exact sum_walk_support_count_le_of_congestion hΔ (hqMap_inj c)
              (simpW c) (hsimpW_nodup c) (hsimpW_cong c) v
        _ = (ω * δ + 1) * (C_cong * Δ + 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp only [ρ]; omega
  have hmain := wire_code_graph_embedding emb hω hω1 hδ
    (le_max_left 1 (Fintype.card V)) hcopy_len hspine_len hport_len hdens
  exact ⟨WireQubit emb.toWireCodeSpec, WireCheck emb.toWireCodeSpec, inferInstance, inferInstance,
    inferInstance, emb.toWireCodeSpec.toPresentedSubsystemCode, emb.qubitLoc,
    card_wireQubit_le_density_mul_card emb hdens,
    hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

end Papers.arxiv_2410_10194

end
