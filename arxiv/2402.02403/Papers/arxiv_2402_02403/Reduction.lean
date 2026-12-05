module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.PathAndGrid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Routing Reduction (Theorem 8), Disjoint-Path Lifting, and Rigetti Aspen-M Cycle-Grid

This module formalizes Section 4 (part 2) of arXiv:2402.02403:

* **Theorem 8** (`thm:reduction_routing`):
  - `routingNumber_reduction`: `rt(G) ≤ (1 + c * c') * rt(G')` under the subset-routing condition.
  - `lift_protocol_along_hom` and `mergeDisjoint_protocols`: parallel lifting/merging of disjoint
    routing protocols.
  - `routingNumber_reduction_of_disjoint_paths`: vertex-disjoint path specialization.
  - `c4_subset_routing_counterexample` & `p3_even_path_swap_counterexample` (Formalization Note 2).
* **Rigetti Aspen-M cycle-grid (`cycleGridGraph r s`, Fig. 1)**:
  - `cycleGridGraph`: degree-`≤ 3` `r × s` grid of 8-cycles embedded in `Fin (2*r) × Fin (4*s)`
    (Aspen-M: `r = 2, s = 5`, 80 qubits on `4 × 20`).
  - `routingNumber_cycleGrid_le`: `rt(cycleGridGraph r s) ≤ 7 * rt(P_{2r} □ P_{4s})`.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### Theorem 8 (`thm:reduction_routing`) and Vertex-Disjoint Path Corollary -/

/-- **Theorem 8** (`thm:reduction_routing` of arXiv:2402.02403, subset-routing form): if `G` and
`G'` share vertex set `V` (`G'` connected) and `E(G') \ E(G)` is covered by `c` subgraphs
`E'_1, ..., E'_c` such that every matching `m` supported in `E'_i` satisfies `rt(G, m.perm) ≤ c'`,
then `rt(G) ≤ (1 + c * c') * rt(G')`. -/
theorem routingNumber_reduction {V : Type*} [Finite V] {G G' : SimpleGraph V}
    (hG' : G'.Connected) {c c' : ℕ} (E' : Fin c → SimpleGraph V)
    (hcov : ∀ u v, G'.Adj u v → ¬ G.Adj u v → ∃ i : Fin c, (E' i).Adj u v)
    (hsub_route : ∀ (i : Fin c) (m : MatchingStep (E' i)),
      ∃ p : RoutingProtocol G, p.length ≤ c' ∧ RoutingProtocol.perm p = m.perm) :
    routingNumber G ≤ (1 + c * c') * routingNumber G' := by
  classical
  -- Simulate a single `MatchingStep G'` in `≤ 1 + c * c'` rounds on `G`
  have hstep_sim : ∀ m : MatchingStep G',
      ∃ p : RoutingProtocol G, p.length ≤ 1 + c * c' ∧ RoutingProtocol.perm p = m.perm := by
    intro m
    -- Assign each moved vertex `u` with `¬ G.Adj u (m.perm u)` to the least `i < c` with
    -- `(E' ⟨i, _⟩).Adj u (m.perm u)`. Symmetry of `Adj` makes `label (m.perm u) = label u`.
    have hex_i : ∀ u, m.perm u ≠ u → ¬ G.Adj u (m.perm u) →
        ∃ i : ℕ, ∃ hi : i < c, (E' ⟨i, hi⟩).Adj u (m.perm u) := by
      intro u hne hna
      obtain ⟨i, hi⟩ := hcov u (m.perm u) (m.adj_of_ne u hne) hna
      exact ⟨i.1, i.2, hi⟩
    let label (u : V) : Option (Fin c) :=
      if hne : m.perm u ≠ u then
        if hna : G.Adj u (m.perm u) then none
        else
          let idx := Nat.find (hex_i u hne hna)
          some ⟨idx, (Nat.find_spec (hex_i u hne hna)).1⟩
      else none
    have hlabel_symm : ∀ u, label (m.perm u) = label u := by
      intro u
      simp only [label]
      by_cases hne : m.perm u ≠ u
      · have hne' : m.perm (m.perm u) ≠ m.perm u := by rw [m.perm_perm]; exact hne.symm
        rw [dite_eq_left hne', dite_eq_left hne]
        by_cases ha : G.Adj u (m.perm u)
        · have ha' : G.Adj (m.perm u) (m.perm (m.perm u)) := by rw [m.perm_perm]; exact ha.symm
          rw [dite_eq_left ha', dite_eq_left ha]
        · have ha' : ¬ G.Adj (m.perm u) (m.perm (m.perm u)) := by
            rw [m.perm_perm]; exact fun h ↦ ha h.symm
          rw [dite_eq_right ha', dite_eq_right ha]
          congr 1; ext; dsimp
          apply le_antisymm
          · refine Nat.find_min' (hex_i (m.perm u) hne' ha') ?_
            have hs := Nat.find_spec (hex_i u hne ha)
            refine ⟨hs.1, ?_⟩
            rw [m.perm_perm]; exact hs.2.symm
          · refine Nat.find_min' (hex_i u hne ha) ?_
            set k := Nat.find (hex_i (m.perm u) hne' ha')
            have hs : ∃ hi : k < c, (E' ⟨k, hi⟩).Adj (m.perm u) (m.perm (m.perm u)) :=
              Nat.find_spec (hex_i (m.perm u) hne' ha')
            refine ⟨hs.1, ?_⟩
            have hadj := hs.2
            rw [m.perm_perm] at hadj
            exact hadj.symm
      · push Not at hne
        simp only [hne]
    -- Restrict `m` to edges in `G` (`m₀`) and to edges with `label u = some i` (`m_i`)
    let m₀ : MatchingStep G :=
      let f : V → V := fun u ↦ if G.Adj u (m.perm u) then m.perm u else u
      have hf_inv : Function.Involutive f := by
        intro u
        by_cases h1 : G.Adj u (m.perm u)
        · simp [f, h1, h1.symm, m.perm_perm]
        · simp [f, h1]
      { perm := hf_inv.toPerm f
        mul_self := by ext u; exact hf_inv u
        adj_of_ne := by
          intro u hne
          change G.Adj u (f u)
          change f u ≠ u at hne
          simp only [f] at hne ⊢
          split_ifs at hne ⊢ with h1
          · exact h1
          · exact absurd rfl hne }
    let mSub (i : Fin c) : MatchingStep (E' i) :=
      let f : V → V := fun u ↦ if label u = some i then m.perm u else u
      have hf_inv : Function.Involutive f := by
        intro u
        by_cases h1 : label u = some i
        · have h2 : label (m.perm u) = some i := (hlabel_symm u).trans h1
          simp [f, h1, h2, m.perm_perm]
        · simp [f, h1]
      { perm := hf_inv.toPerm f
        mul_self := by ext u; exact hf_inv u
        adj_of_ne := by
          intro u hne
          change (E' i).Adj u (f u)
          change f u ≠ u at hne
          simp only [f] at hne ⊢
          split_ifs at hne ⊢ with h1
          · simp only [label] at h1
            rw [dite_eq_left hne] at h1
            by_cases hna' : G.Adj u (m.perm u)
            · simp [hna'] at h1
            · rw [dite_eq_right hna'] at h1
              have hi_eq :
                  ⟨Nat.find (hex_i u hne hna'), (Nat.find_spec (hex_i u hne hna')).1⟩ = i :=
                Option.some.inj h1
              rw [← hi_eq]
              exact (Nat.find_spec (hex_i u hne hna')).2
          · exact absurd rfl hne }
    -- Compose `[m₀]` with the `c` protocols from `hsub_route i (mSub i)`
    have hcomb : ∀ k : ℕ, (hk : k ≤ c) →
        ∃ p : RoutingProtocol G,
          p.length ≤ 1 + k * c' ∧
          ∀ u : V, RoutingProtocol.perm p u =
            if G.Adj u (m.perm u) ∨ ∃ i : Fin c, i.1 < k ∧ label u = some i then
              m.perm u
            else u := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨[m₀], by simp, fun u ↦ ?_⟩
        simp only [RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul,
          Nat.not_lt_zero, false_and, exists_false, or_false]
        rfl
      | succ k ih =>
        intro hk
        obtain ⟨p₁, hl₁, hp₁⟩ := ih (by omega)
        let ik : Fin c := ⟨k, by omega⟩
        obtain ⟨p₂, hl₂, hp₂⟩ := hsub_route ik (mSub ik)
        refine ⟨p₁ ++ p₂, ?_, fun u ↦ ?_⟩
        · simp only [List.length_append]
          have : (k + 1) * c' = k * c' + c' := by ring
          omega
        · rw [RoutingProtocol.perm_append, Equiv.Perm.mul_apply, hp₁ u, hp₂]
          by_cases hprev : G.Adj u (m.perm u) ∨ ∃ i : Fin c, i.1 < k ∧ label u = some i
          · rw [ite_eq_left hprev]
            have hnot_ik : label (m.perm u) ≠ some ik := by
              rw [hlabel_symm]
              rcases hprev with ha | ⟨i, hik, hli⟩
              · simp only [label]
                by_cases hne : m.perm u ≠ u
                · simp [hne, ha]
                · simp [hne]
              · rw [hli]
                intro hEq
                have : i = ik := Option.some.inj hEq
                have : i.1 = k := congrArg Fin.val this
                omega
            have hmSub_fix : (mSub ik).perm (m.perm u) = m.perm u := by
              change (if label (m.perm u) = some ik then m.perm (m.perm u) else m.perm u) = _
              rw [ite_eq_right hnot_ik]
            rw [hmSub_fix, ite_eq_left]
            rcases hprev with ha | ⟨i, hik, hli⟩
            · exact Or.inl ha
            · exact Or.inr ⟨i, by omega, hli⟩
          · rw [ite_eq_right hprev]
            change (if label u = some ik then m.perm u else u) = _
            by_cases hlik : label u = some ik
            · rw [ite_eq_left hlik, ite_eq_left]
              exact Or.inr ⟨ik, by simp [ik], hlik⟩
            · rw [ite_eq_right hlik, ite_eq_right]
              rintro (ha | ⟨i, hik, hli⟩)
              · exact hprev (Or.inl ha)
              · by_cases hi_eq : i.1 = k
                · have : i = ik := Fin.ext hi_eq
                  exact hlik (this ▸ hli)
                · exact hprev (Or.inr ⟨i, by omega, hli⟩)
    obtain ⟨p, hlen, hp⟩ := hcomb c (le_refl c)
    refine ⟨p, hlen, ?_⟩
    ext u
    rw [hp u]
    by_cases hne : m.perm u ≠ u
    · rw [ite_eq_left]
      by_cases ha : G.Adj u (m.perm u)
      · exact Or.inl ha
      · right
        refine ⟨⟨Nat.find (hex_i u hne ha), (Nat.find_spec (hex_i u hne ha)).1⟩,
          (Nat.find_spec (hex_i u hne ha)).1, ?_⟩
        simp [label, hne, ha]
    · push Not at hne
      split_ifs <;> simp [hne]
  rw [routingNumber_le_iff]
  intro π
  obtain ⟨p', hlen', hp'⟩ := exists_protocol_eq_routingDist_of_connected hG' π
  have hsim : ∀ q : RoutingProtocol G',
      ∃ p : RoutingProtocol G, p.length ≤ (1 + c * c') * q.length ∧
        RoutingProtocol.perm p = RoutingProtocol.perm q := by
    intro q
    induction q with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons m ms ih =>
      obtain ⟨p₁, hl₁, hp₁⟩ := hstep_sim m
      obtain ⟨p₂, hl₂, hp₂⟩ := ih
      refine ⟨p₁ ++ p₂, ?_, by
        rw [RoutingProtocol.perm_append, hp₁, hp₂, RoutingProtocol.perm_cons]⟩
      simp only [List.length_append, List.length_cons]
      nlinarith
  obtain ⟨p, hlen, hp⟩ := hsim p'
  calc routingDist G π
      ≤ p.length := routingDist_le_of_protocol p (hp.trans hp')
    _ ≤ (1 + c * c') * p'.length := hlen
    _ = (1 + c * c') * routingDist G' π := by rw [hlen']
    _ ≤ (1 + c * c') * routingNumber G' :=
        Nat.mul_le_mul_left _ (routingDist_le_routingNumber G' π)

/-! ### Parallel Routing Along Vertex-Disjoint Paths (Corollary to Theorem 8) -/

/-- Lift a routing protocol along an injective graph homomorphism `φ : H →g G` (supported inside
the range of `φ`). -/
theorem lift_protocol_along_hom {V W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H →g G) (hinj : Function.Injective φ) (p : RoutingProtocol H) :
    ∃ q : RoutingProtocol G,
      q.length = p.length ∧
      (∀ m ∈ q, ∀ v, v ∉ Set.range φ → m.perm v = v) ∧
      (∀ w : W, RoutingProtocol.perm q (φ w) = φ (RoutingProtocol.perm p w)) ∧
      (∀ v : V, v ∉ Set.range φ → RoutingProtocol.perm q v = v) := by
  classical
  let liftStep (m : MatchingStep H) : MatchingStep G :=
    let f : V → V := fun v ↦
      if h : ∃ w, φ w = v then φ (m.perm h.choose) else v
    have hf_range : ∀ w, f (φ w) = φ (m.perm w) := by
      intro w
      have h : ∃ w', φ w' = φ w := ⟨w, rfl⟩
      simp only [f, dite_eq_left h]
      rw [hinj h.choose_spec]
    have hf_out : ∀ v, v ∉ Set.range φ → f v = v := by
      intro v hv
      change ¬ ∃ w, φ w = v at hv
      simp only [f, dite_eq_right hv]
    have hf_inv : Function.Involutive f := by
      intro v
      by_cases hv : v ∈ Set.range φ
      · rcases hv with ⟨w, rfl⟩
        rw [hf_range w, hf_range (m.perm w), m.perm_perm]
      · rw [hf_out v hv, hf_out v hv]
    { perm := hf_inv.toPerm f
      mul_self := by ext v; exact hf_inv v
      adj_of_ne := by
        intro v hne
        change G.Adj v (f v)
        change f v ≠ v at hne
        by_cases hv : v ∈ Set.range φ
        · rcases hv with ⟨w, rfl⟩
          rw [hf_range w] at hne ⊢
          exact φ.map_rel (m.adj_of_ne w fun h ↦ hne (congrArg φ h))
        · exact absurd (hf_out v hv) hne }
  refine ⟨p.map liftStep, List.length_map _, ?_, ?_, ?_⟩
  · intro m hm v hv
    rcases List.mem_map.mp hm with ⟨m₀, _, rfl⟩
    change (if h : ∃ w, φ w = v then φ (m₀.perm h.choose) else v) = v
    exact dite_eq_right hv
  · induction p with
    | nil => intro w; simp
    | cons m ms ih =>
      intro w
      simp only [List.map_cons, RoutingProtocol.perm_cons, Equiv.Perm.mul_apply]
      have h1 : (liftStep m).perm (φ w) = φ (m.perm w) := by
        have h : ∃ w', φ w' = φ w := ⟨w, rfl⟩
        change (if h : ∃ w', φ w' = φ w then φ (m.perm h.choose) else φ w) = φ (m.perm w)
        rw [dite_eq_left h, hinj h.choose_spec]
      rw [h1, ih]
  · induction p with
    | nil => intro v _; simp
    | cons m ms ih =>
      intro v hv
      simp only [List.map_cons, RoutingProtocol.perm_cons, Equiv.Perm.mul_apply]
      have h1 : (liftStep m).perm v = v := by
        change (if h : ∃ w, φ w = v then φ (m.perm h.choose) else v) = v
        exact dite_eq_right hv
      rw [h1, ih v hv]

/-- Merge two routing protocols on `G` whose steps are supported on disjoint vertex sets into a
single parallel protocol of length `max p.length q.length`. -/
theorem mergeDisjoint_protocols {V : Type*} {G : SimpleGraph V} {U₁ U₂ : Set V}
    (hdisj : Disjoint U₁ U₂) (p₁ p₂ : RoutingProtocol G)
    (h₁ : ∀ m ∈ p₁, m.support ⊆ U₁) (h₂ : ∀ m ∈ p₂, m.support ⊆ U₂) :
    ∃ p : RoutingProtocol G,
      p.length = max p₁.length p₂.length ∧
      (∀ m ∈ p, m.support ⊆ U₁ ∪ U₂) ∧
      RoutingProtocol.perm p = RoutingProtocol.perm p₁ * RoutingProtocol.perm p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
    exact ⟨p₂, by simp, fun m hm ↦ (h₂ m hm).trans Set.subset_union_right, by simp⟩
  | cons m₁ ms₁ ih =>
    cases p₂ with
    | nil =>
      exact ⟨m₁ :: ms₁, by simp, fun m hm ↦ (h₁ m hm).trans Set.subset_union_left, by simp⟩
    | cons m₂ ms₂ =>
      have hm₁ : m₁.support ⊆ U₁ := h₁ m₁ List.mem_cons_self
      have hm₂ : m₂.support ⊆ U₂ := h₂ m₂ List.mem_cons_self
      have hms₁ : ∀ m ∈ ms₁, m.support ⊆ U₁ := fun m hm ↦ h₁ m (List.mem_cons_of_mem _ hm)
      have hms₂ : ∀ m ∈ ms₂, m.support ⊆ U₂ := fun m hm ↦ h₂ m (List.mem_cons_of_mem _ hm)
      obtain ⟨p, hlen, hsupp, hperm⟩ := ih ms₂ hms₁ hms₂
      have hdm : Disjoint m₁.support m₂.support := hdisj.mono hm₁ hm₂
      refine ⟨m₁.merge m₂ hdm :: p, by simp [hlen], ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | htail
        · exact (m₁.merge_support_subset m₂ hdm).trans (Set.union_subset_union hm₁ hm₂)
        · exact hsupp m htail
      · simp only [RoutingProtocol.perm_cons, hperm, MatchingStep.merge_perm]
        -- `ms₂.perm` is supported in `U₂` and `m₁.perm` is supported in `U₁`, so they commute!
        have hcomm : RoutingProtocol.perm ms₂ * m₁.perm = m₁.perm * RoutingProtocol.perm ms₂ := by
          have hms₂_fix : ∀ v, v ∉ U₂ → RoutingProtocol.perm ms₂ v = v := by
            have haux : ∀ (q : RoutingProtocol G), (∀ m ∈ q, m.support ⊆ U₂) →
                ∀ v, v ∉ U₂ → RoutingProtocol.perm q v = v := by
              intro q hq v hv
              induction q with
              | nil => simp
              | cons m ms ihq =>
                simp only [RoutingProtocol.perm_cons, Equiv.Perm.mul_apply]
                have hmv : m.perm v = v := by
                  by_contra hne
                  exact hv (hq m List.mem_cons_self ((MatchingStep.mem_support_iff m).mpr hne))
                rw [hmv]
                exact ihq fun m' hm' ↦ hq m' (List.mem_cons_of_mem _ hm')
            exact haux ms₂ hms₂
          have hm₁_fix : ∀ v, v ∉ U₁ → m₁.perm v = v := fun v hv ↦ by
            by_contra hne; exact hv (hm₁ ((MatchingStep.mem_support_iff m₁).mpr hne))
          ext v
          simp only [Equiv.Perm.mul_apply]
          by_cases hv1 : v ∈ U₁
          · have hv2 : v ∉ U₂ := Set.disjoint_left.mp hdisj hv1
            have hm1v : m₁.perm v ∈ U₁ := by
              by_contra hnot
              have h := hm₁_fix (m₁.perm v) hnot
              rw [m₁.perm_perm] at h
              exact hnot (h ▸ hv1)
            rw [hms₂_fix v hv2, hms₂_fix (m₁.perm v) (Set.disjoint_left.mp hdisj hm1v)]
          · rw [hm₁_fix v hv1]
            by_cases hv2 : v ∈ U₂
            · have h2v : RoutingProtocol.perm ms₂ v ∈ U₂ := by
                by_contra hnot
                have := hms₂_fix (RoutingProtocol.perm ms₂ v) hnot
                have heq := (RoutingProtocol.perm ms₂).injective this
                exact hnot (heq.symm ▸ hv2)
              rw [hm₁_fix (RoutingProtocol.perm ms₂ v) (Set.disjoint_right.mp hdisj h2v)]
            · rw [hms₂_fix v hv2, hm₁_fix v hv1]
        calc RoutingProtocol.perm ms₁ * RoutingProtocol.perm ms₂ * (m₁.perm * m₂.perm)
            = RoutingProtocol.perm ms₁ * (RoutingProtocol.perm ms₂ * m₁.perm) * m₂.perm := by
              simp only [mul_assoc]
          _ = RoutingProtocol.perm ms₁ * (m₁.perm * RoutingProtocol.perm ms₂) * m₂.perm := by
              rw [hcomm]
          _ = RoutingProtocol.perm ms₁ * m₁.perm * (RoutingProtocol.perm ms₂ * m₂.perm) := by
              simp only [mul_assoc]

/-- **Vertex-Disjoint Paths Corollary to Theorem 8** (arXiv:2402.02403, line 549):
if `E(G') \ E(G)` is covered by `c` families of edges `E'_i`, and within each `E'_i` every pair
of endpoints is joined by a path in `G` of length `L_e` (with `L_e ≤ c'` if `Odd L_e`, or
`L_e + 1 ≤ c'` in general) such that paths for distinct edges of `E'_i` are vertex-disjoint, then
`rt(G) ≤ (1 + c * c') * rt(G')`. -/
theorem routingNumber_reduction_of_disjoint_paths {V : Type*} [Finite V]
    {G G' : SimpleGraph V} (hG' : G'.Connected) {c c' : ℕ}
    (paths : Fin c → List (Σ L : ℕ, {φ : pathGraph (L + 1) →g G // Function.Injective φ}))
    (hlen : ∀ (i : Fin c), ∀ seg ∈ paths i,
      1 ≤ seg.1 ∧ ((Odd seg.1 ∧ seg.1 ≤ c') ∨ seg.1 + 1 ≤ c'))
    (hdisj : ∀ (i : Fin c), (paths i).Pairwise fun s₁ s₂ ↦
      Disjoint (Set.range s₁.2.1) (Set.range s₂.2.1))
    (hcov : ∀ u v, G'.Adj u v → ¬ G.Adj u v →
      ∃ (i : Fin c) (seg : Σ L : ℕ, {φ : pathGraph (L + 1) →g G // Function.Injective φ}),
        seg ∈ paths i ∧
        ((seg.2.1 ⟨0, by omega⟩ = u ∧ seg.2.1 ⟨seg.1, by omega⟩ = v) ∨
         (seg.2.1 ⟨0, by omega⟩ = v ∧ seg.2.1 ⟨seg.1, by omega⟩ = u))) :
    routingNumber G ≤ (1 + c * c') * routingNumber G' := by
  classical
  let E' (i : Fin c) : SimpleGraph V :=
    SimpleGraph.fromRel fun u v ↦
      ∃ seg ∈ paths i,
        seg.2.1 ⟨0, by omega⟩ = u ∧ seg.2.1 ⟨seg.1, by omega⟩ = v
  refine routingNumber_reduction hG' E' ?_ ?_
  · intro u v hadj hna
    obtain ⟨i, seg, hseg, hdir⟩ := hcov u v hadj hna
    refine ⟨i, hadj.ne, ?_⟩
    rcases hdir with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact Or.inl ⟨seg, hseg, h0, h1⟩
    · exact Or.inr ⟨seg, hseg, h0, h1⟩
  · intro i m
    -- For each segment `seg ∈ paths i`: if `m.perm` swaps its two endpoints, swap them along
    -- `seg.2.1` in `≤ c'` rounds; else use `[]`. Merge all segments in parallel!
    have hseg_prot : ∀ seg ∈ paths i,
        ∃ p : RoutingProtocol G,
          p.length ≤ c' ∧
          (∀ step ∈ p, step.support ⊆ Set.range seg.2.1) ∧
          (∀ v, v ∉ Set.range seg.2.1 → RoutingProtocol.perm p v = v) ∧
          (∀ w : Fin (seg.1 + 1), RoutingProtocol.perm p (seg.2.1 w) =
            if m.perm (seg.2.1 ⟨0, by omega⟩) = seg.2.1 ⟨seg.1, by omega⟩ then
              seg.2.1 (Equiv.swap ⟨0, by omega⟩ ⟨seg.1, by omega⟩ w)
            else seg.2.1 w) := by
      intro seg hseg
      obtain ⟨hL1, hLc'⟩ := hlen i seg hseg
      by_cases hact : m.perm (seg.2.1 ⟨0, by omega⟩) = seg.2.1 ⟨seg.1, by omega⟩
      · have hdist : routingDist (pathGraph (seg.1 + 1))
            (Equiv.swap ⟨0, by omega⟩ ⟨seg.1, by omega⟩) ≤ c' := by
          rcases hLc' with ⟨hodd, hle⟩ | hle
          · exact (routingDist_pathGraph_swap_endpoints_odd hodd).trans hle
          · exact (routingDist_pathGraph_swap_endpoints hL1).trans hle
        obtain ⟨p₀, hp₀_len, hp₀_perm⟩ := exists_protocol_eq_routingDist_of_connected
          (pathGraph_connected (n := seg.1 + 1) (by omega))
          (Equiv.swap ⟨0, by omega⟩ ⟨seg.1, by omega⟩)
        obtain ⟨q, hq_len, hq_out, hq_on, hq_fix⟩ :=
          lift_protocol_along_hom seg.2.1 seg.2.2 p₀
        refine ⟨q, by omega, ?_, hq_fix, fun w ↦ ?_⟩
        · intro step hstep v hv
          by_contra hnot
          exact (MatchingStep.mem_support_iff step).mp hv (hq_out step hstep v hnot)
        · rw [ite_eq_left hact, hq_on w, hp₀_perm]
      · refine ⟨[], Nat.zero_le _, ?_, ?_, ?_⟩
        · intro _ h; exact nomatch h
        · intro _ _; simp
        · intro w; rw [RoutingProtocol.perm_nil, Equiv.Perm.one_apply, ite_eq_right hact]
    -- Fold `mergeDisjoint_protocols` over `paths i`
    have hfold : ∀ (ls : List (Σ L : ℕ, {φ : pathGraph (L + 1) →g G // Function.Injective φ})),
        (∀ seg ∈ ls, seg ∈ paths i) →
        (ls.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.2.1) (Set.range s₂.2.1)) →
        ∃ p : RoutingProtocol G,
          p.length ≤ c' ∧
          (∀ step ∈ p, step.support ⊆ ⋃ seg ∈ ls, Set.range seg.2.1) ∧
          (∀ v, (∀ seg ∈ ls, v ∉ Set.range seg.2.1) → RoutingProtocol.perm p v = v) ∧
          (∀ seg ∈ ls, ∀ w : Fin (seg.1 + 1), RoutingProtocol.perm p (seg.2.1 w) =
            if m.perm (seg.2.1 ⟨0, by omega⟩) = seg.2.1 ⟨seg.1, by omega⟩ then
              seg.2.1 (Equiv.swap ⟨0, by omega⟩ ⟨seg.1, by omega⟩ w)
            else seg.2.1 w) := by
      intro ls
      induction ls with
      | nil =>
        intro _ _
        exact ⟨[], Nat.zero_le _, (fun _ h ↦ nomatch h), fun _ _ ↦ by simp, fun _ h ↦ nomatch h⟩
      | cons seg rest ih =>
        intro hsub hpw
        rcases List.pairwise_cons.mp hpw with ⟨hseg_d, hrest_pw⟩
        obtain ⟨p₁, hl₁, hs₁, hf₁, ho₁⟩ := hseg_prot seg (hsub seg List.mem_cons_self)
        obtain ⟨p₂, hl₂, hs₂, hf₂, ho₂⟩ :=
          ih (fun s hs ↦ hsub s (List.mem_cons_of_mem _ hs)) hrest_pw
        have hdisj_sr : Disjoint (Set.range seg.2.1) (⋃ s ∈ rest, Set.range s.2.1) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          simp only [Set.mem_iUnion] at hx2
          rcases hx2 with ⟨s, hs, hxs⟩
          exact Set.disjoint_left.mp (hseg_d s hs) hx1 hxs
        obtain ⟨p, hplen, hpsupp, hpperm⟩ := mergeDisjoint_protocols hdisj_sr p₁ p₂ hs₁ hs₂
        refine ⟨p, by rw [hplen]; exact max_le hl₁ hl₂, ?_, ?_, ?_⟩
        · intro step hstep
          refine (hpsupp step hstep).trans ?_
          intro x hx
          simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons] at hx ⊢
          rcases hx with h | ⟨s, hs, hxs⟩
          · exact ⟨seg, Or.inl rfl, h⟩
          · exact ⟨s, Or.inr hs, hxs⟩
        · intro v hv
          rw [hpperm, Equiv.Perm.mul_apply,
            hf₂ v (fun s hs ↦ hv s (List.mem_cons_of_mem _ hs)),
            hf₁ v (hv seg List.mem_cons_self)]
        · intro s hs w
          rcases List.mem_cons.mp hs with rfl | htail
          · have hnot_rest : ∀ t ∈ rest, s.2.1 w ∉ Set.range t.2.1 := fun t ht hmem ↦
              Set.disjoint_left.mp (hseg_d t ht) ⟨w, rfl⟩ hmem
            rw [hpperm, Equiv.Perm.mul_apply, hf₂ _ hnot_rest, ho₁ w]
          · have hmem_rest : RoutingProtocol.perm p₂ (s.2.1 w) ∈ Set.range s.2.1 := by
              rw [ho₂ s htail w]
              split_ifs <;> exact ⟨_, rfl⟩
            have hnot_seg : RoutingProtocol.perm p₂ (s.2.1 w) ∉ Set.range seg.2.1 :=
              Set.disjoint_right.mp (hseg_d s htail) hmem_rest
            rw [hpperm, Equiv.Perm.mul_apply, hf₁ _ hnot_seg, ho₂ s htail w]
    obtain ⟨p, hplen, _, hpfix, hpon⟩ := hfold (paths i) (fun _ h ↦ h) (hdisj i)
    refine ⟨p, hplen, ?_⟩
    ext v
    by_cases hmv : m.perm v = v
    · rw [hmv]
      by_cases hex : ∃ seg ∈ paths i, v ∈ Set.range seg.2.1
      · rcases hex with ⟨seg, hseg, ⟨w, rfl⟩⟩
        rw [hpon seg hseg w]
        split_ifs with hact
        · by_cases hw0 : w = ⟨0, by omega⟩
          · subst hw0
            rw [hmv] at hact
            have h0L := seg.2.2 hact
            have hL1 := (hlen i seg hseg).1
            have : (0 : ℕ) = seg.1 := congrArg Fin.val h0L
            omega
          · by_cases hwL : w = ⟨seg.1, by omega⟩
            · subst hwL
              have hinv : m.perm (seg.2.1 ⟨seg.1, by omega⟩) = seg.2.1 ⟨0, by omega⟩ := by
                rw [← hact, m.perm_perm]
              rw [hmv] at hinv
              have hL0 := seg.2.2 hinv
              have hL1 := (hlen i seg hseg).1
              have : seg.1 = 0 := congrArg Fin.val hL0
              omega
            · rw [Equiv.swap_apply_of_ne_of_ne hw0 hwL]
        · rfl
      · push Not at hex
        exact hpfix v hex
    · have hadj := m.adj_of_ne v hmv
      rcases hadj with ⟨_, ⟨seg, hseg, h0, h1⟩ | ⟨seg, hseg, h0, h1⟩⟩
      · have hact : m.perm (seg.2.1 ⟨0, by omega⟩) = seg.2.1 ⟨seg.1, by omega⟩ := by
          rw [h0, h1]
        calc RoutingProtocol.perm p v
            = RoutingProtocol.perm p (seg.2.1 ⟨0, by omega⟩) := by rw [h0]
          _ = seg.2.1 (Equiv.swap ⟨0, by omega⟩ ⟨seg.1, by omega⟩ ⟨0, by omega⟩) := by
              rw [hpon seg hseg ⟨0, by omega⟩, ite_eq_left hact]
          _ = m.perm v := by rw [Equiv.swap_apply_left, h1]
      · have hact : m.perm (seg.2.1 ⟨0, by omega⟩) = seg.2.1 ⟨seg.1, by omega⟩ := by
          rw [h0, ← h1, m.perm_perm]
        calc RoutingProtocol.perm p v
            = RoutingProtocol.perm p (seg.2.1 ⟨seg.1, by omega⟩) := by rw [h1]
          _ = seg.2.1 (Equiv.swap ⟨0, by omega⟩ ⟨seg.1, by omega⟩ ⟨seg.1, by omega⟩) := by
              rw [hpon seg hseg ⟨seg.1, by omega⟩, ite_eq_left hact]
          _ = m.perm v := by rw [Equiv.swap_apply_right, h0]

/-! ### Formalization Note 2 Witnesses (`C₄` Subset-Routing and `P₃` Even-Path Swap) -/

/-- **Formalization note witness 2a (Theorem 8, line 532 vs. line 545)**:
on the 4-cycle `C₄` with `E₁' = {(0, 2), (1, 3)}`, the full product `π₁ = (0, 2)(1, 3)` has
`rt(C₄, π₁) ≤ 2`, yet the single-edge subset `(0, 2) ⊆ E₁'` has `rt(C₄, (0, 2)) = 3 > 2`. -/
theorem c4_subset_routing_counterexample :
    let C4 : SimpleGraph (Fin 4) :=
      SimpleGraph.fromRel fun u v : Fin 4 ↦ (u.1 + 1) % 4 = v.1
    routingDist C4 (Equiv.swap 0 2 * Equiv.swap 1 3) ≤ 2 ∧
      3 ≤ routingDist C4 (Equiv.swap 0 2) := by
  intro C4
  have h01 : C4.Adj 0 1 := ⟨by decide, Or.inl (by decide)⟩
  have h12 : C4.Adj 1 2 := ⟨by decide, Or.inl (by decide)⟩
  have h23 : C4.Adj 2 3 := ⟨by decide, Or.inl (by decide)⟩
  have h30 : C4.Adj 3 0 := ⟨by decide, Or.inl (by decide)⟩
  constructor
  · let m₁ : MatchingStep C4 :=
      { perm := Equiv.swap 0 1 * Equiv.swap 2 3
        mul_self := by ext x; fin_cases x <;> decide
        adj_of_ne := by
          intro v _
          fin_cases v
          · exact h01
          · exact h01.symm
          · exact h23
          · exact h23.symm }
    let m₂ : MatchingStep C4 :=
      { perm := Equiv.swap 1 2 * Equiv.swap 3 0
        mul_self := by ext x; fin_cases x <;> decide
        adj_of_ne := by
          intro v _
          fin_cases v
          · exact h30.symm
          · exact h12
          · exact h12.symm
          · exact h30 }
    have hp : RoutingProtocol.perm [m₁, m₂] = Equiv.swap 0 2 * Equiv.swap 1 3 := by
      simp only [RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul, m₁, m₂]
      ext x; fin_cases x <;> decide
    exact (routingDist_le_of_protocol [m₁, m₂] hp).trans (by simp)
  · have hconn : C4.Connected := by
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      have h0 : ∀ k : Fin 4, C4.Reachable 0 k := fun k ↦ by
        fin_cases k
        · exact SimpleGraph.Reachable.refl 0
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
        · exact h30.symm.reachable
      exact (h0 u).symm.trans (h0 v)
    obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist_of_connected hconn (Equiv.swap 0 2)
    rw [← hlen]
    -- Show `p.length ≤ 2` is impossible: `C4` is bipartite (`0, 2` even; `1, 3` odd), so any edge
    -- flips parity! Every 2-step protocol reaching `0 ↦ 2` and `2 ↦ 0` must send `0 → b → 2` and
    -- `2 → c → 0` (`b, c ∈ {1, 3}`), so step 1 swaps `{0, b}` and `{2, c}` (`b ≠ c`), sending
    -- `b → 0` and `c → 2`; then step 2 sends `b` to `2` (or `c` to `0`) instead of fixing `b, c`!
    by_contra hlt
    have hle2 : p.length ≤ 2 := by omega
    have hstep_adj : ∀ (m : MatchingStep C4) (x : Fin 4),
        m.perm x = x ∨ (x.1 + 1) % 4 = (m.perm x).1 ∨ ((m.perm x).1 + 1) % 4 = x.1 := by
      intro m x
      by_cases h : m.perm x = x
      · exact Or.inl h
      · exact Or.inr (m.adj_of_ne x h).2
    cases p with
    | nil =>
      have := DFunLike.congr_fun hp 0
      simp at this
    | cons m₁ rest =>
      cases rest with
      | nil =>
        have h0 := DFunLike.congr_fun hp 0
        simp only [RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul,
          Equiv.swap_apply_left] at h0
        rcases hstep_adj m₁ 0 with h | h | h <;> rw [h0] at h <;> simp at h
      | cons m₂ tail =>
        cases tail with
        | nil =>
          have h0 := DFunLike.congr_fun hp 0
          have h2 := DFunLike.congr_fun hp 2
          have h1 := DFunLike.congr_fun hp 1
          have h3 := DFunLike.congr_fun hp 3
          have h10 : (1 : Fin 4) ≠ 0 := by decide
          have h12' : (1 : Fin 4) ≠ 2 := by decide
          have h30' : (3 : Fin 4) ≠ 0 := by decide
          have h32 : (3 : Fin 4) ≠ 2 := by decide
          simp only [RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul,
            Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h10 h12', Equiv.swap_apply_of_ne_of_ne h30' h32]
            at h0 h2 h1 h3
          -- Case split on `m₁.perm 0 : Fin 4`!
          rcases hstep_adj m₁ 0 with ha0 | ha0 | ha0
          · -- `m₁.perm 0 = 0`, so `m₂.perm 0 = 2`, impossible!
            rw [ha0] at h0
            rcases hstep_adj m₂ 0 with hb | hb | hb <;> rw [h0] at hb <;> simp at hb
          · -- `m₁.perm 0 = 1`, so `m₁.perm 1 = 0` and `m₂.perm 1 = 2`, hence `m₂.perm 2 = 1`
            have hm10 : m₁.perm 0 = 1 := Fin.ext (by simpa using ha0.symm)
            have hm11 : m₁.perm 1 = 0 := by rw [← hm10, m₁.perm_perm]
            rw [hm10] at h0
            rw [hm11] at h1
            -- Now `m₂.perm 0 = 1` and `m₂.perm 1 = 2` contradicts `m₂` being an involution!
            have h12' : m₂.perm 1 = 0 := by rw [← h1, m₂.perm_perm]
            rw [h0] at h12'
            exact absurd h12' (by decide)
          · -- `m₁.perm 0 = 3`, so `m₁.perm 3 = 0`, `m₂.perm 3 = 2`, `m₂.perm 0 = 3`: contradiction.
            have hm10 : m₁.perm 0 = 3 := by
              have hval : ((m₁.perm 0).1 + 1) % 4 = 0 := ha0
              revert hval
              generalize m₁.perm 0 = y
              fin_cases y <;> simp
            have hm13 : m₁.perm 3 = 0 := by rw [← hm10, m₁.perm_perm]
            rw [hm10] at h0
            rw [hm13] at h3
            have h32' : m₂.perm 3 = 0 := by rw [← h3, m₂.perm_perm]
            rw [h0] at h32'
            exact absurd h32' (by decide)
        | cons _ _ =>
          simp only [List.length_cons] at hle2
          omega

/-- **Formalization note witness 2b (Theorem 8, line 549)**:
on the length-2 path `P₃` (`3` vertices), swapping the two endpoints `(0, 2)` takes `3 > 2` rounds
(even-length paths of length `L` require `L + 1` rounds, not `L`). -/
theorem p3_even_path_swap_counterexample :
    routingDist (pathGraph 3) (Equiv.swap 0 2) = 3 := by
  have hle : routingDist (pathGraph 3) (Equiv.swap 0 2) ≤ 3 :=
    routingDist_pathGraph_swap_endpoints (L := 2) (by omega)
  have hge : 3 ≤ routingDist (pathGraph 3) (Equiv.swap 0 2) := by
    have hrt3 : routingNumber (pathGraph 3) = 3 := routingNumber_pathGraph (by omega)
    -- `Equiv.swap 0 2` is the full reversal of `P₃`!
    obtain ⟨p, hlen, hp⟩ := exists_protocol_eq_routingDist_of_connected
      (pathGraph_connected (n := 3) (by omega)) (Equiv.swap 0 2)
    rw [← hlen]
    by_contra hlt
    have hle2 : p.length ≤ 2 := by omega
    have hstep_adj : ∀ (m : MatchingStep (pathGraph 3)) (x : Fin 3),
        m.perm x = x ∨ x.1 + 1 = (m.perm x).1 ∨ (m.perm x).1 + 1 = x.1 := by
      intro m x
      by_cases h : m.perm x = x
      · exact Or.inl h
      · have hadj := m.adj_of_ne x h
        rw [SimpleGraph.pathGraph_adj] at hadj
        exact Or.inr hadj
    cases p with
    | nil =>
      have := DFunLike.congr_fun hp 0; simp at this
    | cons m₁ rest =>
      cases rest with
      | nil =>
        have h0 := DFunLike.congr_fun hp 0
        simp only [RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul,
          Equiv.swap_apply_left] at h0
        rcases hstep_adj m₁ 0 with h | h | h <;> rw [h0] at h <;> simp at h
      | cons m₂ tail =>
        cases tail with
        | nil =>
          have h0 := DFunLike.congr_fun hp 0
          have h2 := DFunLike.congr_fun hp 2
          simp only [RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul,
            Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h2
          have hm10 : m₁.perm 0 = 1 := by
            rcases hstep_adj m₁ 0 with h | h | h
            · rw [h] at h0
              rcases hstep_adj m₂ 0 with hb | hb | hb <;> rw [h0] at hb <;> simp at hb
            · exact Fin.ext (by simpa using h.symm)
            · simp at h
          have hm12 : m₁.perm 2 = 1 := by
            rcases hstep_adj m₁ 2 with h | h | h
            · rw [h] at h2
              rcases hstep_adj m₂ 2 with hb | hb | hb <;> rw [h2] at hb <;> simp at hb
            · omega
            · exact Fin.ext (by omega)
          exact absurd (m₁.perm.injective (hm10.trans hm12.symm)) (by decide)
        | cons _ _ => simp only [List.length_cons] at hle2; omega
  omega

/-! ### Rigetti Aspen-M Cycle-Grid Graph (Fig. 1, lines 552–560) -/

/-- **Rigetti Aspen-M cycle-grid graph** (`cycleGridGraph r s`, Fig. 1 of arXiv:2402.02403):
an `r × s` grid of 8-cycles embedded on vertex set `Fin (2 * r) × Fin (4 * s)` (Aspen-M: `r = 2,
s = 5`, `4 × 20 = 80` qubits). Every horizontal grid edge is present; vertical edges between rows
`i` and `i + 1` are present at columns `j % 4 ∈ {0, 3}` when `Even i` (closing each 8-cycle) and
at columns `j % 4 ∈ {1, 2}` when `Odd i` (two inter-supernode edges between vertically adjacent
8-cycles). -/
def cycleGridGraph (r s : ℕ) : SimpleGraph (Fin (2 * r) × Fin (4 * s)) where
  Adj u v :=
    (u.1 = v.1 ∧ (pathGraph (4 * s)).Adj u.2 v.2) ∨
    (u.2 = v.2 ∧ (pathGraph (2 * r)).Adj u.1 v.1 ∧
      let imin := min u.1.1 v.1.1
      (imin % 2 = 0 ∧ (u.2.1 % 4 = 0 ∨ u.2.1 % 4 = 3)) ∨
      (imin % 2 = 1 ∧ (u.2.1 % 4 = 1 ∨ u.2.1 % 4 = 2)))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · refine Or.inr ⟨h1.symm, h2.symm, ?_⟩
      simpa [min_comm, h1] using h3⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨_, h2, _⟩
    · exact (pathGraph (4 * s)).loopless.irrefl _ h2
    · exact (pathGraph (2 * r)).loopless.irrefl _ h2⟩

private def mkP3Seg {V : Type*} {G : SimpleGraph V} (u₀ u₁ u₂ u₃ : V)
    (h01 : G.Adj u₀ u₁) (h12 : G.Adj u₁ u₂) (h23 : G.Adj u₂ u₃)
    (h02 : u₀ ≠ u₂) (h03 : u₀ ≠ u₃) (h13 : u₁ ≠ u₃) :
    Σ L : ℕ, {φ : pathGraph (L + 1) →g G // Function.Injective φ} :=
  ⟨3, ⟨{
    toFun := fun t ↦
      match t.1 with
      | 0 => u₀
      | 1 => u₁
      | 2 => u₂
      | _ => u₃
    map_rel' := by
      intro a b hab
      rw [SimpleGraph.pathGraph_adj] at hab
      fin_cases a <;> fin_cases b <;> simp at hab
      · exact h01
      · exact h01.symm
      · exact h12
      · exact h12.symm
      · exact h23
      · exact h23.symm }, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h h01.ne
    · exact absurd h h02
    · exact absurd h h03
    · exact absurd h h01.ne.symm
    · rfl
    · exact absurd h h12.ne
    · exact absurd h h13
    · exact absurd h h02.symm
    · exact absurd h h12.ne.symm
    · rfl
    · exact absurd h h23.ne
    · exact absurd h h03.symm
    · exact absurd h h13.symm
    · exact absurd h h23.ne.symm
    · rfl⟩⟩

private theorem mkP3Seg_zero {V : Type*} {G : SimpleGraph V} {u₀ u₁ u₂ u₃ : V}
    {h01 : G.Adj u₀ u₁} {h12 : G.Adj u₁ u₂} {h23 : G.Adj u₂ u₃}
    {h02 : u₀ ≠ u₂} {h03 : u₀ ≠ u₃} {h13 : u₁ ≠ u₃} :
    (mkP3Seg u₀ u₁ u₂ u₃ h01 h12 h23 h02 h03 h13).2.1
      ⟨0, Nat.zero_lt_succ _⟩ = u₀ := rfl

private theorem mkP3Seg_end {V : Type*} {G : SimpleGraph V} {u₀ u₁ u₂ u₃ : V}
    {h01 : G.Adj u₀ u₁} {h12 : G.Adj u₁ u₂} {h23 : G.Adj u₂ u₃}
    {h02 : u₀ ≠ u₂} {h03 : u₀ ≠ u₃} {h13 : u₁ ≠ u₃} :
    (mkP3Seg u₀ u₁ u₂ u₃ h01 h12 h23 h02 h03 h13).2.1
      ⟨(mkP3Seg u₀ u₁ u₂ u₃ h01 h12 h23 h02 h03 h13).1, Nat.lt_succ_self _⟩ = u₃ := rfl

private theorem mkP3Seg_mem_range {V : Type*} {G : SimpleGraph V} {u₀ u₁ u₂ u₃ : V}
    {h01 : G.Adj u₀ u₁} {h12 : G.Adj u₁ u₂} {h23 : G.Adj u₂ u₃}
    {h02 : u₀ ≠ u₂} {h03 : u₀ ≠ u₃} {h13 : u₁ ≠ u₃} {v : V}
    (hv : v ∈ Set.range (mkP3Seg u₀ u₁ u₂ u₃ h01 h12 h23 h02 h03 h13).2.1) :
    v = u₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ := by
  rcases hv with ⟨t, rfl⟩
  fin_cases t
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- **Rigetti Aspen-M Cycle-Grid Reduction** (Theorem 8 applied with `c = 2, c' = 3`, line 560 of
arXiv:2402.02403): for all `r, s ≥ 1`,
`rt(cycleGridGraph r s) ≤ 7 * rt(P_{2r} □ P_{4s}) ≤ 7 * (2 * min (2r) (4s) + max (2r) (4s))`. -/
theorem routingNumber_cycleGrid_le {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    routingNumber (cycleGridGraph r s) ≤ 7 * routingNumber (pathGraph (2 * r) □ pathGraph (4 * s)) ∧
    routingNumber (cycleGridGraph r s) ≤ 7 * (2 * min (2 * r) (4 * s) + max (2 * r) (4 * s)) := by
  -- Family 0 (`E₁`, dotted): even rows `i = 2*a` (`a < r`), cols `4*b + 1` and `4*b + 2` (`b < s`).
  -- Left path for `(2a, 4b+1) ↔ (2a+1, 4b+1)`: via `(2a, 4b) - (2a+1, 4b)`
  -- Right path for `(2a, 4b+2) ↔ (2a+1, 4b+2)`: via `(2a, 4b+3) - (2a+1, 4b+3)`
  let pE1_L (a : Fin r) (b : Fin s) :
      Σ L : ℕ, {φ : pathGraph (L + 1) →g cycleGridGraph r s // Function.Injective φ} :=
    mkP3Seg
      (⟨2 * a.1, by omega⟩, ⟨4 * b.1 + 1, by omega⟩)
      (⟨2 * a.1, by omega⟩, ⟨4 * b.1, by omega⟩)
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1, by omega⟩)
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1 + 1, by omega⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (Or.inr ⟨rfl, by simp [SimpleGraph.pathGraph_adj],
        Or.inl ⟨by dsimp; omega, Or.inl (by dsimp; omega)⟩⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
  let pE1_R (a : Fin r) (b : Fin s) :
      Σ L : ℕ, {φ : pathGraph (L + 1) →g cycleGridGraph r s // Function.Injective φ} :=
    mkP3Seg
      (⟨2 * a.1, by omega⟩, ⟨4 * b.1 + 2, by omega⟩)
      (⟨2 * a.1, by omega⟩, ⟨4 * b.1 + 3, by omega⟩)
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1 + 3, by omega⟩)
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1 + 2, by omega⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (Or.inr ⟨rfl, by simp [SimpleGraph.pathGraph_adj],
        Or.inl ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
  -- Family 1 (`E₂`, dashed): odd rows `i = 2*a + 1` (`a < r - 1`), cols `4*b`, `4*b + 3` (`b < s`).
  let pE2_L (a : Fin (r - 1)) (b : Fin s) :
      Σ L : ℕ, {φ : pathGraph (L + 1) →g cycleGridGraph r s // Function.Injective φ} :=
    mkP3Seg
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1, by omega⟩)
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1 + 1, by omega⟩)
      (⟨2 * a.1 + 2, by omega⟩, ⟨4 * b.1 + 1, by omega⟩)
      (⟨2 * a.1 + 2, by omega⟩, ⟨4 * b.1, by omega⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (Or.inr ⟨rfl, by simp [SimpleGraph.pathGraph_adj],
        Or.inr ⟨by dsimp; omega, Or.inl (by dsimp; omega)⟩⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
  let pE2_R (a : Fin (r - 1)) (b : Fin s) :
      Σ L : ℕ, {φ : pathGraph (L + 1) →g cycleGridGraph r s // Function.Injective φ} :=
    mkP3Seg
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1 + 3, by omega⟩)
      (⟨2 * a.1 + 1, by omega⟩, ⟨4 * b.1 + 2, by omega⟩)
      (⟨2 * a.1 + 2, by omega⟩, ⟨4 * b.1 + 2, by omega⟩)
      (⟨2 * a.1 + 2, by omega⟩, ⟨4 * b.1 + 3, by omega⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (Or.inr ⟨rfl, by simp [SimpleGraph.pathGraph_adj],
        Or.inr ⟨by dsimp; omega, Or.inr (by dsimp; omega)⟩⟩)
      (Or.inl ⟨rfl, by simp [SimpleGraph.pathGraph_adj]⟩)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
      (by intro h; have := congrArg (fun x ↦ x.1.1) h; simp at this)
  -- Index each family over a `Nodup` list of `(a, b, side : Bool)` triples!
  let idx1 : List (Fin r × Fin s × Bool) :=
    (List.finRange r).flatMap fun a ↦
      (List.finRange s).flatMap fun b ↦ [(a, b, false), (a, b, true)]
  let idx2 : List (Fin (r - 1) × Fin s × Bool) :=
    (List.finRange (r - 1)).flatMap fun a ↦
      (List.finRange s).flatMap fun b ↦ [(a, b, false), (a, b, true)]
  let seg1 : (Fin r × Fin s × Bool) →
      Σ L : ℕ, {φ : pathGraph (L + 1) →g cycleGridGraph r s // Function.Injective φ}
    | (a, b, false) => pE1_L a b
    | (a, b, true) => pE1_R a b
  let seg2 : (Fin (r - 1) × Fin s × Bool) →
      Σ L : ℕ, {φ : pathGraph (L + 1) →g cycleGridGraph r s // Function.Injective φ}
    | (a, b, false) => pE2_L a b
    | (a, b, true) => pE2_R a b
  let paths : Fin 2 →
      List (Σ L : ℕ, {φ : pathGraph (L + 1) →g cycleGridGraph r s // Function.Injective φ})
    | ⟨0, _⟩ => idx1.map seg1
    | ⟨1, _⟩ => idx2.map seg2
  -- Vertex block ownership makes pairwise disjointness a fast arithmetic check!
  have hseg1_box : ∀ (p : Fin r × Fin s × Bool) (v : Fin (2 * r) × Fin (4 * s)),
      v ∈ Set.range (seg1 p).2.1 →
      v.1.1 / 2 = p.1.1 ∧ v.2.1 / 4 = p.2.1.1 ∧ decide (2 ≤ v.2.1 % 4) = p.2.2 := by
    rintro ⟨a, b, side⟩ v hv
    cases side
    · rcases mkP3Seg_mem_range hv with rfl | rfl | rfl | rfl <;>
        refine ⟨by dsimp; omega, by dsimp; omega, by simp⟩
    · rcases mkP3Seg_mem_range hv with rfl | rfl | rfl | rfl <;>
        refine ⟨by dsimp; omega, by dsimp; omega, by simp⟩
  have hseg2_box : ∀ (p : Fin (r - 1) × Fin s × Bool) (v : Fin (2 * r) × Fin (4 * s)),
      v ∈ Set.range (seg2 p).2.1 →
      (v.1.1 - 1) / 2 = p.1.1 ∧ v.2.1 / 4 = p.2.1.1 ∧ decide (2 ≤ v.2.1 % 4) = p.2.2 := by
    rintro ⟨a, b, side⟩ v hv
    cases side
    · rcases mkP3Seg_mem_range hv with rfl | rfl | rfl | rfl <;>
        refine ⟨by dsimp; omega, by dsimp; omega, by simp⟩
    · rcases mkP3Seg_mem_range hv with rfl | rfl | rfl | rfl <;>
        refine ⟨by dsimp; omega, by dsimp; omega, by simp⟩
  have hidx1_nd : idx1.Nodup := by
    unfold idx1
    rw [List.nodup_flatMap]
    refine ⟨fun a _ ↦ ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun b _ ↦ by simp, ?_⟩
      exact (List.nodup_finRange s).imp fun {b₁ b₂} hne x hx₁ hx₂ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          exact hne (congrArg (fun t ↦ t.2.1) h)
    · exact (List.nodup_finRange r).imp fun {a₁ a₂} hne x hx₁ hx₂ ↦ by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with ⟨_, _, rfl | rfl⟩ <;> rcases hx₂ with ⟨_, _, h | h⟩ <;>
          exact hne (congrArg Prod.fst h)
  have hidx2_nd : idx2.Nodup := by
    unfold idx2
    rw [List.nodup_flatMap]
    refine ⟨fun a _ ↦ ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun b _ ↦ by simp, ?_⟩
      exact (List.nodup_finRange s).imp fun {b₁ b₂} hne x hx₁ hx₂ ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          exact hne (congrArg (fun t ↦ t.2.1) h)
    · exact (List.nodup_finRange (r - 1)).imp fun {a₁ a₂} hne x hx₁ hx₂ ↦ by
        simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with ⟨_, _, rfl | rfl⟩ <;> rcases hx₂ with ⟨_, _, h | h⟩ <;>
          exact hne (congrArg Prod.fst h)
  have hgrid_conn : (pathGraph (2 * r) □ pathGraph (4 * s)).Connected :=
    (pathGraph_connected (by omega)).boxProd (pathGraph_connected (by omega))
  have hmain :
      routingNumber (cycleGridGraph r s) ≤
        (1 + 2 * 3) * routingNumber (pathGraph (2 * r) □ pathGraph (4 * s)) := by
    refine routingNumber_reduction_of_disjoint_paths hgrid_conn paths ?_ ?_ ?_
    · intro i seg hseg
      fin_cases i
      · rcases List.mem_map.mp hseg with ⟨⟨a, b, side⟩, _, rfl⟩
        cases side <;> exact show 1 ≤ 3 ∧ ((Odd 3 ∧ 3 ≤ 3) ∨ 3 + 1 ≤ 3) from
          ⟨by omega, Or.inl ⟨⟨1, rfl⟩, le_refl 3⟩⟩
      · rcases List.mem_map.mp hseg with ⟨⟨a, b, side⟩, _, rfl⟩
        cases side <;> exact show 1 ≤ 3 ∧ ((Odd 3 ∧ 3 ≤ 3) ∨ 3 + 1 ≤ 3) from
          ⟨by omega, Or.inl ⟨⟨1, rfl⟩, le_refl 3⟩⟩
    · intro i
      fin_cases i
      · rw [List.pairwise_map]
        refine hidx1_nd.imp fun {p₁ p₂} hne ↦ ?_
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨ha1, hb1, hs1⟩ := hseg1_box p₁ v hv₁
        obtain ⟨ha2, hb2, hs2⟩ := hseg1_box p₂ v hv₂
        apply hne
        rcases p₁ with ⟨a₁, b₁, s₁⟩; rcases p₂ with ⟨a₂, b₂, s₂⟩
        have ha : a₁ = a₂ := Fin.ext (ha1.symm.trans ha2)
        have hb : b₁ = b₂ := Fin.ext (hb1.symm.trans hb2)
        have hs' : s₁ = s₂ := hs1.symm.trans hs2
        subst ha; subst hb; subst hs'; rfl
      · rw [List.pairwise_map]
        refine hidx2_nd.imp fun {p₁ p₂} hne ↦ ?_
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨ha1, hb1, hs1⟩ := hseg2_box p₁ v hv₁
        obtain ⟨ha2, hb2, hs2⟩ := hseg2_box p₂ v hv₂
        apply hne
        rcases p₁ with ⟨a₁, b₁, s₁⟩; rcases p₂ with ⟨a₂, b₂, s₂⟩
        have ha : a₁ = a₂ := Fin.ext (ha1.symm.trans ha2)
        have hb : b₁ = b₂ := Fin.ext (hb1.symm.trans hb2)
        have hs' : s₁ = s₂ := hs1.symm.trans hs2
        subst ha; subst hb; subst hs'; rfl
    · intro u v hadj hna
      -- `hadj` in grid is either horizontal (impossible since `cycleGridGraph` has all horizontal
      -- edges) or vertical `u.2 = v.2` and `|u.1 - v.1| = 1`!
      rcases hadj with ⟨hrow, hcol_eq⟩ | ⟨hrow_eq, hcol⟩
      · -- Vertical grid edge: `u.2 = v.2` and `pathGraph (2*r)` adj `u.1 v.1`
        rw [SimpleGraph.pathGraph_adj] at hrow
        set imin := min u.1.1 v.1.1
        set j := u.2.1
        have hidx1_all : ∀ a b side, (a, b, side) ∈ idx1 := fun a b side ↦ by
          simp only [idx1, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          refine ⟨a, b, ?_⟩; cases side <;> simp
        have hidx2_all : ∀ a b side, (a, b, side) ∈ idx2 := fun a b side ↦ by
          simp only [idx2, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
            List.not_mem_nil, or_false]
          refine ⟨a, b, ?_⟩; cases side <;> simp
        by_cases hev : imin % 2 = 0
        · -- Must have `j % 4 = 1 ∨ j % 4 = 2`, else `cycleGridGraph` already has the edge!
          have hj12 : j % 4 = 1 ∨ j % 4 = 2 := by
            by_contra h03
            have hmod : j % 4 = 0 ∨ j % 4 = 3 := by omega
            exact hna (Or.inr ⟨hcol_eq, by rw [SimpleGraph.pathGraph_adj]; exact hrow,
              Or.inl ⟨hev, hmod⟩⟩)
          let a : Fin r := ⟨imin / 2, by omega⟩
          let b : Fin s := ⟨j / 4, by omega⟩
          rcases hj12 with hj1 | hj2
          · refine ⟨⟨0, by omega⟩, seg1 (a, b, false),
              List.mem_map.mpr ⟨(a, b, false), hidx1_all a b false, rfl⟩, ?_⟩
            rcases hrow with hlt | hgt
            · left; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
            · right; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
          · refine ⟨⟨0, by omega⟩, seg1 (a, b, true),
              List.mem_map.mpr ⟨(a, b, true), hidx1_all a b true, rfl⟩, ?_⟩
            rcases hrow with hlt | hgt
            · left; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
            · right; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
        · have hodd : imin % 2 = 1 := by omega
          have hj03 : j % 4 = 0 ∨ j % 4 = 3 := by
            by_contra h12
            have hmod : j % 4 = 1 ∨ j % 4 = 2 := by omega
            exact hna (Or.inr ⟨hcol_eq, by rw [SimpleGraph.pathGraph_adj]; exact hrow,
              Or.inr ⟨hodd, hmod⟩⟩)
          let a : Fin (r - 1) := ⟨(imin - 1) / 2, by omega⟩
          let b : Fin s := ⟨j / 4, by omega⟩
          rcases hj03 with hj0 | hj3
          · refine ⟨⟨1, by omega⟩, seg2 (a, b, false),
              List.mem_map.mpr ⟨(a, b, false), hidx2_all a b false, rfl⟩, ?_⟩
            rcases hrow with hlt | hgt
            · left; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
            · right; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
          · refine ⟨⟨1, by omega⟩, seg2 (a, b, true),
              List.mem_map.mpr ⟨(a, b, true), hidx2_all a b true, rfl⟩, ?_⟩
            rcases hrow with hlt | hgt
            · left; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
            · right; refine ⟨mkP3Seg_zero.trans (by ext <;> dsimp [a, b, imin, j] <;> omega),
                mkP3Seg_end.trans (by ext <;> dsimp [a, b, imin, j] <;> omega)⟩
      · exact absurd (Or.inl ⟨hcol, hrow_eq⟩) hna
  refine ⟨by simpa using hmain, ?_⟩
  exact (by simpa using hmain : routingNumber (cycleGridGraph r s) ≤ _).trans
    (Nat.mul_le_mul_left 7 (routingNumber_gridGraph_le (2 * r) (4 * s)))

end Papers.arxiv_2402_02403
