module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Böhm, Zachary Friggstad, Tobias
   Mömke, Joachim Spoerhase, "Approximating Traveling Salesman Problems Using a Bridge Lemma",
   arXiv:2405.12876, https://arxiv.org/abs/2405.12876. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12876.MatchingShrink

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Edmonds's (1965) Perfect Matching Polytope Theorem

Proves Edmonds's (1965) Perfect Matching Polytope Theorem unconditionally under standard Lean axioms
by strong induction on `|V|`, using LP duality (`Matrix.exists_dual_eq_of_bddAbove`), tight odd-cut
shrinking and gluing (`shrink_isFractionalPM`, `glue_pm_convex_comb`), and Tutte's theorem
(`SimpleGraph.tutte`) on the tight subgraph when all odd-set dual variables vanish.

## Main results

- `exists_pm_convex_comb_of_isFractionalPM`: every fractional perfect matching is a convex
  combination of integral perfect matchings.
- `exists_pm_cost_le`: cost corollary dominating any fractional perfect matching by an integral one.
-/

public section

namespace Papers.arxiv_2405_12876

open scoped BigOperators Matrix

section PerfectMatchingPolytope

/-- Case 2 of Edmonds's matching polytope proof: if `y : V → ℝ` satisfies `y u + y v ≤ c e` for all
edges `e = s(u, v)` with equality whenever `x e > 0`, and `IsFractionalPM ends x`, then via
Tutte's theorem (`SimpleGraph.tutte`) the tight subgraph contains a perfect matching `M` with
`∑ e ∈ M, c e = ∑ v, y v`. -/
private theorem exists_pm_of_tight_potentials {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    {x : E → ℝ} (hx : IsFractionalPM ends x) {c : E → ℝ} {y : V → ℝ}
    (htight : ∀ e u v, ends e = s(u, v) → 0 < x e → y u + y v = c e) :
    ∃ M : Finset E, IsMultigraphPM ends M ∧ ∑ e ∈ M, c e = ∑ v : V, y v := by
  classical
  -- Tight simple graph `H` on `V`.
  let H : SimpleGraph V := {
    Adj := fun u v ↦ u ≠ v ∧ ∃ e : E, ends e = s(u, v) ∧ y u + y v = c e
    symm := ⟨fun _ _ ⟨hne, e, he, hc⟩ ↦ ⟨hne.symm, e, he.trans Sym2.eq_swap, by linarith⟩⟩
    loopless := ⟨fun v h ↦ h.1 rfl⟩
  }
  have hno_viol : ∀ S : Set V, ¬ H.IsTutteViolator S := by
    intro S hviol
    let G' := ((⊤ : H.Subgraph).deleteVerts S).coe
    let Sfin : Finset V := Finset.univ.filter fun v ↦ v ∈ S
    have hScard : S.ncard = Sfin.card := by
      have hEq : (Sfin : Set V) = S := by ext v; simp [Sfin]
      rw [← hEq, Set.ncard_coe_finset]
    -- Map each odd component `K` of `G'` to its vertex `Finset` `U_K ⊆ V \ S`.
    let Uof : G'.ConnectedComponent → Finset V :=
      fun K ↦ Finset.univ.filter fun v ↦
        ∃ hv : v ∈ ((⊤ : H.Subgraph).deleteVerts S).verts, G'.connectedComponentMk ⟨v, hv⟩ = K
    have hU_odd : ∀ K ∈ G'.oddComponents, Odd (Uof K).card := by
      intro K hK
      have hK_odd : Odd K.supp.ncard := hK
      have hcard_eq : (Uof K).card = K.supp.ncard := by
        have hbij : ((Uof K : Set V)).ncard = K.supp.ncard := by
          refine Set.ncard_congr (fun v hv ↦ ⟨v, (Finset.mem_filter.1 hv).2.choose⟩)
            (fun v hv ↦ (Finset.mem_filter.1 hv).2.choose_spec)
            (fun v₁ v₂ _ _ h ↦ congrArg Subtype.val h) ?_
          rintro ⟨v, hv⟩ hmem
          refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, hmem⟩, rfl⟩
        rw [← Set.ncard_coe_finset, hbij]
      rw [hcard_eq]
      exact hK_odd
    -- Every edge crossing `Uof K` with `x e > 0` has one endpoint in `Uof K` and the other in `S`!
    have hcut_to_S : ∀ K ∈ G'.oddComponents,
        1 ≤ ∑ e ∈ Finset.univ.filter (fun e ↦
            ∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s)), x e := by
      intro K hK
      refine (hx.odd_cut (Uof K) (hU_odd K hK)).trans ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      split_ifs with hcr hmem hmem
      · exact le_rfl
      · suffices hx0 : x e = 0 by linarith
        by_contra hne
        have hpos : 0 < x e := lt_of_le_of_ne (hx.nonneg e) (Ne.symm hne)
        apply hmem
        have hnd := hloop e
        obtain ⟨a, b, hab_eq⟩ := sym2_exists_eq (ends e)
        rw [hab_eq] at hcr hnd
        have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
        have hHad : H.Adj a b := ⟨hab, e, hab_eq, htight e a b hab_eq hpos⟩
        rw [sym2CrossesBool_eq_true_iff] at hcr
        rcases hcr with ⟨haU, hbU⟩ | ⟨haU, hbU⟩
        · refine ⟨a, haU, b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hab_eq⟩
          by_contra hbnotS
          obtain ⟨hanotS, haK⟩ := (Finset.mem_filter.1 haU).2
          have hbV : b ∈ ((⊤ : H.Subgraph).deleteVerts S).verts := ⟨trivial, hbnotS⟩
          have hG'adj : G'.Adj ⟨a, hanotS⟩ ⟨b, hbV⟩ := by
            simpa [G', SimpleGraph.Subgraph.deleteVerts] using ⟨hanotS.2, hbnotS, hHad⟩
          have hbK : G'.connectedComponentMk ⟨b, hbV⟩ = K :=
            (SimpleGraph.ConnectedComponent.sound hG'adj.symm.reachable).trans haK
          exact hbU (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbV, hbK⟩)
        · refine ⟨b, hbU, a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            hab_eq.trans Sym2.eq_swap⟩
          by_contra hanotS
          obtain ⟨hbnotS, hbK⟩ := (Finset.mem_filter.1 hbU).2
          have haV : a ∈ ((⊤ : H.Subgraph).deleteVerts S).verts := ⟨trivial, hanotS⟩
          have hG'adj : G'.Adj ⟨b, hbnotS⟩ ⟨a, haV⟩ := by
            simpa [G', SimpleGraph.Subgraph.deleteVerts] using ⟨hbnotS.2, hanotS, hHad.symm⟩
          have haK : G'.connectedComponentMk ⟨a, haV⟩ = K :=
            (SimpleGraph.ConnectedComponent.sound hG'adj.symm.reachable).trans hbK
          exact haU (Finset.mem_filter.2 ⟨Finset.mem_univ _, haV, haK⟩)
      · exact hx.nonneg e
      · exact le_rfl
    -- Sum over all odd components `K ∈ oddFin`!
    let oddFin : Finset G'.ConnectedComponent := Finset.univ.filter fun K ↦ K ∈ G'.oddComponents
    have hodd_card : G'.oddComponents.ncard = oddFin.card := by
      have hEq : (oddFin : Set G'.ConnectedComponent) = G'.oddComponents := by ext K; simp [oddFin]
      rw [← hEq, Set.ncard_coe_finset]
    have hsum_le : (oddFin.card : ℝ) ≤ (Sfin.card : ℝ) := by
      calc
        (oddFin.card : ℝ) = ∑ _K ∈ oddFin, (1 : ℝ) := by simp
        _ ≤ ∑ K ∈ oddFin, ∑ e ∈ Finset.univ.filter (fun e ↦
              ∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s)), x e :=
            Finset.sum_le_sum fun K hK ↦ hcut_to_S K (Finset.mem_filter.1 hK).2
        _ ≤ ∑ s ∈ Sfin, ∑ e ∈ Finset.univ.filter (fun e ↦ s ∈ ends e), x e := by
            rw [Finset.sum_congr rfl (fun K _ ↦ Finset.sum_filter _ _),
              Finset.sum_congr rfl (fun s _ ↦ Finset.sum_filter _ _),
              Finset.sum_comm, Finset.sum_comm (s := Sfin)]
            refine Finset.sum_le_sum fun e _ ↦ ?_
            -- Each edge `e` contributes `x e` to at most one `K ∈ oddFin` per endpoint `s ∈ Sfin`!
            by_cases hex : ∃ K ∈ oddFin, ∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s)
            · obtain ⟨K₀, hK₀, u₀, hu₀, s₀, hs₀, heq⟩ := hex
              have huniq : ∀ K ∈ oddFin, (∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s)) → K = K₀ := by
                rintro K _ ⟨u, hu, s, hs, heq'⟩
                have hsS : s ∈ S := (Finset.mem_filter.1 hs).2
                have hs₀S : s₀ ∈ S := (Finset.mem_filter.1 hs₀).2
                have huNotS : u ∉ S := ((Finset.mem_filter.1 hu).2.choose).2
                have hu₀NotS : u₀ ∉ S := ((Finset.mem_filter.1 hu₀).2.choose).2
                have hpair := Sym2.eq_iff.1 (heq'.symm.trans heq)
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact (Finset.mem_filter.1 hu).2.choose_spec.symm.trans
                    (Finset.mem_filter.1 hu₀).2.choose_spec
                · exact (huNotS hs₀S).elim
              have hL : (∑ K ∈ oddFin, if ∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s)
                  then x e else 0) = x e := by
                rw [Finset.sum_eq_single K₀]
                · simp only [show ∃ u ∈ Uof K₀, ∃ s ∈ Sfin, ends e = s(u, s) from
                    ⟨u₀, hu₀, s₀, hs₀, heq⟩, ↓reduceIte]
                · intro K hK hne
                  have hnot : ¬ ∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s) :=
                    fun h ↦ hne (huniq K hK h)
                  simp [hnot]
                · intro hnot; exact (hnot hK₀).elim
              rw [hL]
              have hs₀_in : s₀ ∈ ends e := by rw [heq]; simp
              have hle := Finset.single_le_sum (f := fun s ↦ if s ∈ ends e then x e else 0)
                (fun s _ ↦ by split_ifs <;> [exact hx.nonneg e; exact le_rfl]) hs₀
              simpa [hs₀_in] using hle
            · have hL : (∑ K ∈ oddFin, if ∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s)
                  then x e else 0) = 0 :=
                Finset.sum_eq_zero fun K hK ↦ by
                  have hnot : ¬ ∃ u ∈ Uof K, ∃ s ∈ Sfin, ends e = s(u, s) :=
                    fun h ↦ hex ⟨K, hK, h⟩
                  simp [hnot]
              rw [hL]
              exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> [exact hx.nonneg e; exact le_rfl]
        _ = (Sfin.card : ℝ) := by simp [hx.deg_one]
    have hnat : G'.oddComponents.ncard ≤ S.ncard := by
      rw [hodd_card, hScard]
      exact_mod_cast hsum_le
    exact not_lt.2 hnat hviol
  -- By Tutte's theorem, `H` has a perfect matching `M_H`!
  obtain ⟨M_H, hM_H⟩ := SimpleGraph.tutte.2 hno_viol
  have hM_uniq : ∀ v : V, ∃! w : V, M_H.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM_H)
  -- For each edge `s ∈ M_H.edgeSet`, pick a tight multigraph edge `e ∈ E` with `ends e = s`!
  have hex_tight : ∀ s : Sym2 V, s ∈ M_H.edgeSet → ∃ e : E, ends e = s ∧
      ∀ u v, s = s(u, v) → y u + y v = c e := by
    intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : H.Adj u v := M_H.adj_sub hs
      obtain ⟨_, e, he, hc⟩ := hadj
      refine ⟨e, he, fun u' v' hpair ↦ ?_⟩
      rcases Sym2.eq_iff.1 hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hc
      · linarith
  let edgeFin : Finset (Sym2 V) := Finset.univ.filter fun s ↦ s ∈ M_H.edgeSet
  let pickE : { s : Sym2 V // s ∈ edgeFin } → E :=
    fun s ↦ (hex_tight s.1 (Finset.mem_filter.1 s.2).2).choose
  have hpick_ends : ∀ s, ends (pickE s) = s.1 :=
    fun s ↦ (hex_tight s.1 (Finset.mem_filter.1 s.2).2).choose_spec.1
  have hpick_cost : ∀ s u v, s.1 = s(u, v) → y u + y v = c (pickE s) :=
    fun s ↦ (hex_tight s.1 (Finset.mem_filter.1 s.2).2).choose_spec.2
  have hpick_inj : Function.Injective pickE := by
    intro s₁ s₂ hEq
    exact Subtype.ext ((hpick_ends s₁).symm.trans ((congrArg ends hEq).trans (hpick_ends s₂)))
  let M : Finset E := Finset.univ.image pickE
  have hM_pm : IsMultigraphPM ends M := by
    intro v
    obtain ⟨w, hvw, huniq⟩ := hM_uniq v
    have hsv : s(v, w) ∈ edgeFin := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩
    have hfilt : M.filter (fun e ↦ v ∈ ends e) = {pickE ⟨s(v, w), hsv⟩} := by
      ext e
      simp only [M, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨s, rfl⟩, hv⟩
        rw [hpick_ends] at hv
        obtain ⟨u, hsu⟩ := Sym2.mem_iff_exists.1 hv
        have hsM : s.1 ∈ M_H.edgeSet := (Finset.mem_filter.1 s.2).2
        rw [hsu] at hsM
        have huw : u = w := huniq u hsM
        congr 1
        exact Subtype.ext (hsu.trans (by rw [huw]))
      · rintro rfl
        exact ⟨⟨⟨s(v, w), hsv⟩, rfl⟩, by rw [hpick_ends]; simp⟩
    rw [hfilt, Finset.card_singleton]
  refine ⟨M, hM_pm, ?_⟩
  -- Prove `∑ e ∈ M, c e = ∑ v, y v` by pairing each `e = pickE s` with its two endpoints!
  have hdouble : 2 * ∑ e ∈ M, c e = 2 * ∑ v : V, y v := by
    have hLHS : ∑ e ∈ M, c e = ∑ s : { s : Sym2 V // s ∈ edgeFin }, c (pickE s) := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hpick_inj h)]
    have hRHS : ∑ v : V, y v = ∑ s : { s : Sym2 V // s ∈ edgeFin }, c (pickE s) := by
      have hpart : ∑ v : V, y v =
          ∑ s : { s : Sym2 V // s ∈ edgeFin }, ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ s.1), y v := by
        have h1 : (∑ s : { s : Sym2 V // s ∈ edgeFin },
              ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ s.1), y v) =
            ∑ v : V, ∑ s : { s : Sym2 V // s ∈ edgeFin }, if v ∈ s.1 then y v else 0 := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
        rw [h1]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        obtain ⟨w, hvw, huniq⟩ := hM_uniq v
        have hsv : s(v, w) ∈ edgeFin := Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩
        symm
        rw [Finset.sum_eq_single ⟨s(v, w), hsv⟩]
        · simp
        · intro s _ hne
          have hvnot : v ∉ s.1 := by
            intro hv
            obtain ⟨u, hsu⟩ := Sym2.mem_iff_exists.1 hv
            have hsM : s.1 ∈ M_H.edgeSet := (Finset.mem_filter.1 s.2).2
            rw [hsu] at hsM
            have huw : u = w := huniq u hsM
            exact hne (Subtype.ext (hsu.trans (by rw [huw])))
          simp [hvnot]
        · intro h; exact (h (Finset.mem_univ _)).elim
      exact hpart.trans (Finset.sum_congr rfl fun s _ ↦ by
        obtain ⟨u, v, huv⟩ : ∃ u v, s.1 = s(u, v) := sym2_exists_eq s.1
        have hne : u ≠ v := by
          have hsM : s.1 ∈ M_H.edgeSet := (Finset.mem_filter.1 s.2).2
          rw [huv] at hsM
          exact (M_H.adj_sub hsM).1
        have hfilt : (Finset.univ : Finset V).filter (fun x ↦ x ∈ s.1) = {u, v} := by
          ext x; simp [huv]
        rw [hfilt, Finset.sum_pair hne]
        exact hpick_cost s u v huv)
    linarith
  linarith

/-- Strong-induction engine for Edmonds's (1965) Perfect Matching Polytope Theorem on `Fin n`. -/
private theorem edmonds_pm_fin :
    ∀ (n : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
      (ends : E → Sym2 (Fin n)), (∀ e, ¬ (ends e).IsDiag) →
      ∀ x : E → ℝ, IsFractionalPM ends x →
      ∃ (q : ℕ) (M : Fin q → Finset E) (lam : Fin q → ℝ),
        (∀ i, IsMultigraphPM ends (M i)) ∧
        (∀ i, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i = 1) ∧
        (∀ e : E, ∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ M i), lam i = x e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ ends hloop x₀ hx₀
    classical
    -- Step A: First prove that for ANY `c : E → ℝ` and `IsFractionalPM ends x₀`, there exists a
    -- perfect matching `M` with `∑ e ∈ M, c e ≤ ∑ e, c e * x₀ e`!
    have hex_min_pm : ∀ (c : E → ℝ),
        ∃ M : Finset E, IsMultigraphPM ends M ∧ ∑ e ∈ M, c e ≤ ∑ e : E, c e * x₀ e := by
      intro c
      -- Odd sets `𝒪₃ := {U : Finset (Fin n) | Odd U.card ∧ 3 ≤ U.card ∧ U.card + 3 ≤ n}`!
      let 𝒪₃ : Finset (Finset (Fin n)) :=
        Finset.univ.filter fun U ↦ Odd U.card ∧ 3 ≤ U.card ∧ U.card + 3 ≤ n
      let ι := E ⊕ Fin n ⊕ Fin n ⊕ { U : Finset (Fin n) // U ∈ 𝒪₃ }
      let A : Matrix ι E ℝ := fun row e ↦
        match row with
        | Sum.inl e' => if e = e' then -1 else 0
        | Sum.inr (Sum.inl v) => if v ∈ ends e then 1 else 0
        | Sum.inr (Sum.inr (Sum.inl v)) => if v ∈ ends e then -1 else 0
        | Sum.inr (Sum.inr (Sum.inr U)) => if sym2InsideBool U.1 (ends e) = true then 1 else 0
      let b : ι → ℝ := fun row ↦
        match row with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl _) => 1
        | Sum.inr (Sum.inr (Sum.inl _)) => -1
        | Sum.inr (Sum.inr (Sum.inr U)) => ((U.1.card : ℝ) - 1) / 2
      have hAx_iff : ∀ x : E → ℝ, A *ᵥ x ≤ b ↔
          (∀ e, 0 ≤ x e) ∧
          (∀ v : Fin n, ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e = 1) ∧
          (∀ U : { U : Finset (Fin n) // U ∈ 𝒪₃ },
            ∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U.1 (ends e) = true), x e ≤
              ((U.1.card : ℝ) - 1) / 2) := by
        intro x
        constructor
        · intro hAx
          refine ⟨fun e ↦ ?_, fun v ↦ ?_, fun U ↦ ?_⟩
          · have h1 := hAx (Sum.inl e)
            simp only [Matrix.mulVec, dotProduct, A, b] at h1
            rw [Finset.sum_eq_single e] at h1
            · simp at h1; linarith
            · intro e' _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have h1 := hAx (Sum.inr (Sum.inl v))
            have h2 := hAx (Sum.inr (Sum.inr (Sum.inl v)))
            simp only [Matrix.mulVec, dotProduct, A, b] at h1 h2
            have hs1 : (∑ e : E, (if v ∈ ends e then (1 : ℝ) else 0) * x e) =
                ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
            have hs2 : (∑ e : E, (if v ∈ ends e then (-1 : ℝ) else 0) * x e) =
                -(∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e) := by
              rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
            rw [hs1] at h1; rw [hs2] at h2
            linarith
          · have h1 := hAx (Sum.inr (Sum.inr (Sum.inr U)))
            simp only [Matrix.mulVec, dotProduct, A, b] at h1
            have hs : (∑ e : E, (if sym2InsideBool U.1 (ends e) = true then (1 : ℝ) else 0) * x e) =
                ∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U.1 (ends e) = true), x e := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
            rwa [hs] at h1
        · rintro ⟨hnn, hdeg, hins⟩ row
          rcases row with e | v | v | U
          · simp only [Matrix.mulVec, dotProduct, A, b]
            rw [Finset.sum_eq_single e]
            · simp; linarith [hnn e]
            · intro e' _ hne; simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [Matrix.mulVec, dotProduct, A, b]
            have hs : (∑ e : E, (if v ∈ ends e then (1 : ℝ) else 0) * x e) =
                ∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
            rw [hs, hdeg v]
          · simp only [Matrix.mulVec, dotProduct, A, b]
            have hs : (∑ e : E, (if v ∈ ends e then (-1 : ℝ) else 0) * x e) =
                -(∑ e ∈ Finset.univ.filter (fun e ↦ v ∈ ends e), x e) := by
              rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
            rw [hs, hdeg v]
          · simp only [Matrix.mulVec, dotProduct, A, b]
            have hs : (∑ e : E, (if sym2InsideBool U.1 (ends e) = true then (1 : ℝ) else 0) * x e) =
                ∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U.1 (ends e) = true), x e := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
            rw [hs]
            exact hins U
      -- Also: `A *ᵥ x ≤ b` implies full `IsFractionalPM ends x` (since `n` is even)!
      have hn_even : Even n := by simpa [Fintype.card_fin] using even_card_of_isFractionalPM hx₀
      have hfeas_pm : ∀ x : E → ℝ, A *ᵥ x ≤ b → IsFractionalPM ends x := by
        intro x hAx
        obtain ⟨hnn, hdeg, hins⟩ := (hAx_iff x).1 hAx
        refine ⟨hnn, hdeg, fun U hU_odd ↦ ?_⟩
        have hU_le : U.card ≤ n := by simpa using Finset.card_le_univ U
        have hU_ne_n : U.card ≠ n := by
          rintro hEq; rw [hEq] at hU_odd; exact Nat.not_even_iff_odd.2 hU_odd hn_even
        have hU_ne_0 : U.card ≠ 0 := by
          rintro h0; rw [h0] at hU_odd; exact (Nat.not_odd_zero hU_odd)
        by_cases h1 : U.card = 1
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
          have hEq : (Finset.univ : Finset E).filter
                (fun e ↦ sym2CrossesBool {v} (ends e) = true) =
              Finset.univ.filter (fun e ↦ v ∈ ends e) := by
            ext e; simp [sym2CrossesBool_singleton v (hloop e)]
          rw [hEq, hdeg v]
        · by_cases h2 : U.card + 1 = n
          · have hcomp_card : (Finset.univ \ U).card = 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_fin]; omega
            obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcomp_card
            have hEq : (Finset.univ : Finset E).filter
                  (fun e ↦ sym2CrossesBool U (ends e) = true) =
                Finset.univ.filter (fun e ↦ v ∈ ends e) := by
              ext e
              rw [Finset.mem_filter, Finset.mem_filter, ← sym2CrossesBool_compl U, hv,
                sym2CrossesBool_singleton v (hloop e)]
            rw [hEq, hdeg v]
          · -- Since `U.card` is odd and `n` is even, `3 ≤ U.card` and `U.card + 3 ≤ n`!
            have hU_in : U ∈ 𝒪₃ := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hU_odd, ?_, ?_⟩
              · obtain ⟨k, hk⟩ := hU_odd; omega
              · obtain ⟨k, hk⟩ := hU_odd; obtain ⟨m, hm⟩ := hn_even; omega
            exact (odd_cut_ge_one_iff_inside_le hloop hdeg U).2 (hins ⟨U, hU_in⟩)
      have hx₀_feas : A *ᵥ x₀ ≤ b := (hAx_iff x₀).2
        ⟨hx₀.nonneg, hx₀.deg_one, fun U ↦
          (odd_cut_ge_one_iff_inside_le hloop hx₀.deg_one U.1).1
            (hx₀.odd_cut U.1 (Finset.mem_filter.1 U.2).2.1)⟩
      have hbdd : BddAbove (((-c) ⬝ᵥ ·) '' { x : E → ℝ | A *ᵥ x ≤ b }) := by
        refine ⟨∑ e : E, |c e|, ?_⟩
        rintro _ ⟨x, hAx, rfl⟩
        obtain ⟨hnn, hdeg, _⟩ := (hAx_iff x).1 hAx
        have hle1 : ∀ e : E, x e ≤ 1 := by
          intro e
          obtain ⟨u, _, huv⟩ := sym2_exists_eq (ends e)
          have hu : u ∈ ends e := by rw [huv]; simp
          have hle := Finset.single_le_sum (s := Finset.univ.filter fun e' ↦ u ∈ ends e')
            (f := x) (fun e' _ ↦ hnn e') (Finset.mem_filter.2 ⟨Finset.mem_univ e, hu⟩)
          linarith [hdeg u]
        simp only [dotProduct, Pi.neg_apply, neg_mul]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        have h1 : -(c e * x e) ≤ |c e| * x e := by
          have := neg_le_abs (c e)
          nlinarith [hnn e]
        have h2 : |c e| * x e ≤ |c e| * 1 := mul_le_mul_of_nonneg_left (hle1 e) (abs_nonneg _)
        linarith
      -- Strong LP duality gives primal optimal `x*` and dual optimal `w ≥ 0`!
      obtain ⟨xStar, w, hxStar_feas, hw_nn, hwA, hduality⟩ :=
        Matrix.exists_dual_eq_of_bddAbove A b (-c) ⟨x₀, hx₀_feas⟩ hbdd
      have hxStar_pm : IsFractionalPM ends xStar := hfeas_pm xStar hxStar_feas
      have hcost_le : ∑ e : E, c e * xStar e ≤ ∑ e : E, c e * x₀ e := by
        have h1 := Matrix.dotProduct_le_dotProduct_of_mulVec_le hx₀_feas hw_nn hwA
        rw [hduality] at h1
        simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h1
        linarith
      -- Check if any odd-set dual variable `w (Sum.inr (Sum.inr (Sum.inr U))) > 0`!
      by_cases hex_z : ∃ U : { U : Finset (Fin n) // U ∈ 𝒪₃ },
          0 < w (Sum.inr (Sum.inr (Sum.inr U)))
      · -- CASE 1: Tight odd cut `U` with `3 ≤ |U| ≤ n - 3` → shrink, apply IH, glue!
        obtain ⟨U, hU_pos⟩ := hex_z
        have hcs := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le
          hxStar_feas hw_nn hwA).1 hduality.symm (Sum.inr (Sum.inr (Sum.inr U)))
        have hA_eq : (A *ᵥ xStar) (Sum.inr (Sum.inr (Sum.inr U))) =
            b (Sum.inr (Sum.inr (Sum.inr U))) := by
          rcases hcs with h0 | hEq
          · linarith
          · exact hEq
        have hins_eq : ∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U.1 (ends e) = true),
            xStar e = ((U.1.card : ℝ) - 1) / 2 := by
          simp only [Matrix.mulVec, dotProduct, A, b] at hA_eq
          have hs : (∑ e : E, (if sym2InsideBool U.1 (ends e) = true then (1 : ℝ) else 0) *
              xStar e) =
              ∑ e ∈ Finset.univ.filter (fun e ↦ sym2InsideBool U.1 (ends e) = true), xStar e := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
          rwa [hs] at hA_eq
        have hU_tight : ∑ e ∈ Finset.univ.filter (fun e ↦ sym2CrossesBool U.1 (ends e) = true),
            xStar e = 1 :=
          (odd_cut_eq_one_iff_inside_eq hloop hxStar_pm.deg_one U.1).2 hins_eq
        have hU_props := (Finset.mem_filter.1 U.2).2
        have hUc_odd : Odd (Finset.univ \ U.1).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ U.1), Finset.card_fin]
          obtain ⟨k, hk⟩ := hU_props.1
          obtain ⟨m, hm⟩ := hn_even
          refine ⟨m - k - 1, ?_⟩; omega
        have hUc_tight : ∑ e ∈ Finset.univ.filter
            (fun e ↦ sym2CrossesBool (Finset.univ \ U.1) (ends e) = true), xStar e = 1 := by
          simpa [sym2CrossesBool_compl] using hU_tight
        -- Shrink `U` to `V₁` (`|V₁| < n`) and `Uᶜ` to `V₂` (`|V₂| < n`)!
        let V₁ := Option { v : Fin n // v ∉ U.1 }
        let E₁ := { e : E // sym2InsideBool U.1 (ends e) = false }
        let φ₁ : Fin n → V₁ := fun v ↦ if hv : v ∈ U.1 then none else some ⟨v, hv⟩
        let ends₁ : E₁ → Sym2 V₁ := fun e ↦ (ends e.1).map φ₁
        obtain ⟨hloop₁, hpm₁⟩ := shrink_isFractionalPM hloop hxStar_pm hU_props.1 hU_tight
        have hcard₁ : Fintype.card V₁ < n := by
          rw [Fintype.card_option, Fintype.card_subtype]
          have hEq : (Finset.univ.filter fun v : Fin n ↦ v ∉ U.1) = Finset.univ \ U.1 := by
            ext v; simp
          rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ U.1), Finset.card_fin]
          omega
        let eV₁ : V₁ ≃ Fin (Fintype.card V₁) := Fintype.equivFin V₁
        have hloop₁' : ∀ e : E₁, ¬ ((ends₁ e).map eV₁).IsDiag := by
          intro e
          have hnd : ¬ (ends₁ e).IsDiag := hloop₁ e
          obtain ⟨a, b, hab⟩ := sym2_exists_eq (ends₁ e)
          rw [hab] at hnd ⊢
          simpa [Sym2.map_mk, Sym2.mk_isDiag_iff, eV₁.injective.eq_iff] using hnd
        have hpm₁' : IsFractionalPM (fun e : E₁ ↦ (ends₁ e).map eV₁) (fun e ↦ xStar e.1) := by
          refine ⟨hpm₁.nonneg, fun a ↦ ?_, fun S hS ↦ ?_⟩
          · have hEq : (Finset.univ : Finset E₁).filter (fun e ↦ a ∈ (ends₁ e).map eV₁) =
                Finset.univ.filter (fun e ↦ eV₁.symm a ∈ ends₁ e) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              induction ends₁ e using Sym2.ind with
              | _ x y => simp [eV₁.symm_apply_eq]
            rw [hEq]; exact hpm₁.deg_one (eV₁.symm a)
          · let S₁ := S.map eV₁.symm.toEmbedding
            have hS₁_odd : Odd S₁.card := by simpa [S₁] using hS
            have hEq : (Finset.univ : Finset E₁).filter
                  (fun e ↦ sym2CrossesBool S ((ends₁ e).map eV₁) = true) =
                Finset.univ.filter (fun e ↦ sym2CrossesBool S₁ (ends₁ e) = true) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              induction ends₁ e using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, sym2CrossesBool_eq_true_iff, S₁, Finset.mem_map,
                  Equiv.toEmbedding_apply]
                constructor
                · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
                  · exact Or.inl ⟨⟨eV₁ x, hx, eV₁.symm_apply_apply x⟩,
                      fun ⟨z, hz, hzy⟩ ↦ hy (eV₁.symm.injective
                        (hzy.trans (eV₁.symm_apply_apply y).symm) ▸ hz)⟩
                  · exact Or.inr ⟨fun ⟨z, hz, hzx⟩ ↦ hx (eV₁.symm.injective
                        (hzx.trans (eV₁.symm_apply_apply x).symm) ▸ hz),
                      ⟨eV₁ y, hy, eV₁.symm_apply_apply y⟩⟩
                · rintro (⟨⟨z, hz, hzx⟩, hy⟩ | ⟨hx, ⟨z, hz, hzy⟩⟩)
                  · exact Or.inl ⟨by rwa [← eV₁.apply_symm_apply z, hzx] at hz,
                      fun h ↦ hy ⟨eV₁ y, h, eV₁.symm_apply_apply y⟩⟩
                  · exact Or.inr ⟨fun h ↦ hx ⟨eV₁ x, h, eV₁.symm_apply_apply x⟩,
                      by rwa [← eV₁.apply_symm_apply z, hzy] at hz⟩
            rw [hEq]; exact hpm₁.odd_cut S₁ hS₁_odd
        obtain ⟨q₁, M₁, lam₁, hM₁', hlam₁_nn, _, hlam₁_eq⟩ :=
          ih (Fintype.card V₁) hcard₁ (fun e : E₁ ↦ (ends₁ e).map eV₁) hloop₁'
            (fun e ↦ xStar e.1) hpm₁'
        have hM₁ : ∀ i, IsMultigraphPM ends₁ (M₁ i) := by
          intro i v
          have h1 := hM₁' i (eV₁ v)
          convert h1 using 2
          ext e; simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          induction ends₁ e using Sym2.ind with
          | _ x y => simp [eV₁.injective.eq_iff]
        -- Symmetrically shrink `Uᶜ = Finset.univ \ U.1` to `V₂` (`|V₂| < n`)!
        let V₂ := Option { v : Fin n // v ∉ Finset.univ \ U.1 }
        let E₂ := { e : E // sym2InsideBool (Finset.univ \ U.1) (ends e) = false }
        let φ₂ : Fin n → V₂ :=
          fun v ↦ if hv : v ∈ Finset.univ \ U.1 then none else some ⟨v, hv⟩
        let ends₂ : E₂ → Sym2 V₂ := fun e ↦ (ends e.1).map φ₂
        obtain ⟨hloop₂, hpm₂⟩ := shrink_isFractionalPM hloop hxStar_pm hUc_odd hUc_tight
        have hcard₂ : Fintype.card V₂ < n := by
          rw [Fintype.card_option, Fintype.card_subtype]
          have hEq : (Finset.univ.filter fun v : Fin n ↦ v ∉ Finset.univ \ U.1) = U.1 := by
            ext v; simp
          rw [hEq]; omega
        let eV₂ : V₂ ≃ Fin (Fintype.card V₂) := Fintype.equivFin V₂
        have hloop₂' : ∀ e : E₂, ¬ ((ends₂ e).map eV₂).IsDiag := by
          intro e
          have hnd : ¬ (ends₂ e).IsDiag := hloop₂ e
          obtain ⟨a, b, hab⟩ := sym2_exists_eq (ends₂ e)
          rw [hab] at hnd ⊢
          simpa [Sym2.map_mk, Sym2.mk_isDiag_iff, eV₂.injective.eq_iff] using hnd
        have hpm₂' : IsFractionalPM (fun e : E₂ ↦ (ends₂ e).map eV₂) (fun e ↦ xStar e.1) := by
          refine ⟨hpm₂.nonneg, fun a ↦ ?_, fun S hS ↦ ?_⟩
          · have hEq : (Finset.univ : Finset E₂).filter (fun e ↦ a ∈ (ends₂ e).map eV₂) =
                Finset.univ.filter (fun e ↦ eV₂.symm a ∈ ends₂ e) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              induction ends₂ e using Sym2.ind with
              | _ x y => simp [eV₂.symm_apply_eq]
            rw [hEq]; exact hpm₂.deg_one (eV₂.symm a)
          · let S₂ := S.map eV₂.symm.toEmbedding
            have hS₂_odd : Odd S₂.card := by simpa [S₂] using hS
            have hEq : (Finset.univ : Finset E₂).filter
                  (fun e ↦ sym2CrossesBool S ((ends₂ e).map eV₂) = true) =
                Finset.univ.filter (fun e ↦ sym2CrossesBool S₂ (ends₂ e) = true) := by
              ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              induction ends₂ e using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, sym2CrossesBool_eq_true_iff, S₂, Finset.mem_map,
                  Equiv.toEmbedding_apply]
                constructor
                · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
                  · exact Or.inl ⟨⟨eV₂ x, hx, eV₂.symm_apply_apply x⟩,
                      fun ⟨z, hz, hzy⟩ ↦ hy (eV₂.symm.injective
                        (hzy.trans (eV₂.symm_apply_apply y).symm) ▸ hz)⟩
                  · exact Or.inr ⟨fun ⟨z, hz, hzx⟩ ↦ hx (eV₂.symm.injective
                        (hzx.trans (eV₂.symm_apply_apply x).symm) ▸ hz),
                      ⟨eV₂ y, hy, eV₂.symm_apply_apply y⟩⟩
                · rintro (⟨⟨z, hz, hzx⟩, hy⟩ | ⟨hx, ⟨z, hz, hzy⟩⟩)
                  · exact Or.inl ⟨by rwa [← eV₂.apply_symm_apply z, hzx] at hz,
                      fun h ↦ hy ⟨eV₂ y, h, eV₂.symm_apply_apply y⟩⟩
                  · exact Or.inr ⟨fun h ↦ hx ⟨eV₂ x, h, eV₂.symm_apply_apply x⟩,
                      by rwa [← eV₂.apply_symm_apply z, hzy] at hz⟩
            rw [hEq]; exact hpm₂.odd_cut S₂ hS₂_odd
        obtain ⟨q₂, M₂, lam₂, hM₂', hlam₂_nn, _, hlam₂_eq⟩ :=
          ih (Fintype.card V₂) hcard₂ (fun e : E₂ ↦ (ends₂ e).map eV₂) hloop₂'
            (fun e ↦ xStar e.1) hpm₂'
        have hM₂ : ∀ j, IsMultigraphPM ends₂ (M₂ j) := by
          intro j v
          have h1 := hM₂' j (eV₂ v)
          convert h1 using 2
          ext e; simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          induction ends₂ e using Sym2.ind with
          | _ x y => simp [eV₂.injective.eq_iff]
        -- Glue to get a convex combination of perfect matchings of `G` with marginal `xStar`!
        obtain ⟨q, M, lam, hM_pm, hlam_nn, hlam_sum, hlam_eq⟩ :=
          glue_pm_convex_comb hxStar_pm hU_tight hM₁ hlam₁_nn hlam₁_eq hM₂ hlam₂_nn hlam₂_eq
        -- Average cost equals `∑ e, c e * xStar e`, so some `M k` has cost `≤ ∑ e, c e * xStar e`!
        have havg : ∑ k : Fin q, lam k * (∑ e ∈ M k, c e) = ∑ e : E, c e * xStar e := by
          calc
            ∑ k : Fin q, lam k * (∑ e ∈ M k, c e)
              = ∑ k : Fin q, ∑ e : E, if e ∈ M k then lam k * c e else 0 := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [Finset.mul_sum, ← Finset.sum_filter]
                  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
                  ext e; simp
            _ = ∑ e : E, c e * (∑ k ∈ Finset.univ.filter (fun k ↦ e ∈ M k), lam k) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun e _ ↦ ?_
                  rw [Finset.sum_filter, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
            _ = ∑ e : E, c e * xStar e :=
                  Finset.sum_congr rfl fun e _ ↦ by rw [hlam_eq e]
        have hq_pos : 0 < q := by
          by_contra h0
          have hq0 : q = 0 := Nat.eq_zero_of_not_pos h0
          subst hq0; simp at hlam_sum
        by_contra hno
        push Not at hno
        have hgt : ∑ e : E, c e * xStar e < ∑ k : Fin q, lam k * (∑ e ∈ M k, c e) := by
          have hsum_gt : (∑ k : Fin q, lam k * (∑ e : E, c e * xStar e)) <
              ∑ k : Fin q, lam k * (∑ e ∈ M k, c e) := by
            have hex_pos : ∃ k : Fin q, 0 < lam k := by
              by_contra hnone
              push Not at hnone
              have hz : ∑ k : Fin q, lam k = 0 :=
                Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) (hlam_nn k)
              linarith
            obtain ⟨k₀, hk₀⟩ := hex_pos
            refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ _, ?_⟩
            · exact mul_le_mul_of_nonneg_left ((hno (M k) (hM_pm k)).le.trans' hcost_le)
                (hlam_nn k)
            · exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hcost_le (hno (M k₀) (hM_pm k₀))) hk₀
          rw [← Finset.sum_mul, hlam_sum, one_mul] at hsum_gt
          exact hsum_gt
        linarith
      · -- CASE 2: All odd-set dual variables vanish (`z ≡ 0`) → apply Tutte's theorem!
        push Not at hex_z
        have hz0 : ∀ U : { U : Finset (Fin n) // U ∈ 𝒪₃ },
            w (Sum.inr (Sum.inr (Sum.inr U))) = 0 :=
          fun U ↦ le_antisymm (hex_z U) (hw_nn _)
        let y : Fin n → ℝ :=
          fun v ↦ w (Sum.inr (Sum.inr (Sum.inl v))) - w (Sum.inr (Sum.inl v))
        have htight : ∀ e u v, ends e = s(u, v) → 0 < xStar e → y u + y v = c e := by
          intro e u v he hpos
          have huv : u ≠ v := by
            have hnd := hloop e; rw [he] at hnd; simpa [Sym2.mk_isDiag_iff] using hnd
          have hcs := (Matrix.dotProduct_eq_dotProduct_iff_of_mulVec_le
            hxStar_feas hw_nn hwA).1 hduality.symm (Sum.inl e)
          have hw_e : w (Sum.inl e) = 0 := by
            rcases hcs with h0 | hEq
            · exact h0
            · simp only [Matrix.mulVec, dotProduct, A, b] at hEq
              rw [Finset.sum_eq_single e] at hEq
              · simp at hEq; linarith
              · intro e' _ hne; simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
          have hcol := congrFun hwA e
          simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, ι, Fintype.sum_sum_type, A] at hcol
          have h1 : (∑ e' : E, w (Sum.inl e') * if e = e' then (-1 : ℝ) else 0) = 0 := by
            rw [Finset.sum_eq_single e]
            · simp [hw_e]
            · intro e' _ hne; simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have h2 : (∑ x : Fin n, w (Sum.inr (Sum.inl x)) * if x ∈ ends e then (1 : ℝ) else 0) =
              w (Sum.inr (Sum.inl u)) + w (Sum.inr (Sum.inl v)) := by
            have hfilt : (∑ x : Fin n, w (Sum.inr (Sum.inl x)) *
                  if x ∈ ends e then (1 : ℝ) else 0) =
                ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ x ∈ ends e),
                  w (Sum.inr (Sum.inl x)) := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
            have hf : (Finset.univ : Finset (Fin n)).filter (fun x ↦ x ∈ ends e) = {u, v} := by
              ext x; simp [he]
            rw [hfilt, hf, Finset.sum_pair huv]
          have h3 : (∑ x : Fin n, w (Sum.inr (Sum.inr (Sum.inl x))) *
                if x ∈ ends e then (-1 : ℝ) else 0) =
              -(w (Sum.inr (Sum.inr (Sum.inl u))) + w (Sum.inr (Sum.inr (Sum.inl v)))) := by
            have hfilt : (∑ x : Fin n, w (Sum.inr (Sum.inr (Sum.inl x))) *
                  if x ∈ ends e then (-1 : ℝ) else 0) =
                ∑ x ∈ (Finset.univ : Finset (Fin n)).filter (fun x ↦ x ∈ ends e),
                  -w (Sum.inr (Sum.inr (Sum.inl x))) := by
              rw [Finset.sum_filter]
              exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
            have hf : (Finset.univ : Finset (Fin n)).filter (fun x ↦ x ∈ ends e) = {u, v} := by
              ext x; simp [he]
            rw [hfilt, hf, Finset.sum_pair huv]; ring
          have h4 : (∑ U : { U : Finset (Fin n) // U ∈ 𝒪₃ },
              w (Sum.inr (Sum.inr (Sum.inr U))) *
                if sym2InsideBool U.1 (ends e) = true then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun U _ ↦ by rw [hz0 U, zero_mul]
          rw [h1, h2, h3, h4] at hcol
          dsimp only [y]
          linarith
        have hsum_y : ∑ v : Fin n, y v = ∑ e : E, c e * xStar e := by
          have hd := hduality
          simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
            ι, Fintype.sum_sum_type, b] at hd
          have h4 : (∑ U : { U : Finset (Fin n) // U ∈ 𝒪₃ },
              w (Sum.inr (Sum.inr (Sum.inr U))) * (((U.1.card : ℝ) - 1) / 2)) = 0 :=
            Finset.sum_eq_zero fun U _ ↦ by rw [hz0 U, zero_mul]
          rw [h4] at hd
          simp only [mul_zero, Finset.sum_const_zero, zero_add, mul_one, mul_neg,
            Finset.sum_neg_distrib, add_zero] at hd
          have hy_sum : ∑ v : Fin n, y v =
              (∑ v : Fin n, w (Sum.inr (Sum.inr (Sum.inl v)))) -
              (∑ v : Fin n, w (Sum.inr (Sum.inl v))) := by
            simp [y, Finset.sum_sub_distrib]
          linarith
        obtain ⟨M, hM_pm, hM_cost⟩ := exists_pm_of_tight_potentials hloop hxStar_pm htight
        exact ⟨M, hM_pm, by linarith⟩
    -- Step B: Deduce `x₀ ∈ conv(PM)` from `hex_min_pm` via Farkas's Lemma over `ℝ`!
    let ℳ : Finset (Finset E) := Finset.univ.filter (IsMultigraphPM ends)
    let κ := { M : Finset E // M ∈ ℳ }
    let ρ := κ ⊕ Unit ⊕ Unit ⊕ E ⊕ E
    let Bmat : Matrix ρ κ ℝ := fun row M ↦
      match row with
      | Sum.inl M' => if M = M' then -1 else 0
      | Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr (Sum.inl ())) => -1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => if e ∈ M.1 then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => if e ∈ M.1 then -1 else 0
    let rhs : ρ → ℝ := fun row ↦
      match row with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr (Sum.inl ())) => -1
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl e))) => x₀ e
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => -x₀ e
    have hex_lam : ∃ lam : κ → ℝ, Bmat *ᵥ lam ≤ rhs := by
      by_contra hno
      obtain ⟨u, hu_nn, huB, hurhs⟩ := (Matrix.not_exists_mulVec_le_iff Bmat rhs).1 hno
      let c : E → ℝ := fun e ↦
        u (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))
      let α : ℝ := u (Sum.inr (Sum.inl ())) - u (Sum.inr (Sum.inr (Sum.inl ())))
      -- For every `M ∈ ℳ`, `(u ᵥ* Bmat) M = 0` yields `0 ≤ α + ∑ e ∈ M, c e`!
      have hM_ge : ∀ M : κ, 0 ≤ α + ∑ e ∈ M.1, c e := by
        intro M
        have hcol := congrFun huB M
        simp only [Matrix.vecMul, dotProduct, ρ, Fintype.sum_sum_type, Bmat] at hcol
        have h1 : (∑ M' : κ, u (Sum.inl M') * if M = M' then (-1 : ℝ) else 0) = -u (Sum.inl M) := by
          rw [Finset.sum_eq_single M]
          · simp
          · intro M' _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h2 : (∑ _ : Unit, u (Sum.inr (Sum.inl ())) * (1 : ℝ)) = u (Sum.inr (Sum.inl ())) := by
          simp
        have h3 : (∑ _ : Unit, u (Sum.inr (Sum.inr (Sum.inl ()))) * (-1 : ℝ)) =
            -u (Sum.inr (Sum.inr (Sum.inl ()))) := by simp
        have h4 : (∑ e : E, u (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) *
              if e ∈ M.1 then (1 : ℝ) else 0) =
            ∑ e ∈ M.1, u (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) := by
          have hfilt : (∑ e : E, u (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) *
                if e ∈ M.1 then (1 : ℝ) else 0) =
              ∑ e ∈ (Finset.univ : Finset E).filter (fun e ↦ e ∈ M.1),
                u (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
          have hf : (Finset.univ : Finset E).filter (fun e ↦ e ∈ M.1) = M.1 := by ext e; simp
          rw [hfilt, hf]
        have h5 : (∑ e : E, u (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) *
              if e ∈ M.1 then (-1 : ℝ) else 0) =
            -(∑ e ∈ M.1, u (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))) := by
          have hfilt : (∑ e : E, u (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) *
                if e ∈ M.1 then (-1 : ℝ) else 0) =
              ∑ e ∈ (Finset.univ : Finset E).filter (fun e ↦ e ∈ M.1),
                -u (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
          have hf : (Finset.univ : Finset E).filter (fun e ↦ e ∈ M.1) = M.1 := by ext e; simp
          rw [hfilt, hf, Finset.sum_neg_distrib]
        rw [h1, h2, h3, h4, h5] at hcol
        have hcsum : ∑ e ∈ M.1, c e =
            (∑ e ∈ M.1, u (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))) -
            (∑ e ∈ M.1, u (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))) := by
          simp [c, Finset.sum_sub_distrib]
        have huM : 0 ≤ u (Sum.inl M) := hu_nn (Sum.inl M)
        simp only [Pi.zero_apply] at hcol
        dsimp only [α]
        linarith
      -- Meanwhile `u ⬝ᵥ rhs < 0` yields `α + ∑ e, c e * x₀ e < 0`!
      have hlt : α + ∑ e : E, c e * x₀ e < 0 := by
        have hd := hurhs
        simp only [dotProduct, ρ, Fintype.sum_sum_type, rhs] at hd
        simp only [mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_unique, mul_one,
          mul_neg, Finset.sum_neg_distrib] at hd
        have hcsum : ∑ e : E, c e * x₀ e =
            (∑ e : E, u (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))) * x₀ e) -
            (∑ e : E, u (Sum.inr (Sum.inr (Sum.inr (Sum.inr e)))) * x₀ e) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ ↦ by dsimp [c]; ring
        dsimp only [α]
        linarith
      obtain ⟨M, hM_pm, hM_le⟩ := hex_min_pm c
      have hM_ge' := hM_ge ⟨M, Finset.mem_filter.2 ⟨Finset.mem_univ _, hM_pm⟩⟩
      linarith
    obtain ⟨lam, hlam_feas⟩ := hex_lam
    let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
    refine ⟨Fintype.card κ, fun i ↦ (eκ i).1, fun i ↦ lam (eκ i),
      fun i ↦ (Finset.mem_filter.1 (eκ i).2).2,
      fun i ↦ ?_, ?_, fun e ↦ ?_⟩
    · have h1 := hlam_feas (Sum.inl (eκ i))
      simp only [Matrix.mulVec, dotProduct, Bmat, rhs] at h1
      rw [Finset.sum_eq_single (eκ i)] at h1
      · simp at h1; linarith
      · intro M' _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Fintype.sum_equiv eκ _ lam (fun _ ↦ rfl)]
      have h1 := hlam_feas (Sum.inr (Sum.inl ()))
      have h2 := hlam_feas (Sum.inr (Sum.inr (Sum.inl ())))
      simp only [Matrix.mulVec, dotProduct, Bmat, rhs, one_mul, neg_mul,
        Finset.sum_neg_distrib] at h1 h2
      linarith
    · have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card κ) ↦ e ∈ (eκ i).1),
          lam (eκ i)) = ∑ M ∈ Finset.univ.filter (fun M : κ ↦ e ∈ M.1), lam M := by
        refine Finset.sum_bij (fun i _ ↦ eκ i)
          (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
          (fun _ _ _ _ h ↦ eκ.injective h)
          (fun M hM ↦ ⟨eκ.symm M, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.1 hM).2⟩, eκ.apply_symm_apply M⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_eq]
      have h1 := hlam_feas (Sum.inr (Sum.inr (Sum.inr (Sum.inl e))))
      have h2 := hlam_feas (Sum.inr (Sum.inr (Sum.inr (Sum.inr e))))
      simp only [Matrix.mulVec, dotProduct, Bmat, rhs] at h1 h2
      have hs1 : (∑ M : κ, (if e ∈ M.1 then (1 : ℝ) else 0) * lam M) =
          ∑ M ∈ Finset.univ.filter (fun M : κ ↦ e ∈ M.1), lam M := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> simp
      have hs2 : (∑ M : κ, (if e ∈ M.1 then (-1 : ℝ) else 0) * lam M) =
          -(∑ M ∈ Finset.univ.filter (fun M : κ ↦ e ∈ M.1), lam M) := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> simp
      rw [hs1] at h1; rw [hs2] at h2
      linarith

/-- **Edmonds's (1965) Perfect Matching Polytope Theorem** on any finite loopless multigraph
`(V, E, ends)`: every point `x` in the matching polytope is a convex combination of perfect
matchings. -/
theorem exists_pm_convex_comb_of_isFractionalPM {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    {x : E → ℝ} (hx : IsFractionalPM ends x) :
    ∃ (q : ℕ) (M : Fin q → Finset E) (lam : Fin q → ℝ),
      (∀ i, IsMultigraphPM ends (M i)) ∧
      (∀ i, 0 ≤ lam i) ∧ (∑ i : Fin q, lam i = 1) ∧
      (∀ e : E, ∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ M i), lam i = x e) := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let ends' : E → Sym2 (Fin (Fintype.card V)) := fun e ↦ (ends e).map eV
  have hloop' : ∀ e, ¬ (ends' e).IsDiag := by
    intro e
    have hnd := hloop e
    obtain ⟨a, b, hab⟩ := sym2_exists_eq (ends e)
    rw [hab] at hnd
    simpa [ends', hab, Sym2.map_mk, Sym2.mk_isDiag_iff, eV.injective.eq_iff] using hnd
  have hx' : IsFractionalPM ends' x := by
    refine ⟨hx.nonneg, fun a ↦ ?_, fun S hS ↦ ?_⟩
    · have hEq : (Finset.univ : Finset E).filter (fun e ↦ a ∈ ends' e) =
          Finset.univ.filter (fun e ↦ eV.symm a ∈ ends e) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ends']
        induction ends e using Sym2.ind with
        | _ u v => simp [eV.symm_apply_eq]
      rw [hEq]; exact hx.deg_one (eV.symm a)
    · let S' := S.map eV.symm.toEmbedding
      have hS'_odd : Odd S'.card := by simpa [S'] using hS
      have hEq : (Finset.univ : Finset E).filter (fun e ↦ sym2CrossesBool S (ends' e) = true) =
          Finset.univ.filter (fun e ↦ sym2CrossesBool S' (ends e) = true) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ends']
        induction ends e using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_mk, sym2CrossesBool_eq_true_iff, S', Finset.mem_map,
            Equiv.toEmbedding_apply]
          constructor
          · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
            · exact Or.inl ⟨⟨eV u, hu, eV.symm_apply_apply u⟩,
                fun ⟨z, hz, hzv⟩ ↦ hv (eV.symm.injective
                  (hzv.trans (eV.symm_apply_apply v).symm) ▸ hz)⟩
            · exact Or.inr ⟨fun ⟨z, hz, hzu⟩ ↦ hu (eV.symm.injective
                  (hzu.trans (eV.symm_apply_apply u).symm) ▸ hz),
                ⟨eV v, hv, eV.symm_apply_apply v⟩⟩
          · rintro (⟨⟨z, hz, hzu⟩, hv⟩ | ⟨hu, ⟨z, hz, hzv⟩⟩)
            · exact Or.inl ⟨by rwa [← eV.apply_symm_apply z, hzu] at hz,
                fun h ↦ hv ⟨eV v, h, eV.symm_apply_apply v⟩⟩
            · exact Or.inr ⟨fun h ↦ hu ⟨eV u, h, eV.symm_apply_apply u⟩,
                by rwa [← eV.apply_symm_apply z, hzv] at hz⟩
      rw [hEq]; exact hx.odd_cut S' hS'_odd
  obtain ⟨q, M, lam, hM, hnn, hsum, heq⟩ := edmonds_pm_fin (Fintype.card V) ends' hloop' x hx'
  refine ⟨q, M, lam, fun i v ↦ ?_, hnn, hsum, heq⟩
  have h1 := hM i (eV v)
  convert h1 using 2
  ext e; simp only [Finset.mem_filter, and_congr_right_iff, ends']
  intro _
  induction ends e using Sym2.ind with
  | _ a b => simp [eV.injective.eq_iff]

/-- Cost corollary of Edmonds's matching polytope theorem: every fractional perfect matching `x` is
dominated in cost by some integral perfect matching `M`. -/
theorem exists_pm_cost_le {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {ends : E → Sym2 V} (hloop : ∀ e, ¬ (ends e).IsDiag)
    {x : E → ℝ} (hx : IsFractionalPM ends x) (c : E → ℝ) :
    ∃ M : Finset E, IsMultigraphPM ends M ∧ ∑ e ∈ M, c e ≤ ∑ e : E, c e * x e := by
  classical
  obtain ⟨q, M, lam, hM, hnn, hsum, heq⟩ := exists_pm_convex_comb_of_isFractionalPM hloop hx
  have havg : ∑ i : Fin q, lam i * (∑ e ∈ M i, c e) = ∑ e : E, c e * x e := by
    calc
      ∑ i : Fin q, lam i * (∑ e ∈ M i, c e)
        = ∑ i : Fin q, ∑ e : E, if e ∈ M i then lam i * c e else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext e; simp
      _ = ∑ e : E, c e * (∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ M i), lam i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = ∑ e : E, c e * x e := Finset.sum_congr rfl fun e _ ↦ by rw [heq e]
  by_contra hno
  push Not at hno
  have hex_pos : ∃ i : Fin q, 0 < lam i := by
    by_contra hnone
    push Not at hnone
    have hz : ∑ i : Fin q, lam i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hnn i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex_pos
  have hgt : ∑ i : Fin q, lam i * (∑ e : E, c e * x e) <
      ∑ i : Fin q, lam i * (∑ e ∈ M i, c e) :=
    Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hno (M i) (hM i)).le (hnn i))
      ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno (M i₀) (hM i₀)) hi₀⟩
  rw [← Finset.sum_mul, hsum, one_mul] at hgt
  linarith

end PerfectMatchingPolytope


end Papers.arxiv_2405_12876
