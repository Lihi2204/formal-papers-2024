module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.Expanders
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closure Properties of Bounded-Degree Expanders (Lemmas 4.4 and 4.5)

This module proves:
- Wheel-graph counterexample (`lem_expanderKeyProperty_unbounded_degree_counterexample`) showing
  that unbounded-degree `2`-connected expanders need not be `c`-closed.
- Repaired **Lemma 4.4 (`lem:expanderKeyProperty`)**: every bounded-degree `2`-connected expander
  family is `c`-closed (`isClosedWithSlack_of_boundedDegree_expander`, `lem_expanderKeyProperty`).
- **Lemma 4.5 (`lem:expandersRobust`)**: removing a sublinear `c`-closed edge set from a
  `c`-closed family leaves a weakly `c`-closed family of `2`-connected subgraphs.
-/

public section

namespace Papers.arxiv_2407_09097

open Finset SimpleGraph

/-! ### Lemma 4.4: Bounded-Degree `2`-Connected Expanders Are `c`-Closed (Wheel Counterexample) -/

/-- The wheel graph `W_{n + 4}` on `Option (ZMod (n + 4))` (hub `none`, rim `some i`). -/
def wheelGraph (n : ℕ) : SimpleGraph (Option (ZMod (n + 4))) where
  Adj u v :=
    match u, v with
    | none, some _ => True
    | some _, none => True
    | some i, some j => j = i + 1 ∨ i = j + 1
    | none, none => False
  symm := ⟨fun u v h ↦
    match u, v, h with
    | none, none, h => h
    | none, some _, _ => trivial
    | some _, none, _ => trivial
    | some _, some _, h => h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some i =>
      have h1 : (1 : ZMod (n + 4)) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        let _ : Fact (1 < n + 4) := ⟨by omega⟩
        rw [ZMod.val_one, ZMod.val_zero] at hv
        omega
      rcases h with h1' | h2'
      · exact h1 (by linear_combination -h1')
      · exact h1 (by linear_combination -h2')⟩

/-- `wheelGraph n` is `2`-vertex-connected. -/
theorem wheelGraph_isVertexConnected_two (n : ℕ) :
    (wheelGraph n).IsVertexConnected 2 := by
  classical
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    have hcard : Fintype.card (Option (ZMod (n + 4))) = n + 5 := by simp
    rw [hcard]
    exact_mod_cast (show 2 + 1 ≤ n + 5 by omega)
  · intro s hs
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs)
    by_cases hnone : (none : Option (ZMod (n + 4))) ∈ s
    · intro x y
      have hx : ∃ i, x.1 = some i := by
        cases h : x.1 with
        | none => exact absurd (h ▸ hnone) x.2
        | some i => exact ⟨i, rfl⟩
      have hy : ∃ j, y.1 = some j := by
        cases h : y.1 with
        | none => exact absurd (h ▸ hnone) y.2
        | some j => exact ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      have hsome_mem : ∀ k : ZMod (n + 4), (some k : Option (ZMod (n + 4))) ∈ sᶜ := fun k hmem ↦
        Option.some_ne_none k (hsub hmem hnone)
      have hstep : ∀ (t : ℕ), ((wheelGraph n).induce sᶜ).Reachable
          ⟨some i, hsome_mem i⟩ ⟨some (i + t), hsome_mem (i + t)⟩ := by
        intro t
        induction t with
        | zero =>
          have : (⟨some i, hsome_mem i⟩ : (sᶜ : Set _)) = ⟨some (i + (0 : ℕ)), hsome_mem _⟩ :=
            Subtype.ext (by simp)
          rw [this]
        | succ t ih =>
          have hadj : ((wheelGraph n).induce sᶜ).Adj
              ⟨some (i + t), hsome_mem _⟩ ⟨some (i + (t + 1 : ℕ)), hsome_mem _⟩ := by
            change (wheelGraph n).Adj (some (i + t)) (some (i + (t + 1 : ℕ)))
            left; push_cast; ring
          exact ih.trans hadj.reachable
      have hreach := hstep (j - i).val
      have hdi : i + ((j - i).val : ZMod (n + 4)) = j := by rw [ZMod.natCast_zmod_val]; ring
      have hx' : (⟨some i, hsome_mem i⟩ : (sᶜ : Set _)) = x := Subtype.ext hi.symm
      have hy' : (⟨some (i + ((j - i).val : ZMod (n + 4))), hsome_mem _⟩ : (sᶜ : Set _)) = y :=
        Subtype.ext (by rw [hdi, hj])
      rwa [hx', hy'] at hreach
    · intro x y
      have hto_none : ∀ z : (sᶜ : Set (Option (ZMod (n + 4)))),
          ((wheelGraph n).induce sᶜ).Reachable z ⟨none, hnone⟩ := by
        intro z
        cases hz : z.1 with
        | none =>
          have : z = ⟨none, hnone⟩ := Subtype.ext hz
          rw [this]
        | some i =>
          have hadj : ((wheelGraph n).induce sᶜ).Adj z ⟨none, hnone⟩ := by
            change (wheelGraph n).Adj z.1 none
            rw [hz]; trivial
          exact hadj.reachable
      exact (hto_none x).trans (hto_none y).symm

/-- `wheelGraph n` has isoperimetric number at least `1`. -/
theorem wheelGraph_isoperimetricNum_ge_one (n : ℕ) :
    let _ : DecidableEq (Option (ZMod (n + 4))) := Classical.decEq _
    let _ : DecidableRel (wheelGraph n).Adj := Classical.decRel _
    (1 : ℝ) ≤ (wheelGraph n).isoperimetricNum := by
  let _ : DecidableEq (Option (ZMod (n + 4))) := Classical.decEq _
  let _ : DecidableRel (wheelGraph n).Adj := Classical.decRel _
  dsimp only
  have _ : Nontrivial (Option (ZMod (n + 4))) := ⟨⟨none, some 0, by simp⟩⟩
  rw [SimpleGraph.le_isoperimetricNum_iff]
  intro W _ h2W
  have hcard : Fintype.card (Option (ZMod (n + 4))) = n + 5 := by simp
  by_cases hnone : (none : Option (ZMod (n + 4))) ∈ W
  · have hle : #W ≤ #Wᶜ := by
      have hsum : #W + #Wᶜ = n + 5 := by rw [Finset.card_add_card_compl, hcard]
      omega
    have hinj : #Wᶜ ≤ #((wheelGraph n).interedges W Wᶜ) := by
      refine Finset.card_le_card_of_injOn (fun y ↦ ((none : Option (ZMod (n + 4))), y)) ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe] at hy ⊢
        rw [SimpleGraph.mem_interedges_iff]
        refine ⟨hnone, hy, ?_⟩
        cases hy' : y with
        | none => exact absurd (hy' ▸ hnone) (Finset.mem_compl.mp hy)
        | some i => trivial
      · intro y₁ _ y₂ _ hEq
        exact (Prod.mk.inj hEq).2
    have hnat : #W ≤ #((wheelGraph n).interedges W Wᶜ) := hle.trans hinj
    have hreal : (#W : ℝ) ≤ (#((wheelGraph n).interedges W Wᶜ) : ℝ) := Nat.cast_le.mpr hnat
    linarith
  · have hinj : #W ≤ #((wheelGraph n).interedges W Wᶜ) := by
      refine Finset.card_le_card_of_injOn (fun x ↦ (x, (none : Option (ZMod (n + 4))))) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe] at hx ⊢
        rw [SimpleGraph.mem_interedges_iff]
        refine ⟨hx, Finset.mem_compl.mpr hnone, ?_⟩
        cases hx' : x with
        | none => exact absurd (hx' ▸ hx) hnone
        | some i => trivial
      · intro x₁ _ x₂ _ hEq
        exact (Prod.mk.inj hEq).1
    have hreal : (#W : ℝ) ≤ (#((wheelGraph n).interedges W Wᶜ) : ℝ) := Nat.cast_le.mpr hinj
    linarith

/-- **Counterexample to unbounded-degree Lemma 4.4 (`lem:expanderKeyProperty`)**:
the family of wheel graphs `W_{n + 4}` is a `2`-connected expander family (`h(W_{n+4}) ≥ 1`),
yet is NOT `c`-closed for any `c > 0` because deleting two antipodal rim edges turns the hub
into a cut-vertex separating two rim arcs of size `≥ ⌊(n + 4)/2⌋`. -/
theorem lem_expanderKeyProperty_unbounded_degree_counterexample :
    (∀ n, (wheelGraph n).IsVertexConnected 2) ∧
    IsExpanderFamily wheelGraph ∧
    ¬ ∃ c : ℝ, IsCClosedFamily wheelGraph c := by
  classical
  refine ⟨wheelGraph_isVertexConnected_two,
    isExpanderFamily_iff.mpr ⟨1, by norm_num, fun n ↦ wheelGraph_isoperimetricNum_ge_one n⟩, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨hc_pos, _, hclosed⟩ := isCClosedFamily_iff.mp hc
  let n : ℕ := Nat.ceil (4 * c) + 4
  let m : ℕ := (n + 4) / 2
  have hm_ge : 2 ≤ m := by dsimp only [m, n]; omega
  have hm_lt : m < n + 4 := by dsimp only [m, n]; omega
  let e₁ : Sym2 (Option (ZMod (n + 4))) := s(some (0 : ZMod (n + 4)), some 1)
  let e₂ : Sym2 (Option (ZMod (n + 4))) := s(some (m : ZMod (n + 4)), some ((m + 1 : ℕ)))
  let X : Finset (Sym2 (Option (ZMod (n + 4)))) := {e₁, e₂}
  have hX_sub : X ⊆ (wheelGraph n).edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Or.inl (by ring)
    · exact Or.inl (by push_cast; ring)
  have hX_card : X.card ≤ 2 := Finset.card_le_two
  obtain ⟨Xhat, hXXhat, hXhat_sub, hXhat_card, hleaves⟩ :=
    (isClosedWithSlack_iff.mp (hclosed n)) X hX_sub
  let A : Finset (Option (ZMod (n + 4))) :=
    (Finset.Icc 1 m).image (fun k : ℕ ↦ some (k : ZMod (n + 4)))
  let B : Finset (Option (ZMod (n + 4))) :=
    (Finset.Ico (m + 1) (n + 4)).image (fun k : ℕ ↦ some (k : ZMod (n + 4))) ∪ {some 0}
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k₁ hk₁ k₂ hk₂ hEq
      simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
      have hz := congrArg ZMod.val (Option.some.inj hEq)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hz
      exact hz
  have hB_card : m ≤ B.card := by
    have hsub : (Finset.Ico (m + 1) (n + 4)).image (fun k : ℕ ↦ some (k : ZMod (n + 4))) ⊆ B :=
      Finset.subset_union_left
    have hdisj : (some (0 : ZMod (n + 4))) ∉
        (Finset.Ico (m + 1) (n + 4)).image (fun k : ℕ ↦ some (k : ZMod (n + 4))) := by
      intro hmem
      obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp hmem
      rw [Finset.mem_Ico] at hk
      have hz := congrArg ZMod.val (Option.some.inj hEq)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk.2, ZMod.val_zero] at hz
      omega
    have himg : ((Finset.Ico (m + 1) (n + 4)).image
        (fun k : ℕ ↦ some (k : ZMod (n + 4)))).card = n + 4 - (m + 1) := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro k₁ hk₁ k₂ hk₂ hEq
        simp only [Finset.coe_Ico, Set.mem_Ico] at hk₁ hk₂
        have hz := congrArg ZMod.val (Option.some.inj hEq)
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk₁.2,
          Nat.mod_eq_of_lt hk₂.2] at hz
        exact hz
    have hB_eq : B.card = n + 4 - (m + 1) + 1 := by
      dsimp only [B]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hdisj),
        Finset.card_singleton, himg]
    dsimp only [m] at hB_eq ⊢
    omega
  have hspoke_bound : ∀ S : Finset (Option (ZMod (n + 4))),
      (∀ u ∈ S, ∃ i, u = some i) →
      (∀ u ∈ S, s(none, u) ∈ Xhat) → S.card ≤ Xhat.card := by
    intro S _ hS
    refine Finset.card_le_card_of_injOn (fun u ↦ s((none : Option (ZMod (n + 4))), u))
      (fun u hu ↦ hS u hu) ?_
    intro u₁ _ u₂ _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  have hXhat_ge : m ≤ Xhat.card := by
    rcases leavesEmptyOrTwoConnected_iff.mp hleaves with hemp | ⟨C, _, hC2, hCcov⟩
    · have hS : ∀ u ∈ A, s((none : Option (ZMod (n + 4))), u) ∈ Xhat := by
        intro u hu
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu
        let _ : DecidableEq (Option (ZMod (n + 4))) := Classical.decEq _
        by_contra hnot
        have hnotmem := Finset.eq_empty_iff_forall_notMem.mp hemp
          s((none : Option (ZMod (n + 4))), some (k : ZMod (n + 4)))
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at hnotmem
        exact hnotmem ⟨trivial, hnot⟩
      rw [← hA_card]
      exact hspoke_bound A
        (fun u hu ↦ by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨_, rfl⟩) hS
    · -- No vertex of `C ∩ A` can be adjacent to `C ∩ B` in `(wheelGraph n).deleteEdges Xhat`
      -- after removing `none`.
      have hAB_no_adj : ∀ u ∈ A, ∀ v ∈ B,
          ¬ ((wheelGraph n).deleteEdges (Xhat : Set _)).Adj u v := by
        intro u hu v hv hadj
        have hwa : (wheelGraph n).Adj u v := (SimpleGraph.deleteEdges_adj.mp hadj).1
        have hnx : s(u, v) ∉ (X : Set _) := fun hx ↦
          (SimpleGraph.deleteEdges_adj.mp hadj).2 (hXXhat hx)
        obtain ⟨ku, hku, rfl⟩ := Finset.mem_image.mp hu
        rw [Finset.mem_Icc] at hku
        have hv_cases : (∃ kv, m + 1 ≤ kv ∧ kv < n + 4 ∧ v = some (kv : ZMod (n + 4))) ∨
            v = some 0 := by
          simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
            Finset.mem_singleton] at hv
          rcases hv with ⟨kv, ⟨h1, h2⟩, rfl⟩ | rfl
          · exact Or.inl ⟨kv, h1, h2, rfl⟩
          · exact Or.inr rfl
        rcases hv_cases with ⟨kv, hkv1, hkv2, rfl⟩ | rfl
        · rcases hwa with h1 | h2
          · have hv1 := congrArg ZMod.val h1
            have hlt : ku + 1 < n + 4 := by omega
            have hcast : ((ku : ZMod (n + 4)) + 1).val = ku + 1 := by
              have : (ku : ZMod (n + 4)) + 1 = ((ku + 1 : ℕ) : ZMod (n + 4)) := by push_cast; rfl
              rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkv2, hcast] at hv1
            have hkum : ku = m := by omega
            have hkvm : kv = m + 1 := by omega
            subst hkum; subst hkvm
            exact hnx (by simp [X, e₂])
          · have hv2 := congrArg ZMod.val h2
            by_cases hlast : kv = n + 3
            · subst hlast
              have h0 : ((n + 3 : ℕ) : ZMod (n + 4)) + 1 = 0 := by
                have : ((n + 3 : ℕ) : ZMod (n + 4)) + 1 = ((n + 4 : ℕ) : ZMod (n + 4)) := by
                  push_cast; ring
                rw [this, ZMod.natCast_self]
              rw [h0, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv2
              omega
            · have hcast : ((kv : ZMod (n + 4)) + 1).val = kv + 1 := by
                have : (kv : ZMod (n + 4)) + 1 = ((kv + 1 : ℕ) : ZMod (n + 4)) := by push_cast; rfl
                rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), hcast] at hv2
              omega
        · rcases hwa with h1 | h2
          · have hlt : ku + 1 < n + 4 := by omega
            have hcast : ((ku : ZMod (n + 4)) + 1).val = ku + 1 := by
              have : (ku : ZMod (n + 4)) + 1 = ((ku + 1 : ℕ) : ZMod (n + 4)) := by push_cast; rfl
              rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            have hv1 := congrArg ZMod.val h1
            rw [ZMod.val_zero, hcast] at hv1
            omega
          · have hv2 := congrArg ZMod.val h2
            let _ : Fact (1 < n + 4) := ⟨by omega⟩
            rw [zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_one] at hv2
            subst hv2
            exact hnx (by rw [Sym2.eq_swap]; simp [X, e₁])
      have hdisj_or : (∀ u ∈ A, u ∉ C) ∨ (∀ v ∈ B, v ∉ C) := by
        by_contra hboth
        push Not at hboth
        obtain ⟨⟨u, huA, huC⟩, ⟨v, hvB, hvC⟩⟩ := hboth
        let s : Set (C : Set (Option (ZMod (n + 4)))) := {x | x.1 = none}
        have hs_sub : s.Subsingleton := fun x hx y hy ↦ Subtype.ext (hx.trans hy.symm)
        have hs_lt : s.encard < (2 : ℕ) :=
          (Set.encard_le_one_iff_subsingleton.mpr hs_sub).trans_lt (by decide)
        have hconn := (SimpleGraph.isVertexConnected_iff.mp hC2).2 hs_lt
        have hu_ne : u ≠ none := by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp huA; simp
        have hv_ne : v ≠ none := by
          simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hvB
          rcases hvB with ⟨k, _, rfl⟩ | rfl <;> simp
        have hreach := hconn ⟨⟨u, huC⟩, hu_ne⟩ ⟨⟨v, hvC⟩, hv_ne⟩
        have hwalk := hreach.some
        -- Any walk starting in `A` and avoiding `none` stays in `A`, contradicting `v ∈ B`!
        have hAB_disj : ∀ w, w ∈ A → w ∉ B := by
          intro w hwA hwB
          obtain ⟨kw, hkw, rfl⟩ := Finset.mem_image.mp hwA
          rw [Finset.mem_Icc] at hkw
          simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_Ico,
            Finset.mem_singleton] at hwB
          rcases hwB with ⟨kv, ⟨h1, h2⟩, hEq⟩ | hEq
          · have hz := congrArg ZMod.val (Option.some.inj hEq)
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h2,
              Nat.mod_eq_of_lt (by omega)] at hz
            omega
          · have hz := congrArg ZMod.val (Option.some.inj hEq)
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hz
            omega
        have hcover_some : ∀ w : Option (ZMod (n + 4)), w ≠ none → w ∈ A ∨ w ∈ B := by
          intro w hw
          cases w with
          | none => exact absurd rfl hw
          | some i =>
            by_cases hi0 : i.val = 0
            · right; apply Finset.mem_union_right
              have hi_zero : i = 0 := by rw [← ZMod.natCast_zmod_val i, hi0, Nat.cast_zero]
              simp [hi_zero]
            · by_cases him : i.val ≤ m
              · left
                refine Finset.mem_image.mpr ⟨i.val, Finset.mem_Icc.mpr ⟨by omega, him⟩, ?_⟩
                simp
              · right
                apply Finset.mem_union_left
                refine Finset.mem_image.mpr ⟨i.val, Finset.mem_Ico.mpr ⟨by omega, i.val_lt⟩, ?_⟩
                simp
        have hstay : ∀ {p q : (sᶜ : Set (C : Set _))},
            (((wheelGraph n).deleteEdges (Xhat : Set _)).induce (C : Set _)|>.induce sᶜ).Walk p q →
            p.1.1 ∈ A → q.1.1 ∈ A := by
          intro p q w
          induction w with
          | nil => exact id
          | @cons a b c hadj _ ih =>
            intro haA
            apply ih
            rcases hcover_some b.1.1 b.2 with hbA | hbB
            · exact hbA
            · exact absurd hadj (hAB_no_adj a.1.1 haA b.1.1 hbB)
        exact hAB_disj v (hstay hwalk huA) hvB
      rcases hdisj_or with hA_out | hB_out
      · rw [← hA_card]
        refine hspoke_bound A (fun u hu ↦ by
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; exact ⟨_, rfl⟩) fun u hu ↦ ?_
        by_contra hnot
        have hadj : ((wheelGraph n).deleteEdges (Xhat : Set _)).Adj none u := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨?_, hnot⟩
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hu; trivial
        exact hA_out u hu (hCcov none u hadj).2
      · refine hB_card.trans (hspoke_bound B (fun v hv ↦ by
          simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hv
          rcases hv with ⟨k, _, rfl⟩ | rfl <;> exact ⟨_, rfl⟩) fun v hv ↦ ?_)
        by_contra hnot
        have hadj : ((wheelGraph n).deleteEdges (Xhat : Set _)).Adj none v := by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨?_, hnot⟩
          simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hv
          rcases hv with ⟨k, _, rfl⟩ | rfl <;> trivial
        exact hB_out v hv (hCcov none v hadj).2
  have hm_real : (m : ℝ) ≤ (Xhat.card : ℝ) := Nat.cast_le.mpr hXhat_ge
  have hX_real : (X.card : ℝ) ≤ 2 := Nat.cast_le.mpr hX_card
  have hceil : 4 * c ≤ (Nat.ceil (4 * c) : ℝ) := Nat.le_ceil (4 * c)
  have hmn : 2 * m ≥ n + 3 := by dsimp only [m, n]; omega
  have hmn_real : 2 * (m : ℝ) ≥ (Nat.ceil (4 * c) : ℝ) + 7 := by
    have : 2 * m ≥ Nat.ceil (4 * c) + 7 := by dsimp only [m, n]; omega
    exact_mod_cast this
  nlinarith

/-- Helper: graph isomorphisms preserve `IsVertexConnected k`. -/
private theorem isVertexConnected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (e : G ≃g H) (hG : G.IsVertexConnected k) : H.IsVertexConnected k := by
  rw [SimpleGraph.isVertexConnected_iff] at hG ⊢
  refine ⟨by rw [← ENat.card_congr e.toEquiv]; exact hG.1, fun s hs ↦ ?_⟩
  let s' : Set V := e.symm '' s
  have hs' : s'.encard < k := by
    rwa [e.symm.injective.encard_image]
  have hconn := hG.2 hs'
  intro x y
  have hx' : e.symm x.1 ∈ s'ᶜ := fun ⟨w, hw, hEq⟩ ↦ x.2 (e.symm.injective hEq ▸ hw)
  have hy' : e.symm y.1 ∈ s'ᶜ := fun ⟨w, hw, hEq⟩ ↦ y.2 (e.symm.injective hEq ▸ hw)
  have hreach := hconn ⟨e.symm x.1, hx'⟩ ⟨e.symm y.1, hy'⟩
  have hmap : ∀ {a b : (s'ᶜ : Set V)}, (G.induce s'ᶜ).Reachable a b →
      (H.induce sᶜ).Reachable ⟨e a.1, fun h ↦ a.2 ⟨e a.1, h, e.symm_apply_apply a.1⟩⟩
        ⟨e b.1, fun h ↦ b.2 ⟨e b.1, h, e.symm_apply_apply b.1⟩⟩ := by
    intro a b hr
    rcases hr with ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons u v c hadj _ ih =>
      exact (SimpleGraph.Adj.reachable
        (show (H.induce sᶜ).Adj
          ⟨e u.1, fun h ↦ u.2 ⟨e u.1, h, e.symm_apply_apply u.1⟩⟩
          ⟨e v.1, fun h ↦ v.2 ⟨e v.1, h, e.symm_apply_apply v.1⟩⟩ from
          e.map_rel_iff.mpr hadj)).trans ih
  have hres := hmap hreach
  have hxEq : (⟨e (e.symm x.1), fun h ↦ hx' ⟨e (e.symm x.1), h, e.symm_apply_apply _⟩⟩ :
      (sᶜ : Set W)) = x := Subtype.ext (e.apply_symm_apply x.1)
  have hyEq : (⟨e (e.symm y.1), fun h ↦ hy' ⟨e (e.symm y.1), h, e.symm_apply_apply _⟩⟩ :
      (sᶜ : Set W)) = y := Subtype.ext (e.apply_symm_apply y.1)
  rwa [hxEq, hyEq] at hres

/-- External neighborhood of a vertex subset `A` in `H`: vertices outside `A` with an `H`-neighbor
in `A`. -/
private def extNb {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ v ∉ A ∧ ∃ u ∈ A, H.Adj u v

/-- A small connected `≤ 1`-separated vertex set in `H`: nonempty, `H`-connected, of size
`≤ |V|/2`, and with external neighborhood of size `≤ 1`. -/
private def IsSmallSep {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A : Finset V) : Prop :=
  A.Nonempty ∧ (H.induce (A : Set V)).Connected ∧ 2 * A.card ≤ Fintype.card V ∧
    (extNb H A).card ≤ 1

/-- Repaired **Lemma 4.4** (single-graph quantitative form): any `2`-connected graph `G` of
maximum degree `≤ Δ` and isoperimetric number `≥ ε > 0` satisfies `IsClosedWithSlack G c 0`
with `c = 1 + 6 * (Δ + 1)^2 / ε`. -/
theorem isClosedWithSlack_of_boundedDegree_expander {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h2 : G.IsVertexConnected 2)
    {Δ : ℕ} (hdeg : let _ : DecidableRel G.Adj := Classical.decRel _
      ∀ v : V, G.degree v ≤ Δ)
    {ε : ℝ} (hε : 0 < ε)
    (hexp : let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel _
      ε ≤ G.isoperimetricNum) :
    IsClosedWithSlack G (1 + 6 * ((Δ : ℝ) + 1) ^ 2 / ε) 0 := by
  classical
  let c : ℝ := 1 + 6 * ((Δ : ℝ) + 1) ^ 2 / ε
  have hc_pos : 0 < c := by positivity
  have hcard3 : 3 ≤ Fintype.card V := by
    have h := (SimpleGraph.isVertexConnected_iff.mp h2).1
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  have hV_nt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [isClosedWithSlack_iff]
  dsimp only
  intro X hX
  -- Case 0: `X = ∅`
  by_cases hX0 : X = ∅
  · refine ⟨∅, hX0.le, Finset.empty_subset _, by simp [hX0], leavesEmptyOrTwoConnected_iff.mpr
      (Or.inr ⟨Finset.univ, Finset.univ_nonempty_iff.mpr hV_nt.to_nonempty, ?_,
        fun _ _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)⟩
    let e : G ≃g ((G.deleteEdges ((∅ : Finset (Sym2 V)) : Set (Sym2 V))).induce
        ((Finset.univ : Finset V) : Set V)) :=
      { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by intro a b; simp }
    exact isVertexConnected_of_iso e h2
  -- Case 1: `X` is large relative to `|V|`, so delete all edges `Xhat = G.edgeFinset`
  by_cases hlarge : (Fintype.card V : ℝ) ≤ (6 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ)
  · refine ⟨G.edgeFinset, hX, Finset.Subset.refl _, ?_,
      leavesEmptyOrTwoConnected_iff.mpr (Or.inl (by simp))⟩
    have hE_nat : G.edgeFinset.card ≤ Δ * Fintype.card V := by
      have hsub : G.edgeFinset ⊆ Finset.univ.biUnion (fun v ↦ G.incidenceFinset v) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u,
            SimpleGraph.mem_incidenceFinset.mpr
              ⟨SimpleGraph.mem_edgeFinset.mp he, Sym2.mem_mk_left u v⟩⟩
      calc G.edgeFinset.card
          ≤ (Finset.univ.biUnion (fun v ↦ G.incidenceFinset v)).card := Finset.card_le_card hsub
        _ ≤ ∑ v : V, (G.incidenceFinset v).card := Finset.card_biUnion_le
        _ = ∑ v : V, G.degree v := Finset.sum_congr rfl fun v _ ↦
            SimpleGraph.card_incidenceFinset_eq_degree G v
        _ ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ ↦ hdeg v
        _ = Fintype.card V * Δ := by simp
        _ = Δ * Fintype.card V := mul_comm _ _
    have hE_le : (G.edgeFinset.card : ℝ) ≤ (Δ : ℝ) * (Fintype.card V : ℝ) := by
      exact_mod_cast hE_nat
    have hstep : (Δ : ℝ) * (6 * ((Δ : ℝ) + 1) / ε) ≤ 6 * ((Δ : ℝ) + 1) ^ 2 / ε := by
      rw [← mul_div_assoc]
      have h1 : (Δ : ℝ) * (6 * ((Δ : ℝ) + 1)) ≤ 6 * ((Δ : ℝ) + 1) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right h1 hε.le
    have hX_nn : (0 : ℝ) ≤ (X.card : ℝ) := Nat.cast_nonneg _
    have h1 : (G.edgeFinset.card : ℝ) ≤
        (Δ : ℝ) * ((6 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ)) :=
      hE_le.trans (mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg Δ))
    have h2' : (Δ : ℝ) * ((6 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ)) ≤
        (6 * ((Δ : ℝ) + 1) ^ 2 / ε) * (X.card : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hstep hX_nn
    linarith
  -- Case 2: `X` is small: `(6 * (Δ + 1) / ε) * |X| < |V|`.
  push Not at hlarge
  let H : SimpleGraph V := G.deleteEdges (X : Set (Sym2 V))
  let cutX : Finset V → Finset (Sym2 V) := fun A ↦
    X.filter fun e ↦ ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)
  -- Key Bound 1: every `IsSmallSep H A` has `|A| ≤ ((Δ + 1) / ε) * |cutX A| < |V| / 6`.
  have hsmall_bound : ∀ A : Finset V, IsSmallSep H A →
      (A.card : ℝ) ≤ (((Δ : ℝ) + 1) / ε) * ((cutX A).card : ℝ) := by
    intro A ⟨hAne, _, h2A, hK1⟩
    let K := extNb H A
    -- At least one edge of `X` crosses `A` because `G` is `2`-connected.
    have hcut_pos : 1 ≤ (cutX A).card := by
      have hK_lt : (K : Set V).encard < (2 : ℕ) := by
        rw [Set.encard_coe_eq_coe_finsetCard]
        exact_mod_cast (Nat.lt_of_le_of_lt hK1 (by decide : 1 < 2))
      have hGconn := (SimpleGraph.isVertexConnected_iff.mp h2).2 hK_lt
      have hKdisj : Disjoint K A := Finset.disjoint_left.mpr fun v hvK hvA ↦
        (Finset.mem_filter.mp hvK).2.1 hvA
      obtain ⟨a₀, ha₀⟩ := hAne
      have ha₀K : a₀ ∈ (K : Set V)ᶜ := fun h ↦ Finset.disjoint_left.mp hKdisj h ha₀
      have hKA_lt : (K ∪ A).card < Fintype.card V := by
        have h1 : (K ∪ A).card ≤ K.card + A.card := Finset.card_union_le K A
        dsimp only [K] at h1 ⊢
        omega
      obtain ⟨b₀, hb₀⟩ : ∃ b₀ : V, b₀ ∉ K ∪ A := by
        by_contra hall
        push Not at hall
        have : K ∪ A = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
        rw [this, Finset.card_univ] at hKA_lt
        omega
      have hb₀K : b₀ ∈ (K : Set V)ᶜ := fun h ↦ hb₀ (Finset.mem_union_left A h)
      have hb₀A : b₀ ∉ A := fun h ↦ hb₀ (Finset.mem_union_right K h)
      have hwalk := (hGconn ⟨a₀, ha₀K⟩ ⟨b₀, hb₀K⟩).some
      -- Find the first edge of `hwalk` leaving `A`.
      have hex_step : ∀ {p q : ((K : Set V)ᶜ : Set V)},
          (G.induce (K : Set V)ᶜ).Walk p q → p.1 ∈ A → q.1 ∉ A →
          ∃ u ∈ A, ∃ v ∉ A, v ∉ K ∧ G.Adj u v := by
        intro p q w
        induction w with
        | nil => intro hp hq; exact absurd hp hq
        | @cons x y z hadj _ ih =>
          intro hxA hzA
          by_cases hyA : y.1 ∈ A
          · exact ih hyA hzA
          · exact ⟨x.1, hxA, y.1, hyA, y.2, hadj⟩
      obtain ⟨u, huA, v, hvA, hvK, hadjG⟩ := hex_step hwalk ha₀ hb₀A
      have hnotH : ¬ H.Adj u v := fun hH ↦
        hvK (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvA, u, huA, hH⟩)
      have hmemX : s(u, v) ∈ X := by
        by_contra hnx
        exact hnotH (SimpleGraph.deleteEdges_adj.mpr ⟨hadjG, hnx⟩)
      exact Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨hmemX, u, huA, v, hvA, rfl⟩⟩
    -- Bound `#(G.interedges A Aᶜ) ≤ #(cutX A) + Δ`.
    have hinter_le : #(G.interedges A Aᶜ) ≤ (cutX A).card + Δ := by
      let E1 := (G.interedges A Aᶜ).filter fun p ↦ s(p.1, p.2) ∈ X
      let E2 := (G.interedges A Aᶜ).filter fun p ↦ s(p.1, p.2) ∉ X
      have hsplit : #(G.interedges A Aᶜ) = #E1 + #E2 := by
        simpa [E1, E2] using (Finset.card_filter_add_card_filter_not
          (s := G.interedges A Aᶜ) (p := fun p ↦ s(p.1, p.2) ∈ X)).symm
      have hE1 : #E1 ≤ (cutX A).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ s(p.1, p.2)) ?_ ?_
        · intro p hp
          simp only [E1, Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_interedges_iff] at hp
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨hp.2, p.1, hp.1.1, p.2, Finset.mem_compl.mp hp.1.2.1, rfl⟩)
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [E1, Finset.mem_coe, Finset.mem_filter,
            SimpleGraph.mem_interedges_iff] at hp₁ hp₂
          rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext h1 h2
          · exact absurd (h1 ▸ hp₁.1.1) (Finset.mem_compl.mp hp₂.1.2.1)
      have hE2 : #E2 ≤ Δ := by
        by_cases hKne : K.Nonempty
        · obtain ⟨k, hk⟩ := hKne
          have hKeq : K = {k} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hk, fun y hy ↦ Finset.card_le_one.mp hK1 y hy k hk⟩
          have hE2_le : #E2 ≤ (G.neighborFinset k).card := by
            refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
            · intro p hp
              simp only [E2, Finset.mem_coe, Finset.mem_filter,
                SimpleGraph.mem_interedges_iff] at hp
              have hp2K : p.2 ∈ K := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_compl.mp hp.1.2.1, p.1, hp.1.1,
                  SimpleGraph.deleteEdges_adj.mpr ⟨hp.1.2.2, hp.2⟩⟩
              rw [hKeq, Finset.mem_singleton] at hp2K
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, ← hp2K]
              exact hp.1.2.2.symm
            · intro p₁ hp₁ p₂ hp₂ hEq
              simp only [E2, Finset.mem_coe, Finset.mem_filter,
                SimpleGraph.mem_interedges_iff] at hp₁ hp₂
              have hk1 : p₁.2 = k := Finset.mem_singleton.mp (hKeq ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_compl.mp hp₁.1.2.1, p₁.1, hp₁.1.1,
                  SimpleGraph.deleteEdges_adj.mpr ⟨hp₁.1.2.2, hp₁.2⟩⟩)
              have hk2 : p₂.2 = k := Finset.mem_singleton.mp (hKeq ▸ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Finset.mem_compl.mp hp₂.1.2.1, p₂.1, hp₂.1.1,
                  SimpleGraph.deleteEdges_adj.mpr ⟨hp₂.1.2.2, hp₂.2⟩⟩)
              exact Prod.ext hEq (hk1.trans hk2.symm)
          exact hE2_le.trans (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg k)
        · have hE2_empty : E2 = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            simp only [E2, Finset.mem_filter, SimpleGraph.mem_interedges_iff] at hp
            exact hKne ⟨p.2, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.mem_compl.mp hp.1.2.1, p.1, hp.1.1,
                SimpleGraph.deleteEdges_adj.mpr ⟨hp.1.2.2, hp.2⟩⟩⟩
          rw [hE2_empty, Finset.card_empty]
          exact Nat.zero_le Δ
      omega
    have hexpA := (SimpleGraph.le_isoperimetricNum_iff G).mp hexp A hAne h2A
    have hnat : #(G.interedges A Aᶜ) ≤ (Δ + 1) * (cutX A).card := by
      have : Δ ≤ Δ * (cutX A).card := Nat.le_mul_of_pos_right Δ (by omega)
      nlinarith
    have hreal : (#(G.interedges A Aᶜ) : ℝ) ≤ ((Δ : ℝ) + 1) * ((cutX A).card : ℝ) := by
      exact_mod_cast hnat
    have hle : ε * (A.card : ℝ) ≤ ((Δ : ℝ) + 1) * ((cutX A).card : ℝ) := hexpA.trans hreal
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith
  have hsmall_lt : ∀ A : Finset V, IsSmallSep H A → 6 * A.card < Fintype.card V := by
    intro A hA
    have hb := hsmall_bound A hA
    have hcut_le : ((cutX A).card : ℝ) ≤ (X.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    have h6 : 6 * (A.card : ℝ) < (Fintype.card V : ℝ) := by
      have hpos : (0 : ℝ) ≤ ((Δ : ℝ) + 1) / ε := by positivity
      have h1 : (A.card : ℝ) ≤ (((Δ : ℝ) + 1) / ε) * (X.card : ℝ) :=
        hb.trans (mul_le_mul_of_nonneg_left hcut_le hpos)
      have h2' : 6 * ((((Δ : ℝ) + 1) / ε) * (X.card : ℝ)) =
          (6 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ) := by ring
      linarith
    exact_mod_cast h6
  -- Connectedness of union of two `H`-connected sets sharing an element or joined by an edge.
  have hconn_union_inter : ∀ {A₁ A₂ : Finset V},
      (H.induce (A₁ : Set V)).Connected → (H.induce (A₂ : Set V)).Connected →
      (A₁ ∩ A₂).Nonempty → (H.induce ((A₁ ∪ A₂ : Finset V) : Set V)).Connected := by
    intro A₁ A₂ h1 h2 ⟨w, hw⟩
    obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    have hlift : ∀ {S T : Finset V} (hST : S ⊆ T) (a b : (S : Set V)),
        (H.induce (S : Set V)).Reachable a b →
        (H.induce (T : Set V)).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := by
      intro S T hST a b hr
      rcases hr with ⟨w⟩
      induction w with
      | nil => exact .refl _
      | @cons x y z hadj _ ih =>
        exact (SimpleGraph.Adj.reachable
          (show (H.induce (T : Set V)).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩ from hadj)).trans ih
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨w, Finset.mem_union_left A₂ hw1⟩⟩ }
    have hto_w : ∀ z : ((A₁ ∪ A₂ : Finset V) : Set V),
        (H.induce ((A₁ ∪ A₂ : Finset V) : Set V)).Reachable z
          ⟨w, Finset.mem_union_left A₂ hw1⟩ := by
      intro z
      rcases Finset.mem_union.mp z.2 with hz1 | hz2
      · exact hlift Finset.subset_union_left ⟨z.1, hz1⟩ ⟨w, hw1⟩ (h1.preconnected _ _)
      · exact hlift Finset.subset_union_right ⟨z.1, hz2⟩ ⟨w, hw2⟩ (h2.preconnected _ _)
    exact (hto_w x).trans (hto_w y).symm
  have hconn_union_edge : ∀ {A₁ A₂ : Finset V},
      (H.induce (A₁ : Set V)).Connected → (H.induce (A₂ : Set V)).Connected →
      ∀ {u v : V}, u ∈ A₁ → v ∈ A₂ → H.Adj u v →
      (H.induce ((A₁ ∪ A₂ : Finset V) : Set V)).Connected := by
    intro A₁ A₂ h1 h2 u v hu hv hadj
    have hlift : ∀ {S T : Finset V} (hST : S ⊆ T) (a b : (S : Set V)),
        (H.induce (S : Set V)).Reachable a b →
        (H.induce (T : Set V)).Reachable ⟨a.1, hST a.2⟩ ⟨b.1, hST b.2⟩ := by
      intro S T hST a b hr
      rcases hr with ⟨w⟩
      induction w with
      | nil => exact .refl _
      | @cons x y z hadj' _ ih =>
        exact (SimpleGraph.Adj.reachable
          (show (H.induce (T : Set V)).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩ from hadj')).trans ih
    have huv : (H.induce ((A₁ ∪ A₂ : Finset V) : Set V)).Reachable
        ⟨u, Finset.mem_union_left A₂ hu⟩ ⟨v, Finset.mem_union_right A₁ hv⟩ :=
      SimpleGraph.Adj.reachable hadj
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨u, Finset.mem_union_left A₂ hu⟩⟩ }
    have hto_u : ∀ z : ((A₁ ∪ A₂ : Finset V) : Set V),
        (H.induce ((A₁ ∪ A₂ : Finset V) : Set V)).Reachable z
          ⟨u, Finset.mem_union_left A₂ hu⟩ := by
      intro z
      rcases Finset.mem_union.mp z.2 with hz1 | hz2
      · exact hlift Finset.subset_union_left ⟨z.1, hz1⟩ ⟨u, hu⟩ (h1.preconnected _ _)
      · exact (hlift Finset.subset_union_right ⟨z.1, hz2⟩ ⟨v, hv⟩ (h2.preconnected _ _)).trans
          huv.symm
    exact (hto_u x).trans (hto_u y).symm
  -- Key Claim 2a: overlapping `IsSmallSep` sets have `IsSmallSep` union.
  have hunion_overlap : ∀ {A₁ A₂ : Finset V},
      IsSmallSep H A₁ → IsSmallSep H A₂ → (A₁ ∩ A₂).Nonempty → IsSmallSep H (A₁ ∪ A₂) := by
    intro A₁ A₂ h1 h2 hint
    have hext_sub : extNb H (A₁ ∪ A₂) ⊆ (extNb H A₁ \ A₂) ∪ (extNb H A₂ \ A₁) := by
      intro v hv
      obtain ⟨_, hvnot, u, hu, hadj⟩ := Finset.mem_filter.mp hv
      have hv1 : v ∉ A₁ := fun h ↦ hvnot (Finset.mem_union_left A₂ h)
      have hv2 : v ∉ A₂ := fun h ↦ hvnot (Finset.mem_union_right A₁ h)
      rcases Finset.mem_union.mp hu with hu1 | hu2
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, u, hu1, hadj⟩, hv2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, u, hu2, hadj⟩, hv1⟩)
    by_cases hcard_le : ((extNb H A₁ \ A₂) ∪ (extNb H A₂ \ A₁)).card ≤ 1
    · have h1lt := hsmall_lt A₁ h1
      have h2lt := hsmall_lt A₂ h2
      have hcard_u : (A₁ ∪ A₂).card ≤ A₁.card + A₂.card := Finset.card_union_le A₁ A₂
      exact ⟨h1.1.mono Finset.subset_union_left, hconn_union_inter h1.2.1 h2.2.1 hint,
        by omega, (Finset.card_le_card hext_sub).trans hcard_le⟩
    · -- Both `extNb H A₁ \ A₂` and `extNb H A₂ \ A₁` are distinct singletons, so `A₁ ∩ A₂` has
      -- no `H`-edge to `A₁ \ A₂`, forcing `A₁ ⊆ A₂` and `A₂ ⊆ A₁`!
      have hK1_le : (extNb H A₁ \ A₂).card ≤ 1 :=
        (Finset.card_le_card Finset.sdiff_subset).trans h1.2.2.2
      have hK2_le : (extNb H A₂ \ A₁).card ≤ 1 :=
        (Finset.card_le_card Finset.sdiff_subset).trans h2.2.2.2
      have hcard_u2 : ((extNb H A₁ \ A₂) ∪ (extNb H A₂ \ A₁)).card ≤
          (extNb H A₁ \ A₂).card + (extNb H A₂ \ A₁).card := Finset.card_union_le _ _
      have hne1 : (extNb H A₁ \ A₂).Nonempty := Finset.card_pos.mp (by omega)
      have hne2 : (extNb H A₂ \ A₁).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k₁, hk₁⟩ := hne1
      obtain ⟨k₂, hk₂⟩ := hne2
      have hk1_eq : extNb H A₁ = {k₁} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(Finset.mem_sdiff.mp hk₁).1, fun y hy ↦
          Finset.card_le_one.mp h1.2.2.2 y hy k₁ (Finset.mem_sdiff.mp hk₁).1⟩
      have hk2_eq : extNb H A₂ = {k₂} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(Finset.mem_sdiff.mp hk₂).1, fun y hy ↦
          Finset.card_le_one.mp h2.2.2.2 y hy k₂ (Finset.mem_sdiff.mp hk₂).1⟩
      have hk12 : k₁ ≠ k₂ := by
        intro hEq
        subst hEq
        have hsub1 : (extNb H A₁ \ A₂) ∪ (extNb H A₂ \ A₁) ⊆ {k₁} := by
          intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hk1_eq ▸ (Finset.mem_sdiff.mp h).1
          · exact hk2_eq ▸ (Finset.mem_sdiff.mp h).1
        have := (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
        omega
      have hno_escape : ∀ u ∈ A₁ ∩ A₂, ∀ v, H.Adj u v → v ∈ A₁ ∩ A₂ := by
        intro u hu v hadj
        obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
        have hv1 : v ∈ A₁ ∨ v = k₁ := by
          by_cases h : v ∈ A₁
          · exact Or.inl h
          · right
            exact Finset.mem_singleton.mp (hk1_eq ▸ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, u, hu1, hadj⟩)
        have hv2 : v ∈ A₂ ∨ v = k₂ := by
          by_cases h : v ∈ A₂
          · exact Or.inl h
          · right
            exact Finset.mem_singleton.mp (hk2_eq ▸ Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, u, hu2, hadj⟩)
        rcases hv1 with h1' | rfl
        · rcases hv2 with h2' | rfl
          · exact Finset.mem_inter.mpr ⟨h1', h2'⟩
          · exact absurd h1' (Finset.mem_sdiff.mp hk₂).2
        · rcases hv2 with h2' | hEq
          · exact absurd h2' (Finset.mem_sdiff.mp hk₁).2
          · exact absurd hEq hk12
      obtain ⟨w, hw⟩ := hint
      have hA1_sub : A₁ ⊆ A₂ := by
        intro x hx
        have hwalk := (h1.2.1.preconnected ⟨w, (Finset.mem_inter.mp hw).1⟩ ⟨x, hx⟩).some
        have hstay : ∀ {p q : (A₁ : Set V)}, (H.induce (A₁ : Set V)).Walk p q →
            p.1 ∈ A₁ ∩ A₂ → q.1 ∈ A₁ ∩ A₂ := by
          intro p q wk
          induction wk with
          | nil => exact id
          | @cons a b _ hadj _ ih => intro ha; exact ih (hno_escape a.1 ha b.1 hadj)
        exact (Finset.mem_inter.mp (hstay hwalk hw)).2
      have hEqU : A₁ ∪ A₂ = A₂ := Finset.union_eq_right.mpr hA1_sub
      rwa [hEqU]
  -- Let `ℳ` be the inclusion-maximal `IsSmallSep H` sets.
  let ℳ : Finset (Finset V) := Finset.univ.filter fun A ↦
    IsSmallSep H A ∧ ∀ A' : Finset V, IsSmallSep H A' → A ⊆ A' → A' = A
  have hex_max : ∀ A : Finset V, IsSmallSep H A → ∃ M ∈ ℳ, A ⊆ M := by
    intro A hA
    let cand : Finset (Finset V) := Finset.univ.filter fun M ↦ IsSmallSep H M ∧ A ⊆ M
    have hcand_ne : cand.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, subset_rfl⟩⟩
    obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cand Finset.card hcand_ne
    obtain ⟨_, hM_sep, hAM⟩ := Finset.mem_filter.mp hM_mem
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_sep, fun A' hA' hMA' ↦ ?_⟩, hAM⟩
    have hA'_cand : A' ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA', hAM.trans hMA'⟩
    have hcard_le : A'.card ≤ M.card := hM_max A' hA'_cand
    exact (Finset.eq_of_subset_of_card_le hMA' hcard_le).symm
  -- Members of `ℳ` are pairwise disjoint.
  have hM_disj : (ℳ : Set (Finset V)).PairwiseDisjoint id := by
    intro A₁ hA₁ A₂ hA₂ hne
    change Disjoint A₁ A₂
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hA₁).2
    have h2 := (Finset.mem_filter.mp hA₂).2
    have hu := hunion_overlap h1.1 h2.1 ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    have h1u : A₁ ∪ A₂ = A₁ := h1.2 (A₁ ∪ A₂) hu Finset.subset_union_left
    have h2u : A₁ ∪ A₂ = A₂ := h2.2 (A₁ ∪ A₂) hu Finset.subset_union_right
    exact hne (h1u.symm.trans h2u)
  -- Define `U := ⋃_{A ∈ ℳ} A` and `B := Uᶜ`.
  let U : Finset V := ℳ.biUnion id
  let B : Finset V := Uᶜ
  -- For every `A ∈ ℳ`, `extNb H A ⊆ B`.
  have hM_ext_B : ∀ A ∈ ℳ, extNb H A ⊆ B := by
    intro A hA k hk
    rw [Finset.mem_compl]
    intro hkU
    obtain ⟨A₂, hA₂, hkA₂⟩ := Finset.mem_biUnion.mp hkU
    have hA_spec := (Finset.mem_filter.mp hA).2
    have hA₂_spec := (Finset.mem_filter.mp hA₂).2
    have hne : A ≠ A₂ := fun hEq ↦ (Finset.mem_filter.mp hk).2.1 (hEq ▸ hkA₂)
    have hdisj : Disjoint A A₂ := hM_disj hA hA₂ hne
    obtain ⟨_, _, u, huA, hadj⟩ := Finset.mem_filter.mp hk
    have hu_not : u ∉ A₂ := Finset.disjoint_left.mp hdisj huA
    have hu_ext2 : u ∈ extNb H A₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hu_not, k, hkA₂, hadj.symm⟩
    have hk_eq : extNb H A = {k} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hk, fun y hy ↦ Finset.card_le_one.mp hA_spec.1.2.2.2 y hy k hk⟩
    have hu_eq : extNb H A₂ = {u} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hu_ext2, fun y hy ↦ Finset.card_le_one.mp hA₂_spec.1.2.2.2 y hy u hu_ext2⟩
    have hext_empty : extNb H (A ∪ A₂) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨_, hvnot, w, hw, hadj'⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hw with hw1 | hw2
      · have hv1 : v ∈ extNb H A := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h ↦ hvnot (Finset.mem_union_left A₂ h), w, hw1, hadj'⟩
        rw [hk_eq, Finset.mem_singleton] at hv1
        exact hvnot (Finset.mem_union_right A (hv1 ▸ hkA₂))
      · have hv2 : v ∈ extNb H A₂ := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h ↦ hvnot (Finset.mem_union_right A h), w, hw2, hadj'⟩
        rw [hu_eq, Finset.mem_singleton] at hv2
        exact hvnot (Finset.mem_union_left A₂ (hv2 ▸ huA))
    have h1lt := hsmall_lt A hA_spec.1
    have h2lt := hsmall_lt A₂ hA₂_spec.1
    have hu_sep : IsSmallSep H (A ∪ A₂) :=
      ⟨hA_spec.1.1.mono Finset.subset_union_left,
        hconn_union_edge hA_spec.1.2.1 hA₂_spec.1.2.1 huA hkA₂ hadj,
        by have := Finset.card_union_le A A₂; omega,
        by rw [hext_empty]; simp⟩
    have hEq := hA_spec.2 (A ∪ A₂) hu_sep Finset.subset_union_left
    exact hu_not (by
      have : A₂ ⊆ A := hEq ▸ Finset.subset_union_right
      exact absurd (this hkA₂) (Finset.mem_filter.mp hk).2.1)
  -- Size bound on `U`: `∑ |cutX A| ≤ 2 * |X|`, so `|U| ≤ (2 * (Δ + 1) / ε) * |X| < |V| / 3`.
  have hsum_cutX : ∑ A ∈ ℳ, (cutX A).card ≤ 2 * X.card := by
    have hdc : ∑ A ∈ ℳ, (cutX A).card =
        ∑ e ∈ X, ∑ A ∈ ℳ, if e ∈ cutX A then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩, fun h ↦ h.2⟩
    rw [hdc]
    calc ∑ e ∈ X, ∑ A ∈ ℳ, (if e ∈ cutX A then 1 else 0)
        ≤ ∑ _e ∈ X, 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          induction e using Sym2.ind with
          | _ x y =>
            have hle : (ℳ.filter fun A ↦ s(x, y) ∈ cutX A).card ≤ 2 := by
              by_contra hgt
              push Not at hgt
              obtain ⟨A₁, hA₁, A₂, hA₂, h12⟩ := Finset.one_lt_card.mp
                (show 1 < (ℳ.filter fun A ↦ s(x, y) ∈ cutX A).card by omega)
              obtain ⟨A₃, hA₃, h3not⟩ : ∃ A₃ ∈ ℳ.filter (fun A ↦ s(x, y) ∈ cutX A),
                  A₃ ≠ A₁ ∧ A₃ ≠ A₂ := by
                have hcard_sdiff : ((ℳ.filter fun A ↦ s(x, y) ∈ cutX A) \ {A₁, A₂}).card ≥ 1 := by
                  have hsub2 : ({A₁, A₂} : Finset (Finset V)) ⊆
                      ℳ.filter (fun A ↦ s(x, y) ∈ cutX A) := by
                    intro z hz
                    rcases Finset.mem_insert.mp hz with rfl | hz'
                    · exact hA₁
                    · exact Finset.mem_singleton.mp hz' ▸ hA₂
                  rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair h12]; omega
                obtain ⟨A₃, hA₃⟩ := Finset.card_pos.mp hcard_sdiff
                obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hA₃
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                exact ⟨A₃, hmem, hnot⟩
              have hmem_xy : ∀ A ∈ ℳ.filter (fun A ↦ s(x, y) ∈ cutX A), x ∈ A ∨ y ∈ A := by
                intro A hA
                obtain ⟨_, u, huA, v, _, hEq⟩ :=
                  Finset.mem_filter.mp (Finset.mem_filter.mp hA).2
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl huA
                · exact Or.inr huA
              have h1m := (Finset.mem_filter.mp hA₁).1
              have h2m := (Finset.mem_filter.mp hA₂).1
              have h3m := (Finset.mem_filter.mp hA₃).1
              rcases hmem_xy A₁ hA₁ with hx1 | hy1 <;>
                rcases hmem_xy A₂ hA₂ with hx2 | hy2 <;>
                rcases hmem_xy A₃ hA₃ with hx3 | hy3
              · exact Finset.disjoint_left.mp (hM_disj h1m h2m h12) hx1 hx2
              · exact Finset.disjoint_left.mp (hM_disj h1m h2m h12) hx1 hx2
              · exact Finset.disjoint_left.mp (hM_disj h1m h3m h3not.1.symm) hx1 hx3
              · exact Finset.disjoint_left.mp (hM_disj h2m h3m h3not.2.symm) hy2 hy3
              · exact Finset.disjoint_left.mp (hM_disj h2m h3m h3not.2.symm) hx2 hx3
              · exact Finset.disjoint_left.mp (hM_disj h1m h3m h3not.1.symm) hy1 hy3
              · exact Finset.disjoint_left.mp (hM_disj h1m h2m h12) hy1 hy2
              · exact Finset.disjoint_left.mp (hM_disj h1m h2m h12) hy1 hy2
            exact hle
      _ = X.card * 2 := by simp
      _ = 2 * X.card := mul_comm _ _
  have hU_bound : (U.card : ℝ) ≤ (2 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ) := by
    have hU_eq : U.card = ∑ A ∈ ℳ, A.card := Finset.card_biUnion hM_disj
    rw [hU_eq, Nat.cast_sum]
    calc ∑ A ∈ ℳ, (A.card : ℝ)
        ≤ ∑ A ∈ ℳ, (((Δ : ℝ) + 1) / ε) * ((cutX A).card : ℝ) :=
          Finset.sum_le_sum fun A hA ↦ hsmall_bound A (Finset.mem_filter.mp hA).2.1
      _ = (((Δ : ℝ) + 1) / ε) * ∑ A ∈ ℳ, ((cutX A).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (((Δ : ℝ) + 1) / ε) * (2 * (X.card : ℝ)) := by
          have hcast : (∑ A ∈ ℳ, ((cutX A).card : ℝ)) ≤ 2 * (X.card : ℝ) := by
            exact_mod_cast hsum_cutX
          exact mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = (2 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ) := by ring
  have h3U_lt : 3 * U.card < Fintype.card V := by
    have : 3 * (U.card : ℝ) < (Fintype.card V : ℝ) := by
      have : 3 * ((2 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ)) =
          (6 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ) := by ring
      linarith
    exact_mod_cast this
  have hB_card3 : 3 ≤ B.card := by
    have hsum : U.card + B.card = Fintype.card V := Finset.card_add_card_compl U
    omega
  -- Key Claim 3: `H.induce B` is `2`-vertex-connected!
  have hB_2conn : (H.induce (B : Set V)).IsVertexConnected 2 := by
    rw [SimpleGraph.isVertexConnected_iff]
    refine ⟨?_, ?_⟩
    · rw [ENat.card_eq_coe_fintype_card]
      have hcardB : Fintype.card (B : Set V) = B.card := Fintype.card_coe B
      rw [hcardB]
      exact_mod_cast hB_card3
    intro s hs
    have hs_sub : s.Subsingleton :=
      Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_add_one hs)
    let K₀ : Finset V := B.filter fun v ↦ ∃ hv : v ∈ B, (⟨v, hv⟩ : (B : Set V)) ∈ s
    have hK₀_card : K₀.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      obtain ⟨hxB, hx'⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyB, hy'⟩ := (Finset.mem_filter.mp hy).2
      exact congrArg Subtype.val (hs_sub hx' hy')
    have hK₀_iff : ∀ (v : V) (hv : v ∈ B), v ∈ K₀ ↔ (⟨v, hv⟩ : (B : Set V)) ∈ s := by
      intro v hv
      simp only [K₀, Finset.mem_filter, hv, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨trivial, h⟩⟩
    by_contra hnotconn
    rw [SimpleGraph.Preconnected] at hnotconn
    push Not at hnotconn
    obtain ⟨x, y, hxy⟩ := hnotconn
    let H' := (H.induce (B : Set V)).induce sᶜ
    let comp : (sᶜ : Set (B : Set V)) → Finset V := fun z ↦
      B.filter fun w ↦ ∃ (hw : w ∈ B) (hws : (⟨w, hw⟩ : (B : Set V)) ∈ sᶜ),
        H'.Reachable z ⟨⟨w, hw⟩, hws⟩
    let D₁ : Finset V := comp x
    let D₂ : Finset V := comp y
    have hD_sub : ∀ z, comp z ⊆ B := fun _ ↦ Finset.filter_subset _ _
    have hD_self : ∀ z, z.1.1 ∈ comp z := fun z ↦
      Finset.mem_filter.mpr ⟨z.1.2, z.1.2, z.2, .refl z⟩
    have hD_disj : Disjoint D₁ D₂ := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      obtain ⟨hwB, hws, hr1⟩ := (Finset.mem_filter.mp hw1).2
      obtain ⟨_, _, hr2⟩ := (Finset.mem_filter.mp hw2).2
      exact hxy (hr1.trans hr2.symm)
    -- Attach each `A ∈ ℳ` whose `extNb H A` is a nonempty subset of `D` to form `D⁺`.
    let attach : Finset V → Finset V := fun D ↦
      D ∪ (ℳ.filter fun A ↦ (extNb H A).Nonempty ∧ extNb H A ⊆ D).biUnion id
    have hattach_disj : Disjoint (attach D₁) (attach D₂) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_union.mp hw1 with h1 | h1 <;>
        rcases Finset.mem_union.mp hw2 with h2 | h2
      · exact Finset.disjoint_left.mp hD_disj h1 h2
      · obtain ⟨A, hA, hwA⟩ := Finset.mem_biUnion.mp h2
        have hwU : w ∈ U := Finset.mem_biUnion.mpr ⟨A, (Finset.mem_filter.mp hA).1, hwA⟩
        exact (Finset.mem_compl.mp (hD_sub x h1)) hwU
      · obtain ⟨A, hA, hwA⟩ := Finset.mem_biUnion.mp h1
        have hwU : w ∈ U := Finset.mem_biUnion.mpr ⟨A, (Finset.mem_filter.mp hA).1, hwA⟩
        exact (Finset.mem_compl.mp (hD_sub y h2)) hwU
      · obtain ⟨A₁, hA₁, hwA₁⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨A₂, hA₂, hwA₂⟩ := Finset.mem_biUnion.mp h2
        have hA₁m := (Finset.mem_filter.mp hA₁).1
        have hA₂m := (Finset.mem_filter.mp hA₂).1
        have hEq : A₁ = A₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hM_disj hA₁m hA₂m hne) hwA₁ hwA₂
        subst hEq
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hA₁).2.1
        exact Finset.disjoint_left.mp hD_disj
          ((Finset.mem_filter.mp hA₁).2.2 hk) ((Finset.mem_filter.mp hA₂).2.2 hk)
    -- At least one of `attach D₁`, `attach D₂` has size `≤ |V| / 2`.
    have hcard_sum : (attach D₁).card + (attach D₂).card ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hattach_disj]
      exact Finset.card_le_univ _
    have hex_small : ∃ z : (sᶜ : Set (B : Set V)), 2 * (attach (comp z)).card ≤ Fintype.card V := by
      by_cases h : 2 * (attach D₁).card ≤ Fintype.card V
      · exact ⟨x, h⟩
      · exact ⟨y, by dsimp only [D₁, D₂] at h hcard_sum ⊢; omega⟩
    obtain ⟨z₀, hz₀_size⟩ := hex_small
    let D := comp z₀
    let Dp := attach D
    -- `Dp` satisfies `IsSmallSep H Dp`!
    have hDp_conn : (H.induce (Dp : Set V)).Connected := by
      have hz₀_Dp : z₀.1.1 ∈ Dp := Finset.mem_union_left _ (hD_self z₀)
      refine { preconnected := fun p q ↦ ?_, nonempty := ⟨⟨z₀.1.1, hz₀_Dp⟩⟩ }
      have hreach_z₀ : ∀ p : (Dp : Set V),
          (H.induce (Dp : Set V)).Reachable ⟨z₀.1.1, hz₀_Dp⟩ p := by
        intro p
        have hD_reach : ∀ (w : V) (hw : w ∈ D), (H.induce (Dp : Set V)).Reachable ⟨z₀.1.1, hz₀_Dp⟩
            ⟨w, Finset.mem_union_left _ hw⟩ := by
          intro w hw
          obtain ⟨hwB, hws, hr⟩ := (Finset.mem_filter.mp hw).2
          have hmap : ∀ {a b : (sᶜ : Set (B : Set V))} (hrr : H'.Reachable a b) (haD : a.1.1 ∈ D),
              (H.induce (Dp : Set V)).Reachable
                ⟨a.1.1, Finset.mem_union_left _ haD⟩
                ⟨b.1.1, Finset.mem_union_left _
                  (by
                    obtain ⟨_, _, hra⟩ := (Finset.mem_filter.mp haD).2
                    exact Finset.mem_filter.mpr ⟨b.1.2, b.1.2, b.2, hra.trans hrr⟩)⟩ := by
            intro a b hrr
            rcases hrr with ⟨wk⟩
            induction wk with
            | nil => intro _; exact .refl _
            | @cons u v c hadj wk' ih =>
              intro huD
              have hvD : v.1.1 ∈ D := by
                obtain ⟨_, _, hru⟩ := (Finset.mem_filter.mp huD).2
                exact Finset.mem_filter.mpr ⟨v.1.2, v.1.2, v.2, hru.trans hadj.reachable⟩
              exact (SimpleGraph.Adj.reachable
                (show (H.induce (Dp : Set V)).Adj ⟨u.1.1, _⟩ ⟨v.1.1, _⟩ from hadj)).trans (ih hvD)
          exact hmap hr (hD_self z₀)
        rcases Finset.mem_union.mp p.2 with hpD | hpA
        · exact hD_reach p.1 hpD
        · obtain ⟨A, hA, hp_in_A⟩ := Finset.mem_biUnion.mp hpA
          obtain ⟨hAm, ⟨k, hk⟩, hsubD⟩ := Finset.mem_filter.mp hA
          obtain ⟨_, _, u, huA, hadj⟩ := Finset.mem_filter.mp hk
          have hA_sub_Dp : A ⊆ Dp := Finset.Subset.trans
            (Finset.subset_biUnion_of_mem id hA) Finset.subset_union_right
          have hkD : k ∈ D := hsubD hk
          have h1 := hD_reach k hkD
          have h2 : (H.induce (Dp : Set V)).Reachable
              ⟨k, Finset.mem_union_left _ hkD⟩ ⟨u, hA_sub_Dp huA⟩ :=
            SimpleGraph.Adj.reachable hadj.symm
          have hAconn := (Finset.mem_filter.mp hAm).2.1.2.1
          have h3 : (H.induce (Dp : Set V)).Reachable ⟨u, hA_sub_Dp huA⟩ p := by
            have hr := hAconn.preconnected ⟨u, huA⟩ ⟨p.1, hp_in_A⟩
            have hlift : ∀ {a b : (A : Set V)}, (H.induce (A : Set V)).Reachable a b →
                (H.induce (Dp : Set V)).Reachable ⟨a.1, hA_sub_Dp a.2⟩ ⟨b.1, hA_sub_Dp b.2⟩ := by
              intro a b hr'
              rcases hr' with ⟨w'⟩
              induction w' with
              | nil => exact .refl _
              | @cons x y z hadj' _ ih =>
                exact (SimpleGraph.Adj.reachable
                  (show (H.induce (Dp : Set V)).Adj ⟨x.1, hA_sub_Dp x.2⟩
                    ⟨y.1, hA_sub_Dp y.2⟩ from hadj')).trans ih
            exact hlift hr
          exact (h1.trans h2).trans h3
      exact (hreach_z₀ p).symm.trans (hreach_z₀ q)
    have hDp_ext : extNb H Dp ⊆ K₀ := by
      intro v hv
      obtain ⟨_, hv_not, u, hu_Dp, hadj⟩ := Finset.mem_filter.mp hv
      rcases Finset.mem_union.mp hu_Dp with huD | huA
      · by_cases hvB : v ∈ B
        · by_cases hvK : v ∈ K₀
          · exact hvK
          · exfalso
            have hvs : (⟨v, hvB⟩ : (B : Set V)) ∈ sᶜ := fun h ↦ hvK ((hK₀_iff v hvB).mpr h)
            obtain ⟨huB, hus, hru⟩ := (Finset.mem_filter.mp huD).2
            have hadj' : H'.Adj ⟨⟨u, huB⟩, hus⟩ ⟨⟨v, hvB⟩, hvs⟩ := hadj
            have hvD : v ∈ D := Finset.mem_filter.mpr ⟨hvB, hvB, hvs, hru.trans hadj'.reachable⟩
            exact hv_not (Finset.mem_union_left _ hvD)
        · exfalso
          have hvU : v ∈ U := by
            by_contra hnotU
            exact hvB (Finset.mem_compl.mpr hnotU)
          obtain ⟨A, hAm, hvA⟩ := Finset.mem_biUnion.mp hvU
          have hu_notA : u ∉ A := fun h ↦
            (Finset.mem_compl.mp (hD_sub z₀ huD)) (Finset.mem_biUnion.mpr ⟨A, hAm, h⟩)
          have hu_extA : u ∈ extNb H A := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hu_notA, v, hvA, hadj.symm⟩
          have hA_card1 := (Finset.mem_filter.mp hAm).2.1.2.2.2
          have hext_eq : extNb H A = {u} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hu_extA, fun w hw ↦ Finset.card_le_one.mp hA_card1 w hw u hu_extA⟩
          have hA_filt : A ∈ ℳ.filter fun A' ↦ (extNb H A').Nonempty ∧ extNb H A' ⊆ D :=
            Finset.mem_filter.mpr ⟨hAm, ⟨u, hu_extA⟩,
              by rw [hext_eq]; exact Finset.singleton_subset_iff.mpr huD⟩
          exact hv_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hA_filt, hvA⟩))
      · exfalso
        obtain ⟨A, hA, huA⟩ := Finset.mem_biUnion.mp huA
        obtain ⟨_, _, hsubD⟩ := Finset.mem_filter.mp hA
        have hv_notA : v ∉ A := fun h ↦
          hv_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hA, h⟩))
        have hv_ext : v ∈ extNb H A := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hv_notA, u, huA, hadj⟩
        exact hv_not (Finset.mem_union_left _ (hsubD hv_ext))
    have hDp_sep : IsSmallSep H Dp :=
      ⟨⟨z₀.1.1, Finset.mem_union_left _ (hD_self z₀)⟩, hDp_conn, hz₀_size,
        (Finset.card_le_card hDp_ext).trans hK₀_card⟩
    obtain ⟨M, hMm, hDpM⟩ := hex_max Dp hDp_sep
    have hz₀_U : z₀.1.1 ∈ U :=
      Finset.mem_biUnion.mpr ⟨M, hMm, hDpM (Finset.mem_union_left _ (hD_self z₀))⟩
    exact (Finset.mem_compl.mp z₀.1.2) hz₀_U
  -- Finally, define `Xhat` by adding all `G`-edges incident to `U = Bᶜ`.
  let Xhat : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e ∈ X ∨ ∃ u ∈ U, u ∈ e
  have hXXhat : X ⊆ Xhat := fun e he ↦ Finset.mem_filter.mpr ⟨hX he, Or.inl he⟩
  have hXhat_sub : Xhat ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hXhat_card : (Xhat.card : ℝ) ≤ c * (X.card : ℝ) + 0 := by
    have hsub_u : Xhat ⊆ X ∪ U.biUnion (fun u ↦ G.incidenceFinset u) := by
      intro e he
      obtain ⟨heG, heX | ⟨u, huU, hue⟩⟩ := Finset.mem_filter.mp he
      · exact Finset.mem_union_left _ heX
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, huU, SimpleGraph.mem_incidenceFinset.mpr ⟨SimpleGraph.mem_edgeFinset.mp heG, hue⟩⟩)
    have hcard_inc : (U.biUnion (fun u ↦ G.incidenceFinset u)).card ≤ Δ * U.card := by
      calc (U.biUnion (fun u ↦ G.incidenceFinset u)).card
          ≤ ∑ u ∈ U, (G.incidenceFinset u).card := Finset.card_biUnion_le
        _ = ∑ u ∈ U, G.degree u := Finset.sum_congr rfl fun u _ ↦
            SimpleGraph.card_incidenceFinset_eq_degree G u
        _ ≤ ∑ _u ∈ U, Δ := Finset.sum_le_sum fun u _ ↦ hdeg u
        _ = U.card * Δ := by simp
        _ = Δ * U.card := mul_comm _ _
    have hnat : Xhat.card ≤ X.card + Δ * U.card :=
      (Finset.card_le_card hsub_u).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left hcard_inc X.card))
    have hreal : (Xhat.card : ℝ) ≤ (X.card : ℝ) + (Δ : ℝ) * (U.card : ℝ) := by exact_mod_cast hnat
    have hΔU : (Δ : ℝ) * (U.card : ℝ) ≤
        (Δ : ℝ) * ((2 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hU_bound (Nat.cast_nonneg Δ)
    have hcoeff : (Δ : ℝ) * (2 * ((Δ : ℝ) + 1) / ε) ≤ 6 * ((Δ : ℝ) + 1) ^ 2 / ε := by
      rw [← mul_div_assoc]
      have : (Δ : ℝ) * (2 * ((Δ : ℝ) + 1)) ≤ 6 * ((Δ : ℝ) + 1) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_right this hε.le
    have hstep : (Δ : ℝ) * ((2 * ((Δ : ℝ) + 1) / ε) * (X.card : ℝ)) ≤
        (6 * ((Δ : ℝ) + 1) ^ 2 / ε) * (X.card : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
    dsimp only [c]
    linarith
  refine ⟨Xhat, hXXhat, hXhat_sub, hXhat_card,
    leavesEmptyOrTwoConnected_iff.mpr (Or.inr ⟨B, Finset.card_pos.mp (by omega), ?_, ?_⟩)⟩
  · -- `((G.deleteEdges Xhat).induce B)` equals `H.induce B`!
    have hEqG : (G.deleteEdges (Xhat : Set (Sym2 V))).induce (B : Set V) =
        H.induce (B : Set V) := by
      ext ⟨u, hu⟩ ⟨v, hv⟩
      simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Finset.mem_coe, Xhat, H,
        Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨hadj, hnot⟩
        exact ⟨hadj, fun hXmem ↦ hnot ⟨hadj, Or.inl hXmem⟩⟩
      · rintro ⟨hadj, hnotX⟩
        refine ⟨hadj, fun ⟨_, h⟩ ↦ ?_⟩
        rcases h with hXmem | ⟨w, hwU, hwe⟩
        · exact hnotX hXmem
        · rcases Sym2.mem_iff.mp hwe with rfl | rfl
          · exact (Finset.mem_compl.mp hu) hwU
          · exact (Finset.mem_compl.mp hv) hwU
    rw [hEqG]
    exact hB_2conn
  · intro u v hadj
    have hdel := SimpleGraph.deleteEdges_adj.mp hadj
    have hnot : s(u, v) ∉ Xhat := hdel.2
    have huB : u ∈ B := by
      rw [Finset.mem_compl]
      intro huU
      exact hnot (Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hdel.1, Or.inr ⟨u, huU, Sym2.mem_mk_left u v⟩⟩)
    have hvB : v ∈ B := by
      rw [Finset.mem_compl]
      intro hvU
      exact hnot (Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hdel.1, Or.inr ⟨v, hvU, Sym2.mem_mk_right u v⟩⟩)
    exact ⟨huB, hvB⟩

/-- **Lemma 4.4 (`lem:expanderKeyProperty`, repaired)**: Every family `(G_n)` of uniformly
bounded-degree `2`-connected expander graphs is `c`-closed for some constant `c > 0`. -/
theorem lem_expanderKeyProperty {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) {Δ : ℕ}
    (h2 : ∀ n, (G n).IsVertexConnected 2)
    (hdeg : HasBoundedDegree G Δ)
    (hexp : IsExpanderFamily G) :
    ∃ c : ℝ, IsCClosedFamily G c := by
  obtain ⟨ε, hε, hεG⟩ := isExpanderFamily_iff.mp hexp
  have hdeg' := hasBoundedDegree_iff.mp hdeg
  refine ⟨1 + 6 * ((Δ : ℝ) + 1) ^ 2 / ε, isCClosedFamily_iff.mpr ⟨by positivity, h2, fun n ↦ ?_⟩⟩
  exact isClosedWithSlack_of_boundedDegree_expander (G n) (h2 n) (hdeg' n) hε (hεG n)

/-! ### Lemma 4.5: Robustness of `c`-Closed Families Under Sublinear Edge Deletion -/

/-- **Lemma 4.5 (`lem:expandersRobust`)**: Let `(G_n)` be a `c`-closed family of `2`-connected
graphs, `k : ℕ → ℕ` be sublinear, and for each `n` let `Shat_n ⊆ E(G_n)` satisfy
`|Shat_n| ≤ c * k(|E(G_n)|)` and leave a `2`-connected residual subgraph `G'_n` on `B_n ⊆ V(G_n)`
covering all remaining edges. Then `(G'_n)` is weakly `c`-closed. -/
theorem lem_expandersRobust {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) {c : ℝ} (hG : IsCClosedFamily G c)
    {k : ℕ → ℕ} (hk : IsSublinear k)
    (Shat : ∀ n, Finset (Sym2 (V n)))
    (hShat_sub : ∀ n, let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel _
      Shat n ⊆ (G n).edgeFinset)
    (hShat_card : ∀ n, let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel _
      ((Shat n).card : ℝ) ≤ c * (k ((G n).edgeFinset.card) : ℝ))
    (B : ∀ n, Finset (V n))
    (hB_2conn : ∀ n,
      (((G n).deleteEdges (Shat n : Set (Sym2 (V n)))).induce (B n : Set (V n))).IsVertexConnected
        2)
    (hB_cov : ∀ n (u v : V n),
      ((G n).deleteEdges (Shat n : Set (Sym2 (V n)))).Adj u v → u ∈ B n ∧ v ∈ B n) :
    IsWeaklyCClosedFamily
      (fun n ↦ ((G n).deleteEdges (Shat n : Set (Sym2 (V n)))).induce (B n : Set (V n))) c := by
  classical
  obtain ⟨hc_pos, _, hclosed⟩ := isCClosedFamily_iff.mp hG
  -- Pick `M₀` such that for all `m ≥ M₀`, `c * k(m) ≤ m / 2`.
  have hε₀ : (0 : ℝ) < 1 / (2 * c) := by positivity
  obtain ⟨M₀, hM₀⟩ := (isSublinear_iff k).mp hk (1 / (2 * c)) hε₀
  let C : ℕ := max 1 (Nat.ceil (c ^ 2))
  let f : ℕ → ℕ := fun m' ↦ C * (Finset.Icc 0 (max M₀ (2 * m'))).sup k
  have hf_sub : IsSublinear f := by
    rw [isSublinear_iff]
    intro ε hε
    have hC_pos : (0 : ℝ) < (C : ℝ) := by
      have : 1 ≤ C := le_max_left 1 _
      exact_mod_cast (show 0 < C by omega)
    obtain ⟨N₁, hN₁⟩ := (isSublinear_iff k).mp hk (ε / (4 * (C : ℝ))) (by positivity)
    let B₁ : ℕ := (Finset.Icc 0 N₁).sup k
    refine ⟨max M₀ (Nat.ceil (2 * (C : ℝ) * (B₁ : ℝ) / ε) + 1), fun m' hm' ↦ ?_⟩
    have hm'_M₀ : M₀ ≤ m' := le_trans (le_max_left _ _) hm'
    have hm'_B : (Nat.ceil (2 * (C : ℝ) * (B₁ : ℝ) / ε) + 1 : ℕ) ≤ m' :=
      le_trans (le_max_right _ _) hm'
    have hmax_eq : max M₀ (2 * m') = 2 * m' := max_eq_right (by omega)
    have hsup_le : (C : ℝ) * (((Finset.Icc 0 (2 * m')).sup k : ℕ) : ℝ) ≤ ε * (m' : ℝ) := by
      have hsup_bound : ∀ t ∈ Finset.Icc 0 (2 * m'), (C : ℝ) * (k t : ℝ) ≤ ε * (m' : ℝ) := by
        intro t ht
        have ht_le : t ≤ 2 * m' := (Finset.mem_Icc.mp ht).2
        by_cases hts : t ≤ N₁
        · have hkt : k t ≤ B₁ := Finset.le_sup (f := k) (Finset.mem_Icc.mpr ⟨Nat.zero_le t, hts⟩)
          have hkt_r : (k t : ℝ) ≤ (B₁ : ℝ) := Nat.cast_le.mpr hkt
          have h1 : 2 * (C : ℝ) * (B₁ : ℝ) / ε ≤ (m' : ℝ) := by
            have hceil := Nat.le_ceil (2 * (C : ℝ) * (B₁ : ℝ) / ε)
            have hm'r : (Nat.ceil (2 * (C : ℝ) * (B₁ : ℝ) / ε) : ℝ) ≤ (m' : ℝ) := by
              exact_mod_cast (show Nat.ceil (2 * (C : ℝ) * (B₁ : ℝ) / ε) ≤ m' by omega)
            exact hceil.trans hm'r
          have h2 : 2 * (C : ℝ) * (B₁ : ℝ) ≤ (m' : ℝ) * ε := (div_le_iff₀ hε).mp h1
          have h3 : (C : ℝ) * (k t : ℝ) ≤ (C : ℝ) * (B₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hkt_r hC_pos.le
          have h4 : 0 ≤ (C : ℝ) * (B₁ : ℝ) := by positivity
          linarith
        · have ht_ge : N₁ ≤ t := by omega
          have hkt := hN₁ t ht_ge
          have htr : (t : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast ht_le
          have h1 : (C : ℝ) * (k t : ℝ) ≤ (C : ℝ) * ((ε / (4 * (C : ℝ))) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hkt hC_pos.le
          have h2 : (C : ℝ) * ((ε / (4 * (C : ℝ))) * (t : ℝ)) = (ε / 4) * (t : ℝ) := by
            field_simp
          nlinarith
      by_cases hne : (Finset.Icc 0 (2 * m')).Nonempty
      · obtain ⟨t₀, ht₀, ht₀_max⟩ := Finset.exists_max_image (Finset.Icc 0 (2 * m')) k hne
        have hsup_eq : (Finset.Icc 0 (2 * m')).sup k ≤ k t₀ :=
          Finset.sup_le fun t ht ↦ ht₀_max t ht
        have hsup_r : (((Finset.Icc 0 (2 * m')).sup k : ℕ) : ℝ) ≤ (k t₀ : ℝ) :=
          Nat.cast_le.mpr hsup_eq
        exact (mul_le_mul_of_nonneg_left hsup_r hC_pos.le).trans (hsup_bound t₀ ht₀)
      · exact absurd ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩ hne
    dsimp only [f]
    rw [hmax_eq, Nat.cast_mul]
    exact hsup_le
  refine isWeaklyCClosedFamily_iff.mpr ⟨hc_pos, hB_2conn, f, hf_sub, fun n ↦ ?_⟩
  rw [isClosedWithSlack_iff]
  dsimp only
  let G' := ((G n).deleteEdges (Shat n : Set (Sym2 (V n)))).induce (B n : Set (V n))
  let _ : DecidableEq (B n : Set (V n)) := Classical.decEq _
  let _ : DecidableRel G'.Adj := Classical.decRel G'.Adj
  -- Natural injection of `E(G')` onto `E(G_n) \ Shat_n`.
  let mapE : Sym2 (B n : Set (V n)) → Sym2 (V n) := Sym2.map Subtype.val
  have hmapE_inj : Function.Injective mapE := Sym2.map.injective Subtype.val_injective
  have hmapE_mem : ∀ e : Sym2 (B n : Set (V n)),
      e ∈ G'.edgeFinset ↔ mapE e ∈ (G n).edgeFinset \ Shat n := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset]
      simp only [mapE, Sym2.map_mk, G', SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj,
        SimpleGraph.deleteEdges_adj, Finset.mem_coe]
  have hE'_card : G'.edgeFinset.card = ((G n).edgeFinset \ Shat n).card := by
    refine Finset.card_bij (fun e _ ↦ mapE e) (fun e he ↦ (hmapE_mem e).mp he)
      (fun _ _ _ _ h ↦ hmapE_inj h) ?_
    intro e' he'
    induction e' using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at he'
      have hadj : ((G n).deleteEdges (Shat n : Set (Sym2 (V n)))).Adj u v :=
        SimpleGraph.deleteEdges_adj.mpr he'
      obtain ⟨hu, hv⟩ := hB_cov n u v hadj
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), (hmapE_mem _).mpr (Finset.mem_sdiff.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.deleteEdges_adj.mp hadj).1,
          (SimpleGraph.deleteEdges_adj.mp hadj).2⟩), rfl⟩
  have hm_le : (G n).edgeFinset.card ≤ max M₀ (2 * G'.edgeFinset.card) := by
    by_cases hsmall : (G n).edgeFinset.card ≤ M₀
    · exact hsmall.trans (le_max_left _ _)
    · have hge : M₀ ≤ (G n).edgeFinset.card := by omega
      have hkm := hM₀ (G n).edgeFinset.card hge
      have hShat_half : ((Shat n).card : ℝ) ≤ ((G n).edgeFinset.card : ℝ) / 2 := by
        have h1 := hShat_card n
        have h2 : c * (k (G n).edgeFinset.card : ℝ) ≤
            c * ((1 / (2 * c)) * ((G n).edgeFinset.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hkm hc_pos.le
        have h3 : c * ((1 / (2 * c)) * ((G n).edgeFinset.card : ℝ)) =
            ((G n).edgeFinset.card : ℝ) / 2 := by field_simp
        linarith
      have hShat_nat : 2 * (Shat n).card ≤ (G n).edgeFinset.card := by
        have : 2 * ((Shat n).card : ℝ) ≤ ((G n).edgeFinset.card : ℝ) := by linarith
        exact_mod_cast this
      have hdiff : G'.edgeFinset.card = (G n).edgeFinset.card - (Shat n).card := by
        rw [hE'_card, Finset.card_sdiff_of_subset (hShat_sub n)]
      exact (show (G n).edgeFinset.card ≤ 2 * G'.edgeFinset.card by omega).trans (le_max_right _ _)
  intro X hX
  let X' : Finset (Sym2 (V n)) := X.image mapE ∪ Shat n
  have hX'_sub : X' ⊆ (G n).edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with himg | hsh
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp himg
      exact (Finset.mem_sdiff.mp ((hmapE_mem e₀).mp (hX he₀))).1
    · exact hShat_sub n hsh
  obtain ⟨X'hat, hX'sub, hX'hat_sub, hX'hat_card, hleaves⟩ :=
    (isClosedWithSlack_iff.mp (hclosed n)) X' hX'_sub
  let Xhat : Finset (Sym2 (B n : Set (V n))) := G'.edgeFinset.filter fun e ↦ mapE e ∈ X'hat
  have hX_sub_Xhat : X ⊆ Xhat := fun e he ↦ Finset.mem_filter.mpr
    ⟨hX he, hX'sub (Finset.mem_union_left _ (Finset.mem_image_of_mem mapE he))⟩
  have hXhat_sub : Xhat ⊆ G'.edgeFinset := Finset.filter_subset _ _
  have hXhat_card : (Xhat.card : ℝ) ≤ c * (X.card : ℝ) + (f G'.edgeFinset.card : ℝ) := by
    have hXhat_le_X'hat : Xhat.card ≤ X'hat.card :=
      Finset.card_le_card_of_injOn mapE (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ hmapE_inj h)
    have hX'_le : X'.card ≤ X.card + (Shat n).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)
    have hstep1 : (Xhat.card : ℝ) ≤ c * (X.card : ℝ) + c * ((Shat n).card : ℝ) := by
      have h1 : (Xhat.card : ℝ) ≤ (X'hat.card : ℝ) := Nat.cast_le.mpr hXhat_le_X'hat
      have h2 : (X'.card : ℝ) ≤ (X.card : ℝ) + ((Shat n).card : ℝ) := by exact_mod_cast hX'_le
      have h3 : c * (X'.card : ℝ) ≤ c * ((X.card : ℝ) + ((Shat n).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hc_pos.le
      linarith
    have hstep2 : c * ((Shat n).card : ℝ) ≤ (f G'.edgeFinset.card : ℝ) := by
      have h1 : c * ((Shat n).card : ℝ) ≤ c ^ 2 * (k ((G n).edgeFinset.card) : ℝ) := by
        have := mul_le_mul_of_nonneg_left (hShat_card n) hc_pos.le
        linarith
      have h2 : c ^ 2 ≤ (C : ℝ) :=
        (Nat.le_ceil (c ^ 2)).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have h3 : k ((G n).edgeFinset.card) ≤
          (Finset.Icc 0 (max M₀ (2 * G'.edgeFinset.card))).sup k :=
        Finset.le_sup (f := k) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hm_le⟩)
      have h3r : (k ((G n).edgeFinset.card) : ℝ) ≤
          (((Finset.Icc 0 (max M₀ (2 * G'.edgeFinset.card))).sup k : ℕ) : ℝ) :=
        Nat.cast_le.mpr h3
      dsimp only [f]
      rw [Nat.cast_mul]
      exact h1.trans (mul_le_mul h2 h3r (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    linarith
  refine ⟨Xhat, hX_sub_Xhat, hXhat_sub, hXhat_card, leavesEmptyOrTwoConnected_iff.mpr ?_⟩
  rcases leavesEmptyOrTwoConnected_iff.mp hleaves with hemp | ⟨B₂, hB₂_ne, hB₂_2conn, hB₂_cov⟩
  · left
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨heG', henot⟩ := Finset.mem_sdiff.mp he
    have hnotX'hat : mapE e ∉ X'hat := fun hm ↦ henot (Finset.mem_filter.mpr ⟨heG', hm⟩)
    have hnotmem := Finset.eq_empty_iff_forall_notMem.mp hemp (mapE e)
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at hnotmem
    exact hnotmem ⟨SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp ((hmapE_mem e).mp heG')).1,
      hnotX'hat⟩
  · -- Note `B₂ ⊆ B n` because `G_n \ X'hat` is `2`-connected (so every vertex of `B₂` has an
    -- incident edge in `G_n \ X'hat ⊆ G_n \ Shat_n`, hence lies in `B n`).
    have hB₂_sub : B₂ ⊆ B n := by
      intro u hu
      have hcard3 : 3 ≤ B₂.card := by
        have h := (SimpleGraph.isVertexConnected_iff.mp hB₂_2conn).1
        have hcardB₂ : Fintype.card (B₂ : Set (V n)) = B₂.card := Fintype.card_coe B₂
        rw [ENat.card_eq_coe_fintype_card, hcardB₂] at h
        exact_mod_cast h
      obtain ⟨v, hv, hne⟩ : ∃ v ∈ B₂, v ≠ u := by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < B₂.card)
        by_cases hau : a = u
        · exact ⟨b, hb, fun hbu ↦ hab (hau.trans hbu.symm)⟩
        · exact ⟨a, ha, hau⟩
      have hconn := (SimpleGraph.isVertexConnected_iff.mp hB₂_2conn).2 (s := ∅) (by simp)
      have hwalk := (hconn ⟨⟨u, hu⟩, by simp⟩ ⟨⟨v, hv⟩, by simp⟩).some
      cases hwalk with
      | nil => exact absurd rfl hne
      | @cons _ w _ hadj _ =>
        have hdel := SimpleGraph.deleteEdges_adj.mp hadj
        have hadjS : ((G n).deleteEdges (Shat n : Set (Sym2 (V n)))).Adj u w.1.1 :=
          SimpleGraph.deleteEdges_adj.mpr
            ⟨hdel.1, fun hsh ↦ hdel.2 (hX'sub (Finset.mem_union_right _ hsh))⟩
        exact (hB_cov n u w.1.1 hadjS).1
    let B' : Finset (B n : Set (V n)) := Finset.univ.filter fun x ↦ x.1 ∈ B₂
    have hB'_ne : B'.Nonempty := by
      obtain ⟨u, hu⟩ := hB₂_ne
      exact ⟨⟨u, hB₂_sub hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    refine Or.inr ⟨B', hB'_ne, ?_, ?_⟩
    · let eiso : (((G n).deleteEdges (X'hat : Set (Sym2 (V n)))).induce (B₂ : Set (V n))) ≃g
          ((G'.deleteEdges (Xhat : Set (Sym2 (B n : Set (V n))))).induce (B' : Set _)) :=
        { toFun := fun x ↦ ⟨⟨x.1, hB₂_sub x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun y ↦ ⟨y.1.1, (Finset.mem_filter.mp y.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro x y
            change ((G'.deleteEdges (Xhat : Set (Sym2 (B n : Set (V n))))).Adj
                ⟨x.1, hB₂_sub x.2⟩ ⟨y.1, hB₂_sub y.2⟩) ↔
              (((G n).deleteEdges (X'hat : Set (Sym2 (V n)))).Adj x.1 y.1)
            rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]
            constructor
            · rintro ⟨hG', hnotXhat⟩
              have hdelS : ((G n).deleteEdges (Shat n : Set (Sym2 (V n)))).Adj x.1 y.1 := hG'
              have hadj := (SimpleGraph.deleteEdges_adj.mp hdelS).1
              refine ⟨hadj, fun hX' ↦ hnotXhat ?_⟩
              exact Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hG', hX'⟩
            · rintro ⟨hadj, hnotX'⟩
              have hnotS : s(x.1, y.1) ∉ (Shat n : Set (Sym2 (V n))) := fun hsh ↦
                hnotX' (hX'sub (Finset.mem_union_right _ hsh))
              have hG' : G'.Adj ⟨x.1, hB₂_sub x.2⟩ ⟨y.1, hB₂_sub y.2⟩ :=
                SimpleGraph.deleteEdges_adj.mpr ⟨hadj, hnotS⟩
              refine ⟨hG', fun hXhat ↦ hnotX' (Finset.mem_filter.mp hXhat).2⟩ }
      exact isVertexConnected_of_iso eiso hB₂_2conn
    · intro u v hadj
      have hdel := SimpleGraph.deleteEdges_adj.mp hadj
      have hdelG := SimpleGraph.deleteEdges_adj.mp hdel.1
      have hadj' : ((G n).deleteEdges (X'hat : Set (Sym2 (V n)))).Adj u.1 v.1 :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hdelG.1, fun hX' ↦
          hdel.2 (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hdel.1, hX'⟩)⟩
      obtain ⟨hu, hv⟩ := hB₂_cov u.1 v.1 hadj'
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩

end Papers.arxiv_2407_09097
