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

/-!
# Section 3.1 (`lem:par_mim_net_correct` Part 1): Mimicking-Network Replacement Correctness

This module formalizes Part 1 of `Lemma lem:par_mim_net_correct` (`main.tex:822-825`) of
`arXiv:2407.00237`: replacing a 3-clique-sum leaf `L` in a directed amalgamation `dirAmalg G₁ L`
by any parity mimicking network `L'` preserves all `HasParityPath` queries between vertices outside
the interior of `L`.

## Main results

* `Papers.arxiv_2407_00237.hasParityPath_replace_mimicking`: `lem:par_mim_net_correct` Part 1.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

/-! ### 2. `lem:par_mim_net_correct` (`main.tex:822-838`): Replacement, Planarity, and Treewidth -/

section MimickingCorrectness

variable {V₁ V₂ V₂' : Type*}

private lemma dirAmalg_segment_pure {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {x y : Quotient (amalgSetoid f₁ f₂)} {Q : List (Quotient (amalgSetoid f₁ f₂))}
    (hQ : (dirAmalg G₁ G₂ f₁ f₂).IsDipath x y Q)
    (hno_int : ∀ z ∈ Q, (∃ i : Fin 3, amalgInl f₁ f₂ (f₁ i) = z) → z = x ∨ z = y) :
    (∃ (x₁ y₁ : V₁) (Q₁ : List V₁), G₁.IsDipath x₁ y₁ Q₁ ∧ Q = Q₁.map (amalgInl f₁ f₂)) ∨
    (∃ (x₂ y₂ : V₂) (Q₂ : List V₂), G₂.IsDipath x₂ y₂ Q₂ ∧ Q = Q₂.map (amalgInr f₁ f₂)) := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  have hinjR := SimpleGraph.amalgInr_injective hf₁ hf₂
  -- Helper: if a chain `l` has all non-last vertices strictly on left (or right), lift the chain.
  have hliftL : ∀ (l : List (Quotient (amalgSetoid f₁ f₂))) (a : V₁),
      l.head? = some (amalgInl f₁ f₂ a) → l.Nodup →
      (∀ z ∈ l, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) → z = amalgInl f₁ f₂ a ∨ l.getLast? = some z) →
      (l.length ≤ 1 ∨ (∀ i, amalgInl f₁ f₂ (f₁ i) ≠ amalgInl f₁ f₂ a)) →
      l.IsChain (dirAmalg G₁ G₂ f₁ f₂).Adj →
      ∃ Q₁ : List V₁, Q₁.head? = some a ∧ Q₁.Nodup ∧ Q₁.IsChain G₁.Adj ∧
        l = Q₁.map (amalgInl f₁ f₂) := by
    intro l
    induction l with
    | nil => intro _ hh; simp at hh
    | cons u us ih =>
      intro a hh hnd hint hstrict hch
      have hu : u = amalgInl f₁ f₂ a := Option.some.inj hh
      subst u
      cases us with
      | nil => exact ⟨[a], rfl, List.nodup_singleton a, List.isChain_singleton a, rfl⟩
      | cons v vs =>
        have hstep := List.isChain_cons_cons.mp hch
        have ha_notT : ∀ i, amalgInl f₁ f₂ (f₁ i) ≠ amalgInl f₁ f₂ a := by
          intro i heq
          rcases hstrict with hle | hne
          · simp at hle
          · exact hne i heq
        -- Since `a ∉ range f₁`, the arc `amalgInl a → v` MUST come from `G₁`!
        have hadjL : ∃ b : V₁, G₁.Adj a b ∧ amalgInl f₁ f₂ b = v := by
          rcases hstep.1 with ⟨p, q, hpq, hp, hq⟩ | ⟨p, q, _, hp, _⟩
          · have hpa : p = a := hinjL hp
            subst hpa
            exact ⟨q, hpq, hq⟩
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
            right
            intro i heq
            have hmem : amalgInl f₁ f₂ b ∈ amalgInl f₁ f₂ a :: amalgInl f₁ f₂ b :: w :: ws :=
              by simp
            rcases hint _ hmem ⟨i, heq⟩ with hba | hlast
            · exact hnd'.1 (by simp [hba])
            · have hb_in : amalgInl f₁ f₂ b ∈ w :: ws := List.mem_of_getLast? (by simpa using hlast)
              exact (List.nodup_cons.mp hnd'.2).1 hb_in
        have hint' : ∀ z ∈ amalgInl f₁ f₂ b :: vs, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) →
            z = amalgInl f₁ f₂ b ∨ (amalgInl f₁ f₂ b :: vs).getLast? = some z := by
          intro z hz hT
          rcases hint z (List.mem_cons_of_mem _ hz) hT with rfl | hlast
          · exact absurd hz hnd'.1
          · right; simpa using hlast
        obtain ⟨Q₁, hQhead, hQnd, hQch, hQeq⟩ := ih b rfl hnd'.2 hint' hstrict' hstep.2
        have ha_notQ : a ∉ Q₁ := by
          intro hm
          apply hnd'.1
          rw [hQeq]
          exact List.mem_map_of_mem hm
        refine ⟨a :: Q₁, rfl, List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, ?_, by simp [hQeq]⟩
        cases Q₁ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead
          subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩
  have hliftR : ∀ (l : List (Quotient (amalgSetoid f₁ f₂))) (a : V₂),
      l.head? = some (amalgInr f₁ f₂ a) → l.Nodup →
      (∀ z ∈ l, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) → z = amalgInr f₁ f₂ a ∨ l.getLast? = some z) →
      (l.length ≤ 1 ∨ (∀ i, amalgInr f₁ f₂ (f₂ i) ≠ amalgInr f₁ f₂ a)) →
      l.IsChain (dirAmalg G₁ G₂ f₁ f₂).Adj →
      ∃ Q₂ : List V₂, Q₂.head? = some a ∧ Q₂.Nodup ∧ Q₂.IsChain G₂.Adj ∧
        l = Q₂.map (amalgInr f₁ f₂) := by
    intro l
    induction l with
    | nil => intro _ hh; simp at hh
    | cons u us ih =>
      intro a hh hnd hint hstrict hch
      have hu : u = amalgInr f₁ f₂ a := Option.some.inj hh
      subst u
      cases us with
      | nil => exact ⟨[a], rfl, List.nodup_singleton a, List.isChain_singleton a, rfl⟩
      | cons v vs =>
        have hstep := List.isChain_cons_cons.mp hch
        have ha_notT : ∀ i, amalgInr f₁ f₂ (f₂ i) ≠ amalgInr f₁ f₂ a := by
          intro i heq
          rcases hstrict with hle | hne
          · simp at hle
          · exact hne i heq
        have hadjR : ∃ b : V₂, G₂.Adj a b ∧ amalgInr f₁ f₂ b = v := by
          rcases hstep.1 with ⟨p, q, _, hp, _⟩ | ⟨p, q, hpq, hp, hq⟩
          · exfalso
            obtain ⟨i, _, hi⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp hp
            exact ha_notT i (by rw [hi])
          · have hpa : p = a := hinjR hp
            subst hpa
            exact ⟨q, hpq, hq⟩
        obtain ⟨b, hab, rfl⟩ := hadjR
        have hnd' := List.nodup_cons.mp hnd
        have hstrict' : (amalgInr f₁ f₂ b :: vs).length ≤ 1 ∨
            ∀ i, amalgInr f₁ f₂ (f₂ i) ≠ amalgInr f₁ f₂ b := by
          cases vs with
          | nil => exact Or.inl (by simp)
          | cons w ws =>
            right
            intro i heq
            have hT : ∃ i, amalgInl f₁ f₂ (f₁ i) = amalgInr f₁ f₂ b :=
              ⟨i, (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i).trans heq⟩
            rcases hint _ (by simp) hT with hba | hlast
            · exact hnd'.1 (by simp [hba])
            · have hb_in : amalgInr f₁ f₂ b ∈ w :: ws :=
                List.mem_of_getLast? (by simpa using hlast)
              exact (List.nodup_cons.mp hnd'.2).1 hb_in
        have hint' : ∀ z ∈ amalgInr f₁ f₂ b :: vs, (∃ i, amalgInl f₁ f₂ (f₁ i) = z) →
            z = amalgInr f₁ f₂ b ∨ (amalgInr f₁ f₂ b :: vs).getLast? = some z := by
          intro z hz hT
          rcases hint z (List.mem_cons_of_mem _ hz) hT with rfl | hlast
          · exact absurd hz hnd'.1
          · right; simpa using hlast
        obtain ⟨Q₂, hQhead, hQnd, hQch, hQeq⟩ := ih b rfl hnd'.2 hint' hstrict' hstep.2
        have ha_notQ : a ∉ Q₂ := by
          intro hm
          apply hnd'.1
          rw [hQeq]
          exact List.mem_map_of_mem hm
        refine ⟨a :: Q₂, rfl, List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, ?_, by simp [hQeq]⟩
        cases Q₂ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead
          subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩
  -- Now examine the first edge of `Q`.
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
        right
        intro i heq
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
    · obtain ⟨Q₁, hQhead, hQnd, hQch, hQeq⟩ := hliftL (amalgInl f₁ f₂ b :: vs) b rfl hnd.2
        hint_v hstrict_v hstep.2
      have ha_notQ : a ∉ Q₁ := fun hm ↦ hnd.1 (by rw [hQeq]; exact List.mem_map_of_mem hm)
      have hQ1_ne : Q₁ ≠ [] := by intro h; simp [h] at hQhead
      set y₁ := Q₁.getLast hQ1_ne
      have hy1 : amalgInl f₁ f₂ y₁ = y := by
        have hl := hQ.2.2.1
        have hl' : (Q₁.map (amalgInl f₁ f₂)).getLast? = some y := by rw [← hQeq]; simpa using hl
        rw [List.getLast?_map, List.getLast?_eq_some_getLast hQ1_ne] at hl'
        exact Option.some.inj hl'
      refine Or.inl ⟨a, y₁, a :: Q₁, ⟨List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, rfl, ?_, ?_⟩,
        by simp [hQeq]⟩
      · cases Q₁ with
        | nil => exact absurd rfl hQ1_ne
        | cons c cs => simp [y₁, List.getLast?_eq_some_getLast]
      · cases Q₁ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead; subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩
    · obtain ⟨Q₂, hQhead, hQnd, hQch, hQeq⟩ := hliftR (amalgInr f₁ f₂ b :: vs) b rfl hnd.2
        hint_v
        (by
          rcases hstrict_v with h | h
          · exact Or.inl h
          · exact Or.inr (fun i hi ↦
              h i ((SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i).trans hi)))
        hstep.2
      have ha_notQ : a ∉ Q₂ := fun hm ↦ hnd.1 (by rw [hQeq]; exact List.mem_map_of_mem hm)
      have hQ2_ne : Q₂ ≠ [] := by intro h; simp [h] at hQhead
      set y₂ := Q₂.getLast hQ2_ne
      refine Or.inr ⟨a, y₂, a :: Q₂, ⟨List.nodup_cons.mpr ⟨ha_notQ, hQnd⟩, rfl, ?_, ?_⟩,
        by simp [hQeq]⟩
      · cases Q₂ with
        | nil => exact absurd rfl hQ2_ne
        | cons c cs => simp [y₂, List.getLast?_eq_some_getLast]
      · cases Q₂ with
        | nil => simp at hQhead
        | cons c cs =>
          have hcb : c = b := Option.some.inj hQhead; subst hcb
          exact List.isChain_cons_cons.mpr ⟨hab, hQch⟩

/-- Helper: map a dipath in `G₁` into `dirAmalg G₁ G₂ f₁ f₂`. -/
private lemma isDipath_amalgInl {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {s t : V₁} {P : List V₁} (hP : G₁.IsDipath s t P) :
    (dirAmalg G₁ G₂ f₁ f₂).IsDipath
      (amalgInl f₁ f₂ s) (amalgInl f₁ f₂ t) (P.map (amalgInl f₁ f₂)) :=
  isDipath_map (amalgInl f₁ f₂) (SimpleGraph.amalgInl_injective hf₁ hf₂)
    (fun _ _ h ↦ Or.inl ⟨_, _, h, rfl, rfl⟩) hP

/-- Helper: map a dipath in `G₂` into `dirAmalg G₁ G₂ f₁ f₂`. -/
private lemma isDipath_amalgInr {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {s t : V₂} {P : List V₂} (hP : G₂.IsDipath s t P) :
    (dirAmalg G₁ G₂ f₁ f₂).IsDipath
      (amalgInr f₁ f₂ s) (amalgInr f₁ f₂ t) (P.map (amalgInr f₁ f₂)) :=
  isDipath_map (amalgInr f₁ f₂) (SimpleGraph.amalgInr_injective hf₁ hf₂)
    (fun _ _ h ↦ Or.inr ⟨_, _, h, rfl, rfl⟩) hP

/-- Helper: any dipath in `dirAmalg G₁ G₂ f₁ f₂` between `amalgInl s` and `amalgInl t` whose
internal vertices avoid the separator `T` lifts wholly into `G₁` whenever `s ∉ range f₁` or
`t ∉ range f₁`. -/
private lemma dirAmalg_segment_left_of_not_both_term {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    {s t : V₁} {Q : List (Quotient (amalgSetoid f₁ f₂))}
    (hQ : (dirAmalg G₁ G₂ f₁ f₂).IsDipath (amalgInl f₁ f₂ s) (amalgInl f₁ f₂ t) Q)
    (hno_int : ∀ z ∈ Q, (∃ i : Fin 3, amalgInl f₁ f₂ (f₁ i) = z) →
      z = amalgInl f₁ f₂ s ∨ z = amalgInl f₁ f₂ t)
    (hnot : (∀ i, f₁ i ≠ s) ∨ (∀ i, f₁ i ≠ t)) :
    ∃ Q₁ : List V₁, G₁.IsDipath s t Q₁ ∧ Q = Q₁.map (amalgInl f₁ f₂) := by
  have hinjL := SimpleGraph.amalgInl_injective hf₁ hf₂
  rcases dirAmalg_segment_pure hf₁ hf₂ hQ hno_int with
    ⟨x₁, y₁, Q₁, hQ₁, hQeq⟩ | ⟨x₂, y₂, Q₂, hQ₂, hQeq⟩
  · have hx : x₁ = s := by
      have := hQ.2.1
      rw [hQeq, List.head?_map, hQ₁.2.1] at this
      exact hinjL (Option.some.inj this)
    have hy : y₁ = t := by
      have := hQ.2.2.1
      rw [hQeq, List.getLast?_map, hQ₁.2.2.1] at this
      exact hinjL (Option.some.inj this)
    subst hx; subst hy
    exact ⟨Q₁, hQ₁, hQeq⟩
  · exfalso
    rcases hnot with hs | ht
    · have := hQ.2.1
      rw [hQeq, List.head?_map, hQ₂.2.1] at this
      obtain ⟨i, hi, _⟩ :=
        (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (Option.some.inj this).symm
      exact hs i hi
    · have := hQ.2.2.1
      rw [hQeq, List.getLast?_map, hQ₂.2.2.1] at this
      obtain ⟨i, hi, _⟩ :=
        (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂).mp (Option.some.inj this).symm
      exact ht i hi

/-- One-way transport of `HasParityPath` when replacing `L` by a parity mimicking network `L'`. -/
private lemma hasParityPath_dirAmalg_transport {G₁ : Digraph V₁} {L : Digraph V₂} {L' : Digraph V₂'}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} {f₂' : Fin 3 → V₂'}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (hf₂' : Function.Injective f₂')
    (hmim : IsParityMimickingNetwork L f₂ L' f₂') {s t : V₁} {p : ZMod 2}
    (h : HasParityPath (dirAmalg G₁ L f₁ f₂) (amalgInl f₁ f₂ s) (amalgInl f₁ f₂ t) p) :
    HasParityPath (dirAmalg G₁ L' f₁ f₂') (amalgInl f₁ f₂' s) (amalgInl f₁ f₂' t) p := by
  classical
  obtain ⟨P, hP, hpar⟩ := h
  let inT : Quotient (amalgSetoid f₁ f₂) → Prop := fun z ↦ ∃ i : Fin 3, amalgInl f₁ f₂ (f₁ i) = z
  let hits := P.filter (fun z ↦ decide (inT z))
  have hhits_nd : hits.Nodup := hP.1.filter _
  have hhits_len : hits.length ≤ 3 := by
    have hsub : hits.toFinset ⊆ Finset.univ.image (fun i : Fin 3 ↦ amalgInl f₁ f₂ (f₁ i)) := by
      intro z hz
      simp only [hits, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hz
      obtain ⟨i, rfl⟩ := hz.2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    calc hits.length = hits.toFinset.card := (List.toFinset_card_of_nodup hhits_nd).symm
      _ ≤ (Finset.univ.image (fun i : Fin 3 ↦ amalgInl f₁ f₂ (f₁ i))).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by simp
  have hmem_hits : ∀ z, z ∈ hits ↔ z ∈ P ∧ inT z := by
    intro z; simp [hits]
  -- Helper: any subpath `Q` of `P` whose only hits in `hits` are its endpoints has `hno_int`.
  -- Helper: map any `V₁`-path into `dirAmalg G₁ L' f₁ f₂'`.
  -- Helper: lift a right-only path `Q : amalgInl (f₁ i) → amalgInl (f₁ j)` avoiding `amalgInl (f₁
  -- k)`
  -- to `L'`, staying strictly in `range amalgInr` and avoiding `amalgInl (f₁ k)`!
  have hreplace_dir : ∀ {i j : Fin 3} (hij : i ≠ j) {Q : List (Quotient (amalgSetoid f₁ f₂))},
      (dirAmalg G₁ L f₁ f₂).IsDipath (amalgInl f₁ f₂ (f₁ i)) (amalgInl f₁ f₂ (f₁ j)) Q →
      (∀ z ∈ Q, inT z → z = amalgInl f₁ f₂ (f₁ i) ∨ z = amalgInl f₁ f₂ (f₁ j)) →
      ∃ Q' : List (Quotient (amalgSetoid f₁ f₂')),
        (dirAmalg G₁ L' f₁ f₂').IsDipath (amalgInl f₁ f₂' (f₁ i)) (amalgInl f₁ f₂' (f₁ j)) Q' ∧
        pathParity Q' = pathParity Q ∧
        (∀ z ∈ Q', (∃ x : V₁, amalgInl f₁ f₂' x = z) →
          z = amalgInl f₁ f₂' (f₁ i) ∨ z = amalgInl f₁ f₂' (f₁ j) ∨
          (∃ x ∈ Q, ∃ x' : V₁, amalgInl f₁ f₂ x' = x ∧ amalgInl f₁ f₂' x' = z)) := by
    intro i j hij Q hQ hno
    rcases dirAmalg_segment_pure hf₁ hf₂ hQ hno with ⟨x₁, y₁, Q₁, hQ₁, hQeq⟩ | ⟨x₂, y₂, Q₂, hQ₂,
      hQeq⟩
    · have hx : x₁ = f₁ i := by
        have := hQ.2.1; rw [hQeq, List.head?_map, hQ₁.2.1] at this
        exact SimpleGraph.amalgInl_injective hf₁ hf₂ (Option.some.inj this)
      have hy : y₁ = f₁ j := by
        have := hQ.2.2.1; rw [hQeq, List.getLast?_map, hQ₁.2.2.1] at this
        exact SimpleGraph.amalgInl_injective hf₁ hf₂ (Option.some.inj this)
      subst hx; subst hy
      refine ⟨Q₁.map (amalgInl f₁ f₂'), isDipath_amalgInl hf₁ hf₂' hQ₁,
        by rw [hQeq, pathParity_map, pathParity_map], ?_⟩
      intro z hz _
      obtain ⟨w, hwQ1, rfl⟩ := List.mem_map.mp hz
      exact Or.inr (Or.inr ⟨amalgInl f₁ f₂ w, by rw [hQeq]; exact List.mem_map_of_mem hwQ1,
        w, rfl, rfl⟩)
    · have hx : x₂ = f₂ i := by
        have := hQ.2.1; rw [hQeq, List.head?_map, hQ₂.2.1] at this
        have h1 : amalgInr f₁ f₂ x₂ = amalgInr f₁ f₂ (f₂ i) :=
          (Option.some.inj this).trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i)
        exact SimpleGraph.amalgInr_injective hf₁ hf₂ h1
      have hy : y₂ = f₂ j := by
        have := hQ.2.2.1; rw [hQeq, List.getLast?_map, hQ₂.2.2.1] at this
        have h1 : amalgInr f₁ f₂ y₂ = amalgInr f₁ f₂ (f₂ j) :=
          (Option.some.inj this).trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ j)
        exact SimpleGraph.amalgInr_injective hf₁ hf₂ h1
      subst hx; subst hy
      have hnok : f₂ (thirdFin3 i j) ∉ Q₂ := by
        intro hk
        have hkQ : amalgInl f₁ f₂ (f₁ (thirdFin3 i j)) ∈ Q := by
          rw [hQeq, SimpleGraph.amalgInl_apply_f₁_eq_amalgInr]
          exact List.mem_map_of_mem hk
        rcases hno _ hkQ ⟨thirdFin3 i j, rfl⟩ with h1 | h2
        · exact (thirdFin3_ne hij).1 (hf₁ (SimpleGraph.amalgInl_injective hf₁ hf₂ h1))
        · exact (thirdFin3_ne hij).2 (hf₁ (SimpleGraph.amalgInl_injective hf₁ hf₂ h2))
      have hdirL : pathParity Q₂ ∈ (parityConfigOf L f₂).dir i j := by
        rw [mem_parityConfigOf_dir _ _ hij]
        refine ⟨hij, Q₂, ?_, rfl⟩
        rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hf₂ h).symm)]
        exact ⟨hQ₂, hnok⟩
      rw [← hmim, mem_parityConfigOf_dir _ _ hij] at hdirL
      obtain ⟨_, Q₂', hQ₂', hpar'⟩ := hdirL
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hf₂' h).symm)] at hQ₂'
      have hmap := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂' hQ₂'.1
      rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr,
        ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr] at hmap
      refine ⟨Q₂'.map (amalgInr f₁ f₂'), hmap,
        by rw [pathParity_map, hpar', hQeq, pathParity_map], ?_⟩
      intro z hz ⟨w, hzw⟩
      obtain ⟨q, hqQ, rfl⟩ := List.mem_map.mp hz
      obtain ⟨k, hwk, hqk⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂').mp hzw
      have hk3 : k = i ∨ k = j ∨ k = thirdFin3 i j := by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [thirdFin3_eq_ite]
      rcases hk3 with rfl | rfl | rfl
      · left; rw [← hzw, ← hwk]
      · right; left; rw [← hzw, ← hwk]
      · exact absurd (hqk.symm ▸ hqQ) hQ₂'.2
  -- Case split on `hits`: length 0, 1, 2, or 3!
  cases hhits_eq : hits with
  | nil =>
    have hno_any : ∀ z ∈ P, ¬ inT z := fun z hz hT ↦ by
      have : z ∈ hits := (hmem_hits z).mpr ⟨hz, hT⟩
      rw [hhits_eq] at this; simp at this
    have hs_notT : ∀ i, f₁ i ≠ s := fun i hi ↦
      hno_any _ (isDipath_start_mem hP) ⟨i, by rw [hi]⟩
    obtain ⟨Q₁, hQ₁, hQeq⟩ := dirAmalg_segment_left_of_not_both_term hf₁ hf₂ hP
      (fun z hz hT ↦ absurd hT (hno_any z hz)) (Or.inl hs_notT)
    exact ⟨Q₁.map (amalgInl f₁ f₂'), isDipath_amalgInl hf₁ hf₂' hQ₁,
      by rw [pathParity_map, ← pathParity_map (amalgInl f₁ f₂), ← hQeq, hpar]⟩
  | cons u₁ rest1 =>
    have hu1_mem : u₁ ∈ P ∧ inT u₁ := (hmem_hits u₁).mp (by simp [hhits_eq])
    obtain ⟨i₁, hi1⟩ := hu1_mem.2
    cases rest1 with
    | nil =>
      -- Exactly 1 hit `u₁ = amalgInl (f₁ i₁)`! Split `P` at `u₁`: both halves lift to `G₁`.
      obtain ⟨P₁, P₂, hP₁, hP₂, hPcat, hPdisj, hPmem, hPpar⟩ := isDipath_split_at hP hu1_mem.1
      have honly : ∀ z ∈ P, inT z → z = u₁ := fun z hz hT ↦ by
        have : z ∈ hits := (hmem_hits z).mpr ⟨hz, hT⟩
        rw [hhits_eq] at this; simpa using this
      have hlift_part : ∀ (Q : List (Quotient (amalgSetoid f₁ f₂))) (a b : V₁),
          (dirAmalg G₁ L f₁ f₂).IsDipath (amalgInl f₁ f₂ a) (amalgInl f₁ f₂ b) Q →
          (∀ z ∈ Q, inT z → z = u₁) →
          (amalgInl f₁ f₂ a = u₁ ∨ amalgInl f₁ f₂ b = u₁) →
          ∃ Q₁ : List V₁, G₁.IsDipath a b Q₁ ∧ Q = Q₁.map (amalgInl f₁ f₂) := by
        intro Q a b hQ hQz hab
        by_cases hsame : a = b
        · subst hsame
          cases Q with
          | nil => exact absurd rfl (isDipath_ne_nil hQ)
          | cons q qs =>
            have hq : q = amalgInl f₁ f₂ a := Option.some.inj hQ.2.1; subst hq
            cases qs with
            | nil => exact ⟨[a], isDipath_singleton G₁ a, rfl⟩
            | cons r rs =>
              exfalso
              exact (List.nodup_cons.mp hQ.1).1 (List.mem_of_getLast? (by simpa using hQ.2.2.1))
        · have hnot : (∀ i, f₁ i ≠ a) ∨ (∀ i, f₁ i ≠ b) := by
            rcases hab with ha | hb
            · right; intro i hi
              have h1 : amalgInl f₁ f₂ b = u₁ := hQz _ (isDipath_end_mem hQ) ⟨i, by rw [hi]⟩
              exact hsame (SimpleGraph.amalgInl_injective hf₁ hf₂ (ha.trans h1.symm))
            · left; intro i hi
              have h1 : amalgInl f₁ f₂ a = u₁ := hQz _ (isDipath_start_mem hQ) ⟨i, by rw [hi]⟩
              exact hsame (SimpleGraph.amalgInl_injective hf₁ hf₂ (h1.trans hb.symm))
          exact dirAmalg_segment_left_of_not_both_term hf₁ hf₂ hQ
            (fun z hz hT ↦ by
              have hzu := hQz z hz hT
              rcases hab with ha | hb
              · exact Or.inl (hzu.trans ha.symm)
              · exact Or.inr (hzu.trans hb.symm)) hnot
      obtain ⟨Q₁, hQ₁, hQ1eq⟩ := hlift_part P₁ s (f₁ i₁) (hi1 ▸ hP₁)
        (fun z hz hT ↦ honly z ((hPmem z).mpr (Or.inl hz)) hT) (Or.inr hi1)
      obtain ⟨Q₂, hQ₂, hQ2eq⟩ := hlift_part P₂ (f₁ i₁) t (hi1 ▸ hP₂)
        (fun z hz hT ↦ honly z ((hPmem z).mpr (Or.inr hz)) hT) (Or.inl hi1)
      have hdisj12 : ∀ x, x ∈ Q₁ → x ∈ Q₂ → x = f₁ i₁ := fun x hx1 hx2 ↦ by
        have h1 : amalgInl f₁ f₂ x ∈ P₁ := by rw [hQ1eq]; exact List.mem_map_of_mem hx1
        have h2 : amalgInl f₁ f₂ x ∈ P₂ := by rw [hQ2eq]; exact List.mem_map_of_mem hx2
        exact SimpleGraph.amalgInl_injective hf₁ hf₂ ((hPdisj _ h1 h2).trans hi1.symm)
      have hcat := isDipath_append_of_inter_eq hQ₁ hQ₂ hdisj12
      refine ⟨(Q₁ ++ Q₂.tail).map (amalgInl f₁ f₂'), isDipath_amalgInl hf₁ hf₂' hcat.1, ?_⟩
      rw [pathParity_map, hcat.2, ← pathParity_map (amalgInl f₁ f₂) Q₁,
        ← pathParity_map (amalgInl f₁ f₂) Q₂, ← hQ1eq, ← hQ2eq, ← hPpar, hpar]
    | cons u₂ rest2 =>
      -- `u₁` occurs strictly before `u₂` in `P`!
      have hnd12 : u₁ ≠ u₂ := by
        rw [hhits_eq] at hhits_nd
        exact fun h ↦ (List.nodup_cons.mp hhits_nd).1 (by simp [h])
      have hu2_mem : u₂ ∈ P ∧ inT u₂ := (hmem_hits u₂).mp (by simp [hhits_eq])
      obtain ⟨i₂, hi2⟩ := hu2_mem.2
      have hi12 : i₁ ≠ i₂ := fun h ↦ hnd12 (hi1.symm.trans (by rw [h, hi2]))
      -- Split `P` at `u₁` first; since `u₂` comes after `u₁` in `P.filter`, `u₂ ∈ P₂`!
      obtain ⟨Pa, Prest, hPa, hPrest, hPcat1, hPdisj1, hPmem1, hPpar1⟩ :=
        isDipath_split_at hP hu1_mem.1
      have hhits_split1 : hits = Pa.filter (fun z ↦ decide (inT z)) ++
          Prest.tail.filter (fun z ↦ decide (inT z)) := by
        simp [hits, ← hPcat1, List.filter_append]
      have hPa_only : ∀ z ∈ Pa, inT z → z = u₁ := by
        intro z hz hT
        by_contra hzu1
        -- `z` appears in `Pa.filter` strictly before `u₁` (last element of `Pa`), contradicting
        -- that `u₁` is the first element of `hits`!
        obtain ⟨l₁, l₂, hPa_eq⟩ := List.append_of_mem hz
        have hPa_filt : (Pa.filter (fun z ↦ decide (inT z))).head? = some u₁ := by
          have hhead : hits.head? = some u₁ := by simp [hhits_eq]
          rw [hhits_split1, List.head?_append_of_ne_nil] at hhead
          · exact hhead
          · intro hemp
            have hu1_in : u₁ ∈ Pa.filter (fun z ↦ decide (inT z)) :=
              List.mem_filter.mpr ⟨isDipath_end_mem hPa, decide_eq_true ⟨i₁, hi1⟩⟩
            rw [hemp] at hu1_in; simp at hu1_in
        have hu1_in_l2 : u₁ ∈ l₂ := by
          have hu1_in_Pa := isDipath_end_mem hPa
          rw [hPa_eq] at hu1_in_Pa
          simp only [List.mem_append, List.mem_cons] at hu1_in_Pa
          rcases hu1_in_Pa with h | rfl | h
          · exfalso
            -- `u₁` is last of `Pa`, so `u₁ ∈ l₁` would violate `Pa.Nodup`!
            have hlast := hPa.2.2.1
            rw [hPa_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z l₂)] at hlast
            have hu1_r : u₁ ∈ z :: l₂ := List.mem_of_getLast? hlast
            exact (List.nodup_append.mp (hPa_eq ▸ hPa.1)).2.2 u₁ h u₁ hu1_r rfl
          · exact absurd rfl hzu1
          · exact h
        -- Then `z` precedes `u₁` in `Pa.filter`, so `u₁` cannot be its head (since `Pa.filter` is
        -- `Nodup`)!
        have hfl_ne : ((z :: l₂).filter (fun w ↦ decide (inT w))) =
            z :: l₂.filter (fun w ↦ decide (inT w)) := by
          simp [hT]
        have hpf : Pa.filter (fun w ↦ decide (inT w)) =
            l₁.filter (fun w ↦ decide (inT w)) ++ z :: l₂.filter (fun w ↦ decide (inT w)) := by
          rw [hPa_eq, List.filter_append, hfl_ne]
        have hu1_not_l1 : u₁ ∉ l₁ := by
          intro h
          exact (List.nodup_append.mp (hPa_eq ▸ hPa.1)).2.2
            u₁ h u₁ (List.mem_cons_of_mem z hu1_in_l2) rfl
        cases hl1f : l₁.filter (fun w ↦ decide (inT w)) with
        | nil =>
          rw [hpf, hl1f, List.nil_append] at hPa_filt
          exact hzu1 (Option.some.inj hPa_filt)
        | cons w ws =>
          rw [hpf, hl1f] at hPa_filt
          have hwu1 : w = u₁ := Option.some.inj hPa_filt
          have hw_l1 : w ∈ l₁ := (List.mem_filter.mp (by rw [hl1f]; simp)).1
          exact hu1_not_l1 (hwu1 ▸ hw_l1)
      have hPa_filt_eq : Pa.filter (fun z ↦ decide (inT z)) = [u₁] := by
        have hndPa : (Pa.filter (fun z ↦ decide (inT z))).Nodup := hPa.1.filter _
        have hu1_in : u₁ ∈ Pa.filter (fun z ↦ decide (inT z)) :=
          List.mem_filter.mpr ⟨isDipath_end_mem hPa, decide_eq_true ⟨i₁, hi1⟩⟩
        cases hf_eq : Pa.filter (fun z ↦ decide (inT z)) with
        | nil => rw [hf_eq] at hu1_in; simp at hu1_in
        | cons a as =>
          have hfa : a ∈ Pa.filter (fun z ↦ decide (inT z)) := by rw [hf_eq]; simp
          have ha : a = u₁ :=
            hPa_only a (List.mem_filter.mp hfa).1 (of_decide_eq_true (List.mem_filter.mp hfa).2)
          subst a
          cases as with
          | nil => rfl
          | cons b bs =>
            have hfb : b ∈ Pa.filter (fun z ↦ decide (inT z)) := by rw [hf_eq]; simp
            have hb : b = u₁ :=
              hPa_only b (List.mem_filter.mp hfb).1 (of_decide_eq_true (List.mem_filter.mp hfb).2)
            subst b
            rw [hf_eq] at hndPa
            exact absurd (by simp) (List.nodup_cons.mp hndPa).1
      have hPrest_filt : Prest.tail.filter (fun z ↦ decide (inT z)) = u₂ :: rest2 := by
        rw [hPa_filt_eq] at hhits_split1
        rw [hhits_eq] at hhits_split1
        exact List.cons.inj hhits_split1 |>.2.symm
      have hu2_Prest : u₂ ∈ Prest :=
        List.mem_of_mem_tail (List.mem_filter.mp (by rw [hPrest_filt]; simp)).1
      -- Lift `Pa` into `G₁`!
      have hPa_G1 : ∃ Qa : List V₁, G₁.IsDipath s (f₁ i₁) Qa ∧ Pa = Qa.map (amalgInl f₁ f₂) := by
        by_cases hsf1 : s = f₁ i₁
        · subst hsf1
          cases Pa with
          | nil => exact absurd rfl (isDipath_ne_nil hPa)
          | cons q qs =>
            have hq : q = amalgInl f₁ f₂ (f₁ i₁) := Option.some.inj hPa.2.1; subst hq
            cases qs with
            | nil => exact ⟨[f₁ i₁], isDipath_singleton G₁ (f₁ i₁), rfl⟩
            | cons r rs =>
              exfalso
              exact (List.nodup_cons.mp hPa.1).1
                (List.mem_of_getLast? (by simpa [hi1] using hPa.2.2.1))
        · refine dirAmalg_segment_left_of_not_both_term hf₁ hf₂ (hi1 ▸ hPa)
            (fun z hz hT ↦ Or.inr ((hPa_only z hz hT).trans hi1.symm))
            (Or.inl fun i hi ↦ ?_)
          have hzu := hPa_only _ (isDipath_start_mem hPa) ⟨i, by rw [hi]⟩
          exact hsf1 (SimpleGraph.amalgInl_injective hf₁ hf₂ (hzu.trans hi1.symm))
      obtain ⟨Qa, hQa, hQaeq⟩ := hPa_G1
      -- Split `Prest` at `u₂` into `Pb (u₁ → u₂)` and `Prest2 (u₂ → t)`!
      obtain ⟨Pb, Prest2, hPb, hPrest2, hPcat2, hPdisj2, hPmem2, hPpar2⟩ :=
        isDipath_split_at hPrest hu2_Prest
      have hPb_only : ∀ z ∈ Pb, inT z → z = u₁ ∨ z = u₂ := by
        intro z hz hT
        by_contra hne12
        push Not at hne12
        -- `z` is in `Pb.tail` strictly before `u₂`!
        have hz_tail : z ∈ Prest.tail := by
          have hz_P : z ∈ Prest := (hPmem2 z).mpr (Or.inl hz)
          cases hPr : Prest with
          | nil => rw [hPr] at hz_P; simp at hz_P
          | cons a as =>
            have ha : a = u₁ := Option.some.inj (by simpa [hPr] using hPrest.2.1)
            subst ha
            rcases List.mem_cons.mp (hPr ▸ hz_P) with rfl | hmem
            · exact absurd rfl hne12.1
            · exact hmem
        -- By order in `Pb`: `Pb = l₁ ++ z :: l₂`, `u₂ ∈ l₂` (since `u₂` is last of `Pb` and `z ≠
        -- u₂`).
        obtain ⟨l₁, l₂, hPb_eq⟩ := List.append_of_mem hz
        have hPb_tail_eq : Prest.tail = Pb.tail ++ Prest2.tail := by
          rw [← hPcat2]
          cases hPb_c : Pb with
          | nil => exact absurd hPb_c (isDipath_ne_nil hPb)
          | cons _ _ => rfl
        have hu1_not_Pb_tail : u₁ ∉ Pb.tail := by
          cases hPb_c : Pb with
          | nil => exact absurd hPb_c (isDipath_ne_nil hPb)
          | cons a as =>
            have ha : a = u₁ := Option.some.inj (by simpa [hPb_c] using hPb.2.1)
            subst ha
            exact (List.nodup_cons.mp (hPb_c ▸ hPb.1)).1
        have hfirst_Pb_tail : (Pb.tail.filter (fun w ↦ decide (inT w))).head? = some u₂ := by
          have hhead : (Prest.tail.filter (fun w ↦ decide (inT w))).head? = some u₂ := by
            simp [hPrest_filt]
          rw [hPb_tail_eq, List.filter_append, List.head?_append_of_ne_nil] at hhead
          · exact hhead
          · intro hemp
            have hu2_in_tail : u₂ ∈ Pb.tail := by
              cases hPb_c : Pb with
              | nil => exact absurd hPb_c (isDipath_ne_nil hPb)
              | cons a as =>
                have ha : a = u₁ := Option.some.inj (by simpa [hPb_c] using hPb.2.1)
                subst ha
                have hu2_Pb := isDipath_end_mem hPb
                rw [hPb_c] at hu2_Pb
                exact (List.mem_cons.mp hu2_Pb).resolve_left hnd12.symm
            have : u₂ ∈ Pb.tail.filter (fun w ↦ decide (inT w)) :=
              List.mem_filter.mpr ⟨hu2_in_tail, decide_eq_true ⟨i₂, hi2⟩⟩
            rw [hemp] at this; simp at this
        -- Since `z ≠ u₁`, `l₁ ≠ []`, so `Pb.tail = l₁.tail ++ z :: l₂`!
        have hl1_ne : l₁ ≠ [] := by
          intro h; rw [h, List.nil_append] at hPb_eq
          exact hne12.1 (by simpa [hPb_eq] using hPb.2.1)
        have hPb_tail2 : Pb.tail = l₁.tail ++ z :: l₂ := by
          rw [hPb_eq]; cases l₁ with
          | nil => exact absurd rfl hl1_ne
          | cons _ _ => rfl
        have hu2_not_l1 : u₂ ∉ l₁ := by
          intro h
          have hlast := hPb.2.2.1
          rw [hPb_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z l₂)] at hlast
          exact (List.nodup_append.mp (hPb_eq ▸ hPb.1)).2.2 u₂ h u₂ (List.mem_of_getLast? hlast) rfl
        have hpf : Pb.tail.filter (fun w ↦ decide (inT w)) =
            l₁.tail.filter (fun w ↦ decide (inT w)) ++ z :: l₂.filter (fun w ↦ decide (inT w)) := by
          simp [hPb_tail2, List.filter_append, hT]
        cases hl1f : l₁.tail.filter (fun w ↦ decide (inT w)) with
        | nil =>
          rw [hpf, hl1f, List.nil_append] at hfirst_Pb_tail
          exact hne12.2 (Option.some.inj hfirst_Pb_tail)
        | cons w ws =>
          rw [hpf, hl1f] at hfirst_Pb_tail
          have hwu2 : w = u₂ := Option.some.inj hfirst_Pb_tail
          have hw_l1 : w ∈ l₁ := List.mem_of_mem_tail (List.mem_filter.mp (by rw [hl1f]; simp)).1
          exact hu2_not_l1 (hwu2 ▸ hw_l1)
      have hPb_tail_filt : Pb.tail.filter (fun z ↦ decide (inT z)) = [u₂] := by
        have hndPb : (Pb.tail.filter (fun z ↦ decide (inT z))).Nodup := (hPb.1.tail).filter _
        have hu2_in_tail : u₂ ∈ Pb.tail := by
          cases hPb_c : Pb with
          | nil => exact absurd hPb_c (isDipath_ne_nil hPb)
          | cons a as =>
            have ha : a = u₁ := Option.some.inj (by simpa [hPb_c] using hPb.2.1)
            subst ha
            exact (List.mem_cons.mp (hPb_c ▸ isDipath_end_mem hPb)).resolve_left hnd12.symm
        have hu1_not_tail : u₁ ∉ Pb.tail := by
          cases hPb_c : Pb with
          | nil => exact absurd hPb_c (isDipath_ne_nil hPb)
          | cons a as =>
            have ha : a = u₁ := Option.some.inj (by simpa [hPb_c] using hPb.2.1)
            subst ha
            exact (List.nodup_cons.mp (hPb_c ▸ hPb.1)).1
        have honly2 : ∀ z ∈ Pb.tail, inT z → z = u₂ := fun z hz hT ↦
          (hPb_only z (List.mem_of_mem_tail hz) hT).resolve_left (fun h ↦ hu1_not_tail (h ▸ hz))
        have hu2_f : u₂ ∈ Pb.tail.filter (fun z ↦ decide (inT z)) :=
          List.mem_filter.mpr ⟨hu2_in_tail, decide_eq_true ⟨i₂, hi2⟩⟩
        cases hfe : Pb.tail.filter (fun z ↦ decide (inT z)) with
        | nil => rw [hfe] at hu2_f; simp at hu2_f
        | cons a as =>
          have hfa : a ∈ Pb.tail.filter (fun z ↦ decide (inT z)) := by rw [hfe]; simp
          have ha : a = u₂ :=
            honly2 a (List.mem_filter.mp hfa).1 (of_decide_eq_true (List.mem_filter.mp hfa).2)
          subst a
          cases as with
          | nil => rfl
          | cons b bs =>
            have hfb : b ∈ Pb.tail.filter (fun z ↦ decide (inT z)) := by rw [hfe]; simp
            have hb : b = u₂ :=
              honly2 b (List.mem_filter.mp hfb).1 (of_decide_eq_true (List.mem_filter.mp hfb).2)
            subst b
            rw [hfe] at hndPb
            exact absurd (by simp) (List.nodup_cons.mp hndPb).1
      have hPrest2_filt : Prest2.tail.filter (fun z ↦ decide (inT z)) = rest2 := by
        have hPb_tail_eq : Prest.tail = Pb.tail ++ Prest2.tail := by
          rw [← hPcat2]
          cases hPb_c : Pb with
          | nil => exact absurd hPb_c (isDipath_ne_nil hPb)
          | cons _ _ => rfl
        rw [hPb_tail_eq, List.filter_append, hPb_tail_filt] at hPrest_filt
        exact List.cons.inj hPrest_filt |>.2
      cases rest2 with
      | nil =>
        -- Exactly 2 hits `u₁, u₂`! `Prest2` lifts to `G₁`; `Pb` is replaced via `hreplace_dir`!
        have hPrest2_only : ∀ z ∈ Prest2, inT z → z = u₂ := by
          intro z hz hT
          cases hP2c : Prest2 with
          | nil => rw [hP2c] at hz; simp at hz
          | cons a as =>
            have ha : a = u₂ := Option.some.inj (by simpa [hP2c] using hPrest2.2.1)
            subst ha
            rcases List.mem_cons.mp (hP2c ▸ hz) with rfl | hmem
            · rfl
            · exfalso
              have : z ∈ Prest2.tail.filter (fun w ↦ decide (inT w)) :=
                List.mem_filter.mpr ⟨by simpa [hP2c] using hmem, decide_eq_true hT⟩
              rw [hPrest2_filt] at this; simp at this
        have hPrest2_G1 : ∃ Qc : List V₁, G₁.IsDipath (f₁ i₂) t Qc ∧
            Prest2 = Qc.map (amalgInl f₁ f₂) := by
          by_cases htf2 : t = f₁ i₂
          · subst htf2
            cases Prest2 with
            | nil => exact absurd rfl (isDipath_ne_nil hPrest2)
            | cons q qs =>
              have hq : q = amalgInl f₁ f₂ (f₁ i₂) := Option.some.inj (hi2 ▸ hPrest2.2.1); subst hq
              cases qs with
              | nil => exact ⟨[f₁ i₂], isDipath_singleton G₁ (f₁ i₂), rfl⟩
              | cons r rs =>
                exfalso
                exact (List.nodup_cons.mp hPrest2.1).1
                  (List.mem_of_getLast? (by simpa using hPrest2.2.2.1))
          · refine dirAmalg_segment_left_of_not_both_term hf₁ hf₂ (hi2 ▸ hPrest2)
              (fun z hz hT ↦ Or.inl ((hPrest2_only z hz hT).trans hi2.symm))
              (Or.inr (fun i hi ↦ htf2 (by
                have hzu := hPrest2_only _ (isDipath_end_mem hPrest2) ⟨i, by rw [hi]⟩
                exact SimpleGraph.amalgInl_injective hf₁ hf₂ (hzu.trans hi2.symm))))
        obtain ⟨Qc, hQc, hQceq⟩ := hPrest2_G1
        obtain ⟨Pb', hPb', hPbpar, hPb_V1⟩ := hreplace_dir hi12 (hi1 ▸ hi2 ▸ hPb)
          (fun z hz hT ↦ by
            rcases hPb_only z hz hT with rfl | rfl
            · exact Or.inl hi1.symm
            · exact Or.inr hi2.symm)
        have hQa_map := isDipath_amalgInl (G₂ := L') hf₁ hf₂' hQa
        have hQc_map := isDipath_amalgInl (G₂ := L') hf₁ hf₂' hQc
        have hdisj_ab : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂') → z ∈ Pb' →
            z = amalgInl f₁ f₂' (f₁ i₁) := by
          intro z hza hzb
          obtain ⟨w, hwQa, rfl⟩ := List.mem_map.mp hza
          rcases hPb_V1 _ hzb ⟨w, rfl⟩ with h1 | h2 | ⟨x, hxPb, x', hx'1, hx'2⟩
          · exact h1
          · exfalso
            have hw2 : w = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂' h2
            have hu2_Pa : u₂ ∈ Pa := by
              rw [hQaeq, ← hi2, ← hw2]; exact List.mem_map_of_mem hwQa
            exact hnd12 (hPdisj1 u₂ hu2_Pa hu2_Prest).symm
          · have hwx : w = x' := SimpleGraph.amalgInl_injective hf₁ hf₂' hx'2.symm
            subst hwx
            have hwPa : amalgInl f₁ f₂ w ∈ Pa := by rw [hQaeq]; exact List.mem_map_of_mem hwQa
            have hwPr : amalgInl f₁ f₂ w ∈ Prest := (hPmem2 _).mpr (Or.inl (hx'1 ▸ hxPb))
            have hwu1 : amalgInl f₁ f₂ w = u₁ := hPdisj1 _ hwPa hwPr
            have hwf1 : w = f₁ i₁ := SimpleGraph.amalgInl_injective hf₁ hf₂ (hwu1.trans hi1.symm)
            rw [hwf1]
        have hcat1 := isDipath_append_of_inter_eq hQa_map hPb' hdisj_ab
        have hdisj_abc : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂') ++ Pb'.tail →
            z ∈ Qc.map (amalgInl f₁ f₂') → z = amalgInl f₁ f₂' (f₁ i₂) := by
          intro z hz1 hz2
          obtain ⟨w, hwQc, rfl⟩ := List.mem_map.mp hz2
          simp only [List.mem_append] at hz1
          rcases hz1 with hza | hzb
          · obtain ⟨w', hw'Qa, hww'⟩ := List.mem_map.mp hza
            have hweq : w' = w := SimpleGraph.amalgInl_injective hf₁ hf₂' hww'
            subst w'
            have hwPa : amalgInl f₁ f₂ w ∈ Pa := by rw [hQaeq]; exact List.mem_map_of_mem hw'Qa
            have hwPr2 : amalgInl f₁ f₂ w ∈ Prest2 := by rw [hQceq]; exact List.mem_map_of_mem hwQc
            have hwu1 : amalgInl f₁ f₂ w = u₁ := hPdisj1 _ hwPa ((hPmem2 _).mpr (Or.inr hwPr2))
            have hwu2 : amalgInl f₁ f₂ w = u₂ :=
              hPdisj2 _ (hwu1 ▸ isDipath_start_mem hPb) hwPr2
            exact absurd (hwu1.symm.trans hwu2) hnd12
          · rcases hPb_V1 _ (List.mem_of_mem_tail hzb) ⟨w, rfl⟩ with h1 | h2 | ⟨x, hxPb, x', hx'1,
            hx'2⟩
            · exfalso
              have hw1 : w = f₁ i₁ := SimpleGraph.amalgInl_injective hf₁ hf₂' h1
              have hu1_Pr2 : u₁ ∈ Prest2 := by
                rw [hQceq, ← hi1, ← hw1]; exact List.mem_map_of_mem hwQc
              exact hnd12 (hPdisj2 u₁ (isDipath_start_mem hPb) hu1_Pr2)
            · exact h2
            · have hwx : w = x' := SimpleGraph.amalgInl_injective hf₁ hf₂' hx'2.symm
              subst hwx
              have hwPr2 : amalgInl f₁ f₂ w ∈ Prest2 := by
                rw [hQceq]; exact List.mem_map_of_mem hwQc
              have hwu2 : amalgInl f₁ f₂ w = u₂ := hPdisj2 _ (hx'1 ▸ hxPb) hwPr2
              have hwf2 : w = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂ (hwu2.trans hi2.symm)
              rw [hwf2]
        have hcat2 := isDipath_append_of_inter_eq hcat1.1 hQc_map hdisj_abc
        refine ⟨(Qa.map (amalgInl f₁ f₂') ++ Pb'.tail) ++ (Qc.map (amalgInl f₁ f₂')).tail, hcat2.1,
          ?_⟩
        rw [hcat2.2, hcat1.2, pathParity_map, pathParity_map, hPbpar,
          ← pathParity_map (amalgInl f₁ f₂) Qa, ← pathParity_map (amalgInl f₁ f₂) Qc,
          ← hQaeq, ← hQceq, ← hpar, hPpar1, hPpar2, add_assoc]
      | cons u₃ rest3 =>
        -- Exactly 3 hits `u₁, u₂, u₃` (since `hits.length ≤ 3`, `rest3 = []`)!
        have hrest3 : rest3 = [] := by
          rw [hhits_eq] at hhits_len
          cases rest3 with
          | nil => rfl
          | cons _ _ => simp only [List.length_cons] at hhits_len; omega
        subst hrest3
        have hnd23 : u₂ ≠ u₃ := by
          rw [hhits_eq] at hhits_nd
          exact fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hhits_nd).2).1 (by simp [h])
        have hnd13 : u₁ ≠ u₃ := by
          rw [hhits_eq] at hhits_nd
          exact fun h ↦ (List.nodup_cons.mp hhits_nd).1 (by simp [h])
        have hu3_mem : u₃ ∈ P ∧ inT u₃ := (hmem_hits u₃).mp (by simp [hhits_eq])
        obtain ⟨i₃, hi3⟩ := hu3_mem.2
        have hi23 : i₂ ≠ i₃ := fun h ↦ hnd23 (hi2.symm.trans (by rw [h, hi3]))
        have hi13 : i₁ ≠ i₃ := fun h ↦ hnd13 (hi1.symm.trans (by rw [h, hi3]))
        have hu3_Prest2 : u₃ ∈ Prest2 :=
          List.mem_of_mem_tail (List.mem_filter.mp (by rw [hPrest2_filt]; simp)).1
        obtain ⟨Pc, Pd, hPc, hPd, hPcat3, hPdisj3, hPmem3, hPpar3⟩ :=
          isDipath_split_at hPrest2 hu3_Prest2
        have hPc_only : ∀ z ∈ Pc, inT z → z = u₂ ∨ z = u₃ := by
          intro z hz hT
          have hz_P : z ∈ P :=
            (hPmem1 z).mpr (Or.inr ((hPmem2 z).mpr (Or.inr ((hPmem3 z).mpr (Or.inl hz)))))
          have hz_hits : z ∈ hits := (hmem_hits z).mpr ⟨hz_P, hT⟩
          rw [hhits_eq] at hz_hits
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_hits
          rcases hz_hits with h1 | h2 | h3
          · exfalso
            have hu1_Pr2 : u₁ ∈ Prest2 := (hPmem3 u₁).mpr (Or.inl (h1 ▸ hz))
            exact hnd12 (hPdisj2 u₁ (isDipath_start_mem hPb) hu1_Pr2)
          · exact Or.inl h2
          · exact Or.inr h3
        have hPd_only : ∀ z ∈ Pd, inT z → z = u₃ := by
          intro z hz hT
          have hz_P : z ∈ P :=
            (hPmem1 z).mpr (Or.inr ((hPmem2 z).mpr (Or.inr ((hPmem3 z).mpr (Or.inr hz)))))
          have hz_hits : z ∈ hits := (hmem_hits z).mpr ⟨hz_P, hT⟩
          rw [hhits_eq] at hz_hits
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz_hits
          rcases hz_hits with h1 | h2 | h3
          · exfalso
            have hu1_Pr2 : u₁ ∈ Prest2 := (hPmem3 u₁).mpr (Or.inr (h1 ▸ hz))
            exact hnd12 (hPdisj2 u₁ (isDipath_start_mem hPb) hu1_Pr2)
          · exfalso
            exact hnd23 (hPdisj3 u₂ (isDipath_start_mem hPc) (h2 ▸ hz))
          · exact h3
        -- Lift `Pd` into `G₁`!
        have hPd_G1 : ∃ Qd : List V₁, G₁.IsDipath (f₁ i₃) t Qd ∧ Pd = Qd.map (amalgInl f₁ f₂) := by
          by_cases htf3 : t = f₁ i₃
          · subst htf3
            cases Pd with
            | nil => exact absurd rfl (isDipath_ne_nil hPd)
            | cons q qs =>
              have hq : q = amalgInl f₁ f₂ (f₁ i₃) := Option.some.inj (hi3 ▸ hPd.2.1); subst hq
              cases qs with
              | nil => exact ⟨[f₁ i₃], isDipath_singleton G₁ (f₁ i₃), rfl⟩
              | cons r rs =>
                exfalso
                exact (List.nodup_cons.mp hPd.1).1 (List.mem_of_getLast? (by simpa using hPd.2.2.1))
          · refine dirAmalg_segment_left_of_not_both_term hf₁ hf₂ (hi3 ▸ hPd)
              (fun z hz hT ↦ Or.inl ((hPd_only z hz hT).trans hi3.symm))
              (Or.inr (fun i hi ↦ htf3 (by
                have hzu := hPd_only _ (isDipath_end_mem hPd) ⟨i, by rw [hi]⟩
                exact SimpleGraph.amalgInl_injective hf₁ hf₂ (hzu.trans hi3.symm))))
        obtain ⟨Qd, hQd, hQdeq⟩ := hPd_G1
        have hQa_map := isDipath_amalgInl (G₂ := L') hf₁ hf₂' hQa
        have hQd_map := isDipath_amalgInl (G₂ := L') hf₁ hf₂' hQd
        -- Inspect whether `Pb` and `Pc` lie in `G₁` or `L`!
        rcases dirAmalg_segment_pure hf₁ hf₂ hPb (fun z hz hT ↦ hPb_only z hz hT) with
          ⟨xb1, yb1, Qb1, hQb1, hQbeq⟩ | ⟨xb2, yb2, Qb2, hQb2, hQbeq⟩ <;>
        rcases dirAmalg_segment_pure hf₁ hf₂ hPc (fun z hz hT ↦ hPc_only z hz hT) with
          ⟨xc1, yc1, Qc1, hQc1, hQceq⟩ | ⟨xc2, yc2, Qc2, hQc2, hQceq⟩
        · -- Both `Pb` and `Pc` in `G₁`: the whole path lifts to `G₁`!
          have hxb : xb1 = f₁ i₁ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQbeq, List.head?_map,
              hQb1.2.1] using hPb.2.1) |>.trans hi1.symm)
          have hyb : yb1 = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQbeq, List.getLast?_map,
              hQb1.2.2.1] using hPb.2.2.1) |>.trans hi2.symm)
          have hxc : xc1 = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQceq, List.head?_map,
              hQc1.2.1] using hPc.2.1) |>.trans hi2.symm)
          have hyc : yc1 = f₁ i₃ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQceq, List.getLast?_map,
              hQc1.2.2.1] using hPc.2.2.1) |>.trans hi3.symm)
          subst hxb; subst hyb; subst hxc; subst hyc
          have h12 := isDipath_append_of_inter_eq hQa hQb1 (fun x hx1 hx2 ↦
            SimpleGraph.amalgInl_injective hf₁ hf₂
              ((hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hx1)
                ((hPmem2 _).mpr (Or.inl
                  (by rw [hQbeq]; exact List.mem_map_of_mem hx2)))).trans hi1.symm))
          have h123 := isDipath_append_of_inter_eq h12.1 hQc1 (fun x hx1 hx2 ↦ by
            have hxPc : amalgInl f₁ f₂ x ∈ Pc := by rw [hQceq]; exact List.mem_map_of_mem hx2
            simp only [List.mem_append] at hx1
            rcases hx1 with hxa | hxb
            · exfalso
              have h1 := hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hxa)
                ((hPmem2 _).mpr (Or.inr ((hPmem3 _).mpr (Or.inl hxPc))))
              have h2 := hPdisj2 _ (h1 ▸ isDipath_start_mem hPb) ((hPmem3 _).mpr (Or.inl hxPc))
              exact hnd12 (h1.symm.trans h2)
            · have hxPb : amalgInl f₁ f₂ x ∈ Pb := by
                rw [hQbeq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hxb)
              exact SimpleGraph.amalgInl_injective hf₁ hf₂
                ((hPdisj2 _ hxPb ((hPmem3 _).mpr (Or.inl hxPc))).trans hi2.symm))
          have h1234 := isDipath_append_of_inter_eq h123.1 hQd (fun x hx1 hx2 ↦ by
            have hxPd : amalgInl f₁ f₂ x ∈ Pd := by rw [hQdeq]; exact List.mem_map_of_mem hx2
            simp only [List.mem_append] at hx1
            rcases hx1 with (hxa | hxb) | hxc
            · exfalso
              have h1 := hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hxa)
                ((hPmem2 _).mpr (Or.inr ((hPmem3 _).mpr (Or.inr hxPd))))
              have h2 := hPdisj2 _ (h1 ▸ isDipath_start_mem hPb) ((hPmem3 _).mpr (Or.inr hxPd))
              exact hnd12 (h1.symm.trans h2)
            · exfalso
              have hxPb : amalgInl f₁ f₂ x ∈ Pb := by
                rw [hQbeq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hxb)
              have h2 := hPdisj2 _ hxPb ((hPmem3 _).mpr (Or.inr hxPd))
              exact hnd23 (h2.symm.trans (hPdisj3 _ (h2.symm ▸ isDipath_start_mem hPc) hxPd))
            · have hxPc : amalgInl f₁ f₂ x ∈ Pc := by
                rw [hQceq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hxc)
              exact SimpleGraph.amalgInl_injective hf₁ hf₂ ((hPdisj3 _ hxPc hxPd).trans hi3.symm))
          refine ⟨(((Qa ++ Qb1.tail) ++ Qc1.tail) ++ Qd.tail).map (amalgInl f₁ f₂'),
            isDipath_amalgInl hf₁ hf₂' h1234.1, ?_⟩
          rw [pathParity_map, h1234.2, h123.2, h12.2,
            ← pathParity_map (amalgInl f₁ f₂) Qa, ← pathParity_map (amalgInl f₁ f₂) Qb1,
            ← pathParity_map (amalgInl f₁ f₂) Qc1, ← pathParity_map (amalgInl f₁ f₂) Qd,
            ← hQaeq, ← hQbeq, ← hQceq, ← hQdeq, ← hpar, hPpar1, hPpar2, hPpar3]
          ring
        · -- `Pb` in `G₁`, `Pc` in `L`: combine `Qa ++ Qb1.tail` in `G₁`, replace `Pc` in `L'`.
          have hxb : xb1 = f₁ i₁ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQbeq, List.head?_map,
              hQb1.2.1] using hPb.2.1) |>.trans hi1.symm)
          have hyb : yb1 = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQbeq, List.getLast?_map,
              hQb1.2.2.1] using hPb.2.2.1) |>.trans hi2.symm)
          subst hxb; subst hyb
          have h12 := isDipath_append_of_inter_eq hQa hQb1 (fun x hx1 hx2 ↦
            SimpleGraph.amalgInl_injective hf₁ hf₂
              ((hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hx1)
                ((hPmem2 _).mpr (Or.inl
                  (by rw [hQbeq]; exact List.mem_map_of_mem hx2)))).trans hi1.symm))
          obtain ⟨Pc', hPc', hPcpar, hPc_V1⟩ := hreplace_dir hi23 (hi2 ▸ hi3 ▸ hPc)
            (fun z hz hT ↦ by
              rcases hPc_only z hz hT with rfl | rfl
              · exact Or.inl hi2.symm
              · exact Or.inr hi3.symm)
          -- Note `Pc'` came from `L` (right-side), or we can just use `hPc_V1` directly!
          have h12_map := isDipath_amalgInl (G₂ := L') hf₁ hf₂' h12.1
          have hdisj_12c : ∀ z, z ∈ (Qa ++ Qb1.tail).map (amalgInl f₁ f₂') → z ∈ Pc' →
              z = amalgInl f₁ f₂' (f₁ i₂) := by
            intro z hz1 hzc
            obtain ⟨w, hw12, rfl⟩ := List.mem_map.mp hz1
            have hw_in_Pa_or_Pb : amalgInl f₁ f₂ w ∈ Pa ∨ amalgInl f₁ f₂ w ∈ Pb := by
              simp only [List.mem_append] at hw12
              rcases hw12 with hwa | hwb
              · exact Or.inl (by rw [hQaeq]; exact List.mem_map_of_mem hwa)
              · exact Or.inr (by rw [hQbeq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hwb))
            rcases hPc_V1 _ hzc ⟨w, rfl⟩ with h2 | h3 | ⟨x, hxPc, x', hx'1, hx'2⟩
            · exact h2
            · exfalso
              have hw3 : w = f₁ i₃ := SimpleGraph.amalgInl_injective hf₁ hf₂' h3
              rw [hw3, hi3] at hw_in_Pa_or_Pb
              rcases hw_in_Pa_or_Pb with hu3Pa | hu3Pb
              · exact hnd13 (hPdisj1 u₃ hu3Pa ((hPmem2 _).mpr (Or.inr hu3_Prest2))).symm
              · exact hnd23 (hPdisj2 u₃ hu3Pb hu3_Prest2).symm
            · have hwx : w = x' := SimpleGraph.amalgInl_injective hf₁ hf₂' hx'2.symm
              subst hwx
              have hxPc' : amalgInl f₁ f₂ w ∈ Pc := hx'1 ▸ hxPc
              rcases hw_in_Pa_or_Pb with hwPa | hwPb
              · exfalso
                have h1 := hPdisj1 _ hwPa ((hPmem2 _).mpr (Or.inr ((hPmem3 _).mpr (Or.inl hxPc'))))
                exact hnd12 (h1.symm.trans (hPdisj2 _ (h1 ▸ isDipath_start_mem hPb)
                  ((hPmem3 _).mpr (Or.inl hxPc'))))
              · have h2 := hPdisj2 _ hwPb ((hPmem3 _).mpr (Or.inl hxPc'))
                rw [SimpleGraph.amalgInl_injective hf₁ hf₂ (h2.trans hi2.symm)]
          have hcat1 := isDipath_append_of_inter_eq h12_map hPc' hdisj_12c
          have hdisj_12cd : ∀ z, z ∈ (Qa ++ Qb1.tail).map (amalgInl f₁ f₂') ++ Pc'.tail →
              z ∈ Qd.map (amalgInl f₁ f₂') → z = amalgInl f₁ f₂' (f₁ i₃) := by
            intro z hz1 hz2
            obtain ⟨w, hwQd, rfl⟩ := List.mem_map.mp hz2
            have hwPd : amalgInl f₁ f₂ w ∈ Pd := by rw [hQdeq]; exact List.mem_map_of_mem hwQd
            simp only [List.mem_append] at hz1
            rcases hz1 with hz12 | hzc
            · exfalso
              obtain ⟨w', hw'12, hww'⟩ := List.mem_map.mp hz12
              have hweq : w' = w := SimpleGraph.amalgInl_injective hf₁ hf₂' hww'
              subst hweq
              simp only [List.mem_append] at hw'12
              rcases hw'12 with hwa | hwb
              · have h1 := hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hwa)
                  ((hPmem2 _).mpr (Or.inr ((hPmem3 _).mpr (Or.inr hwPd))))
                exact hnd12 (h1.symm.trans (hPdisj2 _ (h1 ▸ isDipath_start_mem hPb)
                  ((hPmem3 _).mpr (Or.inr hwPd))))
              · have h2 := hPdisj2 _
                  (by rw [hQbeq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hwb))
                  ((hPmem3 _).mpr (Or.inr hwPd))
                exact hnd23 (h2.symm.trans (hPdisj3 _ (h2.symm ▸ isDipath_start_mem hPc) hwPd))
            · rcases hPc_V1 _ (List.mem_of_mem_tail hzc) ⟨w, rfl⟩ with
                h2 | h3 | ⟨x, hxPc, x', hx'1, hx'2⟩
              · exfalso
                have hw2 : w = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂' h2
                rw [hw2, hi2] at hwPd
                exact hnd23 (hPdisj3 u₂ (isDipath_start_mem hPc) hwPd)
              · exact h3
              · have hwx : w = x' := SimpleGraph.amalgInl_injective hf₁ hf₂' hx'2.symm
                subst hwx
                have h3 := hPdisj3 _ (hx'1 ▸ hxPc) hwPd
                rw [SimpleGraph.amalgInl_injective hf₁ hf₂ (h3.trans hi3.symm)]
          have hcat2 := isDipath_append_of_inter_eq hcat1.1 hQd_map hdisj_12cd
          refine ⟨((Qa ++ Qb1.tail).map (amalgInl f₁ f₂') ++ Pc'.tail) ++
            (Qd.map (amalgInl f₁ f₂')).tail, hcat2.1, ?_⟩
          rw [hcat2.2, hcat1.2, pathParity_map, pathParity_map, h12.2, hPcpar,
            ← pathParity_map (amalgInl f₁ f₂) Qa, ← pathParity_map (amalgInl f₁ f₂) Qb1,
            ← pathParity_map (amalgInl f₁ f₂) Qd, ← hQaeq, ← hQbeq, ← hQdeq,
            ← hpar, hPpar1, hPpar2, hPpar3]
          ring
        · -- `Pb` in `L`, `Pc` in `G₁`: symmetric! Replace `Pb` in `L'`, combine `Qc1 ++ Qd.tail`.
          have hxc : xc1 = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQceq, List.head?_map,
              hQc1.2.1] using hPc.2.1) |>.trans hi2.symm)
          have hyc : yc1 = f₁ i₃ := SimpleGraph.amalgInl_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQceq, List.getLast?_map,
              hQc1.2.2.1] using hPc.2.2.1) |>.trans hi3.symm)
          subst hxc; subst hyc
          have h34 := isDipath_append_of_inter_eq hQc1 hQd (fun x hx1 hx2 ↦
            SimpleGraph.amalgInl_injective hf₁ hf₂
              ((hPdisj3 _ (by rw [hQceq]; exact List.mem_map_of_mem hx1)
                (by rw [hQdeq]; exact List.mem_map_of_mem hx2)).trans hi3.symm))
          obtain ⟨Pb', hPb', hPbpar, hPb_V1⟩ := hreplace_dir hi12 (hi1 ▸ hi2 ▸ hPb)
            (fun z hz hT ↦ by
              rcases hPb_only z hz hT with rfl | rfl
              · exact Or.inl hi1.symm
              · exact Or.inr hi2.symm)
          have h34_map := isDipath_amalgInl (G₂ := L') hf₁ hf₂' h34.1
          have hdisj_ab : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂') → z ∈ Pb' →
              z = amalgInl f₁ f₂' (f₁ i₁) := by
            intro z hza hzb
            obtain ⟨w, hwQa, rfl⟩ := List.mem_map.mp hza
            rcases hPb_V1 _ hzb ⟨w, rfl⟩ with h1 | h2 | ⟨x, hxPb, x', hx'1, hx'2⟩
            · exact h1
            · exfalso
              have hw2 : w = f₁ i₂ := SimpleGraph.amalgInl_injective hf₁ hf₂' h2
              have hu2_Pa : u₂ ∈ Pa := by
                rw [hQaeq, ← hi2, ← hw2]; exact List.mem_map_of_mem hwQa
              exact hnd12 (hPdisj1 u₂ hu2_Pa hu2_Prest).symm
            · have hwx : w = x' := SimpleGraph.amalgInl_injective hf₁ hf₂' hx'2.symm
              subst hwx
              have h1 := hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hwQa)
                ((hPmem2 _).mpr (Or.inl (hx'1 ▸ hxPb)))
              rw [SimpleGraph.amalgInl_injective hf₁ hf₂ (h1.trans hi1.symm)]
          have hcat1 := isDipath_append_of_inter_eq hQa_map hPb' hdisj_ab
          have hdisj_ab34 : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂') ++ Pb'.tail →
              z ∈ (Qc1 ++ Qd.tail).map (amalgInl f₁ f₂') → z = amalgInl f₁ f₂' (f₁ i₂) := by
            intro z hz1 hz2
            obtain ⟨w, hw34, rfl⟩ := List.mem_map.mp hz2
            have hwPr2 : amalgInl f₁ f₂ w ∈ Prest2 := by
              simp only [List.mem_append] at hw34
              rcases hw34 with hwc | hwd
              · exact (hPmem3 _).mpr (Or.inl (by rw [hQceq]; exact List.mem_map_of_mem hwc))
              · exact (hPmem3 _).mpr (Or.inr
                  (by rw [hQdeq]; exact List.mem_map_of_mem (List.mem_of_mem_tail hwd)))
            simp only [List.mem_append] at hz1
            rcases hz1 with hza | hzb
            · exfalso
              obtain ⟨w', hw'Qa, hww'⟩ := List.mem_map.mp hza
              have hweq : w' = w := SimpleGraph.amalgInl_injective hf₁ hf₂' hww'
              subst hweq
              have h1 := hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hw'Qa)
                ((hPmem2 _).mpr (Or.inr hwPr2))
              exact hnd12 (h1.symm.trans (hPdisj2 _ (h1 ▸ isDipath_start_mem hPb) hwPr2))
            · rcases hPb_V1 _ (List.mem_of_mem_tail hzb) ⟨w, rfl⟩ with
                h1 | h2 | ⟨x, hxPb, x', hx'1, hx'2⟩
              · exfalso
                have hw1 : w = f₁ i₁ := SimpleGraph.amalgInl_injective hf₁ hf₂' h1
                rw [hw1, hi1] at hwPr2
                exact hnd12 (hPdisj2 u₁ (isDipath_start_mem hPb) hwPr2)
              · exact h2
              · have hwx : w = x' := SimpleGraph.amalgInl_injective hf₁ hf₂' hx'2.symm
                subst hwx
                have h2 := hPdisj2 _ (hx'1 ▸ hxPb) hwPr2
                rw [SimpleGraph.amalgInl_injective hf₁ hf₂ (h2.trans hi2.symm)]
          have hcat2 := isDipath_append_of_inter_eq hcat1.1 h34_map hdisj_ab34
          refine ⟨(Qa.map (amalgInl f₁ f₂') ++ Pb'.tail) ++
            ((Qc1 ++ Qd.tail).map (amalgInl f₁ f₂')).tail, hcat2.1, ?_⟩
          rw [hcat2.2, hcat1.2, pathParity_map, pathParity_map, h34.2, hPbpar,
            ← pathParity_map (amalgInl f₁ f₂) Qa, ← pathParity_map (amalgInl f₁ f₂) Qc1,
            ← pathParity_map (amalgInl f₁ f₂) Qd, ← hQaeq, ← hQceq, ← hQdeq,
            ← hpar, hPpar1, hPpar2, hPpar3]
          ring
        · -- Both `Pb` and `Pc` in `L`: combine `Qb2 ++ Qc2.tail` into a `Via` path in `L`.
          have hxb : xb2 = f₂ i₁ := SimpleGraph.amalgInr_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQbeq, List.head?_map, hQb2.2.1] using hPb.2.1) |>.trans
              (hi1.symm.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₁)))
          have hyb : yb2 = f₂ i₂ := SimpleGraph.amalgInr_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQbeq, List.getLast?_map,
              hQb2.2.2.1] using hPb.2.2.1) |>.trans
              (hi2.symm.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₂)))
          have hxc : xc2 = f₂ i₂ := SimpleGraph.amalgInr_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQceq, List.head?_map, hQc2.2.1] using hPc.2.1) |>.trans
              (hi2.symm.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₂)))
          have hyc : yc2 = f₂ i₃ := SimpleGraph.amalgInr_injective hf₁ hf₂
            (Option.some.inj (by simpa [hQceq, List.getLast?_map,
              hQc2.2.2.1] using hPc.2.2.1) |>.trans
              (hi3.symm.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₃)))
          subst hxb; subst hyb; subst hxc; subst hyc
          have hdisj_bc : ∀ x, x ∈ Qb2 → x ∈ Qc2 → x = f₂ i₂ := fun x hx1 hx2 ↦ by
            have h1 : amalgInr f₁ f₂ x ∈ Pb := by rw [hQbeq]; exact List.mem_map_of_mem hx1
            have h2 : amalgInr f₁ f₂ x ∈ Prest2 :=
              (hPmem3 _).mpr (Or.inl (by rw [hQceq]; exact List.mem_map_of_mem hx2))
            have hEq := (hPdisj2 _ h1 h2).trans hi2.symm
            exact SimpleGraph.amalgInr_injective hf₁ hf₂
              (hEq.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr f₁ f₂ i₂))
          have hQbc := isDipath_append_of_inter_eq hQb2 hQc2 hdisj_bc
          set p_mid := pathParity (Qb2 ++ Qc2.tail)
          -- In `L`, `Qb2 ++ Qc2.tail` witnesses `HasViaPathRaw L f₂ i₁ i₂ i₃ p_mid`, so `p_mid`
          -- lies in `(parityConfigOf L f₂).dir i₁ i₃` or `(parityConfigOf L f₂).via i₁ i₂ i₃`!
          have hex_L' : ∃ Q' : List V₂', L'.IsDipath (f₂' i₁) (f₂' i₃) Q' ∧
            pathParity Q' = p_mid := by
            by_cases hdir : HasDirPath L f₂ i₁ i₃ p_mid
            · have hm : p_mid ∈ (parityConfigOf L' f₂').dir i₁ i₃ := by
                rw [hmim, mem_parityConfigOf_dir _ _ hi13]; exact hdir
              rw [mem_parityConfigOf_dir _ _ hi13] at hm
              obtain ⟨_, Q', hQ', hp'⟩ := hm
              rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hi13).1 (hf₂' h).symm)] at hQ'
              exact ⟨Q', hQ'.1, hp'⟩
            · have hvia : HasViaPathRaw L f₂ i₁ i₂ i₃ p_mid :=
                ⟨hi13, hi12, hi23.symm, Qb2 ++ Qc2.tail, hQbc.1,
                  List.mem_append_left _ (isDipath_end_mem hQb2), rfl⟩
              have hm : p_mid ∈ (parityConfigOf L' f₂').via i₁ i₂ i₃ := by
                rw [hmim, mem_parityConfigOf_via _ _ hi13 hi12 hi23.symm]
                exact ⟨hvia, hdir⟩
              rw [mem_parityConfigOf_via _ _ hi13 hi12 hi23.symm] at hm
              obtain ⟨⟨_, _, _, Q', hQ', _, hp'⟩, _⟩ := hm
              exact ⟨Q', hQ', hp'⟩
          obtain ⟨Q', hQ', hQ'par⟩ := hex_L'
          have hQ'_map := isDipath_amalgInr (G₁ := G₁) hf₁ hf₂' hQ'
          rw [← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr,
            ← SimpleGraph.amalgInl_apply_f₁_eq_amalgInr] at hQ'_map
          -- Note `Qa` meets `T` ONLY at `u₁`, and `Qd` meets `T` ONLY at `u₃`!
          have hdisj_aq : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂') → z ∈ Q'.map (amalgInr f₁ f₂') →
              z = amalgInl f₁ f₂' (f₁ i₁) := by
            intro z hza hzq
            obtain ⟨w, hwQa, rfl⟩ := List.mem_map.mp hza
            obtain ⟨q, _, hqw⟩ := List.mem_map.mp hzq
            obtain ⟨k, hwk, _⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂').mp hqw.symm
            have hwPa : amalgInl f₁ f₂ w ∈ Pa := by rw [hQaeq]; exact List.mem_map_of_mem hwQa
            have hwu1 := hPa_only _ hwPa ⟨k, by rw [hwk]⟩
            rw [SimpleGraph.amalgInl_injective hf₁ hf₂ (hwu1.trans hi1.symm)]
          have hcat1 := isDipath_append_of_inter_eq hQa_map hQ'_map hdisj_aq
          have hdisj_aqd : ∀ z, z ∈ Qa.map (amalgInl f₁ f₂') ++ (Q'.map (amalgInr f₁ f₂')).tail →
              z ∈ Qd.map (amalgInl f₁ f₂') → z = amalgInl f₁ f₂' (f₁ i₃) := by
            intro z hz1 hz2
            obtain ⟨w, hwQd, rfl⟩ := List.mem_map.mp hz2
            have hwPd : amalgInl f₁ f₂ w ∈ Pd := by rw [hQdeq]; exact List.mem_map_of_mem hwQd
            simp only [List.mem_append] at hz1
            rcases hz1 with hza | hzq
            · exfalso
              obtain ⟨w', hw'Qa, hww'⟩ := List.mem_map.mp hza
              have hweq : w' = w := SimpleGraph.amalgInl_injective hf₁ hf₂' hww'
              subst hweq
              have h1 := hPdisj1 _ (by rw [hQaeq]; exact List.mem_map_of_mem hw'Qa)
                ((hPmem2 _).mpr (Or.inr ((hPmem3 _).mpr (Or.inr hwPd))))
              exact hnd12 (h1.symm.trans (hPdisj2 _ (h1 ▸ isDipath_start_mem hPb)
                ((hPmem3 _).mpr (Or.inr hwPd))))
            · obtain ⟨q, _, hqw⟩ := List.mem_map.mp (List.mem_of_mem_tail hzq)
              obtain ⟨k, hwk, _⟩ := (SimpleGraph.amalgInl_eq_amalgInr_iff hf₁ hf₂').mp hqw.symm
              have hwu3 := hPd_only _ hwPd ⟨k, by rw [hwk]⟩
              rw [SimpleGraph.amalgInl_injective hf₁ hf₂ (hwu3.trans hi3.symm)]
          have hcat2 := isDipath_append_of_inter_eq hcat1.1 hQd_map hdisj_aqd
          refine ⟨(Qa.map (amalgInl f₁ f₂') ++ (Q'.map (amalgInr f₁ f₂')).tail) ++
            (Qd.map (amalgInl f₁ f₂')).tail, hcat2.1, ?_⟩
          rw [hcat2.2, hcat1.2, pathParity_map, pathParity_map, pathParity_map, hQ'par, hQbc.2,
            ← pathParity_map (amalgInl f₁ f₂) Qa, ← pathParity_map (amalgInr f₁ f₂) Qb2,
            ← pathParity_map (amalgInr f₁ f₂) Qc2, ← pathParity_map (amalgInl f₁ f₂) Qd,
            ← hQaeq, ← hQbeq, ← hQceq, ← hQdeq, ← hpar, hPpar1, hPpar2, hPpar3]
          ring

/-- **`lem:par_mim_net_correct` Part 1 (`main.tex:822-825`)**: replacing a 3-clique-sum leaf `L`
by any parity mimicking network `L'` preserves the existence of a simple directed path of parity
`p` between every pair of vertices `s, t` outside the interior of `L`. -/
theorem hasParityPath_replace_mimicking {G₁ : Digraph V₁} {L : Digraph V₂} {L' : Digraph V₂'}
    {f₁ : Fin 3 → V₁} {f₂ : Fin 3 → V₂} {f₂' : Fin 3 → V₂'}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) (hf₂' : Function.Injective f₂')
    (hmim : IsParityMimickingNetwork L f₂ L' f₂') (s t : V₁) (p : ZMod 2) :
    HasParityPath (dirAmalg G₁ L f₁ f₂) (amalgInl f₁ f₂ s) (amalgInl f₁ f₂ t) p ↔
      HasParityPath (dirAmalg G₁ L' f₁ f₂') (amalgInl f₁ f₂' s) (amalgInl f₁ f₂' t) p :=
  ⟨hasParityPath_dirAmalg_transport hf₁ hf₂ hf₂' hmim,
   hasParityPath_dirAmalg_transport hf₁ hf₂' hf₂ hmim.symm⟩

end MimickingCorrectness

end Papers.arxiv_2407_00237
