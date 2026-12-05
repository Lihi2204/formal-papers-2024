module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15871.SpoiledGT
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bound for Regular Resolution on the Spoiled Ordering Principle

This module proves an unconditional exponential lower bound for regular resolution on the
tripartite spoiled ordering principle `spoiledGT q` (defined in
`Papers.arxiv_2402_15871.SpoiledGT`): for every `M ≥ 1` and `q = 4 * M ^ 2 + 1`, every regular
resolution refutation of `spoiledGT q` has size at least `2 ^ M`.

The argument combines:
1. the **Fundamental Regularity Lemma** (`exists_falsified_leaf_avoiding`),
2. the **Forgetting Wall** (`forgetting_wall`), showing that below depth `q / 2` no previously
   queried edge variable can be forgotten without reaching a spoiled 3-cycle transitivity clause,
   and
3. an **acyclic branching induction** down to depth `d = 2 * M ^ 2`, giving at least `2 ^ M`
   distinct clauses at depth `d`.

Combined with the cubic general resolution upper bound `exists_refutation_spoiledGT`, this yields
an unconditional exponential separation between general and regular resolution under standard Lean
axioms, used in Corollary 4.2 (`cor:regular-under-substitutions`) of Sam Buss and Emre Yolcu,
"Regular resolution effectively simulates resolution" (`arXiv:2402.15871`).

## Main results

* `Papers.arxiv_2402_15871.regular_refutation_spoiledGT_lower_bound`: every regular resolution
  refutation of `spoiledGT (4 * M ^ 2 + 1)` has size at least `2 ^ M`.
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL

/-- The tournament assignment induced by a vertex ranking `π : ℕ → ℕ`. -/
private def orderAssign (q : ℕ) (π : ℕ → ℕ) (x : ℕ) : Bool :=
  decide (π (edgeSrc q x) < π (edgeDst q x))

private theorem eval_ltLit_orderAssign {q u v : ℕ} {π : ℕ → ℕ}
    (hu : u < gtNumVerts q) (hv : v < gtNumVerts q) (hπ : π u ≠ π v) :
    orderAssign q π (ltLit q u v).1 = (ltLit q u v).2 ↔ π u < π v := by
  by_cases h : u < v
  · simp [ltLit_of_lt h, orderAssign, edgeSrc_edgeVar hv, edgeDst_edgeVar hv]
  · simp only [ltLit_of_le (Nat.le_of_not_lt h), orderAssign, edgeSrc_edgeVar hu,
      edgeDst_edgeVar hu, decide_eq_false_iff_not]
    omega

/-- Fundamental Regularity Lemma: from any falsified node `u`, we can reach a falsified initial
clause `c ∈ spoiledGT q` that mentions no variable resolved strictly after `u` and absent from `u`.
-/
private theorem exists_falsified_leaf_avoiding {q : ℕ} {steps : List (ResStep ℕ)}
    (hdag : IsResDAG (spoiledGT q) steps) (hreg : IsRegular steps)
    {u : ℕ} (hu : u < steps.length) {σ : ℕ → Bool}
    (hfalse : steps[u].clause.eval σ = false) :
    ∃ c ∈ spoiledGT q, c.eval σ = false ∧
      ∀ x : ℕ, (∃ w, StepReachPlus steps u w ∧ stepPivot steps w = some x) →
        x ∉ Clause.vars steps[u].clause → x ∉ Clause.vars c := by
  have hleaf : ∀ k (hk : k < steps.length), steps[k].clause.eval σ = false →
      ∃ m, ∃ hm : m < steps.length, StepReach steps m k ∧ steps[m].just = .init ∧
        steps[m].clause.eval σ = false := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hfk
      obtain ⟨_, hval⟩ := hdag k hk
      cases hj : steps[k].just with
      | init => exact ⟨k, hk, StepReach.refl hk, hj, hfk⟩
      | resolve i j x =>
        rw [hj] at hval
        obtain ⟨hi, hjk, hres⟩ := hval
        by_cases hfi : (steps[i]'(hi.trans hk)).clause.eval σ = false
        · obtain ⟨m, hm, hr, hinit, hfm⟩ := ih i hi (hi.trans hk) hfi
          exact ⟨m, hm, hr.trans ⟨.cons ⟨hi, hk, j, x, Or.inl hj⟩ (.nil k hk)⟩, hinit, hfm⟩
        · have hti : (steps[i]'(hi.trans hk)).clause.eval σ = true := by
            cases h : (steps[i]'(hi.trans hk)).clause.eval σ <;> simp_all
          have hfj : (steps[j]'(hjk.trans hk)).clause.eval σ = false := by
            by_contra hntj
            have htj : (steps[j]'(hjk.trans hk)).clause.eval σ = true := by
              cases h : (steps[j]'(hjk.trans hk)).clause.eval σ <;> simp_all
            have ht := hres.eval_eq_true hti htj
            exact Bool.noConfusion (hfk.symm.trans ht)
          obtain ⟨m, hm, hr, hinit, hfm⟩ := ih j hjk (hjk.trans hk) hfj
          exact ⟨m, hm, hr.trans ⟨.cons ⟨hjk, hk, i, x, Or.inr hj⟩ (.nil k hk)⟩, hinit, hfm⟩
  obtain ⟨m, hm, ⟨p⟩, hinit, hfm⟩ := hleaf u hu hfalse
  obtain ⟨_, hval⟩ := hdag m hm
  rw [hinit] at hval
  obtain ⟨c, hc, hset⟩ := hval
  refine ⟨c, hc, by rwa [hset.eval_eq σ], fun x ⟨w, huw, hw⟩ hx_not hx_in => ?_⟩
  obtain ⟨b, hb⟩ := Clause.mem_vars.1 hx_in
  have hbm : (x, b) ∈ steps[m].clause := (hset _).1 hb
  have hnu : (x, b) ∉ steps[u].clause := fun h => hx_not (Clause.mem_vars.2 ⟨b, h⟩)
  obtain ⟨mid, -, hmid_u, hmid_piv⟩ := hdag.exists_pivot_along_path p hbm hnu
  exact hreg mid w (hmid_u.trans_plus huw) x hmid_piv hw

private theorem gtVert_ne_of_div_ne {q c₁ c₂ i₁ i₂ : ℕ} (hne : c₁ ≠ c₂)
    (hi₁ : i₁ < gtClassSize q) (hi₂ : i₂ < gtClassSize q) :
    gtVert q c₁ i₁ ≠ gtVert q c₂ i₂ := by
  intro heq
  have := congrArg (· / gtClassSize q) heq
  rw [gtVert_div hi₁, gtVert_div hi₂] at this
  exact hne this

/-- Every transitivity clause of `spoiledGT q` on the `t`-th spoiling triple of `(e₁, e₂)` mentions
`edgeVar q e₁ e₂`. -/
private theorem mem_vars_of_mem_transClausesFor_spoiling {q e₁ e₂ t u v w : ℕ}
    (hq : 1 ≤ q) (he : e₁ < e₂) (he₂ : e₂ < gtNumVerts q) (ht : t < q)
    (hset : ∀ z, z ∈ [u, v, w] ↔
      z = gtVert q 0 (spoilingA q e₁ e₂ t) ∨
      z = gtVert q 1 (spoilingB q e₁ e₂ t) ∨
      z = gtVert q 2 (spoilingC q e₁ e₂ t))
    {c : Clause ℕ} (hc : c ∈ transClausesFor q u v w) :
    edgeVar q e₁ e₂ ∈ Clause.vars c := by
  have he₁ : e₁ < gtNumVerts q := he.trans he₂
  set a := spoilingA q e₁ e₂ t
  set b := spoilingB q e₁ e₂ t
  set c' := spoilingC q e₁ e₂ t
  have ha : a < gtClassSize q := spoilingA_lt he₁ he₂ ht
  have hb : b < gtClassSize q := spoilingB_lt hq
  have hc' : c' < gtClassSize q := spoilingC_lt hq
  have hfind : ∀ (cls off : ℕ),
      (∀ z ∈ [u, v, w], z / gtClassSize q = cls ↔ z = gtVert q cls off) →
      gtVert q cls off ∈ [u, v, w] →
      [u, v, w].find? (fun x => x / gtClassSize q == cls) = some (gtVert q cls off) := by
    intro cls off hiff hmem
    simp only [List.find?]
    cases h1 : (u / gtClassSize q == cls)
    · cases h2 : (v / gtClassSize q == cls)
      · cases h3 : (w / gtClassSize q == cls)
        · exfalso
          have heq_cls : gtVert q cls off / gtClassSize q = cls := (hiff _ hmem).2 rfl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact Bool.noConfusion (h1.symm.trans (beq_iff_eq.2 heq_cls))
          · exact Bool.noConfusion (h2.symm.trans (beq_iff_eq.2 heq_cls))
          · exact Bool.noConfusion (h3.symm.trans (beq_iff_eq.2 heq_cls))
        · simp only [(hiff w (by simp)).1 (beq_iff_eq.1 h3)]
      · simp only [(hiff v (by simp)).1 (beq_iff_eq.1 h2)]
    · simp only [(hiff u (by simp)).1 (beq_iff_eq.1 h1)]
  have hne01 : gtVert q 0 a ≠ gtVert q 1 b := gtVert_ne_of_div_ne (by decide) ha hb
  have hne02 : gtVert q 0 a ≠ gtVert q 2 c' := gtVert_ne_of_div_ne (by decide) ha hc'
  have hne12 : gtVert q 1 b ≠ gtVert q 2 c' := gtVert_ne_of_div_ne (by decide) hb hc'
  have hf0 : [u, v, w].find? (fun x => x / gtClassSize q == 0) = some (gtVert q 0 a) :=
    hfind 0 a (fun z hz => by
      rcases (hset z).1 hz with rfl | rfl | rfl
      · simp [gtVert_div ha]
      · simp [gtVert_div hb, hne01.symm]
      · simp [gtVert_div hc', hne02.symm])
      ((hset _).2 (Or.inl rfl))
  have hf1 : [u, v, w].find? (fun x => x / gtClassSize q == 1) = some (gtVert q 1 b) :=
    hfind 1 b (fun z hz => by
      rcases (hset z).1 hz with rfl | rfl | rfl
      · simp [gtVert_div ha, hne01]
      · simp [gtVert_div hb]
      · simp [gtVert_div hc', hne12.symm])
      ((hset _).2 (Or.inr (Or.inl rfl)))
  have hf2 : [u, v, w].find? (fun x => x / gtClassSize q == 2) = some (gtVert q 2 c') :=
    hfind 2 c' (fun z hz => by
      rcases (hset z).1 hz with rfl | rfl | rfl
      · simp [gtVert_div ha, hne02]
      · simp [gtVert_div hb, hne12]
      · simp [gtVert_div hc'])
      ((hset _).2 (Or.inr (Or.inr rfl)))
  have htrip : tripartiteOffsets q u v w = some (a, b, c') := by
    simpa [gtVert_mod ha, gtVert_mod hb, gtVert_mod hc'] using
      tripartiteOffsets_eq_some hf0 hf1 hf2
  have hsp : spoilerOf q a b c' = some (e₁, e₂) := spoilerOf_spoiling hq he he₂ ht
  exact mem_vars_of_mem_transClausesFor_spoiler htrip hsp hc

private theorem triple_perm {α : Type*} {a b d v₀ v₁ v₂ : α}
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (ha : a = v₀ ∨ a = v₁ ∨ a = v₂) (hb : b = v₀ ∨ b = v₁ ∨ b = v₂)
    (hd : d = v₀ ∨ d = v₁ ∨ d = v₂) :
    ∀ z, z ∈ [a, b, d] ↔ z = v₀ ∨ z = v₁ ∨ z = v₂ := by
  intro z
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hbd
    | exact absurd rfl had
    | exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

/-- **The Forgetting Wall**: if `u` is falsified by a strict total order `π` and every variable
occurring in `u` belongs to `P` with `2 * P.card < q` and all variables in `P` are resolved
strictly after `u`, then NO variable in `P` can be forgotten from `steps[u].clause`. -/
private theorem forgetting_wall {q : ℕ} (hq : 1 ≤ q) {steps : List (ResStep ℕ)}
    (hdag : IsResDAG (spoiledGT q) steps) (hreg : IsRegular steps)
    {u : ℕ} (hu : u < steps.length) {P : Finset ℕ}
    (hP_small : 2 * P.card < q)
    (hP_after : ∀ x ∈ P, ∃ w, StepReachPlus steps u w ∧ stepPivot steps w = some x)
    (hsub : ∀ l ∈ steps[u].clause, l.1 ∈ P)
    {π : ℕ → ℕ} (hπ_inj : ∀ a b, a < gtNumVerts q → b < gtNumVerts q → a ≠ b → π a ≠ π b)
    (hfalse : steps[u].clause.eval (orderAssign q π) = false) :
    ∀ x ∈ P, x ∈ Clause.vars steps[u].clause := by
  classical
  intro e heP
  by_contra he_not
  obtain ⟨w_e, -, hw_e⟩ := hP_after e heP
  have hw_lt : w_e < steps.length := lt_length_of_stepPivot_eq_some hw_e
  have he_vars : e ∈ (spoiledGT q).vars := hdag.pivot_mem_vars hw_lt hw_e
  obtain ⟨e₁, e₂, he_lt, he₂_lt, rfl⟩ := mem_vars_spoiledGT he_vars
  have he₁_lt : e₁ < gtNumVerts q := he_lt.trans he₂_lt
  let usedVerts : Finset ℕ :=
    P.image (edgeSrc q) ∪ P.image (edgeDst q)
  have hcard_used : usedVerts.card < q := by
    have h1 : usedVerts.card ≤ (P.image (edgeSrc q)).card + (P.image (edgeDst q)).card :=
      Finset.card_union_le _ _
    have h2 : (P.image (edgeSrc q)).card ≤ P.card := Finset.card_image_le
    have h3 : (P.image (edgeDst q)).card ≤ P.card := Finset.card_image_le
    omega
  let tripleOf (t : ℕ) : Finset ℕ :=
    {gtVert q 0 (spoilingA q e₁ e₂ t), gtVert q 1 (spoilingB q e₁ e₂ t),
      gtVert q 2 (spoilingC q e₁ e₂ t)}
  have hex_t : ∃ t < q, Disjoint (tripleOf t) usedVerts := by
    by_contra hall
    push Not at hall
    have hchoose : ∀ t ∈ Finset.range q, ∃ v ∈ usedVerts, v ∈ tripleOf t := by
      intro t ht
      have hnd := hall t (Finset.mem_range.1 ht)
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨v, hv1, hv2⟩ := hnd
      exact ⟨v, hv2, hv1⟩
    choose f hf_used hf_trip using hchoose
    have hinj : Set.InjOn (fun t => if ht : t ∈ Finset.range q then f t ht else 0)
        (Finset.range q) := by
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe] at ht₁ ht₂
      dsimp only at heq
      rw [dite_eq_left ht₁, dite_eq_left ht₂] at heq
      by_contra hne
      have h1 := hf_trip t₁ ht₁
      have h2 := hf_trip t₂ ht₂
      rw [heq] at h1
      simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hdisj := spoiling_triples_disjoint hq he₁_lt he₂_lt
        (Finset.mem_range.1 ht₁) (Finset.mem_range.1 ht₂) hne
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
      · exact hdisj 0 0 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 0 1 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 0 2 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 1 0 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 1 1 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 1 2 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 2 0 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 2 1 (by decide) (by decide) (h1.symm.trans h2)
      · exact hdisj 2 2 (by decide) (by decide) (h1.symm.trans h2)
    have hcard_le : (Finset.range q).card ≤ usedVerts.card := by
      calc (Finset.range q).card
          = ((Finset.range q).image fun t =>
              if ht : t ∈ Finset.range q then f t ht else 0).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ usedVerts.card := Finset.card_le_card fun v hv => by
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
            rw [dite_eq_left ht]
            exact hf_used t ht
    rw [Finset.card_range] at hcard_le
    omega
  obtain ⟨t, ht, hdisj⟩ := hex_t
  set v₀ := gtVert q 0 (spoilingA q e₁ e₂ t)
  set v₁ := gtVert q 1 (spoilingB q e₁ e₂ t)
  set v₂ := gtVert q 2 (spoilingC q e₁ e₂ t)
  have hT_eq : tripleOf t = {v₀, v₁, v₂} := rfl
  have hv₀_lt : v₀ < gtNumVerts q := gtVert_lt (by decide) (spoilingA_lt he₁_lt he₂_lt ht)
  have hv₁_lt : v₁ < gtNumVerts q := gtVert_lt (by decide) (spoilingB_lt hq)
  have hv₂_lt : v₂ < gtNumVerts q := gtVert_lt (by decide) (spoilingC_lt hq)
  have hv01 : v₀ ≠ v₁ := gtVert_ne_of_div_ne (by decide) (spoilingA_lt he₁_lt he₂_lt ht)
    (spoilingB_lt hq)
  have hv12 : v₁ ≠ v₂ := gtVert_ne_of_div_ne (by decide) (spoilingB_lt hq) (spoilingC_lt hq)
  have hv02 : v₀ ≠ v₂ := gtVert_ne_of_div_ne (by decide) (spoilingA_lt he₁_lt he₂_lt ht)
    (spoilingC_lt hq)
  let rel (a b : ℕ) : Bool :=
    if a ∈ tripleOf t then
      if b ∈ tripleOf t then
        (a == v₀ && b == v₁) || (a == v₁ && b == v₂) || (a == v₂ && b == v₀)
      else false
    else
      if b ∈ tripleOf t then true
      else decide (π a < π b)
  let σ : ℕ → Bool := fun x => rel (edgeSrc q x) (edgeDst q x)
  have hrel_skew : ∀ a b, a < gtNumVerts q → b < gtNumVerts q → a ≠ b →
      rel b a = !rel a b := by
    intro a b ha hb hne
    have hπab := hπ_inj a b ha hb hne
    simp only [rel]
    by_cases haT : a ∈ tripleOf t <;> by_cases hbT : b ∈ tripleOf t
    · simp only [haT, hbT, ↓reduceIte]
      rw [hT_eq] at haT hbT
      simp only [Finset.mem_insert, Finset.mem_singleton] at haT hbT
      have hne01 : (v₀ == v₁) = false := beq_eq_false_iff_ne.2 hv01
      have hne10 : (v₁ == v₀) = false := beq_eq_false_iff_ne.2 hv01.symm
      have hne12 : (v₁ == v₂) = false := beq_eq_false_iff_ne.2 hv12
      have hne21 : (v₂ == v₁) = false := beq_eq_false_iff_ne.2 hv12.symm
      have hne02 : (v₀ == v₂) = false := beq_eq_false_iff_ne.2 hv02
      have hne20 : (v₂ == v₀) = false := beq_eq_false_iff_ne.2 hv02.symm
      rcases haT with rfl | rfl | rfl <;> rcases hbT with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [beq_self_eq_true, hne01, hne10, hne12, hne02]; rfl
      · simp only [beq_self_eq_true, hne01, hne21, hne02, hne20]; rfl
      · simp only [beq_self_eq_true, hne01, hne10, hne12, hne02]; rfl
      · exact absurd rfl hne
      · simp only [beq_self_eq_true, hne10, hne12, hne21, hne20]; rfl
      · simp only [beq_self_eq_true, hne01, hne21, hne02, hne20]; rfl
      · simp only [beq_self_eq_true, hne10, hne12, hne21, hne20]; rfl
      · exact absurd rfl hne
    · simp [haT, hbT]
    · simp [haT, hbT]
    · simp only [haT, hbT, ↓reduceIte]
      by_cases h1 : π a < π b <;> by_cases h2 : π b < π a
      · omega
      · simp [h1, h2]
      · simp [h1, h2]
      · omega
  have heval_lt : ∀ a b, a < gtNumVerts q → b < gtNumVerts q → a ≠ b →
      (σ (ltLit q a b).1 = (ltLit q a b).2 ↔ rel a b = true) := by
    intro a b ha hb hne
    by_cases h : a < b
    · simp [ltLit_of_lt h, σ, edgeSrc_edgeVar hb, edgeDst_edgeVar hb]
    · simp only [ltLit_of_le (Nat.le_of_not_lt h), σ, edgeSrc_edgeVar ha, edgeDst_edgeVar ha,
        hrel_skew a b ha hb hne]
      cases rel a b <;> decide
  have hfalse_σ : steps[u].clause.eval σ = false := by
    rw [Clause.eval_eq_false_iff] at hfalse ⊢
    intro l hl
    have hlP : l.1 ∈ P := hsub l hl
    have ha_used : edgeSrc q l.1 ∈ usedVerts :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hlP)
    have hb_used : edgeDst q l.1 ∈ usedVerts :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlP)
    have ha_not : edgeSrc q l.1 ∉ tripleOf t :=
      Finset.disjoint_right.1 hdisj ha_used
    have hb_not : edgeDst q l.1 ∉ tripleOf t :=
      Finset.disjoint_right.1 hdisj hb_used
    have heq : σ l.1 = orderAssign q π l.1 := by
      simp [σ, rel, ha_not, hb_not, orderAssign]
    rw [heq]
    exact hfalse l hl
  obtain ⟨c, hc_mem, hc_false, hc_avoid⟩ :=
    exists_falsified_leaf_avoiding hdag hreg hu hfalse_σ
  rw [mem_spoiledGT] at hc_mem
  rcases hc_mem with hnm | htr
  · rw [mem_noMaxClauses] at hnm
    obtain ⟨a, ha, rfl⟩ := hnm
    have hsat : (noMaxClause q a).eval σ = true := by
      rw [Clause.eval_eq_true_iff]
      by_cases haT : a ∈ tripleOf t
      · rw [hT_eq] at haT
        have hv0T : v₀ ∈ tripleOf t := hT_eq ▸ Finset.mem_insert_self _ _
        have hv1T : v₁ ∈ tripleOf t := hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        have hv2T : v₂ ∈ tripleOf t :=
          hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        simp only [Finset.mem_insert, Finset.mem_singleton] at haT
        rcases haT with rfl | rfl | rfl
        · refine ⟨ltLit q v₀ v₁, List.mem_map.2 ⟨v₁, List.mem_filter.2
            ⟨List.mem_range.2 hv₁_lt, decide_eq_true hv01.symm⟩, rfl⟩,
            (heval_lt v₀ v₁ hv₀_lt hv₁_lt hv01).2 ?_⟩
          simp only [rel, hv0T, hv1T, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.true_or]
        · refine ⟨ltLit q v₁ v₂, List.mem_map.2 ⟨v₂, List.mem_filter.2
            ⟨List.mem_range.2 hv₂_lt, decide_eq_true hv12.symm⟩, rfl⟩,
            (heval_lt v₁ v₂ hv₁_lt hv₂_lt hv12).2 ?_⟩
          simp only [rel, hv1T, hv2T, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true,
            Bool.true_or]
        · refine ⟨ltLit q v₂ v₀, List.mem_map.2 ⟨v₀, List.mem_filter.2
            ⟨List.mem_range.2 hv₀_lt, decide_eq_true hv02⟩, rfl⟩,
            (heval_lt v₂ v₀ hv₂_lt hv₀_lt hv02.symm).2 ?_⟩
          simp only [rel, hv2T, hv0T, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true]
      · have hv0T : v₀ ∈ tripleOf t := hT_eq ▸ Finset.mem_insert_self _ _
        have hne : a ≠ v₀ := fun h => haT (h ▸ hv0T)
        refine ⟨ltLit q a v₀, List.mem_map.2 ⟨v₀, List.mem_filter.2
          ⟨List.mem_range.2 hv₀_lt, decide_eq_true hne.symm⟩, rfl⟩,
          (heval_lt a v₀ ha hv₀_lt hne).2 ?_⟩
        simp only [rel, haT, hv0T, ↓reduceIte]
    exact Bool.noConfusion (hc_false.symm.trans hsat)
  · rw [mem_transClauses] at htr
    obtain ⟨a, ha, b, hb, d, hd, hab, hbd, had, htr⟩ := htr
    have hsub_base : ∀ l ∈ baseTransClause q a b d, l ∈ c :=
      baseTransClause_subset_of_mem_transClausesFor htr
    have hba_f : rel b a = false := by
      have h1 := (Clause.eval_eq_false_iff σ c).1 hc_false (ltLit q b a)
        (hsub_base _ (mem_baseTransClause.2 (Or.inl rfl)))
      exact Bool.eq_false_iff.2 fun h => h1 ((heval_lt b a hb ha hab.symm).2 h)
    have hdb_f : rel d b = false := by
      have h1 := (Clause.eval_eq_false_iff σ c).1 hc_false (ltLit q d b)
        (hsub_base _ (mem_baseTransClause.2 (Or.inr (Or.inl rfl))))
      exact Bool.eq_false_iff.2 fun h => h1 ((heval_lt d b hd hb hbd.symm).2 h)
    have had_f : rel a d = false := by
      have h1 := (Clause.eval_eq_false_iff σ c).1 hc_false (ltLit q a d)
        (hsub_base _ (mem_baseTransClause.2 (Or.inr (Or.inr rfl))))
      exact Bool.eq_false_iff.2 fun h => h1 ((heval_lt a d ha hd had).2 h)
    have hab_t : rel a b = true := by
      have h := hrel_skew a b ha hb hab
      rw [hba_f] at h
      cases hr : rel a b
      · rw [hr] at h; cases h
      · rfl
    have hbd_t : rel b d = true := by
      have h := hrel_skew b d hb hd hbd
      rw [hdb_f] at h
      cases hr : rel b d
      · rw [hr] at h; cases h
      · rfl
    have hall_in : a ∈ tripleOf t ∧ b ∈ tripleOf t ∧ d ∈ tripleOf t := by
      by_cases haT : a ∈ tripleOf t <;> by_cases hbT : b ∈ tripleOf t <;>
        by_cases hdT : d ∈ tripleOf t
      · exact ⟨haT, hbT, hdT⟩
      · simp [rel, hbT, hdT] at hbd_t
      · simp [rel, haT, hbT] at hab_t
      · simp [rel, haT, hbT] at hab_t
      · simp [rel, haT, hdT] at had_f
      · simp [rel, hbT, hdT] at hbd_t
      · simp [rel, haT, hdT] at had_f
      · simp only [rel, haT, hbT, hdT, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
          at hab_t hbd_t had_f
        omega
    have hset_eq : ∀ z, z ∈ [a, b, d] ↔ z = v₀ ∨ z = v₁ ∨ z = v₂ := by
      have h1 := hall_in.1
      have h2 := hall_in.2.1
      have h3 := hall_in.2.2
      simp only [tripleOf, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
      exact triple_perm hab hbd had h1 h2 h3
    have he_in_c : edgeVar q e₁ e₂ ∈ Clause.vars c :=
      mem_vars_of_mem_transClausesFor_spoiling hq he_lt he₂_lt ht hset_eq htr
    exact hc_avoid (edgeVar q e₁ e₂) (hP_after _ heP) he_not he_in_c

/-- A partial orientation `H : List (ℕ × ℕ)` admits a strict total order `π` on `{0, …, n - 1}`. -/
private def HasAcyclicOrder (q : ℕ) (H : List (ℕ × ℕ)) : Prop :=
  ∃ π : ℕ → ℕ, (∀ a b, a < gtNumVerts q → b < gtNumVerts q → a ≠ b → π a ≠ π b) ∧
    ∀ p ∈ H, π p.1 < π p.2

/-- Edge-variable set of a partial orientation `H`. -/
private def edgeSet (q : ℕ) (H : List (ℕ × ℕ)) : Finset ℕ :=
  (H.map fun p => (ltLit q p.1 p.2).1).toFinset

/-- Vertex set of a partial orientation `H`. -/
private def vertSet (H : List (ℕ × ℕ)) : Finset ℕ :=
  (H.flatMap fun p => [p.1, p.2]).toFinset

private theorem le_sum_of_mem_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | hxs
    · simp only [List.sum_cons]; omega
    · have := ih hxs; simp only [List.sum_cons]; omega

/-- **One-edge acyclic extension lemma**: if `H` admits an acyclic total order but `(b, a) :: H`
does not, then both `a` and `b` already appear in `vertSet H`. -/
private theorem mem_vertSet_of_not_hasAcyclicOrder {q a b : ℕ} {H : List (ℕ × ℕ)}
    (_ha : a < gtNumVerts q) (hb : b < gtNumVerts q) (hab : a ≠ b)
    (hH : HasAcyclicOrder q H) (hno : ¬ HasAcyclicOrder q ((b, a) :: H)) :
    a ∈ vertSet H ∧ b ∈ vertSet H := by
  obtain ⟨π, hπ_inj, hπ_H⟩ := hH
  constructor
  · by_contra ha_not
    let M := ((List.range (gtNumVerts q)).map π).sum + 1
    let π' : ℕ → ℕ := fun v => if v = a then M else π v
    have hlt_M : ∀ v < gtNumVerts q, π v < M := fun v hv => by
      have : π v ≤ ((List.range (gtNumVerts q)).map π).sum :=
        le_sum_of_mem_nat (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩)
      omega
    apply hno
    refine ⟨π', fun x y hx hy hxy => ?_, fun p hp => ?_⟩
    · simp only [π']
      split_ifs with hxa hya
      · exact absurd (hxa.trans hya.symm) hxy
      · exact ne_of_gt (hlt_M y hy)
      · exact ne_of_lt (hlt_M x hx)
      · exact hπ_inj x y hx hy hxy
    · rcases List.mem_cons.1 hp with rfl | hp'
      · simp only [π', ite_eq_right hab.symm, ite_eq_left rfl]
        exact hlt_M b hb
      · have h1 : p.1 ≠ a := fun h => ha_not (List.mem_toFinset.2 (List.mem_flatMap.2
          ⟨p, hp', by simp [h]⟩))
        have h2 : p.2 ≠ a := fun h => ha_not (List.mem_toFinset.2 (List.mem_flatMap.2
          ⟨p, hp', by simp [h]⟩))
        simpa [π', h1, h2] using hπ_H p hp'
  · by_contra hb_not
    let π' : ℕ → ℕ := fun v => if v = b then 0 else π v + 1
    apply hno
    refine ⟨π', fun x y hx hy hxy => ?_, fun p hp => ?_⟩
    · simp only [π']
      split_ifs with hxb hyb
      · exact absurd (hxb.trans hyb.symm) hxy
      · omega
      · omega
      · have := hπ_inj x y hx hy hxy; omega
    · rcases List.mem_cons.1 hp with rfl | hp'
      · simp [π', hab]
      · have h1 : p.1 ≠ b := fun h => hb_not (List.mem_toFinset.2 (List.mem_flatMap.2
          ⟨p, hp', by simp [h]⟩))
        have h2 : p.2 ≠ b := fun h => hb_not (List.mem_toFinset.2 (List.mem_flatMap.2
          ⟨p, hp', by simp [h]⟩))
        have := hπ_H p hp'
        simp [π', h1, h2]; omega

/-- Bounding edge count by vertex count:
`2 * (edgeSet q H).card ≤ (vertSet H).card * ((vertSet H).card - 1)`. -/
private theorem two_mul_card_edgeSet_le_sq_card_vertSet {q : ℕ} {H : List (ℕ × ℕ)}
    (hH_lt : ∀ p ∈ H, p.1 < gtNumVerts q ∧ p.2 < gtNumVerts q ∧ p.1 ≠ p.2) :
    2 * (edgeSet q H).card ≤ (vertSet H).card * ((vertSet H).card - 1) := by
  classical
  let pairs1 : Finset (ℕ × ℕ) := (edgeSet q H).image fun e => (edgeSrc q e, edgeDst q e)
  let pairs2 : Finset (ℕ × ℕ) := (edgeSet q H).image fun e => (edgeDst q e, edgeSrc q e)
  have he_spec : ∀ e ∈ edgeSet q H, ∃ a b, a < b ∧ b < gtNumVerts q ∧ e = edgeVar q a b ∧
      a ∈ vertSet H ∧ b ∈ vertSet H := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    obtain ⟨h1, h2, hne⟩ := hH_lt p hp
    have hv1 : p.1 ∈ vertSet H := List.mem_toFinset.2 (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
    have hv2 : p.2 ∈ vertSet H := List.mem_toFinset.2 (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ⟨p.1, p.2, hlt, h2, by rw [ltLit_of_lt hlt], hv1, hv2⟩
    · exact ⟨p.2, p.1, hlt, h1, by rw [ltLit_of_le hlt.le], hv2, hv1⟩
  have hcard1 : pairs1.card = (edgeSet q H).card := by
    refine Finset.card_image_of_injOn fun e he e' he' hpair => ?_
    obtain ⟨a, b, -, hb, rfl, -, -⟩ := he_spec e he
    obtain ⟨a', b', -, hb', rfl, -, -⟩ := he_spec e' he'
    simp only [edgeSrc_edgeVar hb, edgeDst_edgeVar hb, edgeSrc_edgeVar hb', edgeDst_edgeVar hb',
      Prod.mk.injEq] at hpair
    rw [hpair.1, hpair.2]
  have hcard2 : pairs2.card = (edgeSet q H).card := by
    refine Finset.card_image_of_injOn fun e he e' he' hpair => ?_
    obtain ⟨a, b, -, hb, rfl, -, -⟩ := he_spec e he
    obtain ⟨a', b', -, hb', rfl, -, -⟩ := he_spec e' he'
    simp only [edgeSrc_edgeVar hb, edgeDst_edgeVar hb, edgeSrc_edgeVar hb', edgeDst_edgeVar hb',
      Prod.mk.injEq] at hpair
    rw [hpair.1, hpair.2]
  have hdisj : Disjoint pairs1 pairs2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp1
    obtain ⟨e', he', heq⟩ := Finset.mem_image.1 hp2
    obtain ⟨a, b, hab, hb, rfl, -, -⟩ := he_spec e he
    obtain ⟨a', b', hab', hb', rfl, -, -⟩ := he_spec e' he'
    simp only [edgeSrc_edgeVar hb, edgeDst_edgeVar hb, edgeSrc_edgeVar hb', edgeDst_edgeVar hb',
      Prod.mk.injEq] at heq
    omega
  let offDiag : Finset (ℕ × ℕ) := (vertSet H ×ˢ vertSet H).filter fun p => p.1 ≠ p.2
  have hsub : pairs1 ∪ pairs2 ⊆ offDiag := by
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with hp | hp
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨a, b, hab, hb, rfl, haV, hbV⟩ := he_spec e he
      simp [offDiag, edgeSrc_edgeVar hb, edgeDst_edgeVar hb, haV, hbV, ne_of_lt hab]
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨a, b, hab, hb, rfl, haV, hbV⟩ := he_spec e he
      simp [offDiag, edgeSrc_edgeVar hb, edgeDst_edgeVar hb, haV, hbV, ne_of_gt hab]
  have hoff_card : offDiag.card = (vertSet H).card * ((vertSet H).card - 1) := by
    have hdiag : ((vertSet H ×ˢ vertSet H).filter fun p => p.1 = p.2).card = (vertSet H).card := by
      have heq : ((vertSet H ×ˢ vertSet H).filter fun p => p.1 = p.2) =
          (vertSet H).image fun a => (a, a) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hx, _⟩, hxy⟩ => ⟨x, hx, rfl, hxy⟩,
          fun ⟨a, ha, h1, h2⟩ => ⟨⟨h1 ▸ ha, h2 ▸ ha⟩, h1.symm.trans h2⟩⟩
      rw [heq, Finset.card_image_of_injOn fun _ _ _ _ h => (Prod.mk.inj h).1]
    have hpart := Finset.card_filter_add_card_filter_not (s := vertSet H ×ˢ vertSet H)
      (p := fun p : ℕ × ℕ => p.1 = p.2)
    have hprod : (vertSet H ×ˢ vertSet H).card = (vertSet H).card * (vertSet H).card :=
      Finset.card_product _ _
    have hoff_eq : offDiag = (vertSet H ×ˢ vertSet H).filter (fun p => ¬ p.1 = p.2) := rfl
    rw [← hoff_eq, hdiag, hprod] at hpart
    cases hv : (vertSet H).card with
    | zero =>
      rw [hv] at hpart
      simp only [zero_tsub, mul_zero] at hpart ⊢
      omega
    | succ k =>
      rw [hv] at hpart
      have hsq : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      rw [hsq] at hpart
      simp only [Nat.add_sub_cancel]
      omega
  calc 2 * (edgeSet q H).card = pairs1.card + pairs2.card := by omega
    _ = (pairs1 ∪ pairs2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ offDiag.card := Finset.card_le_card hsub
    _ = (vertSet H).card * ((vertSet H).card - 1) := hoff_card

private theorem eq_of_fst_eq_of_not_isTautology {c : Clause ℕ} (hnt : ¬ Clause.IsTautology c)
    {l₁ l₂ : Literal ℕ} (h1 : l₁ ∈ c) (h2 : l₂ ∈ c) (hfst : l₁.1 = l₂.1) : l₁ = l₂ := by
  obtain ⟨v₁, b₁⟩ := l₁; obtain ⟨v₂, b₂⟩ := l₂
  dsimp only at hfst; subst hfst
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd ⟨v₁, h2, h1⟩ hnt
  · exact absurd ⟨v₁, h1, h2⟩ hnt
  · rfl

/-- **Exponential regular resolution lower bound**: for every `M ≥ 1` and `q = 4 * M ^ 2 + 1`,
every regular resolution refutation of `spoiledGT q` has size at least `2 ^ M`. -/
theorem regular_refutation_spoiledGT_lower_bound {M : ℕ} (hM : 1 ≤ M)
    {steps : List (ResStep ℕ)} (hreg : IsRegularResRefutation (spoiledGT (4 * M ^ 2 + 1)) steps) :
    2 ^ M ≤ steps.length := by
  classical
  set d := 2 * M ^ 2
  set q := 4 * M ^ 2 + 1
  have hq : 1 ≤ q := by dsimp only [q]; omega
  have h2d_lt : 2 * d < q := by dsimp only [d, q]; omega
  obtain ⟨steps', href', hlen', -, hreg_fn, hreach'⟩ := hreg.1.prune
  have hreg' : IsRegular steps' := hreg_fn hreg.2
  have hdag' : IsResDAG (spoiledGT q) steps' := href'.1.1
  have hpos' : 0 < steps'.length := href'.2.1
  have hlast' : steps'[steps'.length - 1].clause = [] := href'.2.2
  have hnt' : ∀ k (hk : k < steps'.length), ¬ Clause.IsTautology steps'[k].clause := by
    intro k hk
    obtain ⟨p⟩ := hreach' k hk
    exact hdag'.not_isTautology_of_reach p (by rintro ⟨x, h1, -⟩; rw [hlast'] at h1; cases h1)
  let targetSet (H : List (ℕ × ℕ)) : Finset ℕ :=
    (Finset.range steps'.length).filter fun w =>
      ∃ hw : w < steps'.length,
        (Clause.vars (steps'[w]'hw).clause).toFinset.card = d ∧
        ∀ p ∈ H, ltLit q p.2 p.1 ∈ (steps'[w]'hw).clause
  have hbranch : ∀ (r : ℕ) (u : ℕ) (hu : u < steps'.length) (H : List (ℕ × ℕ)),
      (∀ p ∈ H, p.1 < gtNumVerts q ∧ p.2 < gtNumVerts q ∧ p.1 ≠ p.2) →
      edgeSet q H = (Clause.vars (steps'[u]'hu).clause).toFinset →
      (edgeSet q H).card + r = d →
      (∀ x ∈ edgeSet q H, ∃ w, StepReachPlus steps' u w ∧ stepPivot steps' w = some x) →
      (∀ p ∈ H, ltLit q p.2 p.1 ∈ (steps'[u]'hu).clause) →
      HasAcyclicOrder q H →
      2 ^ ((2 * M - (vertSet H).card) / 2) ≤ (targetSet H).card := by
    intro r
    induction r with
    | zero =>
      intro u hu H hH_lt hedge hcard _ hlit _
      have h2d : 2 * d ≤ (vertSet H).card * ((vertSet H).card - 1) := by
        have h1 := two_mul_card_edgeSet_le_sq_card_vertSet hH_lt
        omega
      have hv_gt : 2 * M < (vertSet H).card := by
        by_contra hle
        have h1 : (vertSet H).card ≤ 2 * M := Nat.le_of_not_lt hle
        have h2 : (vertSet H).card * ((vertSet H).card - 1) < (2 * M) * (2 * M) := by
          have : (vertSet H).card - 1 < 2 * M := by omega
          calc (vertSet H).card * ((vertSet H).card - 1)
              ≤ (2 * M) * ((vertSet H).card - 1) := Nat.mul_le_mul_right _ h1
            _ < (2 * M) * (2 * M) := Nat.mul_lt_mul_of_pos_left this (by omega)
        have h3 : (2 * M) * (2 * M) = 2 * d := by simp only [d]; ring
        omega
      have hexp0 : (2 * M - (vertSet H).card) / 2 = 0 := by omega
      rw [hexp0, Nat.pow_zero]
      have hu_mem : u ∈ targetSet H := by
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hu, hu, ?_, hlit⟩
        rw [← hedge]; omega
      exact Finset.one_le_card.2 ⟨u, hu_mem⟩
    | succ r ih =>
      intro u hu H hH_lt hedge hcard hafter hlit hacyc
      obtain ⟨π, hπ_inj, hπ_H⟩ := hacyc
      have hfalse_u : (steps'[u]'hu).clause.eval (orderAssign q π) = false := by
        rw [Clause.eval_eq_false_iff]
        intro l hl
        have hl_in : l.1 ∈ edgeSet q H := by
          rw [hedge, List.mem_toFinset]; exact Clause.mem_vars.2 ⟨l.2, hl⟩
        obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 (List.mem_toFinset.1 hl_in)
        obtain ⟨hp1, hp2, hpne⟩ := hH_lt p hp
        have hlit_p : ltLit q p.2 p.1 ∈ (steps'[u]'hu).clause := hlit p hp
        have hfst_eq : (ltLit q p.2 p.1).1 = l.1 := by
          rw [ltLit_symm hpne]; exact hpeq
        have hl_eq : l = ltLit q p.2 p.1 :=
          eq_of_fst_eq_of_not_isTautology (hnt' u hu) hl hlit_p hfst_eq.symm
        rw [hl_eq]
        have hltp : π p.1 < π p.2 := hπ_H p hp
        intro heq
        have := (eval_ltLit_orderAssign hp2 hp1 (hπ_inj p.2 p.1 hp2 hp1 hpne.symm)).1 heq
        omega
      obtain ⟨_, hval⟩ := hdag' u hu
      cases hj : (steps'[u]'hu).just with
      | init =>
        exfalso
        rw [hj] at hval
        obtain ⟨c, hc, hset⟩ := hval
        have hc_false : c.eval (orderAssign q π) = false := by
          rwa [hset.eval_eq]
        rw [mem_spoiledGT] at hc
        rcases hc with hnm | htr
        · rw [mem_noMaxClauses] at hnm
          obtain ⟨v, hv, rfl⟩ := hnm
          have hcard_nm : (Clause.vars (noMaxClause q v)).toFinset.card = gtNumVerts q - 1 := by
            have hinj : Set.InjOn (fun w => (ltLit q v w).1)
                ((List.range (gtNumVerts q)).filter (· ≠ v)).toFinset := by
              intro w₁ hw₁ w₂ hw₂ heq
              simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
                decide_eq_true_eq] at hw₁ hw₂
              rcases ltLit_fst_inj hv hw₁.1 hv hw₂.1 heq with ⟨-, h⟩ | ⟨h, -⟩
              · exact h
              · exact absurd h.symm hw₂.2
            have heq_set : (Clause.vars (noMaxClause q v)).toFinset =
                ((List.range (gtNumVerts q)).filter (· ≠ v)).toFinset.image
                  fun w => (ltLit q v w).1 := by
              ext x
              simp only [List.mem_toFinset, Clause.mem_vars, mem_noMaxClause, Finset.mem_image,
                List.mem_filter, List.mem_range, decide_eq_true_eq]
              constructor
              · rintro ⟨b, w, hw, hne, heq⟩
                exact ⟨w, ⟨hw, hne⟩, congrArg Prod.fst heq⟩
              · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
                exact ⟨(ltLit q v w).2, w, hw, hne, rfl⟩
            rw [heq_set, Finset.card_image_of_injOn hinj]
            have hnod : ((List.range (gtNumVerts q)).filter (· ≠ v)).Nodup :=
              List.nodup_range.filter _
            rw [List.toFinset_card_of_nodup hnod]
            have hsub : ((List.range (gtNumVerts q)).filter (· ≠ v)).toFinset =
                (List.range (gtNumVerts q)).toFinset.erase v := by
              ext w; simp [Finset.mem_erase, and_comm]
            rw [← List.toFinset_card_of_nodup hnod, hsub,
              Finset.card_erase_of_mem (List.mem_toFinset.2 (List.mem_range.2 hv)),
              List.toFinset_card_of_nodup List.nodup_range, List.length_range]
          have hvars_eq : (Clause.vars (noMaxClause q v)).toFinset =
              (Clause.vars (steps'[u]'hu).clause).toFinset := by
            ext x
            simp only [List.mem_toFinset, Clause.mem_vars]
            exact exists_congr fun b => hset (x, b)
          rw [hvars_eq, ← hedge, gtNumVerts_eq] at hcard_nm
          omega
        · rw [mem_transClauses] at htr
          obtain ⟨a, ha, b, hb, w, hw, hab, hbw, haw, htr⟩ := htr
          have hsub_base : ∀ l ∈ baseTransClause q a b w, l ∈ c :=
            baseTransClause_subset_of_mem_transClausesFor htr
          have hf1 := (Clause.eval_eq_false_iff _ c).1 hc_false (ltLit q b a)
            (hsub_base _ (mem_baseTransClause.2 (Or.inl rfl)))
          have hf2 := (Clause.eval_eq_false_iff _ c).1 hc_false (ltLit q w b)
            (hsub_base _ (mem_baseTransClause.2 (Or.inr (Or.inl rfl))))
          have hf3 := (Clause.eval_eq_false_iff _ c).1 hc_false (ltLit q a w)
            (hsub_base _ (mem_baseTransClause.2 (Or.inr (Or.inr rfl))))
          have h1 : ¬ π b < π a := fun h =>
            hf1 ((eval_ltLit_orderAssign hb ha (hπ_inj b a hb ha hab.symm)).2 h)
          have h2 : ¬ π w < π b := fun h =>
            hf2 ((eval_ltLit_orderAssign hw hb (hπ_inj w b hw hb hbw.symm)).2 h)
          have h3 : ¬ π a < π w := fun h =>
            hf3 ((eval_ltLit_orderAssign ha hw (hπ_inj a w ha hw haw)).2 h)
          have hne1 := hπ_inj a b ha hb hab
          have hne2 := hπ_inj b w hb hw hbw
          omega
      | resolve i j e =>
        rw [hj] at hval
        obtain ⟨hi_u, hj_u, hres⟩ := hval
        have hi : i < steps'.length := hi_u.trans hu
        have hj' : j < steps'.length := hj_u.trans hu
        have he_not : e ∉ edgeSet q H := by
          rw [hedge, List.mem_toFinset]; exact hres.not_mem_vars
        have he_vars : e ∈ (spoiledGT q).vars :=
          hdag'.pivot_mem_vars hu (by rw [stepPivot_eq_just_pivot hu, hj]; rfl)
        obtain ⟨a, b, hab, hb_lt, rfl⟩ := mem_vars_spoiledGT he_vars
        have ha_lt : a < gtNumVerts q := hab.trans hb_lt
        let HL : List (ℕ × ℕ) := (b, a) :: H
        let HR : List (ℕ × ℕ) := (a, b) :: H
        have hlit_ab : ltLit q a b = (edgeVar q a b, true) := ltLit_of_lt hab
        have hlit_ba : ltLit q b a = (edgeVar q a b, false) := ltLit_of_le hab.le
        have hedgeL : edgeSet q HL = insert (edgeVar q a b) (edgeSet q H) := by
          simp [HL, edgeSet, hlit_ba]
        have hedgeR : edgeSet q HR = insert (edgeVar q a b) (edgeSet q H) := by
          simp [HR, edgeSet, hlit_ab]
        have hcardL : (edgeSet q HL).card + r = d := by
          rw [hedgeL, Finset.card_insert_of_notMem he_not]; omega
        have hcardR : (edgeSet q HR).card + r = d := by
          rw [hedgeR, Finset.card_insert_of_notMem he_not]; omega
        have hHL_lt : ∀ p ∈ HL, p.1 < gtNumVerts q ∧ p.2 < gtNumVerts q ∧ p.1 ≠ p.2 := by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · exact ⟨hb_lt, ha_lt, ne_of_gt hab⟩
          · exact hH_lt p hp'
        have hHR_lt : ∀ p ∈ HR, p.1 < gtNumVerts q ∧ p.2 < gtNumVerts q ∧ p.1 ≠ p.2 := by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp'
          · exact ⟨ha_lt, hb_lt, ne_of_lt hab⟩
          · exact hH_lt p hp'
        have hcall_L : HasAcyclicOrder q HL →
            2 ^ ((2 * M - (vertSet HL).card) / 2) ≤ (targetSet HL).card := by
          intro hacycL
          obtain ⟨πL, hπL_inj, hπL_H⟩ := hacycL
          have hsub_i : ∀ l ∈ (steps'[i]'hi).clause, l.1 ∈ edgeSet q HL := by
            intro l hl
            rw [hedgeL]
            by_cases heq : l = (edgeVar q a b, true)
            · rw [heq]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (by
                rw [hedge, List.mem_toFinset]
                exact Clause.mem_vars.2 ⟨l.2, (hres.2.2.2.2 l).2 (Or.inl ⟨hl, heq⟩)⟩)
          have hlit_i_all : ∀ l ∈ (steps'[i]'hi).clause,
              l = ltLit q a b ∨ l ∈ (steps'[u]'hu).clause := by
            intro l hl
            by_cases heq : l = (edgeVar q a b, true)
            · exact Or.inl (heq.trans hlit_ab.symm)
            · exact Or.inr ((hres.2.2.2.2 l).2 (Or.inl ⟨hl, heq⟩))
          have hfalse_i : (steps'[i]'hi).clause.eval (orderAssign q πL) = false := by
            rw [Clause.eval_eq_false_iff]
            intro l hl
            rcases hlit_i_all l hl with rfl | hlu
            · have hba : πL b < πL a := hπL_H (b, a) List.mem_cons_self
              intro heq
              have := (eval_ltLit_orderAssign ha_lt hb_lt
                (hπL_inj a b ha_lt hb_lt (ne_of_lt hab))).1 heq
              omega
            · have hl_in : l.1 ∈ edgeSet q H := by
                rw [hedge, List.mem_toFinset]; exact Clause.mem_vars.2 ⟨l.2, hlu⟩
              obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 (List.mem_toFinset.1 hl_in)
              obtain ⟨hp1, hp2, hpne⟩ := hH_lt p hp
              have hlit_p := hlit p hp
              have hfst : (ltLit q p.2 p.1).1 = l.1 := by rw [ltLit_symm hpne]; exact hpeq
              have hl_eq : l = ltLit q p.2 p.1 :=
                eq_of_fst_eq_of_not_isTautology (hnt' u hu) hlu hlit_p hfst.symm
              rw [hl_eq]
              have hltp := hπL_H p (List.mem_cons_of_mem _ hp)
              intro heq
              have := (eval_ltLit_orderAssign hp2 hp1 (hπL_inj p.2 p.1 hp2 hp1 hpne.symm)).1 heq
              omega
          have hafterL : ∀ x ∈ edgeSet q HL,
              ∃ w, StepReachPlus steps' i w ∧ stepPivot steps' w = some x := by
            intro x hx
            rw [hedgeL, Finset.mem_insert] at hx
            have hedge_iu : StepEdge steps' i u := ⟨hi_u, hu, j, edgeVar q a b, Or.inl hj⟩
            rcases hx with rfl | hx'
            · exact ⟨u, StepReachPlus.of_edge hedge_iu,
                by rw [stepPivot_eq_just_pivot hu, hj]; rfl⟩
            · obtain ⟨w, huw, hw⟩ := hafter x hx'
              exact ⟨w, StepReach.trans_plus ⟨.cons hedge_iu (.nil u hu)⟩ huw, hw⟩
          have hwall := forgetting_wall hq hdag' hreg' hi (by omega) hafterL hsub_i hπL_inj hfalse_i
          have hedge_i : edgeSet q HL = (Clause.vars (steps'[i]'hi).clause).toFinset := by
            ext x
            constructor
            · intro hx; exact List.mem_toFinset.2 (hwall x hx)
            · intro hx
              obtain ⟨pol, hpol⟩ := Clause.mem_vars.1 (List.mem_toFinset.1 hx)
              exact hsub_i (x, pol) hpol
          have hlit_i : ∀ p ∈ HL, ltLit q p.2 p.1 ∈ (steps'[i]'hi).clause := by
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp'
            · rw [hlit_ab]; exact hres.1
            · have hp_in : (ltLit q p.2 p.1).1 ∈ Clause.vars (steps'[i]'hi).clause := by
                rw [← List.mem_toFinset, ← hedge_i, hedgeL]
                refine Finset.mem_insert_of_mem ?_
                have hne := (hH_lt p hp').2.2
                rw [ltLit_symm hne]
                exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp', rfl⟩)
              obtain ⟨pol, hpol⟩ := Clause.mem_vars.1 hp_in
              have hne_e : ((ltLit q p.2 p.1).1, pol) ≠ (edgeVar q a b, true) := by
                intro heq
                have hf : (ltLit q p.2 p.1).1 = edgeVar q a b := congrArg Prod.fst heq
                have hne := (hH_lt p hp').2.2
                rw [ltLit_symm hne] at hf
                exact he_not (hf ▸ List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp', rfl⟩))
              have hmem_u : ((ltLit q p.2 p.1).1, pol) ∈ (steps'[u]'hu).clause :=
                (hres.2.2.2.2 _).2 (Or.inl ⟨hpol, hne_e⟩)
              have heq_lit : ((ltLit q p.2 p.1).1, pol) = ltLit q p.2 p.1 :=
                eq_of_fst_eq_of_not_isTautology (hnt' u hu) hmem_u (hlit p hp') rfl
              rwa [heq_lit] at hpol
          exact ih i hi HL hHL_lt hedge_i hcardL hafterL hlit_i ⟨πL, hπL_inj, hπL_H⟩
        have hcall_R : HasAcyclicOrder q HR →
            2 ^ ((2 * M - (vertSet HR).card) / 2) ≤ (targetSet HR).card := by
          intro hacycR
          obtain ⟨πR, hπR_inj, hπR_H⟩ := hacycR
          have hsub_j : ∀ l ∈ (steps'[j]'hj').clause, l.1 ∈ edgeSet q HR := by
            intro l hl
            rw [hedgeR]
            by_cases heq : l = (edgeVar q a b, false)
            · rw [heq]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (by
                rw [hedge, List.mem_toFinset]
                exact Clause.mem_vars.2 ⟨l.2, (hres.2.2.2.2 l).2 (Or.inr ⟨hl, heq⟩)⟩)
          have hlit_j_all : ∀ l ∈ (steps'[j]'hj').clause,
              l = ltLit q b a ∨ l ∈ (steps'[u]'hu).clause := by
            intro l hl
            by_cases heq : l = (edgeVar q a b, false)
            · exact Or.inl (heq.trans hlit_ba.symm)
            · exact Or.inr ((hres.2.2.2.2 l).2 (Or.inr ⟨hl, heq⟩))
          have hfalse_j : (steps'[j]'hj').clause.eval (orderAssign q πR) = false := by
            rw [Clause.eval_eq_false_iff]
            intro l hl
            rcases hlit_j_all l hl with rfl | hlu
            · have hab' : πR a < πR b := hπR_H (a, b) List.mem_cons_self
              intro heq
              have := (eval_ltLit_orderAssign hb_lt ha_lt
                (hπR_inj b a hb_lt ha_lt (ne_of_gt hab))).1 heq
              omega
            · have hl_in : l.1 ∈ edgeSet q H := by
                rw [hedge, List.mem_toFinset]; exact Clause.mem_vars.2 ⟨l.2, hlu⟩
              obtain ⟨p, hp, hpeq⟩ := List.mem_map.1 (List.mem_toFinset.1 hl_in)
              obtain ⟨hp1, hp2, hpne⟩ := hH_lt p hp
              have hlit_p := hlit p hp
              have hfst : (ltLit q p.2 p.1).1 = l.1 := by rw [ltLit_symm hpne]; exact hpeq
              have hl_eq : l = ltLit q p.2 p.1 :=
                eq_of_fst_eq_of_not_isTautology (hnt' u hu) hlu hlit_p hfst.symm
              rw [hl_eq]
              have hltp := hπR_H p (List.mem_cons_of_mem _ hp)
              intro heq
              have := (eval_ltLit_orderAssign hp2 hp1 (hπR_inj p.2 p.1 hp2 hp1 hpne.symm)).1 heq
              omega
          have hafterR : ∀ x ∈ edgeSet q HR,
              ∃ w, StepReachPlus steps' j w ∧ stepPivot steps' w = some x := by
            intro x hx
            rw [hedgeR, Finset.mem_insert] at hx
            have hedge_ju : StepEdge steps' j u := ⟨hj_u, hu, i, edgeVar q a b, Or.inr hj⟩
            rcases hx with rfl | hx'
            · exact ⟨u, StepReachPlus.of_edge hedge_ju,
                by rw [stepPivot_eq_just_pivot hu, hj]; rfl⟩
            · obtain ⟨w, huw, hw⟩ := hafter x hx'
              exact ⟨w, StepReach.trans_plus ⟨.cons hedge_ju (.nil u hu)⟩ huw, hw⟩
          have hwall :=
            forgetting_wall hq hdag' hreg' hj' (by omega) hafterR hsub_j hπR_inj hfalse_j
          have hedge_j : edgeSet q HR = (Clause.vars (steps'[j]'hj').clause).toFinset := by
            ext x
            constructor
            · intro hx; exact List.mem_toFinset.2 (hwall x hx)
            · intro hx
              obtain ⟨pol, hpol⟩ := Clause.mem_vars.1 (List.mem_toFinset.1 hx)
              exact hsub_j (x, pol) hpol
          have hlit_j : ∀ p ∈ HR, ltLit q p.2 p.1 ∈ (steps'[j]'hj').clause := by
            intro p hp
            rcases List.mem_cons.1 hp with rfl | hp'
            · rw [hlit_ba]; exact hres.2.2.1
            · have hp_in : (ltLit q p.2 p.1).1 ∈ Clause.vars (steps'[j]'hj').clause := by
                rw [← List.mem_toFinset, ← hedge_j, hedgeR]
                refine Finset.mem_insert_of_mem ?_
                have hne := (hH_lt p hp').2.2
                rw [ltLit_symm hne]
                exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp', rfl⟩)
              obtain ⟨pol, hpol⟩ := Clause.mem_vars.1 hp_in
              have hne_e : ((ltLit q p.2 p.1).1, pol) ≠ (edgeVar q a b, false) := by
                intro heq
                have hf : (ltLit q p.2 p.1).1 = edgeVar q a b := congrArg Prod.fst heq
                have hne := (hH_lt p hp').2.2
                rw [ltLit_symm hne] at hf
                exact he_not (hf ▸ List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp', rfl⟩))
              have hmem_u : ((ltLit q p.2 p.1).1, pol) ∈ (steps'[u]'hu).clause :=
                (hres.2.2.2.2 _).2 (Or.inr ⟨hpol, hne_e⟩)
              have heq_lit : ((ltLit q p.2 p.1).1, pol) = ltLit q p.2 p.1 :=
                eq_of_fst_eq_of_not_isTautology (hnt' u hu) hmem_u (hlit p hp') rfl
              rwa [heq_lit] at hpol
          exact ih j hj' HR hHR_lt hedge_j hcardR hafterR hlit_j ⟨πR, hπR_inj, hπR_H⟩
        have hsubL : targetSet HL ⊆ targetSet H := by
          intro w hw
          simp only [targetSet, Finset.mem_filter] at hw ⊢
          obtain ⟨hrng, hw_lt, hcd, hll⟩ := hw
          exact ⟨hrng, hw_lt, hcd, fun p hp => hll p (List.mem_cons_of_mem _ hp)⟩
        have hsubR : targetSet HR ⊆ targetSet H := by
          intro w hw
          simp only [targetSet, Finset.mem_filter] at hw ⊢
          obtain ⟨hrng, hw_lt, hcd, hll⟩ := hw
          exact ⟨hrng, hw_lt, hcd, fun p hp => hll p (List.mem_cons_of_mem _ hp)⟩
        have hdisj_LR : Disjoint (targetSet HL) (targetSet HR) := by
          rw [Finset.disjoint_left]
          intro w hwL hwR
          simp only [targetSet, Finset.mem_filter] at hwL hwR
          obtain ⟨-, hw_lt, -, hL⟩ := hwL
          obtain ⟨-, hwR_lt, -, hR⟩ := hwR
          have h1 : (edgeVar q a b, true) ∈ (steps'[w]'hw_lt).clause := by
            rw [← hlit_ab]; exact hL (b, a) List.mem_cons_self
          have h2 : (edgeVar q a b, false) ∈ (steps'[w]'hw_lt).clause := by
            rw [← hlit_ba]; exact hR (a, b) List.mem_cons_self
          exact hnt' w hw_lt ⟨edgeVar q a b, h1, h2⟩
        have hvertL_le : (vertSet HL).card ≤ (vertSet H).card + 2 := by
          have heq : vertSet HL = insert b (insert a (vertSet H)) := by
            ext x; simp [vertSet, HL]
          rw [heq]
          exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        have hvertR_le : (vertSet HR).card ≤ (vertSet H).card + 2 := by
          have heq : vertSet HR = insert a (insert b (vertSet H)) := by
            ext x; simp [vertSet, HR]
          rw [heq]
          exact (Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        by_cases hL_ok : HasAcyclicOrder q HL
        · by_cases hR_ok : HasAcyclicOrder q HR
          · have h1 := hcall_L hL_ok
            have h2 := hcall_R hR_ok
            have hsum : (targetSet HL).card + (targetSet HR).card ≤ (targetSet H).card := by
              rw [← Finset.card_union_of_disjoint hdisj_LR]
              exact Finset.card_le_card (Finset.union_subset hsubL hsubR)
            have hexp1 : (2 * M - ((vertSet H).card + 2)) / 2 ≤
                (2 * M - (vertSet HL).card) / 2 :=
              Nat.div_le_div_right (by omega)
            have hexp2 : (2 * M - ((vertSet H).card + 2)) / 2 ≤
                (2 * M - (vertSet HR).card) / 2 :=
              Nat.div_le_div_right (by omega)
            have hp1 : 2 ^ ((2 * M - ((vertSet H).card + 2)) / 2) ≤ (targetSet HL).card :=
              (Nat.pow_le_pow_right (by decide) hexp1).trans h1
            have hp2 : 2 ^ ((2 * M - ((vertSet H).card + 2)) / 2) ≤ (targetSet HR).card :=
              (Nat.pow_le_pow_right (by decide) hexp2).trans h2
            by_cases hbig : (vertSet H).card + 2 ≤ 2 * M
            · have heq_exp : (2 * M - (vertSet H).card) / 2 =
                  (2 * M - ((vertSet H).card + 2)) / 2 + 1 := by omega
              rw [heq_exp, Nat.pow_succ, Nat.mul_two]
              omega
            · have hz : (2 * M - (vertSet H).card) / 2 = 0 := by omega
              rw [hz, Nat.pow_zero]
              have : 1 ≤ 2 ^ ((2 * M - ((vertSet H).card + 2)) / 2) := Nat.one_le_two_pow
              omega
          · have hab_in := mem_vertSet_of_not_hasAcyclicOrder hb_lt ha_lt (ne_of_gt hab)
              ⟨π, hπ_inj, hπ_H⟩ hR_ok
            have hvert_eq : vertSet HL = vertSet H := by
              ext x
              simp only [vertSet, HL, List.flatMap_cons, List.mem_toFinset, List.mem_append,
                List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ((rfl | rfl) | h')
                · exact List.mem_toFinset.1 hab_in.1
                · exact List.mem_toFinset.1 hab_in.2
                · exact h'
              · exact Or.inr
            have h1 := hcall_L hL_ok
            rw [hvert_eq] at h1
            exact h1.trans (Finset.card_le_card hsubL)
        · have hR_ok : HasAcyclicOrder q HR := by
            have hπab := hπ_inj a b ha_lt hb_lt (ne_of_lt hab)
            rcases lt_or_gt_of_ne hπab with hlt | hlt
            · exact ⟨π, hπ_inj, fun p hp => by
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact hlt
                · exact hπ_H p hp'⟩
            · exfalso
              exact hL_ok ⟨π, hπ_inj, fun p hp => by
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact hlt
                · exact hπ_H p hp'⟩
          have hab_in := mem_vertSet_of_not_hasAcyclicOrder ha_lt hb_lt (ne_of_lt hab)
            ⟨π, hπ_inj, hπ_H⟩ hL_ok
          have hvert_eq : vertSet HR = vertSet H := by
            ext x
            simp only [vertSet, HR, List.flatMap_cons, List.mem_toFinset, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ((rfl | rfl) | h')
              · exact List.mem_toFinset.1 hab_in.1
              · exact List.mem_toFinset.1 hab_in.2
              · exact h'
            · exact Or.inr
          have h2 := hcall_R hR_ok
          rw [hvert_eq] at h2
          exact h2.trans (Finset.card_le_card hsubR)
  have hlast_lt : steps'.length - 1 < steps'.length := Nat.sub_lt hpos' Nat.one_pos
  have hroot := hbranch d (steps'.length - 1) hlast_lt [] (by simp)
    (by simp [edgeSet, hlast', Clause.vars_nil]) (by simp [edgeSet])
    (by simp [edgeSet]) (by simp) ⟨id, fun _ _ _ _ h => h, by simp⟩
  have hcard_le : (targetSet []).card ≤ steps'.length := by
    calc (targetSet []).card ≤ (Finset.range steps'.length).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = steps'.length := Finset.card_range _
  have h2m : (2 * M - (vertSet []).card) / 2 = M := by simp [vertSet]
  rw [h2m] at hroot
  exact (hroot.trans hcard_le).trans hlen'

end Papers.arxiv_2402_15871
