module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.MatchingBound
public import Papers.arxiv_2407_08392.EulerLinear
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Step 1 of Algorithm 2 (`ShortCut`): Removing Bad-Bad Double Edges
(`arXiv:2407.08392`, Section 3.2)

Eliminates every bad-bad double edge between the bad cycle `C` and the matching `M` by rewiring an
incident forest edge `(u, g) ∈ F` (with `g ∈ V^g`) to `(g, v)` in `O(|H|)` time. Preserves even
degrees, connectivity, and total cost while guaranteeing zero bad-bad double edges and bad-bad
degree `≤ 3` at every bad vertex.

## Main definitions

* `Papers.arxiv_2407_08392.removeBadDoubleEdges`: Step 1 of Algorithm 2 (`O(|H|)` ticks).

## Main results

* `removeBadDoubleEdges_time`: runs in `C.length + M.length + F.length` ticks.
* `removeBadDoubleEdges_spec`: preserves even degrees, connectivity, looplessness, and total cost
  while eliminating all bad-bad double edges and keeping every bad vertex's bad-bad degree `≤ 3`.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.VertexCover

/-! ### Auxiliary multigraph and matching helpers -/

private theorem nodup_map_undirected_of_endpoints_nodup {α : Type*} {M : List (α × α)}
    (hnd : (endpoints M).Nodup) : (M.map undirected).Nodup := by
  induction M with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2.2⟩
    intro hm
    obtain ⟨f, hf, heq⟩ := List.mem_map.mp hm
    simp only [undirected, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    have hmem : ∀ x, (x = f.1 ∨ x = f.2) → x ∈ endpoints rest := by
      intro x hx
      clear ih hnd heq hm
      induction rest with
      | nil => simp at hf
      | cons g gs ihr =>
        simp only [endpoints, List.mem_cons]
        rcases List.mem_cons.mp hf with rfl | hgs
        · rcases hx with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (ihr hgs))
    rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hnd.1.2 (hmem f.1 (Or.inl rfl))
    · exact hnd.1.2 (hmem f.2 (Or.inr rfl))

private theorem ne_of_mem_of_endpoints_nodup {α : Type*} {M : List (α × α)}
    (hnd : (endpoints M).Nodup) {e : α × α} (he : e ∈ M) : e.1 ≠ e.2 := by
  induction M with
  | nil => simp at he
  | cons g rest ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases List.mem_cons.mp he with rfl | hrest
    · exact hnd.1.1
    · exact ih hnd.2.2 hrest

private theorem mem_endpoints_fst_of_mem {α : Type*} {M : List (α × α)} {e : α × α} (he : e ∈ M) :
    e.1 ∈ endpoints M := by
  induction M with
  | nil => simp at he
  | cons g gs ih =>
    rcases List.mem_cons.mp he with rfl | hgs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hgs))

private theorem degree_le_one_of_endpoints_nodup {α : Type*} [DecidableEq α] {M : List (α × α)}
    (hnd : (endpoints M).Nodup) (v : α) : degree M v ≤ 1 := by
  have hcount : ∀ L : List (α × α), degree L v = (endpoints L).count v := by
    intro L; induction L with
    | nil => simp [endpoints]
    | cons e rest ih =>
      simp only [degree_cons, ends, endpoints, List.count_cons, ih, beq_iff_eq]
      by_cases h1 : v = e.1 <;> by_cases h2 : v = e.2 <;> simp [h1, h2, eq_comm] <;> omega
  rw [hcount M, hnd.count]
  split_ifs <;> omega

private theorem degree_filter_le {α : Type*} [DecidableEq α] (p : α × α → Bool)
    (G : List (α × α)) (v : α) : degree (G.filter p) v ≤ degree G v := by
  induction G with
  | nil => simp
  | cons e rest ih =>
    simp only [List.filter_cons, degree_cons]
    cases p e with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
    | true => simp only [↓reduceIte, degree_cons]; omega

private theorem degree_filter_eq_zero_of_all_false {α : Type*} [DecidableEq α] {p : α × α → Bool}
    {G : List (α × α)} (hf : ∀ e ∈ G, p e = false) (v : α) : degree (G.filter p) v = 0 := by
  have hnil : G.filter p = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; simp [hf e he]
  rw [hnil]; rfl

private theorem ends_rewire_eq {α : Type*} [DecidableEq α] (z a b v : α) :
    ends z (b, v) + (if z = a then 2 else 0) = ends z (a, b) + ends z (a, v) := by
  unfold ends
  split_ifs <;> omega

/-! ### Pass A: Cycle adjacency table (`buildCycleAdj`) -/

/-- Build an undirected adjacency table for `C` in `C.length` ticks. -/
private def buildCycleAdj {n : ℕ} :
    List (Fin n × Fin n) → (Fin n → List (Fin n)) → TimeM ℕ (Fin n → List (Fin n))
  | [], adj => pure adj
  | (u, v) :: rest, adj => do
      let _ ← TimeM.tick 1
      let adj₁ : Fin n → List (Fin n) := fun x =>
        let l0 := adj x
        let l1 := if x = u then v :: l0 else l0
        if x = v then u :: l1 else l1
      buildCycleAdj rest adj₁

private theorem buildCycleAdj_time {n : ℕ} (C : List (Fin n × Fin n)) (adj : Fin n → List (Fin n)) :
    (buildCycleAdj C adj).time = C.length := by
  induction C generalizing adj with
  | nil => simp [buildCycleAdj]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [buildCycleAdj, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem buildCycleAdj_mem_iff {n : ℕ} (C : List (Fin n × Fin n)) (u v : Fin n) :
    v ∈ (buildCycleAdj C (fun _ => [])).ret u ↔ undirected (u, v) ∈ C.map undirected := by
  have hgen : ∀ (L : List (Fin n × Fin n)) (adj : Fin n → List (Fin n)),
      v ∈ (buildCycleAdj L adj).ret u ↔ v ∈ adj u ∨ undirected (u, v) ∈ L.map undirected := by
    intro L; induction L with
    | nil => intro adj; simp [buildCycleAdj]
    | cons e rest ih =>
      intro adj
      rcases e with ⟨a, b⟩
      simp only [buildCycleAdj, TimeM.ret_bind, ih, List.map_cons, List.mem_cons]
      have heq : (v ∈ (if u = b then a :: (if u = a then b :: adj u else adj u)
          else if u = a then b :: adj u else adj u)) ↔
          v ∈ adj u ∨ undirected (u, v) = undirected (a, b) := by
        simp only [undirected, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
        split_ifs with hub hua hua'
        · subst hub; subst hua
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | rfl | h)
            · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
            · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
            · exact Or.inl h
          · rintro (h | ⟨_, rfl⟩ | ⟨_, rfl⟩)
            · exact Or.inr (Or.inr h)
            · exact Or.inl rfl
            · exact Or.inl rfl
        · subst hub
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
            · exact Or.inl h
          · rintro (h | ⟨h1, _⟩ | ⟨_, rfl⟩)
            · exact Or.inr h
            · exact absurd h1 hua
            · exact Or.inl rfl
        · subst hua'
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | h)
            · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
            · exact Or.inl h
          · rintro (h | ⟨_, rfl⟩ | ⟨h1, _⟩)
            · exact Or.inr h
            · exact Or.inl rfl
            · exact absurd h1 hub
        · constructor
          · exact Or.inl
          · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
            · exact h
            · exact absurd h1 hua'
            · exact absurd h1 hub
      rw [heq]; tauto
  simpa using hgen C (fun _ => [])

/-! ### Pass B: Splitting bad-bad double edges out of `M` (`splitDoubleMatching`) -/

/-- Scan matching `M` once, dropping every bad-bad edge that duplicates an edge of `C` and
recording its partner in `partner : Fin n → Option (Fin n)`. -/
private def splitDoubleMatching {n : ℕ} (isBad : Fin n → Bool) (cAdj : Fin n → List (Fin n)) :
    List (Fin n × Fin n) → (Fin n → Option (Fin n)) →
    TimeM ℕ (List (Fin n × Fin n) × (Fin n → Option (Fin n)))
  | [], partner => pure ([], partner)
  | (u, v) :: rest, partner => do
      let _ ← TimeM.tick 1
      if isBad u && isBad v && decide (v ∈ cAdj u) then
        let partner₁ := fun x => if x = u then some v else partner x
        splitDoubleMatching isBad cAdj rest partner₁
      else
        let (M', partner') ← splitDoubleMatching isBad cAdj rest partner
        pure ((u, v) :: M', partner')

private theorem splitDoubleMatching_time {n : ℕ} (isBad : Fin n → Bool)
    (cAdj : Fin n → List (Fin n)) (M : List (Fin n × Fin n)) (partner : Fin n → Option (Fin n)) :
    (splitDoubleMatching isBad cAdj M partner).time = M.length := by
  induction M generalizing partner with
  | nil => simp [splitDoubleMatching]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    simp only [splitDoubleMatching, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> simp [ih] <;> omega

/-- Pure specification of the removed bad-bad double edges of `M`. -/
private def removedBadDoubles {n : ℕ} (isBad : Fin n → Bool) (cAdj : Fin n → List (Fin n))
    (M : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  M.filter fun e => isBad e.1 && isBad e.2 && decide (e.2 ∈ cAdj e.1)

private theorem splitDoubleMatching_spec {n : ℕ} (isBad : Fin n → Bool)
    (cAdj : Fin n → List (Fin n)) (M : List (Fin n × Fin n))
    (hnd : (endpoints M).Nodup) :
    let res := (splitDoubleMatching isBad cAdj M (fun _ => none)).ret
    let rem := removedBadDoubles isBad cAdj M
    M.Perm (res.1 ++ rem) ∧
    (res.1 = M.filter fun e => !(isBad e.1 && isBad e.2 && decide (e.2 ∈ cAdj e.1))) ∧
    (rem.map Prod.fst).Nodup ∧
    (∀ u v, res.2 u = some v ↔ (u, v) ∈ rem) := by
  have hgen : ∀ (L : List (Fin n × Fin n)) (partner : Fin n → Option (Fin n)),
      (endpoints L).Nodup →
      (∀ x ∈ endpoints L, partner x = none) →
      let res := (splitDoubleMatching isBad cAdj L partner).ret
      res.1 = (L.filter fun e => !(isBad e.1 && isBad e.2 && decide (e.2 ∈ cAdj e.1))) ∧
      (∀ u v, res.2 u = some v ↔ partner u = some v ∨ (u, v) ∈ removedBadDoubles isBad cAdj L) := by
    intro L; induction L with
    | nil => intro partner _ _; simp [splitDoubleMatching, removedBadDoubles]
    | cons e rest ih =>
      intro partner hndL hnone
      rcases e with ⟨a, b⟩
      simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hndL
      have hrest_none : ∀ x ∈ endpoints rest, partner x = none :=
        fun x hx => hnone x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      have ha_none : partner a = none := hnone a List.mem_cons_self
      simp only [splitDoubleMatching, TimeM.ret_bind, List.filter_cons, removedBadDoubles]
      by_cases hcond : (isBad a && isBad b && decide (b ∈ cAdj a)) = true
      · simp only [hcond, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        let p1 : Fin n → Option (Fin n) := fun x => if x = a then some b else partner x
        have hp1_none : ∀ x ∈ endpoints rest, p1 x = none := by
          intro x hx
          have hne : x ≠ a := fun hEq => hndL.1.2 (hEq ▸ hx)
          simp [p1, hne, hrest_none x hx]
        have hrec := ih p1 hndL.2.2 hp1_none
        refine ⟨hrec.1, fun u v => ?_⟩
        rw [hrec.2 u v]
        simp only [List.mem_cons, p1, removedBadDoubles]
        by_cases hua : u = a
        · subst hua
          simp only [↓reduceIte, Option.some.injEq, ha_none, reduceCtorEq, false_or, Prod.mk.injEq,
            true_and]
          tauto
        · simp only [hua, ↓reduceIte, Prod.mk.injEq, false_and, false_or]
      · have hcondF : (isBad a && isBad b && decide (b ∈ cAdj a)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        have hrec := ih partner hndL.2.2 hrest_none
        exact ⟨congrArg ((a, b) :: ·) hrec.1, hrec.2⟩
  have h0 := hgen M (fun _ => none) hnd (fun _ _ => rfl)
  have hrem_nd : ((removedBadDoubles isBad cAdj M).map Prod.fst).Nodup := by
    have hsub : List.Sublist ((removedBadDoubles isBad cAdj M).map Prod.fst) (endpoints M) := by
      have h1 : ∀ L : List (Fin n × Fin n), List.Sublist (L.map Prod.fst) (endpoints L) := by
        intro L; induction L with
        | nil => exact .slnil
        | cons g gs ihl =>
          simp only [List.map_cons, endpoints]
          exact .cons_cons _ (.cons _ ihl)
      exact ((List.filter_sublist).map Prod.fst).trans (h1 M)
    exact hnd.sublist hsub
  have hperm : M.Perm ((M.filter fun e =>
      !(isBad e.1 && isBad e.2 && decide (e.2 ∈ cAdj e.1))) ++ removedBadDoubles isBad cAdj M) := by
    unfold removedBadDoubles
    have hsplit : ∀ (p : Fin n × Fin n → Bool) (L : List (Fin n × Fin n)),
        L.Perm (L.filter (fun x => !p x) ++ L.filter p) := by
      intro p L; induction L with
      | nil => simp
      | cons g gs ihl =>
        simp only [List.filter_cons]
        cases p g with
        | false => exact ihl.cons g
        | true => exact (ihl.cons g).trans (List.perm_middle.symm)
    exact hsplit _ M
  refine ⟨h0.1 ▸ hperm, h0.1, hrem_nd, fun u v => ?_⟩
  simpa using h0.2 u v

/-! ### Pass C: Rewiring forest edges (`rewireForest`) -/

/-- Scan forest `F` once, rewiring the first incident edge of every bad vertex `u` with
`partner u = some v` from `(u, g)` to `(g, v)` in `F.length` ticks. -/
private def rewireForest {n : ℕ} :
    List (Fin n × Fin n) → (Fin n → Option (Fin n)) → TimeM ℕ (List (Fin n × Fin n))
  | [], _ => pure []
  | (a, b) :: rest, partner => do
      let _ ← TimeM.tick 1
      match partner a with
      | some v =>
          let tl ← rewireForest rest (fun x => if x = a then none else partner x)
          pure ((b, v) :: tl)
      | none =>
          match partner b with
          | some v =>
              let tl ← rewireForest rest (fun x => if x = b then none else partner x)
              pure ((a, v) :: tl)
          | none =>
              let tl ← rewireForest rest partner
              pure ((a, b) :: tl)

private theorem rewireForest_time {n : ℕ} (F : List (Fin n × Fin n))
    (partner : Fin n → Option (Fin n)) :
    (rewireForest F partner).time = F.length := by
  induction F generalizing partner with
  | nil => simp [rewireForest]
  | cons e rest ih =>
    rcases e with ⟨a, b⟩
    simp only [rewireForest, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    cases partner a with
    | some v => simp [ih]; omega
    | none =>
      cases partner b with
      | some v => simp [ih]; omega
      | none => simp [ih]; omega

private theorem rewireForest_spec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {C : List (Fin n × Fin n)} :
    ∀ (F rem : List (Fin n × Fin n)) (partner : Fin n → Option (Fin n)),
      (∀ e ∈ F, e.1 ∈ goodVertices c ∨ e.2 ∈ goodVertices c) →
      (∀ e ∈ F, e.1 ≠ e.2) →
      (rem.map Prod.fst).Nodup →
      (∀ u v, partner u = some v ↔ (u, v) ∈ rem) →
      (∀ e ∈ rem, e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c ∧
        undirected e ∈ C.map undirected) →
      (∀ e ∈ rem, ∃ f ∈ F, f.1 = e.1 ∨ f.2 = e.1) →
      let F' := (rewireForest F partner).ret
      F'.length = F.length ∧
      edgeListCost c F' ≤ edgeListCost c F + edgeListCost c rem ∧
      (∀ z, degree F' z + 2 * (if z ∈ rem.map Prod.fst then 1 else 0) =
        degree F z + degree rem z) ∧
      (∀ e ∈ F', e.1 ∈ goodVertices c ∨ e.2 ∈ goodVertices c) ∧
      (∀ e ∈ F', e.1 ≠ e.2) ∧
      (∀ e ∈ F, Relation.EqvGen (fun x y => (x, y) ∈ C ++ F') e.1 e.2) := by
  intro F; induction F with
  | nil =>
    intro rem partner _ _ _ _ _ hinc
    have hrem_nil : rem = [] := by
      cases rem with
      | nil => rfl
      | cons r _ =>
        obtain ⟨_, hf, _⟩ := hinc r List.mem_cons_self
        simp at hf
    subst hrem_nil
    simp [rewireForest]
  | cons f rest ih =>
    intro rem partner hFgood hFne hrem_nd hpart hrem_bad hinc
    rcases f with ⟨a, b⟩
    have hrest_good : ∀ e ∈ rest, e.1 ∈ goodVertices c ∨ e.2 ∈ goodVertices c :=
      fun e he => hFgood e (List.mem_cons_of_mem _ he)
    have hrest_ne : ∀ e ∈ rest, e.1 ≠ e.2 :=
      fun e he => hFne e (List.mem_cons_of_mem _ he)
    have hab_good := hFgood (a, b) List.mem_cons_self
    have hab_ne : a ≠ b := hFne (a, b) List.mem_cons_self
    have hmono_cons : ∀ (g : Fin n × Fin n) (tl : List (Fin n × Fin n)) (x y : Fin n),
        Relation.EqvGen (fun p q => (p, q) ∈ C ++ tl) x y →
        Relation.EqvGen (fun p q => (p, q) ∈ C ++ g :: tl) x y := by
      intro g tl x y h
      exact Relation.EqvGen.mono (fun p q hpq => by
        rw [List.mem_append] at hpq ⊢
        rcases hpq with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)) x y h
    -- Helper: removing one entry `(u, v) ∈ rem`
    have hdel : ∀ (u v : Fin n), (u, v) ∈ rem →
        let rem' := rem.filter fun e => decide (e.1 ≠ u)
        rem.Perm ((u, v) :: rem') ∧
        (rem'.map Prod.fst).Nodup ∧
        (∀ x y, (if x = u then none else partner x) = some y ↔ (x, y) ∈ rem') ∧
        (∀ e ∈ rem', e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c ∧
          undirected e ∈ C.map undirected) := by
      intro u v huv
      let rem' := rem.filter fun e => decide (e.1 ≠ u)
      have huniq : ∀ e ∈ rem, e.1 = u → e = (u, v) := by
        intro e he he1
        have h1 : partner e.1 = some e.2 := (hpart e.1 e.2).mpr he
        have h2 : partner u = some v := (hpart u v).mpr huv
        rw [he1] at h1
        have h2' : e.2 = v := Option.some.inj (h1.symm.trans h2)
        exact Prod.ext he1 h2'
      have hperm_rem : rem.Perm ((u, v) :: rem') := by
        have hgen : ∀ L : List (Fin n × Fin n), (L.map Prod.fst).Nodup → (u, v) ∈ L →
            (∀ e ∈ L, e.1 = u → e = (u, v)) →
            L.Perm ((u, v) :: L.filter fun e => decide (e.1 ≠ u)) := by
          intro L; induction L with
          | nil => intro _ hm; simp at hm
          | cons g gs ihl =>
            intro hndL hm huL
            simp only [List.map_cons, List.nodup_cons] at hndL
            simp only [List.filter_cons]
            rcases List.mem_cons.mp hm with rfl | hgs
            · simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hfilt : gs.filter (fun e => decide (e.1 ≠ u)) = gs := by
                rw [List.filter_eq_self]
                intro e he; simp only [ne_eq, decide_eq_true_eq]
                intro hEq; exact hndL.1 (List.mem_map.mpr ⟨e, he, hEq⟩)
              rw [hfilt]
            · have hne_g : g.1 ≠ u := fun hEq =>
                hndL.1 (hEq ▸ List.mem_map.mpr ⟨(u, v), hgs, rfl⟩)
              simp only [hne_g, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
              exact ((ihl hndL.2 hgs (fun e he => huL e (List.mem_cons_of_mem _ he))).cons g).trans
                (List.Perm.swap _ _ _)
        exact hgen rem hrem_nd huv huniq
      refine ⟨hperm_rem, hrem_nd.sublist (List.filter_sublist.map Prod.fst), fun x y => ?_,
        fun e he => hrem_bad e (List.mem_filter.mp he).1⟩
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [hxu, hpart x y]
    cases hpa : partner a with
    | some v =>
      have hav : (a, v) ∈ rem := (hpart a v).mp hpa
      obtain ⟨ha_bad, hv_bad, hav_C⟩ := hrem_bad (a, v) hav
      have hb_good : b ∈ goodVertices c :=
        hab_good.resolve_left (fun hg => (mem_goodVertices_iff c a).mp hg ha_bad)
      have hbv_ne : b ≠ v := fun hEq => (mem_goodVertices_iff c b).mp hb_good (hEq ▸ hv_bad)
      obtain ⟨hperm_rem, hrem'_nd, hpart', hrem'_bad⟩ := hdel a v hav
      let rem' := rem.filter fun e => decide (e.1 ≠ a)
      let p' : Fin n → Option (Fin n) := fun x => if x = a then none else partner x
      have hinc' : ∀ e ∈ rem', ∃ g ∈ rest, g.1 = e.1 ∨ g.2 = e.1 := by
        intro e he
        obtain ⟨he_rem, he_nea⟩ := List.mem_filter.mp he
        simp only [ne_eq, decide_eq_true_eq] at he_nea
        obtain ⟨g, hg, hge⟩ := hinc e he_rem
        rcases List.mem_cons.mp hg with rfl | hrest
        · rcases hge with h1 | h2
          · exact absurd h1.symm he_nea
          · dsimp only at h2
            have he1_bad := (hrem'_bad e he).1
            exact absurd (h2 ▸ he1_bad) ((mem_goodVertices_iff c b).mp hb_good)
        · exact ⟨g, hrest, hge⟩
      have hrec := ih rem' p' hrest_good hrest_ne hrem'_nd hpart' hrem'_bad hinc'
      simp only [rewireForest, hpa, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
      change ((b, v) :: (rewireForest rest p').ret).length = rest.length + 1 ∧
        edgeListCost c ((b, v) :: (rewireForest rest p').ret) ≤
          edgeListCost c ((a, b) :: rest) + edgeListCost c rem ∧
        (∀ z, degree ((b, v) :: (rewireForest rest p').ret) z +
            2 * (if z ∈ rem.map Prod.fst then 1 else 0) =
          degree ((a, b) :: rest) z + degree rem z) ∧
        (∀ e ∈ (b, v) :: (rewireForest rest p').ret,
          e.1 ∈ goodVertices c ∨ e.2 ∈ goodVertices c) ∧
        (∀ e ∈ (b, v) :: (rewireForest rest p').ret, e.1 ≠ e.2) ∧
        (∀ e ∈ (a, b) :: rest,
          Relation.EqvGen (fun x y => (x, y) ∈ C ++ (b, v) :: (rewireForest rest p').ret) e.1 e.2)
      refine ⟨by simp only [List.length_cons, hrec.1], ?_, ?_, ?_, ?_, ?_⟩
      · have hcost_rem : edgeListCost c rem = c a v + edgeListCost c rem' := by
          have := edgeListCost_eq_of_perm_undirected hsymm (hperm_rem.map undirected)
          simpa only [edgeListCost_cons] using this
        have htri : c b v ≤ c a b + c a v := by
          have h1 := triangle_ineq_of_good hnonneg hdiag (u := b) (v := v) (w := a) (Or.inl hb_good)
          rw [hsymm b a] at h1; exact h1
        have h2 := hrec.2.1
        simp only [edgeListCost_cons] at hcost_rem h2 ⊢
        linarith
      · intro z
        have hdeg_rem : degree rem z = ends z (a, v) + degree rem' z := by
          have := degree_eq_of_perm (hperm_rem.map undirected) z
          simpa only [degree_cons] using this
        have hmem_fst : (z ∈ rem.map Prod.fst) ↔ (z = a ∨ z ∈ rem'.map Prod.fst) := by
          rw [(hperm_rem.map Prod.fst).mem_iff, List.map_cons, List.mem_cons]
        have ha_not_rem' : a ∉ rem'.map Prod.fst := by
          intro hm
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
          have := (List.mem_filter.mp he).2
          simp at this
        have hrec_deg := hrec.2.2.1 z
        have hrew := ends_rewire_eq z a b v
        simp only [degree_cons]
        rw [hdeg_rem]
        by_cases hza : z = a
        · have hm1 : z ∈ rem.map Prod.fst := hmem_fst.mpr (Or.inl hza)
          have hm2 : z ∉ rem'.map Prod.fst := hza ▸ ha_not_rem'
          split_ifs at hrec_deg hrew ⊢; omega
        · have hmiff : (z ∈ rem.map Prod.fst) ↔ (z ∈ rem'.map Prod.fst) := by
            rw [hmem_fst]; simp [hza]
          simp only [hmiff, hza, ↓reduceIte] at hrec_deg hrew ⊢
          omega
      · intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · exact Or.inl hb_good
        · exact hrec.2.2.2.1 e htl
      · intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · exact hbv_ne
        · exact hrec.2.2.2.2.1 e htl
      · intro e he
        rcases List.mem_cons.mp he with rfl | htl
        · obtain ⟨g, hgC, hgeq⟩ := List.mem_map.mp hav_C
          simp only [undirected, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hgeq
          have hav_eqv : Relation.EqvGen (fun x y => (x, y) ∈ C ++ (b, v) ::
              (rewireForest rest p').ret) a v := by
            rcases hgeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact .rel _ _ (List.mem_append.mpr (Or.inl (h1 ▸ h2 ▸ hgC)))
            · exact .symm _ _ (.rel _ _ (List.mem_append.mpr (Or.inl (h1 ▸ h2 ▸ hgC))))
          have hvb_eqv : Relation.EqvGen (fun x y => (x, y) ∈ C ++ (b, v) ::
              (rewireForest rest p').ret) v b :=
            .symm _ _ (.rel _ _ (List.mem_append.mpr (Or.inr List.mem_cons_self)))
          exact .trans _ _ _ hav_eqv hvb_eqv
        · exact hmono_cons (b, v) _ _ _ (hrec.2.2.2.2.2 e htl)
    | none =>
      cases hpb : partner b with
      | some v =>
        have hbv : (b, v) ∈ rem := (hpart b v).mp hpb
        obtain ⟨hb_bad, hv_bad, hbv_C⟩ := hrem_bad (b, v) hbv
        have ha_good : a ∈ goodVertices c :=
          hab_good.resolve_right (fun hg => (mem_goodVertices_iff c b).mp hg hb_bad)
        have hav_ne : a ≠ v := fun hEq => (mem_goodVertices_iff c a).mp ha_good (hEq ▸ hv_bad)
        obtain ⟨hperm_rem, hrem'_nd, hpart', hrem'_bad⟩ := hdel b v hbv
        let rem' := rem.filter fun e => decide (e.1 ≠ b)
        let p' : Fin n → Option (Fin n) := fun x => if x = b then none else partner x
        have hinc' : ∀ e ∈ rem', ∃ g ∈ rest, g.1 = e.1 ∨ g.2 = e.1 := by
          intro e he
          obtain ⟨he_rem, he_neb⟩ := List.mem_filter.mp he
          simp only [ne_eq, decide_eq_true_eq] at he_neb
          obtain ⟨g, hg, hge⟩ := hinc e he_rem
          rcases List.mem_cons.mp hg with rfl | hrest
          · rcases hge with h1 | h2
            · dsimp only at h1
              have he1_bad := (hrem'_bad e he).1
              exact absurd (h1 ▸ he1_bad) ((mem_goodVertices_iff c a).mp ha_good)
            · exact absurd h2.symm he_neb
          · exact ⟨g, hrest, hge⟩
        have hrec := ih rem' p' hrest_good hrest_ne hrem'_nd hpart' hrem'_bad hinc'
        simp only [rewireForest, hpa, hpb, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        change ((a, v) :: (rewireForest rest p').ret).length = rest.length + 1 ∧
          edgeListCost c ((a, v) :: (rewireForest rest p').ret) ≤
            edgeListCost c ((a, b) :: rest) + edgeListCost c rem ∧
          (∀ z, degree ((a, v) :: (rewireForest rest p').ret) z +
              2 * (if z ∈ rem.map Prod.fst then 1 else 0) =
            degree ((a, b) :: rest) z + degree rem z) ∧
          (∀ e ∈ (a, v) :: (rewireForest rest p').ret,
            e.1 ∈ goodVertices c ∨ e.2 ∈ goodVertices c) ∧
          (∀ e ∈ (a, v) :: (rewireForest rest p').ret, e.1 ≠ e.2) ∧
          (∀ e ∈ (a, b) :: rest,
            Relation.EqvGen (fun x y => (x, y) ∈ C ++ (a, v) :: (rewireForest rest p').ret) e.1 e.2)
        refine ⟨by simp only [List.length_cons, hrec.1], ?_, ?_, ?_, ?_, ?_⟩
        · have hcost_rem : edgeListCost c rem = c b v + edgeListCost c rem' := by
            have := edgeListCost_eq_of_perm_undirected hsymm (hperm_rem.map undirected)
            simpa only [edgeListCost_cons] using this
          have htri : c a v ≤ c a b + c b v :=
            triangle_ineq_of_good hnonneg hdiag (Or.inl ha_good)
          have h2 := hrec.2.1
          simp only [edgeListCost_cons] at hcost_rem h2 ⊢
          linarith
        · intro z
          have hdeg_rem : degree rem z = ends z (b, v) + degree rem' z := by
            have := degree_eq_of_perm (hperm_rem.map undirected) z
            simpa only [degree_cons] using this
          have hmem_fst : (z ∈ rem.map Prod.fst) ↔ (z = b ∨ z ∈ rem'.map Prod.fst) := by
            rw [(hperm_rem.map Prod.fst).mem_iff, List.map_cons, List.mem_cons]
          have hb_not_rem' : b ∉ rem'.map Prod.fst := by
            intro hm
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
            have := (List.mem_filter.mp he).2
            simp at this
          have hrec_deg := hrec.2.2.1 z
          have hrew := ends_rewire_eq z b a v
          have hab_ends : ends z (b, a) = ends z (a, b) := by unfold ends; dsimp only; omega
          rw [hab_ends] at hrew
          simp only [degree_cons]
          rw [hdeg_rem]
          by_cases hzb : z = b
          · have hm1 : z ∈ rem.map Prod.fst := hmem_fst.mpr (Or.inl hzb)
            have hm2 : z ∉ rem'.map Prod.fst := hzb ▸ hb_not_rem'
            split_ifs at hrec_deg hrew ⊢; omega
          · have hmiff : (z ∈ rem.map Prod.fst) ↔ (z ∈ rem'.map Prod.fst) := by
              rw [hmem_fst]; simp [hzb]
            simp only [hmiff, hzb, ↓reduceIte] at hrec_deg hrew ⊢
            omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · exact Or.inl ha_good
          · exact hrec.2.2.2.1 e htl
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · exact hav_ne
          · exact hrec.2.2.2.2.1 e htl
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · obtain ⟨g, hgC, hgeq⟩ := List.mem_map.mp hbv_C
            simp only [undirected, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hgeq
            have hvb_eqv : Relation.EqvGen (fun x y => (x, y) ∈ C ++ (a, v) ::
                (rewireForest rest p').ret) v b := by
              rcases hgeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact .symm _ _ (.rel _ _ (List.mem_append.mpr (Or.inl (h1 ▸ h2 ▸ hgC))))
              · exact .rel _ _ (List.mem_append.mpr (Or.inl (h1 ▸ h2 ▸ hgC)))
            have hav_eqv : Relation.EqvGen (fun x y => (x, y) ∈ C ++ (a, v) ::
                (rewireForest rest p').ret) a v :=
              .rel _ _ (List.mem_append.mpr (Or.inr List.mem_cons_self))
            exact .trans _ _ _ hav_eqv hvb_eqv
          · exact hmono_cons (a, v) _ _ _ (hrec.2.2.2.2.2 e htl)
      | none =>
        have hinc' : ∀ e ∈ rem, ∃ g ∈ rest, g.1 = e.1 ∨ g.2 = e.1 := by
          intro e he
          obtain ⟨g, hg, hge⟩ := hinc e he
          rcases List.mem_cons.mp hg with rfl | hrest
          · rcases hge with h1 | h2
            · have hp := (hpart e.1 e.2).mpr he
              rw [← h1, hpa] at hp; cases hp
            · have hp := (hpart e.1 e.2).mpr he
              rw [← h2, hpb] at hp; cases hp
          · exact ⟨g, hrest, hge⟩
        have hrec := ih rem partner hrest_good hrest_ne hrem_nd hpart hrem_bad hinc'
        simp only [rewireForest, hpa, hpb, TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
        · have h2 := hrec.2.1
          simp only [edgeListCost_cons] at h2 ⊢
          linarith
        · intro z
          have := hrec.2.2.1 z
          simp only [degree_cons]; omega
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · exact hab_good
          · exact hrec.2.2.2.1 e htl
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · exact hab_ne
          · exact hrec.2.2.2.2.1 e htl
        · intro e he
          rcases List.mem_cons.mp he with rfl | htl
          · exact .rel _ _ (List.mem_append.mpr (Or.inr List.mem_cons_self))
          · exact hmono_cons (a, b) _ _ _ (hrec.2.2.2.2.2 e htl)

/-! ### Top-level Step 1 (`removeBadDoubleEdges`) -/

/-- **Step 1 of Algorithm 2 (`ShortCut`)**: remove all bad-bad double edges between `C` and `M`
by rewiring forest edges in `F`, in `C.length + M.length + F.length` ticks. -/
def removeBadDoubleEdges {n : ℕ} (isBad : Fin n → Bool) (C F M : List (Fin n × Fin n)) :
    TimeM ℕ (List (Fin n × Fin n) × List (Fin n × Fin n)) := do
  let cAdj ← buildCycleAdj C (fun _ => [])
  let (M', partner) ← splitDoubleMatching isBad cAdj M (fun _ => none)
  let F' ← rewireForest F partner
  pure (F', M')

theorem removeBadDoubleEdges_time {n : ℕ} (isBad : Fin n → Bool) (C F M : List (Fin n × Fin n)) :
    (removeBadDoubleEdges isBad C F M).time = C.length + M.length + F.length := by
  simp [removeBadDoubleEdges, buildCycleAdj_time, splitDoubleMatching_time, rewireForest_time]
  omega

/-- Specification of Step 1 of Algorithm 2 (`removeBadDoubleEdges`): preserves even degrees,
connectivity, and total cost while eliminating all bad-bad double edges and keeping every bad
vertex's bad-bad degree `≤ 3`. -/
theorem removeBadDoubleEdges_spec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {isBad : Fin n → Bool} (hisBad : ∀ v, isBad v = decide (v ∈ badVertices c))
    {Q : List (List (Fin n))} {F M : List (Fin n × Fin n)}
    (hQflat : Q.flatten.Perm (badVertices c).toList)
    (hVb_ne : (badVertices c).Nonempty)
    (hR_sub : (chainRoots Q).toFinset ⊆ badVertices c)
    (hF : IsRootedSpanningForest (goodVertices c ∪ (chainRoots Q).toFinset)
      (chainRoots Q).toFinset F)
    (hM : (endpoints M).Perm (oddDegreeVerts (badCycleEdges Q ++ F))) :
    let res := (removeBadDoubleEdges isBad (badCycleEdges Q) F M).ret
    let H' := badCycleEdges Q ++ res.1 ++ res.2
    let isBadEdge : Fin n × Fin n → Bool :=
      fun e => decide (e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c)
    H'.length ≤ (badCycleEdges Q ++ F ++ M).length ∧
    edgeListCost c H' ≤ edgeListCost c (badCycleEdges Q ++ F ++ M) ∧
    (∀ v : Fin n, Even (degree H' v)) ∧
    (∀ u v : Fin n, Relation.EqvGen (fun a b => (a, b) ∈ H') u v) ∧
    (∀ e ∈ H', e.1 ≠ e.2) ∧
    ((H'.filter isBadEdge).map undirected).Nodup ∧
    (∀ b ∈ badVertices c, degree (H'.filter isBadEdge) b ≤ 3) := by
  let C := badCycleEdges Q
  let cAdj := (buildCycleAdj C (fun _ => [])).ret
  let splitRes := (splitDoubleMatching isBad cAdj M (fun _ => none)).ret
  let M' := splitRes.1
  let partner := splitRes.2
  let rem := removedBadDoubles isBad cAdj M
  let F' := (rewireForest F partner).ret
  have hndM : (endpoints M).Nodup := hM.nodup_iff.mpr (nodup_oddDegreeVerts _)
  have hndQ : Q.flatten.Nodup := hQflat.nodup_iff.mpr (Finset.nodup_toList _)
  have hQlen3 : 3 ≤ Q.flatten.length := by
    have h1 := three_le_card_badVertices_of_nonempty c hVb_ne
    have h2 : Q.flatten.length = (badVertices c).card := by
      rw [hQflat.length_eq, Finset.length_toList]
    omega
  obtain ⟨hMperm, hM'eq, hrem_nd, hpart⟩ := splitDoubleMatching_spec isBad cAdj M hndM
  have hrem_bad : ∀ e ∈ rem, e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c ∧
      undirected e ∈ C.map undirected := by
    intro e he
    have hf := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true, hisBad, decide_eq_true_eq] at hf
    exact ⟨hf.1.1, hf.1.2, (buildCycleAdj_mem_iff C e.1 e.2).mp hf.2⟩
  have hinc : ∀ e ∈ rem, ∃ f ∈ F, f.1 = e.1 ∨ f.2 = e.1 := by
    intro e he
    have heM : e ∈ M := (List.mem_filter.mp he).1
    have he1_O : e.1 ∈ oddDegreeVerts (C ++ F) := hM.subset (mem_endpoints_fst_of_mem heM)
    have he1_bad : e.1 ∈ badVertices c := (hrem_bad e he).1
    obtain ⟨f, hf, hfg⟩ := (oddDegreeVerts_subset_good_union_roots hQflat hF).2 e.1 he1_O he1_bad
    exact ⟨f, hf, by rcases hfg with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]⟩
  have hrew := rewireForest_spec hsymm hnonneg hdiag (C := C) F rem partner
    (fun e he => forest_has_good_endpoint hF he) (fun e he => (hF.edges_in e he).2.2)
    hrem_nd hpart hrem_bad hinc
  simp only [removeBadDoubleEdges, TimeM.ret_bind, TimeM.ret_pure]
  change (C ++ F' ++ M').length ≤ (C ++ F ++ M).length ∧
    edgeListCost c (C ++ F' ++ M') ≤ edgeListCost c (C ++ F ++ M) ∧
    (∀ v : Fin n, Even (degree (C ++ F' ++ M') v)) ∧
    (∀ u v : Fin n, Relation.EqvGen (fun a b => (a, b) ∈ C ++ F' ++ M') u v) ∧
    (∀ e ∈ C ++ F' ++ M', e.1 ≠ e.2) ∧
    (((C ++ F' ++ M').filter fun e =>
        decide (e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c)).map undirected).Nodup ∧
    (∀ b ∈ badVertices c,
      degree ((C ++ F' ++ M').filter fun e =>
        decide (e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c)) b ≤ 3)
  have hMperm' : M.Perm (M' ++ rem) := hMperm
  have hM'eq' : M' = M.filter fun e => !(isBad e.1 && isBad e.2 && decide (e.2 ∈ cAdj e.1)) := hM'eq
  have hF'len : F'.length = F.length := hrew.1
  have hF'deg_eq : ∀ z, degree F' z + 2 * (if z ∈ rem.map Prod.fst then 1 else 0) =
      degree F z + degree rem z := hrew.2.2.1
  have hM'_sub_M : ∀ e ∈ M', e ∈ M := fun e he => hMperm'.symm.subset (List.mem_append_left _ he)
  have hndM' : (endpoints M').Nodup := by
    have hsub : List.Sublist M' M := hM'eq' ▸ List.filter_sublist
    have hep : ∀ {L₁ L₂ : List (Fin n × Fin n)},
        List.Sublist L₁ L₂ → List.Sublist (endpoints L₁) (endpoints L₂) := by
      intro L₁ L₂ hs; induction hs with
      | slnil => exact .slnil
      | cons a _ ih => exact .cons _ (.cons _ ih)
      | cons_cons a _ ih => exact .cons_cons _ (.cons_cons _ ih)
    exact hndM.sublist (hep hsub)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hMlen : M'.length ≤ M.length := by
      have := hMperm'.length_eq; rw [List.length_append] at this; omega
    simp only [List.length_append]; omega
  · have hMcost : edgeListCost c M = edgeListCost c M' + edgeListCost c rem := by
      have := edgeListCost_eq_of_perm_undirected hsymm (hMperm'.map undirected)
      rw [this, edgeListCost_append]
    rw [edgeListCost_append, edgeListCost_append, edgeListCost_append, edgeListCost_append, hMcost]
    linarith [hrew.2.1]
  · intro v
    have hev : Even (degree (C ++ F ++ M) v) := even_degree_append_matching hM v
    have hMdeg : degree M v = degree M' v + degree rem v := by
      have := degree_eq_of_perm (hMperm'.map undirected) v
      rw [this, degree_append]
    have hFdeg := hF'deg_eq v
    rw [degree_append, degree_append, hMdeg] at hev
    rw [degree_append, degree_append]
    obtain ⟨k, hk⟩ := hev
    refine ⟨k - (if v ∈ rem.map Prod.fst then 1 else 0), ?_⟩
    split_ifs at hFdeg ⊢ <;> omega
  · intro u v
    have hconn := connected_badCycle_append_forest hQflat hR_sub hF u v
    induction hconn with
    | rel a b hab =>
      rcases List.mem_append.mp hab with hC | hFm
      · exact .rel _ _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hC))))
      · exact Relation.EqvGen.mono (fun x y hxy => List.mem_append.mpr (Or.inl hxy)) _ _
          (hrew.2.2.2.2.2 (a, b) hFm)
    | refl a => exact .refl a
    | symm _ _ _ ih1 => exact .symm _ _ ih1
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro e he
    rcases List.mem_append.mp he with hCF | hM'm
    · rcases List.mem_append.mp hCF with hC | hF'm
      · exact ne_of_mem_cycleEdges hndQ (by omega) hC
      · exact hrew.2.2.2.2.1 e hF'm
    · exact ne_of_mem_of_endpoints_nodup hndM (hM'_sub_M e hM'm)
  · let p : Fin n × Fin n → Bool := fun e => decide (e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c)
    have hF'filt : F'.filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he; simp only [p, decide_eq_true_eq, not_and]
      rcases hrew.2.2.2.1 e he with h1 | h2
      · intro hb1; exact absurd hb1 ((mem_goodVertices_iff c e.1).mp h1)
      · intro _ hb2; exact absurd hb2 ((mem_goodVertices_iff c e.2).mp h2)
    rw [List.filter_append, List.filter_append, hF'filt, List.append_nil, List.map_append,
      List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact (nodup_map_undirected_cycleEdges hndQ hQlen3).sublist (List.filter_sublist.map _)
    · exact (nodup_map_undirected_of_endpoints_nodup hndM').sublist (List.filter_sublist.map _)
    · intro x hxC y hyM' hxy
      subst hxy
      obtain ⟨e, heM'f, rfl⟩ := List.mem_map.mp hyM'
      obtain ⟨heM', hep⟩ := List.mem_filter.mp heM'f
      simp only [decide_eq_true_eq] at hep
      have he_not_dbl : (isBad e.1 && isBad e.2 && decide (e.2 ∈ cAdj e.1)) = false := by
        rw [hM'eq'] at heM'
        have h := (List.mem_filter.mp heM').2
        cases hcond : (isBad e.1 && isBad e.2 && decide (e.2 ∈ cAdj e.1)) <;> simp_all
      have hxC' : undirected e ∈ C.map undirected := (List.filter_sublist.map _).subset hxC
      have hmem_adj : e.2 ∈ cAdj e.1 := (buildCycleAdj_mem_iff C e.1 e.2).mpr hxC'
      simp [hisBad, hep.1, hep.2, hmem_adj] at he_not_dbl
  · intro b _
    let p : Fin n × Fin n → Bool := fun e => decide (e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c)
    change degree ((C ++ F' ++ M').filter p) b ≤ 3
    rw [List.filter_append, List.filter_append, degree_append, degree_append]
    have hCdeg : degree (C.filter p) b ≤ 2 := by
      have h1 : degree (C.filter p) b ≤ degree (badCycleEdges Q) b := degree_filter_le p C b
      rw [degree_badCycleEdges_of_nodup hndQ b] at h1
      split_ifs at h1 <;> omega
    have hF'deg : degree (F'.filter p) b = 0 := by
      apply degree_filter_eq_zero_of_all_false
      intro e he; simp only [p, decide_eq_false_iff_not, not_and]
      rcases hrew.2.2.2.1 e he with h1 | h2
      · intro hb1; exact absurd hb1 ((mem_goodVertices_iff c e.1).mp h1)
      · intro _ hb2; exact absurd hb2 ((mem_goodVertices_iff c e.2).mp h2)
    have hM'deg : degree (M'.filter p) b ≤ 1 :=
      (degree_filter_le p M' b).trans (degree_le_one_of_endpoints_nodup hndM' b)
    omega

end Papers.arxiv_2407_08392
