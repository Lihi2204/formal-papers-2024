module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.SafraTrees
public import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup

/-!
# The Five-Step Safra Transition and One-Step Node Tracking

This module defines the computable 5-step Safra transition (`macroStep`, `spawnTree`,
`horizMerge`, `pruneEmpty`, `vertMerge`), constructs the deterministic Muller automaton
`nbaToDMA B : DMA A (SafraState n)` for any nondeterministic Büchi word automaton `B : NBA A n`,
and proves the master one-step node-tracking theorem `safraStepRaw_track_node` used by both the
soundness and completeness proofs of Safra's determinization theorem.

## Main definitions

- `safraStepRaw`, `safraInit`, `safraStep`: computable initial state and 5-step transition of
  Safra's automaton.
- `hasName`, `isGreenNode`: node-presence and green-mark predicates on `SafraState n`.
- `nbaToDMA`: computable Safra determinization producing `DMA A (SafraState n)`.

## Main results

- `safraStepRaw_root_spec`: root persistence and label evolution under `safraStepRaw`.
- `safraStepRaw_track_node`: exact label, children-union, and sibling-index tracking for any
  surviving node across one Safra transition.
-/

public section

namespace Papers.arxiv_2401_06596

private theorem childrenUnion_nil {n : ℕ} : childrenUnion ([] : List (RawTree n)) = ∅ := by
  ext q; simp [mem_childrenUnion]

/-! ### Step 1: Macrostep -/

private def macroStep {n : ℕ} (img : Finset (Fin n) → Finset (Fin n)) : RawTree n → RawTree n
  | .mk nm lbl _ cs => .mk nm (img lbl) false (cs.attach.map fun ⟨c, _⟩ => macroStep img c)

private theorem macroStep_mk {n : ℕ} (img : Finset (Fin n) → Finset (Fin n))
    (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool) (cs : List (RawTree n)) :
    macroStep img (.mk nm lbl g cs) = .mk nm (img lbl) false (cs.map (macroStep img)) := by
  conv_lhs => unfold macroStep
  simp

private theorem macroStep_names {n : ℕ} (img : Finset (Fin n) → Finset (Fin n)) (t : RawTree n) :
    (macroStep img t).names = t.names := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [macroStep_mk, RawTree.names_mk, RawTree.names_mk, List.flatMap_map]
    congr 1; exact List.flatMap_congr ih

private theorem findNode_macroStep {n : ℕ} (img : Finset (Fin n) → Finset (Fin n))
    (v : Fin (2 * n)) (t : RawTree n) :
    (macroStep img t).findNode v = (t.findNode v).map (macroStep img) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [macroStep_mk, RawTree.findNode_mk, RawTree.findNode_mk]
    by_cases h : nm = v
    · simp [h, macroStep_mk]
    · simp only [h, ↓reduceIte]
      clear h
      induction cs with
      | nil => rfl
      | cons c cs ihcs =>
        simp only [List.map_cons, List.findSome?_cons, ih c (by simp)]
        cases c.findNode v with
        | none => exact ihcs fun a ha => ih a (by simp [ha])
        | some u => rfl

/-! ### Step 2: Spawning accepting children -/

private def spawnTree {n : ℕ} (acc : Fin n → Bool) :
    RawTree n → List (Fin (2 * n)) → RawTree n × List (Fin (2 * n))
  | .mk nm lbl g cs, avail =>
      let res := spawnList acc cs avail
      let cs' := res.1
      let avail' := res.2
      let accL := lbl.filter fun q => acc q = true
      if accL.Nonempty then
        match avail' with
        | fresh :: rest => (.mk nm lbl g (cs' ++ [.mk fresh accL false []]), rest)
        | [] => (.mk nm lbl g cs', [])
      else
        (.mk nm lbl g cs', avail')
where
  spawnList {n : ℕ} (acc : Fin n → Bool) :
      List (RawTree n) → List (Fin (2 * n)) → List (RawTree n) × List (Fin (2 * n))
    | [], avail => ([], avail)
    | c :: cs, avail =>
        let r1 := spawnTree acc c avail
        let r2 := spawnList acc cs r1.2
        (r1.1 :: r2.1, r2.2)

private theorem spawnTree_mk {n : ℕ} (acc : Fin n → Bool) (nm : Fin (2 * n))
    (lbl : Finset (Fin n)) (g : Bool) (cs : List (RawTree n)) (avail : List (Fin (2 * n))) :
    spawnTree acc (.mk nm lbl g cs) avail =
      let res := spawnTree.spawnList acc cs avail
      let accL := lbl.filter fun q => acc q = true
      if accL.Nonempty then
        match res.2 with
        | fresh :: rest => (.mk nm lbl g (res.1 ++ [.mk fresh accL false []]), rest)
        | [] => (.mk nm lbl g res.1, [])
      else
        (.mk nm lbl g res.1, res.2) := by
  rw [spawnTree]

private theorem spawnTree_label {n : ℕ} (acc : Fin n → Bool) (t : RawTree n)
    (avail : List (Fin (2 * n))) : (spawnTree acc t avail).1.label = t.label := by
  cases t with
  | mk nm lbl g cs =>
    rw [spawnTree_mk]; dsimp only
    split_ifs
    · cases (spawnTree.spawnList acc cs avail).2 <;> rfl
    · rfl

private theorem spawnTree_name {n : ℕ} (acc : Fin n → Bool) (t : RawTree n)
    (avail : List (Fin (2 * n))) : (spawnTree acc t avail).1.name = t.name := by
  cases t with
  | mk nm lbl g cs =>
    rw [spawnTree_mk]; dsimp only
    split_ifs
    · cases (spawnTree.spawnList acc cs avail).2 <;> rfl
    · rfl

private theorem spawnTree_names_spec {n : ℕ} (acc : Fin n → Bool) (t : RawTree n)
    (avail : List (Fin (2 * n))) (hlen : t.size ≤ avail.length) :
    ∃ used : List (Fin (2 * n)),
      avail = used ++ (spawnTree acc t avail).2 ∧
      used.length ≤ t.size ∧
      (∀ x ∈ (spawnTree acc t avail).1.names, x ∈ t.names ∨ x ∈ used) ∧
      (∀ x ∈ t.names, x ∈ (spawnTree acc t avail).1.names) ∧
      (t.names.Nodup → avail.Nodup → (∀ x ∈ t.names, x ∉ avail) →
        (spawnTree acc t avail).1.names.Nodup) := by
  induction t using RawTree.ind generalizing avail with
  | h nm lbl g cs ih =>
    have hlist : ∀ (l : List (RawTree n)) (av : List (Fin (2 * n))),
        (l.map RawTree.size).sum ≤ av.length →
        (∀ c ∈ l, ∀ av', c.size ≤ av'.length →
          ∃ used, av' = used ++ (spawnTree acc c av').2 ∧ used.length ≤ c.size ∧
            (∀ x ∈ (spawnTree acc c av').1.names, x ∈ c.names ∨ x ∈ used) ∧
            (∀ x ∈ c.names, x ∈ (spawnTree acc c av').1.names) ∧
            (c.names.Nodup → av'.Nodup → (∀ x ∈ c.names, x ∉ av') →
              (spawnTree acc c av').1.names.Nodup)) →
        ∃ used : List (Fin (2 * n)),
          av = used ++ (spawnTree.spawnList acc l av).2 ∧
          used.length ≤ (l.map RawTree.size).sum ∧
          (∀ x ∈ (spawnTree.spawnList acc l av).1.flatMap RawTree.names,
            x ∈ l.flatMap RawTree.names ∨ x ∈ used) ∧
          (∀ x ∈ l.flatMap RawTree.names,
            x ∈ (spawnTree.spawnList acc l av).1.flatMap RawTree.names) ∧
          ((l.flatMap RawTree.names).Nodup → av.Nodup →
            (∀ x ∈ l.flatMap RawTree.names, x ∉ av) →
            ((spawnTree.spawnList acc l av).1.flatMap RawTree.names).Nodup) := by
      intro l
      induction l with
      | nil =>
        intro av _ _
        exact ⟨[], by simp [spawnTree.spawnList], by simp,
          fun _ h => by simp [spawnTree.spawnList] at h,
          fun _ h => by simp at h, fun _ _ _ => by simp [spawnTree.spawnList]⟩
      | cons c cs' ihl =>
        intro av hav hc_ih
        simp only [List.map_cons, List.sum_cons] at hav
        rcases hc_ih c (by simp) av (by omega) with ⟨u1, hu1_eq, hu1_len, hu1_in, hu1_sub, hu1_nd⟩
        have hrem_len : (cs'.map RawTree.size).sum ≤ (spawnTree acc c av).2.length := by
          have := congrArg List.length hu1_eq; rw [List.length_append] at this; omega
        rcases ihl (spawnTree acc c av).2 hrem_len (fun a ha => hc_ih a (by simp [ha])) with
          ⟨u2, hu2_eq, hu2_len, hu2_in, hu2_sub, hu2_nd⟩
        refine ⟨u1 ++ u2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [spawnTree.spawnList, List.append_assoc, ← hu2_eq, ← hu1_eq]
        · rw [List.length_append, List.map_cons, List.sum_cons]; omega
        · intro x hx
          simp only [spawnTree.spawnList, List.flatMap_cons, List.mem_append] at hx ⊢
          rcases hx with hx1 | hx2
          · rcases hu1_in x hx1 with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
          · rcases hu2_in x hx2 with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
        · intro x hx
          simp only [spawnTree.spawnList, List.flatMap_cons, List.mem_append] at hx ⊢
          rcases hx with hx1 | hx2
          · exact Or.inl (hu1_sub x hx1)
          · exact Or.inr (hu2_sub x hx2)
        · intro hnd hav_nd hdisj
          have hav_nd_orig := hav_nd
          rw [List.flatMap_cons, List.nodup_append] at hnd
          rw [hu1_eq, List.nodup_append] at hav_nd
          have hdisj1 : ∀ x ∈ c.names, x ∉ av := fun x hx =>
            hdisj x (List.mem_flatMap.mpr ⟨c, by simp, hx⟩)
          have hdisj2 : ∀ x ∈ cs'.flatMap RawTree.names, x ∉ (spawnTree acc c av).2 :=
            fun x hx hmem =>
              hdisj x (by simp [hx]) (by rw [hu1_eq]; exact List.mem_append_right u1 hmem)
          simp only [spawnTree.spawnList, List.flatMap_cons, List.nodup_append]
          refine ⟨hu1_nd hnd.1 hav_nd_orig hdisj1,
            hu2_nd hnd.2.1 hav_nd.2.1 hdisj2, fun x hx1 y hx2 hxy => ?_⟩
          subst hxy
          rcases hu1_in x hx1 with hxc | hxu1 <;> rcases hu2_in x hx2 with hxcs | hxu2
          · exact hnd.2.2 x hxc x hxcs rfl
          · exact hdisj x (by simp [hxc]) (by rw [hu1_eq, hu2_eq]; simp [hxu2])
          · exact hdisj x (by simp [hxcs]) (by rw [hu1_eq]; simp [hxu1])
          · exact hav_nd.2.2 x hxu1 x (by rw [hu2_eq]; simp [hxu2]) rfl
    rw [RawTree.size_mk] at hlen
    rcases hlist cs avail (by omega) ih with ⟨u_cs, hcs_eq, hcs_len, hcs_in, hcs_sub, hcs_nd⟩
    rw [spawnTree_mk]; dsimp only
    split_ifs with hacc
    · have hrem_pos : 1 ≤ (spawnTree.spawnList acc cs avail).2.length := by
        have := congrArg List.length hcs_eq; rw [List.length_append] at this; omega
      cases hrem : (spawnTree.spawnList acc cs avail).2 with
      | nil => simp [hrem] at hrem_pos
      | cons fresh rest =>
        refine ⟨u_cs ++ [fresh], ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.append_assoc, List.singleton_append, ← hrem, ← hcs_eq]
        · rw [RawTree.size_mk, List.length_append, List.length_singleton]; omega
        · intro x hx
          rw [RawTree.names_mk] at hx; rw [RawTree.names_mk]
          simp only [List.mem_cons, List.flatMap_append, List.flatMap_singleton,
            List.mem_append] at hx ⊢
          rcases hx with rfl | hx_cs | hx_f
          · exact Or.inl (Or.inl rfl)
          · rcases hcs_in x hx_cs with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h)
          · rw [RawTree.names_mk] at hx_f
            simp only [List.flatMap_nil, List.mem_singleton] at hx_f
            exact Or.inr (Or.inr (Or.inl hx_f))
        · intro x hx
          rw [RawTree.names_mk] at hx; rw [RawTree.names_mk]
          simp only [List.mem_cons, List.flatMap_append, List.flatMap_singleton,
            List.mem_append] at hx ⊢
          rcases hx with rfl | hx_cs
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (hcs_sub x hx_cs))
        · intro hnd hav_nd hdisj
          have hav_nd_orig := hav_nd
          rw [RawTree.names_mk, List.nodup_cons] at hnd ⊢
          rw [hcs_eq, hrem, List.nodup_append, List.nodup_cons] at hav_nd
          have hdisj_cs : ∀ x ∈ cs.flatMap RawTree.names, x ∉ avail := fun x hx =>
            hdisj x (by rw [RawTree.names_mk]; exact List.mem_cons_of_mem _ hx)
          have hnm_not_av : nm ∉ avail :=
            hdisj nm (by rw [RawTree.names_mk]; exact List.mem_cons_self)
          have hnd_cs := hcs_nd hnd.2 hav_nd_orig hdisj_cs
          constructor
          · intro hmem
            rw [List.flatMap_append, List.flatMap_singleton, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · rcases hcs_in nm h1 with h | h
              · exact hnd.1 h
              · exact hnm_not_av (by rw [hcs_eq]; exact List.mem_append_left _ h)
            · rw [RawTree.names_mk] at h2
              simp only [List.flatMap_nil, List.mem_singleton] at h2
              exact hnm_not_av (by rw [hcs_eq, hrem, h2]; simp)
          · rw [List.flatMap_append, List.flatMap_singleton, List.nodup_append]
            refine ⟨hnd_cs, by rw [RawTree.names_mk]; simp, fun x hx1 y hy2 hxy => ?_⟩
            subst hxy
            rw [RawTree.names_mk] at hy2
            simp only [List.flatMap_nil, List.mem_singleton] at hy2
            subst hy2
            rcases hcs_in x hx1 with h | h
            · exact hdisj x (by rw [RawTree.names_mk]; exact List.mem_cons_of_mem _ h)
                (by rw [hcs_eq, hrem]; simp)
            · exact hav_nd.2.2 x h x List.mem_cons_self rfl
    · refine ⟨u_cs, hcs_eq, by rw [RawTree.size_mk]; omega, ?_, ?_, ?_⟩
      · intro x hx
        rw [RawTree.names_mk] at hx; rw [RawTree.names_mk]
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl (Or.inl rfl)
        · rcases hcs_in x hx with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      · intro x hx
        rw [RawTree.names_mk] at hx; rw [RawTree.names_mk]
        simp only [List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (hcs_sub x hx)
      · intro hnd hav_nd hdisj
        rw [RawTree.names_mk, List.nodup_cons] at hnd ⊢
        have hdisj_cs : ∀ x ∈ cs.flatMap RawTree.names, x ∉ avail := fun x hx =>
          hdisj x (by rw [RawTree.names_mk]; exact List.mem_cons_of_mem _ hx)
        have hnm_not_av : nm ∉ avail :=
          hdisj nm (by rw [RawTree.names_mk]; exact List.mem_cons_self)
        refine ⟨fun hmem => ?_, hcs_nd hnd.2 hav_nd hdisj_cs⟩
        rcases hcs_in nm hmem with h | h
        · exact hnd.1 h
        · exact hnm_not_av (by rw [hcs_eq]; exact List.mem_append_left _ h)

/-! ### Step 3: Horizontal merge -/

private def removeStates {n : ℕ} (S : Finset (Fin n)) : RawTree n → RawTree n
  | .mk nm lbl g cs => .mk nm (lbl \ S) g (cs.attach.map fun ⟨c, _⟩ => removeStates S c)

private theorem removeStates_mk {n : ℕ} (S : Finset (Fin n)) (nm : Fin (2 * n))
    (lbl : Finset (Fin n)) (g : Bool) (cs : List (RawTree n)) :
    removeStates S (.mk nm lbl g cs) = .mk nm (lbl \ S) g (cs.map (removeStates S)) := by
  conv_lhs => unfold removeStates
  simp

private theorem removeStates_label {n : ℕ} (S : Finset (Fin n)) (t : RawTree n) :
    (removeStates S t).label = t.label \ S := by
  cases t; rw [removeStates_mk]; rfl

private theorem removeStates_name {n : ℕ} (S : Finset (Fin n)) (t : RawTree n) :
    (removeStates S t).name = t.name := by
  cases t; rw [removeStates_mk]; rfl

private theorem removeStates_names {n : ℕ} (S : Finset (Fin n)) (t : RawTree n) :
    (removeStates S t).names = t.names := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [removeStates_mk, RawTree.names_mk, RawTree.names_mk, List.flatMap_map]
    congr 1; exact List.flatMap_congr ih

private theorem findNode_removeStates {n : ℕ} (S : Finset (Fin n)) (v : Fin (2 * n))
    (t : RawTree n) :
    (removeStates S t).findNode v = (t.findNode v).map (removeStates S) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [removeStates_mk, RawTree.findNode_mk, RawTree.findNode_mk]
    by_cases h : nm = v
    · simp [h, removeStates_mk]
    · simp only [h, ↓reduceIte]; clear h
      induction cs with
      | nil => rfl
      | cons c cs ihcs =>
        simp only [List.map_cons, List.findSome?_cons, ih c (by simp)]
        cases c.findNode v with
        | none => exact ihcs fun a ha => ih a (by simp [ha])
        | some u => rfl

private theorem removeStates_removeStates {n : ℕ} (S₁ S₂ : Finset (Fin n)) (t : RawTree n) :
    removeStates S₁ (removeStates S₂ t) = removeStates (S₁ ∪ S₂) t := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [removeStates_mk, removeStates_mk, removeStates_mk, List.map_map]
    congr 1
    · ext q; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    · exact List.map_congr_left fun c hc => ih c hc

private def horizClean {n : ℕ} (seen : Finset (Fin n)) : List (RawTree n) → List (RawTree n)
  | [] => []
  | c :: cs => removeStates seen c :: horizClean (seen ∪ c.label) cs

private def horizMerge {n : ℕ} : RawTree n → RawTree n
  | .mk nm lbl g cs =>
      .mk nm lbl g (horizClean ∅ (cs.attach.map fun ⟨c, _⟩ => horizMerge c))

private theorem horizMerge_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    horizMerge (.mk nm lbl g cs) = .mk nm lbl g (horizClean ∅ (cs.map horizMerge)) := by
  conv_lhs => unfold horizMerge
  simp

private theorem horizMerge_label {n : ℕ} (t : RawTree n) : (horizMerge t).label = t.label := by
  cases t; rw [horizMerge_mk]; rfl

private theorem horizMerge_name {n : ℕ} (t : RawTree n) : (horizMerge t).name = t.name := by
  cases t; rw [horizMerge_mk]; rfl

private theorem horizClean_names {n : ℕ} (seen : Finset (Fin n)) (cs : List (RawTree n)) :
    (horizClean seen cs).flatMap RawTree.names = cs.flatMap RawTree.names := by
  induction cs generalizing seen with
  | nil => rfl
  | cons c cs ih => simp only [horizClean, List.flatMap_cons, removeStates_names, ih]

private theorem horizMerge_names {n : ℕ} (t : RawTree n) : (horizMerge t).names = t.names := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [horizMerge_mk, RawTree.names_mk, RawTree.names_mk, horizClean_names, List.flatMap_map]
    congr 1; exact List.flatMap_congr ih

private theorem horizClean_union {n : ℕ} (seen : Finset (Fin n)) (cs : List (RawTree n)) :
    childrenUnion (horizClean seen cs) = childrenUnion cs \ seen := by
  induction cs generalizing seen with
  | nil => ext q; simp [horizClean, mem_childrenUnion]
  | cons c cs ih =>
    ext q
    simp only [horizClean, mem_childrenUnion, List.mem_cons, exists_eq_or_imp, removeStates_label,
      Finset.mem_sdiff]
    have hrest := Finset.ext_iff.mp (ih (seen ∪ c.label)) q
    simp only [mem_childrenUnion, Finset.mem_sdiff, Finset.mem_union] at hrest
    rw [hrest]
    by_cases hqc : q ∈ c.label <;> by_cases hqs : q ∈ seen <;> simp [hqc, hqs]

private theorem horizClean_pairwise_disjoint {n : ℕ} (seen : Finset (Fin n))
    (cs : List (RawTree n)) :
    (horizClean seen cs).Pairwise fun c₁ c₂ => Disjoint c₁.label c₂.label := by
  induction cs generalizing seen with
  | nil => simp [horizClean]
  | cons c cs ih =>
    simp only [horizClean, List.pairwise_cons]
    refine ⟨fun c' hc' => ?_, ih (seen ∪ c.label)⟩
    have hsub : c'.label ⊆ childrenUnion (horizClean (seen ∪ c.label) cs) := fun q hq =>
      (mem_childrenUnion _ q).mpr ⟨c', hc', hq⟩
    rw [horizClean_union] at hsub
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [removeStates_label, Finset.mem_sdiff] at hq1
    exact (Finset.mem_sdiff.mp (hsub hq2)).2 (Finset.mem_union_right seen hq1.1)

private theorem findNode_horizMerge {n : ℕ} (v : Fin (2 * n)) (t : RawTree n) :
    ∀ u, t.findNode v = some u →
      ∃ S_anc : Finset (Fin n),
        (horizMerge t).findNode v = some (removeStates S_anc (horizMerge u)) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    intro u hu
    rw [horizMerge_mk, RawTree.findNode_mk]
    rw [RawTree.findNode_mk] at hu
    by_cases h : nm = v
    · simp only [h, ↓reduceIte, Option.some.injEq] at hu ⊢
      subst hu
      refine ⟨∅, ?_⟩
      have hrem : ∀ x : RawTree n, removeStates ∅ x = x := by
        intro x
        induction x using RawTree.ind with
        | h nm' lbl' g' cs' ihx =>
          rw [removeStates_mk, Finset.sdiff_empty]
          congr 1; simpa using List.map_congr_left ihx
      rw [hrem, horizMerge_mk]
    · simp only [h, ↓reduceIte] at hu ⊢
      have hclean : ∀ (seen : Finset (Fin n)) (l : List (RawTree n)),
          (∀ c ∈ l, ∀ u', c.findNode v = some u' →
            ∃ S, (horizMerge c).findNode v = some (removeStates S (horizMerge u'))) →
          l.findSome? (RawTree.findNode v) = some u →
          ∃ S, (horizClean seen (l.map horizMerge)).findSome? (RawTree.findNode v) =
            some (removeStates S (horizMerge u)) := by
        intro seen l
        induction l generalizing seen with
        | nil => intro _ h1; cases h1
        | cons c cs' ihl =>
          intro hih hfind
          simp only [List.map_cons, horizClean, List.findSome?_cons, findNode_removeStates]
          simp only [List.findSome?_cons] at hfind
          cases hcf : c.findNode v with
          | some w =>
            rw [hcf] at hfind; cases hfind
            rcases hih c (by simp) u hcf with ⟨S, hS⟩
            rw [hS]; exact ⟨seen ∪ S, by simp [removeStates_removeStates]⟩
          | none =>
            rw [hcf] at hfind
            have hnone : (horizMerge c).findNode v = none := by
              cases hhm : (horizMerge c).findNode v with
              | none => rfl
              | some w =>
                have hmem : v ∈ (horizMerge c).names :=
                  ((horizMerge c).findNode_isSome_iff_mem_names v).mp (by simp [hhm])
                rw [horizMerge_names] at hmem
                have hsome := (c.findNode_isSome_iff_mem_names v).mpr hmem
                simp [hcf] at hsome
            rw [hnone]
            exact ihl (seen ∪ (horizMerge c).label) (fun a ha => hih a (by simp [ha])) hfind
      exact hclean ∅ cs ih hu

/-! ### Step 4: Pruning empty nodes and weak tree invariants -/

private def pruneEmpty {n : ℕ} : RawTree n → RawTree n
  | .mk nm lbl g cs =>
      .mk nm lbl g (cs.attach.filterMap fun ⟨c, _⟩ =>
        if c.label.Nonempty then some (pruneEmpty c) else none)

private theorem pruneEmpty_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    pruneEmpty (.mk nm lbl g cs) =
      .mk nm lbl g (cs.filterMap fun c =>
        if c.label.Nonempty then some (pruneEmpty c) else none) := by
  conv_lhs => unfold pruneEmpty
  congr 1; clear nm lbl g
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.attach_cons, List.filterMap_cons]
    split_ifs
    · simp only [List.filterMap_map]; exact congrArg (pruneEmpty c :: ·) ih
    · simp only [List.filterMap_map]; exact ih

private theorem pruneEmpty_label {n : ℕ} (t : RawTree n) : (pruneEmpty t).label = t.label := by
  cases t; rw [pruneEmpty_mk]; rfl

private theorem pruneEmpty_name {n : ℕ} (t : RawTree n) : (pruneEmpty t).name = t.name := by
  cases t; rw [pruneEmpty_mk]; rfl

private def SubLabels {n : ℕ} : RawTree n → Prop
  | .mk _ lbl _ cs => (∀ c ∈ cs, c.label ⊆ lbl) ∧ ∀ c ∈ cs, SubLabels c

private theorem subLabels_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    SubLabels (.mk nm lbl g cs) ↔ (∀ c ∈ cs, c.label ⊆ lbl) ∧ ∀ c ∈ cs, SubLabels c := by
  rw [SubLabels]

private theorem subLabels_of_localValid {n : ℕ} {t : RawTree n} (h : t.localValid = true) :
    SubLabels t := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [RawTree.localValid_eq_true_iff] at h
    rw [subLabels_mk]
    exact ⟨fun c hc q hq => h.2.2.1.subset ((mem_childrenUnion cs q).mpr ⟨c, hc, hq⟩),
      fun c hc => ih c hc (h.2.2.2 c hc)⟩

private theorem subLabels_macroStep {n : ℕ} {img : Finset (Fin n) → Finset (Fin n)}
    (hmono : ∀ ⦃A B⦄, A ⊆ B → img A ⊆ img B) {t : RawTree n} (ht : SubLabels t) :
    SubLabels (macroStep img t) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [subLabels_mk] at ht
    rw [macroStep_mk, subLabels_mk]
    refine ⟨fun c' hc' => ?_, fun c' hc' => ?_⟩
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      cases c; rw [macroStep_mk]; exact hmono (ht.1 _ hc)
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      exact ih c hc (ht.2 c hc)

private theorem subLabels_spawnTree {n : ℕ} (acc : Fin n → Bool) {t : RawTree n}
    (ht : SubLabels t) (avail : List (Fin (2 * n))) :
    SubLabels (spawnTree acc t avail).1 := by
  induction t using RawTree.ind generalizing avail with
  | h nm lbl g cs ih =>
    rw [subLabels_mk] at ht
    have hlist : ∀ (l : List (RawTree n)) (av : List (Fin (2 * n))),
        (∀ c ∈ l, SubLabels c) →
        (∀ c ∈ l, c.label ⊆ lbl) →
        (∀ c ∈ l, SubLabels c → ∀ av', SubLabels (spawnTree acc c av').1) →
        (∀ c' ∈ (spawnTree.spawnList acc l av).1, c'.label ⊆ lbl ∧ SubLabels c') := by
      intro l
      induction l with
      | nil => intro _ _ _ _ _ hc'; cases hc'
      | cons c cs' ihl =>
        intro av hsl hsub hih c' hc'
        simp only [spawnTree.spawnList, List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · exact ⟨by rw [spawnTree_label]; exact hsub c (by simp),
            hih c (by simp) (hsl c (by simp)) av⟩
        · exact ihl _ (fun a ha => hsl a (by simp [ha])) (fun a ha => hsub a (by simp [ha]))
            (fun a ha => hih a (by simp [ha])) c' hc'
    have hcs := hlist cs avail ht.2 ht.1 ih
    rw [spawnTree_mk]; dsimp only
    split_ifs with hacc
    · cases (spawnTree.spawnList acc cs avail).2 with
      | nil => rw [subLabels_mk]; exact ⟨fun c hc => (hcs c hc).1, fun c hc => (hcs c hc).2⟩
      | cons fresh rest =>
        rw [subLabels_mk]
        refine ⟨fun c hc => ?_, fun c hc => ?_⟩
        · rcases List.mem_append.mp hc with h1 | h2
          · exact (hcs c h1).1
          · simp only [List.mem_singleton] at h2; subst h2; exact Finset.filter_subset _ _
        · rcases List.mem_append.mp hc with h1 | h2
          · exact (hcs c h1).2
          · simp only [List.mem_singleton] at h2; subst h2
            rw [subLabels_mk]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · rw [subLabels_mk]; exact ⟨fun c hc => (hcs c hc).1, fun c hc => (hcs c hc).2⟩

private theorem subLabels_removeStates {n : ℕ} (S : Finset (Fin n)) {t : RawTree n}
    (ht : SubLabels t) : SubLabels (removeStates S t) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [subLabels_mk] at ht; rw [removeStates_mk, subLabels_mk]
    refine ⟨fun c' hc' => ?_, fun c' hc' => ?_⟩
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      rw [removeStates_label]; exact Finset.sdiff_subset_sdiff (ht.1 c hc) subset_rfl
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (ht.2 c hc)

private def DisjSibs {n : ℕ} : RawTree n → Prop
  | .mk _ _ _ cs =>
      (cs.Pairwise fun c₁ c₂ => Disjoint c₁.label c₂.label) ∧ ∀ c ∈ cs, DisjSibs c

private theorem disjSibs_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    DisjSibs (.mk nm lbl g cs) ↔
      (cs.Pairwise fun c₁ c₂ => Disjoint c₁.label c₂.label) ∧ ∀ c ∈ cs, DisjSibs c := by
  rw [DisjSibs]

private theorem disjSibs_removeStates {n : ℕ} (S : Finset (Fin n)) {t : RawTree n}
    (ht : DisjSibs t) : DisjSibs (removeStates S t) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [disjSibs_mk] at ht; rw [removeStates_mk, disjSibs_mk]
    refine ⟨?_, fun c' hc' => ?_⟩
    · rw [List.pairwise_map]
      exact ht.1.imp fun hd => by
        rw [removeStates_label, removeStates_label]
        exact hd.mono Finset.sdiff_subset Finset.sdiff_subset
    · rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩; exact ih c hc (ht.2 c hc)

private theorem subLabels_and_disjSibs_horizMerge {n : ℕ} {t : RawTree n} (ht : SubLabels t) :
    SubLabels (horizMerge t) ∧ DisjSibs (horizMerge t) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [subLabels_mk] at ht; rw [horizMerge_mk, subLabels_mk, disjSibs_mk]
    have hclean : ∀ (seen : Finset (Fin n)) (l : List (RawTree n)),
        (∀ c ∈ l, c.label ⊆ lbl ∧ SubLabels c ∧ DisjSibs c) →
        ∀ c' ∈ horizClean seen l, c'.label ⊆ lbl ∧ SubLabels c' ∧ DisjSibs c' := by
      intro seen l
      induction l generalizing seen with
      | nil => intro _ _ hc'; cases hc'
      | cons c cs' ihl =>
        intro hall c' hc'
        simp only [horizClean, List.mem_cons] at hc'
        rcases hc' with rfl | hc'
        · rcases hall c (by simp) with ⟨hsub, hsl, hds⟩
          exact ⟨by rw [removeStates_label]; exact Finset.sdiff_subset.trans hsub,
            subLabels_removeStates seen hsl, disjSibs_removeStates seen hds⟩
        · exact ihl _ (fun a ha => hall a (by simp [ha])) c' hc'
    have hmap : ∀ c ∈ cs.map horizMerge, c.label ⊆ lbl ∧ SubLabels c ∧ DisjSibs c := by
      intro c' hc'
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      rcases ih c hc (ht.2 c hc) with ⟨hsl, hds⟩
      exact ⟨by rw [horizMerge_label]; exact ht.1 c hc, hsl, hds⟩
    have hall := hclean ∅ (cs.map horizMerge) hmap
    exact ⟨⟨fun c hc => (hall c hc).1, fun c hc => (hall c hc).2.1⟩,
      ⟨horizClean_pairwise_disjoint ∅ _, fun c hc => (hall c hc).2.2⟩⟩

private theorem pruneEmpty_names_sublist {n : ℕ} (t : RawTree n) :
    List.Sublist (pruneEmpty t).names t.names := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [pruneEmpty_mk, RawTree.names_mk, RawTree.names_mk]
    apply List.Sublist.cons_cons; clear nm lbl g
    induction cs with
    | nil => simp
    | cons c cs' ihcs =>
      simp only [List.filterMap_cons, List.flatMap_cons]
      split_ifs
      · simp only [List.flatMap_cons]
        exact (ih c (by simp)).append (ihcs fun a ha => ih a (by simp [ha]))
      · exact (ihcs fun a ha => ih a (by simp [ha])).trans (List.sublist_append_right _ _)

private theorem pruneEmpty_props {n : ℕ} {t : RawTree n} (hsub : SubLabels t) (hdisj : DisjSibs t)
    (hne : t.label.Nonempty) :
    SubLabels (pruneEmpty t) ∧ DisjSibs (pruneEmpty t) ∧
    (∀ u, (pruneEmpty t).findNode u.name = some u → u.label.Nonempty) ∧
    (childrenUnion (pruneEmpty t).children = childrenUnion t.children) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [subLabels_mk] at hsub; rw [disjSibs_mk] at hdisj; rw [pruneEmpty_mk]
    have hne_all : ∀ c' ∈ cs.filterMap
        (fun c => if c.label.Nonempty then some (pruneEmpty c) else none),
        c'.label.Nonempty ∧ c'.label ⊆ lbl ∧ SubLabels c' ∧ DisjSibs c' ∧
        (∀ u, c'.findNode u.name = some u → u.label.Nonempty) := by
      intro c' hc'
      rcases List.mem_filterMap.mp hc' with ⟨c, hc, hres⟩
      by_cases hne_c : c.label.Nonempty
      · simp only [hne_c, ↓reduceIte, Option.some.injEq] at hres; subst hres
        rcases ih c hc (hsub.2 c hc) (hdisj.2 c hc) hne_c with ⟨hs, hd, hnu, _⟩
        exact ⟨by rwa [pruneEmpty_label], by rw [pruneEmpty_label]; exact hsub.1 c hc, hs, hd, hnu⟩
      · simp [hne_c] at hres
    have hpw : (cs.filterMap fun c =>
        if c.label.Nonempty then some (pruneEmpty c) else none).Pairwise
        fun c₁ c₂ => Disjoint c₁.label c₂.label := by
      have hp := hdisj.1; clear hsub hdisj ih hne_all hne
      induction cs with
      | nil => simp
      | cons c cs' ihcs =>
        rw [List.pairwise_cons] at hp; simp only [List.filterMap_cons]
        split_ifs with hne_c
        · rw [List.pairwise_cons]
          refine ⟨fun c' hc' => ?_, ihcs hp.2⟩
          rcases List.mem_filterMap.mp hc' with ⟨d, hd, hres⟩
          by_cases hne_d : d.label.Nonempty
          · simp only [hne_d, ↓reduceIte, Option.some.injEq] at hres; subst hres
            rw [pruneEmpty_label, pruneEmpty_label]; exact hp.1 d hd
          · simp [hne_d] at hres
        · exact ihcs hp.2
    have hunion : childrenUnion (cs.filterMap fun c =>
        if c.label.Nonempty then some (pruneEmpty c) else none) = childrenUnion cs := by
      ext q; simp only [mem_childrenUnion, List.mem_filterMap]
      constructor
      · rintro ⟨c', ⟨c, hc, hres⟩, hq⟩
        by_cases hne_c : c.label.Nonempty
        · simp only [hne_c, ↓reduceIte, Option.some.injEq] at hres; subst hres
          exact ⟨c, hc, by rwa [pruneEmpty_label] at hq⟩
        · simp [hne_c] at hres
      · rintro ⟨c, hc, hq⟩
        exact ⟨pruneEmpty c, ⟨c, hc, by simp [show c.label.Nonempty from ⟨q, hq⟩]⟩,
          by rwa [pruneEmpty_label]⟩
    refine ⟨by rw [subLabels_mk]; exact ⟨fun c hc => (hne_all c hc).2.1,
        fun c hc => (hne_all c hc).2.2.1⟩,
      by rw [disjSibs_mk]; exact ⟨hpw, fun c hc => (hne_all c hc).2.2.2.1⟩,
      fun u hu => ?_, hunion⟩
    rw [RawTree.findNode_mk] at hu
    by_cases heq : nm = u.name
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hu
      rw [← hu]; exact hne
    · simp only [heq, ↓reduceIte] at hu
      rcases List.exists_of_findSome?_eq_some hu with ⟨c', hc', hcu⟩
      exact (hne_all c' hc').2.2.2.2 u hcu

private theorem findNode_hereditary {n : ℕ} {P : RawTree n → Prop}
    (hP : ∀ nm lbl g cs, P (.mk nm lbl g cs) → ∀ c ∈ cs, P c)
    (v : Fin (2 * n)) {x y : RawTree n} (hx : P x) (hxy : x.findNode v = some y) : P y := by
  induction x using RawTree.ind with
  | h nx lx gx csx ihx =>
    rw [RawTree.findNode_mk] at hxy
    by_cases hx_eq : nx = v
    · subst hx_eq; simp only [↓reduceIte, Option.some.injEq] at hxy; rw [← hxy]; exact hx
    · simp only [hx_eq, ↓reduceIte] at hxy
      rcases List.exists_of_findSome?_eq_some hxy with ⟨d, hd, hdy⟩
      exact ihx d hd (hP _ _ _ _ hx d hd) hdy

private theorem findNode_label_subset_of_subLabels {n : ℕ} (v : Fin (2 * n))
    {x y : RawTree n} (hx : SubLabels x) (hxy : x.findNode v = some y) :
    y.label ⊆ x.label := by
  induction x using RawTree.ind with
  | h nx lx gx csx ihx =>
    rw [subLabels_mk] at hx; rw [RawTree.findNode_mk] at hxy
    by_cases hx_eq : nx = v
    · simp only [hx_eq, ↓reduceIte, Option.some.injEq] at hxy; subst hxy; exact subset_rfl
    · simp only [hx_eq, ↓reduceIte] at hxy
      rcases List.exists_of_findSome?_eq_some hxy with ⟨d, hd, hdy⟩
      exact (ihx d hd (hx.2 d hd) hdy).trans (hx.1 d hd)

private theorem findNode_pruneEmpty {n : ℕ} (v : Fin (2 * n)) {t u : RawTree n}
    (hsub : SubLabels t) (hnd : t.names.Nodup)
    (h : t.findNode v = some u) (hune : u.label.Nonempty) :
    (pruneEmpty t).findNode v = some (pruneEmpty u) := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [subLabels_mk] at hsub
    rw [pruneEmpty_mk, RawTree.findNode_mk]; rw [RawTree.findNode_mk] at h
    by_cases heq : nm = v
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h ⊢; subst h; rw [pruneEmpty_mk]
    · simp only [heq, ↓reduceIte] at h ⊢
      rcases List.exists_of_findSome?_eq_some h with ⟨c, hc, hcu⟩
      have hcne : c.label.Nonempty := by
        rcases hune with ⟨q, hq⟩
        exact ⟨q, findNode_label_subset_of_subLabels v (hsub.2 c hc) hcu hq⟩
      have hnd_pr : (pruneEmpty (.mk nm lbl g cs)).names.Nodup :=
        hnd.sublist (pruneEmpty_names_sublist _)
      rw [pruneEmpty_mk] at hnd_pr
      rw [RawTree.names_mk, List.nodup_cons] at hnd
      have hcnd : c.names.Nodup := (List.nodup_flatMap.mp hnd.2).1 c hc
      have hc_pr := ih c hc (hsub.2 c hc) hcnd hcu
      have hmem_pr : pruneEmpty c ∈ cs.filterMap (fun c =>
          if c.label.Nonempty then some (pruneEmpty c) else none) :=
        List.mem_filterMap.mpr ⟨c, hc, by simp [hcne]⟩
      have hres := RawTree.findNode_eq_some_of_mem_children hnd_pr hmem_pr hc_pr
      rw [RawTree.findNode_mk] at hres
      simpa [heq] using hres

/-! ### Step 5: Vertical merge -/

private def vertMerge {n : ℕ} : RawTree n → RawTree n
  | .mk nm lbl _ cs =>
      let cs' := cs.attach.map fun ⟨c, _⟩ => vertMerge c
      if childrenUnion cs' = lbl then .mk nm lbl true [] else .mk nm lbl false cs'

private theorem vertMerge_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    vertMerge (.mk nm lbl g cs) =
      if childrenUnion (cs.map vertMerge) = lbl then .mk nm lbl true []
      else .mk nm lbl false (cs.map vertMerge) := by
  conv_lhs => unfold vertMerge
  simp

private theorem vertMerge_label {n : ℕ} (t : RawTree n) : (vertMerge t).label = t.label := by
  cases t; rw [vertMerge_mk]; split_ifs <;> rfl

private theorem vertMerge_name {n : ℕ} (t : RawTree n) : (vertMerge t).name = t.name := by
  cases t; rw [vertMerge_mk]; split_ifs <;> rfl

private theorem vertMerge_names_sublist {n : ℕ} (t : RawTree n) :
    List.Sublist (vertMerge t).names t.names := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [vertMerge_mk]
    split_ifs with heq
    · rw [RawTree.names_mk, RawTree.names_mk]
      exact List.Sublist.cons_cons nm (List.nil_sublist _)
    · rw [RawTree.names_mk, RawTree.names_mk]
      apply List.Sublist.cons_cons
      clear heq
      induction cs with
      | nil => simp
      | cons c cs' ihcs =>
        simp only [List.map_cons, List.flatMap_cons]
        exact (ih c (by simp)).append (ihcs fun a ha => ih a (by simp [ha]))

private theorem vertMerge_localValid {n : ℕ} {t : RawTree n} (hsub : SubLabels t)
    (hdisj : DisjSibs t) (hne : ∀ u, t.findNode u.name = some u → u.label.Nonempty)
    (hnd : t.names.Nodup) : (vertMerge t).localValid = true := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    have hlbl_ne : lbl.Nonempty :=
      hne (.mk nm lbl g cs) (by rw [RawTree.findNode_mk]; simp [RawTree.name_mk])
    rw [subLabels_mk] at hsub; rw [disjSibs_mk] at hdisj; rw [vertMerge_mk]
    have hcu : childrenUnion (cs.map vertMerge) = childrenUnion cs :=
      childrenUnion_map_label vertMerge_label cs
    split_ifs with heq
    · rw [RawTree.localValid_eq_true_iff]
      refine ⟨hlbl_ne, by simp, ?_, fun _ h => (by cases h)⟩
      rw [childrenUnion_nil, Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.empty_subset _, fun hemp => by
        rcases hlbl_ne with ⟨q, hq⟩; rw [← hemp] at hq; exact Finset.notMem_empty q hq⟩
    · rw [RawTree.localValid_eq_true_iff]
      have hpw : (cs.map vertMerge).Pairwise fun c₁ c₂ => Disjoint c₁.label c₂.label := by
        rw [List.pairwise_map]
        exact hdisj.1.imp fun hd => by rwa [vertMerge_label, vertMerge_label]
      have hsub_u : childrenUnion (cs.map vertMerge) ⊆ lbl := fun q hq => by
        rw [hcu, mem_childrenUnion] at hq
        rcases hq with ⟨c, hc, hqc⟩; exact hsub.1 c hc hqc
      refine ⟨hlbl_ne, hpw, Finset.ssubset_iff_subset_ne.mpr ⟨hsub_u, heq⟩, fun c' hc' => ?_⟩
      rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
      have hnd_orig := hnd
      rw [RawTree.names_mk, List.nodup_cons] at hnd
      have hcnd : c.names.Nodup := (List.nodup_flatMap.mp hnd.2).1 c hc
      have hcne : ∀ u, c.findNode u.name = some u → u.label.Nonempty := fun u hu =>
        hne u (RawTree.findNode_eq_some_of_mem_children hnd_orig hc hu)
      exact ih c hc (hsub.2 c hc) (hdisj.2 c hc) hcne hcnd

private theorem findNode_vertMerge {n : ℕ} (v : Fin (2 * n)) {t u' : RawTree n}
    (hnd : t.names.Nodup) (h : (vertMerge t).findNode v = some u') :
    ∃ u, t.findNode v = some u ∧ u' = vertMerge u := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [vertMerge_mk] at h
    split_ifs at h with heq
    · rw [RawTree.findNode_mk] at h
      split_ifs at h with hnm
      · cases h
        refine ⟨.mk nm lbl g cs, by rw [RawTree.findNode_mk]; simp [hnm], ?_⟩
        rw [vertMerge_mk]; simp only [heq, ↓reduceIte]
      · cases h
    · rw [RawTree.findNode_mk] at h
      split_ifs at h with hnm
      · cases h
        refine ⟨.mk nm lbl g cs, by rw [RawTree.findNode_mk]; simp [hnm], ?_⟩
        rw [vertMerge_mk]; simp only [heq, ↓reduceIte]
      · rcases List.exists_of_findSome?_eq_some h with ⟨c', hc', hcu'⟩
        rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
        have hnd_orig := hnd
        rw [RawTree.names_mk, List.nodup_cons] at hnd
        have hcnd : c.names.Nodup := (List.nodup_flatMap.mp hnd.2).1 c hc
        rcases ih c hc hcnd hcu' with ⟨u, hcu, rfl⟩
        exact ⟨u, RawTree.findNode_eq_some_of_mem_children hnd_orig hc hcu, rfl⟩

/-! ### Complete Safra transition and `nbaToDMA` -/

/-- The raw 5-step Safra transition on an NBA `B` and letter `a`. -/
def safraStepRaw {A : Type*} {n : ℕ} (B : NBA A n) (a : A) (t : RawTree n) : Option (RawTree n) :=
  let img : Finset (Fin n) → Finset (Fin n) := fun S => S.biUnion fun q => B.step q a
  let t1 := macroStep img t
  let avail := (List.finRange (2 * n)).filter fun v => decide (v ∉ t.names)
  let t2 := (spawnTree B.acc t1 avail).1
  let t3 := horizMerge t2
  if t3.label.Nonempty then some (vertMerge (pruneEmpty t3)) else none

private theorem safraStepRaw_prep {A : Type*} {n : ℕ} (B : NBA A n) (a : A) {t : RawTree n}
    (ht : isSafraTreeB t = true) :
    let img : Finset (Fin n) → Finset (Fin n) := fun S => S.biUnion fun q => B.step q a
    let t1 := macroStep img t
    let avail := (List.finRange (2 * n)).filter fun v => decide (v ∉ t.names)
    let t2 := (spawnTree B.acc t1 avail).1
    let t3 := horizMerge t2
    t1.names.Nodup ∧ avail.Nodup ∧ (∀ x ∈ t1.names, x ∉ avail) ∧ t1.size ≤ avail.length ∧
      t2.names.Nodup ∧ t3.names.Nodup ∧ SubLabels t3 ∧ DisjSibs t3 := by
  intro img t1 avail t2 t3
  have hnd : t.names.Nodup := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp ht).1
  have hloc : t.localValid = true := ((Bool.and_eq_true _ _).mp ht).2
  have hmono : ∀ ⦃X Y : Finset (Fin n)⦄, X ⊆ Y → img X ⊆ img Y := fun _ _ hXY =>
    Finset.biUnion_subset_biUnion_of_subset_left _ hXY
  have ht1_names : t1.names = t.names := macroStep_names img t
  have ht1_nd : t1.names.Nodup := ht1_names ▸ hnd
  have ht1_sub : SubLabels t1 := subLabels_macroStep hmono (subLabels_of_localValid hloc)
  have hav_nd : avail.Nodup := (List.nodup_finRange (2 * n)).filter _
  have hav_disj : ∀ x ∈ t1.names, x ∉ avail := by
    intro x hx hav; rw [ht1_names] at hx; simp [avail, hx] at hav
  have ht1_size : t1.size ≤ avail.length := by
    have hsz : t1.size = t.size := by rw [← t1.length_names, ← t.length_names, ht1_names]
    have hts : t.size ≤ n := t.size_le_n hloc
    have hcard_av : avail.length =
        (Finset.univ.filter fun v : Fin (2 * n) => v ∉ t.names).card := by
      rw [← List.toFinset_card_of_nodup hav_nd]; congr 1; ext v; simp [avail]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n)))) (p := fun v => v ∈ t.names)
    rw [Finset.card_univ, Fintype.card_fin] at hcompl
    have hmem_card : (Finset.univ.filter fun v : Fin (2 * n) => v ∈ t.names).card = t.size := by
      rw [← t.length_names, ← List.toFinset_card_of_nodup hnd]; congr 1; ext v; simp
    omega
  have ht2_nd : t2.names.Nodup :=
    (spawnTree_names_spec B.acc t1 avail ht1_size).choose_spec.2.2.2.2 ht1_nd hav_nd hav_disj
  have ht2_sub : SubLabels t2 := subLabels_spawnTree B.acc ht1_sub avail
  have ht3_nd : t3.names.Nodup := by rwa [horizMerge_names]
  rcases subLabels_and_disjSibs_horizMerge ht2_sub with ⟨ht3_sub, ht3_disj⟩
  exact ⟨ht1_nd, hav_nd, hav_disj, ht1_size, ht2_nd, ht3_nd, ht3_sub, ht3_disj⟩

private theorem safraStepRaw_valid {A : Type*} {n : ℕ} (B : NBA A n) (a : A) {t : RawTree n}
    (ht : isSafraTreeB t = true) :
    match safraStepRaw B a t with
    | none => True
    | some t' => isSafraTreeB t' = true := by
  rcases safraStepRaw_prep B a ht with ⟨_, _, _, _, _, ht3_nd, ht3_sub, ht3_disj⟩
  dsimp only [safraStepRaw]
  split_ifs with hne
  · rcases pruneEmpty_props ht3_sub ht3_disj hne with ⟨hp_sub, hp_disj, hp_ne, _⟩
    have hp_nd : (pruneEmpty _).names.Nodup := ht3_nd.sublist (pruneEmpty_names_sublist _)
    have hv_nd : (vertMerge (pruneEmpty _)).names.Nodup :=
      hp_nd.sublist (vertMerge_names_sublist _)
    have hv_loc : (vertMerge (pruneEmpty _)).localValid = true :=
      vertMerge_localValid hp_sub hp_disj hp_ne hp_nd
    exact (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hv_nd, hv_loc⟩
  · trivial

/-- Computable Safra transition on `SafraState n`. -/
def safraStep {A : Type*} {n : ℕ} (B : NBA A n) (s : SafraState n) (a : A) : SafraState n :=
  match s with
  | ⟨none, _⟩ => ⟨none, trivial⟩
  | ⟨some t, ht⟩ => ⟨safraStepRaw B a t, safraStepRaw_valid B a ht⟩

/-- Computable initial Safra state for `B : NBA A n`. -/
def safraInit {A : Type*} {n : ℕ} (B : NBA A n) : SafraState n :=
  if hne : B.init.Nonempty then
    have hpos : 0 < 2 * n := by rcases hne with ⟨q, _⟩; have := q.isLt; omega
    let t0 : RawTree n := .mk ⟨0, hpos⟩ B.init false []
    have hval : isSafraTreeB t0 = true := by
      rw [isSafraTreeB_eq_true_iff]
      simp only [t0, RawTree.localValid_eq_true_iff]
      refine ⟨by rw [RawTree.names_mk]; simp, hne, by simp, ?_, fun _ h => (by cases h)⟩
      rw [childrenUnion_nil, Finset.ssubset_iff_subset_ne]
      exact ⟨Finset.empty_subset _, fun hemp => by
        rcases hne with ⟨q, hq⟩; rw [← hemp] at hq; exact Finset.notMem_empty q hq⟩
    ⟨some t0, hval⟩
  else
    ⟨none, trivial⟩

/-- Does node name `v` appear in Safra state `s`? -/
@[expose] def hasName {n : ℕ} (s : SafraState n) (v : Fin (2 * n)) : Bool :=
  match s.tree with | none => false | some t => (t.findNode v).isSome

/-- Characterization of `hasName s v = true`. -/
theorem hasName_eq_true_iff {n : ℕ} {s : SafraState n} {v : Fin (2 * n)} :
    hasName s v = true ↔ ∃ T u, s.tree = some T ∧ T.findNode v = some u := by
  dsimp only [hasName]; cases s.tree <;> simp [Option.isSome_iff_exists]

/-- Does node name `v` appear and have `green = true` in Safra state `s`? -/
@[expose] def isGreenNode {n : ℕ} (s : SafraState n) (v : Fin (2 * n)) : Bool :=
  match s.tree with
  | none => false
  | some t => match t.findNode v with | none => false | some u => u.green

/-- Characterization of `isGreenNode` when `s.tree = some T` and `T.findNode v = some u`. -/
theorem isGreenNode_eq_of_findNode {n : ℕ} {s : SafraState n} {v : Fin (2 * n)} {T u : RawTree n}
    (hT : s.tree = some T) (hu : T.findNode v = some u) : isGreenNode s v = u.green := by
  simp [isGreenNode, hT, hu]

/-- Characterization of `isGreenNode s v = true`. -/
theorem isGreenNode_eq_true_iff {n : ℕ} {s : SafraState n} {v : Fin (2 * n)} :
    isGreenNode s v = true ↔ ∃ T u, s.tree = some T ∧ T.findNode v = some u ∧ u.green = true := by
  dsimp only [isGreenNode]; cases s.tree with
  | none => simp
  | some T => cases h : T.findNode v <;> simp [h]

/-- **Safra determinization** (`NBA → DMA`): computable deterministic Muller word automaton
equivalent to `B : NBA A n` on state space `SafraState n`. -/
def nbaToDMA {A : Type*} {n : ℕ} (B : NBA A n) : DMA A (SafraState n) where
  init := safraInit B
  step := safraStep B
  acceptsSet S :=
    decide (∃ v : Fin (2 * n), (∃ s ∈ S, isGreenNode s v = true) ∧
      ∀ s ∈ S, hasName s v = true)

/-! ### Interface lemmas for `nbaToDMA`, `safraInit`, `safraStep`, and root/node tracking -/

/-- Acceptance characterization of `(nbaToDMA B).acceptsSet`. -/
theorem nbaToDMA_acceptsSet_eq_true_iff {A : Type*} {n : ℕ} (B : NBA A n)
    (S : Finset (SafraState n)) :
    (nbaToDMA B).acceptsSet S = true ↔
      ∃ v : Fin (2 * n), (∃ s ∈ S, isGreenNode s v = true) ∧ ∀ s ∈ S, hasName s v = true := by
  simp [nbaToDMA]

/-- Initial tree characterization when `B.init` is nonempty. -/
theorem safraInit_tree_of_nonempty {A : Type*} {n : ℕ} (B : NBA A n)
    (hne : B.init.Nonempty) (hpos : 0 < 2 * n) :
    ((nbaToDMA B).init).tree = some (.mk ⟨0, hpos⟩ B.init false []) := by
  dsimp only [nbaToDMA, safraInit]; simp only [hne, ↓reduceDIte]

/-- Initial tree characterization when `B.init` is empty. -/
theorem safraInit_tree_of_empty {A : Type*} {n : ℕ} (B : NBA A n)
    (hemp : ¬ B.init.Nonempty) :
    ((nbaToDMA B).init).tree = none := by
  dsimp only [nbaToDMA, safraInit]; simp only [hemp, ↓reduceDIte]

/-- One-step tree evolution of `(nbaToDMA B).run`. -/
theorem nbaToDMA_run_succ_tree {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A) (k : ℕ) :
    ((nbaToDMA B).run w (k + 1)).tree =
      match ((nbaToDMA B).run w k).tree with
      | none => none
      | some t => safraStepRaw B (w k) t := by
  rw [DMA.run_succ]
  cases (nbaToDMA B).run w k with
  | mk opt hopt => cases opt <;> rfl

/-- Root evolution under `safraStepRaw`: the root survives iff the image of its label is nonempty,
in which case its root name is preserved and its label becomes `t.label.biUnion (B.step · a)`. -/
theorem safraStepRaw_root_spec {A : Type*} {n : ℕ} (B : NBA A n) (a : A) (t : RawTree n) :
    let img := t.label.biUnion fun q => B.step q a
    (img.Nonempty → ∃ t', safraStepRaw B a t = some t' ∧ t'.name = t.name ∧ t'.label = img) ∧
    (∀ t', safraStepRaw B a t = some t' → t'.name = t.name ∧ t'.label = img) := by
  intro img
  let imgF : Finset (Fin n) → Finset (Fin n) := fun S => S.biUnion fun q => B.step q a
  let t1 := macroStep imgF t
  let avail := (List.finRange (2 * n)).filter fun v => decide (v ∉ t.names)
  let t2 := (spawnTree B.acc t1 avail).1
  let t3 := horizMerge t2
  have ht3_lbl : t3.label = img := by
    dsimp only [t3, t2, t1]
    rw [horizMerge_label, spawnTree_label]
    cases t; rw [macroStep_mk]; rfl
  have ht3_nm : t3.name = t.name := by
    dsimp only [t3, t2, t1]
    rw [horizMerge_name, spawnTree_name]
    cases t; rw [macroStep_mk]; rfl
  constructor
  · intro hne
    have hne3 : t3.label.Nonempty := ht3_lbl.symm ▸ hne
    refine ⟨vertMerge (pruneEmpty t3), ?_, ?_, ?_⟩
    · dsimp only [safraStepRaw]
      split_ifs with h
      · rfl
      · exact absurd hne3 h
    · rw [vertMerge_name, pruneEmpty_name, ht3_nm]
    · rw [vertMerge_label, pruneEmpty_label, ht3_lbl]
  · intro t' ht'
    dsimp only [safraStepRaw] at ht'
    split_ifs at ht' with hne3
    cases ht'
    exact ⟨by rw [vertMerge_name, pruneEmpty_name, ht3_nm],
      by rw [vertMerge_label, pruneEmpty_label, ht3_lbl]⟩

/-- Every subtree of a locally valid Safra tree has label contained in the root's label. -/
theorem findNode_label_subset_of_localValid {n : ℕ} (v : Fin (2 * n)) {t u : RawTree n}
    (hloc : t.localValid = true) (h : t.findNode v = some u) : u.label ⊆ t.label :=
  findNode_label_subset_of_subLabels v (subLabels_of_localValid hloc) h

/-! ### Master one-step node tracking lemma -/

private theorem findNode_spawnTree_existing {n : ℕ} (acc : Fin n → Bool) (v : Fin (2 * n))
    {t u : RawTree n} (hnd : t.names.Nodup) (avail : List (Fin (2 * n)))
    (hlen : t.size ≤ avail.length) (hav_nd : avail.Nodup) (hav_disj : ∀ x ∈ t.names, x ∉ avail)
    (h : t.findNode v = some u) :
    ∃ u' av', (spawnTree acc t avail).1.findNode v = some u' ∧
      u'.name = u.name ∧ u'.label = u.label ∧
      u' = (spawnTree acc u av').1 ∧ u.size ≤ av'.length := by
  induction t using RawTree.ind generalizing avail with
  | h nm lbl g cs ih =>
    have hnd_orig := hnd
    rw [RawTree.findNode_mk] at h
    by_cases heq : nm = v
    · subst heq; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      refine ⟨(spawnTree acc (.mk nm lbl g cs) avail).1, avail, ?_,
        spawnTree_name .., spawnTree_label .., rfl, hlen⟩
      have hnm := spawnTree_name acc (.mk nm lbl g cs) avail
      cases hsp : (spawnTree acc (.mk nm lbl g cs) avail).1 with
      | mk nm' lbl' g' cs' =>
        rw [hsp] at hnm; rw [RawTree.name_mk] at hnm; rw [RawTree.findNode_mk]; simp [hnm]
    · simp only [heq, ↓reduceIte] at h
      rcases List.exists_of_findSome?_eq_some h with ⟨c, hc, hcu⟩
      have hsp_nd : (spawnTree acc (.mk nm lbl g cs) avail).1.names.Nodup :=
        (spawnTree_names_spec acc (.mk nm lbl g cs) avail hlen).choose_spec.2.2.2.2
          hnd_orig hav_nd hav_disj
      have hlist : ∀ (l : List (RawTree n)) (av : List (Fin (2 * n))),
          (l.map RawTree.size).sum ≤ av.length →
          (l.flatMap RawTree.names).Nodup → av.Nodup →
          (∀ x ∈ l.flatMap RawTree.names, x ∉ av) →
          (∀ d ∈ l, d.names.Nodup → ∀ av', d.size ≤ av'.length → av'.Nodup →
            (∀ x ∈ d.names, x ∉ av') → d.findNode v = some u →
            ∃ u' av'', (spawnTree acc d av').1.findNode v = some u' ∧
              u'.name = u.name ∧ u'.label = u.label ∧
              u' = (spawnTree acc u av'').1 ∧ u.size ≤ av''.length) →
          c ∈ l →
          ∃ d' ∈ (spawnTree.spawnList acc l av).1, ∃ u' av'',
            d'.findNode v = some u' ∧ u'.name = u.name ∧ u'.label = u.label ∧
            u' = (spawnTree acc u av'').1 ∧ u.size ≤ av''.length := by
        intro l
        induction l with
        | nil => intro _ _ _ _ _ _ hmem; cases hmem
        | cons a as ihl =>
          intro av hav hlnd havnd hldisj hih hmem
          simp only [List.map_cons, List.sum_cons] at hav
          rw [List.flatMap_cons, List.nodup_append] at hlnd
          rcases List.mem_cons.mp hmem with rfl | hcas
          · rcases hih c (by simp) hlnd.1 av (by omega) havnd
                (fun x hx => hldisj x (by simp [hx])) hcu with ⟨u', av'', hf, h1, h2, h3, h4⟩
            exact ⟨(spawnTree acc c av).1, by simp [spawnTree.spawnList],
              u', av'', hf, h1, h2, h3, h4⟩
          · rcases spawnTree_names_spec acc a av (by omega) with ⟨u1, hu1_eq, hu1_len, _, _, _⟩
            have hrem_len : (as.map RawTree.size).sum ≤ (spawnTree acc a av).2.length := by
              have := congrArg List.length hu1_eq; rw [List.length_append] at this; omega
            have hrem_nd : (spawnTree acc a av).2.Nodup :=
              (List.nodup_append.mp (hu1_eq ▸ havnd)).2.1
            have hrem_disj : ∀ x ∈ as.flatMap RawTree.names, x ∉ (spawnTree acc a av).2 :=
              fun x hx hm => hldisj x (by simp [hx]) (by rw [hu1_eq]; simp [hm])
            rcases ihl _ hrem_len hlnd.2.1 hrem_nd hrem_disj
                (fun d hd => hih d (by simp [hd])) hcas with ⟨d', hd', u', av'', hf, h1, h2, h3, h4⟩
            exact ⟨d', by simp [spawnTree.spawnList, hd'], u', av'', hf, h1, h2, h3, h4⟩
      rw [RawTree.names_mk, List.nodup_cons] at hnd; rw [RawTree.size_mk] at hlen
      rcases hlist cs avail (by omega) hnd.2 hav_nd
          (fun x hx => hav_disj x (by rw [RawTree.names_mk]; exact List.mem_cons_of_mem _ hx))
          ih hc with ⟨d', hd', u', av'', hdu', h1, h2, h3, h4⟩
      have hd'_in : d' ∈ (spawnTree acc (.mk nm lbl g cs) avail).1.children := by
        rw [spawnTree_mk]; dsimp only
        split_ifs
        · cases (spawnTree.spawnList acc cs avail).2 <;> simp [RawTree.children_mk, hd']
        · exact hd'
      have hroot : (spawnTree acc (.mk nm lbl g cs) avail).1.findNode v = some u' := by
        cases hsp : (spawnTree acc (.mk nm lbl g cs) avail).1 with
        | mk nm' lbl' g' cs' =>
          rw [hsp] at hsp_nd hd'_in
          exact RawTree.findNode_eq_some_of_mem_children hsp_nd hd'_in hdu'
      exact ⟨u', av'', hroot, h1, h2, h3, h4⟩

private theorem notMem_pruneEmpty_names_of_empty_label {n : ℕ} (v : Fin (2 * n))
    {x y : RawTree n} (hxnd : x.names.Nodup) (hxne : x.label.Nonempty)
    (hxy : x.findNode v = some y) (hyemp : y.label = ∅) :
    v ∉ (pruneEmpty x).names := by
  induction x using RawTree.ind with
  | h nx lx gx csx ihx =>
    rw [RawTree.findNode_mk] at hxy
    by_cases hnx : nx = v
    · subst hnx; simp only [↓reduceIte, Option.some.injEq] at hxy; subst hxy
      exact absurd (hyemp ▸ hxne) Finset.not_nonempty_empty
    · simp only [hnx, ↓reduceIte] at hxy
      rcases List.exists_of_findSome?_eq_some hxy with ⟨d, hd, hdy⟩
      intro hmem
      rw [pruneEmpty_mk, RawTree.names_mk] at hmem
      rw [RawTree.names_mk, List.nodup_cons] at hxnd
      rcases List.mem_cons.mp hmem with hEq | hmem_cs
      · exact hnx hEq.symm
      · rcases List.mem_flatMap.mp hmem_cs with ⟨d', hd', hv_in⟩
        rcases List.mem_filterMap.mp hd' with ⟨e, he, hres⟩
        by_cases hene : e.label.Nonempty
        · simp only [hene, ↓reduceIte, Option.some.injEq] at hres; subst hres
          have hv_e : v ∈ e.names := (pruneEmpty_names_sublist e).subset hv_in
          have hv_d : v ∈ d.names := (d.findNode_isSome_iff_mem_names v).mp (by simp [hdy])
          have heq_ed : e = d := by
            by_contra hne_ed
            have hpair := (List.nodup_flatMap.mp hxnd.2).2
            clear ihx hxy hdy hmem hmem_cs hv_in hene hnx hxnd hxne hd'
            induction csx with
            | nil => cases he
            | cons z zs ihzs =>
              rw [List.pairwise_cons] at hpair
              rcases List.mem_cons.mp he with rfl | he' <;>
                rcases List.mem_cons.mp hd with rfl | hd'
              · exact hne_ed rfl
              · exact hpair.1 d hd' hv_e hv_d
              · exact hpair.1 e he' hv_d hv_e
              · exact ihzs hd' he' hpair.2
          subst heq_ed
          have hnd_e : e.names.Nodup := (List.nodup_flatMap.mp hxnd.2).1 e he
          exact ihx e he hnd_e hene hdy hv_in
        · simp [hene] at hres

private theorem horizClean_idx {n : ℕ} (q : Fin n) :
    ∀ (seen : Finset (Fin n)) (l : List (RawTree n)) (k : ℕ) (hk : k < l.length),
      q ∉ seen → q ∈ (l[k]'hk).label →
      ∃ (p : ℕ) (hp : p < (horizClean seen l).length),
        p ≤ k ∧ q ∈ ((horizClean seen l)[p]'hp).label ∧
        (p = k → ((horizClean seen l)[p]'hp).name = (l[k]'hk).name) := by
  intro seen l
  induction l generalizing seen with
  | nil => intro _ hk; cases hk
  | cons a as ihl =>
    intro k hk hqseen hqk
    cases k with
    | zero =>
      refine ⟨0, by simp [horizClean], le_rfl, ?_, fun _ => by simp [horizClean, removeStates_name]⟩
      simp only [horizClean, List.getElem_cons_zero, removeStates_label, Finset.mem_sdiff]
      exact ⟨hqk, hqseen⟩
    | succ k' =>
      by_cases hqa : q ∈ a.label
      · refine ⟨0, by simp [horizClean], Nat.zero_le _, ?_, fun h0 => by omega⟩
        simp only [horizClean, List.getElem_cons_zero, removeStates_label, Finset.mem_sdiff]
        exact ⟨hqa, hqseen⟩
      · have hqseen' : q ∉ seen ∪ a.label := by simp [hqseen, hqa]
        rcases ihl (seen ∪ a.label) k' (by simp at hk; omega) hqseen' hqk with
          ⟨p', hp', hp_le, hqp', hp_nm⟩
        exact ⟨p' + 1, by simp [horizClean, hp'], by omega, hqp', fun heq_p => hp_nm (by omega)⟩

private theorem filterMap_pruneEmpty_idx {n : ℕ} (q : Fin n) :
    ∀ (l : List (RawTree n)) (k : ℕ) (hk : k < l.length), q ∈ (l[k]'hk).label →
      ∃ (j : ℕ) (hj : j < (l.filterMap fun (c : RawTree n) =>
          if c.label.Nonempty then some (pruneEmpty c) else none).length),
        j ≤ k ∧
        q ∈ ((l.filterMap fun (c : RawTree n) =>
          if c.label.Nonempty then some (pruneEmpty c) else none)[j]'hj).label ∧
        (j = k → ((l.filterMap fun (c : RawTree n) =>
          if c.label.Nonempty then some (pruneEmpty c) else none)[j]'hj).name =
          (l[k]'hk).name) := by
  intro l
  induction l with
  | nil => intro _ hk; cases hk
  | cons a as ihf =>
    intro k hk hqk
    simp only [List.filterMap_cons]
    cases k with
    | zero =>
      have hne_a : a.label.Nonempty := ⟨q, hqk⟩
      simp only [hne_a, ↓reduceIte]
      exact ⟨0, by simp, le_rfl, by simpa [pruneEmpty_label] using hqk,
        fun _ => by simp [pruneEmpty_name]⟩
    | succ k' =>
      rcases ihf k' (by simp at hk; omega) hqk with ⟨j', hj', hj_le, hqj', hj_nm⟩
      split_ifs with hne_a
      · exact ⟨j' + 1, by simp [hj'], by omega, hqj', fun heq_j => hj_nm (by omega)⟩
      · exact ⟨j', hj', by omega, hqj', fun heq_j => by omega⟩

/-- Master one-step tracking theorem for `safraStepRaw`: whenever a node name `v` exists in BOTH
`t` (valid Safra tree) and `t' = safraStepRaw B a t`, it is the surviving descendant of the
unique node `u` named `v` in `t`, with exact label, children-union, and sibling-index relations. -/
theorem safraStepRaw_track_node {A : Type*} {n : ℕ} (B : NBA A n) (a : A)
    {t t' : RawTree n} (ht : isSafraTreeB t = true) (hstep : safraStepRaw B a t = some t')
    {v : Fin (2 * n)} {u u' : RawTree n}
    (hu : t.findNode v = some u) (hu' : t'.findNode v = some u') :
    let img : Finset (Fin n) → Finset (Fin n) := fun S => S.biUnion fun q => B.step q a
    ∃ S_anc : Finset (Fin n),
      u'.label = img u.label \ S_anc ∧
      (u'.green = true → u'.children = [] ∧
        u'.label = (img (childrenUnion u.children) ∪
          (img u.label).filter (fun q => B.acc q = true)) \ S_anc) ∧
      (u'.green = false →
        childrenUnion u'.children =
          (img (childrenUnion u.children) ∪
            (img u.label).filter (fun q => B.acc q = true)) \ S_anc ∧
        (∀ (q : Fin n), q ∈ u'.label → B.acc q = true → ∃ c' ∈ u'.children, q ∈ c'.label) ∧
        (∀ (i : ℕ) (hi : i < u.children.length) (q : Fin n),
          q ∈ u'.label → q ∈ img (u.children[i]).label →
          ∃ (j : ℕ) (hj : j < u'.children.length), j ≤ i ∧ q ∈ (u'.children[j]).label ∧
            (j = i → (u'.children[j]).name = (u.children[i]).name))) := by
  intro img
  let t1 := macroStep img t
  let avail := (List.finRange (2 * n)).filter fun w => decide (w ∉ t.names)
  let t2 := (spawnTree B.acc t1 avail).1
  let t3 := horizMerge t2
  rcases safraStepRaw_prep B a ht with
    ⟨ht1_nd, hav_nd, hav_disj, ht1_size, _, ht3_nd, ht3_sub, ht3_disj⟩
  dsimp only [safraStepRaw] at hstep
  split_ifs at hstep with ht3_ne
  · cases hstep
    have hu1 : t1.findNode v = some (macroStep img u) := by rw [findNode_macroStep, hu]; rfl
    rcases findNode_spawnTree_existing B.acc v ht1_nd avail ht1_size hav_nd hav_disj hu1 with
      ⟨u2, av2, hu2, _, _, hu2_eq, hav2_len⟩
    rcases findNode_horizMerge v t2 u2 hu2 with ⟨S_anc, hu3⟩
    have hp_nd : (pruneEmpty t3).names.Nodup := ht3_nd.sublist (pruneEmpty_names_sublist t3)
    rcases findNode_vertMerge v hp_nd hu' with ⟨u4, hu4, hu'_eq⟩
    have hu3_ne : (removeStates S_anc (horizMerge u2)).label.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hmem : v ∈ (pruneEmpty t3).names :=
        ((pruneEmpty t3).findNode_isSome_iff_mem_names v).mp (by simp [hu4])
      exact notMem_pruneEmpty_names_of_empty_label v ht3_nd ht3_ne hu3 hemp hmem
    have hu4_eq : u4 = pruneEmpty (removeStates S_anc (horizMerge u2)) := by
      have hfp := findNode_pruneEmpty v ht3_sub ht3_nd hu3 hu3_ne
      rw [hu4] at hfp; exact Option.some.inj hfp
    subst hu4_eq; subst hu'_eq
    cases hu_mk : u with
    | mk nm_u lbl_u g_u cs_u =>
      rw [hu_mk] at hu2_eq hav2_len
      have hu2_lbl : u2.label = img lbl_u := by rw [hu2_eq, spawnTree_label, macroStep_mk]; rfl
      let cs_sp := (spawnTree.spawnList B.acc (cs_u.map (macroStep img)) av2).1
      have hcs_sp_len : cs_sp.length = cs_u.length := by
        have hlen_sp : ∀ (l : List (RawTree n)) (av : List (Fin (2 * n))),
            (spawnTree.spawnList B.acc l av).1.length = l.length := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons _ _ ih => intro _; simp [spawnTree.spawnList, ih]
        simpa [cs_sp] using hlen_sp (cs_u.map (macroStep img)) av2
      have hcs_sp_get : ∀ (i : ℕ) (hi : i < cs_u.length),
          (cs_sp[i]'(hcs_sp_len ▸ hi)).label = img (cs_u[i]).label ∧
          (cs_sp[i]'(hcs_sp_len ▸ hi)).name = (cs_u[i]).name := by
        have hget : ∀ (l : List (RawTree n)) (av : List (Fin (2 * n))) (i : ℕ)
            (hi : i < l.length) (hi' : i < (spawnTree.spawnList B.acc l av).1.length),
            ((spawnTree.spawnList B.acc l av).1[i]'hi').label = (l[i]'hi).label ∧
            ((spawnTree.spawnList B.acc l av).1[i]'hi').name = (l[i]'hi).name := by
          intro l; induction l with
          | nil => intro _ _ hi; cases hi
          | cons c cs ih =>
            intro av i hi hi'
            cases i with
            | zero => exact ⟨spawnTree_label .., spawnTree_name ..⟩
            | succ i =>
              exact ih _ i (by simp at hi; omega) (by simp [spawnTree.spawnList] at hi'; omega)
        intro i hi
        have h1 := hget (cs_u.map (macroStep img)) av2 i (by simpa using hi) (hcs_sp_len ▸ hi)
        simp only [List.getElem_map] at h1
        cases hc_mk : cs_u[i] with
        | mk nc lc gc csc => rw [hc_mk, macroStep_mk] at h1; exact h1
      have hcs_sp_union : childrenUnion cs_sp = img (childrenUnion cs_u) := by
        ext q; rw [mem_childrenUnion]
        constructor
        · rintro ⟨c, hc, hqc⟩
          rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
          have hi' : i < cs_u.length := hcs_sp_len ▸ hi
          rw [(hcs_sp_get i hi').1] at hqc
          rcases Finset.mem_biUnion.mp hqc with ⟨p, hp, hqp⟩
          exact Finset.mem_biUnion.mpr
            ⟨p, (mem_childrenUnion cs_u p).mpr ⟨cs_u[i], List.getElem_mem hi', hp⟩, hqp⟩
        · intro hq
          rcases Finset.mem_biUnion.mp hq with ⟨p, hp, hqp⟩
          rcases (mem_childrenUnion cs_u p).mp hp with ⟨c, hc, hpc⟩
          rcases List.getElem_of_mem hc with ⟨i, hi, rfl⟩
          refine ⟨cs_sp[i]'(hcs_sp_len ▸ hi), List.getElem_mem _, ?_⟩
          rw [(hcs_sp_get i hi).1]; exact Finset.mem_biUnion.mpr ⟨p, hpc, hqp⟩
      have hu2_children_union :
          childrenUnion u2.children =
            img (childrenUnion cs_u) ∪ (img lbl_u).filter (fun q => B.acc q = true) := by
        rw [hu2_eq, macroStep_mk, spawnTree_mk]; dsimp only
        split_ifs with hacc
        · have hrem_pos :
              1 ≤ (spawnTree.spawnList B.acc (cs_u.map (macroStep img)) av2).2.length := by
            have hcs_len_le : ((cs_u.map (macroStep img)).map RawTree.size).sum < av2.length := by
              rw [macroStep_mk, RawTree.size_mk] at hav2_len; omega
            have hsp_rem : ∀ (l : List (RawTree n)) (av : List (Fin (2 * n))),
                (l.map RawTree.size).sum ≤ av.length →
                av.length - (l.map RawTree.size).sum ≤
                  (spawnTree.spawnList B.acc l av).2.length := by
              intro l; induction l with
              | nil => intro av _; simp [spawnTree.spawnList]
              | cons c cs ih =>
                intro av hav; simp only [List.map_cons, List.sum_cons] at hav
                rcases spawnTree_names_spec B.acc c av (by omega) with
                  ⟨u1, hu1_eq, hu1_len, _, _, _⟩
                have h1 := congrArg List.length hu1_eq; rw [List.length_append] at h1
                have h2 := ih (spawnTree B.acc c av).2 (by omega)
                simp only [spawnTree.spawnList, List.map_cons, List.sum_cons]; omega
            have := hsp_rem (cs_u.map (macroStep img)) av2 (by omega); omega
          cases hrem : (spawnTree.spawnList B.acc (cs_u.map (macroStep img)) av2).2 with
          | nil => simp [hrem] at hrem_pos
          | cons fresh rest =>
            ext q
            simp only [RawTree.children_mk, mem_childrenUnion, List.mem_append, List.mem_singleton,
              Finset.mem_union]
            constructor
            · rintro ⟨c, hc | rfl, hq⟩
              · exact Or.inl (by rw [← hcs_sp_union, mem_childrenUnion]; exact ⟨c, hc, hq⟩)
              · exact Or.inr hq
            · rintro (h1 | h2)
              · rw [← hcs_sp_union, mem_childrenUnion] at h1
                rcases h1 with ⟨c, hc, hq⟩; exact ⟨c, Or.inl hc, hq⟩
              · exact ⟨_, Or.inr rfl, h2⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hacc, Finset.union_empty]; exact hcs_sp_union
      let u3 := removeStates S_anc (horizMerge u2)
      let u4 := pruneEmpty u3
      have hu3_lbl : u3.label = img lbl_u \ S_anc := by
        dsimp only [u3]; rw [removeStates_label, horizMerge_label, hu2_lbl]
      have hu4_lbl : u4.label = img lbl_u \ S_anc := by rw [pruneEmpty_label, hu3_lbl]
      have hu'_lbl : (vertMerge u4).label = img lbl_u \ S_anc := by rw [vertMerge_label, hu4_lbl]
      have hu3_cu : childrenUnion u3.children =
          (img (childrenUnion cs_u) ∪ (img lbl_u).filter (fun q => B.acc q = true)) \ S_anc := by
        cases hu2_mk : u2 with
        | mk n2 l2 g2 cs2 =>
          have hcu2 : childrenUnion cs2 =
              img (childrenUnion cs_u) ∪ (img lbl_u).filter (fun q => B.acc q = true) := by
            simpa [hu2_mk, RawTree.children_mk] using hu2_children_union
          dsimp only [u3]
          rw [hu2_mk, horizMerge_mk, removeStates_mk, RawTree.children_mk]
          ext q; simp only [mem_childrenUnion, List.mem_map, Finset.mem_sdiff]
          constructor
          · rintro ⟨_, ⟨c, hc, rfl⟩, hq⟩
            rw [removeStates_label, Finset.mem_sdiff] at hq
            have hq_hc : q ∈ childrenUnion (horizClean ∅ (cs2.map horizMerge)) :=
              (mem_childrenUnion _ q).mpr ⟨c, hc, hq.1⟩
            rw [horizClean_union, Finset.sdiff_empty, childrenUnion_map_label horizMerge_label,
              hcu2] at hq_hc
            exact ⟨hq_hc, hq.2⟩
          · rintro ⟨hq1, hq2⟩
            rw [← hcu2, ← childrenUnion_map_label horizMerge_label,
              ← Finset.sdiff_empty (s := childrenUnion _), ← horizClean_union,
              mem_childrenUnion] at hq1
            rcases hq1 with ⟨c, hc, hqc⟩
            exact ⟨removeStates S_anc c, ⟨c, hc, rfl⟩,
              by rw [removeStates_label]; exact Finset.mem_sdiff.mpr ⟨hqc, hq2⟩⟩
      have hu4_cu : childrenUnion u4.children =
          (img (childrenUnion cs_u) ∪ (img lbl_u).filter (fun q => B.acc q = true)) \ S_anc := by
        have hu3_sub : SubLabels u3 :=
          findNode_hereditary (fun _ _ _ _ h => (subLabels_mk .. |>.mp h).2) v ht3_sub hu3
        have hu3_disj : DisjSibs u3 :=
          findNode_hereditary (fun _ _ _ _ h => (disjSibs_mk .. |>.mp h).2) v ht3_disj hu3
        rw [(pruneEmpty_props hu3_sub hu3_disj hu3_ne).2.2.2, hu3_cu]
      refine ⟨S_anc, hu'_lbl, ?_, ?_⟩
      · intro hgreen
        cases hu4_mk : pruneEmpty (removeStates S_anc (horizMerge u2)) with
        | mk n4 l4 g4 cs4 =>
          rw [hu4_mk, vertMerge_mk] at hgreen
          rw [vertMerge_mk]
          split_ifs at hgreen ⊢ with heq
          · refine ⟨rfl, ?_⟩
            rw [RawTree.label_mk, ← heq, childrenUnion_map_label vertMerge_label]
            simpa [u4, u3, hu4_mk, RawTree.children_mk] using hu4_cu
          · rw [RawTree.green_mk] at hgreen; cases hgreen
      · intro hnotgreen
        cases hu4_mk : pruneEmpty (removeStates S_anc (horizMerge u2)) with
        | mk n4 l4 g4 cs4 =>
          by_cases heq : childrenUnion (cs4.map vertMerge) = l4
          · rw [hu4_mk, vertMerge_mk] at hnotgreen
            simp only [heq, ↓reduceIte, RawTree.green_mk] at hnotgreen; cases hnotgreen
          · have hv_eq : vertMerge (RawTree.mk n4 l4 g4 cs4) =
                RawTree.mk n4 l4 false (cs4.map vertMerge) := by
              rw [vertMerge_mk]; simp only [heq, ↓reduceIte]
            rw [hv_eq]; simp only [RawTree.children_mk, RawTree.label_mk]
            have hcu_eq : childrenUnion (cs4.map vertMerge) =
                (img (childrenUnion cs_u) ∪
                  (img lbl_u).filter (fun q => B.acc q = true)) \ S_anc := by
              rw [childrenUnion_map_label vertMerge_label]
              simpa [u4, u3, hu4_mk, RawTree.children_mk] using hu4_cu
            have hl4_eq : l4 = img lbl_u \ S_anc := by
              simpa [u4, u3, hu4_mk, RawTree.label_mk] using hu4_lbl
            refine ⟨hcu_eq, ?_, ?_⟩
            · intro q hqu haccq
              have hq_in : q ∈ childrenUnion (cs4.map vertMerge) := by
                rw [hcu_eq]
                have hqu' : q ∈ img lbl_u \ S_anc := hl4_eq ▸ hqu
                rw [Finset.mem_sdiff] at hqu' ⊢
                exact ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hqu'.1, haccq⟩)),
                  hqu'.2⟩
              exact (mem_childrenUnion _ q).mp hq_in
            · intro i hi q hqu hqimg
              have hqu' : q ∈ img lbl_u \ S_anc := hl4_eq ▸ hqu
              have hq_not_S : q ∉ S_anc := (Finset.mem_sdiff.mp hqu').2
              have hcu2_cases : u2.children = cs_sp ∨
                  ∃ fresh, u2.children = cs_sp ++
                    [RawTree.mk fresh ((img lbl_u).filter (fun q => B.acc q = true))
                      false []] := by
                rw [hu2_eq, macroStep_mk, spawnTree_mk]; dsimp only
                split_ifs
                · cases (spawnTree.spawnList B.acc (cs_u.map (macroStep img)) av2).2 with
                  | nil => exact Or.inl rfl
                  | cons fresh rest => exact Or.inr ⟨fresh, rfl⟩
                · exact Or.inl rfl
              have hi_u2 : ∃ (h1 : i < u2.children.length),
                  (u2.children[i]'h1).label = img (cs_u[i]).label ∧
                  (u2.children[i]'h1).name = (cs_u[i]).name := by
                rcases hcu2_cases with h | ⟨fresh, h⟩
                · refine ⟨h ▸ hcs_sp_len ▸ hi, ?_⟩
                  have hget := List.getElem_of_eq h (h ▸ hcs_sp_len ▸ hi)
                  simpa [hget] using hcs_sp_get i hi
                · have hlt : i < u2.children.length := by
                    rw [h, List.length_append, hcs_sp_len]; omega
                  refine ⟨hlt, ?_⟩
                  have hget : u2.children[i]'hlt = cs_sp[i]'(hcs_sp_len ▸ hi) := by
                    rw [List.getElem_of_eq h hlt, List.getElem_append_left (hcs_sp_len ▸ hi)]
                  simpa [hget] using hcs_sp_get i hi
              rcases hi_u2 with ⟨hi2, hlab2, hname2⟩
              let l2 := u2.children.map horizMerge
              let l3 := horizClean ∅ l2
              have hi_l2 : i < l2.length := by simpa [l2] using hi2
              have hql2 : q ∈ (l2[i]'hi_l2).label := by
                simp only [l2, List.getElem_map, horizMerge_label, hlab2]; exact hqimg
              rcases horizClean_idx q ∅ l2 i hi_l2 (Finset.notMem_empty q) hql2 with
                ⟨p, hp, hp_le, hqp, hp_nm⟩
              let l4s := l3.map (removeStates S_anc)
              have hcs4_eq : cs4 = l4s.filterMap (fun c =>
                  if c.label.Nonempty then some (pruneEmpty c) else none) := by
                cases hu2_mk : u2 with
                | mk n2 l2' g2 cs2 =>
                  have h1 : pruneEmpty (removeStates S_anc (horizMerge (.mk n2 l2' g2 cs2))) =
                      .mk n4 l4 g4 cs4 := by
                    simpa [hu2_mk] using hu4_mk
                  rw [horizMerge_mk, removeStates_mk, pruneEmpty_mk] at h1
                  cases h1
                  simp [l4s, l3, l2, hu2_mk, RawTree.children_mk]
              have hp_l4 : p < l4s.length := by simpa [l4s] using hp
              have hqp4 : q ∈ (l4s[p]'hp_l4).label := by
                simp only [l4s, List.getElem_map, removeStates_label, Finset.mem_sdiff]
                exact ⟨hqp, hq_not_S⟩
              rcases filterMap_pruneEmpty_idx q l4s p hp_l4 hqp4 with ⟨j, hj, hj_le, hqj, hj_nm⟩
              have hj4 : j < cs4.length := hcs4_eq ▸ hj
              have hget_eq : cs4[j]'hj4 = (l4s.filterMap (fun c =>
                  if c.label.Nonempty then some (pruneEmpty c) else none))[j]'hj :=
                List.getElem_of_eq hcs4_eq hj4
              refine ⟨j, by simpa using hj4, le_trans hj_le hp_le,
                ?_, fun heq_ji => ?_⟩
              · change q ∈ ((cs4.map vertMerge)[j]'(by simpa using hj4)).label
                simp only [List.getElem_map, vertMerge_label, hget_eq]; exact hqj
              · have hjp : j = p := by omega
                have hpi : p = i := by omega
                simp only [List.getElem_map, vertMerge_name, hget_eq]; rw [hj_nm hjp]
                simp only [l4s, List.getElem_map, removeStates_name]; rw [hp_nm hpi]
                simp only [l2, List.getElem_map, horizMerge_name, hname2]

end Papers.arxiv_2401_06596
