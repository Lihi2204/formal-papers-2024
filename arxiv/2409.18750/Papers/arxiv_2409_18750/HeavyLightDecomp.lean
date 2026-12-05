module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.StaticPath

/-!
# Heavy-Light Decomposition Mathematics for Rooted Temporal Forests (Appendix A)

This module develops the graph-theoretic heavy-light decomposition (HLD) underlying
**Appendix A (`\label{apx:heavy_light_decomposition}`, `main.tex:619-658`)** of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`).

## Main definitions

* `RootedForest.subtree`, `RootedForest.subtreeSize`, `RootedForest.children`,
  `RootedForest.heavyChild`, `RootedForest.isHeavyEdge`, `RootedForest.isHeavyHead`,
  `RootedForest.chainHead`: heavy-light decomposition primitives.
* `RootedForest.extPathVerts`, `RootedForest.extPathLen`, `RootedForest.extPathIdx`: extended
  heavy paths in bottom-to-top order (`F.parent v_i = some v_{i+1}`).
* `HLDSegment`, `hldDecomposeUp`, `hldChainValid`: ancestor-descendant path decomposition into
  `≤ Nat.log 2 n + 1` segments.
* `hldRestrictPath`: restriction of a `TemporalForest V` to an extended heavy path `P_h`.

## Main results

* `RootedForest.two_mul_subtreeSize_le_of_light`: every light edge halves subtree size.
* `RootedForest.lightCount_le_log`: every upward path crosses `≤ Nat.log 2 n` light edges.
* `hld_edge_partition_unique`: every edge belongs to a unique extended heavy path `P_h`.
* `hldDecomposeUp_length_le`: every upward path decomposes into `≤ Nat.log 2 n + 1` segments.
* `EA_hldRestrictPath`, `LD_hldRestrictPath`: exact `EA`/`LD` equivalence between `F` and `P_h`.
-/

public section

namespace Papers.arxiv_2409_18750

section HeavyLightMath

variable {V : Type} [DecidableEq V]

/-! ### Subtrees, Heavy Children, and Light-Edge Halving (`main.tex:629-630`) -/

/-- Subtree of `u` in `F`: all vertices `x ∈ F.verts` having `u` as an ancestor. -/
noncomputable def RootedForest.subtree (F : RootedForest V) (u : V) : Finset V :=
  @Finset.filter _ (fun x => F.IsAncestor u x) (Classical.decPred _) F.verts

/-- Number of vertices in the subtree of `u`. -/
@[expose] noncomputable def RootedForest.subtreeSize (F : RootedForest V) (u : V) : ℕ :=
  (F.subtree u).card

theorem RootedForest.subtreeSize_eq_card (F : RootedForest V) (u : V) :
    F.subtreeSize u = (F.subtree u).card := rfl

/-- Direct children of `u` in `F`. -/
def RootedForest.children (F : RootedForest V) (u : V) : Finset V :=
  F.verts.filter (fun c => F.parent c = some u)

theorem RootedForest.mem_subtree_iff (F : RootedForest V) {u x : V} :
    x ∈ F.subtree u ↔ x ∈ F.verts ∧ F.IsAncestor u x := by
  classical unfold RootedForest.subtree; simp

theorem RootedForest.mem_children_iff (F : RootedForest V) {u c : V} :
    c ∈ F.children u ↔ F.parent c = some u := by
  unfold RootedForest.children; simp only [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => F.mem_of_parent_some h

theorem RootedForest.self_mem_subtree (F : RootedForest V) {u : V} (hu : u ∈ F.verts) :
    u ∈ F.subtree u :=
  (F.mem_subtree_iff).mpr ⟨hu, F.isAncestor_refl u⟩

theorem RootedForest.one_le_subtreeSize (F : RootedForest V) {u : V} (hu : u ∈ F.verts) :
    1 ≤ F.subtreeSize u :=
  Finset.card_pos.mpr ⟨u, F.self_mem_subtree hu⟩

theorem RootedForest.subtreeSize_le_verts (F : RootedForest V) (u : V) :
    F.subtreeSize u ≤ F.verts.card :=
  Finset.card_le_card fun _ hx => (F.mem_subtree_iff.mp hx).1

theorem RootedForest.subtree_subset_of_isAncestor (F : RootedForest V) {u v : V}
    (h : F.IsAncestor u v) : F.subtree v ⊆ F.subtree u := fun x hx => by
  rw [F.mem_subtree_iff] at hx ⊢
  exact ⟨hx.1, F.isAncestor_trans h hx.2⟩

theorem RootedForest.subtreeSize_lt_of_parent (F : RootedForest V) {c p : V}
    (hp : F.parent c = some p) : F.subtreeSize c < F.subtreeSize p := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset
    (F.subtree_subset_of_isAncestor (F.isAncestor_of_parent_some hp))]
  refine ⟨p, F.self_mem_subtree (F.parent_mem hp), fun hmem => ?_⟩
  have h1 := (F.mem_subtree_iff.mp hmem).2
  have h2 := F.depth_le_of_isAncestor h1
  have h3 := F.depth_lt_of_parent_some hp
  omega

theorem RootedForest.subtree_disjoint_children (F : RootedForest V) {u c₁ c₂ : V}
    (h₁ : F.parent c₁ = some u) (h₂ : F.parent c₂ = some u) (hne : c₁ ≠ c₂) :
    Disjoint (F.subtree c₁) (F.subtree c₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have ha₁ := (F.mem_subtree_iff.mp hx₁).2
  have ha₂ := (F.mem_subtree_iff.mp hx₂).2
  have hprop : F.IsProperAncestor u x := by
    refine F.isProperAncestor_iff.mpr
      ⟨F.isAncestor_trans (F.isAncestor_of_parent_some h₁) ha₁, ?_⟩
    intro heq; subst heq
    have := F.depth_le_of_isAncestor ha₁
    have := F.depth_lt_of_parent_some h₁
    omega
  obtain ⟨w, _, huniq⟩ := F.existsUnique_child_ancestor hprop
  exact hne ((huniq c₁ ⟨ha₁, h₁⟩).trans (huniq c₂ ⟨ha₂, h₂⟩).symm)

/-- Chosen heavy child of `u` (a child maximizing `subtreeSize`, `main.tex:630`), or `none` if `u`
is a leaf. -/
noncomputable def RootedForest.heavyChild (F : RootedForest V) (u : V) : Option V :=
  if h : (F.children u).Nonempty then
    some (Classical.choose (Finset.exists_max_image (F.children u) F.subtreeSize h))
  else none

theorem RootedForest.heavyChild_spec (F : RootedForest V) {u c : V}
    (hh : F.heavyChild u = some c) :
    F.parent c = some u ∧ ∀ d, F.parent d = some u → F.subtreeSize d ≤ F.subtreeSize c := by
  unfold RootedForest.heavyChild at hh
  split_ifs at hh with hne
  have hch := Classical.choose_spec (Finset.exists_max_image (F.children u) F.subtreeSize hne)
  have heq : Classical.choose (Finset.exists_max_image (F.children u) F.subtreeSize hne) = c :=
    Option.some.inj hh
  rw [heq] at hch
  exact ⟨(F.mem_children_iff).mp hch.1, fun d hd => hch.2 d ((F.mem_children_iff).mpr hd)⟩

theorem RootedForest.heavyChild_isSome_of_parent (F : RootedForest V) {c u : V}
    (hp : F.parent c = some u) : ∃ h, F.heavyChild u = some h := by
  have hne : (F.children u).Nonempty := ⟨c, (F.mem_children_iff).mpr hp⟩
  unfold RootedForest.heavyChild; simp [hne]

/-- `c` is joined to its parent by a heavy edge. -/
@[expose] def RootedForest.isHeavyEdge (F : RootedForest V) (c : V) : Prop :=
  ∃ u, F.parent c = some u ∧ F.heavyChild u = some c

/-- `c` is a chain head (root or reached via a light edge from its parent). -/
@[expose] def RootedForest.isHeavyHead (F : RootedForest V) (c : V) : Prop :=
  ¬ F.isHeavyEdge c

/-- **Light-edge halving (`main.tex:629-630`)**: if `(c, u)` is a light edge, then
`2 * subtreeSize c ≤ subtreeSize u`. -/
theorem RootedForest.two_mul_subtreeSize_le_of_light (F : RootedForest V) {c u : V}
    (hp : F.parent c = some u) (hlight : ¬ F.isHeavyEdge c) :
    2 * F.subtreeSize c ≤ F.subtreeSize u := by
  obtain ⟨h, hh⟩ := F.heavyChild_isSome_of_parent hp
  obtain ⟨hph, hmax⟩ := F.heavyChild_spec hh
  have hne : c ≠ h := fun heq => hlight ⟨u, hp, heq ▸ hh⟩
  have hle : F.subtreeSize c ≤ F.subtreeSize h := hmax c hp
  have hdisj := F.subtree_disjoint_children hp hph hne
  have hsub : F.subtree c ∪ F.subtree h ⊆ F.subtree u :=
    Finset.union_subset (F.subtree_subset_of_isAncestor (F.isAncestor_of_parent_some hp))
      (F.subtree_subset_of_isAncestor (F.isAncestor_of_parent_some hph))
  have hcard : F.subtreeSize c + F.subtreeSize h ≤ F.subtreeSize u := by
    unfold RootedForest.subtreeSize
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

/-- Number of light edges on the upward path from `u` to its ancestor `w` (0 if not ancestor). -/
noncomputable def RootedForest.lightCount (F : RootedForest V) (w u : V) : ℕ :=
  if u = w then 0
  else match _hp : F.parent u with
    | none => 0
    | some p =>
      (@ite _ (F.isHeavyEdge u) (Classical.propDecidable _) 0 1) + F.lightCount w p
termination_by F.depth u
decreasing_by exact F.depth_lt_of_parent_some _hp

theorem RootedForest.lightCount_self (F : RootedForest V) (w : V) : F.lightCount w w = 0 := by
  rw [RootedForest.lightCount]; simp

theorem RootedForest.lightCount_of_ne_parent (F : RootedForest V) {w u p : V}
    (hne : u ≠ w) (hp : F.parent u = some p) :
    F.lightCount w u =
      (@ite _ (F.isHeavyEdge u) (Classical.propDecidable _) 0 1) + F.lightCount w p := by
  rw [RootedForest.lightCount]; simp only [hne, ↓reduceIte]
  split
  · simp_all
  · rename_i p' hp'; rw [hp] at hp'; cases hp'; rfl

theorem RootedForest.pow_lightCount_mul_subtreeSize_le (F : RootedForest V) {w u : V}
    (hanc : F.IsAncestor w u) :
    2 ^ F.lightCount w u * F.subtreeSize u ≤ F.subtreeSize w := by
  classical
  induction hd : F.depth u using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases huw : u = w
    · subst huw; simp [F.lightCount_self]
    · have hprop : F.IsProperAncestor w u := F.isProperAncestor_iff.mpr ⟨hanc, Ne.symm huw⟩
      obtain ⟨p, hp, hwp⟩ := F.parent_some_of_isProperAncestor hprop
      have hlt : F.depth p < d := hd ▸ F.depth_lt_of_parent_some hp
      have hih := ih (F.depth p) hlt hwp rfl
      rw [F.lightCount_of_ne_parent huw hp]
      by_cases hhv : F.isHeavyEdge u
      · simp only [hhv, ↓reduceIte, zero_add]
        have hle : F.subtreeSize u ≤ F.subtreeSize p :=
          le_of_lt (F.subtreeSize_lt_of_parent hp)
        exact (Nat.mul_le_mul_left _ hle).trans hih
      · simp only [hhv, ↓reduceIte]
        have hhalf := F.two_mul_subtreeSize_le_of_light hp hhv
        rw [Nat.add_comm, pow_succ, Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ hhalf).trans hih

theorem RootedForest.lightCount_le_log (F : RootedForest V) {w u : V}
    (hu : u ∈ F.verts) (hanc : F.IsAncestor w u) :
    F.lightCount w u ≤ Nat.log 2 F.verts.card := by
  have h1 := F.pow_lightCount_mul_subtreeSize_le hanc
  have h2 := F.one_le_subtreeSize hu
  have h3 := F.subtreeSize_le_verts w
  have hpow : 2 ^ F.lightCount w u ≤ F.verts.card := by
    calc 2 ^ F.lightCount w u = 2 ^ F.lightCount w u * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ F.lightCount w u * F.subtreeSize u := Nat.mul_le_mul_left _ h2
      _ ≤ F.subtreeSize w := h1
      _ ≤ F.verts.card := h3
  exact Nat.le_log_of_pow_le (by decide) hpow

/-! ### Heavy Chain Heads and Extended Heavy Paths (`main.tex:627-630`) -/

/-- Heavy chain head of `u`: walk upward along heavy edges until reaching a chain head. -/
noncomputable def RootedForest.chainHead (F : RootedForest V) (u : V) : V :=
  @ite _ (F.isHeavyEdge u) (Classical.propDecidable _)
    (match _hp : F.parent u with
    | none => u
    | some p => F.chainHead p)
    u
termination_by F.depth u
decreasing_by exact F.depth_lt_of_parent_some _hp

theorem RootedForest.chainHead_of_isHeavyHead (F : RootedForest V) {u : V}
    (hh : F.isHeavyHead u) : F.chainHead u = u := by
  unfold RootedForest.isHeavyHead at hh
  rw [RootedForest.chainHead]; simp only [hh, ↓reduceIte]

theorem RootedForest.chainHead_of_heavy (F : RootedForest V) {u p : V}
    (hp : F.parent u = some p) (hh : F.heavyChild p = some u) :
    F.chainHead u = F.chainHead p := by
  have hhv : F.isHeavyEdge u := ⟨p, hp, hh⟩
  rw [RootedForest.chainHead]; simp only [hhv, ↓reduceIte]
  split
  · simp_all
  · rename_i p' hp'; rw [hp] at hp'; cases hp'; rfl

theorem RootedForest.chainHead_spec (F : RootedForest V) (u : V) :
    F.isHeavyHead (F.chainHead u) ∧ F.IsAncestor (F.chainHead u) u ∧
      (u ∈ F.verts → F.chainHead u ∈ F.verts) := by
  induction hd : F.depth u using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases hhv : F.isHeavyEdge u
    · obtain ⟨p, hp, hh⟩ := hhv
      rw [F.chainHead_of_heavy hp hh]
      have hih := ih (F.depth p) (hd ▸ F.depth_lt_of_parent_some hp) p rfl
      exact ⟨hih.1, F.isAncestor_trans hih.2.1 (F.isAncestor_of_parent_some hp),
        fun _ => hih.2.2 (F.parent_mem hp)⟩
    · rw [F.chainHead_of_isHeavyHead hhv]
      exact ⟨hhv, F.isAncestor_refl u, fun hu => hu⟩

theorem RootedForest.chainHead_idem (F : RootedForest V) (u : V) :
    F.chainHead (F.chainHead u) = F.chainHead u :=
  F.chainHead_of_isHeavyHead (F.chainHead_spec u).1

theorem RootedForest.chainHead_eq_of_between (F : RootedForest V) {u w : V}
    (h1 : F.IsAncestor w u) (h2 : F.IsAncestor (F.chainHead u) w) :
    F.chainHead w = F.chainHead u := by
  induction hd : F.depth u using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    by_cases huw : u = w
    · subst huw; rfl
    · have hprop : F.IsProperAncestor w u := F.isProperAncestor_iff.mpr ⟨h1, Ne.symm huw⟩
      obtain ⟨p, hp, hwp⟩ := F.parent_some_of_isProperAncestor hprop
      have hne_hd : F.chainHead u ≠ u := by
        intro heq
        have h3 := F.isAncestor_antisymm h1 (heq ▸ h2)
        exact huw h3.symm
      have hhv : F.isHeavyEdge u := by
        by_contra hnot; exact hne_hd (F.chainHead_of_isHeavyHead hnot)
      obtain ⟨p', hp', hh'⟩ := hhv
      have hpp' : p' = p := Option.some.inj (hp'.symm.trans hp)
      subst p'
      have hch : F.chainHead u = F.chainHead p := F.chainHead_of_heavy hp hh'
      rw [hch] at h2 ⊢
      exact ih (F.depth p) (hd ▸ F.depth_lt_of_parent_some hp) hwp h2 rfl

/-- Heavy chain starting at `u` going downward along `heavyChild` (`u` first, leaf last). -/
noncomputable def RootedForest.heavyChainDown (F : RootedForest V) (u : V) : List V :=
  match _hh : F.heavyChild u with
  | none => [u]
  | some c => u :: F.heavyChainDown c
termination_by F.subtreeSize u
decreasing_by exact F.subtreeSize_lt_of_parent (F.heavyChild_spec _hh).1

theorem RootedForest.heavyChainDown_of_none (F : RootedForest V) {u : V}
    (hh : F.heavyChild u = none) : F.heavyChainDown u = [u] := by
  rw [RootedForest.heavyChainDown]; split <;> simp_all

theorem RootedForest.heavyChainDown_of_some (F : RootedForest V) {u c : V}
    (hh : F.heavyChild u = some c) : F.heavyChainDown u = u :: F.heavyChainDown c := by
  rw [RootedForest.heavyChainDown]; split
  · simp_all
  · rename_i c' hc'; rw [hh] at hc'; cases hc'; rfl

theorem RootedForest.heavyChainDown_head (F : RootedForest V) (u : V) :
    (F.heavyChainDown u).head? = some u := by
  cases hh : F.heavyChild u with
  | none => rw [F.heavyChainDown_of_none hh]; rfl
  | some c => rw [F.heavyChainDown_of_some hh]; rfl

theorem RootedForest.heavyChainDown_ne_nil (F : RootedForest V) (u : V) :
    F.heavyChainDown u ≠ [] := by
  cases hh : F.heavyChild u with
  | none => rw [F.heavyChainDown_of_none hh]; simp
  | some c => rw [F.heavyChainDown_of_some hh]; simp

theorem RootedForest.mem_heavyChainDown_self (F : RootedForest V) (u : V) :
    u ∈ F.heavyChainDown u := by
  cases hh : F.heavyChild u with
  | none => rw [F.heavyChainDown_of_none hh]; simp
  | some c => rw [F.heavyChainDown_of_some hh]; simp

theorem RootedForest.heavyChainDown_parent_chain (F : RootedForest V) (u : V) :
    (F.heavyChainDown u).IsChain (fun a b => F.parent b = some a ∧ F.heavyChild a = some b) := by
  induction hs : F.subtreeSize u using Nat.strong_induction_on generalizing u with
  | ind s ih =>
    cases hh : F.heavyChild u with
    | none => rw [F.heavyChainDown_of_none hh]; simp
    | some c =>
      rw [F.heavyChainDown_of_some hh]
      have hp := (F.heavyChild_spec hh).1
      have hlt : F.subtreeSize c < s := hs ▸ F.subtreeSize_lt_of_parent hp
      have hch := ih (F.subtreeSize c) hlt c rfl
      cases hl : F.heavyChainDown c with
      | nil => exact (F.heavyChainDown_ne_nil c hl).elim
      | cons d ds =>
        have hhd := F.heavyChainDown_head c
        rw [hl] at hhd; cases hhd
        rw [hl] at hch
        exact List.IsChain.cons_cons ⟨hp, hh⟩ hch

theorem RootedForest.mem_heavyChainDown_iff (F : RootedForest V) {h : V}
    (hhd : F.isHeavyHead h) (x : V) :
    x ∈ F.heavyChainDown h ↔ F.chainHead x = h := by
  constructor
  · intro hx
    have haux : ∀ (u : V), x ∈ F.heavyChainDown u → F.chainHead x = F.chainHead u := by
      intro u
      induction hs : F.subtreeSize u using Nat.strong_induction_on generalizing u with
      | ind s ih =>
        intro hmem
        cases hh : F.heavyChild u with
        | none =>
          rw [F.heavyChainDown_of_none hh, List.mem_singleton] at hmem; subst x; rfl
        | some c =>
          rw [F.heavyChainDown_of_some hh, List.mem_cons] at hmem
          rcases hmem with rfl | hmem'
          · rfl
          · have hp := (F.heavyChild_spec hh).1
            have hlt : F.subtreeSize c < s := hs ▸ F.subtreeSize_lt_of_parent hp
            exact (ih (F.subtreeSize c) hlt c rfl hmem').trans (F.chainHead_of_heavy hp hh)
    exact (haux h hx).trans (F.chainHead_of_isHeavyHead hhd)
  · intro hch
    have haux : ∀ (y : V), F.chainHead y = h → y ∈ F.heavyChainDown h := by
      intro y
      induction hd : F.depth y using Nat.strong_induction_on generalizing y with
      | ind d ih =>
        intro hchy
        by_cases hyh : y = h
        · subst y; exact F.mem_heavyChainDown_self h
        · have hhv : F.isHeavyEdge y := by
            by_contra hnot; exact hyh ((F.chainHead_of_isHeavyHead hnot).symm.trans hchy)
          obtain ⟨p, hp, hhc⟩ := hhv
          have hchp : F.chainHead p = h := (F.chainHead_of_heavy hp hhc).symm.trans hchy
          have hp_mem : p ∈ F.heavyChainDown h :=
            ih (F.depth p) (hd ▸ F.depth_lt_of_parent_some hp) p rfl hchp
          have hnext : ∀ (u : V), p ∈ F.heavyChainDown u → y ∈ F.heavyChainDown u := by
            intro u
            induction hs : F.subtreeSize u using Nat.strong_induction_on generalizing u with
            | ind s ihs =>
              intro hpm
              cases hhu : F.heavyChild u with
              | none =>
                rw [F.heavyChainDown_of_none hhu, List.mem_singleton] at hpm; subst p
                rw [hhu] at hhc; cases hhc
              | some c =>
                rw [F.heavyChainDown_of_some hhu, List.mem_cons] at hpm ⊢
                rcases hpm with rfl | hpm'
                · rw [hhu] at hhc; cases hhc; exact Or.inr (F.mem_heavyChainDown_self y)
                · exact Or.inr (ihs (F.subtreeSize c)
                    (hs ▸ F.subtreeSize_lt_of_parent (F.heavyChild_spec hhu).1) c rfl hpm')
          exact hnext h hp_mem
    exact haux x hch

/-- Extended heavy path for head `h` in top-down order: prepends `p(h)` if `h` has a parent
(`main.tex:629`). -/
@[expose] noncomputable def RootedForest.extPathTopDown (F : RootedForest V) (h : V) : List V :=
  match F.parent h with
  | none => F.heavyChainDown h
  | some p => p :: F.heavyChainDown h

/-- Extended heavy path for head `h` in bottom-to-top order (`F.parent v_i = some v_{i+1}`),
matching `TemporalPathState.toForwardForest`. -/
@[expose] noncomputable def RootedForest.extPathVerts (F : RootedForest V) (h : V) : List V :=
  (F.extPathTopDown h).reverse

/-- Number of vertices on the extended heavy path `P_h`. -/
@[expose] noncomputable def RootedForest.extPathLen (F : RootedForest V) (h : V) : ℕ :=
  (F.extPathVerts h).length

/-- Top (shallowest) vertex of the extended heavy path `P_h`: `p(h)` if `h` has a parent,
otherwise `h`. -/
@[expose] def RootedForest.extPathTop (F : RootedForest V) (h : V) : V :=
  match F.parent h with
  | none => h
  | some p => p

theorem RootedForest.extPathTopDown_chain (F : RootedForest V) (h : V) :
    (F.extPathTopDown h).IsChain (fun a b => F.parent b = some a) := by
  have h1 : (F.heavyChainDown h).IsChain (fun a b => F.parent b = some a) :=
    (F.heavyChainDown_parent_chain h).imp (fun _ _ h => h.1)
  unfold RootedForest.extPathTopDown
  cases hp : F.parent h with
  | none => exact h1
  | some p =>
    cases hl : F.heavyChainDown h with
    | nil => exact (F.heavyChainDown_ne_nil h hl).elim
    | cons d ds =>
      have hhd := F.heavyChainDown_head h
      rw [hl] at hhd; cases hhd
      rw [hl] at h1
      exact List.IsChain.cons_cons hp h1

theorem RootedForest.extPathVerts_chain (F : RootedForest V) (h : V) :
    (F.extPathVerts h).IsChain (fun a b => F.parent a = some b) := by
  unfold RootedForest.extPathVerts
  rw [List.isChain_reverse]
  exact F.extPathTopDown_chain h

theorem RootedForest.extPathVerts_parent (F : RootedForest V) (h : V) (i : ℕ)
    (hi : i + 1 < F.extPathLen h) :
    F.parent ((F.extPathVerts h)[i]'(by unfold extPathLen at hi; omega)) =
      some ((F.extPathVerts h)[i + 1]'hi) :=
  List.isChain_iff_getElem.mp (F.extPathVerts_chain h) i hi

theorem RootedForest.extPathVerts_depth_strictAnti (F : RootedForest V) (h : V)
    {i j : ℕ} (hij : i < j) (hj : j < F.extPathLen h) :
    F.depth ((F.extPathVerts h)[j]'hj) <
      F.depth ((F.extPathVerts h)[i]'(lt_trans hij hj)) := by
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep := F.depth_lt_of_parent_some (F.extPathVerts_parent h k hj)
    by_cases hik : i = k
    · subst hik; exact hstep
    · exact lt_trans hstep (ih (by omega) (by omega))

theorem RootedForest.extPathVerts_nodup (F : RootedForest V) (h : V) :
    (F.extPathVerts h).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  dsimp only at heq
  apply Fin.ext
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hlt' := F.extPathVerts_depth_strictAnti h hlt hj
    have hd : F.depth ((F.extPathVerts h)[j]'hj) =
        F.depth ((F.extPathVerts h)[i]'(lt_trans hlt hj)) :=
      congrArg F.depth heq.symm
    omega
  · rfl
  · have hgt' := F.extPathVerts_depth_strictAnti h hgt hi
    have hd : F.depth ((F.extPathVerts h)[i]'hi) =
        F.depth ((F.extPathVerts h)[j]'(lt_trans hgt hi)) :=
      congrArg F.depth heq
    omega

theorem RootedForest.extPathVerts_pos (F : RootedForest V) (h : V) : 0 < F.extPathLen h := by
  unfold extPathLen extPathVerts extPathTopDown
  cases F.parent h with
  | none =>
    rw [List.length_reverse]; exact List.length_pos_of_ne_nil (F.heavyChainDown_ne_nil h)
  | some p => simp

theorem RootedForest.extPathVerts_last (F : RootedForest V) (h : V) :
    (F.extPathVerts h)[F.extPathLen h - 1]'(Nat.sub_lt (F.extPathVerts_pos h) Nat.one_pos) =
      F.extPathTop h := by
  have hne : F.extPathVerts h ≠ [] := by
    intro hnil; have hpos := F.extPathVerts_pos h; unfold extPathLen at hpos; simp [hnil] at hpos
  have h1 : (F.extPathVerts h)[F.extPathLen h - 1]'(Nat.sub_lt (F.extPathVerts_pos h) Nat.one_pos) =
      (F.extPathVerts h).getLast hne := (List.getLast_eq_getElem hne).symm
  rw [h1]
  apply Option.some.inj
  rw [← List.getLast?_eq_some_getLast hne]
  unfold extPathVerts extPathTopDown extPathTop
  rw [List.getLast?_reverse]
  cases hp : F.parent h with
  | none => exact F.heavyChainDown_head h
  | some p => rfl

theorem RootedForest.mem_extPathVerts_iff (F : RootedForest V) {h : V}
    (hhd : F.isHeavyHead h) (x : V) :
    x ∈ F.extPathVerts h ↔ F.chainHead x = h ∨ F.parent h = some x := by
  unfold extPathVerts extPathTopDown
  rw [List.mem_reverse]
  cases hp : F.parent h with
  | none => simp [F.mem_heavyChainDown_iff hhd]
  | some p =>
    simp only [List.mem_cons, F.mem_heavyChainDown_iff hhd, Option.some.injEq]
    tauto

/-- **Exact edge-to-extended-path membership (`main.tex:627(i)`)**:
a vertex `x` appears at a non-last position (`i + 1 < extPathLen F h`) of `P_h` if and only if
`x` is non-root and `F.chainHead x = h`. -/
theorem RootedForest.extPathVerts_nonLast_iff (F : RootedForest V) {h : V}
    (hhd : F.isHeavyHead h) (x : V) :
    (∃ i : Fin (F.extPathLen h), i.val + 1 < F.extPathLen h ∧ (F.extPathVerts h)[i.val] = x) ↔
      F.parent x ≠ none ∧ F.chainHead x = h := by
  constructor
  · rintro ⟨i, hilt, hget⟩
    have hpx : F.parent x ≠ none := by
      have hp := F.extPathVerts_parent h i.val hilt
      rw [hget] at hp; simp [hp]
    have hmem : x ∈ F.extPathVerts h := hget ▸ List.getElem_mem i.isLt
    rcases (F.mem_extPathVerts_iff hhd x).mp hmem with hch | hph
    · exact ⟨hpx, hch⟩
    · exfalso
      have htop : F.extPathTop h = x := by unfold extPathTop; rw [hph]
      have hlast := F.extPathVerts_last h
      rw [htop] at hlast
      have hnd := F.extPathVerts_nodup h
      let jLast : Fin (F.extPathVerts h).length :=
        ⟨F.extPathLen h - 1, Nat.sub_lt (F.extPathVerts_pos h) Nat.one_pos⟩
      have heq_idx : i.val = F.extPathLen h - 1 :=
        Fin.val_eq_of_eq
          ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := i) (a₂ := jLast)
            (hget.trans hlast.symm))
      omega
  · rintro ⟨hpx, hch⟩
    have hmem : x ∈ F.extPathVerts h := (F.mem_extPathVerts_iff hhd x).mpr (Or.inl hch)
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, hi⟩, ?_, hget⟩
    by_contra hnot
    dsimp only at hnot
    have hilast : i = F.extPathLen h - 1 := by
      unfold extPathLen at hnot ⊢; omega
    have hxtop : x = F.extPathTop h := by
      rw [← hget, ← F.extPathVerts_last h]; congr 1
    unfold extPathTop at hxtop
    cases hph : F.parent h with
    | none =>
      rw [hph] at hxtop; subst hxtop; exact hpx hph
    | some p =>
      rw [hph] at hxtop; subst hxtop
      have hanc := (F.chainHead_spec x).2.1
      rw [hch] at hanc
      have h1 := F.depth_le_of_isAncestor hanc
      have h2 := F.depth_lt_of_parent_some hph
      omega

/-- **Uniqueness of extended heavy path per edge (`main.tex:627(i)`)**. -/
theorem hld_edge_partition_unique (F : RootedForest V) {x : V} (hx : F.parent x ≠ none) :
    ∃! h : V, F.isHeavyHead h ∧
      ∃ i : Fin (F.extPathLen h), i.val + 1 < F.extPathLen h ∧ (F.extPathVerts h)[i.val] = x := by
  refine ⟨F.chainHead x, ⟨(F.chainHead_spec x).1,
    (F.extPathVerts_nonLast_iff (F.chainHead_spec x).1 x).mpr ⟨hx, rfl⟩⟩, ?_⟩
  rintro h' ⟨hh', hi⟩
  exact ((F.extPathVerts_nonLast_iff hh' x).mp hi).2.symm

/-- Position of a vertex `x ∈ extPathVerts F h` in `Fin (extPathLen F h)`. -/
noncomputable def RootedForest.extPathIdx (F : RootedForest V) (h x : V)
    (hx : x ∈ F.extPathVerts h) : Fin (F.extPathLen h) :=
  ⟨(F.extPathVerts h).idxOf x, List.idxOf_lt_length_of_mem hx⟩

theorem RootedForest.extPathVerts_get_idx (F : RootedForest V) {h x : V}
    (hx : x ∈ F.extPathVerts h) :
    (F.extPathVerts h)[(F.extPathIdx h x hx).val] = x :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)

theorem RootedForest.extPathIdx_le_of_isAncestor (F : RootedForest V) {h x y : V}
    (hx : x ∈ F.extPathVerts h) (hy : y ∈ F.extPathVerts h) (hanc : F.IsAncestor y x) :
    (F.extPathIdx h x hx).val ≤ (F.extPathIdx h y hy).val := by
  by_contra hlt
  have hgt : (F.extPathIdx h y hy).val < (F.extPathIdx h x hx).val := Nat.lt_of_not_ge hlt
  have hd := F.extPathVerts_depth_strictAnti h hgt (F.extPathIdx h x hx).isLt
  have hx' : (F.extPathVerts h)[(F.extPathIdx h x hx).val]'(F.extPathIdx h x hx).isLt = x :=
    F.extPathVerts_get_idx hx
  have hy' :
      (F.extPathVerts h)[(F.extPathIdx h y hy).val]'(lt_trans hgt (F.extPathIdx h x hx).isLt) = y :=
    F.extPathVerts_get_idx hy
  rw [hx', hy'] at hd
  have hd2 := F.depth_le_of_isAncestor hanc
  omega

theorem RootedForest.extPathVerts_isAncestor_of_le (F : RootedForest V) (h : V)
    {i j : ℕ} (hij : i ≤ j) (hj : j < F.extPathLen h) :
    F.IsAncestor ((F.extPathVerts h)[j]'hj)
      ((F.extPathVerts h)[i]'(lt_of_le_of_lt hij hj)) := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; exact F.isAncestor_refl _
  | succ k ih =>
    by_cases hik : i = k + 1
    · subst hik; exact F.isAncestor_refl _
    · exact F.isAncestor_trans (F.isAncestor_of_parent_some (F.extPathVerts_parent h k hj))
        (ih (by omega) (by omega))

/-! ### Ancestor-Descendant Path Decomposition into `≤ log₂ n + 1` Segments (`main.tex:627(ii)`) -/

/-- A single HLD segment along extended heavy path `P_head` from index `src` to index `dst`. -/
structure HLDSegment (F : RootedForest V) where
  /-- Chain head identifying the extended heavy path `P_head`. -/
  head : V
  /-- `head` belongs to `F.verts`. -/
  head_mem : head ∈ F.verts
  /-- `head` is a heavy chain head. -/
  head_isHead : F.isHeavyHead head
  /-- Starting vertex index on `P_head`. -/
  src : Fin (F.extPathLen head)
  /-- Ending vertex index on `P_head`. -/
  dst : Fin (F.extPathLen head)

/-- Starting vertex of an `HLDSegment`. -/
@[expose] noncomputable def HLDSegment.srcVert {F : RootedForest V} (s : HLDSegment F) : V :=
  (F.extPathVerts s.head)[s.src.val]

/-- Ending vertex of an `HLDSegment`. -/
@[expose] noncomputable def HLDSegment.dstVert {F : RootedForest V} (s : HLDSegment F) : V :=
  (F.extPathVerts s.head)[s.dst.val]

/-- Reverse an `HLDSegment` (`src ↔ dst`). -/
@[expose] def HLDSegment.rev {F : RootedForest V} (s : HLDSegment F) : HLDSegment F where
  head := s.head
  head_mem := s.head_mem
  head_isHead := s.head_isHead
  src := s.dst
  dst := s.src

/-- Decompose an upward path from `u` to ancestor `w` into extended-heavy-path segments
(`main.tex:627(ii)`). Returns `[]` if `u = w`. -/
noncomputable def hldDecomposeUp (F : RootedForest V) (w u : V)
    (hu : u ∈ F.verts) (hanc : F.IsAncestor w u) : List (HLDSegment F) :=
  if _huw : u = w then []
  else
    let h := F.chainHead u
    have hspec := F.chainHead_spec u
    have hu_mem : u ∈ F.extPathVerts h := (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
    @dite _ (F.IsAncestor h w) (Classical.propDecidable _)
      (fun hhw =>
        have hw_mem : w ∈ F.extPathVerts h :=
          (F.mem_extPathVerts_iff hspec.1 w).mpr
            (Or.inl (F.chainHead_eq_of_between hanc hhw))
        [⟨h, hspec.2.2 hu, hspec.1, F.extPathIdx h u hu_mem, F.extPathIdx h w hw_mem⟩])
      (fun hhw =>
        have hwh : F.IsProperAncestor w h := by
          have htot := F.isAncestor_total hanc hspec.2.1
          rcases htot with h1 | h2
          · exact F.isProperAncestor_iff.mpr ⟨h1, fun heq => hhw (heq ▸ F.isAncestor_refl w)⟩
          · exact (hhw h2).elim
        have hph_ex : ∃ p, F.parent h = some p ∧ F.IsAncestor w p :=
          F.parent_some_of_isProperAncestor hwh
        let p := Classical.choose hph_ex
        have hp_spec : F.parent h = some p ∧ F.IsAncestor w p := Classical.choose_spec hph_ex
        have hp_mem : p ∈ F.extPathVerts h :=
          (F.mem_extPathVerts_iff hspec.1 p).mpr (Or.inr hp_spec.1)
        have _hdec : F.depth p < F.depth u :=
          lt_of_lt_of_le (F.depth_lt_of_parent_some hp_spec.1) (F.depth_le_of_isAncestor hspec.2.1)
        ⟨h, hspec.2.2 hu, hspec.1, F.extPathIdx h u hu_mem, F.extPathIdx h p hp_mem⟩ ::
          hldDecomposeUp F w p (F.parent_mem hp_spec.1) hp_spec.2)
termination_by F.depth u

/-- Segment chain invariant for an upward decomposition from `u` to `w`. -/
@[expose] def hldChainValid (F : RootedForest V) : V → V → List (HLDSegment F) → Prop
  | u, w, [] => u = w
  | u, w, s :: rest =>
    s.srcVert = u ∧ F.IsAncestor s.dstVert u ∧ F.IsAncestor w s.dstVert ∧
      hldChainValid F s.dstVert w rest

theorem hldChainValid_nil (F : RootedForest V) (u w : V) :
    hldChainValid F u w [] ↔ u = w := Iff.rfl

theorem hldDecomposeUp_spec (F : RootedForest V) (w u : V)
    (hu : u ∈ F.verts) (hanc : F.IsAncestor w u) :
    hldChainValid F u w (hldDecomposeUp F w u hu hanc) ∧
    (hldDecomposeUp F w u hu hanc).length ≤ F.lightCount w u + 1 := by
  classical
  induction hd : F.depth u using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    rw [hldDecomposeUp]
    by_cases huw : u = w
    · simp only [huw, ↓reduceDIte, List.length_nil]
      exact ⟨rfl, Nat.zero_le _⟩
    · simp only [huw, ↓reduceDIte]
      set h := F.chainHead u
      have hspec := F.chainHead_spec u
      by_cases hhw : F.IsAncestor h w
      · rw [dite_eq_left_of_eq_true (eq_true hhw)]
        have hu_mem : u ∈ F.extPathVerts h := (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
        have hw_mem : w ∈ F.extPathVerts h :=
          (F.mem_extPathVerts_iff hspec.1 w).mpr (Or.inl (F.chainHead_eq_of_between hanc hhw))
        refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp only [List.length_singleton]; omega⟩
        · exact F.extPathVerts_get_idx hu_mem
        · rw [HLDSegment.dstVert, F.extPathVerts_get_idx hw_mem]; exact hanc
        · rw [HLDSegment.dstVert, F.extPathVerts_get_idx hw_mem]; exact F.isAncestor_refl w
        · unfold hldChainValid; rw [HLDSegment.dstVert, F.extPathVerts_get_idx hw_mem]
      · rw [dite_eq_right_of_eq_false (eq_false hhw)]
        simp only [List.length_cons]
        have hwh : F.IsProperAncestor w h := by
          rcases F.isAncestor_total hanc hspec.2.1 with h1 | h2
          · exact F.isProperAncestor_iff.mpr ⟨h1, fun heq => hhw (heq ▸ F.isAncestor_refl w)⟩
          · exact (hhw h2).elim
        have hph_ex : ∃ p, F.parent h = some p ∧ F.IsAncestor w p :=
          F.parent_some_of_isProperAncestor hwh
        set p := Classical.choose hph_ex
        have hp_spec : F.parent h = some p ∧ F.IsAncestor w p := Classical.choose_spec hph_ex
        have hdp_lt : F.depth p < d :=
          hd ▸ lt_of_lt_of_le (F.depth_lt_of_parent_some hp_spec.1)
            (F.depth_le_of_isAncestor hspec.2.1)
        have hih := ih (F.depth p) hdp_lt p (F.parent_mem hp_spec.1) hp_spec.2 rfl
        have hlight_drop : F.lightCount w p + 1 ≤ F.lightCount w u := by
          have hmono : ∀ (x : V), F.IsAncestor h x → F.IsAncestor w x →
              F.lightCount w h ≤ F.lightCount w x := by
            intro x
            induction hdx : F.depth x using Nat.strong_induction_on generalizing x with
            | ind dx ihx =>
              intro hhx hwx
              by_cases hxh : x = h
              · subst hxh; exact le_rfl
              · have hx_ne_w : x ≠ w := fun heq => by
                  subst heq; exact hhw hhx
                obtain ⟨q, hq, hhq⟩ := F.parent_some_of_isProperAncestor
                  (F.isProperAncestor_iff.mpr ⟨hhx, Ne.symm hxh⟩)
                have hle := ihx (F.depth q) (hdx ▸ F.depth_lt_of_parent_some hq) q rfl
                  hhq (F.isAncestor_trans (F.isProperAncestor_iff.mp hwh).1 hhq)
                rw [F.lightCount_of_ne_parent hx_ne_w hq]; omega
          have h1 := hmono u hspec.2.1 hanc
          have hne_hw : h ≠ w := Ne.symm (F.isProperAncestor_iff.mp hwh).2
          rw [F.lightCount_of_ne_parent hne_hw hp_spec.1] at h1
          have hnot_hv : ¬ F.isHeavyEdge h := hspec.1
          simp only [hnot_hv, ↓reduceIte] at h1
          omega
        have hu_mem : u ∈ F.extPathVerts h := (F.mem_extPathVerts_iff hspec.1 u).mpr (Or.inl rfl)
        have hp_mem : p ∈ F.extPathVerts h :=
          (F.mem_extPathVerts_iff hspec.1 p).mpr (Or.inr hp_spec.1)
        refine ⟨⟨F.extPathVerts_get_idx hu_mem, ?_, ?_, ?_⟩, ?_⟩
        · rw [HLDSegment.dstVert, F.extPathVerts_get_idx hp_mem]
          exact F.isAncestor_trans (F.isAncestor_of_parent_some hp_spec.1) hspec.2.1
        · rw [HLDSegment.dstVert, F.extPathVerts_get_idx hp_mem]; exact hp_spec.2
        · rw [HLDSegment.dstVert, F.extPathVerts_get_idx hp_mem]; exact hih.1
        · have hlen_ih : (hldDecomposeUp F w p (F.parent_mem hp_spec.1) hp_spec.2).length ≤
              F.lightCount w p + 1 := hih.2
          change (hldDecomposeUp F w p _ _).length + 1 ≤ F.lightCount w u + 1
          omega

/-- Every upward ancestor-descendant path decomposes into `≤ Nat.log 2 n + 1` HLD segments
(`main.tex:627(ii)`). -/
theorem hldDecomposeUp_length_le (F : RootedForest V) (w u : V)
    (hu : u ∈ F.verts) (hanc : F.IsAncestor w u) :
    (hldDecomposeUp F w u hu hanc).length ≤ Nat.log 2 F.verts.card + 1 :=
  (hldDecomposeUp_spec F w u hu hanc).2.trans
    (Nat.add_le_add_right (F.lightCount_le_log hu hanc) 1)

/-! ### Exact `EA`/`LD` Preservation on Restricted Extended Heavy Paths (`main.tex:646-656`) -/

/-- Restrict a `TemporalForest V` `TF` to extended heavy path `P_h`, yielding a
`TemporalPathState (F.extPathLen h)`. -/
@[expose] noncomputable def hldRestrictPath (TF : TemporalForest V) (h : V) :
    TemporalPathState (TF.forest.extPathLen h) where
  labels i :=
    if i.val + 1 < TF.forest.extPathLen h then
      TF.labels ((TF.forest.extPathVerts h)[i.val])
    else ∅
  labels_last_empty i hi := by simp [show ¬ i.val + 1 < TF.forest.extPathLen h by omega]

@[simp] theorem hldRestrictPath_labels (TF : TemporalForest V) (h : V)
    (i : Fin (TF.forest.extPathLen h)) :
    (hldRestrictPath TF h).labels i =
      if i.val + 1 < TF.forest.extPathLen h then
        TF.labels ((TF.forest.extPathVerts h)[i.val])
      else ∅ := rfl

theorem EA_step_child (TF : TemporalForest V) {u p : V} (hp : TF.forest.parent u = some p)
    (t : ExtInt) : EA TF p u t = extSucc (TF.labels u) t := by
  have hne_up : u ≠ p := TF.forest.parent_ne_self hp
  have hne_pu : p ≠ u := hne_up.symm
  have hadj_up : TF.toLatency.forest.toSimpleGraph.Adj u p :=
    TF.forest.toSimpleGraph_adj_iff.mpr (Or.inl hp)
  have hadj_pu : TF.toLatency.forest.toSimpleGraph.Adj p u := hadj_up.symm
  have hr_up : TF.toLatency.forest.rootOf u = TF.toLatency.forest.rootOf p :=
    TF.forest.rootOf_of_parent_some hp
  have hr_pu : TF.toLatency.forest.rootOf p = TF.toLatency.forest.rootOf u := hr_up.symm
  have hpath_up : TF.toLatency.forest.pathBetween hr_up =
      SimpleGraph.Walk.cons hadj_up SimpleGraph.Walk.nil := by
    symm; exact TF.toLatency.forest.pathBetween_eq_of_isPath hr_up
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne_up]))
  have hpath_pu : TF.toLatency.forest.pathBetween hr_pu =
      SimpleGraph.Walk.cons hadj_pu SimpleGraph.Walk.nil := by
    symm; exact TF.toLatency.forest.pathBetween_eq_of_isPath hr_pu
      (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne_pu]))
  have hrev_pu : ∀ π : LatencyTemporalPath TF.toLatency p u,
      ∃ π' : LatencyTemporalPath TF.toLatency u p,
        π'.departure = π.departure ∧ π'.arrival = π.arrival := by
    rintro ⟨w, hwp, hne, steps, hval⟩
    have hw : w = SimpleGraph.Walk.cons hadj_pu SimpleGraph.Walk.nil :=
      (TF.toLatency.forest.pathBetween_eq_of_isPath hr_pu hwp).trans hpath_pu
    subst hw
    cases hval with
    | cons _ _ q qs hq hrest _ =>
      cases hrest with
      | nil =>
        have hq' : q ∈ TF.toLatency.edgeLabels u p := by rwa [TF.toLatency.edgeLabels_symm]
        refine ⟨⟨SimpleGraph.Walk.cons hadj_up SimpleGraph.Walk.nil,
          SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne_up]),
          hne_up, [q],
          LatencyTemporalForest.ValidSteps.cons hadj_up SimpleGraph.Walk.nil q [] hq'
            (LatencyTemporalForest.ValidSteps.nil (a := p)) (fun _ h => by cases h)⟩, ?_, ?_⟩
        · simp [LatencyTemporalPath.departure_eq_head]
        · simp [LatencyTemporalPath.arrival_eq_getLast]
  have hrev_up : ∀ π : LatencyTemporalPath TF.toLatency u p,
      ∃ π' : LatencyTemporalPath TF.toLatency p u,
        π'.departure = π.departure ∧ π'.arrival = π.arrival := by
    rintro ⟨w, hwp, hne, steps, hval⟩
    have hw : w = SimpleGraph.Walk.cons hadj_up SimpleGraph.Walk.nil :=
      (TF.toLatency.forest.pathBetween_eq_of_isPath hr_up hwp).trans hpath_up
    subst hw
    cases hval with
    | cons _ _ q qs hq hrest _ =>
      cases hrest with
      | nil =>
        have hq' : q ∈ TF.toLatency.edgeLabels p u := by rwa [TF.toLatency.edgeLabels_symm]
        refine ⟨⟨SimpleGraph.Walk.cons hadj_pu SimpleGraph.Walk.nil,
          SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hne_pu]),
          hne_pu, [q],
          LatencyTemporalForest.ValidSteps.cons hadj_pu SimpleGraph.Walk.nil q [] hq'
            (LatencyTemporalForest.ValidSteps.nil (a := u)) (fun _ h => by cases h)⟩, ?_, ?_⟩
        · simp [LatencyTemporalPath.departure_eq_head]
        · simp [LatencyTemporalPath.arrival_eq_getLast]
  have heq : EA TF p u t = EA TF u p t := by
    rw [EA_eq_latEA_toLatency, EA_eq_latEA_toLatency]
    cases h1 : latEA TF.toLatency p u t using extInt_cases with
    | hbot => exact (latEA_ne_bot_of_ne TF.toLatency hne_pu t h1).elim
    | htop =>
      symm; rw [latEA_eq_top_iff TF.toLatency hne_up t]
      intro π; obtain ⟨π', hd, _⟩ := hrev_up π
      rw [← hd]; exact (latEA_eq_top_iff TF.toLatency hne_pu t).mp h1 π'
    | hfin z =>
      symm; rw [latEA_eq_ofInt_iff TF.toLatency hne_up t z]
      obtain ⟨⟨π, hd, ha⟩, hmin⟩ := (latEA_eq_ofInt_iff TF.toLatency hne_pu t z).mp h1
      obtain ⟨π', hd', ha'⟩ := hrev_pu π
      refine ⟨⟨π', hd'.symm ▸ hd, ha'.symm ▸ ha⟩, fun ρ hρ => ?_⟩
      obtain ⟨ρ', hdρ, haρ⟩ := hrev_up ρ
      rw [← haρ]; exact hmin ρ' (hdρ.symm ▸ hρ)
  rw [heq, EA_step_parent TF hp t]

theorem EA_split_descendant (TF : TemporalForest V) {u w v : V}
    (huw : TF.forest.IsAncestor u w) (hwv : TF.forest.IsAncestor w v) (t : ExtInt) :
    EA TF u v t = EA TF w v (EA TF u w t) := by
  have huv : TF.forest.IsAncestor u v := TF.forest.isAncestor_trans huw hwv
  have hr : TF.forest.rootOf u = TF.forest.rootOf v := TF.forest.rootOf_eq_of_isAncestor huv
  refine EA_split TF hr ?_ t
  rw [← TF.forest.pathBetween_reverse hr.symm, SimpleGraph.Walk.support_reverse, List.mem_reverse,
    TF.forest.pathBetween_eq_walkUp huv, TF.forest.mem_support_walkUp_iff]
  exact ⟨hwv, huw⟩

theorem LD_split_ancestor (TF : TemporalForest V) {u w v : V}
    (huw : TF.forest.IsAncestor w u) (hwv : TF.forest.IsAncestor v w) (t : ExtInt) :
    LD TF u v t = LD TF u w (LD TF w v t) := by
  have huv : TF.forest.IsAncestor v u := TF.forest.isAncestor_trans hwv huw
  have hr : TF.forest.rootOf u = TF.forest.rootOf v := (TF.forest.rootOf_eq_of_isAncestor huv).symm
  refine LD_split TF hr ?_ t
  rw [TF.forest.pathBetween_eq_walkUp huv, TF.forest.mem_support_walkUp_iff]
  exact ⟨huw, hwv⟩

theorem LD_split_descendant (TF : TemporalForest V) {u w v : V}
    (huw : TF.forest.IsAncestor u w) (hwv : TF.forest.IsAncestor w v) (t : ExtInt) :
    LD TF u v t = LD TF u w (LD TF w v t) := by
  have huv : TF.forest.IsAncestor u v := TF.forest.isAncestor_trans huw hwv
  have hr : TF.forest.rootOf u = TF.forest.rootOf v := TF.forest.rootOf_eq_of_isAncestor huv
  refine LD_split TF hr ?_ t
  rw [← TF.forest.pathBetween_reverse hr.symm, SimpleGraph.Walk.support_reverse, List.mem_reverse,
    TF.forest.pathBetween_eq_walkUp huv, TF.forest.mem_support_walkUp_iff]
  exact ⟨hwv, huw⟩

/-- Exact `EA` equivalence between `hldRestrictPath TF h` and `TF` on any two vertices of `P_h`
(`main.tex:650`). -/
theorem EA_hldRestrictPath (TF : TemporalForest V) (h : V)
    (a b : Fin (TF.forest.extPathLen h)) (t : ExtInt) :
    EA (hldRestrictPath TF h).toForwardForest a b t =
      EA TF ((TF.forest.extPathVerts h)[a.val]) ((TF.forest.extPathVerts h)[b.val]) t := by
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · induction d : b.val - a.val generalizing a t with
    | zero => omega
    | succ k ih =>
      have ha1 : a.val + 1 < TF.forest.extPathLen h := by omega
      let a' : Fin (TF.forest.extPathLen h) := ⟨a.val + 1, ha1⟩
      have hpP : (hldRestrictPath TF h).toForwardForest.forest.parent a = some a' := by
        change (TemporalPathState.forwardRootedForest (TF.forest.extPathLen h)).parent a = some a'
        rw [TemporalPathState.forwardRootedForest_parent]; simp [ha1, a']
      have hpF : TF.forest.parent ((TF.forest.extPathVerts h)[a.val]) =
          some ((TF.forest.extPathVerts h)[a'.val]) :=
        TF.forest.extPathVerts_parent h a.val ha1
      have hstep : EA (hldRestrictPath TF h).toForwardForest a a' t =
          EA TF ((TF.forest.extPathVerts h)[a.val]) ((TF.forest.extPathVerts h)[a'.val]) t := by
        rw [EA_step_parent _ hpP, EA_step_parent _ hpF]
        simp [ha1]
      by_cases hk : k = 0
      · have hab' : a' = b := Fin.ext (by dsimp only [a']; omega)
        rw [← hab']; exact hstep
      · have hancP1 : (hldRestrictPath TF h).toForwardForest.forest.IsAncestor a' a :=
          (hldRestrictPath TF h).toForwardForest.forest.isAncestor_of_parent_some hpP
        have hancP2 : (hldRestrictPath TF h).toForwardForest.forest.IsAncestor b a' :=
          TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by dsimp only [a']; omega)
        have hancF1 : TF.forest.IsAncestor ((TF.forest.extPathVerts h)[a'.val])
            ((TF.forest.extPathVerts h)[a.val]) :=
          TF.forest.isAncestor_of_parent_some hpF
        have hancF2 : TF.forest.IsAncestor ((TF.forest.extPathVerts h)[b.val])
            ((TF.forest.extPathVerts h)[a'.val]) :=
          TF.forest.extPathVerts_isAncestor_of_le h (by dsimp only [a']; omega) b.isLt
        rw [EA_split_ancestor _ hancP1 hancP2, EA_split_ancestor _ hancF1 hancF2, hstep]
        exact ih a' (EA TF ((TF.forest.extPathVerts h)[a.val])
          ((TF.forest.extPathVerts h)[a'.val]) t) (by dsimp only [a']; omega)
          (by dsimp only [a']; omega)
  · have hab : a = b := Fin.ext heq; subst hab; simp
  · induction d : a.val - b.val generalizing a t with
    | zero => omega
    | succ k ih =>
      have ha1 : a.val - 1 + 1 < TF.forest.extPathLen h := by omega
      let a' : Fin (TF.forest.extPathLen h) := ⟨a.val - 1, by omega⟩
      have ha1' : a'.val + 1 < TF.forest.extPathLen h := by dsimp only [a']; omega
      have ha_eq : (⟨a'.val + 1, ha1'⟩ : Fin (TF.forest.extPathLen h)) = a :=
        Fin.ext (by dsimp only [a']; omega)
      have hpP : (hldRestrictPath TF h).toForwardForest.forest.parent a' = some a := by
        change (TemporalPathState.forwardRootedForest (TF.forest.extPathLen h)).parent a' = some a
        rw [TemporalPathState.forwardRootedForest_parent]; simp [ha1', ha_eq]
      have hpF : TF.forest.parent ((TF.forest.extPathVerts h)[a'.val]) =
          some ((TF.forest.extPathVerts h)[a.val]) := by
        have h0 := TF.forest.extPathVerts_parent h a'.val ha1'
        have hget : (TF.forest.extPathVerts h)[a'.val + 1]'ha1' =
            (TF.forest.extPathVerts h)[a.val] :=
          congrArg (fun j : Fin (TF.forest.extPathLen h) =>
            (TF.forest.extPathVerts h)[j.val]) ha_eq
        rwa [hget] at h0
      have hstep : EA (hldRestrictPath TF h).toForwardForest a a' t =
          EA TF ((TF.forest.extPathVerts h)[a.val]) ((TF.forest.extPathVerts h)[a'.val]) t := by
        rw [EA_step_child _ hpP, EA_step_child _ hpF]
        simp [ha1']
      by_cases hk : k = 0
      · have hab' : a' = b := Fin.ext (by dsimp only [a']; omega)
        rw [← hab']; exact hstep
      · have hancP1 : (hldRestrictPath TF h).toForwardForest.forest.IsAncestor a a' :=
          (hldRestrictPath TF h).toForwardForest.forest.isAncestor_of_parent_some hpP
        have hancP2 : (hldRestrictPath TF h).toForwardForest.forest.IsAncestor a' b :=
          TemporalPathState.forwardRootedForest_isAncestor_iff.mpr (by dsimp only [a']; omega)
        have hancF1 : TF.forest.IsAncestor ((TF.forest.extPathVerts h)[a.val])
            ((TF.forest.extPathVerts h)[a'.val]) :=
          TF.forest.isAncestor_of_parent_some hpF
        have hancF2 : TF.forest.IsAncestor ((TF.forest.extPathVerts h)[a'.val])
            ((TF.forest.extPathVerts h)[b.val]) :=
          TF.forest.extPathVerts_isAncestor_of_le h (by dsimp only [a']; omega) a'.isLt
        rw [EA_split_descendant _ hancP1 hancP2, EA_split_descendant _ hancF1 hancF2, hstep]
        exact ih a' (EA TF ((TF.forest.extPathVerts h)[a.val])
          ((TF.forest.extPathVerts h)[a'.val]) t) (by dsimp only [a']; omega)
          (by dsimp only [a']; omega)

/-- Exact `LD` equivalence between `hldRestrictPath TF h` and `TF` on any two vertices of `P_h`. -/
theorem LD_hldRestrictPath (TF : TemporalForest V) (h : V)
    (a b : Fin (TF.forest.extPathLen h)) (t : ExtInt) :
    LD (hldRestrictPath TF h).toForwardForest a b t =
      LD TF ((TF.forest.extPathVerts h)[a.val]) ((TF.forest.extPathVerts h)[b.val]) t := by
  have hneg_eq : (hldRestrictPath TF h).toForwardForest.neg =
      (hldRestrictPath TF.neg h).toForwardForest := by
    apply TemporalForest.ext
    · rfl
    · funext i
      change Finset.image (fun ℓ => -ℓ)
          (if i.val + 1 < TF.forest.extPathLen h then
            TF.labels ((TF.forest.extPathVerts h)[i.val]) else ∅) =
        if i.val + 1 < TF.forest.extPathLen h then
          TF.neg.labels ((TF.forest.extPathVerts h)[i.val]) else ∅
      split_ifs <;> simp
  rw [lemma_LD_eq_minusEA, lemma_LD_eq_minusEA, hneg_eq]
  exact congrArg negExtInt (EA_hldRestrictPath TF.neg h b a (negExtInt t))

end HeavyLightMath

end Papers.arxiv_2409_18750
